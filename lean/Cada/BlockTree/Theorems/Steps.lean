-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Impl.Place
import Cada.BlockTree.Refinement.Steps
import Cada.BlockTree.Theorems.Tree

/-!
# Block tree: conservation, and which block a take gets

`bytes_conserved`: free and live bytes always add up to the roots. `plan_lowest`: among
the blocks that would do as well, a plan works on the lowest. `drive_simulates` carries a relation with the kernel
through the caller's loop.
-/

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree)
variable {m₀ : Nat}

/-! ## One node of a tree -/

theorem Focus.eq {i l x t j k y s c} (h : Focus m₀ i l x t j k y s c) : t = c s := by
  induction h with
  | here => rfl
  | lower b h ih => simp [← ih]
  | upper a h ih => simp [← ih]

end Cada.Core.BlockTree

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree Step)

/-- Nodes below a node of the tree are in the tree. -/
theorem Under.trans {l i j k : Nat} (hk : k ≤ l) (hj : j / 2 ^ (l - k) = 1) (h : Under j k i) :
    Under 1 l i := by
  obtain ⟨d, hd, e⟩ := h
  refine ⟨d + (l - k), by omega, ?_⟩
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, e, hj]

end Cada.Core.BlockTree

namespace Cada.BlockTree

open Tree

/-! ## Geometry -/

/-- Live and free bytes together are the bytes of the roots, always. -/
theorem bytes_conserved {s : State} (hs : s.Invariant) :
    bytes s.live + bytes s.free = bytes s.config.roots := by
  have key : ∀ rs : List (Block × Tree), (∀ p ∈ rs, p.2.WellFormed s.minOrder p.1.order) →
      bytes (State.live ⟨0, rs⟩) + bytes (State.free ⟨0, rs⟩) = bytes (rs.map (·.1)) := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro h
      have h1 := bytes_eq (base := p.1.offset) p.2 (h p (List.mem_cons_self ..))
      have h2 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      simp only [State.live, State.free, List.flatMap_cons, List.map_cons, bytes_append,
        bytes_cons, Block.size] at h2 ⊢
      omega
  exact key s.roots hs.2

/-! ## Start and commit -/

/-- A release that is not accepted is refused as `notLive`. -/
theorem release_refused {s : State} (hs : s.Invariant) {b : Block} (hb : b ∉ s.live) :
    release s b = .error .notLive := by
  have h := mt (release_accepts_iff hs b).mp hb
  unfold release commit at h ⊢
  split <;> simp_all

/-! ## The planner -/

/-- With no free leaf of order `k` or more, the region found is the lowest free
aligned block of that order. -/
theorem State.region_lowest {s : State} (hs : s.Invariant) {b r : Block} {v : Tree}
    (hn : bestFit b.order s.free = none) (h : s.region b.order = some (r, v))
    (ha : s.Available b) : r.offset ≤ b.offset := by
  obtain ⟨hal, ⟨q, hq, hi⟩, hl⟩ := ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hw, hd⟩ := hs.root hp
  rcases available_found p.2 hw hd (Nat.dvd_of_mod_eq_zero hal) hi.1 hi.2
    (fun l h => hl l (mem_live.mpr ⟨p, hp, h⟩)) with ⟨f, hf, hk⟩ | ⟨r', v', hr', hle⟩
  · exact absurd hk (bestFit_none.mp hn f (mem_free.mpr ⟨p, hp, hf⟩))
  · obtain ⟨as, x, bs, hsplit, hx, has⟩ := List.findSome?_eq_some_iff.mp h
    have hxm : x ∈ s.roots := by rw [hsplit]; simp
    have hx' := (region_spec x.2 (hs.root hxm).1 (hs.root hxm).2 hx).2.1
    have hpw := List.pairwise_map.mp hs.1.2
    rw [hsplit] at hp hpw
    rcases List.mem_append.mp hp with hp | hp
    · have := has p hp
      dsimp only at this
      rw [hr'] at this
      cases this
    · rcases List.mem_cons.mp hp with rfl | hp
      · dsimp only at hx
        rw [hr'] at hx
        cases hx
        exact hle
      · have h1 := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 p hp
        have h2 := hi.1
        have := Nat.two_pow_pos r.order
        simp only [Block.Before, Block.stop, Block.size] at h1
        unfold Within at hx'
        omega

/-- Which block the planner works on. A take or a split uses the smallest free
leaf that is large enough, and the lowest among equals. A merge works inside the
lowest free aligned block of the order asked for. -/
theorem plan_lowest {s : State} (hs : s.Invariant) {k : Nat} {step : Step}
    (h : plan s k = .ok step) :
    match step with
    | .take b => b.order = k ∧ b ∈ s.free ∧ ∀ f ∈ s.free, f.order = k → b.offset ≤ f.offset
    | .split b => k < b.order ∧ b ∈ s.free ∧ ∀ f ∈ s.free, k ≤ f.order →
        b.order < f.order ∨ b.order = f.order ∧ b.offset ≤ f.offset
    | .merge p => ∃ r : Block, r.order = k ∧ s.Available r ∧ p.Inside r ∧
        ∀ b : Block, b.order = k → s.Available b → r.offset ≤ b.offset
    | .release _ => False := by
  unfold plan at h
  split at h
  · cases h
  · split at h
    · rename_i b hb
      obtain ⟨hmem, hkb, hmin⟩ := bestFit_some hb
      have hlow := bestFit_lowest (free_pairwise hs) hb
      split at h
      · rename_i hbk
        cases h
        exact ⟨hbk, hmem, fun f hf ho => hlow f hf (ho.trans hbk.symm)⟩
      · cases h
        refine ⟨by omega, hmem, fun f hf hk => ?_⟩
        rcases Nat.lt_or_eq_of_le (hmin f hf hk) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hlow f hf h.symm⟩
    · rename_i hb
      split at h
      · rename_i p hp
        cases h
        obtain ⟨⟨r, v⟩, hr, hpv⟩ := Option.bind_eq_some_iff.mp hp
        obtain ⟨hrk, hvf, hvw, ha⟩ := State.region_some hs hr
        subst hrk
        refine ⟨r, rfl, ha, ?_, fun b ho hb' => ?_⟩
        · have hnodes : 0 < v.nodes := by
            cases v with
            | node => simp [nodes]
            | live => simp [isFree] at hvf
            | free => simp [firstMerge] at hpv
          obtain ⟨p', v', h1, h2, -⟩ := firstMerge_progress v hvw
            (Nat.dvd_of_mod_eq_zero ha.1) hvf hnodes
          dsimp only at hpv
          rw [hpv] at h1
          cases h1
          exact ⟨h2.1, h2.2.1⟩
        · rw [← ho] at hb hr
          exact State.region_lowest hs hb hr hb'
      · cases h

/-! ## The caller's loop -/

/-- The tree and the kernel stay in step. Let `R` relate a tree to a kernel
state. If every accepted call takes related states to related states, and every
refused call leaves the kernel related to the unchanged tree, then `R` holds
when the loop ends, however it ends. A caller instantiates `call` with a kernel
model and proves the two hypotheses, one call at a time. -/
theorem drive_simulates {κ : Type} (call : κ → Step → κ × Bool) (R : State → κ → Prop)
    (accepted : ∀ {s s' x x' step}, s.Invariant → R s x → commit s step = .ok s' →
      call x step = (x', true) → R s' x')
    (refused : ∀ {s x x' step}, s.Invariant → R s x → call x step = (x', false) → R s x')
    (k : Nat) : ∀ {fuel : Nat} {x : κ} {s : State}, s.Invariant → R s x →
    R (drive call k fuel x s).state (drive call k fuel x s).kernel := by
  intro fuel
  induction fuel with
  | zero => intro x s _ h; exact h
  | succ fuel ih =>
    intro x s hs h
    unfold drive
    rcases hp : plan s k with r | step
    · exact h
    · obtain ⟨s', hc, -⟩ := plan_progress hs hp
      rcases hk : call x step with ⟨x', _ | _⟩
      · simp only [hk]; exact refused hs h hk
      · have hR := accepted hs h hc hk
        have hrec := ih (commit_spec hs hc).1 hR
        simp only [hk, hc]
        cases step with
        | take b => exact hR
        | split b => exact hrec
        | merge b => exact hrec
        | release b => exact hrec

/-- `take` succeeds exactly when a free aligned block of that order exists. -/
theorem take_ok_iff {s : State} (hs : s.Invariant) (k : Nat) :
    (∃ b s', take s k = .ok (b, s')) ↔
      s.minOrder ≤ k ∧ ∃ b : Block, b.order = k ∧ s.Available b := by
  have h := take_spec hs k
  constructor
  · rintro ⟨b, s', e⟩
    rw [e] at h
    exact ⟨h.1, b, h.2.1, h.2.2.1⟩
  · rintro ⟨hk, hb⟩
    rcases e : take s k with r | ⟨b, s'⟩
    · rw [e] at h
      rcases (plan_refuses_iff hs k r).mp h with ⟨h, -⟩ | ⟨-, h, -⟩
      · omega
      · exact absurd hb h
    · exact ⟨b, s', rfl⟩

/-- Enough steps for a `drive` to finish are enough when there are more. -/
theorem drive_more {κ : Type} (call : κ → Step → κ × Bool) (k : Nat) :
    ∀ {n m : Nat} {x : κ} {s : State}, n ≤ m →
      (drive call k n x s).result ≠ .error .unfinished →
      drive call k m x s = drive call k n x s := by
  intro n
  induction n with
  | zero => intro m x s _ h; exact absurd rfl h
  | succ n ih =>
    intro m x s hm h
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    unfold drive at h ⊢
    rcases hp : plan s k with e | step
    · rfl
    simp only [hp] at h ⊢
    rcases hc : call x step with ⟨x', _ | _⟩
    · rfl
    simp only [hc] at h ⊢
    rcases ht : commit s step with e | s'
    · rfl
    simp only [ht] at h ⊢
    cases step <;> first
      | rfl
      | (simp only at h ⊢; rw [ih (by omega) h])

/-- One planned step brings `take` nearer to the block it was going to take. -/
theorem take_after {s s' : State} (hs : s.Invariant) {k : Nat}
    {step : Step} (hp : plan s k = .ok step)
    (hc : commit s step = .ok s') :
    match step with
    | .take b => take s k = .ok (b, s')
    | _ => take s' k = take s k := by
  have hcfg := (commit_spec hs hc).2.1
  have fin := (drive_finishes (fun _ _ => ((), true)) () hs k).2.1
  obtain ⟨f, hf⟩ : ∃ f, s.config.stepBound k = f + 1 := ⟨_, rfl⟩
  have key : drive (fun _ _ => ((), true)) k (f + 1) () s = match step with
      | .take b => ⟨s', (), [step], .ok b⟩
      | _ => let d := drive (fun _ _ => ((), true)) k f () s'
             { d with trace := step :: d.trace } := by
    rw [drive]; simp only [hp, hc]; cases step <;> rfl
  unfold take
  rw [hcfg, hf, key]
  rw [hf, key] at fin
  cases step <;> simp only at fin ⊢
  all_goals rw [drive_more _ k (Nat.le_succ f) fin]

end Cada.BlockTree

namespace Cada.Core.BlockTree

open Cada.BlockTree (Tree Step State Refusal Request Reply bestFit updateRoots)

/-! ## Placement -/

/-- Demands that lie in a tree or past the end are refused before any is served. -/
theorem place_refuses_unfit (len a n : UInt64) (s : Tail len) (hf : ¬ fitsAt len a n s) :
    (place len a n s).mem.read 0 = 6 := by
  unfold place; simp only; rw [dite_eq_right hf]
  exact read_status (by have := s.tree.wf.table; omega) 6

end Cada.Core.BlockTree
