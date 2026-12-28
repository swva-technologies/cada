-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Cheapest.Refinement
import Cada.BlockTree.Theorems

/-!
# The cheapest block: the caller's loop, and that no other way is cheaper

`driveAt_spec`: the loop towards one block ends, and makes the merges that were counted.
`cheapest_least`: unless something held is given back, no steps make a free block of that
order with fewer merges.

`driveAt_splits`: one take makes at most `maxOrder - k` splits, and never both a split and a
merge. `cheapest_stays`: after a step towards the cheapest block, it is still the cheapest.
So a caller that asks `planCheapest` again before every step is led to one block
(`driveCheapest_eq`), and what is proved for `drive` holds for that loop too. `Steady` is what
the two loops have in common.
-/

namespace Cada.BlockTree

namespace Tree

/-! ## The block around another -/

theorem around_self (b : Block) (t : Tree) : t.around b b.offset b.order = (b, t) := by
  unfold around; rw [ite_eq_left rfl]

/-- What changes inside the block around `b` changes only there. -/
theorem around_update {m : Nat} {b p a : Block} {g : Tree → Option Tree} {v v' : Tree}
    (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o → 2 ^ o ∣ base → Within 0 base o b →
    t.around b base o = (a, v) → Within 0 a.offset a.order p →
    v.update p g a.offset a.order = some v' →
    ∃ t', t.update p g base o = some t' ∧ t'.around b base o = v'.around b a.offset a.order := by
  induction t with
  | free | live =>
    intro base o _ _ _ h _ hv
    simp only [around_free, around_live] at h
    cases h
    exact ⟨v', hv, rfl⟩
  | node l u ihl ihu =>
    intro base o ⟨h0, hl, hu⟩ hd hb h hp hv
    by_cases ho : o = b.order
    · rw [around_order _ ho] at h
      cases h
      exact ⟨v', hv, rfl⟩
    · have hlt := hb.2.2.2.2
      have inside : ∀ {x : Nat}, Within 0 x (o - 1) a → Within 0 x (o - 1) p := by
        intro x hx; unfold Within at hx hp ⊢; omega
      rcases half_of hd hb (by omega) with ⟨hlt, hb'⟩ | ⟨hlt, hb'⟩
      · rw [around_lower ho hlt] at h
        obtain ⟨l', h1, h2⟩ := ihl hl (two_pow_dvd_pred hd) hb' h hp hv
        refine ⟨node l' u, by rw [update_lower (by omega) (inside (around_spec l hl (two_pow_dvd_pred hd) hb' h).1), h1]; rfl, ?_⟩
        rw [around_lower ho hlt, h2]
      · rw [around_upper ho hlt] at h
        obtain ⟨u', h1, h2⟩ := ihu hu (dvd_upper hd) hb' h hp hv
        refine ⟨node l u', by rw [update_upper (inside (around_spec u hu (dvd_upper hd) hb' h).1), h1]; rfl, ?_⟩
        rw [around_upper ho hlt, h2]

/-! ## No step frees a block faster -/

/-- What the block around `b` is divided into, however it is reached. -/
theorem around_nodes_le {b : Block} (t : Tree) : ∀ {base o : Nat},
    (t.around b base o).2.nodes ≤ t.nodes := by
  induction t with
  | free | live => intro base o; simp [around_free, around_live]
  | node l u ihl ihu =>
    intro base o
    unfold around
    split
    · exact Nat.le_refl _
    · dsimp only
      simp only [nodes]
      split
      · exact Nat.le_trans ihl (by omega)
      · exact Nat.le_trans ihu (by omega)

/-- Changing a subtree with at most `d` divided blocks takes away at most `d` from any
block. -/
theorem around_nodes_update {b p : Block} {g : Tree → Option Tree} {d : Nat}
    (hg : ∀ v v', g v = some v' → v.nodes ≤ d) (t : Tree) : ∀ {base o : Nat} {t' : Tree},
    t.update p g base o = some t' →
    t.nodes ≤ t'.nodes + d ∧
      (t.around b base o).2.nodes ≤ (t'.around b base o).2.nodes + d := by
  have top : ∀ (t : Tree) {base o : Nat} {t' : Tree}, g t = some t' →
      t.nodes ≤ t'.nodes + d ∧
        (t.around b base o).2.nodes ≤ (t'.around b base o).2.nodes + d := by
    intro t base o t' h
    have h1 := hg _ _ h
    have h2 := t.around_nodes_le (b := b) (base := base) (o := o)
    omega
  induction t with
  | free | live =>
    intro base o t' h
    unfold update at h
    split at h
    · exact top _ h
    · cases h
  | node l u ihl ihu =>
    intro base o t' h
    unfold update at h
    split at h
    · exact top _ h
    · dsimp only at h
      split at h
      · obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨h1, h2⟩ := ihl hl'
        refine ⟨by simp only [nodes]; omega, ?_⟩
        by_cases ho : o = b.order
        · rw [around_order _ ho, around_order _ ho]; simp only [nodes]; omega
        · by_cases hb : b.offset < base + 2 ^ (o - 1)
          · rw [around_lower ho hb, around_lower ho hb]; exact h2
          · rw [around_upper ho hb, around_upper ho hb]; omega
      · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨h1, h2⟩ := ihu hu'
        refine ⟨by simp only [nodes]; omega, ?_⟩
        by_cases ho : o = b.order
        · rw [around_order _ ho, around_order _ ho]; simp only [nodes]; omega
        · by_cases hb : b.offset < base + 2 ^ (o - 1)
          · rw [around_lower ho hb, around_lower ho hb]; omega
          · rw [around_upper ho hb, around_upper ho hb]; exact h2

end Tree

open Tree

/-! ## Over the roots -/

/-- A step in one root is a step of the whole state. -/
theorem updateRoots_mem {target : Block} {f : Tree → Option Tree} {m : Nat} {p : Block × Tree}
    {t' : Tree} (hi : target.Inside p.1) (ht : p.2.update target f p.1.offset p.1.order = some t') :
    ∀ {rs : List (Block × Tree)}, (∀ q ∈ rs, q.2.WellFormed m q.1.order) →
    rs.Pairwise (fun p q => p.1.Disjoint q.1) → p ∈ rs →
    ∃ rs', updateRoots target f rs = some rs' ∧ (p.1, t') ∈ rs' := by
  intro rs
  induction rs with
  | nil => intro _ _ h; cases h
  | cons q rest ih =>
    intro hw hd hp
    unfold updateRoots
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [ht]; exact ⟨_, rfl, List.mem_cons_self ..⟩
    · split
      · rename_i t₁ h₁
        have h2 := update_inside q.2 (hw q (List.mem_cons_self ..)) h₁
        have := (List.pairwise_cons.mp hd).1 p hp
        have := target.size_pos
        simp only [Block.Disjoint, Block.Inside, Block.stop, Block.size] at *; omega
      · obtain ⟨rs', h1, h2⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
          (List.pairwise_cons.mp hd).2 hp
        exact ⟨_, by rw [h1]; rfl, List.mem_cons_of_mem _ h2⟩

/-- What a step inside the block around `b` does to that block. -/
theorem commit_around {s : State} (hs : s.Invariant) {b a : Block} {v v' : Tree} {step : Step}
    (hb : b.Aligned) (ha : s.around b = some (a, v)) (hp : Within 0 a.offset a.order step.target)
    (hv : v.update step.target (step.apply s.minOrder) a.offset a.order = some v') :
    ∃ s', commit s step = .ok s' ∧ s'.around b = some (v'.around b a.offset a.order) := by
  obtain ⟨p, hp', hi, hx⟩ := State.around_some ha
  obtain ⟨hw, hd⟩ := hs.root hp'
  have hbw := within_of_inside hb hi
  obtain ⟨h1, -⟩ := around_spec p.2 hw hd hbw hx
  obtain ⟨t', h2, h3⟩ := around_update p.2 hw hd hbw hx hp hv
  have hin : step.target.Inside p.1 := by
    unfold Within at h1 hp
    simp only [Block.Inside, Block.stop, Block.size]; omega
  obtain ⟨rs', h4, h5⟩ := updateRoots_mem hin h2 (m := s.minOrder) hs.2 (roots_pairwise hs) hp'
  have hc : commit s step = .ok { s with roots := rs' } := by unfold commit; rw [h4]
  exact ⟨_, hc, by rw [State.around_eq (commit_spec hs hc).1 (p := (p.1, t')) h5 hi, h3]⟩

/-! ## One step -/

/-- The steps left before `b` can be taken. -/
noncomputable def State.stepsAt (s : State) (b : Block) : Nat :=
  match s.around b with
  | some (a, t) => a.order - b.order + t.nodes
  | none => 0

/-- A step towards `b` is accepted. It takes `b`, or it changes nothing that is held and
leaves one step less. A merge leaves one merge less, and a split is only made when there is
nothing to merge. -/
theorem stepAt_progress {s : State} (hs : s.Invariant) {b : Block} {step : Step}
    (h : stepAt s b = .ok step) : ∃ s', commit s step = .ok s' ∧
      ((step = .take b ∧ s.mergesAt b = 0 ∧ s.stepsAt b = 0) ∨
        ((step.isMerge = true ∨ ∃ a, step = .split a) ∧ s'.live = s.live ∧
          s'.stepsAt b + 1 = s.stepsAt b ∧ s.mergesAt b = s'.mergesAt b + merges [step])) := by
  unfold stepAt at h
  split at h
  case isFalse => cases h
  rename_i hc
  cases hx : s.around b with
  | none => rw [hx] at h; cases h
  | some x =>
    obtain ⟨a, v⟩ := x
    rw [hx] at h
    obtain ⟨p, hp, hi, he⟩ := State.around_some hx
    obtain ⟨hw, hd⟩ := hs.root hp
    obtain ⟨g1, g2, g3, g4, -⟩ := around_spec p.2 hw hd (within_of_inside hc.1 hi) he
    have self : Within 0 a.offset a.order a :=
      ⟨Nat.le_refl _, Nat.le_refl _, g1.2.2.1, Nat.zero_le _, Nat.le_refl _⟩
    by_cases hv : v = free
    · subst hv
      simp only [Except.ok.injEq] at h
      split at h
      · rename_i ho
        subst h
        have hab : a = b := by
          unfold Within at g2
          cases a; cases b; simp only at *; subst ho; congr; omega
        subst hab
        obtain ⟨s', h1, -⟩ := commit_around (step := .take a) (v' := live) hs hc.1 hx self
          (by simp [update, Step.target, Step.apply])
        exact ⟨s', h1, .inl ⟨rfl, by simp [State.mergesAt, hx, nodes],
          by simp [State.stepsAt, hx, nodes]⟩⟩
      · rename_i ho
        subst h
        have hlt : b.order < a.order := by have := g2.2.2.2.2; omega
        obtain ⟨s', h1, h2⟩ := commit_around (step := .split a) (v' := node free free) hs hc.1 hx
          self (by simp only [update, Step.target, Step.apply, and_self, ite_true]; simp; omega)
        have h3 : ∃ c, s'.around b = some (c, free) ∧ c.order = a.order - 1 := by
          rcases half_of g1.2.2.1 g2 hlt with ⟨hl, -⟩ | ⟨hl, -⟩
          · rw [around_lower (by omega) hl, around_free] at h2; exact ⟨_, h2, rfl⟩
          · rw [around_upper (by omega) hl, around_free] at h2; exact ⟨_, h2, rfl⟩
        obtain ⟨c, h3, h4⟩ := h3
        refine ⟨s', h1, .inr ⟨.inr ⟨a, rfl⟩, (commit_spec hs h1).2.2.2.1, ?_, ?_⟩⟩
        · simp only [State.stepsAt, hx, h3, nodes, h4]; omega
        · simp [State.mergesAt, hx, h3, nodes, merges, Step.isMerge]
    · have h : (if v.isFree then match v.firstMerge a.offset a.order with
          | some p => .ok (.merge p)
          | none => .error .notFree else .error .notFree : Except Refusal Step) = .ok step := by
        cases v with
        | free => exact absurd rfl hv
        | live => exact h
        | node l u => exact h
      split at h
      case isFalse => cases h
      rename_i hf
      have ho : a.order = b.order := by
        rcases g4 with h | h | h
        · exact h
        · exact absurd h hv
        · subst h; simp [isFree] at hf
      obtain ⟨q, v', h1, h2, h3, h4, h5⟩ := firstMerge_progress v g3 g1.2.2.1 hf (nodes_pos hf hv)
      rw [h1] at h
      cases h
      obtain ⟨s', h6, h7⟩ := commit_around (step := .merge q) hs hc.1 hx
        ⟨h2.1, h2.2.1, h2.2.2.1, Nat.zero_le _, h2.2.2.2.2⟩ h3
      rw [around_order _ ho] at h7
      refine ⟨s', h6, .inr ⟨.inl rfl, (commit_spec hs h6).2.2.2.1, ?_, ?_⟩⟩
      · simp only [State.stepsAt, hx, h7]; omega
      · simp only [State.mergesAt, hx, h7, merges, Step.isMerge, List.countP_cons,
          List.countP_nil]; simp; omega

theorem available_congr {s s' : State} (hc : s'.config = s.config) (hl : s'.live = s.live)
    (b : Block) : s'.Available b ↔ s.Available b := by
  simp only [State.Available, hc, hl]

/-- The steps towards `b`, with the last one, are within the configuration's bound. -/
theorem stepsAt_lt {s : State} (hs : s.Invariant) {b : Block} (hb : b.Aligned) :
    s.stepsAt b < s.config.stepBound b.order := by
  unfold State.stepsAt Config.stepBound
  cases hx : s.around b with
  | none => exact Nat.succ_pos _
  | some x =>
    obtain ⟨a, v⟩ := x
    obtain ⟨p, hp, hi, he⟩ := State.around_some hx
    obtain ⟨hw, hd⟩ := hs.root hp
    obtain ⟨g1, g2, g3, g4, -⟩ := around_spec p.2 hw hd (within_of_inside hb hi) he
    have h1 : p.1.order ≤ s.config.maxOrder := Config.le_maxOrder (List.mem_map_of_mem hp)
    have h2 := g1.2.2.2.2
    have h3 := nodes_lt v g3
    show a.order - b.order + v.nodes < _
    rcases g4 with h | rfl | rfl
    · rw [h] at h3 ⊢
      simp only [State.config]; omega
    · simp only [nodes]; omega
    · simp only [nodes]; omega

/-! ## The loop -/

/-- Whatever the kernel answers, the loop for one block ends. If it takes a block it is `b`,
with exactly the merges that `mergesAt` says, and if not, nothing that is held changed. -/
theorem driveAt_spec {κ : Type} (call : κ → Step → κ × Bool) (b : Block) :
    ∀ {fuel : Nat} {x : κ} {s : State}, s.Invariant → s.stepsAt b < fuel →
    (driveAt call b fuel x s).state.Invariant ∧
    (driveAt call b fuel x s).state.config = s.config ∧
    (driveAt call b fuel x s).trace.length ≤ s.stepsAt b + 1 ∧
    merges (driveAt call b fuel x s).trace ≤ s.mergesAt b ∧
    match (driveAt call b fuel x s).result with
    | .ok c => c = b ∧ s.Available b ∧
        (driveAt call b fuel x s).state.live.Perm (b :: s.live) ∧
        merges (driveAt call b fuel x s).trace = s.mergesAt b
    | .error (.refused r) => stepAt s b = .error r ∧ (driveAt call b fuel x s).state = s
    | .error (.failed step) => (∃ y y', call y step = (y', false)) ∧
        (driveAt call b fuel x s).state.live = s.live
    | .error .unfinished => False := by
  intro fuel
  induction fuel with
  | zero => intro x s _ h; omega
  | succ fuel ih =>
    intro x s hs hd
    unfold driveAt
    rcases hp : stepAt s b with r | step
    · exact ⟨hs, rfl, Nat.zero_le _, Nat.zero_le _, rfl, rfl⟩
    · obtain ⟨ha, hmin⟩ := (stepAt_isOk_iff hs b).mp ⟨_, hp⟩
      obtain ⟨s', hc, hstep⟩ := stepAt_progress hs hp
      obtain ⟨hs', hcfg, heff⟩ := commit_spec hs hc
      rcases hk : call x step with ⟨x', _ | _⟩
      · dsimp only; rw [hk]
        refine ⟨hs, rfl, by simp, ?_, ⟨x, x', hk⟩, rfl⟩
        rcases hstep with ⟨rfl, -⟩ | ⟨-, -, -, h⟩
        · exact Nat.zero_le _
        · dsimp only; omega
      · simp only [hk, hc]
        rcases hstep with ⟨rfl, h1, -⟩ | ⟨hkind, hlive, h1, h2⟩
        · exact ⟨hs', hcfg, by simp, by simp [merges, Step.isMerge], rfl, ha, heff.1,
            by simp [merges, Step.isMerge, h1]⟩
        · have hrec := ih (x := x') hs' (by omega)
          have ha' : s'.Available b := (available_congr hcfg hlive b).mpr ha
          have hm : ∀ l, merges (step :: l) = merges [step] + merges l := by
            intro l; simp only [merges, List.countP_cons, List.countP_nil]; omega
          have key : ∀ d : Drive κ, d = driveAt call b fuel x' s' →
              d.state.Invariant ∧ d.state.config = s.config ∧
              (step :: d.trace).length ≤ s.stepsAt b + 1 ∧
              merges (step :: d.trace) ≤ s.mergesAt b ∧
              match d.result with
              | .ok c => c = b ∧ s.Available b ∧ d.state.live.Perm (b :: s.live) ∧
                  merges (step :: d.trace) = s.mergesAt b
              | .error (.refused r) => stepAt s b = .error r ∧ d.state = s
              | .error (.failed step) => (∃ y y', call y step = (y', false)) ∧
                  d.state.live = s.live
              | .error .unfinished => False := by
            rintro d rfl
            obtain ⟨g1, g2, g3, g4, g5⟩ := hrec
            refine ⟨g1, g2.trans hcfg, by simp only [List.length_cons]; omega,
              by rw [hm]; omega, ?_⟩
            rw [hlive] at g5
            split at g5
            · exact ⟨g5.1, ha, g5.2.2.1, by rw [hm]; omega⟩
            · obtain ⟨st, hst⟩ := (stepAt_isOk_iff hs' b).mpr
                ⟨ha', by rw [show s'.minOrder = s.minOrder from congrArg Config.minOrder hcfg]
                         exact hmin⟩
              rw [hst] at g5; cases g5.1
            · exact g5
            · exact g5
          rcases hkind with hkind | ⟨a, rfl⟩
          · cases step with
            | merge q => simpa [hp] using key _ rfl
            | take q | split q | release q => cases hkind
          · simpa [hp] using key _ rfl

/-- The tree and the kernel stay in step, as for `drive`. -/
theorem driveAt_simulates {κ : Type} (call : κ → Step → κ × Bool) (R : State → κ → Prop)
    (accepted : ∀ {s s' x x' step}, s.Invariant → R s x → commit s step = .ok s' →
      call x step = (x', true) → R s' x')
    (refused : ∀ {s x x' step}, s.Invariant → R s x → call x step = (x', false) → R s x')
    (b : Block) : ∀ {fuel : Nat} {x : κ} {s : State}, s.Invariant → R s x →
    R (driveAt call b fuel x s).state (driveAt call b fuel x s).kernel := by
  intro fuel
  induction fuel with
  | zero => intro x s _ h; exact h
  | succ fuel ih =>
    intro x s hs h
    unfold driveAt
    rcases hp : stepAt s b with r | step
    · exact h
    · obtain ⟨s', hc, -⟩ := stepAt_progress hs hp
      rcases hk : call x step with ⟨x', _ | _⟩
      · simp only [hk]; exact refused hs h hk
      · have hR := accepted hs h hc hk
        have hrec := ih (commit_spec hs hc).1 hR
        simp only [hk, hc]
        cases step with
        | take b => exact hR
        | split b | merge b | release b => exact hrec

/-! ## The cheapest block -/

/-- The loop towards the cheapest block ends within the bound for its order, whatever the
kernel answers. It takes that block with exactly the merges that were named, or it changes
nothing that is held. -/
theorem cheapest_drive {κ : Type} (call : κ → Step → κ × Bool) (x : κ) {s : State}
    (hs : s.Invariant) {k n : Nat} {b : Block} (h : cheapest s k = .ok (b, n)) :
    let d := driveAt call b (s.config.stepBound k) x s
    d.trace.length ≤ s.config.stepBound k ∧ merges d.trace ≤ n ∧
      match d.result with
      | .ok c => c = b ∧ d.state.live.Perm (b :: s.live) ∧ merges d.trace = n
      | .error (.failed step) => (∃ y y', call y step = (y', false)) ∧ d.state.live = s.live
      | .error _ => False := by
  have hc := cheapest_spec hs k
  rw [h] at hc
  obtain ⟨hk, rfl, ha, rfl, -⟩ := hc
  have hlt := stepsAt_lt hs ha.1
  obtain ⟨-, -, h1, h2, h3⟩ := driveAt_spec call b (x := x) hs hlt
  refine ⟨by omega, h2, ?_⟩
  split at h3 <;> rename_i he
  · rw [he]; exact ⟨h3.1, h3.2.2⟩
  · obtain ⟨st, hst⟩ := (stepAt_isOk_iff hs b).mpr ⟨ha, hk⟩
    rw [hst] at h3; cases h3.1
  · rw [he]; exact h3
  · exact h3.elim

/-! ## No other way is cheaper -/

/-- One step that is no release makes no block available, and takes at most one merge off
what a block needs, and only if it is a merge. -/
theorem commit_mergesAt {s s' : State} (hs : s.Invariant) {step : Step}
    (hc : commit s step = .ok s') (hr : step.isRelease = false) {b : Block}
    (hb : s'.Available b) :
    s.Available b ∧ s.mergesAt b ≤ s'.mergesAt b + merges [step] := by
  obtain ⟨hs', hcfg, heff⟩ := commit_spec hs hc
  have hlive : ∀ x ∈ s.live, x ∈ s'.live := by
    intro x hx
    cases step with
    | take a => exact heff.1.symm.subset (List.mem_cons_of_mem _ hx)
    | split a => rw [heff.2.1]; exact hx
    | merge a => rw [heff.2.1]; exact hx
    | release a => cases hr
  have ha : s.Available b := ⟨hb.1, hcfg ▸ hb.2.1, fun l hl => hb.2.2 l (hlive l hl)⟩
  refine ⟨ha, ?_⟩
  have hg : ∀ v v', step.apply s.minOrder v = some v' → v.nodes ≤ merges [step] := by
    intro v v' h
    cases step with
    | take a | split a | release a => cases v <;> simp [Step.apply, nodes] at h ⊢
    | merge a =>
      cases v with
      | free | live => simp [nodes]
      | node l u => cases l <;> cases u <;> simp [Step.apply, nodes, merges, Step.isMerge] at h ⊢
  obtain ⟨r, hr', hi⟩ := ha.2.1
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr'
  have h1 : s.mergesAt b = (p.2.around b p.1.offset p.1.order).2.nodes := by
    simp [State.mergesAt, State.around_eq hs hp hi]
  unfold commit at hc
  cases hu : updateRoots step.target (step.apply s.minOrder) s.roots with
  | none => rw [hu] at hc; cases hc
  | some rs =>
    rw [hu] at hc
    cases hc
    have key : ∀ {rs rs' : List (Block × Tree)},
        updateRoots step.target (step.apply s.minOrder) rs = some rs' → p ∈ rs →
        ∃ t', (p.1, t') ∈ rs' ∧ (p.2.around b p.1.offset p.1.order).2.nodes ≤
          (t'.around b p.1.offset p.1.order).2.nodes + merges [step] := by
      intro rs
      induction rs with
      | nil => intro _ _ h; cases h
      | cons q rest ih =>
        intro rs' h hq
        unfold updateRoots at h
        split at h
        · rename_i t' ht
          cases h
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨t', List.mem_cons_self .., (around_nodes_update hg _ ht).2⟩
          · exact ⟨p.2, List.mem_cons_of_mem _ hq, Nat.le_add_right ..⟩
        · obtain ⟨rs₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨p.2, List.mem_cons_self .., Nat.le_add_right ..⟩
          · obtain ⟨t', h2, h3⟩ := ih h₁ hq
            exact ⟨t', List.mem_cons_of_mem _ h2, h3⟩
    obtain ⟨t', h2, h3⟩ := key hu hp
    have h4 := State.around_eq hs' (b := b) h2 hi
    simp only [State.mergesAt, h4] at h1 ⊢
    rw [h1]; exact h3

/-- However steps are chosen, if none of them gives back something held, a free block of
order `k` or more is not made with fewer merges than `cheapest` says. -/
theorem cheapest_least {s s' : State} (hs : s.Invariant) {k n : Nat} {b : Block}
    (h : cheapest s k = .ok (b, n)) {steps : List Step}
    (hr : ∀ step ∈ steps, step.isRelease = false) (hc : steps.foldlM commit s = .ok s')
    {f : Block} (hf : f ∈ s'.free) (hk : k ≤ f.order) : n ≤ merges steps := by
  have key : ∀ {steps : List Step} {s : State}, s.Invariant →
      (∀ step ∈ steps, step.isRelease = false) → steps.foldlM commit s = .ok s' →
      s'.Invariant ∧ ∀ c, s'.Available c →
        s.Available c ∧ s.mergesAt c ≤ s'.mergesAt c + merges steps := by
    intro steps
    induction steps with
    | nil => intro s hs _ hc; cases hc; exact ⟨hs, fun c hc => ⟨hc, Nat.le_add_right ..⟩⟩
    | cons step rest ih =>
      intro s hs hr hc
      rw [List.foldlM_cons] at hc
      cases h1 : commit s step with
      | error r => rw [h1] at hc; cases hc
      | ok s₁ =>
        rw [h1] at hc
        obtain ⟨g1, g2⟩ := ih (commit_spec hs h1).1
          (fun x hx => hr x (List.mem_cons_of_mem _ hx)) hc
        refine ⟨g1, fun c hc => ?_⟩
        obtain ⟨g3, g4⟩ := g2 c hc
        obtain ⟨g5, g6⟩ := commit_mergesAt hs h1 (hr _ (List.mem_cons_self ..)) g3
        refine ⟨g5, ?_⟩
        simp only [merges, List.countP_cons, List.countP_nil] at *; omega
  obtain ⟨hs', h1⟩ := key hs hr hc
  obtain ⟨h2, h3⟩ := first_part hs' hf hk
  have hx := around_free_block hs' hf h2 h3
  have hspec := cheapest_spec hs k
  rw [h] at hspec
  have hmin : s'.minOrder ≤ f.order := (free_geometry hs' hf).2.2
  have ha : s'.Available ⟨f.offset, k⟩ := by
    obtain ⟨g1, ⟨r, g2, g3⟩, -⟩ := free_geometry hs' hf
    refine ⟨h2, ⟨r, g2, h3.trans g3⟩, fun l hl => ?_⟩
    exact (free_disjoint_live hs' hf hl).mono h3
  obtain ⟨g1, g2⟩ := h1 _ ha
  have := hspec.2.2.2.2 _ rfl g1
  simp only [State.mergesAt, hx, nodes] at g2 this
  omega

/-! ## Splits towards one block -/

/-- The splits left before `b` can be taken. -/
noncomputable def State.splitsTo (s : State) (b : Block) : Nat :=
  match s.around b with
  | some (a, _) => a.order - b.order
  | none => 0

/-- The bound on the steps towards a block: the splits around it and the merges in it. -/
theorem State.stepsAt_eq (s : State) (b : Block) : s.stepsAt b = s.splitsTo b + s.mergesAt b := by
  unfold State.stepsAt State.splitsTo State.mergesAt
  cases s.around b <;> simp

/-- What lies around an aligned block, for a tree as it should be. -/
theorem State.around_facts {s : State} (hs : s.Invariant) {b a : Block} {v : Tree}
    (hb : b.Aligned) (h : s.around b = some (a, v)) :
    a.order ≤ s.config.maxOrder ∧ 2 ^ a.order ∣ a.offset ∧ Tree.Within 0 a.offset a.order b ∧
      v.WellFormed s.minOrder a.order ∧ (a.order = b.order ∨ v = .free ∨ v = .live) ∧
      ∀ x ∈ v.freeBlocks a.offset a.order, x ∈ s.free := by
  obtain ⟨p, hp, hi, he⟩ := State.around_some h
  obtain ⟨hw, hd⟩ := hs.root hp
  obtain ⟨g1, g2, g3, g4, -, g6, -⟩ := Tree.around_spec p.2 hw hd (within_of_inside hb hi) he
  exact ⟨Nat.le_trans g1.2.2.2.2 (Config.le_maxOrder (List.mem_map_of_mem hp)), g1.2.2.1, g2, g3, g4,
    fun x hx => mem_free.mpr ⟨p, hp, g6 x hx⟩⟩

/-- A block that a split leads to needs no merge. -/
theorem splits_or_merges {s : State} (hs : s.Invariant) {b : Block} (hb : b.Aligned) :
    s.splitsTo b = 0 ∨ s.mergesAt b = 0 := by
  unfold State.splitsTo State.mergesAt
  cases h : s.around b with
  | none => exact .inl rfl
  | some x =>
    obtain ⟨-, -, -, -, h | h | h, -⟩ := State.around_facts hs (a := x.1) (v := x.2) hb h
    · exact .inl (by dsimp only; omega)
    · right; dsimp only; rw [h]; rfl
    · right; dsimp only; rw [h]; rfl

/-- Splits go down from the largest root at most. -/
theorem splitsTo_le {s : State} (hs : s.Invariant) {b : Block} (hb : b.Aligned) :
    s.splitsTo b ≤ s.config.maxOrder - b.order := by
  unfold State.splitsTo
  cases h : s.around b with
  | none => exact Nat.zero_le _
  | some x =>
    have := (State.around_facts hs (a := x.1) (v := x.2) hb h).1
    dsimp only; omega

/-- What a step towards `b` is, and what it leaves to do. -/
theorem stepAt_cases {s s' : State} (hs : s.Invariant) {b : Block} {step : Step}
    (h : stepAt s b = .ok step) (hc : commit s step = .ok s') :
    (step = .take b ∧ s.splitsTo b = 0 ∧ s.mergesAt b = 0) ∨
    (∃ a, step = .split a ∧ b.Inside a ∧ s.splitsTo b = s'.splitsTo b + 1 ∧
      s.mergesAt b = 0 ∧ s'.mergesAt b = 0) ∨
    ∃ p, step = .merge p ∧ p.Inside b ∧ s.splitsTo b = 0 ∧ s'.splitsTo b = 0 ∧
      s.mergesAt b = s'.mergesAt b + 1 := by
  obtain ⟨⟨hb, -, -⟩, hmin⟩ := (stepAt_isOk_iff hs b).mp ⟨_, h⟩
  obtain ⟨t, ht, hst⟩ := stepAt_progress hs h
  rw [hc] at ht; cases ht
  have e := s.stepsAt_eq b
  have e' := s'.stepsAt_eq b
  have d := splits_or_merges hs hb
  rcases hst with ⟨rfl, h1, h2⟩ | ⟨hk, -, h1, h2⟩
  · exact .inl ⟨rfl, by omega, h1⟩
  · right
    -- where the step is
    have hin : (∀ a, step = .split a → b.Inside a) ∧ ∀ p, step = .merge p → p.Inside b := by
      unfold stepAt at h
      rw [ite_eq_left ⟨hb, hmin⟩] at h
      cases hx : s.around b with
      | none => rw [hx] at h; cases h
      | some x =>
        obtain ⟨a, v⟩ := x
        obtain ⟨-, gd, g2, g3, g4, -⟩ := State.around_facts hs hb hx
        rw [hx] at h
        have hba : b.Inside a := by
          unfold Tree.Within at g2
          simp only [Block.Inside, Block.stop, Block.size]; omega
        cases v with
        | free =>
          simp only [Except.ok.injEq] at h
          subst h
          constructor
          · intro c e; split at e <;> cases e; exact hba
          · intro c e; split at e <;> cases e
        | live => simp [Tree.isFree] at h
        | node l u =>
          simp only at h
          split at h
          case isFalse => cases h
          rename_i hf
          have ho : a.order = b.order := by simpa using g4
          obtain ⟨q, _, i1, i2, -⟩ :=
            Tree.firstMerge_progress _ g3 gd hf (by simp [Tree.nodes])
          rw [i1] at h
          simp only [Except.ok.injEq] at h
          subst h
          refine ⟨fun _ e => (by cases e), fun p e => ?_⟩
          cases e
          unfold Tree.Within at g2 i2
          rw [ho] at g2 i2
          simp only [Block.Inside, Block.stop, Block.size]; omega
    rcases hk with hk | ⟨a, rfl⟩
    · cases step with
      | merge p =>
        simp [merges, Step.isMerge] at h2
        exact .inr ⟨p, rfl, hin.2 p rfl, by omega, by omega, h2⟩
      | take _ | split _ | release _ => cases hk
    · simp [merges, Step.isMerge] at h2
      exact .inl ⟨a, rfl, hin.1 a rfl, by omega, by omega, by omega⟩

/-- Whatever the kernel answers, the loop towards `b` asks for no more splits and merges than
are left. -/
theorem driveAt_counts {κ : Type} (call : κ → Step → κ × Bool) (b : Block) :
    ∀ {fuel : Nat} {x : κ} {s : State}, s.Invariant →
    (driveAt call b fuel x s).trace.countP (·.isSplit) ≤ s.splitsTo b ∧
      merges (driveAt call b fuel x s).trace ≤ s.mergesAt b := by
  intro fuel
  have e1 : ∀ c, (Step.take c).isSplit = false ∧ (Step.take c).isMerge = false ∧
      (Step.split c).isSplit = true ∧ (Step.split c).isMerge = false ∧
      (Step.merge c).isSplit = false ∧ (Step.merge c).isMerge = true :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  induction fuel with
  | zero => intro x s _; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ fuel ih =>
    intro x s hs
    unfold driveAt
    rcases hp : stepAt s b with r | step
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · obtain ⟨s', hc, -⟩ := stepAt_progress hs hp
      obtain ⟨h1, h2⟩ := ih (x := (call x step).1) (commit_spec hs hc).1
      have h3 := stepAt_cases hs hp hc
      rcases hk : call x step with ⟨x', _ | _⟩
      · rcases h3 with ⟨rfl, h3, h4⟩ | ⟨a, rfl, -, h3, h4, h5⟩ | ⟨a, rfl, -, h3, h4, h5⟩ <;>
          simp [hk, merges, e1] <;> omega
      · rw [hk] at h1 h2
        dsimp only at h1
        simp only [merges] at h2 ⊢
        rcases h3 with ⟨rfl, h3, h4⟩ | ⟨a, rfl, -, h3, h4, h5⟩ | ⟨a, rfl, -, h3, h4, h5⟩ <;>
          simp [hk, hc, e1] <;> omega

/-- For any kernel, one loop towards a block makes at most `maxOrder - b.order` splits, and
never both a split and a merge. -/
theorem driveAt_splits {κ : Type} (call : κ → Step → κ × Bool) (b : Block) (fuel : Nat) (x : κ)
    {s : State} (hs : s.Invariant) :
    (driveAt call b fuel x s).trace.countP (·.isSplit) ≤ s.config.maxOrder - b.order ∧
      ((driveAt call b fuel x s).trace.countP (·.isSplit) = 0 ∨
        merges (driveAt call b fuel x s).trace = 0) := by
  obtain ⟨h1, h2⟩ := driveAt_counts call b (fuel := fuel) (x := x) hs
  by_cases hb : b.Aligned
  · have := splitsTo_le hs hb
    have := splits_or_merges hs hb
    omega
  · have e : ∀ r, stepAt s b = .ok r → False := fun r h =>
      hb ((stepAt_isOk_iff hs b).mp ⟨r, h⟩).1.1
    cases fuel with
    | zero => exact ⟨Nat.zero_le _, .inl rfl⟩
    | succ n =>
      cases h : stepAt s b with
      | ok r => exact (e r h).elim
      | error r => simp only [driveAt, h]; exact ⟨Nat.zero_le _, .inl rfl⟩

/-! ## A loop that keeps to one block -/

/-- `next` is led to one block: `Towards s k b` says that it is `b` that the steps for order
`k` lead to from `s`. The steps are those towards `b`, and after each of them but the take it
is still `b`. It refuses when `plan` does. -/
structure Steady (next : State → Nat → Except Refusal Step)
    (Towards : State → Nat → Block → Prop) : Prop where
  /-- Every step leads to some block. -/
  leads : ∀ {s : State} {k : Nat} {step : Step}, s.Invariant → next s k = .ok step →
    ∃ b, Towards s k b
  /-- That block can be had, and the step is the one towards it. -/
  step : ∀ {s : State} {k : Nat} {b : Block}, s.Invariant → Towards s k b →
    b.order = k ∧ (∃ step, stepAt s b = .ok step) ∧ next s k = stepAt s b
  /-- It stays that block. -/
  stays : ∀ {s s' : State} {k : Nat} {b : Block} {step : Step}, s.Invariant → Towards s k b →
    stepAt s b = .ok step → commit s step = .ok s' → (∀ c, step ≠ .take c) → Towards s' k b
  /-- It refuses when `plan` does. -/
  refuses : ∀ {s : State} {k : Nat} {r : Refusal}, s.Invariant → next s k = .error r →
    plan s k = .error r
  /-- Where a free block is large enough, the step is `plan`'s. -/
  agrees : ∀ {s : State} {k : Nat} {f : Block}, s.Invariant → bestFit k s.free = some f →
    next s k = plan s k

/-- Such a loop is the loop towards that block. -/
theorem Steady.driveBy_eq {next : State → Nat → Except Refusal Step}
    {Towards : State → Nat → Block → Prop} (hn : Steady next Towards) {κ : Type}
    (call : κ → Step → κ × Bool) {k : Nat} {b : Block} : ∀ {fuel : Nat} {x : κ} {s : State},
    s.Invariant → Towards s k b → driveBy next call k fuel x s = driveAt call b fuel x s := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro x s hs ht
    obtain ⟨-, ⟨step, h1⟩, h2⟩ := hn.step hs ht
    obtain ⟨s', hc, -⟩ := stepAt_progress hs h1
    have h3 := hn.stays hs ht h1 hc
    simp only [driveBy, driveAt, h2, h1, hc]
    rcases call x step with ⟨x', _ | _⟩
    · rfl
    · cases step with
      | take c => rfl
      | split c | merge c | release c =>
        have := ih (x := x') (commit_spec hs hc).1 (h3 (by simp))
        simp only [this]

/-- `drive` is the loop with `plan`. -/
theorem drive_eq_driveBy {κ : Type} (call : κ → Step → κ × Bool) (k : Nat) :
    ∀ (fuel : Nat) (x : κ) (s : State), drive call k fuel x s = driveBy plan call k fuel x s := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro x s
    simp only [drive, driveBy, ih]
    rcases plan s k with _ | step
    · rfl
    · dsimp only
      rcases call x step with ⟨x', _ | _⟩
      · rfl
      · dsimp only
        rcases commit s step with _ | s'
        · rfl
        · cases step <;> rfl

/-! ## A merge elsewhere -/

namespace Tree

/-- Changing a block that shares nothing with `c` leaves what is around `c`. -/
theorem around_apart {m : Nat} {p c : Block} {g : Tree → Option Tree} (hpc : p.Disjoint c)
    (t : Tree) : ∀ {base o : Nat} {t' : Tree}, t.WellFormed m o → 2 ^ o ∣ base →
    Within 0 base o c → Within 0 base o p → t.update p g base o = some t' →
    t'.around c base o = t.around c base o := by
  have hs := c.size_pos
  have hs' := p.size_pos
  have self : ∀ {base o : Nat} {q : Block}, Within 0 base o q → ¬ (base = p.offset ∧ o = p.order ∧ q = c) := by
    rintro base o q h ⟨rfl, rfl, rfl⟩
    unfold Within at h
    simp only [Block.Disjoint, Block.stop, Block.size] at *; omega
  induction t with
  | free | live =>
    intro base o t' _ _ hc _ h
    unfold update at h
    split at h
    · rename_i he; exact absurd ⟨he.1, he.2, rfl⟩ (self hc)
    · cases h
  | node l u ihl ihu =>
    intro base o t' ⟨h0, hl, hu⟩ hd hc hp h
    unfold update at h
    split at h
    · rename_i he; exact absurd ⟨he.1, he.2, rfl⟩ (self hc)
    rename_i hne
    have ho : ¬ o = c.order := by
      intro e
      unfold Within at hc hp
      simp only [Block.Disjoint, Block.stop, Block.size, e] at *; omega
    have hop : p.order < o := by
      unfold Within at hp
      have := two_pow_pred (o := o) (by omega)
      rcases Nat.lt_or_ge p.order o with h | h
      · exact h
      · have e : p.order = o := by omega
        rw [e] at hp
        exact absurd ⟨by omega, e.symm⟩ hne
    dsimp only at h
    have hc' := half_of hd hc (by have := hc.2.2.2.2; omega)
    have hp' := half_of hd hp hop
    split at h <;> rename_i hlt
    · obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      have hp' := (hp'.resolve_right (fun x => x.1 hlt)).2
      rcases hc' with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [around_lower ho h2, around_lower ho h2, ihl hl (two_pow_dvd_pred hd) h3 hp' h1]
      · rw [around_upper ho h2, around_upper ho h2]
    · obtain ⟨u', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      have hp' := (hp'.resolve_left (fun x => hlt x.1)).2
      rcases hc' with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [around_lower ho h2, around_lower ho h2]
      · rw [around_upper ho h2, around_upper ho h2, ihu hu (dvd_upper hd) h3 hp' h1]

end Tree

/-- A step elsewhere leaves what is around `c`. -/
theorem commit_apart {s s' : State} (hs : s.Invariant) {step : Step}
    (hc : commit s step = .ok s') {c : Block} (ha : c.Aligned)
    (ht : step.target.Aligned) (hd : step.target.Disjoint c) : s'.around c = s.around c := by
  obtain ⟨hs', hcfg, -⟩ := commit_spec hs hc
  by_cases hr : ∃ p ∈ s.roots, c.Inside p.1
  · obtain ⟨p, hp, hi⟩ := hr
    rw [State.around_eq hs hp hi]
    unfold commit at hc
    split at hc
    case h_2 => cases hc
    rename_i roots hu
    cases hc
    have key : ∀ {rs rs' : List (Block × Tree)},
        updateRoots step.target (step.apply s.minOrder) rs = some rs' → p ∈ rs →
        ∃ t', (p.1, t') ∈ rs' ∧
          (t' = p.2 ∨ p.2.update step.target (step.apply s.minOrder) p.1.offset p.1.order
            = some t') := by
      intro rs
      induction rs with
      | nil => intro _ _ h; cases h
      | cons q rest ih =>
        intro rs' h hq
        unfold updateRoots at h
        split at h
        · rename_i t' ht
          cases h
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨t', List.mem_cons_self .., .inr ht⟩
          · exact ⟨p.2, List.mem_cons_of_mem _ hq, .inl rfl⟩
        · obtain ⟨rs₁, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨p.2, List.mem_cons_self .., .inl rfl⟩
          · obtain ⟨t', h2, h3⟩ := ih h₁ hq
            exact ⟨t', List.mem_cons_of_mem _ h2, h3⟩
    obtain ⟨t', h2, h3⟩ := key hu hp
    rw [State.around_eq hs' h2 hi]
    rcases h3 with rfl | h3
    · rfl
    · obtain ⟨hw, hdv⟩ := hs.root hp
      rw [Tree.around_apart hd p.2 hw hdv (within_of_inside ha hi)
        (within_of_inside ht (Tree.update_inside p.2 hw h3)) h3]
  · have no : ∀ {t : State}, t.config = s.config → t.around c = none := by
      intro t ht
      cases hx : t.around c with
      | none => rfl
      | some x =>
        obtain ⟨p, hp, hi, -⟩ := State.around_some hx
        have : p.1 ∈ s.config.roots := ht ▸ List.mem_map_of_mem hp
        obtain ⟨q, hq, he⟩ := List.mem_map.mp this
        exact absurd ⟨q, hq, he ▸ hi⟩ hr
    rw [no hcfg, no rfl]

/-! ## `plan` keeps to one block -/

namespace Tree

/-- The region that `region` finds is what is around its block. -/
theorem around_region {m k : Nat} (t : Tree) : ∀ {base o : Nat} {r : Block} {v : Tree},
    t.WellFormed m o → 2 ^ o ∣ base → t.region k base o = some (r, v) →
    t.around r base o = (r, v) := by
  have top : ∀ (t : Tree) {base o : Nat} {r : Block} {v : Tree}, o = k →
      t.region k base o = some (r, v) → t.around r base o = (r, v) := by
    intro t base o r v hk h
    unfold region at h
    rw [ite_eq_left hk] at h
    split at h
    · cases h; exact around_self _ _
    · cases h
  induction t with
  | free | live =>
    intro base o r v _ _ h
    by_cases hk : o = k
    · exact top _ hk h
    · simp [region, hk] at h
  | node l u ihl ihu =>
    intro base o r v ⟨h0, hl, hu⟩ hd h
    by_cases hk : o = k
    · exact top _ hk h
    · unfold region at h
      rw [ite_eq_right hk] at h
      simp only [Option.or_eq_some_iff] at h
      have hz := r.size_pos
      rcases h with h | ⟨-, h⟩
      · obtain ⟨h1, h2, -⟩ := region_spec l hl (two_pow_dvd_pred hd) h
        have h3 := h2
        unfold Within at h3
        simp only [Block.size] at hz
        rw [around_lower (by omega) (by omega)]
        exact ihl hl (two_pow_dvd_pred hd) h
      · obtain ⟨h1, h2, -⟩ := region_spec u hu (dvd_upper hd) h
        have h3 := h2
        unfold Within at h3
        rw [around_upper (by omega) (by omega)]
        exact ihu hu (dvd_upper hd) h

end Tree

/-- What is around the lowest region is that region. -/
theorem State.around_region {s : State} (hs : s.Invariant) {k : Nat} {r : Block} {v : Tree}
    (h : s.region k = some (r, v)) : s.around r = some (r, v) := by
  obtain ⟨p, hp, h1⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hw, hd⟩ := hs.root hp
  obtain ⟨-, h2, -⟩ := Tree.region_spec p.2 hw hd h1
  rw [State.around_eq hs hp, Tree.around_region p.2 hw hd h1]
  unfold Tree.Within at h2
  simp only [Block.Inside, Block.stop, Block.size]; omega

/-- Towards the first part of the block that `bestFit` finds, the step is `plan`'s. -/
theorem stepAt_bestFit {s : State} (hs : s.Invariant) {k : Nat} {f : Block}
    (hk : s.minOrder ≤ k) (h : bestFit k s.free = some f) :
    stepAt s ⟨f.offset, k⟩ = plan s k ∧
      plan s k = .ok (if f.order = k then .take f else .split f) := by
  obtain ⟨h1, h2, -⟩ := bestFit_some h
  obtain ⟨h3, h4⟩ := first_part hs h1 h2
  have hx := around_free_block hs h1 h3 h4
  have hp : plan s k = .ok (if f.order = k then .take f else .split f) := by
    unfold plan; rw [ite_eq_right (by omega), h]
  refine ⟨?_, hp⟩
  rw [hp]; unfold stepAt
  rw [ite_eq_left ⟨h3, hk⟩, hx]

/-- After a split of the block that `bestFit` finds, it finds the lower half. -/
theorem bestFit_split {s s' : State} (hs : s.Invariant) {k : Nat} {f : Block}
    (h : bestFit k s.free = some f) (hk : k < f.order) (hc : commit s (.split f) = .ok s') :
    bestFit k s'.free = some f.lower := by
  obtain ⟨hs', -, -, -, rest, h1, h2⟩ := commit_spec hs hc
  obtain ⟨-, -, h3⟩ := bestFit_some h
  have hl : f.lower ∈ s'.free := h2.symm.subset (List.mem_cons_self ..)
  have hlo : f.lower.order = f.order - 1 := rfl
  cases hb : bestFit k s'.free with
  | none => exact absurd (by omega) (bestFit_none.mp hb _ hl)
  | some g =>
    obtain ⟨g1, g2, g3⟩ := bestFit_some hb
    have g4 := g3 _ hl (by omega)
    have g5 := bestFit_lowest (free_pairwise hs') hb _ hl
    rcases List.mem_cons.mp (h2.subset g1) with rfl | hg
    · rfl
    · rcases List.mem_cons.mp hg with rfl | hg
      · have := g5 rfl
        have := Nat.two_pow_pos (f.order - 1)
        simp only [Block.upper, Block.lower] at *; omega
      · have := h3 g (h1.symm.subset (List.mem_cons_of_mem _ hg)) g2
        omega

/-- After a merge inside `b`, when no free block was large enough, either `b` is the one that
is, or there is still none. -/
theorem bestFit_merge {s s' : State} (hs : s.Invariant) {b p : Block}
    (h : bestFit b.order s.free = none) (hp : p.Inside b) (hc : commit s (.merge p) = .ok s') :
    (p = b ∧ bestFit b.order s'.free = some b) ∨
      (p.order < b.order ∧ bestFit b.order s'.free = none) := by
  obtain ⟨hs', -, -, -, rest, h1, h2⟩ := commit_spec hs hc
  have hn := bestFit_none.mp h
  have hr : ∀ c ∈ rest, ¬ b.order ≤ c.order := fun c hc =>
    hn c (h1.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
  rcases Nat.lt_or_ge p.order b.order with ho | ho
  · refine .inr ⟨ho, bestFit_none.mpr fun c hc => ?_⟩
    rcases List.mem_cons.mp (h2.subset hc) with rfl | hc
    · omega
    · exact hr c hc
  · have hle := Block.Inside.order_le hp
    have e : p = b := by
      have e : p.order = b.order := by omega
      obtain ⟨g1, g2⟩ := hp
      simp only [Block.stop, Block.size, e] at g2
      cases p; cases b; simp only at *; subst e; congr; omega
    subst e
    refine .inl ⟨rfl, ?_⟩
    cases hb : bestFit p.order s'.free with
    | none => exact absurd (Nat.le_refl _) (bestFit_none.mp hb _ (h2.symm.subset (List.mem_cons_self ..)))
    | some g =>
      obtain ⟨g1, g2, -⟩ := bestFit_some hb
      rcases List.mem_cons.mp (h2.subset g1) with rfl | hg
      · rfl
      · exact absurd g2 (hr g hg)

/-- The block that `plan` leads to for order `k`: the first part of the block that `bestFit`
finds, or the lowest that can be merged. -/
noncomputable def PlanTowards (s : State) (k : Nat) (b : Block) : Prop :=
  s.Available b ∧ s.minOrder ≤ k ∧ b.order = k ∧
    ((∃ f, bestFit k s.free = some f ∧ b = ⟨f.offset, k⟩) ∨
      (bestFit k s.free = none ∧ ∀ c : Block, c.order = k → s.Available c → b.offset ≤ c.offset))

/-- `plan` keeps to one block. -/
theorem plan_steady : Steady plan PlanTowards where
  refuses _ h := h
  agrees _ _ := rfl
  leads {s k step} hs h := by
    have hk : s.minOrder ≤ k := by
      rcases Nat.lt_or_ge k s.minOrder with h' | h'
      · simp [plan, h'] at h
      · exact h'
    cases hb : bestFit k s.free with
    | some f =>
      have e := (stepAt_bestFit hs hk hb).1
      exact ⟨⟨f.offset, k⟩, ((stepAt_isOk_iff hs _).mp ⟨step, e.trans h⟩).1, hk, rfl,
        .inl ⟨f, hb, rfl⟩⟩
    | none =>
      have hr : ∃ x, s.region k = some x := by
        cases hx : s.region k with
        | none => simp [plan, hb, hx, Nat.not_lt.mpr hk] at h
        | some x => exact ⟨x, rfl⟩
      obtain ⟨⟨r, v⟩, hr⟩ := hr
      obtain ⟨rfl, -, -, h4⟩ := State.region_some hs hr
      exact ⟨r, h4, hk, rfl, .inr ⟨hb, fun c hc ha =>
        State.region_lowest hs (hc ▸ hb) (hc ▸ hr) ha⟩⟩
  step {s k b} hs := by
    rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h3, (stepAt_isOk_iff hs b).mpr ⟨h1, by omega⟩, ?_⟩
    rcases h4 with ⟨f, h4, rfl⟩ | ⟨h4, h5⟩
    · exact (stepAt_bestFit hs h2 h4).1.symm
    · subst h3
      have hr : ∃ x, s.region b.order = some x := by
        have := (found_iff_available hs b.order).mpr ⟨b, rfl, h1⟩
        rw [h4] at this
        exact Option.isSome_iff_exists.mp (this.resolve_left (by simp))
      obtain ⟨⟨r, v⟩, hr⟩ := hr
      obtain ⟨g1, g2, g3, g4⟩ := State.region_some hs hr
      have e : r = b := by
        have := h5 r g1 g4
        have := State.region_lowest hs h4 hr h1
        cases r; cases b; simp only at *; subst g1; congr; omega
      subst e
      have hx := State.around_region hs hr
      unfold plan stepAt
      rw [ite_eq_right (by omega), h4, hr, ite_eq_left ⟨h1.1, h2⟩, hx]
      cases v with
      | free =>
        have : r ∈ s.free := (State.around_facts hs h1.1 hx).2.2.2.2.2 r (by simp [Tree.freeBlocks])
        exact absurd (Nat.le_refl _) (bestFit_none.mp h4 r this)
      | live => simp [Tree.isFree] at g2
      | node l u =>
        obtain ⟨q, _, i, -⟩ := Tree.firstMerge_progress _ g3 (Nat.dvd_of_mod_eq_zero h1.1) g2
          (by simp [Tree.nodes])
        simp only [g2, ite_true, Option.bind_some, i]
  stays {s s' k b step} hs := by
    rintro ⟨h1, h2, rfl, h4⟩ hst hc hno
    obtain ⟨hs', hcfg, -⟩ := commit_spec hs hc
    have hm : s'.minOrder = s.minOrder := congrArg Config.minOrder hcfg
    obtain ⟨t, ht, h5⟩ := stepAt_progress hs hst
    rw [hc] at ht; cases ht
    have hlive : s'.live = s.live := by
      rcases h5 with ⟨rfl, -⟩ | ⟨-, h5, -⟩
      · exact absurd rfl (hno b)
      · exact h5
    have hav := available_congr hcfg hlive
    refine ⟨(hav b).mpr h1, by omega, rfl, ?_⟩
    rcases h4 with ⟨f, h4, hf⟩ | ⟨h4, h6⟩
    · obtain ⟨-, i2, -⟩ := bestFit_some h4
      have e := stepAt_bestFit hs h2 h4
      rw [← hf, hst, e.2] at e
      have e := e.1
      split at e <;> cases e
      · exact absurd rfl (hno f)
      · exact .inl ⟨f.lower, bestFit_split hs h4 (by omega) hc, hf⟩
    · rcases stepAt_cases hs hst hc with ⟨rfl, -⟩ | ⟨a, rfl, h7, -⟩ | ⟨p, rfl, h7, -⟩
      · exact absurd rfl (hno b)
      · have := ((split_accepts_iff hs a).mp ⟨_, hc⟩).1
        exact absurd (Block.Inside.order_le h7) (bestFit_none.mp h4 a this)
      · rcases bestFit_merge hs h4 h7 hc with ⟨rfl, h8⟩ | ⟨-, h8⟩
        · exact .inl ⟨p, h8, rfl⟩
        · exact .inr ⟨h8, fun c hc ha => h6 c hc ((hav c).mp ha)⟩

/-! ## `cheapest` keeps to one block -/

/-- Where `cheapest` needs no merge, a free block is large enough. -/
theorem cheapest_zero {s : State} (hs : s.Invariant) {k : Nat} {b : Block}
    (h : cheapest s k = .ok (b, 0)) : ∃ f, bestFit k s.free = some f ∧ b = ⟨f.offset, k⟩ := by
  unfold cheapest at h
  split at h
  · cases h
  cases hb : bestFit k s.free with
  | some f => rw [hb] at h; cases h; exact ⟨f, rfl, rfl⟩
  | none =>
    exfalso
    rw [hb] at h
    dsimp only at h
    cases hx : (s.freeable k).foldl fewer none with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      simp only [Except.ok.injEq] at h
      subst h
      have hm := (((foldl_fewer (s.freeable k) none).1 _ hx).1).resolve_left (by simp)
      obtain ⟨rfl, g2, v, g3, g4, g5⟩ := (mem_freeable hs).mp hm
      have hv : v = .free := by
        cases v with
        | free => rfl
        | live => simp [Tree.isFree] at g4
        | node l u => simp [Tree.nodes] at g5
      subst hv
      have := (State.around_facts hs g2 g3).2.2.2.2.2 b (by simp [Tree.freeBlocks])
      exact absurd (Nat.le_refl _) (bestFit_none.mp hb b this)

/-- Where a free block is large enough, `cheapest` names its first part. -/
theorem cheapest_bestFit {s : State} {k : Nat} {f : Block} (hk : s.minOrder ≤ k)
    (h : bestFit k s.free = some f) : cheapest s k = .ok (⟨f.offset, k⟩, 0) := by
  unfold cheapest; rw [ite_eq_right (by omega), h]

/-- Where no merge is needed, the step towards the cheapest block is the one that `plan`
names. -/
theorem cheapest_plan {s : State} (hs : s.Invariant) {k : Nat} {b : Block}
    (h : cheapest s k = .ok (b, 0)) : stepAt s b = plan s k := by
  have hk := cheapest_spec hs k
  rw [h] at hk
  obtain ⟨f, h1, rfl⟩ := cheapest_zero hs h
  exact (stepAt_bestFit hs hk.1 h1).1

/-- After a step towards the cheapest block that is not the take, it is still the cheapest,
and needs one merge less if it needed any. -/
theorem cheapest_stays {s s' : State} (hs : s.Invariant) {k n : Nat} {b : Block} {step : Step}
    (h : cheapest s k = .ok (b, n)) (hst : stepAt s b = .ok step)
    (hc : commit s step = .ok s') (hno : ∀ c, step ≠ .take c) :
    cheapest s' k = .ok (b, n - 1) := by
  have hspec := cheapest_spec hs k
  rw [h] at hspec
  obtain ⟨h1, rfl, h3, h4, h5⟩ := hspec
  obtain ⟨hs', hcfg, -⟩ := commit_spec hs hc
  have hm : s'.minOrder = s.minOrder := congrArg Config.minOrder hcfg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- a split
    obtain ⟨f, g1, hf⟩ := cheapest_zero hs h
    have e := stepAt_bestFit hs h1 g1
    rw [← hf, hst, e.2] at e
    have e := e.1
    obtain ⟨-, i2, -⟩ := bestFit_some g1
    split at e <;> cases e
    · exact absurd rfl (hno f)
    · rw [cheapest_bestFit (by omega) (bestFit_split hs g1 (by omega) hc), hf]; rfl
  · -- a merge
    have hb : bestFit b.order s.free = none := by
      cases hb : bestFit b.order s.free with
      | none => rfl
      | some f =>
        rw [cheapest_bestFit h1 hb] at h
        have := (Prod.mk.inj (Except.ok.inj h)).2
        omega
    rcases stepAt_cases hs hst hc with ⟨rfl, -⟩ | ⟨a, rfl, h7, -, h8, -⟩ | ⟨p, rfl, h7, -, -, h8⟩
    · exact absurd rfl (hno b)
    · omega
    have h9 : s'.mergesAt b = n - 1 := by omega
    obtain ⟨t, ht, h10⟩ := stepAt_progress hs hst
    rw [hc] at ht; cases ht
    have hlive : s'.live = s.live := by
      rcases h10 with ⟨h10, -⟩ | ⟨-, h10, -⟩
      · cases h10
      · exact h10
    have hav := available_congr hcfg hlive
    have hpa : p.Aligned := by
      obtain ⟨-, -, -, -, rest, -, g⟩ := commit_spec hs hc
      exact (free_geometry hs' (g.symm.subset (List.mem_cons_self ..))).1
    have hspec' := cheapest_spec hs' b.order
    cases hx : cheapest s' b.order with
    | error r =>
      rw [hx] at hspec'
      rcases (plan_refuses_iff hs' _ r).mp hspec' with ⟨g, -⟩ | ⟨-, g, -⟩
      · omega
      · exact absurd ⟨b, rfl, (hav b).mpr h3⟩ g
    | ok x =>
      obtain ⟨c, m⟩ := x
      rw [hx] at hspec'
      obtain ⟨-, g2, g3, g4, g5⟩ := hspec'
      have g6 := g5 b rfl ((hav b).mpr h3)
      have e : c = b := by
        rcases Block.inside_or_disjoint h3.1 g3.1 (Nat.le_of_eq g2.symm) with i | i
        · obtain ⟨i1, i2⟩ := i
          simp only [Block.stop, Block.size, g2] at i2
          cases c; cases b; simp only at *; subst g2; congr; omega
        · exfalso
          have h11 := commit_apart hs hc g3.1 (by exact hpa) (Block.Disjoint.mono h7 i)
          have h12 := h5 c g2 ((hav c).mp g3)
          simp only [State.mergesAt, h11] at g4 h12
          omega
      subst e
      rw [← g4, h9]

/-- The caller's loop with `planCheapest` keeps to the block that `cheapest` names. -/
theorem planCheapest_steady :
    Steady planCheapest fun s k b => ∃ n, cheapest s k = .ok (b, n) where
  leads {s k step} hs h := by
    unfold planCheapest at h
    cases hx : cheapest s k with
    | error r => rw [hx] at h; cases h
    | ok x => exact ⟨x.1, x.2, rfl⟩
  step {s k b} hs := by
    rintro ⟨n, h⟩
    have hs' := cheapest_spec hs k
    rw [h] at hs'
    exact ⟨hs'.2.1, (stepAt_isOk_iff hs b).mpr ⟨hs'.2.2.1, by omega⟩, by simp [planCheapest, h]⟩
  stays hs := by
    rintro ⟨n, h⟩ h1 h2 h3
    exact ⟨_, cheapest_stays hs h h1 h2 h3⟩
  refuses {s k r} hs h := by
    unfold planCheapest at h
    cases hx : cheapest s k with
    | error r' => rw [hx] at h; cases h; exact (cheapest_refuses_iff hs k r).mp hx
    | ok x =>
      rw [hx] at h
      have hs' := cheapest_spec hs k
      rw [hx] at hs'
      obtain ⟨st, e⟩ := (stepAt_isOk_iff hs x.1).mpr ⟨hs'.2.2.1, by omega⟩
      dsimp only at h; rw [e] at h; cases h
  agrees {s k f} hs h := by
    unfold planCheapest
    rcases Nat.lt_or_ge k s.minOrder with hk | hk
    · simp [cheapest, plan, hk]
    · rw [cheapest_bestFit hk h]; exact (stepAt_bestFit hs hk h).1

/-! ## A list of demands, with either loop -/

/-- After a yes from `fits`, each largest demand in turn can be driven with any steady loop,
as in `fits_drive`. -/
theorem Steady.fits_drive {next : State → Nat → Except Refusal Step}
    {Towards : State → Nat → Block → Prop} (hn : Steady next Towards) {κ : Type}
    (call : κ → Step → κ × Bool) (x : κ) {s : State}
    (hs : s.Invariant) {d : Demand} {rest : List Demand} (hd : ∀ e ∈ rest, e.order ≤ d.order)
    (h : fits s (d :: rest) = .ok ()) :
    let r := driveBy next call d.order (s.config.stepBound d.order) x s
    r.state.Invariant ∧
      ((∃ b, r.result = .ok b ∧ b.order = d.order ∧ r.state.live.Perm (b :: s.live) ∧
          fits r.state rest = .ok ()) ∨
        ∃ step, r.result = .error (.failed step) ∧ r.state.live = s.live ∧
          fits r.state (d :: rest) = .ok ()) := by
  have hav := fits_available hs (List.mem_cons_self ..) h
  cases hp : next s d.order with
  | error e =>
    exfalso
    rcases (plan_refuses_iff hs d.order e).mp (hn.refuses hs hp) with ⟨h', -⟩ | ⟨-, h', -⟩
    · omega
    · exact h' hav.2
  | ok step =>
    obtain ⟨b, hb⟩ := hn.leads hs hp
    obtain ⟨h1, ⟨st, h2⟩, -⟩ := hn.step hs hb
    have ha := ((stepAt_isOk_iff hs b).mp ⟨st, h2⟩).1
    have e := hn.driveBy_eq call (fuel := s.config.stepBound d.order) (x := x) hs hb
    dsimp only
    rw [e]
    obtain ⟨g1, g2, -, -, g4⟩ := driveAt_spec call b (x := x) hs (h1 ▸ stepsAt_lt hs ha.1)
    refine ⟨g1, ?_⟩
    rcases hr : (driveAt call b (s.config.stepBound d.order) x s).result with (e | st' | _) | c
    · rw [hr] at g4; rw [h2] at g4; cases g4.1
    · rw [hr] at g4
      exact .inr ⟨st', rfl, g4.2, by rw [fits_congr hs g1 g2 (by rw [g4.2])]; exact h⟩
    · rw [hr] at g4; exact g4.elim
    · rw [hr] at g4
      obtain ⟨rfl, -, hp, -⟩ := g4
      exact .inl ⟨c, rfl, h1, hp, fits_rest hs g1 g2 hd h h1 ha hp⟩

/-- After a yes from `splits`, a steady loop is `drive`. -/
theorem Steady.splits_eq {next : State → Nat → Except Refusal Step}
    {Towards : State → Nat → Block → Prop} (hn : Steady next Towards) {κ : Type}
    (call : κ → Step → κ × Bool) {d : Demand} {rest : List Demand} : ∀ {fuel : Nat} {x : κ}
    {s : State} {n : Nat}, s.Invariant → splits s (d :: rest) = .ok n →
    driveBy next call d.order fuel x s = drive call d.order fuel x s := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro x s n hs h
    have same : ∀ {step}, plan s d.order = .ok step → (∀ p, step ≠ .merge p) →
        next s d.order = .ok step := by
      intro step hp hm
      cases hb : bestFit d.order s.free with
      | some f => rw [hn.agrees hs hb, hp]
      | none =>
        exfalso
        unfold plan at hp
        split at hp
        · cases hp
        · rw [hb] at hp
          dsimp only at hp
          split at hp <;> cases hp
          exact hm _ rfl
    rcases splits_step hs h with ⟨b, s', hp, hc, -, -⟩ | ⟨b, s', m, hp, hc, -, h'⟩
    · simp only [driveBy, drive, hp, same hp (by simp), hc]
      rcases call x (.take b) with ⟨x', _ | _⟩ <;> rfl
    · simp only [driveBy, drive, hp, same hp (by simp), hc]
      rcases call x (.split b) with ⟨x', _ | _⟩
      · rfl
      · simp only [ih (x := x') (commit_spec hs hc).1 h']

/-- The tree and the kernel stay in step, as for `drive`, whoever names the steps. -/
theorem driveBy_simulates {κ : Type} (next : State → Nat → Except Refusal Step)
    (call : κ → Step → κ × Bool) (R : State → κ → Prop)
    (accepted : ∀ {s s' x x' step}, s.Invariant → R s x → commit s step = .ok s' →
      call x step = (x', true) → R s' x')
    (refused : ∀ {s x x' step}, s.Invariant → R s x → call x step = (x', false) → R s x')
    (fits : ∀ {s k step}, s.Invariant → next s k = .ok step → ∃ s', commit s step = .ok s')
    (k : Nat) : ∀ {fuel : Nat} {x : κ} {s : State}, s.Invariant → R s x →
    R (driveBy next call k fuel x s).state (driveBy next call k fuel x s).kernel := by
  intro fuel
  induction fuel with
  | zero => intro x s _ h; exact h
  | succ fuel ih =>
    intro x s hs h
    unfold driveBy
    rcases hp : next s k with r | step
    · exact h
    · obtain ⟨s', hc⟩ := fits hs hp
      rcases hk : call x step with ⟨x', _ | _⟩
      · simp only [hk]; exact refused hs h hk
      · have hR := accepted hs h hc hk
        have hrec := ih (commit_spec hs hc).1 hR
        simp only [hk, hc]
        cases step with
        | take b => exact hR
        | split b | merge b | release b => exact hrec

/-! ## The loop with `planCheapest` -/

/-- `planCheapest` refuses exactly when `plan` does, for the same reason. -/
theorem planCheapest_refuses_iff {s : State} (hs : s.Invariant) (k : Nat) (r : Refusal) :
    planCheapest s k = .error r ↔ plan s k = .error r := by
  refine ⟨planCheapest_steady.refuses hs, fun h => ?_⟩
  simp only [planCheapest, (cheapest_refuses_iff hs k r).mpr h]

/-- Asking again before every step is the loop towards the block that `cheapest` names at the
start. `cheapest_drive` says what that loop does. -/
theorem driveCheapest_eq {κ : Type} (call : κ → Step → κ × Bool) (fuel : Nat) (x : κ)
    {s : State} (hs : s.Invariant) {k n : Nat} {b : Block} (h : cheapest s k = .ok (b, n)) :
    driveBy planCheapest call k fuel x s = driveAt call b fuel x s :=
  planCheapest_steady.driveBy_eq call hs ⟨n, h⟩

/-- `fits_drive` for the loop with `planCheapest`. -/
theorem fits_driveCheapest {κ : Type} (call : κ → Step → κ × Bool) (x : κ) {s : State}
    (hs : s.Invariant) {d : Demand} {rest : List Demand} (hd : ∀ e ∈ rest, e.order ≤ d.order)
    (h : fits s (d :: rest) = .ok ()) :
    let r := driveBy planCheapest call d.order (s.config.stepBound d.order) x s
    r.state.Invariant ∧
      ((∃ b, r.result = .ok b ∧ b.order = d.order ∧ r.state.live.Perm (b :: s.live) ∧
          fits r.state rest = .ok ()) ∨
        ∃ step, r.result = .error (.failed step) ∧ r.state.live = s.live ∧
          fits r.state (d :: rest) = .ok ()) :=
  planCheapest_steady.fits_drive call x hs hd h

/-- `splits_drive` for the loop with `planCheapest`. -/
theorem splits_driveCheapest {κ : Type} (call : κ → Step → κ × Bool) (x : κ) {s : State}
    (hs : s.Invariant) {d : Demand} {rest : List Demand} {n : Nat}
    (h : splits s (d :: rest) = .ok n) :
    let r := driveBy planCheapest call d.order (s.config.stepBound d.order) x s
    (∀ step ∈ r.trace, ∀ p, step ≠ .merge p) ∧ ∃ m, r.state.nodes + m = s.nodes + n ∧
      ((∃ b, r.result = .ok b ∧ b.order = d.order ∧ splits r.state rest = .ok m) ∨
        ∃ step, r.result = .error (.failed step) ∧ splits r.state (d :: rest) = .ok m) := by
  rw [planCheapest_steady.splits_eq call hs h]
  exact splits_drive call x hs h

/-- `drive_simulates` for the loop with `planCheapest`. -/
theorem driveCheapest_simulates {κ : Type} (call : κ → Step → κ × Bool) (R : State → κ → Prop)
    (accepted : ∀ {s s' x x' step}, s.Invariant → R s x → commit s step = .ok s' →
      call x step = (x', true) → R s' x')
    (refused : ∀ {s x x' step}, s.Invariant → R s x → call x step = (x', false) → R s x')
    (k : Nat) {fuel : Nat} {x : κ} {s : State} (hs : s.Invariant) (h : R s x) :
    R (driveBy planCheapest call k fuel x s).state
      (driveBy planCheapest call k fuel x s).kernel := by
  refine driveBy_simulates planCheapest call R accepted refused (fun hs hp => ?_) k hs h
  obtain ⟨b, hb⟩ := planCheapest_steady.leads hs hp
  obtain ⟨-, -, h1⟩ := planCheapest_steady.step hs hb
  obtain ⟨s', hc, -⟩ := stepAt_progress hs (h1.symm.trans hp)
  exact ⟨s', hc⟩

/-- For any kernel, one take with a steady loop makes at most `maxOrder - k` splits, and never
both a split and a merge. -/
theorem Steady.few_splits {next : State → Nat → Except Refusal Step}
    {Towards : State → Nat → Block → Prop} (hn : Steady next Towards) {κ : Type}
    (call : κ → Step → κ × Bool) (k fuel : Nat) (x : κ) {s : State} (hs : s.Invariant) :
    let d := driveBy next call k fuel x s
    d.trace.countP (·.isSplit) ≤ s.config.maxOrder - k ∧
      (d.trace.countP (·.isSplit) = 0 ∨ merges d.trace = 0) := by
  cases hp : next s k with
  | error e =>
    cases fuel with
    | zero => exact ⟨Nat.zero_le _, .inl rfl⟩
    | succ n => simp only [driveBy, hp]; exact ⟨Nat.zero_le _, .inl rfl⟩
  | ok step =>
    obtain ⟨b, hb⟩ := hn.leads hs hp
    dsimp only
    rw [hn.driveBy_eq call hs hb, ← (hn.step hs hb).1]
    exact driveAt_splits call b fuel x hs

/-- For any kernel, one take makes at most `maxOrder - k` splits, and never both a split and a
merge. -/
theorem drive_few_splits {κ : Type} (call : κ → Step → κ × Bool) (k fuel : Nat) (x : κ)
    {s : State} (hs : s.Invariant) :
    let d := drive call k fuel x s
    d.trace.countP (·.isSplit) ≤ s.config.maxOrder - k ∧
      (d.trace.countP (·.isSplit) = 0 ∨ merges d.trace = 0) := by
  rw [drive_eq_driveBy]
  exact plan_steady.few_splits call k fuel x hs

/-- The same for the loop with `planCheapest`. -/
theorem driveCheapest_few_splits {κ : Type} (call : κ → Step → κ × Bool) (k fuel : Nat) (x : κ)
    {s : State} (hs : s.Invariant) :
    let d := driveBy planCheapest call k fuel x s
    d.trace.countP (·.isSplit) ≤ s.config.maxOrder - k ∧
      (d.trace.countP (·.isSplit) = 0 ∨ merges d.trace = 0) :=
  planCheapest_steady.few_splits call k fuel x hs

end Cada.BlockTree
