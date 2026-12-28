-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Cheapest.Theorems
import Cada.BlockTree.MostSplits.Spec

/-!
# A number of splits that is always enough

`splitsLeft_le`: `mostSplits` is no less than what it takes. `mostSplits_drive`: whatever the
kernel answers, after each take what is left of the number is still enough for what is left
of the list, with `drive` and with the loop towards the cheapest block.

Two things are counted. Each free block of `2 ^ n` smallest blocks can be divided `2 ^ n - 1`
times, and a split uses up one of these. A take uses up as many as the merges before it gave
back, so the number never grows from one take to the next. And after a take, no free block is
larger than the largest one before.
-/

namespace Cada.BlockTree

/-! ## How often the free blocks can be divided -/

/-- How often the free blocks can be divided. -/
noncomputable def State.spare (s : State) : Nat :=
  (s.free.map fun b => 2 ^ (b.order - s.minOrder) - 1).sum

namespace Tree

/-- What is divided and what can be divided is at most what there is. -/
theorem nodes_spare {m : Nat} (t : Tree) : ∀ {base o : Nat}, t.WellFormed m o →
    t.nodes + ((t.freeBlocks base o).map fun b => 2 ^ (b.order - m) - 1).sum + 1 ≤ 2 ^ (o - m) := by
  induction t with
  | free => intro base o _; have := Nat.two_pow_pos (o - m); simp [nodes, freeBlocks]; omega
  | live => intro base o _; have := Nat.two_pow_pos (o - m); simp [nodes, freeBlocks]; omega
  | node l u ihl ihu =>
    intro base o ⟨ho, hl, hu⟩
    have h1 := ihl (base := base) hl
    have h2 := ihu (base := base + 2 ^ (o - 1)) hu
    have h3 := two_pow_pred (o := o - m) (by omega)
    rw [show o - m - 1 = o - 1 - m by omega] at h3
    simp only [nodes, freeBlocks, List.map_append, List.sum_append]; omega

end Tree

/-- No more than what is not divided yet. -/
theorem spare_le {s : State} (hs : s.Invariant) : s.spare ≤ s.config.maxNodes - s.nodes := by
  have key : ∀ rs : List (Block × Tree), (∀ q ∈ rs, q.2.WellFormed s.minOrder q.1.order) →
      (rs.map (·.2.nodes)).sum + ((rs.flatMap fun p => p.2.freeBlocks p.1.offset p.1.order).map
          fun b => 2 ^ (b.order - s.minOrder) - 1).sum ≤
        ((rs.map (·.1)).map fun r => 2 ^ (r.order - s.minOrder) - 1).sum := by
    intro rs
    induction rs with
    | nil => intros; exact Nat.le_refl _
    | cons q rest ih =>
      intro hw
      have h1 := Tree.nodes_spare (base := q.1.offset) q.2 (hw q (List.mem_cons_self ..))
      have h2 := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
        List.sum_append]
      omega
  have := key s.roots fun q hq => (hs.root hq).1
  change s.nodes + s.spare ≤ s.config.maxNodes at this
  omega

/-- What a step does to it. -/
theorem commit_spare {s s' : State} (hs : s.Invariant) {step : Step}
    (hc : commit s step = .ok s') :
    match step with
    | .take b => s.spare = s'.spare + (2 ^ (b.order - s.minOrder) - 1)
    | .split _ => s.spare = s'.spare + 1
    | .merge _ => s'.spare = s.spare + 1
    | .release b => s'.spare = s.spare + (2 ^ (b.order - s.minOrder) - 1) := by
  obtain ⟨-, hcfg, heff⟩ := commit_spec hs hc
  have hm : s'.minOrder = s.minOrder := congrArg Config.minOrder hcfg
  have halves : ∀ b : Block, s.minOrder < b.order →
      (2 ^ (b.lower.order - s.minOrder) - 1) + (2 ^ (b.upper.order - s.minOrder) - 1) + 1 =
        2 ^ (b.order - s.minOrder) - 1 := by
    intro b hb
    have h3 := two_pow_pred (o := b.order - s.minOrder) (by omega)
    rw [show b.order - s.minOrder - 1 = b.order - 1 - s.minOrder by omega] at h3
    have := Nat.two_pow_pos (b.order - 1 - s.minOrder)
    simp only [Block.lower, Block.upper]; omega
  unfold State.spare
  rw [hm]
  cases step with
  | take b =>
    have := (heff.2.map fun b => 2 ^ (b.order - s.minOrder) - 1).sum_nat
    simp only [List.map_cons, List.sum_cons] at this ⊢; omega
  | release b =>
    have := (heff.2.map fun b => 2 ^ (b.order - s.minOrder) - 1).sum_nat
    simp only [List.map_cons, List.sum_cons] at this ⊢; omega
  | split b | merge b =>
    obtain ⟨h0, -, rest, h1, h2⟩ := heff
    have h1 := (h1.map fun b => 2 ^ (b.order - s.minOrder) - 1).sum_nat
    have h2 := (h2.map fun b => 2 ^ (b.order - s.minOrder) - 1).sum_nat
    have := halves b h0
    simp only [List.map_cons, List.sum_cons] at h1 h2 ⊢; omega

/-- A block has fewer divided blocks inside it than smallest blocks. -/
theorem mergesAt_le {s : State} (hs : s.Invariant) {b : Block} (hb : b.Aligned) :
    s.mergesAt b ≤ 2 ^ (b.order - s.minOrder) - 1 := by
  unfold State.mergesAt
  cases h : s.around b with
  | none => exact Nat.zero_le _
  | some x =>
    obtain ⟨a, v⟩ := x
    obtain ⟨-, -, -, h1, h2 | h2 | h2, -⟩ := State.around_facts hs hb h
    · have := Tree.nodes_lt v h1
      rw [h2] at this; dsimp only; omega
    · subst h2; exact Nat.zero_le _
    · subst h2; exact Nat.zero_le _

/-! ## One take, when the kernel accepts every step -/

/-- With enough fuel, more changes nothing. -/
theorem driveAt_fuel {κ : Type} (call : κ → Step → κ × Bool) (b : Block) :
    ∀ {n m : Nat} {x : κ} {s : State}, s.Invariant → s.stepsAt b < n → s.stepsAt b < m →
    driveAt call b n x s = driveAt call b m x s := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro m x s hs hn hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
    simp only [driveAt]
    cases hp : stepAt s b with
    | error r => rfl
    | ok step =>
      obtain ⟨s', hc, h1⟩ := stepAt_progress hs hp
      dsimp only
      rcases call x step with ⟨x', _ | _⟩
      · rfl
      · simp only [hc]
        rcases h1 with ⟨rfl, -⟩ | ⟨-, -, h1, -⟩
        · rfl
        · rw [ih (m := s.stepsAt b + m) (commit_spec hs hc).1 (by omega) (by omega)]

/-- The take leaves `b` out of what can be divided, and gains what it merged. No free block is
larger afterwards than the largest that is not inside `b`. -/
theorem driveAt_willing (b : Block) : ∀ {fuel : Nat} {s : State}, s.Invariant →
    (∃ step, stepAt s b = .ok step) → s.stepsAt b < fuel →
    let a := driveAt willing b fuel () s
    a.state.Invariant ∧ a.state.config = s.config ∧
      a.state.spare + a.trace.countP (·.isSplit) + (2 ^ (b.order - s.minOrder) - 1) =
        s.spare + s.mergesAt b ∧
      a.trace.countP (·.isSplit) = s.splitsTo b ∧
      ∀ n, (∀ f ∈ s.free, f.order ≤ n ∨ f.Inside b) → ∀ f ∈ a.state.free, f.order ≤ n := by
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro s hs ⟨step, hp⟩ hf
    obtain ⟨s', hc, h1⟩ := stepAt_progress hs hp
    obtain ⟨hs', hcfg, heff⟩ := commit_spec hs hc
    have hm : s'.minOrder = s.minOrder := congrArg Config.minOrder hcfg
    have hsp := commit_spare hs hc
    have hav := (stepAt_isOk_iff hs b).mp ⟨step, hp⟩
    have next : (∀ c, step ≠ .take c) → s'.live = s.live → s'.stepsAt b + 1 = s.stepsAt b →
        let a := driveAt willing b fuel () s'
        a.state.Invariant ∧ a.state.config = s.config ∧
          a.state.spare + a.trace.countP (·.isSplit) + (2 ^ (b.order - s.minOrder) - 1) =
            s'.spare + s'.mergesAt b ∧
          a.trace.countP (·.isSplit) = s'.splitsTo b ∧
          ∀ n, (∀ f ∈ s'.free, f.order ≤ n ∨ f.Inside b) → ∀ f ∈ a.state.free, f.order ≤ n := by
      intro _ hl he
      have := ih (s := s') hs' ((stepAt_isOk_iff hs' b).mpr
        ⟨(available_congr hcfg hl b).mpr hav.1, by omega⟩) (by omega)
      rw [hm, hcfg] at this
      exact this
    simp only [driveAt, hp, willing, hc]
    rcases stepAt_cases hs hp hc with ⟨rfl, h2, h3⟩ | ⟨a, rfl, h2, h3, h4, h5⟩ |
      ⟨p, rfl, h2, h3, h4, h5⟩
    · simp only at hsp
      refine ⟨hs', hcfg, by simp [Step.isSplit]; omega, by simp [Step.isSplit, h2], ?_⟩
      intro n hn f hmem
      rcases hn f (heff.2.symm.subset (List.mem_cons_of_mem _ hmem)) with h | h
      · exact h
      · exfalso
        have hpw := (heff.2.pairwise_iff (R := Block.Disjoint) Block.Disjoint.symm).mp
          ((free_pairwise hs).imp fun h => Or.inl h)
        have hd := (List.pairwise_cons.mp hpw).1 f hmem
        have := f.size_pos
        unfold Block.Disjoint at hd
        unfold Block.Inside at h
        unfold Block.stop at *; omega
    · obtain ⟨h6, h7, h8⟩ := h1.resolve_left (by simp)
      obtain ⟨g1, g2, g3, g4, g5⟩ := next (by simp) h7 h8.1
      simp only at hsp
      have e : (Step.split a).isSplit = true := rfl
      refine ⟨g1, g2, by simp only [List.countP_cons, e, ite_true]; omega,
        by simp only [List.countP_cons, e, ite_true]; omega, fun n hn => g5 n ?_⟩
      obtain ⟨-, -, rest, i1, i2⟩ := heff
      have ha := hn a (i1.symm.subset (List.mem_cons_self ..))
      intro f hf
      have small : f.order = a.order - 1 → f.Inside a → f.order ≤ n ∨ f.Inside b := fun h h' =>
        ha.elim (fun h1 => .inl (by omega)) fun h1 => .inr (h'.trans h1)
      have ho : 0 < a.order := by
        have := ((split_accepts_iff hs a).mp ⟨_, hc⟩).2; omega
      have := two_pow_pred ho
      have := Nat.two_pow_pos (a.order - 1)
      rcases List.mem_cons.mp (i2.subset hf) with rfl | hf
      · exact small rfl (by simp only [Block.Inside, Block.stop, Block.size, Block.lower]; omega)
      rcases List.mem_cons.mp hf with rfl | hf
      · exact small rfl (by simp only [Block.Inside, Block.stop, Block.size, Block.upper]; omega)
      · exact hn f (i1.symm.subset (List.mem_cons_of_mem _ hf))
    · obtain ⟨h6, h7, h8⟩ := h1.resolve_left (by simp)
      obtain ⟨g1, g2, g3, g4, g5⟩ := next (by simp) h7 h8.1
      simp only at hsp
      have e : (Step.merge p).isSplit = false := rfl
      refine ⟨g1, g2, by simp only [List.countP_cons, e]; simp; omega,
        by simp only [List.countP_cons, e]; simp; omega, fun n hn => g5 n ?_⟩
      obtain ⟨-, -, rest, i1, i2⟩ := heff
      intro f hf
      rcases List.mem_cons.mp (i2.subset hf) with rfl | hf
      · exact .inr h2
      · exact hn f (i1.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)))

/-- A loop that the kernel stopped is where a willing kernel would have gone on. -/
theorem driveAt_resume {κ : Type} (call : κ → Step → κ × Bool) (b : Block) :
    ∀ {fuel g : Nat} {x : κ} {s : State}, s.Invariant → s.stepsAt b < fuel → s.stepsAt b < g →
    let d := driveAt call b fuel x s
    let a := driveAt willing b g () s
    match d.result with
    | .ok _ => a.state = d.state ∧
        a.trace.countP (·.isSplit) = d.made.countP (·.isSplit)
    | .error (.failed _) => d.trace ≠ [] ∧ ∀ h, d.state.stepsAt b < h →
        let a' := driveAt willing b h () d.state
        a'.state = a.state ∧
          d.made.countP (·.isSplit) + a'.trace.countP (·.isSplit) = a.trace.countP (·.isSplit)
    | .error (.refused r) => stepAt s b = .error r
    | .error .unfinished => False := by
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro g x s hs hf hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    cases hp : stepAt s b with
    | error r => simp only [driveAt, hp]
    | ok step =>
      obtain ⟨s', hc, h1⟩ := stepAt_progress hs hp
      have hs' := (commit_spec hs hc).1
      rcases hk : call x step with ⟨x', _ | _⟩
      · have e : driveAt call b (fuel + 1) x s = ⟨s, x', [step], .error (.failed step)⟩ := by
          simp only [driveAt, hp, hk]
        simp only [e, Drive.made]
        refine ⟨by simp, fun h hh => ?_⟩
        rw [driveAt_fuel willing b hs hh hg]
        simp
      · rcases h1 with ⟨rfl, -⟩ | ⟨hkind, -, h1, -⟩
        · simp only [driveAt, hp, hk, hc, willing, Drive.made, and_self]
        · have hrec := ih (g := g) (x := x') hs' (by omega) (by omega)
          have hav : ∃ st, stepAt s' b = .ok st := by
            obtain ⟨t, ht, h2⟩ := stepAt_progress hs hp
            rw [hc] at ht; cases ht
            have h3 := (stepAt_isOk_iff hs b).mp ⟨step, hp⟩
            have hcfg := (commit_spec hs hc).2.1
            refine (stepAt_isOk_iff hs' b).mpr ⟨(available_congr hcfg ?_ b).mpr h3.1, ?_⟩
            · rcases h2 with ⟨rfl, -, h4⟩ | ⟨-, h2, -⟩
              · omega
              · exact h2
            · rw [show s'.minOrder = s.minOrder from congrArg Config.minOrder hcfg]; exact h3.2
          have eq : ∀ {κ' : Type} (call' : κ' → Step → κ' × Bool) (n : Nat) (y y' : κ'),
              call' y step = (y', true) → driveAt call' b (n + 1) y s =
                { driveAt call' b n y' s' with
                  trace := step :: (driveAt call' b n y' s').trace } := by
            intro κ' call' n y y' hy
            simp only [driveAt, hp, hy, hc]
            rcases hkind with hkind | ⟨a, rfl⟩
            · cases step with
              | merge q => rfl
              | take q | split q | release q => cases hkind
            · rfl
          rw [eq call fuel x x' hk, eq willing g () () rfl]
          generalize driveAt call b fuel x' s' = d at hrec ⊢
          generalize driveAt willing b g () s' = a at hrec ⊢
          obtain ⟨t, y, tr, res⟩ := d
          rcases res with (r | st | _) | c
          · obtain ⟨st, hst⟩ := hav
            simp only at hrec; rw [hst] at hrec; cases hrec
          · simp only [Drive.made] at hrec ⊢
            obtain ⟨h2, h3⟩ := hrec
            refine ⟨by simp, fun h hh => ?_⟩
            obtain ⟨h4, h5⟩ := h3 h hh
            refine ⟨h4, ?_⟩
            rw [List.dropLast_cons_of_ne_nil h2, List.countP_cons, List.countP_cons]; omega
          · exact hrec.elim
          · simp only [Drive.made] at hrec ⊢
            exact ⟨hrec.1, by rw [List.countP_cons, List.countP_cons, hrec.2]⟩

/-- The kernel's refusal does not change the block that a steady loop is led to. -/
theorem Steady.failed {next : State → Nat → Except Refusal Step}
    {Towards : State → Nat → Block → Prop} (hn : Steady next Towards) {κ : Type}
    (call : κ → Step → κ × Bool) {k : Nat} {b : Block} : ∀ {fuel : Nat} {x : κ} {s : State},
    s.Invariant → Towards s k b → ∀ {step}, (driveAt call b fuel x s).result = .error (.failed step) →
    Towards (driveAt call b fuel x s).state k b := by
  intro fuel
  induction fuel with
  | zero => intro x s _ _ step h; cases h
  | succ fuel ih =>
    intro x s hs ht st h
    obtain ⟨-, ⟨step, hp⟩, -⟩ := hn.step hs ht
    obtain ⟨s', hc, -⟩ := stepAt_progress hs hp
    have h3 := hn.stays hs ht hp hc
    rcases hk : call x step with ⟨x', _ | _⟩
    · simp only [driveAt, hp, hk]; exact ht
    · have := ih (x := x') (commit_spec hs hc).1
      cases step with
      | take c => simp only [driveAt, hp, hk, hc] at h; cases h
      | split c | merge c | release c =>
        simp only [driveAt, hp, hk, hc] at h ⊢
        exact this (h3 (by simp)) h

/-! ## The list -/

/-- One turn of `splitsLeft`. -/
theorem splitsLeft_step (next : State → Nat → Except Refusal Step) (s : State) (d : Demand)
    (rest : List Demand) : splitsLeft next s (d :: rest) =
      (driveBy next willing d.order (s.config.stepBound d.order) () s).trace.countP (·.isSplit) +
      splitsLeft next (driveBy next willing d.order (s.config.stepBound d.order) () s).state rest :=
  rfl

/-- What `splitsLeft` counts for the first demand. -/
theorem Steady.splitsLeft_cons {next : State → Nat → Except Refusal Step}
    {Towards : State → Nat → Block → Prop} (hn : Steady next Towards) {s : State}
    (hs : s.Invariant) (d : Demand) (rest : List Demand) :
    (∃ r, next s d.order = .error r ∧ splitsLeft next s (d :: rest) = splitsLeft next s rest) ∨
    ∃ b, Towards s d.order b ∧ ∀ g, s.stepsAt b < g →
      let a := driveAt willing b g () s
      splitsLeft next s (d :: rest) = a.trace.countP (·.isSplit) + splitsLeft next a.state rest := by
  cases hp : next s d.order with
  | error r =>
    refine .inl ⟨r, rfl, ?_⟩
    have : driveBy next willing d.order (s.config.stepBound d.order) () s =
        ⟨s, (), [], .error (.refused r)⟩ := by
      simp only [Config.stepBound, driveBy, hp]
    rw [splitsLeft_step, this]; simp
  | ok step =>
    obtain ⟨b, hb⟩ := hn.leads hs hp
    obtain ⟨h1, h2, -⟩ := hn.step hs hb
    refine .inr ⟨b, hb, fun g hg => ?_⟩
    have ha := ((stepAt_isOk_iff hs b).mp h2).1.1
    have hlt := stepsAt_lt hs ha
    rw [h1] at hlt
    rw [splitsLeft_step, hn.driveBy_eq willing hs hb, driveAt_fuel willing b hs hlt hg]

/-- The largest free block is no smaller than any. -/
theorem le_largestFree {s : State} : ∀ f ∈ s.free, f.order ≤ s.largestFree := by
  unfold State.largestFree
  generalize s.free = l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro f hf
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hf with rfl | hf
    · omega
    · have := ih f hf; omega

/-- The largest free block is at most the largest root. -/
theorem largestFree_le {s : State} (hs : s.Invariant) : s.largestFree ≤ s.config.maxOrder := by
  have key : ∀ l : List Block, (∀ f ∈ l, f.order ≤ s.config.maxOrder) →
      l.foldr (fun b m => max b.order m) 0 ≤ s.config.maxOrder := by
    intro l
    induction l with
    | nil => intro _; exact Nat.zero_le _
    | cons a l ih =>
      intro h
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
      simp only [List.foldr_cons]; omega
  exact key _ fun f hf => free_order_le hs hf

/-- Both bounds hold for any list, in any order. -/
theorem Steady.splitsLeft_le {next : State → Nat → Except Refusal Step}
    {Towards : State → Nat → Block → Prop} (hn : Steady next Towards) (n : Nat) :
    ∀ (ds : List Demand) {s : State}, s.Invariant → (∀ f ∈ s.free, f.order ≤ n) →
    splitsLeft next s ds ≤ s.spare ∧ splitsLeft next s ds ≤ (ds.map fun d => n - d.order).sum := by
  intro ds
  induction ds with
  | nil => intros; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons d rest ih =>
    intro s hs hf
    simp only [List.map_cons, List.sum_cons]
    rcases hn.splitsLeft_cons hs d rest with ⟨r, -, h⟩ | ⟨b, hb, h⟩
    · rw [h]
      obtain ⟨h1, h2⟩ := ih hs hf
      exact ⟨h1, by omega⟩
    · obtain ⟨h1, h2, -⟩ := hn.step hs hb
      have hal := ((stepAt_isOk_iff hs b).mp h2).1.1
      obtain ⟨g1, g2, g3, g4, g5⟩ := driveAt_willing b hs h2 (Nat.lt_succ_self _)
      rw [h _ (Nat.lt_succ_self _)]
      obtain ⟨h3, h4⟩ := ih g1 (g5 n fun f hf' => .inl (hf f hf'))
      have h5 := mergesAt_le hs hal
      have h6 : s.splitsTo b ≤ n - d.order := by
        unfold State.splitsTo
        cases hx : s.around b with
        | none => exact Nat.zero_le _
        | some x =>
          obtain ⟨-, -, -, -, i1, i2⟩ := State.around_facts hs (a := x.1) (v := x.2) hal hx
          dsimp only
          rcases i1 with i1 | i1 | i1
          · omega
          · have := hf _ (i2 x.1 (by rw [i1]; simp [Tree.freeBlocks])); omega
          · obtain ⟨a, v⟩ := x
            simp only at i1; subst i1
            obtain ⟨st, h2⟩ := h2
            unfold stepAt at h2
            split at h2
            · rw [hx] at h2; simp [Tree.isFree] at h2
            · cases h2
      constructor <;> omega

/-- Where `splits` accepts, it takes exactly that many. -/
theorem Steady.splitsLeft_eq {next : State → Nat → Except Refusal Step}
    {Towards : State → Nat → Block → Prop} (hn : Steady next Towards) :
    ∀ {ds : List Demand} {s : State} {n : Nat}, s.Invariant → splits s ds = .ok n →
    splitsLeft next s ds = n := by
  intro ds
  induction ds with
  | nil => intro s n hs h; rw [splits_nil hs] at h; cases h; rfl
  | cons d rest ih =>
    intro s n hs h
    have key : ∀ {fuel : Nat} {s : State} {n : Nat}, s.Invariant →
        s.distance d.order < fuel → splits s (d :: rest) = .ok n →
        let r := drive willing d.order fuel () s
        r.state.Invariant ∧ ∃ m, r.trace.countP (·.isSplit) + m = n ∧
          splits r.state rest = .ok m := by
      intro fuel
      induction fuel with
      | zero => intros; omega
      | succ fuel ih =>
        intro s n hs hd h
        rcases splits_step hs h with ⟨b, s', hp, hc, hb, h'⟩ | ⟨b, s', m, hp, hc, hm, h'⟩
        · simp only [drive, hp, willing, hc]
          exact ⟨(commit_spec hs hc).1, n, by simp [Step.isSplit], h'⟩
        · obtain ⟨t, ht, hstep⟩ := plan_progress hs hp
          rw [hc] at ht; cases ht
          have hlt := (hstep.resolve_left (by simp)).2.1
          obtain ⟨g0, m', g1, g2⟩ := ih (commit_spec hs hc).1 (by omega) h'
          simp only [drive, hp, willing, hc]
          refine ⟨g0, m', ?_, g2⟩
          have e : (Step.split b).isSplit = true := rfl
          rw [List.countP_cons, e]
          simp only [ite_true]
          exact by omega
    obtain ⟨g0, m, g1, g2⟩ := key hs (distance_lt hs d.order) h
    rw [splitsLeft_step, hn.splits_eq willing hs h, ih g0 g2]
    exact g1

/-- `mostSplits` is enough for any steady loop. -/
theorem Steady.splitsLeft_le_most {next : State → Nat → Except Refusal Step}
    {Towards : State → Nat → Block → Prop} (hn : Steady next Towards) {s : State}
    (hs : s.Invariant) (ds : List Demand) : splitsLeft next s ds ≤ mostSplits s ds := by
  unfold mostSplits
  cases h : splits s ds with
  | ok n => exact Nat.le_of_eq (hn.splitsLeft_eq hs h)
  | error r =>
    obtain ⟨h1, h2⟩ := hn.splitsLeft_le s.largestFree ds hs le_largestFree
    have := spare_le hs
    dsimp only; omega

/-- Whatever the kernel answers to the steps for the first demand, the splits that it accepted
and those that are left then add up to those that were left before. After a refusal by the
kernel the demand is still on the list. -/
theorem Steady.splitsLeft_drive {next : State → Nat → Except Refusal Step}
    {Towards : State → Nat → Block → Prop} (hn : Steady next Towards) {κ : Type}
    (call : κ → Step → κ × Bool) (x : κ) {s : State} (hs : s.Invariant) (d : Demand)
    (rest : List Demand) :
    let r := driveBy next call d.order (s.config.stepBound d.order) x s
    r.state.Invariant ∧
      match r.result with
      | .ok _ => r.made.countP (·.isSplit) + splitsLeft next r.state rest =
          splitsLeft next s (d :: rest)
      | .error (.failed _) => r.made.countP (·.isSplit) + splitsLeft next r.state (d :: rest) =
          splitsLeft next s (d :: rest)
      | .error (.refused _) => r.made = [] ∧ r.state = s ∧
          splitsLeft next s rest = splitsLeft next s (d :: rest)
      | .error .unfinished => False := by
  rcases hn.splitsLeft_cons hs d rest with ⟨r, h0, h⟩ | ⟨b, hb, h⟩
  · have : driveBy next call d.order (s.config.stepBound d.order) x s =
        ⟨s, x, [], .error (.refused r)⟩ := by
      simp only [Config.stepBound, driveBy, h0]
    rw [this]; exact ⟨hs, rfl, rfl, h.symm⟩
  · obtain ⟨h1, h2, -⟩ := hn.step hs hb
    have hal := ((stepAt_isOk_iff hs b).mp h2).1.1
    have hlt : s.stepsAt b < s.config.stepBound d.order := h1 ▸ stepsAt_lt hs hal
    dsimp only
    rw [hn.driveBy_eq call hs hb]
    obtain ⟨g1, -⟩ := driveAt_spec call b (x := x) hs hlt
    refine ⟨g1, ?_⟩
    have h3 := driveAt_resume call b (x := x) hs hlt hlt
    have h4 := h _ hlt
    have hf := fun st => hn.failed call (fuel := s.config.stepBound d.order) (x := x) hs hb
      (step := st)
    dsimp only at h3 h4
    generalize driveAt call b (s.config.stepBound d.order) x s = D at *
    obtain ⟨t, y, tr, res⟩ := D
    rcases res with (r | st | _) | c
    · obtain ⟨st, h2⟩ := h2
      simp only at h3; rw [h2] at h3; cases h3
    · simp only at h3 hf g1 ⊢
      have ht := hf st rfl
      rcases hn.splitsLeft_cons g1 d rest with ⟨r, h5, -⟩ | ⟨b', hb', h5⟩
      · obtain ⟨-, ⟨st, i1⟩, i2⟩ := hn.step g1 ht
        rw [i2, i1] at h5; cases h5
      · have e := hn.driveBy_eq willing (k := d.order) (fuel := t.config.stepBound d.order)
          (x := ()) g1 ht
        have hlt' : t.stepsAt b < t.config.stepBound d.order := h1 ▸ stepsAt_lt g1 hal
        have h6 : splitsLeft next t (d :: rest) =
            (driveAt willing b (t.config.stepBound d.order) () t).trace.countP (·.isSplit) +
            splitsLeft next (driveAt willing b (t.config.stepBound d.order) () t).state rest := by
          rw [splitsLeft_step, e]
        obtain ⟨i1, i2⟩ := h3.2 _ hlt'
        rw [h6, h4, i1]; omega
    · exact h3.elim
    · simp only at h3 ⊢
      rw [h4, h3.1, h3.2]

/-! ## What is promised -/

/-- The number is no more than `splits` says where that accepts, than the blocks that can
still be divided, and than `maxOrder - order` over the demands. -/
theorem mostSplits_le {s : State} (hs : s.Invariant) (ds : List Demand) :
    match splits s ds with
    | .ok n => mostSplits s ds = n
    | .error _ => mostSplits s ds ≤ s.config.maxNodes - s.nodes ∧
        mostSplits s ds ≤ (ds.map fun d => s.config.maxOrder - d.order).sum := by
  unfold mostSplits
  cases splits s ds with
  | ok n => rfl
  | error r =>
    have h1 := largestFree_le hs
    have h2 : (ds.map fun d => s.largestFree - d.order).sum ≤
        (ds.map fun d => s.config.maxOrder - d.order).sum := by
      induction ds with
      | nil => exact Nat.le_refl _
      | cons d rest ih => simp only [List.map_cons, List.sum_cons]; omega
    dsimp only; omega

/-- The number is enough, for the loop with `plan` and for the one with `planCheapest`. The
demands can come in any order. -/
theorem splitsLeft_le {s : State} (hs : s.Invariant) (ds : List Demand) :
    splitsLeft plan s ds ≤ mostSplits s ds ∧ splitsLeft planCheapest s ds ≤ mostSplits s ds :=
  ⟨plan_steady.splitsLeft_le_most hs ds, planCheapest_steady.splitsLeft_le_most hs ds⟩

/-- Whatever the kernel answers, what is left of a number that is enough is enough for what is
left of the list. -/
theorem Steady.enough_drive {next : State → Nat → Except Refusal Step}
    {Towards : State → Nat → Block → Prop} (hn : Steady next Towards) {κ : Type}
    (call : κ → Step → κ × Bool) (x : κ) {s : State} (hs : s.Invariant) {d : Demand}
    {rest : List Demand} {n : Nat} (h : splitsLeft next s (d :: rest) ≤ n) :
    let r := driveBy next call d.order (s.config.stepBound d.order) x s
    r.state.Invariant ∧ ∃ m, r.made.countP (·.isSplit) + m = n ∧
      match r.result with
      | .error (.failed _) => splitsLeft next r.state (d :: rest) ≤ m
      | _ => splitsLeft next r.state rest ≤ m := by
  obtain ⟨h1, h2⟩ := hn.splitsLeft_drive call x hs d rest
  refine ⟨h1, n - (driveBy next call d.order (s.config.stepBound d.order) x s).made.countP
    (·.isSplit), ?_⟩
  clear h1
  generalize driveBy next call d.order (s.config.stepBound d.order) x s = D at *
  obtain ⟨t, y, tr, res⟩ := D
  rcases res with (r | st | _) | c
  · simp only at h2 ⊢
    obtain ⟨h2, rfl, h3⟩ := h2
    rw [h2]; simp only [List.countP_nil]; omega
  · simp only at h2 ⊢; omega
  · exact h2.elim
  · simp only at h2 ⊢; omega

/-- `Steady.enough_drive` for `drive`. -/
theorem enough_drive {κ : Type} (call : κ → Step → κ × Bool) (x : κ) {s : State}
    (hs : s.Invariant) {d : Demand} {rest : List Demand} {n : Nat}
    (h : splitsLeft plan s (d :: rest) ≤ n) :
    let r := drive call d.order (s.config.stepBound d.order) x s
    r.state.Invariant ∧ ∃ m, r.made.countP (·.isSplit) + m = n ∧
      match r.result with
      | .error (.failed _) => splitsLeft plan r.state (d :: rest) ≤ m
      | _ => splitsLeft plan r.state rest ≤ m := by
  rw [drive_eq_driveBy]
  exact plan_steady.enough_drive call x hs h

/-- `Steady.enough_drive` for the loop with `planCheapest`. -/
theorem enough_driveCheapest {κ : Type} (call : κ → Step → κ × Bool) (x : κ) {s : State}
    (hs : s.Invariant) {d : Demand} {rest : List Demand} {n : Nat}
    (h : splitsLeft planCheapest s (d :: rest) ≤ n) :
    let r := driveBy planCheapest call d.order (s.config.stepBound d.order) x s
    r.state.Invariant ∧ ∃ m, r.made.countP (·.isSplit) + m = n ∧
      match r.result with
      | .error (.failed _) => splitsLeft planCheapest r.state (d :: rest) ≤ m
      | _ => splitsLeft planCheapest r.state rest ≤ m :=
  planCheapest_steady.enough_drive call x hs h

end Cada.BlockTree
