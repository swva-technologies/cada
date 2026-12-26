-- SPDX-License-Identifier: MIT
import Cada.Pool.Refinement
import Cada.Pool.Ticket.Impl
import Cada.Pool.Ticket.Spec

/-!
# Slot pool: the core with names meets its specification

`name_run` says that no call changes the word that holds the name. With it the pool in the
memory is the specification's pool with a name, and `named_run_eq` carries that over any
sequence of calls. `other_name_stale` is what a program relies on: the compiled calls refuse
every ticket with another name, for as long as the pool lives.
-/

namespace Cada.Core.Pool

open Cada.Pool (Access Named NamedRequest Reply Handle Ticket State)

/-! ## The name stays -/

@[simp] theorem name_status (p : Pool) (v : UInt64) : (p.status v).name = p.name := by
  simp [Pool.name, read_status]

@[simp] theorem name_answer (p : Pool) (v : UInt64) : (p.answer v).name = p.name := by
  simp [Pool.name, read_answer]

theorem Filling.settle_name {m : Mem} {leaves j w : UInt64} (h : Filling m j w)
    (hl : leaves = 22 + m.read 2) : (settle m leaves j w h hl).name = (m.read 4).toNat :=
  congrArg UInt64.toNat ((h.leave hl).2.2.2 4 (.inl (by omega)))

theorem drain_name (m : Mem) (leaves j w : UInt64) (h : Filling m j w)
    (hl : leaves = 22 + m.read 2) (base n t : UInt64) (hb : base.toNat = batchAt m)
    (hn : n.toNat ≤ batch m) :
    (drain m leaves j w h hl base n t hb hn).name = (m.read 4).toNat := by
  induction m, j, w, h, hl, t, hb, hn using drain.induct (leaves := leaves) (base := base) (n := n) with
  | case1 m j w h hl t hb hn h1 hw h1' hs hbl hr ea hd s f ih =>
    rw [drain, dite_eq_left h1, dite_eq_left hw]
    exact ih.trans (congrArg UInt64.toNat
      (s.1.frame 4 (by unfold batchAt at hb; omega) (.inl (by omega))))
  | case2 m j w h hl t hb hn h1 hw p f hl' h0' h0 e ih =>
    rw [drain, dite_eq_left h1, dite_eq_right hw, dite_eq_left h0']
    exact ih.trans (h.settle_name hl)
  | case3 m j w h hl t hb hn h1 hw p f hl' h0' =>
    rw [drain, dite_eq_left h1, dite_eq_right hw, dite_eq_right h0']
    exact (name_answer _ _).trans (h.settle_name hl)
  | case4 m j w h hl t hb hn h1 =>
    rw [drain, dite_eq_right h1]
    exact (name_answer _ _).trans (h.settle_name hl)

theorem issueRun_name (p : Pool) (base i n t : UInt64) (hb : base.toNat = batchAt p.mem)
    (hn : n.toNat ≤ batch p.mem) (hf : ∀ s, t.toNat ≤ s → s < n.toNat →
      i.toNat + s < cap p.mem ∧ freeWord (p.mem.read (22 + (i.toNat + s))) = true) :
    (issueRun p base i n t hb hn hf).name = p.name := by
  induction p, t, hb, hn, hf using issueRun.induct (base := base) (i := i) (n := n) with
  | case1 p t hb hn hf h1 h1' hle hw hbl f0 ei ea hd hi hfi s h2 h3 h4 ih =>
    rw [issueRun, dite_eq_left h1]
    exact ih.trans (congrArg UInt64.toNat
      (s.frame 4 (by unfold batchAt at hb; omega) (.inl (by omega))))
  | case2 p t hb hn hf h1 => rw [issueRun, dite_eq_right h1]; exact name_answer _ _

theorem record_name {m : Mem} {leaves j w : UInt64} (h : Giving m j w)
    (hl : leaves = 22 + m.read 2) : (record m leaves j w h hl).name = (m.read 4).toNat :=
  congrArg UInt64.toNat ((h.leave hl).2.2.2 4 (.inl (by omega)))

theorem giveMany_name (m : Mem) (leaves lim top j w : UInt64) (h : Giving m j w)
    (hl : leaves = 22 + m.read 2) (hc : lim = m.read 2) (ht : top = heldWord (m.read 3))
    (base n t c : UInt64) (hb : base.toNat = batchAt m) (hn : n.toNat ≤ batch m) :
    (giveMany m leaves lim top j w h hl hc ht base n t c hb hn).name = (m.read 4).toNat := by
  induction m, j, w, h, hl, hc, ht, t, c, hb, hn using giveMany.induct (leaves := leaves)
    (lim := lim) (top := top) (base := base) (n := n) with
  | case1 m w hl hc ht t c hb hn h1 h1' hs hbl hr ea a i h2 hi ei hd s h3 e o h q f e2 ih =>
    rw [giveMany, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left rfl]
    exact ih.trans (congrArg UInt64.toNat (q.1.frame 4 (.inl (by omega))))
  | case2 m j w h hl hc ht t c hb hn h1 h1' hs hbl hr ea a i h2 hi ei hd s h3 e o h4 p g hw
      g2 hl' hd' h' w' q f e2 ih =>
    rw [giveMany, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_right h4]
    exact ih.trans ((congrArg UInt64.toNat (q.1.frame 4 (.inl (by omega)))).trans
      (record_name h hl))
  | case3 m j w h hl hc ht t c hb hn h1 h1' hs hbl hr ea a i h2 hi ei hd s h3 ih =>
    rw [giveMany, dite_eq_left h1, dite_eq_left h2, dite_eq_right h3]; exact ih
  | case4 m j w h hl hc ht t c hb hn h1 h1' hs hbl hr ea a i h2 ih =>
    rw [giveMany, dite_eq_left h1, dite_eq_right h2]; exact ih
  | case5 m j w h hl hc ht t c hb hn h1 =>
    rw [giveMany, dite_eq_right h1]; exact (name_answer _ _).trans (record_name h hl)

theorem write_name : ∀ (hs : List UInt64) (p : Pool) (t : Nat), (p.write t hs).name = p.name := by
  intro hs
  induction hs with
  | nil => intro p t; rfl
  | cons h hs ih =>
    intro p t
    rw [Pool.write]
    split
    next hlt =>
      refine (ih _ _).trans (congrArg UInt64.toNat ?_)
      have := p.wf.batch_le
      have := p.wf.index.le
      have := p.wf.index.words
      unfold Pool.limit at hlt
      rw [Mem.read_set, ite_eq_right]
      rw [UInt64.toNat_ofNat']; unfold batchAt; omega
    next => rfl

theorem report_name (p : Pool) (s i : UInt64) : (report p s i).name = p.name := by
  unfold report; simp only; split <;> simp

theorem scanUsed_name (p : Pool) (c j out : UInt64) (hc : c.toNat = cap p.mem)
    (hj : 64 * j.toNat < cap p.mem) : (scanUsed p c j out hc hj).name = p.name := by
  fun_induction scanUsed p c j out hc hj <;> simp_all [report_name]

/-- No call changes the name. -/
theorem name_run (p : Pool) (c : Call) : (c.run p).name = p.name := by
  cases c with
  | take =>
    show (take p).name = _
    unfold take
    dsimp only
    split
    next h =>
      rw [name_status]
      exact (Filling.settle_name _ _).trans (congrArg UInt64.toNat
        ((hand_spec _ _ 1 _ (.inl rfl)).1.frame 4 (by decide) (.inl (by omega))))
    next => simp
  | takeMany n =>
    show (takeMany p n).name = _
    rcases takeMany_cases p n with ⟨h, e⟩ | ⟨h, h0, e⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, e⟩
    · simp [e]
    · simp [e]
    · rw [e, name_status]; exact drain_name ..
  | takeRun n =>
    show (takeRun p n).name = _
    unfold takeRun
    simp only
    split
    · split
      · simp
      · rw [name_status]; exact issueRun_name ..
    · simp
  | resolve h =>
    show (resolve p h).name = _
    unfold resolve
    simp only
    split
    · split <;> simp
    · simp
  | releaseHandle h =>
    show (releaseHandle p h).name = _
    unfold releaseHandle
    simp only
    split
    next h1 =>
      split
      next h2 =>
        have hi : (h &&& 0xffff).toNat < cap p.mem := by
          simpa [cap, UInt64.lt_iff_toNat_lt] using h1
        rw [name_status]
        refine congrArg UInt64.toNat ((giveBack_spec p.wf _ hi ?_).frame 4 (.inl (by omega)))
        rw [Mem.get_eq, (p.wf.slot_addr hi).1] at h2
        rw [h2, toNat_heldWord]; omega
      next => simp
    next => simp
  | releaseMany hs =>
    show (releaseMany (p.write 0 hs) _).name = _
    unfold releaseMany
    rw [name_status]
    exact (giveMany_name ..).trans (write_name hs p 0)
  | close h =>
    show (close p h).name = _
    unfold close
    simp only
    split
    next h1 =>
      split
      next h2 =>
        have hi : (h &&& 0xffff).toNat < cap p.mem := by
          simpa [cap, UInt64.lt_iff_toNat_lt] using h1
        rw [Mem.get_eq, (p.wf.slot_addr hi).1] at h2
        rw [name_status]
        exact congrArg UInt64.toNat ((close_mark p.wf h hi h2 (by
          have := p.wf.slot_addr hi; omega)).frame 4 (.inl (by omega)))
      next => simp
    next => simp
  | reuse h =>
    show (reuse p h).name = _
    unfold reuse
    simp only
    split
    next h1 =>
      split
      next h2 =>
        have hi : (h &&& 0xffff).toNat < cap p.mem := by
          simpa [cap, UInt64.lt_iff_toNat_lt] using h1
        have hd : (22 + (h &&& 0xffff)).toNat < p.mem.size := by
          have := p.wf.slot_addr hi; omega
        rw [Mem.get_eq, (p.wf.slot_addr hi).1] at h2
        rw [name_status]
        obtain ⟨w, hi', g⟩ := reuse_spec p.wf h hi h2 hd
        exact congrArg UInt64.toNat ((g.frame 4 (.inl (by omega))).trans
          ((reopen_mark p.wf h hi h2 hd).frame 4 (.inl (by omega))))
      next => simp
    next => simp
  | nextUsed i =>
    show (nextUsed p i).name = _
    unfold nextUsed
    simp only
    split
    · split
      · exact report_name ..
      · exact scanUsed_name ..
    · simp
  | releaseAll =>
    show (releaseAll p).name = _
    unfold releaseAll
    rw [name_status]
    exact congrArg UInt64.toNat ((endFrom_spec p _ 0 _).frame 4 (.inl (by omega)))

/-! ## Calls with a ticket -/

/-- The pool with its name that the memory stands for. -/
noncomputable def Pool.named (p : Pool) : Named := ⟨p.name, p.state⟩

/-- The call with the handle alone. -/
noncomputable def onHandle (a : Access) (h : UInt64) : Call :=
  match a with
  | .resolve => .resolve h
  | .release => .releaseHandle h
  | .close => .close h
  | .reuse => .reuse h

/-- One call of the compiled interface, with a ticket or without. -/
inductive NamedCall where
  /-- A call that takes no ticket. -/
  | call (c : Call)
  /-- `cada_pool_resolve_ticket`, `cada_pool_release_ticket`, `cada_pool_close_ticket` or
  `cada_pool_reuse_ticket`, with the two words of a ticket. -/
  | present (a : Access) (name handle : UInt64)

/-- Runs a call. -/
noncomputable def NamedCall.run (p : Pool) : NamedCall → Pool
  | .call c => c.run p
  | .present .resolve n h => resolveTicket p n h
  | .present .release n h => releaseTicket p n h
  | .present .close n h => closeTicket p n h
  | .present .reuse n h => reuseTicket p n h

/-- What it answered. -/
noncomputable def NamedCall.reply (p : Pool) : NamedCall → Reply
  | .call c => c.reply p
  | .present a _ h => (onHandle a h).reply p

/-- The specification's request. -/
noncomputable def NamedCall.request (limit : Nat) : NamedCall → NamedRequest
  | .call c => .call (c.request limit)
  | .present a n h => .present a ⟨n.toNat, .decode h.toNat⟩

/-- A call with a ticket is the call with its handle, if the name is the pool's. -/
theorem present_run (p : Pool) (a : Access) (n h : UInt64) : (NamedCall.present a n h).run p =
    if n.toNat = p.name then (onHandle a h).run p else p.status 2 := by
  have e : p.mem.read 4 = n ↔ n.toNat = p.name := by
    rw [← UInt64.toNat_inj]; exact eq_comm
  cases a <;>
    simp only [NamedCall.run, resolveTicket, releaseTicket, closeTicket, reuseTicket, onHandle,
      Call.run, Mem.get_eq, UInt64.reduceToNat, e]

/-- **Each call does what the specification of a pool with a name says**, on every
argument. -/
theorem named_call_eq (p : Pool) (c : NamedCall) :
    p.named.exec (c.request p.limit) = ((c.run p).named, c.reply (c.run p)) := by
  cases c with
  | call c =>
    simp only [Named.exec, NamedCall.request, NamedCall.run, NamedCall.reply, Pool.named,
      call_eq, name_run]
  | present a n h =>
    rw [present_run]
    simp only [Named.exec, NamedCall.request, NamedCall.reply, Pool.named]
    by_cases e : n.toNat = p.name
    · have k := call_eq p (onHandle a h)
      have r : (onHandle a h).request p.limit = a.request (.decode h.toNat) := by cases a <;> rfl
      rw [r] at k
      simp only [e, ite_true, k, name_run]
    · simp only [e, ite_false, name_status, state_status]
      cases a <;> simp [onHandle, Call.reply, Pool.resolveReply, Pool.releaseHandleReply,
        Pool.closeReply, Pool.reuseReply]

theorem limit_named_run (p : Pool) (c : NamedCall) : (c.run p).limit = p.limit := by
  cases c with
  | call c => exact limit_run p c
  | present a n h =>
    rw [present_run]; split
    · exact limit_run p _
    · simp

/-- So does any sequence of them. -/
theorem named_run_eq (cs : List NamedCall) : ∀ p : Pool,
    (cs.foldl NamedCall.run p).named = p.named.run (cs.map (NamedCall.request p.limit)) := by
  induction cs with
  | nil => intro p; rfl
  | cons c cs ih =>
    intro p
    simp only [List.foldl_cons, List.map_cons, ih, limit_named_run, Named.run, named_call_eq]

end Cada.Core.Pool
