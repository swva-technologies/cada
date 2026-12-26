-- SPDX-License-Identifier: MIT
import Cada.Pool.Theorems
import Cada.Pool.Ticket.Refinement

/-!
# Slot pool: a ticket of another pool is refused

`other_name_refused` is the promise. `run_pool` says that a pool with a name does what the
same pool does without one, given the calls that reach it. So every theorem about a pool
holds for a pool with a name.
-/

namespace Cada.Pool

namespace Named

/-- No call changes the name. -/
theorem exec_name (s : Named) (r : NamedRequest) : (s.exec r).1.name = s.name := by
  cases r with
  | call r => rfl
  | present a t => simp only [exec]; split <;> rfl

theorem run_name (reqs : List NamedRequest) : ∀ s : Named, (s.run reqs).name = s.name := by
  induction reqs with
  | nil => intro s; rfl
  | cons r reqs ih => intro s; exact (ih _).trans (exec_name s r)

/-- What a sequence of calls does to the slots is what those of its calls do that reach them. -/
theorem run_pool (reqs : List NamedRequest) : ∀ s : Named,
    (s.run reqs).pool = Pool.run s.pool (reqs.filterMap (NamedRequest.reaching s.name)) := by
  induction reqs with
  | nil => intro s; rfl
  | cons r reqs ih =>
    intro s
    have h := ih (s.exec r).1
    rw [exec_name] at h
    refine Eq.trans h ?_
    cases r with
    | call r => rfl
    | present a t =>
      by_cases e : t.name = s.name
      · simp [exec, NamedRequest.reaching, e, Pool.run]
      · simp [exec, NamedRequest.reaching, e, Pool.run]

/-- **A ticket with another name is refused**, whatever was done with the pool before, and
whatever is asked with it. Nothing changes. -/
theorem other_name_refused (s : Named) (reqs : List NamedRequest) (a : Access) {t : Ticket}
    (h : t.name ≠ s.name) : (s.run reqs).exec (.present a t) = (s.run reqs, .refused .stale) := by
  simp only [exec]
  rw [ite_eq_right (by rw [run_name]; exact h)]

/-- So of two pools with different names, whatever is done with either, at least one refuses
any given ticket. -/
theorem accepted_by_one (s s' : Named) (hn : s.name ≠ s'.name) (reqs reqs' : List NamedRequest)
    (a a' : Access) (t : Ticket) :
    (s.run reqs).exec (.present a t) = (s.run reqs, .refused .stale) ∨
      (s'.run reqs').exec (.present a' t) = (s'.run reqs', .refused .stale) := by
  by_cases h : t.name = s.name
  · exact .inr (other_name_refused s' reqs' a' (h ▸ hn))
  · exact .inl (other_name_refused s reqs a h)

/-- Each call changes the number of held and of closed slots by what it answers. A ticket with
another name changes nothing. -/
theorem exec_counts (s : Named) (r : NamedRequest) :
    match r.reaching s.name with
    | some req => Counted s.pool (s.exec r).1.pool req (s.exec r).2
    | none => (s.exec r).1 = s := by
  cases r with
  | call r => exact Pool.exec_counts s.pool r
  | present a t =>
    by_cases h : t.name = s.name
    · simpa [NamedRequest.reaching, exec, h] using Pool.exec_counts s.pool (a.request t.handle)
    · simp [NamedRequest.reaching, exec, h]

/-- A ticket names a slot exactly when it has the pool's name and its handle names the
slot. -/
theorem resolves_iff (s : Named) (t : Ticket) (i : Nat) :
    (s.exec (.present .resolve t)).2 = .slot i ↔
      t.name = s.name ∧ (∃ l, s.pool.kind = .tagged l) ∧ s.pool.Holds t.handle ∧
        i = t.handle.index := by
  rw [← resolve_ok_iff]
  by_cases h : t.name = s.name
  · simp only [exec, Access.request, Pool.exec, h, true_and, ite_true]
    rcases resolve s.pool t.handle with r | j <;> simp [eq_comm]
  · simp [exec, h]

/-- A ticket that was given back is refused for ever, as its handle is. -/
theorem released_refused {s : Named} {t : Ticket} {l : Nat} (hk : s.pool.kind = .tagged l)
    (hn : t.name = s.name) (hh : s.pool.Holds t.handle) (reqs : List NamedRequest) :
    ((((s.exec (.present .release t)).1).run reqs).exec (.present .resolve t)).2 =
      .refused .stale := by
  obtain ⟨p, hp⟩ : ∃ p, releaseHandle s.pool t.handle = .ok p := by
    have h1 : resolve s.pool t.handle = .ok t.handle.index :=
      (resolve_ok_iff ..).mpr ⟨⟨l, hk⟩, hh, rfl⟩
    unfold releaseHandle; rw [h1]
    exact (release_accepts_iff ..).mpr ⟨_, hh⟩
  have e : (s.exec (.present .release t)).1 = ⟨s.name, p⟩ := by
    simp [exec, hn, Access.request, Pool.exec, hp]
  have h2 := (stale_refused hk hh (releaseHandle_ok hp).2.2
    (reqs.filterMap (NamedRequest.reaching s.name))).1
  have h3 := run_pool reqs ⟨s.name, p⟩
  rw [e]
  simp only [exec]
  rw [ite_eq_left (by rw [run_name]; exact hn), h3]
  simp [Access.request, Pool.exec, h2]

end Named

end Cada.Pool

namespace Cada.Core.Pool

open Cada.Pool (Access Named NamedRequest Reply Handle Ticket State)

/-! ## Calls with a ticket -/

/-- **A pool refuses every ticket with a name other than the one it was started with**,
whatever calls came before, with tickets or without, and whatever is asked with it. Its
slots stay as they were. -/
theorem other_name_stale (c b f l n : UInt64) (s : Storage c b f l) (cs : List NamedCall)
    (a : Access) {name : UInt64} (hn : name ≠ n) (h : UInt64) :
    let q := cs.foldl NamedCall.run (start c b f l n s)
    let r := (NamedCall.present a name h).run q
    (NamedCall.present a name h).reply r = .refused .stale ∧ r.state = q.state := by
  intro q r
  have e : q.named = _ := named_run_eq cs (start c b f l n s)
  have k := named_call_eq q (.present a name h)
  rw [e] at k
  have := Named.other_name_refused (start c b f l n s).named
    (cs.map (NamedCall.request (start c b f l n s).limit)) a
    (t := ⟨name.toNat, .decode h.toNat⟩) (by
      show name.toNat ≠ (start c b f l n s).name
      rw [(start_eq c b f l n s).2.2]
      exact fun x => hn (UInt64.toNat_inj.mp x))
  simp only [NamedCall.request] at k
  rw [this, ← e] at k
  have k := Prod.mk.inj k
  exact ⟨k.2.symm, (congrArg Named.pool k.1).symm⟩

/-! ## The counts of the pool that runs -/

/-- Each compiled call, with a ticket or without, changes the number of held and of closed
slots by what it answers. A ticket with another name changes nothing. -/
theorem call_counts (p : Pool) (c : NamedCall) :
    match (c.request p.limit).reaching p.name with
    | some req => Cada.Pool.Counted p.state (c.run p).state req (c.reply (c.run p))
    | none => (c.run p).state = p.state := by
  have h := Named.exec_counts p.named (c.request p.limit)
  rw [named_call_eq] at h
  rcases e : (c.request p.limit).reaching p.name with _ | req
  · rw [show p.named.name = p.name from rfl, e] at h; exact congrArg Named.pool h
  · rw [show p.named.name = p.name from rfl, e] at h; exact h

/-- The compiled `take` succeeds as long as held and closed slots do not fill the pool, after
any calls, with tickets or without, that make fewer releases than a slot has generations. -/
theorem take_never_refuses (c b f l n : UInt64) (s : Storage c b f l) (cs : List NamedCall)
    (hr : Cada.Pool.releases (start c b f l n s).state
      ((cs.map (NamedCall.request b.toNat)).filterMap (NamedRequest.reaching n.toNat)) <
      l.toNat + 1 - f.toNat)
    (hn : (cs.foldl NamedCall.run (start c b f l n s)).state.liveCount +
      (cs.foldl NamedCall.run (start c b f l n s)).state.closedCount < c.toNat) :
    ∃ h, (take (cs.foldl NamedCall.run (start c b f l n s))).takeReply = .taken [h] := by
  obtain ⟨h1, h2, h3⟩ := start_eq c b f l n s
  have e : (cs.foldl NamedCall.run (start c b f l n s)).state = _ :=
    (congrArg Named.pool (named_run_eq cs _)).trans (Named.run_pool _ _)
  have k := take_eq (cs.foldl NamedCall.run (start c b f l n s))
  simp only [Pool.named, h2, h3] at e
  rw [e] at hn k
  obtain ⟨⟨h, s'⟩, e⟩ := Cada.Pool.take_succeeds h1 _ hr hn
  simp only [Cada.Pool.exec, e] at k
  exact ⟨h, (Prod.mk.inj k).2.symm⟩

end Cada.Core.Pool
