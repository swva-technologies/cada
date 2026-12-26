-- SPDX-License-Identifier: MIT
import Cada.Memory.Impl

/-!
# Memory the caller supplies: what a load and a store do

`read` is a word for specifications. A load gives it, and a store changes it at one place.
-/

namespace Cada.Core

namespace Mem

/-- Word `j`, for specifications: 0 outside the memory. -/
noncomputable def read (m : Mem) (j : Nat) : UInt64 := m.words.getD j 0

@[simp] theorem get_eq (m : Mem) (i : UInt64) (h : i.toNat < m.size) :
    m.get i h = m.read i.toNat := by
  have h' : i.toNat < m.words.size := h
  unfold get read
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h']; rfl

@[simp] theorem size_set (m : Mem) (i v : UInt64) (h : i.toNat < m.size) :
    (m.set i v h).size = m.size := Array.size_set h

@[simp] theorem read_set (m : Mem) (i v : UInt64) (h : i.toNat < m.size) (j : Nat) :
    (m.set i v h).read j = if j = i.toNat then v else m.read j := by
  have h' : i.toNat < m.words.size := h
  show (m.words.set i.toNat v h').getD j 0 = if j = i.toNat then v else m.words.getD j 0
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_set h', Array.getD_eq_getD_getElem?]
  by_cases e : j = i.toNat
  · subst e; simp
  · rw [ite_eq_right (fun x => e x.symm), ite_eq_right e]

end Mem

end Cada.Core
