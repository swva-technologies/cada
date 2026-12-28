-- SPDX-License-Identifier: MIT
import Cada.BlockTree.Cheapest.Spec

/-!
# Block tree: a number of splits that is always enough

For a grant every split is a kernel call that makes two objects, and a caller sets room for
them aside before the first call. `splits` says how many it takes when no merge is needed, and
refuses otherwise.

`mostSplits s demands` is a number for every list. It is `splits` where that accepts.
Otherwise it is a bound: a split divides a free block, so a demand of order `k` takes at most
as many as the largest free block is above `k`, and all of them together no more than the
blocks that can still be divided.

`splitsLeft` is how many splits it takes in fact, if the kernel accepts every step.
-/

namespace Cada.BlockTree

/-- Order of the largest free block, or 0 when nothing is free. -/
def State.largestFree (s : State) : Nat := s.free.foldr (fun b m => max b.order m) 0

/-- A number of splits that is enough to take all the demands, in the order given, whatever
the kernel answers. -/
def mostSplits (s : State) (demands : List Demand) : Nat :=
  match splits s demands with
  | .ok n => n
  | .error _ =>
    min (s.config.maxNodes - s.nodes) (demands.map fun d => s.largestFree - d.order).sum

/-- The steps that the kernel accepted: all, but for a last one that it refused. -/
def Drive.made {κ : Type} (d : Drive κ) : List Step :=
  match d.result with
  | .error (.failed _) => d.trace.dropLast
  | _ => d.trace

/-- A kernel that accepts every step. -/
def willing : Unit → Step → Unit × Bool := fun _ _ => ((), true)

/-- The splits that taking the demands in the order given makes, with the loop that asks
`next`, if the kernel accepts every step. A demand that is refused takes no step. -/
def splitsLeft (next : State → Nat → Except Refusal Step) : State → List Demand → Nat
  | _, [] => 0
  | s, d :: rest =>
    let r := driveBy next willing d.order (s.config.stepBound d.order) () s
    r.trace.countP (·.isSplit) + splitsLeft next r.state rest

end Cada.BlockTree
