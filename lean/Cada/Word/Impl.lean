-- SPDX-License-Identifier: MIT

/-!
# Bits of a machine word

`lowest` finds the lowest set bit. It asks the processor and checks the answer,
so the compiler's built-in is not trusted: `guess` is opaque to every proof, and
a wrong guess costs only time.
-/

namespace Cada.Core

/-- The processor's count of trailing zeros. Nothing is known about its answer. This
form of the built-in has a defined result for 0 as well, so the C is defined on every
word. -/
@[extern c inline "((uint64_t)__builtin_ctzg((uint64_t)#1, 64))"]
opaque guess (x : UInt64) : UInt64

/-- One step of a binary search: skips the `w` bits from `c` on if they are all 0.
`mask` has the low `w` bits set. -/
@[inline] def skip (x c w mask : UInt64) : UInt64 :=
  if (x >>> c) &&& mask = 0 then c + w else c

/-- The lowest set bit by binary search, without the processor's help. It is
written without a loop so that a core that never needs it saves no registers for
a call to it. -/
@[inline] def search (x : UInt64) : UInt64 :=
  let c := skip x 0 32 0xffffffff
  let c := skip x c 16 0xffff
  let c := skip x c 8 0xff
  let c := skip x c 4 0xf
  let c := skip x c 2 0x3
  skip x c 1 0x1

/-- The lowest set bit of a word that is not 0. -/
@[inline] def lowest (x : UInt64) : UInt64 :=
  let c := guess x &&& 63
  -- Bit `c` is the lowest exactly when shifting it to the top leaves it alone.
  if x <<< (63 - c) = 0x8000000000000000 then c else search x

/-- A word with bit `c` alone. -/
@[inline] def single (c : UInt64) : UInt64 := 1 <<< c

/-- Word `k` of a bitmap whose first `n` bits are set. -/
@[inline] def ones (n k : UInt64) : UInt64 :=
  if (k <<< 6) + 64 ≤ n then 0xffffffffffffffff
  else if k <<< 6 < n then single (n - (k <<< 6)) - 1
  else 0

/-- `x` without its lowest set bit. -/
@[inline] def dropLowest (x : UInt64) : UInt64 := x &&& (x - 1)

end Cada.Core
