/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Tactic.SplitIfs

/-! # Order embeddings of the integers that move the integers below a level

`shiftBelow c n` fixes the integers `z ≥ c` and sends `z < c` to `z - n`: it opens a gap of `n`
integers below `c`. It is used to compare a contractable array on the finite sets of integers with
its restrictions. -/

@[expose] public section

namespace Kallenberg.Internal.Exchangeability

/-- The order embedding of `ℤ` that fixes the integers `z ≥ c` and sends `z < c` to `z - n`. -/
def shiftBelow (c : ℤ) (n : ℕ) : ℤ ↪o ℤ :=
  OrderEmbedding.ofStrictMono (fun z ↦ if z < c then z - n else z) fun a b hab ↦ by
    dsimp only
    split_ifs <;> omega

/-- The value of `shiftBelow c n` below `c`. -/
theorem shiftBelow_of_lt {c : ℤ} (n : ℕ) {z : ℤ} (h : z < c) : shiftBelow c n z = z - n := ite_eq_left h

/-- The integers `z ≥ c` are fixed by `shiftBelow c n`. -/
theorem shiftBelow_of_le {c : ℤ} (n : ℕ) {z : ℤ} (h : c ≤ z) : shiftBelow c n z = z := ite_eq_right (not_lt.2 h)

end Kallenberg.Internal.Exchangeability
