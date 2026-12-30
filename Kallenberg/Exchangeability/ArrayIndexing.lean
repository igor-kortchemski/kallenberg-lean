/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsArray
public import Kallenberg.Internal.Exchangeability.ArrayHatIndexing

/-! # Indices and coding functions for arrays

[kallenberg2021], Chapter 28. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg

/-! ### Checks of the index sets, the hats and the coding functions -/

section CodingChecks

variable {T E S : Type*} {d : ℕ∞}

/-- Check of the index sets: a finite set, enumerated in increasing order, is the set of the
components of that sequence. -/
theorem toSetIndex_toTupleIndex [LinearOrder T] (J : SetIndex T d) : J.toTupleIndex.toSetIndex = J := by
  exact Kallenberg.Internal.Exchangeability.toSetIndex_toTupleIndex J

/-- The index set `T̂^(d)` is countable if `T` is. -/
theorem instCountableTupleIndex [Countable T] : Countable (TupleIndex T d) := by
  exact Kallenberg.Internal.Exchangeability.instCountableTupleIndex

/-- Check of `arrayHat`, for a pair `(i, j)` of distinct indices:
`x̂_{ij} = (x_∅, x_i, x_j, x_{ij})`, as in formula (2) of Chapter 28. The entry `x_{ij}` is the same
for `(i, j)` and for `(j, i)`. -/
theorem arrayHat_pair [DecidableEq T] (x : SetIndex T (2 : ℕ) → E) (k : Fin 2 ↪ T) :
    arrayHat x ⟨2, le_rfl, k⟩ ∅ = x ⟨∅, by simp⟩ ∧
      arrayHat x ⟨2, le_rfl, k⟩ {0} = x ⟨{k 0}, by simp⟩ ∧
      arrayHat x ⟨2, le_rfl, k⟩ {1} = x ⟨{k 1}, by simp⟩ ∧
      arrayHat x ⟨2, le_rfl, k⟩ {0, 1} = x ⟨{k 0, k 1}, Nat.cast_le.2 Finset.card_le_two⟩ := by
  exact Kallenberg.Internal.Exchangeability.arrayHat_pair x k

/-- Check of `separateHat`, for a pair `(i, j)`, possibly with `i = j`: the entries are those of
formula (4) of Chapter 28, where the variable `ξ_i` of the row `i` and the variable `η_j` of the
column `j` are different entries of the array `x`. -/
theorem separateHat_pair (x : (Fin 2 → Option T) → E) (i j : T) :
    separateHat x ![some i, some j] ∅ = x ![none, none] ∧
      separateHat x ![some i, some j] {0} = x ![some i, none] ∧
      separateHat x ![some i, some j] {1} = x ![none, some j] ∧
      separateHat x ![some i, some j] {0, 1} = x ![some i, some j] := by
  exact Kallenberg.Internal.Exchangeability.separateHat_pair x i j

/-- Check of `CodingFamily.hat`: the entry of `f̂ x` for the set of all the positions is `f x`. -/
theorem codingFamily_hat_apply_univ (f : CodingFamily E S) (m : ℕ) (x : Finset (Fin m) → E) : f.hat m x Finset.univ = f m x := by
  exact Kallenberg.Internal.Exchangeability.codingFamily_hat_apply_univ f m x

/-- The function `f̂` is measurable if `f` is. -/
theorem measurable_codingFamily_hat [MeasurableSpace E] [MeasurableSpace S] {f : CodingFamily E S} (hf : ∀ m, Measurable (f m)) (m : ℕ) :
    Measurable (f.hat m) := by
  exact Kallenberg.Internal.Exchangeability.measurable_codingFamily_hat hf m

/-- Check of `CodingFamily.IsSymmetric`: the sum of all the arguments is symmetric; the sum of the
arguments for the single positions, weighted by the position, is not. -/
theorem codingFamily_isSymmetric_sum_and_not_codingFamily_isSymmetric_sum_mul_singleton :
    CodingFamily.IsSymmetric (fun m (x : Finset (Fin m) → ℝ) ↦ ∑ A, x A) ∧
      ¬ CodingFamily.IsSymmetric (fun m (x : Finset (Fin m) → ℝ) ↦ ∑ i : Fin m, (i : ℝ) * x {i}) := by
  exact Kallenberg.Internal.Exchangeability.codingFamily_isSymmetric_sum_and_not_codingFamily_isSymmetric_sum_mul_singleton

end CodingChecks

end Kallenberg

