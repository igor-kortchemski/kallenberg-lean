/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.ArrayIndex

/-! # Auxiliary results

Checks of the index sets, of the hats and of the coding functions; measurability of the hats.

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArrayIndexing`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Kallenberg
namespace Internal.Exchangeability

section CodingChecks

variable {T E S : Type*} {d : ℕ∞}

/-- Congruence of coding functions for the identification of two equal arities: if two arrays of
arguments agree under the cast between `Fin n` and `Fin n'`, then the coding function takes the same
value on them. -/
theorem coding_congr (f : CodingFamily E S) {n n' : ℕ} (h : n = n')
    (u : Finset (Fin n) → E) (u' : Finset (Fin n') → E)
    (hu : ∀ A, u A = u' (A.map (finCongr h).toEmbedding)) :
    f n u = f n' u' := by
  subst h
  apply congrArg (f n)
  funext A
  simpa [Finset.map_refl] using hu A

/-- The map on hats induced by an injective map of the index set. -/
theorem arrayHat_map {T T' E : Type*} {d : ℕ∞} (p : T ↪ T') (x : SetIndex T' d → E)
    (k : TupleIndex T d) :
    arrayHat (fun J ↦ x (J.map p)) k = arrayHat x (k.map p) := by
  funext A
  simp only [arrayHat, SetIndex.map, TupleIndex.map]
  apply congrArg x
  apply Subtype.ext
  exact Finset.map_map k.toEmbedding p A

/-- The hat `x ↦ x̂_k` is measurable when `x` takes values in a measurable space. -/
theorem measurable_arrayHat {T E : Type*} [MeasurableSpace E] {d : ℕ∞}
    (k : TupleIndex T d) :
    Measurable fun (x : SetIndex T d → E) ↦ arrayHat x k := by
  exact measurable_pi_iff.mpr (fun A => by
    change Measurable fun (x : SetIndex T d → E) => x ⟨A.map k.toEmbedding,
      le_trans (by simpa using Finset.card_le_univ A) k.length_le⟩
    exact measurable_pi_apply _)

/-- The separate hat `x ↦ x̂_k` is measurable when `x` takes values in a measurable space. -/
theorem measurable_separateHat {ι T E : Type*} [DecidableEq ι] [MeasurableSpace E]
    (k : ι → Option T) :
    Measurable fun (x : (ι → Option T) → E) ↦ separateHat x k := by
  exact measurable_pi_iff.mpr (fun A => measurable_pi_apply (fun i ↦ if i ∈ A then k i else none))

/-- Check of the index sets: a finite set, enumerated in increasing order, is the set of the
components of that sequence. -/
theorem toSetIndex_toTupleIndex [LinearOrder T] (J : SetIndex T d) : J.toTupleIndex.toSetIndex = J := by
  apply Subtype.ext
  change Finset.univ.map (J.1.orderEmbOfFin rfl).toEmbedding = J.1
  exact Finset.map_orderEmbOfFin_univ J.1 rfl

/-- The index set `T̂^(d)` is countable if `T` is. -/
theorem instCountableTupleIndex [Countable T] : Countable (TupleIndex T d) := by
  refine Function.Injective.countable (f := fun k : TupleIndex T d =>
    (⟨k.length, (k.toEmbedding : Fin k.length → T)⟩ : Σ n : ℕ, Fin n → T)) ?_
  rintro ⟨n, hn, f⟩ ⟨m, hm, g⟩ h
  simp only [Sigma.mk.injEq] at h
  obtain ⟨rfl, hfg⟩ := h
  have hf : f = g := Function.Embedding.ext (fun x => congrFun (eq_of_heq hfg) x)
  subst hf
  rfl

/-- Check of `arrayHat` for a pair of distinct indices. -/
theorem arrayHat_pair [DecidableEq T] (x : SetIndex T (2 : ℕ) → E) (k : Fin 2 ↪ T) :
    arrayHat x ⟨2, le_rfl, k⟩ ∅ = x ⟨∅, by simp⟩ ∧
      arrayHat x ⟨2, le_rfl, k⟩ {0} = x ⟨{k 0}, by simp⟩ ∧
      arrayHat x ⟨2, le_rfl, k⟩ {1} = x ⟨{k 1}, by simp⟩ ∧
      arrayHat x ⟨2, le_rfl, k⟩ {0, 1} = x ⟨{k 0, k 1}, Nat.cast_le.2 Finset.card_le_two⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply congrArg x <;>
    apply Subtype.ext <;>
    simp

/-- Check of `separateHat` for a pair of indices, possibly equal. -/
theorem separateHat_pair (x : (Fin 2 → Option T) → E) (i j : T) :
    separateHat x ![some i, some j] ∅ = x ![none, none] ∧
      separateHat x ![some i, some j] {0} = x ![some i, none] ∧
      separateHat x ![some i, some j] {1} = x ![none, some j] ∧
      separateHat x ![some i, some j] {0, 1} = x ![some i, some j] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply congrArg x <;>
    funext t <;>
    fin_cases t <;>
    simp

/-- Check of `CodingFamily.hat`: the entry of `f̂ x` for the set of all the positions is `f x`. -/
theorem codingFamily_hat_apply_univ (f : CodingFamily E S) (m : ℕ) (x : Finset (Fin m) → E) :
    f.hat m x Finset.univ = f m x := by
  unfold CodingFamily.hat
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by simp
  refine coding_congr f hcard
    (fun A => x (A.map ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl).toEmbedding)) x ?_
  intro A
  apply congrArg x
  have hemb : Finset.orderEmbOfFin (Finset.univ : Finset (Fin m)) rfl =
      (Fin.castOrderIso hcard).toOrderEmbedding := by
    symm
    exact Finset.orderEmbOfFin_unique' (s := (Finset.univ : Finset (Fin m)))
      (f := (Fin.castOrderIso hcard).toOrderEmbedding) rfl (fun x => Finset.mem_univ _)
  rw [hemb]
  rfl

/-- The function `f̂` is measurable if `f` is. -/
theorem measurable_codingFamily_hat [MeasurableSpace E] [MeasurableSpace S]
    {f : CodingFamily E S} (hf : ∀ m, Measurable (f m)) (m : ℕ) :
    Measurable (f.hat m) := by
  exact measurable_pi_iff.mpr (fun J => by
    unfold CodingFamily.hat
    refine (hf J.card).comp ?_
    exact measurable_pi_iff.mpr (fun A => measurable_pi_apply (A.map (J.orderEmbOfFin rfl).toEmbedding)))

/-- Check of `CodingFamily.IsSymmetric`: the sum of all the arguments is symmetric; the sum of the
singleton arguments weighted by their position is not. -/
theorem codingFamily_isSymmetric_sum_and_not_codingFamily_isSymmetric_sum_mul_singleton :
    CodingFamily.IsSymmetric (fun m (x : Finset (Fin m) → ℝ) ↦ ∑ A, x A) ∧
      ¬ CodingFamily.IsSymmetric (fun m (x : Finset (Fin m) → ℝ) ↦ ∑ i : Fin m, (i : ℝ) * x {i}) := by
  constructor
  · intro m p x
    simpa [Equiv.finsetCongr_apply] using
      (Equiv.sum_comp (Equiv.finsetCongr p) (fun A : Finset (Fin m) => x A))
  · intro h
    let x : Finset (Fin 2) → ℝ := fun A => if A = {0} then 1 else 0
    let p : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have h2 := h 2 p x
    simp [Fin.sum_univ_two, x, p] at h2

end CodingChecks

end Internal.Exchangeability
end Kallenberg
