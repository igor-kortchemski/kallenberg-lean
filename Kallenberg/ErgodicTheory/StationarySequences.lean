/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.Definitions
public import Kallenberg.Internal.ErgodicTheory.StationarySequenceChecks
public import Kallenberg.Internal.ErgodicTheory.ExtendedIntegralChecks
public import Kallenberg.Internal.ErgodicTheory.TwoSidedStationaryExtension
public import Kallenberg.Internal.ErgodicTheory.SubadditiveArrayBounds

/-! # Stationary sequences and two-sided extensions

[kallenberg2021], 25.1, 25.2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksSequences

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], before Lemma 25.1: a map `T` preserves the law of `ξ` iff `T ξ` and `ξ` have
the same law. -/
theorem measurePreserving_map_iff_identDistrib {ξ : Ω → S} (hξ : AEMeasurable ξ P) {T : S → S} (hT : Measurable T) :
    MeasurePreserving T (P.map ξ) (P.map ξ) ↔ IdentDistrib (T ∘ ξ) ξ P P := by
  exact Kallenberg.Internal.ErgodicTheory.measurePreserving_map_iff_identDistrib hξ hT

/-- [kallenberg2021], before Lemma 25.1: a sequence `ξ` is stationary iff `(ξ_1, ξ_2, …)` has the
law of `(ξ_0, ξ_1, …)`. The definition `IsStationaryProcess` asks this for the shifts by every `n`.
-/
theorem isStationaryProcess_iff_identDistrib_succ {ξ : ℕ → Ω → S} :
    IsStationaryProcess ξ P ↔ IdentDistrib (fun ω n ↦ ξ (n + 1) ω) (fun ω n ↦ ξ n ω) P P := by
  exact Kallenberg.Internal.ErgodicTheory.isStationaryProcess_iff_identDistrib_succ

/-- Check of `extIntegral`: for an integrable real function, it is the Bochner integral. For a real
random variable, it is the extended mean of its law. -/
theorem extIntegral_coe_eq_integral_and_eq_extMean {f : Ω → ℝ} :
    (Integrable f P → extIntegral (fun ω ↦ (f ω : EReal)) P = ((∫ ω, f ω ∂P : ℝ) : EReal)) ∧
      (AEMeasurable f P → extIntegral (fun ω ↦ (f ω : EReal)) P = (P.map f).extMean) := by
  exact Kallenberg.Internal.ErgodicTheory.extIntegral_coe_eq_integral_and_eq_extMean

/-- Check of `ENNReal.mulLogPow`: on real numbers it is `|x| (log₊ |x|)^m`, and for `m = 0` it is
the identity. -/
theorem mulLogPow_ofReal_abs_and_mulLogPow_zero :
    (∀ (r x : ℝ), 0 ≤ r → ENNReal.mulLogPow r (ENNReal.ofReal |x|) = ENNReal.ofReal (|x| * Real.posLog |x| ^ r)) ∧
      ∀ x : ℝ≥0∞, ENNReal.mulLogPow 0 x = x := by
  exact Kallenberg.Internal.ErgodicTheory.mulLogPow_ofReal_abs_and_mulLogPow_zero

omit [MeasurableSpace S] in
/-- Check of `Function.orderedIterate`: for two maps, it is `T_1^a T_2^b`. -/
theorem orderedIterate_two (T₁ T₂ : S → S) (a b : ℕ) (x : S) :
    Function.orderedIterate ![T₁, T₂] ![a, b] x = T₁^[a] (T₂^[b] x) := by
  exact Kallenberg.Internal.ErgodicTheory.orderedIterate_two T₁ T₂ a b x

/-- Check of `iteratedCondExp`: for two σ-fields, it is `E^{𝓖_1} (E^{𝓖_2} g)`. -/
theorem iteratedCondExp_two (𝓖₁ 𝓖₂ : MeasurableSpace Ω) (g : Ω → ℝ) :
    iteratedCondExp P [𝓖₁, 𝓖₂] g = P[P[g | 𝓖₂] | 𝓖₁] := by
  exact Kallenberg.Internal.ErgodicTheory.iteratedCondExp_two 𝓖₁ 𝓖₂ g

/-- [kallenberg2021], before Proposition 25.10: for a stationary sequence of integrable variables,
`sup_n S_n / n` is almost surely finite. -/
theorem ae_supAverage_lt_top [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξ : IsStationaryProcess ξ P) (hint : Integrable (ξ 0) P) :
    ∀ᵐ ω ∂P, supAverage ξ ω < ⊤ := by
  exact Kallenberg.Internal.ErgodicTheory.ae_supAverage_lt_top hξ hint

/-- Check of `IsStationarySubadditiveArray`, [kallenberg2021], before Theorem 25.20: the sums
`η_{j+1} + ⋯ + η_k` of a stationary sequence satisfy the hypotheses (5) to (7). In Lean the sum is
over `j ≤ i < k`. -/
theorem isStationarySubadditiveArray_sum {η : ℕ → Ω → ℝ} (hη : IsStationaryProcess η P) :
    IsStationarySubadditiveArray (fun j k ω ↦ ∑ i ∈ Finset.Ico j k, η i ω) P := by
  exact Kallenberg.Internal.ErgodicTheory.isStationarySubadditiveArray_sum hη

/-- Check of `IsStationarySubadditiveArray`, [kallenberg2021], before Theorem 25.20: a sub-additive
array whose law does not change under the simultaneous shift of the two indices satisfies the
hypotheses (5) to (7). -/
theorem isStationarySubadditiveArray_of_identDistrib_succ {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IdentDistrib (fun ω (q : {q : ℕ × ℕ // q.1 < q.2}) ↦ ξ (q.1.1 + 1) (q.1.2 + 1) ω)
      (fun ω (q : {q : ℕ × ℕ // q.1 < q.2}) ↦ ξ q.1.1 q.1.2 ω) P P)
    (hsub : ∀ m n, 0 < m → m < n → ∀ᵐ ω ∂P, ξ 0 n ω ≤ ξ 0 m ω + ξ m n ω) : IsStationarySubadditiveArray ξ P := by
  exact Kallenberg.Internal.ErgodicTheory.isStationarySubadditiveArray_of_identDistrib_succ hξ hsub

end ChecksSequences

/-! ### 25.1 and 25.2: stationarity, two-sided extension -/

section Stationarity

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type v} [MeasurableSpace S] {S' : Type*} [MeasurableSpace S']

/-- [kallenberg2021], Lemma 25.1 (i): `T ξ` has the law of `ξ` iff the sequence `ξ, T ξ, T² ξ, …` is
stationary. -/
theorem identDistrib_comp_iff_isStationaryProcess_iterate {ξ : Ω → S} {T : S → S} (hT : Measurable T) :
    IdentDistrib (T ∘ ξ) ξ P P ↔ IsStationaryProcess (fun n ω ↦ T^[n] (ξ ω)) P := by
  exact Kallenberg.Internal.ErgodicTheory.identDistrib_comp_iff_isStationaryProcess_iterate hT

/-- [kallenberg2021], Lemma 25.1 (ii): if `T ξ` has the law of `ξ`, then the sequence
`f(ξ), f(T ξ), f(T² ξ), …` is stationary for every measurable function `f`, with values in any
measurable space. -/
theorem isStationaryProcess_comp_iterate {ξ : Ω → S} {T : S → S} (hT : Measurable T) (h : IdentDistrib (T ∘ ξ) ξ P P) {f : S → S'}
    (hf : Measurable f) : IsStationaryProcess (fun n ω ↦ f (T^[n] (ξ ω))) P := by
  exact Kallenberg.Internal.ErgodicTheory.isStationaryProcess_comp_iterate hT h hf

/-- [kallenberg2021], Lemma 25.1 (iii): every stationary sequence `η` in `S` has the form
`η_n = f(T^n ξ)` of the second part, for every `ω`. The random element `ξ` has values in the space
of the sequences in `S`. -/
theorem exists_eq_comp_iterate_of_isStationaryProcess {η : ℕ → Ω → S} (hη : ∀ n, Measurable (η n)) (h : IsStationaryProcess η P) :
    ∃ (ξ : Ω → ℕ → S) (T : (ℕ → S) → ℕ → S) (f : (ℕ → S) → S), Measurable ξ ∧ Measurable T ∧ Measurable f ∧
      IdentDistrib (T ∘ ξ) ξ P P ∧ ∀ n ω, η n ω = f (T^[n] (ξ ω)) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_eq_comp_iterate_of_isStationaryProcess hη h

/-- [kallenberg2021], after Lemma 25.1: if `ξ_0, ξ_1, …` is stationary, then so is the sequence
`η_n = f(ξ_n, ξ_{n+1}, …)`, for every measurable function `f` of a sequence. -/
theorem isStationaryProcess_comp_future {ξ : ℕ → Ω → S} (h : IsStationaryProcess ξ P) {f : (ℕ → S) → S'} (hf : Measurable f) :
    IsStationaryProcess (fun n ω ↦ f fun k ↦ ξ (n + k) ω) P := by
  exact Kallenberg.Internal.ErgodicTheory.isStationaryProcess_comp_future h hf

/-- [kallenberg2021], Lemma 25.2: a stationary sequence `ξ_0, ξ_1, …` in a Borel space extends to a
stationary sequence `η` indexed by `ℤ`. The book assumes that randomization variables exist. Here
`η` is defined on an extension `Ω'` of the probability space, with projection `π`, and
`η_n = ξ_n ∘ π` everywhere for `n ≥ 0`. -/
theorem exists_extension_isStationaryProcess_int [IsProbabilityMeasure P] [StandardBorelSpace S] {ξ : ℕ → Ω → S}
    (hξ : ∀ n, Measurable (ξ n)) (h : IsStationaryProcess ξ P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η : ℤ → Ω' → S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (η n)) ∧
        IsStationaryProcess η P' ∧ ∀ (n : ℕ) (ω : Ω'), η n ω = ξ n (π ω) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_extension_isStationaryProcess_int hξ h

end Stationarity

end Kallenberg

