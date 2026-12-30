/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Internal.Compensator.ClassD
public import Kallenberg.Internal.Compensator.Rao
public import Kallenberg.Internal.Compensator.InaccessibleTimes
public import Kallenberg.Internal.Compensator.Meyer

/-! # The Doob–Meyer decomposition

[kallenberg2021], 10.5 to 10.9. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### 10.5: the Doob–Meyer decomposition -/

section DoobMeyer

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 10.5: an adapted process is a right-continuous local sub-martingale
iff it is almost surely the sum of a right-continuous local martingale and of a locally integrable,
predictable increasing process. -/
theorem isLocalSubmartingale_iff_exists_isDoobMeyerDecomposition (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) :
    (IsLocalSubmartingale 𝓕 P X ∧ ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) ↔
      ∃ M A : ℝ≥0 → Ω → ℝ, IsDoobMeyerDecomposition 𝓕 P X M A := by
  exact Kallenberg.Internal.Compensator.isLocalSubmartingale_iff_exists_isDoobMeyerDecomposition h𝓕 hX

/-- [kallenberg2021], Theorem 10.5, uniqueness: the processes `M` and `A` are unique, almost surely
at all times together. -/
theorem isDoobMeyerDecomposition_unique (h𝓕 : 𝓕.IsCompleteFor P) {X M A M' A' : ℝ≥0 → Ω → ℝ}
    (h : IsDoobMeyerDecomposition 𝓕 P X M A) (h' : IsDoobMeyerDecomposition 𝓕 P X M' A') :
    Indistinguishable P M M' ∧ Indistinguishable P A A' := by
  exact Kallenberg.Internal.Compensator.isDoobMeyerDecomposition_unique h𝓕 h h'

/-- [kallenberg2021], after Theorem 10.5: for an adapted process `X`, the process `A` of a
decomposition `X = M + A` is a compensator of `X`, and conversely. -/
theorem isCompensator_iff_exists_isDoobMeyerDecomposition (h𝓕 : 𝓕.IsCompleteFor P) {X A : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) :
    IsCompensator 𝓕 P X A ↔ ∃ M : ℝ≥0 → Ω → ℝ, IsDoobMeyerDecomposition 𝓕 P X M A := by
  exact Kallenberg.Internal.Compensator.isCompensator_iff_exists_isDoobMeyerDecomposition h𝓕 hX

/-- [kallenberg2021], after Theorem 10.5: a right-continuous local sub-martingale has a compensator,
and two compensators are indistinguishable. -/
theorem exists_isCompensator_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalSubmartingale 𝓕 P X) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    (∃ A : ℝ≥0 → Ω → ℝ, IsCompensator 𝓕 P X A) ∧
      ∀ A A' : ℝ≥0 → Ω → ℝ, IsCompensator 𝓕 P X A → IsCompensator 𝓕 P X A' → Indistinguishable P A A' := by
  exact Kallenberg.Internal.Compensator.exists_isCompensator_and_unique h𝓕 hX hrc

end DoobMeyer

/-! ### 10.6 and 10.7: class (D) and the preliminary decomposition -/

section ClassD

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 10.6: a right-continuous local sub-martingale with `X_0 = 0` is locally
of class (D): the stopped processes `X^{τ_n}` are of class (D) for some localizing sequence. -/
theorem exists_isLocalizingSequence_isClassD {X : ℝ≥0 → Ω → ℝ} (hX : IsLocalSubmartingale 𝓕 P X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) (hX0 : X 0 =ᵐ[P] 0) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ n, IsClassD 𝓕 P (stoppedProcess X (τ n)) := by
  exact Kallenberg.Internal.Compensator.exists_isLocalizingSequence_isClassD hX hrc hX0

/-- [kallenberg2021], Lemma 10.6, for an arbitrary initial value: a right-continuous local
sub-martingale is locally of class (D), in the centered sense of `IsLocallyClassD`. -/
theorem isLocallyClassD_of_isLocalSubmartingale {X : ℝ≥0 → Ω → ℝ} (hX : IsLocalSubmartingale 𝓕 P X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) : IsLocallyClassD 𝓕 P X := by
  exact Kallenberg.Internal.Compensator.isLocallyClassD_of_isLocalSubmartingale hX hrc

/-- [kallenberg2021], Lemma 10.7: a right-continuous sub-martingale of class (D) is almost surely
the sum of a uniformly integrable martingale and of a natural increasing process. The value `X_0` is
arbitrary. -/
theorem exists_martingale_add_isNatural (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) (hD : IsClassD 𝓕 P X) :
    ∃ M A : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P ∧ UniformIntegrable M 1 P ∧ (∀ ω, IsCadlag fun t ↦ M t ω) ∧
      IsNatural 𝓕 P A ∧ Indistinguishable P X fun t ω ↦ M t ω + A t ω := by
  exact Kallenberg.Internal.Compensator.exists_martingale_add_isNatural h𝓕 hX hrc hD

end ClassD

/-! ### 10.8 and 10.9: totally inaccessible times -/

section Inaccessible

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 10.8, the existence implicit in its statement: for every random time
`τ`, the conditional probabilities `P(τ ≤ t | 𝓕 t)` have an adapted version with right-continuous
paths. -/
theorem exists_isRightContinuous_condExp_le (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ) :
    ∃ X : ℝ≥0 → Ω → ℝ, Adapted 𝓕 X ∧ (∀ ω, IsRightContinuous fun t ↦ X t ω) ∧
      ∀ t : ℝ≥0, X t =ᵐ[P] P[{ω | τ ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t] := by
  exact Kallenberg.Internal.Compensator.exists_isRightContinuous_condExp_le h𝓕 hτ

/-- [kallenberg2021], Lemma 10.8, formula (3): let `τ` be totally inaccessible, `τ_n = 2⁻ⁿ [2ⁿ τ]`,
and let `X^n` be any almost surely right-continuous version of `P(τ_n ≤ t | 𝓕 t)`. Then, almost
surely, `X^n_t` converges to `1 {τ ≤ t}`, uniformly over all `t ≥ 0`. The supremum is taken in
`[0, ∞]`. -/
theorem tendsto_iSup_condExp_dyadicFloor (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsTotallyInaccessibleTime 𝓕 P τ) {X : ℕ → ℝ≥0 → Ω → ℝ}
    (hX : ∀ n (t : ℝ≥0), X n t =ᵐ[P] P[{ω | dyadicFloor n τ ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t])
    (hrc : ∀ n, ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X n t ω) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ⨆ t : ℝ≥0, ENNReal.ofReal |X n t ω - {ω | τ ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω|)
      atTop (𝓝 0) := by
  exact Kallenberg.Internal.Compensator.tendsto_iSup_condExp_dyadicFloor h𝓕 hτ hX hrc

/-- [kallenberg2021], Lemma 10.9: a natural increasing process has almost surely no jump at a
totally inaccessible time `τ`, where `τ` is finite. -/
theorem ae_pathJump_eq_zero_of_isNatural (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsTotallyInaccessibleTime 𝓕 P τ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω = t → pathJump (fun s ↦ A s ω) t = 0 := by
  exact Kallenberg.Internal.Compensator.ae_pathJump_eq_zero_of_isNatural h𝓕 hA hτ

end Inaccessible

end Kallenberg

