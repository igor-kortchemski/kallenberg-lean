/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.JumpPathDecomposition
public import Kallenberg.Internal.Semimartingales.PredictableIntegralMeasurability
public import Kallenberg.Internal.Semimartingales.PredictableLeftLimits
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.Semimartingales.LocalMeanSquareMartingales
public import Kallenberg.Internal.Semimartingales.MartingaleHilbertSpace

/-! # Predictable processes and compensators

[kallenberg2021], Chapter 20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions -/

section PathChecks

variable {Ω : Type*}

/-- Check of `leftLimProcess`: for a path with left limits, `X_-` is the process of left limits,
`X_{0-} = X_0`, and `X = X_- + ΔX`. -/
theorem tendsto_leftLimProcess_and_eq_add_pathJump {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hX : IsCadlag fun t ↦ X t ω) :
    (∀ t, Tendsto (fun s ↦ X s ω) (𝓝[<] t) (𝓝 (leftLimProcess X t ω))) ∧ leftLimProcess X 0 ω = X 0 ω ∧
      ∀ t, X t ω = leftLimProcess X t ω + pathJump (fun s ↦ X s ω) t := by
  exact Kallenberg.Internal.Semimartingales.tendsto_leftLimProcess_and_eq_add_pathJump hX

/-- Check of `finiteVariationContinuousPart`: for a right-continuous path of locally finite
variation, the jumps are absolutely summable on bounded intervals, `A^c` is continuous, of locally
finite variation, with `A^c_0 = A_0`, and an integral with respect to `A` is the integral with
respect to `A^c` plus the sum over the jumps. -/
theorem continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hA : LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ) (hrc : IsRightContinuous fun t ↦ A t ω) :
    (∀ t : ℝ≥0, Summable fun s : Set.Iic t ↦ |pathJump (fun r ↦ A r ω) (s : ℝ≥0)|) ∧
      (Continuous fun t ↦ finiteVariationContinuousPart A t ω) ∧ finiteVariationContinuousPart A 0 ω = A 0 ω ∧
      LocallyBoundedVariationOn (fun t ↦ finiteVariationContinuousPart A t ω) Set.univ ∧
      ∀ (v : ℝ≥0 → ℝ) (t : ℝ≥0), IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ A s ω) →
        pathIntegral v (fun s ↦ A s ω) t = pathIntegral v (fun s ↦ finiteVariationContinuousPart A s ω) t +
          ∑' s : Set.Iic t, v s * pathJump (fun r ↦ A r ω) (s : ℝ≥0) := by
  exact Kallenberg.Internal.Semimartingales.continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum hA hrc

end PathChecks

section ProcessChecks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Check of `HasLocallyIntegrableVariation`: for an increasing process it is the local
integrability of Chapter 10. -/
theorem hasLocallyIntegrableVariation_iff_of_isIncreasingProcess {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) :
    HasLocallyIntegrableVariation 𝓕 P A ↔ HasLocallyIntegrableLimit 𝓕 P A := by
  exact Kallenberg.Internal.Semimartingales.hasLocallyIntegrableVariation_iff_of_isIncreasingProcess hA

variable [IsProbabilityMeasure P]

/-- Check of `IsLocalL2Martingale`: a variable `ξ` of `𝓕 0` kept constant in time is a local
`L²`-martingale iff it is in `L²`. It is always a local martingale. -/
theorem isLocalL2Martingale_const_iff {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    IsLocalL2Martingale 𝓕 P (fun _ ↦ ξ) ↔ MemLp ξ 2 P := by
  exact Kallenberg.Internal.Semimartingales.isLocalL2Martingale_const_iff hξ

variable [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Check of `IsPredictableProcess`: a process with right-continuous paths for every `ω` which is
indistinguishable from a predictable process is measurable for the predictable σ-field. -/
theorem isPredictableProcess_iff_of_isRightContinuous (h𝓕 : 𝓕.IsCompleteFor P) {V : ℝ≥0 → Ω → ℝ}
    (hrc : ∀ ω, IsRightContinuous fun t ↦ V t ω) : IsPredictableProcess 𝓕 P V ↔ IsStronglyPredictable 𝓕 V := by
  exact Kallenberg.Internal.Semimartingales.isPredictableProcess_iff_of_isRightContinuous h𝓕 hrc

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], after Theorem 20.4: for an adapted process `X`, with almost surely
right-continuous paths with left limits, the process `X_-` is locally bounded and predictable. -/
theorem isLocallyBoundedPredictable_leftLimProcess (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) : IsLocallyBoundedPredictable 𝓕 P (leftLimProcess X) := by
  exact Kallenberg.Internal.Semimartingales.isLocallyBoundedPredictable_leftLimProcess h𝓕 hX hcad

omit [IsProbabilityMeasure P] in
/-- Check of `IsLocallyBoundedPredictable`, for Theorem 20.7: for an adapted regular process `X` in
`ℝ^d` and a continuous function `g`, the process `g (X_-)` is locally bounded and predictable. -/
theorem isLocallyBoundedPredictable_comp_leftLimProcess (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : ∀ i, Adapted 𝓕 fun t ω ↦ X t ω i) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) {g : (Fin d → ℝ) → ℝ}
    (hg : Continuous g) : IsLocallyBoundedPredictable 𝓕 P fun t ω ↦ g (leftLimProcess X t ω) := by
  exact Kallenberg.Internal.Semimartingales.isLocallyBoundedPredictable_comp_leftLimProcess h𝓕 hX hcad hg

/-- Check of `IsSignedCompensator`: for an increasing process `A` it is the notion of Chapter 10. -/
theorem isSignedCompensator_iff_isCompensator (h𝓕 : 𝓕.IsCompleteFor P) {X A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) :
    IsSignedCompensator 𝓕 P X A ↔ IsCompensator 𝓕 P X A := by
  exact Kallenberg.Internal.Semimartingales.isSignedCompensator_iff_isCompensator h𝓕 hA

/-- [kallenberg2021], before Theorem 20.4: an adapted regular process `A` of locally integrable
variation has a compensator. The compensator of any process is almost surely unique. -/
theorem exists_isSignedCompensator_and_unique (h𝓕 : 𝓕.IsCompleteFor P) :
    (∀ A : ℝ≥0 → Ω → ℝ, Adapted 𝓕 A → (∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) → HasLocallyIntegrableVariation 𝓕 P A →
      ∃ B : ℝ≥0 → Ω → ℝ, IsSignedCompensator 𝓕 P A B) ∧
      ∀ X B B' : ℝ≥0 → Ω → ℝ, IsSignedCompensator 𝓕 P X B → IsSignedCompensator 𝓕 P X B' → Indistinguishable P B B' := by
  exact Kallenberg.Internal.Semimartingales.exists_isSignedCompensator_and_unique h𝓕

/-- The paths of the chapter: a local martingale with almost surely right-continuous paths has
almost surely left limits too. -/
theorem ae_isCadlag_of_isLocalMartingale {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := by
  exact Kallenberg.Internal.Semimartingales.ae_isCadlag_of_isLocalMartingale hM hrc

/-- [kallenberg2021], start of Chapter 20: a local `L²`-martingale is a local martingale with
regular paths and `M_0` in `L²`, and the local `L²`-martingales form a linear space. -/
theorem isLocalMartingale_and_linear_of_isLocalL2Martingale (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    (hN : IsLocalL2Martingale 𝓕 P N) :
    (IsLocalMartingale 𝓕 P M ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) ∧ MemLp (M 0) 2 P) ∧
      ∀ a b : ℝ, IsLocalL2Martingale 𝓕 P fun t ω ↦ a * M t ω + b * N t ω := by
  exact Kallenberg.Internal.Semimartingales.isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hN

/-- [kallenberg2021], start of Chapter 20: the class `𝓜²` is the Hilbert space of the variables of
`L²` that are measurable for `⋁_t 𝓕 t`. Such a variable `ξ` is the limit `M_∞` of a martingale `M`
of `𝓜²`, almost surely unique, with norm `‖M_∞‖₂ = sup_t ‖M_t‖₂`, and conversely. -/
theorem mem_lpMeas_iff_exists_isL2BoundedMartingale_and_unique (h𝓕 : 𝓕.IsCompleteFor P) (ξ : Lp ℝ 2 P) :
    (ξ ∈ lpMeas ℝ ℝ (⨆ t, 𝓕 t) 2 P ↔ ∃ M : ℝ≥0 → Ω → ℝ, IsL2BoundedMartingale 𝓕 P M ∧
      ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) ∧
      ∀ M M' : ℝ≥0 → Ω → ℝ, IsL2BoundedMartingale 𝓕 P M → IsL2BoundedMartingale 𝓕 P M' →
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) → (∀ᵐ ω ∂P, Tendsto (fun t ↦ M' t ω) atTop (𝓝 (ξ ω))) →
          Indistinguishable P M M' ∧ ‖ξ‖ₑ = ⨆ t, eLpNorm (M t) 2 P := by
  exact Kallenberg.Internal.Semimartingales.mem_lpMeas_iff_exists_isL2BoundedMartingale_and_unique h𝓕 ξ

/-- [kallenberg2021], start of Chapter 20: `𝓜²` is complete, and `𝓜²_0`, given by the condition
`M_0 = 0`, is a closed subspace. Both are seen here as sets of terminal variables in `L²`. -/
theorem isClosed_terminal_isL2BoundedMartingale (h𝓕 : 𝓕.IsCompleteFor P) :
    IsClosed {ξ : Lp ℝ 2 P | ∃ M : ℝ≥0 → Ω → ℝ, IsL2BoundedMartingale 𝓕 P M ∧
      ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))} ∧
      IsClosed {ξ : Lp ℝ 2 P | ∃ M : ℝ≥0 → Ω → ℝ, IsL2BoundedMartingale 𝓕 P M ∧ (∀ᵐ ω ∂P, M 0 ω = 0) ∧
        ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))} := by
  exact Kallenberg.Internal.Semimartingales.isClosed_terminal_isL2BoundedMartingale h𝓕

end ProcessChecks

end Kallenberg

