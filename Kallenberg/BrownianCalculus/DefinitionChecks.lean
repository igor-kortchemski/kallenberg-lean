/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.BrownianDefinitionChecks
public import Kallenberg.Internal.BrownianCalculus.BrownianBridgeConstruction
public import Kallenberg.Internal.BrownianCalculus.StandardExtension
public import Kallenberg.Internal.BrownianCalculus.StandardExtensionProperties
public import Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
public import Kallenberg.Internal.BrownianCalculus.ConditionalLawChecks
public import Kallenberg.Internal.BrownianCalculus.IsotropicMartingales
public import Kallenberg.Internal.BrownianCalculus.InverseClock
public import Kallenberg.Internal.BrownianCalculus.ImproperIntegralUniqueness

/-! # Checks of Brownian calculus definitions

[kallenberg2021], 19.11. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

namespace ProbabilityTheory

section Conditional

variable {Ω S T : Type*}

/-! In the next three notions the σ-field `𝓖` is meant to be contained in the ambient one; otherwise
the conditional expectations are `0`. -/

end Conditional

end ProbabilityTheory

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- Check of `IsIsonormal`: almost surely `ζ (a h + b k) = a ζ h + b ζ k`, and `ζ h` has second
moment `‖h‖²`. -/
theorem ae_linear_and_integral_sq_eq_of_isIsonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}
    (hζ : IsIsonormal ζ P) (a b : ℝ) (h k : H) :
    (∀ᵐ ω ∂P, ζ (a • h + b • k) ω = a * ζ h ω + b * ζ k ω) ∧ ∫ ω, ζ h ω ^ 2 ∂P = ‖h‖ ^ 2 := by
  exact Kallenberg.Internal.BrownianCalculus.ae_linear_and_integral_sq_eq_of_isIsonormal hζ a b h k

/-- Check of `IsFiltrationBrownianVec`: the coordinates are real `𝓕`-Brownian motions, and a
Brownian motion with measurable values is a Brownian motion for the filtration that it induces. -/
theorem isFiltrationBrownianReal_apply_and_isFiltrationBrownianVec_induced {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    (IsFiltrationBrownianVec 𝓕 P B → ∀ i, IsFiltrationBrownianReal 𝓕 P fun t ω ↦ B t ω i) ∧
      ∀ hBm : ∀ t, Measurable (B t), IsBrownianVec B P → IsFiltrationBrownianVec (Filtration.induced B hBm) P B := by
  exact Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianReal_apply_and_isFiltrationBrownianVec_induced

omit [IsProbabilityMeasure P] in
/-- Check of `IsFiltrationBrownianBridge`: the process is, on `[0, 1]`, a Brownian bridge in the
sense of Chapter 14. -/
theorem isBrownianBridgeReal_of_isFiltrationBrownianBridge {X : ℝ≥0 → Ω → ℝ} (hX : IsFiltrationBrownianBridge 𝓕 P X) :
    IsBrownianBridgeReal (fun (t : I) ω ↦ X (unitInterval.toNNReal t) ω) P := by
  exact Kallenberg.Internal.BrownianCalculus.isBrownianBridgeReal_of_isFiltrationBrownianBridge hX

/-- Check of `IsFiltrationBrownianBridge`: if `W` is an `𝓕`-Brownian motion, then
`X_t = (1 - t) ∫_0^t (1 - s)⁻¹ dW_s` for `t < 1`, and `0` for `t ≥ 1`, defines an `𝓕`-Brownian
bridge. The integral is written after integration by parts. -/
theorem exists_isFiltrationBrownianBridge (h𝓕 : 𝓕.IsCompleteFor P) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFiltrationBrownianReal 𝓕 P W) :
    ∃ X : ℝ≥0 → Ω → ℝ, IsFiltrationBrownianBridge 𝓕 P X ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < 1 →
      X t ω = W t ω - (1 - (t : ℝ)) * ∫ s in Set.Ioc 0 t, W s ω / (1 - (s : ℝ)) ^ 2 ∂lebesgueNNReal := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isFiltrationBrownianBridge h𝓕 hW

/-- Check of `IsStandardExtension`: a filtration `𝓖 ⊇ 𝓕` is a standard extension iff
`E (ξ | 𝓖 t) = E (ξ | 𝓕 t)` almost surely for every `t` and every integrable `𝓕_∞`-measurable `ξ`.
-/
theorem isStandardExtension_iff_condExp {𝓖 : Filtration ℝ≥0 m} (hle : ∀ t, 𝓕 t ≤ 𝓖 t) :
    IsStandardExtension 𝓕 𝓖 P ↔ ∀ ξ : Ω → ℝ, StronglyMeasurable[⨆ s, 𝓕 s] ξ → Integrable ξ P →
      ∀ t, P[ξ | 𝓖 t] =ᵐ[P] P[ξ | 𝓕 t] := by
  exact Kallenberg.Internal.BrownianCalculus.isStandardExtension_iff_condExp hle

/-- Check of `IsStandardExtension`: every filtration is a standard extension of itself, and so is
`𝓕 ⊔ 𝓧` if `𝓧_∞` is independent of `𝓕_∞`. -/
theorem isStandardExtension_refl_and_sup :
    IsStandardExtension 𝓕 𝓕 P ∧
      ∀ 𝓧 : Filtration ℝ≥0 m, Indep (⨆ t, 𝓕 t) (⨆ t, 𝓧 t) P → IsStandardExtension 𝓕 (𝓕 ⊔ 𝓧) P := by
  exact Kallenberg.Internal.BrownianCalculus.isStandardExtension_refl_and_sup

/-- Check of `IsStandardExtensionBy`, and the use of the notion: continuous local martingales, their
covariations and their integrals are preserved by a standard extension. -/
theorem isContinuousLocalMartingale_comp_of_isStandardExtensionBy [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {𝓖 : Filtration ℝ≥0 m'} {P' : Measure Ω'} {π : Ω' → Ω} (h : IsStandardExtensionBy 𝓕 P 𝓖 P' π) {M N V C J : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) :
    IsContinuousLocalMartingale 𝓖 P' (fun t ω ↦ M t (π ω)) ∧
      (IsCovariation 𝓕 P M N C → IsCovariation 𝓖 P' (fun t ω ↦ M t (π ω)) (fun t ω ↦ N t (π ω)) fun t ω ↦ C t (π ω)) ∧
        (IsStochasticIntegral 𝓕 P M V J →
          IsStochasticIntegral 𝓖 P' (fun t ω ↦ M t (π ω)) (fun t ω ↦ V t (π ω)) fun t ω ↦ J t (π ω)) := by
  exact Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_comp_of_isStandardExtensionBy h𝓕 h hM hN

/-- Check of `IsStandardExtensionBy`: every filtered space with a right-continuous filtration has a
standard extension that carries a Brownian motion in `ℝ^d`, for the new filtration, independent of
the original space. -/
theorem exists_isStandardExtensionBy_brownian {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (d : ℕ) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓖 : Filtration ℝ≥0 m') (π : Ω' → Ω)
      (B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧ IsStandardExtensionBy 𝓕 P 𝓖 P' π ∧
        IsFiltrationBrownianVec 𝓖 P' B ∧ IndepFun (fun ω t ↦ B t ω) π P' := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isStandardExtensionBy_brownian d

omit [IsProbabilityMeasure P] in
/-- Check of `IsCompleteInducedFiltration`: on the completed space, the completion of the induced
filtration has this property. -/
theorem isCompleteInducedFiltration_completed {E : Type*} [MeasurableSpace E] {X : ℝ≥0 → Ω → E} (hX : ∀ t, Measurable (X t)) :
    IsCompleteInducedFiltration (Ω := NullMeasurableSpace Ω P) ((Filtration.induced X hX).completed P) P.completion X := by
  exact Kallenberg.Internal.BrownianCalculus.isCompleteInducedFiltration_completed hX

/-- [kallenberg2021], Theorem 19.11: the complete filtration induced by a Brownian motion is
complete and right-continuous, so that the standing assumptions on the filtration hold, and the
Brownian motion is one for this filtration. -/
theorem isRightContinuous_of_isCompleteInducedFiltration {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P)
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) :
    𝓕.IsCompleteFor P ∧ 𝓕.IsRightContinuous ∧ IsFiltrationBrownianVec 𝓕 P B := by
  exact Kallenberg.Internal.BrownianCalculus.isRightContinuous_of_isCompleteInducedFiltration hB h𝓕

/-- Check of `IsConditionallyPoisson`: for an intensity that is not random, σ-finite, and for the
trivial σ-field, it is the usual Poisson process. -/
theorem isConditionallyPoisson_bot_iff {S : Type*} [MeasurableSpace S] {η : Ω → Measure S} {μ : Measure S} [SigmaFinite μ] :
    IsConditionallyPoisson ⊥ η (fun _ ↦ μ) P ↔ IsPoissonProcess η μ P := by
  exact Kallenberg.Internal.BrownianCalculus.isConditionallyPoisson_bot_iff

/-- Check of `IsConditionallyCenteredGaussian`: for a covariance that is not random, and for the
trivial σ-field, it says that `X` is a centered Gaussian process with this covariance. -/
theorem isConditionallyCenteredGaussian_bot_iff {T : Type*} {X : T → Ω → ℝ} {ρ : T → T → ℝ} (hρ : ∀ s t, ρ s t = ρ t s) :
    IsConditionallyCenteredGaussian ⊥ X (fun s t _ ↦ ρ s t) P ↔
      IsGaussianProcess X P ∧ (∀ t, ∫ ω, X t ω ∂P = 0) ∧ ∀ s t, cov[X s, X t; P] = ρ s t := by
  exact Kallenberg.Internal.BrownianCalculus.isConditionallyCenteredGaussian_bot_iff hρ

/-- Check of `HasConditionalLaw`: for the trivial σ-field and a law that is not random, it is the
law of `Y`. -/
theorem hasConditionalLaw_bot_iff {S : Type*} [MeasurableSpace S] {Y : Ω → S} {ν : Measure S} [IsProbabilityMeasure ν] :
    HasConditionalLaw ⊥ Y (fun _ ↦ ν) P ↔ HasLaw Y ν P := by
  exact Kallenberg.Internal.BrownianCalculus.hasConditionalLaw_bot_iff

/-- Check of `HasConditionalLaw`: for a probability kernel `κ` from `(Ω, 𝓖)`, it is Mathlib's
`HasCondDistrib` for the conditioning variable `id : (Ω, m) → (Ω, 𝓖)`, the form used in Chapter 8.
-/
theorem hasConditionalLaw_iff_hasCondDistrib {S : Type*} [MeasurableSpace S] {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) {Y : Ω → S}
    {κ : @Kernel Ω S 𝓖 _} [@IsMarkovKernel Ω S 𝓖 _ κ] :
    HasConditionalLaw 𝓖 Y (fun ω ↦ κ ω) P ↔ @HasCondDistrib Ω Ω S m 𝓖 _ Y id κ P := by
  exact Kallenberg.Internal.BrownianCalculus.hasConditionalLaw_iff_hasCondDistrib h𝓖

/-- Check of `Complex.HasAnalyticBranches`: it contains the functions that are analytic on an open
set, and the logarithm. -/
theorem hasAnalyticBranches_subtype_and_exp :
    (∀ (D : Set ℂ) (f : ℂ → ℂ), IsOpen D → AnalyticOnNhd ℂ f D →
      Complex.HasAnalyticBranches (fun x : D ↦ (x : ℂ)) (fun x ↦ f x) fun x ↦ deriv f x) ∧
      Complex.HasAnalyticBranches Complex.exp (fun w ↦ w) fun w ↦ (Complex.exp w)⁻¹ := by
  exact Kallenberg.Internal.BrownianCalculus.hasAnalyticBranches_subtype_and_exp

variable [𝓕.IsRightContinuous]

/-- A process in `ℝ^d` is a continuous local martingale iff its coordinates are. -/
theorem isContinuousLocalMartingale_euclidean_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsContinuousLocalMartingale 𝓕 P M ↔ ∀ i, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ M t ω i := by
  exact Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_euclidean_iff h𝓕

/-- [kallenberg2021], before Theorem 19.4: for a complex continuous local martingale `Z`, isotropy
is the condition `[Z] = 0`, for the bilinear covariation. -/
theorem exists_isComplexIsotropicWithRate_iff_isComplexCovariation_zero (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ}
    (hZ : IsContinuousLocalMartingale 𝓕 P Z) :
    (∃ C, IsComplexIsotropicWithRate 𝓕 P Z C) ↔ IsComplexCovariation 𝓕 P Z Z fun _ _ ↦ 0 := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isComplexIsotropicWithRate_iff_isComplexCovariation_zero h𝓕 hZ

/-- [kallenberg2021], before Theorem 19.4: an `𝓕`-Brownian motion is isotropic, with rate `t`. In
dimension `2` this is also true of the associated complex process, started at any `z`. -/
theorem isIsotropicWithRate_brownian (h𝓕 : 𝓕.IsCompleteFor P) :
    (∀ (d : ℕ) (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)), IsFiltrationBrownianVec 𝓕 P B →
      IsIsotropicWithRate 𝓕 P B fun t _ ↦ (t : ℝ)) ∧
      ∀ B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2), IsFiltrationBrownianVec 𝓕 P B → ∀ z : ℂ,
        IsComplexIsotropicWithRate 𝓕 P (fun t ω ↦ z + planeToComplex (B t ω)) fun t _ ↦ (t : ℝ) := by
  exact Kallenberg.Internal.BrownianCalculus.isIsotropicWithRate_brownian h𝓕

/-- Check of `inverseRate`: if `C` is adapted, and almost surely continuous and nondecreasing, the
times `τ_s` are optional; almost surely `τ_s < ∞` iff `s < C_∞`, and then `C` has the value `s` at
the time `τ_s`, if `C_0 = 0`. -/
theorem isStoppingTime_inverseRate (h𝓕 : 𝓕.IsCompleteFor P) {C : ℝ≥0 → Ω → ℝ} (hC : Adapted 𝓕 C)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω) (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ C t ω) (h0 : ∀ᵐ ω ∂P, C 0 ω = 0) :
    (∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) ∧
      ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (inverseRate C s ω < ⊤ ↔ (s : ℝ≥0∞) < terminalValue C ω) ∧
        ∀ t : ℝ≥0, inverseRate C s ω = t → C t ω = s := by
  exact Kallenberg.Internal.BrownianCalculus.isStoppingTime_inverseRate h𝓕 hC hcont hmono h0

/-- Check of `IsTerminalIntegral` and `IsImproperIntegral`: these variables are almost surely
unique, and if `Y` is a version of `V · X` on `[0, ∞)`, the improper integral up to `T > 0` is
`Y_T`. -/
theorem isTerminalIntegral_unique_and_isImproperIntegral_unique (h𝓕 : 𝓕.IsCompleteFor P) :
    (∀ (ι : Type) [Fintype ι] (M U : ι → ℝ≥0 → Ω → ℝ) (ξ ξ' : Ω → ℝ), IsTerminalIntegral 𝓕 P M U ξ →
      IsTerminalIntegral 𝓕 P M U ξ' → ξ =ᵐ[P] ξ') ∧
      ∀ (T : ℝ≥0) (X V : ℝ≥0 → Ω → ℝ), 0 < T →
        (∀ ξ ξ' : Ω → ℝ, IsImproperIntegral 𝓕 P T X V ξ → IsImproperIntegral 𝓕 P T X V ξ' → ξ =ᵐ[P] ξ') ∧
          ∀ Y : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X V Y → IsImproperIntegral 𝓕 P T X V (Y T) := by
  exact Kallenberg.Internal.BrownianCalculus.isTerminalIntegral_unique_and_isImproperIntegral_unique h𝓕

end Checks

end Kallenberg

