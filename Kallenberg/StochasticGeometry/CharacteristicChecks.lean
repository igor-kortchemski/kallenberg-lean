/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.AngularDrift
public import Kallenberg.Internal.StochasticGeometry.DriftVersions
public import Kallenberg.Internal.StochasticGeometry.EmbeddedProcess
public import Kallenberg.Internal.StochasticGeometry.FlatDiffusion
public import Kallenberg.Internal.StochasticGeometry.FlatDrift
public import Kallenberg.Internal.StochasticGeometry.FlatNormal
public import Kallenberg.Internal.StochasticGeometry.GlobalRates
public import Kallenberg.Internal.StochasticGeometry.PositiveRates
public import Kallenberg.Internal.StochasticGeometry.PrimitiveTests
public import Kallenberg.Internal.StochasticGeometry.ProgressiveDensity
public import Kallenberg.Internal.StochasticGeometry.RadialDrift
public import Kallenberg.Internal.StochasticGeometry.SliceExtension
public import Kallenberg.Internal.StochasticGeometry.StopPatching
public import Kallenberg.Internal.StochasticGeometry.ZeroRates
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Checks on embeddings, local drifts and diffusion rates

[kallenberg2021], 35.8, 35.15, 35.16. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg

/-! ### Checks: normal drift, local rates -/

section ChecksRates

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A process in a submanifold of `ℝ^n` is a semimartingale there iff its coordinates in `ℝ^n` are
continuous semimartingales. So the semimartingales in [kallenberg2021], Theorems 35.8 and 35.16, can
be understood in both senses. -/
theorem isManifoldSemimartingale_iff_of_isSmoothEmbedding (h𝓕 : 𝓕.IsCompleteFor P) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [BoundarylessManifold I S] {n : ℕ}
    {φ : S → EuclideanSpace ℝ (Fin n)} (hφ : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) {X : ℝ≥0 → Ω → S} :
    IsManifoldSemimartingale I 𝓕 P X ↔ ∀ i, IsContinuousSemimartingale 𝓕 P fun t ω ↦ φ (X t ω) i := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldSemimartingale_iff_of_isSmoothEmbedding h𝓕 hφ

/-- Check of `IsNormalDrift` in the flat case: for `S = ℝ^n` only the vector `0` is orthogonal to
`S`, and the processes with a normal drift are the continuous local martingales. -/
theorem exists_isNormalDrift_id_iff (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} :
    (∃ H C, IsNormalDrift 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) id 𝓕 P X H C) ↔ IsContinuousLocalMartingale 𝓕 P X := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isNormalDrift_id_iff h𝓕

/-- Check of `IsNormalDrift` on the circle: for a continuous local martingale `Y` whose paths are
all continuous, the process `e^{iY}` has the normal drift `-½ e^{iY} · [Y]`. -/
theorem isNormalDrift_circleExp (h𝓕 : 𝓕.IsCompleteFor P) {Y C : ℝ≥0 → Ω → ℝ} (hY : IsContinuousLocalMartingale 𝓕 P Y)
    (hc : ∀ ω, Continuous fun t ↦ Y t ω) (hC : IsSemimartingaleCovariation 𝓕 P Y Y C) :
    IsNormalDrift (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) 𝓕 P (fun t ω ↦ Circle.exp (Y t ω))
      (fun t ω ↦ (-(1 / 2) : ℝ) • !₂[Real.cos (Y t ω), Real.sin (Y t ω)]) C := by
  exact Kallenberg.Internal.StochasticGeometry.isNormalDrift_circleExp h𝓕 hY hc hC

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Check of `IsAbsolutelyContinuousProcess`: an adapted process of locally finite variation, almost
surely continuous and `0` at time `0`, is absolutely continuous iff it is the integral of a
progressive density. -/
theorem isAbsolutelyContinuousProcess_iff_exists_density (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) (h0 : ∀ᵐ ω ∂P, A 0 ω = 0) (hv : HasLocallyFiniteVariation P A) :
    IsAbsolutelyContinuousProcess P A ↔ ∃ a : ℝ≥0 → Ω → ℝ, IsStronglyProgressive 𝓕 a ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖a s ω‖ₑ ∂lebesgueNNReal < ⊤) ∧
        Indistinguishable P A fun t ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal := by
  exact Kallenberg.Internal.StochasticGeometry.isAbsolutelyContinuousProcess_iff_exists_density h𝓕 hA hc h0 hv

/-- Check of `IsLocalDrift` in the flat case: in `ℝ^d`, `A` is the drift rate of `X` iff `A` is
progressive, almost surely integrable on bounded time intervals, and `X - ∫ A_s ds` is a local
martingale. The paths of `X` are supposed continuous for every `ω`, so that `X` is progressive. -/
theorem isLocalDrift_flatConnection_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X A : ℝ≥0 → Ω → Fin d → ℝ} (hX : IsVectorContinuousSemimartingale 𝓕 P X)
    (hc : ∀ ω, Continuous fun t ↦ X t ω) :
    IsLocalDrift (flatConnection (Fin d → ℝ)) 𝓕 P X A ↔ ∀ i, IsStronglyProgressive 𝓕 (fun t ω ↦ A t ω i) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖A s ω i‖ₑ ∂lebesgueNNReal < ⊤) ∧
        IsContinuousLocalMartingale 𝓕 P fun t ω ↦ X t ω i - ∫ s in Set.Ioc 0 t, A s ω i ∂lebesgueNNReal := by
  exact Kallenberg.Internal.StochasticGeometry.isLocalDrift_flatConnection_iff h𝓕 hX hc

/-- Check of `IsLocalDiffusionRate` in the flat case: in `ℝ^d`, the tensor with the coordinates
`c^{ij}` is the diffusion rate of `X` iff the `c^{ij}` are symmetric, progressive, almost surely
integrable on bounded time intervals, and `[X^i, X^j] = ∫ c^{ij}_s ds`. The paths of `X` are
supposed continuous for every `ω`, so that `X` is progressive. -/
theorem isLocalDiffusionRate_iff_coordinates (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ} (hX : IsVectorContinuousSemimartingale 𝓕 P X)
    (hc : ∀ ω, Continuous fun t ↦ X t ω) {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace 𝓘(ℝ, Fin d → ℝ) (X t ω) →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℝ) (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : ∀ t ω b, C t ω b = ∑ i, ∑ j, c t ω i j * b (Pi.single i (1 : ℝ) : Fin d → ℝ) (Pi.single j (1 : ℝ) : Fin d → ℝ)) :
    IsLocalDiffusionRate 𝓘(ℝ, Fin d → ℝ) 𝓕 P X C ↔ (∀ t ω, (c t ω).IsSymm) ∧ ∀ i j, IsStronglyProgressive 𝓕 (fun t ω ↦ c t ω i j) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖c s ω i j‖ₑ ∂lebesgueNNReal < ⊤) ∧
        IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) fun t ω ↦ ∫ s in Set.Ioc 0 t, c s ω i j ∂lebesgueNNReal := by
  exact Kallenberg.Internal.StochasticGeometry.isLocalDiffusionRate_iff_coordinates h𝓕 hX hc hC

/-- Check of `IsLocalDrift` on the circle: if the real process `Y` has the drift rate `a`, then
`e^{iY}` has the local drift `a ∂_θ`, for the connection induced by `ℂ`. -/
theorem isLocalDrift_circleExp (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection (𝓡 1) Circle} (hD : D.IsInducedBy fun z : Circle ↦ (z : ℂ))
    {Y a : ℝ≥0 → Ω → ℝ} (hY : IsLocalDrift (flatConnection ℝ) 𝓕 P Y a) {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace (𝓡 1) (Circle.exp (Y t ω))}
    (hA : ∀ t ω, mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) (Circle.exp (Y t ω)) (A t ω) = a t ω • (Complex.I * (Circle.exp (Y t ω) : ℂ))) :
    IsLocalDrift D 𝓕 P (fun t ω ↦ Circle.exp (Y t ω)) A := by
  exact Kallenberg.Internal.StochasticGeometry.isLocalDrift_circleExp h𝓕 hD hY hA

/-- Check of `IsLocalDrift`: the rate is not determined at each time. The process `0` in `ℝ` has the
rate `0`, and also the rate that is `1` at time `1` and `0` otherwise. -/
theorem isLocalDrift_zero_and_indicator (h𝓕 : 𝓕.IsCompleteFor P) :
    IsLocalDrift (flatConnection ℝ) 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) ∧
      IsLocalDrift (flatConnection ℝ) 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) fun t _ ↦ if t = 1 then (1 : ℝ) else 0 := by
  exact Kallenberg.Internal.StochasticGeometry.isLocalDrift_zero_and_indicator h𝓕

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

/-- Check of `IsConnectionDriftProcess`: for every semimartingale and every smooth `f` there is such
a process, unique up to indistinguishability; and `X` is a martingale iff it is `0` for every `f`.
-/
theorem exists_isConnectionDriftProcess_and_unique (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) :
    (∀ f : C^∞⟮I, S; ℝ⟯, (∃ A, IsConnectionDriftProcess D 𝓕 P X f A) ∧
      ∀ A A', IsConnectionDriftProcess D 𝓕 P X f A → IsConnectionDriftProcess D 𝓕 P X f A' → Indistinguishable P A A') ∧
      (IsConnectionMartingale D 𝓕 P X ↔ ∀ f : C^∞⟮I, S; ℝ⟯, IsConnectionDriftProcess D 𝓕 P X f fun _ _ ↦ 0) := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isConnectionDriftProcess_and_unique h𝓕 D hX

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- Check of `IsLocalDrift` and `IsLocalDiffusionRate`: a process that is constant in time, equal to
a random point known at time `0`, has the rates `0`. -/
theorem isLocalDrift_and_isLocalDiffusionRate_const (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) {ξ : Ω → S}
    (hξ : ∀ f : C^∞⟮I, S; ℝ⟯, Measurable[𝓕 0] fun ω ↦ f (ξ ω)) :
    IsLocalDrift D 𝓕 P (fun _ ω ↦ ξ ω) (fun _ _ ↦ 0) ∧ IsLocalDiffusionRate I 𝓕 P (fun _ ω ↦ ξ ω) fun _ _ ↦ 0 := by
  exact Kallenberg.Internal.StochasticGeometry.isLocalDrift_and_isLocalDiffusionRate_const h𝓕 D hξ

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- Check of `IsLocalDrift` in dimension `0`: all families of tangent vectors are the drift, since
all of them are `0`. -/
theorem isLocalDrift_of_subsingleton [Subsingleton E] (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)) : IsLocalDrift D 𝓕 P X A := by
  exact Kallenberg.Internal.StochasticGeometry.isLocalDrift_of_subsingleton h𝓕 D hX A

/-- Check of `IsLocalDiffusionRate`: the rates are nonnegative for almost every `ω` and almost every
time. This is not part of the definition. -/
theorem IsLocalDiffusionRate.ae_nonneg (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ} (hC : IsLocalDiffusionRate I 𝓕 P X C) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, ∀ b : TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ, (∀ u, 0 ≤ b u u) → 0 ≤ C t ω b := by
  exact Kallenberg.Internal.StochasticGeometry.IsLocalDiffusionRate_ae_nonneg h𝓕 hC

/-- Check of `IsLocalDriftBefore`: for `ζ = ∞` it is `IsLocalDrift`, for progressive rates. -/
theorem isLocalDriftBefore_top_iff (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) {X : ℝ≥0 → Ω → S} {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)}
    (hA : ∀ f : C^∞⟮I, S; ℝ⟯, IsStronglyProgressive 𝓕 fun t ω ↦ mvfderiv I f (X t ω) (A t ω)) :
    IsLocalDriftBefore D 𝓕 P (fun _ ↦ ⊤) X A ↔ IsLocalDrift D 𝓕 P X A := by
  exact Kallenberg.Internal.StochasticGeometry.isLocalDriftBefore_top_iff h𝓕 D hA

/-- Check of `IsLocalDiffusionRateBefore`: for `ζ = ∞` it is `IsLocalDiffusionRate`, for progressive
rates. -/
theorem isLocalDiffusionRateBefore_top_iff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : ∀ b : SmoothBilinearForm I S, IsStronglyProgressive 𝓕 fun t ω ↦ C t ω (b (X t ω))) :
    IsLocalDiffusionRateBefore I 𝓕 P (fun _ ↦ ⊤) X C ↔ IsLocalDiffusionRate I 𝓕 P X C := by
  exact Kallenberg.Internal.StochasticGeometry.isLocalDiffusionRateBefore_top_iff h𝓕 hC

end General

end ChecksRates

end Kallenberg
