/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.CoordinateMartingales
public import Kallenberg.Internal.StochasticGeometry.CircleVersions
public import Kallenberg.Internal.StochasticGeometry.FlatCheck
public import Kallenberg.Internal.StochasticGeometry.FlatVersions
public import Kallenberg.Internal.StochasticGeometry.OpenMartingale
public import Kallenberg.Internal.StochasticGeometry.TopMartingale

/-! # Checks on lines, the circle, open sets and lifetimes

[kallenberg2021], Chapter 35. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib. The scope `ContDiff` is not opened, since its
notation `ω` would exclude `ω` as a variable. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: forms and connections -/

open Manifold

/-! ### Definitions: semimartingales in a manifold -/

namespace Kallenberg

/-! ### Checks: covariation, Stratonovich integral of a form -/

section ChecksCovariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsManifoldCovariation` in the flat case: in `ℝ^d`,
`b[X] = ∑_{i, j} b_{ij}(X) · [X^i, X^j]`, with the covariations of Chapter 18. -/
theorem isManifoldCovariation_iff_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorContinuousSemimartingale 𝓕 P X) {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j))
    (b : SmoothBilinearForm 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ)) (V : ℝ≥0 → Ω → ℝ) :
    IsManifoldCovariation 𝓘(ℝ, Fin d → ℝ) 𝓕 P X b V ↔ Adapted 𝓕 V ∧ Indistinguishable P V fun t ω ↦
      ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ b (X s ω) (Pi.single i (1 : ℝ) : Fin d → ℝ) (Pi.single j (1 : ℝ) : Fin d → ℝ)) (C i j) t ω := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldCovariation_iff_indistinguishable h𝓕 hX hC b V

/-- Check of `IsManifoldCovariation` on the circle: for `X = e^{iY}` and the metric `b` of the
circle, `b[X] = [Y]`. -/
theorem isManifoldCovariation_circleExp (h𝓕 : 𝓕.IsCompleteFor P) {Y C : ℝ≥0 → Ω → ℝ} (hC : IsSemimartingaleCovariation 𝓕 P Y Y C)
    {b : ∀ x : Circle, TangentSpace (𝓡 1) x →L[ℝ] TangentSpace (𝓡 1) x →L[ℝ] ℝ}
    (hb : ∀ x u v, b x u v = inner ℝ (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u) (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x v)) :
    IsManifoldCovariation (𝓡 1) 𝓕 P (fun t ω ↦ Circle.exp (Y t ω)) b C := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldCovariation_circleExp h𝓕 hC hb

/-- Check of `IsManifoldStratonovichIntegral` in the flat case: in `ℝ^d`,
`⟨α, X⟩ = ∑_i ∫ α_i(X) ∘ dX^i`. -/
theorem isManifoldStratonovichIntegral_iff_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorContinuousSemimartingale 𝓕 P X) (α : SmoothOneForm 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ)) {J : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ α (X t ω) (Pi.single i (1 : ℝ) : Fin d → ℝ)) (J i))
    (Z : ℝ≥0 → Ω → ℝ) :
    IsManifoldStratonovichIntegral 𝓘(ℝ, Fin d → ℝ) 𝓕 P X α Z ↔ Adapted 𝓕 Z ∧ Indistinguishable P Z fun t ω ↦ ∑ i, J i t ω := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldStratonovichIntegral_iff_indistinguishable h𝓕 hX α hJ Z

/-- Check of `IsManifoldStratonovichIntegral` on the circle, for a form that is not a differential
`df`: for `X = e^{iY}`, the integral of the angular form `dθ` along `X` is `Y - Y_0`. -/
theorem isManifoldStratonovichIntegral_circleExp (h𝓕 : 𝓕.IsCompleteFor P) {Y : ℝ≥0 → Ω → ℝ} (hY : IsContinuousSemimartingale 𝓕 P Y)
    {α : ∀ x : Circle, TangentSpace (𝓡 1) x →L[ℝ] ℝ}
    (hα : ∀ x u, α x u = inner ℝ (Complex.I * (x : ℂ)) (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u)) :
    IsManifoldStratonovichIntegral (𝓡 1) 𝓕 P (fun t ω ↦ Circle.exp (Y t ω)) α fun t ω ↦ Y t ω - Y 0 ω := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldStratonovichIntegral_circleExp h𝓕 hY hα

end ChecksCovariation

/-! ### Checks: martingales for a connection -/

section ChecksMartingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsConnectionMartingale` in the flat case: in `ℝ^d` these are the continuous local
martingales of Chapter 18. -/
theorem isConnectionMartingale_flatConnection_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ} :
    IsConnectionMartingale (flatConnection (Fin d → ℝ)) 𝓕 P X ↔ IsContinuousLocalMartingale 𝓕 P X := by
  exact Kallenberg.Internal.StochasticGeometry.isConnectionMartingale_flatConnection_iff h𝓕

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

/-- Check of `IsConnectionMartingale` on an open subset `U` of `S`, with the restriction of the
connection: a process in `U`, for all times, is a martingale in `U` iff it is one in `S`. -/
theorem isConnectionMartingale_opens_iff (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {U : TopologicalSpace.Opens S}
    {DU : HessianConnection I U} (hDU : IsAffineMap DU D ⟨((↑) : U → S), contMDiff_subtype_val⟩) {X : ℝ≥0 → Ω → U} :
    IsConnectionMartingale DU 𝓕 P X ↔ IsConnectionMartingale D 𝓕 P fun t ω ↦ (X t ω : S) := by
  exact Kallenberg.Internal.StochasticGeometry.isConnectionMartingale_opens_iff h𝓕 hDU

/-- Check of `IsConnectionMartingaleBefore`: for `ζ = ∞` it is `IsConnectionMartingale`. -/
theorem isConnectionMartingaleBefore_top_iff (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S} :
    IsConnectionMartingaleBefore D 𝓕 P (fun _ ↦ ⊤) X ↔ IsConnectionMartingale D 𝓕 P X := by
  exact Kallenberg.Internal.StochasticGeometry.isConnectionMartingaleBefore_top_iff h𝓕

end General

end ChecksMartingale

end Kallenberg
