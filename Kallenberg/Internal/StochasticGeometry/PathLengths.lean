/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Mathlib.Geometry.Manifold.Riemannian.PathELength

/-! # Auxiliary results: Path length and constant velocity

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricCalculus`: the
length of a curve on a compact interval is that of Mathlib, and the length and the energy of a
uniform motion. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

open scoped Bundle in
/-- Check of `curveLength`: for a compact interval it is the length of Mathlib, for the instance
given by the metric `ρ`. -/
theorem curveLength_Icc_eq_pathELength (ρ : SmoothRiemannianMetric I S) (γ : ℝ → S) (a b : ℝ) :
    letI : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
    curveLength ρ γ (Set.Icc a b) = pathELength I γ a b := by
  let : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
  change curveLength ρ γ (Set.Icc a b) = pathELength I γ a b
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, curveLength]
  refine lintegral_congr fun t ↦ ?_
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

/-- The speed of the uniform motion with velocity `c`, inside a compact interval, is `‖c‖`. -/
theorem PathLengths.curveSpeed_line {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x c : F) {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) : curveSpeed (euclideanMetric F) (fun s ↦ x + s • c) (Set.Icc a b) t = ‖c‖ := by
  have hd : HasDerivAt (fun s : ℝ ↦ x + s • c) c t := by
    simpa using ((hasDerivAt_id t).smul_const c).const_add x
  have hv : curveVelocityWithin 𝓘(ℝ, F) (fun s : ℝ ↦ x + s • c) (Set.Icc a b) t = c := by
    rw [curveVelocityWithin, mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), mfderiv_eq_fderiv]
    exact hd.deriv
  rw [curveSpeed, hv, norm_eq_sqrt_real_inner]
  rfl

/-- Check of `curveLength` and `curveEnergy` in a Euclidean space: the uniform motion with velocity
`c` on `[a, b]` has the length `|c| (b - a)` and the energy `½ |c|² (b - a)`. For `a = b` both are
`0`. -/
theorem curveLength_and_curveEnergy_line {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x c : F) (a b : ℝ) :
    curveLength (euclideanMetric F) (fun t ↦ x + t • c) (Set.Icc a b) = ENNReal.ofReal (‖c‖ * (b - a)) ∧
      curveEnergy (euclideanMetric F) (fun t ↦ x + t • c) (Set.Icc a b) = ENNReal.ofReal (‖c‖ ^ 2 / 2 * (b - a)) := by
  constructor
  · rw [curveLength, ← restrict_Ioo_eq_restrict_Icc,
      setLIntegral_congr_fun (g := fun _ ↦ ENNReal.ofReal ‖c‖) measurableSet_Ioo fun t ht ↦ by
        rw [PathLengths.curveSpeed_line x c ht],
      setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul (norm_nonneg c)]
  · rw [curveEnergy, ← restrict_Ioo_eq_restrict_Icc,
      setLIntegral_congr_fun (g := fun _ ↦ ENNReal.ofReal (‖c‖ ^ 2 / 2)) measurableSet_Ioo fun t ht ↦ by
        rw [PathLengths.curveSpeed_line x c ht],
      setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul (by positivity)]

end Kallenberg.Internal.StochasticGeometry
