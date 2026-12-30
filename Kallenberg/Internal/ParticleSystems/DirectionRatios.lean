/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Localized
public import Kallenberg.ParticleSystems.MotionLaws
public import Kallenberg.ParticleSystems.FlatGeometry
public import Kallenberg.Internal.ParticleSystems.FlatCoordinates
public import Kallenberg.Internal.ParticleSystems.FlatShifts
-- `import all` for the private `continuous_projection`
import all Kallenberg.Internal.ParticleSystems.FlatShifts
public import Kallenberg.Internal.ParticleSystems.ProjectionSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Order.LiminfLimsup
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Auxiliary results: Equivariant versions of directional densities

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.StationaryFlats`.

For a measure `m` on the space of the `k`-flats of `ℝ^d` and a set `U` of flats, `density U t x m`
is a version of the density, at the direction `t`, of the directions of the flats `b` with
`x +ᵥ b ∈ U`, relative to the invariant measure on the directions. It is defined for every `t`, `x`
and `m`, is jointly measurable, is exactly equivariant under the shifts, and depends on `x` only
modulo `t`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.DirectionRatios

open AffineSubspace Submodule

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)

variable {k : ℕ}

local notation "F" => Flat D k
local notation "G" => Grassmannian D k

/-- The upper limit, over the balls of radius `1 / (n + 1)` around the direction `t`, of the mass
that `m` gives to the flats `b` with direction in the ball such that `x +ᵥ b` is at distance at
least `1 / (j + 1)` from the complement of `U`, divided by the mass of the ball for the invariant
measure. -/
noncomputable def stage (j : ℕ) (U : Set F) (t : G) (x : D) (m : Measure F) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦
    m {b | dist b.direction.projection t.projection ≤ 1 / ((n : ℝ) + 1) ∧
      x +ᵥ b ∈ (Metric.thickening (1 / ((j : ℝ) + 1)) Uᶜ)ᶜ} /
    ((Grassmannian.uniformMeasure D k).map Grassmannian.projection)
      (Metric.closedBall t.projection (1 / ((n : ℝ) + 1)))) atTop

/-- The directional density at `t` of the flats `b` with `x +ᵥ b ∈ U`: the supremum of the ratios
`stage j U t x m` over `j`. -/
noncomputable def density (U : Set F) (t : G) (x : D) (m : Measure F) : ℝ≥0∞ :=
  ⨆ j : ℕ, stage j U t x m

/-- The condition in the numerator of `stage` is closed in the direction, the shift and the flat. -/
private theorem isClosed_numerator (r s : ℝ) (U : Set F) :
    IsClosed {q : (G × D) × F | dist q.2.direction.projection q.1.1.projection ≤ r ∧
      q.1.2 +ᵥ q.2 ∈ (Metric.thickening s Uᶜ)ᶜ} := by
  have h1 : Continuous fun q : (G × D) × F ↦ q.2.direction.projection :=
    continuous_projection.comp (FlatShifts.continuous_direction.comp continuous_snd)
  have h2 : Continuous fun q : (G × D) × F ↦ q.1.1.projection :=
    continuous_projection.comp (continuous_fst.comp continuous_fst)
  have h3 : Continuous fun q : (G × D) × F ↦ q.1.2 +ᵥ q.2 :=
    (vadd_flat_spec (E := D) (k := k)).2.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact (isClosed_le (h1.dist h2) continuous_const).inter
    (Metric.isOpen_thickening.isClosed_compl.preimage h3)

/-- The image of the invariant measure under the projection map is finite, also for `k > d`. -/
private theorem isFiniteMeasure_map_uniformMeasure :
    IsFiniteMeasure ((Grassmannian.uniformMeasure D k).map Grassmannian.projection) := by
  have : IsFiniteMeasure (Grassmannian.uniformMeasure D k) := by
    unfold Grassmannian.uniformMeasure
    exact Measure.isFiniteMeasure_map _ _
  exact Measure.isFiniteMeasure_map _ _

/-- The function `stage j U` is measurable in the direction, the shift and the boundedly finite
measure. -/
theorem measurable_stage (j : ℕ) (U : Set F) :
    Measurable fun p : (G × D) × BoundedlyFiniteMeasure F ↦
      stage j U p.1.1 p.1.2 (p.2 : Measure F) := by
  have : CompactSpace G := compactSpace_grassmannian
  have : ProperSpace F := properSpace_and_standardBorelSpace_flat.1
  have : IsFiniteMeasure ((Grassmannian.uniformMeasure D k).map Grassmannian.projection) :=
    isFiniteMeasure_map_uniformMeasure
  have : IsSFiniteKernel (BoundedlyFiniteMeasure.evalKernel (S := F)) :=
    BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel
  unfold stage
  refine Measurable.limsup fun n ↦ Measurable.div ?_ ?_
  · have hpair : Measurable fun q : ((G × D) × BoundedlyFiniteMeasure F) × F ↦ (q.1.1, q.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact Kernel.measurable_kernel_prodMk_left
      (κ := (BoundedlyFiniteMeasure.evalKernel (S := F)).comap
        (Prod.snd : (G × D) × BoundedlyFiniteMeasure F → _) measurable_snd)
      (hpair (isClosed_numerator (1 / ((n : ℝ) + 1)) (1 / ((j : ℝ) + 1)) U).measurableSet)
  · have hball : MeasurableSet {q : G × (D →L[ℝ] D) | dist q.2 q.1.projection ≤ 1 / ((n : ℝ) + 1)} :=
      (isClosed_le (continuous_snd.dist (continuous_projection.comp continuous_fst))
        continuous_const).measurableSet
    exact (measurable_measure_prodMk_left
      (ν := (Grassmannian.uniformMeasure D k).map Grassmannian.projection) hball).comp
      (measurable_fst.comp measurable_fst)

/-- The function `density U` is measurable in the direction, the shift and the boundedly finite
measure. -/
theorem measurable_density (U : Set F) :
    Measurable fun p : (G × D) × BoundedlyFiniteMeasure F ↦
      density U p.1.1 p.1.2 (p.2 : Measure F) :=
  Measurable.iSup fun j ↦ measurable_stage j U

/-- Shifting the measure by `y` is the same as adding `y` to the shift parameter of the density, for
every direction. -/
theorem shift (U : Set F) (t : G) (m : Measure F) (x y : D) :
    density U t x (m.map (y +ᵥ ·)) = density U t (x + y) m := by
  have hy : Continuous fun b : F ↦ y +ᵥ b :=
    (vadd_flat_spec (E := D) (k := k)).2.comp (continuous_const.prodMk continuous_id)
  unfold density stage
  refine iSup_congr fun j ↦ congrArg (fun u : ℕ → ℝ≥0∞ ↦ limsup u atTop) (funext fun n ↦ ?_)
  have hmeas : MeasurableSet {b : F | dist b.direction.projection t.projection ≤ 1 / ((n : ℝ) + 1) ∧
      x +ᵥ b ∈ (Metric.thickening (1 / ((j : ℝ) + 1)) Uᶜ)ᶜ} :=
    ((isClosed_numerator (1 / ((n : ℝ) + 1)) (1 / ((j : ℝ) + 1)) U).preimage
      (continuous_const.prodMk continuous_id : Continuous fun b : F ↦ ((t, x), b))).measurableSet
  rw [Measure.map_apply hy.measurable hmeas]
  congr 2
  ext b
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, (vadd_flat_spec.1 y b).1, add_vadd]

/-- Two shifts of a flat `b` by vectors that differ by an element of `t` are at distance at most the
distance of the projections on the directions of `b` and `t`, times the norm of the difference. -/
private theorem dist_vadd_le (t : G) {x y : D} (h : x - y ∈ t.toSubmodule) (b : F) :
    dist (y +ᵥ b) (x +ᵥ b) ≤ dist b.direction.projection t.projection * ‖x - y‖ := by
  have ht : t.projection (x - y) = x - y := Submodule.starProjection_eq_self_iff.mpr h
  change dist (Flat.coordinates (y +ᵥ b)) (Flat.coordinates (x +ᵥ b)) ≤ _
  rw [Prod.dist_eq]
  simp only [Flat.coordinates, (vadd_flat_spec.1 y b).1, (vadd_flat_spec.1 x b).1,
    (vadd_flat_spec.1 y b).2, (vadd_flat_spec.1 x b).2, dist_self]
  refine max_le (by positivity) ?_
  have heq : b.nearestPoint + (y - b.direction.projection y) -
      (b.nearestPoint + (x - b.direction.projection x)) =
        (b.direction.projection - t.projection) (x - y) := by
    rw [sub_apply, ht, map_sub]
    abel
  rw [dist_eq_norm, heq, dist_eq_norm]
  exact (b.direction.projection - t.projection).le_opNorm (x - y)

/-- One half of the invariance of the density along `t`, with a loss of one stage. -/
private theorem stage_le_stage_succ (j : ℕ) (U : Set F) (t : G) (m : Measure F) {x y : D}
    (h : x - y ∈ t.toSubmodule) : stage j U t x m ≤ stage (j + 1) U t y m := by
  have hgap : 0 < 1 / ((j : ℝ) + 1) - 1 / (((j + 1 : ℕ) : ℝ) + 1) := by
    rw [sub_pos]
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) * ‖x - y‖) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖x - y‖
  unfold stage
  refine limsup_le_limsup ?_
  filter_upwards [hlim.eventually_lt_const hgap] with n hn
  refine ENNReal.div_le_div_right (measure_mono ?_) _
  rintro b ⟨hb, hxb⟩
  refine ⟨hb, fun hyb ↦ hxb ?_⟩
  obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hyb
  refine Metric.mem_thickening_iff.mpr ⟨z, hz, ?_⟩
  have h1 : dist (y +ᵥ b) (x +ᵥ b) ≤ 1 / ((n : ℝ) + 1) * ‖x - y‖ :=
    (dist_vadd_le t h b).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have h2 := dist_triangle_left (x +ᵥ b) z (y +ᵥ b)
  linarith

/-- The density at the direction `t` depends on the shift parameter only modulo `t`, for every
direction. -/
theorem fiber (U : Set F) (t : G) (m : Measure F) {x y : D}
    (h : x - y ∈ t.toSubmodule) : density U t x m = density U t y m := by
  have h' : y - x ∈ t.toSubmodule := by
    rw [← neg_sub]
    exact neg_mem h
  exact le_antisymm
    (iSup_le fun j ↦ (stage_le_stage_succ j U t m h).trans (le_iSup (stage · U t y m) (j + 1)))
    (iSup_le fun j ↦ (stage_le_stage_succ j U t m h').trans (le_iSup (stage · U t x m) (j + 1)))

end Kallenberg.Internal.ParticleSystems.DirectionRatios
