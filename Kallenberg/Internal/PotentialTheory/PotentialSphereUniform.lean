/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # The uniform law on a sphere

The measure `sphereUniform x r`: total mass, support, invariance under the linear isometries that
fix the centre and the characterization by this invariance, measurability of the spherical means in
the radius, and integration in polar coordinates. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace Pointwise

namespace Kallenberg.Internal.PotentialTheory

/-! ### The uniform measure on a sphere -/

/-- Rewrite `sphereUniform x r` as the pushforward of the rescaled surface measure on the unit
sphere. -/
lemma sphereUniform_eq_inv_toSphere_map {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E) (r : ℝ) :
    sphereUniform x r =
      ((volume : Measure E).toSphere Set.univ)⁻¹ •
        ((volume : Measure E).toSphere).map
          (fun y : Metric.sphere (0 : E) 1 ↦ x + r • (y : E)) := by
  rw [sphereUniform, Measure.map_smul]
  exact (continuous_const.add (continuous_const.smul continuous_subtype_val)).aemeasurable

/-- The total mass of the surface measure on the unit sphere is nonzero in positive dimension. -/
lemma volume_toSphere_univ_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    (volume : Measure E).toSphere Set.univ ≠ 0 := by
  intro h
  apply (Measure.toSphere_ne_zero (volume : Measure E))
  exact (Measure.measure_univ_eq_zero).mp h

/-- The total mass of the surface measure on the unit sphere is finite. -/
lemma volume_toSphere_univ_ne_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (volume : Measure E).toSphere Set.univ ≠ ⊤ :=
  measure_ne_top ((volume : Measure E).toSphere) Set.univ

/-- The set `(0, 1) • s` for a measurable subset of the unit sphere is measurable. -/
lemma measurableSet_Ioo_smul_sphere_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : Set (Metric.sphere (0 : E) 1)} (hs : MeasurableSet s) :
    MeasurableSet (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' s)) := by
  let U : Set (Set.Ioi (0 : ℝ)) := {r | (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1}
  have hU : MeasurableSet U := by
    change MeasurableSet ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) ⁻¹' Set.Ioo (0 : ℝ) 1)
    exact measurable_subtype_coe measurableSet_Ioo
  have hset : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' s) =
      (Subtype.val : ({0}ᶜ : Set E) → E) ''
        ((homeomorphUnitSphereProd E).symm '' (s ×ˢ U)) := by
    ext y
    constructor
    · intro hy
      rw [Set.mem_smul] at hy
      obtain ⟨t, ht, z, hz, rfl⟩ := hy
      obtain ⟨zS, hzS, rfl⟩ := hz
      let p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) := (zS, ⟨t, ht.1⟩)
      refine ⟨(homeomorphUnitSphereProd E).symm p, ?_, ?_⟩
      · exact ⟨p, ⟨hzS, ht⟩, rfl⟩
      · exact homeomorphUnitSphereProd_symm_apply_coe E p
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨⟨z, r⟩, ⟨hz, hr⟩, hwr⟩ := hw
      dsimp only [U] at hr
      rw [Set.mem_smul]
      refine ⟨(r : ℝ), hr, z, ⟨z, hz, rfl⟩, ?_⟩
      rw [← hwr]
      exact (homeomorphUnitSphereProd_symm_apply_coe E (z, r)).symm
  rw [hset]
  have hmeas_prod : MeasurableSet (s ×ˢ U) := hs.prod hU
  have himg : MeasurableSet ((homeomorphUnitSphereProd E).symm '' (s ×ˢ U)) :=
    (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd E).symm).measurableSet_image' hmeas_prod
  exact (MeasurableEmbedding.subtype_coe (isOpen_compl_singleton.measurableSet)).measurableSet_image' himg

/-- A linear isometry equivalence of a finite-dimensional inner product space leaves the surface
measure on the unit sphere invariant. -/
lemma toSphere_map_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗᵢ[ℝ] E) :
    ((volume : Measure E).toSphere).map (fun z : Metric.sphere (0 : E) 1 ↦
      (⟨e (z : E), by
        have hz : ‖(z : E)‖ = 1 := by simp
        rw [Metric.mem_sphere, dist_eq_norm]
        simp [e.norm_map, hz]⟩ : Metric.sphere (0 : E) 1)) =
      (volume : Measure E).toSphere := by
  classical
  let eS : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 := fun z ↦
    ⟨e (z : E), by
      have hz : ‖(z : E)‖ = 1 := by simp
      rw [Metric.mem_sphere, dist_eq_norm]
      simp [e.norm_map, hz]⟩
  have heS_meas : Measurable eS := by
    apply Continuous.measurable
    simpa [eS] using Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) (fun z ↦ by
      have hz : ‖(z : E)‖ = 1 := by simp
      rw [Metric.mem_sphere, dist_eq_norm]
      simp [e.norm_map, hz])
  refine Measure.ext fun s hs => ?_
  have himg : (Subtype.val : Metric.sphere (0 : E) 1 → E) '' (eS ⁻¹' s) = e ⁻¹' ((↑) '' s) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨eS z, hz, rfl⟩
    · rintro ⟨w, hw, hwe⟩
      let z : Metric.sphere (0 : E) 1 := ⟨e.symm (w : E), by
        have hw' : ‖(w : E)‖ = 1 := by simp
        rw [Metric.mem_sphere, dist_eq_norm]
        simp [e.symm.norm_map, hw']⟩
      refine ⟨z, ?_, ?_⟩
      · change eS z ∈ s
        have hez : eS z = w := by
          ext
          simp [eS, z]
        rwa [hez]
      · change e.symm (w : E) = y
        rw [hwe, e.symm_apply_apply]
  have hscaled : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' (eS ⁻¹' s)) =
      e ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' s)) := by
    rw [himg]
    ext y
    constructor
    · intro hy
      rw [Set.mem_smul] at hy
      rw [Set.mem_preimage, Set.mem_smul]
      obtain ⟨t, ht, y0, hy0, rfl⟩ := hy
      refine ⟨t, ht, e y0, hy0, ?_⟩
      simp [map_smul]
    · intro hy
      rw [Set.mem_preimage, Set.mem_smul] at hy
      rw [Set.mem_smul]
      obtain ⟨t, ht, w, hw, hytw⟩ := hy
      refine ⟨t, ht, e.symm w, ?_, ?_⟩
      · rw [Set.mem_preimage, e.apply_symm_apply]
        exact hw
      · calc t • (e.symm w : E) = e.symm (t • w) := by simp
          _ = e.symm (e y) := by rw [hytw]
          _ = y := e.symm_apply_apply y
  have hA_meas : MeasurableSet (Set.Ioo (0 : ℝ) 1 •
      ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' s)) :=
    measurableSet_Ioo_smul_sphere_image hs
  have hvol : volume (e ⁻¹' (Set.Ioo (0 : ℝ) 1 •
      ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' s))) =
      volume (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' s)) := by
    calc volume (e ⁻¹' (Set.Ioo (0 : ℝ) 1 •
          ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' s))) =
        (volume.map e) (Set.Ioo (0 : ℝ) 1 •
          ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' s)) :=
          (Measure.map_apply e.continuous.measurable hA_meas).symm
      _ = volume (Set.Ioo (0 : ℝ) 1 •
          ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' s)) := by
          rw [(LinearIsometryEquiv.measurePreserving e).map_eq]
  calc ((volume : Measure E).toSphere.map eS) s
      = (volume : Measure E).toSphere (eS ⁻¹' s) := by rw [Measure.map_apply heS_meas hs]
    _ = ↑(Module.finrank ℝ E) * volume (Set.Ioo (0 : ℝ) 1 •
          ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' (eS ⁻¹' s))) := by
          rw [Measure.toSphere_apply' _ (heS_meas hs)]
    _ = ↑(Module.finrank ℝ E) * volume (Set.Ioo (0 : ℝ) 1 •
          ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' s)) := by
          rw [hscaled, hvol]
    _ = (volume : Measure E).toSphere s := by
          rw [Measure.toSphere_apply' _ hs]

/-- In dimension `0`, the uniform law on a sphere is `0`. -/
lemma sphereUniform_eq_zero_of_finrank_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h : Module.finrank ℝ E = 0) (x : E) (r : ℝ) : sphereUniform x r = 0 := by
  rw [sphereUniform, (Measure.toSphere_eq_zero_iff_finrank (μ := (volume : Measure E))).2 h]
  simp

/-- In dimension `0`, the uniform law on a sphere of `ℝ^d` is `0`. -/
lemma sphereUniform_eq_zero_of_eq_zero {d : ℕ} (hd : d = 0) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    sphereUniform x r = 0 :=
  sphereUniform_eq_zero_of_finrank_eq_zero (by rw [finrank_euclideanSpace_fin]; exact hd) x r

/-- In positive dimension, `sphereUniform x r` is a probability measure for every radius `r`. -/
lemma isProbabilityMeasure_sphereUniform {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (x : E) (r : ℝ) :
    IsProbabilityMeasure (sphereUniform x r) := by
  let κ : ℝ≥0∞ := (volume : Measure E).toSphere Set.univ
  have hκ0 : κ ≠ 0 := volume_toSphere_univ_ne_zero
  have hκtop : κ ≠ ⊤ := volume_toSphere_univ_ne_top
  have hT_meas : Measurable (fun z : Metric.sphere (0 : E) 1 ↦ x + r • (z : E)) := by fun_prop
  refine ⟨?measure_univ⟩
  rw [sphereUniform_eq_inv_toSphere_map x r, Measure.smul_apply,
    Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ]
  change κ⁻¹ • κ = 1
  rw [smul_eq_mul, ENNReal.inv_mul_cancel hκ0 hκtop]

/-- For `r > 0`, `sphereUniform x r` is carried by the sphere of centre `x` and radius `r`. -/
lemma sphereUniform_apply_compl_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E) {r : ℝ} (hr : 0 < r) :
    sphereUniform x r (Metric.sphere x r)ᶜ = 0 := by
  let T : Metric.sphere (0 : E) 1 → E := fun z ↦ x + r • (z : E)
  have hT_meas : Measurable T := by
    dsimp [T]
    fun_prop
  rw [sphereUniform_eq_inv_toSphere_map x r, Measure.smul_apply,
    Measure.map_apply hT_meas (Metric.isClosed_sphere.measurableSet.compl)]
  have hpre : T ⁻¹' (Metric.sphere x r)ᶜ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_sphere, dist_eq_norm] at hz
    have hz_norm : ‖(z : E)‖ = 1 := by simp
    have hdist : ‖T z - x‖ = r := by
      simp [T, norm_smul, abs_of_pos hr, hz_norm]
    exact hz (by simpa [Metric.mem_sphere, dist_eq_norm] using hdist)
  rw [hpre, measure_empty, smul_zero]

/-- The uniform measure on a sphere is invariant under linear isometries fixing its centre. -/
lemma sphereUniform_map_eq_of_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x : E) (r : ℝ) (e : E ≃ₗᵢ[ℝ] E) :
    (sphereUniform x r).map (fun y ↦ x + e (y - x)) = sphereUniform x r := by
  let κ : ℝ≥0∞ := (volume : Measure E).toSphere Set.univ
  let T : Metric.sphere (0 : E) 1 → E := fun z ↦ x + r • (z : E)
  have hT_meas : Measurable T := by
    dsimp [T]
    fun_prop
  let eS : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 := fun z ↦
    ⟨e (z : E), by
      have hz : ‖(z : E)‖ = 1 := by simp
      rw [Metric.mem_sphere, dist_eq_norm]
      simp [e.norm_map]⟩
  have heS_meas : Measurable eS := by
    dsimp [eS]
    fun_prop
  have hmap_eS : ((volume : Measure E).toSphere).map eS = (volume : Measure E).toSphere := by
    simpa [eS] using toSphere_map_linearIsometryEquiv e
  let g : E → E := fun y ↦ x + e (y - x)
  have hg_meas : Measurable g := by
    dsimp [g]
    fun_prop
  have hcomp : g ∘ T = T ∘ eS := by
    funext z
    simp [g, T, eS]
  have hmap : sphereUniform x r = κ⁻¹ • ((volume : Measure E).toSphere).map T :=
    sphereUniform_eq_inv_toSphere_map x r
  calc (sphereUniform x r).map g
      = (κ⁻¹ • ((volume : Measure E).toSphere).map T).map g := by rw [hmap]
    _ = κ⁻¹ • (((volume : Measure E).toSphere).map T).map g := by
        rw [Measure.map_smul]
        exact hg_meas.aemeasurable
    _ = κ⁻¹ • (((volume : Measure E).toSphere).map (g ∘ T)) := by
        rw [Measure.map_map hg_meas hT_meas]
    _ = κ⁻¹ • (((volume : Measure E).toSphere).map (T ∘ eS)) := by rw [hcomp]
    _ = κ⁻¹ • ((((volume : Measure E).toSphere).map eS).map T) := by
        rw [Measure.map_map hT_meas heS_meas]
    _ = κ⁻¹ • (((volume : Measure E).toSphere).map T) := by rw [hmap_eS]
    _ = sphereUniform x r := by rw [hmap]

/-- The integral of a nonnegative function against `sphereUniform x r` as a rescaled integral over
the unit sphere. -/
lemma lintegral_sphereUniform_eq_inv_mul_lintegral_toSphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (x : E) (r : ℝ) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂sphereUniform x r =
      ((volume : Measure E).toSphere Set.univ)⁻¹ *
        ∫⁻ z : Metric.sphere (0 : E) 1,
          f (x + r • (z : E)) ∂(volume : Measure E).toSphere := by
  let T : Metric.sphere (0 : E) 1 → E := fun z ↦ x + r • (z : E)
  have hT_meas : Measurable T := by
    dsimp [T]
    fun_prop
  rw [sphereUniform_eq_inv_toSphere_map, lintegral_smul_measure, lintegral_map hf hT_meas]
  simp [smul_eq_mul, T]

/-- The integral of a real measurable function against `sphereUniform x r` as a rescaled integral
over the unit sphere. -/
lemma integral_sphereUniform_eq_inv_mul_integral_toSphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (x : E) (r : ℝ) {f : E → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂sphereUniform x r =
      ((volume : Measure E).toSphere Set.univ)⁻¹.toReal *
        ∫ z : Metric.sphere (0 : E) 1,
          f (x + r • (z : E)) ∂(volume : Measure E).toSphere := by
  let T : Metric.sphere (0 : E) 1 → E := fun z ↦ x + r • (z : E)
  have hT_meas : Measurable T := by
    dsimp [T]
    fun_prop
  rw [sphereUniform_eq_inv_toSphere_map, integral_smul_measure,
    integral_map hT_meas.aemeasurable hf.aestronglyMeasurable]
  rfl

/-- The integral over the unit sphere of the translate of a nonnegative measurable function is the
total surface measure times its integral against `sphereUniform`. -/
lemma lintegral_toSphere_sphere_add_eq_mul_lintegral_sphereUniform {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (x : E) (r : ℝ) {g : E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z : Metric.sphere (0 : E) 1, g (x + r • (z : E)) ∂(volume : Measure E).toSphere =
      (volume : Measure E).toSphere Set.univ * ∫⁻ y, g y ∂sphereUniform x r := by
  let κ : ℝ≥0∞ := (volume : Measure E).toSphere Set.univ
  have hκ0 : κ ≠ 0 := volume_toSphere_univ_ne_zero
  have hκtop : κ ≠ ⊤ := volume_toSphere_univ_ne_top
  have h := lintegral_sphereUniform_eq_inv_mul_lintegral_toSphere x r hg
  calc ∫⁻ z : Metric.sphere (0 : E) 1, g (x + r • (z : E)) ∂(volume : Measure E).toSphere
      = 1 * ∫⁻ z : Metric.sphere (0 : E) 1, g (x + r • (z : E)) ∂(volume : Measure E).toSphere :=
          (one_mul _).symm
    _ = (κ * κ⁻¹) * ∫⁻ z : Metric.sphere (0 : E) 1,
          g (x + r • (z : E)) ∂(volume : Measure E).toSphere := by
          rw [ENNReal.mul_inv_cancel hκ0 hκtop]
    _ = κ * (κ⁻¹ * ∫⁻ z : Metric.sphere (0 : E) 1,
          g (x + r • (z : E)) ∂(volume : Measure E).toSphere) := mul_assoc _ _ _
    _ = κ * ∫⁻ y, g y ∂sphereUniform x r := by rw [← h]

/-- The integral against `sphereUniform x r` of a nonnegative measurable function is measurable in
the radius. -/
lemma measurable_lintegral_sphereUniform {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun r : ℝ ↦ ∫⁻ y, g y ∂sphereUniform x r := by
  have h : (fun r : ℝ ↦ ∫⁻ y, g y ∂sphereUniform x r) =
      fun r : ℝ ↦ ((volume : Measure E).toSphere Set.univ)⁻¹ *
        ∫⁻ z : Metric.sphere (0 : E) 1,
          g (x + r • (z : E)) ∂(volume : Measure E).toSphere := by
    funext r
    rw [lintegral_sphereUniform_eq_inv_mul_lintegral_toSphere x r hg]
  rw [h]
  refine Measurable.const_mul ?_ ((volume : Measure E).toSphere Set.univ)⁻¹
  apply Measurable.lintegral_prod_right
  have hcont : Continuous fun p : ℝ × Metric.sphere (0 : E) 1 ↦ x + p.1 • (p.2 : E) := by
    fun_prop
  exact hg.comp hcont.measurable

/-- The integral against `sphereUniform x r` of a real measurable function is measurable in the
radius. -/
lemma measurable_integral_sphereUniform {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E)
    {h : E → ℝ} (hh : Measurable h) :
    Measurable fun r : ℝ ↦ ∫ y, h y ∂sphereUniform x r := by
  have hrep : (fun r : ℝ ↦ ∫ y, h y ∂sphereUniform x r) =
      fun r : ℝ ↦ ((volume : Measure E).toSphere Set.univ)⁻¹.toReal *
        ∫ z : Metric.sphere (0 : E) 1,
          h (x + r • (z : E)) ∂(volume : Measure E).toSphere := by
    funext r
    rw [integral_sphereUniform_eq_inv_mul_integral_toSphere x r hh]
  rw [hrep]
  refine Measurable.const_mul ?_ _
  have hmeas_curve : StronglyMeasurable (Function.uncurry
      (fun (r : ℝ) (z : Metric.sphere (0 : E) 1) ↦ h (x + r • (z : E)))) := by
    have hcont : Continuous fun p : ℝ × Metric.sphere (0 : E) 1 ↦ x + p.1 • (p.2 : E) := by
      fun_prop
    exact (hh.comp hcont.measurable).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right hmeas_curve).measurable

/-- If a measure is invariant under all linear isometries, its characteristic function is radial. -/
private lemma charFun_eq_of_norm_eq_of_map_linearIsometryEquiv_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    (hinv : ∀ e : E ≃ₗᵢ[ℝ] E, μ.map e = μ) {ξ η : E} (h : ‖ξ‖ = ‖η‖) :
    charFun μ ξ = charFun μ η := by
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (ξ - η))ᗮ.reflection
  have hRξ : R ξ = η := by
    simpa [R] using Submodule.reflection_sub h
  have hR_symm : R.symm ξ = η := by
    rw [show R.symm = R from Submodule.reflection_symm, hRξ]
  have hRη : R η = ξ := by
    have h := R.apply_symm_apply ξ
    rw [show R.symm = R from Submodule.reflection_symm, hRξ] at h
    exact h
  have hinner : ∀ y : E, inner ℝ (R y) ξ = inner ℝ y η := by
    intro y
    have h1 := (LinearIsometryEquiv.inner_map_map R y (R.symm ξ)).symm
    rw [hR_symm, hRη] at h1
    exact h1.symm
  have hf_cont : Continuous fun y : E ↦ Complex.exp (↑(inner ℝ y ξ) * Complex.I) := by fun_prop
  calc charFun μ ξ
      = ∫ y : E, Complex.exp (↑(inner ℝ y ξ) * Complex.I) ∂μ := by
          rw [charFun_apply]
    _ = ∫ y : E, Complex.exp (↑(inner ℝ y ξ) * Complex.I) ∂(μ.map R) := by
          rw [hinv R]
    _ = ∫ y : E, Complex.exp (↑(inner ℝ (R y) ξ) * Complex.I) ∂μ :=
          integral_map R.continuous.measurable.aemeasurable hf_cont.aestronglyMeasurable
    _ = ∫ y : E, Complex.exp (↑(inner ℝ y η) * Complex.I) ∂μ := by
          apply integral_congr_ae
          filter_upwards with y
          rw [hinner y]
    _ = charFun μ η := by rw [charFun_apply]

/-- A probability measure carried by `sphere 0 1` and invariant under all linear isometries is the
uniform measure on `sphere 0 1`. -/
private lemma eq_sphereUniform_zero_one_of_invariant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {ν : Measure E} (hν_prob : IsProbabilityMeasure ν)
    (hν_supp : ν (Metric.sphere (0 : E) 1)ᶜ = 0)
    (hν_inv : ∀ e : E ≃ₗᵢ[ℝ] E, ν.map e = ν) : ν = sphereUniform 0 1 := by
  let σ : Measure E := sphereUniform 0 1
  have hσ_prob : IsProbabilityMeasure σ := isProbabilityMeasure_sphereUniform 0 1
  have hσ_supp : σ (Metric.sphere (0 : E) 1)ᶜ = 0 := sphereUniform_apply_compl_sphere 0 one_pos
  have hσ_inv : ∀ e : E ≃ₗᵢ[ℝ] E, σ.map e = σ := by
    intro e
    simpa [σ] using sphereUniform_map_eq_of_linearIsometryEquiv (0 : E) 1 e
  have hν_ae_sphere : ∀ᵐ y ∂ν, y ∈ Metric.sphere (0 : E) 1 := by
    rw [ae_iff]
    change ν (Metric.sphere (0 : E) 1)ᶜ = 0
    exact hν_supp
  have hσ_ae_sphere : ∀ᵐ z ∂σ, z ∈ Metric.sphere (0 : E) 1 := by
    rw [ae_iff]
    change σ (Metric.sphere (0 : E) 1)ᶜ = 0
    exact hσ_supp
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u₀ : E := ‖v‖⁻¹ • v
  have hu₀ : ‖u₀‖ = 1 := by
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    simp [u₀, norm_smul, inv_mul_cancel₀ hvpos.ne']
  have hrad (μ : Measure E) (hμ_inv : ∀ e : E ≃ₗᵢ[ℝ] E, μ.map e = μ) {ξ : E} :
      charFun μ ξ = charFun μ (‖ξ‖ • u₀) := by
    apply charFun_eq_of_norm_eq_of_map_linearIsometryEquiv_eq hμ_inv
    simp [norm_smul, hu₀]
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [hrad ν hν_inv, hrad σ hσ_inv]
  let t : ℝ := ‖ξ‖
  have hν_t : ∀ᵐ y ∂ν, charFun σ (t • y) = charFun σ (t • u₀) := by
    filter_upwards [hν_ae_sphere] with y hy
    apply charFun_eq_of_norm_eq_of_map_linearIsometryEquiv_eq hσ_inv
    have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hy
    simp [norm_smul, hy1, hu₀]
  have hσ_t : ∀ᵐ z ∂σ, charFun ν (t • z) = charFun ν (t • u₀) := by
    filter_upwards [hσ_ae_sphere] with z hz
    apply charFun_eq_of_norm_eq_of_map_linearIsometryEquiv_eq hν_inv
    have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    simp [norm_smul, hz1, hu₀]
  let F : E × E → ℂ := fun p ↦ Complex.exp (↑(inner ℝ p.1 (t • p.2)) * Complex.I)
  have hF_cont : Continuous F := by
    dsimp [F]
    fun_prop
  have hprod_fin : IsFiniteMeasure (ν.prod σ) := by
    constructor
    rw [Measure.prod_apply MeasurableSet.univ]
    simp [measure_univ]
  have hF_int : Integrable F (ν.prod σ) := by
    refine Integrable.of_bound hF_cont.measurable.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    simp [F, Complex.norm_exp_ofReal_mul_I]
  have hinner_z : ∀ y : E, ∫ z, F (y, z) ∂σ = charFun σ (t • y) := by
    intro y
    calc ∫ z, F (y, z) ∂σ
        = ∫ z, Complex.exp (↑(inner ℝ z (t • y)) * Complex.I) ∂σ := by
          apply integral_congr_ae
          filter_upwards with z
          simp only [F]
          have hinner_eq : inner ℝ y (t • z) = inner ℝ z (t • y) := by
            rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm y z]
          rw [hinner_eq]
      _ = charFun σ (t • y) := by rw [charFun_apply]
  have hinner_y : ∀ z : E, ∫ y, F (y, z) ∂ν = charFun ν (t • z) := by
    intro z
    rw [charFun_apply]
  have hfubini1 : ∫ p : E × E, F p ∂(ν.prod σ) =
      ∫ y : E, ∫ z : E, F (y, z) ∂σ ∂ν :=
    integral_prod F hF_int
  have hfubini2 : ∫ p : E × E, F p ∂(ν.prod σ) =
      ∫ z : E, ∫ y : E, F (y, z) ∂ν ∂σ :=
    integral_prod_symm F hF_int
  have houter1 : ∫ y, ∫ z, F (y, z) ∂σ ∂ν = charFun σ (t • u₀) := by
    have hcongr : (fun y : E ↦ ∫ z, F (y, z) ∂σ) =ᵐ[ν]
        fun _ : E ↦ charFun σ (t • u₀) := by
      filter_upwards [hν_t] with y hy
      rw [hinner_z y, hy]
    rw [integral_congr_ae hcongr, integral_const]
    have hprob : IsProbabilityMeasure ν := hν_prob
    simp [Measure.real, measure_univ]
  have houter2 : ∫ z, ∫ y, F (y, z) ∂ν ∂σ = charFun ν (t • u₀) := by
    have hcongr : (fun z : E ↦ ∫ y, F (y, z) ∂ν) =ᵐ[σ]
        fun _ : E ↦ charFun ν (t • u₀) := by
      filter_upwards [hσ_t] with z hz
      rw [hinner_y z, hz]
    rw [integral_congr_ae hcongr, integral_const]
    have hprob : IsProbabilityMeasure σ := hσ_prob
    simp [Measure.real, measure_univ]
  change charFun ν (t • u₀) = charFun σ (t • u₀)
  calc charFun ν (t • u₀)
      = ∫ z, ∫ y, F (y, z) ∂ν ∂σ := houter2.symm
    _ = ∫ p : E × E, F p ∂(ν.prod σ) := hfubini2.symm
    _ = ∫ y, ∫ z, F (y, z) ∂σ ∂ν := hfubini1
    _ = charFun σ (t • u₀) := houter1

/-- A probability measure carried by a sphere and invariant under linear isometries fixing its
centre is the uniform measure on that sphere. -/
theorem eq_sphereUniform_of_isProbabilityMeasure_of_invariant {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (x : E) {r : ℝ} (hr : 0 < r)
    {ν : Measure E} [IsProbabilityMeasure ν]
    (hsupp : ν (Metric.sphere x r)ᶜ = 0)
    (hinv : ∀ e : E ≃ₗᵢ[ℝ] E, ν.map (fun y ↦ x + e (y - x)) = ν) :
    ν = sphereUniform x r := by
  let f : E → E := fun y ↦ r⁻¹ • (y - x)
  let g : E → E := fun y ↦ x + r • y
  have hf_meas : Measurable f := by
    dsimp [f]
    fun_prop
  have hg_meas : Measurable g := by
    dsimp [g]
    fun_prop
  let ν₀ : Measure E := ν.map f
  have hν₀_prob : IsProbabilityMeasure ν₀ := by
    refine ⟨?measure_univ⟩
    rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hfnorm (y : E) : ‖f y‖ = r⁻¹ * ‖y - x‖ := by
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
  have hpre_supp : f ⁻¹' (Metric.sphere (0 : E) 1)ᶜ = (Metric.sphere x r)ᶜ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_sphere, dist_eq_norm, sub_zero]
    constructor
    · intro hy hxy
      apply hy
      have hxy' : ‖y - x‖ = r := by simpa [dist_eq_norm] using hxy
      rw [hfnorm, hxy', inv_mul_cancel₀ hr.ne']
    · intro hy hfy
      apply hy
      rw [hfnorm] at hfy
      have hnorm : ‖y - x‖ = r := by
        have h := congrArg (fun t : ℝ ↦ r * t) hfy
        rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h
        exact h
      simpa [dist_eq_norm] using hnorm
  have hν₀_supp : ν₀ (Metric.sphere (0 : E) 1)ᶜ = 0 := by
    rw [Measure.map_apply hf_meas (Metric.isClosed_sphere.measurableSet.compl), hpre_supp]
    exact hsupp
  have hν₀_inv : ∀ e : E ≃ₗᵢ[ℝ] E, ν₀.map e = ν₀ := by
    intro e
    have he_meas : Measurable (e : E → E) := e.continuous.measurable
    have hcomp : (e : E → E) ∘ f = f ∘ (fun y ↦ x + e (y - x)) := by
      funext y
      simp [f, map_smul]
    calc ν₀.map e = (ν.map f).map e := rfl
      _ = ν.map ((e : E → E) ∘ f) := by rw [Measure.map_map he_meas hf_meas]
      _ = ν.map (f ∘ (fun y ↦ x + e (y - x))) := by rw [hcomp]
      _ = (ν.map (fun y ↦ x + e (y - x))).map f := by
          rw [Measure.map_map hf_meas (by fun_prop)]
      _ = ν.map f := by rw [hinv e]
      _ = ν₀ := rfl
  have hν₀_eq : ν₀ = sphereUniform 0 1 :=
    eq_sphereUniform_zero_one_of_invariant hν₀_prob hν₀_supp hν₀_inv
  have hgf : g ∘ f = id := by
    funext y
    change x + r • (r⁻¹ • (y - x)) = y
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  have hν₀_map_g : ν₀.map g = ν := by
    calc ν₀.map g = (ν.map f).map g := rfl
      _ = ν.map (g ∘ f) := by rw [Measure.map_map hg_meas hf_meas]
      _ = ν.map id := by rw [hgf]
      _ = ν := Measure.map_id
  have hσ_map_g : (sphereUniform 0 1).map g = sphereUniform x r := by
    have hT0_meas : Measurable (fun y : Metric.sphere (0 : E) 1 ↦
        (0 : E) + (1 : ℝ) • (y : E)) := by
      fun_prop
    rw [sphereUniform, sphereUniform]
    calc Measure.map g (Measure.map (fun y : Metric.sphere (0 : E) 1 ↦
          (0 : E) + (1 : ℝ) • (y : E))
          (((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere))
        = Measure.map (g ∘ (fun y : Metric.sphere (0 : E) 1 ↦
            (0 : E) + (1 : ℝ) • (y : E)))
            (((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere) :=
            Measure.map_map hg_meas hT0_meas
      _ = Measure.map (fun y : Metric.sphere (0 : E) 1 ↦ x + r • (y : E))
            (((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere) := by
            congr 1
            funext y
            simp [g]
  calc ν = ν₀.map g := hν₀_map_g.symm
    _ = (sphereUniform 0 1).map g := by rw [hν₀_eq]
    _ = sphereUniform x r := hσ_map_g

/-- Translating the centre of `sphereUniform` translates the measure. -/
lemma sphereUniform_add_eq_map_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x z : E) (r : ℝ) :
    sphereUniform (x + z) r = (sphereUniform x r).map (fun y ↦ z + y) := by
  let κ : ℝ≥0∞ := (volume : Measure E).toSphere Set.univ
  have hmeas1 : Measurable (fun y : Metric.sphere (0 : E) 1 ↦ (x + z) + r • (y : E)) := by
    fun_prop
  have hmeas2 : Measurable (fun y : Metric.sphere (0 : E) 1 ↦ x + r • (y : E)) := by
    fun_prop
  have hmeas3 : Measurable (fun y : E ↦ z + y) := by fun_prop
  rw [sphereUniform_eq_inv_toSphere_map (x + z) r, sphereUniform_eq_inv_toSphere_map x r,
    Measure.map_smul]
  · congr 1
    rw [Measure.map_map hmeas3 hmeas2]
    congr 1
    funext y
    simp [add_assoc, add_left_comm]
  · exact hmeas3.aemeasurable

/-- Integrals against `volumeIoiPow n` rewrite as an integral on `(0, ∞)` with density `r ↦ r ^ n`.
-/
private lemma lintegral_volumeIoiPow_eq (n : ℕ) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ r : Set.Ioi (0 : ℝ), H r ∂Measure.volumeIoiPow n =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * H r ∂volume := by
  have hdensity : Measurable fun r : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal ((r : ℝ) ^ n) :=
    (measurable_subtype_coe.pow_const n).ennreal_ofReal
  rw [Measure.volumeIoiPow]
  have h := lintegral_withDensity_eq_lintegral_mul
    (Measure.comap Subtype.val (volume : Measure ℝ)) hdensity (hH.comp measurable_subtype_coe)
  simp only [Function.comp_apply, Pi.mul_apply] at h
  rw [h]
  exact lintegral_subtype_comap (μ := volume) measurableSet_Ioi
    (fun r : ℝ ↦ ENNReal.ofReal (r ^ n) * H r)

/-- Polar coordinates for a nonnegative measurable function: the integral of `g(x + y) φ(|y|)`
over Lebesgue measure is the integral over radii of `r ^ (d - 1) φ(r)` times the spherical average
of `g` against `sphereUniform x r`. -/
theorem lintegral_polar_sphereUniform {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (x : E) {g : E → ℝ≥0∞} (hg : Measurable g) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y : E, g (x + y) * φ ‖y‖ ∂volume =
      (volume : Measure E).toSphere Set.univ *
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * φ r *
            (∫⁻ y, g y ∂sphereUniform x r) ∂volume := by
  let κ : ℝ≥0∞ := (volume : Measure E).toSphere Set.univ
  let n : ℕ := Module.finrank ℝ E - 1
  let F : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun p ↦ g (x + (p.2 : ℝ) • (p.1 : E)) * φ (p.2 : ℝ)
  have hF : Measurable F := by
    have h1 : Measurable fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦
        g (x + (p.2 : ℝ) • (p.1 : E)) := by
      have hcont : Continuous fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦
          x + (p.2 : ℝ) • (p.1 : E) := by fun_prop
      exact hg.comp hcont.measurable
    have h2 : Measurable fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ φ (p.2 : ℝ) := by
      have hcont : Continuous fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦ (p.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      exact hφ.comp hcont.measurable
    exact h1.mul h2
  have hmeas_rad : Measurable fun r : ℝ ↦ ∫⁻ y, g y ∂sphereUniform x r :=
    measurable_lintegral_sphereUniform x hg
  have hK : κ ≠ ⊤ := volume_toSphere_univ_ne_top
  have hzero : ∫⁻ y : E, g (x + y) * φ ‖y‖ ∂volume =
      ∫⁻ y in ({0}ᶜ : Set E), g (x + y) * φ ‖y‖ ∂volume := by
    conv_lhs => rw [← restrict_compl_singleton (μ := (volume : Measure E)) (0 : E)]
  rw [hzero]
  have hsub : ∫⁻ y in ({0}ᶜ : Set E), g (x + y) * φ ‖y‖ ∂volume =
      ∫⁻ y : ({0}ᶜ : Set E), g (x + (y : E)) * φ ‖(y : E)‖ ∂(volume.comap Subtype.val) :=
    (lintegral_subtype_comap (μ := (volume : Measure E)) (s := ({0}ᶜ : Set E))
      (measurableSet_singleton (0 : E)).compl (fun y : E ↦ g (x + y) * φ ‖y‖)).symm
  rw [hsub]
  have hcongr : ∀ y : ({0}ᶜ : Set E),
      F (homeomorphUnitSphereProd E y) = g (x + (y : E)) * φ ‖(y : E)‖ := by
    intro y
    have hnorm : ‖(y : E)‖ ≠ 0 := norm_ne_zero_iff.mpr y.2
    simp only [F, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  rw [← lintegral_congr_ae (ae_of_all _ hcongr)]
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [hmp.lintegral_comp hF, lintegral_prod_symm F hF.aemeasurable]
  have hinner : ∀ r : Set.Ioi (0 : ℝ),
      ∫⁻ z : Metric.sphere (0 : E) 1, F (z, r) ∂(volume : Measure E).toSphere =
        (∫⁻ z : Metric.sphere (0 : E) 1,
          g (x + (r : ℝ) • (z : E)) ∂(volume : Measure E).toSphere) * φ (r : ℝ) := by
    intro r
    have hgz : Measurable fun z : Metric.sphere (0 : E) 1 ↦
        g (x + (r : ℝ) • (z : E)) := by
      have hcont : Continuous fun z : Metric.sphere (0 : E) 1 ↦ x + (r : ℝ) • (z : E) := by fun_prop
      exact hg.comp hcont.measurable
    dsimp only [F]
    rw [lintegral_mul_const _ hgz]
  simp_rw [hinner]
  have hstep : ∀ r : Set.Ioi (0 : ℝ),
      (∫⁻ z : Metric.sphere (0 : E) 1,
          g (x + (r : ℝ) • (z : E)) ∂(volume : Measure E).toSphere) * φ (r : ℝ) =
        κ * ((∫⁻ y, g y ∂sphereUniform x r) * φ (r : ℝ)) := by
    intro r
    rw [lintegral_toSphere_sphere_add_eq_mul_lintegral_sphereUniform x (r : ℝ) hg, mul_assoc]
  simp_rw [hstep]
  let H : ℝ → ℝ≥0∞ := fun r ↦ κ * ((∫⁻ y, g y ∂sphereUniform x r) * φ r)
  have hH : Measurable H := by
    dsimp [H]
    exact (hmeas_rad.mul hφ).const_mul κ
  have hpow := lintegral_volumeIoiPow_eq n (H := H) hH
  change ∫⁻ r : Set.Ioi (0 : ℝ), H r ∂Measure.volumeIoiPow n = _
  rw [hpow]
  have hrearr : (fun r : ℝ ↦ ENNReal.ofReal (r ^ n) * H r) =
      fun r : ℝ ↦ κ * (ENNReal.ofReal (r ^ n) * φ r * ∫⁻ y, g y ∂sphereUniform x r) := by
    funext r
    dsimp [H]
    ac_rfl
  rw [hrearr, lintegral_const_mul' κ _ hK]

/-- Polar coordinates for a bounded nonnegative measurable function: the real-integral version. -/
private lemma integral_polar_sphereUniform_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (x : E) {h : E → ℝ} (hh_meas : Measurable h) (hh0 : ∀ y, 0 ≤ h y)
    {C : ℝ} (hC : ∀ y, h y ≤ C) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ r, 0 ≤ φ r)
    (hφ_int : ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * ENNReal.ofReal (φ r) ∂volume < ⊤) :
    ∫ y : E, h (x + y) * φ ‖y‖ ∂volume =
      ((volume : Measure E).toSphere Set.univ).toReal *
        ∫ r in Set.Ioi (0 : ℝ),
          r ^ (Module.finrank ℝ E - 1) * φ r *
            (∫ y, h y ∂sphereUniform x r) ∂volume := by
  let n : ℕ := Module.finrank ℝ E - 1
  let κ : ℝ≥0∞ := (volume : Measure E).toSphere Set.univ
  have hC0 : 0 ≤ C := (hh0 0).trans (hC 0)
  have hH_int (r : ℝ) : Integrable h (sphereUniform x r) := by
    have hprob : IsProbabilityMeasure (sphereUniform x r) := isProbabilityMeasure_sphereUniform x r
    refine Integrable.of_bound hh_meas.aestronglyMeasurable C (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hh0 y)]
    exact hC y
  have hH_lin (r : ℝ) :
      ∫⁻ y, ENNReal.ofReal (h y) ∂sphereUniform x r =
        ENNReal.ofReal (∫ y, h y ∂sphereUniform x r) :=
    (ofReal_integral_eq_lintegral_ofReal (hH_int r) (ae_of_all _ hh0)).symm
  have hL_meas : Measurable (fun y : E ↦ h (x + y) * φ ‖y‖) := by
    have h1 : Measurable fun y : E ↦ h (x + y) := hh_meas.comp (by fun_prop)
    have h2 : Measurable fun y : E ↦ φ ‖y‖ := hφ.comp (by fun_prop)
    exact h1.mul h2
  have hL_nonneg : ∀ y : E, 0 ≤ h (x + y) * φ ‖y‖ := fun y ↦ mul_nonneg (hh0 _) (hφ0 _)
  have hinner_le (r : ℝ) :
      ∫⁻ y, ENNReal.ofReal (h y) ∂sphereUniform x r ≤ ENNReal.ofReal C := by
    calc ∫⁻ y, ENNReal.ofReal (h y) ∂sphereUniform x r
        ≤ ∫⁻ _, ENNReal.ofReal C ∂sphereUniform x r :=
          lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hC y)
      _ = ENNReal.ofReal C * (sphereUniform x r) Set.univ := lintegral_const _
      _ = ENNReal.ofReal C := by
          have hprob : IsProbabilityMeasure (sphereUniform x r) := isProbabilityMeasure_sphereUniform x r
          rw [measure_univ, mul_one]
  have hφ_meas_rad : Measurable fun r : ℝ ↦
      ENNReal.ofReal (r ^ n) * ENNReal.ofReal (φ r) :=
    ((measurable_id.pow_const n).ennreal_ofReal).mul hφ.ennreal_ofReal
  have hlint_fin :
      ∫⁻ y : E, ENNReal.ofReal (h (x + y)) * ENNReal.ofReal (φ ‖y‖) ∂volume < ⊤ := by
    have hpol := lintegral_polar_sphereUniform x hh_meas.ennreal_ofReal hφ.ennreal_ofReal
    change ∫⁻ y : E, ENNReal.ofReal (h (x + y)) * ENNReal.ofReal (φ ‖y‖) ∂volume =
      κ * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) *
        ENNReal.ofReal (φ r) * (∫⁻ y, ENNReal.ofReal (h y) ∂sphereUniform x r) ∂volume at hpol
    rw [hpol]
    calc κ * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) *
          ENNReal.ofReal (φ r) * (∫⁻ y, ENNReal.ofReal (h y) ∂sphereUniform x r) ∂volume
        ≤ κ * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) *
            ENNReal.ofReal (φ r) * ENNReal.ofReal C ∂volume := by
          gcongr with r
          exact hinner_le r
      _ = κ * ((∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) *
            ENNReal.ofReal (φ r) ∂volume) * ENNReal.ofReal C) := by
          congr 1
          exact lintegral_mul_const _ hφ_meas_rad
      _ < ⊤ := by
          refine ENNReal.mul_lt_top (volume_toSphere_univ_ne_top.lt_top) ?_
          exact ENNReal.mul_lt_top hφ_int ENNReal.ofReal_lt_top
  have hL_ofReal : (fun y : E ↦ ENNReal.ofReal (h (x + y) * φ ‖y‖)) =
      fun y : E ↦ ENNReal.ofReal (h (x + y)) * ENNReal.ofReal (φ ‖y‖) := by
    funext y
    exact ENNReal.ofReal_mul (hh0 (x + y))
  have hL_int : Integrable (fun y : E ↦ h (x + y) * φ ‖y‖) volume := by
    refine (lintegral_ofReal_ne_top_iff_integrable hL_meas.aestronglyMeasurable
      (ae_of_all _ hL_nonneg)).mp ?_
    rw [hL_ofReal]
    exact hlint_fin.ne
  let gint : ℝ → ℝ := fun r ↦ ∫ y, h y ∂sphereUniform x r
  have hgint_meas : Measurable gint := measurable_integral_sphereUniform x hh_meas
  have hgint_nonneg : ∀ r : ℝ, 0 ≤ gint r := fun r ↦ integral_nonneg fun y ↦ hh0 y
  have hgint_le (r : ℝ) : gint r ≤ C := by
    have hfin : IsFiniteMeasure (sphereUniform x r) := by
      constructor
      rw [(isProbabilityMeasure_sphereUniform x r).measure_univ]
      exact ENNReal.one_lt_top
    have hIntC : Integrable (fun _ : E ↦ C) (sphereUniform x r) := integrable_const C
    calc gint r ≤ ∫ _ : E, C ∂sphereUniform x r :=
          integral_mono (hH_int r) hIntC fun y ↦ hC y
      _ = C := by
          rw [integral_const]
          have hprob : IsProbabilityMeasure (sphereUniform x r) := isProbabilityMeasure_sphereUniform x r
          simp [Measure.real, measure_univ]
  let ψ : ℝ → ℝ := fun r ↦ r ^ n * φ r
  have hψ_meas : Measurable ψ := (measurable_id.pow_const n).mul hφ
  have hpow_int : Integrable ψ (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h_ae_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] ψ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (pow_nonneg hr.le n) (hφ0 r)
    have hlin_eq : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ n * φ r) ∂volume =
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * ENNReal.ofReal (φ r) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact ENNReal.ofReal_mul (pow_nonneg hr.le n)
    refine (lintegral_ofReal_ne_top_iff_integrable hψ_meas.aestronglyMeasurable h_ae_nonneg).mp ?_
    rw [hlin_eq]
    exact hφ_int.ne
  have hR_int : Integrable (fun r : ℝ ↦ r ^ n * φ r * gint r)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine hpow_int.mul_bdd (c := C) hgint_meas.aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hgint_nonneg r)]
    exact hgint_le r
  let J : ℝ := ∫ r in Set.Ioi (0 : ℝ), r ^ n * φ r * gint r ∂volume
  have hR_ae_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun r : ℝ ↦ r ^ n * φ r * gint r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (mul_nonneg (pow_nonneg hr.le n) (hφ0 r)) (hgint_nonneg r)
  have hR_ofReal : ENNReal.ofReal J =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ n * φ r * gint r) ∂volume :=
    ofReal_integral_eq_lintegral_ofReal hR_int hR_ae_nonneg
  have hRHS_lin :
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * ENNReal.ofReal (φ r) *
          (∫⁻ y, ENNReal.ofReal (h y) ∂sphereUniform x r) ∂volume = ENNReal.ofReal J := by
    simp_rw [hH_lin]
    rw [hR_ofReal]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrn : 0 ≤ r ^ n := pow_nonneg hr.le n
    rw [← ENNReal.ofReal_mul hrn, ← ENNReal.ofReal_mul (mul_nonneg hrn (hφ0 r))]
  have hL_ofReal_eq : ENNReal.ofReal (∫ y : E, h (x + y) * φ ‖y‖ ∂volume) =
      ∫⁻ y : E, ENNReal.ofReal (h (x + y)) * ENNReal.ofReal (φ ‖y‖) ∂volume := by
    rw [ofReal_integral_eq_lintegral_ofReal hL_int (ae_of_all _ hL_nonneg), hL_ofReal]
  have hcombined : ENNReal.ofReal (∫ y : E, h (x + y) * φ ‖y‖ ∂volume) =
      ENNReal.ofReal (κ.toReal * J) := by
    rw [hL_ofReal_eq, lintegral_polar_sphereUniform x hh_meas.ennreal_ofReal hφ.ennreal_ofReal,
      hRHS_lin, ← ENNReal.ofReal_toReal (volume_toSphere_univ_ne_top),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  have hJ_nonneg : 0 ≤ J := integral_nonneg_of_ae hR_ae_nonneg
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hL_nonneg)
    (mul_nonneg ENNReal.toReal_nonneg hJ_nonneg)).mp hcombined
  simpa [J, gint, n, κ] using hreal

/-- A bounded measurable function is integrable against `sphereUniform x r`. -/
lemma integrable_of_abs_bound_sphereUniform {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (x : E) (r : ℝ) {h : E → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ y, |h y| ≤ C) : Integrable h (sphereUniform x r) := by
  have hfin : IsFiniteMeasure (sphereUniform x r) := by
    constructor
    rw [(isProbabilityMeasure_sphereUniform x r).measure_univ]
    exact ENNReal.one_lt_top
  refine Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hC y

/-- If the radial density `r ^ (d - 1) φ(r)` is integrable on `(0, ∞)`, then `φ(|y|)` is
integrable on `E`. -/
private lemma integrable_comp_norm_of_lintegral_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ r, 0 ≤ φ r)
    (hφ_int : ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * ENNReal.ofReal (φ r) ∂volume < ⊤) :
    Integrable (fun y : E ↦ φ ‖y‖) volume := by
  let n : ℕ := Module.finrank ℝ E - 1
  let κ : ℝ≥0∞ := (volume : Measure E).toSphere Set.univ
  have hmeas : Measurable fun y : E ↦ φ ‖y‖ := hφ.comp continuous_norm.measurable
  have hlin : ∫⁻ y : E, ENNReal.ofReal (φ ‖y‖) ∂volume < ⊤ := by
    have hpol := lintegral_polar_sphereUniform (0 : E) (g := fun _ ↦ 1) measurable_const
      hφ.ennreal_ofReal
    have hlin_eq : ∫⁻ y : E, (1 : ℝ≥0∞) * ENNReal.ofReal (φ ‖y‖) ∂volume =
        ∫⁻ y : E, ENNReal.ofReal (φ ‖y‖) ∂volume := by simp
    rw [← hlin_eq, hpol]
    have hcongr : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal (r ^ n) * ENNReal.ofReal (φ r) *
          (∫⁻ y : E, (1 : ℝ≥0∞) ∂sphereUniform (0 : E) r)
        = ENNReal.ofReal (r ^ n) * ENNReal.ofReal (φ r) * 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [lintegral_const]
      have hprob : IsProbabilityMeasure (sphereUniform (0 : E) r) :=
        isProbabilityMeasure_sphereUniform 0 r
      rw [measure_univ, mul_one]
    rw [lintegral_congr_ae hcongr]
    calc κ * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) *
          ENNReal.ofReal (φ r) * 1 ∂volume
        = κ * ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ n) * ENNReal.ofReal (φ r) ∂volume := by simp
      _ < ⊤ := ENNReal.mul_lt_top (volume_toSphere_univ_ne_top.lt_top) hφ_int
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (ae_of_all _ fun y ↦ hφ0 ‖y‖)).mp hlin.ne

/-- The function `r ↦ r ^ (d - 1) φ(r)` is integrable on `(0, ∞)` when its lintegral is finite. -/
lemma integrable_pow_mul_of_lintegral_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ r, 0 ≤ φ r)
    (hφ_int : ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * ENNReal.ofReal (φ r) ∂volume < ⊤) :
    Integrable (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) * φ r)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  let n : ℕ := Module.finrank ℝ E - 1
  have hψ_meas : Measurable fun r : ℝ ↦ r ^ n * φ r := (measurable_id.pow_const n).mul hφ
  have h_ae_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun r : ℝ ↦ r ^ n * φ r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.le n) (hφ0 r)
  have hlin_eq : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ n * φ r) ∂volume =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * ENNReal.ofReal (φ r) ∂volume := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ENNReal.ofReal_mul (pow_nonneg hr.le n)
  refine (lintegral_ofReal_ne_top_iff_integrable hψ_meas.aestronglyMeasurable h_ae_nonneg).mp ?_
  rw [hlin_eq]
  exact hφ_int.ne

/-- A bounded measurable translate times a radial integrable density is integrable. -/
private lemma integrable_mul_comp_norm_of_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (x : E) {h : E → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ y, |h y| ≤ C)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ r, 0 ≤ φ r)
    (hφ_int : ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * ENNReal.ofReal (φ r) ∂volume < ⊤) :
    Integrable (fun y : E ↦ h (x + y) * φ ‖y‖) volume := by
  have hφ_int_E : Integrable (fun y : E ↦ φ ‖y‖) volume :=
    integrable_comp_norm_of_lintegral_lt_top hφ hφ0 hφ_int
  have hcomp_meas : Measurable fun y : E ↦ h (x + y) := hh.comp (by fun_prop)
  have hbound : ∀ᵐ y : E ∂volume, ‖h (x + y)‖ ≤ C := ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs]
    exact hC (x + y)
  have h := hφ_int_E.mul_bdd (c := C) hcomp_meas.aestronglyMeasurable hbound
  simpa [mul_comm] using h

/-- The radius integrand of the polar formula is integrable for bounded measurable `h`. -/
lemma integrable_pow_mul_integral_sphereUniform_of_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (x : E) {h : E → ℝ}
    (hh : Measurable h) {C : ℝ} (hC : ∀ y, |h y| ≤ C) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ r, 0 ≤ φ r)
    (hφ_int : ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * ENNReal.ofReal (φ r) ∂volume < ⊤) :
    Integrable (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) * φ r *
      (∫ y, h y ∂sphereUniform x r)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hpow_int := integrable_pow_mul_of_lintegral_lt_top hφ hφ0 hφ_int
  have hgint_meas : Measurable fun r : ℝ ↦ ∫ y, h y ∂sphereUniform x r :=
    measurable_integral_sphereUniform x hh
  have hgint_bound (r : ℝ) : ‖∫ y, h y ∂sphereUniform x r‖ ≤ C := by
    have hfin : IsFiniteMeasure (sphereUniform x r) := by
      constructor
      rw [(isProbabilityMeasure_sphereUniform x r).measure_univ]
      exact ENNReal.one_lt_top
    have hbound : ∀ᵐ y : E ∂sphereUniform x r, ‖h y‖ ≤ C := ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]
      exact hC y
    calc ‖∫ y, h y ∂sphereUniform x r‖ ≤ C * (sphereUniform x r).real Set.univ :=
          norm_integral_le_of_norm_le_const hbound
      _ = C := by
          have hprob : IsProbabilityMeasure (sphereUniform x r) := isProbabilityMeasure_sphereUniform x r
          simp [Measure.real, measure_univ]
  refine hpow_int.mul_bdd (c := C) hgint_meas.aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
  exact hgint_bound r

/-- Polar coordinates for a bounded measurable real function. -/
theorem integral_polar_sphereUniform {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (x : E) {g : E → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ r, 0 ≤ φ r)
    (hφ_int : ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * ENNReal.ofReal (φ r) ∂volume < ⊤) :
    ∫ y : E, g (x + y) * φ ‖y‖ ∂volume =
      ((volume : Measure E).toSphere Set.univ).toReal *
        ∫ r in Set.Ioi (0 : ℝ),
          r ^ (Module.finrank ℝ E - 1) * φ r *
            (∫ y, g y ∂sphereUniform x r) ∂volume := by
  let gpos : E → ℝ := fun y ↦ max (g y) 0
  let gneg : E → ℝ := fun y ↦ max (-g y) 0
  have hgpos_meas : Measurable gpos := hg.max measurable_const
  have hgneg_meas : Measurable gneg := hg.neg.max measurable_const
  have hgpos0 : ∀ y, 0 ≤ gpos y := fun y ↦ le_max_right _ _
  have hgneg0 : ∀ y, 0 ≤ gneg y := fun y ↦ le_max_right _ _
  have hgpos_le : ∀ y, gpos y ≤ C := by
    intro y
    have h := (le_max_left (g y) 0)
    have h' : gpos y = max (g y) 0 := rfl
    rw [h']
    exact max_le ((le_abs_self (g y)).trans (hC y)) (by linarith [abs_nonneg (g y), hC y])
  have hgneg_le : ∀ y, gneg y ≤ max (-g y) 0 := fun y ↦ le_rfl
  have hC0 : 0 ≤ C := (abs_nonneg (g 0)).trans (hC 0)
  have hgneg_le' : ∀ y, gneg y ≤ C := by
    intro y
    exact max_le (by linarith [(neg_le_abs (g y)).trans (hC y)]) hC0
  have hg_split (y : E) : g y = gpos y - gneg y := by
    simp only [gpos, gneg]
    rcases le_total (g y) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  have hC_gpos : ∀ y, |gpos y| ≤ C := fun y ↦ by
    rw [abs_of_nonneg (hgpos0 y)]
    exact hgpos_le y
  have hC_gneg : ∀ y, |gneg y| ≤ C := fun y ↦ by
    rw [abs_of_nonneg (hgneg0 y)]
    exact hgneg_le' y
  have hpos_eq := integral_polar_sphereUniform_nonneg x hgpos_meas hgpos0 hgpos_le hφ hφ0 hφ_int
  have hneg_eq := integral_polar_sphereUniform_nonneg x hgneg_meas hgneg0 hgneg_le' hφ hφ0 hφ_int
  have hL_pos : Integrable (fun y : E ↦ gpos (x + y) * φ ‖y‖) volume :=
    integrable_mul_comp_norm_of_bound x hgpos_meas hC_gpos hφ hφ0 hφ_int
  have hL_neg : Integrable (fun y : E ↦ gneg (x + y) * φ ‖y‖) volume :=
    integrable_mul_comp_norm_of_bound x hgneg_meas hC_gneg hφ hφ0 hφ_int
  have hL_split : ∫ y : E, g (x + y) * φ ‖y‖ ∂volume =
      ∫ y : E, gpos (x + y) * φ ‖y‖ ∂volume -
        ∫ y : E, gneg (x + y) * φ ‖y‖ ∂volume := by
    rw [← integral_sub hL_pos hL_neg]
    apply integral_congr_ae
    filter_upwards with y
    rw [← sub_mul, ← hg_split (x + y)]
  have hH_pos_int (r : ℝ) : Integrable gpos (sphereUniform x r) :=
    integrable_of_abs_bound_sphereUniform x r hgpos_meas hC_gpos
  have hH_neg_int (r : ℝ) : Integrable gneg (sphereUniform x r) :=
    integrable_of_abs_bound_sphereUniform x r hgneg_meas hC_gneg
  have hR_point (r : ℝ) : ∫ y, g y ∂sphereUniform x r =
      (∫ y, gpos y ∂sphereUniform x r) - (∫ y, gneg y ∂sphereUniform x r) := by
    rw [← integral_sub (hH_pos_int r) (hH_neg_int r)]
    apply integral_congr_ae
    filter_upwards with y
    exact hg_split y
  have hA_pos : Integrable (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) * φ r *
      (∫ y, gpos y ∂sphereUniform x r)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrable_pow_mul_integral_sphereUniform_of_bound x hgpos_meas hC_gpos hφ hφ0 hφ_int
  have hA_neg : Integrable (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) * φ r *
      (∫ y, gneg y ∂sphereUniform x r)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrable_pow_mul_integral_sphereUniform_of_bound x hgneg_meas hC_gneg hφ hφ0 hφ_int
  have hR_split :
      ∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * φ r *
          (∫ y, g y ∂sphereUniform x r) ∂volume =
        ∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * φ r *
            (∫ y, gpos y ∂sphereUniform x r) ∂volume -
          ∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * φ r *
            (∫ y, gneg y ∂sphereUniform x r) ∂volume := by
    rw [← integral_sub hA_pos hA_neg]
    apply integral_congr_ae
    filter_upwards with r
    rw [hR_point r]
    ring
  calc ∫ y : E, g (x + y) * φ ‖y‖ ∂volume
      = (∫ y : E, gpos (x + y) * φ ‖y‖ ∂volume) -
          ∫ y : E, gneg (x + y) * φ ‖y‖ ∂volume := hL_split
    _ = (((volume : Measure E).toSphere Set.univ).toReal *
          ∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * φ r *
            (∫ y, gpos y ∂sphereUniform x r) ∂volume) -
        (((volume : Measure E).toSphere Set.univ).toReal *
          ∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * φ r *
            (∫ y, gneg y ∂sphereUniform x r) ∂volume) := by rw [hpos_eq, hneg_eq]
    _ = ((volume : Measure E).toSphere Set.univ).toReal *
          ((∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * φ r *
            (∫ y, gpos y ∂sphereUniform x r) ∂volume) -
          ∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * φ r *
            (∫ y, gneg y ∂sphereUniform x r) ∂volume) := by ring
    _ = ((volume : Measure E).toSphere Set.univ).toReal *
          ∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * φ r *
            (∫ y, g y ∂sphereUniform x r) ∂volume := by rw [← hR_split]

end Kallenberg.Internal.PotentialTheory
