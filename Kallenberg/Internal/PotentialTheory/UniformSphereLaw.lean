/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.PotentialSphereUniform
public import Kallenberg.PotentialTheory.Definitions

/-! # Auxiliary results: The uniform law on a sphere, polar coordinates, spherical cones

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.SphereMeans`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace Pointwise

namespace Kallenberg.Internal.PotentialTheory

/-! ### The uniform measure on a sphere -/

/-- [kallenberg2021], before Lemma 34.3: in dimension `d ≥ 1` and for `r > 0`, the uniform law on
the sphere is a probability measure carried by the sphere and invariant under linear isometries
fixing its center. -/
theorem isProbabilityMeasure_sphereUniform_and_map_eq {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (sphereUniform x r) ∧ sphereUniform x r (Metric.sphere x r)ᶜ = 0 ∧
      ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        (sphereUniform x r).map (fun y ↦ x + e (y - x)) = sphereUniform x r := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero (NeZero.ne d))
  exact ⟨isProbabilityMeasure_sphereUniform x r, sphereUniform_apply_compl_sphere x hr,
    sphereUniform_map_eq_of_linearIsometryEquiv x r⟩

/-- If a function continuous on a sphere is bounded above by `M` there and has spherical average
`M`, it equals `M` everywhere on the sphere. -/
theorem eq_const_of_continuousOn_sphere_of_integral_sphereUniform_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (x : E) {r : ℝ} (hr : 0 < r)
    {g : E → ℝ} {M : ℝ} (hg : ContinuousOn g (Metric.sphere x r))
    (hle : ∀ y ∈ Metric.sphere x r, g y ≤ M)
    (hint : ∫ y, g y ∂sphereUniform x r = M) :
    ∀ y ∈ Metric.sphere x r, g y = M := by
  classical
  have hsph : MeasurableSet (Metric.sphere x r) := Metric.isClosed_sphere.measurableSet
  have hcompact : IsCompact (Metric.sphere x r) := isCompact_sphere x r
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hg
  let g' : E → ℝ := fun y ↦ if y ∈ Metric.sphere x r then g y else 0
  have hg'_meas : Measurable g' := by
    refine measurable_of_restrict_of_restrict_compl hsph ?_ ?_
    · have hcont : Continuous ((Metric.sphere x r).domRestrict g) :=
        continuousOn_iff_continuous_domRestrict.mp hg
      have hdom : (Metric.sphere x r).domRestrict g' = (Metric.sphere x r).domRestrict g := by
        funext y
        simp only [Set.domRestrict, g', ite_eq_left y.2]
      rw [hdom]
      exact hcont.measurable
    · change Measurable fun y : ((Metric.sphere x r)ᶜ : Set E) ↦ g' (y : E)
      have hdom : (fun y : ((Metric.sphere x r)ᶜ : Set E) ↦ g' (y : E)) =
          fun _ : ((Metric.sphere x r)ᶜ : Set E) ↦ (0 : ℝ) := by
        funext y
        have hy : (y : E) ∉ Metric.sphere x r := y.2
        simp only [g', ite_eq_right hy]
      rw [hdom]
      exact measurable_const
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hC' : ∀ y ∈ Metric.sphere x r, |g y| ≤ max C 0 := by
    intro y hy
    rw [← Real.norm_eq_abs]
    exact (hC y hy).trans (le_max_left C 0)
  have hg'_bound : ∀ y, |g' y| ≤ max C 0 := by
    intro y
    by_cases hy : y ∈ Metric.sphere x r
    · simp only [g', ite_eq_left hy]
      exact hC' y hy
    · simp only [g', ite_eq_right hy, abs_zero]
      exact hC0
  have hae_sphere : ∀ᵐ y ∂sphereUniform x r, y ∈ Metric.sphere x r := by
    rw [ae_iff]
    change sphereUniform x r (Metric.sphere x r)ᶜ = 0
    exact sphereUniform_apply_compl_sphere x hr
  let h : E → ℝ := fun y ↦ M - g' y
  have hh_meas : Measurable h := measurable_const.sub hg'_meas
  have hh_bound : ∀ y, |h y| ≤ |M| + max C 0 := by
    intro y
    calc |h y| = |M - g' y| := rfl
      _ ≤ |M| + |g' y| := abs_sub _ _
      _ ≤ |M| + max C 0 := by linarith [hg'_bound y]
  have hh_int : Integrable h (sphereUniform x r) :=
    integrable_of_abs_bound_sphereUniform x r hh_meas hh_bound
  have hh_nonneg_ae : ∀ᵐ y ∂sphereUniform x r, 0 ≤ h y := by
    filter_upwards [hae_sphere] with y hy
    have hgy : g y ≤ M := hle y hy
    have hg'y : g' y = g y := by simp only [g', ite_eq_left hy]
    change 0 ≤ M - g' y
    rw [hg'y]
    linarith
  have hfin : IsFiniteMeasure (sphereUniform x r) := by
    constructor
    rw [(isProbabilityMeasure_sphereUniform x r).measure_univ]
    exact ENNReal.one_lt_top
  have hM_int : Integrable (fun _ : E ↦ M) (sphereUniform x r) := integrable_const M
  have hg'_int : Integrable g' (sphereUniform x r) :=
    integrable_of_abs_bound_sphereUniform x r hg'_meas hg'_bound
  have hg'_integral : ∫ y, g' y ∂sphereUniform x r = ∫ y, g y ∂sphereUniform x r := by
    apply integral_congr_ae
    filter_upwards [hae_sphere] with y hy
    simp only [g', ite_eq_left hy]
  have hM_integral : ∫ y : E, M ∂sphereUniform x r = M := by
    rw [integral_const]
    have hprob : IsProbabilityMeasure (sphereUniform x r) := isProbabilityMeasure_sphereUniform x r
    simp [Measure.real, measure_univ]
  have hint_h : ∫ y : E, h y ∂sphereUniform x r = 0 := by
    calc ∫ y : E, h y ∂sphereUniform x r
        = ∫ y : E, M ∂sphereUniform x r - ∫ y : E, g' y ∂sphereUniform x r := by
            change ∫ y : E, (fun _ : E ↦ M) y - g' y ∂sphereUniform x r = _
            exact integral_sub hM_int hg'_int
      _ = M - ∫ y : E, g y ∂sphereUniform x r := by rw [hM_integral, hg'_integral]
      _ = 0 := by rw [hint, sub_self]
  have hh_zero_ae : h =ᵐ[sphereUniform x r] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hh_nonneg_ae hh_int).mp hint_h
  have h_lin_zero : ∫⁻ y : E, ENNReal.ofReal (h y) ∂sphereUniform x r = 0 := by
    apply (lintegral_eq_zero_iff hh_meas.ennreal_ofReal).mpr
    filter_upwards [hh_zero_ae] with y hy
    simp [hy]
  let κ : ℝ≥0∞ := (volume : Measure E).toSphere Set.univ
  have hκinv0 : κ⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr volume_toSphere_univ_ne_top
  have h_lin_sphere : ∫⁻ z : Metric.sphere (0 : E) 1,
      ENNReal.ofReal (h (x + r • (z : E))) ∂(volume : Measure E).toSphere = 0 := by
    have heq := lintegral_sphereUniform_eq_inv_mul_lintegral_toSphere x r
      (f := fun y : E ↦ ENNReal.ofReal (h y)) hh_meas.ennreal_ofReal
    rw [h_lin_zero] at heq
    have hprod : κ⁻¹ * (∫⁻ z : Metric.sphere (0 : E) 1,
        ENNReal.ofReal (h (x + r • (z : E))) ∂(volume : Measure E).toSphere) = 0 := heq.symm
    rcases mul_eq_zero.mp hprod with hzero | hzero
    · exact absurd hzero hκinv0
    · exact hzero
  let H : Metric.sphere (0 : E) 1 → ℝ := fun z ↦ h (x + r • (z : E))
  have hφ_mem : ∀ z : Metric.sphere (0 : E) 1, x + r • (z : E) ∈ Metric.sphere x r := by
    intro z
    have hz : ‖(z : E)‖ = 1 := by simp
    rw [Metric.mem_sphere, dist_eq_norm]
    simp [norm_smul, abs_of_pos hr, hz]
  have hH_cont : Continuous H := by
    have hφ_cont : Continuous fun z : Metric.sphere (0 : E) 1 ↦ x + r • (z : E) := by fun_prop
    have hg_comp : ContinuousOn (fun z : Metric.sphere (0 : E) 1 ↦ g (x + r • (z : E))) Set.univ :=
      hg.comp hφ_cont.continuousOn (fun z _ ↦ hφ_mem z)
    have hg_cont : Continuous fun z : Metric.sphere (0 : E) 1 ↦ g (x + r • (z : E)) :=
      continuousOn_univ.mp hg_comp
    have hfun : H = fun z : Metric.sphere (0 : E) 1 ↦ M - g (x + r • (z : E)) := by
      funext z
      have hmem := hφ_mem z
      dsimp only [H, h]
      simp only [g', ite_eq_left hmem]
    rw [hfun]
    exact continuous_const.sub hg_cont
  have hH_meas : Measurable H := hH_cont.measurable
  have hH_nonneg : ∀ z : Metric.sphere (0 : E) 1, 0 ≤ H z := by
    intro z
    have hmem := hφ_mem z
    have hgy : g (x + r • (z : E)) ≤ M := hle _ hmem
    have hHeq : H z = M - g (x + r • (z : E)) := by
      dsimp only [H, h]
      simp only [g', ite_eq_left hmem]
    rw [hHeq]
    linarith
  have hH_lin_zero : ∫⁻ z : Metric.sphere (0 : E) 1,
      ENNReal.ofReal (H z) ∂(volume : Measure E).toSphere = 0 := by
    simpa [H] using h_lin_sphere
  have hH_ae : ∀ᵐ z ∂(volume : Measure E).toSphere, H z = 0 := by
    have h := (lintegral_eq_zero_iff hH_meas.ennreal_ofReal).mp hH_lin_zero
    filter_upwards [h] with z hz
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (hH_nonneg z)
  have hH_zero : ∀ z : Metric.sphere (0 : E) 1, H z = 0 := by
    intro z0
    by_contra hz0
    have hpos : 0 < H z0 := lt_of_le_of_ne (hH_nonneg z0) (Ne.symm hz0)
    let U : Set (Metric.sphere (0 : E) 1) := {z | 0 < H z}
    have hU_open : IsOpen U := isOpen_lt continuous_const hH_cont
    have hU_nonempty : U.Nonempty := ⟨z0, hpos⟩
    have hU_pos : 0 < (volume : Measure E).toSphere U :=
      hU_open.measure_pos ((volume : Measure E).toSphere) hU_nonempty
    have hU_null : (volume : Measure E).toSphere U = 0 := by
      have hzero_set : (volume : Measure E).toSphere {z | H z ≠ 0} = 0 := by
        rwa [ae_iff] at hH_ae
      apply measure_mono_null ?_ hzero_set
      intro z hz
      exact (show H z ≠ 0 from ne_of_gt hz)
    exact hU_pos.ne' hU_null
  intro y hy
  let z : Metric.sphere (0 : E) 1 := ⟨r⁻¹ • (y - x), by
    have hy' : ‖y - x‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hy
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hr, hy', inv_mul_cancel₀ hr.ne']⟩
  have hφz : x + r • (z : E) = y := by
    change x + r • (r⁻¹ • (y - x)) = y
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  have hHz := hH_zero z
  have hHval : H z = M - g y := by
    dsimp only [H, h]
    rw [hφz]
    simp only [g', ite_eq_left hy]
  rw [hHval] at hHz
  linarith

/-! ### Spherical cones -/

/-- Check of `sphericalCone`, before Lemma 34.4 of [kallenberg2021]: for `0 < c < |a|` the cone with
vertex `v` and direction `a` is closed and its interior is not empty; for `c = |a| > 0` it is the
half-line from `v` in the direction `a`. -/
theorem interior_sphericalCone_nonempty_and_sphericalCone_norm_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) {a : E} (ha : a ≠ 0) :
    (∀ c, 0 < c → c < ‖a‖ → IsClosed (sphericalCone v a c) ∧
      (interior (sphericalCone v a c)).Nonempty) ∧
      sphericalCone v a ‖a‖ = {x | ∃ s : ℝ, 0 ≤ s ∧ x = v + s • a} := by
  have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  constructor
  · intro c hc hca
    have hclosed : IsClosed (sphericalCone v a c) := by
      change IsClosed {x : E | c * ‖x - v‖ ≤ inner ℝ (x - v) a}
      exact isClosed_le (by fun_prop) (by fun_prop)
    refine ⟨hclosed, ?_⟩
    let x₀ : E := v + a
    have hx₀ : x₀ ∈ interior (sphericalCone v a c) := by
      have hopen : IsOpen {x : E | c * ‖x - v‖ < inner ℝ (x - v) a} := by
        have hcont : Continuous fun x : E ↦ inner ℝ (x - v) a - c * ‖x - v‖ := by fun_prop
        have hset : {x : E | c * ‖x - v‖ < inner ℝ (x - v) a} =
            {x : E | 0 < inner ℝ (x - v) a - c * ‖x - v‖} := by
          ext x
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro hx; linarith
          · intro hx; linarith
        rw [hset]
        exact isOpen_lt continuous_const hcont
      have hsub : {x : E | c * ‖x - v‖ < inner ℝ (x - v) a} ⊆ sphericalCone v a c := by
        intro x hx
        change c * ‖x - v‖ < inner ℝ (x - v) a at hx
        exact hx.le
      have hx₀_open : x₀ ∈ {x : E | c * ‖x - v‖ < inner ℝ (x - v) a} := by
        change c * ‖(v + a) - v‖ < inner ℝ ((v + a) - v) a
        rw [add_sub_cancel_left, real_inner_self_eq_norm_sq]
        have h1 : c * ‖a‖ < ‖a‖ * ‖a‖ := by
          have : c < ‖a‖ := hca
          nlinarith [norm_nonneg a]
        have h2 : ‖a‖ * ‖a‖ = ‖a‖ ^ 2 := by ring
        linarith
      exact interior_maximal hsub hopen hx₀_open
    exact ⟨x₀, hx₀⟩
  · ext x
    constructor
    · intro hx
      change ‖a‖ * ‖x - v‖ ≤ inner ℝ (x - v) a at hx
      have hle : inner ℝ (x - v) a ≤ ‖x - v‖ * ‖a‖ := real_inner_le_norm (x - v) a
      have heq : inner ℝ (x - v) a = ‖x - v‖ * ‖a‖ := le_antisymm hle (by simpa [mul_comm] using hx)
      have hsmul : ‖a‖ • (x - v) = ‖x - v‖ • a := (inner_eq_norm_mul_iff_real).mp heq
      refine ⟨‖x - v‖ / ‖a‖, div_nonneg (norm_nonneg _) hnorm_pos.le, ?_⟩
      have hxsub : x - v = (‖x - v‖ / ‖a‖) • a := by
        have hsmul' : (‖a‖)⁻¹ • (‖a‖ • (x - v)) = (‖a‖)⁻¹ • (‖x - v‖ • a) := by rw [hsmul]
        rw [inv_smul_smul₀ hnorm_pos.ne', smul_smul, inv_mul_eq_div] at hsmul'
        exact hsmul'
      rw [← hxsub]
      abel
    · rintro ⟨s, hs, rfl⟩
      change ‖a‖ * ‖(v + s • a) - v‖ ≤ inner ℝ ((v + s • a) - v) a
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
      ring_nf
      exact le_rfl

end Kallenberg.Internal.PotentialTheory
