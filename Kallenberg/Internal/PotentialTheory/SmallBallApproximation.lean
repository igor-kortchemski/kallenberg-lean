/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.PotentialRadialMollifier
public import Kallenberg.Internal.PotentialTheory.PotentialBallMean
public import Kallenberg.PotentialTheory.Definitions

/-! # Auxiliary results

For a lower semicontinuous function, small balls suffice; smooth approximation from below.

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.SphereMeans`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty Convolution

namespace Kallenberg.Internal.PotentialTheory

/-- The nonnegative function `f`, truncated at level `k` on `D` and set to zero outside `D`. -/
noncomputable def truncatedENNReal {E : Type*} (D : Set E) (f : E → ℝ≥0∞) (k : ℕ) : E → ℝ≥0∞ :=
  D.indicator fun y ↦ min (f y) (k : ℝ≥0∞)

/-- The real-valued form of `truncatedENNReal`. -/
noncomputable def truncatedReal {E : Type*} (D : Set E) (f : E → ℝ≥0∞) (k : ℕ) : E → ℝ :=
  fun y ↦ (truncatedENNReal D f k y).toReal

/-- On `D`, the truncated function is `min (f y) k`. -/
lemma truncatedENNReal_of_mem {E : Type*} {D : Set E} {f : E → ℝ≥0∞} {k : ℕ} {y : E}
    (hy : y ∈ D) : truncatedENNReal D f k y = min (f y) (k : ℝ≥0∞) := by
  simp [truncatedENNReal, Set.indicator_of_mem hy]

/-- On `D`, the real-valued truncated function is `min (f y) k`. -/
lemma truncatedReal_of_mem {E : Type*} {D : Set E} {f : E → ℝ≥0∞} {k : ℕ} {y : E}
    (hy : y ∈ D) : truncatedReal D f k y = (min (f y) (k : ℝ≥0∞)).toReal := by
  simp [truncatedReal, truncatedENNReal_of_mem hy]

/-- The function truncated at level `k` is at most `k`. -/
lemma truncatedENNReal_le {E : Type*} {D : Set E} {f : E → ℝ≥0∞} {k : ℕ} (y : E) :
    truncatedENNReal D f k y ≤ (k : ℝ≥0∞) := by
  by_cases hy : y ∈ D
  · rw [truncatedENNReal_of_mem hy]
    exact min_le_right _ _
  · simp [truncatedENNReal, Set.indicator_of_notMem hy]

/-- The truncated function is finite. -/
lemma truncatedENNReal_ne_top {E : Type*} {D : Set E} {f : E → ℝ≥0∞} {k : ℕ} (y : E) :
    truncatedENNReal D f k y ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (truncatedENNReal_le y)

/-- The real-valued truncated function is nonnegative. -/
lemma truncatedReal_nonneg {E : Type*} {D : Set E} {f : E → ℝ≥0∞} {k : ℕ} (y : E) :
    0 ≤ truncatedReal D f k y := ENNReal.toReal_nonneg

/-- The real-valued function truncated at level `k` is at most `k`. -/
lemma truncatedReal_le {E : Type*} {D : Set E} {f : E → ℝ≥0∞} {k : ℕ} (y : E) :
    truncatedReal D f k y ≤ (k : ℝ) := by
  exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top k) (truncatedENNReal_le y)).trans_eq
    (ENNReal.toReal_natCast k)

/-- The real-valued function truncated at level `k` is at most `k` in absolute value. -/
lemma abs_truncatedReal_le {E : Type*} {D : Set E} {f : E → ℝ≥0∞} {k : ℕ} (y : E) :
    |truncatedReal D f k y| ≤ (k : ℝ) := by
  rw [abs_of_nonneg (truncatedReal_nonneg y)]
  exact truncatedReal_le y

/-- The truncation of a function that is lower semicontinuous on the open set `D` is measurable. -/
lemma measurable_truncatedENNReal {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hD : IsOpen D) (hf : LowerSemicontinuousOn f D)
    (k : ℕ) : Measurable (truncatedENNReal D f k) := by
  have hfmeas : Measurable (D.domRestrict f) := lowerSemicontinuous_restrict_iff.mpr hf |>.measurable
  apply measurable_of_restrict_of_restrict_compl hD.measurableSet
  · have hmin : Measurable fun y : D ↦ min (f (y : EuclideanSpace ℝ (Fin d))) (k : ℝ≥0∞) :=
      hfmeas.min measurable_const
    convert hmin using 1
    funext y
    exact truncatedENNReal_of_mem y.2
  · have hzero : (Dᶜ.domRestrict (truncatedENNReal D f k)) = fun _ ↦ (0 : ℝ≥0∞) := by
      funext y
      simp [truncatedENNReal, Set.indicator_of_notMem y.2]
    rw [hzero]
    exact measurable_const

/-- The real-valued truncation of a function that is lower semicontinuous on the open set `D` is
measurable. -/
lemma measurable_truncatedReal {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hD : IsOpen D) (hf : LowerSemicontinuousOn f D)
    (k : ℕ) : Measurable (truncatedReal D f k) :=
  (measurable_truncatedENNReal hD hf k).ennreal_toReal

/-- Taking `ENNReal.toReal` preserves lower semicontinuity for functions finite on their domain. -/
private lemma lowerSemicontinuousOn_toReal_of_ne_top {E : Type*} [TopologicalSpace E]
    {D : Set E} {g : E → ℝ≥0∞} (hg : LowerSemicontinuousOn g D)
    (hgfin : ∀ x ∈ D, g x ≠ ⊤) : LowerSemicontinuousOn (fun x ↦ (g x).toReal) D := by
  intro x hx a ha
  change a < (g x).toReal at ha
  by_cases ha0 : a < 0
  · exact Filter.Eventually.of_forall fun y ↦ ha0.trans_le ENNReal.toReal_nonneg
  · have ha0' : 0 ≤ a := le_of_not_gt ha0
    have hgxpos : 0 < g x := by
      by_contra hgx
      have hgx0 : g x = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hgx)
      rw [hgx0, ENNReal.toReal_zero] at ha
      linarith
    have hlt : ENNReal.ofReal a < g x := by
      rw [← ENNReal.ofReal_toReal (hgfin x hx)]
      exact (ENNReal.ofReal_lt_ofReal_iff' ).2
        ⟨ha, ENNReal.toReal_pos (ne_of_gt hgxpos) (hgfin x hx)⟩
    filter_upwards [hg x hx (ENNReal.ofReal a) hlt,
      self_mem_nhdsWithin] with y hy hyD
    have hyfin := hgfin y hyD
    rw [← ENNReal.ofReal_toReal hyfin] at hy
    exact ((ENNReal.ofReal_lt_ofReal_iff' ).1 hy).1

/-- The real-valued truncation of a function that is lower semicontinuous on `D` is lower
semicontinuous on `D`. -/
lemma lowerSemicontinuousOn_truncatedReal {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : LowerSemicontinuousOn f D) (k : ℕ) :
    LowerSemicontinuousOn (truncatedReal D f k) D := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ min (f y) (k : ℝ≥0∞)
  have hg : LowerSemicontinuousOn g D := hf.inf lowerSemicontinuousOn_const
  have hgfin : ∀ y ∈ D, g y ≠ ⊤ := fun y _ ↦ ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _)
  have hreal := lowerSemicontinuousOn_toReal_of_ne_top hg hgfin
  intro y hy a ha
  rw [truncatedReal_of_mem hy] at ha
  filter_upwards [hreal y hy a ha, self_mem_nhdsWithin] with z hz hzD
  rw [truncatedReal_of_mem hzD]
  exact hz

/-- The bounded real truncation inherits the small-sphere inequality. -/
private lemma integral_truncatedReal_sphereUniform_le {d : ℕ} [NeZero d]
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hD : IsOpen D) (hf : LowerSemicontinuousOn f D) {ε : ℝ}
    (h : ∀ x r, 0 < r → r < ε → Metric.closedBall x r ⊆ D →
      ∫⁻ y, f y ∂sphereUniform x r ≤ f x)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (hrε : r < ε)
    (hK : Metric.closedBall x r ⊆ D) :
    ∫ y, truncatedReal D f k y ∂sphereUniform x r ≤ truncatedReal D f k x := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := sphereUniform x r
  let g : E → ℝ := truncatedReal D f k
  let F : E → ℝ≥0∞ := truncatedENNReal D f k
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]
    exact NeZero.pos d)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_sphereUniform x r
  have hxD : x ∈ D := hK (Metric.mem_closedBall_self hr.le)
  have haeD : ∀ᵐ y ∂μ, y ∈ D := by
    rw [ae_iff]
    change μ Dᶜ = 0
    apply measure_mono_null _ (sphereUniform_apply_compl_sphere x hr)
    exact Set.compl_subset_compl.2 (Metric.sphere_subset_closedBall.trans hK)
  have hgmeas : Measurable g := measurable_truncatedReal hD hf k
  have hgInt : Integrable g μ := by
    refine Integrable.of_bound hgmeas.aestronglyMeasurable (k : ℝ) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_truncatedReal_le y
  have hgnonneg : 0 ≤ᵐ[μ] g := ae_of_all _ fun y ↦ truncatedReal_nonneg y
  have hlin : ∫⁻ y, ENNReal.ofReal (g y) ∂μ = ∫⁻ y, F y ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [haeD] with y hy
    change ENNReal.ofReal (truncatedReal D f k y) = truncatedENNReal D f k y
    exact ENNReal.ofReal_toReal (truncatedENNReal_ne_top y)
  have hF_le_left : ∫⁻ y, F y ∂μ ≤ f x := by
    have hmono : ∫⁻ y, F y ∂μ ≤ ∫⁻ y, f y ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [haeD] with y hy
      rw [show F y = min (f y) (k : ℝ≥0∞) from truncatedENNReal_of_mem hy]
      exact min_le_left _ _
    exact hmono.trans (h x r hr hrε hK)
  have hF_le_right : ∫⁻ y, F y ∂μ ≤ (k : ℝ≥0∞) := by
    have hmono : ∫⁻ y, F y ∂μ ≤ ∫⁻ _ : E, (k : ℝ≥0∞) ∂μ :=
      lintegral_mono fun y ↦ truncatedENNReal_le y
    simpa [μ] using hmono
  have hF_le_min : ∫⁻ y, F y ∂μ ≤ min (f x) (k : ℝ≥0∞) :=
    le_min hF_le_left hF_le_right
  have hOf : ENNReal.ofReal (∫ y, g y ∂μ) ≤ ENNReal.ofReal (g x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgInt hgnonneg, hlin]
    rw [show g x = (min (f x) (k : ℝ≥0∞)).toReal from truncatedReal_of_mem hxD,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _))]
    exact hF_le_min
  exact (ENNReal.ofReal_le_ofReal_iff (truncatedReal_nonneg x)).mp hOf

/-- Mollification of a real function by the radial kernel at scale `h`. -/
noncomputable def mollify {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : E → ℝ) (h : ℝ) (x : E) : ℝ :=
  ∫ y, g (x + y) * radialMollifier (E := E) h y ∂volume

private lemma mollify_eq_convolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : E → ℝ) (h : ℝ) :
    mollify g h = radialMollifier (E := E) h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  funext x
  rw [mollify, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  calc ∫ y, g (x + y) * radialMollifier (E := E) h y ∂volume =
      ∫ y, radialMollifier (E := E) h (-y) * g (x + y) ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        rw [radialMollifier_neg]
        ring
    _ = ∫ y, radialMollifier (E := E) h y * g (x - y) ∂volume :=
      by simpa only [neg_neg, sub_eq_add_neg] using
        (integral_neg_eq_self (fun y ↦ radialMollifier (E := E) h (-y) * g (x + y)) volume).symm

/-- A bounded measurable function on `ℝ^d` is locally integrable. -/
lemma locallyIntegrable_of_measurable_abs_bound {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) : LocallyIntegrable g volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  refine IntegrableOn.of_bound hK.measure_lt_top hg.aestronglyMeasurable C (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hC y

private lemma integrable_mollify_integrand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    {h : ℝ} (hh : 0 < h) (x : E) : Integrable (fun y ↦ g (x + y) * radialMollifier (E := E) h y) volume := by
  have hcomp : AEStronglyMeasurable (fun y ↦ g (x + y)) volume :=
    (hg.comp (by fun_prop)).aestronglyMeasurable
  have hbound : ∀ᵐ y : E ∂volume, ‖g (x + y)‖ ≤ C := ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs]
    exact hC _
  have hint := (integrable_radialMollifier (E := E) hh).mul_bdd hcomp hbound
  simpa [mul_comm] using hint

/-- The mollification of a locally integrable function is smooth. -/
lemma contDiff_mollify {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : LocallyIntegrable g) {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify g h) := by
  rw [mollify_eq_convolution]
  exact (hasCompactSupport_radialMollifier hh).contDiff_convolution_left _
    (contDiff_radialMollifier h) hg

/-- The mollification of a nonnegative function is nonnegative. -/
lemma mollify_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : ∀ y, 0 ≤ g y) {h : ℝ} (hh : 0 < h) (x : E) :
    0 ≤ mollify g h x := by
  apply integral_nonneg
  intro y
  exact mul_nonneg (hg _) (radialMollifier_nonneg hh y)

/-- If `0 ≤ g ≤ C`, then the mollification of `g` is at most `C`. -/
lemma mollify_le_of_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y) {C : ℝ}
    (hC : ∀ y, g y ≤ C) {h : ℝ} (hh : 0 < h) (x : E) : mollify g h x ≤ C := by
  have hint : Integrable (fun y ↦ g (x + y) * radialMollifier (E := E) h y) volume :=
    integrable_mollify_integrand hg (fun y ↦ by rw [abs_of_nonneg (hg0 y)]; exact hC y) hh x
  have hψ : Integrable (fun y ↦ C * radialMollifier (E := E) h y) volume :=
    (integrable_radialMollifier hh).const_mul C
  have hmono : mollify g h x ≤ ∫ y, C * radialMollifier (E := E) h y ∂volume := by
    apply integral_mono hint hψ
    intro y
    exact mul_le_mul_of_nonneg_right (hC _) (radialMollifier_nonneg hh y)
  rw [integral_const_mul, integral_radialMollifier hh, mul_one] at hmono
  exact hmono

/-- The inner domain of points at distance greater than `h` from the complement of `D`. -/
def innerDomain {E : Type*} [PseudoMetricSpace E] (D : Set E) (h : ℝ) : Set E :=
  {x | ENNReal.ofReal h < Metric.infEDist x Dᶜ}

/-- The inner domain is open. -/
lemma isOpen_innerDomain {E : Type*} [PseudoMetricSpace E] (D : Set E) (h : ℝ) :
    IsOpen (innerDomain D h) :=
  isOpen_lt continuous_const Metric.continuous_infEDist

/-- A closed ball of radius at most `h`, with center in the inner domain of parameter `h`, is
contained in `D`. -/
lemma closedBall_subset_of_mem_innerDomain {E : Type*} [PseudoMetricSpace E]
    {D : Set E} {x : E} {h : ℝ} (hx : x ∈ innerDomain D h) {r : ℝ} (hr : r ≤ h) :
    Metric.closedBall x r ⊆ D := by
  intro z hz
  by_contra hzD
  have hle := Metric.infEDist_le_edist_of_mem (x := x) (show z ∈ Dᶜ from hzD)
  rw [edist_dist] at hle
  have hd : dist x z ≤ r := by simpa [Metric.mem_closedBall, dist_comm] using hz
  have hdh : dist x z ≤ h := hd.trans hr
  have hof : ENNReal.ofReal (dist x z) ≤ ENNReal.ofReal h := ENNReal.ofReal_le_ofReal hdh
  exact (not_lt_of_ge (hle.trans hof)) hx

/-- For `h > 0`, the inner domain is contained in `D`. -/
lemma mem_of_mem_innerDomain {E : Type*} [PseudoMetricSpace E]
    {D : Set E} {x : E} {h : ℝ} (hh : 0 < h) (hx : x ∈ innerDomain D h) : x ∈ D := by
  have hsub := closedBall_subset_of_mem_innerDomain hx (r := 0) hh.le
  exact hsub (Metric.mem_closedBall_self (le_refl 0))

/-- Mollification lies below the bounded truncation on the corresponding inner domain. -/
lemma mollify_truncatedReal_le {d : ℕ} [NeZero d]
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hD : IsOpen D) (hf : LowerSemicontinuousOn f D) {ε : ℝ}
    (h : ∀ x r, 0 < r → r < ε → Metric.closedBall x r ⊆ D →
      ∫⁻ y, f y ∂sphereUniform x r ≤ f x)
    (k : ℕ) {a : ℝ} (ha : 0 < a) (haε : a < ε) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ innerDomain D a) :
    mollify (truncatedReal D f k) a x ≤ truncatedReal D f k x := by
  let E := EuclideanSpace ℝ (Fin d)
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]
    exact NeZero.pos d)
  apply integral_mul_radialMollifier_le_of_forall_sphereUniform_le x ha
    (measurable_truncatedReal hD hf k) (fun y ↦ abs_truncatedReal_le y)
  intro r hr hra
  exact integral_truncatedReal_sphereUniform_le hD hf h k x hr (hra.trans haε)
    (closedBall_subset_of_mem_innerDomain hx hra.le)

private lemma integrable_uncurry_mollify_sphere {d : ℕ} [NeZero d]
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Integrable (Function.uncurry fun z y ↦ g (z + y) * radialMollifier (E := EuclideanSpace ℝ (Fin d)) a y)
      ((sphereUniform x r).prod volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]
    exact NeZero.pos d)
  let _ : IsProbabilityMeasure (sphereUniform x r) := isProbabilityMeasure_sphereUniform x r
  have hψ : Integrable (radialMollifier (E := E) a) volume := integrable_radialMollifier ha
  have hdom : Integrable (fun p : E × E ↦ C * radialMollifier (E := E) a p.2)
      ((sphereUniform x r).prod volume) := (integrable_const C).mul_prod hψ
  apply Integrable.mono' hdom
  · have hadd : Measurable fun p : E × E ↦ g (p.1 + p.2) := hg.comp (by fun_prop)
    have hker : Measurable fun p : E × E ↦ radialMollifier (E := E) a p.2 :=
      (contDiff_radialMollifier a).continuous.measurable.comp measurable_snd
    exact (hadd.mul hker).aestronglyMeasurable
  · apply ae_of_all
    rintro ⟨z, y⟩
    dsimp only [Function.uncurry]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (radialMollifier_nonneg ha y)]
    exact mul_le_mul_of_nonneg_right (hC _) (radialMollifier_nonneg ha y)

/-- The spherical mean inequality for a mollified bounded truncation, with room for the mollifier
support in the ball contained in `D`. -/
private lemma integral_mollify_truncatedReal_sphereUniform_le {d : ℕ} [NeZero d]
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hD : IsOpen D) (hf : LowerSemicontinuousOn f D) {ε : ℝ}
    (h : ∀ x r, 0 < r → r < ε → Metric.closedBall x r ⊆ D →
      ∫⁻ y, f y ∂sphereUniform x r ≤ f x)
    (k : ℕ) {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (hrε : r < ε)
    (hK : Metric.closedBall x (r + a) ⊆ D) :
    ∫ z, mollify (truncatedReal D f k) a z ∂sphereUniform x r ≤
      mollify (truncatedReal D f k) a x := by
  let E := EuclideanSpace ℝ (Fin d)
  let g : E → ℝ := truncatedReal D f k
  let μ : Measure E := sphereUniform x r
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]
    exact NeZero.pos d)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_sphereUniform x r
  have hg : Measurable g := measurable_truncatedReal hD hf k
  have hgC : ∀ y, |g y| ≤ (k : ℝ) := abs_truncatedReal_le
  have hF : Integrable (Function.uncurry fun z y ↦ g (z + y) * radialMollifier (E := E) a y)
      (μ.prod volume) := integrable_uncurry_mollify_sphere hg hgC ha x r
  have hswap : ∫ z, mollify g a z ∂μ =
      ∫ y, (∫ z, g (z + y) ∂μ) * radialMollifier (E := E) a y ∂volume := by
    rw [show (fun z ↦ mollify g a z) =
      (fun z ↦ ∫ y, g (z + y) * radialMollifier (E := E) a y ∂volume) from rfl]
    rw [integral_integral_swap hF]
    apply integral_congr_ae
    filter_upwards with y
    rw [integral_mul_const]
  rw [hswap]
  have hpoint : ∀ y : E, (∫ z, g (z + y) ∂μ) * radialMollifier (E := E) a y ≤
      g (x + y) * radialMollifier (E := E) a y := by
    intro y
    by_cases hy : ‖y‖ < a
    · have hsub : Metric.closedBall (x + y) r ⊆ D := by
        intro z hz
        apply hK
        rw [Metric.mem_closedBall] at hz ⊢
        calc dist z x ≤ dist z (x + y) + dist (x + y) x := dist_triangle _ _ _
          _ ≤ r + a := by
            apply add_le_add hz
            have hxy : dist (x + y) x = ‖y‖ := by simp [dist_eq_norm]
            rw [hxy]
            exact hy.le
      have hm := integral_truncatedReal_sphereUniform_le hD hf h k (x + y) hr hrε hsub
      rw [sphereUniform_add_eq_map_add, integral_map (by fun_prop) hg.aestronglyMeasurable] at hm
      have hm' : (∫ z, g (z + y) ∂μ) ≤ g (x + y) := by
        simpa only [μ, add_comm] using hm
      exact mul_le_mul_of_nonneg_right hm' (radialMollifier_nonneg ha y)
    · have hya : a ≤ ‖y‖ := le_of_not_gt hy
      rw [radialMollifier_eq_zero_of_le_norm ha hya, mul_zero, mul_zero]
  have hleft : Integrable (fun y ↦ (∫ z, g (z + y) ∂μ) * radialMollifier (E := E) a y) volume := by
    have hi := hF.integral_prod_right
    convert hi using 1
    funext y
    dsimp only [Function.uncurry]
    rw [integral_mul_const]
  exact integral_mono hleft (integrable_mollify_integrand hg hgC ha x) hpoint

/-- The Laplacian of a mollified bounded truncation is nonpositive on the inner domain. -/
lemma laplacian_mollify_truncatedReal_nonpos {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hD : IsOpen D) (hf : LowerSemicontinuousOn f D)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x r, 0 < r → r < ε → Metric.closedBall x r ⊆ D →
      ∫⁻ y, f y ∂sphereUniform x r ≤ f x)
    (k : ℕ) {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ innerDomain D a) :
    Laplacian.laplacian (mollify (truncatedReal D f k) a) x ≤ 0 := by
  have hgInt : LocallyIntegrable (truncatedReal D f k) volume :=
    locallyIntegrable_of_measurable_abs_bound (measurable_truncatedReal hD hf k) abs_truncatedReal_le
  obtain ⟨b, hb0, hab, hb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx
  have hbpos : 0 < b := by
    apply ENNReal.ofReal_pos.mp
    exact (ENNReal.ofReal_pos.2 ha).trans hab
  have habreal : a < b := (ENNReal.ofReal_lt_ofReal_iff hbpos).mp hab
  have hxb : x ∈ innerDomain D b := hb
  let η : ℝ := min (b - a) ε
  have hη : 0 < η := lt_min (sub_pos.mpr habreal) hε
  apply laplacian_nonpos_of_integral_sphereUniform_le hQ x
    ((contDiff_mollify hgInt ha).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) hη
  intro r hr hrη
  have hrb : r < b - a := hrη.trans_le (min_le_left _ _)
  have hrε : r < ε := hrη.trans_le (min_le_right _ _)
  apply integral_mollify_truncatedReal_sphereUniform_le hD hf h k ha x hr hrε
  apply closedBall_subset_of_mem_innerDomain hxb
  linarith

/-- A compact closed ball inside `D` lies in a uniform inner domain, at a scale as small as desired.
-/
private lemma exists_innerDomain_closedBall {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) (hK : Metric.closedBall x R ⊆ D) :
    ∃ a : ℝ, 0 < a ∧ a < ε ∧ Metric.closedBall x R ⊆ innerDomain D a := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x R
  have hKne : K.Nonempty := ⟨x, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨z, hzK, hzmin⟩ := (ProperSpace.isCompact_closedBall x R).exists_isMinOn hKne
    Metric.continuous_infEDist.continuousOn
  have hzD : z ∈ D := hK hzK
  have hzcl : z ∉ closure Dᶜ := by
    rw [hD.isClosed_compl.closure_eq]
    exact Set.notMem_compl_iff.2 hzD
  have hzpos : 0 < Metric.infEDist z Dᶜ := Metric.infEDist_pos_iff_notMem_closure.2 hzcl
  by_cases hne : Dᶜ.Nonempty
  · have hzfin : Metric.infEDist z Dᶜ ≠ ⊤ := Metric.infEDist_ne_top hne
    let a₀ : ℝ := (Metric.infEDist z Dᶜ).toReal
    have ha₀ : 0 < a₀ := ENNReal.toReal_pos (ne_of_gt hzpos) hzfin
    let a : ℝ := min (a₀ / 2) (ε / 2)
    have ha : 0 < a := lt_min (half_pos ha₀) (half_pos hε)
    have haε : a < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    refine ⟨a, ha, haε, fun y hy ↦ ?_⟩
    have hmin : Metric.infEDist z Dᶜ ≤ Metric.infEDist y Dᶜ := hzmin hy
    apply lt_of_lt_of_le _ hmin
    have haa₀ : a ≤ a₀ / 2 := min_le_left _ _
    calc ENNReal.ofReal a ≤ ENNReal.ofReal (a₀ / 2) := ENNReal.ofReal_le_ofReal haa₀
      _ < ENNReal.ofReal a₀ := by
        apply (ENNReal.ofReal_lt_ofReal_iff ha₀).2
        exact half_lt_self ha₀
      _ = Metric.infEDist z Dᶜ := ENNReal.ofReal_toReal hzfin
  · have hDc : Dᶜ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨ε / 2, half_pos hε, half_lt_self hε, fun y hy ↦ ?_⟩
    simp [innerDomain, hDc, Metric.infEDist_empty]

/-- If `b < g x`, lower semicontinuity makes `b` an eventual lower bound for the mollifications at
`x`, along every sequence of positive scales tending to zero. -/
private lemma eventually_le_mollify_of_lt {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hD : IsOpen D) (hg : LowerSemicontinuousOn g D)
    (hgmeas : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {b : ℝ} (hb : b < g x)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, b ≤ mollify g (a n) x := by
  have hev : ∀ᶠ y in 𝓝 x, b < g y := by
    have hh := hg x hx b hb
    rwa [hD.nhdsWithin_eq hx] at hh
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hev
  filter_upwards [ha0.eventually (Iio_mem_nhds hδ)] with n hn
  have hint : Integrable (fun y ↦ g (x + y) * radialMollifier (E := EuclideanSpace ℝ (Fin d)) (a n) y)
      volume := integrable_mollify_integrand hgmeas hC (ha n) x
  have hconst : Integrable (fun y ↦ b * radialMollifier (E := EuclideanSpace ℝ (Fin d)) (a n) y)
      volume := (integrable_radialMollifier (ha n)).const_mul b
  have hmono : (∫ y, b * radialMollifier (E := EuclideanSpace ℝ (Fin d)) (a n) y ∂volume) ≤
      mollify g (a n) x := by
    apply integral_mono hconst hint
    intro y
    by_cases hy : ‖y‖ < a n
    · have hxy : dist (x + y) x < δ := by
        rw [show dist (x + y) x = ‖y‖ by simp [dist_eq_norm]]
        exact hy.trans hn
      have hgy : b < g (x + y) := hδball (by simpa [Metric.mem_ball] using hxy)
      exact mul_le_mul_of_nonneg_right hgy.le (radialMollifier_nonneg (ha n) y)
    · have hay : a n ≤ ‖y‖ := le_of_not_gt hy
      dsimp only
      rw [radialMollifier_eq_zero_of_le_norm (ha n) hay, mul_zero, mul_zero]
  rw [integral_const_mul, integral_radialMollifier (ha n), mul_one] at hmono
  exact hmono

/-- At a point of `D`, the truncation of a lower semicontinuous function is at most the lower limit
of its mollifications, when the parameter of the mollifier tends to `0`. -/
lemma ofReal_truncatedReal_le_liminf_mollify {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hD : IsOpen D) (hf : LowerSemicontinuousOn f D) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0)) :
    ENNReal.ofReal (truncatedReal D f k x) ≤
      liminf (fun n ↦ ENNReal.ofReal (mollify (truncatedReal D f k) (a n) x)) atTop := by
  apply (le_liminf_iff (h₁ := by isBoundedDefault) (h₂ := by isBoundedDefault)).2
  intro b hb
  have hbfin : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb.le
  have hbreal : b.toReal < truncatedReal D f k x := (ENNReal.lt_ofReal_iff_toReal_lt hbfin).mp hb
  obtain ⟨c, hbc, hcg⟩ := exists_between hbreal
  have hev := eventually_le_mollify_of_lt hD (lowerSemicontinuousOn_truncatedReal hf k)
    (measurable_truncatedReal hD hf k) abs_truncatedReal_le hx hcg ha ha0
  filter_upwards [hev] with n hn
  apply (ENNReal.lt_ofReal_iff_toReal_lt hbfin).2
  exact hbc.trans_le hn

/-- Every bounded truncation has the spherical mean inequality on every closed ball in `D`. -/
private lemma lintegral_truncatedENNReal_le {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hD : IsOpen D) (hf : LowerSemicontinuousOn f D)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x r, 0 < r → r < ε → Metric.closedBall x r ⊆ D →
      ∫⁻ y, f y ∂sphereUniform x r ≤ f x)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (hK : Metric.closedBall x R ⊆ D) :
    ∫⁻ y, truncatedENNReal D f k y ∂sphereUniform x R ≤ f x := by
  let E := EuclideanSpace ℝ (Fin d)
  let g : E → ℝ := truncatedReal D f k
  let μ : Measure E := sphereUniform x R
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]
    exact NeZero.pos d)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_sphereUniform x R
  obtain ⟨a₀, ha₀, ha₀ε, hKa₀⟩ := exists_innerDomain_closedBall hD hε x hR hK
  let a : ℕ → ℝ := fun n ↦ a₀ * (1 / (n + 1 : ℝ))
  have ha (n : ℕ) : 0 < a n := mul_pos ha₀ (by positivity)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul a₀
    simpa only [a, mul_zero] using ht
  have haa₀ (n : ℕ) : a n ≤ a₀ := by
    have hfactor : 1 / (n + 1 : ℝ) ≤ 1 := by
      apply div_le_one₀ (by positivity) |>.2
      norm_num [Nat.cast_add, Nat.cast_one]
    simpa only [a, mul_one] using mul_le_mul_of_nonneg_left hfactor ha₀.le
  have hinner (n : ℕ) : Metric.closedBall x R ⊆ innerDomain D (a n) := by
    intro y hy
    exact (ENNReal.ofReal_le_ofReal (haa₀ n)).trans_lt (hKa₀ hy)
  have haε (n : ℕ) : a n < ε := (haa₀ n).trans_lt ha₀ε
  have hgInt : LocallyIntegrable g volume :=
    locallyIntegrable_of_measurable_abs_bound (measurable_truncatedReal hD hf k) abs_truncatedReal_le
  have hmean (n : ℕ) : ∫ z, mollify g (a n) z ∂μ ≤ g x := by
    have hΔ : ∀ y ∈ Metric.closedBall x R, Laplacian.laplacian (mollify g (a n)) y ≤ 0 := by
      intro y hy
      exact laplacian_mollify_truncatedReal_nonpos hQ hD hf hε h k (ha n) (hinner n hy)
    have hsmooth : ContDiff ℝ 2 (mollify g (a n)) :=
      (contDiff_mollify hgInt (ha n)).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    exact (integral_sphereUniform_le_of_laplacian_nonpos hQ x hR hsmooth hΔ).trans
      (mollify_truncatedReal_le hD hf h k (ha n) (haε n) (hinner n (Metric.mem_closedBall_self hR.le)))
  have hbound (n : ℕ) : ∫⁻ y, ENNReal.ofReal (mollify g (a n) y) ∂μ ≤ f x := by
    have hMmeas : Measurable (mollify g (a n)) := (contDiff_mollify hgInt (ha n)).continuous.measurable
    have hMInt : Integrable (mollify g (a n)) μ := by
      refine Integrable.of_bound hMmeas.aestronglyMeasurable (k : ℝ) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mollify_nonneg truncatedReal_nonneg (ha n) y)]
      exact mollify_le_of_bound (measurable_truncatedReal hD hf k) truncatedReal_nonneg
        (fun y ↦ truncatedReal_le y) (ha n) y
    have hMnonneg : 0 ≤ᵐ[μ] mollify g (a n) :=
      ae_of_all _ fun y ↦ mollify_nonneg truncatedReal_nonneg (ha n) y
    rw [← ofReal_integral_eq_lintegral_ofReal hMInt hMnonneg]
    have hof : ENNReal.ofReal (∫ z, mollify g (a n) z ∂μ) ≤ ENNReal.ofReal (g x) :=
      ENNReal.ofReal_le_ofReal (hmean n)
    apply hof.trans
    rw [show g x = truncatedReal D f k x from rfl, truncatedReal,
      ENNReal.ofReal_toReal (truncatedENNReal_ne_top x)]
    rw [truncatedENNReal_of_mem (hK (Metric.mem_closedBall_self hR.le))]
    exact min_le_left _ _
  have haeD : ∀ᵐ y ∂μ, y ∈ D := by
    rw [ae_iff]
    change μ Dᶜ = 0
    apply measure_mono_null _ (sphereUniform_apply_compl_sphere x hR)
    exact Set.compl_subset_compl.2 (Metric.sphere_subset_closedBall.trans hK)
  have hpoint : ∀ᵐ y ∂μ, ENNReal.ofReal (g y) ≤
      liminf (fun n ↦ ENNReal.ofReal (mollify g (a n) y)) atTop := by
    filter_upwards [haeD] with y hy
    simpa only [g, truncatedReal, ENNReal.ofReal_toReal (truncatedENNReal_ne_top y)] using
      ofReal_truncatedReal_le_liminf_mollify hD hf k hy ha ha0
  have hfatou := lintegral_liminf_le (u := atTop) (μ := μ)
    (f := fun n y ↦ ENNReal.ofReal (mollify g (a n) y))
    (fun n ↦ (contDiff_mollify hgInt (ha n)).continuous.measurable.ennreal_ofReal)
  have hleft : ∫⁻ y, truncatedENNReal D f k y ∂μ =
      ∫⁻ y, ENNReal.ofReal (g y) ∂μ := by
    apply lintegral_congr
    intro y
    exact (ENNReal.ofReal_toReal (truncatedENNReal_ne_top y)).symm
  rw [hleft]
  calc ∫⁻ y, ENNReal.ofReal (g y) ∂μ ≤
      ∫⁻ y, liminf (fun n ↦ ENNReal.ofReal (mollify g (a n) y)) atTop ∂μ :=
      lintegral_mono_ae hpoint
    _ ≤ liminf (fun n ↦ ∫⁻ y, ENNReal.ofReal (mollify g (a n) y) ∂μ) atTop := hfatou
    _ ≤ f x := liminf_le_of_frequently_le ((Filter.Eventually.of_forall hbound).frequently)

/-- The truncated function is nondecreasing in the level `k`. -/
lemma monotone_truncatedENNReal {E : Type*} {D : Set E} {f : E → ℝ≥0∞} :
    Monotone fun k : ℕ ↦ truncatedENNReal D f k := by
  intro k l hkl y
  by_cases hy : y ∈ D
  · dsimp only
    rw [truncatedENNReal_of_mem hy, truncatedENNReal_of_mem hy]
    exact min_le_min le_rfl (by exact_mod_cast hkl)
  · simp [truncatedENNReal, Set.indicator_of_notMem hy]

/-- The supremum over `k` of the truncated functions is `f` on `D` and `0` outside `D`. -/
lemma iSup_truncatedENNReal {E : Type*} {D : Set E} {f : E → ℝ≥0∞} (y : E) :
    (⨆ k : ℕ, truncatedENNReal D f k y) = D.indicator f y := by
  by_cases hy : y ∈ D
  · rw [Set.indicator_of_mem hy]
    apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    · intro k
      rw [truncatedENNReal_of_mem hy]
      exact min_le_left _ _
    · intro w hw
      have hwtop : w ≠ ⊤ := ne_of_lt (hw.trans_le le_top)
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hwtop
      refine ⟨k, ?_⟩
      rw [truncatedENNReal_of_mem hy]
      exact lt_min hw hk
  · simp [truncatedENNReal, Set.indicator_of_notMem hy]

/-- [kallenberg2021], before Theorem 34.24: for a lower semicontinuous nonnegative function, the
spherical mean inequality on all closed balls follows from the inequality on sufficiently small
balls. -/
theorem isSuperharmonicOn_of_lintegral_sphereUniform_le_of_lt {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : LowerSemicontinuousOn f D)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x r, 0 < r → r < ε → Metric.closedBall x r ⊆ D →
      ∫⁻ y, f y ∂sphereUniform x r ≤ f x) : IsSuperharmonicOn f D := by
  have hfmeas : Measurable (D.domRestrict f) := lowerSemicontinuous_restrict_iff.mpr hf |>.measurable
  by_cases hd : d = 0
  · subst d
    refine ⟨hfmeas, fun x r hr hK ↦ ?_⟩
    rw [sphereUniform_eq_zero_of_eq_zero rfl]
    simp
  · let _ : NeZero d := ⟨hd⟩
    let E := EuclideanSpace ℝ (Fin d)
    let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact NeZero.pos d)
    obtain ⟨Q, hQ⟩ := Kallenberg.Internal.LocalTime.exists_isBrownianFamily d
    refine ⟨hfmeas, fun x R hR hK ↦ ?_⟩
    let μ : Measure E := sphereUniform x R
    let _ : IsProbabilityMeasure μ := isProbabilityMeasure_sphereUniform x R
    have haeD : ∀ᵐ y ∂μ, y ∈ D := by
      rw [ae_iff]
      change μ Dᶜ = 0
      apply measure_mono_null _ (sphereUniform_apply_compl_sphere x hR)
      exact Set.compl_subset_compl.2 (Metric.sphere_subset_closedBall.trans hK)
    have hind : ∫⁻ y, f y ∂μ = ∫⁻ y, D.indicator f y ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [haeD] with y hy
      exact (Set.indicator_of_mem hy _).symm
    rw [hind]
    calc ∫⁻ y, D.indicator f y ∂μ = ∫⁻ y, ⨆ k : ℕ, truncatedENNReal D f k y ∂μ := by
          apply lintegral_congr
          intro y
          exact (iSup_truncatedENNReal y).symm
      _ = ⨆ k : ℕ, ∫⁻ y, truncatedENNReal D f k y ∂μ :=
        lintegral_iSup (fun k ↦ measurable_truncatedENNReal hD hf k) monotone_truncatedENNReal
      _ ≤ f x := iSup_le fun k ↦ lintegral_truncatedENNReal_le hQ hD hf hε h k x hR hK

end Kallenberg.Internal.PotentialTheory
