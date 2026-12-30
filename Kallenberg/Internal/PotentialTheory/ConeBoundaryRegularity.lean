/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.DynkinFormula
public import Kallenberg.Internal.LargeDeviations.BrownianPathOscillations

/-! # Auxiliary results: Zaremba's cone condition

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DirichletProblem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

section ImmediateHits

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
variable {F : Set (EuclideanSpace ℝ (Fin d))}

private lemma isStoppingTime_hittingPos_eval (hF : IsClosed F) :
    IsStoppingTime (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous)
      (hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) F) := by
  have hweak := Kallenberg.isWeaklyOptional_hittingPos_of_isClosed
    (𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous)
    (X := fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
    (Kallenberg.Internal.LocalTime.adapted_pathRightCont (E := EuclideanSpace ℝ (Fin d)))
    (fun ω ↦ ω.2) hF
  have hstop := (Kallenberg.isWeaklyOptional_iff
    (𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous)
    (τ := hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) F)).mp hweak
  have hrc : (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).IsRightContinuous := by
    unfold Filtration.pathRightCont
    infer_instance
  rw [Filtration.IsRightContinuous.eq
    (𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) (h := hrc)] at hstop
  exact hstop

private lemma measure_eval_mem_eq_measure_eval_one (hQ : IsBrownianFamily Q) (hF : IsClosed F)
    (x : EuclideanSpace ℝ (Fin d))
    (hdil : ∀ y ∈ F, ∀ r : ℝ, 0 < r → x + r • (y - x) ∈ F) {t : ℝ≥0} (ht : 0 < t) :
    Q x {ω | ω.1 t ∈ F} = Q x {ω | ω.1 1 ∈ F} := by
  let B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun s ω ↦ ω.1 s - x
  let W : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun s ω ↦ (√(t : ℝ))⁻¹ • B (s * t) ω
  have hW : IsBrownianVec W (Q x) := Kallenberg.Internal.LargeDeviations.isBrownianVec_smul (hQ x) ht.ne'
  have hG : MeasurableSet ((fun z ↦ x + z) ⁻¹' F) :=
    hF.measurableSet.preimage (measurable_const_add x)
  have hB1 : Measurable (B 1) := (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval 1).sub_const x
  have hW1 : Measurable (W 1) := by
    exact ((Kallenberg.Internal.LocalTime.measurable_continuousPath_eval (1 * t)).sub_const x).const_smul ((√(t : ℝ))⁻¹)
  have hmaps : (Q x).map (W 1) = (Q x).map (B 1) := by
    rw [Kallenberg.map_eq_withDensity_brownianDensity_of_isBrownianVec hW zero_lt_one,
      Kallenberg.map_eq_withDensity_brownianDensity_of_isBrownianVec (hQ x) zero_lt_one]
  have hsqrt : 0 < (√(t : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 (by exact_mod_cast ht))
  have hscale (y : EuclideanSpace ℝ (Fin d)) :
      y ∈ F ↔ x + (√(t : ℝ))⁻¹ • (y - x) ∈ F := by
    constructor
    · intro hy
      exact hdil y hy _ hsqrt
    · intro hy
      have hback := hdil _ hy (√(t : ℝ)) (Real.sqrt_pos.2 (by exact_mod_cast ht))
      simpa [smul_smul, Real.sqrt_ne_zero'.2 (by exact_mod_cast ht : (0 : ℝ) < t)] using hback
  calc
    Q x {ω | ω.1 t ∈ F} = Q x {ω | x + W 1 ω ∈ F} := by
      apply congrArg (Q x)
      ext ω
      change ω.1 t ∈ F ↔ x + W 1 ω ∈ F
      simpa only [W, B, one_mul] using hscale (ω.1 t)
    _ = (Q x).map (W 1) ((fun z ↦ x + z) ⁻¹' F) := (Measure.map_apply hW1 hG).symm
    _ = (Q x).map (B 1) ((fun z ↦ x + z) ⁻¹' F) := by rw [hmaps]
    _ = Q x {ω | ω.1 1 ∈ F} := by
      rw [Measure.map_apply hB1 hG]
      apply congrArg (Q x)
      ext ω
      simp [B]

private lemma measure_eval_mem_pos (hQ : IsBrownianFamily Q) (hF : IsClosed F)
    (hFint : (interior F).Nonempty) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ≥0} (ht : 0 < t) :
    0 < Q x {ω | ω.1 t ∈ F} := by
  have hA : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 t ∈ F} :=
    hF.measurableSet.preimage (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t)
  have hleft : ∫⁻ ω, F.indicator (fun _ ↦ 1) (ω.1 t) ∂Q x = Q x {ω | ω.1 t ∈ F} := by
    rw [← lintegral_indicator_one hA]
    apply lintegral_congr
    intro ω
    by_cases hω : ω.1 t ∈ F <;> simp [Set.indicator, hω]
  have hright : ∫⁻ y, brownianDensity d t (x - y) * F.indicator (fun _ ↦ 1) y ∂volume =
      ∫⁻ y in F, brownianDensity d t (x - y) ∂volume := by
    rw [← lintegral_indicator hF.measurableSet]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ F <;> simp [Set.indicator, hy]
  have hmeas : Measurable (fun y ↦ brownianDensity d t (x - y)) :=
    (Kallenberg.Internal.LocalTime.measurable_brownianDensity_right d t).comp (measurable_const.sub measurable_id)
  rw [← hleft]
  rw [lintegral_brownianFamily_eval hQ ht
    (g := F.indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_one.indicator hF.measurableSet), hright,
    setLIntegral_pos_iff hmeas]
  have hsupp : Function.support (fun y ↦ brownianDensity d t (x - y)) = Set.univ := by
    ext y
    simp [Function.mem_support, (brownianDensity_pos ht (x - y)).ne']
  rw [hsupp, Set.univ_inter]
  exact (isOpen_interior.measure_pos volume hFint).trans_le (measure_mono interior_subset)

/-- A closed set with nonempty interior which is stable under dilations from `x` is hit immediately,
almost surely for Brownian motion started at `x`. -/
theorem ae_hittingPos_eq_zero_of_isClosed_of_nonempty_interior (hQ : IsBrownianFamily Q)
    (hF : IsClosed F) (hFint : (interior F).Nonempty)
    (x : EuclideanSpace ℝ (Fin d))
    (hdil : ∀ y ∈ F, ∀ r : ℝ, 0 < r → x + r • (y - x) ∈ F) :
    ∀ᵐ ω ∂Q x, hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) F ω = 0 := by
  have : IsProbabilityMeasure (Q x) := (hQ x).iIndepFun.isProbabilityMeasure
  let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    hittingPos (fun t ω ↦ ω.1 t) F
  have hτ : IsStoppingTime (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) τ :=
    isStoppingTime_hittingPos_eval hF
  have hA0 : {ω | τ ω = 0} = {ω | τ ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)} :=
    Set.ext fun ω ↦ (nonpos_iff_eq_zero (a := τ ω)).symm
  have hA : MeasurableSet[Filtration.pathRightCont Continuous 0] {ω | τ ω = 0} := by
    rw [hA0]
    exact hτ 0
  have hA' : MeasurableSet {ω | τ ω = 0} := (Filtration.pathRightCont Continuous).le 0 _ hA
  let u : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  let A : ℕ → Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := fun n ↦ {ω | τ ω ≤ (u n : WithTop ℝ≥0)}
  have hu_pos (n : ℕ) : 0 < u n := by simp [u]
  have hu_anti : Antitone u := by
    intro m n hmn
    dsimp only [u]
    gcongr
  have hA_anti : Antitone A := by
    intro m n hmn ω hω
    exact hω.trans (WithTop.coe_le_coe.2 (hu_anti hmn))
  have hA_meas (n : ℕ) : NullMeasurableSet (A n) (Q x) :=
    ((Filtration.pathRightCont Continuous).le (u n) _ (hτ (u n))).nullMeasurableSet
  have hu_lim : Tendsto (fun n ↦ (u n : WithTop ℝ≥0)) atTop (𝓝 0) := by
    apply (WithTop.continuous_coe.tendsto 0).comp
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hInter : (⋂ n, A n) = {ω | τ ω = 0} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hω
      change ∀ n, τ ω ≤ (u n : WithTop ℝ≥0) at hω
      exact nonpos_iff_eq_zero.mp (ge_of_tendsto' hu_lim hω)
    · intro hω n
      change τ ω ≤ (u n : WithTop ℝ≥0)
      rw [hω]
      exact bot_le
  have hlim : Tendsto (fun n ↦ Q x (A n)) atTop (𝓝 (Q x (⋂ n, A n))) := by
    simpa only [Function.comp_def] using
      (tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top (Q x) (A 0)⟩)
  have hlower (n : ℕ) : Q x {ω | ω.1 1 ∈ F} ≤ Q x (A n) := by
    rw [← measure_eval_mem_eq_measure_eval_one hQ hF x hdil (hu_pos n)]
    apply measure_mono
    intro ω hω
    have hinf : τ ω ≤ (u n : WithTop ℝ≥0) := sInf_le ⟨u n, ⟨hu_pos n, hω⟩, rfl⟩
    exact hinf
  have hp : Q x {ω | ω.1 1 ∈ F} ≤ Q x {ω | τ ω = 0} := by
    rw [← hInter]
    exact ge_of_tendsto' hlim hlower
  have hp0 : 0 < Q x {ω | ω.1 1 ∈ F} := measure_eval_mem_pos hQ hF hFint x zero_lt_one
  have hne : Q x {ω | τ ω = 0} ≠ 0 := (hp0.trans_le hp).ne'
  have hone : Q x {ω | τ ω = 0} = 1 :=
    (measure_eq_zero_or_one_of_measurableSet_pathRightCont_zero hQ x hA).resolve_left hne
  exact (mem_ae_iff_prob_eq_one hA').2 hone

/-- A closed set with nonempty interior which is stable under dilations from `x` contains points of
the Brownian path at arbitrarily small positive times, almost surely under the law started at `x`.
-/
theorem ae_forall_exists_eval_mem_of_isClosed_of_nonempty_interior (hQ : IsBrownianFamily Q)
    (hF : IsClosed F) (hFint : (interior F).Nonempty)
    (x : EuclideanSpace ℝ (Fin d))
    (hdil : ∀ y ∈ F, ∀ r : ℝ, 0 < r → x + r • (y - x) ∈ F) :
    ∀ᵐ ω ∂Q x, ∀ ε : ℝ≥0, 0 < ε → ∃ s : ℝ≥0, 0 < s ∧ s < ε ∧ ω.1 s ∈ F := by
  filter_upwards [ae_hittingPos_eq_zero_of_isClosed_of_nonempty_interior hQ hF hFint x hdil] with ω hω
  intro ε hε
  have hlt : hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) F ω <
      (ε : WithTop ℝ≥0) := by
    rw [hω]
    exact WithTop.coe_pos.2 hε
  obtain ⟨s, hs0, hsF, hsε⟩ := Kallenberg.Internal.Martingale.hittingPos_lt_iff.1 hlt
  exact ⟨s, hs0, WithTop.coe_lt_coe.1 hsε, hsF⟩

private lemma hittingPos_eval_eq_zero_of_forall_exists {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))}
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ s : ℝ≥0, 0 < s ∧ s < ε ∧ ω.1 s ∈ F) :
    hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) F ω = 0 := by
  let u : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  have hu_pos (n : ℕ) : 0 < u n := by simp [u]
  have hu_lim : Tendsto (fun n ↦ (u n : WithTop ℝ≥0)) atTop (𝓝 0) := by
    apply (WithTop.continuous_coe.tendsto 0).comp
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hle (n : ℕ) : hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) F ω ≤
      (u n : WithTop ℝ≥0) := by
    obtain ⟨s, hs0, hsε, hsF⟩ := h (u n) (hu_pos n)
    have hinf : hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) F ω ≤
        (s : WithTop ℝ≥0) := sInf_le ⟨s, ⟨hs0, hsF⟩, rfl⟩
    exact hinf.trans (WithTop.coe_le_coe.2 hsε.le)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' hu_lim hle)

end ImmediateHits

section HyperplaneHits

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}

/-- For a unit vector `e`, Brownian motion started at `x` is almost surely in the closed half-space
`{y | 0 ≤ ⟪y - x, e⟫}` at arbitrarily small positive times. -/
private lemma ae_forall_exists_inner_eval_sub_nonneg (hQ : IsBrownianFamily Q)
    (x : EuclideanSpace ℝ (Fin d)) {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    ∀ᵐ ω ∂Q x, ∀ ε : ℝ≥0, 0 < ε → ∃ s : ℝ≥0, 0 < s ∧ s < ε ∧ 0 ≤ inner ℝ (ω.1 s - x) e := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | 0 < inner ℝ (y - x) e} := isOpen_lt (by fun_prop) (by fun_prop)
  have hmem : x + e ∈ interior {y | 0 ≤ inner ℝ (y - x) e} :=
    interior_maximal (fun y (hy : 0 < inner ℝ (y - x) e) ↦ hy.le) hopen (show 0 < inner ℝ (x + e - x) e by simp [he])
  refine ae_forall_exists_eval_mem_of_isClosed_of_nonempty_interior hQ
    (isClosed_le (by fun_prop) (by fun_prop)) ⟨x + e, hmem⟩ x fun y hy r hr ↦ ?_
  have h := mul_nonneg hr.le (show 0 ≤ inner ℝ (y - x) e from hy)
  simpa [inner_smul_left] using h

/-- For a unit vector `e`, the orthogonal projection of Brownian motion started at `x` onto `e`
almost surely vanishes at arbitrarily small positive times. -/
theorem ae_forall_exists_inner_eval_sub_eq_zero (hQ : IsBrownianFamily Q)
    (x e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    ∀ᵐ ω ∂Q x, ∀ ε : ℝ≥0, 0 < ε →
      ∃ s : ℝ≥0, 0 < s ∧ s < ε ∧ inner ℝ (ω.1 s - x) e = 0 := by
  filter_upwards [ae_forall_exists_inner_eval_sub_nonneg hQ x he,
    ae_forall_exists_inner_eval_sub_nonneg hQ x ((norm_neg e).trans he)] with ω hωnonneg hωnonpos
  intro ε hε
  obtain ⟨r, hr0, hrε, hr⟩ := hωnonneg ε hε
  obtain ⟨s, hs0, hsε, hs⟩ := hωnonpos ε hε
  rw [inner_neg_right, neg_nonneg] at hs
  let f : ℝ≥0 → ℝ := fun u ↦ inner ℝ (ω.1 u - x) e
  have hf : Continuous f := (ω.2.sub continuous_const).inner continuous_const
  have hzero : 0 ∈ Set.uIcc (f r) (f s) := Set.mem_uIcc.2 (Or.inr ⟨hs, hr⟩)
  obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hf.continuousOn hzero
  rcases Set.mem_uIcc.1 hu with hru | hsu
  · exact ⟨u, hr0.trans_le hru.1, hru.2.trans_lt hsε, hu0⟩
  · exact ⟨u, hs0.trans_le hsu.1, hsu.2.trans_lt hrε, hu0⟩

end HyperplaneHits

section SphericalCone

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
variable {D : Set (EuclideanSpace ℝ (Fin d))}

private lemma isClosed_sphericalCone (x a : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsClosed (sphericalCone x a c) := by
  unfold sphericalCone
  exact isClosed_le (by fun_prop) (by fun_prop)

private lemma mem_sphericalCone_dilation {x y a : EuclideanSpace ℝ (Fin d)} {c r : ℝ}
    (hy : y ∈ sphericalCone x a c) (hr : 0 < r) :
    x + r • (y - x) ∈ sphericalCone x a c := by
  have h := mul_le_mul_of_nonneg_left hy hr.le
  simpa [sphericalCone, norm_smul, inner_smul_left, abs_of_pos hr, mul_assoc, mul_left_comm,
    mul_comm] using h

private lemma add_mem_interior_sphericalCone {x a : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hc : 0 < c) (hca : c < ‖a‖) :
    x + a ∈ interior (sphericalCone x a c) := by
  have hna : 0 < ‖a‖ := hc.trans hca
  have hstrict : c * ‖(x + a) - x‖ < inner ℝ ((x + a) - x) a := by
    simp only [add_sub_cancel_left, real_inner_self_eq_norm_sq]
    nlinarith
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | c * ‖y - x‖ < inner ℝ (y - x) a} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  apply mem_interior_iff_mem_nhds.2
  refine mem_of_superset (hopen.mem_nhds hstrict) (fun _ hy ↦ ?_)
  change c * ‖_ - x‖ ≤ inner ℝ (_ - x) a
  exact hy.le

/-- [kallenberg2021], Lemma 34.4: a boundary point with a nondegenerate spherical cone in the
complement near it is regular for Brownian motion. -/
theorem isRegularBoundaryPoint_of_sphericalCone (hQ : IsBrownianFamily Q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier D)
    {a : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 < c) (hca : c < ‖a‖)
    (hcone : ∀ᶠ y in 𝓝 x, y ∈ sphericalCone x a c → y ∉ D) :
    IsRegularBoundaryPoint Q D x := by
  refine ⟨hx, ?_⟩
  have hclosed : IsClosed (sphericalCone x a c) := isClosed_sphericalCone x a c
  have hint : (interior (sphericalCone x a c)).Nonempty :=
    ⟨x + a, add_mem_interior_sphericalCone hc hca⟩
  have hdil : ∀ y ∈ sphericalCone x a c, ∀ r : ℝ,
      0 < r → x + r • (y - x) ∈ sphericalCone x a c :=
    fun _ hy _ hr ↦ mem_sphericalCone_dilation hy hr
  have hhit := ae_forall_exists_eval_mem_of_isClosed_of_nonempty_interior
    (F := sphericalCone x a c) hQ hclosed hint x hdil
  filter_upwards [hhit,
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω hω hω0
  change hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) Dᶜ ω = 0
  apply hittingPos_eval_eq_zero_of_forall_exists
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hcone
  obtain ⟨δ, hδ, hδsub⟩ := Metric.continuousAt_iff.1 ω.2.continuousAt r hr
  let δ' : ℝ≥0 := ⟨δ, hδ.le⟩
  have hδ' : 0 < δ' := by exact_mod_cast hδ
  obtain ⟨s, hs0, hsmin, hsF⟩ := hω (min ε δ') (lt_min hε hδ')
  refine ⟨s, hs0, hsmin.trans_le (min_le_left _ _), ?_⟩
  have hsδ : s < δ' := hsmin.trans_le (min_le_right _ _)
  have hdist : dist s 0 < δ := by
    rw [NNReal.dist_eq]
    simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg s)]
    exact_mod_cast hsδ
  have hnear : dist (ω.1 s) x < r := by
    rw [← hω0]
    exact hδsub hdist
  exact hball hnear hsF

end SphericalCone

end Kallenberg.Internal.PotentialTheory
