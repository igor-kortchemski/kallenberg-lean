/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.InvariantScattering
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.HasCondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.PointProcesses.PoissonIntegralChecks
import Kallenberg.PointProcesses.DoublePoissonIntegrals
import Kallenberg.Internal.PointProcesses.PoissonLaw
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.Internal.ErgodicTheory.SamplingUnitCube
import Kallenberg.ErgodicTheory.SampleAverages
import Kallenberg.ErgodicTheory.ShiftInvariance

/-! # Auxiliary results: Recover the mixing scalar on the original space

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ConstantVelocities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.RecoverIntensity

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)

/-- The normalized mass of the ball of radius `n` centred at the origin. -/
private noncomputable def ballRatio (m : Measure D) (n : ℕ) : ℝ≥0∞ :=
  m (Metric.ball (0 : D) n) / volume (Metric.ball (0 : D) n)

/-- The limsup of the normalized masses of the balls centred at the origin. -/
private noncomputable def limsupBallRatio (m : Measure D) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ ballRatio m n) atTop

private lemma measurable_ballRatio (n : ℕ) :
    Measurable (fun m : Measure D ↦ ballRatio m n) := by
  unfold ballRatio
  exact (Measure.measurable_coe measurableSet_ball).div_const _

private lemma measurable_limsupBallRatio :
    Measurable (fun m : Measure D ↦ limsupBallRatio m) := by
  unfold limsupBallRatio
  exact Measurable.limsup measurable_ballRatio

private lemma limsupBallRatio_comp_xi {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure D} (hξ : IsStationaryRandomMeasure ξ P) :
    limsupBallRatio ∘ ξ =ᵐ[P] sampleIntensity ξ P := by
  filter_upwards [Kallenberg.ae_tendsto_div_volume_sampleIntensity hξ Kallenberg.isConvexAveragingSequence_ball] with ω hω
  exact hω.limsup_eq

private lemma isBoundedlyFinite_smul_volume {c : ℝ≥0∞} (hc : c ≠ ∞) :
    (c • (volume : Measure D)).IsBoundedlyFinite :=
  ⟨fun _B hB ↦ by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hc) hB.measure_lt_top⟩

private lemma translate_smul_volume (c : ℝ≥0∞) (t : D) :
    (c • (volume : Measure D)).translate t = c • (volume : Measure D) := by
  unfold Measure.translate
  rw [Measure.map_smul _ (measurable_add_const t).aemeasurable]
  congr 1
  have hcomm : (fun x : D ↦ x + t) = fun x ↦ t + x := by
    funext x; exact add_comm x t
  rw [hcomm, map_add_left_eq_self]

private lemma isStationaryRandomMeasure_id_poissonKernel {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsStationaryRandomMeasure (fun m : Measure D ↦ m) (poissonKernel D (c • volume)) := by
  have hPK := (Kallenberg.isPoissonKernel_poissonKernel (S := D)).1
  have : IsMarkovKernel (poissonKernel D) := hPK.isMarkovKernel
  have : (c • (volume : Measure D)).IsBoundedlyFinite := isBoundedlyFinite_smul_volume hc
  have hproc : IsPoissonProcess (fun m : Measure D ↦ m) (c • volume) (poissonKernel D (c • volume)) :=
    hPK.isPoissonProcess _ inferInstance
  refine ⟨⟨measurable_id, ?_⟩, fun t ↦ ?_⟩
  · exact Kallenberg.ae_isBoundedlyFinite_of_isPoissonProcess hproc
  · have htrans := translate_smul_volume (d := d) c t
    have hmeas_t : Measurable (fun x : D ↦ x + t) := measurable_add_const t
    have : SigmaFinite ((c • volume).map (fun x : D ↦ x + t)) := by
      rw [← Measure.translate, htrans]
      exact hproc.sigmaFinite
    have hproc_t : IsPoissonProcess (fun m : Measure D ↦ m.translate t) (c • volume) (poissonKernel D (c • volume)) := by
      have h := Kallenberg.Internal.PointProcesses.isPoissonProcess_map_of_measurable hmeas_t hproc
      rw [← Measure.translate, htrans] at h
      exact h
    exact Kallenberg.identDistrib_of_isPoissonProcess hproc_t hproc

private lemma isPoissonProcess_id_poissonKernel {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsPoissonProcess (fun m : Measure D ↦ m) (c • volume) (poissonKernel D (c • volume)) := by
  have hPK := (Kallenberg.isPoissonKernel_poissonKernel (S := D)).1
  have : (c • (volume : Measure D)).IsBoundedlyFinite := isBoundedlyFinite_smul_volume hc
  exact hPK.isPoissonProcess _ inferInstance

private lemma volume_ball_ne_zero [NeZero d] {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure D) (Metric.ball (0 : D) n) ≠ 0 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact (Metric.measure_ball_pos (μ := (volume : Measure D)) 0 hnpos).ne'

private lemma tendsto_volume_ball_atTop [NeZero d] :
    Tendsto (fun n : ℕ ↦ (volume : Measure D) (Metric.ball (0 : D) n)) atTop (𝓝 ∞) := by
  have hmono : Monotone (fun n : ℕ ↦ Metric.ball (0 : D) (n : ℝ)) :=
    fun m n hmn ↦ Metric.ball_subset_ball (Nat.cast_le.2 hmn)
  have h := tendsto_measure_iUnion_atTop (μ := (volume : Measure D)) hmono
  have hunion : (⋃ n : ℕ, Metric.ball (0 : D) (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, mem_ball_zero_iff.mpr hn⟩
  have hvol : (volume : Measure D) Set.univ = ∞ := measure_univ_of_isAddLeftInvariant volume
  simpa [hunion, hvol, Function.comp_def] using h

private lemma tendsto_const_div_volume_ball_atTop [NeZero d] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun n : ℕ ↦ c / (volume : Measure D) (Metric.ball (0 : D) n)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_div (tendsto_volume_ball_atTop (d := d)) (Or.inr hc)
  have hcdiv : c / ∞ = 0 := by simp [ENNReal.div_eq_inv_mul]
  rwa [hcdiv] at h

private lemma tendsto_ballRatio_sq_integral [NeZero d] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun n : ℕ ↦ c ^ 2 + c / (volume : Measure D) (Metric.ball (0 : D) n)) atTop (𝓝 (c ^ 2)) := by
  simpa using tendsto_const_nhds.add (tendsto_const_div_volume_ball_atTop (d := d) hc)

private lemma lintegral_sq_ballRatio [NeZero d] {c : ℝ≥0∞} (hc : c ≠ ∞) {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ m, (ballRatio (d := d) m n) ^ 2 ∂(poissonKernel D (c • volume)) =
      c ^ 2 + c / (volume : Measure D) (Metric.ball (0 : D) n) := by
  let B : Set D := Metric.ball (0 : D) n
  let v : ℝ≥0∞ := volume B
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hv0 : v ≠ 0 := volume_ball_ne_zero (d := d) hn
  have hvtop : v ≠ ∞ := by
    have hlt : v < ∞ := (Metric.isBounded_ball (x := (0 : D)) (r := (n : ℝ))).measure_lt_top
    exact hlt.ne
  have hproc := isPoissonProcess_id_poissonKernel (d := d) hc
  have hmeas_f : Measurable (B.indicator (fun _ : D ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator hBmeas
  have hsq := Kallenberg.lintegral_sq_poisson hproc hmeas_f
  have hind (μ : Measure D) : ∫⁻ x, B.indicator (fun _ : D ↦ (1 : ℝ≥0∞)) x ∂μ = μ B :=
    lintegral_indicator_one hBmeas
  have hsq_meas (μ : Measure D) : ∫⁻ x, (B.indicator (fun _ : D ↦ (1 : ℝ≥0∞)) x) ^ 2 ∂μ = μ B := by
    rw [← hind μ]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B <;> simp [hx]
  have hsq' : ∫⁻ m, (m B) ^ 2 ∂(poissonKernel D (c • volume)) =
      (c • volume) B + ((c • volume) B) ^ 2 := by
    simpa only [hind, hsq_meas] using hsq
  have hdiv_pow (m : Measure D) : (ballRatio (d := d) m n) ^ 2 = (m B) ^ 2 / v ^ 2 := by
    unfold ballRatio
    change (m B / v) ^ 2 = (m B) ^ 2 / v ^ 2
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_pow, ENNReal.inv_pow]
  have hL : ∫⁻ m, (ballRatio (d := d) m n) ^ 2 ∂(poissonKernel D (c • volume)) =
      (∫⁻ m, (m B) ^ 2 ∂(poissonKernel D (c • volume))) / v ^ 2 := by
    simp_rw [hdiv_pow]
    rw [show ∫⁻ m, (m B) ^ 2 / v ^ 2 ∂(poissonKernel D (c • volume)) =
        ∫⁻ m, (m B) ^ 2 * (v ^ 2)⁻¹ ∂(poissonKernel D (c • volume)) by
      simp [ENNReal.div_eq_inv_mul, mul_comm]]
    rw [lintegral_mul_const (v ^ 2)⁻¹ ((Measure.measurable_coe hBmeas).pow_const 2)]
    rfl
  have hcB : (c • volume) B = c * v := by
    rw [Measure.smul_apply, smul_eq_mul]
  have hL' : ∫⁻ m, (ballRatio (d := d) m n) ^ 2 ∂(poissonKernel D (c • volume)) =
      (c * v + (c * v) ^ 2) / v ^ 2 := by
    rw [hL, hsq', hcB]
  rw [hL']
  have halg : (c * v + (c * v) ^ 2) / v ^ 2 = c ^ 2 + c / v := by
    have hv_coe : ((v.toNNReal : ℝ≥0) : ℝ≥0∞) = v := ENNReal.coe_toNNReal hvtop
    have hc_coe : ((c.toNNReal : ℝ≥0) : ℝ≥0∞) = c := ENNReal.coe_toNNReal hc
    have hv_ne : v.toNNReal ≠ 0 := by
      intro h
      apply hv0
      rw [← hv_coe, h]
      simp
    rw [← hv_coe, ← hc_coe]
    have hv2_ne : v.toNNReal ^ 2 ≠ 0 := pow_ne_zero 2 hv_ne
    simp only [← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_pow, ← ENNReal.coe_div hv2_ne, ← ENNReal.coe_div hv_ne]
    rw [ENNReal.coe_inj]
    field_simp
    ring
  exact halg

private lemma ae_limsupBallRatio_eq_sampleIntensity_poissonKernel {c : ℝ≥0∞} (hc : c ≠ ∞) :
    ∀ᵐ m ∂(poissonKernel D (c • volume)),
      limsupBallRatio m = sampleIntensity (fun m : Measure D ↦ m) (poissonKernel D (c • volume)) m := by
  have hPK := (Kallenberg.isPoissonKernel_poissonKernel (S := D)).1
  have : IsMarkovKernel (poissonKernel D) := hPK.isMarkovKernel
  filter_upwards [Kallenberg.ae_tendsto_div_volume_sampleIntensity
    (isStationaryRandomMeasure_id_poissonKernel (d := d) hc)
    (Kallenberg.isConvexAveragingSequence_ball (d := d))] with m hm
  exact hm.limsup_eq

private lemma lintegral_sampleIntensity_poissonKernel {c : ℝ≥0∞} (hc : c ≠ ∞) :
    ∫⁻ m, sampleIntensity (fun m : Measure D ↦ m) (poissonKernel D (c • volume)) m
      ∂(poissonKernel D (c • volume)) = c := by
  have hPK := (Kallenberg.isPoissonKernel_poissonKernel (S := D)).1
  have : IsMarkovKernel (poissonKernel D) := hPK.isMarkovKernel
  have hproc := isPoissonProcess_id_poissonKernel (d := d) hc
  have h1 := Kallenberg.Internal.ErgodicTheory.setLIntegral_sampleIntensity
    (ξ := fun m : Measure D ↦ m) (P := poissonKernel D (c • volume)) measurable_id (H := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h1
  rw [h1]
  have h2 := Kallenberg.Internal.PointProcesses.lintegral_apply_of_isPoissonProcess hproc
    (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1)
  have hC : Kallenberg.euclideanCube (d := d) 1 = {x : D | ∀ j : Fin d, x.ofLp j ∈ Set.Ico (0 : ℝ) 1} := rfl
  rw [hC]
  rw [h2, Measure.smul_apply, smul_eq_mul]
  rw [← hC, Kallenberg.Internal.ErgodicTheory.volume_euclideanCube_one d, mul_one]

private lemma two_mul_le_add_sq_ennreal {c x : ℝ≥0∞} (hc : c ≠ ∞) (hx : x ≠ ∞) :
    2 * c * x ≤ x ^ 2 + c ^ 2 := by
  have hc_coe : ((c.toNNReal : ℝ≥0) : ℝ≥0∞) = c := ENNReal.coe_toNNReal hc
  have hx_coe : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) = x := ENNReal.coe_toNNReal hx
  rw [← hc_coe, ← hx_coe]
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := ENNReal.coe_two
  rw [← h2]
  simp only [← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_pow]
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg (x.toReal - c.toReal)]

private lemma lintegral_sq_limsupBallRatio_le [NeZero d] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    ∫⁻ m, (limsupBallRatio m) ^ 2 ∂(poissonKernel D (c • volume)) ≤ c ^ 2 := by
  let P_c := poissonKernel D (c • volume)
  have hPK := (Kallenberg.isPoissonKernel_poissonKernel (S := D)).1
  have : IsMarkovKernel (poissonKernel D) := hPK.isMarkovKernel
  have hlim := Kallenberg.ae_tendsto_div_volume_sampleIntensity
    (isStationaryRandomMeasure_id_poissonKernel (d := d) hc)
    (Kallenberg.isConvexAveragingSequence_ball (d := d))
  have hF := ae_limsupBallRatio_eq_sampleIntensity_poissonKernel (d := d) hc
  have hliminf : (fun m : Measure D ↦ liminf (fun n : ℕ ↦ (ballRatio m n) ^ 2) atTop) =ᵐ[P_c]
      (fun m : Measure D ↦ (limsupBallRatio m) ^ 2) := by
    filter_upwards [hlim, hF] with m hm hFm
    have hsq_tendsto : Tendsto (fun n : ℕ ↦ (ballRatio m n) ^ 2) atTop
        (𝓝 ((sampleIntensity (fun m : Measure D ↦ m) P_c m) ^ 2)) :=
      ((ENNReal.continuous_pow 2).tendsto _).comp hm
    rw [hsq_tendsto.liminf_eq, ← hFm]
  have hmeas_sq : ∀ n : ℕ, Measurable (fun m : Measure D ↦ (ballRatio m n) ^ 2) :=
    fun n ↦ (measurable_ballRatio n).pow_const 2
  have hfatou := lintegral_liminf_le (μ := P_c) (u := atTop) hmeas_sq
  have hcongr : ∫⁻ m, (limsupBallRatio m) ^ 2 ∂P_c =
      ∫⁻ m, liminf (fun n : ℕ ↦ (ballRatio m n) ^ 2) atTop ∂P_c :=
    lintegral_congr_ae hliminf.symm
  rw [hcongr]
  refine hfatou.trans ?_
  have hevent : ∀ᶠ n : ℕ in atTop,
      ∫⁻ m, (ballRatio m n) ^ 2 ∂P_c =
        c ^ 2 + c / (volume : Measure D) (Metric.ball (0 : D) n) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    exact lintegral_sq_ballRatio (d := d) hc hn
  have htend : Tendsto (fun n : ℕ ↦ ∫⁻ m, (ballRatio m n) ^ 2 ∂P_c) atTop (𝓝 (c ^ 2)) :=
    Filter.Tendsto.congr' (hevent.mono fun n hn ↦ hn.symm) (tendsto_ballRatio_sq_integral (d := d) hc)
  rw [htend.liminf_eq]

private lemma ae_limsupBallRatio_eq_of_poissonKernel [NeZero d] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    ∀ᵐ m ∂(poissonKernel D (c • volume)), limsupBallRatio m = c := by
  let P_c := poissonKernel D (c • volume)
  have hPK := (Kallenberg.isPoissonKernel_poissonKernel (S := D)).1
  have : IsMarkovKernel (poissonKernel D) := hPK.isMarkovKernel
  have hF := ae_limsupBallRatio_eq_sampleIntensity_poissonKernel (d := d) hc
  have hE : ∫⁻ m, sampleIntensity (fun m : Measure D ↦ m) P_c m ∂P_c = c :=
    lintegral_sampleIntensity_poissonKernel (d := d) hc
  have hEF : ∫⁻ m, limsupBallRatio m ∂P_c = c := by
    rw [← hE]
    exact lintegral_congr_ae hF
  have hF_lt_top : ∀ᵐ m ∂P_c, limsupBallRatio m < ∞ :=
    ae_lt_top measurable_limsupBallRatio (by rw [hEF]; exact hc.lt_top.ne)
  have hEF2 := lintegral_sq_limsupBallRatio_le (d := d) hc
  have hle : (fun m ↦ 2 * c * limsupBallRatio m) ≤ᵐ[P_c]
      (fun m ↦ (limsupBallRatio m) ^ 2 + c ^ 2) := by
    filter_upwards [hF_lt_top] with m hm
    exact two_mul_le_add_sq_ennreal hc hm.ne
  have hlin_lhs : ∫⁻ m, 2 * c * limsupBallRatio m ∂P_c = (2 * c) * c := by
    have h := lintegral_mul_const (μ := P_c) (2 * c) (measurable_limsupBallRatio (d := d))
    have h' : ∫⁻ m, 2 * c * limsupBallRatio m ∂P_c =
        (∫⁻ m, limsupBallRatio m ∂P_c) * (2 * c) := by
      simpa [mul_comm] using h
    rw [h', hEF]
    ring
  have hfin : ∫⁻ m, 2 * c * limsupBallRatio m ∂P_c ≠ ∞ := by
    rw [hlin_lhs]
    have h2c_lt : 2 * c < ∞ := ENNReal.mul_lt_top (by simp) hc.lt_top
    exact (ENNReal.mul_lt_top h2c_lt hc.lt_top).ne
  have hmeas_rhs : AEMeasurable (fun m ↦ (limsupBallRatio m) ^ 2 + c ^ 2) P_c :=
    ((measurable_limsupBallRatio.pow_const 2).add measurable_const).aemeasurable
  have hlin_rhs : ∫⁻ m, ((limsupBallRatio m) ^ 2 + c ^ 2) ∂P_c =
      (∫⁻ m, (limsupBallRatio m) ^ 2 ∂P_c) + c ^ 2 := by
    rw [lintegral_add_left (measurable_limsupBallRatio.pow_const 2) (fun _ ↦ c ^ 2)]
    have hconst : ∫⁻ _ : Measure D, c ^ 2 ∂P_c = c ^ 2 := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [hconst]
  have hint_rhs_le : ∫⁻ m, ((limsupBallRatio m) ^ 2 + c ^ 2) ∂P_c ≤
      ∫⁻ m, 2 * c * limsupBallRatio m ∂P_c := by
    rw [hlin_rhs, hlin_lhs]
    calc (∫⁻ m, (limsupBallRatio m) ^ 2 ∂P_c) + c ^ 2
        ≤ c ^ 2 + c ^ 2 := by gcongr
      _ = (2 * c) * c := by ring
  have hEq := ae_eq_of_ae_le_of_lintegral_le hle hfin hmeas_rhs hint_rhs_le
  filter_upwards [hEq, hF_lt_top] with m hm hm_fin
  have hm_ne : limsupBallRatio m ≠ ∞ := hm_fin.ne
  have hR : 2 * c.toReal * (limsupBallRatio m).toReal =
      (limsupBallRatio m).toReal ^ 2 + c.toReal ^ 2 := by
    have h := congrArg ENNReal.toReal hm
    have hL : (2 * c * limsupBallRatio m).toReal =
        2 * c.toReal * (limsupBallRatio m).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    have hR' : (limsupBallRatio m ^ 2 + c ^ 2).toReal =
        (limsupBallRatio m).toReal ^ 2 + c.toReal ^ 2 := by
      rw [ENNReal.toReal_add (ENNReal.pow_ne_top hm_ne) (ENNReal.pow_ne_top hc),
        ENNReal.toReal_pow, ENNReal.toReal_pow]
    rw [← hL, ← hR', h]
  have hreq : (limsupBallRatio m).toReal = c.toReal := by
    nlinarith [sq_nonneg ((limsupBallRatio m).toReal - c.toReal)]
  exact (ENNReal.toReal_eq_toReal_iff' hm_ne hc).mp hreq

private lemma measurable_sampleIntensity_ambient {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : Ω → Measure D} (hξ : Measurable ξ) :
    Measurable (sampleIntensity ξ P) :=
  (Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity ξ P).mono
    (Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le hξ) le_rfl

private lemma hasCondDistrib_sampleIntensity [NeZero d] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure D} (hξ : IsStationaryRandomMeasure ξ P)
    (hf : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞)
    (hl : P.map ξ = (P.map fun ω ↦ sampleIntensity ξ P ω • (volume : Measure D)).bind (poissonKernel D)) :
    HasCondDistrib ξ (fun ω ↦ sampleIntensity ξ P ω • (volume : Measure D)) (poissonKernel D) P := by
  let L : Ω → Measure D := fun ω ↦ sampleIntensity ξ P ω • volume
  let K := poissonKernel D
  let g : Measure D → Measure D × Measure D := fun m ↦ (limsupBallRatio m • volume, m)
  have hmeas_L : Measurable L :=
    (measurable_sampleIntensity_ambient (d := d) hξ.measurable).smul_measure volume
  have hmeas_g : Measurable g :=
    ((measurable_limsupBallRatio (d := d)).smul_measure volume).prodMk measurable_id
  have hPK := (Kallenberg.isPoissonKernel_poissonKernel (S := D)).1
  have : IsMarkovKernel K := hPK.isMarkovKernel
  have : IsSFiniteKernel K := inferInstance
  have h_eq_ae : (fun ω ↦ (L ω, ξ ω)) =ᵐ[P] g ∘ ξ := by
    filter_upwards [limsupBallRatio_comp_xi (d := d) hξ] with ω hω
    simp only [Function.comp_apply] at hω
    simp only [Function.comp_apply, g, L, hω]
  have hmap1 : P.map (fun ω ↦ (L ω, ξ ω)) = ((P.map L).bind K).map g := by
    calc P.map (fun ω ↦ (L ω, ξ ω))
        = P.map (g ∘ ξ) := Measure.map_congr h_eq_ae
      _ = (P.map ξ).map g := (Measure.map_map hmeas_g hξ.measurable).symm
      _ = ((P.map L).bind K).map g := by rw [hl]
  have hmeas_pair : Measurable (fun ω ↦ (L ω, ξ ω)) := hmeas_L.prodMk hξ.measurable
  refine ⟨hmeas_pair.aemeasurable, ?_⟩
  ext A hA
  have hgA : MeasurableSet (g ⁻¹' A) := hmeas_g hA
  have hinner : ∀ᵐ ω ∂P, K (L ω) (g ⁻¹' A) = K (L ω) (Prod.mk (L ω) ⁻¹' A) := by
    filter_upwards [hf] with ω hω
    have hK_ae := ae_limsupBallRatio_eq_of_poissonKernel (d := d) (c := sampleIntensity ξ P ω) hω.ne
    have hset_ae : g ⁻¹' A =ᵐ[K (L ω)] (Prod.mk (L ω)) ⁻¹' A := by
      filter_upwards [hK_ae] with m hm
      simp only [Set.mem_preimage, g]
      rw [hm]
    exact measure_congr hset_ae
  have hP_L_prob : IsProbabilityMeasure (P.map L) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_L.aemeasurable).2 inferInstance
  calc P.map (fun ω ↦ (L ω, ξ ω)) A
      = (((P.map L).bind K).map g) A := by rw [hmap1]
    _ = ((P.map L).bind K) (g ⁻¹' A) := by
          rw [Measure.map_apply hmeas_g hA]
    _ = ∫⁻ μ, K μ (g ⁻¹' A) ∂(P.map L) := by
          rw [Measure.bind_apply hgA K.measurable.aemeasurable]
    _ = ∫⁻ ω, K (L ω) (g ⁻¹' A) ∂P := by
          rw [lintegral_map (K.measurable_coe hgA) hmeas_L]
    _ = ∫⁻ ω, K (L ω) (Prod.mk (L ω) ⁻¹' A) ∂P := by
          exact lintegral_congr_ae hinner
    _ = ∫⁻ μ, K μ (Prod.mk μ ⁻¹' A) ∂(P.map L) := by
          exact (lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hmeas_L).symm
    _ = ((P.map L) ⊗ₘ K) A := by
          rw [Measure.compProd_apply hA]

private lemma isRandomMeasure_smul_volume {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : Ω → Measure D} (hξ : Measurable ξ) (hf : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) :
    IsRandomMeasure (fun ω ↦ sampleIntensity ξ P ω • (volume : Measure D)) P := by
  refine ⟨(measurable_sampleIntensity_ambient hξ).smul_measure volume, ?_⟩
  filter_upwards [hf] with ω hω
  exact isBoundedlyFinite_smul_volume (d := d) hω.ne

/-- Used for [kallenberg2021], Corollary 30.16: a stationary random measure `ξ` on `ℝ^d` with finite
sample intensity `ξ̄` whose law is that of a Poisson process with random intensity `ξ̄ λ^d` is a Cox
process directed by `ξ̄ λ^d`. -/
theorem recover [NeZero d] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure D} (hξ : IsStationaryRandomMeasure ξ P)
    (hf : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞)
    (hl : P.map ξ = (P.map fun ω ↦ sampleIntensity ξ P ω • (volume : Measure D)).bind (poissonKernel D)) :
    IsCoxProcess ξ (fun ω ↦ sampleIntensity ξ P ω • (volume : Measure D)) P := by
  refine ⟨isRandomMeasure_smul_volume (d := d) hξ.measurable hf, hξ.measurable, ?_⟩
  exact hasCondDistrib_sampleIntensity (d := d) hξ hf hl

end Kallenberg.Internal.ParticleSystems.RecoverIntensity
