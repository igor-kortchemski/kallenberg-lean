/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Auxiliary results ([kallenberg2021], 6.1, 6.2, 6.5, 6.15, 6.22)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.CharacteristicFunctions`. -/

@[expose] public section

open MeasureTheory Real Filter TopologicalSpace BoundedContinuousFunction
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- A Laplace tail bound for a probability measure supported on the nonnegative half-line. -/
lemma measureReal_Ici_le_laplace (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {r : ℝ} (hr : 0 < r) :
    μ.real (Set.Ici r) ≤ 2 * (1 - ∫ x, Real.exp (-(r⁻¹ * x)) ∂μ) := by
  have hb : ∀ᵐ x ∂μ, Real.exp (-(r⁻¹ * x)) ≤ 1 := by
    filter_upwards [hμ] with x hx
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hr.le) hx))
  have hi : Integrable (fun x ↦ Real.exp (-(r⁻¹ * x))) μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
      (hb.mono fun x hx ↦ by simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hx)
  have hn : ∀ᵐ x ∂μ, 0 ≤ 2 * (1 - Real.exp (-(r⁻¹ * x))) :=
    hb.mono fun x hx ↦ mul_nonneg (by norm_num) (sub_nonneg.mpr hx)
  have hm := ((integrable_const (1 : ℝ)).sub hi).const_mul 2
  have ht : ∀ x ∈ Set.Ici r, 1 ≤ 2 * (1 - Real.exp (-(r⁻¹ * x))) := by
    intro x hx
    have hx' : 1 ≤ r⁻¹ * x := (one_le_inv_mul₀ hr).mpr hx
    have he : Real.exp (-(r⁻¹ * x)) ≤ (2 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)).mpr
        (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hx'))
    norm_num at he
    linarith
  have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (hm.measure_le_integral hn ht)
  simp only [Pi.sub_apply] at h
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)] at h
  simpa [measureReal_def, integral_const_mul, integral_sub (integrable_const _) hi] using h

/-- A non-strict characteristic-function tail estimate, retaining the real integral. -/
lemma measureReal_abs_ge_le_integral_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    μ.real {x | r ≤ |x|} ≤
      r / 2 * ∫ t in -(2 / r)..(2 / r), (1 - charFun μ t).re := by
  have hi : Integrable (fun x ↦ sinc ((2 / r) * x)) μ :=
    (integrable_map_measure stronglyMeasurable_sinc.aestronglyMeasurable (by fun_prop)).mp
      integrable_sinc
  have hnon : ∀ᵐ x ∂μ, 0 ≤ 2 * (1 - sinc ((2 / r) * x)) :=
    ae_of_all _ fun x ↦ mul_nonneg (by norm_num) (sub_nonneg.mpr (sinc_le_one _))
  have hbound : ∀ x ∈ {x : ℝ | r ≤ |x|}, 1 ≤ 2 * (1 - sinc ((2 / r) * x)) := by
    intro x hx
    have hx' : 2 ≤ |(2 / r) * x| := by
      rw [abs_mul, abs_of_pos (div_pos (by norm_num) hr)]
      calc
        2 = (2 / r) * r := (div_mul_cancel₀ _ hr.ne').symm
        _ ≤ (2 / r) * |x| := mul_le_mul_of_nonneg_left hx (by positivity)
    have hz : (2 / r) * x ≠ 0 := by intro hz; norm_num [hz] at hx'
    have hs := (sinc_le_inv_abs hz).trans
      ((inv_le_inv₀ (abs_pos.mpr hz) (by norm_num : (0 : ℝ) < 2)).mpr hx')
    norm_num at hs
    linarith
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((((integrable_const (1 : ℝ)).sub hi).const_mul 2).measure_le_integral hnon hbound)
  simp only [Pi.sub_apply] at h
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnon)] at h
  have heq : (∫ t in -(2 / r)..(2 / r), (1 - charFun μ t).re) =
      2 * (2 / r) * (1 - ∫ x, sinc ((2 / r) * x) ∂μ) := by
    have hre := Complex.reCLM.intervalIntegral_comp_comm
      (a := -(2 / r)) (b := 2 / r) (f := fun t ↦ 1 - charFun μ t)
      (intervalIntegrable_const.sub (intervalIntegrable_charFun (μ := μ)))
    change (∫ t in -(2 / r)..(2 / r), Complex.reCLM (1 - charFun μ t)) = _
    rw [hre,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_charFun,
      integral_charFun_Icc (div_pos (by norm_num) hr)]
    simp [Complex.sub_re, Complex.mul_re, sub_neg_eq_add]
    ring
  rw [heq]
  have heq' : r / 2 * (2 * (2 / r) * (1 - ∫ x, sinc ((2 / r) * x) ∂μ)) =
      ∫ x, 2 * (1 - sinc ((2 / r) * x)) ∂μ := by
    rw [integral_const_mul, integral_sub (integrable_const _) hi]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp
  rw [heq']
  exact h

end MeasureTheory

/-- A sequence whose every subsequence has a convergent further subsequence has
compact closure of its range in a metrizable space. -/
lemma Kallenberg.Internal.LimitTheorems.isCompact_closure_range_of_subsequences
    {E : Type*} [TopologicalSpace E] [MetrizableSpace E] (u : ℕ → E)
    (hu : ∀ s : ℕ → ℕ, StrictMono s → ∃ (r : ℕ → ℕ) (a : E),
      StrictMono r ∧ Tendsto (u ∘ s ∘ r) atTop (𝓝 a)) :
    IsCompact (closure (Set.range u)) := by
  classical
  let := TopologicalSpace.metrizableSpaceMetric E
  have hseq : ∀ v : ℕ → ℕ, ∃ (r : ℕ → ℕ) (a : E),
      StrictMono r ∧ Tendsto (u ∘ v ∘ r) atTop (𝓝 a) := by
    intro v
    by_cases hv : Tendsto v atTop atTop
    · obtain ⟨s, hs, hvs⟩ := strictMono_subseq_of_tendsto_atTop hv
      obtain ⟨r, a, hr, ha⟩ := hu (v ∘ s) hvs
      exact ⟨s ∘ r, a, hs.comp hr, ha⟩
    · rw [tendsto_atTop] at hv
      push Not at hv
      obtain ⟨N, hN⟩ := hv
      have hfin : ∃ᶠ n in atTop, ∃ i ∈ Set.Iio N, v n = i := by
        simpa using hN
      obtain ⟨i, _, hi⟩ := (Set.finite_Iio N).frequently_exists.mp hfin
      obtain ⟨r, hr, hri⟩ := extraction_of_frequently_atTop hi
      refine ⟨r, u i, hr, ?_⟩
      simpa only [Function.comp_def, hri] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ u i) atTop (𝓝 (u i)))
  apply IsSeqCompact.isCompact
  intro v hv
  have hap : ∀ n, ∃ k, dist (v n) (u k) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨y, ⟨k, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hv n)
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨k, hy⟩
  choose k hk using hap
  obtain ⟨r, a, hr, ha⟩ := hseq k
  have hd : Tendsto (fun n ↦ dist (u (k n)) (v n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n ↦ dist_nonneg)
      (fun n ↦ (by simpa only [dist_comm] using (hk n).le))
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hva : Tendsto (v ∘ r) atTop (𝓝 a) := ha.congr_dist (hd.comp hr.tendsto_atTop)
  exact ⟨a, isClosed_closure.mem_of_tendsto hva
    (Eventually.of_forall fun n ↦ hv (r n)), r, hr, hva⟩

namespace Complex

/-- The derivatives of a complex exponential along a real line. -/
lemma iteratedDeriv_exp_mul_real (z : ℂ) (n : ℕ) :
    iteratedDeriv n (fun s : ℝ ↦ exp ((s : ℂ) * z)) =
      fun s : ℝ ↦ z ^ n * exp ((s : ℂ) * z) := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [iteratedDeriv_succ, hn]
    funext s
    have hd := (((hasDerivAt_id s).ofReal_comp.mul_const z).cexp).const_mul (z ^ n)
    convert hd.deriv using 1 <;> simp [pow_succ, mul_assoc, mul_comm, mul_left_comm]

/-- The sharp factorial remainder bound for the exponential on the imaginary axis. -/
lemma norm_exp_sub_sum_of_re_eq_zero (z : ℂ) (hz : z.re = 0) (n : ℕ) :
    ‖exp z - ∑ k ∈ Finset.range (n + 1), z ^ k / (k.factorial : ℂ)‖ ≤
      ‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let f : ℝ → ℂ := fun s ↦ exp ((s : ℂ) * z)
  have hf (k : ℕ) : ContDiff ℝ k f := by
    have hc : ContDiff ℝ k (fun s : ℝ ↦ (s : ℂ)) := Complex.ofRealCLM.contDiff
    exact (hc.mul contDiff_const).cexp
  have hd (k : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      iteratedDerivWithin k f (Set.Icc 0 1) s = z ^ k * exp ((s : ℂ) * z) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      (hf k).contDiffAt hs]
    exact congrFun (iteratedDeriv_exp_mul_real z k) s
  have ht : taylorWithinEval f n (Set.Icc 0 1) 0 1 =
      ∑ k ∈ Finset.range (n + 1), z ^ k / (k.factorial : ℂ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hd k 0 (by simp)]
    simp [Complex.real_smul, div_eq_mul_inv, mul_comm]
  have he := taylor_integral_remainder (x₀ := 0) (x := 1) (n := n) (hf (n + 1)).contDiffOn
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), ht] at he
  change exp (1 * z) - _ = _ at he
  rw [one_mul] at he
  rw [he]
  calc
    ‖∫ s in (0 : ℝ)..1, ((1 - s) ^ n / (n.factorial : ℝ)) •
        iteratedDerivWithin (n + 1) f (Set.Icc 0 1) s‖ ≤
        ∫ s in (0 : ℝ)..1, ‖((1 - s) ^ n / (n.factorial : ℝ)) •
          iteratedDerivWithin (n + 1) f (Set.Icc 0 1) s‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ = ∫ s in (0 : ℝ)..1, (1 - s) ^ n / (n.factorial : ℝ) * ‖z‖ ^ (n + 1) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      dsimp only
      rw [norm_smul, hd _ s hs, norm_mul, norm_pow, norm_exp]
      simp only [mul_re, ofReal_re, ofReal_im, hz, mul_zero, zero_mul, sub_self,
        Real.exp_zero, mul_one]
      rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) _) (by positivity))]
    _ = ‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ n) 1]
      simp only [sub_self, sub_zero, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end Complex

namespace Complex

/-- Both useful Taylor bounds for a purely imaginary exponential. -/
lemma norm_exp_sub_sum_le_min_of_re_eq_zero (z : ℂ) (hz : z.re = 0) (n : ℕ) :
    ‖exp z - ∑ k ∈ Finset.range (n + 1), z ^ k / (k.factorial : ℂ)‖ ≤
      min (2 * ‖z‖ ^ n / (n.factorial : ℝ))
        (‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  refine le_min ?_ (norm_exp_sub_sum_of_re_eq_zero z hz n)
  cases n with
  | zero =>
    simpa [norm_exp, hz, one_add_one_eq_two] using norm_sub_le (exp z) 1
  | succ n =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub]
    calc
      _ ≤ ‖exp z - ∑ k ∈ Finset.range (n + 1), z ^ k / (k.factorial : ℂ)‖ +
          ‖z ^ (n + 1) / ((n + 1).factorial : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ) +
          ‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        gcongr
        · exact norm_exp_sub_sum_of_re_eq_zero z hz n
        · simp
      _ = _ := by ring

end Complex

namespace MeasureTheory

/-- A bound on an integral obtained from a small bound on a set and a uniform bound outside it. -/
lemma norm_integral_le_of_bound_on_set {E : Type*} [MeasurableSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    [IsProbabilityMeasure μ] {f : E → F} (hf : Integrable f μ)
    {K : Set E} (hK : MeasurableSet K) {a b : ℝ} (ha : 0 ≤ a)
    (hin : ∀ᵐ x ∂μ, x ∈ K → ‖f x‖ ≤ a) (hout : ∀ᵐ x ∂μ, ‖f x‖ ≤ b) :
    ‖∫ x, f x ∂μ‖ ≤ a + b * μ.real Kᶜ := by
  calc
    ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
    _ = (∫ x in K, ‖f x‖ ∂μ) + ∫ x in Kᶜ, ‖f x‖ ∂μ :=
      (integral_add_compl hK hf.norm).symm
    _ ≤ (∫ _ in K, a ∂μ) + ∫ _ in Kᶜ, b ∂μ := by
      apply add_le_add
      · exact integral_mono_ae hf.norm.integrableOn (integrable_const _)
          ((ae_restrict_iff' hK).mpr hin)
      · exact integral_mono_ae hf.norm.integrableOn (integrable_const _)
          (ae_restrict_of_ae hout)
    _ ≤ a + b * μ.real Kᶜ := by
      simp only [setIntegral_const, smul_eq_mul]
      rw [mul_comm _ b]
      gcongr
      exact mul_le_of_le_one_left ha measureReal_le_one

/-- Tight laws integrate a bounded family with a common, norm-controlled Lipschitz bound
into a uniformly equicontinuous family. -/
lemma uniformEquicontinuous_integral_of_tight
    {E T F A : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace T] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : A → ProbabilityMeasure E) (f : T → E → F)
    (ht : IsTightMeasureSet (Set.range fun a ↦ (μ a : Measure E)))
    (hm : ∀ a t, AEStronglyMeasurable (f t) (μ a))
    (hb : ∀ a t, ∀ᵐ x ∂(μ a : Measure E), ‖f t x‖ ≤ 1)
    (hl : ∀ a s t, ∀ᵐ x ∂(μ a : Measure E), ‖f s x - f t x‖ ≤ dist s t * ‖x‖) :
    UniformEquicontinuous (fun a t ↦ ∫ x, f t x ∂(μ a : Measure E)) := by
  have hi a t : Integrable (f t) (μ a) :=
    Integrable.mono' (integrable_const (1 : ℝ)) (hm a t) (hb a t)
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨K, hK, hμK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal (ε / 8)) (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨ε / (4 * R), by positivity, ?_⟩
  intro s t hst a
  have htail : (μ a : Measure E).real Kᶜ ≤ ε / 8 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hμK _ (Set.mem_range_self a))
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 8)] using h
  rw [dist_eq_norm, ← integral_sub (hi a s) (hi a t)]
  have hmain := norm_integral_le_of_bound_on_set ((hi a s).sub (hi a t)) hK.measurableSet
    (mul_nonneg dist_nonneg hR.le)
    ((hl a s t).mono fun x hx hKx ↦ hx.trans
      (mul_le_mul_of_nonneg_left (hKR x hKx) dist_nonneg))
    (show ∀ᵐ x ∂(μ a : Measure E), ‖f s x - f t x‖ ≤ 2 from by
      filter_upwards [hb a s, hb a t] with x hs ht
      exact (norm_sub_le _ _).trans (by linarith))
  have hsmall : dist s t * R < ε / 4 := by
    apply (lt_div_iff₀ hR).mp
    convert hst using 1
    ring
  exact hmain.trans_lt (by nlinarith)

end MeasureTheory

namespace Complex

/-- The unit-circle exponential is one-Lipschitz as a function of its real argument. -/
lemma norm_exp_mul_I_sub_exp_mul_I_le (s t : ℝ) :
    ‖exp ((s : ℂ) * I) - exp ((t : ℂ) * I)‖ ≤ |s - t| := by
  have he : exp ((s : ℂ) * I) - exp ((t : ℂ) * I) =
      exp ((t : ℂ) * I) * (exp (((s - t : ℝ) : ℂ) * I) - 1) := by
    rw [mul_sub, ← exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  simpa only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, div_one, pow_one, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    using norm_exp_sub_sum_of_re_eq_zero (((s - t : ℝ) : ℂ) * I) (by simp) 0

end Complex

namespace MeasureTheory

/-- Tight families of probability measures have uniformly equicontinuous characteristic functions.
-/
lemma uniformEquicontinuous_charFun_of_isTightMeasureSet
    {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : A → ProbabilityMeasure E)
    (ht : IsTightMeasureSet (Set.range fun a ↦ (μ a : Measure E))) :
    UniformEquicontinuous (fun a ↦ charFun (μ a : Measure E)) := by
  apply uniformEquicontinuous_integral_of_tight μ
    (fun t x ↦ Complex.exp ((inner ℝ x t : ℂ) * Complex.I)) ht
  · intro a t
    fun_prop
  · intro a t
    exact ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le
  · intro a s t
    exact ae_of_all _ fun x ↦ calc
      _ ≤ |inner ℝ x s - inner ℝ x t| := Complex.norm_exp_mul_I_sub_exp_mul_I_le _ _
      _ ≤ dist s t * ‖x‖ := by
        rw [← inner_sub_right, ← Real.norm_eq_abs, dist_eq_norm, mul_comm]
        exact norm_inner_le_norm _ _

end MeasureTheory

namespace Real

/-- The real exponential is one-Lipschitz on the nonpositive half-line. -/
lemma norm_exp_sub_exp_le_of_nonpos {s t : ℝ} (hs : s ≤ 0) (ht : t ≤ 0) :
    ‖exp s - exp t‖ ≤ ‖s - t‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := exp) (f' := exp) (C := 1)
    (fun x (_ : x ∈ Set.Iic (0 : ℝ)) ↦ (hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx ↦ by simpa only [norm_of_nonneg (exp_pos x).le] using exp_le_one_iff.mpr hx)
    (convex_Iic (0 : ℝ)) ht hs
  simpa only [one_mul] using h

end Real

namespace MeasureTheory

/-- Equicontinuity at zero of characteristic functions implies tightness in finite dimension. -/
lemma isTightMeasureSet_of_equicontinuousAt_charFun
    {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : A → ProbabilityMeasure E)
    (he : EquicontinuousAt (fun a ↦ charFun (μ a : Measure E)) 0) :
    IsTightMeasureSet (Set.range fun a ↦ (μ a : Measure E)) := by
  apply isTightMeasureSet_of_inner_tendsto ℝ
  intro y
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  by_cases htop : η = ∞
  · exact ⟨0, fun _ _ ↦ htop ▸ le_top⟩
  have hε : 0 < η.toReal := ENNReal.toReal_pos hη.ne' htop
  obtain ⟨δ, hδ, heδ⟩ := Metric.equicontinuousAt_iff.mp he (η.toReal / 4) (by positivity)
  refine ⟨4 * (‖y‖ + 1) / δ, fun r hrδ ↦ ?_⟩
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hrδ
  have hr' : -(2 * r⁻¹) ≤ 2 * r⁻¹ := neg_le_self (by positivity)
  have hsmall : 2 * r⁻¹ * ‖y‖ < δ := by
    have hmul := (div_le_iff₀ hδ).mp hrδ
    rw [mul_assoc, inv_mul_eq_div, ← mul_div_assoc, div_lt_iff₀ hr]
    nlinarith [norm_nonneg y]
  simp only [iSup_range, iSup_le_iff]
  intro a
  have hbound : ∀ t ∈ Set.uIoc (-(2 * r⁻¹)) (2 * r⁻¹),
      ‖1 - charFun (μ a : Measure E) (t • y)‖ ≤ η.toReal / 4 := by
    intro t ht
    rw [Set.uIoc_of_le hr'] at ht
    have ht' : |t| ≤ 2 * r⁻¹ := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hn : dist (t • y) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right ht' (norm_nonneg y)).trans_lt hsmall
    simpa only [charFun_zero, probReal_univ, Complex.ofReal_one, dist_eq_norm]
      using (heδ (t • y) hn a).le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have htail := measureReal_abs_inner_gt_le_integral_charFun (μ := (μ a : Measure E))
    (a := y) hr
  have htail' : (μ a : Measure E).real {x | r < ‖inner ℝ y x‖} ≤ η.toReal := by
    simp only [Real.norm_eq_abs]
    apply htail.trans
    calc
      2⁻¹ * r * ‖∫ t in -2 * r⁻¹..2 * r⁻¹, 1 - charFun (μ a : Measure E) (t • y)‖ ≤
          2⁻¹ * r * (η.toReal / 4 * |2 * r⁻¹ - -(2 * r⁻¹)|) := by
        rw [neg_mul]
        exact mul_le_mul_of_nonneg_left hint (by positivity)
      _ = η.toReal / 2 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hr')]
        field_simp
        ring
      _ ≤ η.toReal := by linarith
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp htail'

end MeasureTheory

namespace MeasureTheory

/-- Tight supported laws have uniformly equicontinuous Laplace integrals on the orthant. -/
lemma uniformEquicontinuousOn_laplaceIntegral_of_tight {d : ℕ} {A : Type*}
    (μ : A → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hsupp : ∀ a, ∀ᵐ x ∂(μ a : Measure (EuclideanSpace ℝ (Fin d))), ∀ i, 0 ≤ x i)
    (hμ : IsTightMeasureSet (Set.range fun a ↦ (μ a : Measure (EuclideanSpace ℝ (Fin d))))) :
    UniformEquicontinuousOn
      (fun a u ↦ ∫ x, Real.exp (-inner ℝ u x) ∂(μ a : Measure (EuclideanSpace ℝ (Fin d))))
      {u | ∀ i, 0 ≤ u i} := by
  apply (uniformEquicontinuous_restrict_iff _).mp
  have hinner (u x : EuclideanSpace ℝ (Fin d)) (hu : u ∈ {u : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ u i})
      (hx : x ∈ {u : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ u i}) : 0 ≤ inner ℝ u x := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (hu i)
  apply MeasureTheory.uniformEquicontinuous_integral_of_tight μ
    (fun u : {u : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ u i} ↦ fun x ↦ Real.exp (-inner ℝ (u : EuclideanSpace ℝ (Fin d)) x)) hμ
  · intro a u
    fun_prop
  · intro a u
    filter_upwards [hsupp a] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hinner u x u.property hx))
  · intro a u v
    filter_upwards [hsupp a] with x hx
    calc
      _ ≤ ‖-inner ℝ (u : EuclideanSpace ℝ (Fin d)) x + inner ℝ (v : EuclideanSpace ℝ (Fin d)) x‖ := by
        simpa only [sub_neg_eq_add] using Real.norm_exp_sub_exp_le_of_nonpos
          (neg_nonpos.mpr (hinner u x u.property hx))
          (neg_nonpos.mpr (hinner v x v.property hx))
      _ = ‖inner ℝ ((u : EuclideanSpace ℝ (Fin d)) - v) x‖ := by
        rw [inner_sub_left, ← norm_neg]
        congr 1
        ring
      _ ≤ dist u v * ‖x‖ := norm_inner_le_norm _ _

/-- Equicontinuity of supported Laplace integrals at zero implies tightness. -/
lemma isTightMeasureSet_of_equicontinuousWithinAt_laplaceIntegral {d : ℕ} {A : Type*}
    (μ : A → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hsupp : ∀ a, ∀ᵐ x ∂(μ a : Measure (EuclideanSpace ℝ (Fin d))), ∀ i, 0 ≤ x i)
    (he : EquicontinuousWithinAt
      (fun a u ↦ ∫ x, Real.exp (-inner ℝ u x) ∂(μ a : Measure (EuclideanSpace ℝ (Fin d))))
      {u | ∀ i, 0 ≤ u i} 0) :
    IsTightMeasureSet (Set.range fun a ↦ (μ a : Measure (EuclideanSpace ℝ (Fin d)))) := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin d)) := {u | ∀ i, 0 ≤ u i}
  let z : S := ⟨0, by intro i; simp⟩
  have he' := (equicontinuousAt_restrict_iff _ z).mpr he
  apply isTightMeasureSet_of_forall_basis_tendsto (EuclideanSpace.basisFun (Fin d) ℝ)
  intro i
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  by_cases htop : η = ∞
  · exact ⟨0, fun _ _ ↦ htop ▸ le_top⟩
  have hε : 0 < η.toReal := ENNReal.toReal_pos hη.ne' htop
  obtain ⟨δ, hδ, heδ⟩ := Metric.equicontinuousAt_iff.mp he' (η.toReal / 4) (by positivity)
  refine ⟨2 / δ, fun r hrδ ↦ ?_⟩
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hrδ
  let u : S := ⟨r⁻¹ • EuclideanSpace.basisFun (Fin d) ℝ i, by
    intro j
    simp only [EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply]
    split_ifs <;> positivity⟩
  have hu : dist u z < δ := by
    change dist (r⁻¹ • EuclideanSpace.basisFun (Fin d) ℝ i) 0 < δ
    rw [dist_zero_right, norm_smul, (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one,
      mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rw [inv_lt_comm₀ hr hδ]
    exact lt_of_lt_of_le (by rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hδ]) hrδ
  simp only [iSup_range, iSup_le_iff]
  intro a
  have hnear : |1 - ∫ x, Real.exp (-(r⁻¹ * x i)) ∂(μ a : Measure (EuclideanSpace ℝ (Fin d)))| <
      η.toReal / 4 := by
    simpa [S, z, u, Function.comp_def, Set.domRestrict, inner_smul_left,
      EuclideanSpace.basisFun_inner, EuclideanSpace.inner_single_left, dist_eq_norm, Real.norm_eq_abs] using heδ u hu a
  have hf : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := by fun_prop
  have hp : ∀ᵐ t ∂((μ a : Measure (EuclideanSpace ℝ (Fin d))).map (fun x ↦ x i)), 0 ≤ t :=
    (ae_map_iff hf.aemeasurable measurableSet_Ici).mpr ((hsupp a).mono fun x hx ↦ hx i)
  have hb := measureReal_Ici_le_laplace
    ((μ a : Measure (EuclideanSpace ℝ (Fin d))).map (fun x ↦ x i)) hp hr
  rw [map_measureReal_apply hf measurableSet_Ici, integral_map hf.aemeasurable (by fun_prop)] at hb
  have htail : (μ a : Measure (EuclideanSpace ℝ (Fin d))).real
      {x | r < ‖inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) x‖} ≤ η.toReal := by
    apply le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      (hb.trans (by linarith [(le_abs_self (1 - ∫ x, Real.exp (-(r⁻¹ * x i))
        ∂(μ a : Measure (EuclideanSpace ℝ (Fin d))))).trans hnear.le]))
    filter_upwards [hsupp a] with x hx
    simp only [Set.mem_preimage, Set.mem_Ici, EuclideanSpace.basisFun_inner,
      Real.norm_eq_abs, abs_of_nonneg (hx i)]
    exact le_of_lt
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp htail

end MeasureTheory

namespace Kallenberg.Internal.LimitTheorems

open BoundedContinuousFunction

/-- A bounded Laplace exponential on a finite product of nonnegative half-lines. -/
noncomputable def nnLaplace {d : ℕ} (u : Fin d → ℝ≥0) : (Fin d → ℝ≥0) →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun x ↦ Real.exp (-∑ i, (u i : ℝ) * (x i : ℝ)))
    (by fun_prop) 1 (fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ mul_nonneg (u i).coe_nonneg (x i).coe_nonneg))

/-- Laplace exponentials are closed under multiplication and contain the constant one. -/
noncomputable def nnLaplaceMonoid (d : ℕ) : Submonoid ((Fin d → ℝ≥0) →ᵇ ℝ) where
  carrier := Set.range nnLaplace
  one_mem' := ⟨0, by ext x; simp [nnLaplace]⟩
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨u + v, ?_⟩
    ext x
    simp [nnLaplace, add_mul, Finset.sum_add_distrib, Real.exp_add, mul_comm]

/-- The real algebra generated by nonnegative Laplace exponentials. -/
noncomputable def nnLaplaceAlgebra (d : ℕ) : StarSubalgebra ℝ ((Fin d → ℝ≥0) →ᵇ ℝ) where
  toSubalgebra := Algebra.adjoin ℝ (nnLaplaceMonoid d : Set ((Fin d → ℝ≥0) →ᵇ ℝ))
  star_mem' := by
    intro f hf
    have hstar : star f = f := by ext x; simp
    rwa [hstar]

/-- Coordinate Laplace exponentials distinguish nonnegative vectors. -/
lemma nnLaplaceAlgebra_separatesPoints (d : ℕ) :
    ((nnLaplaceAlgebra d).map (toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  classical
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  let u : Fin d → ℝ≥0 := Pi.single i 1
  use nnLaplace u
  simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
    SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
  refine ⟨⟨nnLaplace u, Algebra.subset_adjoin ⟨u, rfl⟩, rfl⟩, ?_⟩
  change nnLaplace u x ≠ nnLaplace u y
  have heval (x : Fin d → ℝ≥0) : nnLaplace u x = Real.exp (-(x i : ℝ)) := by
    simp [nnLaplace, u, Pi.single_apply, apply_ite, ite_mul]
  rw [heval, heval]
  exact fun heq ↦ hi (NNReal.coe_injective (neg_injective (Real.exp_injective heq)))

/-- Induction on linear combinations of Laplace exponentials. -/
lemma nnLaplaceAlgebra_induction {d : ℕ} {p : ((Fin d → ℝ≥0) →ᵇ ℝ) → Prop}
    (hgen : ∀ u, p (nnLaplace u)) (hzero : p 0)
    (hadd : ∀ f g, p f → p g → p (f + g)) (hsmul : ∀ (c : ℝ) f, p f → p (c • f))
    {f : (Fin d → ℝ≥0) →ᵇ ℝ} (hf : f ∈ nnLaplaceAlgebra d) : p f := by
  change f ∈ Algebra.adjoin ℝ (nnLaplaceMonoid d : Set ((Fin d → ℝ≥0) →ᵇ ℝ)) at hf
  have hf' : f ∈ Submodule.span ℝ (nnLaplaceMonoid d : Set ((Fin d → ℝ≥0) →ᵇ ℝ)) := by
    rw [← (nnLaplaceMonoid d).closure_eq, ← Algebra.adjoin_eq_span]
    exact hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem f hf => obtain ⟨u, rfl⟩ := hf; exact hgen u
  | zero => exact hzero
  | add f g _ _ hf hg => exact hadd f g hf hg
  | smul c f _ hf => exact hsmul c f hf

/-- Laplace exponentials determine a finite measure on a nonnegative orthant. -/
lemma measure_eq_of_nnLaplace {d : ℕ} {μ ν : Measure (Fin d → ℝ≥0)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ u, ∫ x, nnLaplace u x ∂μ = ∫ x, nnLaplace u x ∂ν) : μ = ν := by
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish (nnLaplaceAlgebra_separatesPoints d)
  intro f hf
  apply nnLaplaceAlgebra_induction h (by simp) (fun f g hf hg ↦ ?_)
    (fun c f hf ↦ ?_) hf
  · simpa only [coe_add, Pi.add_apply, integral_add (f.integrable μ) (g.integrable μ),
      integral_add (f.integrable ν) (g.integrable ν)] using congrArg₂ (· + ·) hf hg
  · simpa only [coe_smul, Pi.smul_apply, integral_smul] using congrArg (c • ·) hf

/-- For a tight sequence on a nonnegative orthant, convergence of all Laplace exponentials
implies weak convergence. -/
lemma tendsto_of_nnLaplace {d : ℕ} {μ : ℕ → ProbabilityMeasure (Fin d → ℝ≥0)}
    {ν : ProbabilityMeasure (Fin d → ℝ≥0)}
    (ht : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (Fin d → ℝ≥0))))
    (h : ∀ u, Tendsto (fun n ↦ ∫ x, nnLaplace u x ∂(μ n : Measure (Fin d → ℝ≥0))) atTop
      (𝓝 (∫ x, nnLaplace u x ∂(ν : Measure (Fin d → ℝ≥0))))) : Tendsto μ atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ ht
    (nnLaplaceAlgebra_separatesPoints d)
  intro f hf
  apply nnLaplaceAlgebra_induction h (by simp)
    (fun f g hf hg ↦ ?_) (fun c f hf ↦ ?_) hf
  · simpa only [coe_add, Pi.add_apply, integral_add (f.integrable _) (g.integrable _)] using hf.add hg
  · simpa only [coe_smul, Pi.smul_apply, integral_smul] using hf.const_smul c

end Kallenberg.Internal.LimitTheorems

namespace Kallenberg.Internal.LimitTheorems

/-- The continuous coordinatewise positive-part retraction. -/
noncomputable def positiveCoords {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ≥0 :=
  fun i ↦ Real.toNNReal (x i)

/-- The continuous inclusion of nonnegative coordinates in Euclidean space. -/
def ofNonnegCoords {d : ℕ} (x : Fin d → ℝ≥0) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (x i : ℝ))

/-- Continuity of the positive-part retraction. -/
lemma continuous_positiveCoords {d : ℕ} : Continuous (@positiveCoords d) := by
  unfold positiveCoords
  fun_prop

/-- Continuity of the inclusion of nonnegative coordinates. -/
lemma continuous_ofNonnegCoords {d : ℕ} : Continuous (@ofNonnegCoords d) := by
  apply (PiLp.continuous_toLp 2 _).comp
  fun_prop

/-- The retraction fixes nonnegative vectors. -/
lemma ofNonnegCoords_positiveCoords {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (hx : ∀ i, 0 ≤ x i) : ofNonnegCoords (positiveCoords x) = x := by
  ext i
  exact Real.coe_toNNReal _ (hx i)

/-- The Laplace generator agrees with a scalar exponential after the retraction. -/
lemma nnLaplace_positiveCoords {d : ℕ} (u : Fin d → ℝ≥0) (x : EuclideanSpace ℝ (Fin d))
    (hx : ∀ i, 0 ≤ x i) :
    nnLaplace u (positiveCoords x) = Real.exp (-inner ℝ x (ofNonnegCoords u)) := by
  simp [nnLaplace, positiveCoords, ofNonnegCoords, PiLp.inner_apply,
    Real.coe_toNNReal _ (hx _)]

/-- Nonnegative real projection laws determine an orthant-supported finite measure. -/
lemma measure_eq_of_nonneg_projection_maps {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i) (hν : ∀ᵐ x ∂ν, ∀ i, 0 ≤ x i)
    (h : ∀ u : EuclideanSpace ℝ (Fin d), (∀ i, 0 ≤ u i) →
      μ.map (fun x ↦ inner ℝ x u) = ν.map (fun x ↦ inner ℝ x u)) : μ = ν := by
  have hm : μ.map positiveCoords = ν.map positiveCoords := by
    apply measure_eq_of_nnLaplace
    intro u
    rw [integral_map continuous_positiveCoords.aemeasurable (nnLaplace u).continuous.aestronglyMeasurable,
      integral_map continuous_positiveCoords.aemeasurable (nnLaplace u).continuous.aestronglyMeasurable]
    have he := congrArg (fun ρ : Measure ℝ ↦ ∫ t, Real.exp (-t) ∂ρ)
      (h (ofNonnegCoords u) (fun i ↦ (u i).coe_nonneg))
    rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)] at he
    calc
      _ = ∫ x, Real.exp (-inner ℝ x (ofNonnegCoords u)) ∂μ :=
        integral_congr_ae (hμ.mono fun x hx ↦ nnLaplace_positiveCoords u x hx)
      _ = ∫ x, Real.exp (-inner ℝ x (ofNonnegCoords u)) ∂ν := he
      _ = _ := (integral_congr_ae (hν.mono fun x hx ↦ nnLaplace_positiveCoords u x hx)).symm
  have hi (ρ : Measure (EuclideanSpace ℝ (Fin d))) (hρ : ∀ᵐ x ∂ρ, ∀ i, 0 ≤ x i) :
      (ρ.map positiveCoords).map ofNonnegCoords = ρ := by
    rw [Measure.map_map continuous_ofNonnegCoords.measurable continuous_positiveCoords.measurable]
    calc
      _ = ρ.map id := Measure.map_congr (hρ.mono fun x hx ↦ ofNonnegCoords_positiveCoords x hx)
      _ = ρ := Measure.map_id
  rw [← hi μ hμ, hm, hi ν hν]

end Kallenberg.Internal.LimitTheorems

namespace Kallenberg.Internal.LimitTheorems

/-- The nonnegative Laplace test, extended continuously and boundedly to the real line. -/
noncomputable def expNegTest : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun x ↦ Real.exp (-max x 0)) (by fun_prop) 1 (fun x ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _)))

/-- Weak convergence of all coordinate laws implies tightness of Euclidean laws. -/
lemma tight_of_coordinate_tendsto {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (h : ∀ i, Tendsto (fun n ↦ (μ n).map (fun x ↦ x i)) atTop
      (𝓝 (ν.map (fun x ↦ x i)))) :
    IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (EuclideanSpace ℝ (Fin d)))) := by
  apply isTightMeasureSet_of_forall_basis_tendsto (EuclideanSpace.basisFun (Fin d) ℝ)
  intro i
  have ht : IsTightMeasureSet (Set.range fun n ↦
      (((μ n).map (fun x ↦ x i)) : Measure ℝ)) := by
    simpa [Set.range] using isTightMeasureSet_of_isCompact_closure
      ((h i).isCompact_insert_range.closure_of_subset (Set.subset_insert _ _))
  have hlim := tendsto_measure_norm_gt_of_isTightMeasureSet ht
  have hm (n : ℕ) (r : ℝ) :
      ((μ n : Measure (EuclideanSpace ℝ (Fin d))).map (fun x ↦ x i)) {x | r < ‖x‖} =
        (μ n : Measure (EuclideanSpace ℝ (Fin d))) {x | r < ‖x i‖} := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_lt measurable_const measurable_norm)]
    rfl
  simpa only [iSup_range, EuclideanSpace.basisFun_inner, ProbabilityMeasure.toMeasure_map, hm] using hlim

/-- Laplace tests of a supported law can be computed from its nonnegative scalar projections. -/
lemma integral_nnLaplace_map_positiveCoords {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i) (u : Fin d → ℝ≥0) :
    ∫ x, nnLaplace u x ∂(μ.map positiveCoords) =
      ∫ t, expNegTest t ∂(μ.map (fun x ↦ inner ℝ x (ofNonnegCoords u))) := by
  rw [integral_map continuous_positiveCoords.aemeasurable (nnLaplace u).continuous.aestronglyMeasurable,
    integral_map (by fun_prop) expNegTest.continuous.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hμ] with x hx
  rw [nnLaplace_positiveCoords u x hx]
  have hn : 0 ≤ inner ℝ x (ofNonnegCoords u) := by
    simp only [ofNonnegCoords, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (u i).coe_nonneg (hx i)
  simp [expNegTest, max_eq_left hn]

/-- Weak convergence of nonnegative projections determines weak convergence of supported laws. -/
lemma tendsto_of_nonneg_projection_maps {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : ∀ n, ∀ᵐ x ∂(μ n : Measure (EuclideanSpace ℝ (Fin d))), ∀ i, 0 ≤ x i)
    (hν : ∀ᵐ x ∂(ν : Measure (EuclideanSpace ℝ (Fin d))), ∀ i, 0 ≤ x i)
    (h : ∀ u : EuclideanSpace ℝ (Fin d), (∀ i, 0 ≤ u i) →
      Tendsto (fun n ↦ (μ n).map (fun x ↦ inner ℝ x u)) atTop
        (𝓝 (ν.map (fun x ↦ inner ℝ x u)))) : Tendsto μ atTop (𝓝 ν) := by
  classical
  have ht : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (EuclideanSpace ℝ (Fin d)))) := by
    apply tight_of_coordinate_tendsto μ ν
    intro i
    simpa only [EuclideanSpace.inner_basisFun_real] using
      h (EuclideanSpace.basisFun (Fin d) ℝ i) (by
        intro j
        simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
        split_ifs <;> positivity)
  have ht' : IsTightMeasureSet (Set.range fun n ↦
      (((μ n).map positiveCoords) : Measure (Fin d → ℝ≥0))) := by
    simpa [Set.range, Set.image] using ht.map continuous_positiveCoords
  have hh : Tendsto (fun n ↦ (μ n).map positiveCoords) atTop (𝓝 (ν.map positiveCoords)) := by
    apply tendsto_of_nnLaplace ht'
    intro u
    simpa only [ProbabilityMeasure.toMeasure_map,
      integral_nnLaplace_map_positiveCoords _ (hμ _) u,
      integral_nnLaplace_map_positiveCoords _ hν u] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp
        (h (ofNonnegCoords u) (fun i ↦ (u i).coe_nonneg)) expNegTest
  have hr (ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (hρ : ∀ᵐ x ∂(ρ : Measure (EuclideanSpace ℝ (Fin d))), ∀ i, 0 ≤ x i) :
      (ρ.map positiveCoords).map ofNonnegCoords = ρ := by
    apply Subtype.ext
    change ((ρ : Measure (EuclideanSpace ℝ (Fin d))).map positiveCoords).map ofNonnegCoords = (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    rw [Measure.map_map continuous_ofNonnegCoords.measurable continuous_positiveCoords.measurable]
    calc
      _ = (ρ : Measure (EuclideanSpace ℝ (Fin d))).map id := Measure.map_congr
        (hρ.mono fun x hx ↦ ofNonnegCoords_positiveCoords x hx)
      _ = _ := Measure.map_id
  simpa only [hr _ (hμ _), hr _ hν] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh continuous_ofNonnegCoords

end Kallenberg.Internal.LimitTheorems

namespace MeasureTheory

/-- The Fourier average over a symmetric square is a nonnegative squared sinc kernel. -/
lemma integral_integral_charFun_add (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) :
    (∫ s in -a..a, ∫ t in -a..a, charFun μ (t + s)) =
      (2 * (a : ℂ)) ^ 2 * ((∫ x, Real.sinc (a * x) ^ 2 ∂μ : ℝ) : ℂ) := by
  let : IsFiniteMeasure (volume.restrict (Set.uIoc (-a) a)) := by
    rw [Set.uIoc_of_le (neg_le_self ha.le)]
    infer_instance
  have heint (x : ℝ) : (∫ t in -a..a, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) =
      2 * (a : ℂ) * Real.sinc (a * x) := by
    simpa [charFun_dirac, RCLike.inner_apply] using
      (integral_charFun_Icc (μ := Measure.dirac x) ha)
  have hsplit (s t x : ℝ) : Complex.exp ((((t + s) * x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hi (s : ℝ) : Integrable
      (Function.uncurry fun t x : ℝ ↦ Complex.exp ((((t + s) * x : ℝ) : ℂ) * Complex.I))
      ((volume.restrict (Set.uIoc (-a) a)).prod μ) := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
    exact ae_of_all _ fun p ↦ (Complex.norm_exp_ofReal_mul_I (((p.1 + s) * p.2))).le
  have hfirst (s : ℝ) : (∫ t in -a..a, charFun μ (t + s)) =
      2 * (a : ℂ) * ∫ x, Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) * Real.sinc (a * x) ∂μ := by
    simp_rw [charFun_apply_real, ← Complex.ofReal_mul]
    rw [intervalIntegral_integral_swap (hi s)]
    simp_rw [hsplit, intervalIntegral.integral_mul_const, heint]
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  have hi' : Integrable
      (Function.uncurry fun s x : ℝ ↦ Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) * Real.sinc (a * x))
      ((volume.restrict (Set.uIoc (-a) a)).prod μ) := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
    exact ae_of_all _ fun p ↦ by
      change ‖Complex.exp (((p.1 * p.2 : ℝ) : ℂ) * Complex.I) * (Real.sinc (a * p.2) : ℂ)‖ ≤ 1
      simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs] using Real.abs_sinc_le_one (a * p.2)
  simp_rw [hfirst]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_integral_swap hi']
  simp_rw [intervalIntegral.integral_mul_const, heint]
  rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext x
  push_cast
  ring

/-- A squared sinc Fourier average is bounded by the characteristic-function modulus integral. -/
lemma sinc_sq_integral_le_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) :
    2 * a * (∫ x, Real.sinc (a * x) ^ 2 ∂μ) ≤
      ∫ t in -(2 * a)..(2 * a), ‖charFun μ t‖ := by
  have hnon : 0 ≤ ∫ x, Real.sinc (a * x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hb : ∀ s ∈ Set.uIoc (-a) a, ‖∫ t in -a..a, charFun μ (t + s)‖ ≤
      ∫ t in -(2 * a)..(2 * a), ‖charFun μ t‖ := by
    intro s hs
    rw [Set.uIoc_of_le (neg_le_self ha.le)] at hs
    obtain ⟨hs₁, hs₂⟩ := hs
    calc
      _ ≤ ∫ t in -a..a, ‖charFun μ (t + s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (neg_le_self ha.le)
      _ = ∫ t in -a + s..a + s, ‖charFun μ t‖ :=
        intervalIntegral.integral_comp_add_right (fun t ↦ ‖charFun μ t‖) s
      _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (ae_of_all _ fun _ ↦ norm_nonneg _) intervalIntegrable_charFun.norm
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [integral_integral_charFun_add μ ha] at h
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ha.le, Complex.norm_ofNat, abs_of_nonneg hnon] at h
  rw [abs_of_nonneg (by linarith : 0 ≤ a - -a)] at h
  nlinarith

/-- A characteristic-function concentration bound for a symmetric interval. -/
lemma measureReal_Icc_le_integral_norm_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    μ.real (Set.Icc (-r) r) ≤ 2 * r * ∫ t in -(1 / r)..(1 / r), ‖charFun μ t‖ := by
  let a : ℝ := 1 / (2 * r)
  have ha : 0 < a := by dsimp [a]; positivity
  have hi : Integrable (fun x ↦ Real.sinc (a * x) ^ 2) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one (a * x))
  have hb : ∀ x ∈ Set.Icc (-r) r, 1 ≤ 2 * Real.sinc (a * x) ^ 2 := by
    intro x hx
    have hx' : |a * x| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos ha]
      calc
        a * |x| ≤ a * r := mul_le_mul_of_nonneg_left (abs_le.mpr hx) ha.le
        _ = 1 / 2 := by dsimp [a]; field_simp
    have hs := Real.cos_le_sinc (x := a * x)
      (lt_of_le_of_lt hx' (by linarith [Real.one_le_pi_div_two]))
    have hc := Real.one_sub_sq_div_two_le_cos (x := a * x)
    have hx2 : (a * x) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (a * x)) (by norm_num)).mpr hx'
    nlinarith [sq_nonneg (Real.sinc (a * x) - 7 / 8)]
  have hm := (hi.const_mul 2).measure_le_integral
    (ae_of_all _ fun x ↦ mul_nonneg (by norm_num) (sq_nonneg _)) hb
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (integral_nonneg fun x ↦ mul_nonneg (by norm_num) (sq_nonneg _)),
    integral_const_mul] at hreal
  have hs := sinc_sq_integral_le_charFun μ ha
  have he : 2 * a = 1 / r := by dsimp [a]; field_simp
  rw [he] at hs
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * r by positivity)
  have hc : 2 * r * (1 / r * ∫ x, Real.sinc (a * x) ^ 2 ∂μ) =
      2 * ∫ x, Real.sinc (a * x) ^ 2 ∂μ := by field_simp
  rw [hc] at hs'
  exact hreal.trans hs'

end MeasureTheory
