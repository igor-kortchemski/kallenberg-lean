/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.Definitions
import Kallenberg.Internal.LimitTheorems.NullArrays
import Kallenberg.Internal.LimitTheorems.LindebergFeller
import Kallenberg.Internal.Brownian.BrownianMotion
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

/-! # Auxiliary results ([kallenberg2021], 14.4)

Results of Chapter 14 that proofs of Chapters 11 to 13 use.

* `hasLaw_multivariateGaussian_of_covariance`: a Gaussian vector has the law `N(m, S)` given by its
  mean and its covariance matrix.
* `hasGaussianLaw_sub_of_hasIndepIncrements`: the increments of a continuous real process with
  independent increments are Gaussian, by [kallenberg2021], Theorem 6.16.
* `continuous_variance_of_isGaussianProcess`, `continuous_integral_of_isGaussianProcess`: the
  variance and the mean of a continuous Gaussian process are continuous.
* `hasIndepIncrements_of_covariance_eq`: a Gaussian process such that
  `Cov(X s, X t) = Cov(X s, X s)` for `s ≤ t` has independent increments.
* `levyProcess`: the counterexample without the condition on the covariances, in dimension `d ≥ 2`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Brownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Gaussian vectors and their covariance matrices -/

section GaussianVectors

variable {d : ℕ}

/-- The variance of a linear functional of a random vector, in terms of its covariance matrix. -/
theorem variance_inner_eq_dotProduct [IsProbabilityMeasure P] {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = S i j) (x : EuclideanSpace ℝ (Fin d)) :
    Var[fun ω ↦ inner ℝ x (Z ω); P] = x.ofLp ⬝ᵥ S.mulVec x.ofLp := by
  have h (ω : Ω) : inner ℝ x (Z ω) = ∑ i, x i * Z ω i := by
    simp [PiLp.inner_apply, mul_comm]
  have hm (i : Fin d) : MemLp (fun ω ↦ x i * Z ω i) 2 P := (hZ i).const_mul _
  simp_rw [h]
  rw [← covariance_self (memLp_finsetSum _ fun i _ ↦ hm i).aemeasurable,
    covariance_fun_sum_fun_sum hm hm]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hS, dotProduct, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The covariance matrix of a square integrable random vector is positive semidefinite. -/
theorem posSemidef_of_covariance [IsProbabilityMeasure P] {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = S i j) : S.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j ↦ ?_) fun x ↦ ?_
  · rw [star_trivial, ← hS, ← hS, covariance_comm]
  · have := variance_inner_eq_dotProduct hZ hS (WithLp.toLp 2 x)
    rw [star_trivial, ← this]
    exact variance_nonneg _ _

/-- A Gaussian vector with mean `m` and covariance matrix `S` has the law `N(m, S)`. -/
theorem hasLaw_multivariateGaussian_of_covariance [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : HasGaussianLaw Z P) {m : EuclideanSpace ℝ (Fin d)}
    (hm : ∫ ω, Z ω ∂P = m) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = S i j) :
    HasLaw Z (multivariateGaussian m S) P where
  aemeasurable := hZ.aemeasurable
  map_eq := by
    have hL (i : Fin d) : MemLp (fun ω ↦ Z ω i) 2 P :=
      (hZ.map_fun (EuclideanSpace.proj (𝕜 := ℝ) i)).memLp_two
    have := hZ.isGaussian_map
    apply Measure.ext_of_charFun
    ext x
    rw [hZ.charFun_map_eq, charFun_multivariateGaussian (posSemidef_of_covariance hL hS),
      variance_inner_eq_dotProduct hL hS, integral_inner hZ.integrable, hm]

end GaussianVectors

/-! ### Increments of continuous processes with independent increments -/

/-- The increments of a continuous real process with independent increments are Gaussian, by
[kallenberg2021], Theorem 6.16, applied to the increments over a regular partition. -/
theorem hasGaussianLaw_sub_of_hasIndepIncrements [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ}
    (hYm : ∀ t, Measurable (Y t)) (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (hY : HasIndepIncrements Y P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasGaussianLaw (fun ω ↦ Y t ω - Y s ω) P := by
  let τ : ℕ → ℕ → ℝ≥0 := fun n k ↦ s + k * ((t - s) / (n + 1))
  have hτ0 (n : ℕ) : τ n 0 = s := by simp [τ]
  have hτ1 (n : ℕ) : τ n (n + 1) = t := by
    have : ((n + 1 : ℕ) : ℝ≥0) * ((t - s) / (n + 1)) = t - s := by
      push_cast
      exact mul_div_cancel₀ _ (by positivity)
    simp only [τ]
    rw [this, add_tsub_cancel_of_le hst]
  have hτm (n : ℕ) : Monotone (τ n) := fun i j hij ↦ by
    simp only [τ]
    gcongr
  have hτd (n k : ℕ) : dist (τ n (k + 1)) (τ n k) = (t - s : ℝ≥0) / ((n : ℝ) + 1) := by
    rw [NNReal.dist_eq]
    simp only [τ]
    push_cast
    rw [show (s : ℝ) + ((k : ℝ) + 1) * (((t - s : ℝ≥0) : ℝ) / (n + 1)) -
      (s + k * (((t - s : ℝ≥0) : ℝ) / (n + 1))) = ((t - s : ℝ≥0) : ℝ) / (n + 1) by ring]
    exact abs_of_nonneg (by positivity)
  let ξ : (n : ℕ) → Fin (n + 1) → Ω → ℝ := fun n j ω ↦ Y (τ n (j + 1)) ω - Y (τ n j) ω
  have hξ (n j) : Measurable (ξ n j) := (hYm _).sub (hYm _)
  have hind (n) : iIndepFun (ξ n) P :=
    hY (n + 1) (fun k ↦ τ n k) fun i j hij ↦ hτm n hij
  have hsum (n) (ω) : ∑ j, ξ n j ω = Y t ω - Y s ω := by
    simp only [ξ]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Y (τ n (k + 1)) ω - Y (τ n k) ω) (n + 1),
      Finset.sum_range_sub (fun k ↦ Y (τ n k) ω), hτ0, hτ1]
  have hmax : TendstoInMeasure P (fun n ω ↦ ⨆ j, |ξ n j ω|) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (Measurable.iSup fun j ↦
        continuous_abs.measurable.comp (hξ n j)).aestronglyMeasurable) ?_
    filter_upwards [hcont] with ω hω
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Set.Icc s t) (hω.continuousOn)
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := huc (ε / 2) (by positivity)
    have hlim : Tendsto (fun n : ℕ ↦ ((t - s : ℝ≥0) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((t - s : ℝ≥0) : ℝ)
      simpa only [mul_one_div, mul_zero] using this
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmem (k : ℕ) (hk : k ≤ n + 1) : τ n k ∈ Set.Icc s t :=
      ⟨(hτ0 n).symm.le.trans (hτm n (Nat.zero_le k)), (hτm n hk).trans (hτ1 n).le⟩
    have hle : ⨆ j, |ξ n j ω| ≤ ε / 2 := ciSup_le fun j ↦ by
      have := hδ' _ (hmem (j + 1) (by omega)) _ (hmem j (by omega)) ((hτd n j).trans_lt (hN n hn))
      rw [Real.dist_eq] at this
      exact this.le
    have h0 : 0 ≤ ⨆ j, |ξ n j ω| := Real.iSup_nonneg fun j ↦ abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith
  have htail := (Internal.LimitTheorems.ProbabilityTheory.tendsto_sum_measure_lt_abs_iff_tendstoInMeasure_iSup
    hξ hind).2 hmax
  have hD : AEMeasurable (fun ω ↦ Y t ω - Y s ω) P := ((hYm t).sub (hYm s)).aemeasurable
  obtain ⟨ν, hν⟩ : ∃ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) = P.map fun ω ↦ Y t ω - Y s ω :=
    ⟨⟨P.map fun ω ↦ Y t ω - Y s ω, inferInstance⟩, rfl⟩
  obtain ⟨b, v, hbv⟩ := Internal.LimitTheorems.Lind.exists_eq_gaussianReal_of_tendstoInDistribution
    hξ hind htail (ν := ν)
    { forall_aemeasurable := fun n ↦ by simpa only [hsum] using hD
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        simp only [hsum, ← hν, Measure.map_id]
        exact tendsto_const_nhds }
  refine ⟨hD, ?_⟩
  rw [← hν, hbv]
  infer_instance

/-! ### Continuity of the mean and of the variance -/

/-- The variance function of an almost surely continuous real Gaussian process is continuous. -/
theorem continuous_variance_of_isGaussianProcess {Y : ℝ≥0 → Ω → ℝ} (hY : IsGaussianProcess Y P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) : Continuous fun t ↦ Var[Y t; P] := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hc : Continuous fun t ↦ ∫ ω, Complex.exp (Y t ω * Complex.I) ∂P := by
    refine continuous_of_dominated (bound := fun _ ↦ 1) (fun t ↦ ?_) (fun t ↦ ?_)
      (integrable_const _) ?_
    · have := hY.aemeasurable t
      exact AEMeasurable.aestronglyMeasurable (by fun_prop)
    · exact ae_of_all _ fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le
    · filter_upwards [hcont] with ω hω
      fun_prop
  have hv (t : ℝ≥0) : ‖∫ ω, Complex.exp (Y t ω * Complex.I) ∂P‖ = Real.exp (-(Var[Y t; P] / 2)) := by
    have h1 := (hY.hasGaussianLaw_eval t).charFun_map_eq (1 : ℝ)
    rw [charFun_apply_real, integral_map (hY.aemeasurable t)
      (Measurable.aestronglyMeasurable (by fun_prop))] at h1
    simp only [Complex.ofReal_one, one_mul, RCLike.inner_apply, conj_trivial, mul_one] at h1
    rw [h1, Complex.norm_exp]
    congr 1
    simp [Complex.sub_re]
  have hlog (t : ℝ≥0) :
      Var[Y t; P] = -2 * Real.log ‖∫ ω, Complex.exp (Y t ω * Complex.I) ∂P‖ := by
    rw [hv, Real.log_exp]
    ring
  simp_rw [hlog]
  refine continuous_const.mul (hc.norm.log fun t ↦ ?_)
  rw [hv]
  exact (Real.exp_pos _).ne'

/-- The mean function of an almost surely continuous real Gaussian process is continuous. -/
theorem continuous_integral_of_isGaussianProcess {Y : ℝ≥0 → Ω → ℝ} (hY : IsGaussianProcess Y P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) : Continuous fun t ↦ ∫ ω, Y t ω ∂P := by
  classical
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  refine continuous_iff_continuousAt.2 fun s ↦ ?_
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ Y t ω - Y s ω
  have hD : IsGaussianProcess D P := hY.of_isGaussianProcess fun t ↦ ⟨{t, s},
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({t, s} : Finset ℝ≥0) ↦ ℝ) ⟨t, by simp⟩ -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({t, s} : Finset ℝ≥0) ↦ ℝ) ⟨s, by simp⟩,
    fun ω ↦ by simp [D]⟩
  have hDc : ∀ᵐ ω ∂P, Continuous fun t ↦ D t ω := by
    filter_upwards [hcont] with ω hω
    exact hω.sub continuous_const
  have hv := continuous_variance_of_isGaussianProcess hD hDc
  have hG : Continuous fun t ↦ ∫ ω, min (D t ω ^ 2) 1 ∂P := by
    refine continuous_of_dominated (bound := fun _ ↦ 1) (fun t ↦ ?_) (fun t ↦ ?_)
      (integrable_const _) ?_
    · have := hD.aemeasurable t
      exact AEMeasurable.aestronglyMeasurable (by fun_prop)
    · refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact min_le_right _ _
    · filter_upwards [hDc] with ω hω
      fun_prop
  have hD0 (ω) : D s ω = 0 := sub_self _
  have hlim : Tendsto (fun t ↦ 2 * ∫ ω, min (D t ω ^ 2) 1 ∂P + 2 * Var[D t; P]) (𝓝 s) (𝓝 0) := by
    have hc : Continuous fun t ↦ 2 * ∫ ω, min (D t ω ^ 2) 1 ∂P + 2 * Var[D t; P] :=
      (hG.const_mul 2).add (hv.const_mul 2)
    have h0 : D s = 0 := funext hD0
    have h := hc.tendsto s
    have h1 : 2 * ∫ ω, min (D s ω ^ 2) 1 ∂P + 2 * Var[D s; P] = 0 := by simp [h0]
    rwa [h1] at h
  have hbound (t : ℝ≥0) :
      min ((∫ ω, D t ω ∂P) ^ 2) 1 ≤ 2 * ∫ ω, min (D t ω ^ 2) 1 ∂P + 2 * Var[D t; P] := by
    have hL := (hD.hasGaussianLaw_eval t).memLp_two
    have hi1 : Integrable (fun ω ↦ min (D t ω ^ 2) 1) P := by
      have := hD.aemeasurable t
      refine Integrable.of_bound (C := 1) (AEMeasurable.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact min_le_right _ _
    have hi2 : Integrable (fun ω ↦ (D t ω - ∫ ω, D t ω ∂P) ^ 2) P :=
      (hL.sub (memLp_const _)).integrable_sq
    rw [variance_eq_integral hL.aemeasurable, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi1.const_mul 2) (hi2.const_mul 2)]
    calc min ((∫ ω, D t ω ∂P) ^ 2) 1 = ∫ _, min ((∫ ω, D t ω ∂P) ^ 2) 1 ∂P := by simp
      _ ≤ _ := by
        refine integral_mono (integrable_const _) ((hi1.const_mul 2).add (hi2.const_mul 2))
          fun ω ↦ ?_
        dsimp only
        generalize ∫ ω, D t ω ∂P = m
        generalize D t ω = x
        rcases le_total (x ^ 2) 1 with h | h
        · rw [min_eq_left h]
          refine (min_le_left _ _).trans ?_
          nlinarith [sq_nonneg (2 * x - m)]
        · rw [min_eq_right h]
          refine (min_le_right _ _).trans ?_
          nlinarith [sq_nonneg (x - m)]
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < min (ε ^ 2) 1 := by positivity
  filter_upwards [hlim.eventually (gt_mem_nhds hη)] with t ht
  have h1 := (hbound t).trans_lt ht
  have h2 : (∫ ω, D t ω ∂P) ^ 2 < ε ^ 2 := by
    by_contra hcon
    exact absurd h1 (not_lt.2 (min_le_min_right 1 (not_lt.1 hcon)))
  have h3 : ∫ ω, D t ω ∂P = ∫ ω, Y t ω ∂P - ∫ ω, Y s ω ∂P :=
    integral_sub (hY.hasGaussianLaw_eval t).integrable (hY.hasGaussianLaw_eval s).integrable
  rw [Real.dist_eq, ← h3]
  exact abs_lt_of_sq_lt_sq h2 hε.le

/-- A random variable that vanishes almost surely is uncorrelated with every random variable. -/
theorem covariance_eq_zero_of_ae_eq_zero {U V : Ω → ℝ} (hU : ∀ᵐ ω ∂P, U ω = 0) :
    cov[U, V; P] = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hU] with ω hω
  simp [hω, integral_eq_zero_of_ae hU]

/-! ### Independent increments and covariances -/

section Covariances

variable {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- The coordinates of a Gaussian process in `ℝᵈ` are square integrable. -/
theorem memLp_coord_of_isGaussianProcess (hG : IsGaussianProcess X P) (t : ℝ≥0) (i : Fin d) :
    MemLp (fun ω ↦ X t ω i) 2 P :=
  ((hG.hasGaussianLaw_eval t).map_fun (EuclideanSpace.proj (𝕜 := ℝ) i)).memLp_two

/-- A continuous process in `ℝᵈ` with independent increments that starts at `0` is Gaussian. -/
theorem isGaussianProcess_of_hasIndepIncrements [IsProbabilityMeasure P]
    (hXm : ∀ t, Measurable (X t)) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (hX : HasIndepIncrements X P) :
    IsGaussianProcess X P := by
  refine hX.isGaussianProcess (fun t ↦ ⟨(hXm t).aemeasurable,
    isGaussian_of_isGaussian_map fun L ↦ ?_⟩) h0
  rw [Measure.map_map L.measurable (hXm t)]
  have h := hasGaussianLaw_sub_of_hasIndepIncrements (Y := fun t ω ↦ L (X t ω))
    (fun t ↦ L.measurable.comp (hXm t))
    (by filter_upwards [hcont] with ω hω using L.continuous.comp hω) (hX.map L) (zero_le (a := t))
  refine (h.congr ?_).isGaussian_map
  filter_upwards [h0] with ω hω
  simp [hω]

/-- For a process with independent increments that starts at `0`, the covariance matrix of `X s` and
`X t`, where `s ≤ t`, is the covariance matrix of `X s`. -/
theorem covariance_eq_of_hasIndepIncrements (hG : IsGaussianProcess X P)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hX : HasIndepIncrements X P) {s t : ℝ≥0} (hst : s ≤ t)
    (i j : Fin d) :
    cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; P] = cov[fun ω ↦ X s ω i, fun ω ↦ X s ω j; P] := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hL := memLp_coord_of_isGaussianProcess hG
  have h2 : cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j - X s ω j; P] = 0 := by
    refine IndepFun.covariance_eq_zero ?_ (hL s i) ((hL t j).sub (hL s j))
    exact (hX.indepFun_eval_sub zero_le hst h0).comp
      (φ := fun x : EuclideanSpace ℝ (Fin d) ↦ x i)
      (ψ := fun x : EuclideanSpace ℝ (Fin d) ↦ x j) (by fun_prop) (by fun_prop)
  rw [covariance_fun_sub_right (hL s i) (hL t j) (hL s j)] at h2
  exact sub_eq_zero.1 h2

/-- A Gaussian process in `ℝᵈ` for which the covariance matrix of `X s` and `X t` is the one of
`X s` whenever `s ≤ t` has independent increments. -/
theorem hasIndepIncrements_of_covariance_eq (hG : IsGaussianProcess X P)
    (hcov : ∀ s t, s ≤ t → ∀ i j, cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; P] =
      cov[fun ω ↦ X s ω i, fun ω ↦ X s ω j; P]) :
    HasIndepIncrements X P := by
  classical
  intro n t ht
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hL := memLp_coord_of_isGaussianProcess hG
  have hzero (k l : Fin n) (hkl : k < l) (i j : Fin d) :
      cov[fun ω ↦ X (t k.succ) ω i - X (t k.castSucc) ω i,
        fun ω ↦ X (t l.succ) ω j - X (t l.castSucc) ω j; P] = 0 := by
    have h1 : t k.castSucc ≤ t k.succ := ht k.castSucc_le_succ
    have h2 : t k.succ ≤ t l.castSucc := ht (Fin.succ_le_castSucc_iff.2 hkl)
    have h3 : t l.castSucc ≤ t l.succ := ht l.castSucc_le_succ
    rw [covariance_fun_sub_fun_sub (hL _ i) (hL _ i) (hL _ j) (hL _ j),
      hcov _ _ (h2.trans h3), hcov _ _ h2, hcov _ _ (h1.trans (h2.trans h3)), hcov _ _ (h1.trans h2)]
    ring
  have h : iIndepFun (fun (k : Fin n) ω (i : Fin d) ↦
      X (t k.succ) ω i - X (t k.castSucc) ω i) P := by
    refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero
      (X := fun (k : Fin n) (i : Fin d) ω ↦ X (t k.succ) ω i - X (t k.castSucc) ω i) ?_
      (fun k i ↦ ((hL _ i).sub (hL _ i)).aemeasurable) fun k l hkl i j ↦ ?_
    · refine hG.of_isGaussianProcess fun p ↦ ⟨{t p.1.succ, t p.1.castSucc},
        (EuclideanSpace.proj p.2).comp
          (ContinuousLinearMap.proj ⟨t p.1.succ, by simp⟩ -
            ContinuousLinearMap.proj ⟨t p.1.castSucc, by simp⟩), fun ω ↦ by simp⟩
    · rcases lt_or_gt_of_ne hkl with h | h
      · exact hzero k l h i j
      · rw [covariance_comm]
        exact hzero l k h j i
  exact h.comp (fun _ ↦ (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)))
    fun _ ↦ by fun_prop

end Covariances

/-! ### Lévy's theorem -/

section Levy

variable [IsProbabilityMeasure P] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Theorem 14.4 (Lévy): a continuous process `X` in `ℝᵈ` with `X 0 = 0` has
independent increments iff it is Gaussian and there are continuous `b` and `a`, where `a` has
non-negative definite increments, such that `X t - X s` has law `N(b t - b s, a t - a s)` for
`s < t` and `Cov(X s, X t) = a s - a 0` for `s ≤ t`. -/
theorem hasIndepIncrements_iff_covariance (hXm : ∀ t, Measurable (X t))
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    HasIndepIncrements X P ↔
      IsGaussianProcess X P ∧
        ∃ (b : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (a : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ),
          Continuous b ∧ Continuous a ∧ (∀ s t, s ≤ t → (a t - a s).PosSemidef) ∧
            (∀ s t, s < t →
              HasLaw (fun ω ↦ X t ω - X s ω) (multivariateGaussian (b t - b s) (a t - a s)) P) ∧
            ∀ s t, s ≤ t → ∀ i j, cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; P] = (a s - a 0) i j := by
  refine ⟨fun hX ↦ ?_, fun ⟨hG, b, a, _, _, _, _, hcov⟩ ↦
    hasIndepIncrements_of_covariance_eq hG fun s t hst i j ↦ by
      rw [hcov s t hst, hcov s s le_rfl]⟩
  have hG := isGaussianProcess_of_hasIndepIncrements hXm h0 hcont hX
  have hL := memLp_coord_of_isGaussianProcess hG
  have hcov {s t : ℝ≥0} (hst : s ≤ t) (i j : Fin d) :=
    covariance_eq_of_hasIndepIncrements hG h0 hX hst i j
  have hGL (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : IsGaussianProcess (fun t ω ↦ L (X t ω)) P :=
    hG.comp_left fun _ ↦ L
  have hcL (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : ∀ᵐ ω ∂P, Continuous fun t ↦ L (X t ω) := by
    filter_upwards [hcont] with ω hω using L.continuous.comp hω
  let b : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun t ↦ WithLp.toLp 2 fun i ↦ ∫ ω, X t ω i ∂P
  let a : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ := fun t ↦
    Matrix.of fun i j ↦ cov[fun ω ↦ X t ω i, fun ω ↦ X t ω j; P]
  have hinc {s t : ℝ≥0} (hst : s ≤ t) (i j : Fin d) :
      cov[fun ω ↦ (X t ω - X s ω) i, fun ω ↦ (X t ω - X s ω) j; P] = (a t - a s) i j := by
    simp only [PiLp.sub_apply, Matrix.sub_apply, a, Matrix.of_apply]
    rw [covariance_fun_sub_fun_sub (hL _ i) (hL _ i) (hL _ j) (hL _ j), hcov hst i j,
      covariance_comm (fun ω ↦ X t ω i) (fun ω ↦ X s ω j), hcov hst j i,
      covariance_comm (fun ω ↦ X s ω j) (fun ω ↦ X s ω i)]
    ring
  have ha0 : a 0 = 0 := by
    ext i j
    refine covariance_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h0] with ω hω
    simp [hω]
  refine ⟨hG, b, a, ?_, ?_, fun s t hst ↦ ?_, fun s t hst ↦ ?_, fun s t hst i j ↦ ?_⟩
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      continuous_integral_of_isGaussianProcess (hGL (EuclideanSpace.proj i))
        (hcL (EuclideanSpace.proj i)))
  · refine continuous_matrix fun i j ↦ ?_
    have h1 := continuous_variance_of_isGaussianProcess (hGL (EuclideanSpace.proj i))
      (hcL (EuclideanSpace.proj i))
    have h2 := continuous_variance_of_isGaussianProcess (hGL (EuclideanSpace.proj j))
      (hcL (EuclideanSpace.proj j))
    have h3 := continuous_variance_of_isGaussianProcess
      (hGL (EuclideanSpace.proj i + EuclideanSpace.proj j))
      (hcL (EuclideanSpace.proj i + EuclideanSpace.proj j))
    have h4 (t : ℝ≥0) : a t i j = (Var[fun ω ↦ X t ω i + X t ω j; P] - Var[fun ω ↦ X t ω i; P] -
        Var[fun ω ↦ X t ω j; P]) / 2 := by
      rw [variance_fun_add (hL t i) (hL t j)]
      simp only [a, Matrix.of_apply]
      ring
    simp_rw [h4]
    exact ((h3.sub h1).sub h2).div_const 2
  · refine posSemidef_of_covariance (Z := fun ω ↦ X t ω - X s ω) (fun i ↦ ?_) (hinc hst)
    exact (hL t i).sub (hL s i)
  · refine hasLaw_multivariateGaussian_of_covariance hG.hasGaussianLaw_fun_sub ?_ (hinc hst.le)
    rw [integral_sub (hG.hasGaussianLaw_eval t).integrable (hG.hasGaussianLaw_eval s).integrable]
    have h (t : ℝ≥0) : ∫ ω, X t ω ∂P = b t := by
      ext i
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
        (hG.hasGaussianLaw_eval t).integrable).symm
    rw [h, h]
  · rw [hcov hst, ha0, sub_zero]
    rfl

/-- [kallenberg2021], Theorem 14.4 (Lévy), the implication (i) ⇒ (ii), which holds in every
dimension. -/
theorem isGaussianWithIncrementLaws_of_hasIndepIncrements
    (hXm : ∀ t, Measurable (X t)) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (hX : HasIndepIncrements X P) :
    IsGaussianWithIncrementLaws X P := by
  obtain ⟨hG, b, a, hb, ha, hpos, hlaw, -⟩ :=
    (hasIndepIncrements_iff_covariance hXm h0 hcont).1 hX
  exact ⟨hG, b, a, hb, ha, hpos, hlaw⟩

/-- [kallenberg2021], Theorem 14.4 (Lévy), in dimension at most `1`, where no condition on the
covariances is needed. -/
theorem hasIndepIncrements_iff_isGaussianWithIncrementLaws (hd : d ≤ 1)
    (hXm : ∀ t, Measurable (X t)) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    HasIndepIncrements X P ↔ IsGaussianWithIncrementLaws X P := by
  refine ⟨isGaussianWithIncrementLaws_of_hasIndepIncrements hXm h0 hcont, ?_⟩
  rintro ⟨hG, b, a, -, -, hpos, hlaw⟩
  have hL := memLp_coord_of_isGaussianProcess hG
  have h0i (i : Fin d) : ∀ᵐ ω ∂P, X 0 ω i = 0 := by
    filter_upwards [h0] with ω hω
    simp [hω]
  have hinc (s t : ℝ≥0) (hst : s < t) (i : Fin d) :
      cov[fun ω ↦ X t ω i, fun ω ↦ X t ω i; P] - 2 * cov[fun ω ↦ X s ω i, fun ω ↦ X t ω i; P] +
        cov[fun ω ↦ X s ω i, fun ω ↦ X s ω i; P] = (a t - a s) i i := by
    have h := (hlaw s t hst).covariance_fun_comp (f := fun x ↦ x i) (g := fun x ↦ x i)
      (Measurable.aemeasurable (by fun_prop)) (Measurable.aemeasurable (by fun_prop))
    rw [covariance_eval_multivariateGaussian (hpos s t hst.le)] at h
    simp only [PiLp.sub_apply] at h
    rw [covariance_fun_sub_fun_sub (hL _ i) (hL _ i) (hL _ i) (hL _ i),
      covariance_comm (fun ω ↦ X t ω i) (fun ω ↦ X s ω i)] at h
    linarith
  have hvar (t : ℝ≥0) (i : Fin d) :
      cov[fun ω ↦ X t ω i, fun ω ↦ X t ω i; P] = (a t - a 0) i i := by
    rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
    · rw [covariance_eq_zero_of_ae_eq_zero (h0i i), sub_self, Matrix.zero_apply]
    · have h := hinc 0 t ht i
      rw [covariance_eq_zero_of_ae_eq_zero (h0i i), covariance_eq_zero_of_ae_eq_zero (h0i i)] at h
      linarith
  refine hasIndepIncrements_of_covariance_eq hG fun s t hst i j ↦ ?_
  obtain rfl : i = j := Fin.ext (by omega)
  rcases hst.eq_or_lt with rfl | hst
  · rfl
  have h1 := hinc s t hst i
  have h2 := hvar t i
  have h3 := hvar s i
  simp only [Matrix.sub_apply] at h1 h2 h3
  linarith

end Levy

/-! ### The counterexample without the condition on the covariances -/

section Counterexample

variable {d : ℕ}

/-- There is a Brownian motion in `ℝᵈ` all of whose paths are continuous and start at `0`. -/
theorem exists_isBrownianVec_continuous (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (B t)) ∧ (∀ ω, B 0 ω = 0) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsBrownianVec B P := by
  obtain ⟨Ω, mΩ, P, B, hP, hBm, hB0, h1, h2, h3, h4⟩ := exists_brownianMotion
  have hB : IsBrownianReal B P := isBrownianReal_iff.2 ⟨ae_of_all _ hB0, h1, h2, h3, h4⟩
  let N : Set Ω := toMeasurable P {ω | ¬ Continuous fun t ↦ B t ω}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hPN : P N = 0 := (measure_toMeasurable _).trans (ae_iff.1 hB.cont)
  let C : ℝ≥0 → Ω → ℝ := fun t ↦ Nᶜ.indicator (B t)
  have hCm (t) : Measurable (C t) := (hBm t).indicator hN.compl
  have hCB (t) : B t =ᵐ[P] C t := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPN] with ω hω
    exact (Set.indicator_of_mem (s := Nᶜ) hω _).symm
  have hC : IsPreBrownianReal C P := hB.toIsPreBrownianReal.congr hCB
  have hC0 (ω) : C 0 ω = 0 := by simp [C, hB0]
  have hCc (ω) : Continuous fun t ↦ C t ω := by
    by_cases hω : ω ∈ N
    · simpa [C, hω] using continuous_const
    · have : Continuous fun t ↦ B t ω := by
        by_contra h
        exact hω (subset_toMeasurable _ _ h)
      simpa [C, hω] using this
  refine ⟨Fin d → Ω, inferInstance, Measure.pi fun _ ↦ P,
    fun t ω ↦ WithLp.toLp 2 fun i ↦ C t (ω i), inferInstance, fun t ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_,
    fun i ↦ ⟨⟨fun I ↦ ?_⟩, ae_of_all _ fun ω ↦ hCc (ω i)⟩, ?_⟩
  · have := hCm t
    fun_prop
  · ext i
    exact hC0 (ω i)
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hCc (ω i))
  · exact (hC.hasLaw I).fun_comp (measurePreserving_eval (fun _ : Fin d ↦ P) i).hasLaw
  · exact iIndepFun_pi (X := fun (_ : Fin d) ω (t : ℝ≥0) ↦ C t ω)
      fun _ ↦ (measurable_pi_iff.2 hCm).aemeasurable

/-- The covariances of the coordinates of a Brownian motion in `ℝᵈ`. -/
theorem covariance_coord_of_isBrownianVec {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B P) (s t : ℝ≥0) (i j : Fin d) :
    cov[fun ω ↦ B s ω i, fun ω ↦ B t ω j; P] = if i = j then min (s : ℝ) t else 0 := by
  split_ifs with hij
  · subst hij
    rw [(hB.isBrownianReal i).covariance_fun_eval s t]
    push_cast
    rfl
  · have hL (i : Fin d) (t : ℝ≥0) : MemLp (fun ω ↦ B t ω i) 2 P :=
      ((hB.isBrownianReal i).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    exact ((hB.iIndepFun.indepFun hij).comp (φ := fun f : ℝ≥0 → ℝ ↦ f s)
      (ψ := fun f : ℝ≥0 → ℝ ↦ f t) (by fun_prop) (by fun_prop)).covariance_eq_zero (hL i s) (hL j t)

/-- Expansion of the covariance of two linear combinations with two common terms. -/
private theorem covariance_expand [IsProbabilityMeasure P] {U V E F : Ω → ℝ} (hU : MemLp U 2 P)
    (hV : MemLp V 2 P) (hE : MemLp E 2 P) (hF : MemLp F 2 P) (p q p' q' : ℝ) :
    cov[fun ω ↦ U ω + (p * E ω + q * F ω), fun ω ↦ V ω + (p' * E ω + q' * F ω); P] =
      cov[U, V; P] + p' * cov[U, E; P] + q' * cov[U, F; P] + p * cov[V, E; P] + q * cov[V, F; P] +
        p * p' * cov[E, E; P] + q * q' * cov[F, F; P] + (p * q' + q * p') * cov[E, F; P] := by
  have hr {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
      cov[Z, fun ω ↦ V ω + (p' * E ω + q' * F ω); P] =
        cov[Z, V; P] + (p' * cov[Z, E; P] + q' * cov[Z, F; P]) := by
    have h1 : MemLp (fun ω ↦ p' * E ω) 2 P := hE.const_mul _
    have h2 : MemLp (fun ω ↦ q' * F ω) 2 P := hF.const_mul _
    rw [← covariance_const_mul_right, ← covariance_const_mul_right, ← covariance_add_right hZ h1 h2,
      ← covariance_add_right hZ hV (h1.add h2)]
    rfl
  have h1 : MemLp (fun ω ↦ p * E ω) 2 P := hE.const_mul _
  have h2 : MemLp (fun ω ↦ q * F ω) 2 P := hF.const_mul _
  have hZ : MemLp (fun ω ↦ V ω + (p' * E ω + q' * F ω)) 2 P :=
    hV.add ((hE.const_mul p').add (hF.const_mul q'))
  have hl : cov[fun ω ↦ U ω + (p * E ω + q * F ω), fun ω ↦ V ω + (p' * E ω + q' * F ω); P] =
      cov[U, fun ω ↦ V ω + (p' * E ω + q' * F ω); P] +
        (p * cov[E, fun ω ↦ V ω + (p' * E ω + q' * F ω); P] +
          q * cov[F, fun ω ↦ V ω + (p' * E ω + q' * F ω); P]) := by
    rw [← covariance_const_mul_left, ← covariance_const_mul_left, ← covariance_add_left h1 h2 hZ,
      ← covariance_add_left hU (h1.add h2) hZ]
    rfl
  rw [hl, hr hU, hr hE, hr hF, covariance_comm E V, covariance_comm F V, covariance_comm F E]
  ring

variable (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (i₀ i₁ : Fin d)

/-- The first random coefficient of the counterexample to [kallenberg2021], Theorem 14.4. -/
def levyCoeffOne (ω : Ω) : ℝ := -((B 2 ω i₀ - B 1 ω i₀) + B 1 ω i₁)

/-- The second random coefficient of the counterexample to [kallenberg2021], Theorem 14.4. -/
def levyCoeffTwo (ω : Ω) : ℝ := B 1 ω i₀ - (B 2 ω i₁ - B 1 ω i₁)

/-- The counterexample to [kallenberg2021], Theorem 14.4, in dimension `d ≥ 2`: the coordinate `i₁`
of the Brownian motion `B` is modified on `[0, 2]`, so that its increment over `[1, 2]` becomes the
increment of the coordinate `i₀` over `[0, 1]`. -/
noncomputable def levyProcess (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  B t ω + (min (t : ℝ) 1 * levyCoeffOne B i₀ i₁ ω +
    (min (t : ℝ) 2 - min (t : ℝ) 1) * levyCoeffTwo B i₀ i₁ ω) • EuclideanSpace.single i₁ (1 : ℝ)

variable {B i₀ i₁}

/-- The coordinates of an increment of the counterexample. -/
theorem levyProcess_sub_apply (s t : ℝ≥0) (ω : Ω) (i : Fin d) :
    (levyProcess B i₀ i₁ t ω - levyProcess B i₀ i₁ s ω) i = (B t ω i - B s ω i) +
      ((if i = i₁ then 1 else 0) * (min (t : ℝ) 1 - min (s : ℝ) 1) * levyCoeffOne B i₀ i₁ ω +
        (if i = i₁ then 1 else 0) * ((min (t : ℝ) 2 - min (t : ℝ) 1) -
          (min (s : ℝ) 2 - min (s : ℝ) 1)) * levyCoeffTwo B i₀ i₁ ω) := by
  simp only [levyProcess, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul]
  ring

/-- The counterexample is a Gaussian process. -/
theorem isGaussianProcess_levyProcess (hG : IsGaussianProcess B P) :
    IsGaussianProcess (levyProcess B i₀ i₁) P := by
  classical
  refine hG.of_isGaussianProcess fun t ↦ ?_
  let I : Finset ℝ≥0 := {t, 1, 2}
  let p (u : I) (i : Fin d) : (I → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.proj u)
  let u₁ : I := ⟨1, by simp [I]⟩
  let u₂ : I := ⟨2, by simp [I]⟩
  refine ⟨I, ContinuousLinearMap.proj ⟨t, by simp [I]⟩ +
    (min (t : ℝ) 1 • (-((p u₂ i₀ - p u₁ i₀) + p u₁ i₁)) +
      (min (t : ℝ) 2 - min (t : ℝ) 1) • (p u₁ i₀ - (p u₂ i₁ - p u₁ i₁))).smulRight
        (EuclideanSpace.single i₁ (1 : ℝ)), fun ω ↦ ?_⟩
  simp [levyProcess, levyCoeffOne, levyCoeffTwo, p, u₁, u₂]
  ring

/-- The increments of the counterexample have the same laws as those of a Brownian motion. -/
theorem hasLaw_levyProcess_sub [IsProbabilityMeasure P] (hB : IsBrownianVec B P)
    (hG : IsGaussianProcess B P) (hi : i₀ ≠ i₁) (s t : ℝ≥0) (hst : s < t) :
    HasLaw (fun ω ↦ levyProcess B i₀ i₁ t ω - levyProcess B i₀ i₁ s ω)
      (multivariateGaussian 0 (((t : ℝ) - s) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hL := memLp_coord_of_isGaussianProcess hG
  have hc := covariance_coord_of_isBrownianVec hB
  have hE : MemLp (levyCoeffOne B i₀ i₁) 2 P := (((hL 2 i₀).sub (hL 1 i₀)).add (hL 1 i₁)).neg
  have hF : MemLp (levyCoeffTwo B i₀ i₁) 2 P := (hL 1 i₀).sub ((hL 2 i₁).sub (hL 1 i₁))
  have hUE {U : Ω → ℝ} (hU : MemLp U 2 P) : cov[U, levyCoeffOne B i₀ i₁; P] =
      -((cov[U, fun ω ↦ B 2 ω i₀; P] - cov[U, fun ω ↦ B 1 ω i₀; P]) +
        cov[U, fun ω ↦ B 1 ω i₁; P]) := by
    have hW : MemLp (fun ω ↦ B 2 ω i₀ - B 1 ω i₀) 2 P := (hL 2 i₀).sub (hL 1 i₀)
    rw [← covariance_fun_sub_right hU (hL 2 i₀) (hL 1 i₀),
      ← covariance_add_right hU hW (hL 1 i₁), ← covariance_neg_right]
    rfl
  have hUF {U : Ω → ℝ} (hU : MemLp U 2 P) : cov[U, levyCoeffTwo B i₀ i₁; P] =
      cov[U, fun ω ↦ B 1 ω i₀; P] -
        (cov[U, fun ω ↦ B 2 ω i₁; P] - cov[U, fun ω ↦ B 1 ω i₁; P]) := by
    have hW : MemLp (fun ω ↦ B 2 ω i₁ - B 1 ω i₁) 2 P := (hL 2 i₁).sub (hL 1 i₁)
    rw [← covariance_fun_sub_right hU (hL 2 i₁) (hL 1 i₁),
      ← covariance_fun_sub_right hU (hL 1 i₀) hW]
    rfl
  have h12 : min (1 : ℝ) 2 = 1 := by norm_num
  have h21 : min (2 : ℝ) 1 = 1 := by norm_num
  have hBE (u : ℝ≥0) (i : Fin d) : cov[fun ω ↦ B u ω i, levyCoeffOne B i₀ i₁; P] =
      -((if i = i₀ then 1 else 0) * (min (u : ℝ) 2 - min (u : ℝ) 1) +
        (if i = i₁ then 1 else 0) * min (u : ℝ) 1) := by
    rw [hUE (hL u i), hc, hc, hc]
    push_cast
    split_ifs <;> ring
  have hBF (u : ℝ≥0) (i : Fin d) : cov[fun ω ↦ B u ω i, levyCoeffTwo B i₀ i₁; P] =
      (if i = i₀ then 1 else 0) * min (u : ℝ) 1 -
        (if i = i₁ then 1 else 0) * (min (u : ℝ) 2 - min (u : ℝ) 1) := by
    rw [hUF (hL u i), hc, hc, hc]
    push_cast
    split_ifs <;> ring
  have hEE : cov[levyCoeffOne B i₀ i₁, levyCoeffOne B i₀ i₁; P] = 2 := by
    rw [hUE hE, covariance_comm _ (fun ω ↦ B 2 ω i₀), covariance_comm _ (fun ω ↦ B 1 ω i₀),
      covariance_comm _ (fun ω ↦ B 1 ω i₁), hBE, hBE, hBE]
    simp [hi, hi.symm]
  have hEF : cov[levyCoeffOne B i₀ i₁, levyCoeffTwo B i₀ i₁; P] = 0 := by
    rw [hUF hE, covariance_comm _ (fun ω ↦ B 1 ω i₀), covariance_comm _ (fun ω ↦ B 2 ω i₁),
      covariance_comm _ (fun ω ↦ B 1 ω i₁), hBE, hBE, hBE]
    simp [hi, hi.symm]
  have hFF : cov[levyCoeffTwo B i₀ i₁, levyCoeffTwo B i₀ i₁; P] = 2 := by
    rw [hUF hF, covariance_comm _ (fun ω ↦ B 1 ω i₀), covariance_comm _ (fun ω ↦ B 2 ω i₁),
      covariance_comm _ (fun ω ↦ B 1 ω i₁), hBF, hBF, hBF]
    simp [hi, hi.symm]
  refine hasLaw_multivariateGaussian_of_covariance
    (isGaussianProcess_levyProcess hG).hasGaussianLaw_fun_sub ?_ fun i j ↦ ?_
  · have hI (u : ℝ≥0) (i : Fin d) : Integrable (fun ω ↦ B u ω i) P := (hL u i).integrable (by simp)
    have h0 (u : ℝ≥0) (i : Fin d) : ∫ ω, B u ω i ∂P = 0 := (hB.isBrownianReal i).integral_eval u
    have hI2 (u v : ℝ≥0) (i : Fin d) : Integrable (fun ω ↦ B u ω i - B v ω i) P :=
      (hI u i).sub (hI v i)
    have h02 (u v : ℝ≥0) (i : Fin d) : ∫ ω, (B u ω i - B v ω i) ∂P = 0 := by
      rw [integral_sub (hI u i) (hI v i), h0, h0, sub_zero]
    have hE0 : ∫ ω, levyCoeffOne B i₀ i₁ ω ∂P = 0 := by
      simp only [levyCoeffOne]
      rw [integral_neg, integral_add (hI2 2 1 i₀) (hI 1 i₁), h02, h0, add_zero, neg_zero]
    have hF0 : ∫ ω, levyCoeffTwo B i₀ i₁ ω ∂P = 0 := by
      simp only [levyCoeffTwo]
      rw [integral_sub (hI 1 i₀) (hI2 2 1 i₁), h02, h0, sub_zero]
    ext i
    have h1 : (∫ ω, levyProcess B i₀ i₁ t ω - levyProcess B i₀ i₁ s ω ∂P) i =
        ∫ ω, (levyProcess B i₀ i₁ t ω - levyProcess B i₀ i₁ s ω) i ∂P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
        (isGaussianProcess_levyProcess hG).hasGaussianLaw_fun_sub.integrable).symm
    have hE1 (p : ℝ) : Integrable (fun ω ↦ p * levyCoeffOne B i₀ i₁ ω) P :=
      (hE.integrable (by simp)).const_mul p
    have hF1 (q : ℝ) : Integrable (fun ω ↦ q * levyCoeffTwo B i₀ i₁ ω) P :=
      (hF.integrable (by simp)).const_mul q
    have hEF1 (p q : ℝ) : Integrable
        (fun ω ↦ p * levyCoeffOne B i₀ i₁ ω + q * levyCoeffTwo B i₀ i₁ ω) P := (hE1 p).add (hF1 q)
    rw [h1]
    simp_rw [levyProcess_sub_apply]
    rw [integral_add (hI2 t s i) (hEF1 _ _), integral_add (hE1 _) (hF1 _), integral_const_mul,
      integral_const_mul, h02, hE0, hF0]
    simp
  · simp_rw [levyProcess_sub_apply]
    have hD (i : Fin d) : MemLp (fun ω ↦ B t ω i - B s ω i) 2 P := (hL t i).sub (hL s i)
    have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst.le
    have hDD : cov[fun ω ↦ B t ω i - B s ω i, fun ω ↦ B t ω j - B s ω j; P] =
        (((t : ℝ) - s) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j := by
      rw [covariance_fun_sub_fun_sub (hL _ _) (hL _ _) (hL _ _) (hL _ _), hc, hc, hc, hc,
        min_self, min_self, min_eq_right hst', min_eq_left hst', Matrix.smul_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [covariance_expand (hD i) (hD j) hE hF, hDD, hEE, hEF, hFF,
      covariance_fun_sub_left (hL _ _) (hL _ _) hE, covariance_fun_sub_left (hL _ _) (hL _ _) hE,
      covariance_fun_sub_left (hL _ _) (hL _ _) hF, covariance_fun_sub_left (hL _ _) (hL _ _) hF,
      hBE, hBE, hBE, hBE, hBF, hBF, hBF, hBF]
    ring

/-- The increments of the counterexample are not independent. -/
theorem not_hasIndepIncrements_levyProcess [IsProbabilityMeasure P] (hB : IsBrownianVec B P)
    (hB0 : ∀ ω, B 0 ω = 0) (hi : i₀ ≠ i₁) : ¬ HasIndepIncrements (levyProcess B i₀ i₁) P := by
  intro h
  have h1 := (h.indepFun_sub_sub (r := 0) (s := 1) (t := 2) zero_le one_le_two).comp
    (φ := fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀) (ψ := fun x : EuclideanSpace ℝ (Fin d) ↦ x i₁)
    (by fun_prop) (by fun_prop)
  have h2 : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀) ∘
      (levyProcess B i₀ i₁ 1 - levyProcess B i₀ i₁ 0) = fun ω ↦ B 1 ω i₀ := by
    ext ω
    have := levyProcess_sub_apply (B := B) (i₀ := i₀) (i₁ := i₁) 0 1 ω i₀
    simpa [hi, hB0] using this
  have h3 : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₁) ∘
      (levyProcess B i₀ i₁ 2 - levyProcess B i₀ i₁ 1) = fun ω ↦ B 1 ω i₀ := by
    ext ω
    have := levyProcess_sub_apply (B := B) (i₀ := i₀) (i₁ := i₁) 1 2 ω i₁
    have h12 : min (1 : ℝ) 2 = 1 := by norm_num
    have h21 : min (2 : ℝ) 1 = 1 := by norm_num
    refine this.trans ?_
    simp only [levyCoeffTwo, NNReal.coe_one, NNReal.coe_ofNat, h12, h21, min_self, ite_true]
    ring
  rw [h2, h3] at h1
  have hL : MemLp (fun ω ↦ B 1 ω i₀) 2 P :=
    ((hB.isBrownianReal i₀).isGaussianProcess.hasGaussianLaw_eval 1).memLp_two
  have h4 := h1.covariance_eq_zero hL hL
  rw [covariance_coord_of_isBrownianVec hB] at h4
  simp at h4

/-- [kallenberg2021], Theorem 14.4, counterexample: in every dimension `d ≥ 2` there is a continuous
Gaussian process that starts at `0`, whose increments `X t - X s` have law `N(0, (t - s) I)`, as for
a Brownian motion, and are not independent. -/
theorem exists_isGaussianProcess_not_hasIndepIncrements {d : ℕ} (hd : 2 ≤ d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (X t)) ∧ (∀ ω, X 0 ω = 0) ∧
        (∀ ω, Continuous fun t ↦ X t ω) ∧ IsGaussianProcess X P ∧
        (∀ s t : ℝ≥0, s < t → HasLaw (fun ω ↦ X t ω - X s ω)
          (multivariateGaussian 0 (((t : ℝ) - s) • (1 : Matrix (Fin d) (Fin d) ℝ))) P) ∧
        ¬ HasIndepIncrements X P := by
  obtain ⟨Ω, mΩ, P, B, hP, hBm, hB0, hBc, hB⟩ := exists_isBrownianVec_continuous d
  have hG : IsGaussianProcess B P := (hasIndepIncrements_of_isBrownianVec hB).isGaussianProcess
    (fun t ↦ (hasLaw_of_isBrownianVec hB t).hasGaussianLaw) (ae_of_all _ hB0)
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁]
  refine ⟨Ω, mΩ, P, levyProcess B i₀ i₁, hP, fun t ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_,
    isGaussianProcess_levyProcess hG, hasLaw_levyProcess_sub hB hG hi,
    not_hasIndepIncrements_levyProcess hB hB0 hi⟩
  · have h1 := hBm t
    have h2 := hBm 1
    have h3 := hBm 2
    unfold levyProcess levyCoeffOne levyCoeffTwo
    fun_prop
  · simp [levyProcess, hB0]
  · have := hBc ω
    unfold levyProcess
    fun_prop

/-- [kallenberg2021], Theorem 14.4: the reading without the condition on the covariances does not
hold. -/
theorem not_hasIndepIncrementsIffIncrementLawsWithoutCrossCovariance :
    ¬ HasIndepIncrementsIffIncrementLawsWithoutCrossCovariance := by
  intro h
  obtain ⟨Ω, mΩ, P, X, hP, hXm, hX0, hXc, hG, hlaw, hnot⟩ :=
    exists_isGaussianProcess_not_hasIndepIncrements (d := 2) le_rfl
  refine hnot ((h 2 Ω mΩ P X hP hXm hX0 hXc).2 ⟨hG, fun _ ↦ 0,
    fun t ↦ (t : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), continuous_const, by fun_prop,
    fun s t hst ↦ ?_, fun s t hst ↦ ?_⟩)
  · rw [← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
  · rw [← sub_smul, sub_zero]
    exact hlaw s t hst

end Counterexample

end Kallenberg.Internal.Brownian
