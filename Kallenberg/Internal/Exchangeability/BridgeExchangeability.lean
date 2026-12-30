/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Exchangeability.BridgePaths
import Kallenberg.Internal.Brownian.GaussianIndependentIncrements

/-! # Auxiliary results: a Brownian bridge is exchangeable, not rotatable

* `isExchangeableProcess_and_not_isRotatableProcess_of_isBrownianBridgeReal`: the increments of a
  Brownian bridge over disjoint intervals of the same length are a Gaussian vector, with a
  covariance matrix that is invariant under the permutations. A rotation of the two increments over
  the halves of `[0, 1]` gives their sum `0`, which does not have the law of an increment. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

/-! ### Continuity in probability -/

/-- The variance of the increment `B s - B t` of a Brownian bridge is at most the length
`dist s t` of the interval between `s` and `t`. -/
private lemma variance_sub_le_dist_of_isBrownianBridgeReal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P) (s t : I) :
    Var[fun ω ↦ B s ω - B t ω; P] ≤ dist s t := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h2 : ∀ u : I, MemLp (B u) 2 P := memLp_two_of_isBrownianBridgeReal hB
  rw [variance_fun_sub (h2 s) (h2 t), ← covariance_self (h2 s).aemeasurable,
    ← covariance_self (h2 t).aemeasurable]
  rw [hB.covariance_eval s s, hB.covariance_eval s t, hB.covariance_eval t t]
  simp only [min_self]
  rcases le_total s t with hle | hle
  · have hle' : (s : ℝ) ≤ (t : ℝ) := by exact hle
    rw [min_eq_left hle', Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hle')]
    nlinarith [sq_nonneg ((t : ℝ) - s)]
  · have hle' : (t : ℝ) ≤ (s : ℝ) := by exact hle
    rw [min_eq_right hle', Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle')]
    nlinarith [sq_nonneg ((s : ℝ) - t)]

/-- A Brownian bridge on `[0, 1]` is continuous in probability. -/
private lemma isContinuousInProbability_of_isBrownianBridgeReal {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P) :
    IsContinuousInProbability B P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h2 : ∀ u : I, MemLp (B u) 2 P := memLp_two_of_isBrownianBridgeReal hB
  rw [IsContinuousInProbability]
  intro t
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hε2pos : 0 < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
  have hε2ne : ENNReal.ofReal (ε ^ 2) ≠ 0 := hε2pos.ne'
  have hε2top : ENNReal.ofReal (ε ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  have hupper :
      Tendsto (fun s : I ↦ ENNReal.ofReal (dist s t) * (ENNReal.ofReal (ε ^ 2))⁻¹) (𝓝 t) (𝓝 0) := by
    have hdist : Tendsto (fun s : I ↦ dist s t) (𝓝 t) (𝓝 0) := by
      have hc : Continuous fun s : I ↦ dist s t := continuous_id.dist continuous_const
      simpa [dist_self] using hc.tendsto t
    have hof : Tendsto (fun s : I ↦ ENNReal.ofReal (dist s t)) (𝓝 t) (𝓝 0) := by
      have hcomp := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hdist
      simpa [Function.comp_def] using hcomp
    have hc_ne_top : (ENNReal.ofReal (ε ^ 2))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hε2ne
    have h := ENNReal.Tendsto.mul_const hof (Or.inr hc_ne_top)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ => zero_le) ?_
  intro s
  have hX : MemLp (fun ω ↦ B s ω - B t ω) 2 P := (h2 s).sub (h2 t)
  have hint : ∫ ω, (B s ω - B t ω) ∂P = 0 := by
    rw [integral_sub ((h2 s).integrable (by simp)) ((h2 t).integrable (by simp)),
      hB.integral_eval s, hB.integral_eval t, sub_zero]
  have hvar : Var[fun ω ↦ B s ω - B t ω; P] = ∫ ω, (B s ω - B t ω) ^ 2 ∂P :=
    variance_of_integral_eq_zero hX.aemeasurable hint
  have hsq_int : Integrable (fun ω ↦ (B s ω - B t ω) ^ 2) P := hX.integrable_sq
  have hae : AEMeasurable (fun ω ↦ ENNReal.ofReal ((B s ω - B t ω) ^ 2)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hX.aemeasurable.pow_const 2)
  have hMarkov : P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((B s ω - B t ω) ^ 2)}
      ≤ (∫⁻ ω, ENNReal.ofReal ((B s ω - B t ω) ^ 2) ∂P) / ENNReal.ofReal (ε ^ 2) :=
    meas_ge_le_lintegral_div hae hε2ne hε2top
  have hlin : ∫⁻ ω, ENNReal.ofReal ((B s ω - B t ω) ^ 2) ∂P
      = ENNReal.ofReal (Var[fun ω ↦ B s ω - B t ω; P]) := by
    rw [hvar, ← ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ => sq_nonneg _)]
  have hsub : {ω | ε ≤ dist (B s ω) (B t ω)}
      ⊆ {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((B s ω - B t ω) ^ 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
    have h1 : ε ≤ |B s ω - B t ω| := by simpa [Real.dist_eq] using hω
    have : ε ^ 2 ≤ |B s ω - B t ω| ^ 2 := by nlinarith [h1, hε.le, abs_nonneg (B s ω - B t ω)]
    simpa [sq_abs] using this
  refine (measure_mono hsub).trans (hMarkov.trans ?_)
  rw [hlin, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (variance_sub_le_dist_of_isBrownianBridgeReal hB s t))
    zero_le

/-- Two disjoint intervals `(a, b]` and `(c, d]` with `a < b` and `c < d` are ordered: either
`b ≤ c` or `d ≤ a`. -/
private lemma le_or_le_of_disjoint_Ioc {α : Type*} [LinearOrder α] {a b c d : α}
    (hab : a < b) (hcd : c < d) (hdisj : Disjoint (Set.Ioc a b) (Set.Ioc c d)) :
    b ≤ c ∨ d ≤ a := by
  rw [Set.Ioc_disjoint_Ioc] at hdisj
  rcases le_total a c with hac | hca
  · rw [max_eq_right hac] at hdisj
    rcases le_total b d with hbd | hdb
    · left; rwa [min_eq_left hbd] at hdisj
    · rw [min_eq_right hdb] at hdisj
      exact absurd hdisj (not_le.mpr hcd)
  · rw [max_eq_left hca] at hdisj
    rcases le_total b d with hbd | hdb
    · rw [min_eq_left hbd] at hdisj
      exact absurd hdisj (not_le.mpr hab)
    · right; rwa [min_eq_right hdb] at hdisj

/-- The covariance of the increments of a Brownian bridge over disjoint intervals of equal length
`h`: it is `h - h²` on the diagonal and `-h²` off the diagonal. -/
private lemma covariance_increments_brownianBridge {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P)
    {n : ℕ} {s t : Fin n → I} {h : ℝ} (hst : IsDisjointEqualLength s t h) (i j : Fin n) :
    cov[fun ω ↦ B (t i) ω - B (s i) ω, fun ω ↦ B (t j) ω - B (s j) ω; P]
      = h * (if i = j then 1 else 0) - h ^ 2 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h2 : ∀ u : I, MemLp (B u) 2 P := memLp_two_of_isBrownianBridgeReal hB
  by_cases hh : h = 0
  · subst h
    have hst_eq : ∀ k, s k = t k := fun k => by
      have hd := hst.dist_eq k
      simp only [dist_eq_zero] at hd
      exact hd
    have hzero : ∀ k, (fun ω ↦ B (t k) ω - B (s k) ω) = fun _ => (0 : ℝ) := fun k => by
      funext ω
      rw [← hst_eq k, sub_self]
    rw [hzero i, hzero j]
    simp
  · have hab : (s i : ℝ) ≤ (t i : ℝ) := by exact hst.le i
    have hcd : (s j : ℝ) ≤ (t j : ℝ) := by exact hst.le j
    have hdist_i : (t i : ℝ) - (s i : ℝ) = h := by
      rw [← hst.dist_eq i, Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hab)]
    have hdist_j : (t j : ℝ) - (s j : ℝ) = h := by
      rw [← hst.dist_eq j, Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hcd)]
    rw [covariance_fun_sub_fun_sub (h2 (t i)) (h2 (s i)) (h2 (t j)) (h2 (s j))]
    rw [hB.covariance_eval (t i) (t j), hB.covariance_eval (t i) (s j),
      hB.covariance_eval (s i) (t j), hB.covariance_eval (s i) (s j)]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      simp only [min_self, min_eq_right hab, min_eq_left hab]
      nlinarith [hdist_i]
    · rw [ite_eq_right hij]
      have hlt_i : s i < t i := lt_of_le_of_ne (hst.le i) fun heq => hh (by
        rw [← hst.dist_eq i, heq, dist_self])
      have hlt_j : s j < t j := lt_of_le_of_ne (hst.le j) fun heq => hh (by
        rw [← hst.dist_eq j, heq, dist_self])
      have horder : t i ≤ s j ∨ t j ≤ s i :=
        le_or_le_of_disjoint_Ioc hlt_i hlt_j (hst.pairwise_disjoint hij)
      rcases horder with horder | horder
      · have hb_le_c : (t i : ℝ) ≤ (s j : ℝ) := by exact horder
        have ha_le_d : (s i : ℝ) ≤ (t j : ℝ) := by exact le_trans hab (le_trans hb_le_c hcd)
        have ha_le_c : (s i : ℝ) ≤ (s j : ℝ) := by exact le_trans hab hb_le_c
        have hb_le_d : (t i : ℝ) ≤ (t j : ℝ) := by exact le_trans hb_le_c hcd
        rw [min_eq_left hb_le_d, min_eq_left hb_le_c, min_eq_left ha_le_d, min_eq_left ha_le_c]
        nlinarith [hdist_i, hdist_j]
      · have hd_le_a : (t j : ℝ) ≤ (s i : ℝ) := by exact horder
        have hd_le_b : (t j : ℝ) ≤ (t i : ℝ) := by exact le_trans hd_le_a hab
        have hc_le_b : (s j : ℝ) ≤ (t i : ℝ) := by exact le_trans hcd hd_le_b
        have hc_le_a : (s j : ℝ) ≤ (s i : ℝ) := by exact le_trans hcd hd_le_a
        rw [min_eq_right hd_le_b, min_eq_right hc_le_b, min_eq_right hd_le_a, min_eq_right hc_le_a]
        nlinarith [hdist_i, hdist_j]

/-- The increments of a Brownian bridge over finitely many intervals form a Gaussian vector. -/
private lemma hasGaussianLaw_increments_brownianBridge {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P)
    {n : ℕ} {s t : Fin n → I} (u : Fin n → Fin n) :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ B (t (u i)) ω - B (s (u i)) ω)) P := by
  classical
  have hG := hB.isGaussianProcess
  let F : Finset I := Finset.univ.image s ∪ Finset.univ.image t
  let L : ((i : F) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin n =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ)
          ⟨t (u i), Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ (u i)))⟩) -
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ)
          ⟨s (u i), Finset.mem_union_left _ (Finset.mem_image_of_mem s (Finset.mem_univ (u i)))⟩))
  have hL : ∀ ω, L (F.restrict (B · ω)) =
      WithLp.toLp 2 (fun i ↦ B (t (u i)) ω - B (s (u i)) ω) := by
    intro ω
    simp [L]
  have h := (hG.hasGaussianLaw F).map L
  convert h using 1
  funext ω
  exact hL ω

/-- The mean of the Gaussian vector of increments of a Brownian bridge is zero. -/
private lemma integral_toLp_increments_brownianBridge {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P)
    {n : ℕ} {s t : Fin n → I} (u : Fin n → Fin n) :
    ∫ ω, WithLp.toLp 2 (fun i ↦ B (t (u i)) ω - B (s (u i)) ω) ∂P = 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h2 : ∀ v : I, MemLp (B v) 2 P := memLp_two_of_isBrownianBridgeReal hB
  have hZ := hasGaussianLaw_increments_brownianBridge hB (s := s) (t := t) u
  ext i
  change (∫ ω, WithLp.toLp 2 (fun j ↦ B (t (u j)) ω - B (s (u j)) ω) ∂P) i = 0
  rw [eval_integral_piLp (fun j => (hZ.memLp_two.eval_piLp j).integrable (by simp))]
  change ∫ ω, (B (t (u i)) ω - B (s (u i)) ω) ∂P = 0
  rw [integral_sub ((h2 _).integrable (by simp)) ((h2 _).integrable (by simp)),
    hB.integral_eval, hB.integral_eval, sub_zero]

/-- A Brownian bridge has exchangeable increments. -/
private lemma hasExchangeableIncrements_of_isBrownianBridgeReal {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P) :
    HasExchangeableIncrements B P := by
  intro n s t h hst
  classical
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let Δ : Fin n → Ω → ℝ := fun i ω ↦ B (t i) ω - B (s i) ω
  let S : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ h * (if i = j then 1 else 0) - h ^ 2
  have hLaw (π : Equiv.Perm (Fin n)) :
      HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ Δ (π i) ω))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S) P := by
    have hZ := hasGaussianLaw_increments_brownianBridge hB (s := s) (t := t) π
    have hm := integral_toLp_increments_brownianBridge hB (s := s) (t := t) π
    have hcov : ∀ i j, cov[fun ω ↦ (WithLp.toLp 2 (fun k ↦ Δ (π k) ω)) i,
        fun ω ↦ (WithLp.toLp 2 (fun k ↦ Δ (π k) ω)) j; P] = S i j := by
      intro i j
      change cov[fun ω ↦ Δ (π i) ω, fun ω ↦ Δ (π j) ω; P] = S i j
      rw [show (fun ω ↦ Δ (π i) ω) = fun ω ↦ B (t (π i)) ω - B (s (π i)) ω from rfl,
        show (fun ω ↦ Δ (π j) ω) = fun ω ↦ B (t (π j)) ω - B (s (π j)) ω from rfl]
      rw [covariance_increments_brownianBridge hB hst (π i) (π j)]
      simp only [S]
      have hiff : (π i = π j) ↔ (i = j) := π.injective.eq_iff
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left (hiff.mpr hij)]
      · rw [ite_eq_right hij, ite_eq_right (fun h => hij (hiff.mp h))]
    exact Kallenberg.Internal.Brownian.hasLaw_multivariateGaussian_of_covariance hZ hm hcov
  intro f hf g hg
  rcases hf with ⟨π, rfl⟩
  rcases hg with ⟨σ, rfl⟩
  have hId : IdentDistrib (fun ω ↦ WithLp.toLp 2 (fun i ↦ Δ (π i) ω))
      (fun ω ↦ WithLp.toLp 2 (fun i ↦ Δ (σ i) ω)) P P :=
    (hLaw π).identDistrib (hLaw σ)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap
  have he : Measurable e := e.continuous.measurable
  have hcomp := hId.comp he
  convert hcomp using 1
  · funext ω i
    rfl
  · funext ω i
    rfl

/-- A Brownian bridge on `[0, 1]` is not rotatable. -/
private lemma not_rotatable_of_isBrownianBridgeReal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P) : ¬ IsRotatableProcess B P := by
  intro hRot
  classical
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h2 : ∀ v : I, MemLp (B v) 2 P := memLp_two_of_isBrownianBridgeReal hB
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let s2 : Fin 2 → I := ![0, half]
  let t2 : Fin 2 → I := ![half, 1]
  have hst2 : IsDisjointEqualLength s2 t2 (1 / 2) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · change (0 : ℝ) ≤ (1 / 2 : ℝ)
        norm_num
      · change (1 / 2 : ℝ) ≤ (1 : ℝ)
        norm_num
    · intro i
      fin_cases i
      · norm_num [s2, t2, half, Subtype.dist_eq, Real.dist_eq]
      · norm_num [s2, t2, half, Subtype.dist_eq, Real.dist_eq]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Set.Ioc_disjoint_Ioc_of_le (a := (0 : I)) (b := half) (c := half) (d := 1) le_rfl
      · exact (Set.Ioc_disjoint_Ioc_of_le (a := (0 : I)) (b := half) (c := half) (d := 1) le_rfl).symm
      · exact absurd rfl hij
  let Δ0 : Fin 2 → Ω → ℝ := fun i ω ↦ B (t2 i) ω - B (s2 i) ω
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc : c ^ 2 = 1 / 2 := by
    unfold c
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let Umat : Matrix (Fin 2) (Fin 2) ℝ := !![c, c; c, -c]
  have hUmat : Umat * Matrix.transpose Umat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Umat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
      nlinarith [hc]
  let U : Matrix.orthogonalGroup (Fin 2) ℝ :=
    ⟨Umat, (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mpr hUmat⟩
  have hRotInc := hRot.hasRotatableIncrements 2 s2 t2 (1 / 2) hst2
  have hId := hRotInc 2 (Function.Embedding.refl (Fin 2)) U
  have hsum : ∀ᵐ ω ∂P, Δ0 0 ω + Δ0 1 ω = 0 := by
    filter_upwards [ae_apply_zero_of_isBrownianBridgeReal hB, ae_apply_one_of_isBrownianBridgeReal hB] with ω h0 h1
    dsimp [Δ0, s2, t2]
    rw [h0, h1]
    ring
  have hY0 : ∀ᵐ ω ∂P, (∑ j : Fin 2, Umat 0 j • Δ0 j ω) = 0 := by
    filter_upwards [hsum] with ω hω
    simp [Umat, Fin.sum_univ_two]
    rw [← mul_add, hω, mul_zero]
  have hY0' : ∀ᵐ ω ∂P, (fun i ↦ ∑ j : Fin 2, (U : Matrix (Fin 2) (Fin 2) ℝ) i j • Δ0 j ω) 0 = 0 := by
    filter_upwards [hY0] with ω hω
    simpa [U, Umat] using hω
  have hId0 : IdentDistrib (fun ω ↦ (fun i ↦ ∑ j : Fin 2, (U : Matrix (Fin 2) (Fin 2) ℝ) i j • Δ0 j ω) 0)
      (fun ω ↦ (fun i ↦ Δ0 i ω) 0) P P :=
    hId.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).continuous.measurable
  have hΔ0 : ∀ᵐ ω ∂P, Δ0 0 ω = 0 := by
    filter_upwards [hId0.ae_mem_snd (MeasurableSet.singleton (0 : ℝ)) hY0'] with ω hω
    simpa using hω
  have hvar : Var[fun ω ↦ Δ0 0 ω; P] = 1 / 4 := by
    have hX : MemLp (fun ω ↦ Δ0 0 ω) 2 P := (h2 (t2 0)).sub (h2 (s2 0))
    rw [← covariance_self hX.aemeasurable]
    change cov[fun ω ↦ B (t2 0) ω - B (s2 0) ω, fun ω ↦ B (t2 0) ω - B (s2 0) ω; P] = 1 / 4
    rw [covariance_fun_sub_fun_sub (h2 (t2 0)) (h2 (s2 0)) (h2 (t2 0)) (h2 (s2 0))]
    rw [hB.covariance_eval (t2 0) (t2 0), hB.covariance_eval (t2 0) (s2 0),
      hB.covariance_eval (s2 0) (t2 0), hB.covariance_eval (s2 0) (s2 0)]
    simp [s2, t2, half]
    norm_num
  have hvar0 : Var[fun ω ↦ Δ0 0 ω; P] = 0 := by
    rw [variance_congr (Y := fun _ => (0 : ℝ)) hΔ0]
    change Var[(0 : Ω → ℝ); P] = 0
    exact variance_zero P
  linarith

/-- Check of the difference between exchangeable and rotatable processes: a Brownian bridge on
`[0, 1]` is exchangeable, and not rotatable. -/
theorem isExchangeableProcess_and_not_isRotatableProcess_of_isBrownianBridgeReal {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P) :
    IsExchangeableProcess B P ∧ ¬ IsRotatableProcess B P :=
  ⟨⟨ae_apply_zero_of_isBrownianBridgeReal hB, isContinuousInProbability_of_isBrownianBridgeReal hB,
    hasExchangeableIncrements_of_isBrownianBridgeReal hB⟩, not_rotatable_of_isBrownianBridgeReal hB⟩

end Kallenberg.Internal.Exchangeability
