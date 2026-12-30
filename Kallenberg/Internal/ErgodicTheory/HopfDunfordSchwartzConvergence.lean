/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsContractions
public import Kallenberg.Internal.ErgodicTheory.LpOperatorAction
public import Kallenberg.Internal.ErgodicTheory.MaximalFunctionLpBounds
public import Kallenberg.Internal.ErgodicTheory.MaximalFunctionSupremumBound
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # Auxiliary results

[kallenberg2021], 26.2: the operator ergodic theorem of Hopf, Dunford and Schwartz.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.OperatorErgodicTheorem`.

* `ae_tendsto_of_forall_exists_measure_le`: a criterion for almost everywhere convergence.
* `isClosed_setOf_exists_map_eq_self_ae_tendsto_birkhoffAverage`: the set of the `f` in `L^p`,
  `p < ∞`, for which the theorem holds is closed. This is where the maximum inequality is used.
* `exists_map_eq_self_ae_tendsto_birkhoffAverage_two`: the theorem on `L²`. It holds for fixed
  points and for `g - U g`, whose sums are dense by the mean ergodic theorem.
* `exists_map_eq_self_ae_tendsto_birkhoffAverage_of_onL1`: the theorem on `L¹`, which holds on
  `L¹ ∩ L²`, a dense subset. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S}

/-! ### A criterion for almost everywhere convergence -/

/-- If for all `ε, δ > 0` there is a set `E` with `μ E ≤ δ`, such that for almost every `s` outside
`E` one has `|x_n(s) - y(s)| ≤ ε` for all large `n`, then `x_n → y` almost everywhere. No
measurability is needed. -/
theorem ae_tendsto_of_forall_exists_measure_le {x : ℕ → S → ℝ} {y : S → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ E : Set S, μ E ≤ δ ∧ ∀ᵐ s ∂μ, s ∉ E → ∀ᶠ n in atTop, |x n s - y s| ≤ ε) :
    ∀ᵐ s ∂μ, Tendsto (fun n ↦ x n s) atTop (𝓝 (y s)) := by
  have key : ∀ k : ℕ, ∀ᵐ s ∂μ, ∀ᶠ n in atTop, |x n s - y s| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    rw [ae_iff]
    by_contra hne
    obtain ⟨δ, hδ0, hδ⟩ := exists_between (pos_iff_ne_zero.2 hne)
    obtain ⟨E, hE, hEs⟩ := h (1 / ((k : ℝ) + 1)) (by positivity) δ hδ0
    refine (hδ.trans_le (le_trans (measure_mono_ae ?_) hE)).false
    filter_upwards [hEs] with s hs hsN
    by_contra hsE
    exact hsN (hs hsE)
  filter_upwards [ae_all_iff.2 key] with s hs
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hs k] with n hn
  rw [Real.dist_eq]
  exact hn.trans_lt hk

section Lp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}

/-! ### The averages of a contraction -/

private lemma norm_iterate_le (hU : ∀ f, ‖U f‖ ≤ ‖f‖) (f : Lp ℝ p μ) (n : ℕ) : ‖U^[n] f‖ ≤ ‖f‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hU _).trans ih

private lemma norm_birkhoffAverage_le (hU : ∀ f, ‖U f‖ ≤ ‖f‖) (f : Lp ℝ p μ) (n : ℕ) :
    ‖birkhoffAverage ℝ U id n f‖ ≤ ‖f‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum : ‖birkhoffSum U id n f‖ ≤ n * ‖f‖ := by
    calc ‖birkhoffSum U id n f‖ ≤ ∑ k ∈ Finset.range n, ‖U^[k] f‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range n, ‖f‖ := Finset.sum_le_sum fun k _ ↦ norm_iterate_le hU f k
      _ = n * ‖f‖ := by simp
  rw [birkhoffAverage, norm_smul, norm_inv, Real.norm_of_nonneg hn0.le, inv_mul_le_iff₀ hn0]
  exact hsum

private lemma birkhoffAverage_id_sub (f g : Lp ℝ p μ) (n : ℕ) :
    birkhoffAverage ℝ U id n (f - g) = birkhoffAverage ℝ U id n f - birkhoffAverage ℝ U id n g := by
  rw [birkhoffAverage, birkhoffSum_sub, smul_sub, birkhoffAverage, birkhoffAverage]

private lemma birkhoffAverage_id_add (f g : Lp ℝ p μ) (n : ℕ) :
    birkhoffAverage ℝ U id n (f + g) = birkhoffAverage ℝ U id n f + birkhoffAverage ℝ U id n g := by
  rw [birkhoffAverage, birkhoffSum_add, smul_add, birkhoffAverage, birkhoffAverage]

/-- Fatou's lemma for the averages of a contraction. -/
private lemma norm_le_of_ae_tendsto_birkhoffAverage (hU : ∀ f, ‖U f‖ ≤ ‖f‖) (f g : Lp ℝ p μ)
    (h : ∀ᵐ s ∂μ, Tendsto (fun n : ℕ ↦ (birkhoffAverage ℝ U id n f : Lp ℝ p μ) s) atTop (𝓝 (g s))) : ‖g‖ ≤ ‖f‖ := by
  rw [← enorm_le_iff_norm_le, Lp.enorm_def, Lp.enorm_def]
  refine Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n ↦ ?_) (fun n ↦ Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable g) h
  rw [← Lp.enorm_def, ← Lp.enorm_def, enorm_le_iff_norm_le]
  exact norm_birkhoffAverage_le hU f n

private lemma lintegral_enorm_rpow_eq (hp0 : p ≠ 0) (hp : p ≠ ∞) (f : Lp ℝ p μ) :
    ∫⁻ s, ‖f s‖ₑ ^ p.toReal ∂μ = ‖f‖ₑ ^ p.toReal := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp (Lp.aestronglyMeasurable f), one_div,
    ENNReal.rpow_inv_rpow (ENNReal.toReal_pos hp0 hp).ne']

/-! ### The set of convergence is closed -/

variable {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- A step of [kallenberg2021], Theorem 26.2, on `L^p` with `p < ∞`: the set of the `f` in `L^p`
such that `A_n f` converges almost everywhere to a fixed point of the operator in `L^p` is closed.
-/
theorem isClosed_setOf_exists_map_eq_self_ae_tendsto_birkhoffAverage (hT : IsPositiveL1LinftyContractionOnL1 T) (hp : p ≠ ∞)
    (hU : IsLpVersion T U) :
    IsClosed {f : Lp ℝ p μ | ∃ Af : Lp ℝ p μ, U Af = Af ∧
      ∀ᵐ s ∂μ, Tendsto (fun n : ℕ ↦ (birkhoffAverage ℝ U id n f : Lp ℝ p μ) s) atTop (𝓝 (Af s))} := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hUc : IsPositiveLpContraction U := IsLpVersion.isPositiveLpContraction hU hT hp
  refine isClosed_of_closure_subset fun f hf ↦ ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hf
  choose Au hfix hconv using hu
  have hdist : ∀ i j, ‖Au i - Au j‖ ≤ ‖u i - u j‖ := by
    intro i j
    refine norm_le_of_ae_tendsto_birkhoffAverage hUc.norm_le _ _ ?_
    filter_upwards [hconv i, hconv j, Lp.coeFn_sub (Au i) (Au j),
      ae_all_iff.2 fun n : ℕ ↦ Lp.coeFn_sub (birkhoffAverage ℝ U id n (u i)) (birkhoffAverage ℝ U id n (u j))]
      with s hi hj hA hn
    simp only [birkhoffAverage_id_sub, hn, hA, Pi.sub_apply]
    exact hi.sub hj
  have hcau : CauchySeq Au := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact hdist m n
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨w, tendsto_nhds_unique ((U.continuous.tendsto w).comp hw) (by simpa [Function.comp_def, hfix] using hw),
    ae_tendsto_of_forall_exists_measure_le fun ε hε δ hδ ↦ ?_⟩
  have hr : 0 < ε / 6 := by positivity
  have hrp : ENNReal.ofReal ((ε / 6) ^ p.toReal) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hmax : Tendsto (fun j ↦ μ {s | ((2 * (ε / 6) : ℝ) : EReal) < maximalAverage U |f - u j| s}) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j ↦ ‖f - u j‖ₑ ^ p.toReal / ENNReal.ofReal ((ε / 6) ^ p.toReal)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j ↦ ‖f - u j‖ₑ) atTop (𝓝 0) := by
        have h2 : Tendsto (fun j ↦ f - u j) atTop (𝓝 0) := by simpa using hlim.const_sub f
        simpa using h2.enorm
      have h3 : Tendsto (fun j ↦ ‖f - u j‖ₑ ^ p.toReal) atTop (𝓝 0) := by
        simpa [ENNReal.zero_rpow_of_pos hq0] using h1.ennrpow_const p.toReal
      simpa using ENNReal.Tendsto.div_const h3 (Or.inr hrp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le) fun j ↦ ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hrp) (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← lintegral_enorm_rpow_eq hp0 hp]
    exact IsLpVersion.ofReal_rpow_mul_measure_maximalAverage_abs_gt_le hU hT hp (f - u j) hr
  have hmeas : Tendsto (fun j ↦ μ {s | ENNReal.ofReal (ε / 3) ≤ edist (Au j s) (w s)}) atTop (𝓝 0) :=
    tendstoInMeasure_of_tendsto_Lp hw _ (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨j, hj1, hj2⟩ := ((ENNReal.tendsto_nhds_zero.1 hmax (δ / 2) (ENNReal.half_pos hδ.ne')).and
    (ENNReal.tendsto_nhds_zero.1 hmeas (δ / 2) (ENNReal.half_pos hδ.ne'))).exists
  refine ⟨_, (measure_union_le _ _).trans ((add_le_add hj1 hj2).trans_eq (ENNReal.add_halves δ)), ?_⟩
  filter_upwards [ae_abs_birkhoffAverage_le hUc (f - u j), hconv j,
    ae_all_iff.2 fun n : ℕ ↦ Lp.coeFn_sub (birkhoffAverage ℝ U id n f) (birkhoffAverage ℝ U id n (u j))] with s h1 h2 h3 hs
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hs
  obtain ⟨hs1, hs2⟩ := hs
  have hs2' : |Au j s - w s| ≤ ε / 3 := by
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity), Real.dist_eq] at hs2
    exact hs2.le
  filter_upwards [Metric.tendsto_nhds.1 h2 (ε / 3) (by positivity), eventually_ge_atTop 1] with n hn hn1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  have hA : |(birkhoffAverage ℝ U id (m + 1) f : Lp ℝ p μ) s - (birkhoffAverage ℝ U id (m + 1) (u j) : Lp ℝ p μ) s| ≤
      ε / 3 := by
    have h4 := h1 (m + 1)
    rw [birkhoffAverage_id_sub, h3 (m + 1), Pi.sub_apply] at h4
    have h5 : (((birkhoffAverage ℝ U id (m + 1) |f - u j| : Lp ℝ p μ) s : ℝ) : EReal) ≤ ((2 * (ε / 6) : ℝ) : EReal) :=
      (le_iSup (fun n : ℕ ↦ (((birkhoffAverage ℝ U id (n + 1) |f - u j| : Lp ℝ p μ) s : ℝ) : EReal)) m).trans hs1
    have h6 := EReal.coe_le_coe_iff.1 h5
    linarith
  rw [Real.dist_eq] at hn
  rw [abs_le] at hA hs2' ⊢
  rw [abs_lt] at hn
  constructor <;> linarith [hA.1, hA.2, hs2'.1, hs2'.2, hn.1, hn.2]

end Lp

/-! ### The theorem on `L²` -/

section L2

variable {U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

private lemma ae_tendsto_zero_of_tsum_enorm_sq_ne_top {h : ℕ → Lp ℝ 2 μ} (hh : ∑' n, ‖h n‖ₑ ^ 2 ≠ ∞) :
    ∀ᵐ s ∂μ, Tendsto (fun n ↦ h n s) atTop (𝓝 0) := by
  have hmeas : ∀ n, AEMeasurable (fun s ↦ ‖h n s‖ₑ ^ 2) μ := fun n ↦ (Lp.aestronglyMeasurable (h n)).enorm.pow_const 2
  have hint : ∫⁻ s, ∑' n, ‖h n s‖ₑ ^ 2 ∂μ ≠ ∞ := by
    rw [lintegral_tsum hmeas]
    convert hh using 3 with n
    simpa using lintegral_enorm_rpow_eq two_ne_zero ENNReal.ofNat_ne_top (h n)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hint] with s hs
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs.ne
  have h2 : Tendsto (fun n ↦ (‖h n s‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) atTop (𝓝 0) := by
    simpa using h1.ennrpow_const (2⁻¹ : ℝ)
  have h3 : ∀ n, (‖h n s‖ₑ ^ 2) ^ (2⁻¹ : ℝ) = ‖h n s‖ₑ := fun n ↦ by
    rw [← ENNReal.rpow_two, ENNReal.rpow_rpow_inv two_ne_zero]
  simp only [h3] at h2
  exact tendsto_zero_iff_enorm_tendsto_zero.2 h2

/-- For a contraction `U` of `L²`, the averages of `g - U g` converge to `0` almost everywhere:
their squared norms are summable. -/
private lemma ae_tendsto_birkhoffAverage_sub_map (hU : ∀ f, ‖U f‖ ≤ ‖f‖) (g : Lp ℝ 2 μ) :
    ∀ᵐ s ∂μ, Tendsto (fun n : ℕ ↦ (birkhoffAverage ℝ U id n (g - U g) : Lp ℝ 2 μ) s) atTop (𝓝 0) := by
  refine ae_tendsto_zero_of_tsum_enorm_sq_ne_top ?_
  have hle : ∀ n : ℕ, ‖birkhoffAverage ℝ U id n (g - U g)‖ ≤ (n : ℝ)⁻¹ * (2 * ‖g‖) := by
    intro n
    rw [birkhoffAverage_id_sub, ← norm_neg, neg_sub, birkhoffAverage_apply_sub_birkhoffAverage, norm_smul, norm_inv,
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := norm_sub_le (U^[n] g) g
    have h2 := norm_iterate_le hU g n
    simp only [id_eq]
    linarith
  have hsum : Summable fun n : ℕ ↦ ((n : ℝ)⁻¹ * (2 * ‖g‖)) ^ 2 := by
    simp only [mul_pow, inv_pow]
    exact (Real.summable_nat_pow_inv.2 one_lt_two).mul_right _
  refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n ↦ ?_)
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hle n) 2)

/-- The difference `f - A_m f` has the form `g - U g`. -/
private lemma exists_sub_birkhoffAverage_eq (f : Lp ℝ 2 μ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ g : Lp ℝ 2 μ, f - birkhoffAverage ℝ U id m f = g - U g := by
  have hiter : ∀ j : ℕ, f - U^[j] f ∈ LinearMap.range ((1 - U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : f - U^[j + 1] f = (f - U^[j] f) + (U^[j] f - U (U^[j] f)) := by
        rw [Function.iterate_succ_apply']
        abel
      rw [h1]
      exact add_mem ih ⟨U^[j] f, by simp⟩
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  have heq : f - birkhoffAverage ℝ U id m f = (m : ℝ)⁻¹ • ∑ j ∈ Finset.range m, (f - U^[j] f) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hm0]
    rfl
  have hmem := Submodule.smul_mem _ (m : ℝ)⁻¹ (Submodule.sum_mem _ fun j (_ : j ∈ Finset.range m) ↦ hiter j)
  rw [← heq] at hmem
  obtain ⟨g, hg⟩ := hmem
  exact ⟨g, by rw [← hg]; simp⟩

/-- Step for [kallenberg2021], Theorem 26.2, on `L²`: if `U` is the action on `L²` of an operator
that satisfies the condition on `L¹` alone, then for every `f` in `L²` the averages `A_n f` converge
almost everywhere to a fixed point of `U` in `L²`. -/
theorem exists_map_eq_self_ae_tendsto_birkhoffAverage_two {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ} (hT : IsPositiveL1LinftyContractionOnL1 T)
    (hU : IsLpVersion T U) (f : Lp ℝ 2 μ) :
    ∃ Af : Lp ℝ 2 μ, U Af = Af ∧
      ∀ᵐ s ∂μ, Tendsto (fun n : ℕ ↦ (birkhoffAverage ℝ U id n f : Lp ℝ 2 μ) s) atTop (𝓝 (Af s)) := by
  have hUc : IsPositiveLpContraction U := IsLpVersion.isPositiveLpContraction hU hT ENNReal.ofNat_ne_top
  have hU1 : ‖U‖ ≤ 1 := U.opNorm_le_bound zero_le_one fun g ↦ by simpa using hUc.norm_le g
  have hmean := U.tendsto_birkhoffAverage_orthogonalProjection (𝕜 := ℝ) hU1 f
  obtain ⟨Pf, hPf, hPlim⟩ : ∃ Pf : Lp ℝ 2 μ, U Pf = Pf ∧ Tendsto (birkhoffAverage ℝ U id · f) atTop (𝓝 Pf) :=
    ⟨_, ((U.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto f).2, hmean⟩
  have hlim : Tendsto (fun m ↦ Pf + (f - birkhoffAverage ℝ U id m f)) atTop (𝓝 f) := by
    simpa using (hPlim.const_sub f).const_add Pf
  refine (isClosed_setOf_exists_map_eq_self_ae_tendsto_birkhoffAverage hT ENNReal.ofNat_ne_top hU).mem_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨g, hg⟩ := exists_sub_birkhoffAverage_eq (U := U) f hm
  rw [hg]
  refine ⟨Pf, hPf, ?_⟩
  filter_upwards [ae_tendsto_birkhoffAverage_sub_map hUc.norm_le g,
    ae_all_iff.2 fun n : ℕ ↦ Lp.coeFn_add (birkhoffAverage ℝ U id n Pf) (birkhoffAverage ℝ U id n (g - U g))] with s hs hadd
  have h1 : Tendsto (fun n : ℕ ↦ Pf s + (birkhoffAverage ℝ U id n (g - U g) : Lp ℝ 2 μ) s) atTop (𝓝 (Pf s)) := by
    simpa using hs.const_add (Pf s)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  rw [birkhoffAverage_id_add, hadd n, Pi.add_apply, Function.IsFixedPt.birkhoffAverage_eq ℝ hPf id hn0, id_eq]

end L2

/-! ### The theorem on `L¹` -/

section OnL1

variable {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- [kallenberg2021], Theorem 26.2 (Hopf, Dunford and Schwartz), generalized to operators that
satisfy the condition on `L¹` alone: for `f` in `L¹`, the averages `A_n f` converge almost
everywhere to a function `A f` in `L¹` with `T (A f) = A f`. The measure space is arbitrary. -/
theorem exists_map_eq_self_ae_tendsto_birkhoffAverage_of_onL1 (hT : IsPositiveL1LinftyContractionOnL1 T) (f : Lp ℝ 1 μ) :
    ∃ Af : Lp ℝ 1 μ, T Af = Af ∧
      ∀ᵐ s ∂μ, Tendsto (fun n : ℕ ↦ (birkhoffAverage ℝ T id n f : Lp ℝ 1 μ) s) atTop (𝓝 (Af s)) := by
  have hself : IsLpVersion T T := fun f g hfg ↦ by rw [Lp.ext hfg]
  have hclosed := isClosed_setOf_exists_map_eq_self_ae_tendsto_birkhoffAverage hT ENNReal.one_ne_top hself
  refine closure_minimal ?_ hclosed (Lp.simpleFunc.dense (E := ℝ) (μ := μ) ENNReal.one_ne_top f)
  intro f hf
  obtain ⟨U, hU, -, -⟩ := existsUnique_isLpVersion hT (p := 2) ENNReal.ofNat_ne_top
  have hf2 : MemLp (f : S → ℝ) 2 μ := by
    refine MemLp.ae_eq (Lp.simpleFunc.toSimpleFunc_eq_toFun (⟨f, hf⟩ : Lp.simpleFunc ℝ 1 μ)) ?_
    exact (SimpleFunc.memLp_iff_integrable two_ne_zero ENNReal.ofNat_ne_top).2
      (memLp_one_iff_integrable.1 (Lp.simpleFunc.memLp (⟨f, hf⟩ : Lp.simpleFunc ℝ 1 μ)))
  have hff : f =ᵐ[μ] hf2.toLp f := hf2.coeFn_toLp.symm
  obtain ⟨g, hg, hconv⟩ := exists_map_eq_self_ae_tendsto_birkhoffAverage_two hT hU (hf2.toLp f)
  have hconv1 : ∀ᵐ s ∂μ, Tendsto (fun n : ℕ ↦ (birkhoffAverage ℝ T id n f : Lp ℝ 1 μ) s) atTop (𝓝 (g s)) := by
    filter_upwards [hconv, ae_all_iff.2 fun n ↦ IsLpVersion.birkhoffAverage_ae_eq hU hff n] with s hs hn
    simpa only [hn] using hs
  have hg1 : MemLp (g : S → ℝ) 1 μ := by
    refine lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto (C := ‖f‖ₑ) (Eventually.of_forall fun n ↦ ?_)
      (fun n ↦ Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable g) hconv1) enorm_lt_top
    rw [← Lp.enorm_def, enorm_le_iff_norm_le]
    exact norm_birkhoffAverage_le hT.norm_le f n
  have hgg : hg1.toLp g =ᵐ[μ] g := hg1.coeFn_toLp
  refine ⟨hg1.toLp g, ?_, ?_⟩
  · have h1 := hU _ _ hgg
    rw [hg] at h1
    exact Lp.ext (h1.trans hgg.symm)
  · filter_upwards [hconv1, hgg] with s hs hs'
    rwa [hs']

end OnL1

end Kallenberg.Internal.ErgodicTheory
