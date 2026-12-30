/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Partitions
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralConvergence
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.PartitionSquareEstimates

/-! # Auxiliary results ([kallenberg2021], 18.16: integration by parts)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.IntegrationByParts`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

section RiemannIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

section Square

/-- For a continuous path on `[0, T]`, the oscillation over partition intervals of mesh `T / 2^n`
tends to `0`. -/
private lemma eventually_osc_le {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ≥0, u ∈ Set.Icc 0 T → v ∈ Set.Icc 0 T →
      dist u v ≤ ((T / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) → |f u - f v| ≤ ε := by
  have hunif : UniformContinuousOn f (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  have hzero : Tendsto (fun n : ℕ => T / ((2 : ℝ≥0) ^ n)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => ((2 : ℝ≥0)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ≥0) ≤ (2 : ℝ≥0)⁻¹)
        (by norm_num : (2 : ℝ≥0)⁻¹ < 1)
    have hmul := (tendsto_const_nhds (x := T)).mul hpow
    simpa only [div_eq_mul_inv, ← inv_pow, mul_zero] using hmul
  have hreal : Tendsto (fun n : ℕ => ((T / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) atTop (𝓝 0) :=
    NNReal.tendsto_coe.2 hzero
  have hev : ∀ᶠ n : ℕ in atTop, ((T / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) < δ :=
    (tendsto_order.1 hreal).2 δ hδ
  filter_upwards [hev] with n hn u v hu hv huv
  exact le_of_lt (hosc u hu v hv (lt_of_le_of_lt huv hn))

/-- A running supremum bound by `ε` gives the pointwise absolute value bound. -/
private lemma abs_le_of_runningSup_le {f : ℝ≥0 → Ω → ℝ} {r t : ℝ≥0} {ω : Ω} {ε : ℝ}
    (hε : 0 ≤ ε) (hr : r ≤ t) (hrun : runningSup f t ω ≤ ENNReal.ofReal ε) :
    |f r ω| ≤ ε := by
  have hle : ‖f r ω‖ₑ ≤ ENNReal.ofReal ε :=
    (le_iSup₂_of_le (f := fun s (_ : s ≤ t) => ‖f s ω‖ₑ) r hr le_rfl).trans hrun
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [enorm_toReal_eq_abs, ENNReal.toReal_ofReal hε] at h2

omit [IsProbabilityMeasure P] in
/-- Convergence in probability of the uniform square-sum error on `[0, T]` gives a subsequence
converging almost surely to `0`. -/
private lemma exists_subseq_squareSum_ae {M R : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hconv : TendstoInMeasure P (fun n => runningSup (fun r ω =>
      squareSum M T n r ω - R r ω) T) atTop (fun _ => 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, Tendsto (fun i =>
      runningSup (fun r ω => squareSum M T (φ i) r ω - R r ω) T ω) atTop (𝓝 0) := by
  let Z : ℕ → ℝ≥0 → Ω → ℝ := fun n r ω =>
    if r ≤ T then squareSum M T n r ω - R r ω else 0
  have hle_T : ∀ (n : ℕ) (t' : ℝ≥0) (ω : Ω),
      runningSup (Z n) t' ω ≤ runningSup (Z n) T ω := by
    intro n t' ω
    by_cases ht : t' ≤ T
    · exact (monotone_runningSup_and_iSup_eq (Z n) ω).1 ht
    · refine iSup₂_le fun r hr => ?_
      by_cases hrT : r ≤ T
      · exact le_iSup₂_of_le (f := fun s (_ : s ≤ T) => ‖Z n s ω‖ₑ) r hrT le_rfl
      · have hZ0 : Z n r ω = 0 := by simp [Z, hrT]
        simp [hZ0]
  have hZ : ∀ t' : ℝ≥0, TendstoInMeasure P (fun n => runningSup (Z n) t') atTop (fun _ => 0) := by
    intro t'
    refine tendstoInMeasure_zero_of_le (Z' := fun n => runningSup (Z n) T) (fun n => ?_) ?_
    · filter_upwards [] with ω
      exact hle_T n t' ω
    · have hEq : (fun n => runningSup (Z n) T) =
          fun n => runningSup (fun r ω => squareSum M T n r ω - R r ω) T := by
        funext n ω
        refine runningSup_congr_on fun r hr => ?_
        simp [Z, hr]
      rw [hEq]
      exact hconv
  obtain ⟨φ, hφ, hφlim⟩ := exists_subseq_ae_tendsto_runningSup (P := P) hZ
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hφlim] with ω hω
  have hEq : ∀ n, runningSup (Z (φ n)) T ω =
      runningSup (fun r ω => squareSum M T (φ n) r ω - R r ω) T ω := by
    intro n
    refine runningSup_congr_on fun r hr => ?_
    simp [Z, hr]
  simpa only [hEq] using hω T

set_option maxHeartbeats 400000 in
-- The convergence and subsequence expressions in this proof are large to elaborate.
/-- For a continuous local martingale `M`, continuous for every `ω`, and a continuous version `J`
of `M · M` with `J 0 = 0`, the process `M² - M_0² - 2 J` is a covariation of `M` with `M`. -/
private lemma isCovariation_RM (h𝓕 : 𝓕.IsCompleteFor P) {M J : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hMc : ∀ ω, Continuous fun t => M t ω)
    (hJ : IsStochasticIntegral 𝓕 P M M J) (hJc : ∀ ω, Continuous fun t => J t ω)
    (hJ0 : ∀ ω, J 0 ω = 0) :
    IsCovariation 𝓕 P M M (fun r ω => M r ω ^ 2 - M 0 ω ^ 2 - 2 * J r ω) := by
  let R : ℝ≥0 → Ω → ℝ := fun r ω => M r ω ^ 2 - M 0 ω ^ 2 - 2 * J r ω
  have hJ_sm : IsSemimartingaleIntegral 𝓕 P M M J :=
    ((isSemimartingaleIntegral_special_cases h𝓕 (V := M) (Y := J)).1 M hM hJ.integrand).mpr hJ
  have hM_sm : IsContinuousSemimartingale 𝓕 P M :=
    isContinuousSemimartingale_examples.1 M hM
  have hM_ad : Adapted 𝓕 M := hM.stronglyAdapted.adapted
  have hMc_ae : ∀ᵐ ω ∂P, Continuous fun t => M t ω := .of_forall hMc
  have hmono_T : ∀ T : ℕ, ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → t ≤ (T : ℝ≥0) → R s ω ≤ R t ω := by
    intro T
    let Tℝ : ℝ≥0 := T
    have hconv := tendstoInMeasure_squareSum h𝓕 hM_sm hM_ad hMc_ae hJ_sm Tℝ
    obtain ⟨φ, hφ_strict, hφ_ae⟩ := exists_subseq_squareSum_ae hconv
    filter_upwards [hφ_ae] with ω hconvω s t hst htT
    refine le_of_forall_pos_le_add fun η hη => ?_
    let ε' : ℝ := min (η / 4) 1
    have hε'pos : 0 < ε' := lt_min (by linarith) zero_lt_one
    have hε'nonneg : 0 ≤ ε' := le_of_lt hε'pos
    have hε'le : ε' ≤ η / 4 := min_le_left _ _
    have hε'le1 : ε' ≤ 1 := min_le_right _ _
    have hosc_ev := eventually_osc_le (hMc ω) Tℝ hε'pos
    have hφ_ev : ∀ᶠ i in atTop, ∀ u v : ℝ≥0, u ∈ Set.Icc 0 Tℝ → v ∈ Set.Icc 0 Tℝ →
        dist u v ≤ ((Tℝ / (2 : ℝ≥0) ^ (φ i) : ℝ≥0) : ℝ) → |M u ω - M v ω| ≤ ε' :=
      hφ_strict.tendsto_atTop.eventually hosc_ev
    have hconv_ev : ∀ᶠ i in atTop,
        runningSup (fun r ω => squareSum M Tℝ (φ i) r ω - R r ω) Tℝ ω < ENNReal.ofReal ε' :=
      (tendsto_order.1 hconvω).2 (ENNReal.ofReal ε') (ENNReal.ofReal_pos.mpr hε'pos)
    obtain ⟨i, hi_osc, hi_conv⟩ := (hφ_ev.and hconv_ev).exists
    have hss : squareSum M Tℝ (φ i) s ω ≤ squareSum M Tℝ (φ i) t ω + ε' ^ 2 :=
      squareSum_sub_le_of_oscillation_le Tℝ (φ i) hst htT ω (ε := ε') hi_osc
    have hb_s : |squareSum M Tℝ (φ i) s ω - R s ω| ≤ ε' :=
      abs_le_of_runningSup_le hε'nonneg (le_trans hst htT) (le_of_lt hi_conv)
    have hb_t : |squareSum M Tℝ (φ i) t ω - R t ω| ≤ ε' :=
      abs_le_of_runningSup_le hε'nonneg htT (le_of_lt hi_conv)
    have h1 : R s ω - squareSum M Tℝ (φ i) s ω ≤ ε' := by
      linarith [abs_le.1 hb_s]
    have h2 : squareSum M Tℝ (φ i) t ω - R t ω ≤ ε' := (abs_le.1 hb_t).2
    have hsq_le : ε' ^ 2 ≤ ε' := by nlinarith
    nlinarith
  have hRmono : ∀ᵐ ω ∂P, Monotone fun r => R r ω := by
    have hall : ∀ᵐ ω ∂P, ∀ T : ℕ, ∀ s t : ℝ≥0, s ≤ t → t ≤ (T : ℝ≥0) → R s ω ≤ R t ω := by
      rw [ae_all_iff]
      exact hmono_T
    filter_upwards [hall] with ω hω s t hst
    obtain ⟨T, hT⟩ := exists_nat_ge t
    exact hω T s t hst hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine .of_forall fun ω => ?_
    exact ((hMc ω).pow 2 |>.sub continuous_const).sub (continuous_const.mul (hJc ω))
  · refine .of_forall fun ω => ?_
    simp [hJ0 ω]
  · filter_upwards [hRmono] with ω hmono
    exact (hmono.monotoneOn Set.univ).locallyBoundedVariationOn
  · have hξ : Measurable[𝓕 0] (fun ω => M 0 ω ^ 2) :=
      ((hM.stronglyAdapted 0).measurable).pow measurable_const
    have hconst : IsContinuousLocalMartingale 𝓕 P (fun _ ω => M 0 ω ^ 2) :=
      (isCovariation_const (P := P) (𝓕 := 𝓕) hξ).1
    have hsum : IsLocalMartingale 𝓕 P (fun t ω => M 0 ω ^ 2 + 2 * J t ω) :=
      IsLocalMartingale.add h𝓕 hconst.toIsLocalMartingale
        (IsLocalMartingale.const_mul hJ.isContinuousLocalMartingale.toIsLocalMartingale 2)
        (.of_forall fun ω => continuous_const.isRightContinuous)
        (.of_forall fun ω => (continuous_const.mul (hJc ω)).isRightContinuous)
    refine IsLocalMartingale.congr_indistinguishable h𝓕 hsum ?_
    exact .of_forall fun ω t => by ring

/-- The increments of a path along a monotone partition of `[0, r]` have total absolute value at
most its variation. -/
private lemma sum_abs_sub_le_pathVariation {A : ℝ≥0 → ℝ} (hAvar : LocallyBoundedVariationOn A Set.univ)
    (T r : ℝ≥0) (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ n),
      |A (min r (dyadicPartition T n (k + 1))) - A (min r (dyadicPartition T n k))| ≤
      pathVariation A r := by
  let u : ℕ → ℝ≥0 := fun k => min r (dyadicPartition T n k)
  have hu_mono : Monotone u := fun a b hab =>
    min_le_min_left r (dyadicPartition_mono T n hab)
  have hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ≥0) r := fun i =>
    ⟨zero_le, min_le_left _ _⟩
  have hsum := eVariationOn.sum_le (f := A) (s := Set.Icc (0 : ℝ≥0) r) (n := 2 ^ n)
    (u := u) hu_mono hu_mem
  have hfin : ∀ k ∈ Finset.range (2 ^ n),
      edist (A (u (k + 1))) (A (u k)) ≠ ∞ := fun k _ => by
    rw [edist_dist]
    exact ENNReal.ofReal_ne_top
  have hto := ENNReal.toReal_mono (eVariationOn_Icc_ne_top hAvar 0 r) hsum
  rw [ENNReal.toReal_sum hfin] at hto
  have hleft : ∑ k ∈ Finset.range (2 ^ n), (edist (A (u (k + 1))) (A (u k))).toReal =
      ∑ k ∈ Finset.range (2 ^ n),
        |A (min r (dyadicPartition T n (k + 1))) - A (min r (dyadicPartition T n k))| := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [edist_dist, ENNReal.toReal_ofReal (dist_nonneg), Real.dist_eq]
  have hright : (eVariationOn A (Set.Icc (0 : ℝ≥0) r)).toReal = pathVariation A r := rfl
  rw [hleft, hright] at hto
  exact hto

/-- For a fixed `ω` where `M` and `A` are continuous and `A` has locally finite variation, the
difference of the dyadic square sums of `X = M + A` and `M` tends to `0` at any fixed time
`r ≤ T`. -/
private lemma tendsto_squareSum_sub {X M A : ℝ≥0 → Ω → ℝ} {T r : ℝ≥0} {ω : Ω} (hr : r ≤ T)
    (hMcont : Continuous fun t => M t ω) (hAcont : Continuous fun t => A t ω)
    (hX : ∀ t, X t ω = M t ω + A t ω)
    (hAvar : LocallyBoundedVariationOn (fun t => A t ω) Set.univ) :
    Tendsto (fun n : ℕ => squareSum X T n r ω - squareSum M T n r ω) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  let V : ℝ := pathVariation (fun t => A t ω) r
  have hV : 0 ≤ V := pathVariation_nonneg _ _
  let δ : ℝ := ε / (3 * (V + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hoscM := eventually_osc_le hMcont T hδ
  have hoscA := eventually_osc_le hAcont T hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hoscM.and hoscA)
  refine ⟨N, fun n hn => ?_⟩
  have hMosc := (hN n hn).1
  have hAosc := (hN n hn).2
  let u : ℕ → ℝ≥0 := fun k => min r (dyadicPartition T n k)
  have hdist_min : ∀ k : ℕ, dist (u k) (u (k + 1)) ≤ ((T / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by
    intro k
    have hle : u k ≤ u (k + 1) :=
      min_le_min_left r (dyadicPartition_mono T n (Nat.le_succ k))
    rw [NNReal.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle)), neg_sub]
    have hsub : u (k + 1) - u k ≤ dyadicPartition T n (k + 1) - dyadicPartition T n k := by
      have hab : dyadicPartition T n k ≤ dyadicPartition T n (k + 1) := dyadicPartition_mono T n (Nat.le_succ k)
      by_cases hra : r ≤ dyadicPartition T n k
      · have h1 : u k = r := min_eq_left hra
        have h2 : u (k + 1) = r := min_eq_left (le_trans hra hab)
        rw [h1, h2, tsub_self]
        exact zero_le
      · have har : dyadicPartition T n k ≤ r := le_of_not_ge hra
        have h1 : u k = dyadicPartition T n k := min_eq_right har
        rw [h1]
        exact tsub_le_tsub_right (min_le_right r (dyadicPartition T n (k + 1))) _
    rw [← NNReal.coe_sub hle, ← dyadicPartition_sub_succ T n k]
    exact_mod_cast hsub
  have hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ≥0) T := fun i =>
    ⟨zero_le, le_trans (min_le_left _ _) hr⟩
  have hM_bound : ∀ k : ℕ, |M (u (k + 1)) ω - M (u k) ω| ≤ δ := by
    intro k
    exact hMosc (u (k + 1)) (u k) (hu_mem (k + 1)) (hu_mem k) (by
      rw [dist_comm]
      exact hdist_min k)
  have hA_bound : ∀ k : ℕ, |A (u (k + 1)) ω - A (u k) ω| ≤ δ := by
    intro k
    exact hAosc (u (k + 1)) (u k) (hu_mem (k + 1)) (hu_mem k) (by
      rw [dist_comm]
      exact hdist_min k)
  let ΔM : ℕ → ℝ := fun k => M (u (k + 1)) ω - M (u k) ω
  let ΔA : ℕ → ℝ := fun k => A (u (k + 1)) ω - A (u k) ω
  let ΔX : ℕ → ℝ := fun k => X (u (k + 1)) ω - X (u k) ω
  have hΔX : ∀ k, ΔX k = ΔM k + ΔA k := by
    intro k
    simp only [ΔX, ΔM, ΔA, hX]
    ring
  have hterm : ∀ k ∈ Finset.range (2 ^ n), |(ΔX k) ^ 2 - (ΔM k) ^ 2| ≤ 3 * δ * |ΔA k| := by
    intro k _
    rw [hΔX k]
    have h1 := hM_bound k
    have h2 := hA_bound k
    have h3 : |ΔA k| ≥ 0 := abs_nonneg _
    calc
      |(ΔM k + ΔA k) ^ 2 - (ΔM k) ^ 2|
          = |2 * ΔM k * ΔA k + (ΔA k) ^ 2| := by ring_nf
      _ ≤ |2 * ΔM k * ΔA k| + |(ΔA k) ^ 2| := abs_add_le _ _
      _ = 2 * |ΔM k| * |ΔA k| + |ΔA k| ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      _ ≤ 2 * δ * |ΔA k| + δ * |ΔA k| := by
          have hsq : |ΔA k| ^ 2 ≤ δ * |ΔA k| := by
            have := abs_nonneg (ΔA k)
            nlinarith [sq_nonneg (|ΔA k|)]
          nlinarith
      _ = 3 * δ * |ΔA k| := by ring
  have hdiff : squareSum X T n r ω - squareSum M T n r ω =
      ∑ k ∈ Finset.range (2 ^ n), ((ΔX k) ^ 2 - (ΔM k) ^ 2) := by
    unfold squareSum
    rw [Finset.sum_sub_distrib]
  have hsum_abs : |squareSum X T n r ω - squareSum M T n r ω| ≤
      3 * δ * ∑ k ∈ Finset.range (2 ^ n), |ΔA k| := by
    rw [hdiff]
    calc
      |∑ k ∈ Finset.range (2 ^ n), ((ΔX k) ^ 2 - (ΔM k) ^ 2)|
          ≤ ∑ k ∈ Finset.range (2 ^ n), |(ΔX k) ^ 2 - (ΔM k) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (2 ^ n), 3 * δ * |ΔA k| := Finset.sum_le_sum hterm
      _ = 3 * δ * ∑ k ∈ Finset.range (2 ^ n), |ΔA k| := by rw [Finset.mul_sum]
  have hsum_le : ∑ k ∈ Finset.range (2 ^ n), |ΔA k| ≤ V := by
    simpa only [ΔA, u] using sum_abs_sub_le_pathVariation hAvar T r n
  have hV1 : 0 < V + 1 := by linarith
  have hcoef : 3 * δ * V < ε := by
    have hδV : 3 * δ * V = ε * V / (V + 1) := by
      simp only [δ]
      field_simp [hV1.ne']
    rw [hδV, mul_div_assoc]
    have hfrac : V / (V + 1) < 1 := by
      rw [div_lt_one hV1]
      linarith
    simpa using mul_lt_mul_of_pos_left hfrac hε
  have hfinal : |squareSum X T n r ω - squareSum M T n r ω| < ε := by
    have hnonneg : 0 ≤ 3 * δ := by positivity
    exact lt_of_le_of_lt (hsum_abs.trans (mul_le_mul_of_nonneg_left hsum_le hnonneg)) hcoef
  simpa [Real.dist_eq] using hfinal

omit [IsProbabilityMeasure P] in
/-- Convergence in measure to `0` of the extended norms of a real sequence is convergence in measure
to `0` of the sequence. -/
private lemma tendstoInMeasure_zero_of_enorm {Z : ℕ → Ω → ℝ}
    (h : TendstoInMeasure P (fun n ω => ‖Z n ω‖ₑ) atTop (fun _ => 0)) :
    TendstoInMeasure P Z atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_enorm]
  intro ε hε hε_top
  have h' := (tendstoInMeasure_zero_iff (fun n ω => ‖Z n ω‖ₑ)).mp h ε hε
  simpa using h'

omit [IsProbabilityMeasure P] in
/-- Convergence in measure to `0` of the extended norms is preserved under addition of real
sequences. -/
private lemma tendstoInMeasure_zero_enorm_add {A B : ℕ → Ω → ℝ}
    (hA : TendstoInMeasure P (fun n ω => ‖A n ω‖ₑ) atTop (fun _ => 0))
    (hB : TendstoInMeasure P (fun n ω => ‖B n ω‖ₑ) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => ‖A n ω + B n ω‖ₑ) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_zero_iff] at hA hB ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hsub : ∀ n, {ω | ε ≤ ‖A n ω + B n ω‖ₑ} ⊆
      {ω | ε / 2 ≤ ‖A n ω‖ₑ} ∪ {ω | ε / 2 ≤ ‖B n ω‖ₑ} := by
    intro n ω hω
    by_contra hnot
    have h1 : ‖A n ω‖ₑ < ε / 2 := not_le.1 fun h => hnot (Or.inl h)
    have h2 : ‖B n ω‖ₑ < ε / 2 := not_le.1 fun h => hnot (Or.inr h)
    have hsum : ‖A n ω + B n ω‖ₑ ≤ ‖A n ω‖ₑ + ‖B n ω‖ₑ := enorm_add_le _ _
    have : ‖A n ω + B n ω‖ₑ < ε / 2 + ε / 2 := lt_of_le_of_lt hsum (ENNReal.add_lt_add h1 h2)
    rw [ENNReal.add_halves] at this
    exact (not_lt_of_ge hω) this
  have hlim : Tendsto (fun n => P {ω | ε / 2 ≤ ‖A n ω‖ₑ} + P {ω | ε / 2 ≤ ‖B n ω‖ₑ}) atTop (𝓝 0) := by
    simpa using (hA (ε / 2) hε2).add (hB (ε / 2) hε2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) ?_
  intro n
  calc P {ω | ε ≤ ‖A n ω + B n ω‖ₑ}
      ≤ P ({ω | ε / 2 ≤ ‖A n ω‖ₑ} ∪ {ω | ε / 2 ≤ ‖B n ω‖ₑ}) := measure_mono (hsub n)
    _ ≤ P {ω | ε / 2 ≤ ‖A n ω‖ₑ} + P {ω | ε / 2 ≤ ‖B n ω‖ₑ} := measure_union_le _ _

omit [𝓕.IsRightContinuous] in
/-- The dyadic square sum is measurable. -/
private lemma measurable_squareSum {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (T r : ℝ≥0) (n : ℕ) :
    Measurable fun ω => squareSum X T n r ω := by
  unfold squareSum
  refine Finset.measurable_sum _ fun k _ => ?_
  have h1 : Measurable fun ω => X (min r (dyadicPartition T n (k + 1))) ω :=
    (hX _).mono (𝓕.le _) le_rfl
  have h2 : Measurable fun ω => X (min r (dyadicPartition T n k)) ω :=
    (hX _).mono (𝓕.le _) le_rfl
  exact (h1.sub h2).pow measurable_const

/-- The nonnegative rationals are dense in `ℝ≥0`. -/
private lemma denseRange_rat_toNNReal :
    DenseRange (fun q : ℚ => ((Real.toNNReal (q : ℝ)) : ℝ≥0)) := by
  rw [DenseRange, Metric.dense_iff]
  intro x ε hε
  have hx : (x : ℝ) ∈ Metric.ball (x : ℝ) ε := Metric.mem_ball_self hε
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open Metric.isOpen_ball ⟨(x : ℝ), hx⟩
  have hq' : dist (q : ℝ) (x : ℝ) < ε := by
    simpa [Metric.mem_ball] using hq
  refine ⟨((Real.toNNReal (q : ℝ)) : ℝ≥0), ?_, q, rfl⟩
  rw [Metric.mem_ball, NNReal.dist_eq]
  by_cases hq0 : 0 ≤ (q : ℝ)
  · have hcoe : ((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq0
    rw [hcoe]
    simpa [Real.dist_eq] using hq'
  · have hqneg : (q : ℝ) < 0 := lt_of_not_ge hq0
    have hx0 : 0 ≤ (x : ℝ) := x.2
    have hxlt : (x : ℝ) < ε := by
      have hlow := (abs_lt.mp (by simpa [Real.dist_eq] using hq')).1
      linarith
    rw [Real.toNNReal_of_nonpos hqneg.le, NNReal.coe_zero, zero_sub, abs_neg,
      abs_of_nonneg hx0]
    exact hxlt

section SqEq

/-- [kallenberg2021], before Theorem 18.16: the square formula for a continuous semi-martingale,
`X² = X_0² + 2 (X · X) + [X]`. -/
theorem sq_eq_of_isSemimartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X I C : ℝ≥0 → Ω → ℝ}
    (hI : IsSemimartingaleIntegral 𝓕 P X X I)
    (hC : IsSemimartingaleCovariation 𝓕 P X X C) :
    Indistinguishable P (fun t ω => X t ω ^ 2)
      (fun t ω => X 0 ω ^ 2 + 2 * I t ω + C t ω) := by
  classical
  have hI_saved := hI
  obtain ⟨M, A, V', IM, hXdec, hIstoch, hAV, hVV, hIind⟩ := hI
  obtain ⟨M', hM'ad, hM'c, hMM'⟩ := exists_continuous_indistinguishable h𝓕
    hXdec.isContinuousLocalMartingale.stronglyAdapted hXdec.isContinuousLocalMartingale.continuous
  have hXdec' : IsContinuousSemimartingaleDecomposition 𝓕 P X M' A :=
    IsContinuousSemimartingaleDecomposition.congr h𝓕 hXdec (Indistinguishable.refl P X) hMM'
      (Indistinguishable.refl P A)
  have hM'lc : IsContinuousLocalMartingale 𝓕 P M' :=
    IsContinuousLocalMartingale.congr h𝓕 hXdec.isContinuousLocalMartingale hMM'
  have hM'ad' : Adapted 𝓕 M' := hM'ad.adapted
  have hM'prog : IsStronglyProgressive 𝓕 M' :=
    hM'ad.isStronglyProgressive_of_continuous hM'c
  have hM'bounded : ∀ᵐ ω ∂P, ∀ u, ∃ B : ℝ, ∀ r ≤ u, |M' r ω| ≤ B := by
    refine .of_forall fun ω u => ?_
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ≥0) u)
      (hM'c ω).continuousOn
    refine ⟨B, fun r hr => ?_⟩
    have h := hB r ⟨zero_le, hr⟩
    simpa [Real.norm_eq_abs] using h
  have hMV : IsMartingaleIntegrand 𝓕 P M' M' :=
    isMartingaleIntegrand_of_bounded h𝓕 hM'lc hM'prog hM'bounded
  obtain ⟨J, hJ, hJc0⟩ := exists_isStochasticIntegral h𝓕 hM'lc hMV
  have hJc : ∀ ω, Continuous fun t => J t ω := fun ω => (hJc0 ω).1
  have hJ0 : ∀ ω, J 0 ω = 0 := fun ω => (hJc0 ω).2
  have hJ_sm : IsSemimartingaleIntegral 𝓕 P M' M' J :=
    ((isSemimartingaleIntegral_special_cases h𝓕 (V := M') (Y := J)).1 M' hM'lc hJ.integrand).mpr hJ
  have hX_sm : IsContinuousSemimartingale 𝓕 P X := ⟨M', A, hXdec'⟩
  have hM'_sm : IsContinuousSemimartingale 𝓕 P M' := isContinuousSemimartingale_examples.1 M' hM'lc
  have hXc : ∀ᵐ ω ∂P, Continuous fun t => X t ω := by
    filter_upwards [hXdec'.continuous_variation, hXdec'.indistinguishable] with ω hA hXeq
    have hcont : Continuous fun t => M' t ω + A t ω := (hM'c ω).add hA
    have heq : (fun t => M' t ω + A t ω) = fun t => X t ω := funext fun t => (hXeq t).symm
    rwa [heq] at hcont
  have hM'c_ae : ∀ᵐ ω ∂P, Continuous fun t => M' t ω := .of_forall hM'c
  let R_X : ℝ≥0 → Ω → ℝ := fun r ω => X r ω ^ 2 - X 0 ω ^ 2 - 2 * I r ω
  let R_M : ℝ≥0 → Ω → ℝ := fun r ω => M' r ω ^ 2 - M' 0 ω ^ 2 - 2 * J r ω
  have hRM_cov : IsCovariation 𝓕 P M' M' R_M :=
    isCovariation_RM h𝓕 hM'lc hM'c hJ hJc hJ0
  have hMCov : IsCovariation 𝓕 P M' M' C :=
    (isSemimartingaleCovariation_iff h𝓕 hXdec' hXdec' C).mp hC
  have hRM_C : Indistinguishable P R_M C :=
    isCovariation_unique h𝓕 hM'lc hM'lc hRM_cov hMCov
  have hIsm : IsContinuousSemimartingale 𝓕 P I :=
    (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI_saved).2
  obtain ⟨MI, AI, hIdec⟩ := hIsm
  have hIc : ∀ᵐ ω ∂P, Continuous fun t => I t ω := by
    filter_upwards [hIdec.isContinuousLocalMartingale.continuous, hIdec.continuous_variation,
      hIdec.indistinguishable] with ω h1 h2 h3
    have hcont : Continuous fun t => MI t ω + AI t ω := h1.add h2
    have heq : (fun t => MI t ω + AI t ω) = fun t => I t ω := funext fun t => (h3 t).symm
    rwa [heq] at hcont
  have hRXc : ∀ᵐ ω ∂P, Continuous fun r => R_X r ω := by
    filter_upwards [hXc, hIc] with ω hX hI'
    exact ((hX.pow 2).sub continuous_const).sub (continuous_const.mul hI')
  have hRMc : ∀ᵐ ω ∂P, Continuous fun r => R_M r ω := by
    refine .of_forall fun ω => ?_
    exact (((hM'c ω).pow 2).sub continuous_const).sub (continuous_const.mul (hJc ω))
  have heq_q : ∀ q : ℚ, ∀ᵐ ω ∂P,
      R_X ((Real.toNNReal (q : ℝ)) : ℝ≥0) ω = R_M ((Real.toNNReal (q : ℝ)) : ℝ≥0) ω := by
    intro q
    let s : ℝ≥0 := ((Real.toNNReal (q : ℝ)) : ℝ≥0)
    have hRX_conv := tendstoInMeasure_squareSum h𝓕 hX_sm hXdec'.adapted hXc hI_saved s
    have hRM_conv := tendstoInMeasure_squareSum h𝓕 hM'_sm hM'ad' hM'c_ae hJ_sm s
    have hRX_val : TendstoInMeasure P (fun n ω => ‖squareSum X s n s ω - R_X s ω‖ₑ) atTop
        (fun _ => 0) := by
      refine tendstoInMeasure_zero_of_le (fun n => ?_) hRX_conv
      filter_upwards [] with ω
      exact le_iSup₂_of_le (f := fun r (_ : r ≤ s) => ‖squareSum X s n r ω - R_X r ω‖ₑ)
        s le_rfl le_rfl
    have hRM_val : TendstoInMeasure P (fun n ω => ‖squareSum M' s n s ω - R_M s ω‖ₑ) atTop
        (fun _ => 0) := by
      refine tendstoInMeasure_zero_of_le (fun n => ?_) hRM_conv
      filter_upwards [] with ω
      exact le_iSup₂_of_le (f := fun r (_ : r ≤ s) => ‖squareSum M' s n r ω - R_M r ω‖ₑ)
        s le_rfl le_rfl
    have hW_ae : ∀ᵐ ω ∂P, Tendsto
        (fun n => ‖squareSum X s n s ω - squareSum M' s n s ω‖ₑ) atTop (𝓝 0) := by
      filter_upwards [hXdec'.continuous_variation, hXdec'.hasLocallyFiniteVariation,
        hXdec'.indistinguishable] with ω hAc hAv hXeq
      have ht := tendsto_squareSum_sub (X := X) (M := M') (A := A) (T := s) (r := s) (ω := ω)
        le_rfl (hM'c ω) hAc (fun t => hXeq t) hAv
      simpa using ht.enorm
    have hWmeas : ∀ n, AEMeasurable
        (fun ω => ‖squareSum X s n s ω - squareSum M' s n s ω‖ₑ) P := fun n =>
      (((measurable_squareSum hXdec'.adapted s s n).sub
        (measurable_squareSum hM'ad' s s n)).enorm).aemeasurable
    have hW : TendstoInMeasure P (fun n ω =>
        ‖squareSum X s n s ω - squareSum M' s n s ω‖ₑ) atTop (fun _ => 0) :=
      tendstoInMeasure_zero_of_ae hWmeas hW_ae
    have hRX_real : TendstoInMeasure P (fun n ω => squareSum X s n s ω - R_X s ω) atTop
        (fun _ => 0) := tendstoInMeasure_zero_of_enorm hRX_val
    have hWV := tendstoInMeasure_zero_enorm_add hW hRM_val
    have hshift : TendstoInMeasure P (fun n ω =>
        (squareSum X s n s ω - squareSum M' s n s ω) +
          (squareSum M' s n s ω - R_M s ω) + (R_M s ω - R_X s ω)) atTop
        (fun ω => R_M s ω - R_X s ω) := by
      rw [tendstoInMeasure_iff_enorm]
      intro ε hε hε_top
      have h1 := (tendstoInMeasure_zero_iff _).mp hWV ε hε
      have hset : ∀ n, {ω : Ω | ε ≤ ‖(squareSum X s n s ω - squareSum M' s n s ω) +
            (squareSum M' s n s ω - R_M s ω) + (R_M s ω - R_X s ω) - (R_M s ω - R_X s ω)‖ₑ} =
          {ω : Ω | ε ≤ ‖(squareSum X s n s ω - squareSum M' s n s ω) +
            (squareSum M' s n s ω - R_M s ω)‖ₑ} := by
        intro n
        ext ω
        simp only [Set.mem_ofPred_eq]
        have hring : (squareSum X s n s ω - squareSum M' s n s ω) +
            (squareSum M' s n s ω - R_M s ω) + (R_M s ω - R_X s ω) - (R_M s ω - R_X s ω) =
            (squareSum X s n s ω - squareSum M' s n s ω) +
            (squareSum M' s n s ω - R_M s ω) := by ring
        rw [hring]
      simpa only [hset] using h1
    have hAconst : TendstoInMeasure P (fun n ω => squareSum X s n s ω - R_X s ω) atTop
        (fun ω => R_M s ω - R_X s ω) :=
      hshift.congr (fun n => EventuallyEq.of_eq (funext fun ω => by ring)) EventuallyEq.rfl
    have hdiff_zero : (fun _ : Ω => (0 : ℝ)) =ᵐ[P] fun ω => R_M s ω - R_X s ω :=
      tendstoInMeasure_ae_unique hRX_real hAconst
    filter_upwards [hdiff_zero] with ω hω
    change R_X s ω = R_M s ω
    linarith [hω]
  have hRX_RM : Indistinguishable P R_X R_M := by
    have heq_all : ∀ᵐ ω ∂P, ∀ q : ℚ,
        R_X ((Real.toNNReal (q : ℝ)) : ℝ≥0) ω = R_M ((Real.toNNReal (q : ℝ)) : ℝ≥0) ω :=
      ae_all_iff.2 heq_q
    filter_upwards [heq_all, hRXc, hRMc] with ω hq hRX hRM t
    exact congr_fun (DenseRange.equalizer denseRange_rat_toNNReal hRX hRM (funext fun q => hq q)) t
  have hRX_C : Indistinguishable P R_X C := hRX_RM.trans hRM_C
  filter_upwards [hRX_C] with ω hω t
  have h := hω t
  simp only [R_X] at h
  linarith

/-- [kallenberg2021], Theorem 18.16: for continuous semi-martingales,
`X Y = X_0 Y_0 + X · Y + Y · X + [X, Y]`. Here `I = X · Y` and `J = Y · X`; the integrals exist, and
`X Y` is a continuous semi-martingale. -/
theorem integration_by_parts (h𝓕 : 𝓕.IsCompleteFor P) {X Y I J C : ℝ≥0 → Ω → ℝ}
    (hI : IsSemimartingaleIntegral 𝓕 P Y X I) (hJ : IsSemimartingaleIntegral 𝓕 P X Y J)
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) :
    Indistinguishable P (fun t ω => X t ω * Y t ω) (fun t ω => X 0 ω * Y 0 ω + I t ω + J t ω + C t ω) ∧
      IsContinuousSemimartingale 𝓕 P fun t ω => X t ω * Y t ω := by
  classical
  have hI_saved := hI
  have hJ_saved := hJ
  obtain ⟨MX, AX, hXdec⟩ := (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hJ).1
  obtain ⟨MY, AY, hYdec⟩ := (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI).1
  have hX_sm : IsContinuousSemimartingale 𝓕 P X := ⟨MX, AX, hXdec⟩
  have hY_sm : IsContinuousSemimartingale 𝓕 P Y := ⟨MY, AY, hYdec⟩
  have hXad : Adapted 𝓕 X := hXdec.adapted
  have hYad : Adapted 𝓕 Y := hYdec.adapted
  have hXc : ∀ᵐ ω ∂P, Continuous fun t => X t ω := by
    filter_upwards [hXdec.isContinuousLocalMartingale.continuous, hXdec.continuous_variation,
      hXdec.indistinguishable] with ω h1 h2 h3
    have hcont : Continuous fun t => MX t ω + AX t ω := h1.add h2
    have heq : (fun t => MX t ω + AX t ω) = fun t => X t ω := funext fun t => (h3 t).symm
    rwa [heq] at hcont
  have hYc : ∀ᵐ ω ∂P, Continuous fun t => Y t ω := by
    filter_upwards [hYdec.isContinuousLocalMartingale.continuous, hYdec.continuous_variation,
      hYdec.indistinguishable] with ω h1 h2 h3
    have hcont : Continuous fun t => MY t ω + AY t ω := h1.add h2
    have heq : (fun t => MY t ω + AY t ω) = fun t => Y t ω := funext fun t => (h3 t).symm
    rwa [heq] at hcont
  -- Integrals of `X` with respect to `X` and of `Y` with respect to `Y`.
  obtain ⟨I_X, hI_X⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hX_sm hXad).2 hXc
  obtain ⟨I_Y, hI_Y⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hY_sm hYad).2 hYc
  let K_plus : ℝ≥0 → Ω → ℝ := fun t ω => (I_X t ω + I t ω) + (J t ω + I_Y t ω)
  let K_minus : ℝ≥0 → Ω → ℝ := fun t ω => (I_X t ω - I t ω) + (I_Y t ω - J t ω)
  have hX_sum_raw := IsSemimartingaleIntegral.linear_integrator h𝓕 hXad hXc hI_X hI 1 1
  have hX_sum : IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω + Y t ω) X
      (fun t ω => I_X t ω + I t ω) := by
    simpa using hX_sum_raw
  have hY_sum_raw := IsSemimartingaleIntegral.linear_integrator h𝓕 hYad hYc hJ hI_Y 1 1
  have hY_sum : IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω + Y t ω) Y
      (fun t ω => J t ω + I_Y t ω) := by
    simpa using hY_sum_raw
  have hK_plus_raw := IsSemimartingaleIntegral.linear_integrand h𝓕 hX_sum hY_sum 1 1
  have hK_plus : IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω + Y t ω)
      (fun t ω => X t ω + Y t ω) K_plus := by
    simpa [K_plus] using hK_plus_raw
  have hX_diff_raw := IsSemimartingaleIntegral.linear_integrator h𝓕 hXad hXc hI_X hI 1 (-1)
  have hX_diff : IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω - Y t ω) X
      (fun t ω => I_X t ω - I t ω) := by
    simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using hX_diff_raw
  have hY_diff_raw := IsSemimartingaleIntegral.linear_integrator h𝓕 hYad hYc hJ hI_Y 1 (-1)
  have hY_diff : IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω - Y t ω) Y
      (fun t ω => J t ω - I_Y t ω) := by
    simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using hY_diff_raw
  have hK_minus_raw := IsSemimartingaleIntegral.linear_integrand h𝓕 hX_diff hY_diff 1 (-1)
  have hK_minus_raw' : IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω - Y t ω)
      (fun t ω => X t ω - Y t ω)
      (fun t ω => (I_X t ω - I t ω) + (-(J t ω - I_Y t ω))) := by
    simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using hK_minus_raw
  have hK_minus : IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω - Y t ω)
      (fun t ω => X t ω - Y t ω) K_minus :=
    IsSemimartingaleIntegral.congr h𝓕 hK_minus_raw' (Indistinguishable.refl P _)
      (.of_forall fun ω t => by simp only [K_minus]; ring)
  -- Continuous semi-martingale structures of `X + Y` and `X - Y`.
  have hXpY_dec : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω => X t ω + Y t ω) (fun t ω => MX t ω + MY t ω) (fun t ω => AX t ω + AY t ω) :=
    IsContinuousSemimartingaleDecomposition.add h𝓕 hXdec hYdec
  have hXpY_sm : IsContinuousSemimartingale 𝓕 P (fun t ω => X t ω + Y t ω) :=
    ⟨_, _, hXpY_dec⟩
  have hnegY_dec : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω => (-1 : ℝ) * Y t ω) (fun t ω => (-1 : ℝ) * MY t ω)
      (fun t ω => (-1 : ℝ) * AY t ω) :=
    IsContinuousSemimartingaleDecomposition.const_mul (-1 : ℝ) hYdec
  have hXmY_dec_raw := IsContinuousSemimartingaleDecomposition.add h𝓕 hXdec hnegY_dec
  have hXmY_eq : Indistinguishable P (fun t ω => X t ω + (-1 : ℝ) * Y t ω)
      (fun t ω => X t ω - Y t ω) := .of_forall fun ω t => by ring
  have hXmY_dec : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω => X t ω - Y t ω) (fun t ω => MX t ω + (-1 : ℝ) * MY t ω)
      (fun t ω => AX t ω + (-1 : ℝ) * AY t ω) :=
    IsContinuousSemimartingaleDecomposition.congr h𝓕 hXmY_dec_raw hXmY_eq
      (.of_forall fun _ _ => rfl) (.of_forall fun _ _ => rfl)
  have hXmY_sm : IsContinuousSemimartingale 𝓕 P (fun t ω => X t ω - Y t ω) :=
    ⟨_, _, hXmY_dec⟩
  obtain ⟨C_plus, hC_plus⟩ :=
    (exists_isSemimartingaleCovariation_and_unique h𝓕 hXpY_sm hXpY_sm).1
  obtain ⟨C_minus, hC_minus⟩ :=
    (exists_isSemimartingaleCovariation_and_unique h𝓕 hXmY_sm hXmY_sm).1
  -- Apply the square formula to `X + Y` and `X - Y`.
  have hsq_plus := sq_eq_of_isSemimartingaleIntegral h𝓕 hK_plus hC_plus
  have hsq_minus := sq_eq_of_isSemimartingaleIntegral h𝓕 hK_minus hC_minus
  have hsq_diff : Indistinguishable P
      (fun t ω => (X t ω + Y t ω) ^ 2 - (X t ω - Y t ω) ^ 2)
      (fun t ω => ((X 0 ω + Y 0 ω) ^ 2 + 2 * K_plus t ω + C_plus t ω) -
        ((X 0 ω - Y 0 ω) ^ 2 + 2 * K_minus t ω + C_minus t ω)) :=
    hsq_plus.sub hsq_minus
  let D : ℝ≥0 → Ω → ℝ := fun t ω => (C_plus t ω - C_minus t ω) / 4
  have hD : IsSemimartingaleCovariation 𝓕 P X Y D :=
    isSemimartingaleCovariation_polarization h𝓕 hC_plus hC_minus
  have hDC : Indistinguishable P D C :=
    (exists_isSemimartingaleCovariation_and_unique h𝓕 hX_sm hY_sm).2 D C hD hC
  have hsq_div := hsq_diff.fun_comp (fun x : ℝ => x / 4)
  have hleft : Indistinguishable P
      (fun t ω => ((X t ω + Y t ω) ^ 2 - (X t ω - Y t ω) ^ 2) / 4)
      (fun t ω => X t ω * Y t ω) := .of_forall fun ω t => by ring
  have hright : Indistinguishable P
      (fun t ω => (((X 0 ω + Y 0 ω) ^ 2 + 2 * K_plus t ω + C_plus t ω) -
        ((X 0 ω - Y 0 ω) ^ 2 + 2 * K_minus t ω + C_minus t ω)) / 4)
      (fun t ω => X 0 ω * Y 0 ω + I t ω + J t ω + D t ω) := by
    refine .of_forall fun ω t => ?_
    simp only [K_plus, K_minus, D]
    ring
  have hXY_D : Indistinguishable P (fun t ω => X t ω * Y t ω)
      (fun t ω => X 0 ω * Y 0 ω + I t ω + J t ω + D t ω) :=
    hleft.symm.trans (hsq_div.trans hright)
  have hplusD : Indistinguishable P
      (fun t ω => X 0 ω * Y 0 ω + I t ω + J t ω + D t ω)
      (fun t ω => X 0 ω * Y 0 ω + I t ω + J t ω + C t ω) := by
    filter_upwards [hDC] with ω hω t
    rw [hω t]
  have hmain : Indistinguishable P (fun t ω => X t ω * Y t ω)
      (fun t ω => X 0 ω * Y 0 ω + I t ω + J t ω + C t ω) :=
    hXY_D.trans hplusD
  refine ⟨hmain, ?_⟩
  -- The right-hand side is a continuous semi-martingale, hence so is `X Y`.
  obtain ⟨MI, AI, hI_dec⟩ := (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI_saved).2
  obtain ⟨MJ, AJ, hJ_dec⟩ := (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hJ_saved).2
  have hC_dec : IsContinuousSemimartingaleDecomposition 𝓕 P C (fun _ _ => 0) C :=
    isContinuousSemimartingaleDecomposition_of_covariation hC
  have hXY0meas : Measurable[𝓕 0] (fun ω => X 0 ω * Y 0 ω) :=
    (hXad 0).mul (hYad 0)
  have hconst_lc : IsContinuousLocalMartingale 𝓕 P (fun _ ω => X 0 ω * Y 0 ω) :=
    (isCovariation_const hXY0meas).1
  have hconst_dec : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun _ ω => X 0 ω * Y 0 ω) (fun _ ω => X 0 ω * Y 0 ω) (fun _ _ => 0) :=
    { adapted := hconst_lc.toIsLocalMartingale.stronglyAdapted.adapted
      isContinuousLocalMartingale := hconst_lc
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ => continuous_const
      zero_variation := .of_forall fun _ => rfl
      hasLocallyFiniteVariation := by
        filter_upwards with ω
        exact (monotone_const.monotoneOn Set.univ).locallyBoundedVariationOn
      indistinguishable := .of_forall fun _ _ => by simp }
  have hsum1 := IsContinuousSemimartingaleDecomposition.add h𝓕 hconst_dec hI_dec
  have hsum2 := IsContinuousSemimartingaleDecomposition.add h𝓕 hsum1 hJ_dec
  have hsum3 := IsContinuousSemimartingaleDecomposition.add h𝓕 hsum2 hC_dec
  exact ⟨_, _, IsContinuousSemimartingaleDecomposition.congr h𝓕 hsum3 hmain.symm
    (.of_forall fun _ _ => rfl) (.of_forall fun _ _ => rfl)⟩

end SqEq

end Square

end RiemannIntegral

end Kallenberg.Internal.StochasticCalculus
