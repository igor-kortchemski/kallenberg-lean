/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Partitions
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.DerivativeExitChecks
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationChainRule
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationPartitions
public import Kallenberg.Internal.StochasticCalculus.CovariationPartitionLimits
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralChainRule
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Kallenberg.Internal.StochasticCalculus.MartingaleTerminalValues
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.MeasureTheory.Function.Floor
public import Kallenberg.Internal.StochasticCalculus.ItoAlgebra
public import Kallenberg.Internal.StochasticCalculus.ItoPartitionModulus

/-! # Auxiliary results ([kallenberg2021], 18.18: Itô's formula)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Ito`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

section TightnessChunk

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma tendstoInMeasure_sub_target_zero {Z : ℕ → Ω → ℝ} {L : Ω → ℝ}
    (h : TendstoInMeasure P Z atTop L) :
    TendstoInMeasure P (fun n ω => Z n ω - L ω) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  simpa using h

omit [IsProbabilityMeasure P] in
private lemma tendstoInMeasure_finset_sum_real {ι : Type*} (s : Finset ι)
    {Z : ι → ℕ → Ω → ℝ} {L : ι → Ω → ℝ}
    (hZ : ∀ i ∈ s, TendstoInMeasure P (Z i) atTop (L i)) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, Z i n ω) atTop (fun ω => ∑ i ∈ s, L i ω) := by
  have hdiff : TendstoInMeasure P (fun n ω => ∑ i ∈ s, (Z i n ω - L i ω)) atTop (fun _ => 0) :=
    tendstoInMeasure_zero_finset_sum_real s fun i hi => tendstoInMeasure_sub_target_zero (hZ i hi)
  have hfun : ∀ n ω, (∑ i ∈ s, Z i n ω) - (∑ i ∈ s, L i ω) = ∑ i ∈ s, (Z i n ω - L i ω) := by
    intro n ω
    rw [Finset.sum_sub_distrib]
  exact tendstoInMeasure_of_sub_zero
    (hdiff.congr_left fun n => EventuallyEq.of_eq (funext fun ω => (hfun n ω).symm))

omit [IsProbabilityMeasure P] in
private lemma ennreal_div_two_le_self (ε : ℝ≥0∞) : ε / 2 ≤ ε := by
  calc ε / 2 = (2 : ℝ≥0∞)⁻¹ * ε := ENNReal.div_eq_inv_mul
    _ ≤ 1 * ε := by
        gcongr
        exact ENNReal.inv_le_one.mpr (by norm_num)
    _ = ε := one_mul ε

private lemma exists_bound_measure_ge_of_aemeasurable {f : Ω → ℝ} (hf : AEMeasurable f P)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ P {ω | R ≤ |f ω|} ≤ ε := by
  let B : ℕ → Set Ω := fun m => {ω | (m : ℝ) ≤ |f ω|}
  have hBnull : ∀ m, NullMeasurableSet (B m) P := by
    intro m
    exact hf.nullMeasurableSet_preimage
      (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_id))
  have hBanti : Antitone B := by
    intro m k hmk ω hω
    exact (by exact_mod_cast hmk : (m : ℝ) ≤ (k : ℝ)).trans hω
  have hBempty : (⋂ m, B m) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨m, hm⟩ := exists_nat_gt |f ω|
    exact (not_le_of_gt hm) (h m)
  have hlim : Tendsto (fun m : ℕ => P (B m)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) hBnull hBanti ⟨0, measure_ne_top _ _⟩
    simpa only [Function.comp_def, hBempty, measure_empty] using h
  rw [ENNReal.tendsto_atTop_zero] at hlim
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨m, hm⟩ := hlim (ε / 2) hε2
  refine ⟨(m : ℝ), Nat.cast_nonneg m, ?_⟩
  exact (hm m le_rfl).trans (ennreal_div_two_le_self ε)

private lemma exists_bound_of_tendstoInMeasure_real {Z : ℕ → Ω → ℝ} {L : Ω → ℝ}
    (hZ : TendstoInMeasure P Z atTop L)
    (hZ_meas : ∀ n, AEMeasurable (Z n) P) (hL_meas : AEMeasurable L P)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, P {ω | M ≤ |Z n ω|} ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hconv := hZ 1 (by norm_num : (0 : ℝ≥0∞) < 1)
  rw [ENNReal.tendsto_atTop_zero] at hconv
  obtain ⟨N, hN⟩ := hconv (ε / 2) hε2
  obtain ⟨RL, hRL_nonneg, hRL⟩ := exists_bound_measure_ge_of_aemeasurable hL_meas hε2
  let Rearly : ℕ → ℝ := fun n => if n < N then
    Classical.choose (exists_bound_measure_ge_of_aemeasurable (hZ_meas n) hε2) else 0
  have hRearly_nonneg : ∀ n, 0 ≤ Rearly n := by
    intro n
    by_cases hn : n < N
    · have hn' : Rearly n =
          Classical.choose (exists_bound_measure_ge_of_aemeasurable (hZ_meas n) hε2) := by
        dsimp [Rearly]; simp [hn]
      rw [hn']
      exact (Classical.choose_spec (exists_bound_measure_ge_of_aemeasurable (hZ_meas n) hε2)).1
    · have hn' : Rearly n = 0 := by
        dsimp [Rearly]; simp [hn]
      rw [hn']
  have hRearly_bound : ∀ n < N,
      P {ω | Rearly n ≤ |Z n ω|} ≤ ε / 2 := by
    intro n hn
    have hn' : Rearly n =
        Classical.choose (exists_bound_measure_ge_of_aemeasurable (hZ_meas n) hε2) := by
      dsimp [Rearly]; simp [hn]
    rw [hn']
    exact (Classical.choose_spec (exists_bound_measure_ge_of_aemeasurable (hZ_meas n) hε2)).2
  let S : ℝ := ∑ n ∈ Finset.range N, Rearly n
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun n _ => hRearly_nonneg n
  have hRearly_le_S : ∀ n < N, Rearly n ≤ S := by
    intro n hn
    exact Finset.single_le_sum (f := Rearly) (fun k _ => hRearly_nonneg k) (Finset.mem_range.mpr hn)
  let M : ℝ := max (RL + 1) (S + 1)
  have hM_nonneg : 0 ≤ M := by positivity
  have hM_ge : RL + 1 ≤ M := le_max_left _ _
  refine ⟨M, hM_nonneg, fun n => ?_⟩
  by_cases hn : n < N
  · have hsub : {ω | M ≤ |Z n ω|} ⊆ {ω | Rearly n ≤ |Z n ω|} := by
      intro ω hω
      have hle : Rearly n ≤ M := (hRearly_le_S n hn).trans (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _))
      exact hle.trans hω
    exact (measure_mono hsub).trans ((hRearly_bound n hn).trans (ennreal_div_two_le_self ε))
  · have hNn : N ≤ n := Nat.le_of_not_lt hn
    have hsub : {ω | M ≤ |Z n ω|} ⊆
        {ω | (1 : ℝ≥0∞) ≤ edist (Z n ω) (L ω)} ∪ {ω | RL ≤ |L ω|} := by
      intro ω hω
      by_contra hnot
      have h1 : ¬ (1 : ℝ≥0∞) ≤ edist (Z n ω) (L ω) := fun h => hnot (Or.inl h)
      have h2 : ¬ RL ≤ |L ω| := fun h => hnot (Or.inr h)
      have hedist_lt : edist (Z n ω) (L ω) < ENNReal.ofReal 1 := by
        simpa using lt_of_not_ge h1
      rw [edist_dist] at hedist_lt
      have hdist_lt : dist (Z n ω) (L ω) < 1 := by
        by_contra hge
        have hge' : (1 : ℝ) ≤ dist (Z n ω) (L ω) := le_of_not_gt hge
        have hle_enn : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal (dist (Z n ω) (L ω)) :=
          ENNReal.ofReal_le_ofReal hge'
        rw [ENNReal.ofReal_one] at hle_enn hedist_lt
        exact not_lt_of_ge hle_enn hedist_lt
      have hLlt : |L ω| < RL := lt_of_not_ge h2
      have htri : |Z n ω| ≤ |Z n ω - L ω| + |L ω| := by
        calc |Z n ω| = |(Z n ω - L ω) + L ω| := by ring_nf
          _ ≤ |Z n ω - L ω| + |L ω| := abs_add_le _ _
      have hZlt : |Z n ω| < RL + 1 := by
        have hd : |Z n ω - L ω| = dist (Z n ω) (L ω) := by rw [Real.dist_eq, abs_sub_comm]
        linarith
      have hMle : RL + 1 ≤ M := hM_ge
      exact (not_lt_of_ge hω) (lt_of_lt_of_le hZlt hMle)
    calc P {ω | M ≤ |Z n ω|}
        ≤ P ({ω | (1 : ℝ≥0∞) ≤ edist (Z n ω) (L ω)} ∪ {ω | RL ≤ |L ω|}) :=
          measure_mono hsub
      _ ≤ P {ω | (1 : ℝ≥0∞) ≤ edist (Z n ω) (L ω)} + P {ω | RL ≤ |L ω|} := measure_union_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hN n hNn) hRL
      _ = ε := ENNReal.add_halves ε

end TightnessChunk

section ContinuousItoProof

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] in
/-- A constant sequence converging to zero in measure is zero almost surely. -/
private lemma ae_eq_of_tendstoInMeasure_const_zero {c : Ω → ℝ}
    (h : TendstoInMeasure P (fun (_ : ℕ) ω => c ω) atTop (fun _ => 0)) :
    c =ᵐ[P] fun _ => 0 := by
  obtain ⟨φ, -, hφ⟩ := h.exists_seq_tendsto_ae
  filter_upwards [hφ] with ω hω
  exact (tendsto_nhds_unique hω (tendsto_const_nhds (x := c ω))).symm

private lemma ito_fixed_time_ae (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hXad : ∀ i, Adapted 𝓕 (fun t ω => X t ω i))
    (hXc : ∀ ω, Continuous fun t => X t ω)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {I : Fin d → ℝ≥0 → Ω → ℝ} {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hI : ∀ i, IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω i)
      (fun t ω => partialDeriv i f (X t ω)) (I i))
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω => X t ω i)
      (fun t ω => X t ω j) (C i j)) (t : ℝ≥0) :
    (fun ω => f (X t ω)) =ᵐ[P]
      (fun ω => f (X 0 ω) + ∑ i, I i t ω +
        1 / 2 * ∑ i, ∑ j, finiteVariationIntegral
          (fun s ω => partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω) := by
  classical
  have hXcoord : ∀ s i, Measurable fun ω => X s ω i :=
    fun s i => (hXad i s).mono (𝓕.le s) le_rfl
  have hXmeas_filt : ∀ s : ℝ≥0, Measurable[𝓕 s] (X s) := by
    intro s
    let _ : MeasurableSpace Ω := 𝓕 s
    rw [measurable_pi_iff]
    intro i
    exact hXad i s
  have hXmeas : ∀ s : ℝ≥0, Measurable (X s) := by
    intro s
    rw [measurable_pi_iff]
    intro i
    exact hXcoord s i
  have hpart_cont : ∀ i : Fin d, Continuous (partialDeriv i f) := by
    intro i
    have h1 : ContDiff ℝ 1 (partialDeriv i f) := contDiff_partialDeriv i hf (by norm_num)
    exact h1.continuous
  have h2cont : ∀ i j : Fin d, Continuous (partialDeriv i (partialDeriv j f)) :=
    fun i j => continuous_hessian_entry hf i j
  have hXsm_i : ∀ i : Fin d, IsContinuousSemimartingale 𝓕 P (fun t ω => X t ω i) :=
    fun i => (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 (hI i)).1
  -- First-order sums.
  have hS1_i : ∀ i : Fin d, TendstoInMeasure P (fun n ω =>
      ∑ k ∈ Finset.range (2 ^ n), partialDeriv i f (X (dyadicPartition t n k) ω) *
        (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i))
      atTop (fun ω => I i t ω) := by
    intro i
    have hH_ad : Adapted 𝓕 (fun s ω => partialDeriv i f (X s ω)) := fun s =>
      (hpart_cont i).measurable.comp (hXmeas_filt s)
    have hH_c : ∀ᵐ ω ∂P, Continuous fun s => partialDeriv i f (X s ω) :=
      .of_forall fun ω => (hpart_cont i).comp (hXc ω)
    have hRA := tendstoInMeasure_riemann_integral h𝓕 (hXsm_i i) hH_ad hH_c (hI i)
      (fun n => dyadicPartition_zero t n) (fun n => dyadicPartition_top t n)
      (fun n k _ => dyadicPartition_mono t n (Nat.le_succ k)) (tendsto_dyadicPartition_mesh t)
    have hval := TendstoInMeasure.zero_of_runningSup (P := P) (t := t) hRA
    have hval' : TendstoInMeasure P (fun n ω =>
        (∑ k ∈ Finset.range (2 ^ n), partialDeriv i f (X (dyadicPartition t n k) ω) *
          (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i)) - I i t ω)
        atTop (fun _ => 0) := by
      refine hval.congr_left fun n => EventuallyEq.of_eq (funext fun ω => ?_)
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt := Finset.mem_range.mp hk
      have hle1 : dyadicPartition t n (k + 1) ≤ t := dyadicPartition_le_top t n (Nat.succ_le_of_lt hklt)
      have hle0 : dyadicPartition t n k ≤ t := dyadicPartition_le_top t n (Nat.le_of_lt hklt)
      rw [min_eq_right hle1, min_eq_right hle0]
    exact tendstoInMeasure_of_sub_zero hval'
  have hS1_sum : TendstoInMeasure P (fun n ω => ∑ i : Fin d,
      ∑ k ∈ Finset.range (2 ^ n), partialDeriv i f (X (dyadicPartition t n k) ω) *
        (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i))
      atTop (fun ω => ∑ i : Fin d, I i t ω) :=
    tendstoInMeasure_finset_sum_real Finset.univ fun i _ => hS1_i i
  have hS1_inc : TendstoInMeasure P (fun n ω => firstOrderIncrementSum f X t n ω)
      atTop (fun ω => ∑ i : Fin d, I i t ω) := by
    have heq : ∀ n, (fun ω => ∑ i : Fin d,
        ∑ k ∈ Finset.range (2 ^ n), partialDeriv i f (X (dyadicPartition t n k) ω) *
          (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i)) =ᵐ[P]
        (fun ω => firstOrderIncrementSum f X t n ω) := by
      intro n
      filter_upwards with ω
      simp only [firstOrderIncrementSum]
      rw [Finset.sum_comm]
    exact TendstoInMeasure.congr heq EventuallyEq.rfl hS1_sum
  -- Second-order sums.
  let V2 : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j s ω =>
    partialDeriv i (partialDeriv j f) (X s ω)
  have hV2_ad : ∀ i j, Adapted 𝓕 (fun s ω => V2 i j s ω) := fun i j s =>
    (h2cont i j).measurable.comp (hXmeas_filt s)
  have hV2_c : ∀ i j, ∀ᵐ ω ∂P, Continuous fun s => V2 i j s ω := fun i j =>
    .of_forall fun ω => (h2cont i j).comp (hXc ω)
  have hS2_ij : ∀ i j, TendstoInMeasure P (fun n ω =>
      ∑ k ∈ Finset.range (2 ^ n), V2 i j (dyadicPartition t n k) ω *
        (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) *
        (X (dyadicPartition t n (k + 1)) ω j - X (dyadicPartition t n k) ω j))
      atTop (fun ω => finiteVariationIntegral (fun s ω => V2 i j s ω) (C i j) t ω) := by
    intro i j
    exact tendstoInMeasure_sum_mul_increments h𝓕 (hC i j) (hV2_ad i j) (hV2_c i j)
      (fun n => dyadicPartition_zero t n) (fun n => dyadicPartition_top t n)
      (fun n k _ => dyadicPartition_mono t n (Nat.le_succ k)) (tendsto_dyadicPartition_mesh t)
  have hS2_j : ∀ i : Fin d, TendstoInMeasure P (fun n ω => ∑ j : Fin d,
      ∑ k ∈ Finset.range (2 ^ n), V2 i j (dyadicPartition t n k) ω *
        (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) *
        (X (dyadicPartition t n (k + 1)) ω j - X (dyadicPartition t n k) ω j))
      atTop (fun ω => ∑ j : Fin d, finiteVariationIntegral (fun s ω => V2 i j s ω) (C i j) t ω) :=
    fun i => tendstoInMeasure_finset_sum_real Finset.univ fun j _ => hS2_ij i j
  have hS2_sum : TendstoInMeasure P (fun n ω => ∑ i : Fin d, ∑ j : Fin d,
      ∑ k ∈ Finset.range (2 ^ n), V2 i j (dyadicPartition t n k) ω *
        (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) *
        (X (dyadicPartition t n (k + 1)) ω j - X (dyadicPartition t n k) ω j))
      atTop (fun ω => ∑ i : Fin d, ∑ j : Fin d,
        finiteVariationIntegral (fun s ω => V2 i j s ω) (C i j) t ω) :=
    tendstoInMeasure_finset_sum_real Finset.univ fun i _ => hS2_j i
  have hS2_inc : TendstoInMeasure P (fun n ω => secondOrderIncrementSum f X t n ω)
      atTop (fun ω => ∑ i : Fin d, ∑ j : Fin d,
        finiteVariationIntegral (fun s ω => V2 i j s ω) (C i j) t ω) := by
    have heq : ∀ n, (fun ω => ∑ i : Fin d, ∑ j : Fin d, ∑ k ∈ Finset.range (2 ^ n),
        V2 i j (dyadicPartition t n k) ω *
          (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) *
          (X (dyadicPartition t n (k + 1)) ω j - X (dyadicPartition t n k) ω j)) =ᵐ[P]
        (fun ω => secondOrderIncrementSum f X t n ω) := by
      intro n
      filter_upwards with ω
      simp only [secondOrderIncrementSum]
      calc ∑ i : Fin d, ∑ j : Fin d, ∑ k ∈ Finset.range (2 ^ n),
            partialDeriv i (partialDeriv j f) (X (dyadicPartition t n k) ω) *
              (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) *
              (X (dyadicPartition t n (k + 1)) ω j - X (dyadicPartition t n k) ω j)
          = ∑ i : Fin d, ∑ k ∈ Finset.range (2 ^ n), ∑ j : Fin d,
              partialDeriv i (partialDeriv j f) (X (dyadicPartition t n k) ω) *
                (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) *
                (X (dyadicPartition t n (k + 1)) ω j - X (dyadicPartition t n k) ω j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
        _ = ∑ k ∈ Finset.range (2 ^ n), ∑ i : Fin d, ∑ j : Fin d,
              partialDeriv i (partialDeriv j f) (X (dyadicPartition t n k) ω) *
                (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) *
                (X (dyadicPartition t n (k + 1)) ω j - X (dyadicPartition t n k) ω j) := by
            rw [Finset.sum_comm]
    exact TendstoInMeasure.congr heq EventuallyEq.rfl hS2_sum
  let L2 : Ω → ℝ := fun ω => (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
    finiteVariationIntegral (fun s ω => V2 i j s ω) (C i j) t ω
  have hS2_half : TendstoInMeasure P (fun n ω => (1 / 2) * secondOrderIncrementSum f X t n ω)
      atTop L2 := by
    have hdiff0 : TendstoInMeasure P (fun n ω => (1 / 2) * (secondOrderIncrementSum f X t n ω -
        ∑ i : Fin d, ∑ j : Fin d, finiteVariationIntegral (fun s ω => V2 i j s ω) (C i j) t ω))
        atTop (fun _ => 0) :=
      tendstoInMeasure_zero_const_mul_real (1 / 2) (tendstoInMeasure_sub_target_zero hS2_inc)
    have heq : ∀ n, (fun ω => (1 / 2) * (secondOrderIncrementSum f X t n ω -
        ∑ i : Fin d, ∑ j : Fin d, finiteVariationIntegral (fun s ω => V2 i j s ω) (C i j) t ω)) =ᵐ[P]
        (fun ω => (1 / 2) * secondOrderIncrementSum f X t n ω - L2 ω) := by
      intro n
      filter_upwards with ω
      simp only [L2]
      ring
    exact tendstoInMeasure_of_sub_zero (hdiff0.congr_left heq)
  -- Third-order (remainder) term.
  let Q : ℕ → Ω → ℝ := fun n ω => squareIncrementSum X t n ω
  let C0 : ℝ := (1 / 2) * (d : ℝ) ^ 2
  let Y : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (C0 * stepModulus f t X n ω)
  let S3 : ℕ → Ω → ℝ := fun n ω =>
    f (X t ω) - f (X 0 ω) - firstOrderIncrementSum f X t n ω - (1 / 2) * secondOrderIncrementSum f X t n ω
  have hQ_nonneg : ∀ n ω, 0 ≤ Q n ω := by
    intro n ω
    simp only [Q, squareIncrementSum]
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQ_conv : TendstoInMeasure P Q atTop (fun ω => ∑ i : Fin d, C i i t ω) := by
    have hQ_i : ∀ i : Fin d, TendstoInMeasure P (fun n ω =>
        ∑ k ∈ Finset.range (2 ^ n),
          (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) ^ 2)
        atTop (fun ω => C i i t ω) := by
      intro i
      have hraw := tendstoInMeasure_sum_increments h𝓕 (hC i i)
        (fun n => dyadicPartition_zero t n) (fun n => dyadicPartition_top t n)
        (fun n k _ => dyadicPartition_mono t n (Nat.le_succ k)) (tendsto_dyadicPartition_mesh t)
      refine hraw.congr_left fun n => EventuallyEq.of_eq (funext fun ω => ?_)
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hQ_sum : TendstoInMeasure P (fun n ω => ∑ i : Fin d, ∑ k ∈ Finset.range (2 ^ n),
        (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) ^ 2)
        atTop (fun ω => ∑ i : Fin d, C i i t ω) :=
      tendstoInMeasure_finset_sum_real Finset.univ fun i _ => hQ_i i
    have heq : ∀ n, (fun ω => ∑ i : Fin d, ∑ k ∈ Finset.range (2 ^ n),
        (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) ^ 2) =ᵐ[P] Q n := by
      intro n
      filter_upwards with ω
      simp only [Q, squareIncrementSum]
      rw [Finset.sum_comm]
    exact TendstoInMeasure.congr heq EventuallyEq.rfl hQ_sum
  have hQ_meas : ∀ n, AEMeasurable (Q n) P := by
    intro n
    have hmeas : Measurable (Q n) := by
      simp only [Q, squareIncrementSum]
      refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun i _ => ?_
      exact ((hXcoord _ i).sub (hXcoord _ i)).pow_const 2
    exact hmeas.aemeasurable
  have hC_meas : ∀ i, Measurable (C i i t) := by
    intro i
    have hCdec := isContinuousSemimartingaleDecomposition_of_covariation (hC i i)
    exact (hCdec.adapted t).mono (𝓕.le t) le_rfl
  have hLQ_meas : AEMeasurable (fun ω => ∑ i : Fin d, C i i t ω) P :=
    (Finset.measurable_sum Finset.univ fun i _ => hC_meas i).aemeasurable
  have hZ_tight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      ∀ n, P {ω | M ≤ ENNReal.ofReal (Q n ω)} ≤ ε := by
    intro ε hε
    obtain ⟨Mreal, -, hMreal⟩ :=
      exists_bound_of_tendstoInMeasure_real hQ_conv hQ_meas hLQ_meas hε
    refine ⟨ENNReal.ofReal Mreal + 1, ?_, fun n => ?_⟩
    · exact (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩).ne
    · have hsub : {ω | ENNReal.ofReal Mreal + 1 ≤ ENNReal.ofReal (Q n ω)} ⊆
          {ω | Mreal ≤ |Q n ω|} := by
        intro ω hω
        have hQnn := hQ_nonneg n ω
        have hle : ENNReal.ofReal Mreal ≤ ENNReal.ofReal (Q n ω) :=
          (le_add_right le_rfl).trans hω
        have hMleQ : Mreal ≤ Q n ω := (ENNReal.ofReal_le_ofReal_iff hQnn).mp hle
        simpa [abs_of_nonneg hQnn] using hMleQ
      exact (measure_mono hsub).trans (hMreal n)
  have hY_meas : ∀ n, AEMeasurable (Y n) P := fun n =>
    (((measurable_stepModulus hf t X n hXmeas).const_mul C0).ennreal_ofReal).aemeasurable
  have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 0) := by
    filter_upwards with ω
    have hCm : Tendsto (fun n => C0 * stepModulus f t X n ω) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C0)).mul
        (stepModulus_tendsto_zero hf t X ω (hXc ω))
    have hcont := ENNReal.continuous_ofReal.tendsto (0 : ℝ)
    simpa [Function.comp_def, Y] using hcont.comp hCm
  have hY_tendsto : TendstoInMeasure P Y atTop (fun _ => 0) :=
    tendstoInMeasure_zero_of_ae hY_meas hY_ae
  have hprod : TendstoInMeasure P (fun n ω => ENNReal.ofReal (Q n ω) * Y n ω)
      atTop (fun _ => 0) :=
    tendstoInMeasure_zero_mul hZ_tight hY_tendsto
  have hS3_bound : ∀ n ω, ‖S3 n ω‖ₑ ≤ ENNReal.ofReal (Q n ω) * Y n ω := by
    intro n ω
    have hQnn := hQ_nonneg n ω
    have hw_nn := stepModulus_nonneg hf t X n ω
    have hb := abs_taylor_remainder_le hf t X n ω
    calc ‖S3 n ω‖ₑ = ENNReal.ofReal |S3 n ω| := Real.enorm_eq_ofReal_abs _
      _ ≤ ENNReal.ofReal (Q n ω * (C0 * stepModulus f t X n ω)) := by
        apply ENNReal.ofReal_le_ofReal
        calc |S3 n ω|
            ≤ (1 / 2) * stepModulus f t X n ω * ((d : ℝ) ^ 2 * Q n ω) := hb
          _ = Q n ω * (C0 * stepModulus f t X n ω) := by dsimp [C0]; ring
      _ = ENNReal.ofReal (Q n ω) * Y n ω := by
        rw [ENNReal.ofReal_mul hQnn]
  have hS3_enorm : TendstoInMeasure P (fun n ω => ‖S3 n ω‖ₑ) atTop (fun _ => 0) :=
    tendstoInMeasure_zero_of_le (fun n => Eventually.of_forall fun ω => hS3_bound n ω) hprod
  have hS3 : TendstoInMeasure P S3 atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_enorm]
    intro ε hε _
    have h := hS3_enorm ε hε
    simpa using h
  -- Combine the three limits.
  let L1 : Ω → ℝ := fun ω => ∑ i : Fin d, I i t ω
  let c : Ω → ℝ := fun ω => f (X t ω) - (f (X 0 ω) + L1 ω + L2 ω)
  have hconst : TendstoInMeasure P (fun (_ : ℕ) ω => c ω) atTop (fun _ => 0) := by
    have hS1diff : TendstoInMeasure P (fun n ω => firstOrderIncrementSum f X t n ω - L1 ω)
        atTop (fun _ => 0) :=
      tendstoInMeasure_sub_target_zero hS1_inc
    have hHalfDiff : TendstoInMeasure P
        (fun n ω => (1 / 2) * secondOrderIncrementSum f X t n ω - L2 ω) atTop (fun _ => 0) :=
      tendstoInMeasure_sub_target_zero hS2_half
    have hsum := tendstoInMeasure_zero_add_real
      (tendstoInMeasure_zero_add_real hS3 hS1diff) hHalfDiff
    have heq : ∀ n, (fun ω => S3 n ω + (firstOrderIncrementSum f X t n ω - L1 ω) +
        ((1 / 2) * secondOrderIncrementSum f X t n ω - L2 ω)) =ᵐ[P] (fun ω => c ω) := by
      intro n
      filter_upwards with ω
      simp only [S3, c]
      ring
    exact TendstoInMeasure.congr heq EventuallyEq.rfl hsum
  have hc_ae : c =ᵐ[P] fun _ => 0 := ae_eq_of_tendstoInMeasure_const_zero hconst
  filter_upwards [hc_ae] with ω hω
  simp only [c, L1, L2, V2] at hω ⊢
  linarith

private lemma ito_formula_continuous (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hXad : ∀ i, Adapted 𝓕 (fun t ω => X t ω i))
    (hXc : ∀ ω, Continuous fun t => X t ω)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {I : Fin d → ℝ≥0 → Ω → ℝ} {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hI : ∀ i, IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω i)
      (fun t ω => partialDeriv i f (X t ω)) (I i))
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω => X t ω i)
      (fun t ω => X t ω j) (C i j)) :
    Indistinguishable P (fun t ω => f (X t ω))
      (fun t ω => f (X 0 ω) + ∑ i, I i t ω +
        1 / 2 * ∑ i, ∑ j, finiteVariationIntegral
          (fun s ω => partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω) := by
  classical
  have hXcoord : ∀ s i, Measurable fun ω => X s ω i :=
    fun s i => (hXad i s).mono (𝓕.le s) le_rfl
  have hXmeas_filt : ∀ s : ℝ≥0, Measurable[𝓕 s] (X s) := by
    intro s
    let _ : MeasurableSpace Ω := 𝓕 s
    rw [measurable_pi_iff]
    intro i
    exact hXad i s
  have hLcont : ∀ᵐ ω ∂P, Continuous fun t => f (X t ω) :=
    .of_forall fun ω => hf.continuous.comp (hXc ω)
  have h2cont : ∀ i j : Fin d, Continuous (partialDeriv i (partialDeriv j f)) :=
    fun i j => continuous_hessian_entry hf i j
  have hI_cont : ∀ i, ∀ᵐ ω ∂P, Continuous fun t => I i t ω := by
    intro i
    obtain ⟨M, A, hdec⟩ := (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 (hI i)).2
    exact IsContinuousSemimartingaleDecomposition.continuous_ae hdec
  have hI_sum_cont : ∀ᵐ ω ∂P, Continuous fun t => ∑ i : Fin d, I i t ω := by
    filter_upwards [ae_all_iff.mpr hI_cont] with ω hω
    exact continuous_finsetSum Finset.univ fun i _ => hω i
  let V2 : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j s ω =>
    partialDeriv i (partialDeriv j f) (X s ω)
  have hFV_cont : ∀ i j, ∀ᵐ ω ∂P, Continuous fun t =>
      finiteVariationIntegral (fun s ω => V2 i j s ω) (C i j) t ω := by
    intro i j
    have hV_ad : Adapted 𝓕 (fun t ω => V2 i j t ω) := fun t =>
      (h2cont i j).measurable.comp (hXmeas_filt t)
    have hV_cont : ∀ ω, Continuous fun t => V2 i j t ω := fun ω =>
      (h2cont i j).comp (hXc ω)
    have hV_prog : IsStronglyProgressive 𝓕 (fun t ω => V2 i j t ω) :=
      isStronglyProgressive_of_isRightContinuous hV_ad.stronglyAdapted
        (fun ω => (hV_cont ω).isRightContinuous)
    have hV_bound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ C0 : ℝ, ∀ s ≤ t, |V2 i j s ω| ≤ C0 :=
      eventually_locally_bounded_of_ae_continuous (.of_forall hV_cont)
    have hC_saved := hC i j
    obtain ⟨M, A, N, B, hXdec, hYdec, hMN⟩ := hC_saved
    have hMv : IsMartingaleIntegrand 𝓕 P M (fun t ω => V2 i j t ω) :=
      isMartingaleIntegrand_of_bounded h𝓕 hXdec.isContinuousLocalMartingale hV_prog hV_bound
    have hVvar : IsVariationIntegrand 𝓕 P (C i j) (fun t ω => V2 i j t ω) :=
      isVariationIntegrand_covariation h𝓕 hXdec.isContinuousLocalMartingale
        hYdec.isContinuousLocalMartingale hMv hMN
    have hCdec := isContinuousSemimartingaleDecomposition_of_covariation (hC i j)
    have hC_cont := IsContinuousSemimartingaleDecomposition.continuous_ae hCdec
    exact (finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓕 hCdec.adapted hC_cont
      hCdec.hasLocallyFiniteVariation hVvar).2.1
  have hFV_sum_cont : ∀ᵐ ω ∂P, Continuous fun t =>
      ∑ i : Fin d, ∑ j : Fin d, finiteVariationIntegral (fun s ω => V2 i j s ω) (C i j) t ω := by
    have hpair : ∀ p : Fin d × Fin d, ∀ᵐ ω ∂P, Continuous fun t =>
        finiteVariationIntegral (fun s ω => V2 p.1 p.2 s ω) (C p.1 p.2) t ω :=
      fun p => hFV_cont p.1 p.2
    filter_upwards [ae_all_iff.mpr hpair] with ω hω
    exact continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => hω (i, j)
  have hRcont : ∀ᵐ ω ∂P, Continuous fun t =>
      f (X 0 ω) + ∑ i, I i t ω +
        1 / 2 * ∑ i, ∑ j, finiteVariationIntegral
          (fun s ω => partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω := by
    filter_upwards [hI_sum_cont, hFV_sum_cont] with ω h1 h2
    exact (continuous_const.add h1).add (continuous_const.mul h2)
  exact indistinguishable_of_forall_ae_eq hLcont hRcont fun t =>
    ito_fixed_time_ae h𝓕 hXad hXc hf hI hC t

end ContinuousItoProof

section Itos

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 18.18 (Itô): for a continuous semi-martingale `X` in `ℝ^d` and `f` of
class `C²`, `f (X) = f (X_0) + ∑_i ∂_i f (X) · X^i + (1/2) ∑_{i, j} ∂²_{ij} f (X) · [X^i, X^j]`,
almost surely at all times together. Here `I i = ∂_i f (X) · X^i` and `C i j = [X^i, X^j]`. The
integrals exist by `exists_isSemimartingaleIntegral_of_continuous`, and those of the last sum are
Stieltjes integrals, for each `ω`. -/
theorem ito_formula (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorContinuousSemimartingale 𝓕 P X) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {I : Fin d → ℝ≥0 → Ω → ℝ} {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hI : ∀ i, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ partialDeriv i f (X t ω)) (I i))
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j)) :
    Indistinguishable P (fun t ω ↦ f (X t ω)) fun t ω ↦ f (X 0 ω) + ∑ i, I i t ω +
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω := by
  classical
  have hX_coord_ad : ∀ i, StronglyAdapted 𝓕 (fun t ω => X t ω i) := by
    intro i
    obtain ⟨M, A, hdec⟩ := hX i
    exact hdec.adapted.stronglyAdapted
  have hX_ae_cont : ∀ i, ∀ᵐ ω ∂P, Continuous fun t => X t ω i := by
    intro i
    obtain ⟨M, A, hdec⟩ := hX i
    exact IsContinuousSemimartingaleDecomposition.continuous_ae hdec
  choose Y hYad hYc hYind using fun i =>
    exists_continuous_indistinguishable h𝓕 (hX_coord_ad i) (hX_ae_cont i)
  let X' : ℝ≥0 → Ω → Fin d → ℝ := fun t ω i => Y i t ω
  have hX'ind : Indistinguishable P X X' := by
    have hall := ae_all_iff.mpr hYind
    filter_upwards [hall] with ω hω t
    funext i
    exact hω i t
  have hX'ad : ∀ i, Adapted 𝓕 (fun t ω => X' t ω i) := fun i => (hYad i).adapted
  have hX'c : ∀ ω, Continuous fun t => X' t ω := by
    intro ω
    exact continuous_pi fun i => hYc i ω
  have hI' : ∀ i, IsSemimartingaleIntegral 𝓕 P (fun t ω => X' t ω i)
      (fun t ω => partialDeriv i f (X' t ω)) (I i) := by
    intro i
    obtain ⟨M, A, V', I', hXdec, hIstoch, hAV, hVV, hYindI⟩ := hI i
    have hae : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω,
        partialDeriv i f (X s ω) = partialDeriv i f (X' s ω) := by
      filter_upwards [hX'ind] with ω hω
      exact ae_of_all _ fun s => by rw [hω s]
    have hI_ae : IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω i)
        (fun t ω => partialDeriv i f (X' t ω)) (I i) :=
      IsSemimartingaleIntegral.congr_ae h𝓕 hXdec (hI i) hae
    exact IsSemimartingaleIntegral.congr h𝓕 hI_ae (hYind i) (Indistinguishable.refl P (I i))
  have hC' : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω => X' t ω i)
      (fun t ω => X' t ω j) (C i j) := fun i j =>
    isSemimartingaleCovariation_congr h𝓕 (hC i j) (hYind i) (hYind j)
      (Indistinguishable.refl P (C i j))
  have hmain := ito_formula_continuous h𝓕 hX'ad hX'c hf hI' hC'
  have hLHS : Indistinguishable P (fun t ω => f (X t ω)) (fun t ω => f (X' t ω)) :=
    hX'ind.fun_comp f
  have hRHS : Indistinguishable P
      (fun t ω => f (X' 0 ω) + ∑ i, I i t ω +
        1 / 2 * ∑ i, ∑ j, finiteVariationIntegral
          (fun s ω => partialDeriv i (partialDeriv j f) (X' s ω)) (C i j) t ω)
      (fun t ω => f (X 0 ω) + ∑ i, I i t ω +
        1 / 2 * ∑ i, ∑ j, finiteVariationIntegral
          (fun s ω => partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω) := by
    have hFV : ∀ i j, Indistinguishable P
        (fun t ω => finiteVariationIntegral
          (fun s ω => partialDeriv i (partialDeriv j f) (X' s ω)) (C i j) t ω)
        (fun t ω => finiteVariationIntegral
          (fun s ω => partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω) := by
      intro i j
      filter_upwards [hX'ind] with ω hω t
      have hfun : (fun s => partialDeriv i (partialDeriv j f) (X' s ω)) =
          fun s => partialDeriv i (partialDeriv j f) (X s ω) := by
        funext s
        rw [← hω s]
      simp only [finiteVariationIntegral]
      rw [hfun]
    have hpair := ae_all_iff.mpr fun p : Fin d × Fin d => hFV p.1 p.2
    filter_upwards [hX'ind, hpair] with ω hXω hFVω t
    have h0 : f (X' 0 ω) = f (X 0 ω) := by rw [hXω 0]
    have hsum : (∑ i : Fin d, ∑ j : Fin d, finiteVariationIntegral
          (fun s ω => partialDeriv i (partialDeriv j f) (X' s ω)) (C i j) t ω) =
        (∑ i : Fin d, ∑ j : Fin d, finiteVariationIntegral
          (fun s ω => partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact hFVω (i, j) t
    rw [h0, hsum]
  exact hLHS.trans (hmain.trans hRHS)

set_option linter.unusedSectionVars false in
/-- [kallenberg2021], formula (11) of Chapter 18, the case `d = 1` of Theorem 18.18:
`f (X) = f (X_0) + f' (X) · X + (1/2) f'' (X) · [X]`. -/
theorem ito_formula_real (h𝓕 : 𝓕.IsCompleteFor P) {X I Q : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hI : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ deriv f (X t ω)) I) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    Indistinguishable P (fun t ω ↦ f (X t ω)) fun t ω ↦
      f (X 0 ω) + I t ω + 1 / 2 * finiteVariationIntegral (fun s ω ↦ deriv (deriv f) (X s ω)) Q t ω := by
  classical
  let Xv : ℝ≥0 → Ω → Fin 1 → ℝ := fun t ω _ => X t ω
  let F : (Fin 1 → ℝ) → ℝ := fun y => f (y 0)
  let Ifam : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ => I
  let C : Fin 1 → Fin 1 → ℝ≥0 → Ω → ℝ := fun _ _ => Q
  have hF : ContDiff ℝ 2 F :=
    hf.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1))
  have hX_sm : IsContinuousSemimartingale 𝓕 P X :=
    (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI).1
  have hXv : IsVectorContinuousSemimartingale 𝓕 P Xv := by
    intro i
    simpa [Xv] using hX_sm
  have hpartial : ∀ y : Fin 1 → ℝ, partialDeriv 0 F y = deriv f (y 0) := by
    intro y
    have hFdiff : DifferentiableAt ℝ F y := (hF.differentiable (by simp)) y
    rw [(partialDeriv_spec (f := F)).1 y 0 hFdiff]
    have hfun : (fun h : ℝ => F (Function.update y 0 h)) = f := by
      funext h
      simp [F, Function.update]
    rw [hfun]
  have hpartial2 : ∀ y : Fin 1 → ℝ,
      partialDeriv 0 (partialDeriv 0 F) y = deriv (deriv f) (y 0) := by
    intro y
    have hfun : partialDeriv 0 F = fun z : Fin 1 → ℝ => deriv f (z 0) := funext hpartial
    rw [hfun]
    have hproj : DifferentiableAt ℝ (fun z : Fin 1 → ℝ => z 0) y :=
      ((contDiff_apply ℝ (n := 2) (fun _ : Fin 1 => ℝ) (0 : Fin 1)).differentiable (by simp)) y
    have hGdiff : DifferentiableAt ℝ (fun z : Fin 1 → ℝ => deriv f (z 0)) y :=
      (hf.differentiable_deriv_two.differentiableAt).comp y hproj
    rw [(partialDeriv_spec (f := fun z : Fin 1 → ℝ => deriv f (z 0))).1 y 0 hGdiff]
    have hcomp : (fun h : ℝ => deriv f ((Function.update y 0 h) 0)) = deriv f := by
      funext h
      simp [Function.update]
    rw [hcomp]
  have hIv : ∀ i : Fin 1, IsSemimartingaleIntegral 𝓕 P (fun t ω => Xv t ω i)
      (fun t ω => partialDeriv i F (Xv t ω)) (Ifam i) := by
    intro i
    fin_cases i
    simpa [Xv, hpartial, Ifam] using hI
  have hCv : ∀ i j : Fin 1, IsSemimartingaleCovariation 𝓕 P (fun t ω => Xv t ω i)
      (fun t ω => Xv t ω j) (C i j) := by
    intro i j
    fin_cases i
    fin_cases j
    simpa [Xv, C] using hQ
  have hmain := ito_formula h𝓕 hXv hF hIv hCv
  have hL : Indistinguishable P (fun t ω => f (X t ω)) (fun t ω => F (Xv t ω)) := by
    filter_upwards with ω t
    simp [F, Xv]
  have hRHS_eq : ∀ (t : ℝ≥0) (ω : Ω),
      (F (Xv 0 ω) + ∑ i : Fin 1, Ifam i t ω +
        1 / 2 * ∑ i : Fin 1, ∑ j : Fin 1,
          finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j F) (Xv s ω)) (C i j) t ω)
      = f (X 0 ω) + I t ω +
        1 / 2 * finiteVariationIntegral (fun s ω => deriv (deriv f) (X s ω)) Q t ω := by
    intro t ω
    simp only [Fin.sum_univ_one]
    have hfun : (fun s ω => partialDeriv 0 (partialDeriv 0 F) (Xv s ω)) =
        fun s ω => deriv (deriv f) (X s ω) := by
      funext s ω
      simp [Xv, hpartial2]
    rw [hfun]
  have hRHS : Indistinguishable P
      (fun t ω => F (Xv 0 ω) + ∑ i : Fin 1, Ifam i t ω +
        1 / 2 * ∑ i : Fin 1, ∑ j : Fin 1,
          finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j F) (Xv s ω)) (C i j) t ω)
      (fun t ω => f (X 0 ω) + I t ω +
        1 / 2 * finiteVariationIntegral (fun s ω => deriv (deriv f) (X s ω)) Q t ω) := by
    filter_upwards with ω t
    exact hRHS_eq t ω
  exact hL.trans (hmain.trans hRHS)

end Itos

end Kallenberg.Internal.StochasticCalculus
