/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Auxiliary results ([kallenberg2021], 5.31, 5.32, 5.33)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.StrongLaws`. -/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Kallenberg.Internal.LimitTheorems

/-- The expectation of the distance between two random elements, truncated at one. -/
noncomputable def truncDistIntegral {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] (μ : Measure Ω) (F G : Ω → S) : ℝ :=
  ∫ ω, min (dist (F ω) (G ω)) 1 ∂μ

/-- Truncated distances are integrable on finite measure spaces. -/
theorem integrable_min_dist {Ω S : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F G : Ω → S}
    (hF : Measurable F) (hG : Measurable G) :
    Integrable (fun ω ↦ min (dist (F ω) (G ω)) 1) μ := by
  apply (integrable_const (1 : ℝ)).mono' ((hF.dist hG).min measurable_const).aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_of_nonneg (le_min dist_nonneg zero_le_one)]
  exact min_le_right _ _

/-- A truncated-distance integral is nonnegative. -/
theorem truncDistIntegral_nonneg {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] (μ : Measure Ω) (F G : Ω → S) :
    0 ≤ truncDistIntegral μ F G := by
  apply integral_nonneg
  intro ω
  exact le_min dist_nonneg zero_le_one

/-- A truncated distance is symmetric. -/
theorem truncDistIntegral_comm {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] (μ : Measure Ω) (F G : Ω → S) :
    truncDistIntegral μ F G = truncDistIntegral μ G F := by
  unfold truncDistIntegral
  congr with ω
  rw [dist_comm]

/-- The triangle inequality for truncated-distance integrals. -/
theorem truncDistIntegral_le_add {Ω S : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F G H : Ω → S}
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H) :
    truncDistIntegral μ F H ≤ truncDistIntegral μ F G + truncDistIntegral μ G H := by
  have hpoint (ω : Ω) : min (dist (F ω) (H ω)) 1 ≤
      min (dist (F ω) (G ω)) 1 + min (dist (G ω) (H ω)) 1 := by
    simp only [min_def]
    split_ifs <;>
      linarith [dist_triangle (F ω) (G ω) (H ω),
        dist_nonneg (x := F ω) (y := G ω), dist_nonneg (x := G ω) (y := H ω),
        dist_nonneg (x := F ω) (y := H ω)]
  calc
    truncDistIntegral μ F H ≤
        ∫ ω, min (dist (F ω) (G ω)) 1 + min (dist (G ω) (H ω)) 1 ∂μ := by
      apply integral_mono (integrable_min_dist hF hH)
        ((integrable_min_dist hF hG).add (integrable_min_dist hG hH))
      exact hpoint
    _ = truncDistIntegral μ F G + truncDistIntegral μ G H := by
      simp [truncDistIntegral, integral_add (integrable_min_dist hF hG)
        (integrable_min_dist hG hH)]

/-- On a finite measure space, convergence in measure is equivalent to vanishing
truncated-distance integrals. -/
theorem tendstoInMeasure_iff_truncDistIntegral {Ω S : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → S} {Z : Ω → S}
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z) :
    TendstoInMeasure μ X atTop Z ↔
      Tendsto (fun n ↦ truncDistIntegral μ (X n) Z) atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable (fun ω ↦ min (dist (X n ω) (Z ω)) 1) :=
    ((hX n).dist hZ).min measurable_const
  have hnonneg (n : ℕ) (ω : Ω) : 0 ≤ min (dist (X n ω) (Z ω)) 1 :=
    le_min dist_nonneg zero_le_one
  have hbound (n : ℕ) (ω : Ω) : ‖min (dist (X n ω) (Z ω)) 1‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hnonneg n ω)]
    exact min_le_right _ _
  have hi (n : ℕ) : Integrable (fun ω ↦ min (dist (X n ω) (Z ω)) 1) μ :=
    integrable_min_dist (hX n) hZ
  constructor
  · intro h
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, _, hae⟩ := (h.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have hd := tendsto_integral_of_dominated_convergence
      (μ := μ) (F := fun n ω ↦ min (dist (X (ns (ms n)) ω) (Z ω)) 1)
      (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hm _).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ Eventually.of_forall (hbound _)) ?_
    · simpa [truncDistIntegral] using hd
    · filter_upwards [hae] with ω hω
      simpa using
        (hω.dist (tendsto_const_nhds (x := Z ω))).min (tendsto_const_nhds (x := (1 : ℝ)))
  · intro h
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    have hc : 0 < min ε 1 := lt_min hε zero_lt_one
    have hlim := h.div_const (min ε 1)
    simp only [zero_div] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ measureReal_nonneg)
    intro n
    apply (le_div_iff₀ hc).mpr
    have hb := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall (hnonneg n)) (hi n) (min ε 1)
    calc
      μ.real {ω | ε ≤ dist (X n ω) (Z ω)} * min ε 1 ≤
          μ.real {ω | min ε 1 ≤ min (dist (X n ω) (Z ω)) 1} * min ε 1 := by
        apply mul_le_mul_of_nonneg_right _ hc.le
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        exact min_le_min (show ε ≤ dist (X n ω) (Z ω) from hω) le_rfl
      _ ≤ _ := by simpa only [mul_comm, truncDistIntegral] using hb

section ProbabilityLimit

variable {V Ω S : Type*} [MeasurableSpace V] [MeasurableSpace Ω]
  [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [CompleteSpace S]
  [SeparableSpace S] [Nonempty S]
  (κ : Kernel V Ω) [IsMarkovKernel κ]
  (X : ℕ → V × Ω → S)

/-- The integral measuring distance between two stages of a measurable process. -/
noncomputable def pairDistIntegral (v : V) (m n : ℕ) : ℝ :=
  truncDistIntegral (κ v) (fun ω ↦ X m (v, ω)) (fun ω ↦ X n (v, ω))

omit [Nonempty S] in
/-- The pairwise truncated-distance integrals are measurable in the parameter. -/
theorem measurable_pairDistIntegral (hX : ∀ n, Measurable (X n)) (m n : ℕ) :
    Measurable (fun v ↦ pairDistIntegral κ X v m n) := by
  apply StronglyMeasurable.measurable
  exact StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
    (((hX m).dist (hX n)).min measurable_const).stronglyMeasurable

/-- The property that a stage controls all later stages at a prescribed geometric rate. -/
def ProbabilityLimitGood (v : V) (N k : ℕ) : Prop :=
  ∀ m ≥ N, ∀ n ≥ N, pairDistIntegral κ X v m n ≤ (((1 : ℝ) / 2) ^ k) ^ 2

/-- Parameters at which a measurable geometric-rate subsequence can be selected. -/
def probabilityLimitDomain : Set V :=
  {v | ∀ k, ∃ N, ProbabilityLimitGood κ X v N k}

/-- The successor choice, with a measurable fallback when no suitable index exists. -/
noncomputable def probabilityLimitNext (v : V) (lower k : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ N, (lower < N ∧ ProbabilityLimitGood κ X v N k) ∨
    ((¬ ∃ N, lower < N ∧ ProbabilityLimitGood κ X v N k) ∧ N = 0) by
    classical
    by_cases h : ∃ N, lower < N ∧ ProbabilityLimitGood κ X v N k
    · obtain ⟨N, hN⟩ := h
      exact ⟨N, Or.inl hN⟩
    · exact ⟨0, Or.inr ⟨h, rfl⟩⟩)

omit [Nonempty S] in
/-- Good-index predicates are measurable. -/
theorem measurableSet_probabilityLimitGood (hX : ∀ n, Measurable (X n)) (N k : ℕ) :
    MeasurableSet {v | ProbabilityLimitGood κ X v N k} := by
  have hset : {v | ProbabilityLimitGood κ X v N k} = ⋂ m, ⋂ n,
      {v | N ≤ m → N ≤ n → pairDistIntegral κ X v m n ≤ (((1 : ℝ) / 2) ^ k) ^ 2} := by
    ext v
    simp only [ProbabilityLimitGood, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h m n hm hn
      exact h m hm n hn
    · intro h m hm n hn
      exact h m n hm hn
  rw [hset]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iInter
  intro n
  by_cases hm : N ≤ m
  · by_cases hn : N ≤ n
    · simpa [hm, hn] using
        measurableSet_le (measurable_pairDistIntegral κ X hX m n) measurable_const
    · simp [hn]
  · simp [hm]

omit [Nonempty S] in
/-- The successor choice is measurable. -/
theorem measurable_probabilityLimitNext (hX : ∀ n, Measurable (X n))
    (lower : V → ℕ) (hlower : Measurable lower) (k : ℕ) :
    Measurable (fun v ↦ probabilityLimitNext κ X v (lower v) k) := by
  classical
  have hgood (N : ℕ) : MeasurableSet {v | ProbabilityLimitGood κ X v N k} :=
    measurableSet_probabilityLimitGood κ X hX N k
  have hmain (N : ℕ) :
      MeasurableSet {v | lower v < N ∧ ProbabilityLimitGood κ X v N k} :=
    MeasurableSet.inter (measurableSet_lt hlower measurable_const) (hgood N)
  have hex : MeasurableSet {v | ∃ N, lower v < N ∧ ProbabilityLimitGood κ X v N k} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion hmain
  apply measurable_find
  intro N
  have hz : MeasurableSet {v : V | N = 0} := by
    by_cases h : N = 0
    · have heq : {v : V | N = 0} = Set.univ := by ext; simp [h]
      rw [heq]
      exact MeasurableSet.univ
    · have heq : {v : V | N = 0} = (∅ : Set V) := by ext; simp [h]
      rw [heq]
      exact MeasurableSet.empty
  exact MeasurableSet.union (hmain N) (MeasurableSet.inter hex.compl hz)

omit [MeasurableSpace S] [BorelSpace S] [CompleteSpace S] [SeparableSpace S] [Nonempty S]
  [IsMarkovKernel κ] in
/-- On the convergence domain, the selected successor is strictly larger and satisfies the
required bound. -/
theorem probabilityLimitNext_spec {v : V} (hv : v ∈ probabilityLimitDomain κ X)
    (lower k : ℕ) :
    lower < probabilityLimitNext κ X v lower k ∧
      ProbabilityLimitGood κ X v (probabilityLimitNext κ X v lower k) k := by
  classical
  obtain ⟨N, hN⟩ := hv k
  have hmain : ∃ M, lower < M ∧ ProbabilityLimitGood κ X v M k := by
    refine ⟨max N (lower + 1), lt_of_lt_of_le (Nat.lt_succ_self lower) (le_max_right _ _), ?_⟩
    intro m hm n hn
    exact hN m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have hspec := Nat.find_spec (show ∃ M, (lower < M ∧ ProbabilityLimitGood κ X v M k) ∨
    ((¬ ∃ M, lower < M ∧ ProbabilityLimitGood κ X v M k) ∧ M = 0) from by
    by_cases h : ∃ M, lower < M ∧ ProbabilityLimitGood κ X v M k
    · obtain ⟨M, hM⟩ := h
      exact ⟨M, Or.inl hM⟩
    · exact ⟨0, Or.inr ⟨h, rfl⟩⟩)
  change (lower < Nat.find _ ∧ ProbabilityLimitGood κ X v (Nat.find _) k) ∨ _ at hspec
  exact hspec.resolve_right (fun h ↦ h.1 hmain)

/-- The canonical measurable subsequence associated with a process. -/
noncomputable def probabilityLimitIndex (v : V) : ℕ → ℕ
  | 0 => probabilityLimitNext κ X v 0 0
  | k + 1 => probabilityLimitNext κ X v (probabilityLimitIndex v k + 1) (k + 1)

omit [Nonempty S] in
/-- Every canonical index is measurable in the parameter. -/
theorem measurable_probabilityLimitIndex (hX : ∀ n, Measurable (X n)) (k : ℕ) :
    Measurable (fun v ↦ probabilityLimitIndex κ X v k) := by
  induction k with
  | zero =>
    change Measurable (fun v ↦ probabilityLimitNext κ X v 0 0)
    exact measurable_probabilityLimitNext κ X hX (fun _ ↦ 0) measurable_const 0
  | succ k ih =>
    change Measurable (fun v ↦ probabilityLimitNext κ X v
      (probabilityLimitIndex κ X v k + 1) (k + 1))
    exact measurable_probabilityLimitNext κ X hX
      (fun v ↦ probabilityLimitIndex κ X v k + 1) (ih.add_const 1) (k + 1)

omit [MeasurableSpace S] [BorelSpace S] [CompleteSpace S] [SeparableSpace S] [Nonempty S]
  [IsMarkovKernel κ] in
/-- Every selected index has its geometric-rate bound on the convergence domain. -/
theorem probabilityLimitIndex_good {v : V} (hv : v ∈ probabilityLimitDomain κ X) (k : ℕ) :
    ProbabilityLimitGood κ X v (probabilityLimitIndex κ X v k) k := by
  cases k with
  | zero => exact (probabilityLimitNext_spec κ X hv 0 0).2
  | succ k => exact (probabilityLimitNext_spec κ X hv _ (k + 1)).2

omit [MeasurableSpace S] [BorelSpace S] [CompleteSpace S] [SeparableSpace S] [Nonempty S]
  [IsMarkovKernel κ] in
/-- The canonical indices are strictly increasing on the convergence domain. -/
theorem probabilityLimitIndex_strictMono {v : V} (hv : v ∈ probabilityLimitDomain κ X) :
    StrictMono (probabilityLimitIndex κ X v) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := (probabilityLimitNext_spec κ X hv (probabilityLimitIndex κ X v k + 1) (k + 1)).1
  change probabilityLimitIndex κ X v k <
    probabilityLimitNext κ X v (probabilityLimitIndex κ X v k + 1) (k + 1)
  omega

omit [MeasurableSpace S] [BorelSpace S] [CompleteSpace S] [SeparableSpace S] [Nonempty S]
  [IsMarkovKernel κ] in
/-- Consecutive canonical indices satisfy the squared geometric bound. -/
theorem probabilityLimitIndex_pair_bound {v : V} (hv : v ∈ probabilityLimitDomain κ X)
    (k : ℕ) :
    pairDistIntegral κ X v (probabilityLimitIndex κ X v k)
      (probabilityLimitIndex κ X v (k + 1)) ≤ (((1 : ℝ) / 2) ^ k) ^ 2 := by
  apply probabilityLimitIndex_good κ X hv k _ le_rfl
  exact (probabilityLimitIndex_strictMono κ X hv).monotone (Nat.le_succ k)

/-- The measurable representative of the probability limit. -/
noncomputable def probabilityLimit (z : V × Ω) : S :=
  limUnder atTop (fun k ↦ X (probabilityLimitIndex κ X z.1 k) z)

omit [Nonempty S] in
/-- Each stage of the canonical subsequence is jointly measurable. -/
theorem measurable_probabilityLimit_stage (hX : ∀ n, Measurable (X n)) (k : ℕ) :
    Measurable (fun z : V × Ω ↦ X (probabilityLimitIndex κ X z.1 k) z) := by
  have heval : Measurable (fun p : (V × Ω) × ℕ ↦ X p.2 p.1) :=
    measurable_from_prod_countable_left hX
  exact heval.comp (measurable_id.prodMk
    ((measurable_probabilityLimitIndex κ X hX k).comp measurable_fst))

/-- The canonical probability-limit representative is jointly measurable. -/
theorem measurable_probabilityLimit (hX : ∀ n, Measurable (X n)) :
    Measurable (probabilityLimit κ X) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro k
  exact (measurable_probabilityLimit_stage κ X hX k).stronglyMeasurable

omit [Nonempty S] in
/-- The canonical domain is measurable. -/
theorem measurableSet_probabilityLimitDomain (hX : ∀ n, Measurable (X n)) :
    MeasurableSet (probabilityLimitDomain κ X) := by
  have hset : probabilityLimitDomain κ X =
      ⋂ k, ⋃ N, {v | ProbabilityLimitGood κ X v N k} := by
    ext v
    simp [probabilityLimitDomain]
  rw [hset]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    measurableSet_probabilityLimitGood κ X hX N k

/-- On the canonical domain, the selected subsequence converges almost surely to the
canonical representative. -/
theorem ae_tendsto_probabilityLimit (hX : ∀ n, Measurable (X n))
    {v : V} (hv : v ∈ probabilityLimitDomain κ X) :
    ∀ᵐ ω ∂κ v, Tendsto (fun k ↦ X (probabilityLimitIndex κ X v k) (v, ω)) atTop
      (𝓝 (probabilityLimit κ X (v, ω))) := by
  let u : ℕ → Ω → S := fun k ω ↦ X (probabilityLimitIndex κ X v k) (v, ω)
  let r : ℕ → ℝ := fun k ↦ ((1 : ℝ) / 2) ^ k
  let bad : ℕ → Set Ω := fun k ↦ {ω | r k ≤ min (dist (u k ω) (u (k + 1) ω)) 1}
  have hu (k : ℕ) : Measurable (u k) := by
    exact (hX _).comp measurable_prodMk_left
  have hbad (k : ℕ) : MeasurableSet (bad k) :=
    measurableSet_le measurable_const (((hu k).dist (hu (k + 1))).min measurable_const)
  have hmeasureReal (k : ℕ) : (κ v).real (bad k) ≤ r k := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := κ v)
      (f := fun ω ↦ min (dist (u k ω) (u (k + 1) ω)) 1)
      (Eventually.of_forall fun ω ↦ le_min dist_nonneg zero_le_one)
      (integrable_min_dist (hu k) (hu (k + 1))) (r k)
    have hr : 0 < r k := pow_pos (by norm_num [r]) _
    have hprod : (κ v).real (bad k) * r k ≤ r k * r k := by
      calc
        (κ v).real (bad k) * r k = r k * (κ v).real (bad k) := mul_comm _ _
        _ ≤ pairDistIntegral κ X v (probabilityLimitIndex κ X v k)
            (probabilityLimitIndex κ X v (k + 1)) := by
          simpa only [bad, u, pairDistIntegral, truncDistIntegral] using hmarkov
        _ ≤ (r k) ^ 2 := probabilityLimitIndex_pair_bound κ X hv k
        _ = r k * r k := pow_two _
    nlinarith
  have hmeasure (k : ℕ) : κ v (bad k) ≤ ENNReal.ofReal (r k) := by
    calc
      κ v (bad k) = ENNReal.ofReal ((κ v).real (bad k)) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (r k) := ENNReal.ofReal_le_ofReal (hmeasureReal k)
  have hsum : (∑' k, κ v (bad k)) ≠ ∞ :=
    ne_top_of_le_ne_top (b := ∑' k, ENNReal.ofReal (r k))
      summable_geometric_two.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hmeasure)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  change Tendsto (fun k ↦ u k ω) atTop (𝓝 (limUnder atTop (fun k ↦ u k ω)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  have hdist (k : ℕ) (hk : N ≤ k) : dist (u k ω) (u (k + 1) ω) ≤ r k := by
    have hnot : ¬ r k ≤ min (dist (u k ω) (u (k + 1) ω)) 1 := by
      simpa only [bad, mem_ofPred_eq] using hN k hk
    have hd : dist (u k ω) (u (k + 1) ω) ≤ 1 := by
      by_contra! hd
      have hr1 : 1 < r k := by
        have hn := hnot
        rw [min_eq_right hd.le] at hn
        exact lt_of_not_ge hn
      have hrle : r k ≤ 1 := pow_le_one₀ (by norm_num [r]) (by norm_num [r])
      linarith
    have hnot' : ¬ r k ≤ dist (u k ω) (u (k + 1) ω) := by
      simpa only [min_eq_left hd] using hnot
    exact (lt_of_not_ge hnot').le
  have hcshift : CauchySeq (fun k ↦ u (N + k) ω) := by
    apply cauchySeq_of_le_geometric (r := (1 : ℝ) / 2) (C := r N) (by norm_num)
    intro k
    calc
      dist (u (N + k) ω) (u (N + (k + 1)) ω) ≤ r (N + k) :=
        hdist (N + k) (Nat.le_add_right N k)
      _ = r N * ((1 : ℝ) / 2) ^ k := by simp only [r, pow_add]
  have hc : CauchySeq (fun k ↦ u k ω) := by
    apply (cauchySeq_shift N).mp
    simpa only [Nat.add_comm] using hcshift
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  rw [hy.limUnder_eq]
  exact hy

/-- The selected subsequence converges in measure to the canonical representative. -/
theorem tendstoInMeasure_probabilityLimit_subseq (hX : ∀ n, Measurable (X n))
    {v : V} (hv : v ∈ probabilityLimitDomain κ X) :
    TendstoInMeasure (κ v) (fun k ω ↦ X (probabilityLimitIndex κ X v k) (v, ω)) atTop
      (fun ω ↦ probabilityLimit κ X (v, ω)) := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro k
    exact ((measurable_probabilityLimit_stage κ X hX k).comp
      measurable_prodMk_left).aestronglyMeasurable
  · exact ae_tendsto_probabilityLimit κ X hX hv

omit [Nonempty S] in
/-- If a process has a probability limit, its parameter lies in the canonical domain. -/
theorem mem_probabilityLimitDomain_of_tendstoInMeasure (hX : ∀ n, Measurable (X n))
    {v : V} {η : Ω → S} (hη : Measurable η)
    (hlim : TendstoInMeasure (κ v) (fun n ω ↦ X n (v, ω)) atTop η) :
    v ∈ probabilityLimitDomain κ X := by
  have hXv (n : ℕ) : Measurable (fun ω ↦ X n (v, ω)) := (hX n).comp measurable_prodMk_left
  have hd := (tendstoInMeasure_iff_truncDistIntegral hXv hη).mp hlim
  intro k
  have hr : 0 < (((1 : ℝ) / 2) ^ k) ^ 2 := sq_pos_of_pos (pow_pos (by norm_num) _)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd ((((1 : ℝ) / 2) ^ k) ^ 2 / 2)
    (half_pos hr)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hmn := truncDistIntegral_le_add (μ := κ v) (F := fun ω ↦ X m (v, ω))
    (G := η) (H := fun ω ↦ X n (v, ω)) (hXv m) hη (hXv n)
  have hm' : truncDistIntegral (κ v) (fun ω ↦ X m (v, ω)) η <
      (((1 : ℝ) / 2) ^ k) ^ 2 / 2 := by
    have h := hN m hm
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (truncDistIntegral_nonneg (κ v) (fun ω ↦ X m (v, ω)) η)] using h
  have hn' : truncDistIntegral (κ v) (fun ω ↦ X n (v, ω)) η <
      (((1 : ℝ) / 2) ^ k) ^ 2 / 2 := by
    have h := hN n hn
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (truncDistIntegral_nonneg (κ v) (fun ω ↦ X n (v, ω)) η)] using h
  have hn'' : truncDistIntegral (κ v) η (fun ω ↦ X n (v, ω)) <
      (((1 : ℝ) / 2) ^ k) ^ 2 / 2 := by
    rw [truncDistIntegral_comm]
    exact hn'
  change pairDistIntegral κ X v m n ≤ _
  apply le_of_lt
  calc
    pairDistIntegral κ X v m n ≤ truncDistIntegral (κ v) (fun ω ↦ X m (v, ω)) η +
        truncDistIntegral (κ v) η (fun ω ↦ X n (v, ω)) := hmn
    _ < (((1 : ℝ) / 2) ^ k) ^ 2 := by linarith [hn'']

/-- On the canonical domain, the whole process converges in measure to its canonical
representative. -/
theorem tendstoInMeasure_probabilityLimit (hX : ∀ n, Measurable (X n))
    {v : V} (hv : v ∈ probabilityLimitDomain κ X) :
    TendstoInMeasure (κ v) (fun n ω ↦ X n (v, ω)) atTop
      (fun ω ↦ probabilityLimit κ X (v, ω)) := by
  have hXv (n : ℕ) : Measurable (fun ω ↦ X n (v, ω)) := (hX n).comp measurable_prodMk_left
  have hG : Measurable (fun ω ↦ probabilityLimit κ X (v, ω)) :=
    (measurable_probabilityLimit κ X hX).comp measurable_prodMk_left
  apply (tendstoInMeasure_iff_truncDistIntegral hXv hG).mpr
  have hsub := tendstoInMeasure_probabilityLimit_subseq κ X hX hv
  have hstage (k : ℕ) : Measurable (fun ω ↦ X (probabilityLimitIndex κ X v k) (v, ω)) :=
    (hX _).comp measurable_prodMk_left
  have hb : Tendsto (fun k ↦ truncDistIntegral (κ v)
      (fun ω ↦ X (probabilityLimitIndex κ X v k) (v, ω))
      (fun ω ↦ probabilityLimit κ X (v, ω))) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_truncDistIntegral hstage hG).mp hsub
  have hr : Tendsto (fun k ↦ (((1 : ℝ) / 2) ^ k) ^ 2) atTop (𝓝 0) := by
    convert (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).pow 2 using 1; norm_num
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hev1 := Metric.tendsto_atTop.mp hr (ε / 2) (half_pos hε)
  have hev2 := Metric.tendsto_atTop.mp hb (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := hev1
  obtain ⟨M, hM⟩ := hev2
  let K := max N M
  have hsq : (((1 : ℝ) / 2) ^ K) ^ 2 < ε / 2 := by
    have h := hN K (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (((1 : ℝ) / 2) ^ K))] at h
    exact h
  have hbs : truncDistIntegral (κ v) (fun ω ↦ X (probabilityLimitIndex κ X v K) (v, ω))
      (fun ω ↦ probabilityLimit κ X (v, ω)) < ε / 2 := by
    have h := hM K (le_max_right _ _)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (truncDistIntegral_nonneg (κ v)
      (fun ω ↦ X (probabilityLimitIndex κ X v K) (v, ω))
      (fun ω ↦ probabilityLimit κ X (v, ω)))] using h
  refine ⟨probabilityLimitIndex κ X v K, fun n hn ↦ ?_⟩
  have htri := truncDistIntegral_le_add (μ := κ v) (F := fun ω ↦ X n (v, ω))
    (G := fun ω ↦ X (probabilityLimitIndex κ X v K) (v, ω))
    (H := fun ω ↦ probabilityLimit κ X (v, ω)) (hXv n) (hstage K) hG
  have htail : pairDistIntegral κ X v n (probabilityLimitIndex κ X v K) ≤
      (((1 : ℝ) / 2) ^ K) ^ 2 :=
    probabilityLimitIndex_good κ X hv K n hn _ le_rfl
  calc
    dist (truncDistIntegral (κ v) (fun ω ↦ X n (v, ω))
      (fun ω ↦ probabilityLimit κ X (v, ω))) 0 =
        truncDistIntegral (κ v) (fun ω ↦ X n (v, ω))
          (fun ω ↦ probabilityLimit κ X (v, ω)) := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (truncDistIntegral_nonneg _ _ _)]
    _ ≤ pairDistIntegral κ X v n (probabilityLimitIndex κ X v K) +
        truncDistIntegral (κ v) (fun ω ↦ X (probabilityLimitIndex κ X v K) (v, ω))
          (fun ω ↦ probabilityLimit κ X (v, ω)) := htri
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (htail.trans hsq.le) hbs
    _ = ε := by ring

/-- The canonical domain consists exactly of parameters for which a measurable probability
limit exists. -/
theorem mem_probabilityLimitDomain_iff (hX : ∀ n, Measurable (X n)) (v : V) :
    (∃ η : Ω → S, Measurable η ∧
      TendstoInMeasure (κ v) (fun n ω ↦ X n (v, ω)) atTop η) ↔
      v ∈ probabilityLimitDomain κ X := by
  constructor
  · rintro ⟨η, hη, hlim⟩
    exact mem_probabilityLimitDomain_of_tendstoInMeasure κ X hX hη hlim
  · intro hv
    exact ⟨fun ω ↦ probabilityLimit κ X (v, ω),
      (measurable_probabilityLimit κ X hX).comp measurable_prodMk_left,
      tendstoInMeasure_probabilityLimit κ X hX hv⟩

/-- A jointly measurable universal representative for probability limits of a measurable
process, on the measurable domain where such limits exist. -/
theorem exists_measurable_probabilityLimit (hX : ∀ n, Measurable (X n)) :
    ∃ A : Set V, MeasurableSet A ∧ ∃ G : V × Ω → S, Measurable G ∧
      (∀ v : V, (∃ η : Ω → S, Measurable η ∧
        TendstoInMeasure (κ v) (fun n ω ↦ X n (v, ω)) atTop η) ↔ v ∈ A) ∧
      ∀ v ∈ A, TendstoInMeasure (κ v) (fun n ω ↦ X n (v, ω)) atTop
        (fun ω ↦ G (v, ω)) := by
  exact ⟨probabilityLimitDomain κ X, measurableSet_probabilityLimitDomain κ X hX,
    probabilityLimit κ X, measurable_probabilityLimit κ X hX,
    mem_probabilityLimitDomain_iff κ X hX,
    fun v hv ↦ tendstoInMeasure_probabilityLimit κ X hX hv⟩

end ProbabilityLimit

/-- The Giry-evaluation kernel from probability measures on a space to that space. -/
noncomputable def probabilityMeasureEvalKernel {U : Type*} [MeasurableSpace U] :
    Kernel (ProbabilityMeasure U) U :=
  ⟨fun μ ↦ μ.toMeasure, measurable_subtype_coe⟩

/-- Giry evaluation is a Markov kernel. -/
instance probabilityMeasureEvalKernel_isMarkovKernel {U : Type*} [MeasurableSpace U] :
    IsMarkovKernel (probabilityMeasureEvalKernel (U := U)) :=
  ⟨fun μ ↦ μ.property⟩

@[simp] theorem probabilityMeasureEvalKernel_apply {U : Type*} [MeasurableSpace U]
    (μ : ProbabilityMeasure U) : probabilityMeasureEvalKernel μ = μ.toMeasure := rfl

/-! ### The Skorohod–Dudley coupling ([kallenberg2021], Theorem 5.31)

The limit law is sampled on the first coordinate, a uniform variable on the second, and a
family of samples of conditional laws on the third (a product of arbitrary probability measures).
For each `n`, a countable partition of small cells with null frontiers is fixed; the `n`-th copy
keeps a sample in the cell of the limit point when the uniform variable lies below the ratio of
the cell masses, and otherwise takes a sample of the residual law. -/

section SkorohodDudley

universe u

/-- The frontier of a set difference lies in the union of the two frontiers. -/
theorem frontier_diff_subset_union {X : Type*} [TopologicalSpace X] (s t : Set X) :
    frontier (s \ t) ⊆ frontier s ∪ frontier t := by
  rw [sdiff_eq]
  refine (frontier_inter_subset s tᶜ).trans ?_
  rw [frontier_compl]
  exact union_subset_union inter_subset_left inter_subset_right

/-- A nonempty separable metric space has, for every finite measure and every `ε > 0`, a
measurable map to `ℕ` whose fibres have diameter less than `ε` and null frontiers. -/
theorem exists_cells_null_frontier {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [SeparableSpace S] [Nonempty S] (μ : Measure S) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : S → ℕ, Measurable c ∧ (∀ x y, c x = c y → dist x y < ε) ∧
      ∀ k, μ (frontier (c ⁻¹' {k})) = 0 := by
  classical
  obtain ⟨d, hd⟩ := exists_dense_seq S
  have hr : ∀ j, ∃ r ∈ Ioo (ε / 4) (ε / 2), μ (frontier (Metric.ball (d j) r)) = 0 := by
    intro j
    obtain ⟨r, hr, hnull⟩ := exists_null_frontier_thickening μ {d j}
      (show ε / 4 < ε / 2 by linarith)
    exact ⟨r, hr, by rwa [Metric.thickening_singleton] at hnull⟩
  choose r hrI hrnull using hr
  have hex : ∀ x, ∃ j, x ∈ Metric.ball (d j) (r j) := by
    intro x
    obtain ⟨j, hj⟩ := hd.exists_dist_lt x (show 0 < ε / 4 by linarith)
    exact ⟨j, Metric.mem_ball.mpr (hj.trans (hrI j).1)⟩
  obtain ⟨c, hc⟩ : ∃ c : S → ℕ, ∀ x, c x = Nat.find (hex x) := ⟨_, fun _ ↦ rfl⟩
  have hcell (k : ℕ) : c ⁻¹' {k} =
      Metric.ball (d k) (r k) \ ⋃ j ∈ Finset.range k, Metric.ball (d j) (r j) := by
    ext x
    rw [mem_preimage, mem_singleton_iff, hc x, Nat.find_eq_iff]
    simp only [Set.mem_sdiff, mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and]
  have hmem (x : S) : x ∈ Metric.ball (d (c x)) (r (c x)) := by
    rw [hc x]
    exact Nat.find_spec (hex x)
  refine ⟨c, ?_, ?_, ?_⟩
  · apply measurable_to_countable'
    intro k
    rw [hcell k]
    exact Metric.isOpen_ball.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun j _ ↦ Metric.isOpen_ball.measurableSet)
  · intro x y hxy
    have hx := Metric.mem_ball.mp (hmem x)
    have hy := Metric.mem_ball.mp (hmem y)
    rw [hxy] at hx
    calc dist x y ≤ dist x (d (c y)) + dist y (d (c y)) := dist_triangle_right _ _ _
      _ < r (c y) + r (c y) := add_lt_add hx hy
      _ < ε := by linarith [(hrI (c y)).2]
  · intro k
    apply measure_mono_null _ (measure_iUnion_null hrnull)
    rw [hcell k]
    refine (frontier_diff_subset_union _ _).trans (union_subset
      (subset_iUnion (fun j ↦ frontier (Metric.ball (d j) (r j))) k) ?_)
    refine (Finset.frontier_biUnion_subset _ _).trans ?_
    exact iUnion₂_subset fun j _ ↦ subset_iUnion (fun j ↦ frontier (Metric.ball (d j) (r j))) j

/-- The uniform law on the unit interval, as a measure on the real line. -/
noncomputable def unitUniform : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unitUniform :=
  ⟨by simp [unitUniform, Real.volume_Icc]⟩

/-- Under the uniform law, the probability that a uniform variable is at most `q` is
`min 1 q`. -/
theorem unitUniform_ofReal_le (q : ℝ≥0∞) :
    unitUniform {t | ENNReal.ofReal t ≤ q} = min 1 q := by
  by_cases hq : q = ∞
  · subst hq
    simp
  · have hset : {t : ℝ | ENNReal.ofReal t ≤ q} = Iic q.toReal := by
      ext t
      simp [ENNReal.ofReal_le_iff_le_toReal hq]
    have hinter : Iic q.toReal ∩ Icc (0 : ℝ) 1 = Icc 0 (min q.toReal 1) := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
      tauto
    rw [hset, unitUniform, Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_mono.map_min, ENNReal.ofReal_toReal hq, ENNReal.ofReal_one,
      min_comm]

/-- Under the uniform law, the probability of exceeding `1 - ε` is at most `ε`. -/
theorem unitUniform_Ioi_le (ε : ℝ) :
    unitUniform (Ioi (1 - ε)) ≤ ENNReal.ofReal ε := by
  rw [unitUniform, Measure.restrict_apply measurableSet_Ioi]
  calc volume (Ioi (1 - ε) ∩ Icc (0 : ℝ) 1) ≤ volume (Icc (1 - ε) 1) :=
        measure_mono fun t ht ↦ ⟨le_of_lt ht.1, ht.2.2⟩
    _ = ENNReal.ofReal ε := by rw [Real.volume_Icc]; congr 1; ring

section Cells

variable {S : Type*} [MeasurableSpace S]

/-- The masses of the fibres of a measurable map to `ℕ` add up to the total mass. -/
theorem tsum_measure_fiber (ρ : Measure S) {c : S → ℕ} (hc : Measurable c) :
    ∑' k, ρ (c ⁻¹' {k}) = ρ univ := by
  rw [← measure_iUnion (pairwise_disjoint_fiber c) (fun k ↦ hc (measurableSet_singleton k))]
  congr 1
  ext x
  simp

/-- Integrating a function of the fibre index is summing over the fibres. -/
theorem lintegral_comp_fiber (μ : Measure S) {c : S → ℕ} (hc : Measurable c) (F : ℕ → ℝ≥0∞) :
    ∫⁻ x, F (c x) ∂μ = ∑' k, F k * μ (c ⁻¹' {k}) := by
  rw [← lintegral_map (measurable_of_countable F) hc, lintegral_countable']
  congr 1
  ext k
  rw [Measure.map_apply hc (measurableSet_singleton k)]

/-- The law `ν` conditioned on the fibre `c ⁻¹' {k}`, replaced by `ν` itself when that fibre is
`ν`-null. -/
noncomputable def cellLaw (ν : Measure S) (c : S → ℕ) (k : ℕ) : Measure S :=
  if ν (c ⁻¹' {k}) = 0 then ν else (ν (c ⁻¹' {k}))⁻¹ • ν.restrict (c ⁻¹' {k})

theorem isProbabilityMeasure_cellLaw (ν : Measure S) [IsProbabilityMeasure ν] (c : S → ℕ)
    (k : ℕ) : IsProbabilityMeasure (cellLaw ν c k) := by
  unfold cellLaw
  split_ifs with h
  · infer_instance
  · constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)

theorem cellLaw_apply_of_ne_zero (ν : Measure S) (c : S → ℕ) {k : ℕ}
    (hk : ν (c ⁻¹' {k}) ≠ 0) {A : Set S} (hA : MeasurableSet A) :
    cellLaw ν c k A = (ν (c ⁻¹' {k}))⁻¹ * ν (A ∩ c ⁻¹' {k}) := by
  rw [cellLaw, ite_eq_right hk, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]

/-- A conditional law of a non-null fibre is carried by that fibre. -/
theorem ae_mem_cellLaw (ν : Measure S) {c : S → ℕ} (hc : Measurable c) {k : ℕ}
    (hk : ν (c ⁻¹' {k}) ≠ 0) : ∀ᵐ s ∂(cellLaw ν c k), s ∈ c ⁻¹' {k} := by
  rw [ae_iff]
  have hB : MeasurableSet (c ⁻¹' {k}) := hc (measurableSet_singleton k)
  change cellLaw ν c k (c ⁻¹' {k})ᶜ = 0
  rw [cellLaw_apply_of_ne_zero ν c hk hB.compl, compl_inter_self, measure_empty, mul_zero]

/-- The excess of `ν` over `μ` on the fibres of `c`, distributed as `ν` within each fibre. -/
noncomputable def residualMeasure (μ ν : Measure S) (c : S → ℕ) : Measure S :=
  Measure.sum fun k ↦
    ((ν (c ⁻¹' {k}) - μ (c ⁻¹' {k})) / ν (c ⁻¹' {k})) • ν.restrict (c ⁻¹' {k})

theorem residualMeasure_apply (μ ν : Measure S) (c : S → ℕ) {A : Set S}
    (hA : MeasurableSet A) :
    residualMeasure μ ν c A = ∑' k,
      ((ν (c ⁻¹' {k}) - μ (c ⁻¹' {k})) / ν (c ⁻¹' {k})) * ν (A ∩ c ⁻¹' {k}) := by
  simp only [residualMeasure, Measure.sum_apply _ hA, Measure.smul_apply,
    Measure.restrict_apply hA, smul_eq_mul]

theorem residualMeasure_univ (μ ν : Measure S) [IsFiniteMeasure ν] (c : S → ℕ) :
    residualMeasure μ ν c univ = ∑' k, (ν (c ⁻¹' {k}) - μ (c ⁻¹' {k})) := by
  rw [residualMeasure_apply μ ν c MeasurableSet.univ]
  congr 1
  ext k
  rw [univ_inter]
  rcases eq_or_ne (ν (c ⁻¹' {k})) 0 with h | h
  · simp [h]
  · exact ENNReal.div_mul_cancel h (measure_ne_top _ _)

theorem residualMeasure_univ_le (μ ν : Measure S) [IsProbabilityMeasure ν] {c : S → ℕ}
    (hc : Measurable c) : residualMeasure μ ν c univ ≤ 1 := by
  rw [residualMeasure_univ, ← measure_univ (μ := ν), ← tsum_measure_fiber ν hc]
  exact ENNReal.tsum_le_tsum fun k ↦ tsub_le_self

/-- The residual measure normalized to a probability measure (or `ν` when it vanishes). -/
noncomputable def residualLaw (μ ν : Measure S) (c : S → ℕ) : Measure S :=
  if residualMeasure μ ν c univ = 0 then ν
  else (residualMeasure μ ν c univ)⁻¹ • residualMeasure μ ν c

theorem isProbabilityMeasure_residualLaw (μ ν : Measure S) [IsProbabilityMeasure ν]
    {c : S → ℕ} (hc : Measurable c) : IsProbabilityMeasure (residualLaw μ ν c) := by
  unfold residualLaw
  split_ifs with h
  · infer_instance
  · constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h
      (ne_top_of_le_ne_top ENNReal.one_ne_top (residualMeasure_univ_le μ ν hc))

theorem residualLaw_mul_univ (μ ν : Measure S) [IsProbabilityMeasure ν] {c : S → ℕ}
    (hc : Measurable c) (A : Set S) :
    residualLaw μ ν c A * residualMeasure μ ν c univ = residualMeasure μ ν c A := by
  unfold residualLaw
  split_ifs with h
  · rw [h, mul_zero]
    exact (measure_mono_null (subset_univ A) h).symm
  · rw [Measure.smul_apply, smul_eq_mul, mul_comm, ← mul_assoc,
      ENNReal.mul_inv_cancel h
        (ne_top_of_le_ne_top ENNReal.one_ne_top (residualMeasure_univ_le μ ν hc)), one_mul]

/-- The laws of the auxiliary samples: the residual law at `none`, the conditional laws of the
fibres at `some k`. -/
noncomputable def couplingLaws (μ ν : Measure S) (c : S → ℕ) : Option ℕ → Measure S
  | none => residualLaw μ ν c
  | some k => cellLaw ν c k

theorem isProbabilityMeasure_couplingLaws (μ ν : Measure S) [IsProbabilityMeasure ν]
    {c : S → ℕ} (hc : Measurable c) (o : Option ℕ) :
    IsProbabilityMeasure (couplingLaws μ ν c o) := by
  cases o with
  | none => exact isProbabilityMeasure_residualLaw μ ν hc
  | some k => exact isProbabilityMeasure_cellLaw ν c k

/-- Keep-or-resample selection: when the uniform coordinate is at most the ratio of the `ν`- and
`μ`-masses of the fibre of the first coordinate, take the conditional sample of that fibre;
otherwise take the residual sample. -/
noncomputable def couplingSelect (μ ν : Measure S) (c : S → ℕ) {R : Type*}
    (ζ : Option ℕ → R → S) (ω : S × ℝ × R) : S :=
  if ENNReal.ofReal ω.2.1 ≤ ν (c ⁻¹' {c ω.1}) / μ (c ⁻¹' {c ω.1}) then ζ (some (c ω.1)) ω.2.2
  else ζ none ω.2.2

theorem couplingSelect_of_le (μ ν : Measure S) (c : S → ℕ) {R : Type*}
    (ζ : Option ℕ → R → S) {x : S} {t : ℝ} (w : R)
    (h : ENNReal.ofReal t ≤ ν (c ⁻¹' {c x}) / μ (c ⁻¹' {c x})) :
    couplingSelect μ ν c ζ (x, t, w) = ζ (some (c x)) w :=
  ite_eq_left h

theorem couplingSelect_of_not_le (μ ν : Measure S) (c : S → ℕ) {R : Type*}
    (ζ : Option ℕ → R → S) {x : S} {t : ℝ} (w : R)
    (h : ¬ ENNReal.ofReal t ≤ ν (c ⁻¹' {c x}) / μ (c ⁻¹' {c x})) :
    couplingSelect μ ν c ζ (x, t, w) = ζ none w :=
  ite_eq_right h

theorem measurable_couplingSelect (μ ν : Measure S) {c : S → ℕ} (hc : Measurable c)
    {R : Type*} [MeasurableSpace R] {ζ : Option ℕ → R → S} (hζ : ∀ o, Measurable (ζ o)) :
    Measurable (couplingSelect μ ν c ζ) := by
  have hg : Measurable (fun ω : S × ℝ × R ↦ ν (c ⁻¹' {c ω.1}) / μ (c ⁻¹' {c ω.1})) :=
    (measurable_of_countable (fun k : ℕ ↦ ν (c ⁻¹' {k}) / μ (c ⁻¹' {k}))).comp
      (hc.comp measurable_fst)
  have hset : MeasurableSet {ω : S × ℝ × R |
      ENNReal.ofReal ω.2.1 ≤ ν (c ⁻¹' {c ω.1}) / μ (c ⁻¹' {c ω.1})} :=
    measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)) hg
  have hsome : Measurable (fun ω : S × ℝ × R ↦ ζ (some (c ω.1)) ω.2.2) := by
    have h2 : Measurable (fun p : R × ℕ ↦ ζ (some p.2) p.1) :=
      measurable_from_prod_countable_left (fun k ↦ hζ (some k))
    exact h2.comp ((measurable_snd.comp measurable_snd).prodMk (hc.comp measurable_fst))
  exact Measurable.ite hset hsome ((hζ none).comp (measurable_snd.comp measurable_snd))

/-- `min 1 (b / a) * a = min a b` for finite `a`. -/
theorem min_one_div_mul {a b : ℝ≥0∞} (ha : a ≠ ∞) : min 1 (b / a) * a = min a b := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  rcases le_total b a with hba | hab
  · have h1 : b / a ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
    rw [min_eq_right h1, ENNReal.div_mul_cancel h0 ha, min_eq_right hba]
  · have h1 : 1 ≤ b / a := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ha), one_mul]
      exact hab
    rw [min_eq_left h1, one_mul, min_eq_left hab]

/-- `(1 - min 1 (b / a)) * a = a - b` for finite `a`. -/
theorem one_sub_min_one_div_mul {a b : ℝ≥0∞} (ha : a ≠ ∞) :
    (1 - min 1 (b / a)) * a = a - b := by
  rw [ENNReal.sub_mul (fun _ _ ↦ ha), one_mul, min_one_div_mul ha, tsub_min]

/-- For two summable families with the same finite sum, the sums of the two truncated
differences agree. -/
theorem tsum_tsub_comm {a b : ℕ → ℝ≥0∞} (hab : ∑' k, a k = ∑' k, b k)
    (hfin : ∑' k, a k ≠ ∞) : ∑' k, (a k - b k) = ∑' k, (b k - a k) := by
  have h1 : ∑' k, (a k - b k) + ∑' k, min (a k) (b k) = ∑' k, a k := by
    rw [← ENNReal.tsum_add]
    congr 1
    ext k
    exact tsub_add_min
  have h2 : ∑' k, (b k - a k) + ∑' k, min (a k) (b k) = ∑' k, b k := by
    rw [← ENNReal.tsum_add]
    congr 1
    ext k
    rw [min_comm]
    exact tsub_add_min
  have hM : ∑' k, min (a k) (b k) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun k ↦ min_le_left _ _)
  exact (ENNReal.add_left_inj hM).mp (h1.trans (hab.trans h2.symm))

/-- The one-step coupling has the prescribed law: if the auxiliary samples have the conditional
laws of the fibres and the residual law, the selection is distributed as `ν`. -/
theorem map_couplingSelect (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : S → ℕ} (hc : Measurable c) {R : Type*} [MeasurableSpace R] (Q : Measure R)
    [IsProbabilityMeasure Q] {ζ : Option ℕ → R → S} (hζ : ∀ o, Measurable (ζ o))
    (hlaw : ∀ o, Q.map (ζ o) = couplingLaws μ ν c o) :
    (μ.prod (unitUniform.prod Q)).map (couplingSelect μ ν c ζ) = ν := by
  have hT := measurable_couplingSelect μ ν hc hζ
  ext A hA
  have hinner (x : S) : (unitUniform.prod Q) (Prod.mk x ⁻¹' (couplingSelect μ ν c ζ ⁻¹' A)) =
      cellLaw ν c (c x) A * min 1 (ν (c ⁻¹' {c x}) / μ (c ⁻¹' {c x})) +
        residualLaw μ ν c A * (1 - min 1 (ν (c ⁻¹' {c x}) / μ (c ⁻¹' {c x}))) := by
    have hGm : MeasurableSet {t : ℝ | ENNReal.ofReal t ≤ ν (c ⁻¹' {c x}) / μ (c ⁻¹' {c x})} :=
      measurableSet_le ENNReal.measurable_ofReal measurable_const
    rw [Measure.prod_apply (measurable_prodMk_left (hT hA))]
    have hQ : ∀ t, Q (Prod.mk t ⁻¹' (Prod.mk x ⁻¹' (couplingSelect μ ν c ζ ⁻¹' A))) =
        {t : ℝ | ENNReal.ofReal t ≤ ν (c ⁻¹' {c x}) / μ (c ⁻¹' {c x})}.indicator
          (fun _ ↦ cellLaw ν c (c x) A) t +
        {t : ℝ | ENNReal.ofReal t ≤ ν (c ⁻¹' {c x}) / μ (c ⁻¹' {c x})}ᶜ.indicator
          (fun _ ↦ residualLaw μ ν c A) t := by
      intro t
      by_cases ht : ENNReal.ofReal t ≤ ν (c ⁻¹' {c x}) / μ (c ⁻¹' {c x})
      · have hpre : Prod.mk t ⁻¹' (Prod.mk x ⁻¹' (couplingSelect μ ν c ζ ⁻¹' A)) =
            ζ (some (c x)) ⁻¹' A := by
          ext w
          simp only [mem_preimage]
          rw [couplingSelect_of_le μ ν c ζ w ht]
        rw [hpre, ← Measure.map_apply (hζ _) hA, hlaw,
          indicator_of_mem (show t ∈ {t : ℝ | ENNReal.ofReal t ≤
            ν (c ⁻¹' {c x}) / μ (c ⁻¹' {c x})} from ht),
          indicator_of_notMem (show t ∉ {t : ℝ | ENNReal.ofReal t ≤
            ν (c ⁻¹' {c x}) / μ (c ⁻¹' {c x})}ᶜ from fun h ↦ h ht), add_zero]
        rfl
      · have hpre : Prod.mk t ⁻¹' (Prod.mk x ⁻¹' (couplingSelect μ ν c ζ ⁻¹' A)) =
            ζ none ⁻¹' A := by
          ext w
          simp only [mem_preimage]
          rw [couplingSelect_of_not_le μ ν c ζ w ht]
        rw [hpre, ← Measure.map_apply (hζ _) hA, hlaw,
          indicator_of_notMem (show t ∉ {t : ℝ | ENNReal.ofReal t ≤
            ν (c ⁻¹' {c x}) / μ (c ⁻¹' {c x})} from ht),
          indicator_of_mem (show t ∈ {t : ℝ | ENNReal.ofReal t ≤
            ν (c ⁻¹' {c x}) / μ (c ⁻¹' {c x})}ᶜ from ht), zero_add]
        rfl
    rw [lintegral_congr hQ, lintegral_add_left (measurable_const.indicator hGm),
      lintegral_indicator_const hGm, lintegral_indicator_const hGm.compl,
      prob_compl_eq_one_sub hGm, unitUniform_ofReal_le]
  have hfib := lintegral_comp_fiber μ hc (fun k ↦
    cellLaw ν c k A * min 1 (ν (c ⁻¹' {k}) / μ (c ⁻¹' {k})) +
      residualLaw μ ν c A * (1 - min 1 (ν (c ⁻¹' {k}) / μ (c ⁻¹' {k}))))
  rw [Measure.map_apply hT hA, Measure.prod_apply (hT hA), lintegral_congr hinner, hfib]
  have hterm (k : ℕ) :
      (cellLaw ν c k A * min 1 (ν (c ⁻¹' {k}) / μ (c ⁻¹' {k})) +
        residualLaw μ ν c A * (1 - min 1 (ν (c ⁻¹' {k}) / μ (c ⁻¹' {k})))) * μ (c ⁻¹' {k}) =
      cellLaw ν c k A * min (μ (c ⁻¹' {k})) (ν (c ⁻¹' {k})) +
        residualLaw μ ν c A * (μ (c ⁻¹' {k}) - ν (c ⁻¹' {k})) := by
    rw [add_mul, mul_assoc, mul_assoc, min_one_div_mul (measure_ne_top _ _),
      one_sub_min_one_div_mul (measure_ne_top _ _)]
  have hsum : ∑' k, μ (c ⁻¹' {k}) = ∑' k, ν (c ⁻¹' {k}) := by
    rw [tsum_measure_fiber μ hc, tsum_measure_fiber ν hc, measure_univ, measure_univ]
  have hfin : ∑' k, μ (c ⁻¹' {k}) ≠ ∞ := by
    rw [tsum_measure_fiber μ hc]
    exact measure_ne_top _ _
  rw [tsum_congr hterm, ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_tsub_comm hsum hfin,
    ← residualMeasure_univ, residualLaw_mul_univ μ ν hc, residualMeasure_apply μ ν c hA,
    ← ENNReal.tsum_add]
  have hpiece (k : ℕ) : cellLaw ν c k A * min (μ (c ⁻¹' {k})) (ν (c ⁻¹' {k})) +
      (ν (c ⁻¹' {k}) - μ (c ⁻¹' {k})) / ν (c ⁻¹' {k}) * ν (A ∩ c ⁻¹' {k}) =
      ν (A ∩ c ⁻¹' {k}) := by
    rcases eq_or_ne (ν (c ⁻¹' {k})) 0 with h0 | h0
    · have hA0 : ν (A ∩ c ⁻¹' {k}) = 0 := measure_mono_null inter_subset_right h0
      simp [h0, hA0]
    · have hfin' : ν (c ⁻¹' {k}) ≠ ∞ := measure_ne_top _ _
      rw [cellLaw_apply_of_ne_zero ν c h0 hA, div_eq_mul_inv]
      calc (ν (c ⁻¹' {k}))⁻¹ * ν (A ∩ c ⁻¹' {k}) * min (μ (c ⁻¹' {k})) (ν (c ⁻¹' {k})) +
            (ν (c ⁻¹' {k}) - μ (c ⁻¹' {k})) * (ν (c ⁻¹' {k}))⁻¹ * ν (A ∩ c ⁻¹' {k}) =
            (ν (c ⁻¹' {k}))⁻¹ * ν (A ∩ c ⁻¹' {k}) *
              (min (μ (c ⁻¹' {k})) (ν (c ⁻¹' {k})) + (ν (c ⁻¹' {k}) - μ (c ⁻¹' {k}))) := by
            ring
        _ = (ν (c ⁻¹' {k}))⁻¹ * ν (A ∩ c ⁻¹' {k}) * ν (c ⁻¹' {k}) := by
            rw [min_comm, add_comm, tsub_add_min]
        _ = ν (A ∩ c ⁻¹' {k}) := by
            rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 hfin', one_mul]
  rw [tsum_congr hpiece]
  have := tsum_measure_fiber (ν.restrict A) hc
  simp only [Measure.restrict_apply (hc (measurableSet_singleton _)),
    Measure.restrict_apply_univ, inter_comm] at this
  exact this

end Cells

/-- [kallenberg2021], Theorem 5.31, for laws converging on the continuity sets of the limit: on
a probability space in the universe of `S`, there are random elements with the given laws
such that the copies converge almost surely to the copy of the limit. -/
theorem exists_skorohod_coupling_of_null_frontier {S : Type u} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [SeparableSpace S]
    (μs : ℕ → Measure S) [∀ n, IsProbabilityMeasure (μs n)]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (hcell : ∀ B : Set S, μ (frontier B) = 0 → Tendsto (fun n ↦ μs n B) atTop (𝓝 (μ B))) :
    ∃ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (P' : @Measure Ω' mΩ'),
      letI := mΩ'
      IsProbabilityMeasure P' ∧ ∃ (Y : ℕ → Ω' → S) (W : Ω' → S),
        (∀ n, Measurable (Y n)) ∧ Measurable W ∧ P'.map W = μ ∧
        (∀ n, P'.map (Y n) = μs n) ∧
        (∀ᵐ ω ∂P', Tendsto (fun n ↦ Y n ω) atTop (𝓝 (W ω))) := by
  classical
  have : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := μ)
    rw [univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  -- cells of level `p`
  choose c hcm hcdist hcfront using fun p : ℕ ↦
    exists_cells_null_frontier μ (ε := (1 / 2 : ℝ) ^ p) (by positivity)
  -- truncation of the countable partitions
  have htrunc (p : ℕ) : ∃ m, μ {x | m ≤ c p x} < ENNReal.ofReal ((1 / 2 : ℝ) ^ p) := by
    have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun m ↦ {x | m ≤ c p x})
      (fun m ↦ (measurableSet_le measurable_const (hcm p)).nullMeasurableSet)
      (fun m m' h x hx ↦ le_trans h hx) ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ m, {x | m ≤ c p x}) = ∅ := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
      exact ⟨c p x + 1, Nat.lt_succ_self _⟩
    rw [hempty, measure_empty] at hlim
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) ^ p) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact (hlim.eventually (eventually_lt_nhds hpos)).exists
  choose m hm using htrunc
  -- thresholds after which the cell masses are almost those of the limit
  have hthr (p : ℕ) : ∀ᶠ n in atTop, ∀ k < m p,
      ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ p) * μ (c p ⁻¹' {k}) ≤ μs n (c p ⁻¹' {k}) := by
    have h : ∀ k, ∀ᶠ n in atTop,
        ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ p) * μ (c p ⁻¹' {k}) ≤ μs n (c p ⁻¹' {k}) := by
      intro k
      rcases eq_or_ne (μ (c p ⁻¹' {k})) 0 with h0 | h0
      · exact Eventually.of_forall fun n ↦ by simp [h0]
      · have hlt : ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ p) * μ (c p ⁻¹' {k}) <
            μ (c p ⁻¹' {k}) := by
          have h1 : ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ p) < 1 :=
            ENNReal.ofReal_lt_one.mpr (by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) p])
          simpa only [one_mul] using
            (ENNReal.mul_lt_mul_iff_left h0 (measure_ne_top _ _)).mpr h1
        exact ((hcell _ (hcfront p k)).eventually_const_lt hlt).mono fun n hn ↦ hn.le
    have hall := (eventually_all_finset (Finset.range (m p))).2 fun k _ ↦ h k
    filter_upwards [hall] with n hn k hk using hn k (Finset.mem_range.mpr hk)
  choose N hN using fun p ↦ eventually_atTop.mp (hthr p)
  -- the level used at index `n`
  let lev : ℕ → ℕ := fun n ↦ Nat.findGreatest (fun q ↦ N q ≤ n) n
  -- the probability space
  let σ : ℕ × Option ℕ → Measure S := fun i ↦ couplingLaws μ (μs i.1) (c (lev i.1)) i.2
  have hσ : ∀ i, IsProbabilityMeasure (σ i) := fun i ↦
    isProbabilityMeasure_couplingLaws μ (μs i.1) (hcm _) i.2
  let Q : Measure (ℕ × Option ℕ → S) := Measure.infinitePi σ
  let P' : Measure (S × ℝ × (ℕ × Option ℕ → S)) := μ.prod (unitUniform.prod Q)
  let Y : ℕ → S × ℝ × (ℕ × Option ℕ → S) → S := fun n ↦
    couplingSelect μ (μs n) (c (lev n)) (fun o w ↦ w (n, o))
  have hY : ∀ n, Measurable (Y n) := fun n ↦
    measurable_couplingSelect μ (μs n) (hcm _) (fun o ↦ measurable_pi_apply (n, o))
  have hmapW : P'.map Prod.fst = μ := by
    simp [P']
  have hmapT : P'.map (fun ω ↦ ω.2.1) = unitUniform := by
    change P'.map (Prod.fst ∘ Prod.snd) = unitUniform
    rw [← Measure.map_map measurable_fst measurable_snd]
    simp [P']
  have hmapZ : P'.map (fun ω ↦ ω.2.2) = Q := by
    change P'.map (Prod.snd ∘ Prod.snd) = Q
    rw [← Measure.map_map measurable_snd measurable_snd]
    simp [P']
  refine ⟨S × ℝ × (ℕ × Option ℕ → S), inferInstance, P', inferInstance, Y, Prod.fst, hY,
    measurable_fst, hmapW, ?_, ?_⟩
  · intro n
    exact map_couplingSelect μ (μs n) (hcm _) Q (fun o ↦ measurable_pi_apply (n, o))
      (fun o ↦ Measure.infinitePi_map_eval σ (n, o))
  -- almost sure convergence
  let E : ℕ → Set (S × ℝ × (ℕ × Option ℕ → S)) := fun p ↦
    Prod.fst ⁻¹' {x | m p ≤ c p x} ∪ (fun ω ↦ ω.2.1) ⁻¹' Ioi (1 - (1 / 2 : ℝ) ^ p)
  have hE (p : ℕ) : P' (E p) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ p) +
      ENNReal.ofReal ((1 / 2 : ℝ) ^ p) := by
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [← Measure.map_apply measurable_fst (measurableSet_le measurable_const (hcm p)), hmapW]
      exact (hm p).le
    · rw [← Measure.map_apply measurable_snd.fst measurableSet_Ioi, hmapT]
      exact unitUniform_Ioi_le _
  have hsum : ∑' p, P' (E p) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE)
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨summable_geometric_two.tsum_ofReal_ne_top,
      summable_geometric_two.tsum_ofReal_ne_top⟩
  have h1 := ae_eventually_notMem hsum
  have h2 : ∀ᵐ ω ∂P', ∀ p, μ (c p ⁻¹' {c p ω.1}) ≠ 0 := by
    apply ae_of_ae_map measurable_fst.aemeasurable (p := fun x ↦ ∀ p, μ (c p ⁻¹' {c p x}) ≠ 0)
    rw [hmapW, ae_all_iff]
    intro p
    rw [ae_iff]
    apply measure_mono_null _ (measure_iUnion_null (s := fun k ↦
      if μ (c p ⁻¹' {k}) = 0 then c p ⁻¹' {k} else ∅) fun k ↦ by
        split_ifs with hk
        · exact hk
        · exact measure_empty)
    intro x hx
    simp only [ne_eq, not_not, mem_ofPred_eq] at hx
    refine mem_iUnion.mpr ⟨c p x, ?_⟩
    rw [ite_eq_left hx]
    rfl
  have h3 : ∀ᵐ ω ∂P', ∀ n k, μs n (c (lev n) ⁻¹' {k}) ≠ 0 →
      ω.2.2 (n, some k) ∈ c (lev n) ⁻¹' {k} := by
    apply ae_of_ae_map measurable_snd.snd.aemeasurable
      (p := fun w : ℕ × Option ℕ → S ↦ ∀ n k, μs n (c (lev n) ⁻¹' {k}) ≠ 0 → w (n, some k) ∈ c (lev n) ⁻¹' {k})
    rw [hmapZ, ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro k
    by_cases hk : μs n (c (lev n) ⁻¹' {k}) = 0
    · exact Eventually.of_forall fun w h ↦ absurd hk h
    · have hev := ae_mem_cellLaw (μs n) (hcm (lev n)) hk
      rw [← show Q.map (fun w : ℕ × Option ℕ → S ↦ w (n, some k)) =
          cellLaw (μs n) (c (lev n)) k from
        Measure.infinitePi_map_eval σ (n, some k)] at hev
      exact (ae_of_ae_map (measurable_pi_apply (n, some k)).aemeasurable hev).mono
        fun w hw _ ↦ hw
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hsmall : ∀ᶠ p in atTop, (1 / 2 : ℝ) ^ p < δ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).eventually (eventually_lt_nhds hδ)
  obtain ⟨p0, hp0⟩ := eventually_atTop.mp ((hω1.and hsmall).and (eventually_ge_atTop 1))
  refine ⟨max p0 (N p0), fun n hn ↦ ?_⟩
  have hn0 : p0 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N p0 ≤ n := le_trans (le_max_right _ _) hn
  have hq0 : p0 ≤ lev n := Nat.le_findGreatest hn0 hnN
  have hqN : N (lev n) ≤ n := Nat.findGreatest_spec (P := fun q ↦ N q ≤ n) hn0 hnN
  obtain ⟨⟨hnotE, hsm⟩, hq1⟩ := hp0 (lev n) hq0
  simp only [E, mem_union, mem_preimage, mem_ofPred_eq, mem_Ioi, not_or, not_le, not_lt]
    at hnotE
  obtain ⟨hk, ht⟩ := hnotE
  have hthrk := hN (lev n) n hqN (c (lev n) ω.1) hk
  have hμk : μ (c (lev n) ⁻¹' {c (lev n) ω.1}) ≠ 0 := hω2 (lev n)
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ lev n) := by
    apply ENNReal.ofReal_pos.mpr
    have : (1 / 2 : ℝ) ^ lev n ≤ (1 / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hq1
    linarith
  have hνk : μs n (c (lev n) ⁻¹' {c (lev n) ω.1}) ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.mul_pos hpos.ne' hμk) hthrk).ne'
  have hgood : ENNReal.ofReal ω.2.1 ≤
      μs n (c (lev n) ⁻¹' {c (lev n) ω.1}) / μ (c (lev n) ⁻¹' {c (lev n) ω.1}) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hμk) (Or.inl (measure_ne_top _ _))]
    exact le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) le_rfl) hthrk
  have hYn : Y n ω = ω.2.2 (n, some (c (lev n) ω.1)) := by
    obtain ⟨x, t, w⟩ := ω
    exact couplingSelect_of_le μ (μs n) (c (lev n)) (fun o w ↦ w (n, o)) w hgood
  have hmem := hω3 n (c (lev n) ω.1) hνk
  rw [hYn]
  exact (hcdist (lev n) _ _ hmem).trans hsm

/-- [kallenberg2021], Theorem 5.31, for weakly convergent probability measures on a separable
metric space. -/
theorem exists_skorohod_coupling {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [SeparableSpace S] (μs : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S)
    (hconv : Tendsto μs atTop (𝓝 μ)) :
    ∃ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (P' : @Measure Ω' mΩ'),
      letI := mΩ'
      IsProbabilityMeasure P' ∧ ∃ (Y : ℕ → Ω' → S) (W : Ω' → S),
        (∀ n, Measurable (Y n)) ∧ Measurable W ∧ P'.map W = (μ : Measure S) ∧
        (∀ n, P'.map (Y n) = (μs n : Measure S)) ∧
        (∀ᵐ ω ∂P', Tendsto (fun n ↦ Y n ω) atTop (𝓝 (W ω))) :=
  exists_skorohod_coupling_of_null_frontier (fun n ↦ (μs n : Measure S)) (μ : Measure S)
    fun _ hB ↦ ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hconv hB

end SkorohodDudley

end Kallenberg.Internal.LimitTheorems
