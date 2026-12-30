/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.GoodRateExponentialTightness
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Bases

/-! # Auxiliary results: Exponential tightness and goodness

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.ContractionPrinciples`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

section Principle

variable {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} {I : S → ℝ≥0∞}

/-- The weak large deviation principle is inherited by every family of indices that tends to `l`. -/
theorem hasWeakLargeDeviationPrinciple_comp {κ : Type*} {l' : Filter κ} {u : κ → ι}
    (h : HasWeakLargeDeviationPrinciple μ ε l I) (hu : Tendsto u l' l) :
    HasWeakLargeDeviationPrinciple (fun k ↦ μ (u k)) (fun k ↦ ε (u k)) l' I :=
  ⟨h.tendsto_speed.comp hu, fun G hG ↦ (h.le_liminf_of_isOpen G hG).trans (liminf_le_liminf_of_le hu),
    fun K hK ↦ (limsup_le_limsup_of_le hu).trans (h.limsup_le_of_isCompact K hK)⟩

/-- [kallenberg2021], Lemma 24.9 (ii): if the laws are sequentially exponentially tight and satisfy
a weak large deviation principle with a lower semicontinuous rate `I`, then `I` is good and they
satisfy the full principle. -/
theorem isGoodRateFunction_and_hasLargeDeviationPrinciple_of_weak [T2Space S] [l.NeBot] [l.IsCountablyGenerated]
    (hμ : IsSequentiallyExponentiallyTight μ ε l) (h : HasWeakLargeDeviationPrinciple μ ε l I) (hI : LowerSemicontinuous I) :
    IsGoodRateFunction I ∧ HasLargeDeviationPrinciple μ ε l I := by
  obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto l
  have hwu : HasWeakLargeDeviationPrinciple (fun n ↦ μ (u n)) (fun n ↦ ε (u n)) atTop I :=
    hasWeakLargeDeviationPrinciple_comp h hu
  have hAu : IsGoodRateFunction I ∧ HasLargeDeviationPrinciple (fun n ↦ μ (u n)) (fun n ↦ ε (u n)) atTop I :=
    isGoodRateFunction_and_hasLargeDeviationPrinciple_of_weak_of_isExponentiallyTight hI hwu (hμ u hu)
  refine ⟨hAu.1, h.tendsto_speed, h.le_liminf_of_isOpen, ?_⟩
  intro F hF
  by_contra hle
  have hlt : -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) < limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i F)) l :=
    lt_of_not_ge hle
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have hfreq : ∃ᶠ i in l, c < (ε i : EReal) * ENNReal.log (μ i F) :=
    Filter.frequently_lt_of_lt_limsup (h := hc2)
  obtain ⟨v, hv, hvF⟩ := Filter.exists_seq_forall_of_frequently hfreq
  have hfullv : HasLargeDeviationPrinciple (fun n ↦ μ (v n)) (fun n ↦ ε (v n)) atTop I :=
    (isGoodRateFunction_and_hasLargeDeviationPrinciple_of_weak_of_isExponentiallyTight hI
      (hasWeakLargeDeviationPrinciple_comp h hv) (hμ v hv)).2
  have hclosed := hfullv.limsup_le_of_isClosed F hF
  have hfreq2 : ∃ᶠ n : ℕ in atTop, c ≤ (ε (v n) : EReal) * ENNReal.log (μ (v n) F) :=
    Filter.Frequently.of_forall fun n ↦ le_of_lt (hvF n)
  have hle_c : c ≤ limsup (fun n ↦ (ε (v n) : EReal) * ENNReal.log (μ (v n) F)) atTop :=
    Filter.le_limsup_of_frequently_le hfreq2
  exact (not_lt_of_ge (hle_c.trans hclosed) hc1).elim

end Principle

section MetricTail

/-- In a metric space with a dense sequence, for a finite measure and any positive threshold, a
finite union of balls around the first terms of the sequence has complement of measure at most the
threshold. -/
private lemma exists_finset_range_ball_compl_measure_le {α : Type*} [MetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν] {d : ℕ → α} (hd : DenseRange d)
    {δ : ℝ} (hδ : 0 < δ) {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ J : ℕ, ν ((⋃ l ∈ Finset.range J, Metric.ball (d l) δ)ᶜ) ≤ c := by
  let V : ℕ → Set α := fun J ↦ ⋃ l ∈ Finset.range J, Metric.ball (d l) δ
  let W : ℕ → Set α := fun J ↦ (V J)ᶜ
  have hV_open : ∀ J, IsOpen (V J) := fun J ↦ isOpen_biUnion fun l _ ↦ Metric.isOpen_ball
  have hW_meas : ∀ J, NullMeasurableSet (W J) ν := fun J ↦ (hV_open J).measurableSet.nullMeasurableSet.compl
  have hW_anti : Antitone W := by
    intro i j hij x hx
    simp only [W, V, Set.mem_compl_iff, Set.mem_iUnion] at hx ⊢
    rintro ⟨l, hl, hxl⟩
    exact hx ⟨l, Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hl) hij), hxl⟩
  have hV_union : ⋃ J, V J = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨l, hl⟩ := hd.exists_dist_lt x hδ
    refine ⟨l + 1, ?_⟩
    exact Set.mem_iUnion.2 ⟨l, Set.mem_iUnion.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self l), by
      simpa [dist_comm] using hl⟩⟩
  have hW_inter : ⋂ J, W J = ∅ := by
    have h : ⋂ J, W J = (⋃ J, V J)ᶜ := by
      rw [← Set.compl_iUnion]
    rw [h, hV_union, Set.compl_univ]
  have hW_fin : ∃ J, ν (W J) ≠ ∞ := ⟨0, measure_ne_top ν (W 0)⟩
  have htw : Tendsto (fun J ↦ ν (W J)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ν) hW_meas hW_anti hW_fin
    rwa [hW_inter, measure_empty] at h
  have hlt : ∀ᶠ J in atTop, ν (W J) < c := (tendsto_order.1 htw).2 c hc
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hlt
  exact ⟨J, (hJ J le_rfl).le⟩

end MetricTail

section BallsBound

/-- Given a good rate function and a large deviation principle, for every order `k` and target
`R > 0` there is a finite union of balls of radius `1/(k+1)` that contains the sublevel set
`{I ≤ (R+2)(k+1)}` and whose complement has measure at most `exp (-(R+1)(k+1)/ε_n)` whenever
`0 < ε_n`. -/
private lemma exists_finset_balls_tail_bound {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {μ : ℕ → Measure S} (hfin : ∀ n, IsFiniteMeasure (μ n))
    {ε : ℕ → ℝ} {I : S → ℝ≥0∞} (h : HasLargeDeviationPrinciple μ ε atTop I)
    (hIgood : IsGoodRateFunction I) {d : ℕ → S} (hd : DenseRange d) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ∃ t : Finset ℕ,
      {x | I x ≤ ENNReal.ofReal ((R + 2) * (k + 1))} ⊆
        ⋃ j ∈ t, Metric.ball (d j) (((k : ℝ) + 1)⁻¹) ∧
      ∀ n : ℕ, 0 < ε n →
        μ n ((⋃ j ∈ t, Metric.ball (d j) (((k : ℝ) + 1)⁻¹))ᶜ) ≤
          ENNReal.ofReal (Real.exp ((-(R + 1) * (k + 1)) / ε n)) := by
  let rad : ℝ := ((k : ℝ) + 1)⁻¹
  have hrad : 0 < rad := by positivity
  let a : ℝ≥0 := ⟨(R + 2) * (k + 1), by positivity⟩
  have ha : ENNReal.ofReal ((R + 2) * (k + 1)) = (a : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    rfl
  have hcover : {x | I x ≤ ENNReal.ofReal ((R + 2) * (k + 1))} ⊆ ⋃ j : ℕ, Metric.ball (d j) rad := by
    intro x _
    obtain ⟨j, hj⟩ := hd.exists_dist_lt x hrad
    exact Set.mem_iUnion.2 ⟨j, by simpa [Metric.mem_ball] using hj⟩
  have hLcompact : IsCompact {x | I x ≤ ENNReal.ofReal ((R + 2) * (k + 1))} := by
    rw [ha]
    exact hIgood a
  obtain ⟨t0, ht0⟩ := hLcompact.elim_finite_subcover (fun j : ℕ ↦ Metric.ball (d j) rad)
    (fun _ ↦ Metric.isOpen_ball) hcover
  let U0 : Set S := ⋃ j ∈ t0, Metric.ball (d j) rad
  have hU0open : IsOpen U0 := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hLsub : {x | I x ≤ ENNReal.ofReal ((R + 2) * (k + 1))} ⊆ U0 := ht0
  have hinf := lt_iInf_compl_of_isGoodRateFunction hIgood hU0open hLsub
  have hldp := h.limsup_le_of_isClosed U0ᶜ hU0open.isClosed_compl
  have hlimlt : limsup (fun n ↦ (ε n : EReal) * ENNReal.log (μ n U0ᶜ)) atTop <
      ((-(R + 2) * (k + 1) : ℝ) : EReal) := by
    have hneg : -((⨅ x ∈ U0ᶜ, I x : ℝ≥0∞) : EReal) <
        ((-(R + 2) * (k + 1) : ℝ) : EReal) := by
      have hrew : ((-(R + 2) * (k + 1) : ℝ) : EReal) =
          -(((R + 2) * (k + 1) : ℝ) : EReal) := by
        rw [← EReal.coe_neg]
        congr 1
        ring
      rw [hrew]
      exact EReal.neg_lt_neg_iff.2 hinf
    exact hldp.trans_lt hneg
  have hlt' : limsup (fun n ↦ (ε n : EReal) * ENNReal.log (μ n U0ᶜ)) atTop <
      ((-(R + 1) * (k + 1) : ℝ) : EReal) := by
    refine hlimlt.trans_le ?_
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact EReal.coe_le_coe_iff.2 (by nlinarith)
  have hev : ∀ᶠ n in atTop, 0 < ε n ∧
      (ε n : EReal) * ENNReal.log (μ n U0ᶜ) < ((-(R + 1) * (k + 1) : ℝ) : EReal) :=
    (eventually_speed_pos h.tendsto_speed).and (Filter.eventually_lt_of_limsup_lt hlt')
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hJexists : ∀ n : ℕ, ∃ J : ℕ,
      μ n ((⋃ l ∈ Finset.range J, Metric.ball (d l) rad)ᶜ) ≤
        ENNReal.ofReal (Real.exp ((-(R + 1) * (k + 1)) / ε n)) := by
    intro n
    have hfin_n : IsFiniteMeasure (μ n) := hfin n
    exact exists_finset_range_ball_compl_measure_le (ν := μ n) hd hrad (ENNReal.ofReal_pos.2 (Real.exp_pos _))
  choose Jf hJf using hJexists
  let J : ℕ := (Finset.range N).sup Jf
  refine ⟨t0 ∪ Finset.range J, ?_, ?_⟩
  · intro x hx
    have hx0 : x ∈ ⋃ j ∈ t0, Metric.ball (d j) rad := ht0 hx
    rw [Set.mem_iUnion₂] at hx0 ⊢
    obtain ⟨j, hjmem, hxball⟩ := hx0
    exact ⟨j, Finset.mem_union.2 (Or.inl hjmem), hxball⟩
  · intro n hεn
    by_cases hn : n < N
    · have hleJ : Jf n ≤ J := Finset.le_sup (Finset.mem_range.2 hn)
      calc
        μ n ((⋃ j ∈ t0 ∪ Finset.range J, Metric.ball (d j) rad)ᶜ)
            ≤ μ n ((⋃ l ∈ Finset.range (Jf n), Metric.ball (d l) rad)ᶜ) := by
              apply measure_mono
              change (⋃ j ∈ t0 ∪ Finset.range J, Metric.ball (d j) rad)ᶜ ⊆
                (⋃ l ∈ Finset.range (Jf n), Metric.ball (d l) rad)ᶜ
              apply Set.compl_subset_compl.mpr
              intro x hx
              rw [Set.mem_iUnion₂] at hx ⊢
              obtain ⟨l, hlmem, hxl⟩ := hx
              exact ⟨l, Finset.mem_union.2 (Or.inr (Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hlmem) hleJ))), hxl⟩
        _ ≤ ENNReal.ofReal (Real.exp ((-(R + 1) * (k + 1)) / ε n)) := hJf n
    · have hleN : N ≤ n := le_of_not_gt hn
      have hstep := hN n hleN
      have hrate : μ n U0ᶜ < ENNReal.ofReal (Real.exp ((-(R + 1) * (k + 1)) / ε n)) :=
        (mul_log_lt_iff hstep.1).1 hstep.2
      calc
        μ n ((⋃ j ∈ t0 ∪ Finset.range J, Metric.ball (d j) rad)ᶜ)
            ≤ μ n U0ᶜ := by
              apply measure_mono
              show (⋃ j ∈ t0 ∪ Finset.range J, Metric.ball (d j) rad)ᶜ ⊆
                (⋃ j ∈ t0, Metric.ball (d j) rad)ᶜ
              apply Set.compl_subset_compl.mpr
              intro x hx
              rw [Set.mem_iUnion₂] at hx ⊢
              obtain ⟨j, hjmem, hxball⟩ := hx
              exact ⟨j, Finset.mem_union.2 (Or.inl hjmem), hxball⟩
        _ ≤ ENNReal.ofReal (Real.exp ((-(R + 1) * (k + 1)) / ε n)) := hrate.le

end BallsBound

section SequenceTightness

/-- On a Polish space, under a large deviation principle with a good rate function and finite laws,
for every `R > 0` there is a compact set `K` with `limsup ε_n log μ_n(Kᶜ) < -R`. -/
private lemma exists_compact_limsup_mul_log_lt_of_isGoodRateFunction {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] {μ : ℕ → Measure S}
    (hfin : ∀ n, IsFiniteMeasure (μ n)) {ε : ℕ → ℝ} {I : S → ℝ≥0∞}
    (h : HasLargeDeviationPrinciple μ ε atTop I) (hIgood : IsGoodRateFunction I)
    {R : ℝ} (hR : 0 < R) :
    ∃ K : Set S, IsCompact K ∧
      limsup (fun n ↦ (ε n : EReal) * ENNReal.log (μ n Kᶜ)) atTop < ((-R : ℝ) : EReal) := by
  by_cases hS : Nonempty S
  swap
  · refine ⟨∅, isCompact_empty, ?_⟩
    have huniv : (Set.univ : Set S) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x _
      exact hS ⟨x⟩
    have hzero : ∀ n, μ n (∅ : Set S)ᶜ = 0 := by
      intro n
      have hc : (∅ : Set S)ᶜ = ∅ := by rw [Set.compl_empty, huniv]
      rw [hc, measure_empty]
    have hev : ∀ᶠ n in atTop, (ε n : EReal) * ENNReal.log (μ n (∅ : Set S)ᶜ) = ⊥ := by
      filter_upwards [eventually_speed_pos h.tendsto_speed] with n hn
      rw [hzero n, ENNReal.log_zero]
      exact EReal.mul_bot_of_pos (EReal.coe_pos.2 hn)
    have hlim : limsup (fun n ↦ (ε n : EReal) * ENNReal.log (μ n (∅ : Set S)ᶜ)) atTop = ⊥ := by
      refine le_antisymm ?_ bot_le
      exact Filter.limsup_le_of_le (h := hev.mono fun _ hn ↦ hn.le)
    rw [hlim]
    exact EReal.bot_lt_coe (-R)
  · have : Nonempty S := hS
    let := TopologicalSpace.upgradeIsCompletelyMetrizable S
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq S
    have hbuild : ∀ k : ℕ, ∃ t : Finset ℕ,
        {x | I x ≤ ENNReal.ofReal ((R + 2) * (k + 1))} ⊆
          ⋃ j ∈ t, Metric.ball (d j) (((k : ℝ) + 1)⁻¹) ∧
        ∀ n : ℕ, 0 < ε n →
          μ n ((⋃ j ∈ t, Metric.ball (d j) (((k : ℝ) + 1)⁻¹))ᶜ) ≤
            ENNReal.ofReal (Real.exp ((-(R + 1) * (k + 1)) / ε n)) :=
      fun k ↦ exists_finset_balls_tail_bound hfin h hIgood hd hR k
    choose t ht using hbuild
    let U : ℕ → Set S := fun k ↦ ⋃ j ∈ t k, Metric.ball (d j) (((k : ℝ) + 1)⁻¹)
    have htail : ∀ k n, 0 < ε n → μ n (U k)ᶜ ≤
        ENNReal.ofReal (Real.exp ((-(R + 1) * (k + 1)) / ε n)) := fun k n hn ↦ (ht k).2 n hn
    let W : Set S := ⋂ k : ℕ, U k
    let K : Set S := closure W
    have hTB : TotallyBounded W := by
      rw [Metric.totallyBounded_iff]
      intro δ hδ
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) hδ
      have hk' : ((k : ℝ) + 1)⁻¹ < δ := by simpa [one_div] using hk
      refine ⟨d '' (t k : Set ℕ), (t k).finite_toSet.image d, ?_⟩
      intro x hxW
      have hxU : x ∈ U k := Set.mem_iInter.1 hxW k
      rw [Set.mem_iUnion₂] at hxU
      obtain ⟨j, hjmem, hxj⟩ := hxU
      rw [Set.mem_iUnion₂]
      refine ⟨d j, ⟨j, by simpa using hjmem, rfl⟩, ?_⟩
      exact Metric.ball_subset_ball hk'.le hxj
    have hKcompact : IsCompact K := (hTB.closure).isCompact_of_isClosed isClosed_closure
    let q : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp (-(R + 1) / ε n))
    have hq_small : ∀ᶠ n in atTop, q n ≤ (2⁻¹ : ℝ≥0∞) := by
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hinv : Tendsto (fun n ↦ (ε n)⁻¹) atTop atTop := tendsto_inv_speed_atTop h.tendsto_speed
      have hR1 : (0 : ℝ) < R + 1 := by linarith
      have hbig : Tendsto (fun n ↦ (R + 1) * (ε n)⁻¹) atTop atTop :=
        hinv.const_mul_atTop hR1
      have hev : ∀ᶠ n in atTop, Real.log 2 ≤ (R + 1) * (ε n)⁻¹ :=
        hbig.eventually_ge_atTop (Real.log 2)
      filter_upwards [hev] with n hn
      have hexp : Real.exp (-(R + 1) / ε n) ≤ (1 / 2 : ℝ) := by
        rw [show -(R + 1) / ε n = -((R + 1) * (ε n)⁻¹) by ring]
        calc
          Real.exp (-((R + 1) * (ε n)⁻¹)) ≤ Real.exp (-(Real.log 2)) :=
            Real.exp_le_exp.2 (by linarith)
          _ = (1 / 2 : ℝ) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            norm_num
      have hcast : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
        rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [← hcast]
      exact ENNReal.ofReal_le_ofReal hexp
    have hev_bound : ∀ᶠ n in atTop, μ n Kᶜ ≤ 2 * q n := by
      filter_upwards [eventually_speed_pos h.tendsto_speed, hq_small] with n hnpos hq
      have hpow (k : ℕ) : ENNReal.ofReal (Real.exp ((-(R + 1) * (k + 1)) / ε n)) = q n ^ (k + 1) := by
        have hkcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [show (-(R + 1) * (k + 1)) / ε n = ((k + 1 : ℕ) : ℝ) * (-(R + 1) / ε n) by
          rw [hkcast]; ring]
        rw [Real.exp_nat_mul]
        rw [ENNReal.ofReal_pow (Real.exp_pos _).le]
      have hUb : ∀ k : ℕ, μ n (U k)ᶜ ≤ q n ^ (k + 1) := by
        intro k
        rw [← hpow k]
        exact htail k n hnpos
      have hsum1 : μ n Kᶜ ≤ ∑' k : ℕ, μ n (U k)ᶜ := by
        have hKW : Kᶜ ⊆ (⋂ k : ℕ, U k)ᶜ := Set.compl_subset_compl.mpr subset_closure
        calc
          μ n Kᶜ ≤ μ n (⋂ k : ℕ, U k)ᶜ := measure_mono hKW
          _ = μ n (⋃ k : ℕ, (U k)ᶜ) := by rw [Set.compl_iInter]
          _ ≤ ∑' k : ℕ, μ n (U k)ᶜ := measure_iUnion_le _
      have hsum2 : ∑' k : ℕ, μ n (U k)ᶜ ≤ q n * (1 - q n)⁻¹ := by
        calc
          ∑' k : ℕ, μ n (U k)ᶜ ≤ ∑' k : ℕ, q n ^ (k + 1) := ENNReal.tsum_le_tsum hUb
          _ = q n * (1 - q n)⁻¹ := ENNReal.tsum_geometric_add_one (q n)
      have hgeom : q n * (1 - q n)⁻¹ ≤ 2 * q n := by
        have h1 : (2⁻¹ : ℝ≥0∞) ≤ 1 - q n := by
          have h := tsub_le_tsub_left hq 1
          rwa [ENNReal.one_sub_inv_two] at h
        have h2 : (1 - q n)⁻¹ ≤ 2 := by
          have h := ENNReal.inv_le_inv.2 h1
          simpa using h
        calc
          q n * (1 - q n)⁻¹ ≤ q n * 2 := mul_le_mul_right h2 (q n)
          _ = 2 * q n := by rw [mul_comm]
      calc
        μ n Kᶜ ≤ ∑' k : ℕ, μ n (U k)ᶜ := hsum1
        _ ≤ q n * (1 - q n)⁻¹ := hsum2
        _ ≤ 2 * q n := hgeom
    refine ⟨K, hKcompact, ?_⟩
    have hlim := limsup_mul_log_le_of_eventually_le h.tendsto_speed (C := (2 : ℝ≥0∞)) (by norm_num)
      (r := -(R + 1)) hev_bound
    exact hlim.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))

end SequenceTightness

section PolishSpaceGoodness

variable {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} {I J : S → ℝ≥0∞}

/-- [kallenberg2021], Lemma 24.9 (iii): on a Polish space, for finite measures satisfying a large
deviation principle with a lower semicontinuous rate `I`, `I` is good if and only if the laws are
sequentially exponentially tight. -/
theorem isGoodRateFunction_iff_isSequentiallyExponentiallyTight [PolishSpace S] [OpensMeasurableSpace S]
    [∀ i, IsFiniteMeasure (μ i)] [l.NeBot] [l.IsCountablyGenerated]
    (h : HasLargeDeviationPrinciple μ ε l I) (hI : LowerSemicontinuous I) :
    IsGoodRateFunction I ↔ IsSequentiallyExponentiallyTight μ ε l := by
  constructor
  · intro hIgood u hu
    have hcomp : HasLargeDeviationPrinciple (fun n ↦ μ (u n)) (fun n ↦ ε (u n)) atTop I :=
      hasLargeDeviationPrinciple_comp h hu
    have hfin_u : ∀ n, IsFiniteMeasure (μ (u n)) := fun n ↦ inferInstance
    rw [isExponentiallyTight_iff]
    intro R
    by_cases hR : 0 < R
    · exact exists_compact_limsup_mul_log_lt_of_isGoodRateFunction hfin_u hcomp hIgood hR
    · obtain ⟨K, hK, hrate⟩ :=
        exists_compact_limsup_mul_log_lt_of_isGoodRateFunction hfin_u hcomp hIgood (R := 1) one_pos
      exact ⟨K, hK, hrate.trans (EReal.coe_lt_coe_iff.2 (by linarith))⟩
  · intro htight
    exact (isGoodRateFunction_and_hasLargeDeviationPrinciple_of_weak htight
      (hasWeakLargeDeviationPrinciple_of_hasLargeDeviationPrinciple h) hI).1

end PolishSpaceGoodness

end Kallenberg.Internal.LargeDeviations
