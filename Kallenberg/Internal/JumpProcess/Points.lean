/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions

/-! # Auxiliary results: before 13.6: points and counting processes

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.Poisson`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-! ### Lebesgue measure on the half-line -/

/-- The inclusion of `ℝ≥0` in `ℝ` is a measurable embedding. -/
private theorem measurableEmbedding_nnreal_coe : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ici

/-- Check of `lebesgueNNReal`: the measure of `[s, t)` is its length. -/
theorem lebesgueNNReal_Ico (s t : ℝ≥0) : lebesgueNNReal (Set.Ico s t) = t - s := by
  have h : ((↑) : ℝ≥0 → ℝ) '' Set.Ico s t = Set.Ico (s : ℝ) t := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨NNReal.coe_le_coe.2 hy.1, NNReal.coe_lt_coe.2 hy.2⟩
    · intro hx
      exact ⟨⟨x, s.2.trans hx.1⟩, ⟨NNReal.coe_le_coe.1 hx.1, NNReal.coe_lt_coe.1 hx.2⟩, rfl⟩
  rw [lebesgueNNReal, measurableEmbedding_nnreal_coe.comap_apply, h, Real.volume_Ico,
    ENNReal.ofReal_sub _ s.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- The measure of `(s, t]` is its length. -/
theorem lebesgueNNReal_Ioc (s t : ℝ≥0) : lebesgueNNReal (Set.Ioc s t) = t - s := by
  have h : ((↑) : ℝ≥0 → ℝ) '' Set.Ioc s t = Set.Ioc (s : ℝ) t := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨NNReal.coe_lt_coe.2 hy.1, NNReal.coe_le_coe.2 hy.2⟩
    · intro hx
      exact ⟨⟨x, s.2.trans hx.1.le⟩, ⟨NNReal.coe_lt_coe.1 hx.1, NNReal.coe_le_coe.1 hx.2⟩, rfl⟩
  rw [lebesgueNNReal, measurableEmbedding_nnreal_coe.comap_apply, h, Real.volume_Ioc,
    ENNReal.ofReal_sub _ s.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- Points have Lebesgue measure `0`. -/
theorem lebesgueNNReal_singleton (s : ℝ≥0) : lebesgueNNReal {s} = 0 := by
  rw [lebesgueNNReal, measurableEmbedding_nnreal_coe.comap_apply, Set.image_singleton, Real.volume_singleton]

/-- Lebesgue measure on `ℝ≥0` is σ-finite. -/
theorem sigmaFinite_lebesgueNNReal : SigmaFinite lebesgueNNReal := by
  refine ⟨⟨⟨fun n : ℕ ↦ Set.Ico 0 (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [lebesgueNNReal_Ico]
    exact (tsub_le_self).trans_lt ENNReal.coe_lt_top
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact Set.mem_iUnion.2 ⟨n, zero_le, hn⟩

/-! ### Integer valued distribution functions -/

/-- There is no time before `0`. -/
private theorem Iio_zero_nnreal : Set.Iio (0 : ℝ≥0) = ∅ := by
  ext x
  simp

section Deterministic

variable {η : Measure ℝ≥0} {N : ℝ≥0 → ℕ}

/-- The counting function of a measure is non-decreasing. -/
theorem monotone_of_natCast_eq (hN : ∀ t, (N t : ℝ≥0∞) = η (Set.Iic t)) : Monotone N := by
  intro s t hst
  have h : (N s : ℝ≥0∞) ≤ N t := by
    rw [hN, hN]
    exact measure_mono (Set.Iic_subset_Iic.2 hst)
  exact_mod_cast h

/-- An integer valued counting function keeps its value for a positive time. -/
theorem exists_gt_forall_natCast_eq (hN : ∀ t, (N t : ℝ≥0∞) = η (Set.Iic t)) (t : ℝ≥0) :
    ∃ u, t < u ∧ ∀ s, t ≤ s → s ≤ u → N s = N t := by
  have hmono := monotone_of_natCast_eq hN
  have hne : (N '' Set.Ioi t).Nonempty := ⟨N (t + 1), t + 1, lt_add_one t, rfl⟩
  obtain ⟨u, hu, hmin⟩ := Nat.sInf_mem hne
  have hle : ∀ s, t < s → N u ≤ N s := fun s hs ↦ hmin ▸ Nat.sInf_le ⟨s, hs, rfl⟩
  obtain ⟨v, hv, hvt, hvl⟩ := exists_seq_strictAnti_tendsto t
  have hset : Set.Iic t = ⋂ n, Set.Iic (v n) := by
    ext x
    simp only [Set.mem_Iic, Set.mem_iInter]
    exact ⟨fun h n ↦ h.trans (hvt n).le, fun h ↦ ge_of_tendsto' hvl h⟩
  have h1 : Tendsto (fun n ↦ η (Set.Iic (v n))) atTop (𝓝 (η (Set.Iic t))) := by
    rw [hset]
    refine tendsto_measure_iInter_atTop (fun n ↦ measurableSet_Iic.nullMeasurableSet)
      (fun m n hmn ↦ Set.Iic_subset_Iic.2 (hv.antitone hmn)) ⟨0, ?_⟩
    rw [← hN]
    exact ENNReal.natCast_ne_top _
  have h2 : Tendsto (fun n ↦ η (Set.Iic (v n))) atTop (𝓝 (N u : ℝ≥0∞)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hvl.eventually (gt_mem_nhds hu)] with n hn
    rw [← hN, le_antisymm (hle _ (hvt n)) (hmono hn.le)]
  have hut : N u = N t := by
    have h := tendsto_nhds_unique h2 h1
    rw [← hN] at h
    exact_mod_cast h
  exact ⟨u, hu, fun s hs hsu ↦ le_antisymm (hut ▸ hmono hsu) (hmono hs)⟩

/-- An integer valued counting function is constant just before every positive time. -/
theorem exists_lt_forall_natCast_eq (hN : ∀ t, (N t : ℝ≥0∞) = η (Set.Iic t)) {t : ℝ≥0} (ht : 0 < t) :
    ∃ u, u < t ∧ (∀ s, u ≤ s → s < t → N s = N u) ∧ η (Set.Iio t) = N u := by
  have hmono := monotone_of_natCast_eq hN
  have hne : (N '' Set.Iio t).Nonempty := ⟨N 0, 0, ht, rfl⟩
  have hbdd : BddAbove (N '' Set.Iio t) := by
    refine ⟨N t, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hmono (le_of_lt hs)
  obtain ⟨u, hu, hmax⟩ := Nat.sSup_mem hne hbdd
  have hle : ∀ s, s < t → N s ≤ N u := fun s hs ↦ hmax ▸ le_csSup hbdd ⟨s, hs, rfl⟩
  have hconst : ∀ s, u ≤ s → s < t → N s = N u := fun s hs hst ↦ le_antisymm (hle s hst) (hmono hs)
  refine ⟨u, hu, hconst, ?_⟩
  obtain ⟨v, hv, hvt, hvl⟩ := exists_seq_strictMono_tendsto' ht
  have hset : Set.Iio t = ⋃ n, Set.Iic (v n) := by
    ext x
    simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
    refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (hvt n).2⟩
    obtain ⟨n, hn⟩ := (hvl.eventually (lt_mem_nhds h)).exists
    exact ⟨n, hn.le⟩
  have h1 : Tendsto (fun n ↦ η (Set.Iic (v n))) atTop (𝓝 (η (Set.Iio t))) := by
    rw [hset]
    exact tendsto_measure_iUnion_atTop fun m n hmn ↦ Set.Iic_subset_Iic.2 (hv.monotone hmn)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [hvl.eventually (lt_mem_nhds hu)] with n hn
  rw [← hN, hconst _ hn.le (hvt n).2]

/-- The counting function of an integer valued measure is a path of pure jump type. -/
theorem isPureJumpPath_of_natCast_eq (hN : ∀ t, (N t : ℝ≥0∞) = η (Set.Iic t)) : IsPureJumpPath N where
  eventually_right t := by
    obtain ⟨u, hu, h⟩ := exists_gt_forall_natCast_eq hN t
    filter_upwards [Ioc_mem_nhdsGT hu] with s hs using h s hs.1.le hs.2
  eventually_left t := by
    rcases eq_zero_or_pos t with rfl | ht
    · refine ⟨0, ?_⟩
      rw [Iio_zero_nnreal, nhdsWithin_empty]
      exact eventually_bot
    · obtain ⟨u, hu, h, -⟩ := exists_lt_forall_natCast_eq hN ht
      refine ⟨N u, ?_⟩
      filter_upwards [Ico_mem_nhdsLT hu] with s hs using h s hs.1 hs.2

/-- The points are attained: `τ_n ≤ t` iff there are at least `n` points in `[0, t]`. -/
theorem pointTime_le_iff (hN : ∀ t, (N t : ℝ≥0∞) = η (Set.Iic t)) (n : ℕ) (t : ℝ≥0) :
    pointTime η n ≤ t ↔ n ≤ N t := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨u, hu, hconst⟩ := exists_gt_forall_natCast_eq hN t
    have hle : (u : WithTop ℝ≥0) ≤ pointTime η n := by
      refine (WithTop.isGLB_sInf _).2 ?_
      rintro _ ⟨r, hr, rfl⟩
      refine WithTop.coe_le_coe.2 (not_lt.1 fun hru ↦ hlt ?_)
      have hr' : n ≤ N r := by
        have h' : (n : ℝ≥0∞) ≤ N r := by
          rw [hN]
          exact hr
        exact_mod_cast h'
      rcases le_total r t with hrt | hrt
      · exact hr'.trans (monotone_of_natCast_eq hN hrt)
      · exact hr'.trans (hconst r hrt hru.le).le
    exact absurd (WithTop.coe_le_coe.1 (hle.trans h)) (not_le.2 hu)
  · intro h
    refine (WithTop.isGLB_sInf _).1 ⟨t, ?_, rfl⟩
    change (n : ℝ≥0∞) ≤ η (Set.Iic t)
    rw [← hN]
    exact_mod_cast h

/-- The number of `n ≥ 1` with `n ≤ m`, as a series. -/
theorem tsum_ite_succ_le (m : ℕ) : ∑' n : ℕ, (if n + 1 ≤ m then 1 else 0 : ℝ≥0∞) = m := by
  have h0 : ∀ n ∉ Finset.range m, (if n + 1 ≤ m then 1 else 0 : ℝ≥0∞) = 0 := fun n hn ↦
    ite_eq_right fun h ↦ hn (Finset.mem_range.2 h)
  have h1 : ∀ n ∈ Finset.range m, (if n + 1 ≤ m then 1 else 0 : ℝ≥0∞) = 1 := fun n hn ↦
    ite_eq_left (Finset.mem_range.1 hn)
  rw [tsum_eq_sum h0, Finset.sum_congr rfl h1]
  simp

/-- Two measures on `ℝ≥0` with the same finite distribution function are equal. -/
theorem measure_ext_of_Iic {μ ν : Measure ℝ≥0} (hfin : ∀ t, μ (Set.Iic t) ≠ ∞)
    (h : ∀ t, μ (Set.Iic t) = ν (Set.Iic t)) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range Set.Iic) (fun n : ℕ ↦ Set.Iic (n : ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic _)) isPiSystem_Iic ?_
    (fun n ↦ ⟨n, rfl⟩) (fun n ↦ hfin n) ?_
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  · rintro _ ⟨t, rfl⟩
    exact h t

/-- Check of `pointTime`: a simple point measure on `ℝ≥0` is the sum of the Dirac masses at its
points `τ_n`, `n ≥ 1`, which are strictly increasing while finite. -/
theorem pointTime_spec {η : Measure ℝ≥0} (hη : η.IsSimplePointMeasure) :
    (η = Measure.sum fun n : {n : ℕ // pointTime η (n + 1) ≠ ⊤} ↦
      Measure.dirac ((pointTime η (n.1 + 1)).untopD 0)) ∧
      ∀ n, 1 ≤ n → pointTime η n ≠ ⊤ → pointTime η n < pointTime η (n + 1) := by
  have hbdd : ∀ t : ℝ≥0, Bornology.IsBounded (Set.Iic t) := fun t ↦
    (Metric.isBounded_Icc 0 t).subset fun x hx ↦ ⟨zero_le, hx⟩
  choose N hN' using fun t : ℝ≥0 ↦ hη.1 (Set.Iic t) measurableSet_Iic (hbdd t)
  have hN : ∀ t, (N t : ℝ≥0∞) = η (Set.Iic t) := fun t ↦ (hN' t).symm
  constructor
  · refine measure_ext_of_Iic (fun t ↦ by rw [← hN]; exact ENNReal.natCast_ne_top _) fun t ↦ ?_
    rw [Measure.sum_apply _ measurableSet_Iic, ← hN, ← tsum_ite_succ_le (N t)]
    have hsub := tsum_subtype {n : ℕ | pointTime η (n + 1) ≠ ⊤}
      fun n ↦ Measure.dirac ((pointTime η (n + 1)).untopD 0) (Set.Iic t)
    refine Eq.trans (tsum_congr fun n ↦ ?_) hsub.symm
    rw [Set.indicator_apply]
    by_cases hτ : pointTime η (n + 1) = ⊤
    · have h1 : ¬ n + 1 ≤ N t := by
        rw [← pointTime_le_iff hN, hτ]
        exact not_le.2 (WithTop.coe_lt_top t)
      rw [ite_eq_right h1,
        ite_eq_right (show n ∉ {n : ℕ | pointTime η (n + 1) ≠ ⊤} from fun h ↦ h hτ)]
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hτ
      have h1 : n + 1 ≤ N t ↔ s ≤ t := by
        rw [← pointTime_le_iff hN, ← hs]
        exact WithTop.coe_le_coe
      rw [ite_eq_left (show n ∈ {n : ℕ | pointTime η (n + 1) ≠ ⊤} from hτ), ← hs,
        Measure.dirac_apply' _ measurableSet_Iic]
      change _ = Set.indicator (Set.Iic t) 1 s
      by_cases hst : s ≤ t
      · rw [ite_eq_left (h1.2 hst), Set.indicator_of_mem (show s ∈ Set.Iic t from hst), Pi.one_apply]
      · rw [ite_eq_right fun h ↦ hst (h1.1 h), Set.indicator_of_notMem (show s ∉ Set.Iic t from hst)]
  · intro n hn hne
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hs]
    refine not_le.1 fun hle ↦ ?_
    rw [pointTime_le_iff hN] at hle
    have hlt : ∀ r, r < s → N r < n := fun r hr ↦ not_le.1 fun h ↦ by
      rw [← pointTime_le_iff hN, ← hs] at h
      exact absurd (WithTop.coe_le_coe.1 h) (not_le.2 hr)
    have hsum : η (Set.Iio s) + η {s} = N s := by
      rw [hN, ← measure_union (by simp) (measurableSet_singleton s), Set.Iio_union_right]
    have hs1 : η {s} ≤ 1 := by
      rcases hη.2 s with h | h <;> simp [h]
    have hs2 : η (Set.Iio s) ≤ (n - 1 : ℕ) := by
      rcases eq_zero_or_pos s with rfl | hpos
      · simp
      · obtain ⟨u, hu, -, h⟩ := exists_lt_forall_natCast_eq hN hpos
        rw [h]
        exact_mod_cast Nat.le_sub_one_of_lt (hlt u hu)
    have h3 : (N s : ℝ≥0∞) ≤ ((n - 1 + 1 : ℕ) : ℝ≥0∞) := by
      rw [← hsum]
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add hs2 hs1
    have h4 : N s ≤ n - 1 + 1 := by exact_mod_cast h3
    omega

end Deterministic

/-! ### The law of a random measure on the half-line -/

section Law

variable {U : ℝ≥0 → Set ℝ≥0}

/-- A measure-valued map is measurable if its values on a non-decreasing, generating family of sets
are, and are finite. -/
theorem measurable_of_monotone_family {α : Type*} [MeasurableSpace α] (hU : Monotone U)
    (hgen : borel ℝ≥0 = MeasurableSpace.generateFrom (Set.range U)) (hun : ⋃ n : ℕ, U n = Set.univ)
    {G : α → Measure ℝ≥0} (hfin : ∀ a, ∀ n : ℕ, G a (U n) ≠ ∞) (h : ∀ t, Measurable fun a ↦ G a (U t)) :
    Measurable G := by
  have hgen' := (BorelSpace.measurable_eq (α := ℝ≥0)).trans hgen
  have hUm : ∀ t, MeasurableSet (U t) := fun t ↦ by
    rw [hgen']
    exact MeasurableSpace.measurableSet_generateFrom ⟨t, rfl⟩
  have hinter : ∀ s t, U s ∩ U t = U (min s t) := fun s t ↦ by
    rcases le_total s t with hst | hst
    · rw [min_eq_left hst, Set.inter_eq_left.2 (hU hst)]
    · rw [min_eq_right hst, Set.inter_eq_right.2 (hU hst)]
  have hpi : IsPiSystem (Set.range U) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ -
    exact ⟨min s t, (hinter s t).symm⟩
  have hres : ∀ n : ℕ, Measurable fun a ↦ (G a).restrict (U n) := fun n ↦ by
    have hfm : ∀ a, IsFiniteMeasure ((G a).restrict (U n)) := fun a ↦
      ⟨by rw [Measure.restrict_apply_univ]; exact (hfin a n).lt_top⟩
    refine Measurable.measure_of_isPiSystem hgen' hpi ?_ ?_
    · rintro _ ⟨t, rfl⟩
      simp_rw [Measure.restrict_apply (hUm t), hinter]
      exact h _
    · simp_rw [Measure.restrict_apply_univ]
      exact h _
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have heq : (fun a ↦ G a B) = fun a ↦ ⨆ n : ℕ, (G a).restrict (U n) B := by
    funext a
    have hmono : Monotone fun n : ℕ ↦ B ∩ U n := fun m n hmn ↦
      Set.inter_subset_inter_right _ (hU (Nat.cast_le.2 hmn))
    simp_rw [Measure.restrict_apply hB]
    rw [← hmono.measure_iUnion, ← Set.inter_iUnion, hun, Set.inter_univ]
  rw [heq]
  exact Measurable.iSup fun n ↦ (Measure.measurable_coe hB).comp (hres n)

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}

/-- The law of a random measure is determined by the law of its values on a non-decreasing,
generating family of sets, where they are finite. -/
theorem identDistrib_of_monotone_family (hU : Monotone U)
    (hgen : borel ℝ≥0 = MeasurableSpace.generateFrom (Set.range U)) (hun : ⋃ n : ℕ, U n = Set.univ)
    {ξ : Ω → Measure ℝ≥0} {η : Ω' → Measure ℝ≥0} (hξ : Measurable ξ) (hη : Measurable η)
    (hfξ : ∀ᵐ ω ∂P, ∀ n : ℕ, ξ ω (U n) ≠ ∞) (hfη : ∀ᵐ ω ∂P', ∀ n : ℕ, η ω (U n) ≠ ∞)
    (h : IdentDistrib (fun ω t ↦ ξ ω (U t)) (fun ω t ↦ η ω (U t)) P P') : IdentDistrib ξ η P P' := by
  classical
  let F : Measure ℝ≥0 → ℝ≥0 → ℝ≥0∞ := fun μ t ↦ μ (U t)
  let R : Measure ℝ≥0 → Measure ℝ≥0 := fun μ ↦ if ∀ n : ℕ, μ (U n) ≠ ∞ then μ else 0
  have hRF : ∀ μ t, R μ (U t) = (fun x : ℝ≥0 → ℝ≥0∞ ↦ if ∀ n : ℕ, x n ≠ ∞ then x t else 0) (F μ) := by
    intro μ t
    by_cases hμ : ∀ n : ℕ, μ (U n) ≠ ∞
    · have hμ' : ∀ n : ℕ, F μ n ≠ ∞ := hμ
      have h1 : R μ = μ := ite_eq_left hμ
      rw [h1]
      exact (ite_eq_left hμ').symm
    · have hμ' : ¬ ∀ n : ℕ, F μ n ≠ ∞ := hμ
      have h1 : R μ = 0 := ite_eq_right hμ
      rw [h1]
      exact (ite_eq_right hμ').symm
  have hR : @Measurable _ _ (MeasurableSpace.comap F inferInstance) _ R := by
    refine @measurable_of_monotone_family U _ (MeasurableSpace.comap F inferInstance) hU hgen hun R ?_ ?_
    · intro μ n
      by_cases hμ : ∀ n : ℕ, μ (U n) ≠ ∞
      · have h1 : R μ = μ := ite_eq_left hμ
        rw [h1]
        exact hμ n
      · have h1 : R μ = 0 := ite_eq_right hμ
        simp [h1]
    · intro t
      have hset : {x : ℝ≥0 → ℝ≥0∞ | ∀ n : ℕ, x n ≠ ∞} = ⋂ n : ℕ, (fun x : ℝ≥0 → ℝ≥0∞ ↦ x n) ⁻¹' {∞}ᶜ := by
        ext x
        simp
      have hsm : MeasurableSet {x : ℝ≥0 → ℝ≥0∞ | ∀ n : ℕ, x n ≠ ∞} := by
        rw [hset]
        exact MeasurableSet.iInter fun n ↦ measurable_pi_apply _ (measurableSet_singleton _).compl
      have hg : Measurable fun x : ℝ≥0 → ℝ≥0∞ ↦ if ∀ n : ℕ, x n ≠ ∞ then x t else 0 :=
        Measurable.ite hsm (measurable_pi_apply t) measurable_const
      have hcomp : (fun μ ↦ R μ (U t)) =
          (fun x : ℝ≥0 → ℝ≥0∞ ↦ if ∀ n : ℕ, x n ≠ ∞ then x t else 0) ∘ F := funext fun μ ↦ hRF μ t
      rw [hcomp]
      exact hg.comp (comap_measurable F)
  refine ⟨hξ.aemeasurable, hη.aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hξ hS, Measure.map_apply hη hS]
  obtain ⟨S', hS', hSS'⟩ := hR hS
  have key : ∀ μ : Measure ℝ≥0, (∀ n : ℕ, μ (U n) ≠ ∞) → (μ ∈ S ↔ F μ ∈ S') := fun μ hμ ↦ by
    have h1 : μ ∈ F ⁻¹' S' ↔ μ ∈ R ⁻¹' S := by rw [hSS']
    have h2 : R μ = μ := ite_eq_left hμ
    rw [Set.mem_preimage, Set.mem_preimage, h2] at h1
    exact h1.symm
  have h1 : P (ξ ⁻¹' S) = P ((fun ω t ↦ ξ ω (U t)) ⁻¹' S') := by
    refine measure_congr ?_
    filter_upwards [hfξ] with ω hω using propext (key _ hω)
  have h2 : P' (η ⁻¹' S) = P' ((fun ω t ↦ η ω (U t)) ⁻¹' S') := by
    refine measure_congr ?_
    filter_upwards [hfη] with ω hω using propext (key _ hω)
  rw [h1, h2]
  exact h.measure_mem_eq hS'

/-- A random measure with the law of a Poisson process is a Poisson process. -/
theorem isPoissonProcess_of_identDistrib {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [IsProbabilityMeasure P] {ξ : Ω → Measure S} {η : Ω' → Measure S} (hξ : Measurable ξ)
    (h : IdentDistrib ξ η P P') (hη : IsPoissonProcess η ν P') : IsPoissonProcess ξ ν P where
  measurable := hξ
  sigmaFinite := hη.sigmaFinite
  hasLaw_apply B hB hν := (h.comp (Measure.measurable_coe hB)).symm.hasLaw (hη.hasLaw_apply B hB hν)
  iIndepFun_apply n B hB hν hd := by
    have hind := hη.iIndepFun_apply n B hB hν hd
    refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω ↦ ξ ω (B i)) fun i ↦
      ((Measure.measurable_coe (hB i)).comp hξ).aemeasurable).2 ?_
    have hu : Measurable fun (μ : Measure S) (i : Fin n) ↦ μ (B i) :=
      measurable_pi_iff.2 fun i ↦ Measure.measurable_coe (hB i)
    have h1 : IdentDistrib (fun ω i ↦ ξ ω (B i)) (fun ω i ↦ η ω (B i)) P P' := h.comp hu
    have hm : ∀ i, AEMeasurable (fun ω ↦ η ω (B i)) P' := fun i ↦
      ((Measure.measurable_coe (hB i)).comp hη.measurable).aemeasurable
    rw [h1.map_eq, hind.map_fun_eq_pi_map hm]
    congr 1
    funext i
    exact (h.comp (Measure.measurable_coe (hB i))).map_eq.symm

/-! ### Processes with independent Poisson increments -/

/-- The process `X` starts at `0`, and it has independent increments `D s t`, which are Poisson with
mean `c (t - s)`. The values are in `[0, ∞]`, so that the increments are given separately. -/
structure HasPoissonIncrements (X : ℝ≥0 → Ω → ℝ≥0∞) (D : ℝ≥0 → ℝ≥0 → Ω → ℝ≥0∞) (c : ℝ≥0) (P : Measure Ω) :
    Prop where
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  add : ∀ s t, s ≤ t → ∀ᵐ ω ∂P, X t ω = X s ω + D s t ω
  hasLaw : ∀ s t, s ≤ t → HasLaw (D s t) ((poissonMeasure (c * (t - s))).map fun n : ℕ ↦ (n : ℝ≥0∞)) P
  indep : ∀ (n : ℕ) (t : ℕ → ℝ≥0), Monotone t → iIndepFun (fun (i : Fin n) ω ↦ D (t i) (t (i + 1)) ω) P

/-- A finite set of times is contained in the values of a non-decreasing sequence started from `0`.
-/
theorem exists_monotone_enum (I : Finset ℝ≥0) :
    ∃ (n : ℕ) (t : ℕ → ℝ≥0), Monotone t ∧ t 0 = 0 ∧ ∀ s ∈ I, ∃ k ≤ n, t k = s := by
  classical
  let J := insert 0 I
  have hJ : 0 < J.card := Finset.card_pos.2 ⟨0, Finset.mem_insert_self _ _⟩
  let e := J.orderEmbOfFin rfl
  let t : ℕ → ℝ≥0 := fun k ↦ e ⟨min k (J.card - 1), by omega⟩
  have hsurj : ∀ s ∈ J, ∃ k ≤ J.card, t k = s := fun s hs ↦ by
    have : s ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hs
    obtain ⟨i, rfl⟩ := this
    refine ⟨i, i.2.le, congrArg e (Fin.ext ?_)⟩
    have := i.2
    change min (i : ℕ) (J.card - 1) = i
    omega
  have hmono : Monotone t := fun a b hab ↦ e.monotone (by
    rw [Fin.mk_le_mk]
    omega)
  refine ⟨J.card, t, hmono, ?_, fun s hs ↦ hsurj s (Finset.mem_insert_of_mem hs)⟩
  obtain ⟨k, -, hk⟩ := hsurj 0 (Finset.mem_insert_self _ _)
  exact le_antisymm (hk ▸ hmono (Nat.zero_le k)) zero_le

/-- The partial sums of `n` increments, at the ranks `k`. -/
private noncomputable def partialSums {ι : Type*} (n : ℕ) (k : ι → ℕ) (v : Fin n → ℝ≥0∞) (s : ι) : ℝ≥0∞ :=
  ∑ i : Fin n, if (i : ℕ) < k s then v i else 0

private theorem measurable_partialSums {ι : Type*} (n : ℕ) (k : ι → ℕ) : Measurable (partialSums n k) := by
  refine measurable_pi_iff.2 fun s ↦ Finset.measurable_sum _ fun i _ ↦ ?_
  split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

/-- The finite dimensional laws of a process with independent Poisson increments. -/
private theorem HasPoissonIncrements.map_restrict_eq {c : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ≥0∞} {D : ℝ≥0 → ℝ≥0 → Ω → ℝ≥0∞} (h : HasPoissonIncrements X D c P) {I : Finset ℝ≥0} {n : ℕ}
    {t : ℕ → ℝ≥0} (ht : Monotone t) (ht0 : t 0 = 0) {k : I → ℕ} (hk : ∀ s, k s ≤ n ∧ t (k s) = s) :
    P.map (fun ω ↦ I.restrict fun t ↦ X t ω) = (Measure.pi fun i : Fin n ↦
      (poissonMeasure (c * (t (i + 1) - t i))).map fun n : ℕ ↦ (n : ℝ≥0∞)).map (partialSums n k) := by
  have hpi := (h.indep n t ht).hasLaw_pi fun i : Fin n ↦
    h.hasLaw (t i) (t (i + 1)) (ht (Nat.le_succ _))
  rw [← hpi.map_eq, AEMeasurable.map_map_of_aemeasurable (measurable_partialSums n k).aemeasurable
    hpi.aemeasurable]
  refine Measure.map_congr ?_
  have hstep : ∀ᵐ ω ∂P, ∀ i : ℕ, X (t (i + 1)) ω = X (t i) ω + D (t i) (t (i + 1)) ω :=
    ae_all_iff.2 fun i ↦ h.add _ _ (ht (Nat.le_succ _))
  filter_upwards [hstep, h.zero] with ω hω h0
  have hsum : ∀ j, X (t j) ω = ∑ i ∈ Finset.range j, D (t i) (t (i + 1)) ω := by
    intro j
    induction j with
    | zero => rw [ht0, h0, Finset.sum_range_zero]
    | succ j ih => rw [hω, ih, Finset.sum_range_succ]
  funext s
  obtain ⟨hks, hts⟩ := hk s
  change X s ω = ∑ i : Fin n, if (i : ℕ) < k s then D (t i) (t (i + 1)) ω else 0
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < k s then D (t i) (t (i + 1)) ω else 0) n,
    ← Finset.sum_filter, ← hts, hsum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

/-- The law of a process with independent Poisson increments only depends on the rate. -/
theorem HasPoissonIncrements.identDistrib [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {c : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ≥0∞} {D : ℝ≥0 → ℝ≥0 → Ω → ℝ≥0∞} {X' : ℝ≥0 → Ω' → ℝ≥0∞} {D' : ℝ≥0 → ℝ≥0 → Ω' → ℝ≥0∞}
    (h : HasPoissonIncrements X D c P) (h' : HasPoissonIncrements X' D' c P')
    (hX : ∀ t, Measurable (X t)) (hX' : ∀ t, Measurable (X' t)) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X' t ω) P P' := by
  have hXm : AEMeasurable (fun ω t ↦ X t ω) P := (measurable_pi_iff.2 hX).aemeasurable
  have hXm' : AEMeasurable (fun ω t ↦ X' t ω) P' := (measurable_pi_iff.2 hX').aemeasurable
  refine ⟨hXm, hXm', ?_⟩
  have hfin : ∀ I : Finset ℝ≥0,
      P.map (fun ω ↦ I.restrict fun t ↦ X t ω) = P'.map (fun ω ↦ I.restrict fun t ↦ X' t ω) := by
    intro I
    obtain ⟨n, t, ht, ht0, hI⟩ := exists_monotone_enum I
    choose k hk using fun s : I ↦ hI s s.2
    rw [h.map_restrict_eq ht ht0 hk, h'.map_restrict_eq ht ht0 hk]
  have h1 := isProjectiveLimit_map hXm
  simp_rw [hfin] at h1
  exact h1.unique (isProjectiveLimit_map hXm')

/-! ### Counts of a Poisson process in intervals -/

/-- A variable with a Poisson law on `[0, ∞]` is almost surely a natural number. -/
theorem ae_exists_eq_natCast {X : Ω → ℝ≥0∞} {r : ℝ≥0}
    (hX : HasLaw X ((poissonMeasure r).map fun n : ℕ ↦ (n : ℝ≥0∞)) P) : ∀ᵐ ω ∂P, ∃ n : ℕ, X ω = n := by
  have hs : MeasurableSet {x : ℝ≥0∞ | ∃ n : ℕ, x = n} := by
    have h : {x : ℝ≥0∞ | ∃ n : ℕ, x = n} = Set.range fun n : ℕ ↦ (n : ℝ≥0∞) := by
      ext x
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩
    rw [h]
    exact (Set.countable_range _).measurableSet
  refine ae_of_ae_map hX.aemeasurable (p := fun x ↦ ∃ n : ℕ, x = n) ?_
  rw [hX.map_eq]
  exact (ae_map_iff measurable_from_nat.aemeasurable hs).2 (ae_of_all _ fun n ↦ ⟨n, rfl⟩)

/-- A natural number whose law is known in `[0, ∞]` has the same law in `ℕ`. -/
private theorem hasLaw_of_natCast {X : Ω → ℕ} {μ : Measure ℕ}
    (h : HasLaw (fun ω ↦ (X ω : ℝ≥0∞)) (μ.map fun n : ℕ ↦ (n : ℝ≥0∞)) P) : HasLaw X μ P := by
  have hg : Measurable fun x : ℝ≥0∞ ↦ ⌊x.toReal⌋₊ := Nat.measurable_floor.comp ENNReal.measurable_toReal
  have h1 : HasLaw (fun x : ℝ≥0∞ ↦ ⌊x.toReal⌋₊) μ (μ.map fun n : ℕ ↦ (n : ℝ≥0∞)) := by
    refine ⟨hg.aemeasurable, ?_⟩
    rw [Measure.map_map hg measurable_from_nat]
    convert Measure.map_id
    ext n
    simp
  refine (h1.comp h).congr (ae_of_all _ fun ω ↦ ?_)
  simp

/-- A Poisson process has no points in a set of intensity `0`. -/
theorem ae_apply_eq_zero_of_isPoissonProcess {S : Type*} [MeasurableSpace S] {ν : Measure S} {η : Ω → Measure S}
    (h : IsPoissonProcess η ν P) {B : Set S} (hB : MeasurableSet B) (hν : ν B = 0) : ∀ᵐ ω ∂P, η ω B = 0 := by
  have hl := h.hasLaw_apply B hB (by simp [hν])
  rw [hν, ENNReal.toNNReal_zero] at hl
  refine ae_of_ae_map hl.aemeasurable (p := fun x ↦ x = 0) ?_
  rw [hl.map_eq]
  refine (ae_map_iff (p := fun x : ℝ≥0∞ ↦ x = 0) measurable_from_nat.aemeasurable measurableSet_eq).2 ?_
  have h1 : poissonMeasure 0 ({0} : Set ℕ)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (measurableSet_singleton 0), poissonMeasure_singleton]
    simp
  filter_upwards [compl_mem_ae_iff.2 h1] with n hn
  have hn' : n = 0 := by simpa using hn
  simp [hn']

/-- Successive intervals `[s, t)` are disjoint. -/
private theorem pairwise_disjoint_Ico_fin {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t) :
    Pairwise (Function.onFun Disjoint fun i : Fin n ↦ Set.Ico (t i.castSucc) (t i.succ)) := by
  have key : ∀ i j : Fin n, i < j →
      Disjoint (Set.Ico (t i.castSucc) (t i.succ)) (Set.Ico (t j.castSucc) (t j.succ)) := fun i j hij ↦ by
    have h : t i.succ ≤ t j.castSucc := ht (Fin.le_def.2 (Nat.succ_le_of_lt (Fin.lt_def.1 hij)))
    exact Set.disjoint_left.2 fun x hx hy ↦ ((hx.2.trans_le h).trans_le hy.1).false
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

/-- Successive intervals `(s, t]` are disjoint. -/
private theorem pairwise_disjoint_Ioc_fin {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t) :
    Pairwise (Function.onFun Disjoint fun i : Fin n ↦ Set.Ioc (t i.castSucc) (t i.succ)) := by
  have key : ∀ i j : Fin n, i < j →
      Disjoint (Set.Ioc (t i.castSucc) (t i.succ)) (Set.Ioc (t j.castSucc) (t j.succ)) := fun i j hij ↦ by
    have h : t i.succ ≤ t j.castSucc := ht (Fin.le_def.2 (Nat.succ_le_of_lt (Fin.lt_def.1 hij)))
    exact Set.disjoint_left.2 fun x hx hy ↦ ((hx.2.trans h).trans_lt hy.1).false
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

variable {ξ : Ω → Measure ℝ≥0} {c : ℝ≥0}

/-- The intensity of `[s, t)`. -/
private theorem smul_lebesgueNNReal_Ico (c s t : ℝ≥0) :
    (c • lebesgueNNReal) (Set.Ico s t) = ((c * (t - s) : ℝ≥0) : ℝ≥0∞) := by
  rw [Measure.smul_apply, lebesgueNNReal_Ico, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_sub]

/-- The intensity of `(s, t]`. -/
private theorem smul_lebesgueNNReal_Ioc (c s t : ℝ≥0) :
    (c • lebesgueNNReal) (Set.Ioc s t) = ((c * (t - s) : ℝ≥0) : ℝ≥0∞) := by
  rw [Measure.smul_apply, lebesgueNNReal_Ioc, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_sub]

/-- The law of the number of points of a stationary Poisson process in `[s, t)`. -/
theorem hasLaw_Ico_of_isPoissonProcess (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) (s t : ℝ≥0) :
    HasLaw (fun ω ↦ ξ ω (Set.Ico s t)) ((poissonMeasure (c * (t - s))).map fun n : ℕ ↦ (n : ℝ≥0∞)) P := by
  have hl := h.hasLaw_apply (Set.Ico s t) measurableSet_Ico
    (by rw [smul_lebesgueNNReal_Ico]; exact ENNReal.coe_ne_top)
  rwa [smul_lebesgueNNReal_Ico, ENNReal.toNNReal_coe] at hl

/-- The law of the number of points of a stationary Poisson process in `(s, t]`. -/
theorem hasLaw_Ioc_of_isPoissonProcess (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) (s t : ℝ≥0) :
    HasLaw (fun ω ↦ ξ ω (Set.Ioc s t)) ((poissonMeasure (c * (t - s))).map fun n : ℕ ↦ (n : ℝ≥0∞)) P := by
  have hl := h.hasLaw_apply (Set.Ioc s t) measurableSet_Ioc
    (by rw [smul_lebesgueNNReal_Ioc]; exact ENNReal.coe_ne_top)
  rwa [smul_lebesgueNNReal_Ioc, ENNReal.toNNReal_coe] at hl

/-- The numbers of points of a stationary Poisson process in successive intervals `[s, t)` are
independent. -/
theorem iIndepFun_Ico_of_isPoissonProcess (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) {n : ℕ}
    {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t) :
    iIndepFun (fun (i : Fin n) ω ↦ ξ ω (Set.Ico (t i.castSucc) (t i.succ))) P :=
  h.iIndepFun_apply n (fun i ↦ Set.Ico (t i.castSucc) (t i.succ)) (fun _ ↦ measurableSet_Ico)
    (fun i ↦ by rw [smul_lebesgueNNReal_Ico]; exact ENNReal.coe_ne_top) (pairwise_disjoint_Ico_fin ht)

/-- The numbers of points of a stationary Poisson process in successive intervals `(s, t]` are
independent. -/
theorem iIndepFun_Ioc_of_isPoissonProcess (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) {n : ℕ}
    {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t) :
    iIndepFun (fun (i : Fin n) ω ↦ ξ ω (Set.Ioc (t i.castSucc) (t i.succ))) P :=
  h.iIndepFun_apply n (fun i ↦ Set.Ioc (t i.castSucc) (t i.succ)) (fun _ ↦ measurableSet_Ioc)
    (fun i ↦ by rw [smul_lebesgueNNReal_Ioc]; exact ENNReal.coe_ne_top) (pairwise_disjoint_Ioc_fin ht)

/-- A non-decreasing sequence of times, stopped at the rank `n`. -/
private theorem monotone_comp_val {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) :
    Monotone fun i : Fin (n + 1) ↦ t i := fun _ _ hij ↦ ht hij

/-- The process `ξ [0, t)` of a stationary Poisson process. -/
theorem hasPoissonIncrements_Iio (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) :
    HasPoissonIncrements (fun t ω ↦ ξ ω (Set.Iio t)) (fun s t ω ↦ ξ ω (Set.Ico s t)) c P where
  zero := ae_of_all _ fun ω ↦ by rw [Iio_zero_nnreal, measure_empty]
  add s t hst := ae_of_all _ fun ω ↦ by
    rw [← Set.Iio_union_Ico_eq_Iio hst, measure_union ?_ measurableSet_Ico]
    exact Set.disjoint_left.2 fun x hx hy ↦ (lt_of_lt_of_le hx hy.1).false
  hasLaw s t _ := hasLaw_Ico_of_isPoissonProcess h s t
  indep n _ ht := iIndepFun_Ico_of_isPoissonProcess h (monotone_comp_val ht n)

/-- The process `ξ [0, t]` of a stationary Poisson process. -/
theorem hasPoissonIncrements_Iic (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) :
    HasPoissonIncrements (fun t ω ↦ ξ ω (Set.Iic t)) (fun s t ω ↦ ξ ω (Set.Ioc s t)) c P where
  zero := by
    have h0 : Set.Iic (0 : ℝ≥0) = {0} := by
      ext x
      simp
    rw [h0]
    refine ae_apply_eq_zero_of_isPoissonProcess h (measurableSet_singleton 0) ?_
    rw [Measure.smul_apply, lebesgueNNReal_singleton, smul_zero]
  add s t hst := ae_of_all _ fun ω ↦ by
    rw [← Set.Iic_union_Ioc_eq_Iic hst, measure_union ?_ measurableSet_Ioc]
    exact Set.disjoint_left.2 fun x hx hy ↦ (lt_of_le_of_lt hx hy.1).false
  hasLaw s t _ := hasLaw_Ioc_of_isPoissonProcess h s t
  indep n _ ht := iIndepFun_Ioc_of_isPoissonProcess h (monotone_comp_val ht n)

/-- A process with independent Poisson increments is almost surely finite at the integers. -/
theorem HasPoissonIncrements.ae_ne_top {X : ℝ≥0 → Ω → ℝ≥0∞} {D : ℝ≥0 → ℝ≥0 → Ω → ℝ≥0∞}
    (h : HasPoissonIncrements X D c P) : ∀ᵐ ω ∂P, ∀ n : ℕ, X n ω ≠ ∞ := by
  refine ae_all_iff.2 fun n ↦ ?_
  filter_upwards [h.zero, h.add 0 n zero_le, ae_exists_eq_natCast (h.hasLaw 0 n zero_le)] with ω h0 h1 h2
  obtain ⟨k, hk⟩ := h2
  rw [h1, h0, hk, zero_add]
  exact ENNReal.natCast_ne_top k

/-- Stationary Poisson processes exist. -/
private theorem exists_stationary_isPoissonProcess (c : ℝ≥0) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (η : Ω₀ → Measure ℝ≥0),
      IsProbabilityMeasure P₀ ∧ IsPoissonProcess η (c • lebesgueNNReal) P₀ := by
  have := sigmaFinite_lebesgueNNReal
  exact Kallenberg.Internal.InfinitelyDivisible.exists_isPoissonProcess _

/-- A random measure is a stationary Poisson process if `ξ [0, t)` has independent Poisson
increments. -/
theorem isPoissonProcess_of_Iio [IsProbabilityMeasure P] (hξ : Measurable ξ) {D : ℝ≥0 → ℝ≥0 → Ω → ℝ≥0∞}
    (h : HasPoissonIncrements (fun t ω ↦ ξ ω (Set.Iio t)) D c P) : IsPoissonProcess ξ (c • lebesgueNNReal) P := by
  obtain ⟨Ω₀, _, P₀, η, _, hη⟩ := exists_stationary_isPoissonProcess c
  have h' := hasPoissonIncrements_Iio hη
  refine isPoissonProcess_of_identDistrib hξ (identDistrib_of_monotone_family (U := Set.Iio)
    (fun _ _ hst ↦ Set.Iio_subset_Iio hst) (borel_eq_generateFrom_Iio _) ?_ hξ hη.measurable h.ae_ne_top h'.ae_ne_top
    (h.identDistrib h' (fun t ↦ (Measure.measurable_coe measurableSet_Iio).comp hξ)
      fun t ↦ (Measure.measurable_coe measurableSet_Iio).comp hη.measurable)) hη
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact Set.mem_iUnion.2 ⟨n, hn⟩

/-- A random measure is a stationary Poisson process if `ξ [0, t]` has independent Poisson
increments. -/
theorem isPoissonProcess_of_Iic [IsProbabilityMeasure P] (hξ : Measurable ξ) {D : ℝ≥0 → ℝ≥0 → Ω → ℝ≥0∞}
    (h : HasPoissonIncrements (fun t ω ↦ ξ ω (Set.Iic t)) D c P) : IsPoissonProcess ξ (c • lebesgueNNReal) P := by
  obtain ⟨Ω₀, _, P₀, η, _, hη⟩ := exists_stationary_isPoissonProcess c
  have h' := hasPoissonIncrements_Iic hη
  refine isPoissonProcess_of_identDistrib hξ (identDistrib_of_monotone_family (U := Set.Iic)
    (fun _ _ hst ↦ Set.Iic_subset_Iic.2 hst) (borel_eq_generateFrom_Iic _) ?_ hξ hη.measurable h.ae_ne_top h'.ae_ne_top
    (h.identDistrib h' (fun t ↦ (Measure.measurable_coe measurableSet_Iic).comp hξ)
      fun t ↦ (Measure.measurable_coe measurableSet_Iic).comp hη.measurable)) hη
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge x
  exact Set.mem_iUnion.2 ⟨n, hn⟩

/-! ### Poisson processes are simple -/

/-- A measure on `ℝ≥0` is a point measure if its values on the intervals `[p, q)` are integers, for
`p` and `q` in a dense set which contains the integers. -/
theorem isPointMeasure_of_dense {μ : Measure ℝ≥0} {D : Set ℝ≥0} (hD : Dense D) (hn : ∀ n : ℕ, (n : ℝ≥0) ∈ D)
    (h : ∀ p ∈ D, ∀ q ∈ D, ∃ n : ℕ, μ (Set.Ico p q) = n) : μ.IsPointMeasure := by
  intro B hB hb
  have h0 : (0 : ℝ≥0) ∈ D := by simpa using hn 0
  obtain ⟨M, hM⟩ : ∃ M : ℕ, B ⊆ Set.Ico 0 (M : ℝ≥0) := by
    obtain ⟨r, hr⟩ := hb.subset_closedBall 0
    obtain ⟨M, hM⟩ := exists_nat_gt r
    refine ⟨M, fun x hx ↦ ⟨zero_le, ?_⟩⟩
    have h1 : dist x 0 ≤ r := hr hx
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg x.coe_nonneg] at h1
    exact_mod_cast h1.trans_lt hM
  obtain ⟨m₀, hm₀⟩ := h 0 h0 M (hn M)
  have hgen := (BorelSpace.measurable_eq (α := ℝ≥0)).trans (hD.borel_eq_generateFrom_Ico_mem_aux
    (fun x hx ↦ by rw [le_antisymm (hx 0) zero_le]; exact h0)
    (fun x y hxy he ↦ absurd he (Set.nonempty_Ioo.2 hxy).ne_empty))
  have key : ∀ A : Set ℝ≥0, MeasurableSet A → ∃ n : ℕ, μ (A ∩ Set.Ico 0 (M : ℝ≥0)) = n := by
    refine MeasurableSpace.induction_on_inter (C := fun A _ ↦ ∃ n : ℕ, μ (A ∩ Set.Ico 0 (M : ℝ≥0)) = n)
      hgen (isPiSystem_Ico_mem D D) ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro _ ⟨p, hp, q, hq, -, rfl⟩
      rw [Set.Ico_inter_Ico, sup_of_le_left (zero_le : (0 : ℝ≥0) ≤ p)]
      rcases le_total q (M : ℝ≥0) with hqM | hqM
      · rw [inf_of_le_left hqM]
        exact h p hp q hq
      · rw [inf_of_le_right hqM]
        exact h p hp M (hn M)
    · rintro A hA ⟨n, hn'⟩
      refine ⟨m₀ - n, ?_⟩
      have h1 := measure_inter_add_sdiff (μ := μ) (Set.Ico 0 (M : ℝ≥0)) hA
      rw [Set.inter_comm, hn', hm₀, add_comm] at h1
      have h2 : Aᶜ ∩ Set.Ico 0 (M : ℝ≥0) = Set.Ico 0 (M : ℝ≥0) \ A := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
        tauto
      rw [h2, ENNReal.eq_sub_of_add_eq (ENNReal.natCast_ne_top n) h1, ENNReal.natCast_sub]
    · intro f hd hf hfn
      choose k hk using hfn
      have h1 : μ ((⋃ i, f i) ∩ Set.Ico 0 (M : ℝ≥0)) = ∑' i, (k i : ℝ≥0∞) := by
        rw [Set.iUnion_inter, measure_iUnion
          (fun i j hij ↦ (hd hij).mono Set.inter_subset_left Set.inter_subset_left)
          fun i ↦ (hf i).inter measurableSet_Ico]
        exact tsum_congr hk
      have h2 : ∑' i, (k i : ℝ≥0∞) ≠ ∞ := by
        rw [← h1]
        refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
        rw [hm₀]
        exact ENNReal.natCast_ne_top m₀
      have h3 := ENNReal.finite_const_le_of_tsum_ne_top h2 one_ne_zero
      refine ⟨∑ i ∈ h3.toFinset, k i, ?_⟩
      rw [h1, tsum_eq_sum (s := h3.toFinset) ?_, Nat.cast_sum]
      intro i hi
      by_contra hne
      refine hi (h3.mem_toFinset.2 ?_)
      have hki : k i ≠ 0 := fun h ↦ hne (by rw [h, Nat.cast_zero])
      change (1 : ℝ≥0∞) ≤ k i
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hki
  have h1 := key B hB
  rwa [Set.inter_eq_left.2 hM] at h1

/-- A Poisson variable with mean `r` is at least `2` with probability at most `r ^ 2`. -/
theorem poissonMeasure_two_le (r : ℝ≥0) : poissonMeasure r {n | 2 ≤ n} ≤ ENNReal.ofReal ((r : ℝ) ^ 2) := by
  have hset : {n : ℕ | 2 ≤ n} = ({0, 1} : Set ℕ)ᶜ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have h01 : (poissonMeasure r).real ({0, 1} : Set ℕ) = Real.exp (-r) + Real.exp (-r) * r := by
    rw [Set.insert_eq, measureReal_union (by simp) (measurableSet_singleton 1), poissonMeasure_real_singleton,
      poissonMeasure_real_singleton]
    simp
  have hreal : (poissonMeasure r).real {n | 2 ≤ n} ≤ (r : ℝ) ^ 2 := by
    rw [hset, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, h01]
    have h1 := Real.add_one_le_exp (-(r : ℝ))
    have h2 := mul_le_mul_of_nonneg_right h1 (add_nonneg zero_le_one r.coe_nonneg)
    nlinarith
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hreal

/-- A stationary Poisson process has no multiple points. -/
theorem ae_singleton_lt_two (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) : ∀ᵐ ω ∂P, ∀ s, ξ ω {s} < 2 := by
  have key : ∀ M : ℕ, ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s < M → ξ ω {s} < 2 := by
    intro M
    have hbound : ∀ n : ℕ, P {ω | ¬ ∀ s : ℝ≥0, s < M → ξ ω {s} < 2} ≤
        ENNReal.ofReal ((M * (c : ℝ) ^ 2) / ((n + 1 : ℕ) : ℝ)) := by
      intro n
      have hpos : (0 : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) := Nat.cast_pos.2 n.succ_pos
      let J : ℕ → Set ℝ≥0 := fun k ↦
        Set.Ico ((k : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) (((k + 1 : ℕ) : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0))
      have hsub : {ω | ¬ ∀ s : ℝ≥0, s < M → ξ ω {s} < 2} ⊆
          ⋃ k ∈ Finset.range (M * (n + 1)), {ω | (2 : ℝ≥0∞) ≤ ξ ω (J k)} := by
        intro ω hω
        have hω' : ¬ ∀ s : ℝ≥0, s < M → ξ ω {s} < 2 := hω
        push Not at hω'
        obtain ⟨s, hs, h2⟩ := hω'
        have h3 : (⌊s * ((n + 1 : ℕ) : ℝ≥0)⌋₊ : ℝ≥0) ≤ s * ((n + 1 : ℕ) : ℝ≥0) := Nat.floor_le zero_le
        refine Set.mem_iUnion₂.2 ⟨⌊s * ((n + 1 : ℕ) : ℝ≥0)⌋₊, Finset.mem_range.2 ?_, ?_⟩
        · have h4 : (⌊s * ((n + 1 : ℕ) : ℝ≥0)⌋₊ : ℝ≥0) < ((M * (n + 1) : ℕ) : ℝ≥0) := by
            rw [Nat.cast_mul]
            exact h3.trans_lt (mul_lt_mul_of_pos_right hs hpos)
          exact_mod_cast h4
        · refine h2.trans (measure_mono (Set.singleton_subset_iff.2 ⟨?_, ?_⟩))
          · exact (div_le_iff₀ hpos).2 h3
          · rw [lt_div_iff₀ hpos, Nat.cast_add_one ⌊s * ((n + 1 : ℕ) : ℝ≥0)⌋₊]
            exact Nat.lt_floor_add_one (s * ((n + 1 : ℕ) : ℝ≥0))
      have hone : ∀ k, P {ω | (2 : ℝ≥0∞) ≤ ξ ω (J k)} ≤
          ENNReal.ofReal (((c : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2) := by
        intro k
        have hlen : c * (((k + 1 : ℕ) : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0) - (k : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) =
            c / ((n + 1 : ℕ) : ℝ≥0) := by
          rw [← tsub_div, Nat.cast_add_one k, add_tsub_cancel_left, mul_one_div]
        have hl := hasLaw_Ico_of_isPoissonProcess h ((k : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0))
          (((k + 1 : ℕ) : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0))
        rw [hlen] at hl
        have hs2 : MeasurableSet {x : ℝ≥0∞ | 2 ≤ x} := measurableSet_Ici
        rw [hl.measure_eq (p := fun x ↦ 2 ≤ x) hs2, Measure.map_apply measurable_from_nat hs2]
        have hpre : (fun n : ℕ ↦ (n : ℝ≥0∞)) ⁻¹' {x | 2 ≤ x} = {n : ℕ | 2 ≤ n} := by
          ext j
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          exact_mod_cast Iff.rfl
        rw [hpre]
        refine (poissonMeasure_two_le _).trans (le_of_eq ?_)
        rw [NNReal.coe_div, NNReal.coe_natCast]
      refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hone k).trans (le_of_eq ?_)))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
      rw [Nat.cast_mul]
      field_simp
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((M * (c : ℝ) ^ 2) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h1 := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat ((M : ℝ) * (c : ℝ) ^ 2))
      simpa using ENNReal.tendsto_ofReal h1
    exact ae_iff.2 (le_antisymm (ge_of_tendsto' hlim hbound) zero_le)
  filter_upwards [ae_all_iff.2 key] with ω hω s
  obtain ⟨M, hM⟩ := exists_nat_gt s
  exact hω M s hM

/-- A stationary Poisson process is almost surely a simple point measure. -/
theorem ae_isSimplePointMeasure_of_isPoissonProcess (h : IsPoissonProcess ξ (c • lebesgueNNReal) P) :
    ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure := by
  obtain ⟨D₀, hD₀c, hD₀⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let D : Set ℝ≥0 := D₀ ∪ Set.range fun n : ℕ ↦ (n : ℝ≥0)
  have hDc : D.Countable := hD₀c.union (Set.countable_range _)
  have hnat : ∀ᵐ ω ∂P, ∀ p ∈ D, ∀ q ∈ D, ∃ n : ℕ, ξ ω (Set.Ico p q) = n :=
    (ae_ball_iff hDc).2 fun p _ ↦ (ae_ball_iff hDc).2 fun q _ ↦
      ae_exists_eq_natCast (hasLaw_Ico_of_isPoissonProcess h p q)
  filter_upwards [hnat, ae_singleton_lt_two h] with ω h1 h2
  have hpt : (ξ ω).IsPointMeasure :=
    isPointMeasure_of_dense (D := D) (hD₀.mono Set.subset_union_left)
      (fun n ↦ Set.mem_union_right _ (Set.mem_range_self n)) h1
  refine ⟨hpt, fun s ↦ ?_⟩
  obtain ⟨n, hn⟩ := hpt {s} (measurableSet_singleton s) Bornology.isBounded_singleton
  have h3 : n < 2 := by
    have h4 := h2 s
    rw [hn] at h4
    exact_mod_cast h4
  rw [hn]
  interval_cases n
  · exact Or.inl Nat.cast_zero
  · exact Or.inr Nat.cast_one

/-! ### The two descriptions of stationary Poisson processes -/

/-- [kallenberg2021], before Theorem 13.6: the book's definition of a stationary Poisson process of
rate `c > 0` agrees with that of Chapter 7, with intensity `c` times Lebesgue measure. The first is
a simple point process with stationary, independent increments, such that `ξ [0, t)` is Poisson
distributed with mean `c t`. -/
theorem isPoissonProcess_iff_increments {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure ℝ≥0} (hξ : Measurable ξ) {c : ℝ≥0} (_hc : 0 < c) :
    IsPoissonProcess ξ (c • lebesgueNNReal) P ↔
      (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ∧ HasStationaryIndepMasses ξ P ∧
        ∀ t : ℝ≥0, HasLaw (fun ω ↦ ξ ω (Set.Ico 0 t))
          ((poissonMeasure (c * t)).map fun n : ℕ ↦ (n : ℝ≥0∞)) P := by
  constructor
  · intro h
    have hl : ∀ t : ℝ≥0, HasLaw (fun ω ↦ ξ ω (Set.Ico 0 t))
        ((poissonMeasure (c * t)).map fun n : ℕ ↦ (n : ℝ≥0∞)) P := fun t ↦ by
      have h1 := hasLaw_Ico_of_isPoissonProcess h 0 t
      rwa [tsub_zero] at h1
    refine ⟨ae_isSimplePointMeasure_of_isPoissonProcess h, ⟨fun s u ↦ ?_, fun n t ht ↦ ?_⟩, hl⟩
    · have h1 := hasLaw_Ico_of_isPoissonProcess h s (s + u)
      rw [add_tsub_cancel_left] at h1
      exact h1.identDistrib (hl u)
    · exact iIndepFun_Ico_of_isPoissonProcess h ht
  · rintro ⟨-, h, hl⟩
    refine isPoissonProcess_of_Iio (D := fun s t ω ↦ ξ ω (Set.Ico s t)) hξ ⟨?_, ?_, ?_, ?_⟩
    · exact ae_of_all _ fun ω ↦ by rw [Iio_zero_nnreal, measure_empty]
    · intro s t hst
      refine ae_of_all _ fun ω ↦ ?_
      rw [← Set.Iio_union_Ico_eq_Iio hst, measure_union ?_ measurableSet_Ico]
      exact Set.disjoint_left.2 fun x hx hy ↦ (lt_of_lt_of_le hx hy.1).false
    · intro s t hst
      have h1 := (h.stationary s (t - s)).symm.hasLaw (hl (t - s))
      rwa [add_tsub_cancel_of_le hst] at h1
    · intro n t ht
      exact h.indep n (fun i ↦ t i) (monotone_comp_val ht n)

/-! ### Counting processes -/

/-- The infimum, over a dense sequence, of the times where a counting path is at least `n + 1` is
attained. -/
theorem iInf_dense_le_iff {N : ℝ≥0 → ℕ} (hm : Monotone N) (hj : IsPureJumpPath N) {d : ℕ → ℝ≥0}
    (hd : DenseRange d) (n : ℕ) (t : ℝ≥0) :
    (⨅ k, if n + 1 ≤ N (d k) then (d k : ℝ≥0∞) else ∞) ≤ t ↔ n + 1 ≤ N t := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hj.eventually_right t)
  constructor
  · intro h
    obtain ⟨k, hk⟩ := iInf_lt_iff.1 (h.trans_lt (ENNReal.coe_lt_coe.2 hu))
    by_cases hc : n + 1 ≤ N (d k)
    · rw [ite_eq_left hc, ENNReal.coe_lt_coe] at hk
      rcases le_or_gt (d k) t with hdt | hdt
      · exact hc.trans (hm hdt)
      · have h1 : N (d k) = N t := hsub ⟨hdt, hk⟩
        rwa [h1] at hc
    · rw [ite_eq_right hc] at hk
      exact absurd hk not_top_lt
  · intro h
    by_contra hlt
    obtain ⟨v, htv, hv⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (not_le.1 hlt)
    obtain ⟨k, hk⟩ := hd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.2 (ENNReal.coe_lt_coe.1 htv))
    refine absurd (hv.trans_le (iInf_le _ k)) (not_lt.2 ?_)
    rw [ite_eq_left (h.trans (hm hk.1.le))]
    exact ENNReal.coe_le_coe.2 hk.2.le

/-- The increments of the counting function are the masses of the intervals `(s, t]`. -/
theorem natCast_sub_eq_Ioc {η : Measure ℝ≥0} {N : ℝ≥0 → ℕ} (hN : ∀ t, (N t : ℝ≥0∞) = η (Set.Iic t)) {s t : ℝ≥0}
    (hst : s ≤ t) : ((N t - N s : ℕ) : ℝ≥0∞) = η (Set.Ioc s t) := by
  have h1 : η (Set.Ioc s t) + N s = N t := by
    rw [hN, hN, add_comm, ← Set.Iic_union_Ioc_eq_Iic hst, measure_union ?_ measurableSet_Ioc]
    exact Set.disjoint_left.2 fun x hx hy ↦ (lt_of_le_of_lt hx hy.1).false
  rw [ENNReal.natCast_sub, ENNReal.eq_sub_of_add_eq (ENNReal.natCast_ne_top _) h1]

/-- A counting process is the counting process of a random measure. -/
theorem exists_measurable_measure_Iic {N : ℝ≥0 → Ω → ℕ} (hN : ∀ t, Measurable (N t)) :
    ∃ ξ : Ω → Measure ℝ≥0, Measurable ξ ∧ ∀ ω, (Monotone fun t ↦ N t ω) → (IsPureJumpPath fun t ↦ N t ω) →
      ∀ t, (N t ω : ℝ≥0∞) = ξ ω (Set.Iic t) := by
  classical
  let d := TopologicalSpace.denseSeq ℝ≥0
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq ℝ≥0
  let σ : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ⨅ k, if n + 1 ≤ N (d k) ω then (d k : ℝ≥0∞) else ∞
  have hσ : ∀ n, Measurable (σ n) := fun n ↦ Measurable.iInf fun k ↦
    Measurable.ite (hN (d k) (measurableSet_Ici (a := n + 1))) measurable_const measurable_const
  let δ : ℕ → Ω → Measure ℝ≥0 := fun n ω ↦ if σ n ω = ∞ then 0 else Measure.dirac (σ n ω).toNNReal
  have hδ : ∀ n, Measurable (δ n) := fun n ↦
    Measurable.ite (hσ n (measurableSet_singleton ∞)) measurable_const
      (Measure.measurable_dirac.comp (ENNReal.measurable_toNNReal.comp (hσ n)))
  refine ⟨fun ω ↦ Measure.sum fun n ↦ δ n ω, ?_, fun ω hm hj t ↦ ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp_rw [Measure.sum_apply _ hB]
    exact Measurable.tsum fun n ↦ (Measure.measurable_coe hB).comp (hδ n)
  · rw [Measure.sum_apply _ measurableSet_Iic, ← tsum_ite_succ_le (N t ω)]
    refine tsum_congr fun n ↦ ?_
    have hiff : σ n ω ≤ t ↔ n + 1 ≤ N t ω := iInf_dense_le_iff hm hj hd n t
    by_cases htop : σ n ω = ∞
    · have h1 : δ n ω = 0 := ite_eq_left htop
      have h2 : ¬ n + 1 ≤ N t ω := by
        rw [← hiff, htop]
        exact not_le.2 ENNReal.coe_lt_top
      rw [h1, ite_eq_right h2, Measure.coe_zero, Pi.zero_apply]
    · have h1 : δ n ω = Measure.dirac (σ n ω).toNNReal := ite_eq_right htop
      have h2 : (σ n ω).toNNReal ≤ t ↔ n + 1 ≤ N t ω := by
        rw [← hiff, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal htop]
      rw [h1, Measure.dirac_apply' _ measurableSet_Iic]
      by_cases h3 : n + 1 ≤ N t ω
      · rw [ite_eq_left h3, Set.indicator_of_mem (show _ ∈ Set.Iic t from h2.2 h3), Pi.one_apply]
      · rw [ite_eq_right h3, Set.indicator_of_notMem (show _ ∉ Set.Iic t from fun h ↦ h3 (h2.1 h))]

/-- Check of `IsPoissonCounting`: a process is a homogeneous Poisson process of rate `c` iff it
counts the points in `[0, t]` of a Poisson process, in the sense of Chapter 7, with intensity `c`
times Lebesgue measure. -/
theorem isPoissonCounting_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} (hN : ∀ t, Measurable (N t)) {c : ℝ≥0} :
    IsPoissonCounting N c P ↔ ∃ ξ : Ω → Measure ℝ≥0, IsPoissonProcess ξ (c • lebesgueNNReal) P ∧
      ∀ᵐ ω ∂P, ∀ t, (N t ω : ℝ≥0∞) = ξ ω (Set.Iic t) := by
  constructor
  · intro h
    obtain ⟨ξ, hξ, hξN⟩ := exists_measurable_measure_Iic hN
    have hae : ∀ᵐ ω ∂P, ∀ t, (N t ω : ℝ≥0∞) = ξ ω (Set.Iic t) := by
      filter_upwards [h.monotone_ae, h.pureJump_ae] with ω h1 h2 using hξN ω h1 h2
    refine ⟨ξ, isPoissonProcess_of_Iic (D := fun s t ω ↦ ((N t ω - N s ω : ℕ) : ℝ≥0∞)) hξ ⟨?_, ?_, ?_, ?_⟩, hae⟩
    · filter_upwards [hae, h.zero_ae] with ω h1 h2
      rw [← h1, h2, Nat.cast_zero]
    · intro s t hst
      filter_upwards [hae, h.monotone_ae] with ω h1 h2
      rw [← h1, ← h1, ← Nat.cast_add, Nat.add_sub_cancel' (h2 hst)]
    · intro s t hst
      have h1 := h.hasLaw_increment s (t - s)
      rw [add_tsub_cancel_of_le hst] at h1
      exact (hasLaw_map measurable_from_nat.aemeasurable).comp h1
    · intro n t ht
      exact (h.hasIndepIncrements n (fun i ↦ t i) (monotone_comp_val ht n)).comp
        (fun _ k ↦ (k : ℝ≥0∞)) fun _ ↦ measurable_from_nat
  · rintro ⟨ξ, h, hae⟩
    refine ⟨hN, ?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hae, (hasPoissonIncrements_Iic h).zero] with ω h1 h2
      have h3 := (h1 0).trans h2
      exact_mod_cast h3
    · filter_upwards [hae] with ω h1 using monotone_of_natCast_eq h1
    · filter_upwards [hae] with ω h1 using isPureJumpPath_of_natCast_eq h1
    · intro s u
      have h1 := hasLaw_Ioc_of_isPoissonProcess h s (s + u)
      rw [add_tsub_cancel_left] at h1
      refine hasLaw_of_natCast (h1.congr ?_)
      filter_upwards [hae] with ω h2 using natCast_sub_eq_Ioc h2 le_self_add
    · intro n t ht
      have hg : Measurable fun x : ℝ≥0∞ ↦ ⌊x.toReal⌋₊ := Nat.measurable_floor.comp ENNReal.measurable_toReal
      refine ((iIndepFun_Ioc_of_isPoissonProcess h ht).comp (fun _ x ↦ ⌊x.toReal⌋₊) fun _ ↦ hg).congr fun i ↦ ?_
      filter_upwards [hae] with ω h2
      change ⌊(ξ ω (Set.Ioc (t i.castSucc) (t i.succ))).toReal⌋₊ = _
      rw [← natCast_sub_eq_Ioc h2 (ht (Fin.castSucc_lt_succ (i := i)).le), ENNReal.toReal_natCast, Nat.floor_natCast]

end Law

end Kallenberg.Internal.JumpProcess
