/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Kallenberg.Measure.Localized

/-! # Auxiliary results ([kallenberg2021], 6.20, 6.21)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.Attraction`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal NNReal OnePoint

namespace Kallenberg.Internal.LimitTheorems

/-- Bounded finiteness on a proper metric space gives Mathlib's local finiteness predicate. -/
theorem isLocallyFiniteMeasure_of_isBoundedlyFinite
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [ProperSpace E]
    (ν : Measure E) [ν.IsBoundedlyFinite] : IsLocallyFiniteMeasure ν := by
  refine ⟨fun x ↦ ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds _ zero_lt_one, ?_⟩⟩
  exact Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded Metric.isBounded_closedBall

/-- Vague convergence for nonnegative tests extends to signed compactly supported tests. -/
theorem tendsto_integral_sub_of_tendsto_integral
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
    (μ : ℕ → Measure E) [∀ n, IsFiniteMeasure (μ n)] (ν : Measure E)
    [IsLocallyFiniteMeasure ν]
    (hv : ∀ f : E → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Tendsto (fun n ↦ ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)))
    (f : E → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun n ↦ ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  let fp : E → ℝ := fun x ↦ max (f x) 0
  let fn : E → ℝ := fun x ↦ max (-f x) 0
  have hfp : Continuous fp := hf.max continuous_const
  have hfn : Continuous fn := hf.neg.max continuous_const
  have hfpc : HasCompactSupport fp := by
    change HasCompactSupport ((fun r : ℝ ↦ max r 0) ∘ f)
    exact hfc.comp_left (by simp)
  have hfnc : HasCompactSupport fn := by
    change HasCompactSupport ((fun r : ℝ ↦ max r 0) ∘ (fun x ↦ -f x))
    exact hfc.neg.comp_left (by simp)
  have hvp := hv fp hfp hfpc (fun x ↦ le_max_right _ _)
  have hvn := hv fn hfn hfnc (fun x ↦ le_max_right _ _)
  have heq (m : Measure E) [IsLocallyFiniteMeasure m] :
      (∫ x, f x ∂m) = (∫ x, fp x ∂m) - ∫ x, fn x ∂m := by
    rw [← integral_sub (hfp.integrable_of_hasCompactSupport hfpc)
      (hfn.integrable_of_hasCompactSupport hfnc)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      (max_zero_sub_max_neg_zero_eq_self (f x)).symm)
  rw [heq ν]
  apply (hvp.sub hvn).congr'
  filter_upwards [] with n
  exact (heq (μ n)).symm

/-- A vague limit of probability measures has total mass at most one. -/
theorem measure_univ_le_one_of_vague
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [ProperSpace E] [BorelSpace E]
    [Zero E]
    (μ : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μ n)] (ν : Measure E)
    [ν.IsBoundedlyFinite]
    (hv : ∀ f : E → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Tendsto (fun n ↦ ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν))) :
    ν Set.univ ≤ 1 := by
  let _ : IsLocallyFiniteMeasure ν := isLocallyFiniteMeasure_of_isBoundedlyFinite ν
  have hle (n : ℕ) : ν (Metric.closedBall 0 n) ≤ 1 := by
    obtain ⟨g, hgK, -, hgc, hg01⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_closedBall (0 : E) n) isClosed_empty (disjoint_empty _)
    have hgi : Integrable g ν := g.continuous.integrable_of_hasCompactSupport hgc
    calc
      ν (Metric.closedBall 0 n) ≤ ENNReal.ofReal (∫ x, g x ∂ν) := by
        apply hgi.measure_le_integral (Eventually.of_forall fun x ↦ (hg01 x).1)
        intro x hx
        simp [hgK hx]
      _ ≤ 1 := by
        apply le_of_tendsto (ENNReal.tendsto_ofReal
          (hv g g.continuous hgc fun x ↦ (hg01 x).1))
        filter_upwards [] with k
        simpa using (integral_le_measure (μ := μ k) (s := Set.univ)
          (fun x _ ↦ (hg01 x).2) (by simp))
  have hlim := tendsto_measure_iUnion_atTop (μ := ν)
    (s := fun n : ℕ ↦ Metric.closedBall 0 n) (fun m n hmn ↦
      Metric.closedBall_subset_closedBall (by exact_mod_cast hmn))
  rw [Metric.iUnion_closedBall_nat] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall hle)

/-- Tightness prevents any mass from escaping in a vague limit of probability measures. -/
theorem isProbabilityMeasure_of_vague_of_tight
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [ProperSpace E] [BorelSpace E]
    [Zero E] [T2Space E] [SecondCountableTopology E]
    (μ : ℕ → ProbabilityMeasure E) (ν : Measure E) [ν.IsBoundedlyFinite]
    (hv : ∀ f : E → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Tendsto (fun n ↦ ∫ x, f x ∂(μ n : Measure E)) atTop (𝓝 (∫ x, f x ∂ν)))
    (ht : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure E))) :
    IsProbabilityMeasure ν := by
  have hmass := measure_univ_le_one_of_vague (fun n ↦ (μ n : Measure E)) ν hv
  let _ : IsFiniteMeasure ν := ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  have hset : {m : Measure E | ∃ σ ∈ Set.range μ, (σ : Measure E) = m} =
      Set.range (fun n ↦ (μ n : Measure E)) := by
    ext m
    constructor
    · rintro ⟨σ, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨μ n, ⟨n, rfl⟩, rfl⟩
  have hcompact : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (hset.symm ▸ ht)
  obtain ⟨σ, -, s, hs, hlim⟩ := hcompact.tendsto_subseq
    (fun n ↦ subset_closure (Set.mem_range_self n))
  have heq : (σ : Measure E) = ν := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have hν := (tendsto_integral_sub_of_tendsto_integral
      (fun n ↦ (μ n : Measure E)) ν hv f f.continuous f.hasCompactSupport).comp hs.tendsto_atTop
    have hσ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
      f.toBoundedContinuousFunction
    exact tendsto_nhds_unique hσ hν
  exact ⟨by rw [← heq]; exact measure_univ⟩

/-- Tightness upgrades vague convergence to weak convergence when the limit is a probability. -/
theorem tendsto_probability_of_vague_of_tight
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [ProperSpace E] [BorelSpace E]
    [T2Space E] [SecondCountableTopology E]
    (μ : ℕ → ProbabilityMeasure E) (ν : Measure E) [IsProbabilityMeasure ν]
    (hv : ∀ f : E → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Tendsto (fun n ↦ ∫ x, f x ∂(μ n : Measure E)) atTop (𝓝 (∫ x, f x ∂ν)))
    (ht : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure E))) :
    Tendsto μ atTop (𝓝 (Measure.toProbabilityMeasure ν)) := by
  have hset : {m : Measure E | ∃ σ ∈ Set.range μ, (σ : Measure E) = m} =
      Set.range (fun n ↦ (μ n : Measure E)) := by
    ext m
    constructor
    · rintro ⟨σ, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨μ n, ⟨n, rfl⟩, rfl⟩
  have hcompact : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (hset.symm ▸ ht)
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
  obtain ⟨ρ, -, hρ⟩ := hcompact.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  suffices (ρ : Measure E) = ν by
    have hρprob : ρ = Measure.toProbabilityMeasure ν := by
      apply ProbabilityMeasure.toMeasure_injective
      exact this
    exact hρprob ▸ hρ
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hν := (tendsto_integral_sub_of_tendsto_integral
    (fun n ↦ (μ n : Measure E)) ν hv f f.continuous f.hasCompactSupport).comp hU
  change Tendsto μ (U : Filter ℕ) (𝓝 ρ) at hρ
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hρ
  exact tendsto_nhds_unique (hρ f.toBoundedContinuousFunction) hν

/-- A cutoff equal to one on `K` controls the probability loss over `K`. -/
theorem one_sub_integral_le_probReal_compl
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
    (μ : ProbabilityMeasure E) {K : Set E} (_hK : IsCompact K)
    (g : C(E, ℝ)) (hgK : Set.EqOn g 1 K) (hgc : HasCompactSupport g)
    (hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    1 - (∫ x, g x ∂(μ : Measure E)) ≤ (μ : Measure E).real Kᶜ := by
  have hgi : Integrable g (μ : Measure E) := g.continuous.integrable_of_hasCompactSupport hgc
  have hle := integral_le_measure (μ := (μ : Measure E)) (s := Kᶜ)
    (f := fun x ↦ 1 - g x) (fun x _ ↦ sub_le_self _ (hg01 x).1)
    (fun x hx ↦ by simp only [Set.mem_compl_iff, not_not] at hx; simp [hgK hx])
  rw [integral_sub (integrable_const 1) hgi, integral_const, probReal_univ, one_smul] at hle
  by_cases hnon : 0 ≤ 1 - ∫ x, g x ∂(μ : Measure E)
  · have hreal := ENNReal.toReal_mono (measure_ne_top (μ : Measure E) Kᶜ) hle
    rwa [ENNReal.toReal_ofReal hnon] at hreal
  · exact le_trans (le_of_lt (lt_of_not_ge hnon)) measureReal_nonneg

/-- Outside the compact support of a cutoff, the tail is bounded by its lost probability. -/
theorem probReal_tsupport_compl_le_one_sub_integral
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [T2Space E] [BorelSpace E]
    (μ : ProbabilityMeasure E) (g : C(E, ℝ)) (hgc : HasCompactSupport g)
    (hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    (μ : Measure E).real (tsupport g)ᶜ ≤ 1 - ∫ x, g x ∂(μ : Measure E) := by
  have hle := integral_le_measure (μ := (μ : Measure E)) (s := tsupport g)
    (f := g) (fun x _ ↦ (hg01 x).2) (fun x hx ↦ by
      simp only [Set.mem_compl_iff] at hx
      exact (image_eq_zero_of_notMem_tsupport hx).le)
  have hnon : 0 ≤ ∫ x, g x ∂(μ : Measure E) := integral_nonneg fun x ↦ (hg01 x).1
  have hreal := ENNReal.toReal_mono (measure_ne_top (μ : Measure E) (tsupport g)) hle
  rw [ENNReal.toReal_ofReal hnon] at hreal
  change (∫ x, g x ∂(μ : Measure E)) ≤ (μ : Measure E).real (tsupport g) at hreal
  rw [measureReal_compl hgc.isCompact.measurableSet, probReal_univ]
  linarith

/-- If a vague limit of probability measures has mass one, then the sequence is tight. -/
theorem isTightMeasureSet_range_of_vague_of_mass_one
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [ProperSpace E] [BorelSpace E]
    [T2Space E] [SecondCountableTopology E]
    (μ : ℕ → ProbabilityMeasure E) (ν : Measure E) [IsProbabilityMeasure ν]
    (hv : ∀ f : E → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Tendsto (fun n ↦ ∫ x, f x ∂(μ n : Measure E)) atTop (𝓝 (∫ x, f x ∂ν))) :
    IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure E)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop : ε = (⊤ : ℝ≥0∞)
  · exact ⟨∅, isCompact_empty, fun κ _ ↦ by simp [htop]⟩
  have hδ : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  have htν : IsTightMeasureSet ({ν} : Set (Measure E)) := isTightMeasureSet_singleton
  obtain ⟨K, hK, hKν⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htν
    (ENNReal.ofReal (ε.toReal / 4)) (ENNReal.ofReal_pos.2 (by positivity))
  have hKνreal : ν.real Kᶜ ≤ ε.toReal / 4 := by
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hKν ν rfl)
    rwa [ENNReal.toReal_ofReal (by positivity)] at hreal
  obtain ⟨g, hgK, -, hgc, hg01⟩ := exists_continuous_one_zero_of_isCompact
    hK isClosed_empty (disjoint_empty _)
  have hνgi : IsProbabilityMeasure ν := inferInstance
  let _ : IsProbabilityMeasure ν := hνgi
  have hlostν : 1 - (∫ x, g x ∂ν) ≤ ν.real Kᶜ ∧
      0 ≤ ∫ x, g x ∂ν := by
    constructor
    · have hloss := one_sub_integral_le_probReal_compl
        (Measure.toProbabilityMeasure ν) hK g hgK hgc hg01
      rw [show ((Measure.toProbabilityMeasure ν : ProbabilityMeasure E) : Measure E) = ν from rfl]
        at hloss
      exact hloss
    · exact integral_nonneg fun x ↦ (hg01 x).1
  have hlim : Tendsto (fun n ↦ 1 - ∫ x, g x ∂(μ n : Measure E)) atTop
      (𝓝 (1 - ∫ x, g x ∂ν)) := by
    exact tendsto_const_nhds.sub (hv g g.continuous hgc fun x ↦ (hg01 x).1)
  have hsmall : 1 - (∫ x, g x ∂ν) < ε.toReal / 2 := by linarith
  have hev : ∀ᶠ n in atTop, 1 - (∫ x, g x ∂(μ n : Measure E)) < ε.toReal / 2 :=
    (tendsto_order.1 hlim).2 _ hsmall
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hex (i : Fin N) : ∃ L : Set E, IsCompact L ∧ (μ i : Measure E) Lᶜ ≤ ε := by
    have hti : IsTightMeasureSet ({(μ i : Measure E)} : Set (Measure E)) :=
      isTightMeasureSet_singleton
    obtain ⟨L, hL, hμL⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hti ε hε
    exact ⟨L, hL, hμL _ rfl⟩
  choose Ki hKi hKi_tail using hex
  let L : Set E := tsupport g
  let Kall : Set E := L ∪ ⋃ i : Fin N, Ki i
  have hL : IsCompact L := hgc.isCompact
  refine ⟨Kall, hL.union (isCompact_iUnion hKi), ?_⟩
  intro κ hκ
  obtain ⟨n, rfl⟩ := hκ
  by_cases hn : n < N
  · apply (measure_mono (compl_subset_compl.mpr ?_)).trans (hKi_tail ⟨n, hn⟩)
    change Ki ⟨n, hn⟩ ⊆ L ∪ ⋃ i : Fin N, Ki i
    intro x hx
    exact Or.inr (Set.mem_iUnion.2 ⟨⟨n, hn⟩, hx⟩)
  · have hnreal : (μ n : Measure E).real Lᶜ ≤ ε.toReal := by
      have htail := probReal_tsupport_compl_le_one_sub_integral (μ n) g hgc hg01
      exact (htail.trans (le_of_lt (hN n (le_of_not_gt hn)))).trans (by linarith)
    calc
      (μ n : Measure E) Kallᶜ ≤ (μ n : Measure E) Lᶜ :=
        measure_mono (compl_subset_compl.mpr subset_union_left)
      _ = ENNReal.ofReal ((μ n : Measure E).real Lᶜ) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hnreal
      _ = ε := ENNReal.ofReal_toReal htop

/-- Helly's selection theorem on a separable, locally compact metric space, obtained by pushing
probability measures to the one-point compactification. -/
theorem exists_vague_subsequence_onePoint
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [PseudoMetrizableSpace E] [T2Space E] [SeparableSpace E] [LocallyCompactSpace E]
    [BorelSpace E]
    [PseudoMetrizableSpace (OnePoint E)] [SecondCountableTopology (OnePoint E)]
    (μ : ℕ → ProbabilityMeasure E) :
    ∃ (s : ℕ → ℕ) (ν : Measure E), StrictMono s ∧ IsFiniteMeasure ν ∧ ν Set.univ ≤ 1 ∧
      ∀ f : E → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
        Tendsto (fun n ↦ ∫ x, f x ∂(μ (s n) : Measure E)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  borelize (OnePoint E)
  have _ : BorelSpace (OnePoint E) := inferInstance
  let μ' : ℕ → ProbabilityMeasure (OnePoint E) := fun n ↦
    (μ n).map ((↑) : E → OnePoint E)
  obtain ⟨lam, s, hs, hlim⟩ := CompactSpace.tendsto_subseq μ'
  let e : E → OnePoint E := (↑)
  have he : MeasurableEmbedding e := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  let ν : Measure E := (lam : Measure (OnePoint E)).comap e
  have hνfin : IsFiniteMeasure ν := inferInstance
  let _ : IsFiniteMeasure ν := hνfin
  refine ⟨s, ν, hs, hνfin, ?_, ?_⟩
  · calc
      ν Set.univ = (lam : Measure (OnePoint E)) (Set.range e) := by
        simpa [ν] using he.comap_apply (lam : Measure (OnePoint E)) Set.univ
      _ ≤ (lam : Measure (OnePoint E)) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  · intro f hf hfc _hf0
    have hzero : Tendsto f (coclosedCompact E) (𝓝 0) := by
      simpa only [coclosedCompact_eq_cocompact] using hfc.is_zero_at_infty
    let F : C(OnePoint E, ℝ) := OnePoint.continuousMapMk ⟨f, hf⟩ 0 hzero
    have hFi : Integrable F (lam : Measure (OnePoint E)) :=
      F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
    have hpull : (∫ z, F z ∂(lam : Measure (OnePoint E))) = ∫ x, f x ∂ν := by
      have hcomp : (∫ z in (Set.range e)ᶜ, F z ∂(lam : Measure (OnePoint E))) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro z hz
        obtain rfl := OnePoint.notMem_range_coe_iff.mp (show z ∉ Set.range ((↑) : E → OnePoint E) from hz)
        rfl
      have hadd := integral_add_compl he.measurableSet_range hFi
      rw [hcomp, add_zero] at hadd
      calc
        (∫ z, F z ∂(lam : Measure (OnePoint E))) =
            ∫ z in Set.range e, F z ∂(lam : Measure (OnePoint E)) := hadd.symm
        _ = ∫ z, F z ∂(ν.map e) := by rw [he.map_comap]
        _ = ∫ x, F (e x) ∂ν := he.integral_map F
        _ = ∫ x, f x ∂ν := rfl
    have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
      (BoundedContinuousFunction.mkOfCompact F)
    rw [← hpull]
    apply hweak.congr'
    · filter_upwards [] with n
      symm
      change (∫ x, f x ∂(μ (s n) : Measure E)) = ∫ z, F z ∂(μ' (s n) : Measure (OnePoint E))
      rw [ProbabilityMeasure.toMeasure_map]
      exact (he.integral_map F).symm

end Kallenberg.Internal.LimitTheorems
