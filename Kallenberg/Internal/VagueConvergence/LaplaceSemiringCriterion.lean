/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.MeasureVersionChecks
public import Kallenberg.Internal.VagueConvergence.ContinuitySetTransfer
public import Kallenberg.Internal.VagueConvergence.IntegralConvergence
public import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
public import Mathlib.Topology.Algebra.Indicator

/-! # Auxiliary results: the criteria of convergence in distribution of random measures

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.RandomMeasureConvergence`.

The main step is the criterion by the Laplace transforms of the simple functions over a dissecting
semiring `C` (`tendstoInLawVague_of_laplace_isSimpleOver`). The tightness uses the finite unions of
the sets of `C`, which form the ring `supClosure C`
(`isVaguelyTight_of_tendsto_laplace_supClosure`). The limits of the subsequences are identified
after the transfer of the continuity sets. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

/-! ### The ring of the finite unions of a dissecting semiring -/

section Ring

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [Bornology S] {C : Set (Set S)}

/-- The finite unions of the sets of a topologically dissecting semiring form a topologically
dissecting class. -/
theorem isTopologicallyDissecting_supClosure (hC : IsSetSemiring C) (hdis : IsTopologicallyDissecting C) :
    IsTopologicallyDissecting (supClosure C) where
  measurableSet_and_isBounded := by
    intro U hU
    obtain ⟨Q, hQ⟩ := hC.mem_supClosure_iff.1 hU
    have hUeq : U = ⋃₀ (↑Q.parts : Set (Set S)) := Q.sup_parts.symm.trans (Finset.sup_id_set_eq_sUnion Q.parts)
    rw [hUeq]
    exact ⟨MeasurableSet.sUnion Q.parts.countable_toSet fun s hs ↦ (hdis.measurableSet_and_isBounded s (hQ hs)).1,
      (Bornology.isBounded_sUnion Q.parts.finite_toSet).2 fun s hs ↦ (hdis.measurableSet_and_isBounded s (hQ hs)).2⟩
  exists_countable_eq_sUnion := by
    intro G hG
    obtain ⟨A, hA, hAc, h⟩ := hdis.exists_countable_eq_sUnion G hG
    exact ⟨A, hA.trans subset_supClosure, hAc, h⟩
  exists_finset_subset_sUnion := by
    intro B hB hb
    obtain ⟨J, hJ, h⟩ := hdis.exists_finset_subset_sUnion B hB hb
    exact ⟨J, hJ.trans subset_supClosure, h⟩

/-- Every bounded measurable set is contained in one finite union of sets of a topologically
dissecting semiring. -/
theorem exists_mem_supClosure_superset (hC : IsSetSemiring C) (hdis : IsTopologicallyDissecting C) {B : Set S} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) : ∃ U ∈ supClosure C, B ⊆ U := by
  obtain ⟨J, hJ, h⟩ := hdis.exists_finset_subset_sUnion B hB hb
  refine ⟨J.sup id, hC.isSetRing_supClosure.finsetSup_mem fun I hI ↦ subset_supClosure (hJ hI), ?_⟩
  rwa [Finset.sup_id_set_eq_sUnion]

omit [TopologicalSpace S] [MeasurableSpace S] [Bornology S] in
/-- For a semiring `C`, a constant multiple of the indicator of a finite union of sets of `C` is a
simple function over `C`. -/
theorem isSimpleOver_indicator_of_mem_supClosure (hC : IsSetSemiring C) {U : Set S} (hU : U ∈ supClosure C) (c : ℝ≥0) :
    IsSimpleOver C (U.indicator fun _ ↦ c) := by
  obtain ⟨Q, hQ⟩ := hC.mem_supClosure_iff.1 hU
  have hUeq : U = ⋃₀ (↑Q.parts : Set (Set S)) := Q.sup_parts.symm.trans (Finset.sup_id_set_eq_sUnion Q.parts)
  refine ⟨Q.parts, fun _ ↦ c, hQ, funext fun s ↦ ?_⟩
  by_cases hs : s ∈ U
  · have hs' := hs
    rw [hUeq] at hs'
    obtain ⟨I, hI, hsI⟩ := hs'
    rw [Set.indicator_of_mem hs, Finset.sum_eq_single_of_mem I hI, Set.indicator_of_mem hsI]
    intro J hJ hJI
    exact Set.indicator_of_notMem (fun hsJ ↦ Set.disjoint_left.1 (Q.disjoint hJ hI hJI) hsJ hsI) _
  · rw [Set.indicator_of_notMem hs, Finset.sum_eq_zero]
    intro I hI
    exact Set.indicator_of_notMem (fun hsI ↦ hs (hUeq ▸ ⟨I, hI, hsI⟩)) _

end Ring

/-! ### Simple functions over continuity sets -/

section Simple

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {Ω : ℕ → Type*}
  {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}

/-- If `ξ_n → ζ` in law for the vague topology, then `ξ_n f → ζ f` in distribution for every simple
function `f ≥ 0` over a class of bounded measurable sets `I` with `ζ ∂I = 0` almost surely. -/
theorem tendstoInDistribution_lintegral_of_isSimpleOver (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    (h : TendstoInLawVague ξ atTop ζ P P') {C : Set (Set S)} (hCζ : C ⊆ boundedContinuitySets ζ P') {f : S → ℝ≥0}
    (hf : IsSimpleOver C f) :
    TendstoInDistribution (fun n ω ↦ ∫⁻ s, f s ∂ξ n ω) atTop (fun ω ↦ ∫⁻ s, f s ∂ζ ω) P P' := by
  have hfm : Measurable f := Kallenberg.Internal.PointProcesses.measurable_of_isSimpleOver (fun B hB ↦ (hCζ hB).1) hf
  obtain ⟨F, c, hF, rfl⟩ := hf
  refine tendstoInDistribution_lintegral_of_tendstoInLawVague hξ hζ h hfm ⟨∑ B ∈ F, c B, fun s ↦ ?_⟩ ?_ ?_
  · exact Finset.sum_le_sum fun B _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) s
  · refine ((Bornology.isBounded_sUnion F.finite_toSet).2 fun B hB ↦ (hCζ (hF hB)).2.1).subset fun s hs ↦ ?_
    by_contra hnot
    exact hs (Finset.sum_eq_zero fun B hB ↦ Set.indicator_of_notMem (fun hsB ↦ hnot ⟨B, hB, hsB⟩) _)
  · have hae : ∀ᵐ ω ∂P', ∀ B ∈ F, ζ ω (frontier B) = 0 := (Finset.eventually_all F).2 fun B hB ↦ (hCζ (hF hB)).2.2
    filter_upwards [hae] with ω hω
    refine measure_mono_null (t := ⋃ B ∈ F, frontier B) (fun s hs ↦ ?_) ((measure_biUnion_null_iff F.countable_toSet).2 hω)
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    exact hs (tendsto_finsetSum F fun B hB ↦ continuousOn_const.continuousAt_indicator (hnot B hB))

end Simple

/-! ### Tightness from the Laplace transforms of the masses -/

section Tight

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- If `E e^{-X_n} → E e^{-Y}`, then `E (1 - e^{-X_n}) → E (1 - e^{-Y})`. -/
theorem tendsto_lintegral_oneSubExpNeg_of_tendsto_integral {X : ∀ n, Ω n → ℝ≥0∞} {Y : Ω' → ℝ≥0∞} (hX : ∀ n, Measurable (X n))
    (hY : Measurable Y)
    (h : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (X n ω) ∂P n) atTop (𝓝 (∫ ω, ENNReal.expNeg (Y ω) ∂P'))) :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.oneSubExpNeg (X n ω) ∂P n) atTop (𝓝 (∫⁻ ω, ENNReal.oneSubExpNeg (Y ω) ∂P')) := by
  simp_rw [lintegral_oneSubExpNeg_eq_ofReal_one_sub_integral (hX _), lintegral_oneSubExpNeg_eq_ofReal_one_sub_integral hY]
  exact (ENNReal.continuous_ofReal.tendsto _).comp (h.const_sub 1)

/-- For a topologically dissecting semiring `C` and `ε > 0`, there is a sequence of sets of `C` that
covers the space, each set being empty or contained in a ball of radius `ε`. The space may be empty,
so the centers form a set with at most one element. -/
theorem exists_seq_cover_of_isTopologicallyDissecting {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    {C : Set (Set S)} (hC : IsSetSemiring C) (hdis : IsTopologicallyDissecting C) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ → Set S, (∀ l, D l ∈ C) ∧ (⋃ l, D l) = Set.univ ∧ ∀ l, ∃ t : Set S, t.Subsingleton ∧ D l ⊆ ⋃ y ∈ t, Metric.ball y ε := by
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense S
  choose A hAC hAc hA using fun x : S ↦ hdis.exists_countable_eq_sUnion (Metric.ball x ε) Metric.isOpen_ball
  have hcount : (insert ∅ (⋃ x ∈ T, A x)).Countable := (hTc.biUnion fun x _ ↦ hAc x).insert _
  obtain ⟨D, hD⟩ := hcount.exists_eq_range (Set.insert_nonempty _ _)
  refine ⟨D, fun l ↦ ?_, Set.eq_univ_of_forall fun s ↦ ?_, fun l ↦ ?_⟩
  · rcases hD.symm.subset (Set.mem_range_self l) with h | h
    · rw [h]
      exact hC.empty_mem
    · obtain ⟨x, _, h⟩ := Set.mem_iUnion₂.1 h
      exact hAC x h
  · obtain ⟨x, hxT, hx⟩ := hTd.exists_dist_lt s hε
    have hs : s ∈ Metric.ball x ε := hx
    rw [hA x] at hs
    obtain ⟨I, hI, hsI⟩ := hs
    obtain ⟨l, rfl⟩ := hD.subset (Or.inr (Set.mem_iUnion₂.2 ⟨x, hxT, hI⟩))
    exact Set.mem_iUnion.2 ⟨l, hsI⟩
  · rcases hD.symm.subset (Set.mem_range_self l) with h | h
    · exact ⟨∅, Set.subsingleton_empty, by rw [h]; exact Set.empty_subset _⟩
    · obtain ⟨x, _, h⟩ := Set.mem_iUnion₂.1 h
      refine ⟨{x}, Set.subsingleton_singleton, ?_⟩
      rw [Set.biUnion_singleton, hA x]
      exact Set.subset_sUnion_of_mem h

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}

/-- Vague tightness from the Laplace transforms of the masses: let `C` be a topologically dissecting
semiring. If `E e^{-c ξ_n U} → E e^{-c ζ U}` for all finite unions `U` of sets of `C` and all
constants `0 ≤ c ≤ 1`, then the sequence `(ξ_n)` is vaguely tight. Nothing is assumed on the
boundaries of the sets. -/
theorem isVaguelyTight_of_tendsto_laplace_supClosure (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    {C : Set (Set S)} (hC : IsSetSemiring C) (hdis : IsTopologicallyDissecting C)
    (h : ∀ U ∈ supClosure C, ∀ c : ℝ≥0, c ≤ 1 →
      Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (c * ξ n ω U) ∂P n) atTop (𝓝 (∫ ω, ENNReal.expNeg (c * ζ ω U) ∂P'))) :
    IsVaguelyTight ξ P := by
  have hR := hC.isSetRing_supClosure
  have hmb := (isTopologicallyDissecting_supClosure hC hdis).measurableSet_and_isBounded
  have hξm : ∀ n, ∀ U ∈ supClosure C, Measurable fun ω ↦ ξ n ω U := fun n U hU ↦
    (Measure.measurable_coe (hmb U hU).1).comp (hξ n).measurable
  have hζm : ∀ U ∈ supClosure C, Measurable fun ω ↦ ζ ω U := fun U hU ↦ (Measure.measurable_coe (hmb U hU).1).comp hζ.measurable
  have hE : ∀ U ∈ supClosure C, ∀ c : ℝ≥0, c ≤ 1 → Tendsto (fun n ↦ ∫⁻ ω, ENNReal.oneSubExpNeg (c * ξ n ω U) ∂P n) atTop
      (𝓝 (∫⁻ ω, ENNReal.oneSubExpNeg (c * ζ ω U) ∂P')) := fun U hU c hc ↦
    tendsto_lintegral_oneSubExpNeg_of_tendsto_integral (fun n ↦ (hξm n U hU).const_mul _) ((hζm U hU).const_mul _) (h U hU c hc)
  rw [isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral hξ]
  refine ⟨fun B hB hb ↦ ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_, fun B hB hb ↦ ?_⟩
  · -- the masses
    obtain ⟨U, hU, hBU⟩ := exists_mem_supClosure_superset hC hdis hB hb
    let t : ℕ → ℝ≥0 := fun k ↦ ((k : ℝ≥0) + 1)⁻¹
    have ht1 : ∀ k, t k ≤ 1 := fun k ↦ inv_le_one_of_one_le₀ (by simp)
    have ht0 : ∀ k, 0 < t k := fun k ↦ by positivity
    have htlim : Tendsto (fun k ↦ (t k : ℝ≥0∞)) atTop (𝓝 0) := by
      have h1 : Tendsto t atTop (𝓝 0) := by simpa [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      exact ENNReal.tendsto_coe.2 h1
    have hlim := tendsto_lintegral_oneSubExpNeg_of_ae_tendsto_zero (P := P') (X := fun k ω ↦ (t k : ℝ≥0∞) * ζ ω U)
      (fun k ↦ (hζm U hU).const_mul _) (hζ.ae_isBoundedlyFinite.mono fun ω hω ↦ by
        simpa using ENNReal.Tendsto.mul_const htlim (Or.inr (hω.measure_lt_top_of_isBounded (hmb U hU).2).ne))
    have hscalar := exists_forall_measure_gt_le_of_limsup_oneSubExpNeg (P := P) (fun n ↦ hξm n U hU)
      (fun n ↦ (hξ n).ae_isBoundedlyFinite.mono fun ω hω ↦ (hω.measure_lt_top_of_isBounded (hmb U hU).2).ne) (by
        intro δ hδ
        obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))).exists
        refine ⟨t k, ht0 k, ?_⟩
        simp_rw [ENNReal.ofReal_coe_nnreal]
        rw [(hE U hU (t k) (ht1 k)).limsup_eq]
        exact hk)
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
      rcases eq_or_ne ε ∞ with rfl | hεt
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hεt, (ENNReal.ofReal_toReal hεt).le⟩
    obtain ⟨R, hRt, hRδ⟩ := hscalar δ hδ
    filter_upwards [eventually_ge_atTop R.toNNReal] with r hr
    refine iSup_le fun n ↦ (measure_mono fun ω hω ↦ ?_).trans ((hRδ n).trans hδε)
    have hRr : R ≤ r := by
      rw [← ENNReal.coe_toNNReal hRt]
      exact ENNReal.coe_le_coe.2 hr
    exact (hRr.trans_lt hω).trans_le (measure_mono hBU)
  · -- the tails
    obtain ⟨U, hU, hBU⟩ := exists_mem_supClosure_superset hC hdis hB hb
    choose D hDC hDcov hDball using fun j : ℕ ↦
      exists_seq_cover_of_isTopologicallyDissecting hC hdis (Nat.one_div_pos_of_nat (α := ℝ) (n := j))
    let V : ℕ → ℕ → Set S := fun j k ↦ U \ ⋃ l ≤ k, D j l
    have hV : ∀ j k, V j k ∈ supClosure C := fun j k ↦
      hR.sdiff_mem hU (hR.iUnion_le_mem (fun l ↦ subset_supClosure (hDC j l)) k)
    have hVanti : ∀ j, Antitone (V j) := fun j k k' hkk ↦
      Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left fun l hl ↦ le_trans (α := ℕ) hl hkk)
    have hVinter : ∀ j, ⋂ k, V j k = ∅ := by
      intro j
      refine Set.eq_empty_of_forall_notMem fun s hs ↦ ?_
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 ((hDcov j).symm.subset (Set.mem_univ s))
      exact (Set.mem_iInter.1 hs l).2 (Set.mem_iUnion₂.2 ⟨l, le_rfl, hl⟩)
    have hlim : ∀ (j : ℕ) (μ : Measure S), μ.IsBoundedlyFinite → Tendsto (fun k ↦ μ (V j k)) atTop (𝓝 0) := by
      intro j μ hμ
      have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := V j) (fun k ↦ (hmb _ (hV j k)).1.nullMeasurableSet) (hVanti j)
        ⟨0, (hμ.measure_lt_top_of_isBounded (hmb _ (hV j 0)).2).ne⟩
      rwa [hVinter, measure_empty] at h1
    have hunif : ∀ (j : ℕ) (δ : ℝ≥0∞), 0 < δ → ∃ k, ∀ n, ∫⁻ ω, ENNReal.oneSubExpNeg (ξ n ω (V j k)) ∂P n ≤ δ := by
      intro j δ hδ
      obtain ⟨k₀, hk₀⟩ := ((tendsto_lintegral_oneSubExpNeg_of_ae_tendsto_zero (P := P') (fun k ↦ hζm _ (hV j k))
        (hζ.ae_isBoundedlyFinite.mono fun ω hω ↦ hlim j _ hω)).eventually (gt_mem_nhds hδ)).exists
      have h1 := hE _ (hV j k₀) 1 le_rfl
      simp only [ENNReal.coe_one, one_mul] at h1
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hk₀))
      have hsmall : ∀ᶠ k in atTop, ∀ n ∈ Finset.range n₀, ∫⁻ ω, ENNReal.oneSubExpNeg (ξ n ω (V j k)) ∂P n < δ :=
        (Finset.eventually_all _).2 fun n _ ↦ (tendsto_lintegral_oneSubExpNeg_of_ae_tendsto_zero (P := P n)
          (fun k ↦ hξm n _ (hV j k)) ((hξ n).ae_isBoundedlyFinite.mono fun ω hω ↦ hlim j _ hω)).eventually (gt_mem_nhds hδ)
      obtain ⟨k, hk, hkk⟩ := (hsmall.and (eventually_ge_atTop k₀)).exists
      refine ⟨k, fun n ↦ ?_⟩
      by_cases hn : n < n₀
      · exact (hk n (Finset.mem_range.2 hn)).le
      · exact (lintegral_mono fun ω ↦ Kallenberg.Internal.PointProcesses.oneSubExpNeg_mono (measure_mono (hVanti j hkk))).trans
          (hn₀ n (not_lt.1 hn)).le
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_) zero_le
    obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.half_pos hε.ne').ne' ℕ
    choose k hk using fun j ↦ hunif j (δ j) (hδ j)
    let K₀ : Set S := U ∩ ⋂ j, ⋃ l ≤ k j, D j l
    have hK₀ : TotallyBounded K₀ := by
      refine Metric.totallyBounded_iff.2 fun r hr ↦ ?_
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr
      choose t htf ht using hDball j
      refine ⟨⋃ l ∈ Set.Iic (k j), t l, (Set.finite_Iic (k j)).biUnion fun l _ ↦ (htf l).finite, fun s hs ↦ ?_⟩
      obtain ⟨l, hl, hsl⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hs.2 j)
      obtain ⟨y, hy, hsy⟩ := Set.mem_iUnion₂.1 (ht l hsl)
      exact Set.mem_iUnion₂.2 ⟨y, Set.mem_iUnion₂.2 ⟨l, hl, hy⟩, Metric.ball_subset_ball hj.le hsy⟩
    refine iInf₂_le_of_le (closure K₀) (hK₀.closure.isCompact_of_isClosed isClosed_closure) (iSup_le fun n ↦ ?_)
    have hsub : B \ closure K₀ ⊆ ⋃ j, V j (k j) := by
      rintro s ⟨hsB, hsK⟩
      by_contra hnot
      refine hsK (subset_closure ⟨hBU hsB, Set.mem_iInter.2 fun j ↦ ?_⟩)
      by_contra hsj
      exact hnot (Set.mem_iUnion.2 ⟨j, hBU hsB, hsj⟩)
    have hms : ∀ j, Measurable fun ω ↦ ENNReal.oneSubExpNeg (ξ n ω (V j (k j))) := fun j ↦
      Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp (hξm n _ (hV j (k j)))
    calc ∫⁻ ω, min (ξ n ω (B \ closure K₀)) 1 ∂P n
        ≤ ∫⁻ ω, 2 * ∑' j, ENNReal.oneSubExpNeg (ξ n ω (V j (k j))) ∂P n := by
          refine lintegral_mono fun ω ↦ (Kallenberg.Internal.PointProcesses.min_le_two_mul_oneSubExpNeg _).trans ?_
          gcongr
          exact (Kallenberg.Internal.PointProcesses.oneSubExpNeg_mono ((measure_mono hsub).trans (measure_iUnion_le _))).trans
            (oneSubExpNeg_tsum_le _)
      _ = 2 * ∑' j, ∫⁻ ω, ENNReal.oneSubExpNeg (ξ n ω (V j (k j))) ∂P n := by
          rw [lintegral_const_mul _ (Measurable.tsum hms), lintegral_tsum fun j ↦ (hms j).aemeasurable]
      _ ≤ 2 * ∑' j, δ j := by
          gcongr with j
          exact hk j n
      _ ≤ 2 * (ε / 2) := by gcongr
      _ = ε := ENNReal.mul_div_cancel (by simp) (by simp)

end Tight

/-! ### The criteria -/

section Criteria

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {Ω : ℕ → Type*}
  {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}

/-- Convergence in distribution in `[0, ∞]` implies the convergence of the Laplace transforms. -/
theorem tendsto_integral_expNeg_of_tendstoInDistribution {X : ∀ n, Ω n → ℝ≥0∞} {Y : Ω' → ℝ≥0∞}
    (h : TendstoInDistribution X atTop Y P P') :
    Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (X n ω) ∂P n) atTop (𝓝 (∫ ω, ENNReal.expNeg (Y ω) ∂P')) :=
  tendsto_integral_expNeg_of_tendstoInLaw
    ((tendstoInLaw_iff_tendstoInDistribution h.forall_aemeasurable h.aemeasurable_limit).2 h)

/-- The Laplace criterion with simple functions: let `C` be a topologically dissecting semiring of
bounded measurable sets `I` with `ζ ∂I = 0` almost surely. If `E e^{-ξ_n f} → E e^{-ζ f}` for all
simple functions `0 ≤ f ≤ 1` over `C`, then `ξ_n → ζ` in law for the vague topology. No tightness is
assumed. -/
theorem tendstoInLawVague_of_laplace_isSimpleOver [CompleteSpace S] (hξ : ∀ n, IsRandomMeasure (ξ n) (P n))
    (hζ : IsRandomMeasure ζ P') {C : Set (Set S)} (hC : IsSetSemiring C) (hdis : IsTopologicallyDissecting C)
    (hCζ : C ⊆ boundedContinuitySets ζ P')
    (h : ∀ f : S → ℝ≥0, IsSimpleOver C f → (∀ s, f s ≤ 1) →
      Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω) ∂P n) atTop (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P'))) :
    TendstoInLawVague ξ atTop ζ P P' := by
  have := metrizableSpace_boundedlyFiniteMeasure (S := S)
  have := secondCountableTopology_boundedlyFiniteMeasure (S := S)
  have := borelSpace_boundedlyFiniteMeasure (S := S)
  have hdis' := isTopologicallyDissecting_supClosure hC hdis
  have hU : ∀ U ∈ supClosure C, ∀ c : ℝ≥0, c ≤ 1 →
      Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (c * ξ n ω U) ∂P n) atTop (𝓝 (∫ ω, ENNReal.expNeg (c * ζ ω U) ∂P')) := by
    intro U hU c hc
    have h1 := h _ (isSimpleOver_indicator_of_mem_supClosure hC hU c) fun s ↦ (Set.indicator_le_self' (fun _ _ ↦ zero_le) s).trans hc
    simpa only [lintegral_indicator_const_nnreal (hdis'.measurableSet_and_isBounded U hU).1] using h1
  refine tendstoInLaw_of_tight_of_subseq_unique (E := BoundedlyFiniteMeasure S)
    (fun n ↦ (measurable_boundedlyFiniteVersion.comp (hξ n).measurable).aemeasurable)
    (measurable_boundedlyFiniteVersion.comp hζ.measurable).aemeasurable
    (isVaguelyTight_of_tendsto_laplace_supClosure hξ hζ hC hdis hU) fun Q φ hφ hconv ↦ ?_
  -- the limit law of a subsequence is the law of a random measure `η`
  let η : BoundedlyFiniteMeasure S → Measure S := fun μ ↦ μ
  have hη : IsRandomMeasure η (Q : Measure (BoundedlyFiniteMeasure S)) :=
    ⟨BoundedlyFiniteMeasure.measurableEmbedding_val.measurable, Eventually.of_forall fun μ ↦ μ.2⟩
  have hsub : TendstoInLawVague (fun k ↦ ξ (φ k)) atTop η (fun k ↦ P (φ k)) (Q : Measure (BoundedlyFiniteMeasure S)) := by
    intro F
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).1 hconv F
    have h2 : ∀ μ : BoundedlyFiniteMeasure S, (η μ).boundedlyFiniteVersion = μ := fun μ ↦
      Subtype.ext (coe_boundedlyFiniteVersion_of_isBoundedlyFinite μ.2)
    simp_rw [h2]
    refine h1.congr fun k ↦ ?_
    exact integral_map (measurable_boundedlyFiniteVersion.comp (hξ (φ k)).measurable).aemeasurable
      F.continuous.measurable.aestronglyMeasurable
  -- the sets of `C` are continuity sets of `η`
  have hCη : C ⊆ boundedContinuitySets η (Q : Measure (BoundedlyFiniteMeasure S)) := by
    refine hCζ.trans (boundedContinuitySets_subset_of_le_liminf_expNeg (fun k ↦ hξ (φ k)) hζ hη hsub hC.isSetRing_supClosure hdis'
      one_pos fun U hU' ↦ ?_)
    exact ((hU U hU' 1 le_rfl).comp hφ).liminf_eq.ge
  -- the Laplace transforms of `η` and `ζ` agree
  have hId : IdentDistrib η ζ (Q : Measure (BoundedlyFiniteMeasure S)) P' :=
    Kallenberg.identDistrib_of_integral_expNeg_eq_simple_le_one hη hζ (isDissectingSemiring_of_isTopologicallyDissecting hC hdis)
      fun f hf hf1 ↦ tendsto_nhds_unique (tendsto_integral_expNeg_of_tendstoInDistribution
        (tendstoInDistribution_lintegral_of_isSimpleOver (fun k ↦ hξ (φ k)) hη hsub hCη hf)) ((h f hf hf1).comp hφ)
  refine Subtype.ext (BoundedlyFiniteMeasure.measurableEmbedding_val.map_injective ?_)
  have hright : (P'.map fun ω ↦ (ζ ω).boundedlyFiniteVersion).map (fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S)) = P'.map ζ :=
    (Measure.map_map BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
      (measurable_boundedlyFiniteVersion.comp hζ.measurable)).trans
      (Measure.map_congr (ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure hζ))
  exact hId.map_eq.trans hright.symm

/-- [kallenberg2021], Theorem 23.16: let `ζ, ξ_1, ξ_2, …` be random measures on a separable,
complete metric space, and `C` a dissecting semiring of bounded measurable sets `I` with `ζ ∂I = 0`
almost surely. The convergence `ξ_n → ζ` in distribution, for the vague topology, is equivalent to
`ξ_n f → ζ f` in distribution for all `f` in `Ĉ_S`, and to the same for all simple functions `f ≥ 0`
over `C`. It is also equivalent to `E e^{-ξ_n f} → E e^{-ζ f}` for all `f ≤ 1` in `Ĉ_S`, and to the
same for all simple functions `0 ≤ f ≤ 1` over `C`. The word "dissecting" has its topological sense.
-/
theorem tendstoInLawVague_tfae [CompleteSpace S] (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    {C : Set (Set S)} (hC : IsSetSemiring C) (hdis : IsTopologicallyDissecting C) (hCζ : C ⊆ boundedContinuitySets ζ P') :
    List.TFAE [
      TendstoInLawVague ξ atTop ζ P P',
      ∀ f : S → ℝ≥0, IsVagueTestFunction f →
        TendstoInDistribution (fun n ω ↦ ∫⁻ s, f s ∂ξ n ω) atTop (fun ω ↦ ∫⁻ s, f s ∂ζ ω) P P',
      ∀ f : S → ℝ≥0, IsSimpleOver C f →
        TendstoInDistribution (fun n ω ↦ ∫⁻ s, f s ∂ξ n ω) atTop (fun ω ↦ ∫⁻ s, f s ∂ζ ω) P P',
      ∀ f : S → ℝ≥0, IsVagueTestFunction f → (∀ s, f s ≤ 1) →
        Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω) ∂P n) atTop
          (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P')),
      ∀ f : S → ℝ≥0, IsSimpleOver C f → (∀ s, f s ≤ 1) →
        Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω) ∂P n) atTop
          (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P'))] := by
  tfae_have 1 → 2 := fun h f hf ↦
    (tendstoInLaw_iff_tendstoInDistribution
      (fun n ↦ (measurable_lintegral_of_isRandomMeasure (hξ n) hf.continuous).aemeasurable)
      (measurable_lintegral_of_isRandomMeasure hζ hf.continuous).aemeasurable).1
      (tendstoInLaw_lintegral_of_tendstoInLawVague hξ hζ h hf)
  tfae_have 2 → 4 := fun h f hf _ ↦ tendsto_integral_expNeg_of_tendstoInDistribution (h f hf)
  tfae_have 4 → 1 := fun h ↦ tendstoInLawVague_of_laplace hξ hζ one_pos h
  tfae_have 1 → 3 := fun h _ hf ↦ tendstoInDistribution_lintegral_of_isSimpleOver hξ hζ h hCζ hf
  tfae_have 3 → 5 := fun h f hf _ ↦ tendsto_integral_expNeg_of_tendstoInDistribution (h f hf)
  tfae_have 5 → 1 := fun h ↦ tendstoInLawVague_of_laplace_isSimpleOver hξ hζ hC hdis hCζ h
  tfae_finish

end Criteria

end Kallenberg.Internal.VagueConvergence
