/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.VagueConvergence.MeasureVersion
public import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization

/-! # Auxiliary results: transfer of the continuity sets to the limit

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.RandomMeasureConvergence`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

/-! ### Closed thickenings, and Laplace transforms of a mass -/

/-- In a pseudo-metric space, membership in a closed thickening of a nonempty set is characterized
by the infimum distance. -/
private lemma mem_cthickening_iff_infDist_le {S : Type*} [PseudoMetricSpace S] {F : Set S}
    (hFne : F.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) (x : S) :
    x ∈ Metric.cthickening δ F ↔ Metric.infDist x F ≤ δ := by
  rw [Metric.mem_cthickening_iff, Metric.infDist]
  have hnt : Metric.infEDist x F ≠ ∞ := Metric.infEDist_ne_top hFne
  have h := ENNReal.ofReal_le_ofReal_iff (p := (Metric.infEDist x F).toReal) (q := δ) hδ
  rwa [ENNReal.ofReal_toReal hnt] at h

/-- A bump function attached to `F`, supported in the closed `δ`-thickening of `F`. -/
private noncomputable def boundaryBump {S : Type*} [PseudoMetricSpace S] (F : Set S) (δ : ℝ) (x : S) : ℝ≥0 :=
  Real.toNNReal (1 - Metric.infDist x F / δ)

private lemma boundaryBump_continuous {S : Type*} [PseudoMetricSpace S] (F : Set S) (δ : ℝ) :
    Continuous (boundaryBump F δ) := by
  unfold boundaryBump
  exact continuous_real_toNNReal.comp
    (continuous_const.sub ((Metric.continuous_infDist_pt F).div_const δ))

private lemma boundaryBump_le_one {S : Type*} [PseudoMetricSpace S] {F : Set S} {δ : ℝ}
    (hδ : 0 < δ) (x : S) : boundaryBump F δ x ≤ 1 := by
  rw [boundaryBump, Real.toNNReal_le_one]
  have h : 0 ≤ Metric.infDist x F / δ := div_nonneg Metric.infDist_nonneg hδ.le
  linarith

private lemma boundaryBump_eq_one_of_mem {S : Type*} [PseudoMetricSpace S] {F : Set S} {δ : ℝ}
    {x : S} (hx : x ∈ F) : boundaryBump F δ x = 1 := by
  simp [boundaryBump, Metric.infDist_zero_of_mem hx]

private lemma boundaryBump_eq_zero_of_infDist_ge {S : Type*} [PseudoMetricSpace S] {F : Set S} {δ : ℝ}
    (hδ : 0 < δ) {x : S} (hx : δ ≤ Metric.infDist x F) : boundaryBump F δ x = 0 := by
  rw [boundaryBump, Real.toNNReal_of_nonpos]
  have h : (1 : ℝ) ≤ Metric.infDist x F / δ := (le_div_iff₀ hδ).2 (by simpa using hx)
  linarith

private lemma boundaryBump_le_indicator_of_cthickening_subset {S : Type*} [PseudoMetricSpace S]
    {F U : Set S} (hFne : F.Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
    (hUsub : Metric.cthickening δ F ⊆ U) (x : S) :
    (boundaryBump F δ x : ℝ≥0∞) ≤ U.indicator (1 : S → ℝ≥0∞) x := by
  by_cases hxU : x ∈ U
  · rw [Set.indicator_of_mem hxU]
    simpa using (show (boundaryBump F δ x : ℝ≥0∞) ≤ 1 from by
      exact_mod_cast boundaryBump_le_one hδ0 x)
  · rw [Set.indicator_of_notMem hxU]
    have hxnot : x ∉ Metric.cthickening δ F := fun h => hxU (hUsub h)
    have hgt : δ < Metric.infDist x F := by
      by_contra hle
      exact hxnot ((mem_cthickening_iff_infDist_le hFne hδ0.le x).2 (le_of_not_gt hle))
    have hzero : boundaryBump F δ x = 0 :=
      boundaryBump_eq_zero_of_infDist_ge hδ0 (le_of_lt hgt)
    simp [hzero]

private lemma boundaryBump_tendsto_indicator {S : Type*} [MetricSpace S] {F : Set S}
    (hFclosed : IsClosed F) (hFne : F.Nonempty) (x : S) :
    Tendsto (fun k : ℕ => (boundaryBump F (1 / ((k : ℝ) + 1)) x : ℝ≥0∞)) atTop
      (𝓝 ((F.indicator (1 : S → ℝ≥0∞)) x)) := by
  by_cases hx : x ∈ F
  · have hconst : ∀ k : ℕ, (boundaryBump F (1 / ((k : ℝ) + 1)) x : ℝ≥0∞) = 1 := fun k => by
      rw [boundaryBump_eq_one_of_mem hx]
      simp
    have hR : (F.indicator (1 : S → ℝ≥0∞)) x = 1 := by simp [hx]
    rw [hR]
    exact Tendsto.congr' (Eventually.of_forall fun k => (hconst k).symm) tendsto_const_nhds
  · have hpos : 0 < Metric.infDist x F := (hFclosed.notMem_iff_infDist_pos hFne).1 hx
    have hlim0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hevent : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < Metric.infDist x F :=
      hlim0.eventually (eventually_lt_nhds hpos)
    have hR : (F.indicator (1 : S → ℝ≥0∞)) x = 0 := by simp [hx]
    rw [hR]
    have heq : (fun _ : ℕ => (0 : ℝ≥0∞)) =ᶠ[atTop]
        fun k : ℕ => (boundaryBump F (1 / ((k : ℝ) + 1)) x : ℝ≥0∞) := by
      filter_upwards [hevent] with k hk
      have hzero : boundaryBump F (1 / ((k : ℝ) + 1)) x = 0 :=
        boundaryBump_eq_zero_of_infDist_ge (by positivity) hk.le
      exact_mod_cast hzero.symm
    exact Filter.Tendsto.congr' heq tendsto_const_nhds

private lemma boundaryBump_isVagueTestFunction {S : Type*} [MetricSpace S] {F : Set S}
    (hFne : F.Nonempty) (hFbdd : Bornology.IsBounded F) {δ : ℝ} (hδ : 0 < δ) :
    IsVagueTestFunction (boundaryBump F δ) where
  continuous := boundaryBump_continuous F δ
  exists_le := ⟨1, boundaryBump_le_one hδ⟩
  isBounded_support := by
    refine (hFbdd.cthickening (δ := δ)).subset ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [mem_cthickening_iff_infDist_le hFne hδ.le]
    by_contra hnot
    exact hx (boundaryBump_eq_zero_of_infDist_ge hδ (le_of_not_ge hnot))

private lemma one_div_nat_add_one_pos (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity

private lemma one_div_nat_add_one_le_one (k : ℕ) : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith

private lemma iInter_cthickening_one_div_eq {S : Type*} [MetricSpace S] {F : Set S} (hF : IsClosed F) :
    (⋂ k : ℕ, Metric.cthickening (1 / ((k : ℝ) + 1)) F) = F := by
  have h := Metric.closure_eq_iInter_cthickening' F (Set.range fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) fun ε hε ↦ by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact ⟨_, ⟨k, rfl⟩, one_div_nat_add_one_pos k, hk.le⟩
  rw [Set.biInter_range, hF.closure_eq] at h
  exact h.symm

private lemma integrable_expNeg_mul {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X) (r : ℝ≥0) :
    Integrable (fun ω => ENNReal.expNeg ((r : ℝ≥0∞) * X ω)) P :=
  integrable_expNeg_comp (hX.const_mul _)

private lemma expNeg_eq_one_iff (x : ℝ≥0∞) : ENNReal.expNeg x = 1 ↔ x = 0 := by
  by_cases hx : x = ∞
  · simp [hx, ENNReal.expNeg_top]
  · rw [ENNReal.expNeg, ite_eq_right hx, Real.exp_eq_one_iff]
    constructor
    · intro h
      have h0 : x.toReal = 0 := neg_eq_zero.mp h
      exact (ENNReal.toReal_eq_zero_iff x).1 h0 |>.resolve_right hx
    · intro h
      simp [h]

private lemma integral_expNeg_mem_Icc {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X) (r : ℝ≥0) :
    ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * X ω) ∂P ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun ω => Kallenberg.Internal.PointProcesses.expNeg_nonneg _, ?_⟩
  calc
    ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * X ω) ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
      integral_mono (integrable_expNeg_mul hX r) (integrable_const 1)
        (fun ω => Kallenberg.Internal.PointProcesses.expNeg_le_one _)
    _ = 1 := by simp

private lemma tendsto_expNeg_nat_mul (x : ℝ≥0∞) :
    Tendsto (fun t : ℕ => ENNReal.expNeg ((t : ℝ≥0) * x)) atTop
      (𝓝 (if x = 0 then 1 else 0)) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [ite_eq_left rfl]
    have hconst : ∀ t : ℕ, ENNReal.expNeg ((t : ℝ≥0) * (0 : ℝ≥0∞)) = 1 := by
      intro t
      simp [Kallenberg.Internal.PointProcesses.expNeg_zero]
    exact Filter.Tendsto.congr' (Eventually.of_forall fun t => (hconst t).symm) tendsto_const_nhds
  · rw [ite_eq_right hx0]
    by_cases hxtop : x = ∞
    · subst hxtop
      have hev : ∀ᶠ t : ℕ in atTop,
          (0 : ℝ) = ENNReal.expNeg ((t : ℝ≥0) * (∞ : ℝ≥0∞)) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with t ht
        have htpos : (0 : ℝ≥0∞) < (t : ℝ≥0∞) := by exact_mod_cast ht
        have htne : ((t : ℝ≥0) : ℝ≥0∞) ≠ 0 := htpos.ne'
        rw [ENNReal.mul_top htne, ENNReal.expNeg_top]
      exact Filter.Tendsto.congr' hev tendsto_const_nhds
    · lift x to ℝ≥0 using hxtop
      have hcpos : 0 < (x : ℝ) := by
        have hxne : x ≠ 0 := by simpa using hx0
        exact_mod_cast NNReal.coe_pos.2 (pos_iff_ne_zero.2 hxne)
      have h1 : Tendsto (fun t : ℕ => ((t : ℝ)) * (x : ℝ)) atTop atTop := by
        simpa [mul_comm] using
          (Filter.Tendsto.const_mul_atTop hcpos
            (tendsto_natCast_atTop_atTop (R := ℝ)))
      have hlim_real : Tendsto (fun t : ℕ => Real.exp (-(((t : ℝ)) * (x : ℝ)))) atTop (𝓝 (0 : ℝ)) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      have heq : ∀ t : ℕ, ENNReal.expNeg ((t : ℝ≥0) * (x : ℝ≥0∞)) =
          Real.exp (-(((t : ℝ)) * (x : ℝ))) := by
        intro t
        rw [← ENNReal.coe_mul, ENNReal.expNeg_coe]
        simp [NNReal.coe_mul]
      exact Filter.Tendsto.congr' (Eventually.of_forall fun t => (heq t).symm) hlim_real

private lemma tendsto_integral_expNeg_nat_mul
    {Ω S : Type*} [MeasurableSpace S] [Bornology S]
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Ω → Measure S} (hμ : IsRandomMeasure μ P) {F : Set S} (hFmeas : MeasurableSet F) :
    Tendsto (fun t : ℕ => ∫ ω, ENNReal.expNeg ((t : ℝ≥0) * μ ω F) ∂P) atTop
      (𝓝 (P.real {ω | μ ω F = 0})) := by
  have hX : Measurable fun ω => μ ω F := (Measure.measurable_coe hFmeas).comp hμ.measurable
  have hset : MeasurableSet {ω | μ ω F = 0} := (measurableSet_singleton 0).preimage hX
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => ENNReal.expNeg ((t : ℝ≥0) * μ ω F)) atTop
      (𝓝 (({ω | μ ω F = 0}.indicator (1 : Ω → ℝ)) ω)) := by
    refine Eventually.of_forall fun ω => ?_
    have h := tendsto_expNeg_nat_mul (μ ω F)
    by_cases hω : μ ω F = 0
    · have hR : ({ω | μ ω F = 0}.indicator (1 : Ω → ℝ)) ω = 1 := by simp [hω]
      rw [hR]
      simpa [ite_eq_left hω] using h
    · have hR : ({ω | μ ω F = 0}.indicator (1 : Ω → ℝ)) ω = 0 := by simp [hω]
      rw [hR]
      simpa [ite_eq_right hω] using h
  have hint : Tendsto (fun t : ℕ => ∫ ω, ENNReal.expNeg ((t : ℝ≥0) * μ ω F) ∂P) atTop
      (𝓝 (∫ ω, ({ω | μ ω F = 0}.indicator (1 : Ω → ℝ)) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ)) (fun t => ?_)
      (integrable_const 1) (fun t => ?_) hlim
    · exact (integrable_expNeg_mul hX (t : ℝ≥0)).aestronglyMeasurable
    · exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
        exact Kallenberg.Internal.PointProcesses.expNeg_le_one _
  have hInt : ∫ ω, ({ω | μ ω F = 0}.indicator (1 : Ω → ℝ)) ω ∂P =
      P.real {ω | μ ω F = 0} := integral_indicator_one hset
  rw [hInt] at hint
  exact hint

/-! ### Ring approximations -/

/-- Given a nonempty bounded closed set `F` in a metric space and a topologically dissecting ring
`𝒰` of bounded measurable sets, for every `0 < δ ≤ 1` there are `W ∈ 𝒰` containing the closed
`1`-neighborhood of `F`, and a decreasing sequence `U : ℕ → Set S` in `𝒰` with `U M ⊆ W`,
`cthickening δ F ⊆ U M`, and `⋂ M, U M = cthickening δ F`. -/
theorem exists_ring_approx_of_isTopologicallyDissecting
    {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {F : Set S} (hFbdd : Bornology.IsBounded F) (hFne : F.Nonempty)
    {𝒰 : Set (Set S)} (h𝒰 : IsSetRing 𝒰) (hdis : IsTopologicallyDissecting 𝒰)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (W : Set S) (U : ℕ → Set S),
      W ∈ 𝒰 ∧ (∀ M, U M ∈ 𝒰) ∧
      Metric.cthickening 1 F ⊆ W ∧
      (∀ M, U M ⊆ W) ∧
      (∀ M, Metric.cthickening δ F ⊆ U M) ∧
      Antitone U ∧
      (⋂ M, U M) = Metric.cthickening δ F := by
  obtain ⟨J, hJsub, hJcov⟩ := hdis.exists_finset_subset_sUnion (Metric.cthickening (1 : ℝ) F)
    Metric.isClosed_cthickening.measurableSet (hFbdd.cthickening (δ := (1 : ℝ)))
  let W : Set S := ⋃₀ (↑J : Set (Set S))
  have hWmem : W ∈ 𝒰 := by
    change (⋃₀ (↑J : Set (Set S))) ∈ 𝒰
    rw [Set.sUnion_eq_biUnion]
    exact h𝒰.biUnion_mem J (fun U hU => hJsub hU)
  let G : Set S := {x | δ < Metric.infDist x F}
  have hGopen : IsOpen G :=
    (Metric.continuous_infDist_pt F).isOpen_preimage _ isOpen_Ioi
  obtain ⟨A, hAsub, hAcnt, hAeq⟩ := hdis.exists_countable_eq_sUnion G hGopen
  have hV : ∃ V : ℕ → Set S, (∀ j, V j ∈ 𝒰) ∧ (⋃ j, V j) = G := by
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · refine ⟨fun _ => ∅, fun _ => h𝒰.empty_mem, ?_⟩
      rw [hAeq]
      simp
    · obtain ⟨f, hf⟩ := hAcnt.exists_eq_range hAne
      refine ⟨f, ?_, ?_⟩
      · intro j
        apply hAsub
        rw [hf]
        exact Set.mem_range_self j
      · rw [hAeq, hf]
        exact (Set.sUnion_range f).symm
  obtain ⟨V, hVmem, hVunion⟩ := hV
  let U : ℕ → Set S := fun M => W \ ⋃ j ∈ Finset.range (M + 1), V j
  refine ⟨W, U, hWmem, ?_, hJcov, ?_, ?_, ?_, ?_⟩
  · intro M
    exact h𝒰.sdiff_mem hWmem
      (h𝒰.biUnion_mem (Finset.range (M + 1)) (fun j _ => hVmem j))
  · intro M
    exact Set.sdiff_subset
  · intro M x hx
    refine ⟨hJcov ((Metric.cthickening_mono hδ1 F) hx), ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_range]
    rintro ⟨j, -, hj⟩
    have hxG : x ∈ G := by
      rw [← hVunion]
      exact Set.mem_iUnion.2 ⟨j, hj⟩
    exact (not_lt_of_ge ((mem_cthickening_iff_infDist_le hFne hδ0.le x).1 hx)) hxG
  · intro M N hMN x hx
    simp only [U, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rintro ⟨j, hj, hjx⟩
    exact hx.2 ⟨j, lt_of_lt_of_le hj (Nat.succ_le_succ hMN), hjx⟩
  · apply Set.Subset.antisymm
    · intro x hx
      rw [mem_cthickening_iff_infDist_le hFne hδ0.le]
      by_contra hnot
      have hxG : x ∈ G := lt_of_not_ge hnot
      rw [← hVunion] at hxG
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hxG
      have hxU : x ∈ W \ ⋃ j' ∈ Finset.range (j + 1), V j' := Set.mem_iInter.1 hx j
      simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range] at hxU
      exact hxU.2 ⟨j, Nat.lt_succ_self j, hj⟩
    · intro x hx
      refine Set.mem_iInter.2 fun M => ?_
      have hxW : x ∈ W := hJcov ((Metric.cthickening_mono hδ1 F) hx)
      refine ⟨hxW, ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_range]
      rintro ⟨j, -, hj⟩
      have hxG : x ∈ G := by
        rw [← hVunion]
        exact Set.mem_iUnion.2 ⟨j, hj⟩
      exact (not_lt_of_ge ((mem_cthickening_iff_infDist_le hFne hδ0.le x).1 hx)) hxG

/-! ### Convergence of integrals along the ring approximations -/

private lemma tendsto_lintegral_boundaryBump
    {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {F W : Set S} (hFclosed : IsClosed F) (hFne : F.Nonempty)
    (hFW : Metric.cthickening 1 F ⊆ W) (hWmeas : MeasurableSet W)
    {ν : Measure S} (hνW : ν W ≠ ∞) :
    Tendsto (fun k : ℕ => ∫⁻ s, (boundaryBump F (1 / ((k : ℝ) + 1)) s : ℝ≥0∞) ∂ν)
      atTop (𝓝 (ν F)) := by
  have hFmeas : MeasurableSet F := hFclosed.measurableSet
  have hmeas : ∀ k : ℕ, Measurable
      (fun s : S => (boundaryBump F (1 / ((k : ℝ) + 1)) s : ℝ≥0∞)) := fun k =>
    (boundaryBump_continuous F _).measurable.coe_nnreal_ennreal
  have hbound : ∀ k : ℕ, (fun s : S => (boundaryBump F (1 / ((k : ℝ) + 1)) s : ℝ≥0∞)) ≤ᵐ[ν]
      W.indicator (1 : S → ℝ≥0∞) := fun k =>
    Eventually.of_forall fun s =>
      boundaryBump_le_indicator_of_cthickening_subset hFne
        (one_div_nat_add_one_pos k)
        ((Metric.cthickening_mono (one_div_nat_add_one_le_one k) F).trans hFW) s
  have hfin : ∫⁻ s, W.indicator (1 : S → ℝ≥0∞) s ∂ν ≠ ∞ := by
    rw [lintegral_indicator_one hWmeas]
    exact hνW
  have hlim : ∀ᵐ s ∂ν, Tendsto (fun k : ℕ =>
      (boundaryBump F (1 / ((k : ℝ) + 1)) s : ℝ≥0∞)) atTop
      (𝓝 ((F.indicator (1 : S → ℝ≥0∞)) s)) :=
    Eventually.of_forall (boundaryBump_tendsto_indicator hFclosed hFne)
  have h := tendsto_lintegral_of_dominated_convergence
    (W.indicator (1 : S → ℝ≥0∞)) hmeas hbound hfin hlim
  rwa [lintegral_indicator_one hFmeas] at h

private lemma tendsto_integral_expNeg_boundaryBump
    {Ω S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Ω → Measure S} (hμ : IsRandomMeasure μ P)
    {F W : Set S} (hFclosed : IsClosed F) (hFne : F.Nonempty)
    (hFW : Metric.cthickening 1 F ⊆ W) (hWmeas : MeasurableSet W)
    (hWbdd : Bornology.IsBounded W) (r : ℝ≥0) :
    Tendsto (fun k : ℕ => ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) *
        ∫⁻ s, (boundaryBump F (1 / ((k : ℝ) + 1)) s : ℝ≥0∞) ∂μ ω) ∂P)
      atTop (𝓝 (∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * μ ω F) ∂P)) := by
  have hmeas_int : ∀ k : ℕ, Measurable fun ω => ∫⁻ s,
      (boundaryBump F (1 / ((k : ℝ) + 1)) s : ℝ≥0∞) ∂μ ω := fun k =>
    (Measure.measurable_lintegral (boundaryBump_continuous F _).measurable.coe_nnreal_ennreal).comp
      hμ.measurable
  have hmeas_exp : ∀ k : ℕ, Measurable fun ω =>
      ENNReal.expNeg ((r : ℝ≥0∞) *
        ∫⁻ s, (boundaryBump F (1 / ((k : ℝ) + 1)) s : ℝ≥0∞) ∂μ ω) := fun k =>
    (Kallenberg.Internal.PointProcesses.continuous_expNeg.comp
      (ENNReal.continuous_const_mul (ENNReal.coe_ne_top (r := r)))).measurable.comp (hmeas_int k)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => ENNReal.expNeg ((r : ℝ≥0∞) *
      ∫⁻ s, (boundaryBump F (1 / ((k : ℝ) + 1)) s : ℝ≥0∞) ∂μ ω)) atTop
      (𝓝 (ENNReal.expNeg ((r : ℝ≥0∞) * μ ω F))) := by
    filter_upwards [hμ.ae_isBoundedlyFinite] with ω hω
    have hWfin : μ ω W ≠ ∞ := ne_of_lt (hω.measure_lt_top_of_isBounded hWbdd)
    have hν := tendsto_lintegral_boundaryBump hFclosed hFne hFW hWmeas
      (ν := μ ω) hWfin
    exact (Kallenberg.Internal.PointProcesses.continuous_expNeg.comp
      (ENNReal.continuous_const_mul (ENNReal.coe_ne_top (r := r)))).tendsto _ |>.comp hν
  refine tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
    (fun k => (hmeas_exp k).aestronglyMeasurable) (integrable_const 1) ?_ hlim
  exact fun k => Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
    exact Kallenberg.Internal.PointProcesses.expNeg_le_one _

private lemma tendsto_integral_expNeg_measure_of_antitone
    {Ω S : Type*} [MeasurableSpace S] [Bornology S]
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Ω → Measure S} (hμ : IsRandomMeasure μ P)
    {A : ℕ → Set S} (hAmeas : ∀ n, MeasurableSet (A n)) (hAanti : Antitone A)
    {Ainf : Set S} (hAinf : (⋂ n, A n) = Ainf)
    {W : Set S} (hWbdd : Bornology.IsBounded W) (hAW : ∀ n, A n ⊆ W)
    (r : ℝ≥0) :
    Tendsto (fun n : ℕ => ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * μ ω (A n)) ∂P) atTop
      (𝓝 (∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * μ ω Ainf) ∂P)) := by
  have hAinfmeas : MeasurableSet Ainf := by
    rw [← hAinf]
    exact MeasurableSet.iInter hAmeas
  have hWfin : ∀ᵐ ω ∂P, μ ω W < ∞ := by
    filter_upwards [hμ.ae_isBoundedlyFinite] with ω hω
    exact hω.measure_lt_top_of_isBounded hWbdd
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      ENNReal.expNeg ((r : ℝ≥0∞) * μ ω (A n))) atTop
      (𝓝 (ENNReal.expNeg ((r : ℝ≥0∞) * μ ω Ainf))) := by
    filter_upwards [hWfin] with ω hω
    have hfin : ∃ n : ℕ, μ ω (A n) ≠ ∞ :=
      ⟨0, ne_top_of_le_ne_top (ne_of_lt hω) (measure_mono (hAW 0))⟩
    have hconv : Tendsto (fun n : ℕ => μ ω (A n)) atTop (𝓝 (μ ω Ainf)) := by
      have h := tendsto_measure_iInter_atTop (μ := μ ω) (s := A)
        (fun n => (hAmeas n).nullMeasurableSet) hAanti hfin
      rwa [hAinf] at h
    exact (Kallenberg.Internal.PointProcesses.continuous_expNeg.comp
      (ENNReal.continuous_const_mul (ENNReal.coe_ne_top (r := r)))).tendsto _ |>.comp hconv
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun ω =>
      ENNReal.expNeg ((r : ℝ≥0∞) * μ ω (A n))) P := fun n =>
    ((Kallenberg.Internal.PointProcesses.continuous_expNeg.comp
      (ENNReal.continuous_const_mul (ENNReal.coe_ne_top (r := r)))).measurable.comp
        ((Measure.measurable_coe (hAmeas n)).comp hμ.measurable)).aestronglyMeasurable
  refine tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
    hmeas (integrable_const 1) ?_ hlim
  exact fun n => Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
    exact Kallenberg.Internal.PointProcesses.expNeg_le_one _

private lemma tendsto_probability_measure_eq_zero_iInter
    {Ω S : Type*} [MeasurableSpace S] [Bornology S]
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Ω → Measure S} (hμ : IsPointProcess μ P)
    {U : ℕ → Set S} (hUmeas : ∀ n, MeasurableSet (U n))
    (hUanti : Antitone U) {Ainf : Set S} (hUinf : (⋂ n, U n) = Ainf)
    {W : Set S} (hWbdd : Bornology.IsBounded W) (hUW : ∀ n, U n ⊆ W) :
    Tendsto (fun n : ℕ => P.real {ω | μ ω (U n) = 0}) atTop
      (𝓝 (P.real {ω | μ ω Ainf = 0})) := by
  have hbad : P {ω | ¬ ((μ ω).IsBoundedlyFinite ∧ (μ ω).IsPointMeasure)} = 0 := by
    have hE : ∀ᵐ ω ∂P, (μ ω).IsBoundedlyFinite ∧ (μ ω).IsPointMeasure := by
      filter_upwards [hμ.toIsRandomMeasure.ae_isBoundedlyFinite, hμ.ae_isPointMeasure] with ω h1 h2
      exact ⟨h1, h2⟩
    rwa [ae_iff] at hE
  have hmono : Monotone fun n : ℕ => {ω | μ ω (U n) = 0} := by
    intro M N hMN ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    have hle : μ ω (U N) ≤ μ ω (U M) := measure_mono (hUanti hMN)
    exact le_antisymm (hle.trans hω.le) zero_le
  have hsub : (⋃ n, {ω | μ ω (U n) = 0}) ⊆ {ω | μ ω Ainf = 0} := by
    intro ω hω
    rw [Set.mem_iUnion] at hω
    rw [Set.mem_ofPred_eq]
    obtain ⟨n, hn⟩ := hω
    rw [Set.mem_ofPred_eq] at hn
    have hle : μ ω Ainf ≤ μ ω (U n) := by
      rw [← hUinf]
      exact measure_mono (Set.iInter_subset U n)
    exact le_antisymm (hle.trans hn.le) zero_le
  have hcover : {ω | ¬ ((μ ω).IsBoundedlyFinite ∧ (μ ω).IsPointMeasure)}ᶜ ∩
      {ω | μ ω Ainf = 0} ⊆ ⋃ n, {ω | μ ω (U n) = 0} := by
    intro ω hω
    rw [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_ofPred_eq] at hω
    rcases hω with ⟨⟨hbf, hpt⟩, hzero⟩
    rw [Set.mem_iUnion]
    have hfin : ∃ n : ℕ, μ ω (U n) ≠ ∞ :=
      ⟨0, ne_top_of_le_ne_top (ne_of_lt (hbf.measure_lt_top_of_isBounded hWbdd))
        (measure_mono (hUW 0))⟩
    have hconv : Tendsto (fun n : ℕ => μ ω (U n)) atTop (𝓝 (μ ω Ainf)) := by
      have h := tendsto_measure_iInter_atTop (μ := μ ω) (s := U)
        (fun n => (hUmeas n).nullMeasurableSet) hUanti hfin
      rwa [hUinf] at h
    have hev : ∀ᶠ n : ℕ in atTop, μ ω (U n) < 1 := by
      rw [hzero] at hconv
      exact hconv.eventually (isOpen_Iio.mem_nhds (by simp : (0 : ℝ≥0∞) < 1))
    obtain ⟨n, hn⟩ := hev.exists
    refine ⟨n, ?_⟩
    rw [Set.mem_ofPred_eq]
    obtain ⟨m, hm⟩ := hpt (U n) (hUmeas n) (hWbdd.subset (hUW n))
    rw [hm] at hn ⊢
    have hm1 : m < 1 := by exact_mod_cast hn
    have hm0 : m = 0 := Nat.lt_one_iff.mp hm1
    simp [hm0]
  have hUnionEq : P (⋃ n, {ω | μ ω (U n) = 0}) = P {ω | μ ω Ainf = 0} := by
    apply le_antisymm (measure_mono hsub)
    have hcomp : P ({ω | μ ω Ainf = 0} ∩ {ω | ¬ ((μ ω).IsBoundedlyFinite ∧ (μ ω).IsPointMeasure)}ᶜ) = P {ω | μ ω Ainf = 0} :=
      measure_inter_conull (by rwa [compl_compl])
    calc
      P {ω | μ ω Ainf = 0} = P ({ω | ¬ ((μ ω).IsBoundedlyFinite ∧ (μ ω).IsPointMeasure)}ᶜ ∩
          {ω | μ ω Ainf = 0}) := by rw [← hcomp, Set.inter_comm]
      _ ≤ P (⋃ n, {ω | μ ω (U n) = 0}) := measure_mono hcover
  have hlim := tendsto_measure_iUnion_atTop (μ := P)
    (s := fun n : ℕ => {ω | μ ω (U n) = 0}) hmono
  rw [hUnionEq] at hlim
  have hlimFin : Tendsto (fun n : ℕ => P.real {ω | μ ω (U n) = 0}) atTop
      (𝓝 (P.real {ω | μ ω Ainf = 0})) := by
    have hne : P {ω | μ ω Ainf = 0} ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
    have h := (ENNReal.tendsto_toReal hne).comp hlim
    simpa [Measure.real_def, Function.comp_def] using h
  exact hlimFin

private lemma tendsto_integral_expNeg_lintegral
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [Bornology S]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}
    (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    (h : TendstoInLawVague ξ atTop ζ P P')
    {g : S → ℝ≥0} (hg : IsVagueTestFunction g) (r : ℝ≥0) :
    Tendsto (fun n => ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ∫⁻ s, g s ∂ξ n ω) ∂P n) atTop
      (𝓝 (∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ∫⁻ s, g s ∂ζ ω) ∂P')) := by
  have hconv : Tendsto (fun n => ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) *
        ∫⁻ s, g s ∂((ξ n ω).boundedlyFiniteVersion : Measure S)) ∂P n) atTop
      (𝓝 (∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ∫⁻ s, g s ∂((ζ ω).boundedlyFiniteVersion : Measure S)) ∂P')) :=
    h (ENNReal.expNegBCF.compContinuous
      ⟨_, (ENNReal.continuous_const_mul (ENNReal.coe_ne_top (r := r))).comp (continuous_lintegral_of_isVagueTestFunction hg)⟩)
  have hL : (fun n => ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) *
      ∫⁻ s, g s ∂((ξ n ω).boundedlyFiniteVersion : Measure S)) ∂P n) =
      fun n => ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ∫⁻ s, g s ∂ξ n ω) ∂P n := by
    funext n
    refine integral_congr_ae ?_
    filter_upwards [(hξ n).ae_isBoundedlyFinite] with ω hω
    rw [coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω]
  have hR : ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) *
      ∫⁻ s, g s ∂((ζ ω).boundedlyFiniteVersion : Measure S)) ∂P' =
      ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ∫⁻ s, g s ∂ζ ω) ∂P' := by
    refine integral_congr_ae ?_
    filter_upwards [hζ.ae_isBoundedlyFinite] with ω hω
    rw [coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω]
  rw [hL, hR] at hconv
  exact hconv

/-! ### Transfer of the continuity sets -/

section Convergence

/-- [kallenberg2021], Lemma 23.18 (i): let `ξ_n → η` in distribution for the vague topology, let `𝒰`
be a dissecting ring and `r > 0`. If `liminf E e^{-r ξ_n U} ≥ E e^{-r ζ U}` for all `U` in `𝒰`, then
every bounded measurable set with `ζ ∂B = 0` almost surely satisfies `η ∂B = 0` almost surely.
Nothing is assumed on the sets `∂U`. The word "dissecting" has its topological sense. -/
theorem boundedContinuitySets_subset_of_le_liminf_expNeg {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ : ∀ n, Ω n → Measure S}
    {ζ : Ω' → Measure S} {Ω'' : Type*} {m'' : MeasurableSpace Ω''} {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {η : Ω'' → Measure S} (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    (hη : IsRandomMeasure η P'') (h : TendstoInLawVague ξ atTop η P P'') {𝒰 : Set (Set S)} (h𝒰 : IsSetRing 𝒰)
    (hdis : IsTopologicallyDissecting 𝒰) {r : ℝ≥0} (hr : 0 < r)
    (hle : ∀ U ∈ 𝒰, ∫ ω, ENNReal.expNeg (r * ζ ω U) ∂P' ≤ liminf (fun n ↦ ∫ ω, ENNReal.expNeg (r * ξ n ω U) ∂P n) atTop) :
    boundedContinuitySets ζ P' ⊆ boundedContinuitySets η P'' := by
  intro B hB
  rcases hB with ⟨hBmeas, hBbdd, hBζ⟩
  refine ⟨hBmeas, hBbdd, ?_⟩
  set F : Set S := frontier B
  have hFclosed : IsClosed F := isClosed_frontier
  have hFmeas : MeasurableSet F := hFclosed.measurableSet
  have hFbdd : Bornology.IsBounded F := hBbdd.closure.subset frontier_subset_closure
  by_cases hFempty : F = ∅
  · rw [hFempty]
    simp
  have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.2 hFempty
  have key : ∀ k : ℕ, ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ζ ω
        (Metric.cthickening (1 / ((k : ℝ) + 1)) F)) ∂P' ≤
      ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ∫⁻ s,
        (boundaryBump F (1 / ((k : ℝ) + 1)) s : ℝ≥0∞) ∂η ω) ∂P'' := by
    intro k
    set δ : ℝ := 1 / ((k : ℝ) + 1) with hδdef
    have hδ0 : 0 < δ := one_div_nat_add_one_pos k
    have hδ1 : δ ≤ 1 := one_div_nat_add_one_le_one k
    obtain ⟨W, U, hWmem, hUmem, hFW, hUW, hUsub, hUanti, hUinter⟩ :=
      exists_ring_approx_of_isTopologicallyDissecting hFbdd hFne h𝒰 hdis hδ0 hδ1
    have hUmeas : ∀ M, MeasurableSet (U M) := fun M =>
      (hdis.measurableSet_and_isBounded (U M) (hUmem M)).1
    have hf_k : IsVagueTestFunction (boundaryBump F δ) :=
      boundaryBump_isVagueTestFunction hFne hFbdd hδ0
    have hM : ∀ M : ℕ, ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ζ ω (U M)) ∂P' ≤
        ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂η ω) ∂P'' := by
      intro M
      have h1 := hle (U M) (hUmem M)
      have h2 : liminf (fun n => ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ξ n ω (U M)) ∂P n) atTop ≤
          liminf (fun n => ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) *
            ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω) ∂P n) atTop := by
        refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_) ?_ ?_
        · -- integral inequality for fixed n
          have hXU : Measurable fun ω => ξ n ω (U M) :=
            (Measure.measurable_coe (hUmeas M)).comp (hξ n).measurable
          have hXf : Measurable fun ω => ∫⁻ s,
              (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω :=
            (Measure.measurable_lintegral
              (boundaryBump_continuous F δ).measurable.coe_nnreal_ennreal).comp (hξ n).measurable
          refine integral_mono (integrable_expNeg_mul hXU r) (integrable_expNeg_mul hXf r) (fun ω => ?_)
          have hf_le_U : ∀ s : S, (boundaryBump F δ s : ℝ≥0∞) ≤
              (U M).indicator (1 : S → ℝ≥0∞) s := fun s =>
            boundaryBump_le_indicator_of_cthickening_subset hFne hδ0 (hUsub M) s
          have hlin : ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω ≤ ξ n ω (U M) := by
            calc
              ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω ≤
                  ∫⁻ s, (U M).indicator (1 : S → ℝ≥0∞) s ∂ξ n ω := lintegral_mono hf_le_U
              _ = ξ n ω (U M) := lintegral_indicator_one (hUmeas M)
          have hmul : (r : ℝ≥0∞) * ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω ≤
              (r : ℝ≥0∞) * ξ n ω (U M) := by
            gcongr
          exact Kallenberg.Internal.PointProcesses.expNeg_anti hmul
        · -- lower bound 0 on the left sequence
          refine isBoundedUnder_of (r := (· ≥ ·)) ⟨0, fun n => ?_⟩
          exact integral_nonneg fun ω => Kallenberg.Internal.PointProcesses.expNeg_nonneg _
        · -- upper bound 1 on the right sequence
          refine (isBoundedUnder_of (r := (· ≤ ·)) ⟨1, fun n => ?_⟩).isCoboundedUnder_ge
          have hXf : Measurable fun ω => ∫⁻ s,
              (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω :=
            (Measure.measurable_lintegral
              (boundaryBump_continuous F δ).measurable.coe_nnreal_ennreal).comp (hξ n).measurable
          exact (integral_expNeg_mem_Icc hXf r).2
      have h3 : liminf (fun n => ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) *
            ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω) ∂P n) atTop =
          ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) *
            ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂η ω) ∂P'' :=
        (tendsto_integral_expNeg_lintegral hξ hη h hf_k r).liminf_eq
      calc
        ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ζ ω (U M)) ∂P' ≤ _ := h1
        _ ≤ _ := h2
        _ = _ := h3
    have hMlim : Tendsto (fun M : ℕ => ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ζ ω (U M)) ∂P') atTop
        (𝓝 (∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ζ ω (Metric.cthickening δ F)) ∂P')) := by
      exact tendsto_integral_expNeg_measure_of_antitone hζ hUmeas hUanti hUinter
        (hdis.measurableSet_and_isBounded W hWmem).2 hUW r
    have hfinal := le_of_tendsto' hMlim hM
    simpa [hδdef] using hfinal
  -- Limit k → ∞
  let A : ℕ → Set S := fun k => Metric.cthickening (1 / ((k : ℝ) + 1)) F
  have hAmeas : ∀ k, MeasurableSet (A k) := fun k => Metric.isClosed_cthickening.measurableSet
  have hAanti : Antitone A := by
    intro m n hmn
    refine Metric.cthickening_mono ?_ F
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
    exact_mod_cast hmn
  have hAint : (⋂ k, A k) = F := iInter_cthickening_one_div_eq hFclosed
  have hAW : ∀ k, A k ⊆ Metric.cthickening (1 : ℝ) F := fun k =>
    Metric.cthickening_mono (one_div_nat_add_one_le_one k) F
  have hLlim : Tendsto (fun k : ℕ => ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ζ ω (A k)) ∂P') atTop
      (𝓝 (∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ζ ω F) ∂P')) :=
    tendsto_integral_expNeg_measure_of_antitone hζ hAmeas hAanti hAint
      (hFbdd.cthickening (δ := (1 : ℝ))) hAW r
  have hζlim : ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ζ ω F) ∂P' = 1 := by
    have h1 : (fun ω => ENNReal.expNeg ((r : ℝ≥0∞) * ζ ω F)) =ᵐ[P'] fun _ => (1 : ℝ) := by
      filter_upwards [hBζ] with ω hω
      simp [hω, Kallenberg.Internal.PointProcesses.expNeg_zero]
    rw [integral_congr_ae h1]
    simp
  have hLlim1 : Tendsto (fun k : ℕ => ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * ζ ω (A k)) ∂P') atTop
      (𝓝 (1 : ℝ)) := by
    rwa [hζlim] at hLlim
  have hRlim : Tendsto (fun k : ℕ => ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) *
        ∫⁻ s, (boundaryBump F (1 / ((k : ℝ) + 1)) s : ℝ≥0∞) ∂η ω) ∂P'') atTop
      (𝓝 (∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * η ω F) ∂P'')) :=
    tendsto_integral_expNeg_boundaryBump hη hFclosed hFne (subset_refl _)
      Metric.isClosed_cthickening.measurableSet (hFbdd.cthickening (δ := (1 : ℝ))) r
  have hge : (1 : ℝ) ≤ ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * η ω F) ∂P'' :=
    le_of_tendsto_of_tendsto' hLlim1 hRlim key
  have hXη : Measurable fun ω => η ω F := (Measure.measurable_coe hFmeas).comp hη.measurable
  have hle1 : ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * η ω F) ∂P'' ≤ 1 :=
    (integral_expNeg_mem_Icc hXη r).2
  have hInt_eq : ∫ ω, ENNReal.expNeg ((r : ℝ≥0∞) * η ω F) ∂P'' = 1 := le_antisymm hle1 hge
  have hg_ae : ∀ᵐ ω ∂P'', ENNReal.expNeg ((r : ℝ≥0∞) * η ω F) = 1 := by
    have hint_g : Integrable (fun ω => ENNReal.expNeg ((r : ℝ≥0∞) * η ω F)) P'' :=
      integrable_expNeg_mul hXη r
    have hint_one : Integrable (fun _ : Ω'' => (1 : ℝ)) P'' := integrable_const 1
    have hsub_int : ∫ ω, (1 - ENNReal.expNeg ((r : ℝ≥0∞) * η ω F)) ∂P'' = 0 := by
      rw [integral_sub hint_one hint_g, hInt_eq]
      simp
    have hnonneg : (0 : Ω'' → ℝ) ≤ fun ω => 1 - ENNReal.expNeg ((r : ℝ≥0∞) * η ω F) :=
      fun ω => sub_nonneg.mpr (Kallenberg.Internal.PointProcesses.expNeg_le_one _)
    have hint_sub : Integrable (fun ω => 1 - ENNReal.expNeg ((r : ℝ≥0∞) * η ω F)) P'' :=
      hint_one.sub hint_g
    have hzero := (integral_eq_zero_iff_of_nonneg hnonneg hint_sub).1 hsub_int
    filter_upwards [hzero] with ω hω
    change (1 : ℝ) - ENNReal.expNeg ((r : ℝ≥0∞) * η ω F) = 0 at hω
    linarith
  filter_upwards [hg_ae] with ω hω
  have hr0 : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hr.ne'
  have hmul : (r : ℝ≥0∞) * η ω F = 0 := (expNeg_eq_one_iff _).1 hω
  exact (mul_eq_zero.1 hmul).resolve_left hr0

/-- [kallenberg2021], Lemma 23.18 (ii): for point processes, the hypothesis of the first part may be
replaced by `liminf P {ξ_n U = 0} ≥ P {ζ U = 0}` for all `U` in the dissecting ring `𝒰`. -/
theorem boundedContinuitySets_subset_of_le_liminf_measure_eq_zero {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S} {Ω'' : Type*} {m'' : MeasurableSpace Ω''} {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {η : Ω'' → Measure S} (hξ : ∀ n, IsPointProcess (ξ n) (P n)) (hζ : IsPointProcess ζ P')
    (hη : IsRandomMeasure η P'') (h : TendstoInLawVague ξ atTop η P P'') {𝒰 : Set (Set S)} (h𝒰 : IsSetRing 𝒰)
    (hdis : IsTopologicallyDissecting 𝒰)
    (hle : ∀ U ∈ 𝒰, P' {ω | ζ ω U = 0} ≤ liminf (fun n ↦ P n {ω | ξ n ω U = 0}) atTop) :
    boundedContinuitySets ζ P' ⊆ boundedContinuitySets η P'' := by
  intro B hB
  rcases hB with ⟨hBmeas, hBbdd, hBζ⟩
  refine ⟨hBmeas, hBbdd, ?_⟩
  set F : Set S := frontier B
  have hFclosed : IsClosed F := isClosed_frontier
  have hFmeas : MeasurableSet F := hFclosed.measurableSet
  have hFbdd : Bornology.IsBounded F := hBbdd.closure.subset frontier_subset_closure
  by_cases hFempty : F = ∅
  · rw [hFempty]
    simp
  have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.2 hFempty
  have hηF_meas_pred : MeasurableSet {ω : Ω'' | η ω F = 0} :=
    (measurableSet_singleton (0 : ℝ≥0∞)).preimage
      ((Measure.measurable_coe hFmeas).comp hη.measurable)
  have key_k : ∀ k : ℕ, P'.real {ω | ζ ω (Metric.cthickening (1 / ((k : ℝ) + 1)) F) = 0} ≤
      P''.real {ω | η ω F = 0} := by
    intro k
    set δ : ℝ := 1 / ((k : ℝ) + 1) with hδdef
    have hδ0 : 0 < δ := one_div_nat_add_one_pos k
    have hδ1 : δ ≤ 1 := one_div_nat_add_one_le_one k
    obtain ⟨W, U, hWmem, hUmem, hFW, hUW, hUsub, hUanti, hUinter⟩ :=
      exists_ring_approx_of_isTopologicallyDissecting hFbdd hFne h𝒰 hdis hδ0 hδ1
    have hWbdd : Bornology.IsBounded W := (hdis.measurableSet_and_isBounded W hWmem).2
    have hUmeas : ∀ M, MeasurableSet (U M) := fun M =>
      (hdis.measurableSet_and_isBounded (U M) (hUmem M)).1
    have hf_k : IsVagueTestFunction (boundaryBump F δ) :=
      boundaryBump_isVagueTestFunction hFne hFbdd hδ0
    have hf_le_U : ∀ (M : ℕ) (s : S), (boundaryBump F δ s : ℝ≥0∞) ≤
        (U M).indicator (1 : S → ℝ≥0∞) s := fun M s =>
      boundaryBump_le_indicator_of_cthickening_subset hFne hδ0 (hUsub M) s
    have hF_le_f : ∀ s : S, (F.indicator (1 : S → ℝ≥0∞) s) ≤
        (boundaryBump F δ s : ℝ≥0∞) := by
      intro s
      by_cases hs : s ∈ F
      · rw [Set.indicator_of_mem hs, boundaryBump_eq_one_of_mem hs]
        simp
      · rw [Set.indicator_of_notMem hs]
        simp
    have hM_bound : ∀ M : ℕ, P'.real {ω | ζ ω (U M) = 0} ≤ P''.real {ω | η ω F = 0} := by
      intro M
      have hUle := hle (U M) (hUmem M)
      have hUle_real : (P' {ω | ζ ω (U M) = 0}).toReal ≤
          liminf (fun n => (P n {ω | ξ n ω (U M) = 0}).toReal) atTop := by
        have hLle1 : liminf (fun n => P n {ω | ξ n ω (U M) = 0}) atTop ≤ 1 := by
          refine Filter.liminf_le_of_le
            (isBoundedUnder_of (r := (· ≥ ·)) ⟨0, fun n => zero_le⟩) ?_
          intro a ha
          have h1 : ∀ᶠ n : ℕ in atTop, P n {ω | ξ n ω (U M) = 0} ≤ 1 :=
            Eventually.of_forall fun n => prob_le_one
          obtain ⟨n, hn1, hn2⟩ := (ha.and h1).exists
          exact hn1.trans hn2
        have hto := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hLle1) hUle
        rwa [← ENNReal.liminf_toReal_eq
          (u := fun n => P n {ω | ξ n ω (U M) = 0}) (b := 1) ENNReal.one_ne_top
          (Eventually.of_forall fun n => prob_le_one)] at hto
      have ht_bound : ∀ t : ℕ, (P' {ω | ζ ω (U M) = 0}).toReal ≤
          ∫ ω, ENNReal.expNeg ((t : ℝ≥0) * η ω F) ∂P'' := by
        intro t
        have hliminf_le : liminf (fun n => (P n {ω | ξ n ω (U M) = 0}).toReal) atTop ≤
            liminf (fun n => ∫ ω, ENNReal.expNeg ((t : ℝ≥0) *
              ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω) ∂P n) atTop := by
          refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_) ?_ ?_
          · have hXU : Measurable fun ω => ξ n ω (U M) :=
              (Measure.measurable_coe (hUmeas M)).comp (hξ n).toIsRandomMeasure.measurable
            have hXf : Measurable fun ω => ∫⁻ s,
                (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω :=
              (Measure.measurable_lintegral
                (boundaryBump_continuous F δ).measurable.coe_nnreal_ennreal).comp
                (hξ n).toIsRandomMeasure.measurable
            have hA_meas : MeasurableSet {ω : Ω n | ξ n ω (U M) = 0} :=
              (measurableSet_singleton (0 : ℝ≥0∞)).preimage hXU
            have hpt : ∀ ω, ({ω : Ω n | ξ n ω (U M) = 0}.indicator (1 : Ω n → ℝ)) ω ≤
                ENNReal.expNeg ((t : ℝ≥0) *
                  ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω) := by
              intro ω
              by_cases hω : ξ n ω (U M) = 0
              · have hmem : ω ∈ {ω : Ω n | ξ n ω (U M) = 0} := hω
                rw [Set.indicator_of_mem hmem]
                simp only [Pi.one_apply]
                have hlin : ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω ≤ ξ n ω (U M) := by
                  calc
                    ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω ≤
                        ∫⁻ s, (U M).indicator (1 : S → ℝ≥0∞) s ∂ξ n ω :=
                      lintegral_mono (hf_le_U M)
                    _ = ξ n ω (U M) := lintegral_indicator_one (hUmeas M)
                have hzero : ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω = 0 :=
                  le_antisymm (hlin.trans hω.le) zero_le
                rw [hzero, mul_zero, Kallenberg.Internal.PointProcesses.expNeg_zero]
              · have hnot : ω ∉ {ω : Ω n | ξ n ω (U M) = 0} := hω
                rw [Set.indicator_of_notMem hnot]
                exact Kallenberg.Internal.PointProcesses.expNeg_nonneg _
            have hLHS_int : Integrable (fun ω => ({ω : Ω n | ξ n ω (U M) = 0}.indicator
                (1 : Ω n → ℝ)) ω) (P n) := by
              refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
              · exact (measurable_const.indicator hA_meas).aestronglyMeasurable
              · by_cases h : ω ∈ {ω : Ω n | ξ n ω (U M) = 0}
                · simp [h]
                · simp [h]
            have hRHS_int : Integrable (fun ω => ENNReal.expNeg ((t : ℝ≥0) *
                ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω)) (P n) :=
              integrable_expNeg_mul hXf (t : ℝ≥0)
            have hint_le := integral_mono hLHS_int hRHS_int (fun ω => hpt ω)
            rw [integral_indicator_one hA_meas] at hint_le
            simpa [Measure.real_def] using hint_le
          · refine isBoundedUnder_of (r := (· ≥ ·)) ⟨0, fun n => ?_⟩
            exact ENNReal.toReal_nonneg
          · refine (isBoundedUnder_of (r := (· ≤ ·)) ⟨1, fun n => ?_⟩).isCoboundedUnder_ge
            have hXf : Measurable fun ω => ∫⁻ s,
                (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω :=
              (Measure.measurable_lintegral
                (boundaryBump_continuous F δ).measurable.coe_nnreal_ennreal).comp
                (hξ n).toIsRandomMeasure.measurable
            exact (integral_expNeg_mem_Icc hXf (t : ℝ≥0)).2
        have hlim_eq : liminf (fun n => ∫ ω, ENNReal.expNeg ((t : ℝ≥0) *
              ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂ξ n ω) ∂P n) atTop =
            ∫ ω, ENNReal.expNeg ((t : ℝ≥0) *
              ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂η ω) ∂P'' :=
          (tendsto_integral_expNeg_lintegral
            (fun n => (hξ n).toIsRandomMeasure) hη h hf_k (t : ℝ≥0)).liminf_eq
        calc
          (P' {ω | ζ ω (U M) = 0}).toReal ≤ _ := hUle_real
          _ ≤ _ := hliminf_le
          _ = ∫ ω, ENNReal.expNeg ((t : ℝ≥0) *
                ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂η ω) ∂P'' := hlim_eq
          _ ≤ ∫ ω, ENNReal.expNeg ((t : ℝ≥0) * η ω F) ∂P'' := by
            refine integral_mono ?_ ?_ (fun ω => ?_)
            · have hXf_η : Measurable fun ω => ∫⁻ s,
                  (boundaryBump F δ s : ℝ≥0∞) ∂η ω :=
                (Measure.measurable_lintegral
                  (boundaryBump_continuous F δ).measurable.coe_nnreal_ennreal).comp hη.measurable
              exact integrable_expNeg_mul hXf_η (t : ℝ≥0)
            · have hXF_η : Measurable fun ω => η ω F :=
                (Measure.measurable_coe hFmeas).comp hη.measurable
              exact integrable_expNeg_mul hXF_η (t : ℝ≥0)
            · have hle_F_f : η ω F ≤ ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂η ω := by
                rw [← lintegral_indicator_one hFmeas]
                exact lintegral_mono hF_le_f
              have hmul : (t : ℝ≥0) * η ω F ≤ (t : ℝ≥0) *
                  ∫⁻ s, (boundaryBump F δ s : ℝ≥0∞) ∂η ω := by
                gcongr
              exact Kallenberg.Internal.PointProcesses.expNeg_anti hmul
      have htlim : Tendsto (fun t : ℕ => ∫ ω, ENNReal.expNeg ((t : ℝ≥0) * η ω F) ∂P'') atTop
          (𝓝 (P''.real {ω | η ω F = 0})) :=
        tendsto_integral_expNeg_nat_mul hη hFmeas
      have hreal_bound := ge_of_tendsto htlim (Eventually.of_forall fun t => ht_bound t)
      simpa [Measure.real_def] using hreal_bound
    have hMlim := tendsto_probability_measure_eq_zero_iInter hζ hUmeas hUanti hUinter hWbdd hUW
    have hk_bound := le_of_tendsto hMlim (Eventually.of_forall fun M => hM_bound M)
    simpa [hδdef] using hk_bound
  let A : ℕ → Set S := fun k => Metric.cthickening (1 / ((k : ℝ) + 1)) F
  have hAmeas : ∀ k, MeasurableSet (A k) := fun k => Metric.isClosed_cthickening.measurableSet
  have hAanti : Antitone A := by
    intro m n hmn
    refine Metric.cthickening_mono ?_ F
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
    exact_mod_cast hmn
  have hAint : (⋂ k, A k) = F := by
    exact iInter_cthickening_one_div_eq hFclosed
  have hAW : ∀ k, A k ⊆ Metric.cthickening (1 : ℝ) F := fun k =>
    Metric.cthickening_mono (one_div_nat_add_one_le_one k) F
  have hAlim := tendsto_probability_measure_eq_zero_iInter hζ hAmeas hAanti hAint
    (hFbdd.cthickening (δ := (1 : ℝ))) hAW
  have hζ_pred_meas : MeasurableSet {ω : Ω' | ζ ω F = 0} :=
    (measurableSet_singleton (0 : ℝ≥0∞)).preimage
      ((Measure.measurable_coe hFmeas).comp hζ.toIsRandomMeasure.measurable)
  have hζ_prob : P' {ω : Ω' | ζ ω F = 0} = 1 := by
    have hzero : P' {ω : Ω' | ¬ ζ ω F = 0} = 0 := ae_iff.mp hBζ
    have hcompl : P' {ω : Ω' | ζ ω F = 0}ᶜ = 0 := by
      have hEq : {ω : Ω' | ζ ω F = 0}ᶜ = {ω : Ω' | ¬ ζ ω F = 0} := by
        ext ω
        simp
      rwa [hEq]
    exact (prob_compl_eq_zero_iff hζ_pred_meas).1 hcompl
  have hζ_real_one : P'.real {ω : Ω' | ζ ω F = 0} = 1 := by
    simp [Measure.real_def, hζ_prob]
  have hAlim1 : Tendsto (fun k : ℕ => P'.real {ω | ζ ω (A k) = 0}) atTop (𝓝 (1 : ℝ)) := by
    rwa [hζ_real_one] at hAlim
  have hge1 : (1 : ℝ) ≤ P''.real {ω : Ω'' | η ω F = 0} :=
    le_of_tendsto hAlim1 (Eventually.of_forall fun k => key_k k)
  have hreal_le1 : P''.real {ω : Ω'' | η ω F = 0} ≤ 1 := by
    rw [Measure.real_def]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := P'') (s := {ω : Ω'' | η ω F = 0}))
  have hreal_eq1 : P''.real {ω : Ω'' | η ω F = 0} = 1 := le_antisymm hreal_le1 hge1
  have hη_prob : P'' {ω : Ω'' | η ω F = 0} = 1 := by
    have hfin : P'' {ω : Ω'' | η ω F = 0} ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
    have h := MeasureTheory.ofReal_measureReal (μ := P'') (s := {ω : Ω'' | η ω F = 0}) hfin
    rw [hreal_eq1, ENNReal.ofReal_one] at h
    exact h.symm
  have hη_ae : ∀ᵐ ω ∂P'', η ω F = 0 := by
    have hcompl : P'' {ω : Ω'' | η ω F = 0}ᶜ = 0 :=
      (prob_compl_eq_zero_iff hηF_meas_pred).2 hη_prob
    have hzero : P'' {ω : Ω'' | ¬ η ω F = 0} = 0 := by
      have hEq : {ω : Ω'' | η ω F = 0}ᶜ = {ω : Ω'' | ¬ η ω F = 0} := by
        ext ω
        simp
      rwa [hEq] at hcompl
    exact ae_iff.mpr hzero
  exact hη_ae

end Convergence

end Kallenberg.Internal.VagueConvergence

