/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLift
public import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLevels
public import Kallenberg.Internal.OneDimensionalDiffusions.DensityChecks
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockVersion
public import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
public import Kallenberg.Martingale.Definitions

/-! # Auxiliary results: First singular encounter

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Clocks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

/-- On a path whose occupation density is continuous, if no point of the set `S_ν` is reached before
the time `s`, then the clock `A_s = ∫ L_s^y ν(dy)` is finite at `s`: the range up to `s` is compact
and avoids the closed set `S_ν`, so it is covered by finitely many open intervals of finite
`ν`-mass, on which the density is bounded. -/
theorem SingularDebut.before (ν : Measure ℝ) {w : ContinuousPath ℝ} (hw : LocalTime.IsOccGood w)
    {s : ℝ≥0} (hs : ∀ t ≤ s, w.1 t ∉ ν.singularitySet) :
    levelClock ν Internal.LocalTime.occDensity s w < ∞ := by
  classical
  obtain ⟨hS, -⟩ := mem_singularitySet_iff_and_isClosed ν
  have hKcompact : IsCompact (w.1 '' Set.Iic s) := by
    rw [← show Set.Icc (0 : ℝ≥0) s = Set.Iic s by ext u; simp]
    exact isCompact_Icc.image w.2
  have hKsub : w.1 '' Set.Iic s ⊆ ν.singularitySetᶜ := by
    rintro x ⟨t, ht, rfl⟩
    exact hs t ht
  have hchoice (x : ℝ) (hx : x ∈ w.1 '' Set.Iic s) :
      ∃ ε : ℝ, 0 < ε ∧ ν (Set.Ioo (x - ε) (x + ε)) < ∞ := by
    have hxs : x ∉ ν.singularitySet := hKsub hx
    have hnot : ¬ ∀ ε : ℝ, 0 < ε → ν (Set.Ioo (x - ε) (x + ε)) = ∞ := fun h => hxs ((hS x).2 h)
    push Not at hnot
    obtain ⟨ε, hε, hne⟩ := hnot
    exact ⟨ε, hε, lt_top_iff_ne_top.2 hne⟩
  have hchoiceAll : ∀ x : ℝ, ∃ ε : ℝ, 0 < ε ∧
      (x ∈ w.1 '' Set.Iic s → ν (Set.Ioo (x - ε) (x + ε)) < ∞) := by
    intro x
    by_cases hx : x ∈ w.1 '' Set.Iic s
    · obtain ⟨ε, hε, hf⟩ := hchoice x hx
      exact ⟨ε, hε, fun _ => hf⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  let εf : ℝ → ℝ := fun x => Classical.choose (hchoiceAll x)
  have hεf_pos (x : ℝ) : 0 < εf x := (Classical.choose_spec (hchoiceAll x)).1
  have hεf_fin (x : ℝ) (hx : x ∈ w.1 '' Set.Iic s) :
      ν (Set.Ioo (x - εf x) (x + εf x)) < ∞ :=
    (Classical.choose_spec (hchoiceAll x)).2 hx
  let U : ℝ → Set ℝ := fun x => Set.Ioo (x - εf x) (x + εf x)
  have hU_nhds (x : ℝ) (hx : x ∈ w.1 '' Set.Iic s) : U x ∈ 𝓝 x := by
    refine isOpen_Ioo.mem_nhds ⟨?_, ?_⟩ <;> linarith [hεf_pos x]
  obtain ⟨t, ht_sub, ht_cover⟩ := hKcompact.elim_nhds_subcover U (fun x hx => hU_nhds x hx)
  have hUfin : ∀ x ∈ t, ν (U x) < ∞ := fun x hx => hεf_fin x (ht_sub x hx)
  have hUnion_meas : MeasurableSet (⋃ x ∈ t, U x) :=
    t.finite_toSet.measurableSet_biUnion fun x _ => isOpen_Ioo.measurableSet
  obtain ⟨M, hM⟩ := Internal.LocalTime.exists_bound_occDensity hw s
  have hMnn : 0 ≤ M := le_trans (Internal.LocalTime.occDensity_nonneg (w.1 0) s w) (hM (w.1 0) s le_rfl)
  have hzero : ∀ y, y ∉ ⋃ x ∈ t, U x → ENNReal.ofReal (Internal.LocalTime.occDensity y s w) = 0 := by
    intro y hy
    rw [Internal.LocalTime.occDensity_eq_zero_of_not_mem_image hw (fun hyK => hy (ht_cover hyK))]
    simp
  have hmain : levelClock ν Internal.LocalTime.occDensity s w
      ≤ ENNReal.ofReal M * ν (⋃ x ∈ t, U x) := by
    rw [levelClock]
    calc ∫⁻ y, ENNReal.ofReal (Internal.LocalTime.occDensity y s w) ∂ν
        = ∫⁻ y in (⋃ x ∈ t, U x), ENNReal.ofReal (Internal.LocalTime.occDensity y s w) ∂ν := by
          rw [← lintegral_indicator hUnion_meas]
          exact lintegral_congr fun y => by
            by_cases hy : y ∈ ⋃ x ∈ t, U x
            · rw [Set.indicator_of_mem hy]
            · rw [Set.indicator_of_notMem hy, hzero y hy]
      _ ≤ ∫⁻ y in (⋃ x ∈ t, U x), ENNReal.ofReal M ∂ν := by
          rw [← lintegral_indicator hUnion_meas, ← lintegral_indicator hUnion_meas]
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ ⋃ x ∈ t, U x
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
            exact ENNReal.ofReal_le_ofReal (hM y s le_rfl)
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      _ = ENNReal.ofReal M * ν (⋃ x ∈ t, U x) := setLIntegral_const _ _
  have hfin : ENNReal.ofReal M * ν (⋃ x ∈ t, U x) < ∞ := by
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    refine lt_of_le_of_lt (measure_biUnion_finset_le t U) ?_
    exact (WithTop.sum_lt_top (s := t) (f := fun x => ν (U x))).2 fun x hx => hUfin x hx
  exact lt_of_le_of_lt hmain hfin

/-- A positive real number has an inverse of the form `(n + 1)⁻¹` below it. -/
private lemma exists_inv_nat_succ_le (r : ℝ≥0) (hr : 0 < r) :
    ∃ n : ℕ, (((n : ℝ≥0) + 1))⁻¹ ≤ r := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (r : ℝ) by exact_mod_cast hr)
  refine ⟨n, ?_⟩
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [one_div] at hn
  exact le_of_lt hn

/-- Near a point of the singular set `S_ν`, the clock `A_s = ∫ L_s^y ν(dy)` of a Brownian motion is
infinite at every positive time: the occupation density at the starting point is positive and
continuous, so it is bounded below on a neighbourhood of the starting point, a neighbourhood of
infinite `ν`-mass. -/
private lemma ae_levelClock_eq_top_of_mem_singularitySet {W : Kernel ℝ (ContinuousPath ℝ)}
    (hW : IsRealBrownianFamily W) (ν : Measure ℝ) {ξ : ℝ} (hξ : ξ ∈ ν.singularitySet) :
    ∀ᵐ u ∂W ξ, ∀ t : ℝ≥0, 0 < t → levelClock ν Internal.LocalTime.occDensity t u = ∞ := by
  obtain ⟨hS, -⟩ := mem_singularitySet_iff_and_isClosed ν
  filter_upwards [Internal.LocalTime.ae_isOccGood hW ξ, BrownianLevels.start hW ξ] with u hgood hstart
  intro t ht
  have hpos : 0 < Internal.LocalTime.occDensity ξ t u := hstart.1 t ht
  have hcont : Continuous fun y : ℝ => Internal.LocalTime.occDensity y t u :=
    Internal.LocalTime.continuous_occDensity_spatial hgood t
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hcont.continuousAt
    (Internal.LocalTime.occDensity ξ t u / 2) (by linarith)
  set c : ℝ := Internal.LocalTime.occDensity ξ t u / 2 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  have hVsub : Set.Ioo (ξ - δ) (ξ + δ) ⊆ {y : ℝ | c ≤ Internal.LocalTime.occDensity y t u} := by
    intro y hy
    have hdy : dist y ξ < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hdb := hδb hdy
    rw [Real.dist_eq, abs_sub_lt_iff] at hdb
    simp only [Set.mem_ofPred_eq, hc]
    linarith [hdb.2]
  have hνV : ν (Set.Ioo (ξ - δ) (ξ + δ)) = ∞ := (hS ξ).1 hξ δ hδ
  have hVmeas : MeasurableSet (Set.Ioo (ξ - δ) (ξ + δ)) := isOpen_Ioo.measurableSet
  have hstep : ENNReal.ofReal c * ν (Set.Ioo (ξ - δ) (ξ + δ)) ≤ levelClock ν Internal.LocalTime.occDensity t u := by
    rw [levelClock]
    calc ENNReal.ofReal c * ν (Set.Ioo (ξ - δ) (ξ + δ))
        = ∫⁻ y in Set.Ioo (ξ - δ) (ξ + δ), ENNReal.ofReal c ∂ν := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in Set.Ioo (ξ - δ) (ξ + δ), ENNReal.ofReal (Internal.LocalTime.occDensity y t u) ∂ν := by
          rw [← lintegral_indicator hVmeas, ← lintegral_indicator hVmeas]
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Set.Ioo (ξ - δ) (ξ + δ)
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
            exact ENNReal.ofReal_le_ofReal (hVsub hy)
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      _ ≤ ∫⁻ y, ENNReal.ofReal (Internal.LocalTime.occDensity y t u) ∂ν := by
          simpa using lintegral_mono_set (Set.subset_univ (Set.Ioo (ξ - δ) (ξ + δ)))
  have htop : ENNReal.ofReal c * ν (Set.Ioo (ξ - δ) (ξ + δ)) = ∞ := by
    rw [hνV, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hcpos)]
  exact le_antisymm le_top (htop ▸ hstep)

/-- For a Brownian family `W`, under `W x` almost surely, the clock `A_t = ∫ L_t^y ν(dy)` is
infinite at every time `t` after the first time when the path is in the singular set `S_ν`. -/
private lemma SingularDebut.afterHit_debut {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W)
    (ν : Measure ℝ) (x : ℝ) :
    ∀ᵐ w ∂W x, ∀ t : ℝ≥0,
      debut {p : ℝ≥0 × ContinuousPath ℝ | p.2.1 p.1 ∈ ν.singularitySet} w < (t : WithTop ℝ≥0) →
      levelClock ν Internal.LocalTime.occDensity t w = ∞ := by
  classical
  obtain ⟨hS, hSclosed⟩ := mem_singularitySet_iff_and_isClosed ν
  let A : Set (ℝ≥0 × ContinuousPath ℝ) := {p | p.2.1 p.1 ∈ ν.singularitySet}
  let τ : ContinuousPath ℝ → WithTop ℝ≥0 := debut A
  have hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ := HitEvents.stop hSclosed
  let F : Set (ContinuousPath ℝ) := {w | τ w ≠ ⊤}
  have hF : MeasurableSet[hτ.ambientSpace] F :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton ⊤).compl
  have hFm : MeasurableSet F := hF.1
  have hhit (w : ContinuousPath ℝ) (hw : w ∈ F) : w.1 ((τ w).untopD 0) ∈ ν.singularitySet := by
    have hScls : IsClosed {t : ℝ≥0 | (t, w) ∈ A} := by
      have heq : {t : ℝ≥0 | (t, w) ∈ A} = (fun t : ℝ≥0 => w.1 t) ⁻¹' ν.singularitySet := by
        ext t; simp [A]
      rw [heq]
      exact hSclosed.preimage w.2
    have hne : ({t : ℝ≥0 | (t, w) ∈ A}).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      exact hw (by rw [show τ w = debut A w from rfl, debut, hemp, Set.image_empty, sInf_empty])
    have hbdd : BddBelow {t : ℝ≥0 | (t, w) ∈ A} := ⟨0, fun t _ => by positivity⟩
    have hmem := hScls.csInf_mem hne hbdd
    have hτeq : τ w = ((sInf {t : ℝ≥0 | (t, w) ∈ A} : ℝ≥0) : WithTop ℝ≥0) := by
      rw [show τ w = debut A w from rfl, debut]
      exact (WithTop.coe_sInf' hne hbdd).symm
    have hval : (τ w).untopD 0 = sInf {t : ℝ≥0 | (t, w) ∈ A} := by
      rw [hτeq, WithTop.untopD_coe]
    rw [hval]
    exact (show (sInf {t : ℝ≥0 | (t, w) ∈ A}, w) ∈ A from hmem)
  let G : Set (ContinuousPath ℝ) :=
    {u | ∀ n : ℕ, ClockVersion.read ν (((n : ℝ≥0) + 1))⁻¹ u = ∞}
  have hG : MeasurableSet G := by
    rw [show G = ⋂ n : ℕ, {u : ContinuousPath ℝ | ClockVersion.read ν (((n : ℝ≥0) + 1))⁻¹ u = ∞} by
      ext u; simp [G]]
    exact MeasurableSet.iInter fun n => by
      have hm : Measurable (ClockVersion.read ν (((n : ℝ≥0) + 1))⁻¹) :=
        Measurable.mono ((ClockVersion.adapted ν) (((n : ℝ≥0) + 1))⁻¹)
          ((Filtration.pathRightCont Continuous).le _) le_rfl
      simpa [Set.preimage, Set.mem_singleton_iff] using hm (measurableSet_singleton (∞ : ℝ≥0∞))
  have hGy : ∀ ξ ∈ ν.singularitySet, W ξ G = 1 := by
    intro ξ hξ
    have hmem : ∀ᵐ u ∂W ξ, u ∈ G := by
      show ∀ᵐ u ∂W ξ, ∀ n : ℕ, ClockVersion.read ν (((n : ℝ≥0) + 1))⁻¹ u = ∞
      rw [ae_all_iff]
      intro n
      filter_upwards [ae_levelClock_eq_top_of_mem_singularitySet hW ν hξ, Internal.LocalTime.ae_isOccGood hW ξ]
        with u hu hgood
      rw [ClockVersion.correct ν hgood (((n : ℝ≥0) + 1))⁻¹]
      exact hu _ (by positivity)
    have hprob : IsProbabilityMeasure (W ξ) := (hW ξ).isGaussianProcess.isProbabilityMeasure
    have hcompl : W ξ Gᶜ = 0 := MeasureTheory.ae_iff.1 hmem
    have h2 : W ξ Set.univ - W ξ G = 0 := by
      rw [← measure_compl hG (measure_ne_top (W ξ) G)]
      exact hcompl
    rw [measure_univ] at h2
    exact le_antisymm (by rw [← measure_univ (μ := W ξ)]; exact measure_mono (Set.subset_univ G))
      (tsub_eq_zero_iff_le.1 h2)
  have hGc : ∀ ξ ∈ ν.singularitySet, W ξ Gᶜ = 0 := by
    intro ξ hξ
    have hprob : IsProbabilityMeasure (W ξ) := (hW ξ).isGaussianProcess.isProbabilityMeasure
    rw [measure_compl hG (measure_ne_top (W ξ) G), hGy ξ hξ, measure_univ, tsub_self]
  have hσ : Measurable fun w : ContinuousPath ℝ => (τ w).untopD 0 := hτ.measurable'.untopD 0
  have hTfam := Internal.LocalTime.isTranslationFamily_of_isRealBrownianFamily hW
  have htrans : ∀ᵐ w ∂W x, w ∈ F → w.shift ((τ w).untopD 0) ∈ G := by
    have hint : ∫⁻ w in F, Gᶜ.indicator 1 (w.shift ((τ w).untopD 0)) ∂W x = 0 := by
      rw [hTfam.setLIntegral_shift x hτ hF (fun _ h => h) (measurable_one.indicator hG.compl)]
      rw [setLIntegral_congr_fun (g := fun _ => 0) hFm fun w hw => ?_]
      · simp
      · rw [lintegral_indicator_one hG.compl]
        exact hGc _ (hhit w hw)
    have hm : Measurable fun w : ContinuousPath ℝ =>
        Gᶜ.indicator (1 : ContinuousPath ℝ → ℝ≥0∞) (w.shift ((τ w).untopD 0)) :=
      (measurable_one.indicator hG.compl).comp (Internal.LocalTime.measurable_continuousPath_shift hσ)
    filter_upwards [(ae_restrict_iff' hFm).1 ((lintegral_eq_zero_iff hm).1 hint)] with w hw hwF
    by_contra hn
    have h := hw hwF
    rw [Set.indicator_of_mem (show w.shift ((τ w).untopD 0) ∈ Gᶜ from hn)] at h
    exact one_ne_zero h
  filter_upwards [htrans, Internal.LocalTime.ae_isOccGood hW x] with w htw hgood
  intro t ht
  by_cases hFw : w ∈ F
  · have hGmem : w.shift ((τ w).untopD 0) ∈ G := htw hFw
    have hTlt : (τ w).untopD 0 < t :=
      (WithTop.untopD_lt_iff hFw).2 ht
    set T : ℝ≥0 := (τ w).untopD 0 with hTdef
    have hr : 0 < t - T := tsub_pos_of_lt hTlt
    have hgood' : LocalTime.IsOccGood (w.shift T) := Internal.LocalTime.isOccGood_shift hgood T
    have hshiftinf : levelClock ν Internal.LocalTime.occDensity (t - T) (w.shift T) = ∞ := by
      obtain ⟨n, hn⟩ := exists_inv_nat_succ_le (t - T) hr
      have hread : ClockVersion.read ν (((n : ℝ≥0) + 1))⁻¹ (w.shift T) = ∞ := hGmem n
      rw [ClockVersion.correct ν hgood' (((n : ℝ≥0) + 1))⁻¹] at hread
      refine le_antisymm le_top ?_
      calc (∞ : ℝ≥0∞) = levelClock ν Internal.LocalTime.occDensity (((n : ℝ≥0) + 1))⁻¹ (w.shift T) :=
            hread.symm
        _ ≤ levelClock ν Internal.LocalTime.occDensity (t - T) (w.shift T) := by
            refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
            exact Internal.LocalTime.occDensity_mono hgood' y hn
    have hTsum : T + (t - T) = t := add_tsub_cancel_of_le hTlt.le
    have hpt : ∀ y : ℝ, ENNReal.ofReal (Internal.LocalTime.occDensity y (t - T) (w.shift T))
        ≤ ENNReal.ofReal (Internal.LocalTime.occDensity y t w) := by
      intro y
      have hadd := Internal.LocalTime.occDensity_add hgood y T (t - T)
      rw [hTsum] at hadd
      rw [hadd]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (Internal.LocalTime.occDensity_nonneg y T w))
    have hge : (∞ : ℝ≥0∞) ≤ levelClock ν Internal.LocalTime.occDensity t w := by
      rw [← hshiftinf]
      calc levelClock ν Internal.LocalTime.occDensity (t - T) (w.shift T)
          = ∫⁻ y, ENNReal.ofReal (Internal.LocalTime.occDensity y (t - T) (w.shift T)) ∂ν := rfl
        _ ≤ ∫⁻ y, ENNReal.ofReal (Internal.LocalTime.occDensity y t w) ∂ν := lintegral_mono hpt
        _ = levelClock ν Internal.LocalTime.occDensity t w := rfl
    exact le_antisymm le_top hge
  · rw [show debut A w = ⊤ from not_not.1 hFw] at ht
    exact absurd ht not_top_lt

/-- For a Brownian family `W`, under `W x` almost surely, once the path has visited the singular set
`S_ν` at some time `s`, its clock `A_t = ∫ L_t^y ν(dy)` is infinite at every later time `t`. -/
theorem SingularDebut.afterHit {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W)
    (ν : Measure ℝ) (x : ℝ) :
    ∀ᵐ w ∂W x, ∀ s t : ℝ≥0, s < t → w.1 s ∈ ν.singularitySet →
      levelClock ν Internal.LocalTime.occDensity t w = ∞ := by
  filter_upwards [SingularDebut.afterHit_debut hW ν x] with w hw s t hst hs
  refine hw t (lt_of_le_of_lt ?_ (WithTop.coe_lt_coe.2 hst))
  exact sInf_le ⟨s, hs, rfl⟩

/-- For a Brownian family `W` and any initial law `μ`, almost surely under the mixture
`∫ W x μ(dx)`, once the path has visited the singular set `S_ν` at some time `s`, its clock
`A_t = ∫ L_t^y ν(dy)` is infinite at every later time `t`. -/
theorem SingularDebut.mixture {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W)
    (ν μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ w ∂μ.bind W, ∀ s t : ℝ≥0, s < t → w.1 s ∈ ν.singularitySet →
      levelClock ν Internal.LocalTime.occDensity t w = ∞ := by
  let τ : ContinuousPath ℝ → WithTop ℝ≥0 :=
    debut {p : ℝ≥0 × ContinuousPath ℝ | p.2.1 p.1 ∈ ν.singularitySet}
  have hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ :=
    HitEvents.stop (mem_singularitySet_iff_and_isClosed ν).2
  have hread (q : ℝ≥0) : Measurable (ClockVersion.read ν q) :=
    Measurable.mono (ClockVersion.adapted ν q) ((Filtration.pathRightCont Continuous).le _) le_rfl
  -- the exceptional event is measurable at each fixed time, so that its probability is the integral of those under `W x`
  have hrat : ∀ᵐ w ∂μ.bind W, ∀ q : ℚ, ¬ (τ w < (Real.toNNReal q : WithTop ℝ≥0) ∧
      ClockVersion.read ν (Real.toNNReal q) w ≠ ∞) := by
    refine ae_all_iff.2 fun q => ?_
    have hT : MeasurableSet {w : ContinuousPath ℝ | τ w < (Real.toNNReal q : WithTop ℝ≥0) ∧
        ClockVersion.read ν (Real.toNNReal q) w ≠ ∞} :=
      (hτ.measurable' measurableSet_Iio).inter (hread _ (measurableSet_singleton ∞).compl)
    rw [ae_iff]
    simp only [not_not]
    rw [Measure.bind_apply hT W.measurable.aemeasurable]
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [SingularDebut.afterHit_debut hW ν x, Internal.LocalTime.ae_isOccGood hW x] with w hw hgood
    rintro ⟨hlt, hne⟩
    exact hne ((ClockVersion.correct ν hgood _).trans (hw _ hlt))
  filter_upwards [hrat, BrownianLift.good hW μ] with w hw hgood s t hst hs
  obtain ⟨q, -, hsq, hqt⟩ := (NNReal.lt_iff_exists_rat_btwn s t).1 hst
  have hlt : τ w < (Real.toNNReal q : WithTop ℝ≥0) :=
    lt_of_le_of_lt (sInf_le ⟨s, hs, rfl⟩) (WithTop.coe_lt_coe.2 hsq)
  have htop : levelClock ν Internal.LocalTime.occDensity (Real.toNNReal q) w = ∞ := by
    rw [← ClockVersion.correct ν hgood]
    exact not_not.1 fun hne => hw q ⟨hlt, hne⟩
  refine top_le_iff.1 (htop.ge.trans ?_)
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (Internal.LocalTime.occDensity_mono hgood y hqt.le)

/-- [kallenberg2021], Lemma 33.2: let `B` be a Brownian motion with any initial law, with local time
`L`, and let `A_s = ∫ L_s^x ν(dx)` for any measure `ν` on `ℝ`. Then almost surely the first time
when `A = ∞` is the first time when `B` is in the singular set `S_ν`. Both are infima, in `[0, ∞]`;
the second is attained if it is finite, since `S_ν` is closed, the first need not be. -/
theorem ae_debut_levelClock_eq_top_eq_debut_singularitySet {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB₀ : Measurable (B 0)) (hB : IsBrownianReal (fun t ω ↦ B t ω - B 0 ω) P) (hind : IndepFun (B 0) (fun ω t ↦ B t ω - B 0 ω) P)
    {L : ℝ → ℝ≥0 → Ω → ℝ} (hL : IsContinuousOccupationDensity P B L) (ν : Measure ℝ) :
    ∀ᵐ ω ∂P, debut {q : ℝ≥0 × Ω | levelClock ν L q.1 q.2 = ∞} ω = debut {q : ℝ≥0 × Ω | B q.1 q.2 ∈ ν.singularitySet} ω := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨W, hW⟩ := Internal.LocalTime.exists_isRealBrownianFamily
  obtain ⟨Z, hZm, hZB, hZlaw⟩ := BrownianLift.lift hB₀ hB hind hW
  have hμ : IsProbabilityMeasure (P.map (B 0)) := (Measure.isProbabilityMeasure_map_iff hB₀.aemeasurable).2 hP
  have hgood : ∀ᵐ ω ∂P, LocalTime.IsOccGood (Z ω) :=
    ae_of_ae_map hZm.aemeasurable (hZlaw ▸ BrownianLift.good hW (P.map (B 0)))
  have hafter : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s < t → (Z ω).1 s ∈ ν.singularitySet →
      levelClock ν Internal.LocalTime.occDensity t (Z ω) = ∞ :=
    ae_of_ae_map hZm.aemeasurable (hZlaw ▸ SingularDebut.mixture hW ν (P.map (B 0)))
  filter_upwards [hZB, hgood, hafter, hL.ae_nonneg, hL.ae_continuous, hL.ae_map_eq_withDensity]
    with ω hZω hg ha hnn hcont hmap
  have hLeq (y : ℝ) (t : ℝ≥0) : Internal.LocalTime.occDensity y t (Z ω) = L y t ω := by
    refine Internal.LocalTime.occDensity_eq_of_isOccGood hcont hnn (fun s => ?_) y t
    rw [← hmap s, ← funext hZω]
    rfl
  have hclock (t : ℝ≥0) : levelClock ν L t ω = levelClock ν Internal.LocalTime.occDensity t (Z ω) :=
    lintegral_congr fun y => by rw [hLeq y t]
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨s, hs, rfl⟩
    refine le_of_not_gt fun hlt => ?_
    obtain ⟨c, hsc, hc⟩ := exists_between hlt
    lift c to ℝ≥0 using hc.ne_top
    refine hc.not_ge (sInf_le ⟨c, ?_, rfl⟩)
    exact (hclock c).trans (ha s c (WithTop.coe_lt_coe.1 hsc) ((hZω s).symm ▸ hs))
  · rintro _ ⟨s, hs, rfl⟩
    refine le_of_not_gt fun hlt => ?_
    refine (SingularDebut.before ν hg (s := s) fun t hts ht => ?_).ne ((hclock s).symm.trans hs)
    have hBt : B t ω ∈ ν.singularitySet := hZω t ▸ ht
    have hle : debut {q : ℝ≥0 × Ω | B q.1 q.2 ∈ ν.singularitySet} ω ≤ t := sInf_le ⟨t, hBt, rfl⟩
    exact hlt.not_ge (hle.trans (WithTop.coe_le_coe.2 hts))

end Kallenberg.Internal.OneDimensionalDiffusions
