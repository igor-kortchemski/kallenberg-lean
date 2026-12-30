/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.EntropyInformationBasics
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.Layercake

/-! # Auxiliary results: The maximal inequality for the conditional information

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InformationLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

/-- For `0 ≤ p ≤ 1`, the integral over `(0, ∞)` of `min (exp (-t)) p` is at most
`-p log p + p` in `[0, ∞]`. -/
private lemma lintegral_Ioi_min_exp_neg_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫⁻ t : ℝ in Set.Ioi 0, min (ENNReal.ofReal (Real.exp (-t))) (ENNReal.ofReal p) ≤
      ENNReal.ofReal (Real.negMulLog p + p) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp
  · simp [Real.negMulLog]
  let r₀ : ℝ := -Real.log p
  have hr₀ : 0 ≤ r₀ := by
    dsimp [r₀]
    exact neg_nonneg.mpr (Real.log_nonpos hp.le hp1)
  have hcover : Set.Ioc 0 r₀ ∪ Set.Ioi r₀ = Set.Ioi (0 : ℝ) := by
    have h := Set.Ioc_union_Ioi (a := (0 : ℝ)) (b := r₀) (c := r₀) (by simp [hr₀])
    simpa [min_eq_left hr₀] using h
  have hdisj : Disjoint (Set.Ioc 0 r₀) (Set.Ioi r₀) :=
    Set.disjoint_left.mpr fun x hx hx' => (not_lt_of_ge hx.2) hx'
  rw [← hcover, lintegral_union measurableSet_Ioi hdisj]
  have hleft :
      ∫⁻ t : ℝ in Set.Ioc 0 r₀, min (ENNReal.ofReal (Real.exp (-t))) (ENNReal.ofReal p) ≤
        ENNReal.ofReal (p * r₀) := by
    calc
      ∫⁻ t : ℝ in Set.Ioc 0 r₀, min (ENNReal.ofReal (Real.exp (-t))) (ENNReal.ofReal p)
          ≤ ∫⁻ _ : ℝ in Set.Ioc 0 r₀, ENNReal.ofReal p := by
        refine setLIntegral_mono measurable_const fun t _ => min_le_right _ _
      _ = ENNReal.ofReal p * volume (Set.Ioc 0 r₀) := setLIntegral_const _ _
      _ = ENNReal.ofReal p * ENNReal.ofReal r₀ := by rw [Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (p * r₀) := (ENNReal.ofReal_mul hp0).symm
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi r₀) volume := by
    simpa using exp_neg_integrableOn_Ioi r₀ (b := 1) zero_lt_one
  have hright :
      ∫⁻ t : ℝ in Set.Ioi r₀, min (ENNReal.ofReal (Real.exp (-t))) (ENNReal.ofReal p) ≤
        ENNReal.ofReal p := by
    calc
      ∫⁻ t : ℝ in Set.Ioi r₀, min (ENNReal.ofReal (Real.exp (-t))) (ENNReal.ofReal p)
          ≤ ∫⁻ t : ℝ in Set.Ioi r₀, ENNReal.ofReal (Real.exp (-t)) := by
        refine setLIntegral_mono (by fun_prop) fun t _ => min_le_left _ _
      _ = ENNReal.ofReal (∫ t : ℝ in Set.Ioi r₀, Real.exp (-t)) := by
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun t => (Real.exp_pos _).le)]
      _ = ENNReal.ofReal (Real.exp (-r₀)) := by rw [integral_exp_neg_Ioi]
      _ = ENNReal.ofReal p := by
        congr 1
        dsimp [r₀]
        rw [neg_neg, Real.exp_log hp]
  calc
    (∫⁻ t : ℝ in Set.Ioc 0 r₀, min (ENNReal.ofReal (Real.exp (-t))) (ENNReal.ofReal p)) +
        ∫⁻ t : ℝ in Set.Ioi r₀, min (ENNReal.ofReal (Real.exp (-t))) (ENNReal.ofReal p)
      ≤ ENNReal.ofReal (p * r₀) + ENNReal.ofReal p := add_le_add hleft hright
    _ = ENNReal.ofReal (p * r₀ + p) :=
      (ENNReal.ofReal_add (mul_nonneg hp0 hr₀) hp0).symm
    _ = ENNReal.ofReal (Real.negMulLog p + p) := by
      congr 1
      rw [Real.negMulLog_def]
      dsimp [r₀]
      ring

/-- A first-passage bound for the conditional probability of a single atom: the event that the
supremal conditional information exceeds `r` has probability at most `exp (-r)`. -/
private lemma measure_condInformation_gt_inter_le_exp
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {ξ : Ω → S} (hξ : Measurable ξ) (𝓕 : Filtration ℕ m) (j : S)
    {r : ℝ} (hr : 0 ≤ r) :
    P (ξ ⁻¹' {j} ∩
        {ω | ENNReal.ofReal r < ⨆ n, condInformation (𝓕 n) P ξ ω}) ≤
      ENNReal.ofReal (Real.exp (-r)) := by
  classical
  let B : Set Ω := ξ ⁻¹' {j}
  let A : ℕ → Set Ω := fun n => {ω | (P⟦B | 𝓕 n⟧) ω < Real.exp (-r)}
  let F : ℕ → Set Ω := disjointed A
  have hB : MeasurableSet B := hξ (measurableSet_singleton j)
  have hA_filt : ∀ n, MeasurableSet[𝓕 n] (A n) := by
    intro n
    exact (stronglyMeasurable_condExp (μ := P) (m := 𝓕 n)
      (f := B.indicator fun _ => (1 : ℝ))).measurableSet_lt stronglyMeasurable_const
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n => 𝓕.le n (A n) (hA_filt n)
  have hF_filt : ∀ n, MeasurableSet[𝓕 n] (F n) := by
    intro n
    change MeasurableSet[𝓕 n] (disjointed A n)
    rw [disjointed_eq_inter_compl]
    refine (hA_filt n).inter ?_
    refine MeasurableSet.iInter fun k => ?_
    refine MeasurableSet.iInter fun hk => ?_
    exact (𝓕.mono (le_of_lt hk) _ (hA_filt k)).compl
  have hF_meas : ∀ n, MeasurableSet (F n) := fun n => 𝓕.le n (F n) (hF_filt n)
  have hstep : ∀ n, P.real (B ∩ F n) ≤ Real.exp (-r) * P.real (F n) := by
    intro n
    have hf_int : Integrable (B.indicator fun _ => (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hB
    have hleft : (∫ x in F n, (P⟦B | 𝓕 n⟧) x ∂P) = P.real (B ∩ F n) := by
      rw [setIntegral_condExp (𝓕.le n) hf_int (hF_filt n), setIntegral_indicator hB]
      rw [setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    have hle : ∀ x ∈ F n, (P⟦B | 𝓕 n⟧) x ≤ Real.exp (-r) := by
      intro x hx
      exact le_of_lt (disjointed_subset A n hx)
    have hmono : (∫ x in F n, (P⟦B | 𝓕 n⟧) x ∂P) ≤
        ∫ x in F n, (fun _ : Ω => Real.exp (-r)) x ∂P :=
      setIntegral_mono_on (μ := P) (s := F n) (f := P⟦B | 𝓕 n⟧)
        (g := fun _ : Ω => Real.exp (-r)) integrable_condExp.integrableOn
        (integrable_const _).integrableOn (hF_meas n) hle
    calc
      P.real (B ∩ F n) = (∫ x in F n, (P⟦B | 𝓕 n⟧) x ∂P) := hleft.symm
      _ ≤ ∫ x in F n, (fun _ : Ω => Real.exp (-r)) x ∂P := hmono
      _ = Real.exp (-r) * P.real (F n) := by
        rw [setIntegral_const, smul_eq_mul]
        ring
  have hstep_enn : ∀ n, P (B ∩ F n) ≤ ENNReal.ofReal (Real.exp (-r)) * P (F n) := by
    intro n
    have hof : ∀ s : Set Ω, ENNReal.ofReal (P.real s) = P s := by
      intro s
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P s)]
    calc
      P (B ∩ F n) = ENNReal.ofReal (P.real (B ∩ F n)) := (hof _).symm
      _ ≤ ENNReal.ofReal (Real.exp (-r) * P.real (F n)) := ENNReal.ofReal_le_ofReal (hstep n)
      _ = ENNReal.ofReal (Real.exp (-r)) * ENNReal.ofReal (P.real (F n)) :=
        ENNReal.ofReal_mul (Real.exp_pos _).le
      _ = ENNReal.ofReal (Real.exp (-r)) * P (F n) := by rw [hof]
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => B ∩ F n) := by
    intro i j hij
    exact (disjoint_disjointed A hij).mono Set.inter_subset_right Set.inter_subset_right
  have hUnion : P (B ∩ ⋃ n, F n) = ∑' n, P (B ∩ F n) := by
    rw [Set.inter_iUnion]
    exact measure_iUnion hdisj fun n => hB.inter (hF_meas n)
  have hsum_le : ∑' n, P (B ∩ F n) ≤ ENNReal.ofReal (Real.exp (-r)) := by
    calc
      ∑' n, P (B ∩ F n)
          ≤ ∑' n, ENNReal.ofReal (Real.exp (-r)) * P (F n) :=
        ENNReal.tsum_le_tsum hstep_enn
      _ = ENNReal.ofReal (Real.exp (-r)) * ∑' n, P (F n) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (Real.exp (-r)) * P (⋃ n, F n) := by
        rw [measure_iUnion (disjoint_disjointed A) hF_meas]
      _ = ENNReal.ofReal (Real.exp (-r)) * P (⋃ n, A n) := by rw [iUnion_disjointed]
      _ ≤ ENNReal.ofReal (Real.exp (-r)) * 1 := by
        have hprob : P (⋃ n, A n) ≤ 1 := by
          calc
            P (⋃ n, A n) ≤ P Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        exact mul_le_mul_of_nonneg_left hprob (by positivity)
      _ = ENNReal.ofReal (Real.exp (-r)) := mul_one _
  have htail_subset :
      B ∩ {ω | ENNReal.ofReal r < ⨆ n, condInformation (𝓕 n) P ξ ω} ⊆
        B ∩ ⋃ n, A n := by
    intro ω ⟨hBω, hgt⟩
    refine ⟨hBω, ?_⟩
    have hj : ξ ω = j := by simpa [B] using hBω
    have hgt' : ENNReal.ofReal r <
        ⨆ n, condInformation (𝓕 n) P ξ ω := by simpa using hgt
    rcases lt_iSup_iff.mp hgt' with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hn' : ENNReal.ofReal r < ENNReal.negLog ((P⟦B | 𝓕 n⟧) ω) := by
      simpa [condInformation, B, hj] using hn
    exact (ofReal_lt_negLog_iff hr).mp hn'
  calc
    P (B ∩ {ω | ENNReal.ofReal r < ⨆ n, condInformation (𝓕 n) P ξ ω})
        ≤ P (B ∩ ⋃ n, A n) := measure_mono htail_subset
    _ = P (B ∩ ⋃ n, F n) := by rw [iUnion_disjointed]
    _ = ∑' n, P (B ∩ F n) := hUnion
    _ ≤ ENNReal.ofReal (Real.exp (-r)) := hsum_le

/-- For a fixed atom `{ξ = j}`, the supremal conditional information is almost surely finite. -/
private lemma measure_iSup_condInformation_eq_top_inter_singleton_eq_zero
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {ξ : Ω → S} (hξ : Measurable ξ) (𝓕 : Filtration ℕ m) (j : S) :
    P (ξ ⁻¹' {j} ∩
        {ω | (⨆ n, condInformation (𝓕 n) P ξ ω) = ∞}) = 0 := by
  let N : Set Ω := ξ ⁻¹' {j} ∩ {ω | (⨆ n, condInformation (𝓕 n) P ξ ω) = ∞}
  have hN_le : ∀ n : ℕ,
      P N ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
    intro n
    have hsub : N ⊆ ξ ⁻¹' {j} ∩
        {ω | ENNReal.ofReal (n : ℝ) < ⨆ k, condInformation (𝓕 k) P ξ ω} := by
      intro ω ⟨hBω, htop⟩
      refine ⟨hBω, ?_⟩
      change ENNReal.ofReal (n : ℝ) < ⨆ k, condInformation (𝓕 k) P ξ ω
      have htop' : (⨆ k, condInformation (𝓕 k) P ξ ω) = ∞ := by simpa using htop
      rw [htop']
      exact ENNReal.ofReal_lt_top
    calc
      P N ≤ P (ξ ⁻¹' {j} ∩
          {ω | ENNReal.ofReal (n : ℝ) < ⨆ k, condInformation (𝓕 k) P ξ ω}) :=
        measure_mono hsub
      _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) :=
        measure_condInformation_gt_inter_le_exp (P := P) hξ 𝓕 j (Nat.cast_nonneg n)
  have hrealN : ∀ n : ℕ, P.real N ≤ Real.exp (-(n : ℝ)) := by
    intro n
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN_le n)
    simpa [measureReal_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  have htend : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hle0 : P.real N ≤ 0 := by
    have hneg_tend : Tendsto (fun n : ℕ => -Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
      simpa using htend.neg
    have hneg_le : ∀ᶠ n : ℕ in atTop, -Real.exp (-(n : ℝ)) ≤ -P.real N :=
      Eventually.of_forall fun n => neg_le_neg (hrealN n)
    have h0 : (0 : ℝ) ≤ -P.real N := le_of_tendsto hneg_tend hneg_le
    linarith
  have hrealN0 : P.real N = 0 := le_antisymm hle0 measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top P N)).mp hrealN0

/-- The integral of the supremal conditional information over a single atom `{ξ = j}` is bounded
by `-p_j log p_j + p_j`, where `p_j = P {ξ = j}`. -/
private lemma lintegral_iSup_condInformation_inter_singleton_le
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {ξ : Ω → S} (hξ : Measurable ξ) (𝓕 : Filtration ℕ m) (j : S) :
    ∫⁻ ω in ξ ⁻¹' {j}, (⨆ n, condInformation (𝓕 n) P ξ ω) ∂P ≤
      ENNReal.ofReal (Real.negMulLog (P.real (ξ ⁻¹' {j})) + P.real (ξ ⁻¹' {j})) := by
  classical
  let B : Set Ω := ξ ⁻¹' {j}
  let η : Ω → ℝ≥0∞ := fun ω => ⨆ n, condInformation (𝓕 n) P ξ ω
  let μ : Measure Ω := P.restrict B
  let f : Ω → ℝ := fun ω => (η ω).toReal
  have hB : MeasurableSet B := hξ (measurableSet_singleton j)
  have hη_meas : Measurable η :=
    Measurable.iSup fun n => measurable_condInformation (𝓕 n) hξ
  have hf_meas : Measurable f := hη_meas.ennreal_toReal
  have hN_null := measure_iSup_condInformation_eq_top_inter_singleton_eq_zero (P := P) hξ 𝓕 j
  have hNμ : μ {ω | η ω = ∞} = 0 := by
    change (P.restrict B) {ω | η ω = ∞} = 0
    rw [Measure.restrict_apply' hB]
    change P ({ω | (⨆ n, condInformation (𝓕 n) P ξ ω) = ∞} ∩ ξ ⁻¹' {j}) = 0
    rw [Set.inter_comm]
    exact hN_null
  have hEq_ae : η =ᵐ[μ] fun ω => ENNReal.ofReal (f ω) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNμ] with ω hω
    have hne : η ω ≠ ∞ := by simpa using hω
    exact (ENNReal.ofReal_toReal hne).symm
  have hp1 : P.real B ≤ 1 := by
    calc
      P.real B ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _) (by simp)
      _ = 1 := by simp [measureReal_def]
  have hlayer := lintegral_eq_lintegral_meas_lt (μ := μ) (f := f)
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hf_meas.aemeasurable
  calc
    ∫⁻ ω in B, η ω ∂P = ∫⁻ ω, η ω ∂μ := rfl
    _ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ := lintegral_congr_ae hEq_ae
    _ = ∫⁻ t : ℝ in Set.Ioi 0, μ {ω | t < f ω} := hlayer
    _ ≤ ∫⁻ t : ℝ in Set.Ioi 0,
          min (ENNReal.ofReal (Real.exp (-t))) (ENNReal.ofReal (P.real B)) := by
      refine setLIntegral_mono (by fun_prop) ?_
      intro t ht
      change (P.restrict B) {ω | t < f ω} ≤ _
      rw [Measure.restrict_apply' hB]
      calc
        P ({ω | t < f ω} ∩ B) = P (B ∩ {ω | t < f ω}) := by rw [Set.inter_comm]
        _ ≤ P (B ∩ {ω | ENNReal.ofReal t < η ω}) := by
          refine measure_mono ?_
          intro ω ⟨hBω, htf⟩
          refine ⟨hBω, ?_⟩
          have hfpos : 0 < f ω := lt_trans ht htf
          by_cases htop : η ω = ∞
          · have hfzero : f ω = 0 := by simp [f, htop]
            linarith
          · change ENNReal.ofReal t < η ω
            rw [← ENNReal.ofReal_toReal htop]
            exact (ENNReal.ofReal_lt_ofReal_iff hfpos).mpr htf
        _ ≤ min (ENNReal.ofReal (Real.exp (-t))) (ENNReal.ofReal (P.real B)) := by
          refine le_min ?_ ?_
          · have h := measure_condInformation_gt_inter_le_exp (P := P) hξ 𝓕 j (le_of_lt ht)
            simpa [B, η] using h
          · have hle : P (B ∩ {ω | ENNReal.ofReal t < η ω}) ≤ P B :=
              measure_mono Set.inter_subset_left
            have hPB : P B = ENNReal.ofReal (P.real B) := by
              rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P B)]
            rwa [hPB] at hle
    _ ≤ ENNReal.ofReal (Real.negMulLog (P.real B) + P.real B) :=
      lintegral_Ioi_min_exp_neg_le measureReal_nonneg hp1

/-- [kallenberg2021], Lemma 25.30 (Chung, Neveu): `E sup_n I(ξ | 𝓕_n) ≤ H(ξ) + 1`, for a
random element `ξ` of a countable space and a filtration `(𝓕_n)` in discrete time. Both sides may
be infinite. -/
theorem lintegral_iSup_condInformation_le_entropy_add_one
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {ξ : Ω → S} (hξ : Measurable ξ) (𝓕 : Filtration ℕ m) :
    ∫⁻ ω, ⨆ n, condInformation (𝓕 n) P ξ ω ∂P ≤ entropy P ξ + 1 := by
  classical
  let η : Ω → ℝ≥0∞ := fun ω => ⨆ n, condInformation (𝓕 n) P ξ ω
  have hB_meas : ∀ j : S, MeasurableSet (ξ ⁻¹' {j}) := fun j =>
    hξ (measurableSet_singleton j)
  have hdisj : Pairwise (Function.onFun Disjoint fun j : S => ξ ⁻¹' {j}) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro ω hmi hmj
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmi hmj
    exact hij (hmi.symm.trans hmj)
  have hunion : ⋃ j : S, ξ ⁻¹' {j} = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    exact ⟨ξ ω, rfl⟩
  have hsum_integral :
      ∫⁻ ω, η ω ∂P = ∑' j : S, ∫⁻ ω in ξ ⁻¹' {j}, η ω ∂P := by
    have h := lintegral_iUnion (μ := P) (s := fun j : S => ξ ⁻¹' {j}) hB_meas hdisj η
    rw [hunion] at h
    simpa using h
  have hbound : ∀ j : S,
      ∫⁻ ω in ξ ⁻¹' {j}, η ω ∂P ≤
        ENNReal.ofReal (Real.negMulLog (P.real (ξ ⁻¹' {j})) + P.real (ξ ⁻¹' {j})) := by
    intro j
    simpa [η] using lintegral_iSup_condInformation_inter_singleton_le (P := P) hξ 𝓕 j
  have htsum_le :
      ∑' j : S, ∫⁻ ω in ξ ⁻¹' {j}, η ω ∂P ≤
        ∑' j : S, ENNReal.ofReal
          (Real.negMulLog (P.real (ξ ⁻¹' {j})) + P.real (ξ ⁻¹' {j})) :=
    ENNReal.tsum_le_tsum hbound
  have hreal_bounds : ∀ j : S,
      0 ≤ P.real (ξ ⁻¹' {j}) ∧ P.real (ξ ⁻¹' {j}) ≤ 1 := by
    intro j
    refine ⟨measureReal_nonneg, ?_⟩
    calc
      P.real (ξ ⁻¹' {j}) ≤ P.real Set.univ :=
        measureReal_mono (Set.subset_univ _) (by simp)
      _ = 1 := by simp [measureReal_def]
  have hterm : ∀ j : S,
      ENNReal.ofReal (Real.negMulLog (P.real (ξ ⁻¹' {j})) + P.real (ξ ⁻¹' {j})) =
        ENNReal.ofReal (Real.negMulLog (P.real (ξ ⁻¹' {j}))) +
          ENNReal.ofReal (P.real (ξ ⁻¹' {j})) := by
    intro j
    rcases hreal_bounds j with ⟨hp0, hp1⟩
    exact ENNReal.ofReal_add (Real.negMulLog_nonneg hp0 hp1) hp0
  have hsum_prob : ∑' j : S, ENNReal.ofReal (P.real (ξ ⁻¹' {j})) = 1 := by
    have hof : ∀ j : S,
        ENNReal.ofReal (P.real (ξ ⁻¹' {j})) = P (ξ ⁻¹' {j}) := by
      intro j
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    simp_rw [hof]
    rw [← measure_iUnion hdisj hB_meas, hunion, measure_univ]
  calc
    ∫⁻ ω, ⨆ n, condInformation (𝓕 n) P ξ ω ∂P = ∫⁻ ω, η ω ∂P := rfl
    _ = ∑' j : S, ∫⁻ ω in ξ ⁻¹' {j}, η ω ∂P := hsum_integral
    _ ≤ ∑' j : S, ENNReal.ofReal
          (Real.negMulLog (P.real (ξ ⁻¹' {j})) + P.real (ξ ⁻¹' {j})) := htsum_le
    _ = ∑' j : S, (ENNReal.ofReal (Real.negMulLog (P.real (ξ ⁻¹' {j}))) +
          ENNReal.ofReal (P.real (ξ ⁻¹' {j}))) := by simp_rw [hterm]
    _ = (∑' j : S, ENNReal.ofReal (Real.negMulLog (P.real (ξ ⁻¹' {j})))) +
          ∑' j : S, ENNReal.ofReal (P.real (ξ ⁻¹' {j})) := ENNReal.tsum_add
    _ = entropy P ξ + 1 := by
      rw [← entropy_eq_tsum_negMulLog hξ, hsum_prob]

end Kallenberg.Internal.ErgodicTheory
