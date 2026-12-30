/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.MarkedCompensators
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.ConditionalLawChecks
public import Kallenberg.Internal.BrownianCalculus.IsonormalTerminalValues
public import Kallenberg.Internal.BrownianCalculus.TerminalIntegralsCompensators
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Compensator.JumpDecomposition
public import Kallenberg.Compensator.RandomMeasures
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Mathlib.MeasureTheory.Constructions.Projective
public import Kallenberg.Internal.Compensator.NormInequality
public import Kallenberg.Internal.BrownianCalculus.Compensator

/-! # Auxiliary results: conditional Gauss and Poisson reduction

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Reduction`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.PointProcesses

/-! ### The pathwise identity -/

section Laplace

variable {Ω K : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] [MeasurableSpace K] [StandardBorelSpace K] [Bornology K] [LocalizedSpace K]
  {ξ ξ' : Ω → Measure (ℝ≥0 × K)}

/-- A point measure with at most one point at each time is a sum of unit masses at distinct times.
-/
private lemma exists_sum_dirac_injective {μ : Measure (ℝ≥0 × K)} (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure)
    (hle : ∀ s, μ ({s} ×ˢ Set.univ) ≤ 1) : ∃ (ι : Type) (_ : Countable ι) (z : ι → ℝ≥0 × K),
      Function.Injective (fun i ↦ (z i).1) ∧ μ = Measure.sum fun i ↦ Measure.dirac (z i) := by
  classical
  obtain ⟨ι, hι, z, hz⟩ := exists_sum_dirac_of_isPointMeasure hbf hpt
  refine ⟨ι, hι, z, fun i j hij ↦ ?_, hz.symm⟩
  by_contra hne
  have hA : MeasurableSet ({(z i).1} ×ˢ Set.univ : Set (ℝ≥0 × K)) := (measurableSet_singleton _).prod MeasurableSet.univ
  have h2 : (2 : ℝ≥0∞) ≤ μ ({(z i).1} ×ˢ Set.univ) := by
    rw [← hz, Measure.sum_apply _ hA]
    refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum {i, j})
    have hij' : (z j).1 = (z i).1 := hij.symm
    rw [Finset.sum_pair hne, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA,
      Set.indicator_of_mem (show z i ∈ ({(z i).1} ×ˢ Set.univ : Set (ℝ≥0 × K)) from ⟨rfl, trivial⟩),
      Set.indicator_of_mem (show z j ∈ ({(z i).1} ×ˢ Set.univ : Set (ℝ≥0 × K)) from ⟨hij', trivial⟩)]
    norm_num
  exact absurd (h2.trans (hle _)) (by norm_num)

/-- The exponential formula: with `G = 1 - e^{-F}`, if `∫ G dξ'` is bounded, then
`E H exp (- ∫ F dξ) exp (∫ G dξ') = E H` for every `𝓕 0`-measurable `H` with values in `[0, 1]`. -/
private lemma lintegral_mul_expNegENN_mul_expENN (h𝓕 : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ξ')
    (hpt : ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure) (hle : ∀ᵐ ω ∂P, ∀ s, ξ ω ({s} ×ˢ Set.univ) ≤ 1)
    (h0 : ∀ᵐ ω ∂P, ∀ t, ξ' ω ({t} ×ˢ Set.univ) = 0) {F : ℝ≥0 → Ω → K → ℝ≥0∞} (hF : IsPredictableOnMarks 𝓕 F)
    {H : Ω → ℝ≥0∞} (hH : Measurable[𝓕 0] H) (hH1 : ∀ ω, H ω ≤ 1) {n : ℝ≥0∞} (hntop : n ≠ ∞)
    (hn : ∀ᵐ ω ∂P, ∫⁻ p, ENNReal.oneSubExpNeg (F p.1 ω p.2) ∂ξ' ω ≤ n) :
    ∫⁻ ω, H ω * (expNegENN (∫⁻ p, F p.1 ω p.2 ∂ξ ω) * expENN (∫⁻ p, ENNReal.oneSubExpNeg (F p.1 ω p.2) ∂ξ' ω)) ∂P =
      ∫⁻ ω, H ω ∂P := by
  have had := Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hc
  have hpred := Kallenberg.Internal.Discounted.isPredictableMeasure_of_isCompensatorMeasure hc
  let G : ℝ≥0 → Ω → K → ℝ≥0∞ := fun s ω x ↦ ENNReal.oneSubExpNeg (F s ω x)
  have hG : IsPredictableOnMarks 𝓕 G := measurable_oneSubExpNeg.comp hF
  let W0 : ℝ≥0 → Ω → K → ℝ≥0∞ := fun s ω x ↦ expNegENN (∫⁻ q in {q : ℝ≥0 × K | q.1 < s}, F q.1 ω q.2 ∂ξ ω) *
    expENN (∫⁻ q in {q : ℝ≥0 × K | q.1 ≤ s}, G q.1 ω q.2 ∂ξ' ω) * G s ω x
  let W : ℝ≥0 → Ω → K → ℝ≥0∞ := fun s ω x ↦ H ω * W0 s ω x
  have hW : IsPredictableOnMarks 𝓕 W := by
    have h1 : IsPredictableOnMarks (S := K) 𝓕 fun s ω _ ↦ expNegENN (∫⁻ q in {q : ℝ≥0 × K | q.1 < s}, F q.1 ω q.2 ∂ξ ω) :=
      isPredictableOnMarks_of_measurable
        (continuous_expNegENN.measurable.comp (measurable_predictable_setLIntegral_lt hc.source had hF))
    have h2 : IsPredictableOnMarks (S := K) 𝓕 fun s ω _ ↦ expENN (∫⁻ q in {q : ℝ≥0 × K | q.1 ≤ s}, G q.1 ω q.2 ∂ξ' ω) :=
      isPredictableOnMarks_of_measurable
        (measurable_expENN.comp (measurable_predictable_setLIntegral_le hc.isMarkedRandomMeasure hpred hG))
    have h3 : IsPredictableOnMarks (S := K) 𝓕 fun _ ω _ ↦ H ω :=
      isPredictableOnMarks_of_measurable (measurable_predictable_of_measurable_zero hH)
    exact Measurable.mul h3 (Measurable.mul (Measurable.mul h1 h2) hG)
  have hGξ : ∀ᵐ ω ∂P, ∫⁻ p, G p.1 ω p.2 ∂ξ ω ≠ ∞ := by
    have h1 : ∫⁻ ω, markedLIntegral G ξ ω ∂P ≠ ∞ := by
      rw [lintegral_markedLIntegral_eq_of_isCompensatorMeasure h𝓕 hc hG]
      refine ne_top_of_le_ne_top hntop ((lintegral_mono_ae hn).trans ?_)
      simp
    exact (ae_lt_top (Kallenberg.Internal.Discounted.measurable_markedLIntegral hc.source hG) h1).mono fun _ h ↦ h.ne
  have hid : ∀ᵐ ω ∂P, H ω * (expNegENN (∫⁻ p, F p.1 ω p.2 ∂ξ ω) * expENN (∫⁻ p, G p.1 ω p.2 ∂ξ' ω)) +
      markedLIntegral W ξ ω = H ω + markedLIntegral W ξ' ω := by
    filter_upwards [hpt, hle, h0, hn, hGξ] with ω h1 h2 h3 h4 h5
    obtain ⟨ι, hι, z, hz, hzξ⟩ := exists_sum_dirac_injective (hc.source.isBoundedlyFinite ω) h1 h2
    have hFω : Measurable fun p : ℝ≥0 × K ↦ F p.1 ω p.2 :=
      Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hF ω
    have h := expNegENN_lintegral_mul_expENN_add_lintegral_eq hz hFω hzξ h5 h3 (ne_top_of_le_ne_top hntop h4)
    have hHω : H ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hH1 ω)
    simp only [markedLIntegral, W]
    rw [lintegral_const_mul' _ _ hHω, lintegral_const_mul' _ _ hHω, ← mul_add, h, mul_add, mul_one]
  have hfin : ∫⁻ ω, markedLIntegral W ξ' ω ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (expENN_ne_top n) hntop) ((lintegral_mono_ae
      (g := fun _ ↦ expENN n * n) ?_).trans (by simp))
    filter_upwards [hn] with ω h4
    calc markedLIntegral W ξ' ω ≤ ∫⁻ p, expENN n * G p.1 ω p.2 ∂ξ' ω := by
          refine lintegral_mono fun p ↦ ?_
          have h6 : expENN (∫⁻ q in {q : ℝ≥0 × K | q.1 ≤ p.1}, G q.1 ω q.2 ∂ξ' ω) ≤ expENN n :=
            expENN_le ((setLIntegral_le_lintegral _ _).trans h4) hntop
          calc W p.1 ω p.2 ≤ 1 * (1 * expENN n * G p.1 ω p.2) :=
                mul_le_mul' (hH1 ω) (mul_le_mul' (mul_le_mul' (expNegENN_le_one _) h6) le_rfl)
            _ = _ := by rw [one_mul, one_mul]
      _ = expENN n * ∫⁻ p, G p.1 ω p.2 ∂ξ' ω := lintegral_const_mul' _ _ (expENN_ne_top n)
      _ ≤ expENN n * n := mul_le_mul' le_rfl h4
  have hint := lintegral_congr_ae hid
  rw [lintegral_add_right _ (Kallenberg.Internal.Discounted.measurable_markedLIntegral hc.source hW),
    lintegral_add_right _ (Kallenberg.Internal.Discounted.measurable_markedLIntegral hc.isMarkedRandomMeasure hW),
    lintegral_markedLIntegral_eq_of_isCompensatorMeasure h𝓕 hc hW] at hint
  exact (ENNReal.add_left_inj hfin).1 hint

/-- Case where the compensator integral is bounded on the event. -/
private lemma setLIntegral_expNegENN_of_le (h𝓕 : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ξ')
    (hpt : ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure) (hle : ∀ᵐ ω ∂P, ∀ s, ξ ω ({s} ×ˢ Set.univ) ≤ 1)
    (h0 : ∀ᵐ ω ∂P, ∀ t, ξ' ω ({t} ×ˢ Set.univ) = 0) {F : ℝ≥0 → Ω → K → ℝ≥0∞} (hF : IsPredictableOnMarks 𝓕 F)
    {l : Ω → ℝ≥0∞} (hl : Measurable[𝓕 0] l) (hlξ : ∀ᵐ ω ∂P, l ω = ∫⁻ p, ENNReal.oneSubExpNeg (F p.1 ω p.2) ∂ξ' ω)
    {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) {n : ℝ≥0∞} (hntop : n ≠ ∞) (hn : ∀ ω ∈ A, l ω ≤ n) :
    ∫⁻ ω in A, expNegENN (∫⁻ p, F p.1 ω p.2 ∂ξ ω) ∂P = ∫⁻ ω in A, expNegENN (l ω) ∂P := by
  classical
  have hAm : MeasurableSet A := 𝓕.le 0 A hA
  let I : Ω → ℝ≥0∞ := A.indicator 1
  have hI : Measurable[𝓕 0] I := Measurable.indicator (@measurable_const _ _ _ (𝓕 0) (1 : ℝ≥0∞)) hA
  let F' : ℝ≥0 → Ω → K → ℝ≥0∞ := fun s ω x ↦ I ω * F s ω x
  have hF' : IsPredictableOnMarks 𝓕 F' := Measurable.mul
    (isPredictableOnMarks_of_measurable (H := fun _ ω ↦ I ω) (measurable_predictable_of_measurable_zero hI)) hF
  have hin {ω : Ω} (h : ω ∈ A) (s : ℝ≥0) (x : K) : F' s ω x = F s ω x := by simp [F', I, h]
  have hout {ω : Ω} (h : ω ∉ A) (s : ℝ≥0) (x : K) : F' s ω x = 0 := by simp [F', I, h]
  have h := lintegral_mul_expNegENN_mul_expENN h𝓕 hc hpt hle h0 hF' (H := A.indicator fun ω ↦ expNegENN (l ω))
    ((continuous_expNegENN.measurable.comp hl).indicator hA)
    (fun ω ↦ (Set.indicator_le_self' (fun _ _ ↦ zero_le) ω).trans (expNegENN_le_one _)) hntop (by
      filter_upwards [hlξ] with ω h1
      by_cases h : ω ∈ A
      · simp only [hin h]
        exact h1 ▸ hn ω h
      · simp [hout h, oneSubExpNeg_zero])
  rw [← lintegral_indicator hAm, ← lintegral_indicator hAm, ← h]
  refine lintegral_congr_ae ?_
  filter_upwards [hlξ] with ω h1
  by_cases h : ω ∈ A
  · simp only [Set.indicator_of_mem h, hin h]
    rw [← h1, mul_left_comm, expNegENN_mul_expENN (ne_top_of_le_ne_top hntop (hn ω h)), mul_one]
  · simp [h]

/-- Case where the compensator integral is infinite. -/
private lemma setLIntegral_expNegENN_eq_top (h𝓕 : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ξ')
    (hpt : ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure) (hle : ∀ᵐ ω ∂P, ∀ s, ξ ω ({s} ×ˢ Set.univ) ≤ 1)
    (h0 : ∀ᵐ ω ∂P, ∀ t, ξ' ω ({t} ×ˢ Set.univ) = 0) {F : ℝ≥0 → Ω → K → ℝ≥0∞} (hF : IsPredictableOnMarks 𝓕 F)
    {A : Set Ω} (hlξ : ∀ᵐ ω ∂P, ω ∈ A → ∫⁻ p, ENNReal.oneSubExpNeg (F p.1 ω p.2) ∂ξ' ω = ∞) :
    ∫⁻ ω in A, expNegENN (∫⁻ p, F p.1 ω p.2 ∂ξ ω) ∂P = 0 := by
  classical
  have hpred := Kallenberg.Internal.Discounted.isPredictableMeasure_of_isCompensatorMeasure hc
  let Km (k : ℕ) : Set K := LocalizedSpace.seq K k
  have hKm (k : ℕ) : MeasurableSet (Km k) := LocalizedSpace.measurableSet_seq k
  let Fk (k : ℕ) : ℝ≥0 → Ω → K → ℝ≥0∞ := fun s ω x ↦ (Km k).indicator 1 x * F s ω x
  have hFk (k : ℕ) : IsPredictableOnMarks 𝓕 (Fk k) := Measurable.mul
    ((measurable_one.indicator (hKm k)).comp (@measurable_snd _ _ 𝓕.predictable _)) hF
  let Gk (k : ℕ) : ℝ≥0 → Ω → K → ℝ≥0∞ := fun s ω x ↦ ENNReal.oneSubExpNeg (Fk k s ω x)
  have hGk (k : ℕ) : IsPredictableOnMarks 𝓕 (Gk k) := measurable_oneSubExpNeg.comp (hFk k)
  let L (k : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ∫⁻ q in {q : ℝ≥0 × K | q.1 ≤ s}, Gk k q.1 ω q.2 ∂ξ' ω
  have hL (k : ℕ) : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ L k p.1 p.2 :=
    measurable_predictable_setLIntegral_le hc.isMarkedRandomMeasure hpred (hGk k)
  have hωm {V : ℝ≥0 → Ω → K → ℝ≥0∞} (hV : IsPredictableOnMarks 𝓕 V) (ω : Ω) : Measurable fun p : ℝ≥0 × K ↦ V p.1 ω p.2 :=
    Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hV ω
  have hGle (k : ℕ) (s : ℝ≥0) (ω : Ω) (x : K) : Gk k s ω x = (Km k).indicator (fun x ↦ ENNReal.oneSubExpNeg (F s ω x)) x := by
    by_cases h : x ∈ Km k
    · simp [Gk, Fk, h]
    · simp [Gk, Fk, h, oneSubExpNeg_zero]
  have hLfin (k : ℕ) (s : ℝ≥0) (ω : Ω) : L k s ω < ∞ := by
    calc L k s ω ≤ ∫⁻ q in {q : ℝ≥0 × K | q.1 ≤ s}, (Set.univ ×ˢ Km k).indicator 1 q ∂ξ' ω := by
          refine lintegral_mono fun q ↦ ?_
          rw [hGle]
          by_cases h : q.2 ∈ Km k
          · simpa [h] using oneSubExpNeg_le_one _
          · simp [h]
      _ = ξ' ω ((Set.univ ×ˢ Km k) ∩ {q : ℝ≥0 × K | q.1 ≤ s}) := by
          rw [lintegral_indicator_one (MeasurableSet.univ.prod (hKm k)), Measure.restrict_apply (MeasurableSet.univ.prod (hKm k))]
      _ ≤ ξ' ω (Set.Iic s ×ˢ Km k) := measure_mono fun q hq ↦ ⟨hq.2, hq.1.2⟩
      _ < ∞ := (hc.isMarkedRandomMeasure.isBoundedlyFinite ω).measure_lt_top_of_isBounded (isBounded_Iic_prod_seq s k)
  let T (k : ℕ) (ω : Ω) : ℝ≥0∞ := ∫⁻ q, Gk k q.1 ω q.2 ∂ξ' ω
  have hmain (n : ℝ≥0∞) (hn : n ≠ ∞) (k : ℕ) :
      ∫⁻ ω, expNegENN (∫⁻ p, F p.1 ω p.2 ∂ξ ω) * expENN (min n (T k ω)) ∂P ≤ 1 := by
    let J : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ (Set.Iic n).indicator 1 (L k s ω)
    have hJ : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ J p.1 p.2 :=
      (measurable_one.indicator measurableSet_Iic).comp (hL k)
    let F' : ℝ≥0 → Ω → K → ℝ≥0∞ := fun s ω x ↦ J s ω * Fk k s ω x
    have hF' : IsPredictableOnMarks 𝓕 F' := Measurable.mul (isPredictableOnMarks_of_measurable hJ) (hFk k)
    have hJ1 (s : ℝ≥0) (ω : Ω) : J s ω ≤ 1 := Set.indicator_le_self' (fun _ _ ↦ zero_le) _
    have hF'le (s : ℝ≥0) (ω : Ω) (x : K) : F' s ω x ≤ F s ω x :=
      calc F' s ω x ≤ 1 * (1 * F s ω x) :=
            mul_le_mul' (hJ1 s ω) (mul_le_mul' (Set.indicator_le_self' (fun _ _ ↦ zero_le) _) le_rfl)
        _ = _ := by rw [one_mul, one_mul]
    have hG' (s : ℝ≥0) (ω : Ω) (x : K) : ENNReal.oneSubExpNeg (F' s ω x) =
        {r : ℝ≥0 | L k r ω ≤ n}.indicator (fun _ ↦ Gk k s ω x) s := by
      by_cases h : L k s ω ≤ n
      · simp [F', J, h, Gk]
      · simp [F', J, h, oneSubExpNeg_zero]
    have hT : ∀ᵐ ω ∂P, ∫⁻ p, ENNReal.oneSubExpNeg (F' p.1 ω p.2) ∂ξ' ω = min n (T k ω) := by
      filter_upwards [h0] with ω hω
      let β : Measure ℝ≥0 := ((ξ' ω).withDensity fun q ↦ Gk k q.1 ω q.2).map Prod.fst
      have hβ {B : Set ℝ≥0} (hB : MeasurableSet B) : β B = ∫⁻ q in Prod.fst ⁻¹' B, Gk k q.1 ω q.2 ∂ξ' ω := by
        rw [Measure.map_apply measurable_fst hB, withDensity_apply _ (measurable_fst hB)]
      have hβL (r : ℝ≥0) : β (Set.Iic r) = L k r ω := hβ measurableSet_Iic
      have h1 := measure_measure_Iic_le (β := β) (fun r ↦ (hβL r).trans_lt (hLfin k r ω)) (fun r ↦ by
        rw [hβ (measurableSet_singleton r)]
        refine setLIntegral_measure_zero _ _ ?_
        exact measure_mono_null (show Prod.fst ⁻¹' {r} ⊆ ({r} ×ˢ Set.univ : Set (ℝ≥0 × K)) from
          fun q hq ↦ ⟨hq, trivial⟩) (hω r)) n
      have hLm : Measurable fun r ↦ L k r ω :=
        Monotone.measurable fun r s hrs ↦ lintegral_mono_set fun q (hq : q.1 ≤ r) ↦ hq.trans hrs
      have hBm : MeasurableSet {r : ℝ≥0 | L k r ω ≤ n} := hLm measurableSet_Iic
      simp only [hβL] at h1
      rw [hβ hBm, hβ MeasurableSet.univ, Set.preimage_univ, Measure.restrict_univ] at h1
      rw [← h1, ← lintegral_indicator (measurable_fst hBm)]
      refine lintegral_congr fun p ↦ ?_
      rw [hG']
      rfl
    have h := lintegral_mul_expNegENN_mul_expENN h𝓕 hc hpt hle h0 hF' (H := fun _ ↦ 1) measurable_const
      (fun _ ↦ le_rfl) hn (hT.mono fun ω hω ↦ hω.trans_le (min_le_left _ _))
    simp only [one_mul, lintegral_const, measure_univ] at h
    rw [← h]
    refine lintegral_mono_ae ?_
    filter_upwards [hT] with ω hω
    rw [hω]
    exact mul_le_mul' (expNegENN_antitone (lintegral_mono fun p ↦ hF'le _ _ _)) le_rfl
  have hTmono (ω : Ω) : Monotone fun k ↦ T k ω := by
    refine fun k l hkl ↦ lintegral_mono fun q ↦ ?_
    rw [hGle, hGle]
    exact Set.indicator_le_indicator_of_subset (LocalizedSpace.monotone_seq hkl) (fun _ ↦ zero_le) _
  have hTsup (ω : Ω) : ⨆ k, T k ω = ∫⁻ p, ENNReal.oneSubExpNeg (F p.1 ω p.2) ∂ξ' ω := by
    rw [← lintegral_iSup (fun k ↦ hωm (hGk k) ω) (fun k l hkl q ↦ by
      simp only [hGle]
      exact Set.indicator_le_indicator_of_subset (LocalizedSpace.monotone_seq hkl) (fun _ ↦ zero_le) _)]
    refine lintegral_congr fun q ↦ le_antisymm (iSup_le fun k ↦ ?_) ?_
    · rw [hGle]
      exact Set.indicator_le_self' (fun _ _ ↦ zero_le) _
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (LocalizedSpace.iUnion_seq (S := K) ▸ Set.mem_univ q.2)
      refine le_iSup_of_le k ?_
      rw [hGle, Set.indicator_of_mem hk]
  have hbound (n : ℕ) : ENNReal.ofReal n * ∫⁻ ω in A, expNegENN (∫⁻ p, F p.1 ω p.2 ∂ξ ω) ∂P ≤ 1 := by
    let E (k : ℕ) : Set Ω := {ω | (n : ℝ≥0∞) ≤ T k ω}
    have hEm (k : ℕ) : MeasurableSet (E k) :=
      (Kallenberg.Internal.Discounted.measurable_markedLIntegral hc.isMarkedRandomMeasure (hGk k)) measurableSet_Ici
    have hsub : (∫⁻ ω in A, expNegENN (∫⁻ p, F p.1 ω p.2 ∂ξ ω) ∂P) ≤
        ⨆ k, ∫⁻ ω in E k, expNegENN (∫⁻ p, F p.1 ω p.2 ∂ξ ω) ∂P := by
      have hEd : Directed (· ⊆ ·) E := Monotone.directed_le fun k l hkl ω hω ↦
        le_trans (show (n : ℝ≥0∞) ≤ T k ω from hω) (hTmono ω hkl)
      rw [← setLIntegral_iUnion_of_directed _ hEd]
      refine lintegral_mono_set' ?_
      filter_upwards [hlξ] with ω hω hωA
      have h1 : (n : ℝ≥0∞) < ⨆ k, T k ω := by
        rw [hTsup, hω hωA]
        exact ENNReal.natCast_lt_top n
      obtain ⟨k, hk⟩ := lt_iSup_iff.1 h1
      exact Set.mem_iUnion.2 ⟨k, hk.le⟩
    refine (mul_le_mul' le_rfl hsub).trans ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun k ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (hmain n (ENNReal.natCast_ne_top n) k)
    refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral (E k) _)
    filter_upwards [ae_restrict_mem (hEm k)] with ω hω
    rw [min_eq_left (show (n : ℝ≥0∞) ≤ T k ω from hω), mul_comm]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    rw [ENNReal.toReal_natCast]
    exact (by linarith : (n : ℝ) ≤ n + 1).trans (Real.add_one_le_exp _)
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hne ENNReal.one_ne_top
  have h := hbound n
  rw [ENNReal.ofReal_natCast] at h
  exact absurd h (not_le.2 hn)

/-- The conditional Laplace functional: if `l = ∫ (1 - e^{-F}) dξ'` is measurable for `𝓕 0`, then
`E (exp (- ∫ F dξ); A) = E (e^{-l}; A)` for every event `A` of `𝓕 0`. -/
private lemma setLIntegral_expNegENN_eq (h𝓕 : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ξ')
    (hpt : ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure) (hle : ∀ᵐ ω ∂P, ∀ s, ξ ω ({s} ×ˢ Set.univ) ≤ 1)
    (h0 : ∀ᵐ ω ∂P, ∀ t, ξ' ω ({t} ×ˢ Set.univ) = 0) {F : ℝ≥0 → Ω → K → ℝ≥0∞} (hF : IsPredictableOnMarks 𝓕 F)
    {l : Ω → ℝ≥0∞} (hl : Measurable[𝓕 0] l) (hlξ : ∀ᵐ ω ∂P, l ω = ∫⁻ p, ENNReal.oneSubExpNeg (F p.1 ω p.2) ∂ξ' ω)
    {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) :
    ∫⁻ ω in A, expNegENN (∫⁻ p, F p.1 ω p.2 ∂ξ ω) ∂P = ∫⁻ ω in A, expNegENN (l ω) ∂P := by
  let B (n : ℕ) : Set Ω := A ∩ {ω | l ω ≤ n}
  have hB (n : ℕ) : MeasurableSet[𝓕 0] (B n) := hA.inter (hl measurableSet_Iic)
  let C : Set Ω := A ∩ {ω | l ω = ∞}
  have hC : MeasurableSet[𝓕 0] C := hA.inter (hl (measurableSet_singleton _))
  have hU : A = (⋃ n, B n) ∪ C := by
    ext ω
    simp only [B, C, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨_, h⟩ ↦ h.1) fun h ↦ h.1⟩
    by_cases h' : l ω = ∞
    · exact Or.inr ⟨h, h'⟩
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h'
      exact Or.inl ⟨n, h, hn.le⟩
  have hdisj : Disjoint (⋃ n, B n) C := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h1
    have h3 : l ω ≤ n := hn.2
    rw [show l ω = ∞ from h2.2] at h3
    exact absurd h3 (by simp)
  have hd : Directed (· ⊆ ·) B := Monotone.directed_le fun n k hnk ω hω ↦
    ⟨hω.1, le_trans (show l ω ≤ n from hω.2) (by exact_mod_cast hnk)⟩
  have hCm : MeasurableSet C := 𝓕.le 0 C hC
  rw [hU, lintegral_union hCm hdisj, lintegral_union hCm hdisj, setLIntegral_iUnion_of_directed _ hd,
    setLIntegral_iUnion_of_directed _ hd]
  congr 1
  · refine iSup_congr fun n ↦ ?_
    exact setLIntegral_expNegENN_of_le h𝓕 hc hpt hle h0 hF hl hlξ (hB n) (ENNReal.natCast_ne_top n) fun ω hω ↦ hω.2
  · rw [setLIntegral_expNegENN_eq_top h𝓕 hc hpt hle h0 hF (hlξ.mono fun ω h hω ↦ h.symm.trans hω.2),
      setLIntegral_congr_fun hCm (g := fun _ ↦ 0) fun ω hω ↦ by simp [show l ω = ∞ from hω.2, expNegENN_top]]
    simp

variable {S : Type*} [MeasurableSpace S]

omit [StandardBorelSpace K] [Bornology K] [LocalizedSpace K] in
/-- Integrals with respect to the image of a measure on `ℝ₊ × K` by a map with values in `S ∪ {Δ}`,
restricted to `S`. -/
private lemma lintegral_comap_inl_map {ν : Measure (ℝ≥0 × K)} {W : ℝ≥0 × K → S ⊕ Unit} (hW : Measurable W) {f : S → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ s, f s ∂((ν.map W).comap Sum.inl) = ∫⁻ p, Sum.elim f (fun _ ↦ 0) (W p) ∂ν := by
  have he : MeasurableEmbedding (Sum.inl : S → S ⊕ Unit) := ⟨Sum.inl_injective, measurable_inl, fun s hs ↦ hs.inl_image⟩
  have hg : Measurable (Sum.elim f (fun _ : Unit ↦ (0 : ℝ≥0∞))) := hf.sumElim measurable_const
  calc ∫⁻ s, f s ∂((ν.map W).comap Sum.inl)
      = ∫⁻ y, Sum.elim f (fun _ ↦ 0) y ∂((ν.map W).comap Sum.inl).map Sum.inl :=
        (he.lintegral_map (Sum.elim f fun _ ↦ 0)).symm
    _ = ∫⁻ y, Sum.elim f (fun _ ↦ 0) y ∂ν.map W := by
        rw [he.map_comap, ← lintegral_indicator he.measurableSet_range]
        refine lintegral_congr fun y ↦ ?_
        rcases y with s | u
        · rw [Set.indicator_of_mem (Set.mem_range_self s)]
        · rw [Set.indicator_of_notMem (by simp)]
          rfl
    _ = _ := lintegral_map hg hW

omit [𝓕.IsRightContinuous] [StandardBorelSpace K] in
/-- [kallenberg2021], Proposition 19.14: the random measure `η` that is the image of `ξ` by a
predictable map `V` with values in `S ∪ {Δ}`, restricted to `S`, is measurable. -/
theorem measurable_comap_inl_map (hξ : IsMarkedRandomMeasure ξ) {V : ℝ≥0 → Ω → K → S ⊕ Unit} (hV : IsPredictableOnMarks 𝓕 V)
    {η : Ω → Measure S} (hη : ∀ ω, η ω = ((ξ ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) : Measurable η := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have hf : Measurable (B.indicator (1 : S → ℝ≥0∞)) := measurable_one.indicator hB
  have e (ω : Ω) : η ω B = markedLIntegral
      (fun s ω x ↦ Sum.elim (B.indicator (1 : S → ℝ≥0∞)) (fun _ ↦ 0) (V s ω x)) ξ ω := by
    rw [← lintegral_indicator_one hB, hη, lintegral_comap_inl_map
      (Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hV ω) hf]
    rfl
  simp only [e]
  exact Kallenberg.Internal.Discounted.measurable_markedLIntegral hξ ((hf.sumElim measurable_const).comp hV)

/-- The conditional Laplace functional of the image `η` of `ξ` by a predictable map, if the image
`μ` of the compensator is measurable for `𝓕 0`. -/
private lemma setLIntegral_expNegENN_image_eq (h𝓕 : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ξ')
    (hpt : ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure) (hle : ∀ᵐ ω ∂P, ∀ s, ξ ω ({s} ×ˢ Set.univ) ≤ 1)
    (h0 : ∀ᵐ ω ∂P, ∀ t, ξ' ω ({t} ×ˢ Set.univ) = 0) {V : ℝ≥0 → Ω → K → S ⊕ Unit} (hV : IsPredictableOnMarks 𝓕 V)
    {μ : Ω → Measure S} (hμ : Measurable[𝓕 0] μ)
    (hμξ : ∀ᵐ ω ∂P, μ ω = ((ξ' ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) {η : Ω → Measure S}
    (hη : ∀ ω, η ω = ((ξ ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) {f : S → ℝ≥0∞} (hf : Measurable f)
    {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) :
    ∫⁻ ω in A, expNegENN (∫⁻ s, f s ∂η ω) ∂P = ∫⁻ ω in A, expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ ω) ∂P := by
  have hVω (ω : Ω) := Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hV ω
  have hF : IsPredictableOnMarks 𝓕 fun s ω x ↦ Sum.elim f (fun _ ↦ 0) (V s ω x) := (hf.sumElim measurable_const).comp hV
  have h := setLIntegral_expNegENN_eq h𝓕 hc hpt hle h0 hF
    (l := fun ω ↦ ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ ω)
    ((Measure.measurable_lintegral (measurable_oneSubExpNeg.comp hf)).comp hμ) (by
      filter_upwards [hμξ] with ω hω
      rw [hω, lintegral_comap_inl_map (hVω ω) (f := fun s ↦ ENNReal.oneSubExpNeg (f s)) (measurable_oneSubExpNeg.comp hf)]
      refine lintegral_congr fun p ↦ ?_
      rcases V p.1 ω p.2 with s | u
      · rfl
      · simp [oneSubExpNeg_zero]) hA
  rw [← h]
  refine lintegral_congr fun ω ↦ ?_
  rw [hη, lintegral_comap_inl_map (hVω ω) hf]

end Laplace

/-! ### Laws of random measures and their Laplace functionals -/

section Uniqueness

variable {S : Type*} [MeasurableSpace S]

private lemma measurable_expNegENN_lintegral {f : S → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun β : Measure S ↦ expNegENN (∫⁻ s, f s ∂β) :=
  continuous_expNegENN.measurable.comp (Measure.measurable_lintegral hf)

/-- The real integral of `e^{-g}` is the value of its integral in `[0, ∞]`. -/
theorem integral_expNeg_eq_toReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    ∫ ω, ENNReal.expNeg (g ω) ∂P = (∫⁻ ω, expNegENN (g ω) ∂P).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω ↦ expNeg_nonneg _)
    (measurable_expNeg.comp hg).aestronglyMeasurable]
  simp only [expNegENN_eq_ofReal_expNeg]

/-- The σ-field on the measures on `S` is generated by the masses of the measurable sets. -/
private lemma exists_preimage_eq_of_measurableSet {A : Set (Measure S)} (hA : MeasurableSet A) :
    ∃ D : Set ({B : Set S // MeasurableSet B} → ℝ≥0∞), MeasurableSet D ∧
      (fun (β : Measure S) (B : {B : Set S // MeasurableSet B}) ↦ β B) ⁻¹' D = A := by
  have h : Measurable[MeasurableSpace.comap (fun (β : Measure S) (B : {B : Set S // MeasurableSet B}) ↦ β B) inferInstance]
      (id : Measure S → Measure S) := by
    refine @Measure.measurable_of_measurable_coe S (Measure S) _ (MeasurableSpace.comap _ _) id fun B hB ↦ ?_
    exact (measurable_pi_apply (X := fun _ : {B : Set S // MeasurableSet B} ↦ ℝ≥0∞) ⟨B, hB⟩).comp (comap_measurable _)
  exact h hA

private lemma measure_ext_of_expNegENN_of_isProbabilityMeasure {R R' : Measure (Measure S)} [IsProbabilityMeasure R]
    [IsProbabilityMeasure R'] (h : ∀ f : S → ℝ≥0∞, Measurable f →
      ∫⁻ β, expNegENN (∫⁻ s, f s ∂β) ∂R = ∫⁻ β, expNegENN (∫⁻ s, f s ∂β) ∂R') : R = R' := by
  classical
  have hfin (n : ℕ) (B : Fin n → Set S) (hB : ∀ i, MeasurableSet (B i)) :
      R.map (fun β i ↦ β (B i)) = R'.map fun β i ↦ β (B i) := by
    have hm : Measurable fun (β : Measure S) (i : Fin n) ↦ β (B i) := Measurable.of_eval fun i ↦ Measure.measurable_coe (hB i)
    have h1 : IsProbabilityMeasure (R.map fun β i ↦ β (B i)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    have h2 : IsProbabilityMeasure (R'.map fun β i ↦ β (B i)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    refine measure_ext_of_expNeg_monomial_eq fun k ↦ ?_
    let f : S → ℝ≥0∞ := fun s ↦ ∑ i, (k i : ℝ≥0∞) * (B i).indicator (fun _ ↦ (1 : ℝ≥0∞)) s
    have hfi (i : Fin n) : Measurable fun s ↦ (k i : ℝ≥0∞) * (B i).indicator (fun _ ↦ (1 : ℝ≥0∞)) s :=
      measurable_const.mul (measurable_const.indicator (hB i))
    have hf : Measurable f := Finset.measurable_fun_sum _ fun i _ ↦ hfi i
    have hpoint (β : Measure S) : ∏ i, ENNReal.expNeg (β (B i)) ^ k i = ENNReal.expNeg (∫⁻ s, f s ∂β) := by
      have e : ∫⁻ s, f s ∂β = ∑ i, (k i : ℝ≥0∞) * β (B i) := by
        rw [lintegral_finsetSum _ fun i _ ↦ hfi i]
        exact Finset.sum_congr rfl fun i _ ↦ lintegral_indicator_mul_eq (hB i) _
      rw [e, ENNReal.expNeg_sum]
      exact Finset.prod_congr rfl fun i _ ↦ (ENNReal.expNeg_nat_mul _ _).symm
    have hgm : Measurable fun x : Fin n → ℝ≥0∞ ↦ ∏ i, ENNReal.expNeg (x i) ^ k i :=
      Finset.measurable_fun_prod _ fun i _ ↦ (measurable_expNeg.comp (measurable_pi_apply i)).pow_const _
    rw [integral_map hm.aemeasurable hgm.aestronglyMeasurable, integral_map hm.aemeasurable hgm.aestronglyMeasurable]
    simp only [hpoint]
    rw [integral_expNeg_eq_toReal (Measure.measurable_lintegral hf), integral_expNeg_eq_toReal (Measure.measurable_lintegral hf),
      h f hf]
  let E : Measure S → {B : Set S // MeasurableSet B} → ℝ≥0∞ := fun β B ↦ β B
  have hE : Measurable E := Measurable.of_eval fun B ↦ Measure.measurable_coe B.2
  have hmap : R.map E = R'.map E := by
    have hI (I : Finset {B : Set S // MeasurableSet B}) : (R'.map E).map I.restrict = (R.map E).map I.restrict := by
      have h1 := hfin I.card (fun j ↦ (I.equivFin.symm j : {B : Set S // MeasurableSet B})) fun j ↦ (I.equivFin.symm j).1.2
      have hr : Measurable fun (x : Fin I.card → ℝ≥0∞) (i : I) ↦ x (I.equivFin i) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply _
      have hm : Measurable fun (β : Measure S) (j : Fin I.card) ↦ β (I.equivFin.symm j : {B : Set S // MeasurableSet B}) :=
        Measurable.of_eval fun j ↦ Measure.measurable_coe (I.equivFin.symm j).1.2
      have h2 := congrArg (Measure.map fun (x : Fin I.card → ℝ≥0∞) (i : I) ↦ x (I.equivFin i)) h1
      rw [Measure.map_map hr hm, Measure.map_map hr hm] at h2
      rw [Measure.map_map (Finset.measurable_restrict I) hE, Measure.map_map (Finset.measurable_restrict I) hE]
      have e : (fun (x : Fin I.card → ℝ≥0∞) (i : I) ↦ x (I.equivFin i)) ∘
          (fun (β : Measure S) (j : Fin I.card) ↦ β (I.equivFin.symm j : {B : Set S // MeasurableSet B})) =
          I.restrict ∘ E := by
        funext β i
        simp [E]
      rw [e] at h2
      exact h2.symm
    have hf1 : IsProbabilityMeasure (R.map E) := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
    have hf2 (I : Finset {B : Set S // MeasurableSet B}) : IsFiniteMeasure ((R.map E).map I.restrict) := inferInstance
    exact IsProjectiveLimit.unique (P := fun I ↦ (R.map E).map I.restrict) (fun I ↦ rfl) hI
  ext A hA
  obtain ⟨D, hD, rfl⟩ := exists_preimage_eq_of_measurableSet hA
  rw [← Measure.map_apply hE hD, ← Measure.map_apply hE hD, hmap]

/-- Uniqueness for Laplace functionals, for arbitrary measures: a finite measure on the space of all
measures on `S` is determined by the integrals of the functions `β ↦ exp (- ∫ f dβ)`, for `f ≥ 0`
measurable. -/
theorem measure_ext_of_lintegral_expNegENN {R R' : Measure (Measure S)} [IsFiniteMeasure R] (h : ∀ f : S → ℝ≥0∞, Measurable f →
      ∫⁻ β, expNegENN (∫⁻ s, f s ∂β) ∂R = ∫⁻ β, expNegENN (∫⁻ s, f s ∂β) ∂R') : R = R' := by
  have huniv : R Set.univ = R' Set.univ := by
    have h1 := h (fun _ ↦ 0) measurable_const
    simpa [expNegENN_zero] using h1
  rcases eq_or_ne (R Set.univ) 0 with h0 | h0
  · have h0' : R' Set.univ = 0 := huniv.symm.trans h0
    rw [Measure.measure_univ_eq_zero.1 h0, Measure.measure_univ_eq_zero.1 h0']
  have htop : R Set.univ ≠ ∞ := measure_ne_top _ _
  have h1 : IsProbabilityMeasure ((R Set.univ)⁻¹ • R) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]⟩
  have h2 : IsProbabilityMeasure ((R Set.univ)⁻¹ • R') := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, ← huniv, ENNReal.inv_mul_cancel h0 htop]⟩
  have h3 : (R Set.univ)⁻¹ • R = (R Set.univ)⁻¹ • R' := measure_ext_of_expNegENN_of_isProbabilityMeasure fun f hf ↦ by
    rw [lintegral_smul_measure, lintegral_smul_measure, h f hf]
  have h4 := congrArg (fun ν : Measure (Measure S) ↦ R Set.univ • ν) h3
  simpa only [smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul] using h4

end Uniqueness

/-! ### The conditional Poisson property -/

section Poisson

variable {Ω K S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] [MeasurableSpace K] [StandardBorelSpace K] [Bornology K] [LocalizedSpace K] [MeasurableSpace S]
  {ξ ξ' : Ω → Measure (ℝ≥0 × K)}

/-- [kallenberg2021], Proposition 19.14 (ii): let `ξ` be a quasi-left-continuous marked point
process with compensator `ξ'`, and `V` a predictable process on marks with values in `S ∪ {Δ}`. If
the image `μ` of `ξ'` by `V`, on `S`, is measurable for `𝓕 0`, then the image `η` of `ξ` by `V`, on
`S`, is conditionally Poisson given `𝓕 0`, with intensity `μ`. -/
theorem isConditionallyPoisson_image (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsMarkedPointProcess ξ P)
    (hc : IsCompensatorMeasure 𝓕 P ξ ξ') (hql : IsQuasiLeftContinuousMeasure 𝓕 P fun ω ↦ (ξ ω).fst)
    {V : ℝ≥0 → Ω → K → S ⊕ Unit} (hV : IsPredictableOnMarks 𝓕 V) {μ : Ω → Measure S} (hμ : Measurable[𝓕 0] μ)
    (hμξ : ∀ᵐ ω ∂P, μ ω = ((ξ' ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) {η : Ω → Measure S}
    (hη : ∀ ω, η ω = ((ξ ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) : IsConditionallyPoisson (𝓕 0) η μ P := by
  have hηm : Measurable η := measurable_comap_inl_map hc.source hV hη
  refine ⟨hηm, fun f hf ↦ ?_⟩
  simp only [← oneSubExpNeg_eq_ofReal]
  have h1 : Measurable fun ω ↦ ∫⁻ s, f s ∂η ω := (Measure.measurable_lintegral hf).comp hηm
  have h2 : Measurable[𝓕 0] fun ω ↦ ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ ω :=
    (Measure.measurable_lintegral (measurable_oneSubExpNeg.comp hf)).comp hμ
  have hb (x : ℝ≥0∞) : ‖ENNReal.expNeg x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (expNeg_nonneg x)]
    exact expNeg_le_one x
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le 0)
    (Integrable.of_bound (measurable_expNeg.comp h1).aestronglyMeasurable 1 (.of_forall fun ω ↦ hb _))
    (fun A _ _ ↦ (Integrable.of_bound (measurable_expNeg.comp (h2.mono (𝓕.le 0) le_rfl)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ hb _)).integrableOn) (fun A hA _ ↦ ?_)
    (measurable_expNeg.comp h2).stronglyMeasurable.aestronglyMeasurable).symm
  refine (integral_expNeg_eq_toReal (h2.mono (𝓕.le 0) le_rfl)).trans (Eq.trans ?_ (integral_expNeg_eq_toReal h1).symm)
  rw [setLIntegral_expNegENN_image_eq h𝓕 hc hξ.ae_isPointMeasure hξ.ae_le_one
    (ae_forall_measure_singleton_prod_eq_zero h𝓕 hc hql) hV hμ hμξ hη hf hA]

end Poisson

/-! ### Conditional independence, by a change of measure -/

section Independence

/-- Two nonnegative functions with the same integrals on the events of `𝓖` have the same integrals
against `𝓖`-measurable weights. -/
private lemma setLIntegral_mul_eq_of_forall {Ω : Type*} {𝓖 m : MeasurableSpace Ω} {P : Measure Ω} (h𝓖 : 𝓖 ≤ m) {u v h : Ω → ℝ≥0∞}
    (hu : Measurable u) (hv : Measurable v) (hh : Measurable[𝓖] h)
    (huv : ∀ A, MeasurableSet[𝓖] A → ∫⁻ ω in A, u ω ∂P = ∫⁻ ω in A, v ω ∂P) {A : Set Ω} (hA : MeasurableSet[𝓖] A) :
    ∫⁻ ω in A, h ω * u ω ∂P = ∫⁻ ω in A, h ω * v ω ∂P := by
  have ht : ((P.restrict A).withDensity u).trim h𝓖 = ((P.restrict A).withDensity v).trim h𝓖 := by
    refine @Measure.ext _ 𝓖 _ _ fun B hB ↦ ?_
    rw [trim_measurableSet_eq h𝓖 hB, trim_measurableSet_eq h𝓖 hB, withDensity_apply _ (h𝓖 B hB), withDensity_apply _ (h𝓖 B hB),
      Measure.restrict_restrict (h𝓖 B hB)]
    exact huv _ (hB.inter hA)
  have key {w : Ω → ℝ≥0∞} (hw : Measurable w) :
      ∫⁻ ω in A, h ω * w ω ∂P = ∫⁻ ω, h ω ∂((P.restrict A).withDensity w).trim h𝓖 := by
    rw [lintegral_trim h𝓖 hh, lintegral_withDensity_eq_lintegral_mul _ hw (hh.mono h𝓖 le_rfl)]
    exact lintegral_congr fun ω ↦ mul_comm _ _
  rw [key hu, key hv, ht]

variable {Ω K S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] [MeasurableSpace K] [StandardBorelSpace K] [Bornology K] [LocalizedSpace K] [MeasurableSpace S]
  {ξ ξ' : Ω → Measure (ℝ≥0 × K)}

private lemma one_le_two_add_clm {θ : ℂ →L[ℝ] ℝ} (hθ : ∀ z, |θ z| ≤ ‖z‖) {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 ≤ 2 + θ z ∧ 2 + θ z ≤ 3 := by
  have h := abs_le.1 ((hθ z).trans hz)
  constructor <;> linarith [h.1, h.2]

/-- The conditional Laplace functional of `η` under the probability measure with density
`(2 + θ (exp (i Z))) / c`, where `Z` is the terminal value of a continuous local martingale and `θ`
is the real or the imaginary part. The compensator `ξ'` is the same, since the density process is a
continuous martingale. -/
private lemma setLIntegral_tilt_mul_expNegENN (h𝓕 : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ξ')
    (hpt : ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure) (hle : ∀ᵐ ω ∂P, ∀ s, ξ ω ({s} ×ˢ Set.univ) ≤ 1)
    (h0 : ∀ᵐ ω ∂P, ∀ t, ξ' ω ({t} ×ˢ Set.univ) = 0) {V : ℝ≥0 → Ω → K → S ⊕ Unit} (hV : IsPredictableOnMarks 𝓕 V)
    {μ : Ω → Measure S} (hμ : Measurable[𝓕 0] μ)
    (hμξ : ∀ᵐ ω ∂P, μ ω = ((ξ' ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) {η : Ω → Measure S}
    (hη : ∀ ω, η ω = ((ξ ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) {N Q : ℝ≥0 → Ω → ℝ} {q Z : Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hQ : IsCovariation 𝓕 P N N Q)
    (hq : Measurable[𝓕 0] q) (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Q t ω) atTop (𝓝 (q ω))) (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (Z ω))) {θ : ℂ →L[ℝ] ℝ} (hθ : ∀ z, |θ z| ≤ ‖z‖)
    {f : S → ℝ≥0∞} (hf : Measurable f) {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) :
    ∫⁻ ω in A, ENNReal.ofReal (2 + θ (Complex.exp (Complex.I * Z ω))) * expNegENN (∫⁻ s, f s ∂η ω) ∂P =
      ∫⁻ ω in A, ENNReal.ofReal (2 + θ (Complex.exp (Complex.I * Z ω))) *
        expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ ω) ∂P := by
  let a : Ω → ℝ := fun ω ↦ 2 + θ (Complex.exp (Complex.I * Z ω))
  have ha (ω : Ω) : 1 ≤ a ω ∧ a ω ≤ 3 := one_le_two_add_clm hθ (Complex.norm_exp_I_mul_ofReal _).le
  have ham : Measurable a :=
    (by fun_prop : Continuous fun x : ℝ ↦ 2 + θ (Complex.exp (Complex.I * x))).measurable.comp hZm
  have hai : Integrable a P := Integrable.of_bound ham.aestronglyMeasurable 3 (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (by linarith [(ha ω).1])]
    exact (ha ω).2)
  let c : ℝ := ∫ ω, a ω ∂P
  have hc1 : 1 ≤ c := by
    have h := integral_mono (integrable_const (1 : ℝ)) hai fun ω ↦ (ha ω).1
    simpa using h
  have hc0 : 0 < c⁻¹ := by positivity
  -- the density process
  have hQle := ae_forall_le_of_tendsto_covariation h𝓕 hN hQ hlim
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (-(q ω / 2)) * θ (complexExponential N Q t ω)
  have hYl : IsLocalMartingale 𝓕 P Y :=
    Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.mul_initial
      (isLocalMartingale_clm (isContinuousLocalMartingale_complexExponential h𝓕 hN hN0 hQ).1.toIsLocalMartingale θ)
      (Real.measurable_exp.comp (hq.div_const 2).neg)
  have hYeq (t : ℝ≥0) (ω : Ω) : Y t ω = θ (Complex.exp (Complex.I * N t ω + ((Q t ω - q ω) / 2 : ℝ))) := by
    show Real.exp (-(q ω / 2)) * θ (complexExponential N Q t ω) = _
    rw [← smul_eq_mul, ← map_smul, Complex.real_smul, Complex.ofReal_exp, complexExponential, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hYn : ∀ᵐ ω ∂P, ∀ t, ‖Complex.exp (Complex.I * N t ω + ((Q t ω - q ω) / 2 : ℝ))‖ ≤ 1 := by
    filter_upwards [hQle] with ω hω t
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have h3 := hω t
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  have hYm : Martingale Y 𝓕 P := Kallenberg.Internal.StochasticCalculus.martingale_of_isLocalMartingale_of_bounded hYl
    (hYn.mono fun ω hω t ↦ by rw [hYeq]; exact (hθ _).trans (hω t))
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ c⁻¹ * (2 + Y t ω)
  have hD : Martingale D 𝓕 P := ((martingale_const 𝓕 P (2 : ℝ)).add hYm).smul c⁻¹
  have hDl : ∀ᵐ ω ∂P, ∀ t, c⁻¹ * 1 ≤ D t ω := hYn.mono fun ω hω t ↦ by
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    rw [hYeq]
    exact (one_le_two_add_clm hθ (hω t)).1
  have hDu : ∀ᵐ ω ∂P, ∀ t, D t ω ≤ c⁻¹ * 3 := hYn.mono fun ω hω t ↦ by
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    rw [hYeq]
    exact (one_le_two_add_clm hθ (hω t)).2
  have hDc : ∀ᵐ ω ∂P, Continuous fun t ↦ D t ω := by
    filter_upwards [hN.continuous, hQ.continuous] with ω h1 h2
    simp only [D, hYeq]
    fun_prop
  have hDlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ D t ω) atTop (𝓝 (c⁻¹ * a ω)) := by
    filter_upwards [hlim, hZ] with ω h3 h4
    simp only [D, hYeq]
    have h5 : Tendsto (fun t : ℝ≥0 ↦ θ (Complex.exp (Complex.I * N t ω + ((Q t ω - q ω) / 2 : ℝ)))) atTop
        (𝓝 (θ (Complex.exp (Complex.I * Z ω + ((q ω - q ω) / 2 : ℝ))))) := by
      refine (θ.continuous.tendsto _).comp ((Complex.continuous_exp.tendsto _).comp ?_)
      exact (((Complex.continuous_ofReal.tendsto _).comp h4).const_mul _).add
        ((Complex.continuous_ofReal.tendsto _).comp ((h3.sub_const _).div_const 2))
    rw [sub_self, zero_div, Complex.ofReal_zero, add_zero] at h5
    exact (h5.const_add 2).const_mul _
  have hDint : ∫ ω, c⁻¹ * a ω ∂P = 1 := by
    rw [integral_const_mul]
    exact inv_mul_cancel₀ (by linarith)
  -- the new probability measure
  have hDm : Measurable fun ω ↦ ENNReal.ofReal (c⁻¹ * a ω) := (ham.const_mul _).ennreal_ofReal
  let P' : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (c⁻¹ * a ω)
  have hP' : IsProbabilityMeasure P' := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (hai.const_mul _)
      (.of_forall fun ω ↦ mul_nonneg hc0.le (by linarith [(ha ω).1])), hDint, ENNReal.ofReal_one]⟩
  have hP'P : P' ≪ P := withDensity_absolutelyContinuous _ _
  have hPP' : P ≪ P' := withDensity_absolutelyContinuous' hDm.aemeasurable (.of_forall fun ω ↦ by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos hc0 (by linarith [(ha ω).1]))
  have h𝓕' : 𝓕.IsCompleteFor P' :=
    { isComplete := ⟨fun B hB ↦ h𝓕.isComplete.out' B (hPP' hB)⟩
      measurableSet_of_null := fun t B hB ↦ h𝓕.measurableSet_of_null t B (hPP' hB) }
  have hc' : IsCompensatorMeasure 𝓕 P' ξ ξ' := isCompensatorMeasure_withDensity_of_continuous h𝓕 hD (by linarith) hDl hDu hDc hDlim
    hDint rfl (isLocallyIntegrableMeasure_of_isCompensatorMeasure h𝓕 hc) hc
  have h := setLIntegral_expNegENN_image_eq h𝓕' hc' (hP'P.ae_le hpt) (hP'P.ae_le hle) (hP'P.ae_le h0) hV hμ (hP'P.ae_le hμξ) hη hf hA
  have hAm : MeasurableSet A := 𝓕.le 0 A hA
  have hg1 : Measurable fun ω ↦ expNegENN (∫⁻ s, f s ∂η ω) :=
    (measurable_expNegENN_lintegral hf).comp (measurable_comap_inl_map hc.source hV hη)
  have hg2 : Measurable fun ω ↦ expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ ω) :=
    (measurable_expNegENN_lintegral (measurable_oneSubExpNeg.comp hf)).comp (hμ.mono (𝓕.le 0) le_rfl)
  have key {g : Ω → ℝ≥0∞} (hg : Measurable g) :
      ∫⁻ ω in A, g ω ∂P' = ENNReal.ofReal c⁻¹ * ∫⁻ ω in A, ENNReal.ofReal (a ω) * g ω ∂P := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hDm hg hAm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω ↦ ?_
    rw [Pi.mul_apply, ENNReal.ofReal_mul hc0.le, mul_assoc]
  rw [key hg1, key hg2] at h
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top).1 h

/-- The integrals of `exp (i Z)` on the events `A ∩ H`, with `A` in `𝓕 0` and `H` in the σ-field of
`η`, for a real linear form. -/
private lemma setIntegral_clm_exp_inter (h𝓕 : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ξ')
    (hpt : ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure) (hle : ∀ᵐ ω ∂P, ∀ s, ξ ω ({s} ×ˢ Set.univ) ≤ 1)
    (h0 : ∀ᵐ ω ∂P, ∀ t, ξ' ω ({t} ×ˢ Set.univ) = 0) {V : ℝ≥0 → Ω → K → S ⊕ Unit} (hV : IsPredictableOnMarks 𝓕 V)
    {μ : Ω → Measure S} (hμ : Measurable[𝓕 0] μ)
    (hμξ : ∀ᵐ ω ∂P, μ ω = ((ξ' ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) {η : Ω → Measure S}
    (hη : ∀ ω, η ω = ((ξ ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) {N Q : ℝ≥0 → Ω → ℝ} {q Z : Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hQ : IsCovariation 𝓕 P N N Q)
    (hq : Measurable[𝓕 0] q) (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Q t ω) atTop (𝓝 (q ω))) (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (Z ω))) {θ : ℂ →L[ℝ] ℝ} (hθ : ∀ z, |θ z| ≤ ‖z‖)
    {A H : Set Ω} (hA : MeasurableSet[𝓕 0] A) (hH : MeasurableSet[MeasurableSpace.comap η inferInstance] H) :
    ∫ ω in A ∩ H, θ (Complex.exp (Complex.I * Z ω)) ∂P = ∫ ω in A ∩ H, θ (Complex.exp (-(q ω / 2 : ℝ))) ∂P := by
  obtain ⟨C, hC, rfl⟩ := hH
  have hηm : Measurable η := measurable_comap_inl_map hc.source hV hη
  have hAm : MeasurableSet A := 𝓕.le 0 A hA
  let a : Ω → ℝ := fun ω ↦ 2 + θ (Complex.exp (Complex.I * Z ω))
  let b : Ω → ℝ := fun ω ↦ 2 + θ (Complex.exp (-(q ω / 2 : ℝ)))
  have ha : ∀ᵐ ω ∂P, 1 ≤ a ω ∧ a ω ≤ 3 := .of_forall fun ω ↦ one_le_two_add_clm hθ (Complex.norm_exp_I_mul_ofReal _).le
  have hb : ∀ᵐ ω ∂P, 1 ≤ b ω ∧ b ω ≤ 3 := by
    filter_upwards [ae_forall_le_of_tendsto_covariation h𝓕 hN hQ hlim, hQ.zero] with ω h1 h2
    refine one_le_two_add_clm hθ ?_
    have h3 := h1 0
    rw [h2] at h3
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, Complex.ofReal_re]
    linarith
  have ham : Measurable a :=
    (by fun_prop : Continuous fun x : ℝ ↦ 2 + θ (Complex.exp (Complex.I * x))).measurable.comp hZm
  have hbm0 : Measurable[𝓕 0] b :=
    (by fun_prop : Continuous fun x : ℝ ↦ 2 + θ (Complex.exp (-(x / 2 : ℝ)))).measurable.comp hq
  have hbm : Measurable b := hbm0.mono (𝓕.le 0) le_rfl
  have hint {u : Ω → ℝ} (hum : Measurable u) (hu : ∀ᵐ ω ∂P, 1 ≤ u ω ∧ u ω ≤ 3) : Integrable u P :=
    Integrable.of_bound hum.aestronglyMeasurable 3 (hu.mono fun ω h ↦ by
      rw [Real.norm_of_nonneg (by linarith [h.1])]
      exact h.2)
  have hai := hint ham ha
  have hbi := hint hbm hb
  have hreal {u : Ω → ℝ} (hui : Integrable u P) (hu : ∀ᵐ ω ∂P, 1 ≤ u ω ∧ u ω ≤ 3) (B : Set Ω) :
      ∫⁻ ω in B, ENNReal.ofReal (u ω) ∂P = ENNReal.ofReal (∫ ω in B, u ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hui.integrableOn (ae_restrict_of_ae (hu.mono fun ω h ↦ zero_le_one.trans h.1))).symm
  have hsplit {w : Ω → ℝ} (hw : Integrable (fun ω ↦ 2 + w ω) P) (B : Set Ω) :
      ∫ ω in B, (2 + w ω) ∂P = ∫ ω in B, (2 : ℝ) ∂P + ∫ ω in B, w ω ∂P := by
    have hw' : Integrable w P := (hw.sub (integrable_const (2 : ℝ))).congr (.of_forall fun ω ↦ add_sub_cancel_left 2 (w ω))
    exact integral_add (integrable_const _) hw'.integrableOn
  have hab (B : Set Ω) (hB : MeasurableSet[𝓕 0] B) : ∫⁻ ω in B, ENNReal.ofReal (a ω) ∂P = ∫⁻ ω in B, ENNReal.ofReal (b ω) ∂P := by
    rw [hreal hai ha, hreal hbi hb, hsplit hai, hsplit hbi, setIntegral_clm_exp_terminal h𝓕 hN hN0 hQ hq hlim hZ θ hθ hB]
  let R : Measure (Measure S) := ((P.restrict A).withDensity fun ω ↦ ENNReal.ofReal (a ω)).map η
  let R' : Measure (Measure S) := ((P.restrict A).withDensity fun ω ↦ ENNReal.ofReal (b ω)).map η
  have hfin : IsFiniteMeasure ((P.restrict A).withDensity fun ω ↦ ENNReal.ofReal (a ω)) :=
    isFiniteMeasure_withDensity_ofReal hai.integrableOn.2
  have hR : R = R' := by
    refine measure_ext_of_lintegral_expNegENN fun f hf ↦ ?_
    have hg1 : Measurable fun ω ↦ expNegENN (∫⁻ s, f s ∂η ω) := (measurable_expNegENN_lintegral hf).comp hηm
    have hg20 : Measurable[𝓕 0] fun ω ↦ expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ ω) :=
      (measurable_expNegENN_lintegral (measurable_oneSubExpNeg.comp hf)).comp hμ
    have hg2 := hg20.mono (𝓕.le 0) le_rfl
    rw [lintegral_map (measurable_expNegENN_lintegral hf) hηm, lintegral_map (measurable_expNegENN_lintegral hf) hηm,
      lintegral_withDensity_eq_lintegral_mul _ ham.ennreal_ofReal hg1, lintegral_withDensity_eq_lintegral_mul _ hbm.ennreal_ofReal hg1]
    simp only [Pi.mul_apply]
    have h1 := setLIntegral_tilt_mul_expNegENN h𝓕 hc hpt hle h0 hV hμ hμξ hη hN hN0 hQ hq hlim hZm hZ hθ hf hA
    have h2 := setLIntegral_mul_eq_of_forall (P := P) (𝓕.le 0) ham.ennreal_ofReal hbm.ennreal_ofReal hg20 hab hA
    have h3 := setLIntegral_mul_eq_of_forall (P := P) (𝓕.le 0) hg1 hg2 (ENNReal.measurable_ofReal.comp hbm0)
      (fun B hB ↦ setLIntegral_expNegENN_image_eq h𝓕 hc hpt hle h0 hV hμ hμξ hη hf hB) hA
    refine h1.trans (Eq.trans ?_ h3.symm)
    simpa only [mul_comm, Function.comp_def] using h2
  have hRC := congrArg (fun ν : Measure (Measure S) ↦ ν C) hR
  simp only [R, R'] at hRC
  rw [Measure.map_apply hηm hC, Measure.map_apply hηm hC, withDensity_apply _ (hηm hC), withDensity_apply _ (hηm hC),
    Measure.restrict_restrict (hηm hC), Set.inter_comm, hreal hai ha, hreal hbi hb] at hRC
  have hnn {u : Ω → ℝ} (hu : ∀ᵐ ω ∂P, 1 ≤ u ω ∧ u ω ≤ 3) (B : Set Ω) : 0 ≤ ∫ ω in B, u ω ∂P :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hu.mono fun ω h ↦ zero_le_one.trans h.1))
  have h4 := (ENNReal.ofReal_eq_ofReal_iff (hnn ha _) (hnn hb _)).1 hRC
  rw [hsplit hai, hsplit hbi] at h4
  exact add_left_cancel h4

/-- Project helper for the proof of [kallenberg2021], Proposition 19.14 (i): let `η` be the image of
a quasi-left-continuous marked point process by a predictable map, with an intensity that is
measurable for `𝓕 0`. Let `Z` be the terminal value of a continuous local martingale, `0` at time
`0`, whose bracket tends to an `𝓕 0`-measurable variable. Then `exp (i Z)` and the events of `η` are
conditionally uncorrelated given `𝓕 0`. -/
theorem condExp_exp_terminal_mul_indicator (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsMarkedPointProcess ξ P)
    (hc : IsCompensatorMeasure 𝓕 P ξ ξ') (hql : IsQuasiLeftContinuousMeasure 𝓕 P fun ω ↦ (ξ ω).fst)
    {V : ℝ≥0 → Ω → K → S ⊕ Unit} (hV : IsPredictableOnMarks 𝓕 V) {μ : Ω → Measure S} (hμ : Measurable[𝓕 0] μ)
    (hμξ : ∀ᵐ ω ∂P, μ ω = ((ξ' ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) {η : Ω → Measure S}
    (hη : ∀ ω, η ω = ((ξ ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) {N Q : ℝ≥0 → Ω → ℝ} {q Z : Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hQ : IsCovariation 𝓕 P N N Q)
    (hq : Measurable[𝓕 0] q) (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Q t ω) atTop (𝓝 (q ω))) (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (Z ω))) {H : Set Ω}
    (hH : MeasurableSet[MeasurableSpace.comap η inferInstance] H) :
    P[fun ω ↦ Complex.exp (Complex.I * Z ω) * H.indicator (fun _ ↦ (1 : ℂ)) ω | 𝓕 0] =ᵐ[P]
      fun ω ↦ (P[fun ω ↦ Complex.exp (Complex.I * Z ω) | 𝓕 0]) ω * ((P⟦H | 𝓕 0⟧) ω) := by
  have hηm : Measurable η := measurable_comap_inl_map hc.source hV hη
  have hHm : MeasurableSet H := hηm.comap_le H hH
  let w : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * Z ω)
  let g : Ω → ℂ := fun ω ↦ Complex.exp (-(q ω / 2 : ℝ))
  have hwi : Integrable w P := Integrable.of_bound
    ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * x)).measurable.comp hZm).aestronglyMeasurable 1
    (.of_forall fun ω ↦ (Complex.norm_exp_I_mul_ofReal _).le)
  have hgm : StronglyMeasurable[𝓕 0] g :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-(x / 2 : ℝ))).comp_stronglyMeasurable hq.stronglyMeasurable
  have hgi : Integrable g P := by
    refine Integrable.of_bound (hgm.mono (𝓕.le 0)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_forall_le_of_tendsto_covariation h𝓕 hN hQ hlim, hQ.zero] with ω h1 h2
    have h3 := h1 0
    rw [h2] at h3
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, Complex.ofReal_re]
    linarith
  have hset {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) : ∫ ω in A, H.indicator w ω ∂P = ∫ ω in A, H.indicator g ω ∂P := by
    rw [setIntegral_indicator hHm, setIntegral_indicator hHm]
    have key (θ : ℂ →L[ℝ] ℝ) (hθ : ∀ z, |θ z| ≤ ‖z‖) : θ (∫ ω in A ∩ H, w ω ∂P) = θ (∫ ω in A ∩ H, g ω ∂P) := by
      rw [← θ.integral_comp_comm hwi.integrableOn, ← θ.integral_comp_comm hgi.integrableOn]
      exact setIntegral_clm_exp_inter h𝓕 hc hξ.ae_isPointMeasure hξ.ae_le_one
        (ae_forall_measure_singleton_prod_eq_zero h𝓕 hc hql) hV hμ hμξ hη hN hN0 hQ hq hlim hZm hZ hθ hA hH
    exact Complex.ext (key Complex.reCLM Complex.abs_re_le_norm) (key Complex.imCLM Complex.abs_im_le_norm)
  have h1 : P[H.indicator w | 𝓕 0] =ᵐ[P] P[H.indicator g | 𝓕 0] := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le 0) (hwi.indicator hHm) (fun _ _ _ ↦ integrable_condExp.integrableOn)
      (fun A hA _ ↦ ?_) stronglyMeasurable_condExp.aestronglyMeasurable).symm
    rw [setIntegral_condExp (𝓕.le 0) (hgi.indicator hHm) hA, hset hA]
  have h2 := condExp_bilin_of_stronglyMeasurable_left (m := 𝓕 0) (μ := P) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip
    hgm (g := H.indicator fun _ ↦ (1 : ℝ)) (by
      refine (hgi.indicator hHm).congr (.of_forall fun ω ↦ ?_)
      by_cases h : ω ∈ H <;> simp [h]) ((integrable_const (1 : ℝ)).indicator hHm)
  have e1 : (fun ω ↦ Complex.exp (Complex.I * Z ω) * H.indicator (fun _ ↦ (1 : ℂ)) ω) = H.indicator w := by
    funext ω
    by_cases h : ω ∈ H <;> simp [h, w]
  have e2 : (fun ω ↦ (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip (g ω) (H.indicator (fun _ ↦ (1 : ℝ)) ω)) =
      H.indicator g := by
    funext ω
    by_cases h : ω ∈ H <;> simp [h]
  rw [e2] at h2
  rw [e1]
  filter_upwards [h1, h2, condExp_exp_terminal h𝓕 hN hN0 hQ hq hlim hZ] with ω h3 h4 h5
  rw [h3, h4, h5]
  simp [g, mul_comm]

end Independence

/-! ### The conditional law of the image of a marked point process and of terminal integrals -/

section Main

open Kallenberg.Internal.StochasticCalculus

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Q : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
  {U : T → Fin d → ℝ≥0 → Ω → ℝ} {ρ : T → T → Ω → ℝ}

/-- Sums of stochastic integrals with respect to the components of `M` are continuous local
martingales, and their covariations are the double sums of the integrals with respect to the
covariations of the components. -/
theorem isCovariation_sum_of_isStochasticIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j)) {J : T → Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ t i, IsStochasticIntegral 𝓕 P (fun r ω ↦ M r ω i) (U t i) (J t i)) :
    (∀ t, IsContinuousLocalMartingale 𝓕 P fun u ω ↦ ∑ i, J t i u ω) ∧
      ∀ s t, IsCovariation 𝓕 P (fun u ω ↦ ∑ i, J s i u ω) (fun u ω ↦ ∑ i, J t i u ω)
        fun u ω ↦ ∑ i, ∑ j, finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω := by
  have hN (t : T) : IsContinuousLocalMartingale 𝓕 P fun u ω ↦ ∑ i, J t i u ω := by
    have h := isContinuousLocalMartingale_finsetSum h𝓕 (fun i ↦ (hJ t i).isContinuousLocalMartingale) Finset.univ fun _ ↦ 1
    simpa only [one_mul] using h
  refine ⟨hN, fun s t ↦ ?_⟩
  have h1 (i : Fin d) : IsCovariation 𝓕 P (J s i) (fun u ω ↦ ∑ j, J t j u ω)
      fun u ω ↦ ∑ j, finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω := by
    have h := (isCovariation_finsetSum_left h𝓕 (fun j ↦ (hJ t j).isContinuousLocalMartingale)
      (hJ s i).isContinuousLocalMartingale
      (fun j ↦ isCovariation_comm.1 (isCovariation_isStochasticIntegral h𝓕 (hJ s i) (hJ t j) (hQ i j)))
      Finset.univ fun _ ↦ 1).2
    simp only [one_mul] at h
    exact isCovariation_comm.1 h
  have h := (isCovariation_finsetSum_left h𝓕 (fun i ↦ (hJ s i).isContinuousLocalMartingale) (hN t) h1 Finset.univ fun _ ↦ 1).2
  simpa only [one_mul] using h

/-- [kallenberg2021], Proposition 19.14: let `M` be a continuous local martingale in `ℝ^d`, and `ξ`
a quasi-left-continuous marked point process with compensator `ξ'`. Let `V` be a predictable process
on marks with values in `S ∪ {Δ}`, such that the image `μ` of `ξ'` by `V`, on `S`, is measurable for
`𝓕 0`. Let `U t`, `t ∈ T`, be integrands for `M`, such that the covariations of the integrals of
`U s` and `U t` tend to `𝓕 0`-measurable variables `ρ s t`. Then the image `η` of `ξ` by `V` and the
terminal integrals `X` are conditionally independent given `𝓕 0`, `η` is conditionally Poisson with
intensity `μ`, and `X` is conditionally centered Gaussian with covariance `ρ`. -/
theorem isConditionallyPoisson_and_isConditionallyCenteredGaussian (h𝓕 : 𝓕.IsCompleteFor P) {K S : Type*} [MeasurableSpace K]
    [StandardBorelSpace K] [Bornology K] [LocalizedSpace K] [MeasurableSpace S]
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j)) {ξ ξ' : Ω → Measure (ℝ≥0 × K)}
    (hξ : IsMarkedPointProcess ξ P) (hξ' : IsCompensatorMeasure 𝓕 P ξ ξ')
    (hql : IsQuasiLeftContinuousMeasure 𝓕 P fun ω ↦ (ξ ω).fst)
    {V : ℝ≥0 → Ω → K → S ⊕ Unit} (hV : IsPredictableOnMarks 𝓕 V)
    {μ : Ω → Measure S} (hμ : Measurable[𝓕 0] μ)
    (hμξ : ∀ᵐ ω ∂P, μ ω = ((ξ' ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) (hρ0 : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hρ : ∀ s t, ∀ᵐ ω ∂P, Tendsto
      (fun u ↦ ∑ i, ∑ j, finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω) atTop (𝓝 (ρ s t ω)))
    {X : T → Ω → ℝ} (hX : ∀ t, IsTerminalIntegral 𝓕 P (fun i r ω ↦ M r ω i) (U t) (X t)) {η : Ω → Measure S}
    (hη : ∀ ω, η ω = ((ξ ω).map fun p ↦ V p.1 ω p.2).comap Sum.inl) :
    CondIndepField (𝓕 0) (MeasurableSpace.comap η inferInstance) (MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance) P ∧
      IsConditionallyPoisson (𝓕 0) η μ P ∧ IsConditionallyCenteredGaussian (𝓕 0) X ρ P := by
  choose J hJ hJX using hX
  obtain ⟨hN, hC⟩ := isCovariation_sum_of_isStochasticIntegral h𝓕 hQ hJ
  have hN0 (t : T) : ∀ᵐ ω ∂P, ∑ i, J t i 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 fun i ↦ (hJ t i).zero] with ω hω
    exact Finset.sum_eq_zero fun i _ ↦ hω i
  have hG : IsConditionallyCenteredGaussian (𝓕 0) X ρ P :=
    isConditionallyCenteredGaussian_of_tendsto h𝓕 hN hN0 hC hρ0 hρ hJX
  have hηP := isConditionallyPoisson_image h𝓕 hξ hξ' hql hV hμ hμξ hη
  refine ⟨?_, hηP, hG⟩
  have hPc : P.IsComplete := h𝓕.isComplete
  have hXm (t : T) : Measurable (X t) := aemeasurable_iff_measurable.1 (hG.aemeasurable t)
  refine Kallenberg.Internal.Conditioning.condIndepField_comm.1 (condIndepField_of_forall_condExp (𝓕.le 0) hηP.measurable.comap_le hXm
    (𝒞 := {H | MeasurableSet[MeasurableSpace.comap η inferInstance] H})
    (@MeasurableSpace.isPiSystem_measurableSet _ (MeasurableSpace.comap η inferInstance))
    (@MeasurableSpace.generateFrom_measurableSet _ (MeasurableSpace.comap η inferInstance)) fun I c H hH ↦ ?_)
  have h0 : ∀ᵐ ω ∂P, ∀ t ∈ I, ∑ i, J t i 0 ω = 0 := (Finset.eventually_all I).2 fun t _ ↦ hN0 t
  have hl := (Finset.eventually_all I).2 fun s _ ↦ (Finset.eventually_all I).2 fun t _ ↦ hρ s t
  have hx := (Finset.eventually_all I).2 fun t _ ↦ hJX t
  exact condExp_exp_terminal_mul_indicator h𝓕 hξ hξ' hql hV hμ hμξ hη
    (isContinuousLocalMartingale_finsetSum h𝓕 hN I c) (q := fun ω ↦ ∑ s ∈ I, ∑ t ∈ I, c s * c t * ρ s t ω)
    (Z := fun ω ↦ ∑ t ∈ I, c t * X t ω)
    (h0.mono fun ω h ↦ Finset.sum_eq_zero fun t ht ↦ by rw [h t ht, mul_zero])
    (isCovariation_finsetSum_self h𝓕 hN hC I c)
    (Finset.measurable_fun_sum _ fun s _ ↦ Finset.measurable_fun_sum _ fun t _ ↦ (hρ0 s t).const_mul _)
    (hl.mono fun ω h ↦ tendsto_finsetSum _ fun s hs ↦ tendsto_finsetSum _ fun t ht ↦ (h s hs t ht).const_mul _)
    (Finset.measurable_fun_sum _ fun t _ ↦ (hXm t).const_mul _)
    (hx.mono fun ω h ↦ tendsto_finsetSum _ fun t ht ↦ (h t ht).const_mul _) hH

end Main

end Kallenberg.Internal.BrownianCalculus
