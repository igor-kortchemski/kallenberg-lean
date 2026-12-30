/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.InverseLaplace
public import Kallenberg.Internal.LocalTime.PoissonLengths
public import Kallenberg.Internal.LocalTime.ClockRange
public import Kallenberg.Internal.LocalTime.ClockSupport
public import Kallenberg.Internal.LocalTime.GapOccupation
public import Kallenberg.Internal.LocalTime.LengthMeasurable
public import Kallenberg.Internal.LocalTime.GapPaths
public import Kallenberg.Internal.LocalTime.GapIntervals
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExponential
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.PointProcesses.PoissonIntegralChecks
public import Kallenberg.PointProcesses.DoublePoissonIntegrals
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.ErgodicTheory.ShiftInvariance
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic

/-! # Auxiliary results: Identify killing and exclude null jumps

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.InverseExcursions`.

The probabilistic part is a statement on a Poisson process `ξ` on `ℝ≥0 × E` and a function
`f : E → [0, ∞]`: if the process `T_t = c t + ∫_{[0, t] × E} f dξ` is finite exactly before a
positive random time, and if no point with `f = 0` occurs before this time, then `T` is a
generalized subordinator. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-! ### Poisson sums that are finite up to a positive random time -/

section Poisson

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {μ : Measure E}
  {ξ : Ω → Measure (ℝ≥0 × E)} {f : E → ℝ≥0∞}

omit [MeasurableSpace E] in
/-- A family of variables that is finite up to a positive random time is not almost surely infinite
at some positive level. -/
private lemma exists_level_not_ae_top [IsProbabilityMeasure P] {J : ℝ≥0 → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞} (hZ : ∀ᵐ ω ∂P, 0 < Z ω)
    (hJ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < Z ω → J t ω ≠ ∞) : ∃ b : ℝ≥0, 0 < b ∧ ¬ ∀ᵐ ω ∂P, J b ω = ∞ := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, J (1 / ((n : ℝ≥0) + 1)) ω = ∞ := ae_all_iff.2 fun n ↦ hcon _ (by positivity)
  obtain ⟨ω, h1, h2, h3⟩ := (hZ.and (hJ.and hall)).exists
  obtain ⟨r, hr0, hrZ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.coe_pos.1 hr0)
  exact h2 _ ((ENNReal.coe_lt_coe.2 hn).trans hrZ) (h3 n)

/-- The probability that a Poisson process has no point in `[0, t] × A`. -/
private lemma measure_Iic_prod_eq_zero [SigmaFinite μ] (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod μ) P) {A : Set E}
    (hA : MeasurableSet A) (t : ℝ≥0) :
    P {ω | ξ ω (Set.Iic t ×ˢ A) = 0} = Kallenberg.Internal.PointProcesses.expNegENN (t * μ A) := by
  have : IsProbabilityMeasure P := Kallenberg.isProbabilityMeasure_of_isPoissonProcess hξ
  have hB : MeasurableSet (Set.Iic t ×ˢ A) := measurableSet_Iic.prod hA
  have hset : {ω : Ω | ξ ω (Set.Iic t ×ˢ A) = 0} = {ω : Ω | 0 < ξ ω (Set.Iic t ×ˢ A)}ᶜ := by
    ext ω
    simp
  have hmeas : MeasurableSet {ω : Ω | 0 < ξ ω (Set.Iic t ×ˢ A)} :=
    measurableSet_lt measurable_const ((Measure.measurable_coe hB).comp hξ.measurable)
  rw [hset, measure_compl hmeas (measure_ne_top _ _), measure_univ, Kallenberg.Internal.PointProcesses.measure_poisson_pos hξ hB,
    Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_expNegENN,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (Kallenberg.Internal.PointProcesses.expNegENN_le_one _), Measure.prod_prod,
    Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]

/-- If the sums of `f` over the points of a Poisson process are finite up to a positive random time,
then `∫ (f ∧ 1) dμ < ∞`. -/
private lemma lintegral_min_one_lt_top [SigmaFinite μ] (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod μ) P) (hf : Measurable f)
    {Z : Ω → ℝ≥0∞} (hZ : ∀ᵐ ω ∂P, 0 < Z ω)
    (hfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < Z ω → ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω ≠ ∞) :
    ∫⁻ w, min (f w) 1 ∂μ < ∞ := by
  have : IsProbabilityMeasure P := Kallenberg.isProbabilityMeasure_of_isPoissonProcess hξ
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  obtain ⟨b, hb, hnot⟩ := exists_level_not_ae_top hZ hfin
  have hfm : Measurable fun w ↦ ENNReal.oneSubExpNeg (f w) := Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp hf
  have hJ : ∫⁻ w, ENNReal.oneSubExpNeg (f w) ∂μ ≠ ∞ := by
    intro htop
    refine hnot ?_
    have hA : MeasurableSet (Set.Iic b ×ˢ (Set.univ : Set E)) := measurableSet_Iic.prod MeasurableSet.univ
    let g : ℝ≥0 × E → ℝ≥0∞ := (Set.Iic b ×ˢ Set.univ).indicator fun p ↦ f p.2
    have hg : Measurable g := (hf.comp measurable_snd).indicator hA
    have h1 : ∫⁻ p, ENNReal.oneSubExpNeg (g p) ∂(lebesgueNNReal.prod μ) = ∞ := by
      have h2 : (fun p ↦ ENNReal.oneSubExpNeg (g p)) =
          fun p : ℝ≥0 × E ↦ (Set.Iic b).indicator 1 p.1 * ENNReal.oneSubExpNeg (f p.2) := by
        funext p
        by_cases hp : p.1 ≤ b
        · simp [g, hp]
        · simp [g, hp, Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero]
      rw [h2, lintegral_prod_mul (measurable_one.indicator measurableSet_Iic).aemeasurable hfm.aemeasurable,
        lintegral_indicator_one measurableSet_Iic, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic, htop,
        ENNReal.mul_top (ENNReal.coe_ne_zero.2 hb.ne')]
    have h3 := Kallenberg.Internal.PointProcesses.lintegral_oneSubExpNeg_poisson hξ hg
    rw [h1, Kallenberg.Internal.PointProcesses.oneSubExpNeg_top] at h3
    have h4 : (fun ω ↦ ENNReal.oneSubExpNeg (∫⁻ p, g p ∂ξ ω)) =ᵐ[P] fun _ ↦ 1 :=
      ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun ω ↦ Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one _)
        (by rw [h3]; exact ENNReal.one_ne_top) aemeasurable_const (by rw [h3]; simp)
    filter_upwards [h4] with ω hω
    rw [← lintegral_indicator hA]
    exact (Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_one_iff _).1 hω
  calc ∫⁻ w, min (f w) 1 ∂μ ≤ ∫⁻ w, 2 * ENNReal.oneSubExpNeg (f w) ∂μ :=
        lintegral_mono fun w ↦ Kallenberg.Internal.PointProcesses.min_le_two_mul_oneSubExpNeg _
    _ = 2 * ∫⁻ w, ENNReal.oneSubExpNeg (f w) ∂μ := lintegral_const_mul _ hfm
    _ < ∞ := ENNReal.mul_lt_top (by simp) hJ.lt_top

/-- The points with `f = 0` do not contribute to the sum of `f`. -/
private lemma setLIntegral_restrict_ne_zero (hf : Measurable f) (ρ : Measure (ℝ≥0 × E)) (t : ℝ≥0) :
    ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂(ρ.restrict (Set.univ ×ˢ {w | f w = 0}ᶜ)) =
      ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ρ := by
  have hA : MeasurableSet (Set.Iic t ×ˢ (Set.univ : Set E)) := measurableSet_Iic.prod MeasurableSet.univ
  have hB : MeasurableSet ((Set.univ : Set ℝ≥0) ×ˢ {w | f w = 0}ᶜ) :=
    MeasurableSet.univ.prod (hf (measurableSet_singleton 0)).compl
  have h1 : ∫⁻ p in (Set.Iic t ×ˢ Set.univ) \ (Set.univ ×ˢ {w | f w = 0}ᶜ), f p.2 ∂ρ = 0 := by
    refine setLIntegral_eq_zero (hA.diff hB) fun p hp ↦ ?_
    by_contra hne
    exact hp.2 ⟨Set.mem_univ _, hne⟩
  rw [Measure.restrict_restrict hA, ← lintegral_inter_add_sdiff (fun p : ℝ≥0 × E ↦ f p.2) (Set.Iic t ×ˢ Set.univ) hB, h1, add_zero]

/-- If no point with `f = 0` occurs as long as the sums of `f` over the points of a Poisson process
are finite, and if these sums are finite up to a positive random time, then `f > 0` almost
everywhere: the points with `f = 0` are independent of the sums. -/
private lemma measure_eq_zero_of_sum [SigmaFinite μ] (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod μ) P) (hf : Measurable f)
    {Z : Ω → ℝ≥0∞} (hZ : ∀ᵐ ω ∂P, 0 < Z ω)
    (hfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < Z ω → ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω ≠ ∞)
    (hno : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω ≠ ∞ → ξ ω (Set.Iic t ×ˢ {w | f w = 0}) = 0) :
    μ {w | f w = 0} = 0 := by
  have : IsProbabilityMeasure P := Kallenberg.isProbabilityMeasure_of_isPoissonProcess hξ
  obtain ⟨b, hb, hnot⟩ := exists_level_not_ae_top hZ hfin
  have hN : MeasurableSet {w | f w = 0} := hf (measurableSet_singleton 0)
  have hI : Measurable fun ρ : Measure (ℝ≥0 × E) ↦ ∫⁻ p in Set.Iic b ×ˢ Set.univ, f p.2 ∂ρ := by
    simp_rw [← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ : MeasurableSet (Set.Iic b ×ˢ (Set.univ : Set E)))]
    exact Measure.measurable_lintegral ((hf.comp measurable_snd).indicator (measurableSet_Iic.prod MeasurableSet.univ))
  let A : Set (Measure (ℝ≥0 × E)) := {ρ | ∫⁻ p in Set.Iic b ×ˢ Set.univ, f p.2 ∂ρ ≠ ∞}
  let B : Set (Measure (ℝ≥0 × E)) := {ρ | ρ (Set.Iic b ×ˢ {w | f w = 0}) = 0}
  have hA : MeasurableSet A := (hI (measurableSet_singleton ∞)).compl
  have hB : MeasurableSet B := (Measure.measurable_coe (measurableSet_Iic.prod hN)) (measurableSet_singleton 0)
  have hind := Kallenberg.Internal.InfinitelyDivisible.indepFun_restrict_poisson hξ (A := Set.univ ×ˢ {w | f w = 0}ᶜ) (B := Set.univ ×ˢ {w | f w = 0})
    (MeasurableSet.univ.prod hN.compl) (MeasurableSet.univ.prod hN) (Set.disjoint_left.2 fun p h1 h2 ↦ h1.2 h2.2)
  have hprod := hind.measure_inter_preimage_eq_mul A B hA hB
  have hAeq : (fun ω ↦ (ξ ω).restrict (Set.univ ×ˢ {w | f w = 0}ᶜ)) ⁻¹' A =
      {ω | ∫⁻ p in Set.Iic b ×ˢ Set.univ, f p.2 ∂ξ ω ≠ ∞} := by
    ext ω
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, setLIntegral_restrict_ne_zero hf]
  have hBeq : (fun ω ↦ (ξ ω).restrict (Set.univ ×ˢ {w | f w = 0})) ⁻¹' B = {ω | ξ ω (Set.Iic b ×ˢ {w | f w = 0}) = 0} := by
    ext ω
    simp only [B, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [Measure.restrict_apply (measurableSet_Iic.prod hN),
      Set.inter_eq_self_of_subset_left (Set.prod_mono (Set.subset_univ _) subset_rfl)]
  rw [hAeq, hBeq] at hprod
  have hpos : P {ω | ∫⁻ p in Set.Iic b ×ˢ Set.univ, f p.2 ∂ξ ω ≠ ∞} ≠ 0 := fun h ↦ hnot (ae_iff.2 h)
  have hinter : P ({ω | ∫⁻ p in Set.Iic b ×ˢ Set.univ, f p.2 ∂ξ ω ≠ ∞} ∩ {ω | ξ ω (Set.Iic b ×ˢ {w | f w = 0}) = 0}) =
      P {ω | ∫⁻ p in Set.Iic b ×ˢ Set.univ, f p.2 ∂ξ ω ≠ ∞} := by
    refine measure_congr ?_
    filter_upwards [hno] with ω hω
    exact propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω b h⟩⟩
  rw [hinter, measure_Iic_prod_eq_zero hξ hN] at hprod
  have h1 : Kallenberg.Internal.PointProcesses.expNegENN (b * μ {w | f w = 0}) = 1 :=
    (ENNReal.mul_eq_left hpos (measure_ne_top _ _)).1 hprod.symm
  have h2 := Kallenberg.Internal.PointProcesses.min_le_two_mul_oneSubExpNeg (b * μ {w | f w = 0})
  rw [Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_expNegENN, h1, tsub_self, mul_zero, nonpos_iff_eq_zero] at h2
  have h3 : (b : ℝ≥0∞) * μ {w | f w = 0} = 0 := by
    rcases min_choice ((b : ℝ≥0∞) * μ {w | f w = 0}) 1 with h | h
    · rwa [h] at h2
    · rw [h] at h2
      exact absurd h2 one_ne_zero
  exact (mul_eq_zero.1 h3).resolve_left (ENNReal.coe_ne_zero.2 hb.ne')

/-- The killing time read on a point measure: the supremum of the levels of a dense sequence without
points of `K` up to them. -/
private noncomputable def killingTime (K : Set E) (ρ : Measure (ℝ≥0 × E)) : ℝ≥0∞ :=
  ⨆ n : ℕ, if ρ (Set.Iic (TopologicalSpace.denseSeq ℝ≥0 n) ×ˢ K) = 0 then (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) else 0

private lemma measurable_killingTime {K : Set E} (hK : MeasurableSet K) : Measurable (killingTime K) := by
  refine Measurable.iSup fun n ↦ Measurable.ite ?_ measurable_const measurable_const
  exact (Measure.measurable_coe (measurableSet_Iic.prod hK)) (measurableSet_singleton 0)

private lemma killingTime_eq {K : Set E} {ρ : Measure (ℝ≥0 × E)} {z : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, ρ (Set.Iic t ×ˢ K) = 0 ↔ (t : ℝ≥0∞) < z) : killingTime K ρ = z := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (le_of_forall_lt fun y hy ↦ ?_)
  · split_ifs with h1
    · exact ((h _).1 h1).le
    · exact bot_le
  · obtain ⟨r, hyr, hrz⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hy
    obtain ⟨s, hrs, hsz⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hrz
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (Set.nonempty_Ioo.2 (ENNReal.coe_lt_coe.1 hrs))
    refine (hyr.trans (ENNReal.coe_lt_coe.2 hn.1)).trans_le (le_iSup_of_le n ?_)
    rw [ite_eq_left ((h _).2 ((ENNReal.coe_lt_coe.2 hn.2).trans hsz))]

/-- Let `ξ` be a Poisson process on `ℝ≥0 × E` with intensity `λ ⊗ μ`, let `f : E → [0, ∞]` be
measurable, and let `T_t = c t + ∫_{[0, t] × E} f dξ`. Suppose that almost surely `T_t < ∞` exactly
for `t < Z`, for a positive random time `Z`, and that no point of `ξ` with `f = 0` occurs before
`Z`. Then `T` is a generalized subordinator with drift `c` and Lévy measure the image of `μ` by `f`.
-/
theorem ExcursionKilling.hasExtendedSubordinatorCharacteristics_of_isPoissonProcess [SigmaFinite μ]
    (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod μ) P) (hf : Measurable f) {c : ℝ≥0} {T : ℝ≥0 → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    (hT : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, T t ω = c * t + ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω)
    (hZ : ∀ᵐ ω ∂P, 0 < Z ω) (hTZ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, T t ω ≠ ∞ ↔ (t : ℝ≥0∞) < Z ω)
    (hno : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < Z ω → ξ ω (Set.Iic t ×ˢ {w | f w = 0}) = 0) :
    HasExtendedSubordinatorCharacteristics T c (μ.map f) P := by
  have : IsProbabilityMeasure P := Kallenberg.isProbabilityMeasure_of_isPoissonProcess hξ
  have hsum : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω ≠ ∞ ↔ (t : ℝ≥0∞) < Z ω := by
    filter_upwards [hT, hTZ] with ω h1 h2 t
    rw [← h2 t, h1 t, ENNReal.add_ne_top]
    exact ⟨fun h ↦ ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top, h⟩, fun h ↦ h.2⟩
  have hfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < Z ω → ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω ≠ ∞ :=
    hsum.mono fun ω h t ↦ (h t).2
  have hmin := lintegral_min_one_lt_top hξ hf hZ hfin
  have hzero : μ {w | f w = 0} = 0 := by
    refine measure_eq_zero_of_sum hξ hf hZ hfin ?_
    filter_upwards [hsum, hno] with ω h1 h2 t ht
    exact h2 t ((h1 t).1 ht)
  let K : Set E := {w | f w = ∞}
  have hK : MeasurableSet K := hf (measurableSet_singleton ∞)
  have hKfin : μ K ≠ ∞ := by
    refine ne_top_of_le_ne_top hmin.ne ?_
    rw [← setLIntegral_one]
    refine (setLIntegral_mono' hK fun w hw ↦ ?_).trans (setLIntegral_le_lintegral K _)
    rw [show f w = ∞ from hw]
    simp
  have hKm : MeasurableSet ((Set.univ : Set ℝ≥0) ×ˢ K) := MeasurableSet.univ.prod hK
  have hKcm : MeasurableSet ((Set.univ : Set ℝ≥0) ×ˢ Kᶜ) := MeasurableSet.univ.prod hK.compl
  -- the points with a finite value
  have hξ' : IsPoissonProcess (fun ω ↦ (ξ ω).restrict (Set.univ ×ˢ Kᶜ)) (lebesgueNNReal.prod (μ.restrict Kᶜ)) P := by
    have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
    have h := Kallenberg.Internal.PointProcesses.isPoissonProcess_restrict hξ hKcm
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h
  have hp : ∀ᵐ w ∂μ.restrict Kᶜ, 0 < f w ∧ f w < ∞ := by
    have h1 : ∀ᵐ w ∂μ, f w ≠ 0 := by simpa [ae_iff] using hzero
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hK.compl] with w hw1 hw2
    exact ⟨pos_iff_ne_zero.2 hw1, lt_top_iff_ne_top.2 hw2⟩
  have hi : ∫⁻ w, min (f w) 1 ∂(μ.restrict Kᶜ) < ∞ := (setLIntegral_le_lintegral _ _).trans_lt hmin
  obtain ⟨hYsub, hYae, hYchar⟩ := PoissonLengths.finite_jumps hξ' hf hp hi c
  -- the points with an infinite value
  have hcount : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (ξ ω).restrict (Set.univ ×ˢ K) (Set.Iic t ×ˢ K) = 0 ↔ (t : ℝ≥0∞) < Z ω := by
    filter_upwards [hsum, hYae] with ω h1 h2 t
    have hA : MeasurableSet (Set.Iic t ×ˢ (Set.univ : Set E)) := measurableSet_Iic.prod MeasurableSet.univ
    have hsplit := lintegral_inter_add_sdiff (μ := ξ ω) (fun p : ℝ≥0 × E ↦ f p.2) (Set.Iic t ×ˢ Set.univ) hKcm
    have hdiff : (Set.Iic t ×ˢ Set.univ) \ (Set.univ ×ˢ Kᶜ) = Set.Iic t ×ˢ K := by
      ext p
      simp
    have hfinite : ∫⁻ p in (Set.Iic t ×ˢ Set.univ) ∩ (Set.univ ×ˢ Kᶜ), f p.2 ∂ξ ω ≠ ∞ := by
      rw [← Measure.restrict_restrict hA]
      have h3 := h2.2.2 t
      exact (ENNReal.add_ne_top.1 (h3 ▸ ENNReal.ofReal_ne_top)).2
    have htop : ∫⁻ p in Set.Iic t ×ˢ K, f p.2 ∂ξ ω = ∞ * ξ ω (Set.Iic t ×ˢ K) := by
      rw [← setLIntegral_const]
      exact setLIntegral_congr_fun (measurableSet_Iic.prod hK) fun p hp ↦ hp.2
    rw [Measure.restrict_apply (measurableSet_Iic.prod hK),
      Set.inter_eq_self_of_subset_left (Set.prod_mono (Set.subset_univ _) subset_rfl), ← h1 t, ← hsplit, hdiff, htop,
      ENNReal.add_ne_top]
    constructor
    · intro h
      exact ⟨hfinite, by simp [h]⟩
    · rintro ⟨-, h⟩
      by_contra hne
      exact h (ENNReal.top_mul hne)
  have hζ : ∀ᵐ ω ∂P, killingTime K ((ξ ω).restrict (Set.univ ×ˢ K)) = Z ω := hcount.mono fun ω h ↦ killingTime_eq h
  have hKr : Measurable fun ω ↦ (ξ ω).restrict (Set.univ ×ˢ K) :=
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hKm).comp hξ.measurable
  have hmapK : (μ.map f) {∞} = μ K := Measure.map_apply hf (measurableSet_singleton ∞)
  refine ⟨(Measure.map_apply hf (measurableSet_singleton 0)).trans hzero,
    fun t ω ↦ ((c : ℝ≥0∞) * t + ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂(ξ ω).restrict (Set.univ ×ˢ Kᶜ)).toReal,
    fun ω ↦ killingTime K ((ξ ω).restrict (Set.univ ×ˢ K)), (μ K).toNNReal, ?_, ?_, ?_⟩
  · rw [hmapK, ENNReal.coe_toNNReal hKfin]
  · refine ⟨hYsub, hYae.mono fun ω h ↦ h.1, hYae.mono fun ω h ↦ h.2.1, ((measurable_killingTime hK).comp hKr).aemeasurable, ?_, ?_, ?_⟩
    · intro t
      have h1 : P {ω | (t : ℝ≥0∞) < killingTime K ((ξ ω).restrict (Set.univ ×ˢ K))} = P {ω | ξ ω (Set.Iic t ×ˢ K) = 0} := by
        refine measure_congr ?_
        filter_upwards [hζ, hcount] with ω h1 h2
        have h3 := h2 t
        rw [Measure.restrict_apply (measurableSet_Iic.prod hK),
          Set.inter_eq_self_of_subset_left (Set.prod_mono (Set.subset_univ _) subset_rfl)] at h3
        refine propext ?_
        rw [h1, h3]
      rw [h1, measure_Iic_prod_eq_zero hξ hK,
        Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_exp_of_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hKfin), ENNReal.toReal_mul,
        ENNReal.coe_toReal, ENNReal.coe_toNNReal_eq_toReal, mul_comm]
    · have hind := Kallenberg.Internal.InfinitelyDivisible.indepFun_restrict_poisson hξ hKm hKcm
        (Set.disjoint_left.2 fun p h1 h2 ↦ h2.2 h1.2)
      refine hind.comp (φ := killingTime K)
        (ψ := fun ρ (t : ℝ≥0) ↦ ((c : ℝ≥0∞) * t + ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ρ).toReal) (measurable_killingTime hK) ?_
      refine measurable_pi_iff.2 fun t ↦ ENNReal.measurable_toReal.comp (Measurable.const_add ?_ _)
      simp_rw [← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ : MeasurableSet (Set.Iic t ×ˢ (Set.univ : Set E)))]
      exact Measure.measurable_lintegral ((hf.comp measurable_snd).indicator (measurableSet_Iic.prod MeasurableSet.univ))
    · filter_upwards [hζ, hcount, hYae, hT, hTZ] with ω h1 h2 h3 h4 h5 t
      rw [h1]
      refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
      · have h6 := (h2 t).2 ht
        rw [Measure.restrict_apply (measurableSet_Iic.prod hK),
          Set.inter_eq_self_of_subset_left (Set.prod_mono (Set.subset_univ _) subset_rfl)] at h6
        have hA : MeasurableSet (Set.Iic t ×ˢ (Set.univ : Set E)) := measurableSet_Iic.prod MeasurableSet.univ
        have hdiff : (Set.Iic t ×ˢ Set.univ) \ (Set.univ ×ˢ Kᶜ) = Set.Iic t ×ˢ K := by
          ext p
          simp
        rw [h3.2.2 t, h4 t, Measure.restrict_restrict hA,
          ← lintegral_inter_add_sdiff (fun p : ℝ≥0 × E ↦ f p.2) (Set.Iic t ×ˢ Set.univ) hKcm, hdiff,
          setLIntegral_measure_zero _ _ h6, add_zero]
      · by_contra hne
        exact ht.not_gt ((h5 t).1 hne)
  · have h1 : ((μ.map f).restrict {∞}ᶜ).map ENNReal.toReal = (μ.restrict Kᶜ).map fun w ↦ (f w).toReal := by
      rw [Measure.restrict_map hf (measurableSet_singleton ∞).compl, Measure.map_map ENNReal.measurable_toReal hf]
      rfl
    rw [h1]
    exact hYchar

end Poisson

/-! ### The inverse of an excursion local time -/

section InverseLocalTime

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {ν : Measure (CadlagPath S)} {c : ℝ≥0} {L : ℝ≥0 → Ω → ℝ}

private lemma timeToENNReal_ne_top_iff (t : WithTop ℝ≥0) : timeToENNReal t ≠ ∞ ↔ t ≠ ⊤ := by
  cases t with
  | top => exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd rfl h⟩
  | coe t => exact ⟨fun _ ↦ WithTop.coe_ne_top, fun _ ↦ ENNReal.coe_ne_top⟩

omit [IsProbabilityMeasure P] in
/-- Almost surely every point of an excursion point process at a level up to the terminal value of
the local time is an excursion of positive length. -/
theorem ExcursionKilling.ae_length_pos {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {π : Ω' → Ω}
    {ξ : Ω' → Measure (ℝ≥0 × CadlagPath S)} (hξ : IsExcursionPointProcess a X ν L P π ξ P') :
    ∀ᵐ ω ∂P', ∀ᵐ p ∂ξ ω, (p.1 : ℝ≥0∞) ≤ terminalValue L (π ω) → 0 < p.2.excursionLength a := by
  have : StandardBorelSpace (CadlagPath S) := (Kallenberg.standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  filter_upwards [hξ.ae_restrict_eq] with ω hω
  have hR : MeasurableSet ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ terminalValue L (π ω)} ×ˢ (Set.univ : Set (CadlagPath S))) :=
    (measurableSet_le measurable_coe_nnreal_ennreal measurable_const).prod MeasurableSet.univ
  have h1 : ∀ᵐ p ∂(X (π ω)).excursionPointMeasure a fun t ↦ L t (π ω), 0 < p.2.excursionLength a := by
    have : Countable (gapStarts ((X (π ω)).timesAt a)) := (countable_gapStarts _).to_subtype
    refine Measure.ae_sum_iff.2 fun s ↦ ?_
    rw [ae_dirac_eq, eventually_pure]
    exact (excursionFrom_mem_excursionPaths s.2).1.1
  rw [← hω, ae_restrict_iff' hR] at h1
  filter_upwards [h1] with p hp hle
  exact hp ⟨hle, Set.mem_univ _⟩

omit [PolishSpace S] [BorelSpace S] [IsProbabilityMeasure P] in
/-- The terminal value of an excursion local time is almost surely positive, for a process started
at `a`. -/
theorem ExcursionKilling.ae_terminalValue_pos (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsExcursionLocalTime 𝓕 P a X ν c L) :
    ∀ᵐ ω ∂P, 0 < terminalValue L ω := by
  filter_upwards [h0, hL.ae_zero, hL.ae_monotone, hL.ae_continuous, hL.ae_support_eq] with ω h1 h2 h3 h4 h5
  exact (ENNReal.ofReal_pos.2 (ClockSupport.pos_of_pos h2 h3 h4 h5 h1 one_pos)).trans_le (le_iSup (fun t ↦ ENNReal.ofReal (L t ω)) 1)

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Theorem 29.13 (i), first part: let `X` start at `a`, with excursion local time
`L`, excursion law `ν` and constant `c`, and let `ξ` be an excursion point process, on an extension
of the probability space. Then `T = L⁻¹` is a generalized subordinator, on this extension, with
drift `c` and Lévy measure the image of `ν` by the length, on `(0, ∞]`. In particular it is killed
at the rate `ν {l = ∞}`. The regenerative property enters only through the existence of `ξ`. If `a`
is absorbing, then `ν = 0` and `T_s = c s`. -/
theorem hasExtendedSubordinatorCharacteristics_inverseRate (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {π : Ω' → Ω} {ξ : Ω' → Measure (ℝ≥0 × CadlagPath S)}
    (hξ : IsExcursionPointProcess a X ν L P π ξ P') :
    HasExtendedSubordinatorCharacteristics (fun s ω ↦ timeToENNReal (inverseRate L (s : ℝ) (π ω))) c (ν.map (CadlagPath.excursionLength a)) P' := by
  have : SigmaFinite ν := hξ.sigmaFinite
  have hl : AEMeasurable (CadlagPath.excursionLength a) ν := aemeasurable_excursionLength ν
  have hfm : Measurable (hl.mk _) := hl.measurable_mk
  have hlen := InverseLaplace.ae_length_mk hξ hfm hl.ae_eq_mk
  rw [Measure.map_congr hl.ae_eq_mk]
  refine ExcursionKilling.hasExtendedSubordinatorCharacteristics_of_isPoissonProcess (Z := fun ω ↦ terminalValue L (π ω))
    hξ.isPoissonProcess hfm ?_ ?_ ?_ ?_
  · filter_upwards [ae_inverseRate_eq_add_lintegral h0 hL hξ, hlen] with ω h1 h2 t
    rw [h1 t, lintegral_congr_ae (ae_restrict_of_ae h2)]
  · exact hξ.measurePreserving.quasiMeasurePreserving.ae (ExcursionKilling.ae_terminalValue_pos h0 hL)
  · exact ae_of_all _ fun ω t ↦ (timeToENNReal_ne_top_iff _).trans (inverseRate_ne_top_iff_lt_terminalValue L t (π ω))
  · filter_upwards [hlen, ExcursionKilling.ae_length_pos hξ] with ω h1 h2 t ht
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h1, h2] with p hp1 hp2 hmem
    have h3 := hp2 ((ENNReal.coe_le_coe.2 hmem.1).trans ht.le)
    rw [hp1] at h3
    exact h3.ne' hmem.2

end InverseLocalTime

end Kallenberg.Internal.LocalTime
