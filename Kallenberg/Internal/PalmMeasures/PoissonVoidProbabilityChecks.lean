/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.PalmExpNeg
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExponential
public import Kallenberg.Internal.PointProcesses.PoissonLaplaceMoments

/-! # Condition (Σ) for Poisson processes and for a fixed point

Checks of the definitions `condVoidProb` and `HasPosCondVoidProb`, stated in
`Kallenberg.PalmMeasures.CompoundCampbell`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- The probability that a Poisson process has no point in a measurable set `B` is `e^{-λ B}`. -/
private lemma measure_eq_zero_of_isPoissonProcess
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure S} {lam : Measure S}
    (hξ : IsPoissonProcess ξ lam P) {B : Set S} (hB : MeasurableSet B) :
    P {ω | ξ ω B = 0} = ENNReal.ofReal (ENNReal.expNeg (lam B)) := by
  have hposmeas : MeasurableSet {ω | 0 < ξ ω B} :=
    measurableSet_lt measurable_const ((Measure.measurable_coe hB).comp hξ.measurable)
  have hcompl : {ω | ξ ω B = 0} = {ω | 0 < ξ ω B}ᶜ := by
    ext ω
    change ξ ω B = 0 ↔ ¬ 0 < ξ ω B
    constructor
    · intro h hpos
      rw [h] at hpos
      exact lt_irrefl _ hpos
    · intro h
      exact le_antisymm (le_of_not_gt h) bot_le
  rw [hcompl, measure_compl hposmeas (measure_ne_top P _), measure_univ,
    Kallenberg.Internal.PointProcesses.measure_poisson_pos hξ hB,
    ofReal_expNeg_eq_one_sub_oneSubExpNeg]

/-- For a Poisson process, the conditional void probability `P(ξ B = 0 | 1_{Bᶜ} ξ)` is almost surely
the constant `e^{-λ B}`. -/
private lemma condVoidProb_poisson
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure S} {lam : Measure S}
    (hξ : IsPoissonProcess ξ lam P) {B : Set S} (hB : MeasurableSet B) :
    condVoidProb ξ B P =ᵐ[P] fun _ ↦ ENNReal.ofReal (ENNReal.expNeg (lam B)) := by
  let f : Ω → Measure S := fun ω ↦ (ξ ω).restrict B
  let g : Ω → Measure S := fun ω ↦ (ξ ω).restrict Bᶜ
  let Aevent : Set Ω := {ω | ξ ω B = 0}
  let c : ℝ≥0∞ := ENNReal.ofReal (ENNReal.expNeg (lam B))
  have hg_meas : Measurable g :=
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB.compl).comp hξ.measurable
  have hle : MeasurableSpace.comap g inferInstance ≤ ‹MeasurableSpace Ω› := hg_meas.comap_le
  have hAevent : MeasurableSet Aevent :=
    ((Measure.measurable_coe hB).comp hξ.measurable) (measurableSet_singleton 0)
  have hind : IndepFun f g P :=
    Kallenberg.Internal.InfinitelyDivisible.indepFun_restrict_poisson hξ hB hB.compl disjoint_compl_right
  let E0 : Set (Measure S) := {μ | μ Set.univ = 0}
  have hE0 : MeasurableSet E0 :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0)
  have hpre : f ⁻¹' E0 = Aevent := by
    ext ω
    simp [f, E0, Aevent]
  have hvoid : P (f ⁻¹' E0) = c := by
    rw [hpre]
    exact measure_eq_zero_of_isPoissonProcess hξ hB
  have hYmeas : Measurable[MeasurableSpace.comap g inferInstance] (fun _ : Ω => c) :=
    measurable_const
  have hXY : ∀ s, MeasurableSet[MeasurableSpace.comap g inferInstance] s →
      ∫⁻ ω in s, (fun _ : Ω => c) ω ∂P =
        ∫⁻ ω in s, Aevent.indicator (1 : Ω → ℝ≥0∞) ω ∂P := by
    intro s hs
    obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have h_ind := hind.measure_inter_preimage_eq_mul E0 C hE0 hC
    calc
      ∫⁻ ω in g ⁻¹' C, (fun _ : Ω => c) ω ∂P
          = c * P (g ⁻¹' C) := by rw [setLIntegral_const]
      _ = P (f ⁻¹' E0) * P (g ⁻¹' C) := by rw [hvoid]
      _ = P (f ⁻¹' E0 ∩ g ⁻¹' C) := h_ind.symm
      _ = P (Aevent ∩ g ⁻¹' C) := by rw [hpre]
      _ = ∫⁻ ω in Aevent ∩ g ⁻¹' C, (1 : ℝ≥0∞) ∂P := by
            simp
      _ = ∫⁻ ω in g ⁻¹' C, Aevent.indicator (1 : Ω → ℝ≥0∞) ω ∂P := by
            simpa using (setLIntegral_indicator hAevent (1 : Ω → ℝ≥0∞)).symm
  have hcond : (fun _ : Ω => c) =ᵐ[P]
      P⁻[Aevent.indicator (1 : Ω → ℝ≥0∞) | MeasurableSpace.comap g inferInstance] :=
    ae_eq_condLExp hle P _ hYmeas hXY
  simpa only [condVoidProb, g, Aevent, c] using hcond.symm

/-- Check of `condVoidProb` and `HasPosCondVoidProb`, [kallenberg2021], before Theorem 31.17: a
Poisson process with an intensity that is finite on bounded sets satisfies condition (Σ), since
`P(ξ B = 0 | 1_{Bᶜ} ξ) = e^{-λ B}`. A process with a fixed point does not satisfy it. -/
theorem condVoidProb_poisson_and_not_hasPosCondVoidProb_dirac
    {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → Measure S}
    [IsProbabilityMeasure P] {lam : Measure S} (hlam : lam.IsBoundedlyFinite)
    (hξ : IsPoissonProcess ξ lam P) :
    (∀ B, MeasurableSet B → condVoidProb ξ B P =ᵐ[P] fun _ ↦ ENNReal.ofReal (ENNReal.expNeg (lam B))) ∧
      HasPosCondVoidProb ξ P ∧
      ∀ s : S, ¬ HasPosCondVoidProb (fun _ : Ω ↦ Measure.dirac s) P := by
  have hmain : ∀ B, MeasurableSet B →
      condVoidProb ξ B P =ᵐ[P] fun _ ↦ ENNReal.ofReal (ENNReal.expNeg (lam B)) :=
    fun B hB ↦ condVoidProb_poisson hξ hB
  refine ⟨hmain, ?_, ?_⟩
  · intro B hB hBb
    filter_upwards [hmain B hB] with ω hω
    rw [hω]
    exact ENNReal.ofReal_pos.mpr
      ((Kallenberg.Internal.PointProcesses.expNeg_pos_iff (lam B)).2
        (hlam.measure_lt_top_of_isBounded hBb).ne)
  · intro s
    let ξd : Ω → Measure S := fun _ ↦ Measure.dirac s
    change ¬ HasPosCondVoidProb ξd P
    obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq (S := S) (Bornology.isBounded_singleton (x := s))
    let B : Set S := LocalizedSpace.seq S n
    have hB : MeasurableSet B := LocalizedSpace.measurableSet_seq n
    have hBb : Bornology.IsBounded B := LocalizedSpace.isBounded_seq n
    have hsmem : s ∈ B := hn (Set.mem_singleton s)
    have hdirac : ∀ ω : Ω, ξd ω B = 1 := fun _ ↦ Measure.dirac_apply_of_mem hsmem
    have hAempty : {ω : Ω | ξd ω B = 0} = ∅ := by
      ext ω
      simp [hdirac ω]
    have hXzero : ({ω : Ω | ξd ω B = 0}.indicator (1 : Ω → ℝ≥0∞)) = (0 : Ω → ℝ≥0∞) := by
      funext ω
      simp [hAempty]
    have hcondzero : condVoidProb ξd B P =ᵐ[P] (0 : Ω → ℝ≥0∞) := by
      have hcong := condLExp_congr_ae (P := P)
        (mΩ := MeasurableSpace.comap (fun ω ↦ (ξd ω).restrict Bᶜ) inferInstance)
        (X := {ω : Ω | ξd ω B = 0}.indicator (1 : Ω → ℝ≥0∞))
        (Y := (0 : Ω → ℝ≥0∞))
        (Filter.Eventually.of_forall fun ω => congrFun hXzero ω)
      simpa [condVoidProb, condLExp_zero] using hcong
    intro hpos
    have hposB := hpos B hB hBb
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [hposB, hcondzero] with ω hω hzero
      rw [hzero] at hω
      exact (lt_irrefl (0 : ℝ≥0∞)) hω
    rw [ae_iff] at hfalse
    simp at hfalse

end Kallenberg.Internal.PalmMeasures
