/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Auxiliary results: Entropy as a sum, finite entropy, trivial conditioning

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConditionalInformation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

/-- For `p ∈ [0, 1]`, the product `negLog p * ofReal p` is `ofReal (negMulLog p)`, with the
convention at `p = 0`. -/
private lemma negLog_mul_ofReal_eq_ofReal_negMulLog {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ENNReal.negLog p * ENNReal.ofReal p = ENNReal.ofReal (Real.negMulLog p) := by
  rcases eq_or_lt_of_le hp0 with h | hp
  · subst p
    simp [ENNReal.negLog, Real.negMulLog]
  · have hlog : Real.log p ≤ 0 := Real.log_nonpos hp.le hp1
    rw [ENNReal.negLog, Real.negMulLog_def]
    simp only [not_le.mpr hp, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (neg_nonneg.mpr hlog)]
    congr 1
    ring

/-- [kallenberg2021], before Theorem 25.29: `H(X) = - ∑_j p_j log p_j`, with `0 log 0 = 0`. -/
theorem entropy_eq_tsum_negMulLog {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {X : Ω → S} (hX : Measurable X) :
    entropy P X = ∑' j, ENNReal.ofReal (Real.negMulLog (P.real (X ⁻¹' {j}))) := by
  let G : S → ℝ≥0∞ := fun j ↦ ENNReal.negLog (P.real (X ⁻¹' {j}))
  have hG : Measurable G := measurable_of_countable G
  have hinfo : information P X = fun ω ↦ G (X ω) := rfl
  rw [entropy, hinfo, ← lintegral_map hG hX, lintegral_countable']
  congr 1 with j
  have hmeas : MeasurableSet (X ⁻¹' {j}) := hX (measurableSet_singleton j)
  have hmap : (P.map X) {j} = ENNReal.ofReal (P.real (X ⁻¹' {j})) := by
    rw [Measure.map_apply hX (measurableSet_singleton j)]
    simp [Measure.real]
  rw [hmap]
  have hp0 : 0 ≤ P.real (X ⁻¹' {j}) := measureReal_nonneg
  have hp1 : P.real (X ⁻¹' {j}) ≤ 1 := by
    calc P.real (X ⁻¹' {j}) ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _) (by simp)
      _ = 1 := by simp [measureReal_def]
  exact negLog_mul_ofReal_eq_ofReal_negMulLog hp0 hp1

/-- [kallenberg2021], after Theorem 25.29: the entropy of a random element of a finite space is
finite. -/
theorem entropy_lt_top_of_finite {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Finite S]
    {X : Ω → S} (hX : Measurable X) : entropy P X < ∞ := by
  classical
  have : Fintype S := Fintype.ofFinite S
  rw [entropy_eq_tsum_negMulLog hX, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.ofReal_lt_top

/-- Given the trivial σ-field, the conditional information is the information. -/
theorem condInformation_bot {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {X : Ω → S} (hX : Measurable X) : condInformation ⊥ P X =ᵐ[P] information P X := by
  refine Eventually.of_forall fun ω ↦ ?_
  simp only [condInformation, information]
  congr 1
  have hA : MeasurableSet (X ⁻¹' {X ω}) := hX (measurableSet_singleton (X ω))
  have h := congr_fun (condExp_bot (μ := P) ((X ⁻¹' {X ω}).indicator fun _ ↦ (1 : ℝ))) ω
  rw [h]
  exact integral_indicator_one (μ := P) hA

/-- `ENNReal.negLog 1 = 0`. -/
theorem negLog_one : ENNReal.negLog (1 : ℝ) = 0 := by
  simp [ENNReal.negLog]

/-- For `r ≥ 0`, `-log x > r` iff `x < e^{-r}`, with the convention `-log x = ∞` for `x ≤ 0`. -/
theorem ofReal_lt_negLog_iff {x r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal r < ENNReal.negLog x ↔ x < Real.exp (-r) := by
  by_cases hx : x ≤ 0
  · have hlt : 0 < Real.exp (-r) := Real.exp_pos _
    simp [ENNReal.negLog, hx, ENNReal.ofReal_lt_top, hx.trans_lt hlt]
  · have hxpos : 0 < x := not_le.mp hx
    simp only [ENNReal.negLog, hx, ↓reduceIte]
    rw [ENNReal.ofReal_lt_ofReal_iff']
    constructor
    · rintro ⟨hle, _⟩
      rw [← Real.log_lt_iff_lt_exp hxpos]
      linarith
    · intro hlt
      have hlog : Real.log x < -r := (Real.log_lt_iff_lt_exp hxpos).mpr hlt
      exact ⟨by linarith, by linarith⟩

/-- On `[0, 1]`, `-log (x y) = -log x + -log y`, with the convention `-log 0 = ∞`. -/
theorem negLog_mul_eq_add {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ENNReal.negLog (x * y) = ENNReal.negLog x + ENNReal.negLog y := by
  rcases eq_or_lt_of_le hx0 with rfl | hx
  · simp [ENNReal.negLog]
  rcases eq_or_lt_of_le hy0 with rfl | hy
  · simp [ENNReal.negLog]
  have hxy : 0 < x * y := mul_pos hx hy
  have hxlog : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
  have hylog : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1
  rw [ENNReal.negLog, ENNReal.negLog, ENNReal.negLog]
  simp only [not_le.mpr hx, not_le.mpr hy, not_le.mpr hxy, ↓reduceIte]
  rw [Real.log_mul hx.ne' hy.ne', ← ENNReal.ofReal_add (neg_nonneg.mpr hxlog) (neg_nonneg.mpr hylog)]
  congr 1
  ring

/-- `ENNReal.negLog` is continuous at every positive real number. -/
theorem continuousAt_negLog {x : ℝ} (hx : 0 < x) :
    ContinuousAt (ENNReal.negLog : ℝ → ℝ≥0∞) x := by
  have hcont : ContinuousAt (fun y : ℝ ↦ ENNReal.ofReal (-Real.log y)) x :=
    ENNReal.continuous_ofReal.continuousAt.comp ((Real.continuousAt_log hx.ne').neg)
  refine hcont.congr ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [ENNReal.negLog]
  simp [not_le.mpr hy]

/-- For a countably valued random element, the probability of the realized value is almost surely
positive. -/
theorem ae_pos_measureReal_preimage_singleton {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {X : Ω → S} (hX : Measurable X) :
    ∀ᵐ ω ∂P, 0 < P.real (X ⁻¹' {X ω}) := by
  have _ := hX
  have hall : ∀ᵐ ω ∂P, ∀ j : S, X ω = j → 0 < P.real (X ⁻¹' {j}) := by
    rw [ae_all_iff]
    intro j
    by_cases hp : P.real (X ⁻¹' {j}) = 0
    · have hzero : P (X ⁻¹' {j}) = 0 := by
        rw [← measureReal_eq_zero_iff]
        exact hp
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with ω hω hωj
      exact absurd hωj hω
    · have hpos : 0 < P.real (X ⁻¹' {j}) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
      exact Eventually.of_forall fun _ _ ↦ hpos
  filter_upwards [hall] with ω hω
  exact hω (X ω) rfl

/-- The conditional information of a countably valued random element is measurable. -/
theorem measurable_condInformation {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (𝓕 : MeasurableSpace Ω) {X : Ω → S} (hX : Measurable[m] X) :
    Measurable[m] (condInformation 𝓕 P X) := by
  let g : S → Ω → ℝ := fun j ↦ P⟦X ⁻¹' {j} | 𝓕⟧
  have hg : ∀ j, Measurable[m] (g j) := by
    intro j
    by_cases h𝓕 : 𝓕 ≤ m
    · have hsm : StronglyMeasurable[𝓕] (g j) := stronglyMeasurable_condExp
      exact (hsm.mono h𝓕).measurable
    · have hzero : g j = 0 := by
        simp only [g, condExp_of_not_le h𝓕]
      rw [hzero]
      exact measurable_const
  have hsum : condInformation 𝓕 P X =
      fun ω ↦ ∑' j, (X ⁻¹' {j}).indicator (fun ω ↦ ENNReal.negLog (g j ω)) ω := by
    funext ω
    rw [condInformation]
    change ENNReal.negLog (g (X ω) ω) = _
    rw [tsum_eq_single (X ω)]
    · simp
    · intro j hj
      have hmem : ω ∉ X ⁻¹' {j} := by
        simpa [Set.mem_preimage, eq_comm] using hj
      simp [Set.indicator_of_notMem hmem]
  rw [hsum]
  refine @Measurable.tsum Ω ℝ≥0∞ S m _ _ _ _ _ _ _ _
    (SummationFilter.unconditional S) _ _
    (fun j ω ↦ (X ⁻¹' {j}).indicator (fun ω ↦ ENNReal.negLog (g j ω)) ω) ?_
  intro j
  exact (Kallenberg.Internal.PointProcesses.measurable_negLog.comp (hg j)).indicator (hX (measurableSet_singleton j))

end Kallenberg.Internal.ErgodicTheory
