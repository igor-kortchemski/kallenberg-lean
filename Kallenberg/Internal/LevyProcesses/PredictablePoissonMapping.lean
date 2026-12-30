/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.BrownianCalculus.ConditionalLawChecks
public import Kallenberg.Internal.BrownianCalculus.PoissonCompensatorReduction
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PointMeasure

/-! # The exponential formula for compensators, and the predictable mapping to Poisson

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.RandomTimeChange`.

* `lintegral_exp_compensated_eq_one`: the exponential formula
  `E exp (- ∫ F dξ) exp (∫ (1 - e^{-F}) dξh) = 1` for a predictable `F ≥ 0`, and
  `setLIntegral_exp_compensated_eq`, its conditional form after a time `s`.
* `isPoissonProcess_of_laplace`: a random measure with the Laplace functional of a Poisson process
  is a Poisson process.
* `isPoissonProcess_map_restrict_of_map_compensator_eq`: the predictable mapping to Poisson, on a
  predictable domain.

The space of marks need not be Borel. The pathwise identity behind the exponential formula, proved
for Borel marks for the conditional version in Chapter 19, is applied to the image of the point
measure by `(t, x) ↦ (t, F (t, x))`, which lives on a Borel space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

open Kallenberg.Internal.PointProcesses

/-! ### The pathwise identity, for marks in any localized space -/

section Pathwise

/-- The image of a point measure by a measurable map to a Borel space is a countable sum of unit
masses. -/
private lemma exists_map_eq_sum_dirac {X E : Type*} [MeasurableSpace X] [Bornology X] [LocalizedSpace X] [MeasurableSpace E]
    [StandardBorelSpace E] {μ : Measure X} (hpt : μ.IsPointMeasure) {Φ : X → E} (hΦ : Measurable Φ) :
    ∃ (ι : Type) (_ : Countable ι) (z : ι → E), μ.map Φ = Measure.sum fun i ↦ Measure.dirac (z i) := by
  classical
  let bE : Bornology E := { cobounded := ⊥, le_cofinite := bot_le }
  have hbd (B : Set E) : Bornology.IsBounded B := by
    change Bᶜ ∈ (⊥ : Filter E)
    exact mem_bot
  have hloc : LocalizedSpace E := ⟨fun _ ↦ Set.univ, monotone_const, fun _ ↦ MeasurableSet.univ, fun _ ↦ hbd _,
    fun B _ ↦ ⟨0, Set.subset_univ B⟩⟩
  let A : ℕ → Set X := disjointed (LocalizedSpace.seq X)
  have hAm (n : ℕ) : MeasurableSet (A n) := MeasurableSet.disjointed (fun k ↦ LocalizedSpace.measurableSet_seq k) n
  have hAb (n : ℕ) : Bornology.IsBounded (A n) := (LocalizedSpace.isBounded_seq n).subset (disjointed_subset _ n)
  have hAU : ⋃ n, A n = Set.univ := by rw [iUnion_disjointed, LocalizedSpace.iUnion_seq]
  have hval (n : ℕ) (B : Set E) (hB : MeasurableSet B) : ∃ k : ℕ, (μ.restrict (A n)).map Φ B = k := by
    rw [Measure.map_apply hΦ hB, Measure.restrict_apply (hΦ hB)]
    exact hpt _ ((hΦ hB).inter (hAm n)) ((hAb n).subset Set.inter_subset_right)
  have hex (n : ℕ) : ∃ (ι : Type) (_ : Countable ι) (z : ι → E),
      Measure.sum (fun i ↦ Measure.dirac (z i)) = (μ.restrict (A n)).map Φ := by
    have hp : ((μ.restrict (A n)).map Φ).IsPointMeasure := fun B hB _ ↦ hval n B hB
    exact exists_sum_dirac_of_isPointMeasure (isBoundedlyFinite_of_isPointMeasure hp) hp
  choose ι hι z hz using hex
  refine ⟨Σ n, ι n, inferInstance, fun p ↦ z p.1 p.2, ?_⟩
  ext B hB
  have h1 : μ.map Φ B = ∑' n, (μ.restrict (A n)).map Φ B := by
    have h2 : μ = Measure.sum fun n ↦ μ.restrict (A n) := by
      rw [← Measure.restrict_iUnion (disjoint_disjointed _) hAm, hAU, Measure.restrict_univ]
    rw [Measure.map_apply hΦ hB]
    conv_lhs => rw [h2]
    rw [Measure.sum_apply _ (hΦ hB)]
    exact tsum_congr fun n ↦ (Measure.map_apply hΦ hB).symm
  rw [h1, Measure.sum_apply _ hB]
  refine Eq.trans ?_ (ENNReal.tsum_sigma fun n i ↦ Measure.dirac (z n i) B).symm
  exact tsum_congr fun n ↦ by rw [← hz n, Measure.sum_apply _ hB]

variable {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- The pathwise identity: `ξ` is a point measure with at most one point at each time, `ν` has no
mass at fixed times, `F ≥ 0` and `G = 1 - e^{-F}`. With `N_t = ∫_{[0, t]} F dξ` and
`L_t = ∫_{[0, t]} G dν`,
`e^{-N_∞} e^{L_∞} + ∫ e^{-N_{t-}} e^{L_t} G dξ = 1 + ∫ e^{-N_{t-}} e^{L_t} G dν`. -/
private lemma pathwise_identity_of_isPointMeasure {F : ℝ≥0 × S → ℝ≥0∞} (hF : Measurable F) {ξ ν : Measure (ℝ≥0 × S)}
    (hpt : ξ.IsPointMeasure) (hle : ∀ s, ξ ({s} ×ˢ Set.univ) ≤ 1) (hfin : ∫⁻ p, ENNReal.oneSubExpNeg (F p) ∂ξ ≠ ∞)
    (hν : ∀ t, ν ({t} ×ˢ Set.univ) = 0) (hνfin : ∫⁻ p, ENNReal.oneSubExpNeg (F p) ∂ν ≠ ∞) :
    expNegENN (∫⁻ p, F p ∂ξ) * Internal.BrownianCalculus.expENN (∫⁻ p, ENNReal.oneSubExpNeg (F p) ∂ν) +
      ∫⁻ p, expNegENN (∫⁻ q in {q | q.1 < p.1}, F q ∂ξ) *
        Internal.BrownianCalculus.expENN (∫⁻ q in {q | q.1 ≤ p.1}, ENNReal.oneSubExpNeg (F q) ∂ν) * ENNReal.oneSubExpNeg (F p) ∂ξ =
      1 + ∫⁻ p, expNegENN (∫⁻ q in {q | q.1 < p.1}, F q ∂ξ) *
        Internal.BrownianCalculus.expENN (∫⁻ q in {q | q.1 ≤ p.1}, ENNReal.oneSubExpNeg (F q) ∂ν) * ENNReal.oneSubExpNeg (F p) ∂ν := by
  classical
  let Φ : ℝ≥0 × S → ℝ≥0 × ℝ≥0∞ := fun p ↦ (p.1, F p)
  have hΦ : Measurable Φ := measurable_fst.prodMk hF
  have hG : Measurable fun q : ℝ≥0 × ℝ≥0∞ ↦ ENNReal.oneSubExpNeg q.2 := measurable_oneSubExpNeg.comp measurable_snd
  have hmass (κ : Measure (ℝ≥0 × S)) (s : ℝ≥0) : κ.map Φ ({s} ×ˢ Set.univ) = κ ({s} ×ˢ Set.univ) := by
    rw [Measure.map_apply hΦ ((measurableSet_singleton s).prod MeasurableSet.univ)]
    rfl
  obtain ⟨ι, hι, z, hz⟩ := exists_map_eq_sum_dirac hpt hΦ
  have hinj : Function.Injective fun i ↦ (z i).1 := by
    intro i j hij
    by_contra hne
    have hA : MeasurableSet ({(z i).1} ×ˢ Set.univ : Set (ℝ≥0 × ℝ≥0∞)) := (measurableSet_singleton _).prod MeasurableSet.univ
    have h2 : (2 : ℝ≥0∞) ≤ ξ.map Φ ({(z i).1} ×ˢ Set.univ) := by
      rw [hz, Measure.sum_apply _ hA]
      refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum {i, j})
      have hij' : (z j).1 = (z i).1 := hij.symm
      rw [Finset.sum_pair hne, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA,
        Set.indicator_of_mem (show z i ∈ ({(z i).1} ×ˢ Set.univ : Set (ℝ≥0 × ℝ≥0∞)) from ⟨rfl, trivial⟩),
        Set.indicator_of_mem (show z j ∈ ({(z i).1} ×ˢ Set.univ : Set (ℝ≥0 × ℝ≥0∞)) from ⟨hij', trivial⟩)]
      norm_num
    rw [hmass] at h2
    exact absurd (h2.trans (hle _)) (by norm_num)
  have hGi (κ : Measure (ℝ≥0 × S)) :
      ∫⁻ q, ENNReal.oneSubExpNeg q.2 ∂κ.map Φ = ∫⁻ p, ENNReal.oneSubExpNeg (F p) ∂κ := lintegral_map hG hΦ
  have hlt (t : ℝ≥0) : ∫⁻ q in {q : ℝ≥0 × ℝ≥0∞ | q.1 < t}, q.2 ∂ξ.map Φ = ∫⁻ q in {q : ℝ≥0 × S | q.1 < t}, F q ∂ξ :=
    setLIntegral_map (measurable_fst measurableSet_Iio) measurable_snd hΦ
  have hleq (t : ℝ≥0) : ∫⁻ q in {q : ℝ≥0 × ℝ≥0∞ | q.1 ≤ t}, ENNReal.oneSubExpNeg q.2 ∂ν.map Φ =
      ∫⁻ q in {q : ℝ≥0 × S | q.1 ≤ t}, ENNReal.oneSubExpNeg (F q) ∂ν :=
    setLIntegral_map (measurable_fst measurableSet_Iic) hG hΦ
  have h := Internal.BrownianCalculus.expNegENN_lintegral_mul_expENN_add_lintegral_eq hinj measurable_snd (ν := ν.map Φ) hz (by rwa [hGi])
    (fun t ↦ by rw [hmass, hν]) (by rwa [hGi])
  simp only [hGi, hlt, hleq] at h
  have hum : Measurable fun t : ℝ≥0 ↦ expNegENN (∫⁻ q in {q : ℝ≥0 × S | q.1 < t}, F q ∂ξ) :=
    Antitone.measurable fun s t hst ↦ expNegENN_antitone
      (lintegral_mono_set fun q (hq : q.1 < s) ↦ lt_of_lt_of_le hq hst)
  have hcm : Measurable fun t : ℝ≥0 ↦
      Internal.BrownianCalculus.expENN (∫⁻ q in {q : ℝ≥0 × S | q.1 ≤ t}, ENNReal.oneSubExpNeg (F q) ∂ν) :=
    Internal.BrownianCalculus.measurable_expENN.comp
      (Monotone.measurable fun s t hst ↦ lintegral_mono_set fun q (hq : q.1 ≤ s) ↦ hq.trans hst)
  have hWm : Measurable fun q : ℝ≥0 × ℝ≥0∞ ↦ expNegENN (∫⁻ r in {r : ℝ≥0 × S | r.1 < q.1}, F r ∂ξ) *
      Internal.BrownianCalculus.expENN (∫⁻ r in {r : ℝ≥0 × S | r.1 ≤ q.1}, ENNReal.oneSubExpNeg (F r) ∂ν) *
        ENNReal.oneSubExpNeg q.2 :=
    ((hum.comp measurable_fst).mul (hcm.comp measurable_fst)).mul hG
  rw [lintegral_map measurable_snd hΦ, lintegral_map hWm hΦ, lintegral_map hWm hΦ] at h
  exact h

end Pathwise

/-! ### The exponential formula -/

section Exponential

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {ξ ξh : Ω → Measure (ℝ≥0 × S)}

/-- Step for [kallenberg2021], Theorem 15.15, the exponential formula: let `ξ` be a
quasi-left-continuous marked point process with compensator `ξh`, let `F ≥ 0` be predictable on
marks, with values in `[0, ∞]`, and let `U = 1 - e^{-F}`. If `∫ U dξh` is almost surely bounded by a
constant, then `E (exp (- ∫ F dξ) exp (∫ U dξh)) = 1`. The factor `exp (- ∫ F dξ)` is the product of
the `1 - U` over the points of `ξ`. The marks need not be in a Borel space. -/
theorem lintegral_exp_compensated_eq_one (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsMarkedPointProcess ξ P)
    (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) (hql : IsQuasiLeftContinuousMeasure 𝓕 P fun ω ↦ (ξ ω).fst)
    {F : ℝ≥0 → Ω → S → ℝ≥0∞} (hF : IsPredictableOnMarks 𝓕 F) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbound : ∀ᵐ ω ∂P, ∫⁻ p, ENNReal.oneSubExpNeg (F p.1 ω p.2) ∂ξh ω ≤ C) :
    ∫⁻ ω, expNegENN (∫⁻ p, F p.1 ω p.2 ∂ξ ω) *
      ENNReal.ofReal (Real.exp (∫⁻ p, ENNReal.oneSubExpNeg (F p.1 ω p.2) ∂ξh ω).toReal) ∂P = 1 := by
  have had := Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hξh
  have hpred := Kallenberg.Internal.Discounted.isPredictableMeasure_of_isCompensatorMeasure hξh
  let G : ℝ≥0 → Ω → S → ℝ≥0∞ := fun s ω x ↦ ENNReal.oneSubExpNeg (F s ω x)
  have hG : IsPredictableOnMarks 𝓕 G := measurable_oneSubExpNeg.comp hF
  let W : ℝ≥0 → Ω → S → ℝ≥0∞ := fun s ω x ↦ expNegENN (∫⁻ q in {q : ℝ≥0 × S | q.1 < s}, F q.1 ω q.2 ∂ξ ω) *
    Internal.BrownianCalculus.expENN (∫⁻ q in {q : ℝ≥0 × S | q.1 ≤ s}, G q.1 ω q.2 ∂ξh ω) * G s ω x
  have hW : IsPredictableOnMarks 𝓕 W := by
    have h1 : IsPredictableOnMarks (S := S) 𝓕 fun s ω _ ↦ expNegENN (∫⁻ q in {q : ℝ≥0 × S | q.1 < s}, F q.1 ω q.2 ∂ξ ω) :=
      Internal.BrownianCalculus.isPredictableOnMarks_of_measurable (Internal.BrownianCalculus.continuous_expNegENN.measurable.comp
        (Internal.BrownianCalculus.measurable_predictable_setLIntegral_lt hξh.source had hF))
    have h2 : IsPredictableOnMarks (S := S) 𝓕 fun s ω _ ↦
        Internal.BrownianCalculus.expENN (∫⁻ q in {q : ℝ≥0 × S | q.1 ≤ s}, G q.1 ω q.2 ∂ξh ω) :=
      Internal.BrownianCalculus.isPredictableOnMarks_of_measurable (Internal.BrownianCalculus.measurable_expENN.comp
        (Internal.BrownianCalculus.measurable_predictable_setLIntegral_le hξh.isMarkedRandomMeasure hpred hG))
    exact Measurable.mul (Measurable.mul h1 h2) hG
  have hGξ : ∀ᵐ ω ∂P, ∫⁻ p, G p.1 ω p.2 ∂ξ ω ≠ ∞ := by
    have h1 : ∫⁻ ω, markedLIntegral G ξ ω ∂P ≠ ∞ := by
      rw [Internal.BrownianCalculus.lintegral_markedLIntegral_eq_of_isCompensatorMeasure h𝓕 hξh hG]
      exact ne_top_of_le_ne_top hC ((lintegral_mono_ae hbound).trans (by simp))
    exact (ae_lt_top (Kallenberg.Internal.Discounted.measurable_markedLIntegral hξh.source hG) h1).mono fun _ h ↦ h.ne
  have hid : ∀ᵐ ω ∂P, expNegENN (∫⁻ p, F p.1 ω p.2 ∂ξ ω) * Internal.BrownianCalculus.expENN (∫⁻ p, G p.1 ω p.2 ∂ξh ω) +
      markedLIntegral W ξ ω = 1 + markedLIntegral W ξh ω := by
    filter_upwards [hξ.ae_isPointMeasure, hξ.ae_le_one,
      Internal.BrownianCalculus.ae_forall_measure_singleton_prod_eq_zero h𝓕 hξh hql, hbound, hGξ] with ω h1 h2 h3 h4 h5
    exact pathwise_identity_of_isPointMeasure (Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hF ω) h1 h2 h5 h3
      (ne_top_of_le_ne_top hC h4)
  have hfin : ∫⁻ ω, markedLIntegral W ξh ω ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (Internal.BrownianCalculus.expENN_ne_top C) hC) ((lintegral_mono_ae
      (g := fun _ ↦ Internal.BrownianCalculus.expENN C * C) ?_).trans (by simp))
    filter_upwards [hbound] with ω h4
    calc markedLIntegral W ξh ω ≤ ∫⁻ p, Internal.BrownianCalculus.expENN C * G p.1 ω p.2 ∂ξh ω := by
          refine lintegral_mono fun p ↦ ?_
          have h6 : Internal.BrownianCalculus.expENN (∫⁻ q in {q : ℝ≥0 × S | q.1 ≤ p.1}, G q.1 ω q.2 ∂ξh ω) ≤
              Internal.BrownianCalculus.expENN C :=
            Internal.BrownianCalculus.expENN_le ((setLIntegral_le_lintegral _ _).trans h4) hC
          calc W p.1 ω p.2 ≤ 1 * Internal.BrownianCalculus.expENN C * G p.1 ω p.2 :=
                mul_le_mul' (mul_le_mul' (expNegENN_le_one _) h6) le_rfl
            _ = _ := by rw [one_mul]
      _ = Internal.BrownianCalculus.expENN C * ∫⁻ p, G p.1 ω p.2 ∂ξh ω := lintegral_const_mul' _ _ (Internal.BrownianCalculus.expENN_ne_top C)
      _ ≤ Internal.BrownianCalculus.expENN C * C := mul_le_mul' le_rfl h4
  have hint := lintegral_congr_ae hid
  rw [lintegral_add_right _ (Kallenberg.Internal.Discounted.measurable_markedLIntegral hξh.source hW),
    lintegral_add_right _ (Kallenberg.Internal.Discounted.measurable_markedLIntegral hξh.isMarkedRandomMeasure hW),
    Internal.BrownianCalculus.lintegral_markedLIntegral_eq_of_isCompensatorMeasure h𝓕 hξh hW] at hint
  have h := (ENNReal.add_left_inj hfin).1 hint
  rw [lintegral_const, measure_univ, mul_one] at h
  exact h

/-- Step for [kallenberg2021], Theorem 15.15, the conditional form of the exponential formula: under
the hypotheses of `lintegral_exp_compensated_eq_one`, for the points after a time `s` and an event
`A` of `𝓕 s`, `E (exp (- ∫_{(s, ∞) × S} F dξ) exp (∫_{(s, ∞) × S} (1 - e^{-F}) dξh) ; A) = P A`. -/
theorem setLIntegral_exp_compensated_eq (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsMarkedPointProcess ξ P)
    (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) (hql : IsQuasiLeftContinuousMeasure 𝓕 P fun ω ↦ (ξ ω).fst)
    {F : ℝ≥0 → Ω → S → ℝ≥0∞} (hF : IsPredictableOnMarks 𝓕 F) {C : ℝ≥0∞} (hC : C ≠ ∞) {s : ℝ≥0}
    (hbound : ∀ᵐ ω ∂P, ∫⁻ p in Set.Ioi s ×ˢ Set.univ, ENNReal.oneSubExpNeg (F p.1 ω p.2) ∂ξh ω ≤ C)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, expNegENN (∫⁻ p in Set.Ioi s ×ˢ Set.univ, F p.1 ω p.2 ∂ξ ω) *
      ENNReal.ofReal (Real.exp (∫⁻ p in Set.Ioi s ×ˢ Set.univ, ENNReal.oneSubExpNeg (F p.1 ω p.2) ∂ξh ω).toReal) ∂P = P A := by
  classical
  have hAm : MeasurableSet A := 𝓕.le s A hA
  have hJm : MeasurableSet (Set.Ioi s ×ˢ Set.univ : Set (ℝ≥0 × S)) := measurableSet_Ioi.prod MeasurableSet.univ
  let F' : ℝ≥0 → Ω → S → ℝ≥0∞ := fun t ω x ↦ (Set.Ioi s ×ˢ A).indicator 1 (t, ω) * F t ω x
  have hF' : IsPredictableOnMarks 𝓕 F' := Measurable.mul (Internal.BrownianCalculus.isPredictableOnMarks_of_measurable
    (H := fun t ω ↦ (Set.Ioi s ×ˢ A).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) (t, ω))
    (Measurable.indicator (@measurable_const _ _ _ 𝓕.predictable (1 : ℝ≥0∞)) (measurableSet_predictable_Ioi_prod hA))) hF
  have hin {ω : Ω} (h : ω ∈ A) (p : ℝ≥0 × S) :
      F' p.1 ω p.2 = (Set.Ioi s ×ˢ Set.univ : Set (ℝ≥0 × S)).indicator (fun p ↦ F p.1 ω p.2) p := by
    by_cases hp : s < p.1 <;> simp [F', h, hp, Set.indicator_apply]
  have hinG {ω : Ω} (h : ω ∈ A) (p : ℝ≥0 × S) : ENNReal.oneSubExpNeg (F' p.1 ω p.2) =
      (Set.Ioi s ×ˢ Set.univ : Set (ℝ≥0 × S)).indicator (fun p ↦ ENNReal.oneSubExpNeg (F p.1 ω p.2)) p := by
    rw [hin h]
    by_cases hp : s < p.1 <;> simp [hp, oneSubExpNeg_zero]
  have hout {ω : Ω} (h : ω ∉ A) (p : ℝ≥0 × S) : F' p.1 ω p.2 = 0 := by simp [F', h]
  have h := lintegral_exp_compensated_eq_one h𝓕 hξ hξh hql hF' hC (by
    filter_upwards [hbound] with ω hω
    by_cases h : ω ∈ A
    · simp only [hinG h]
      rwa [lintegral_indicator hJm]
    · simp [hout h, oneSubExpNeg_zero])
  rw [← lintegral_add_compl _ hAm] at h
  have h1 : ∫⁻ ω in Aᶜ, expNegENN (∫⁻ p, F' p.1 ω p.2 ∂ξ ω) *
      ENNReal.ofReal (Real.exp (∫⁻ p, ENNReal.oneSubExpNeg (F' p.1 ω p.2) ∂ξh ω).toReal) ∂P = P Aᶜ := by
    rw [setLIntegral_congr_fun (g := fun _ ↦ 1) hAm.compl fun ω hω ↦ by
      simp [hout (show ω ∉ A from hω), oneSubExpNeg_zero, expNegENN_zero]]
    simp
  have h2 : ∫⁻ ω in A, expNegENN (∫⁻ p, F' p.1 ω p.2 ∂ξ ω) *
      ENNReal.ofReal (Real.exp (∫⁻ p, ENNReal.oneSubExpNeg (F' p.1 ω p.2) ∂ξh ω).toReal) ∂P =
      ∫⁻ ω in A, expNegENN (∫⁻ p in Set.Ioi s ×ˢ Set.univ, F p.1 ω p.2 ∂ξ ω) *
        ENNReal.ofReal (Real.exp (∫⁻ p in Set.Ioi s ×ˢ Set.univ, ENNReal.oneSubExpNeg (F p.1 ω p.2) ∂ξh ω).toReal) ∂P := by
    refine setLIntegral_congr_fun hAm fun ω hω ↦ ?_
    have e1 : ∫⁻ p, F' p.1 ω p.2 ∂ξ ω = ∫⁻ p in Set.Ioi s ×ˢ Set.univ, F p.1 ω p.2 ∂ξ ω :=
      (lintegral_congr (hin hω)).trans (lintegral_indicator hJm _)
    have e2 : ∫⁻ p, ENNReal.oneSubExpNeg (F' p.1 ω p.2) ∂ξh ω =
        ∫⁻ p in Set.Ioi s ×ˢ Set.univ, ENNReal.oneSubExpNeg (F p.1 ω p.2) ∂ξh ω :=
      (lintegral_congr (hinG hω)).trans (lintegral_indicator hJm _)
    simp only [e1, e2]
  rw [h1, h2, ← measure_univ (μ := P), ← measure_add_measure_compl hAm] at h
  exact (ENNReal.add_left_inj (measure_ne_top P _)).1 h

end Exponential

/-! ### Laplace functionals and Poisson processes -/

section LaplaceFunctional

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace T]

/-- Step for [kallenberg2021], Theorem 15.15: a random measure `η` with
`E exp (- ∫ f dη) = exp (- ∫ (1 - e^{-f}) dμ)` for every measurable `f ≥ 0` such that the integral
on the right is finite, where `μ` is σ-finite, is a Poisson process with intensity `μ`. -/
theorem isPoissonProcess_of_laplace {η : Ω → Measure T} (hη : Measurable η) {μ : Measure T} [SigmaFinite μ]
    (h : ∀ f : T → ℝ≥0∞, Measurable f → ∫⁻ t, ENNReal.oneSubExpNeg (f t) ∂μ ≠ ∞ →
      ∫⁻ ω, expNegENN (∫⁻ t, f t ∂η ω) ∂P = expNegENN (∫⁻ t, ENNReal.oneSubExpNeg (f t) ∂μ)) : IsPoissonProcess η μ P := by
  have hall (f : T → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ ω, expNegENN (∫⁻ t, f t ∂η ω) ∂P = expNegENN (∫⁻ t, ENNReal.oneSubExpNeg (f t) ∂μ) := by
    let B : ℕ → Set T := spanningSets μ
    have hBm (n : ℕ) : MeasurableSet (B n) := measurableSet_spanningSets μ n
    have hBd : Directed (· ⊆ ·) B := (monotone_spanningSets μ).directed_le
    have hsup (g : T → ℝ≥0∞) (κ : Measure T) : ∫⁻ t, g t ∂κ = ⨆ n, ∫⁻ t in B n, g t ∂κ := by
      rw [← setLIntegral_iUnion_of_directed _ hBd, iUnion_spanningSets, Measure.restrict_univ]
    have hmono (g : T → ℝ≥0∞) (κ : Measure T) : Monotone fun n ↦ ∫⁻ t in B n, g t ∂κ :=
      fun _ _ hnk ↦ lintegral_mono_set (monotone_spanningSets μ hnk)
    have hn (n : ℕ) : ∫⁻ ω, expNegENN (∫⁻ t in B n, f t ∂η ω) ∂P =
        expNegENN (∫⁻ t in B n, ENNReal.oneSubExpNeg (f t) ∂μ) := by
      have e : (fun t ↦ ENNReal.oneSubExpNeg ((B n).indicator f t)) = (B n).indicator fun t ↦ ENNReal.oneSubExpNeg (f t) := by
        funext t
        by_cases ht : t ∈ B n <;> simp [ht, oneSubExpNeg_zero]
      have h1 := h ((B n).indicator f) (hf.indicator (hBm n)) (by
        rw [e, lintegral_indicator (hBm n)]
        refine ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne ((lintegral_mono fun t ↦ oneSubExpNeg_le_one _).trans ?_)
        simp [B])
      rw [e, lintegral_indicator (hBm n)] at h1
      simpa only [lintegral_indicator (hBm n)] using h1
    have hmeas (n : ℕ) : Measurable fun ω ↦ expNegENN (∫⁻ t in B n, f t ∂η ω) := by
      have hm : Measurable fun κ : Measure T ↦ ∫⁻ t in B n, f t ∂κ := by
        simp only [← lintegral_indicator (hBm n)]
        exact Measure.measurable_lintegral (hf.indicator (hBm n))
      exact expNegENN_antitone.measurable.comp (hm.comp hη)
    have hfin0 : ∫⁻ ω, expNegENN (∫⁻ t in B 0, f t ∂η ω) ∂P ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun ω ↦ expNegENN_le_one _).trans (by simp))
    rw [lintegral_congr fun ω ↦ (congrArg expNegENN (hsup f (η ω))).trans (expNegENN_iSup (hmono f (η ω))),
      hsup (fun t ↦ ENNReal.oneSubExpNeg (f t)) μ, expNegENN_iSup (hmono (fun t ↦ ENNReal.oneSubExpNeg (f t)) μ),
      lintegral_iInf hmeas (fun n k hnk ω ↦ expNegENN_antitone (hmono _ _ hnk)) hfin0]
    exact iInf_congr hn
  refine Internal.BrownianCalculus.isConditionallyPoisson_bot_iff.1 ⟨hη, fun f hf ↦ ?_⟩
  rw [condExp_bot]
  refine .of_forall fun ω ↦ ?_
  simp only [← oneSubExpNeg_eq_ofReal]
  rw [Internal.BrownianCalculus.integral_expNeg_eq_toReal (g := fun ω ↦ ∫⁻ t, f t ∂η ω) ((Measure.measurable_lintegral hf).comp hη), hall f hf,
    expNegENN_eq_ofReal_expNeg, ENNReal.toReal_ofReal (expNeg_nonneg _)]

end LaplaceFunctional

/-! ### Predictable mapping to Poisson -/

section PredictableMapping

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]

/-- [kallenberg2021], Theorem 15.15, on a predictable domain: let `ξ` be a quasi-left-continuous
`S`-marked point process on `(0, ∞)` with compensator `ξh`, let `D` be a predictable set of triples
`((t, ω), x)`, and let `Y` be a predictable map to `T`. If the image under `Y` of the restriction of
`ξh` to `D` is almost surely the fixed σ-finite measure `μ`, then the image under `Y` of the
restriction of `ξ` to `D` is a Poisson process with intensity `μ`. -/
theorem isPoissonProcess_map_restrict_of_map_compensator_eq (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedPointProcess ξ P) (hξh : IsCompensatorMeasure 𝓕 P ξ ξh)
    (hql : IsQuasiLeftContinuousMeasure 𝓕 P fun ω ↦ (ξ ω).fst) {D : Set ((ℝ≥0 × Ω) × S)}
    (hD : MeasurableSet[𝓕.predictable.prod inferInstance] D) {Y : ℝ≥0 → Ω → S → T} (hY : IsPredictableOnMarks 𝓕 Y)
    {μ : Measure T} [SigmaFinite μ]
    (hμ : ∀ᵐ ω ∂P, ((ξh ω).restrict {p | ((p.1, ω), p.2) ∈ D}).map (fun p ↦ Y p.1 ω p.2) = μ) :
    IsPoissonProcess (fun ω ↦ ((ξ ω).restrict {p | ((p.1, ω), p.2) ∈ D}).map fun p ↦ Y p.1 ω p.2) μ P := by
  classical
  have hYω (ω : Ω) := Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hY ω
  have hD1 : IsPredictableOnMarks 𝓕 fun t ω x ↦ D.indicator (1 : (ℝ≥0 × Ω) × S → ℝ≥0∞) ((t, ω), x) :=
    Measurable.indicator (@measurable_const _ _ _ (𝓕.predictable.prod inferInstance) (1 : ℝ≥0∞)) hD
  have hDω (ω : Ω) : MeasurableSet {p : ℝ≥0 × S | ((p.1, ω), p.2) ∈ D} := by
    have h1 := Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hD1 ω (measurableSet_singleton 1)
    convert h1 using 1
    ext p
    simp [Set.indicator_apply]
  let Fof (f : T → ℝ≥0∞) : ℝ≥0 → Ω → S → ℝ≥0∞ := fun t ω x ↦
    D.indicator (1 : (ℝ≥0 × Ω) × S → ℝ≥0∞) ((t, ω), x) * f (Y t ω x)
  have hFof {f : T → ℝ≥0∞} (hf : Measurable f) : IsPredictableOnMarks 𝓕 (Fof f) := Measurable.mul hD1 (hf.comp hY)
  have hval (f : T → ℝ≥0∞) (ω : Ω) (p : ℝ≥0 × S) :
      Fof f p.1 ω p.2 = {p : ℝ≥0 × S | ((p.1, ω), p.2) ∈ D}.indicator (fun p ↦ f (Y p.1 ω p.2)) p := by
    by_cases hp : ((p.1, ω), p.2) ∈ D <;> simp [Fof, hp]
  have hmap {f : T → ℝ≥0∞} (hf : Measurable f) (κ : Measure (ℝ≥0 × S)) (ω : Ω) :
      ∫⁻ t, f t ∂(κ.restrict {p | ((p.1, ω), p.2) ∈ D}).map (fun p ↦ Y p.1 ω p.2) = ∫⁻ p, Fof f p.1 ω p.2 ∂κ := by
    simp only [hval]
    rw [lintegral_indicator (hDω ω), lintegral_map hf (hYω ω)]
  refine isPoissonProcess_of_laplace ?_ fun f hf hfin ↦ ?_
  · refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp only [← lintegral_indicator_one hB, hmap (measurable_one.indicator hB)]
    exact Kallenberg.Internal.Discounted.measurable_markedLIntegral hξh.source (hFof (measurable_one.indicator hB))
  · set c : ℝ≥0∞ := ∫⁻ t, ENNReal.oneSubExpNeg (f t) ∂μ with hc
    have hcomp : ∀ᵐ ω ∂P, ∫⁻ p, ENNReal.oneSubExpNeg (Fof f p.1 ω p.2) ∂ξh ω = c := by
      filter_upwards [hμ] with ω hω
      rw [hc, ← hω, hmap (f := fun t ↦ ENNReal.oneSubExpNeg (f t)) (measurable_oneSubExpNeg.comp hf)]
      refine lintegral_congr fun p ↦ ?_
      rw [hval f ω p, hval (fun t ↦ ENNReal.oneSubExpNeg (f t)) ω p]
      by_cases hp : ((p.1, ω), p.2) ∈ D <;> simp [hp, oneSubExpNeg_zero]
    have h := lintegral_exp_compensated_eq_one h𝓕 hξ hξh hql (hFof hf) hfin (hcomp.mono fun ω hω ↦ hω.le)
    simp only [hmap hf]
    have h1 : (∫⁻ ω, expNegENN (∫⁻ p, Fof f p.1 ω p.2 ∂ξ ω) ∂P) * ENNReal.ofReal (Real.exp c.toReal) = 1 := by
      rw [← h, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [hcomp] with ω hω
      rw [hω]
    have h2 : expNegENN c * ENNReal.ofReal (Real.exp c.toReal) = 1 := Internal.BrownianCalculus.expNegENN_mul_expENN hfin
    exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).1 (h1.trans h2.symm)

/-- [kallenberg2021], Theorem 15.15: let `ξ` be a quasi-left-continuous `S`-marked point process on
`(0, ∞)` with compensator `ξh`, and let `Y` be a predictable map from `Ω × ℝ₊ × S` to `T`. If the
image of `ξh` under `Y` is almost surely the fixed σ-finite measure `μ`, then the image of `ξ` under
`Y` is a Poisson process with intensity `μ`. Quasi-left-continuity is that of the projection of `ξ`
on the times: `ξ ({τ} × S) = 0` almost surely for every predictable time `τ`. The spaces `S` and `T`
need not be Borel. -/
theorem isPoissonProcess_map_of_map_compensator_eq (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedPointProcess ξ P) (hξh : IsCompensatorMeasure 𝓕 P ξ ξh)
    (hql : IsQuasiLeftContinuousMeasure 𝓕 P fun ω ↦ (ξ ω).fst) {Y : ℝ≥0 → Ω → S → T} (hY : IsPredictableOnMarks 𝓕 Y)
    {μ : Measure T} [SigmaFinite μ] (hμ : ∀ᵐ ω ∂P, (ξh ω).map (fun p ↦ Y p.1 ω p.2) = μ) :
    IsPoissonProcess (fun ω ↦ (ξ ω).map fun p ↦ Y p.1 ω p.2) μ P := by
  have h := isPoissonProcess_map_restrict_of_map_compensator_eq h𝓕 hξ hξh hql
    (@MeasurableSet.univ _ (𝓕.predictable.prod inferInstance)) hY (μ := μ) (by simpa using hμ)
  simpa using h

end PredictableMapping

end Kallenberg.Internal.LevyProcesses
