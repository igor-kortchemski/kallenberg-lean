/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonDirac
public import Kallenberg.Internal.PointProcesses.FibreBounds
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence

/-! # ExtendedPoissonCounterexample

A counterexample showing that the extended Poisson process definition without independence of the
complement does not determine the law of the process. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]

private noncomputable def intervalImageMeasure : Measure (ℝ × Unit) :=
  (volume.restrict (Set.Icc 0 1)).map (fun x : ℝ => (x, ()))

private noncomputable def addedSitePoint : ℝ × Unit := (2, ())

private noncomputable def absenceWeight : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1))

private noncomputable def weightedBoolMeasure : Measure Bool :=
  absenceWeight • Measure.dirac true + (1 - absenceWeight) • Measure.dirac false

private lemma intervalImageMeasure_univ : intervalImageMeasure Set.univ = 1 := by
  have hf : Measurable (fun x : ℝ => (x, ())) := measurable_id.prodMk measurable_const
  rw [intervalImageMeasure, Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  norm_num

private lemma intervalImageMeasure_fibre (s : ℝ) :
    intervalImageMeasure ({s} ×ˢ Set.univ) = 0 := by
  have hf : Measurable (fun x : ℝ => (x, ())) := measurable_id.prodMk measurable_const
  have hpre : (fun x : ℝ => (x, ())) ⁻¹' ({s} ×ˢ (Set.univ : Set Unit)) = {s} := by
    ext x
    simp
  rw [intervalImageMeasure, Measure.map_apply hf
    ((measurableSet_singleton s).prod MeasurableSet.univ), hpre,
    Measure.restrict_apply (measurableSet_singleton s)]
  exact measure_mono_null Set.inter_subset_left (by simp : (volume : Measure ℝ) {s} = 0)

private local instance intervalImageMeasure_isFiniteMeasure : IsFiniteMeasure intervalImageMeasure :=
  Measure.isFiniteMeasure_map _ (fun x : ℝ => (x, ()))

private lemma absenceWeight_pos : 0 < absenceWeight := by
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

private lemma absenceWeight_lt_one : absenceWeight < 1 := by
  apply ENNReal.ofReal_lt_one.mpr
  exact Real.exp_lt_one_iff.mpr (by norm_num)

private lemma weightedBoolMeasure_univ : weightedBoolMeasure Set.univ = 1 := by
  simp [weightedBoolMeasure, le_of_lt absenceWeight_lt_one]

private lemma weightedBoolMeasure_all : weightedBoolMeasure {false, true} = 1 := by
  have hset : ({false, true} : Set Bool) = Set.univ := by
    ext b
    cases b <;> simp
  rw [hset]
  exact weightedBoolMeasure_univ

private lemma weightedBoolMeasure_true : weightedBoolMeasure {true} = absenceWeight := by
  simp [weightedBoolMeasure]

private lemma weightedBoolMeasure_false : weightedBoolMeasure {false} = 1 - absenceWeight := by
  simp [weightedBoolMeasure]

private lemma isProbabilityMeasure_weightedBoolMeasure : IsProbabilityMeasure weightedBoolMeasure :=
  ⟨weightedBoolMeasure_univ⟩

/-- The zero measure is a point measure. -/
lemma isPointMeasure_zero_measure {S : Type*} [MeasurableSpace S] [Bornology S] :
    (0 : Measure S).IsPointMeasure := by
  intro B _ _
  exact ⟨0, by simp⟩

/-- The sum of two point measures is a point measure. -/
lemma isPointMeasure_add_measure {S : Type*} [MeasurableSpace S] [Bornology S]
    {ν ρ : Measure S} (hν : ν.IsPointMeasure) (hρ : ρ.IsPointMeasure) :
    (ν + ρ).IsPointMeasure := by
  intro B hB hBb
  obtain ⟨n, hn⟩ := hν B hB hBb
  obtain ⟨m, hm⟩ := hρ B hB hBb
  refine ⟨n + m, ?_⟩
  rw [Measure.add_apply, hn, hm]
  norm_num

private lemma finEta_isPointMeasure {S : Type} [MeasurableSpace S] [Bornology S]
    (o : Kallenberg.Internal.InfinitelyDivisible.FinModel S) : (Kallenberg.Internal.InfinitelyDivisible.finEta o).IsPointMeasure := by
  intro B hB _
  exact ⟨Kallenberg.Internal.InfinitelyDivisible.finCount B o, Kallenberg.Internal.InfinitelyDivisible.finEta_apply hB o⟩

private lemma poisson_zero_intervalImageMeasure :
    Kallenberg.Internal.InfinitelyDivisible.finP intervalImageMeasure
      {o | Kallenberg.Internal.InfinitelyDivisible.finEta o Set.univ = 0} = absenceWeight := by
  have hPois := Kallenberg.Internal.InfinitelyDivisible.finite_isPoissonProcess intervalImageMeasure
  have hlaw := hPois.hasLaw_apply Set.univ MeasurableSet.univ (measure_ne_top _ _)
  have hmeas : MeasurableSet {x : ℝ≥0∞ | x = 0} := measurableSet_singleton 0
  rw [hlaw.measure_eq hmeas, Measure.map_apply (measurable_of_countable _) hmeas]
  have hpre : (fun n : ℕ => (n : ℝ≥0∞)) ⁻¹' {x : ℝ≥0∞ | x = 0} = {0} := by
    ext n
    simp
  rw [hpre, poissonMeasure_singleton]
  simp [absenceWeight, intervalImageMeasure_univ]

private lemma finEta_isFiniteMeasure {S : Type} [MeasurableSpace S]
    (o : Kallenberg.Internal.InfinitelyDivisible.FinModel S) : IsFiniteMeasure (Kallenberg.Internal.InfinitelyDivisible.finEta o) := by
  cases o with
  | inl u => simp [Kallenberg.Internal.InfinitelyDivisible.finEta]; infer_instance
  | inr x => simp [Kallenberg.Internal.InfinitelyDivisible.finEta]; infer_instance

open Kallenberg.Internal.InfinitelyDivisible

/-- [kallenberg2021], before Theorem 15.10: if only the contributions of the fixed sites are
independent of each other, the intensity does not determine the law. There are two such processes on
`ℝ`, with a single mark, that have the same intensity but different laws. An example is a Poisson
process on `[0, 1]` with a further point at `2`, placed either exactly when there is no point in
`[0, 1]`, or independently with the same probability. -/
theorem exists_isExtendedPoissonProcessWithoutIndepOfComplement_not_identDistrib :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ ξ' : Ω → Measure (ℝ × Unit)),
      IsProbabilityMeasure P ∧ IsExtendedPoissonProcessWithoutIndepOfComplement ξ P ∧
      IsExtendedPoissonProcessWithoutIndepOfComplement ξ' P ∧ P.bind ξ = P.bind ξ' ∧
      ¬ IdentDistrib ξ ξ' P P := by
  classical
  have := localizedSpace_unit
  let _ : IsProbabilityMeasure weightedBoolMeasure := isProbabilityMeasure_weightedBoolMeasure
  let Ω := FinModel (ℝ × Unit) × Bool
  let P0 : Measure Ω := (finP intervalImageMeasure).prod weightedBoolMeasure
  let _ : IsProbabilityMeasure P0 := by
    dsimp [P0]
    infer_instance
  let η : Ω → Measure (ℝ × Unit) := fun ω => finEta ω.1
  let δ : Measure (ℝ × Unit) := Measure.dirac addedSitePoint
  let ξ : Ω → Measure (ℝ × Unit) := fun ω => η ω + if η ω Set.univ = 0 then δ else 0
  let ξ' : Ω → Measure (ℝ × Unit) := fun ω => η ω + if ω.2 = true then δ else 0
  let ν : Measure (ℝ × Unit) := intervalImageMeasure + absenceWeight • δ
  have hPois : IsPoissonProcess finEta intervalImageMeasure (finP intervalImageMeasure) :=
    finite_isPoissonProcess intervalImageMeasure
  have hη : Measurable η := finEta_measurable.comp measurable_fst
  have hzero_meas : MeasurableSet {ω | η ω Set.univ = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hη) measurable_const
  have hbool_meas : MeasurableSet {ω : Ω | ω.2 = true} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have hξ : Measurable ξ := by
    apply Measurable.add hη
    exact Measurable.ite hzero_meas measurable_const measurable_const
  have hξ' : Measurable ξ' := by
    apply Measurable.add hη
    exact Measurable.ite hbool_meas measurable_const measurable_const
  have hfst : MeasurePreserving (Prod.fst : Ω → FinModel (ℝ × Unit)) P0
      (finP intervalImageMeasure) := ⟨measurable_fst, Measure.fst_prod⟩
  have hfibre_meas (s : ℝ) : MeasurableSet ({s} ×ˢ (Set.univ : Set Unit)) :=
    (measurableSet_singleton s).prod MeasurableSet.univ
  have hηfib : ∀ᵐ ω ∂P0, ∀ s, η ω ({s} ×ˢ Set.univ) ≤ 1 := by
    simpa only [η, Ω] using
      (hfst.quasiMeasurePreserving.ae (ae_forall_fibre_le_one hPois intervalImageMeasure_fibre))
  have hηzero2 : ∀ᵐ ω ∂P0, η ω ({2} ×ˢ Set.univ) = 0 := by
    have hzero : ∀ᵐ o ∂finP intervalImageMeasure, finEta o ({2} ×ˢ Set.univ) = 0 := by
      have hdirac : poissonMeasure 0 = Measure.dirac (0 : ℕ) := by
        apply Measure.ext_of_singleton
        intro n
        rw [poissonMeasure_singleton]
        cases n <;> simp
      have hlaw := hPois.hasLaw_apply ({2} ×ˢ Set.univ) (hfibre_meas 2)
        (by rw [intervalImageMeasure_fibre]; exact ENNReal.zero_ne_top)
      have hlaw0 : HasLaw (fun o => finEta o ({2} ×ˢ Set.univ)) (Measure.dirac 0)
          (finP intervalImageMeasure) := by
        rw [intervalImageMeasure_fibre] at hlaw
        simpa [hdirac] using hlaw
      exact hlaw0.ae_eq_of_dirac
    simpa only [η, Ω] using hfst.quasiMeasurePreserving.ae hzero
  have hδfibre (s : ℝ) : δ ({s} ×ˢ Set.univ) = if s = 2 then 1 else 0 := by
    dsimp only [δ]
    rw [Measure.dirac_apply' _ (hfibre_meas s)]
    by_cases hs : s = 2
    · subst s
      simp [addedSitePoint]
    · have hns : 2 ≠ s := Ne.symm hs
      simp [addedSitePoint, hs, hns]
  have hpointξ : IsPointProcess ξ P0 := by
    refine { measurable := hξ, ae_isBoundedlyFinite := ?_, ae_isPointMeasure := ?_ }
    · apply Eventually.of_forall
      intro ω
      let _ : IsFiniteMeasure (η ω) := finEta_isFiniteMeasure ω.1
      have : IsFiniteMeasure (ξ ω) := by
        dsimp [ξ, δ]
        split_ifs <;> infer_instance
      exact inferInstance
    · apply Eventually.of_forall
      intro ω
      apply isPointMeasure_add_measure (finEta_isPointMeasure ω.1)
      dsimp [δ]
      split_ifs
      · exact dirac_isPointMeasure addedSitePoint
      · exact isPointMeasure_zero_measure
  have hpointξ' : IsPointProcess ξ' P0 := by
    refine { measurable := hξ', ae_isBoundedlyFinite := ?_, ae_isPointMeasure := ?_ }
    · apply Eventually.of_forall
      intro ω
      let _ : IsFiniteMeasure (η ω) := finEta_isFiniteMeasure ω.1
      have : IsFiniteMeasure (ξ' ω) := by
        dsimp [ξ', δ]
        split_ifs <;> infer_instance
      exact inferInstance
    · apply Eventually.of_forall
      intro ω
      apply isPointMeasure_add_measure (finEta_isPointMeasure ω.1)
      dsimp [δ]
      split_ifs
      · exact dirac_isPointMeasure addedSitePoint
      · exact isPointMeasure_zero_measure
  have hmarkedξ : IsMarkedPointProcess ξ P0 := by
    refine ⟨hpointξ, ?_⟩
    filter_upwards [hηfib, hηzero2] with ω hf hz
    intro s
    by_cases hs : s = 2
    · subst s
      by_cases hzero : η ω Set.univ = 0
      · change (η ω + if η ω Set.univ = 0 then δ else 0) ({2} ×ˢ Set.univ) ≤ 1
        simp only [hzero, ite_true, Measure.add_apply, hz, hδfibre, zero_add]
        norm_num
      · change (η ω + if η ω Set.univ = 0 then δ else 0) ({2} ×ˢ Set.univ) ≤ 1
        simp only [hzero, ite_false, add_zero, hz]
        norm_num
    · by_cases hzero : η ω Set.univ = 0
      · change (η ω + if η ω Set.univ = 0 then δ else 0) ({s} ×ˢ Set.univ) ≤ 1
        simp only [hzero, ite_true, Measure.add_apply, hδfibre, hs, ite_false, add_zero]
        exact hf s
      · change (η ω + if η ω Set.univ = 0 then δ else 0) ({s} ×ˢ Set.univ) ≤ 1
        simpa only [hzero, ite_false, Measure.add_apply, Bool.false_eq_true, Pi.zero_apply, add_zero] using hf s
  have hmarkedξ' : IsMarkedPointProcess ξ' P0 := by
    refine ⟨hpointξ', ?_⟩
    filter_upwards [hηfib, hηzero2] with ω hf hz
    intro s
    by_cases hs : s = 2
    · subst s
      by_cases hb : ω.2 = true
      · change (η ω + if ω.2 = true then δ else 0) ({2} ×ˢ Set.univ) ≤ 1
        simp only [hb, ite_true, Measure.add_apply, hz, hδfibre, zero_add]
        norm_num
      · change (η ω + if ω.2 = true then δ else 0) ({2} ×ˢ Set.univ) ≤ 1
        have hle : η ω ({2} ×ˢ Set.univ) ≤ 1 := by rw [hz]; exact bot_le
        simpa [hb, Bool.false_eq_true, Measure.add_apply] using hle
    · by_cases hb : ω.2 = true
      · change (η ω + if ω.2 = true then δ else 0) ({s} ×ˢ Set.univ) ≤ 1
        simp only [hb, ite_true, Measure.add_apply, hδfibre, hs, ite_false, add_zero]
        exact hf s
      · change (η ω + if ω.2 = true then δ else 0) ({s} ×ˢ Set.univ) ≤ 1
        simpa only [hb, ite_false, Measure.add_apply, Bool.false_eq_true, Pi.zero_apply, add_zero] using hf s
  have hbind : P0.bind ξ = ν := by
    ext B hB
    rw [Measure.bind_apply hB hξ.aemeasurable]
    change (∫⁻ ω, ξ ω B ∂((finP intervalImageMeasure).prod weightedBoolMeasure)) = ν B
    rw [lintegral_prod (f := fun ω => ξ ω B) ((Measure.measurable_coe hB).comp hξ).aemeasurable]
    have hinner (x : FinModel (ℝ × Unit)) :
        (∫⁻ b, (ξ (x, b)) B ∂weightedBoolMeasure) =
          finEta x B + if finEta x Set.univ = 0 then δ B else 0 := by
      have heq : (fun b => (ξ (x, b)) B) =
          fun _ => finEta x B + if finEta x Set.univ = 0 then δ B else 0 := by
        funext b
        dsimp only [ξ, η]
        rw [Measure.add_apply, apply_ite (fun ρ : Measure (ℝ × Unit) => ρ B)]
        simp
      rw [heq, lintegral_add_left measurable_const]
      by_cases h : finEta x Set.univ = 0 <;> simp [h, weightedBoolMeasure_all]
    simp only [hinner]
    have hif : (∫⁻ x, (if finEta x Set.univ = 0 then δ B else 0) ∂finP intervalImageMeasure) =
        absenceWeight * δ B := by
      have heq : (fun x : FinModel (ℝ × Unit) => if finEta x Set.univ = 0 then δ B else 0) =
          {x : FinModel (ℝ × Unit) | finEta x Set.univ = 0}.indicator (fun _ => δ B) := by
        funext x
        simp [Set.indicator]
      rw [heq, lintegral_indicator_const (μ := finP intervalImageMeasure)
        (s := {x : FinModel (ℝ × Unit) | finEta x Set.univ = 0}) (c := δ B)
        (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp finEta_measurable)
          measurable_const), poisson_zero_intervalImageMeasure, mul_comm]
    rw [lintegral_add_left (f := fun x => finEta x B)
      (g := fun x => if finEta x Set.univ = 0 then δ B else 0)
      ((Measure.measurable_coe hB).comp finEta_measurable), hif,
      lintegral_apply_of_isPoissonProcess hPois hB]
    dsimp only [ν]
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hbind' : P0.bind ξ' = ν := by
    ext B hB
    rw [Measure.bind_apply hB hξ'.aemeasurable]
    change (∫⁻ ω, ξ' ω B ∂((finP intervalImageMeasure).prod weightedBoolMeasure)) = ν B
    rw [lintegral_prod (f := fun ω => ξ' ω B) ((Measure.measurable_coe hB).comp hξ').aemeasurable]
    have hqif (a : ℝ≥0∞) : (∫⁻ b, (if b = true then a else 0) ∂weightedBoolMeasure) =
        absenceWeight * a := by
      have heq : (fun b : Bool => if b = true then a else 0) =
          ({true} : Set Bool).indicator (fun _ => a) := by
        funext b
        cases b <;> simp
      rw [heq, lintegral_indicator_const (measurableSet_singleton true), weightedBoolMeasure_true,
        mul_comm]
    have hinner' (x : FinModel (ℝ × Unit)) :
        (∫⁻ b, (ξ' (x, b)) B ∂weightedBoolMeasure) =
          finEta x B + absenceWeight * δ B := by
      have heq : (fun b => (ξ' (x, b)) B) =
          fun b => finEta x B + if b = true then δ B else 0 := by
        funext b
        dsimp only [ξ', η]
        rw [Measure.add_apply, apply_ite (fun ρ : Measure (ℝ × Unit) => ρ B)]
        simp
      rw [heq, lintegral_add_left measurable_const, hqif, lintegral_const,
        weightedBoolMeasure_univ, mul_one]
    simp only [hinner']
    rw [lintegral_add_left (f := fun x => finEta x B) (g := fun _ => absenceWeight * δ B)
      ((Measure.measurable_coe hB).comp finEta_measurable),
      lintegral_apply_of_isPoissonProcess hPois hB, lintegral_const, measure_univ, mul_one]
    dsimp only [ν]
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hνfibre (s : ℝ) : ν ({s} ×ˢ Set.univ) = if s = 2 then absenceWeight else 0 := by
    dsimp only [ν]
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, hδfibre, intervalImageMeasure_fibre]
    by_cases hs : s = 2 <;> simp [hs]
  have hD : ν.fixedSites = {2} := by
    ext s
    change 0 < ν ({s} ×ˢ Set.univ) ↔ s ∈ ({2} : Set ℝ)
    rw [hνfibre]
    by_cases hs : s = 2 <;> simp [hs, absenceWeight_pos]
  have hA2 : MeasurableSet (({2} : Set ℝ)ᶜ ×ˢ (Set.univ : Set Unit)) :=
    (measurableSet_singleton 2).compl.prod MeasurableSet.univ
  have hδrestrict : δ.restrict (({2} : Set ℝ)ᶜ ×ˢ Set.univ) = 0 := by
    dsimp only [δ]
    apply Measure.restrict_eq_zero.mpr
    rw [Measure.dirac_apply' _ hA2]
    simp [addedSitePoint]
  have hrestLift : IsPoissonProcess (fun ω => (η ω).restrict (({2} : Set ℝ)ᶜ ×ˢ Set.univ))
      (intervalImageMeasure.restrict (({2} : Set ℝ)ᶜ ×ˢ Set.univ)) P0 := by
    change IsPoissonProcess (fun ω => (finEta ω.1).restrict (({2} : Set ℝ)ᶜ ×ˢ Set.univ))
      (intervalImageMeasure.restrict (({2} : Set ℝ)ᶜ ×ˢ Set.univ)) P0
    exact Kallenberg.Internal.InfinitelyDivisible.IsPoissonProcess.comp_measurePreserving hfst
      (η := fun o => (finEta o).restrict (({2} : Set ℝ)ᶜ ×ˢ Set.univ))
      (isPoissonProcess_restrict hPois hA2)
  have hrestξ : (fun ω => (ξ ω).restrict (({2} : Set ℝ)ᶜ ×ˢ Set.univ)) =
      (fun ω => (η ω).restrict (({2} : Set ℝ)ᶜ ×ˢ Set.univ)) := by
    funext ω
    simp only [ξ, Measure.restrict_add]
    split_ifs <;> simp [hδrestrict]
  have hrestξ' : (fun ω => (ξ' ω).restrict (({2} : Set ℝ)ᶜ ×ˢ Set.univ)) =
      (fun ω => (η ω).restrict (({2} : Set ℝ)ᶜ ×ˢ Set.univ)) := by
    funext ω
    simp only [ξ', Measure.restrict_add]
    split_ifs <;> simp [hδrestrict]
  have hνrestrict : ν.restrict (({2} : Set ℝ)ᶜ ×ˢ Set.univ) =
      intervalImageMeasure.restrict (({2} : Set ℝ)ᶜ ×ˢ Set.univ) := by
    dsimp only [ν]
    simp [Measure.restrict_add, Measure.restrict_smul, hδrestrict]
  have hExt : IsExtendedPoissonProcessWithoutIndepOfComplement ξ P0 := by
    refine ⟨hmarkedξ, ?_, ?_⟩
    · rw [hbind, hD]
      rw [hrestξ, hνrestrict]
      exact hrestLift
    · rw [hbind, hD]
      exact iIndepFun.of_subsingleton
  have hExt' : IsExtendedPoissonProcessWithoutIndepOfComplement ξ' P0 := by
    refine ⟨hmarkedξ', ?_, ?_⟩
    · rw [hbind', hD]
      rw [hrestξ', hνrestrict]
      exact hrestLift
    · rw [hbind', hD]
      exact iIndepFun.of_subsingleton
  have hξ_nonzero (ω : Ω) : ξ ω Set.univ ≠ 0 := by
    have hδuniv : δ Set.univ = 1 := Measure.dirac_apply_of_mem (Set.mem_univ _)
    dsimp only [ξ]
    by_cases h : η ω Set.univ = 0
    · simp only [h, ite_true, Measure.add_apply, hδuniv, zero_add]
      norm_num
    · simp only [h, ite_false, add_zero]
      exact h
  have hzeroξ : P0 {ω | ξ ω Set.univ = 0} = 0 := by
    have hempty : {ω | ξ ω Set.univ = 0} = ∅ := by
      ext ω
      simp [hξ_nonzero]
    rw [hempty, measure_empty]
  have hzeroξ' : P0 {ω | ξ' ω Set.univ = 0} = absenceWeight * (1 - absenceWeight) := by
    have hset : {ω | ξ' ω Set.univ = 0} =
        {x | finEta x Set.univ = 0} ×ˢ ({false} : Set Bool) := by
      ext ⟨x, b⟩
      cases b with
      | false =>
        constructor
        · intro h
          change finEta x Set.univ + (if false = true then δ Set.univ else 0) = 0 at h
          have hx : finEta x Set.univ = 0 := by simpa using h
          exact ⟨hx, rfl⟩
        · intro h
          have hx := h.1
          change finEta x Set.univ + (if false = true then δ Set.univ else 0) = 0
          simpa using hx
      | true =>
        have hδuniv : δ Set.univ = 1 := Measure.dirac_apply_of_mem (Set.mem_univ _)
        constructor
        · intro h
          change finEta x Set.univ + (if true = true then δ Set.univ else 0) = 0 at h
          simp [hδuniv] at h
        · intro h
          exact (Bool.noConfusion h.2)
    rw [hset]
    change ((finP intervalImageMeasure).prod weightedBoolMeasure)
      ({x | finEta x Set.univ = 0} ×ˢ ({false} : Set Bool)) = _
    rw [Measure.prod_prod, poisson_zero_intervalImageMeasure, weightedBoolMeasure_false]
  have hzeroξ'_pos : 0 < P0 {ω | ξ' ω Set.univ = 0} := by
    rw [hzeroξ']
    exact ENNReal.mul_pos (ne_of_gt absenceWeight_pos)
      (ne_of_gt (tsub_pos_iff_lt.mpr absenceWeight_lt_one))
  have hnot : ¬ IdentDistrib ξ ξ' P0 P0 := by
    intro hID
    have hset : MeasurableSet {ρ : Measure (ℝ × Unit) | ρ Set.univ = 0} :=
      measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const
    have heq := congrArg (fun ρ : Measure (Measure (ℝ × Unit)) => ρ {ν | ν Set.univ = 0}) hID.map_eq
    rw [Measure.map_apply hξ hset, Measure.map_apply hξ' hset] at heq
    change P0 {ω | ξ ω Set.univ = 0} = P0 {ω | ξ' ω Set.univ = 0} at heq
    rw [hzeroξ, hzeroξ'] at heq
    have hpos : 0 < absenceWeight * (1 - absenceWeight) := by
      rw [← hzeroξ']
      exact hzeroξ'_pos
    exact (ne_of_gt hpos) heq.symm
  exact ⟨Ω, inferInstance, P0, ξ, ξ', inferInstance, hExt, hExt', hbind.trans hbind'.symm, hnot⟩

end Kallenberg.Internal.PointProcesses
