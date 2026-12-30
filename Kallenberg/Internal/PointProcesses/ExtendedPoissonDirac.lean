/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions

/-! # ExtendedPoissonDirac

Basic checks for extended Poisson processes: constant random variables are independent, the Dirac
measure is a point measure, and the zero measure and fixed points are extended Poisson processes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]

/-- A family of random variables that are constant in the sample point is independent. -/
private lemma iIndepFun_of_const {ι Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (g : ι → β) :
    iIndepFun (fun (i : ι) (_ : Ω) => g i) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  by_cases hall : ∀ i ∈ s, g i ∈ sets i
  · have hpre : (⋂ i ∈ s, (fun _ : Ω => g i) ⁻¹' sets i) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      intro i hi
      exact hall i hi
    have hprod : (∏ i ∈ s, P ((fun _ : Ω => g i) ⁻¹' sets i)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hset : (fun _ : Ω => g i) ⁻¹' sets i = Set.univ := by
        ext ω
        simp [hall i hi]
      rw [hset, measure_univ]
    rw [hpre, measure_univ, hprod]
  · have hex : ∃ i ∈ s, g i ∉ sets i := by
      by_contra h
      apply hall
      intro i hi
      by_contra hmem
      exact h ⟨i, hi, hmem⟩
    obtain ⟨i0, hi0, hmem⟩ := hex
    have hpre0 : (fun _ : Ω => g i0) ⁻¹' sets i0 = ∅ := by
      ext ω
      simp [hmem]
    have hInter : (⋂ i ∈ s, (fun _ : Ω => g i) ⁻¹' sets i) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω hω
      have hmemω : ω ∈ (fun _ : Ω => g i0) ⁻¹' sets i0 := Set.mem_iInter₂.mp hω i0 hi0
      rw [hpre0] at hmemω
      exact hmemω
    have hprod : (∏ i ∈ s, P ((fun _ : Ω => g i) ⁻¹' sets i)) = 0 := by
      apply Finset.prod_eq_zero hi0
      rw [hpre0, measure_empty]
    rw [hInter, measure_empty, hprod]

/-- The zero measure is always a point measure. -/
lemma dirac_isPointMeasure {S : Type*} [MeasurableSpace S] [Bornology S] (x : S) :
    (Measure.dirac x).IsPointMeasure := by
  classical
  intro B hB _
  refine ⟨if x ∈ B then 1 else 0, ?_⟩
  rw [Measure.dirac_apply' x hB]
  by_cases h : x ∈ B <;> simp [Set.indicator, h]

/-- The zero measure is an ordinary Poisson process with intensity zero. -/
private lemma isPoissonProcess_zero {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] :
    IsPoissonProcess (fun _ : Ω => (0 : Measure S)) 0 P := by
  have hdirac : poissonMeasure (0 : ℝ≥0) = Measure.dirac (0 : ℕ) := by
    apply Measure.ext_of_singleton
    intro n
    rw [poissonMeasure_singleton]
    cases n with
    | zero => simp
    | succ n => simp
  refine ⟨measurable_const, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨fun _ : ℕ => (Set.univ : Set S), ?_, ?_, ?_⟩⟩⟩
    · intro _
      exact Set.mem_univ _
    · intro _
      simp
    · exact Set.iUnion_const Set.univ
  · intro B _ _
    have hzeroB : (0 : Measure S) B = 0 := rfl
    rw [hzeroB]
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
    change Measure.dirac (0 : ℝ≥0∞) =
      (poissonMeasure (0 : ℝ≥0)).map (fun n : ℕ => (n : ℝ≥0∞))
    rw [hdirac, Measure.map_dirac]
    simp
  · intro n B _ _ _
    exact iIndepFun_of_const (g := fun _ : Fin n => (0 : ℝ≥0∞))

set_option linter.unusedSectionVars false in
/-- Check of `IsExtendedPoissonProcess`: a fixed point `(s, t)` is an extended Poisson process,
with the fixed site `s`, and it is not an ordinary Poisson process. -/
theorem isExtendedPoissonProcess_dirac (s : S) (t : T) :
    IsExtendedPoissonProcess (fun _ : Ω ↦ Measure.dirac (s, t)) P ∧
      ∀ μ : Measure (S × T), ¬ IsPoissonProcess (fun _ : Ω ↦ Measure.dirac (s, t)) μ P := by
  classical
  let ξ : Ω → Measure (S × T) := fun _ => Measure.dirac (s, t)
  let μ0 : Measure (S × T) := Measure.dirac (s, t)
  have hbind : P.bind ξ = μ0 := by
    simp [ξ, μ0]
  have hfixedSites : μ0.fixedSites = {s} := by
    ext s0
    simp only [Measure.fixedSites, μ0, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hmeas : MeasurableSet ({s0} ×ˢ (Set.univ : Set T)) :=
      (measurableSet_singleton s0).prod MeasurableSet.univ
    rw [Measure.dirac_apply' (s, t) hmeas]
    simp only [Set.indicator, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    constructor
    · intro hpos
      by_contra hne
      have hnot : ¬ s = s0 := fun h => hne h.symm
      simp [hnot] at hpos
    · intro h
      subst h
      simp
  have hPoint : IsPointProcess ξ P :=
    { measurable := measurable_const
      ae_isBoundedlyFinite := Filter.Eventually.of_forall fun _ => inferInstance
      ae_isPointMeasure := Filter.Eventually.of_forall fun _ => dirac_isPointMeasure (s, t) }
  have hMarked : IsMarkedPointProcess ξ P :=
    { toIsPointProcess := hPoint
      ae_le_one := by
        refine Filter.Eventually.of_forall fun _ s0 => ?_
        change Measure.dirac (s, t) ({s0} ×ˢ (Set.univ : Set T)) ≤ 1
        have hmeas : MeasurableSet ({s0} ×ˢ (Set.univ : Set T)) :=
          (measurableSet_singleton s0).prod MeasurableSet.univ
        rw [Measure.dirac_apply' (s, t) hmeas]
        by_cases h : (s, t) ∈ ({s0} ×ˢ Set.univ)
        · rw [Set.indicator_of_mem h]; norm_num
        · rw [Set.indicator_of_notMem h]; exact bot_le }
  have hrestrict_zero : ∀ (ν : Measure (S × T)), ν = μ0 →
      ν.restrict ((P.bind ξ).fixedSitesᶜ ×ˢ Set.univ) = 0 := by
    intro ν hν
    rw [hν, hbind, hfixedSites]
    apply Measure.restrict_eq_zero.mpr
    have hmeas : MeasurableSet (({s} : Set S)ᶜ ×ˢ (Set.univ : Set T)) :=
      (measurableSet_singleton s).compl.prod MeasurableSet.univ
    rw [Measure.dirac_apply' (s, t) hmeas]
    have hnot : (s, t) ∉ (({s} : Set S)ᶜ ×ˢ (Set.univ : Set T)) := by simp
    rw [Set.indicator_of_notMem hnot]
  have hcompl : IsPoissonProcess (fun ω => (ξ ω).restrict ((P.bind ξ).fixedSitesᶜ ×ˢ Set.univ))
      ((P.bind ξ).restrict ((P.bind ξ).fixedSitesᶜ ×ˢ Set.univ)) P := by
    have hξrestrict : ∀ ω, (ξ ω).restrict ((P.bind ξ).fixedSitesᶜ ×ˢ Set.univ) = 0 :=
      fun ω => hrestrict_zero (ξ ω) rfl
    have hμrestrict : (P.bind ξ).restrict ((P.bind ξ).fixedSitesᶜ ×ˢ Set.univ) = 0 :=
      hrestrict_zero (P.bind ξ) hbind
    simp_rw [hξrestrict]
    rw [hμrestrict]
    exact isPoissonProcess_zero
  have hIndep : iIndepFun (fun (o : Option (P.bind ξ).fixedSites) (_ : Ω) =>
      μ0.restrict (o.elim ((P.bind ξ).fixedSitesᶜ) (fun s' => {s'.1}) ×ˢ Set.univ)) P :=
    iIndepFun_of_const (g := fun o : Option (P.bind ξ).fixedSites =>
      μ0.restrict (o.elim ((P.bind ξ).fixedSitesᶜ) (fun s' => {s'.1}) ×ˢ Set.univ))
  have hExt : IsExtendedPoissonProcess ξ P :=
    { isMarkedPointProcess := hMarked
      isPoissonProcess_compl := hcompl
      iIndepFun_parts := hIndep }
  refine ⟨hExt, ?_⟩
  intro μ hPois
  have : SigmaFinite μ := hPois.sigmaFinite
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (s, t) ∈ LocalizedSpace.seq (S × T) k := by
    have hmem : (s, t) ∈ ⋃ k : ℕ, LocalizedSpace.seq (S × T) k := by
      rw [LocalizedSpace.iUnion_seq]
      exact Set.mem_univ (s, t)
    exact Set.mem_iUnion.mp hmem
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (s, t) ∈ spanningSets μ n := by
    have hmem : (s, t) ∈ ⋃ n : ℕ, spanningSets μ n := by
      rw [iUnion_spanningSets]
      exact Set.mem_univ (s, t)
    exact Set.mem_iUnion.mp hmem
  let B : Set (S × T) := spanningSets μ n ∩ LocalizedSpace.seq (S × T) k
  have hB_meas : MeasurableSet B :=
    (measurableSet_spanningSets μ n).inter (LocalizedSpace.measurableSet_seq k)
  have hB_bdd : Bornology.IsBounded B :=
    (LocalizedSpace.isBounded_seq k).subset Set.inter_subset_right
  have hB_mem : (s, t) ∈ B := ⟨hn, hk⟩
  have hB_fin : μ B < ∞ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) (measure_spanningSets_lt_top μ n)
  have hlaw := hPois.hasLaw_apply B hB_meas (ne_of_lt hB_fin)
  have hξB : ∀ ω, ξ ω B = 1 := by
    intro ω
    change Measure.dirac (s, t) B = 1
    exact Measure.dirac_apply_of_mem hB_mem
  let ν : Measure ℝ≥0∞ := (poissonMeasure (μ B).toNNReal).map fun n : ℕ => (n : ℝ≥0∞)
  have hlaw1 : HasLaw (fun _ : Ω => (1 : ℝ≥0∞)) ν P :=
    hlaw.congr (Filter.Eventually.of_forall fun ω => (hξB ω).symm)
  have hmap_const : P.map (fun _ : Ω => (1 : ℝ≥0∞)) = Measure.dirac (1 : ℝ≥0∞) := by
    rw [Measure.map_const, measure_univ, one_smul]
  have hν : ν = Measure.dirac (1 : ℝ≥0∞) := by
    rw [← hlaw1.map_eq, hmap_const]
  have hν0 : ν ({0} : Set ℝ≥0∞) = 0 := by
    rw [hν, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0∞))]
    simp
  have hpois0 : ν ({0} : Set ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-((μ B).toNNReal : ℝ))) := by
    dsimp [ν]
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (0 : ℝ≥0∞))]
    have hpre : (fun n : ℕ => (n : ℝ≥0∞)) ⁻¹' ({0} : Set ℝ≥0∞) = {0} := by
      ext n
      simp
    rw [hpre, poissonMeasure_singleton]
    simp
  have hpos0 : 0 < ENNReal.ofReal (Real.exp (-((μ B).toNNReal : ℝ))) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  rw [hν0] at hpois0
  exact hpos0.ne' hpois0.symm

end Kallenberg.Internal.PointProcesses
