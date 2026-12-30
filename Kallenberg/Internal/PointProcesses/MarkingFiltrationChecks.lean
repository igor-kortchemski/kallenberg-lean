/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.PoissonLaw

/-! # Auxiliary results: dissecting rings, marks and time filtrations

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.MarkedPoisson`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-- Check of `IsDissectingRing`: it is a ring of bounded measurable sets that generates the σ-field,
and every bounded measurable set is contained in one set of the ring. -/
theorem isDissectingRing_iff {S : Type*} [MeasurableSpace S] [Bornology S] {C : Set (Set S)} :
    IsDissectingRing C ↔ IsSetRing C ∧ (∀ U ∈ C, MeasurableSet U ∧ Bornology.IsBounded U) ∧
      MeasurableSpace.generateFrom C = ‹MeasurableSpace S› ∧
        ∀ B, MeasurableSet B → Bornology.IsBounded B → ∃ U ∈ C, B ⊆ U := by
  constructor
  · rintro ⟨hRing, hSem⟩
    refine ⟨hRing, hSem.measurableAndBounded, hSem.generate, ?_⟩
    intro B hB hBb
    obtain ⟨I, hIC, hBI⟩ := hSem.finiteCover B hB hBb
    refine ⟨⋃₀ (↑I : Set (Set S)), ?_, hBI⟩
    have hmem := hRing.biUnion_mem (s := fun i : Set S => i) I (fun i hi => hIC hi)
    have heq : (⋃ i ∈ I, i : Set S) = ⋃₀ (↑I : Set (Set S)) := by
      ext x
      simp
    rwa [heq] at hmem
  · rintro ⟨hRing, hsub, hgen, hcov⟩
    refine ⟨hRing, ?_⟩
    refine ⟨hRing.isSetSemiring, hsub, hgen, ?_⟩
    intro B hB hBb
    obtain ⟨U, hUC, hBU⟩ := hcov B hB hBb
    exact ⟨{U}, by simpa using hUC, by simpa using hBU⟩

/-- Check of `IsDissectingRing`: the bounded measurable sets form a dissecting ring, and so do the
finite unions of the sets of a dissecting semiring. -/
theorem isDissectingRing_isBounded_and_supClosure {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S] :
    IsDissectingRing {U : Set S | MeasurableSet U ∧ Bornology.IsBounded U} ∧
      ∀ C : Set (Set S), IsDissectingSemiring C → IsDissectingRing (supClosure C) := by
  constructor
  · have hRing : IsSetRing {U : Set S | MeasurableSet U ∧ Bornology.IsBounded U} := by
      refine ⟨⟨MeasurableSet.empty, Bornology.isBounded_empty⟩, ?_, ?_⟩
      · rintro s t ⟨hs, hsb⟩ ⟨ht, htb⟩
        exact ⟨hs.union ht, hsb.union htb⟩
      · rintro s t ⟨hs, hsb⟩ ⟨ht, _⟩
        exact ⟨hs.diff ht, hsb.subset Set.sdiff_subset⟩
    refine ⟨hRing, ?_⟩
    refine ⟨hRing.isSetSemiring, ?_, ?_, ?_⟩
    · intro U hU
      exact hU
    · refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU => hU.1) ?_
      intro B hB
      have hBunion : B = ⋃ n, (B ∩ LocalizedSpace.seq S n) := by
        rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
      rw [hBunion]
      refine MeasurableSet.iUnion fun n => ?_
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨hB.inter (LocalizedSpace.measurableSet_seq n),
          (LocalizedSpace.isBounded_seq n).subset Set.inter_subset_right⟩
    · intro B hB hBb
      obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hBb
      exact ⟨{LocalizedSpace.seq S n},
        by simpa using ⟨LocalizedSpace.measurableSet_seq n, LocalizedSpace.isBounded_seq n⟩,
        by simpa using hn⟩
  · intro C hC
    have hRing : IsSetRing (supClosure C) := hC.isSetSemiring.isSetRing_supClosure
    have hmb : ∀ U ∈ supClosure C, MeasurableSet U ∧ Bornology.IsBounded U := by
      intro U hU
      obtain ⟨P, hP⟩ := hC.isSetSemiring.mem_supClosure_iff.mp hU
      have hUeq : U = ⋃₀ (↑P.parts : Set (Set S)) :=
        P.sup_parts.symm.trans (Finset.sup_id_set_eq_sUnion P.parts)
      refine ⟨?_, ?_⟩
      · rw [hUeq]
        exact MeasurableSet.sUnion P.parts.countable_toSet fun s hs =>
          (hC.measurableAndBounded s (hP hs)).1
      · rw [hUeq]
        rw [Bornology.isBounded_sUnion P.parts.finite_toSet]
        intro s hs
        exact (hC.measurableAndBounded s (hP hs)).2
    refine ⟨hRing, ?_⟩
    refine ⟨hRing.isSetSemiring, hmb, ?_, ?_⟩
    · have h1 : MeasurableSpace.generateFrom (supClosure C) = MeasurableSpace.generateFrom C := by
        apply le_antisymm
        · rw [hC.generate]
          exact MeasurableSpace.generateFrom_le fun U hU => (hmb U hU).1
        · exact MeasurableSpace.generateFrom_mono subset_supClosure
      exact h1.trans hC.generate
    · intro B hB hBb
      obtain ⟨I, hIC, hBI⟩ := hC.finiteCover B hB hBb
      exact ⟨I, fun U hU => subset_supClosure (hIC hU), hBI⟩

/-- Check of `Measure.marksOver`: its value on `C` is `μ (B × C)`. -/
theorem marksOver_apply {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure (S × T)) {B : Set S} (hB : MeasurableSet B) {C : Set T} (hC : MeasurableSet C) :
    μ.marksOver B C = μ (B ×ˢ C) := by
  have _hBprod : MeasurableSet (B ×ˢ (Set.univ : Set T)) := hB.prod MeasurableSet.univ
  rw [Measure.marksOver, Measure.snd_apply hC, Measure.restrict_apply (hC.preimage measurable_snd)]
  congr 1
  ext p
  simp [and_comm]

/-- Check of `Measure.fixedSites`: these are the atoms of the projection of `μ` on `S`. -/
theorem fixedSites_eq_atoms_fst {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSingletonClass S] (μ : Measure (S × T)) : μ.fixedSites = μ.fst.atoms := by
  ext s
  have hpre : (Prod.fst ⁻¹' {s} : Set (S × T)) = {s} ×ˢ Set.univ := by
    ext p
    simp
  simp only [Measure.fixedSites, Measure.atoms, Set.mem_ofPred_eq,
    Measure.fst_apply (MeasurableSet.singleton s), hpre]

/-- Check of `JumpSize`: a set of sizes is bounded iff it keeps away from `0`. -/
theorem JumpSize_isBounded_iff {A : Set JumpSize} :
    Bornology.IsBounded A ↔ ∃ ε : ℝ≥0, 0 < ε ∧ ∀ x ∈ A, ε ≤ x.toNNReal := by
  have hind : Bornology.IsBounded A ↔ Bornology.IsBounded ((fun x : JumpSize ↦ x.toNNReal⁻¹) '' A) :=
    Bornology.isBounded_induced
  rw [hind]
  have hbdd : Bornology.IsBounded ((fun x : JumpSize ↦ x.toNNReal⁻¹) '' A) ↔
      BddAbove ((fun x : JumpSize ↦ x.toNNReal⁻¹) '' A) := by
    rw [isBounded_iff_bddBelow_bddAbove]
    exact ⟨fun h => h.2, fun h => ⟨⟨0, fun y _ => bot_le⟩, h⟩⟩
  rw [hbdd]
  constructor
  · rintro ⟨C, hC⟩
    by_cases hC0 : C = 0
    · refine ⟨1, zero_lt_one, ?_⟩
      intro x hx
      have h := hC (show x.toNNReal⁻¹ ∈ (fun x : JumpSize ↦ x.toNNReal⁻¹) '' A from ⟨x, hx, rfl⟩)
      rw [hC0] at h
      have hpos : 0 < x.toNNReal⁻¹ := inv_pos.mpr x.2
      exact absurd h (not_le_of_gt hpos)
    · have hCpos : 0 < C := lt_of_le_of_ne bot_le (Ne.symm hC0)
      refine ⟨C⁻¹, inv_pos.mpr hCpos, fun x hx => ?_⟩
      have h := hC (show x.toNNReal⁻¹ ∈ (fun x : JumpSize ↦ x.toNNReal⁻¹) '' A from ⟨x, hx, rfl⟩)
      rw [← NNReal.coe_le_coe] at h ⊢
      rw [NNReal.coe_inv] at h
      have hCposR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hCpos
      have hxposR : (0 : ℝ) < (x.toNNReal : ℝ) := by exact_mod_cast x.2
      exact (inv_le_comm₀ hCposR hxposR).mpr h
  · rintro ⟨ε, hε, hA⟩
    refine ⟨ε⁻¹, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    rw [← NNReal.coe_le_coe]
    rw [NNReal.coe_inv, NNReal.coe_inv]
    have hxposR : (0 : ℝ) < (x.toNNReal : ℝ) := by exact_mod_cast x.2
    have hεposR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    have hεx : (ε : ℝ) ≤ (x.toNNReal : ℝ) := by exact_mod_cast hA x hx
    exact (inv_le_inv₀ hxposR hεposR).mpr hεx

/-- Check of `Filtration.ofTimeMeasure`: it is the filtration of Chapter 10 for a random measure on
`ℝ₊ × T`, in the case of a single mark. -/
theorem ofTimeMeasure_eq_ofRandomMeasure {Ω : Type*} {m : MeasurableSpace Ω} {ξ : Ω → Measure ℝ≥0}
    (hξ : Measurable ξ) (hξ' : Measurable fun ω ↦ (ξ ω).map fun t ↦ (t, ())) :
    Filtration.ofTimeMeasure ξ hξ = Filtration.ofRandomMeasure (fun ω ↦ (ξ ω).map fun t ↦ (t, ())) hξ' := by
  apply Filtration.ext
  funext t
  simp only [Filtration.ofTimeMeasure, Filtration.ofRandomMeasure, Filtration.induced]
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    let Y : Ω → ({B : Set Unit // MeasurableSet B} → ℝ≥0∞) :=
      fun ω B => (ξ ω).map (fun t : ℝ≥0 ↦ (t, ())) (Set.Ioc 0 s ×ˢ B.1)
    have hEval : Measurable fun (f : {B : Set Unit // MeasurableSet B} → ℝ≥0∞) =>
        f ⟨Set.univ, MeasurableSet.univ⟩ :=
      measurable_pi_apply _
    have hXeq : (fun ω => ξ ω (Set.Ioc 0 s)) =
        (fun f : {B : Set Unit // MeasurableSet B} → ℝ≥0∞ => f ⟨Set.univ, MeasurableSet.univ⟩) ∘ Y := by
      funext ω
      simp only [Function.comp_apply, Y]
      rw [Measure.map_apply (measurable_prodMk_right (y := ()))
        (measurableSet_Ioc.prod MeasurableSet.univ)]
      congr 1
      ext u
      simp [and_comm]
    rw [hXeq]
    exact (MeasurableSpace.comap_le_comap_of_eq_comp _ hEval rfl).trans
      (le_iSup₂ (f := fun s (_ : s ≤ t) =>
        MeasurableSpace.comap (fun ω (B : {B : Set Unit // MeasurableSet B}) =>
          (ξ ω).map (fun t : ℝ≥0 ↦ (t, ())) (Set.Ioc 0 s ×ˢ B.1)) inferInstance) s hs)
  · refine iSup₂_le fun s hs => ?_
    let m' : MeasurableSpace Ω :=
      ⨆ s, ⨆ (_ : s ≤ t), MeasurableSpace.comap (fun ω => ξ ω (Set.Ioc 0 s)) inferInstance
    have hY : @Measurable Ω ({B : Set Unit // MeasurableSet B} → ℝ≥0∞) m' inferInstance
        (fun ω (B : {B : Set Unit // MeasurableSet B}) =>
          (ξ ω).map (fun t : ℝ≥0 ↦ (t, ())) (Set.Ioc 0 s ×ˢ B.1)) := by
      refine @Measurable.of_eval Ω {B : Set Unit // MeasurableSet B} (fun _ => ℝ≥0∞) m' _ _ ?_
      intro B
      by_cases hB : (() : Unit) ∈ B.1
      · have hBuniv : B.1 = Set.univ := by
          ext u
          simp only [Set.mem_univ, iff_true]
          obtain rfl : u = () := Subsingleton.elim u ()
          exact hB
        have hfun : (fun ω => (ξ ω).map (fun t : ℝ≥0 ↦ (t, ())) (Set.Ioc 0 s ×ˢ B.1)) =
            (fun ω => ξ ω (Set.Ioc 0 s)) := by
          funext ω
          rw [Measure.map_apply (measurable_prodMk_right (y := ()))
            (measurableSet_Ioc.prod B.2)]
          congr 1
          rw [hBuniv]
          ext u
          simp
        rw [hfun]
        have hle : MeasurableSpace.comap (fun ω => ξ ω (Set.Ioc 0 s)) inferInstance ≤ m' :=
          le_iSup₂ (f := fun s (_ : s ≤ t) =>
            MeasurableSpace.comap (fun ω => ξ ω (Set.Ioc 0 s)) inferInstance) s hs
        exact @Measurable.mono Ω ℝ≥0∞ _ m' inferInstance inferInstance _
          (comap_measurable (fun ω => ξ ω (Set.Ioc 0 s))) hle le_rfl
      · have hBempty : B.1 = ∅ := by
          ext u
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hu
          obtain rfl : u = () := Subsingleton.elim u ()
          exact hB hu
        have hfun : (fun ω => (ξ ω).map (fun t : ℝ≥0 ↦ (t, ())) (Set.Ioc 0 s ×ˢ B.1)) = fun _ => 0 := by
          funext ω
          rw [hBempty, Set.prod_empty, Measure.map_apply (measurable_prodMk_right (y := ()))
            MeasurableSet.empty]
          simp
        rw [hfun]
        exact @measurable_const ℝ≥0∞ Ω inferInstance m' (0 : ℝ≥0∞)
    exact hY.comap_le

private lemma lintegral_eq_of_hasLaw {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ≥0∞} {μ : Measure ℝ≥0∞} (hX : HasLaw X μ P) :
    ∫⁻ ω, X ω ∂P = ∫⁻ x, x ∂μ := by
  rw [← hX.map_eq]
  exact (lintegral_map' aemeasurable_id hX.aemeasurable).symm

/-- Check of `HasPoissonLaw`: the parameter is the mean, which is finite. The constant `0` is
Poisson distributed, and the constant `∞` is not. -/
theorem hasPoissonLaw_spec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] :
    (∀ X : Ω → ℝ≥0∞, HasPoissonLaw X P ↔ ∫⁻ ω, X ω ∂P ≠ ∞ ∧
      HasLaw X ((poissonMeasure (∫⁻ ω, X ω ∂P).toNNReal).map fun n : ℕ ↦ (n : ℝ≥0∞)) P) ∧
      HasPoissonLaw (fun _ : Ω ↦ 0) P ∧ ¬ HasPoissonLaw (fun _ : Ω ↦ ∞) P := by
  have hA : ∀ X : Ω → ℝ≥0∞, HasPoissonLaw X P ↔ ∫⁻ ω, X ω ∂P ≠ ∞ ∧
      HasLaw X ((poissonMeasure (∫⁻ ω, X ω ∂P).toNNReal).map fun n : ℕ ↦ (n : ℝ≥0∞)) P := by
    intro X
    constructor
    · rintro ⟨c, hc⟩
      have hlint : ∫⁻ ω, X ω ∂P = (c : ℝ≥0∞) := by
        rw [lintegral_eq_of_hasLaw hc, lintegral_map_poissonMeasure c]
      constructor
      · rw [hlint]
        exact ENNReal.coe_ne_top
      · have hto : (∫⁻ ω, X ω ∂P).toNNReal = c := by
          rw [hlint, ENNReal.toNNReal_coe]
        rw [hto]
        exact hc
    · rintro ⟨hfin, hlaw⟩
      exact ⟨(∫⁻ ω, X ω ∂P).toNNReal, hlaw⟩
  refine ⟨hA, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul, poissonMeasure_zero,
      Measure.map_dirac]
    simp
  · intro h
    have hspec := (hA (fun _ : Ω => (∞ : ℝ≥0∞))).mp h
    have hlin : ∫⁻ _ : Ω, (∞ : ℝ≥0∞) ∂P = ∞ := by
      rw [lintegral_const, measure_univ, mul_one]
    exact hspec.1 hlin

end Kallenberg.Internal.PointProcesses
