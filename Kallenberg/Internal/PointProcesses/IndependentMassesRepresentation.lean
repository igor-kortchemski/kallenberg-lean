/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonIntegral
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonProcess
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.IndependentMarkedIncrements
public import Kallenberg.Internal.PointProcesses.MarkedSymmetryChecks
public import Kallenberg.Internal.PointProcesses.MarkingFiltrationChecks
public import Kallenberg.Internal.LimitTheorems.ThreeSeries
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
public import Kallenberg.Internal.PointProcesses.IndependentIncrementConstancy
public import Kallenberg.Internal.PointProcesses.MarkedMeasureSeries
public import Kallenberg.Internal.PointProcesses.MarkedIntegralCriterion
public import Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
public import Kallenberg.Internal.PointProcesses.PartitionCells

/-! # Auxiliary results ([kallenberg2021], 15.11)

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] localizedSpace_unit

/-! ### Measurable diffuse and atomic parts of a random measure -/

open Classical in
private noncomputable def boundedlyFiniteMeasureOfMeasure {S : Type*} [MeasurableSpace S]
    [Bornology S] (μ : Measure S) : BoundedlyFiniteMeasure S :=
  if h : μ.IsBoundedlyFinite then ⟨μ, h⟩ else ⟨0, inferInstance⟩

private lemma boundedlyFiniteMeasureOfMeasure_eq {S : Type*} [MeasurableSpace S] [Bornology S]
    {μ : Measure S} (h : μ.IsBoundedlyFinite) :
    boundedlyFiniteMeasureOfMeasure μ = ⟨μ, h⟩ := by
  classical
  simp only [boundedlyFiniteMeasureOfMeasure]
  exact dite_eq_left h

private lemma measurable_boundedlyFiniteMeasureOfMeasure {S : Type*} [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] :
    Measurable (boundedlyFiniteMeasureOfMeasure (S := S)) := by
  classical
  apply BoundedlyFiniteMeasure.measurableEmbedding_val.measurable_comp_iff.1
  change Measurable (fun μ : Measure S => (boundedlyFiniteMeasureOfMeasure μ).1)
  have hfun : (fun μ : Measure S => (boundedlyFiniteMeasureOfMeasure μ).1) =
      fun μ => if μ.IsBoundedlyFinite then μ else 0 := by
    funext μ
    by_cases h : μ.IsBoundedlyFinite <;> simp [boundedlyFiniteMeasureOfMeasure, h]
  rw [hfun]
  exact Measurable.ite BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite measurable_id
    measurable_const

private lemma diffuse_apply_restrictBoundedlyFinite {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S]
    (D : ∀ μ : BoundedlyFiniteMeasure S, Kallenberg.AtomicDecomposition μ)
    {B : Set S} (hB : MeasurableSet B) (μ : BoundedlyFiniteMeasure S) :
    (D (restrictBoundedlyFinite B μ)).diffuse.1 B = (D μ).diffuse.1 B := by
  classical
  have hdiff1 := (D (restrictBoundedlyFinite B μ)).diffuse_eq_and_atomic_eq.1
  have hdiff2 := (D μ).diffuse_eq_and_atomic_eq.1
  rw [hdiff1, hdiff2]
  change ((μ.1.restrict B).restrict (Measure.atoms (μ.1.restrict B))ᶜ) B =
    (μ.1.restrict (Measure.atoms μ.1)ᶜ) B
  have hatoms : Measure.atoms (μ.1.restrict B) = Measure.atoms μ.1 ∩ B := by
    ext s
    have hval : (μ.1.restrict B) {s} = if s ∈ B then μ.1 {s} else 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton s)]
      by_cases hs : s ∈ B
      · rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hs), ite_eq_left hs]
      · rw [Set.singleton_inter_eq_empty.mpr hs, measure_empty, ite_eq_right hs]
    simp only [Measure.atoms, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [hval]
    by_cases hs : s ∈ B
    · simp [hs]
    · simp [hs]
  have hCatoms : MeasurableSet (Measure.atoms μ.1) :=
    (countably_atoms_of_boundedlyFinite μ).measurableSet
  rw [Measure.restrict_apply hB]
  rw [hatoms]
  have ht : MeasurableSet (B ∩ (Measure.atoms μ.1 ∩ B)ᶜ) :=
    hB.inter ((hCatoms.inter hB).compl)
  rw [Measure.restrict_apply ht]
  have hset : (B ∩ (Measure.atoms μ.1 ∩ B)ᶜ) ∩ B = B ∩ (Measure.atoms μ.1)ᶜ := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_compl_iff]
    constructor <;> intro h
    · exact ⟨h.1.1, fun hA => h.1.2 ⟨hA, h.1.1⟩⟩
    · exact ⟨⟨h.1, fun hA => h.2 hA.1⟩, h.1⟩
  rw [hset, Measure.restrict_apply hB]

private lemma iIndepFun_restrictBoundedlyFinite_of_hasIndepMasses {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} (hξ : IsRandomMeasure ξ P)
    (H : HasIndepMasses ξ P) (ξ' : Ω → BoundedlyFiniteMeasure S)
    (hξeq : ∀ᵐ ω ∂P, ξ ω = (ξ' ω).1) (n : ℕ) (B : Fin n → Set S)
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun i ω => restrictBoundedlyFinite (B i) (ξ' ω)) P := by
  classical
  let f : S → S × Unit := fun s => (s, ())
  have hf_meas : Measurable f := measurable_id.prodMk measurable_const
  let ξU : Ω → Measure (S × Unit) := fun ω => (ξ ω).map f
  have hξU_meas : Measurable ξU := (Measure.measurable_map f hf_meas).comp hξ.measurable
  have hξU_bf : ∀ᵐ ω ∂P, (ξU ω).IsBoundedlyFinite := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    rw [Measure.isBoundedlyFinite_iff_seq]
    intro k
    rw [show ξU ω = (ξ ω).map f from rfl,
      Measure.map_apply hf_meas (LocalizedSpace.measurableSet_seq (S := S × Unit) k)]
    refine lt_of_le_of_lt (measure_mono ?_)
      (hω.measure_lt_top_of_isBounded ((LocalizedSpace.isBounded_seq (S := S × Unit) k).image_fst))
    intro s hs
    exact ⟨(s, ()), hs, rfl⟩
  have hξU : IsRandomMeasure ξU P := ⟨hξU_meas, hξU_bf⟩
  have hξU_ind : HasIndepMarkedMasses ξU P :=
    (hasIndepMarkedMasses_unit_iff hξ.measurable).mpr H
  have hξU_restrict : iIndepFun (fun i ω => (ξU ω).restrict (B i ×ˢ Set.univ)) P :=
    iIndepFun_restrict_of_hasIndepMarkedMasses hξU hξU_ind hB hdisj
  have hξ_restrict : iIndepFun (fun i ω => (ξ ω).restrict (B i)) P := by
    have hcomp := hξU_restrict.comp
      (fun _ (ρ : Measure (S × Unit)) => ρ.map Prod.fst)
      (fun _ => Measure.measurable_map Prod.fst measurable_fst)
    refine (iIndepFun_congr (f := fun i ω => ((ξU ω).restrict (B i ×ˢ Set.univ)).map Prod.fst)
      (g := fun i ω => (ξ ω).restrict (B i)) ?_).mp hcomp
    intro i
    filter_upwards with ω
    ext C hC
    rw [Measure.map_apply measurable_fst hC, Measure.restrict_apply (measurable_fst hC)]
    change ((ξ ω).map f) (Prod.fst ⁻¹' C ∩ (B i ×ˢ Set.univ)) = ((ξ ω).restrict (B i)) C
    rw [Measure.map_apply hf_meas ((measurable_fst hC).inter ((hB i).prod MeasurableSet.univ)),
      Measure.restrict_apply hC]
    congr 1
    ext s
    simp [f]
  have hξ'_restrict : iIndepFun (fun i ω => (ξ' ω : Measure S).restrict (B i)) P := by
    refine (iIndepFun_congr (f := fun i ω => (ξ ω).restrict (B i))
      (g := fun i ω => (ξ' ω : Measure S).restrict (B i)) ?_).mp hξ_restrict
    intro i
    filter_upwards [hξeq] with ω hω
    rw [hω]
    rfl
  have hR_ind : iIndepFun (fun i ω => restrictBoundedlyFinite (B i) (ξ' ω)) P := by
    have hcomp : iIndepFun (fun i ω => ((restrictBoundedlyFinite (B i) (ξ' ω)) : Measure S)) P := by
      refine (iIndepFun_congr (f := fun i ω => (ξ' ω : Measure S).restrict (B i))
        (g := fun i ω => ((restrictBoundedlyFinite (B i) (ξ' ω)) : Measure S)) ?_).mp hξ'_restrict
      intro i
      filter_upwards with ω
      rfl
    rw [iIndepFun_iff_iIndep] at hcomp ⊢
    convert hcomp using 2
    rw [show BoundedlyFiniteMeasure.instMeasurableSpace (S := S) =
      Measure.instMeasurableSpace.comap (fun μ : BoundedlyFiniteMeasure S => (μ : Measure S)) from rfl,
      MeasurableSpace.comap_comp]
    rfl
  exact hR_ind

private lemma hasIndepMasses_diffusePart {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
    [LocalizedSpace S] {ξ : Ω → Measure S} (hξ : IsRandomMeasure ξ P) (H : HasIndepMasses ξ P)
    (ξ' : Ω → BoundedlyFiniteMeasure S) (hξeq : ∀ᵐ ω ∂P, ξ ω = (ξ' ω).1)
    (D : ∀ μ : BoundedlyFiniteMeasure S, Kallenberg.AtomicDecomposition μ)
    (hDdiff : Measurable (fun μ : BoundedlyFiniteMeasure S => (D μ).diffuse)) :
    HasIndepMasses (fun ω => (D (ξ' ω)).diffuse.1) P := by
  classical
  intro n B hB hBb hdisj
  have hR_ind := iIndepFun_restrictBoundedlyFinite_of_hasIndepMasses hξ H ξ' hξeq n B hB hdisj
  have hηR := hR_ind.comp (fun i (ν : BoundedlyFiniteMeasure S) =>
      (D ν).diffuse.1 (B i))
    (fun i => (Measure.measurable_coe (hB i)).comp
      (BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp hDdiff))
  refine (iIndepFun_congr
    (f := fun i ω => (D (restrictBoundedlyFinite (B i) (ξ' ω))).diffuse.1 (B i))
    (g := fun i ω => (D (ξ' ω)).diffuse.1 (B i)) ?_).mp hηR
  intro i
  filter_upwards with ω
  exact diffuse_apply_restrictBoundedlyFinite D (hB i) (ξ' ω)

private lemma hasIndepMasses_of_exists_extendedPoisson {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} (α : Measure S)
    (η : Ω → Measure (S × JumpSize)) (hη : IsExtendedPoissonProcess η P)
    (heq : ∀ᵐ ω ∂P, ∀ B, MeasurableSet B →
      ξ ω B = α B + ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(η ω).marksOver B) :
    HasIndepMasses ξ P := by
  intro n B hB _ hdisj
  have hη_ind : HasIndepMarkedMasses η P :=
    (hasIndepMarkedMasses_iff_isExtendedPoissonProcess hη.isMarkedPointProcess).mpr hη
  have hmeasInd : iIndepFun (fun i ω => (η ω).marksOver (B i)) P :=
    hη_ind n B hB ‹_› hdisj
  let f : JumpSize → ℝ≥0∞ := fun x => (x.toNNReal : ℝ≥0∞)
  have hf : Measurable f :=
    measurable_coe_nnreal_ennreal.comp JumpSize.measurable_toNNReal
  have hscalarInd : iIndepFun
      (fun i ω => α (B i) + ∫⁻ x, f x ∂(η ω).marksOver (B i)) P :=
    hmeasInd.comp (fun i (ρ : Measure JumpSize) => α (B i) + ∫⁻ x, f x ∂ρ)
      (fun i => measurable_const.add (Measure.measurable_lintegral hf))
  refine (iIndepFun_congr (f := fun i ω => α (B i) +
      ∫⁻ x, f x ∂(η ω).marksOver (B i)) (g := fun i ω => ξ ω (B i)) ?_).mp hscalarInd
  intro i
  filter_upwards [heq] with ω hω
  exact (hω (B i) (hB i)).symm

/-- [kallenberg2021], Corollary 15.11 (Kingman): a random measure `ξ` on `S` has independent
increments iff, almost surely, `ξ B = α B + ∫ x η (B × dx)` for all measurable `B` together,
where `α` is a fixed boundedly finite measure and `η` is an extended Poisson process on
`S × (0, ∞)` satisfying the truncated first-moment condition. -/
theorem hasIndepMasses_iff_exists_extendedPoisson {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} (hξ : IsRandomMeasure ξ P) :
    HasIndepMasses ξ P ↔ ∃ (α : Measure S) (η : Ω → Measure (S × JumpSize)), α.IsBoundedlyFinite ∧
      IsExtendedPoissonProcess η P ∧
        (∀ B, MeasurableSet B → Bornology.IsBounded B →
          ∫⁻ x, min (x.toNNReal : ℝ≥0∞) 1 ∂(P.bind η).marksOver B < ∞) ∧
          ∀ᵐ ω ∂P, ∀ B, MeasurableSet B → ξ ω B = α B + ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(η ω).marksOver B := by
  classical
  constructor
  · intro H
    obtain ⟨D, hDdiff, _, hDmass, hDpos⟩ :=
      Kallenberg.exists_measurable_atomicDecomposition (S := S)
    let ξ' : Ω → BoundedlyFiniteMeasure S := fun ω => boundedlyFiniteMeasureOfMeasure (ξ ω)
    have hξ'meas : Measurable ξ' :=
      measurable_boundedlyFiniteMeasureOfMeasure.comp hξ.measurable
    have hξeq : ∀ᵐ ω ∂P, ξ ω = (ξ' ω).1 := by
      filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
      rw [show ξ' ω = ⟨ξ ω, hω⟩ from boundedlyFiniteMeasureOfMeasure_eq hω]
    let η : Ω → Measure (S × JumpSize) := fun ω => atomicMarkMeasure D (ξ' ω)
    have hη_mp : IsMarkedPointProcess η P :=
      isMarkedPointProcess_atomicMarkMeasure hξ'meas D hDmass hDpos
    have hη_marked : HasIndepMarkedMasses η P :=
      hasIndepMarkedMasses_atomicMarkMeasure hξ H ξ' hξ'meas hξeq D hDmass hDpos
    have hη_ext : IsExtendedPoissonProcess η P :=
      (hasIndepMarkedMasses_iff_isExtendedPoissonProcess hη_mp).mp hη_marked
    let δ : Ω → Measure S := fun ω => (D (ξ' ω)).diffuse.1
    have hδmeas : Measurable δ :=
      (BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp hDdiff).comp hξ'meas
    have hδbf : ∀ ω, (δ ω).IsBoundedlyFinite := fun ω => (D (ξ' ω)).diffuse.2
    have hδdiff : ∀ ω s, δ ω {s} = 0 := fun ω s => (D (ξ' ω)).diffuse_null s
    have hδ_ind : HasIndepMasses δ P :=
      hasIndepMasses_diffusePart hξ H ξ' hξeq D hDdiff
    obtain ⟨α, hαbf, hδα⟩ :=
      exists_ae_eq_const_measure_of_hasIndepMasses_of_diffuse hδmeas hδbf hδdiff hδ_ind
    have heqAll : ∀ᵐ ω ∂P, ∀ B, MeasurableSet B →
        ξ ω B = α B + ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(η ω).marksOver B := by
      filter_upwards [hξeq, hδα] with ω hξω hδω
      intro B hB
      rw [hξω, ← hδω]
      calc
        (ξ' ω).1 B = ((D (ξ' ω)).diffuse.1 + (D (ξ' ω)).atomic.1) B := by
          rw [(D (ξ' ω)).decompose]
        _ = (D (ξ' ω)).diffuse.1 B + (D (ξ' ω)).atomic.1 B := Measure.add_apply _ _ B
        _ = (D (ξ' ω)).diffuse.1 B +
            ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(η ω).marksOver B := by
          rw [atomicMarkMeasure_lintegral_marksOver D (ξ' ω) hB]
    have hcrit : ∀ B, MeasurableSet B → Bornology.IsBounded B →
        ∫⁻ x, min (x.toNNReal : ℝ≥0∞) 1 ∂(P.bind η).marksOver B < ∞ := by
      intro B hB hBb
      have hleft : ∀ᵐ ω ∂P, ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(η ω).marksOver B < ∞ := by
        filter_upwards [heqAll, hξ.ae_isBoundedlyFinite] with ω hω hbf
        have hξBlt : ξ ω B < ∞ := hbf.measure_lt_top_of_isBounded hBb
        have heqB := hω B hB
        have hsumlt : α B + ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(η ω).marksOver B < ∞ := by
          rwa [← heqB]
        exact (ENNReal.add_lt_top.mp hsumlt).2
      exact (ae_lintegral_marksOver_lt_top_iff hη_ext hB).mp hleft
    refine ⟨α, η, hαbf, hη_ext, hcrit, heqAll⟩
  · rintro ⟨α, η, _, hη, _, heq⟩
    exact hasIndepMasses_of_exists_extendedPoisson α η hη heq

end Kallenberg.Internal.PointProcesses
