/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.PointMeasure

/-! # Auxiliary results: the simple version of a point process

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.MarkedPoisson`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [MeasurableSpace T]

/-- The counting measure on the atoms of a point measure is boundedly finite. -/
private lemma isBoundedlyFinite_count_restrict_atoms [StandardBorelSpace S] [Bornology S]
    [LocalizedSpace S] {μ : Measure S} (hμ : μ.IsPointMeasure) :
    (Measure.count.restrict μ.atoms).IsBoundedlyFinite := by
  have hbf : μ.IsBoundedlyFinite := isBoundedlyFinite_of_isPointMeasure hμ
  refine ⟨fun B hB => ?_⟩
  obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hB
  refine (measure_mono hn).trans_lt ?_
  rw [Measure.restrict_apply (LocalizedSpace.measurableSet_seq n), Measure.count_apply_lt_top]
  refine Kallenberg.Internal.Measure.finite_inter_of_one_le μ
    (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded
      (LocalizedSpace.isBounded_seq n)).ne (fun s hs => ?_)
  obtain ⟨m, hm⟩ := hμ {s} (measurableSet_singleton s) Bornology.isBounded_singleton
  have hs' : 0 < μ {s} := hs
  rw [hm] at hs' ⊢
  exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hs')

/-- A simple point measure is the counting measure on its atoms. -/
private lemma eq_count_restrict_atoms_of_isSimplePointMeasure [StandardBorelSpace S] [Bornology S]
    [LocalizedSpace S] {μ : Measure S} (hs : μ.IsSimplePointMeasure) :
    μ = Measure.count.restrict μ.atoms := by
  have hpt : μ.IsPointMeasure := hs.1
  have hbf : μ.IsBoundedlyFinite := isBoundedlyFinite_of_isPointMeasure hpt
  obtain ⟨D, hD0, _⟩ :=
    (Kallenberg.isPointMeasure_iff_atomicDecomposition (S := S) ⟨μ, hbf⟩).1 hpt
  have hμeq := D.decompose
  change (μ : Measure S) = _ at hμeq
  rw [D.atomic_eq_sum] at hμeq
  have hinj := Kallenberg.Internal.Measure.inr_inj_of_injOn D.position_active D.position_injOn
  have hpos : ∀ k s, D.position k = Sum.inr s → 0 < D.mass k := fun k s hk =>
    D.mass_pos k ((D.position_active k).1 ⟨s, hk⟩)
  have hatoms : μ.atoms = {s | ∃ k, D.position k = Sum.inr s} := by
    ext s
    exact Kallenberg.Internal.Measure.apply_singleton_pos_iff D.diffuse_null hμeq hinj hpos s
  have hAcount : μ.atoms.Countable := by
    rw [hatoms]
    exact (Set.countable_range D.position).preimage Sum.inr_injective
  let sumD : Measure S := Measure.sum fun k =>
    Sum.elim (fun _ : Unit => (0 : Measure S))
      (fun s : S => (D.mass k : ℝ≥0∞) • Measure.dirac s) (D.position k)
  have hsumc : sumD μ.atomsᶜ = 0 :=
    Kallenberg.Internal.Measure.sum_elim_dirac_apply_eq_zero D.mass D.position
      hAcount.measurableSet.compl (fun i x hx hxA => hxA (by rw [hatoms]; exact ⟨i, hx⟩))
  have hμc : μ μ.atomsᶜ = 0 := by
    have hμeq' : (μ : Measure S) = D.diffuse.1 + sumD := by
      simpa [sumD] using hμeq
    calc
      μ μ.atomsᶜ = (D.diffuse.1 + sumD) μ.atomsᶜ :=
        congrArg (fun ν : Measure S => ν μ.atomsᶜ) hμeq'
      _ = D.diffuse.1 μ.atomsᶜ + sumD μ.atomsᶜ := by rw [Measure.add_apply]
      _ = 0 := by simp [hD0, hsumc]
  have hνc : (Measure.count.restrict μ.atoms) μ.atomsᶜ = 0 := by
    rw [Measure.restrict_apply hAcount.measurableSet.compl, Set.compl_inter_self, measure_empty]
  have hsing : ∀ s, μ {s} = (Measure.count.restrict μ.atoms) {s} := by
    intro s
    by_cases hmem : s ∈ μ.atoms
    · have hpos' : 0 < μ {s} := hmem
      have hμ1 : μ {s} = 1 := by
        rcases hs.2 s with h0 | h1
        · exact absurd h0 (ne_of_gt hpos')
        · exact h1
      have hν1 : (Measure.count.restrict μ.atoms) {s} = 1 := by
        rw [Measure.restrict_apply (measurableSet_singleton s)]
        have hset : {s} ∩ μ.atoms = {s} :=
          Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hmem)
        rw [hset]
        simp
      rw [hμ1, hν1]
    · have hμ0 : μ {s} = 0 := by
        have hnot : ¬ 0 < μ {s} := hmem
        exact nonpos_iff_eq_zero.mp (not_lt.mp hnot)
      have hν0 : (Measure.count.restrict μ.atoms) {s} = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton s)]
        have hset : {s} ∩ μ.atoms = ∅ := Set.singleton_inter_eq_empty.mpr hmem
        rw [hset]
        simp
      rw [hμ0, hν0]
  exact Kallenberg.Internal.Measure.measure_ext_of_countable hAcount hμc hνc
    (fun s _ => hsing s)

/-- Check of `Measure.simpleVersion`: for a point measure, `μ*` is the counting measure on the atoms
of `μ`. It is simple, and it is `μ` if `μ` is simple. -/
theorem simpleVersion_spec [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {μ : Measure S} (hμ : μ.IsPointMeasure) :
    μ.simpleVersion = Measure.count.restrict μ.atoms ∧ μ.simpleVersion.IsSimplePointMeasure ∧
      (∀ s, μ.simpleVersion {s} = if μ {s} = 0 then 0 else 1) ∧ (μ.IsSimplePointMeasure → μ.simpleVersion = μ) := by
  have hbf : μ.IsBoundedlyFinite := isBoundedlyFinite_of_isPointMeasure hμ
  have hbfc : (Measure.count.restrict μ.atoms).IsBoundedlyFinite :=
    isBoundedlyFinite_count_restrict_atoms hμ
  let m0 : {m : BoundedlyFiniteMeasure S // m.1.IsPointMeasure} := ⟨⟨μ, hbf⟩, hμ⟩
  have hsv : μ.simpleVersion = (BoundedlyFiniteMeasure.simplePart m0).1 := by
    simp [Measure.simpleVersion, hbf, hμ, m0]
  have hspec := BoundedlyFiniteMeasure.simplePart_spec (S := S) m0
  have hcount : (BoundedlyFiniteMeasure.simplePart m0).1 = Measure.count.restrict μ.atoms := by
    simp [BoundedlyFiniteMeasure.simplePart, hbfc, m0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsv, hcount]
  · rw [hsv]
    exact hspec.1
  · intro s
    rw [hsv]
    simpa [m0] using hspec.2 s
  · intro hs
    rw [hsv, hcount]
    exact (eq_count_restrict_atoms_of_isSimplePointMeasure hs).symm

/-- The simple version of any measure is boundedly finite. -/
private lemma isBoundedlyFinite_simpleVersion [Bornology S] (μ : Measure S) :
    μ.simpleVersion.IsBoundedlyFinite := by
  unfold Measure.simpleVersion
  split_ifs with h
  · exact (BoundedlyFiniteMeasure.simplePart _).2
  · exact Measure.instIsBoundedlyFiniteZero

/-- The map `μ ↦ μ*` is measurable on all measures. -/
lemma measurable_simpleVersion [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    Measurable (Measure.simpleVersion : Measure S → Measure S) := by
  classical
  have hzero : (0 : Measure S).IsPointMeasure := fun B _ _ => ⟨0, by simp⟩
  have hset : MeasurableSet {μ : Measure S | μ.IsBoundedlyFinite ∧ μ.IsPointMeasure} :=
    measurableSet_isBoundedlyFinite_and_isPointMeasure
  let f0 : Measure S → BoundedlyFiniteMeasure S := fun μ =>
    if h : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure then ⟨μ, h.1⟩ else ⟨0, inferInstance⟩
  have hf0 : Measurable f0 := by
    rw [BoundedlyFiniteMeasure.measurable_iff]
    intro B hB _
    have hfun : (fun μ : Measure S ↦ (f0 μ).1 B) =
        fun μ : Measure S ↦ if h : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure then μ B else 0 := by
      funext μ
      by_cases h : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure <;> simp [f0, h]
    rw [hfun]
    exact Measurable.ite hset (Measure.measurable_coe hB) measurable_const
  have hprop : ∀ μ : Measure S, (f0 μ).1.IsPointMeasure := fun μ => by
    by_cases h : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure
    · have hf0μ : f0 μ = ⟨μ, h.1⟩ := by
        simp [f0, h]
        exact Subtype.ext rfl
      rw [hf0μ]
      exact h.2
    · have hf0μ : f0 μ = ⟨0, inferInstance⟩ := by
        simp [f0, h]
        exact Subtype.ext rfl
      rw [hf0μ]
      exact hzero
  let g : Measure S → {m : BoundedlyFiniteMeasure S // m.1.IsPointMeasure} :=
    fun μ => ⟨f0 μ, hprop μ⟩
  have hg : Measurable g := hf0.subtype_mk (h := hprop)
  have hcomp : Measurable (fun μ : Measure S =>
      (BoundedlyFiniteMeasure.simplePart (g μ)).1) :=
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp
      ((Kallenberg.measurable_diffusePart_simplePart (S := S)).2.comp hg)
  convert hcomp using 1
  funext μ
  by_cases h : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure
  · have hsv : Measure.simpleVersion μ =
        (BoundedlyFiniteMeasure.simplePart ⟨⟨μ, h.1⟩, h.2⟩).1 := by
      simp [Measure.simpleVersion, h]
    have hgμ : g μ = ⟨⟨μ, h.1⟩, h.2⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      simp [g, f0, h]
    rw [hsv, hgμ]
  · have hsv : Measure.simpleVersion μ = 0 := by simp [Measure.simpleVersion, h]
    have hgμ : g μ = ⟨⟨0, (inferInstance : (0 : Measure S).IsBoundedlyFinite)⟩, hzero⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      simp [g, f0, h]
    have hsp0 : (BoundedlyFiniteMeasure.simplePart
        (⟨⟨0, (inferInstance : (0 : Measure S).IsBoundedlyFinite)⟩, hzero⟩ :
          {m : BoundedlyFiniteMeasure S // m.1.IsPointMeasure})).1 = 0 := by
      have hspec0 := (simpleVersion_spec (S := S) hzero).1
      have hbf0zero : (0 : Measure S).IsBoundedlyFinite := Measure.instIsBoundedlyFiniteZero
      have hsv0 : (0 : Measure S).simpleVersion =
          (BoundedlyFiniteMeasure.simplePart ⟨⟨0, inferInstance⟩, hzero⟩).1 := by
        simp [Measure.simpleVersion, hbf0zero, hzero]
      have hatoms0 : (0 : Measure S).atoms = ∅ := by
        ext s
        simp [Measure.atoms]
      rw [hsv0, hatoms0, Measure.restrict_empty] at hspec0
      exact hspec0
    rw [hsv, hgμ, hsp0]

set_option linter.unusedSectionVars false in
/-- Check of `Measure.simpleVersion`: the map `μ ↦ μ*` is measurable, and it sends a point process
to a point process. -/
theorem isPointProcess_simpleVersion [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    Measurable (Measure.simpleVersion : Measure S → Measure S) ∧
      ∀ ξ : Ω → Measure S, IsPointProcess ξ P → IsPointProcess (fun ω ↦ (ξ ω).simpleVersion) P := by
  refine ⟨measurable_simpleVersion, ?_⟩
  intro ξ hξ
  exact { measurable := measurable_simpleVersion.comp hξ.measurable
          ae_isBoundedlyFinite := Filter.Eventually.of_forall fun ω => isBoundedlyFinite_simpleVersion (S := S) (ξ ω)
          ae_isPointMeasure := by
            filter_upwards [hξ.ae_isPointMeasure] with ω hω
            exact ((simpleVersion_spec (S := S) hω).2.1).1 }

end Kallenberg.Internal.PointProcesses
