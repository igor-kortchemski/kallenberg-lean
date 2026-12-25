/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Localized
public import Kallenberg.Measure.Supplements
public import Kallenberg.Measure.Definitions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Kallenberg.Internal.Measure.LocallyFinite

/-! # Locally finite measures on localized spaces

[kallenberg2021], 2.6 to 2.8, 2.18, 2.19, 2.23.

Among others, the decomposition of a locally finite measure into its atoms and its diffuse part,
with one measurable choice of the masses and positions of the atoms (Theorem 2.19). -/

@[expose] public section

open scoped Classical ENNReal NNReal Topology
open Set Filter Function

namespace MeasureTheory

section Theorem_2_6

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
  [LocalizedSpace S]

set_option linter.unusedSectionVars false in
/-- [kallenberg2021], Theorem 2.6. `volume` on `EuclideanSpace ℝ (Fin d)` is `d`-dimensional
Lebesgue measure, and the two invariance conditions act only on the first product factor. The
standard-Borel hypothesis on `S` is the book's convention. -/
theorem _root_.Kallenberg.lebesgue_prod_invariance {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × S)) [μ.IsBoundedlyFinite] :
    List.TFAE [
      ∃ ν : BoundedlyFiniteMeasure S, μ = volume.prod ν.1,
      ∀ h : EuclideanSpace ℝ (Fin d),
        Measure.map (fun p : EuclideanSpace ℝ (Fin d) × S ↦ (p.1 + h, p.2)) μ = μ,
      ∀ e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d),
        Measure.map (Prod.map e id) μ = μ] := by
  tfae_have 1 → 3 := by
    rintro ⟨ν, rfl⟩ e
    have := ν.2
    have := Measure.sigmaFinite_of_isBoundedlyFinite ν.1
    exact Kallenberg.Internal.Measure.map_prodMap_volume_prod e ν.1
  tfae_have 3 → 2 := by
    intro h3 h
    exact h3 (AffineIsometryEquiv.vaddConst ℝ h)
  tfae_have 2 → 1 := by
    intro h2
    obtain ⟨ν, hν, hμ⟩ :=
      Kallenberg.Internal.Measure.exists_prod_of_translation_invariant volume μ h2
    exact ⟨⟨ν, hν⟩, hμ⟩
  tfae_finish

end Theorem_2_6

section Lemma_2_7

/-- [kallenberg2021], Lemma 2.7, expressed with Bochner integrals and the norm on `ℝ`.
No theorem with this mean-continuity conclusion was found in the pinned Mathlib. -/
theorem _root_.Kallenberg.tendsto_integral_norm_translate_sub {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Measurable f)
    (hfi : HasFiniteIntegral f volume) :
    Tendsto (fun h : EuclideanSpace ℝ (Fin d) ↦
      ∫ x, ‖f (x + h) - f x‖ ∂volume) (𝓝 0) (𝓝 0) := by
  exact Kallenberg.Internal.Measure.tendsto_integral_norm_comp_add_sub
    ⟨hf.aestronglyMeasurable, hfi⟩

end Lemma_2_7

section Theorem_2_8

/-- The positive/negative pair predicate for Theorem 2.8 of [kallenberg2021].
Evaluations are compared only on bounded measurable sets. -/
def BoundedlyFiniteSignedMeasure.IsJordanPair {S : Type*} [MeasurableSpace S] [Bornology S]
    (ν : BoundedlyFiniteSignedMeasure S) (p : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S) :
    Prop :=
  p.1.1 ⟂ₘ p.2.1 ∧ ∀ B, MeasurableSet B → Bornology.IsBounded B →
    ν B = (p.1.1 B).toReal - (p.2.1 B).toReal

example {S : Type*} [MeasurableSpace S] [Bornology S]
    (ν : BoundedlyFiniteSignedMeasure S) (p : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S)
    (hp : ν.IsJordanPair p) : p.1.1 ⟂ₘ p.2.1 := hp.1

/-- [kallenberg2021], Theorem 2.8. The bounded measurable-set evaluation rule is the
translation of subtraction of locally finite measures; no standard-Borel hypothesis is needed. -/
theorem _root_.MeasureTheory.BoundedlyFiniteSignedMeasure.existsUnique_isJordanPair {S : Type*}
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    (ν : BoundedlyFiniteSignedMeasure S) :
    ∃! p : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S, ν.IsJordanPair p := by
  obtain ⟨μ₁, μ₂, h1, h2, hs, hv⟩ := Kallenberg.Internal.Measure.exists_jordan_pair ν
  refine ⟨(⟨μ₁, h1⟩, ⟨μ₂, h2⟩), ⟨hs, hv⟩, ?_⟩
  rintro ⟨⟨ρ₁, hρ₁⟩, ⟨ρ₂, hρ₂⟩⟩ ⟨hρs, hρv⟩
  obtain ⟨e1, e2⟩ := Kallenberg.Internal.Measure.jordan_pair_unique ν hρ₁ hρ₂ h1 h2 hρs hs
    hρv hv
  subst e1 e2
  rfl

/-- The Jordan pair of [kallenberg2021], Theorem 2.8: a pair satisfying `IsJordanPair` when
one exists (always, on a localized space, by Theorem 2.8), and the junk value `(0, 0)`
otherwise. The definition does not depend on the proof of Theorem 2.8. -/
noncomputable def BoundedlyFiniteSignedMeasure.jordanPair {S : Type*}
    [MeasurableSpace S] [Bornology S]
    (ν : BoundedlyFiniteSignedMeasure S) : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S :=
  if h : ∃ p, ν.IsJordanPair p then h.choose else (⟨0, inferInstance⟩, ⟨0, inferInstance⟩)

/-- The positive Jordan component of [kallenberg2021], Theorem 2.8. -/
noncomputable def BoundedlyFiniteSignedMeasure.posPart {S : Type*}
    [MeasurableSpace S] [Bornology S]
    (ν : BoundedlyFiniteSignedMeasure S) : BoundedlyFiniteMeasure S := ν.jordanPair.1

/-- The negative Jordan component of [kallenberg2021], Theorem 2.8. -/
noncomputable def BoundedlyFiniteSignedMeasure.negPart {S : Type*}
    [MeasurableSpace S] [Bornology S]
    (ν : BoundedlyFiniteSignedMeasure S) : BoundedlyFiniteMeasure S := ν.jordanPair.2

/-- On a localized space, `jordanPair` is a Jordan pair ([kallenberg2021], Theorem 2.8). -/
theorem BoundedlyFiniteSignedMeasure.isJordanPair_jordanPair {S : Type*}
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    (ν : BoundedlyFiniteSignedMeasure S) : ν.IsJordanPair ν.jordanPair := by
  have h : ∃ p, ν.IsJordanPair p := (_root_.MeasureTheory.BoundedlyFiniteSignedMeasure.existsUnique_isJordanPair ν).exists
  simp only [BoundedlyFiniteSignedMeasure.jordanPair, h, ↓reduceDIte]
  exact h.choose_spec

example {S : Type*} [MeasurableSpace S] [Bornology S]
    (ν : BoundedlyFiniteSignedMeasure S) : (ν.posPart, ν.negPart) = ν.jordanPair := rfl

end Theorem_2_8

section Theorem_2_18

/-- An atomic decomposition as in Theorem 2.18 (i) of [kallenberg2021]. The `card` initial
segment of `ℕ` indexes the atoms; `position` takes the left `Unit` value outside that segment,
so no point of `S` is needed when the space is empty. The `atomic` field packages the sum of
atoms with its bounded-finiteness proof. -/
structure _root_.Kallenberg.AtomicDecomposition {S : Type*} [MeasurableSpace S] [Bornology S]
    (μ : BoundedlyFiniteMeasure S) where
  /-- The diffuse component α. -/
  diffuse : BoundedlyFiniteMeasure S
  /-- The atomic component, the sum of the weighted Dirac measures. -/
  atomic : BoundedlyFiniteMeasure S
  diffuse_null : ∀ s, diffuse.1 {s} = 0
  /-- The number κ of atoms (possibly infinite). -/
  card : ℕ∞
  /-- The masses β_k of the atoms (zero outside the first `card` indices). -/
  mass : ℕ → ℝ≥0
  /-- The positions σ_k of the atoms, `Sum.inl ()` outside the first `card` indices. -/
  position : ℕ → Unit ⊕ S
  mass_pos : ∀ k : ℕ, (k : ℕ∞) < card → 0 < mass k
  mass_zero : ∀ k : ℕ, ¬ (k : ℕ∞) < card → mass k = 0
  position_active : ∀ k, (∃ s, position k = Sum.inr s) ↔ (k : ℕ∞) < card
  position_injOn : Set.InjOn position {k | (k : ℕ∞) < card}
  decompose : μ.1 = diffuse.1 + atomic.1
  atomic_eq_sum : atomic.1 = Measure.sum fun k ↦
    Sum.elim (fun _ : Unit ↦ 0) (fun s : S ↦ (mass k : ℝ≥0∞) • Measure.dirac s) (position k)

example {S : Type*} [MeasurableSpace S] [Bornology S] {μ : BoundedlyFiniteMeasure S}
    (D : _root_.Kallenberg.AtomicDecomposition μ) (s : S) : D.diffuse.1 {s} = 0 := D.diffuse_null s

/-- [kallenberg2021], Theorem 2.18 (i). The optional position function is the form of the
enumeration that also covers an empty space. -/
theorem _root_.Kallenberg.nonempty_atomicDecomposition {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] (μ : BoundedlyFiniteMeasure S) :
    Nonempty (_root_.Kallenberg.AtomicDecomposition μ) := by
  have : μ.1.IsBoundedlyFinite := μ.2
  have := Measure.sigmaFinite_of_isBoundedlyFinite μ.1
  obtain ⟨A, hA⟩ : ∃ A : Set S, ∀ s, s ∈ A ↔ 0 < μ.1 {s} :=
    ⟨{s | 0 < μ.1 {s}}, fun s ↦ Iff.rfl⟩
  have hcount : A.Countable := by
    rw [show A = {s | 0 < μ.1 {s}} from Set.ext hA]
    apply Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ.1) (As := fun s : S ↦ {s})
    · exact fun s ↦ measurableSet_singleton s
    · intro s t hst
      exact disjoint_singleton.mpr hst
  obtain ⟨c, p, hact, hinj, himg⟩ := Kallenberg.Internal.Measure.exists_enum_of_countable hcount
  have hfin : ∀ s, μ.1 {s} ≠ ∞ := fun s ↦
    (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded Bornology.isBounded_singleton).ne
  have hinj' := Kallenberg.Internal.Measure.inr_inj_of_injOn hact hinj
  refine ⟨⟨⟨μ.1.restrict Aᶜ, inferInstance⟩, ⟨μ.1.restrict A, inferInstance⟩, ?_, c,
    fun k ↦ Sum.elim (fun _ ↦ 0) (fun s ↦ (μ.1 {s}).toNNReal) (p k), p,
    ?_, ?_, hact, hinj, ?_, ?_⟩⟩
  · intro s
    change μ.1.restrict Aᶜ {s} = 0
    rw [Measure.restrict_apply (measurableSet_singleton s)]
    by_cases hs : s ∈ A
    · rw [Set.singleton_inter_eq_empty.mpr (by simpa using hs), measure_empty]
    · exact measure_mono_null Set.inter_subset_left
        (nonpos_iff_eq_zero.mp (not_lt.mp (fun h ↦ hs ((hA s).2 h))))
  · intro k hk
    obtain ⟨s, hs⟩ := (hact k).2 hk
    simp only [hs, Sum.elim_inr]
    exact ENNReal.toNNReal_pos ((hA s).1 ((himg s).2 ⟨k, hs⟩)).ne' (hfin s)
  · intro k hk
    rcases hp : p k with u | s
    · simp
    · exact absurd ((hact k).1 ⟨s, hp⟩) hk
  · exact (Measure.restrict_compl_add_restrict hcount.measurableSet).symm
  · change μ.1.restrict A = _
    refine Kallenberg.Internal.Measure.measure_ext_of_countable hcount ?_ ?_ ?_
    · rw [Measure.restrict_apply hcount.measurableSet.compl, Set.compl_inter_self, measure_empty]
    · exact Kallenberg.Internal.Measure.sum_elim_dirac_apply_eq_zero _ _
        hcount.measurableSet.compl (fun i x hx hxA ↦ hxA ((himg x).2 ⟨i, hx⟩))
    · intro s hs
      obtain ⟨k, hk⟩ := (himg s).1 hs
      rw [Measure.restrict_apply (measurableSet_singleton s),
        Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hs),
        Kallenberg.Internal.Measure.sum_elim_dirac_apply_singleton _ _ hinj' hk]
      simp [hk, ENNReal.coe_toNNReal (hfin s)]

/-- The atoms of a measure: the points of positive mass ([kallenberg2021], before Theorem
2.18). -/
def Measure.atoms {S : Type*} [MeasurableSpace S] (μ : Measure S) : Set S := {s | 0 < μ {s}}

/-- The diffuse part of a locally finite measure ([kallenberg2021], Theorem 2.18 (i)): its
restriction to the complement of its atoms. A direct definition, with no choice; on a standard
Borel space it is the diffuse component of every atomic decomposition. -/
noncomputable def BoundedlyFiniteMeasure.diffusePart {S : Type*} [MeasurableSpace S]
    [Bornology S] (μ : BoundedlyFiniteMeasure S) : BoundedlyFiniteMeasure S := by
  letI := μ.2; exact ⟨μ.1.restrict (Measure.atoms μ.1)ᶜ, inferInstance⟩

/-- The atomic part of a locally finite measure ([kallenberg2021], Theorem 2.18 (i)): its
restriction to its atoms. -/
noncomputable def BoundedlyFiniteMeasure.atomicPart {S : Type*} [MeasurableSpace S]
    [Bornology S] (μ : BoundedlyFiniteMeasure S) : BoundedlyFiniteMeasure S := by
  letI := μ.2; exact ⟨μ.1.restrict (Measure.atoms μ.1), inferInstance⟩

example {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] (s : S) :
    Measure.atoms (Measure.dirac s) = {s} := by
  ext x
  simp only [Measure.atoms, Set.mem_ofPred_eq, Measure.dirac_apply, Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply]
  by_cases h : s = x
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The diffuse and atomic parts add up to the measure ([kallenberg2021], Theorem 2.18 (i)). -/
theorem BoundedlyFiniteMeasure.toMeasure_eq_diffusePart_add_atomicPart {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] (μ : BoundedlyFiniteMeasure S) :
    μ.1 = μ.diffusePart.1 + μ.atomicPart.1 := by
  have : μ.1.IsBoundedlyFinite := μ.2
  have := Measure.sigmaFinite_of_isBoundedlyFinite μ.1
  have hcount : (Measure.atoms μ.1).Countable := by
    apply Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ.1) (As := fun s : S ↦ {s})
    · exact fun s ↦ measurableSet_singleton s
    · intro s t hst
      exact disjoint_singleton.mpr hst
  change μ.1 = μ.1.restrict (Measure.atoms μ.1)ᶜ + μ.1.restrict (Measure.atoms μ.1)
  exact (Measure.restrict_compl_add_restrict hcount.measurableSet).symm

/-- Every atomic decomposition has the canonical diffuse and atomic parts ([kallenberg2021],
Theorem 2.18 (i), (iii)). -/
theorem _root_.Kallenberg.AtomicDecomposition.diffuse_eq_and_atomic_eq {S : Type*}
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {μ : BoundedlyFiniteMeasure S} (D : _root_.Kallenberg.AtomicDecomposition μ) :
    D.diffuse = μ.diffusePart ∧ D.atomic = μ.atomicPart := by
  have hinj := Kallenberg.Internal.Measure.inr_inj_of_injOn D.position_active D.position_injOn
  have hμ := D.decompose
  rw [D.atomic_eq_sum] at hμ
  have hpos : ∀ k s, D.position k = Sum.inr s → 0 < D.mass k :=
    fun k s hk ↦ D.mass_pos k ((D.position_active k).1 ⟨s, hk⟩)
  have hP : Measure.atoms μ.1 = {s | ∃ k, D.position k = Sum.inr s} := Set.ext fun s ↦
    Kallenberg.Internal.Measure.apply_singleton_pos_iff D.diffuse_null hμ hinj hpos s
  have hcount : {s | ∃ k, D.position k = Sum.inr s}.Countable :=
    (Set.countable_range D.position).preimage Sum.inr_injective
  have hPm := hcount.measurableSet
  have : NullSingletonClass D.diffuse.1 := ⟨D.diffuse_null⟩
  have hdP : D.diffuse.1 {s | ∃ k, D.position k = Sum.inr s} = 0 := hcount.measure_zero _
  have haPc : D.atomic.1 {s | ∃ k, D.position k = Sum.inr s}ᶜ = 0 := by
    rw [D.atomic_eq_sum]
    exact Kallenberg.Internal.Measure.sum_elim_dirac_apply_eq_zero _ _ hPm.compl
      (fun i x hx hxP ↦ hxP ⟨i, hx⟩)
  constructor
  · apply Subtype.ext
    change D.diffuse.1 = μ.1.restrict (Measure.atoms μ.1)ᶜ
    rw [hP, D.decompose, Measure.restrict_add, Measure.restrict_eq_zero.mpr haPc, add_zero]
    conv_lhs => rw [← Measure.restrict_compl_add_restrict (μ := D.diffuse.1) hPm]
    rw [Measure.restrict_eq_zero.mpr hdP, add_zero]
  · apply Subtype.ext
    change D.atomic.1 = μ.1.restrict (Measure.atoms μ.1)
    rw [hP, D.decompose, Measure.restrict_add, Measure.restrict_eq_zero.mpr hdP, zero_add]
    conv_lhs => rw [← Measure.restrict_compl_add_restrict (μ := D.atomic.1) hPm]
    rw [Measure.restrict_eq_zero.mpr haPc, zero_add]

/-- [kallenberg2021], Theorem 2.18 (ii), with point measure meaning `ℕ`-valued on bounded measurable
sets. Positive integer masses implement the book's convention that active coefficients are nonzero.
-/
theorem _root_.Kallenberg.isPointMeasure_iff_atomicDecomposition {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] (μ : BoundedlyFiniteMeasure S) :
    μ.1.IsPointMeasure ↔ ∃ D : _root_.Kallenberg.AtomicDecomposition μ, D.diffuse.1 = 0 ∧
      ∀ k : ℕ, (k : ℕ∞) < D.card → ∃ n : ℕ, 0 < n ∧ D.mass k = n := by
  have : μ.1.IsBoundedlyFinite := μ.2
  constructor
  · intro hpt
    obtain ⟨D⟩ := Kallenberg.nonempty_atomicDecomposition μ
    have := Measure.sigmaFinite_of_isBoundedlyFinite μ.1
    have hA : (Measure.atoms μ.1).Countable := by
      apply Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ.1) (As := fun s : S ↦ {s})
      · exact fun s ↦ measurableSet_singleton s
      · intro s t hst
        exact disjoint_singleton.mpr hst
    have hdiff : D.diffuse.1 = μ.1.restrict (Measure.atoms μ.1)ᶜ :=
      congrArg Subtype.val D.diffuse_eq_and_atomic_eq.1
    have hμ := D.decompose
    rw [D.atomic_eq_sum] at hμ
    have hinj := Kallenberg.Internal.Measure.inr_inj_of_injOn D.position_active
      D.position_injOn
    refine ⟨D, ?_, ?_⟩
    · have : D.diffuse.1.IsBoundedlyFinite := D.diffuse.2
      apply Measure.ext_of_isBounded
      intro B hB hb
      rw [Measure.coe_zero, Pi.zero_apply]
      refine Kallenberg.Internal.Measure.measure_eq_zero_of_natValued D.diffuse.1
        D.diffuse_null hB (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded hb).ne ?_
      intro C hC hCB
      rw [hdiff, Measure.restrict_apply hC]
      exact hpt _ (hC.inter hA.measurableSet.compl)
        (hb.subset (Set.inter_subset_left.trans hCB))
    · intro k hk
      obtain ⟨s, hs⟩ := (D.position_active k).2 hk
      have hv := Kallenberg.Internal.Measure.apply_singleton_of_eq_inr D.diffuse_null hμ
        hinj hs
      obtain ⟨n, hn⟩ := hpt {s} (measurableSet_singleton s) Bornology.isBounded_singleton
      have hpos := D.mass_pos k hk
      have h1 : ((D.mass k : ℝ≥0∞)) = n := hv.symm.trans hn
      have h2 : D.mass k = n := by exact_mod_cast h1
      refine ⟨n, ?_, h2⟩
      rw [h2] at hpos
      exact_mod_cast hpos
  · rintro ⟨D, hD0, hDn⟩ B hB hb
    have hinj := Kallenberg.Internal.Measure.inr_inj_of_injOn D.position_active
      D.position_injOn
    have hμ := D.decompose
    rw [D.atomic_eq_sum] at hμ
    have hcount : {s | ∃ k, D.position k = Sum.inr s}.Countable :=
      (Set.countable_range D.position).preimage Sum.inr_injective
    have hPc : μ.1 {s | ∃ k, D.position k = Sum.inr s}ᶜ = 0 := by
      rw [hμ, Measure.add_apply, hD0, Measure.coe_zero, Pi.zero_apply, zero_add]
      exact Kallenberg.Internal.Measure.sum_elim_dirac_apply_eq_zero _ _
        hcount.measurableSet.compl (fun i x hx hxP ↦ hxP ⟨i, hx⟩)
    have hnatP : ∀ s ∈ {s | ∃ k, D.position k = Sum.inr s},
        ∃ n : ℕ, μ.1 {s} = n ∧ 0 < n := by
      rintro s ⟨k, hk⟩
      obtain ⟨n, hn0, hn⟩ := hDn k ((D.position_active k).1 ⟨s, hk⟩)
      refine ⟨n, ?_, hn0⟩
      rw [Kallenberg.Internal.Measure.apply_singleton_of_eq_inr D.diffuse_null hμ hinj hk, hn]
      simp
    have hF : (B ∩ {s | ∃ k, D.position k = Sum.inr s}).Finite :=
      Kallenberg.Internal.Measure.finite_inter_of_one_le μ.1
        (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded hb).ne (fun s hs ↦ by
          obtain ⟨n, hn, hn0⟩ := hnatP s hs
          rw [hn]
          exact Nat.one_le_cast.mpr hn0)
    have hBP : μ.1 B = μ.1 (B ∩ {s | ∃ k, D.position k = Sum.inr s}) := by
      have h0 : μ.1 (B \ {s | ∃ k, D.position k = Sum.inr s}) = 0 :=
        measure_mono_null (fun x hx ↦ hx.2) hPc
      have := measure_inter_add_sdiff (μ := μ.1) B hcount.measurableSet
      rw [h0, add_zero] at this
      exact this.symm
    rw [hBP, ← hF.coe_toFinset]
    refine Kallenberg.Internal.Measure.exists_nat_measure_finset μ.1 hF.toFinset
      (fun x hx ↦ ?_)
    obtain ⟨n, hn, -⟩ := hnatP x (hF.mem_toFinset.1 hx).2
    exact ⟨n, hn⟩

/-- [kallenberg2021], Theorem 2.18 (iii). Two representations have the same diffuse part and
their active coefficients and positions agree after a permutation of the index type. -/
theorem _root_.Kallenberg.atomicDecomposition_unique {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {μ : BoundedlyFiniteMeasure S}
    (D E : _root_.Kallenberg.AtomicDecomposition μ) :
    D.diffuse = E.diffuse ∧ ∃ e : ℕ ≃ ℕ, D.card = E.card ∧
      ∀ k, D.mass k = E.mass (e k) ∧ D.position k = E.position (e k) := by
  have key : ∀ F : Kallenberg.AtomicDecomposition μ, ∀ s,
      0 < μ.1 {s} ↔ ∃ k, F.position k = Sum.inr s := by
    intro F s
    have hμ := F.decompose
    rw [F.atomic_eq_sum] at hμ
    exact Kallenberg.Internal.Measure.apply_singleton_pos_iff F.diffuse_null hμ
      (Kallenberg.Internal.Measure.inr_inj_of_injOn F.position_active F.position_injOn)
      (fun k s hk ↦ F.mass_pos k ((F.position_active k).1 ⟨s, hk⟩)) s
  have hval : ∀ F : Kallenberg.AtomicDecomposition μ, ∀ k s,
      F.position k = Sum.inr s → μ.1 {s} = F.mass k := by
    intro F k s hk
    have hμ := F.decompose
    rw [F.atomic_eq_sum] at hμ
    exact Kallenberg.Internal.Measure.apply_singleton_of_eq_inr F.diffuse_null hμ
      (Kallenberg.Internal.Measure.inr_inj_of_injOn F.position_active F.position_injOn) hk
  refine ⟨D.diffuse_eq_and_atomic_eq.1.trans E.diffuse_eq_and_atomic_eq.1.symm, ?_⟩
  obtain ⟨hc, e, he⟩ := Kallenberg.Internal.Measure.exists_perm_of_enum D.position_active
    E.position_active D.position_injOn E.position_injOn
    (fun s ↦ (key D s).symm.trans (key E s))
  refine ⟨e, hc, fun k ↦ ⟨?_, he k⟩⟩
  rcases hp : D.position k with u | s
  · have hkD : ¬ (k : ℕ∞) < D.card := fun h ↦ by
      obtain ⟨s, hs⟩ := (D.position_active k).2 h
      rw [hp] at hs
      cases hs
    have hkE : ¬ ((e k : ℕ) : ℕ∞) < E.card := fun h ↦ by
      obtain ⟨s, hs⟩ := (E.position_active (e k)).2 h
      rw [← he k, hp] at hs
      cases hs
    rw [D.mass_zero k hkD, E.mass_zero _ hkE]
  · have hE : E.position (e k) = Sum.inr s := (he k).symm.trans hp
    exact ENNReal.coe_injective ((hval D k s hp).symm.trans (hval E (e k) s hE))

end Theorem_2_18

section Theorem_2_19

/-- A simple point measure in the sense of [kallenberg2021], before Theorem 2.19: it is
point-valued and every singleton has mass zero or one. -/
def Measure.IsSimplePointMeasure {S : Type*} [MeasurableSpace S] [Bornology S]
    (μ : Measure S) : Prop :=
  μ.IsPointMeasure ∧ ∀ s, μ {s} = 0 ∨ μ {s} = 1

example {S : Type*} [MeasurableSpace S] [Bornology S] :
    (0 : Measure S).IsSimplePointMeasure := by
  constructor
  · intro B _ _; exact ⟨0, by simp⟩
  · intro s; exact Or.inl (by simp)

/-- The simple version μ* of a point measure ([kallenberg2021], before Theorem 2.19):
counting measure on its atoms, when that is boundedly finite (always, for a point measure on a
localized Borel space), and the junk value `0` otherwise. A direct definition, with no choice
from an unproved theorem. -/
noncomputable def BoundedlyFiniteMeasure.simplePart {S : Type*} [MeasurableSpace S]
    [Bornology S] (μ : {μ : BoundedlyFiniteMeasure S // μ.1.IsPointMeasure}) :
    BoundedlyFiniteMeasure S :=
  if h : (Measure.count.restrict (Measure.atoms μ.1.1)).IsBoundedlyFinite then ⟨_, h⟩
  else ⟨0, inferInstance⟩

/-- Specification of the simple version of a point measure ([kallenberg2021], before Theorem
2.19): a simple point measure whose atoms are those of the input. -/
theorem BoundedlyFiniteMeasure.simplePart_spec {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    (μ : {μ : BoundedlyFiniteMeasure S // μ.1.IsPointMeasure}) :
    (BoundedlyFiniteMeasure.simplePart μ).1.IsSimplePointMeasure ∧ ∀ s,
      (BoundedlyFiniteMeasure.simplePart μ).1 {s} = if μ.1.1 {s} = 0 then 0 else 1 := by
  have hbf : (Measure.count.restrict (Measure.atoms μ.1.1)).IsBoundedlyFinite := by
    have : μ.1.1.IsBoundedlyFinite := μ.1.2
    refine ⟨fun B hB ↦ ?_⟩
    obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hB
    refine (measure_mono hn).trans_lt ?_
    rw [Measure.restrict_apply (LocalizedSpace.measurableSet_seq n), Measure.count_apply_lt_top]
    refine Kallenberg.Internal.Measure.finite_inter_of_one_le μ.1.1
      (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded
        (LocalizedSpace.isBounded_seq n)).ne (fun s hs ↦ ?_)
    obtain ⟨m, hm⟩ := μ.2 {s} (measurableSet_singleton s) Bornology.isBounded_singleton
    have hs' : 0 < μ.1.1 {s} := hs
    rw [hm] at hs' ⊢
    exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hs')
  have hsimp : (BoundedlyFiniteMeasure.simplePart μ).1 =
      Measure.count.restrict (Measure.atoms μ.1.1) := by
    simp [BoundedlyFiniteMeasure.simplePart, hbf]
  have hsing : ∀ s, (Measure.count.restrict (Measure.atoms μ.1.1)) {s} =
      if μ.1.1 {s} = 0 then 0 else 1 := by
    intro s
    rw [Measure.restrict_apply (measurableSet_singleton s)]
    by_cases hs : μ.1.1 {s} = 0
    · have : {s} ∩ Measure.atoms μ.1.1 = ∅ :=
        Set.singleton_inter_eq_empty.mpr (fun h ↦ (h : 0 < μ.1.1 {s}).ne' hs)
      simp [this, hs]
    · have : {s} ∩ Measure.atoms μ.1.1 = {s} := Set.inter_eq_left.mpr
        (Set.singleton_subset_iff.mpr (show s ∈ Measure.atoms μ.1.1 from pos_iff_ne_zero.mpr hs))
      simp [this, hs]
  rw [hsimp]
  refine ⟨⟨?_, ?_⟩, hsing⟩
  · intro B hB hb
    have hlt := hbf.measure_lt_top_of_isBounded hb
    rw [Measure.restrict_apply hB, Measure.count_apply_lt_top] at hlt
    rw [Measure.restrict_apply hB]
    exact ⟨hlt.toFinset.card, Measure.count_apply_finite _ hlt⟩
  · intro s
    rw [hsing]
    split_ifs <;> simp

example {S : Type*} [MeasurableSpace S] [Bornology S]
    (μ : {μ : BoundedlyFiniteMeasure S // μ.1.IsPointMeasure})
    (h : ¬ (Measure.count.restrict (Measure.atoms μ.1.1)).IsBoundedlyFinite) :
    (BoundedlyFiniteMeasure.simplePart μ).1 = 0 := by
  simp [BoundedlyFiniteMeasure.simplePart, h]

/-- The product of locally finite measures used in Theorem 2.19 (v) of [kallenberg2021].
Its bounded finiteness follows from boundedness of the two coordinate projections. -/
noncomputable def BoundedlyFiniteMeasure.prod {S T : Type*}
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [Bornology T] [LocalizedSpace T]
    (μ : BoundedlyFiniteMeasure S) (ν : BoundedlyFiniteMeasure T) :
    BoundedlyFiniteMeasure (S × T) := by
  letI : μ.1.IsBoundedlyFinite := μ.2
  letI : ν.1.IsBoundedlyFinite := ν.2
  letI := Measure.sigmaFinite_of_isBoundedlyFinite μ.1
  letI := Measure.sigmaFinite_of_isBoundedlyFinite ν.1
  refine ⟨μ.1.prod ν.1, ⟨fun B hB ↦ ?_⟩⟩
  calc
    μ.1.prod ν.1 B ≤ μ.1.prod ν.1 ((Prod.fst '' B : Set S) ×ˢ (Prod.snd '' B : Set T)) := measure_mono Set.subset_prod
    _ = μ.1 (Prod.fst '' B) * ν.1 (Prod.snd '' B) := Measure.prod_prod _ _
    _ < ∞ := ENNReal.mul_lt_top
      (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded hB.image_fst)
      (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded hB.image_snd)

example {S T : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [Bornology T] [LocalizedSpace T]
    (μ : BoundedlyFiniteMeasure S) (ν : BoundedlyFiniteMeasure T) {B : Set (S × T)}
    (hB : Bornology.IsBounded B) : (μ.prod ν).1 B < ∞ :=
  @Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded _ _ _ (μ.prod ν).1 (μ.prod ν).2 B hB

/-- [kallenberg2021], Theorem 2.19 (i). A decomposition can be selected as a function of
the measure so that its diffuse part, atom count, masses and optional positions are measurable.
`Unit ⊕ S` is the measurable-space implementation of an optional point of `S`; the existential
selection avoids claiming measurability for an arbitrary classical choice. -/
theorem _root_.Kallenberg.exists_measurable_atomicDecomposition {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    ∃ D : ∀ μ : BoundedlyFiniteMeasure S, _root_.Kallenberg.AtomicDecomposition μ,
      Measurable (fun μ ↦ (D μ).diffuse) ∧ Measurable (fun μ ↦ (D μ).card) ∧
      Measurable (fun μ ↦ (D μ).mass) ∧ Measurable (fun μ ↦ (D μ).position) := by
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real S
  have hcount : ∀ μ : BoundedlyFiniteMeasure S, {s | 0 < μ.1 {s}}.Countable := fun μ ↦ by
    have := μ.2
    have := Measure.sigmaFinite_of_isBoundedlyFinite μ.1
    exact Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ.1) (As := fun s : S ↦ {s})
      (fun s ↦ measurableSet_singleton s) (fun s t hst ↦ disjoint_singleton.mpr hst)
  have hfin : ∀ (μ : BoundedlyFiniteMeasure S) (s : S), μ.1 {s} ≠ ∞ := fun μ s ↦ by
    have := μ.2
    exact (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded
      Bornology.isBounded_singleton).ne
  have hspec := fun μ : BoundedlyFiniteMeasure S ↦ by
    have := μ.2
    exact Kallenberg.Internal.Measure.atomEnum_spec hφ.injective μ.1
  refine ⟨fun μ ↦
    { diffuse := ⟨μ.1.restrict {s | 0 < μ.1 {s}}ᶜ, by have := μ.2; infer_instance⟩
      atomic := ⟨μ.1.restrict {s | 0 < μ.1 {s}}, by have := μ.2; infer_instance⟩
      diffuse_null := fun s ↦ by
        change μ.1.restrict {s | 0 < μ.1 {s}}ᶜ {s} = 0
        rw [Measure.restrict_apply (measurableSet_singleton s)]
        by_cases hs : 0 < μ.1 {s}
        · rw [Set.singleton_inter_eq_empty.mpr
            (show s ∉ {s | 0 < μ.1 {s}}ᶜ from fun h ↦ h hs), measure_empty]
        · exact measure_mono_null Set.inter_subset_left (nonpos_iff_eq_zero.mp (not_lt.mp hs))
      card := {s | 0 < μ.1 {s}}.encard
      mass := fun k ↦ Sum.elim (fun _ : Unit ↦ (0 : ℝ≥0)) (fun s ↦ (μ.1 {s}).toNNReal)
        (Kallenberg.Internal.Measure.atomEnum φ μ.1 k)
      position := Kallenberg.Internal.Measure.atomEnum φ μ.1
      mass_pos := fun k hk ↦ by
        obtain ⟨s, hs⟩ := ((hspec μ).1 k).2 hk
        simp only [hs, Sum.elim_inr]
        exact ENNReal.toNNReal_pos (((hspec μ).2.2.1 s).2 ⟨k, hs⟩).ne' (hfin μ s)
      mass_zero := fun k hk ↦ by
        rcases hp : Kallenberg.Internal.Measure.atomEnum φ μ.1 k with u | s
        · simp
        · exact absurd (((hspec μ).1 k).1 ⟨s, hp⟩) hk
      position_active := (hspec μ).1
      position_injOn := (hspec μ).2.1
      decompose := (Measure.restrict_compl_add_restrict (hcount μ).measurableSet).symm
      atomic_eq_sum := by
        have himg := (hspec μ).2.2.1
        have hinj' := Kallenberg.Internal.Measure.inr_inj_of_injOn (hspec μ).1 (hspec μ).2.1
        change μ.1.restrict {s | 0 < μ.1 {s}} = _
        refine Kallenberg.Internal.Measure.measure_ext_of_countable (hcount μ) ?_ ?_ ?_
        · rw [Measure.restrict_apply (hcount μ).measurableSet.compl, Set.compl_inter_self,
            measure_empty]
        · exact Kallenberg.Internal.Measure.sum_elim_dirac_apply_eq_zero _ _
            (hcount μ).measurableSet.compl (fun i x hx hxA ↦ hxA ((himg x).2 ⟨i, hx⟩))
        · intro s hs
          obtain ⟨k, hk⟩ := (himg s).1 hs
          rw [Measure.restrict_apply (measurableSet_singleton s),
            Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hs),
            Kallenberg.Internal.Measure.sum_elim_dirac_apply_singleton _ _ hinj' hk]
          simp [hk, ENNReal.coe_toNNReal (hfin μ s)] }, ?_, ?_, ?_, ?_⟩
  · exact Kallenberg.Internal.Measure.measurable_restrict_nonatoms _ fun μ ↦ rfl
  · exact Kallenberg.Internal.Measure.measurable_encard_atoms hφ.measurable hφ.injective
  · exact measurable_pi_iff.2 fun k ↦
      Kallenberg.Internal.Measure.measurable_atomMass hφ.measurable hφ.injective k
  · exact measurable_pi_iff.2 fun k ↦
      Kallenberg.Internal.Measure.measurable_atomEnum hφ.measurable hφ.injective k

/-- [kallenberg2021], Theorem 2.19 (ii). -/
theorem _root_.Kallenberg.measurableSet_diffuse_point_simplePoint {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    MeasurableSet {μ : BoundedlyFiniteMeasure S | NullSingletonClass μ.1} ∧
    MeasurableSet {μ : BoundedlyFiniteMeasure S | μ.1.IsPointMeasure} ∧
    MeasurableSet {μ : BoundedlyFiniteMeasure S | μ.1.IsSimplePointMeasure} := by
  have hmeasT : ∀ T : Set ℝ≥0∞, MeasurableSet T → MeasurableSet {μ : BoundedlyFiniteMeasure S |
      ∀ n, μ.1 (LocalizedSpace.seq S n ∩ {x | μ.1 {x} ∈ T}) = 0} := by
    intro T hT
    have : {μ : BoundedlyFiniteMeasure S |
        ∀ n, μ.1 (LocalizedSpace.seq S n ∩ {x | μ.1 {x} ∈ T}) = 0} =
        ⋂ n, (fun μ : BoundedlyFiniteMeasure S ↦
          μ.1 (LocalizedSpace.seq S n ∩ {x | μ.1 {x} ∈ T})) ⁻¹' {0} := by
      ext μ
      simp
    rw [this]
    exact MeasurableSet.iInter fun n ↦
      (Kallenberg.Internal.Measure.measurable_apply_inter_preimage
        (LocalizedSpace.measurableSet_seq n) hT) (measurableSet_singleton 0)
  have hiff : ∀ (μ : BoundedlyFiniteMeasure S) (T : Set ℝ≥0∞), (0 : ℝ≥0∞) ∉ T →
      ((∀ n, μ.1 (LocalizedSpace.seq S n ∩ {x | μ.1 {x} ∈ T}) = 0) ↔ ∀ x, μ.1 {x} ∉ T) := by
    intro μ T hT0
    constructor
    · intro h x hx
      obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq (Bornology.isBounded_singleton (x := x))
      have hmem : x ∈ LocalizedSpace.seq S n ∩ {x | μ.1 {x} ∈ T} :=
        ⟨hn (Set.mem_singleton x), hx⟩
      have h0 : μ.1 {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hmem) (h n)
      rw [h0] at hx
      exact hT0 hx
    · intro h n
      have : LocalizedSpace.seq S n ∩ {x | μ.1 {x} ∈ T} = ∅ :=
        Set.subset_empty_iff.mp fun x hx ↦ h x hx.2
      rw [this, measure_empty]
  have hrange : MeasurableSet (Set.range ((↑) : ℕ → ℝ≥0∞))ᶜ :=
    (Set.countable_range _).measurableSet.compl
  have hpoint : {μ : BoundedlyFiniteMeasure S | μ.1.IsPointMeasure} =
      {μ : BoundedlyFiniteMeasure S |
        ∀ n, μ.1 (LocalizedSpace.seq S n ∩ {x | μ.1 {x} ∈ ({0} : Set ℝ≥0∞)}) = 0} ∩
      {μ : BoundedlyFiniteMeasure S | ∀ n, μ.1 (LocalizedSpace.seq S n ∩
        {x | μ.1 {x} ∈ (Set.range ((↑) : ℕ → ℝ≥0∞))ᶜ}) = 0} := by
    ext μ
    have : μ.1.IsBoundedlyFinite := μ.2
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [hiff μ (Set.range ((↑) : ℕ → ℝ≥0∞))ᶜ (fun h ↦ h ⟨0, Nat.cast_zero⟩)]
    constructor
    · intro hpt
      refine ⟨fun n ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨D, hD0, -⟩ := (Kallenberg.isPointMeasure_iff_atomicDecomposition μ).1 hpt
        have hdiff : D.diffuse.1 = μ.1.restrict (Measure.atoms μ.1)ᶜ :=
          congrArg Subtype.val D.diffuse_eq_and_atomic_eq.1
        have h0 : μ.1.restrict (Measure.atoms μ.1)ᶜ (LocalizedSpace.seq S n) = 0 := by
          rw [← hdiff, hD0]
          simp
        rw [Measure.restrict_apply (LocalizedSpace.measurableSet_seq n)] at h0
        have hset : LocalizedSpace.seq S n ∩ (Measure.atoms μ.1)ᶜ =
            LocalizedSpace.seq S n ∩ {x | μ.1 {x} ∈ ({0} : Set ℝ≥0∞)} :=
          Set.ext fun x ↦ and_congr_right fun _ ↦ by
            change ¬ (0 < μ.1 {x}) ↔ μ.1 {x} = 0
            rw [not_lt, nonpos_iff_eq_zero]
        rw [← hset]
        exact h0
      · obtain ⟨m, hm⟩ := hpt {x} (measurableSet_singleton x) Bornology.isBounded_singleton
        exact hx ⟨m, hm.symm⟩
    · rintro ⟨hdiff, hnat⟩ B hB hb
      obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hb
      refine Kallenberg.Internal.Measure.exists_nat_of_null μ.1
        (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded hb).ne
        (measure_mono_null (Set.inter_subset_inter_left _ hn) (hdiff n)) ?_
      have : B ∩ {x | μ.1 {x} ∈ (Set.range ((↑) : ℕ → ℝ≥0∞))ᶜ} = ∅ :=
        Set.subset_empty_iff.mp fun x hx ↦ hnat x hx.2
      rw [this, measure_empty]
  have hpointm : MeasurableSet {μ : BoundedlyFiniteMeasure S | μ.1.IsPointMeasure} := by
    rw [hpoint]
    exact (hmeasT _ (measurableSet_singleton 0)).inter (hmeasT _ hrange)
  refine ⟨?_, hpointm, ?_⟩
  · have : {μ : BoundedlyFiniteMeasure S | NullSingletonClass μ.1} = {μ : BoundedlyFiniteMeasure S |
        ∀ n, μ.1 (LocalizedSpace.seq S n ∩ {x | μ.1 {x} ∈ ({0} : Set ℝ≥0∞)ᶜ}) = 0} := by
      ext μ
      simp only [Set.mem_ofPred_eq]
      rw [hiff μ ({0} : Set ℝ≥0∞)ᶜ (fun h ↦ h rfl)]
      constructor
      · intro h x hx
        have := h
        exact hx (measure_singleton x)
      · intro h
        exact ⟨fun x ↦ by simpa using h x⟩
    rw [this]
    exact hmeasT _ (measurableSet_singleton 0).compl
  · have : {μ : BoundedlyFiniteMeasure S | μ.1.IsSimplePointMeasure} =
        {μ : BoundedlyFiniteMeasure S | μ.1.IsPointMeasure} ∩ {μ : BoundedlyFiniteMeasure S |
        ∀ n, μ.1 (LocalizedSpace.seq S n ∩ {x | μ.1 {x} ∈ ({0, 1} : Set ℝ≥0∞)ᶜ}) = 0} := by
      ext μ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Measure.IsSimplePointMeasure]
      rw [hiff μ ({0, 1} : Set ℝ≥0∞)ᶜ (fun h ↦ h (Or.inl rfl))]
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not]
    rw [this]
    exact hpointm.inter (hmeasT _ ((measurableSet_singleton 1).insert 0).compl)

/-- [kallenberg2021], Theorem 2.19 (iii). -/
theorem _root_.Kallenberg.measurable_diffusePart_simplePart {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    Measurable (fun μ : BoundedlyFiniteMeasure S ↦ μ.diffusePart) ∧
    Measurable (fun μ : {μ : BoundedlyFiniteMeasure S // μ.1.IsPointMeasure} ↦ BoundedlyFiniteMeasure.simplePart μ) := by
  constructor
  · rw [BoundedlyFiniteMeasure.measurable_iff]
    intro B hB _
    have heq : (fun μ : BoundedlyFiniteMeasure S ↦ μ.diffusePart.1 B) =
        fun μ ↦ μ.1 (B ∩ {x | μ.1 {x} ∈ ({0} : Set ℝ≥0∞)}) := by
      funext μ
      change μ.1.restrict (Measure.atoms μ.1)ᶜ B = _
      rw [Measure.restrict_apply hB]
      congr 2
      ext x
      change ¬ (0 < μ.1 {x}) ↔ μ.1 {x} = 0
      rw [not_lt, nonpos_iff_eq_zero]
    rw [heq]
    exact Kallenberg.Internal.Measure.measurable_apply_inter_preimage hB
      (measurableSet_singleton 0)
  · rw [BoundedlyFiniteMeasure.measurable_iff]
    intro B hB _
    have heq : (fun μ : {μ : BoundedlyFiniteMeasure S // μ.1.IsPointMeasure} ↦
        (BoundedlyFiniteMeasure.simplePart μ).1 B) = fun μ ↦
        ∫⁻ x, (B ∩ {x | μ.1.1 {x} ≠ 0}).indicator (fun x ↦ (μ.1.1 {x})⁻¹) x ∂μ.1.1 := by
      funext μ
      have : μ.1.1.IsBoundedlyFinite := μ.1.2
      have := Measure.sigmaFinite_of_isBoundedlyFinite μ.1.1
      have hbf : (Measure.count.restrict (Measure.atoms μ.1.1)).IsBoundedlyFinite := by
        refine ⟨fun B hB ↦ ?_⟩
        obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hB
        refine (measure_mono hn).trans_lt ?_
        rw [Measure.restrict_apply (LocalizedSpace.measurableSet_seq n),
          Measure.count_apply_lt_top]
        refine Kallenberg.Internal.Measure.finite_inter_of_one_le μ.1.1
          (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded
            (LocalizedSpace.isBounded_seq n)).ne (fun s hs ↦ ?_)
        obtain ⟨m, hm⟩ := μ.2 {s} (measurableSet_singleton s) Bornology.isBounded_singleton
        have hs' : 0 < μ.1.1 {s} := hs
        rw [hm] at hs' ⊢
        exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hs')
      have hA : (Measure.atoms μ.1.1).Countable := by
        apply Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ.1.1)
          (As := fun s : S ↦ {s})
        · exact fun s ↦ measurableSet_singleton s
        · intro s t hst
          exact disjoint_singleton.mpr hst
      have hset : Measure.atoms μ.1.1 = {x | μ.1.1 {x} ≠ 0} :=
        Set.ext fun x ↦ show 0 < μ.1.1 {x} ↔ μ.1.1 {x} ≠ 0 from pos_iff_ne_zero
      have hsimp : (BoundedlyFiniteMeasure.simplePart μ).1 =
          Measure.count.restrict (Measure.atoms μ.1.1) := by
        simp [BoundedlyFiniteMeasure.simplePart, hbf]
      rw [hsimp, Measure.restrict_apply hB, hset]
      rw [hset] at hA
      exact Kallenberg.Internal.Measure.count_inter_eq_lintegral μ.1.1
        (hA.mono Set.inter_subset_right) (fun x ↦
          (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded
            Bornology.isBounded_singleton).ne)
    rw [heq]
    exact (Kallenberg.Internal.Measure.measurable_lintegral_inv_atoms hB).comp
      measurable_subtype_coe

/-- [kallenberg2021], Theorem 2.19 (iv). Zero and nonzero multiples of a Dirac measure are
included; on an empty space the existential point binder is simply unavailable. -/
theorem _root_.Kallenberg.measurableSet_degenerate {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    MeasurableSet {μ : BoundedlyFiniteMeasure S |
      ∃ β : ℝ≥0, ∃ s : S, μ.1 = (β : ℝ≥0∞) • Measure.dirac s} := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · convert MeasurableSet.empty
    exact Set.subset_empty_iff.mp fun μ hμ ↦ by
      obtain ⟨β, s, -⟩ := hμ
      exact hS.elim s
  have hfinS : ∀ (μ : BoundedlyFiniteMeasure S) (x : S), μ.1 {x} ≠ ∞ := fun μ x ↦
    (@Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded _ _ _ μ.1 μ.2 _
      Bornology.isBounded_singleton).ne
  have hcountA : ∀ μ : BoundedlyFiniteMeasure S, {x | μ.1 {x} ≠ 0}.Countable := by
    intro μ
    have : μ.1.IsBoundedlyFinite := μ.2
    have := Measure.sigmaFinite_of_isBoundedlyFinite μ.1
    have h : {x | 0 < μ.1 {x}}.Countable := by
      apply Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ.1) (As := fun s : S ↦ {s})
      · exact fun s ↦ measurableSet_singleton s
      · intro s t hst
        exact disjoint_singleton.mpr hst
    exact h.mono fun x hx ↦ pos_iff_ne_zero.mpr hx
  have hcnt : ∀ (μ : BoundedlyFiniteMeasure S) (n : ℕ),
      Measure.count (LocalizedSpace.seq S n ∩ {x | μ.1 {x} ≠ 0}) =
      ∫⁻ x, (LocalizedSpace.seq S n ∩ {x | μ.1 {x} ≠ 0}).indicator
        (fun x ↦ (μ.1 {x})⁻¹) x ∂μ.1 := fun μ n ↦
    Kallenberg.Internal.Measure.count_inter_eq_lintegral μ.1
      ((hcountA μ).mono Set.inter_subset_right) (hfinS μ)
  have hset : {μ : BoundedlyFiniteMeasure S |
      ∃ β : ℝ≥0, ∃ s : S, μ.1 = (β : ℝ≥0∞) • Measure.dirac s} =
      (⋂ n, (fun μ : BoundedlyFiniteMeasure S ↦ μ.1 (LocalizedSpace.seq S n ∩
        {x | μ.1 {x} ∈ ({0} : Set ℝ≥0∞)})) ⁻¹' {0}) ∩
      ⋂ n, (fun μ : BoundedlyFiniteMeasure S ↦ ∫⁻ x, (LocalizedSpace.seq S n ∩
        {x | μ.1 {x} ≠ 0}).indicator (fun x ↦ (μ.1 {x})⁻¹) x ∂μ.1) ⁻¹' Set.Iic 1 := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_Iic, ← hcnt μ]
    constructor
    · rintro ⟨β, s, hμ⟩
      have hval : ∀ A, μ.1 A = A.indicator (fun _ ↦ (β : ℝ≥0∞)) s := fun A ↦ by
        rw [hμ, Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
        by_cases h : s ∈ A <;> simp [h]
      refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
      · rw [hval]
        by_cases h : s ∈ LocalizedSpace.seq S n ∩ {x | μ.1 {x} = 0}
        · rw [Set.indicator_of_mem h]
          have h2 : μ.1 {s} = 0 := h.2
          rw [hval, Set.indicator_of_mem (Set.mem_singleton s)] at h2
          exact h2
        · exact Set.indicator_apply_eq_zero.2 fun hs ↦ absurd hs h
      · calc Measure.count (LocalizedSpace.seq S n ∩ {x | μ.1 {x} ≠ 0})
            ≤ Measure.count {s} := measure_mono fun x hx ↦ by
              by_contra hxs
              apply hx.2
              rw [hval]
              simp only [Set.mem_singleton_iff] at hxs
              simp [Ne.symm hxs]
          _ = 1 := Measure.count_singleton s
    · rintro ⟨h0, h1⟩
      have hZ : μ.1 {x | μ.1 {x} ∈ ({0} : Set ℝ≥0∞)} = 0 := by
        rw [show {x | μ.1 {x} ∈ ({0} : Set ℝ≥0∞)} =
            ⋃ n, LocalizedSpace.seq S n ∩ {x | μ.1 {x} ∈ ({0} : Set ℝ≥0∞)} by
          rw [← Set.iUnion_inter, LocalizedSpace.iUnion_seq, Set.univ_inter]]
        exact measure_iUnion_null h0
      have hsub : ∀ x y, μ.1 {x} ≠ 0 → μ.1 {y} ≠ 0 → x = y := by
        intro x y hx hy
        by_contra hxy
        obtain ⟨a, ha⟩ := LocalizedSpace.exists_subset_seq (Bornology.isBounded_singleton (x := x))
        obtain ⟨b, hb⟩ := LocalizedSpace.exists_subset_seq (Bornology.isBounded_singleton (x := y))
        have hxm : x ∈ LocalizedSpace.seq S (max a b) ∩ {x | μ.1 {x} ≠ 0} :=
          ⟨LocalizedSpace.monotone_seq (le_max_left a b) (ha (Set.mem_singleton x)), hx⟩
        have hym : y ∈ LocalizedSpace.seq S (max a b) ∩ {x | μ.1 {x} ≠ 0} :=
          ⟨LocalizedSpace.monotone_seq (le_max_right a b) (hb (Set.mem_singleton y)), hy⟩
        have h2 : Measure.count ({x} ∪ {y} : Set S) ≤
            Measure.count (LocalizedSpace.seq S (max a b) ∩ {x | μ.1 {x} ≠ 0}) :=
          measure_mono (Set.union_subset (Set.singleton_subset_iff.2 hxm)
            (Set.singleton_subset_iff.2 hym))
        rw [measure_union (Set.disjoint_singleton.2 hxy) (measurableSet_singleton y),
          Measure.count_singleton, Measure.count_singleton] at h2
        have h3 := h2.trans (h1 (max a b))
        exact absurd h3 (by norm_num)
      obtain ⟨s₁, hs₁⟩ : ∃ s₁ : S, ∀ x, μ.1 {x} ≠ 0 → x = s₁ := by
        by_cases h : ∃ s, μ.1 {s} ≠ 0
        · obtain ⟨s, hs⟩ := h
          exact ⟨s, fun x hx ↦ hsub x s hx hs⟩
        · exact ⟨s₀, fun x hx ↦ absurd ⟨x, hx⟩ h⟩
      refine ⟨(μ.1 {s₁}).toNNReal, s₁, ?_⟩
      rw [ENNReal.coe_toNNReal (hfinS μ s₁)]
      refine Kallenberg.Internal.Measure.measure_ext_of_countable
        (Set.countable_singleton s₁) ?_ ?_ ?_
      · exact measure_mono_null (fun x hx ↦ not_not.mp fun h ↦ hx (hs₁ x h)) hZ
      · simp
      · intro x hx
        rw [Set.mem_singleton_iff.1 hx]
        simp
  rw [hset]
  exact (MeasurableSet.iInter fun n ↦
      (Kallenberg.Internal.Measure.measurable_apply_inter_preimage
        (LocalizedSpace.measurableSet_seq n) (measurableSet_singleton 0))
        (measurableSet_singleton 0)).inter
    (MeasurableSet.iInter fun n ↦
      (Kallenberg.Internal.Measure.measurable_lintegral_inv_atoms
        (LocalizedSpace.measurableSet_seq n)) measurableSet_Iic)

/-- [kallenberg2021], Theorem 2.19 (v), for arbitrary localized Borel factors `S` and `T`.
The codomain uses the product bornology and the bounded-finiteness proof in
`BoundedlyFiniteMeasure.prod`. -/
theorem _root_.Kallenberg.measurable_locallyFinite_prod {S T : Type*}
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T] :
    Measurable (fun p : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure T ↦ p.1.prod p.2) := by
  rw [BoundedlyFiniteMeasure.measurable_iff]
  intro B hB _
  have := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := S)
  have := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := T)
  have h : (fun p : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure T ↦ (p.1.prod p.2).1 B) =
      fun p ↦ ProbabilityTheory.Kernel.prod
        ((BoundedlyFiniteMeasure.evalKernel (S := S)).comap Prod.fst measurable_fst)
        ((BoundedlyFiniteMeasure.evalKernel (S := T)).comap Prod.snd measurable_snd) p B := by
    funext p
    rw [ProbabilityTheory.Kernel.prod_apply]
    rfl
  rw [h]
  exact ProbabilityTheory.Kernel.measurable_coe _ hB

end Theorem_2_19

section Theorem_2_23

/-- The right-continuous jump cumulative for Theorem 2.23 (iii) of [kallenberg2021]. Since the
book introduces this cumulative on the half-line but states the theorem on `ℝ`, this definition
uses oriented sums about zero: jumps in `(0,t]` for positive `t`, and the negative of jumps in
`(t,0]` otherwise. For right-continuous `F`, the jump at `s` is `F s - leftLim F s`. -/
noncomputable def _root_.Kallenberg.jumpCumulative (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then ∑' s : Set.Ioc 0 t, (F s - leftLim F s)
  else -(∑' s : Set.Ioc t 0, (F s - leftLim F s))

example : _root_.Kallenberg.jumpCumulative (fun _ : ℝ ↦ (0 : ℝ)) = 0 := by
  funext t
  have h (s : ℝ) : leftLim (fun _ : ℝ ↦ (0 : ℝ)) s = 0 :=
    leftLim_eq_of_tendsto tendsto_const_nhds
  simp [_root_.Kallenberg.jumpCumulative, h]

/-- [kallenberg2021], Theorem 2.23 (i). -/
theorem _root_.Kallenberg.existsUnique_boundedlyFiniteSignedMeasure_Ioc {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) (hrc : IsRightContinuous F) :
    ∃! ν : BoundedlyFiniteSignedMeasure ℝ, ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s := by
  exact Kallenberg.Internal.Measure.exists_unique_signed_Ioc hF hrc

/-- [kallenberg2021], Theorem 2.23 (ii), using the minimal Jordan components based at zero from
Theorem 2.21 (ii). All signed evaluations remain on bounded measurable intervals. -/
theorem _root_.Kallenberg.jordanParts_eq_minimalVariationParts {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) (hrc : IsRightContinuous F)
    (ν : BoundedlyFiniteSignedMeasure ℝ)
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s) {s t : ℝ} (hst : s < t) :
    (ν.posPart.1 (Ioc s t)).toReal =
      positiveVariationOnFromTo F 0 t - positiveVariationOnFromTo F 0 s ∧
    (ν.negPart.1 (Ioc s t)).toReal =
      negativeVariationOnFromTo F 0 t - negativeVariationOnFromTo F 0 s := by
  obtain ⟨hs, hv⟩ := ν.isJordanPair_jordanPair
  exact Kallenberg.Internal.Measure.jordan_Ioc_eq_variation hF hrc ν hν ν.jordanPair.1.2
    ν.jordanPair.2.2 hs hv hst

/-- [kallenberg2021], Theorem 2.23 (iii). The diffuse and atomic parts are expanded through the
positive and negative Jordan components of `ν`; on a bounded interval this is equivalent to
subtracting the corresponding two locally finite measures. The continuous function part is
`F - _root_.Kallenberg.jumpCumulative F`. -/
theorem _root_.Kallenberg.diffuse_atomicParts_eq_continuous_jumpParts {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) (hrc : IsRightContinuous F)
    (ν : BoundedlyFiniteSignedMeasure ℝ)
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s) {s t : ℝ} (hst : s < t) :
    ((ν.posPart.diffusePart.1 (Ioc s t)).toReal - (ν.negPart.diffusePart.1 (Ioc s t)).toReal =
      (F t - _root_.Kallenberg.jumpCumulative F t) - (F s - _root_.Kallenberg.jumpCumulative F s)) ∧
    ((ν.posPart.atomicPart.1 (Ioc s t)).toReal - (ν.negPart.atomicPart.1 (Ioc s t)).toReal =
      _root_.Kallenberg.jumpCumulative F t - _root_.Kallenberg.jumpCumulative F s) := by
  obtain ⟨hs, hv⟩ := ν.isJordanPair_jordanPair
  exact Kallenberg.Internal.Measure.diffuse_atomic_Ioc hF hrc ν hν ν.jordanPair.1.2
    ν.jordanPair.2.2 hs hv (_root_.Kallenberg.jumpCumulative F) (fun t ↦ rfl) hst

end Theorem_2_23

end MeasureTheory
