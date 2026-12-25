/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.SetSemiring
public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.Bornology.Constructions
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Separation.Basic
public import Kallenberg.Internal.Measure.Localized

/-! # Localized spaces and locally finite (signed) measures

[kallenberg2021], Chapters 1 and 2.

A localized space is a measurable space with a bornology that has a countable cofinal family of
measurable bounded sets. Here "locally finite" means finite on bounded measurable sets, as in the
book; Mathlib's `IsLocallyFiniteMeasure` uses neighbourhoods. -/

@[expose] public section

open scoped Classical ENNReal NNReal Topology
open Set Filter Function

namespace MeasureTheory

variable {S T : Type*} [MeasurableSpace S] [Bornology S]

/-- A localized measurable space in the sense of [kallenberg2021], after Lemma 1.9.
The bornology is required to have a countable cofinal exhaustion by measurable sets. -/
class LocalizedSpace (S : Type*) [MeasurableSpace S] [Bornology S] : Prop where
  exists_seq : ∃ K : ℕ → Set S, Monotone K ∧ (∀ n, MeasurableSet (K n)) ∧
    (∀ n, Bornology.IsBounded (K n)) ∧
      ∀ ⦃B : Set S⦄, Bornology.IsBounded B → ∃ n, B ⊆ K n

/-- A measurable bounded exhaustion supplied by `LocalizedSpace`, after Lemma 1.9 of
[kallenberg2021]. Only the resulting bornology, not this chosen sequence, is intrinsic. -/
noncomputable def LocalizedSpace.seq (S : Type*) [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] : ℕ → Set S :=
  Classical.choose LocalizedSpace.exists_seq

namespace LocalizedSpace

variable [LocalizedSpace S]

/-- The chosen exhaustion is monotone. -/
theorem monotone_seq : Monotone (seq S) :=
  (Classical.choose_spec LocalizedSpace.exists_seq).1

/-- Every set of the chosen exhaustion is measurable. -/
theorem measurableSet_seq (n : ℕ) : MeasurableSet (seq S n) :=
  (Classical.choose_spec LocalizedSpace.exists_seq).2.1 n

/-- Every set of the chosen exhaustion is bounded. -/
theorem isBounded_seq (n : ℕ) : Bornology.IsBounded (seq S n) :=
  (Classical.choose_spec LocalizedSpace.exists_seq).2.2.1 n

/-- Every bounded set is contained in an exhaustion set. -/
theorem exists_subset_seq {B : Set S} (hB : Bornology.IsBounded B) :
    ∃ n, B ⊆ seq S n :=
  (Classical.choose_spec LocalizedSpace.exists_seq).2.2.2 hB

/-- The chosen exhaustion covers the whole space. -/
theorem iUnion_seq : ⋃ n, seq S n = Set.univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_subset_seq (Bornology.isBounded_singleton (x := x))
  exact mem_iUnion.2 ⟨n, hn (Set.mem_singleton x)⟩

/-- A second measurable bounded exhaustion is cofinal in the chosen one. This records the
independence-of-exhaustion principle used after Lemma 1.9 of [kallenberg2021]. -/
theorem exists_subset_seq_of_exhaustion {K : ℕ → Set S}
    (hK : ∀ n, Bornology.IsBounded (K n)) (n : ℕ) : ∃ m, K n ⊆ seq S m :=
  exists_subset_seq (hK n)

example (n : ℕ) : MeasurableSet (seq S n) ∧ Bornology.IsBounded (seq S n) :=
  ⟨measurableSet_seq n, isBounded_seq n⟩

end LocalizedSpace

/-- A pseudometric space with a Borel-compatible measurable structure is localized for its own
metric bornology. The empty-space branch uses the empty exhaustion, as in the reading of
[kallenberg2021], after Lemma 1.9. -/
instance (priority := 100) instLocalizedSpaceOfPseudoMetricSpace
    {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] :
    LocalizedSpace S := by
  classical
  cases isEmpty_or_nonempty S with
  | inl hS =>
      let _ := hS
      refine ⟨fun _ ↦ ∅, monotone_const, fun _ ↦ MeasurableSet.empty,
        fun _ ↦ Bornology.isBounded_empty, ?_⟩
      intro B _
      exact ⟨0, (Set.eq_empty_of_isEmpty B).subset⟩
  | inr hS =>
      let x : S := hS.some
      refine ⟨fun n ↦ Metric.closedBall x n, ?_, ?_, ?_, ?_⟩
      · intro m n hmn
        exact Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)
      · exact fun _ ↦ Metric.isClosed_closedBall.measurableSet
      · exact fun _ ↦ Metric.isBounded_closedBall
      · intro B hB
        obtain ⟨r, hr⟩ := hB.subset_closedBall x
        exact ⟨⌈r⌉₊, hr.trans (Metric.closedBall_subset_closedBall (Nat.le_ceil r))⟩

/-- Finite products of localized spaces are localized for the product bornology. -/
instance instLocalizedSpaceProd {S T : Type*} [MeasurableSpace S] [Bornology S]
    [MeasurableSpace T] [Bornology T] [LocalizedSpace S] [LocalizedSpace T] :
    LocalizedSpace (S × T) := by
  refine ⟨fun n ↦ LocalizedSpace.seq S n ×ˢ LocalizedSpace.seq T n, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ h ↦ Set.prod_mono (LocalizedSpace.monotone_seq h)
      (LocalizedSpace.monotone_seq h)
  · exact fun n ↦ (LocalizedSpace.measurableSet_seq n).prod (LocalizedSpace.measurableSet_seq n)
  · exact fun n ↦ (LocalizedSpace.isBounded_seq n).prod (LocalizedSpace.isBounded_seq n)
  · intro B hB
    obtain ⟨m, hm⟩ := LocalizedSpace.exists_subset_seq hB.image_fst
    obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hB.image_snd
    refine ⟨max m n, Set.subset_prod.trans ?_⟩
    exact Set.prod_mono
      (hm.trans (LocalizedSpace.monotone_seq (Nat.le_max_left _ _)))
      (hn.trans (LocalizedSpace.monotone_seq (Nat.le_max_right _ _)))

/-- On an lcscH space, compact closures give a localized bornology. The bornology is explicit so
that this theorem cannot silently replace a metric bornology; see [kallenberg2021], after Lemma
1.9. -/
theorem localizedSpace_relativelyCompact {S : Type*} [TopologicalSpace S]
    [LocallyCompactSpace S] [SigmaCompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S] :
    @LocalizedSpace S _ (Bornology.relativelyCompact S) := by
  let _ : Bornology S := Bornology.relativelyCompact S
  let K := CompactExhaustion.choice S
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ h ↦ K.subset h
  · exact fun n ↦ (K.isCompact n).isClosed.measurableSet
  · intro n
    rw [Bornology.relativelyCompact.isBounded_iff, (K.isCompact n).isClosed.closure_eq]
    exact K.isCompact n
  · intro B hB
    rw [Bornology.relativelyCompact.isBounded_iff] at hB
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hB
    exact ⟨n, subset_closure.trans hn⟩

example {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] :
    LocalizedSpace S := inferInstance

namespace Measure

/-- Finiteness on every bounded set, the locally finite measure condition of [kallenberg2021],
after Lemma 1.19. The name avoids confusion with finiteness on neighbourhoods. -/
class IsBoundedlyFinite {S : Type*} [MeasurableSpace S] [Bornology S] (μ : Measure S) : Prop where
  measure_lt_top_of_isBounded : ∀ ⦃B : Set S⦄, Bornology.IsBounded B → μ B < ∞

/-- Under localization it suffices to test finiteness on bounded measurable sets. -/
theorem isBoundedlyFinite_iff_measurable [LocalizedSpace S] {μ : Measure S} :
    μ.IsBoundedlyFinite ↔ ∀ B, MeasurableSet B → Bornology.IsBounded B → μ B < ∞ := by
  constructor
  · intro h B _ hB
    exact h.measure_lt_top_of_isBounded hB
  · intro h
    refine ⟨fun B hB ↦ ?_⟩
    obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hB
    exact (measure_mono hn).trans_lt (h _ (LocalizedSpace.measurableSet_seq n)
      (LocalizedSpace.isBounded_seq n))

/-- Finiteness may equivalently be checked on one chosen localized exhaustion. -/
theorem isBoundedlyFinite_iff_seq [LocalizedSpace S] {μ : Measure S} :
    μ.IsBoundedlyFinite ↔ ∀ n, μ (LocalizedSpace.seq S n) < ∞ := by
  constructor
  · exact fun h n ↦ h.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq n)
  · intro h
    rw [isBoundedlyFinite_iff_measurable]
    intro B _ hB
    obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hB
    exact (measure_mono hn).trans_lt (h n)

/-- Boundedly finite measures on localized spaces are σ-finite. This is deliberately a named
theorem rather than a global instance. -/
theorem sigmaFinite_of_isBoundedlyFinite [LocalizedSpace S] (μ : Measure S)
    [μ.IsBoundedlyFinite] : SigmaFinite μ := by
  refine ⟨⟨⟨LocalizedSpace.seq S, fun _ ↦ Set.mem_univ _, ?_, LocalizedSpace.iUnion_seq⟩⟩⟩
  exact fun n ↦ IsBoundedlyFinite.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq n)

/-- Two measures agreeing on bounded measurable sets agree on a localized space. -/
theorem ext_of_isBounded [LocalizedSpace S] {μ ν : Measure S} [μ.IsBoundedlyFinite]
    [ν.IsBoundedlyFinite]
    (h : ∀ B, MeasurableSet B → Bornology.IsBounded B → μ B = ν B) : μ = ν := by
  apply Measure.ext_of_iUnion_eq_univ LocalizedSpace.iUnion_seq
  intro n
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  exact h (A ∩ LocalizedSpace.seq S n) (hA.inter (LocalizedSpace.measurableSet_seq n))
    ((LocalizedSpace.isBounded_seq n).subset inter_subset_right)

example [LocalizedSpace S] {μ : Measure S} [μ.IsBoundedlyFinite] {B : Set S}
    (hB : Bornology.IsBounded B) : μ B < ∞ :=
  IsBoundedlyFinite.measure_lt_top_of_isBounded hB

/-- The zero measure is boundedly finite. -/
instance instIsBoundedlyFiniteZero : (0 : Measure S).IsBoundedlyFinite :=
  ⟨fun _ _ ↦ by simp⟩

/-- A Dirac measure is boundedly finite. -/
instance instIsBoundedlyFiniteDirac (s : S) : (Measure.dirac s).IsBoundedlyFinite :=
  ⟨fun B _ ↦ measure_lt_top _ B⟩

/-- Every globally finite measure is boundedly finite. -/
instance instIsBoundedlyFiniteOfIsFiniteMeasure (μ : Measure S) [IsFiniteMeasure μ] :
    μ.IsBoundedlyFinite :=
  ⟨fun B _ ↦ measure_lt_top _ B⟩

/-- Restriction preserves bounded finiteness, even when the restricting set is not measurable. -/
instance instIsBoundedlyFiniteRestrict (μ : Measure S) [μ.IsBoundedlyFinite] (B : Set S) :
    (μ.restrict B).IsBoundedlyFinite :=
  ⟨fun A hA ↦ (Measure.restrict_le_self A).trans_lt
    (IsBoundedlyFinite.measure_lt_top_of_isBounded hA)⟩

example (s : S) : (Measure.dirac s).IsBoundedlyFinite := inferInstance

end Measure

/-- The subtype of boundedly finite measures, denoted by the book's class of locally finite
measures in [kallenberg2021], after Lemma 1.19 and Lemma 2.19. -/
def BoundedlyFiniteMeasure (S : Type*) [MeasurableSpace S] [Bornology S] :=
  {μ : Measure S // μ.IsBoundedlyFinite}

namespace BoundedlyFiniteMeasure

/-- The Giry measurable structure restricted to boundedly finite measures, as required for
[kallenberg2021], Lemma 2.19. -/
instance instMeasurableSpace : MeasurableSpace (BoundedlyFiniteMeasure S) :=
  Subtype.instMeasurableSpace

/-- The underlying measure of a locally finite measure. -/
def toMeasure : BoundedlyFiniteMeasure S → Measure S := Subtype.val

/-- Locally finite measures coerce to measures (as Mathlib's finite and probability measures). -/
instance : Coe (BoundedlyFiniteMeasure S) (Measure S) := ⟨toMeasure⟩

/-- The underlying measure of a locally finite measure is boundedly finite. -/
instance (μ : BoundedlyFiniteMeasure S) : (μ : Measure S).IsBoundedlyFinite := μ.2

example (μ : BoundedlyFiniteMeasure S) : (μ : Measure S) = μ.1 := rfl

/-- Bounded finiteness is a measurable property in the Giry σ-algebra. -/
theorem measurableSet_isBoundedlyFinite [LocalizedSpace S] :
    MeasurableSet {μ : Measure S | μ.IsBoundedlyFinite} := by
  have hset : {μ : Measure S | μ.IsBoundedlyFinite} =
      ⋂ n, (fun μ : Measure S ↦ μ (LocalizedSpace.seq S n)) ⁻¹' Set.Iio ∞ := by
    ext μ
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_Iio]
    exact Measure.isBoundedlyFinite_iff_seq
  rw [hset]
  exact MeasurableSet.iInter fun n ↦
    Measure.measurable_coe (LocalizedSpace.measurableSet_seq n) measurableSet_Iio

/-- Inclusion of locally finite measures into all measures is a measurable embedding. -/
theorem measurableEmbedding_val [LocalizedSpace S] :
    MeasurableEmbedding (fun μ : BoundedlyFiniteMeasure S ↦ μ.1) :=
  MeasurableEmbedding.subtype_coe measurableSet_isBoundedlyFinite

/-- Measurability into locally finite measures is detected by bounded measurable evaluations.
Together with the embedding above this identifies the two σ-fields discussed before Lemma 2.19
and Lemma 30.1 of [kallenberg2021]. -/
theorem measurable_iff [LocalizedSpace S] {α : Type*} [MeasurableSpace α]
    {f : α → BoundedlyFiniteMeasure S} :
    Measurable f ↔ ∀ B, MeasurableSet B → Bornology.IsBounded B →
      Measurable fun a ↦ (f a).1 B := by
  constructor
  · intro hf B hB _
    exact (Measure.measurable_coe hB).comp (measurableEmbedding_val.measurable.comp hf)
  · intro hf
    apply measurableEmbedding_val.measurable_comp_iff.1
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have hUnion : ⋃ n, B ∩ LocalizedSpace.seq S n = B := by
      rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
    have hmono : Monotone (fun n ↦ B ∩ LocalizedSpace.seq S n) :=
      fun _ _ hmn ↦ inter_subset_inter_right B (LocalizedSpace.monotone_seq hmn)
    have heval : (fun a ↦ (f a).1 B) =
        fun a ↦ ⨆ n, (f a).1 (B ∩ LocalizedSpace.seq S n) := by
      funext a
      calc
        (f a).1 B = (f a).1 (⋃ n, B ∩ LocalizedSpace.seq S n) := congrArg _ hUnion.symm
        _ = ⨆ n, (f a).1 (B ∩ LocalizedSpace.seq S n) := hmono.measure_iUnion
    change Measurable fun a ↦ (f a).1 B
    rw [heval]
    exact Measurable.iSup fun n ↦ hf _
      (hB.inter (LocalizedSpace.measurableSet_seq n))
      ((LocalizedSpace.isBounded_seq n).subset inter_subset_right)

example [LocalizedSpace S] :
    Measurable (fun μ : BoundedlyFiniteMeasure S ↦ μ.1) :=
  measurableEmbedding_val.measurable

end BoundedlyFiniteMeasure

/-- The abstract dissecting-semiring condition used for [kallenberg2021], after Lemma 1.9:
a semiring of bounded measurable sets generates the σ-algebra and finitely covers every bounded
measurable set. -/
structure IsDissectingSemiring {S : Type*} [MeasurableSpace S] [Bornology S]
    (C : Set (Set S)) : Prop where
  isSetSemiring : IsSetSemiring C
  measurableAndBounded : ∀ B ∈ C, MeasurableSet B ∧ Bornology.IsBounded B
  generate : MeasurableSpace.generateFrom C = ‹MeasurableSpace S›
  finiteCover : ∀ B, MeasurableSet B → Bornology.IsBounded B →
    ∃ I : Finset (Set S), (↑I : Set (Set S)) ⊆ C ∧ B ⊆ ⋃₀ (↑I : Set (Set S))

/-- For a semiring of bounded measurable sets in a Borel space, the topological dissecting
condition after Lemma 1.9 of [kallenberg2021] implies the abstract one. -/
theorem isDissectingSemiring_of_topological {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [BorelSpace S] [Bornology S] {C : Set (Set S)}
    (hC : IsSetSemiring C)
    (hsub : ∀ B ∈ C, MeasurableSet B ∧ Bornology.IsBounded B)
    (hopen : ∀ G : Set S, IsOpen G →
      ∃ A : ℕ → Set S, (∀ n, A n ∈ C) ∧ G = ⋃ n, A n)
    (hfin : ∀ B, MeasurableSet B → Bornology.IsBounded B →
      ∃ I : Finset (Set S), (↑I : Set (Set S)) ⊆ C ∧ B ⊆ ⋃₀ (↑I : Set (Set S))) :
    IsDissectingSemiring C := by
  refine ⟨hC, hsub, ?_, hfin⟩
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le fun B hB ↦ (hsub B hB).1
  · rw [(@BorelSpace.measurable_eq S _ _ _), borel]
    apply MeasurableSpace.generateFrom_le
    intro G hG
    obtain ⟨A, hA, rfl⟩ := hopen G hG
    exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom (hA n)

example {S : Type*} [MeasurableSpace S] [Bornology S] {C : Set (Set S)}
    (hC : IsDissectingSemiring C) : IsSetSemiring C := hC.isSetSemiring

namespace Measure

/-- Integer values on bounded measurable sets, with infinity allowed globally; this is the
convention for point measures in Theorem 2.18 of [kallenberg2021]. -/
def IsPointMeasure {S : Type*} [MeasurableSpace S] [Bornology S] (μ : Measure S) : Prop :=
  ∀ B, MeasurableSet B → Bornology.IsBounded B → ∃ n : ℕ, μ B = n

/-- For a boundedly finite measure, bounded integer values are equivalent to global values in
`ℕ ∪ {∞}`. -/
theorem isPointMeasure_iff_ennat [LocalizedSpace S] (μ : Measure S) [μ.IsBoundedlyFinite] :
    μ.IsPointMeasure ↔ ∀ B, MeasurableSet B → ∃ n : ℕ∞, μ B = n := by
  constructor
  · intro h B hB
    choose val hval using fun n ↦ h (B ∩ LocalizedSpace.seq S n)
      (hB.inter (LocalizedSpace.measurableSet_seq n))
      ((LocalizedSpace.isBounded_seq n).subset inter_subset_right)
    refine ⟨⨆ n, (val n : ℕ∞), ?_⟩
    have hUnion : ⋃ n, B ∩ LocalizedSpace.seq S n = B := by
      rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
    have hmono : Monotone (fun n ↦ B ∩ LocalizedSpace.seq S n) :=
      fun _ _ hmn ↦ inter_subset_inter_right B (LocalizedSpace.monotone_seq hmn)
    calc
      μ B = μ (⋃ n, B ∩ LocalizedSpace.seq S n) := congrArg μ hUnion.symm
      _ = ⨆ n, μ (B ∩ LocalizedSpace.seq S n) := hmono.measure_iUnion
      _ = ⨆ n, ((val n : ℕ∞) : ℝ≥0∞) := by
        apply iSup_congr
        intro n
        rw [hval n, ENat.toENNReal_coe]
      _ = ((⨆ n, (val n : ℕ∞) : ℕ∞) : ℝ≥0∞) := (ENat.toENNReal_iSup _).symm
  · intro h B hB _
    obtain ⟨n, hn⟩ := h B hB
    have hn_top : n ≠ ⊤ := by
      intro htop
      have hfin := IsBoundedlyFinite.measure_lt_top_of_isBounded (μ := μ) ‹_›
      rw [hn, htop, ENat.toENNReal_top] at hfin
      exact (lt_irrefl _ hfin)
    refine ⟨n.toNat, ?_⟩
    rw [← ENat.toENNReal_coe n.toNat, ENat.natCast_toNat hn_top]
    exact hn

example {μ : Measure S} (hμ : μ.IsPointMeasure) {B : Set S}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B) : ∃ n : ℕ, μ B = n :=
  hμ B hB hb

end Measure

/-- A locally finite signed measure on the ring of bounded measurable sets, as in Theorem 2.8 of
[kallenberg2021]. It has junk value zero elsewhere and countable additivity only for disjoint
families whose union is bounded. -/
@[ext]
structure BoundedlyFiniteSignedMeasure (S : Type*) [MeasurableSpace S] [Bornology S] where
  /-- The value on a set; `0` off the bounded measurable sets. -/
  toFun : Set S → ℝ
  apply_eq_zero_of_not : ∀ B, ¬ (MeasurableSet B ∧ Bornology.IsBounded B) → toFun B = 0
  hasSum_iUnion : ∀ f : ℕ → Set S, (∀ i, MeasurableSet (f i)) →
    Pairwise (Disjoint on f) → Bornology.IsBounded (⋃ i, f i) →
      HasSum (fun i ↦ toFun (f i)) (toFun (⋃ i, f i))

namespace BoundedlyFiniteSignedMeasure

/-- Function coercion for the signed measures of [kallenberg2021], Theorem 2.8. -/
instance instCoeFun : CoeFun (BoundedlyFiniteSignedMeasure S) (fun _ ↦ Set S → ℝ) := ⟨toFun⟩

example : Nonempty (BoundedlyFiniteSignedMeasure S) :=
  ⟨{ toFun := fun _ ↦ 0
     apply_eq_zero_of_not := fun _ _ ↦ rfl
     hasSum_iUnion := fun _ _ _ _ ↦ hasSum_zero }⟩

/-- The empty set has signed mass zero. -/
@[simp] theorem apply_empty (ν : BoundedlyFiniteSignedMeasure S) : ν ∅ = 0 := by
  have h := ν.hasSum_iUnion (fun _ : ℕ ↦ (∅ : Set S)) (fun _ ↦ MeasurableSet.empty)
    (by simp [Pairwise]) (by simp only [Set.iUnion_empty]; exact Bornology.isBounded_empty)
  exact tendsto_const_nhds_iff.1 h.summable.tendsto_atTop_zero

/-- Restriction to a bounded measurable set produces an ordinary finite-domain signed measure,
with zero on nonmeasurable arguments, following the restriction interface before Theorem 2.8 of
[kallenberg2021]. -/
noncomputable def restrictBounded (ν : BoundedlyFiniteSignedMeasure S) (B : Set S)
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B) : SignedMeasure S where
  measureOf' A := if MeasurableSet A then ν (A ∩ B) else 0
  empty' := by simp [apply_empty]
  not_measurable' A hA := ite_eq_right hA
  m_iUnion' f hf hd := by
    have hdisj : Pairwise (Disjoint on fun i ↦ f i ∩ B) := hd.mono fun i j hij ↦ hij.mono
      inter_subset_left inter_subset_left
    have hbounded : Bornology.IsBounded (⋃ i, f i ∩ B) :=
      hb.subset ((Set.iUnion_subset fun i ↦ inter_subset_right))
    simpa only [ite_eq_left, hf, MeasurableSet.iUnion hf, Set.iUnion_inter] using
      ν.hasSum_iUnion (fun i ↦ f i ∩ B) (fun i ↦ (hf i).inter hB) hdisj hbounded

@[simp] theorem restrictBounded_apply (ν : BoundedlyFiniteSignedMeasure S) {B : Set S}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B) {A : Set S} (hA : MeasurableSet A) :
    ν.restrictBounded B hB hb A = ν (A ∩ B) := by
  change (if MeasurableSet A then ν (A ∩ B) else 0) = ν (A ∩ B)
  rw [ite_eq_left hA]

example (ν : BoundedlyFiniteSignedMeasure S) {B : Set S}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    ν.restrictBounded B hB hb ∅ = 0 := by simp

/-- Compatible finite signed restrictions on a localized exhaustion for the gluing interface of
[kallenberg2021], Theorem 2.8. The support condition at `n = 0` is intentionally included. -/
def CompatibleRestrictions [LocalizedSpace S] (m : ℕ → SignedMeasure S) : Prop :=
  (∀ n, m n = (m n).restrict (LocalizedSpace.seq S n)) ∧
    ∀ n, (m (n + 1)).restrict (LocalizedSpace.seq S n) = m n

example [LocalizedSpace S] :
    CompatibleRestrictions (fun _ : ℕ ↦ (0 : SignedMeasure S)) := by
  constructor <;> intro n <;> ext A hA <;> simp

/-- The values of the glued signed measure of [kallenberg2021], Theorem 2.8: on a bounded
measurable set, the value of the first restriction whose exhaustion set contains it; `0`
elsewhere. -/
noncomputable def ofCompatibleFun [LocalizedSpace S] (m : ℕ → SignedMeasure S) (A : Set S) : ℝ :=
  open Classical in
  if h : MeasurableSet A ∧ Bornology.IsBounded A then
    m (Nat.find (LocalizedSpace.exists_subset_seq h.2)) A
  else 0

/-- Countable additivity of the glued values for disjoint families with bounded union. -/
theorem hasSum_ofCompatibleFun [LocalizedSpace S] (m : ℕ → SignedMeasure S)
    (hm : CompatibleRestrictions m) (f : ℕ → Set S) (hf : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise (Disjoint on f)) (hb : Bornology.IsBounded (⋃ i, f i)) :
    HasSum (fun i ↦ ofCompatibleFun m (f i)) (ofCompatibleFun m (⋃ i, f i)) := by
  have hval {A : Set S} (hA : MeasurableSet A) (hbA : Bornology.IsBounded A)
      {n : ℕ} (hAn : A ⊆ LocalizedSpace.seq S n) : ofCompatibleFun m A = m n A := by
    unfold ofCompatibleFun
    rw [dite_eq_left ⟨hA, hbA⟩]
    exact (VectorMeasure.apply_eq_of_monotone_compatible LocalizedSpace.monotone_seq
      LocalizedSpace.measurableSet_seq hm.1 hm.2 hA
      (Nat.find_spec (LocalizedSpace.exists_subset_seq hbA)) (Nat.find_le hAn)).symm
  obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hb
  have hi (i : ℕ) : ofCompatibleFun m (f i) = m n (f i) :=
    hval (hf i) (hb.subset (Set.subset_iUnion f i)) ((Set.subset_iUnion f i).trans hn)
  rw [hval (MeasurableSet.iUnion hf) hb hn]
  simp_rw [hi]
  exact (m n).m_iUnion hf hdisj

/-- The locally finite signed measure glued from compatible restrictions. -/
noncomputable def ofCompatible [LocalizedSpace S] (m : ℕ → SignedMeasure S)
    (hm : CompatibleRestrictions m) : BoundedlyFiniteSignedMeasure S where
  toFun := ofCompatibleFun m
  apply_eq_zero_of_not B hB := by simp [ofCompatibleFun, hB]
  hasSum_iUnion f hf hdisj hb := hasSum_ofCompatibleFun m hm f hf hdisj hb

/-- The glued signed measure has the prescribed restrictions. -/
theorem restrictBounded_ofCompatible_apply [LocalizedSpace S] (m : ℕ → SignedMeasure S)
    (hm : CompatibleRestrictions m) (n : ℕ) :
    (ofCompatible m hm).restrictBounded (LocalizedSpace.seq S n)
      (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n) = m n := by
  have hval {A : Set S} (hA : MeasurableSet A) (hbA : Bornology.IsBounded A)
      {k : ℕ} (hAk : A ⊆ LocalizedSpace.seq S k) : ofCompatibleFun m A = m k A := by
    unfold ofCompatibleFun
    rw [dite_eq_left ⟨hA, hbA⟩]
    exact (VectorMeasure.apply_eq_of_monotone_compatible LocalizedSpace.monotone_seq
      LocalizedSpace.measurableSet_seq hm.1 hm.2 hA
      (Nat.find_spec (LocalizedSpace.exists_subset_seq hbA)) (Nat.find_le hAk)).symm
  ext A hA
  rw [restrictBounded_apply _ _ _ hA]
  change ofCompatibleFun m (A ∩ LocalizedSpace.seq S n) = m n A
  rw [hval (hA.inter (LocalizedSpace.measurableSet_seq n))
    ((LocalizedSpace.isBounded_seq n).subset inter_subset_right) inter_subset_right]
  have h := congrArg (fun v : SignedMeasure S ↦ v A) (hm.1 n)
  rw [VectorMeasure.restrict_apply (m n) (LocalizedSpace.measurableSet_seq n) hA] at h
  exact h.symm

/-- Compatible signed restrictions glue to a locally finite signed measure. -/
theorem exists_ofCompatible [LocalizedSpace S] (m : ℕ → SignedMeasure S)
    (hm : CompatibleRestrictions m) :
    ∃ ν : BoundedlyFiniteSignedMeasure S, ∀ n,
      ν.restrictBounded (LocalizedSpace.seq S n) (LocalizedSpace.measurableSet_seq n)
        (LocalizedSpace.isBounded_seq n) = m n :=
  ⟨ofCompatible m hm, restrictBounded_ofCompatible_apply m hm⟩

/-- Restricting and then gluing is the identity. -/
theorem ofCompatible_restrictBounded_self [LocalizedSpace S]
    (ν : BoundedlyFiniteSignedMeasure S)
    (hm : CompatibleRestrictions (fun n ↦ ν.restrictBounded (LocalizedSpace.seq S n)
      (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n))) :
    ofCompatible (fun n ↦ ν.restrictBounded (LocalizedSpace.seq S n)
      (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n)) hm = ν := by
  ext A
  by_cases hA : MeasurableSet A ∧ Bornology.IsBounded A
  · obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hA.2
    have hval {B : Set S} (hB : MeasurableSet B) (hbB : Bornology.IsBounded B)
        {k : ℕ} (hBk : B ⊆ LocalizedSpace.seq S k) :
        ofCompatibleFun (fun j ↦ ν.restrictBounded (LocalizedSpace.seq S j)
          (LocalizedSpace.measurableSet_seq j) (LocalizedSpace.isBounded_seq j)) B =
          ν.restrictBounded (LocalizedSpace.seq S k) (LocalizedSpace.measurableSet_seq k)
            (LocalizedSpace.isBounded_seq k) B := by
      unfold ofCompatibleFun
      rw [dite_eq_left ⟨hB, hbB⟩]
      exact (VectorMeasure.apply_eq_of_monotone_compatible LocalizedSpace.monotone_seq
        LocalizedSpace.measurableSet_seq hm.1 hm.2 hB
        (Nat.find_spec (LocalizedSpace.exists_subset_seq hbB)) (Nat.find_le hBk)).symm
    change ofCompatibleFun (fun j ↦ ν.restrictBounded (LocalizedSpace.seq S j)
      (LocalizedSpace.measurableSet_seq j) (LocalizedSpace.isBounded_seq j)) A = ν A
    rw [hval hA.1 hA.2 hn, restrictBounded_apply _ _ _ hA.1, Set.inter_eq_left.2 hn]
  · rw [(ofCompatible (fun n ↦ ν.restrictBounded (LocalizedSpace.seq S n)
      (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n)) hm).apply_eq_zero_of_not A hA,
      ν.apply_eq_zero_of_not A hA]

/-- Gluing and then restricting returns the original compatible family. -/
theorem restrictBounded_ofCompatible [LocalizedSpace S] (m : ℕ → SignedMeasure S)
    (hm : CompatibleRestrictions m) :
    (fun n ↦ (ofCompatible m hm).restrictBounded (LocalizedSpace.seq S n)
      (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n)) = m := by
  funext n
  exact restrictBounded_ofCompatible_apply m hm n

noncomputable example [LocalizedSpace S] (m : ℕ → SignedMeasure S) (hm : CompatibleRestrictions m) :
    BoundedlyFiniteSignedMeasure S := ofCompatible m hm

end BoundedlyFiniteSignedMeasure

namespace BoundedlyFiniteMeasure

open ProbabilityTheory

/-- The identity locally finite measures-to-points kernel of Lemma 3.1(vi) in
[kallenberg2021]. -/
def evalKernel : Kernel (BoundedlyFiniteMeasure S) S where
  toFun μ := μ.1
  measurable' := measurable_subtype_coe

/-- A kernel with boundedly finite values on a localized target is s-finite. -/
theorem _root_.ProbabilityTheory.Kernel.isSFiniteKernel_of_isBoundedlyFinite {α : Type*} [MeasurableSpace α]
    [LocalizedSpace S] (κ : Kernel α S) (hκ : ∀ a, (κ a).IsBoundedlyFinite) :
    IsSFiniteKernel κ := by
  refine ProbabilityTheory.isSFiniteKernel_of_isFinite_on_disjoint_cover κ
    (disjointed (LocalizedSpace.seq S))
    (MeasurableSet.disjointed LocalizedSpace.measurableSet_seq)
    (disjoint_disjointed _) ?_ ?_
  · rw [iUnion_disjointed, LocalizedSpace.iUnion_seq]
  · intro n a
    exact Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded
      ((LocalizedSpace.isBounded_seq n).subset (disjointed_subset _ _))

/-- In particular, the identity kernel on locally finite measures is s-finite. -/
theorem isSFiniteKernel_evalKernel [LocalizedSpace S] : IsSFiniteKernel (evalKernel (S := S)) := by
  apply ProbabilityTheory.Kernel.isSFiniteKernel_of_isBoundedlyFinite
  exact fun μ ↦ μ.2

example [LocalizedSpace S] : IsSFiniteKernel (evalKernel (S := S)) :=
  isSFiniteKernel_evalKernel

end BoundedlyFiniteMeasure

end MeasureTheory
