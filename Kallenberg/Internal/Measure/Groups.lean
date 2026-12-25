/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Kallenberg.Internal.Measure.Topology

/-! # Auxiliary results for `Kallenberg.Invariance.Groups` -/

@[expose] public section

open Set Topology TopologicalSpace

namespace Kallenberg.Internal.Measure

/-- The one-point compactification of a locally compact, second-countable Hausdorff space is second
countable. Used to show that lcscH spaces are Polish ([kallenberg2021], before Lemma 3.11). -/
theorem secondCountableTopology_onePoint (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] :
    SecondCountableTopology (OnePoint X) := by
  let K := CompactExhaustion.choice X
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  refine ⟨⟨(fun U : Set X ↦ ((↑) '' U : Set (OnePoint X))) '' B ∪
    range (fun n ↦ ((↑) '' K n : Set (OnePoint X))ᶜ), (hBc.image _).union (countable_range _),
    ?_⟩⟩
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom
  · rintro u (⟨U, hU, rfl⟩ | ⟨n, rfl⟩)
    · exact OnePoint.isOpen_image_coe.2 (hB.isOpen hU)
    · exact OnePoint.isOpen_compl_image_coe.2 ⟨(K.isCompact n).isClosed, K.isCompact n⟩
  · intro a u ha hu
    induction a using OnePoint.rec with
    | infty =>
      obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact ((OnePoint.isOpen_iff_of_mem ha).1 hu).2
      refine ⟨_, Or.inr ⟨n, rfl⟩, OnePoint.infty_notMem_image_coe, ?_⟩
      intro b hb
      induction b using OnePoint.rec with
      | infty => exact ha
      | coe x =>
        by_contra hxu
        exact hb (mem_image_of_mem _ (hn hxu))
    | coe x =>
      obtain ⟨V, hV, hxV, hVu⟩ := hB.exists_subset_of_mem_open
        (show x ∈ ((↑) : X → OnePoint X) ⁻¹' u from ha) (hu.preimage OnePoint.continuous_coe)
      refine ⟨_, Or.inl ⟨V, hV, rfl⟩, mem_image_of_mem _ hxV, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hVu hy

/-- A locally compact, second-countable Hausdorff space is Polish: it is an open subset of its
one-point compactification, which is compact metrizable. This underlies the standard-Borel
restriction of [kallenberg2021], Lemma 3.11. -/
theorem polishSpace_of_locallyCompact (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] : PolishSpace X := by
  have : SecondCountableTopology (OnePoint X) := secondCountableTopology_onePoint X
  have : TopologicalSpace.MetrizableSpace (OnePoint X) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have : IsCompletelyMetrizableSpace (OnePoint X) := by
    let := TopologicalSpace.metrizableSpaceMetric (OnePoint X)
    infer_instance
  have : PolishSpace (OnePoint X) := inferInstance
  have : PolishSpace (range ((↑) : X → OnePoint X)) := OnePoint.isOpen_range_coe.polishSpace
  exact (OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph).isClosedEmbedding.polishSpace

open MeasureTheory

/-- Two measures are mutually singular when the first is carried by a null-measurable set `O`,
the second by a set `O'`, and `O`, `O'` are disjoint. Used for the singularity clause of
[kallenberg2021], Lemma 3.11. -/
theorem mutuallySingular_of_disjoint {β : Type*} [MeasurableSpace β] {μ ν : Measure β}
    {O O' : Set β} (hO : NullMeasurableSet O μ) (hμ : μ Oᶜ = 0) (hν : ν O'ᶜ = 0)
    (hd : Disjoint O O') : μ ⟂ₘ ν := by
  obtain ⟨T, hTO, hT, hTae⟩ := hO.exists_measurable_subset_ae_eq
  refine ⟨Tᶜ, hT.compl, ?_, ?_⟩
  · rw [measure_congr hTae.compl]
    exact hμ
  · rw [compl_compl]
    exact measure_mono_null (hTO.trans hd.subset_compl_right) hν

/-- A pushforward measure is carried by the range of the map, as soon as this range is
null-measurable for the pushforward. Used for the orbit measures of [kallenberg2021],
Lemma 3.11. -/
theorem map_compl_range_eq_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f)
    (h : NullMeasurableSet (range f) (μ.map f)) : μ.map f (range f)ᶜ = 0 := by
  obtain ⟨T, hTO, hT, hTae⟩ := h.exists_measurable_subset_ae_eq
  have h1 : μ.map f (range f \ T) = 0 := (ae_eq_set.1 hTae).2
  have h2 : μ.map f Tᶜ = 0 := by
    rw [Measure.map_apply hf hT.compl]
    have hpre : f ⁻¹' Tᶜ = f ⁻¹' (range f \ T) := by
      ext x
      simp
    rw [hpre]
    exact le_antisymm ((Measure.le_map_apply hf.aemeasurable _).trans h1.le) bot_le
  exact measure_mono_null (compl_subset_compl.2 hTO) h2

/-- The range of a measurable map between standard Borel spaces is null-measurable for every
s-finite measure, by [kallenberg2021], Theorem A1.2 (i) applied to the graph of the map. Used for
the orbits in [kallenberg2021], Lemma 3.11. -/
theorem nullMeasurableSet_range {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] {f : α → β} (hf : Measurable f)
    (μ : Measure β) [SFinite μ] : NullMeasurableSet (range f) μ := by
  have hA : MeasurableSet {p : β × α | p.1 = f p.2} :=
    measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
  have himg : Prod.fst '' {p : β × α | p.1 = f p.2} = range f := by
    ext y
    constructor
    · rintro ⟨⟨y', x⟩, hp, rfl⟩
      exact ⟨x, hp.symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(f x, x), rfl, rfl⟩
  rw [← himg]
  exact (nullMeasurableSet_fst_image_of_standardBorelSpace hA μ.toFinite).mono_ac
    (absolutelyContinuous_toFinite μ)

end Kallenberg.Internal.Measure
