/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.Measure.Topology
public import Kallenberg.VagueConvergence.VagueTopology
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.MetricSpace.Bounded

/-! # The space of boundedly finite measures is standard Borel

Proof of a statement on localized Borel spaces used in Chapter 31 of [kallenberg2021], see
`Kallenberg.PalmMeasures.CampbellMeasures`. A localized standard Borel space is embedded in `ℝ` so
that the bounded sets are the sets with a bounded image. So `𝓜_S` is isomorphic to the set of the
measures of `𝓜_ℝ` that are carried by the image, and `𝓜_ℝ` is Polish for the vague topology. -/

@[expose] public section

open Classical Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### An injective measurable parametrization by the localized exhaustion -/

section SeqIndex

variable {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- Every point belongs to some member of the chosen bounded exhaustion. -/
private lemma seqIndex_exists (s : S) : ∃ n, s ∈ LocalizedSpace.seq S n := by
  have hs : s ∈ ⋃ n, LocalizedSpace.seq S n := by
    rw [LocalizedSpace.iUnion_seq]
    exact Set.mem_univ s
  simpa only [Set.mem_iUnion] using hs

/-- The index of the first member of the chosen exhaustion containing a point. -/
private noncomputable def seqIndex (s : S) : ℕ :=
  Nat.find (seqIndex_exists s)

private lemma seqIndex_mem (s : S) : s ∈ LocalizedSpace.seq S (seqIndex s) :=
  Nat.find_spec (seqIndex_exists s)

private lemma seqIndex_le {s : S} {n : ℕ} (hs : s ∈ LocalizedSpace.seq S n) :
    seqIndex s ≤ n :=
  Nat.find_min' (seqIndex_exists s) hs

private lemma seqIndex_eq_zero_iff (s : S) :
    seqIndex s = 0 ↔ s ∈ LocalizedSpace.seq S 0 := by
  constructor
  · intro h
    rw [← h]
    exact seqIndex_mem s
  · intro hs
    exact Nat.eq_zero_of_le_zero (seqIndex_le hs)

private lemma seqIndex_eq_succ_iff (s : S) (n : ℕ) :
    seqIndex s = n + 1 ↔
      s ∈ LocalizedSpace.seq S (n + 1) ∧ s ∉ LocalizedSpace.seq S n := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← h]
      exact seqIndex_mem s
    · intro hsn
      have hle := seqIndex_le hsn
      omega
  · rintro ⟨hsn1, hsn⟩
    have hle := seqIndex_le hsn1
    have hnotle : ¬ seqIndex s ≤ n := by
      intro hle'
      exact hsn (LocalizedSpace.monotone_seq hle' (seqIndex_mem s))
    omega

private lemma measurable_seqIndex : Measurable (seqIndex (S := S)) := by
  apply measurable_to_countable'
  intro n
  cases n with
  | zero =>
      have h : seqIndex ⁻¹' ({0} : Set ℕ) = LocalizedSpace.seq S 0 := by
        ext s
        exact seqIndex_eq_zero_iff s
      rw [h]
      exact LocalizedSpace.measurableSet_seq 0
  | succ n =>
      have h : seqIndex ⁻¹' ({n + 1} : Set ℕ) =
          LocalizedSpace.seq S (n + 1) \ LocalizedSpace.seq S n := by
        ext s
        exact seqIndex_eq_succ_iff s n
      rw [h]
      exact (LocalizedSpace.measurableSet_seq (n + 1)).diff
        (LocalizedSpace.measurableSet_seq n)

end SeqIndex

section SigmoidEmbedding

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]

/-- A measurable embedding of a standard Borel space into `(0, 1)`. -/
private noncomputable def sigmoidEmbedding (s : S) : ℝ :=
  Real.sigmoid (MeasureTheory.embeddingReal S s)

private lemma measurable_sigmoidEmbedding : Measurable (sigmoidEmbedding (S := S)) :=
  (continuous_sigmoid).measurable.comp (measurable_embeddingReal S)

private lemma sigmoidEmbedding_injective : Function.Injective (sigmoidEmbedding (S := S)) :=
  Real.sigmoid_injective.comp (measurableEmbedding_embeddingReal S).injective

private lemma sigmoidEmbedding_pos (s : S) : 0 < sigmoidEmbedding (S := S) s :=
  Real.sigmoid_pos _

private lemma sigmoidEmbedding_lt_one (s : S) : sigmoidEmbedding (S := S) s < 1 :=
  Real.sigmoid_lt_one _

end SigmoidEmbedding

section SeqEmbedding

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]

/-- The map `s ↦ n(s) + e(s)`, whose integer and fractional parts separate the exhaustion layer
from the standard Borel embedding. -/
private noncomputable def seqEmbedding (s : S) : ℝ :=
  (seqIndex s : ℝ) + sigmoidEmbedding (S := S) s

private lemma measurable_seqEmbedding : Measurable (seqEmbedding (S := S)) :=
  (measurable_from_nat.comp measurable_seqIndex).add measurable_sigmoidEmbedding

private lemma seqEmbedding_injective : Function.Injective (seqEmbedding (S := S)) := by
  intro s t h
  have hidx : seqIndex s = seqIndex t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (seqIndex s : ℝ) + 1 ≤ (seqIndex t : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      have hslt : seqEmbedding (S := S) s < (seqIndex s : ℝ) + 1 := by
        dsimp [seqEmbedding]
        linarith [sigmoidEmbedding_lt_one (S := S) s]
      have htgt : (seqIndex t : ℝ) < seqEmbedding (S := S) t := by
        dsimp [seqEmbedding]
        linarith [sigmoidEmbedding_pos (S := S) t]
      linarith
    · have hle : (seqIndex t : ℝ) + 1 ≤ (seqIndex s : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      have htlt : seqEmbedding (S := S) t < (seqIndex t : ℝ) + 1 := by
        dsimp [seqEmbedding]
        linarith [sigmoidEmbedding_lt_one (S := S) t]
      have hsgt : (seqIndex s : ℝ) < seqEmbedding (S := S) s := by
        dsimp [seqEmbedding]
        linarith [sigmoidEmbedding_pos (S := S) s]
      linarith
  have he : sigmoidEmbedding (S := S) s = sigmoidEmbedding (S := S) t := by
    dsimp [seqEmbedding] at h
    rw [hidx] at h
    linarith
  exact sigmoidEmbedding_injective he

private lemma measurableEmbedding_seqEmbedding :
    MeasurableEmbedding (seqEmbedding (S := S)) :=
  Measurable.measurableEmbedding measurable_seqEmbedding seqEmbedding_injective

private lemma isBounded_image_seqEmbedding_iff (B : Set S) :
    Bornology.IsBounded (seqEmbedding (S := S) '' B) ↔ Bornology.IsBounded B := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 h
    refine (LocalizedSpace.isBounded_seq (S := S) (⌈r⌉₊)).subset ?_
    intro s hs
    have hmem : seqEmbedding (S := S) s ∈ seqEmbedding (S := S) '' B := ⟨s, hs, rfl⟩
    have hdist : dist (seqEmbedding (S := S) s) (0 : ℝ) ≤ r := hr hmem
    have habs : |seqEmbedding (S := S) s| ≤ r := by
      simpa [Real.dist_eq] using hdist
    have hle_abs : (seqIndex s : ℝ) ≤ |seqEmbedding (S := S) s| := by
      calc
        (seqIndex s : ℝ) ≤ (seqIndex s : ℝ) + sigmoidEmbedding (S := S) s := by
          linarith [sigmoidEmbedding_pos (S := S) s]
        _ = seqEmbedding (S := S) s := rfl
        _ ≤ |seqEmbedding (S := S) s| := le_abs_self _
    have hle_r : (seqIndex s : ℝ) ≤ r := hle_abs.trans habs
    have hle_ceil : (seqIndex s : ℝ) ≤ (⌈r⌉₊ : ℝ) :=
      hle_r.trans (Nat.le_ceil r)
    have hle_nat : seqIndex s ≤ ⌈r⌉₊ := by exact_mod_cast hle_ceil
    exact LocalizedSpace.monotone_seq hle_nat (seqIndex_mem s)
  · intro hB
    obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hB
    refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).2 ⟨(n : ℝ) + 1, ?_⟩
    rintro y ⟨s, hs, rfl⟩
    have hidx : seqIndex s ≤ n := seqIndex_le (hn hs)
    have hidxR : (seqIndex s : ℝ) ≤ n := by exact_mod_cast hidx
    have hlt : seqEmbedding (S := S) s < (n : ℝ) + 1 := by
      dsimp [seqEmbedding]
      linarith [sigmoidEmbedding_lt_one (S := S) s]
    have hnonneg : 0 ≤ seqEmbedding (S := S) s := by
      dsimp [seqEmbedding]
      have hnat : (0 : ℝ) ≤ (seqIndex s : ℝ) := by
        exact_mod_cast Nat.zero_le (seqIndex s)
      linarith [sigmoidEmbedding_pos (S := S) s]
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith

end SeqEmbedding

/-! ### Transport between boundedly finite measures on `S` and measures supported on the range of `seqEmbedding`
-/

section Transport

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]

/-- Boundedly finite measures on `ℝ` supported on the range of `seqEmbedding`. -/
private def seqRangeSupportSet : Set (BoundedlyFiniteMeasure ℝ) :=
  {ν | (ν : Measure ℝ) (Set.range (seqEmbedding (S := S)))ᶜ = 0}

private lemma measurableSet_seqRangeSupportSet :
    MeasurableSet (seqRangeSupportSet (S := S)) := by
  have hrange : MeasurableSet (Set.range (seqEmbedding (S := S))) :=
    (measurableEmbedding_seqEmbedding (S := S)).measurableSet_range
  have heval : Measurable fun ν : BoundedlyFiniteMeasure ℝ =>
      (ν : Measure ℝ) (Set.range (seqEmbedding (S := S)))ᶜ :=
    (Measure.measurable_coe hrange.compl).comp
      (BoundedlyFiniteMeasure.measurableEmbedding_val (S := ℝ)).measurable
  change MeasurableSet {ν : BoundedlyFiniteMeasure ℝ |
    (ν : Measure ℝ) (Set.range (seqEmbedding (S := S)))ᶜ = 0}
  exact heval (measurableSet_singleton (0 : ℝ≥0∞))

/-- Pushforward of a boundedly finite measure on `S` along `seqEmbedding`. -/
private noncomputable def mapSeqEmbeddingBF (μ : BoundedlyFiniteMeasure S) :
    BoundedlyFiniteMeasure ℝ :=
  ⟨(μ : Measure S).map (seqEmbedding (S := S)), by
    rw [Measure.isBoundedlyFinite_iff_measurable]
    intro B hB hBb
    rw [Measure.map_apply (measurableEmbedding_seqEmbedding (S := S)).measurable hB]
    exact μ.2.measure_lt_top_of_isBounded
      ((isBounded_image_seqEmbedding_iff (S := S) _).mp
        (hBb.subset (Set.image_preimage_subset (seqEmbedding (S := S)) B)))⟩

/-- Pushforward into the subtype of measures supported on the range of `seqEmbedding`. -/
private noncomputable def mapSeqEmbeddingToRange (μ : BoundedlyFiniteMeasure S) :
    seqRangeSupportSet (S := S) :=
  ⟨mapSeqEmbeddingBF (S := S) μ, by
    change ((μ : Measure S).map (seqEmbedding (S := S)))
      (Set.range (seqEmbedding (S := S)))ᶜ = 0
    rw [Measure.map_apply (measurableEmbedding_seqEmbedding (S := S)).measurable
      (measurableEmbedding_seqEmbedding (S := S)).measurableSet_range.compl]
    have hpre : (seqEmbedding (S := S)) ⁻¹' (Set.range (seqEmbedding (S := S)))ᶜ = ∅ := by
      ext s
      simp
    rw [hpre, measure_empty]⟩

private lemma measurable_mapSeqEmbeddingToRange :
    Measurable (mapSeqEmbeddingToRange (S := S)) := by
  have hf : Measurable (mapSeqEmbeddingBF (S := S)) := by
    apply BoundedlyFiniteMeasure.measurable_iff.mpr
    intro B hB hBb
    have hpre : MeasurableSet ((seqEmbedding (S := S)) ⁻¹' B) :=
      (measurableEmbedding_seqEmbedding (S := S)).measurable hB
    have hcomp : Measurable fun μ : BoundedlyFiniteMeasure S =>
        (μ : Measure S) ((seqEmbedding (S := S)) ⁻¹' B) :=
      (Measure.measurable_coe hpre).comp
        (BoundedlyFiniteMeasure.measurableEmbedding_val (S := S)).measurable
    convert hcomp using 1
    ext μ
    exact Measure.map_apply (measurableEmbedding_seqEmbedding (S := S)).measurable hB
  exact hf.subtype_mk

/-- Pullback of a measure on `ℝ` along the measurable embedding `seqEmbedding`. -/
private noncomputable def comapSeqEmbeddingBF (ν : BoundedlyFiniteMeasure ℝ) :
    BoundedlyFiniteMeasure S :=
  ⟨(ν : Measure ℝ).comap (seqEmbedding (S := S)), by
    refine ⟨fun B hB => ?_⟩
    rw [(measurableEmbedding_seqEmbedding (S := S)).comap_apply]
    exact ν.2.measure_lt_top_of_isBounded
      ((isBounded_image_seqEmbedding_iff (S := S) B).mpr hB)⟩

/-- Pullback of a measure supported on the range of `seqEmbedding`. -/
private noncomputable def comapSeqEmbedding (ν : seqRangeSupportSet (S := S)) :
    BoundedlyFiniteMeasure S :=
  comapSeqEmbeddingBF (S := S) (ν : BoundedlyFiniteMeasure ℝ)

private lemma measurable_comapSeqEmbedding :
    Measurable (comapSeqEmbedding (S := S)) := by
  apply BoundedlyFiniteMeasure.measurable_iff.mpr
  intro A hA hAb
  have himage : MeasurableSet (seqEmbedding (S := S) '' A) :=
    (measurableEmbedding_seqEmbedding (S := S)).measurableSet_image.mpr hA
  have hcomp : Measurable fun ν : seqRangeSupportSet (S := S) =>
      (ν : Measure ℝ) (seqEmbedding (S := S) '' A) :=
    (Measure.measurable_coe himage).comp
      ((BoundedlyFiniteMeasure.measurableEmbedding_val (S := ℝ)).measurable.comp
        measurable_subtype_coe)
  convert hcomp using 1
  ext ν
  exact (measurableEmbedding_seqEmbedding (S := S)).comap_apply (ν : Measure ℝ) A

private lemma comapSeqEmbedding_mapSeqEmbedding (μ : BoundedlyFiniteMeasure S) :
    comapSeqEmbedding (S := S) (mapSeqEmbeddingToRange (S := S) μ) = μ := by
  apply Subtype.ext
  change (((μ : Measure S).map (seqEmbedding (S := S))).comap
    (seqEmbedding (S := S))) = (μ : Measure S)
  exact (measurableEmbedding_seqEmbedding (S := S)).comap_map (μ : Measure S)

private lemma mapSeqEmbedding_comapSeqEmbedding (ν : seqRangeSupportSet (S := S)) :
    mapSeqEmbeddingToRange (S := S) (comapSeqEmbedding (S := S) ν) = ν := by
  apply Subtype.ext
  apply Subtype.ext
  change ((((ν : BoundedlyFiniteMeasure ℝ) : Measure ℝ).comap
    (seqEmbedding (S := S))).map (seqEmbedding (S := S))) =
      ((ν : BoundedlyFiniteMeasure ℝ) : Measure ℝ)
  rw [(measurableEmbedding_seqEmbedding (S := S)).map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  exact ν.2

/-- The image under `seqEmbedding` is an isomorphism of `𝓜_S` with the measures of `𝓜_ℝ` that are
carried by the range of `seqEmbedding`. -/
private noncomputable def measurableEquivSeqRangeSupport :
    BoundedlyFiniteMeasure S ≃ᵐ seqRangeSupportSet (S := S) where
  toEquiv :=
    { toFun := mapSeqEmbeddingToRange (S := S)
      invFun := comapSeqEmbedding (S := S)
      left_inv := comapSeqEmbedding_mapSeqEmbedding (S := S)
      right_inv := mapSeqEmbedding_comapSeqEmbedding (S := S) }
  measurable_toFun := measurable_mapSeqEmbeddingToRange (S := S)
  measurable_invFun := measurable_comapSeqEmbedding (S := S)

end Transport

/-- The space of boundedly finite measures on a localized standard Borel space is standard
Borel. -/
theorem standardBorelSpace_boundedlyFiniteMeasure {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    StandardBorelSpace (BoundedlyFiniteMeasure S) := by
  have : PolishSpace (BoundedlyFiniteMeasure ℝ) := Kallenberg.polishSpace_boundedlyFiniteMeasure
  have : BorelSpace (BoundedlyFiniteMeasure ℝ) := Kallenberg.borelSpace_boundedlyFiniteMeasure
  have : StandardBorelSpace (seqRangeSupportSet (S := S)) := (measurableSet_seqRangeSupportSet (S := S)).standardBorel
  exact (measurableEquivSeqRangeSupport (S := S)).standardBorelSpace

end Kallenberg.Internal.PalmMeasures

end
