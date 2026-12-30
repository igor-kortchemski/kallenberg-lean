/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.SkorohodSpace
public import Kallenberg.Internal.FunctionalConvergence.CompactRange
public import Kallenberg.Internal.FunctionalConvergence.HorizonLimit
public import Kallenberg.Internal.FunctionalConvergence.GridApproximation
public import Kallenberg.Internal.FunctionalConvergence.PartitionTransport
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.Compactness.Compact

/-! # Auxiliary results: Total boundedness from finite grids

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathCompactness`. -/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology Uniformity SetRel

namespace Kallenberg.Internal.FunctionalConvergence

/-- Necessity of the compactness criterion for a fixed evaluation time. -/
private lemma CompactCriterion.isCompact_closure_eval_of_isCompact_closure {S : Type*} [MetricSpace S]
    {B : Set (CadlagMap ℝ≥0 S)} (hB : IsCompact (closure B)) (t : ℝ≥0) :
    IsCompact (closure ((fun x : CadlagMap ℝ≥0 S ↦ x t) '' B)) := by
  have hK := isCompact_closure_biUnion_eval_of_isCompact_closure (S := S) hB t
  refine hK.of_isClosed_subset isClosed_closure (closure_mono ?_)
  rintro z ⟨x, hx, rfl⟩
  exact Set.mem_iUnion₂.2 ⟨t, le_rfl, x, hx, rfl⟩

/-- Necessity of the uniform vanishing of the modified moduli on a relatively compact set. -/
private lemma CompactCriterion.tendsto_iSup_modifiedModulus_of_isCompact_closure {S : Type*} [MetricSpace S]
    {B : Set (CadlagMap ℝ≥0 S)} (hB : IsCompact (closure B)) (t : ℝ≥0) :
    Tendsto (fun h ↦ ⨆ x ∈ B, modifiedModulus x t h) (𝓝[>] 0) (𝓝 0) := by
  have h := PartitionTransport.tendsto_iSup_modifiedModulus_of_isCompact (S := S) hB t
  rw [ENNReal.tendsto_nhds_zero] at h ⊢
  intro e he
  filter_upwards [h e he] with h hh
  refine iSup₂_le fun x hx => ?_
  exact (le_iSup₂ (f := fun y (_ : y ∈ closure B) => modifiedModulus y t h) x (subset_closure hx)).trans hh

/-- Sufficiency of the compactness criterion: uniformity, time grids and finite nets. -/
private lemma CompactCriterion.isCompact_closure_of_conditions {S : Type*} [MetricSpace S] [CompleteSpace S]
    {A : Set ℝ≥0} (hA : Dense A) {B : Set (CadlagMap ℝ≥0 S)}
    (hvals : ∀ t ∈ A, IsCompact (closure ((fun x : CadlagMap ℝ≥0 S ↦ x t) '' B)))
    (hmod : ∀ t : ℝ≥0, 0 < t → Tendsto (fun h ↦ ⨆ x ∈ B, modifiedModulus x t h) (𝓝[>] 0) (𝓝 0)) :
    IsCompact (closure B) := by
  classical
  obtain ⟨U, hUtop, hUcg, hUbasis⟩ :=
    LogWindows.exists_uniformSpace_skorohodTopology (T := ℝ≥0) (S := S) ClockFit.axis_nnreal
  have hcompl : @CompleteSpace (CadlagMap ℝ≥0 S) U :=
    HorizonLimit.completeSpace_of_hasBasis_rel ClockFit.axis_nnreal U hUtop hUcg hUbasis
  let U' : UniformSpace (CadlagMap ℝ≥0 S) := U.replaceTopology hUtop
  have hUeq : U' = U := UniformSpace.replaceTopology_eq U hUtop
  have hcompl' : @CompleteSpace (CadlagMap ℝ≥0 S) U' := by
    rw [hUeq]
    exact hcompl
  have hUbasis' : (𝓤[U']).HasBasis (fun p : ℝ × ℝ => 0 < p.2)
      (fun p => {q | LogWindows.rel p.1 p.2 q.1 q.2}) := by
    rw [hUeq]
    exact hUbasis
  let _ : UniformSpace (CadlagMap ℝ≥0 S) := U'
  have _ : CompleteSpace (CadlagMap ℝ≥0 S) := hcompl'
  have _ : T0Space (CadlagMap ℝ≥0 S) := t0Space_cadlagMap (T := ℝ≥0) (E := S)
  have hTB : TotallyBounded B := by
    intro V hV
    obtain ⟨W, hW, hWW⟩ := comp_mem_uniformity_sets hV
    obtain ⟨⟨L, e⟩, he, hleW⟩ := hUbasis'.mem_iff.1 hW
    have hHpos : (0 : ℝ≥0) < Real.toNNReal L + 2 := by positivity
    have hev : ∀ᶠ h : ℝ in 𝓝[>] 0,
        (⨆ x ∈ B, modifiedModulus x (Real.toNNReal L + 2) h) < ENNReal.ofReal e :=
      (hmod (Real.toNNReal L + 2) hHpos).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 he))
    obtain ⟨h, hhlt, hhpos⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨G, hg, hGA, happrox⟩ := GridApproximation.exists_finset_rel_step (S := S) hA L e h he hhpos
    let P : Set (↥G → S) := Set.pi Set.univ fun i : ↥G =>
      closure ((fun x : CadlagMap ℝ≥0 S ↦ x i.val) '' B)
    have hP : IsCompact P := isCompact_univ_pi fun i : ↥G => hvals i.val (hGA i.val i.2)
    let stepSet : Set (CadlagMap ℝ≥0 S) := StepSampler.step G hg '' P
    have hstep : IsCompact stepSet := hP.image (StepSampler.continuous_step (S := S) G hg)
    have hstepTB : TotallyBounded stepSet := hstep.totallyBounded
    obtain ⟨t, htf, htcover⟩ := hstepTB W hW
    refine ⟨t, htf, ?_⟩
    intro x hxB
    have hltx : modifiedModulus x (Real.toNNReal L + 2) h < ENNReal.ofReal e := by
      exact lt_of_le_of_lt
        (le_iSup₂ (f := fun y (_ : y ∈ B) => modifiedModulus y (Real.toNNReal L + 2) h) x hxB) hhlt
    have hxW : (x, StepSampler.step G hg (fun i : ↥G => x i.val)) ∈ W :=
      hleW (happrox x hltx)
    have hmemP : (fun i : ↥G => x i.val) ∈ P := by
      intro i _
      exact subset_closure ⟨x, hxB, rfl⟩
    have hmemStep : StepSampler.step G hg (fun i : ↥G => x i.val) ∈ stepSet :=
      ⟨fun i => x i.val, hmemP, rfl⟩
    obtain ⟨y, hyt, hzy⟩ := Set.mem_iUnion₂.1 (htcover hmemStep)
    have hxyV : (x, y) ∈ V := hWW ⟨StepSampler.step G hg (fun i => x i.val), hxW, hzy⟩
    exact Set.mem_iUnion₂.2 ⟨y, hyt, hxyV⟩
  exact hTB.closure.isCompact_of_isClosed isClosed_closure

/-- [kallenberg2021], Theorem A5.4 (Prohorov): let `S` be a complete metric space and `A` dense in
`ℝ≥0`. A set `B` of càdlàg paths is relatively compact for the Skorohod topology iff (i) the set of
the values `x t`, `x ∈ B`, is relatively compact in `S`, for every `t ∈ A`, and (ii)
`sup_{x ∈ B} w̃_t (x, h) → 0` as `h → 0`, for every `t > 0`. The space `S` need not be separable. -/
theorem isCompact_closure_cadlagMap_iff {S : Type*} [MetricSpace S] [CompleteSpace S] {A : Set ℝ≥0} (hA : Dense A)
    {B : Set (CadlagMap ℝ≥0 S)} :
    IsCompact (closure B) ↔ (∀ t ∈ A, IsCompact (closure ((fun x : CadlagMap ℝ≥0 S ↦ x t) '' B))) ∧
      ∀ t : ℝ≥0, 0 < t → Tendsto (fun h ↦ ⨆ x ∈ B, modifiedModulus x t h) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro hB
    exact ⟨fun t _ => CompactCriterion.isCompact_closure_eval_of_isCompact_closure hB t,
      fun t _ => CompactCriterion.tendsto_iSup_modifiedModulus_of_isCompact_closure hB t⟩
  · rintro ⟨hvals, hmod⟩
    exact CompactCriterion.isCompact_closure_of_conditions hA hvals hmod

end Kallenberg.Internal.FunctionalConvergence
