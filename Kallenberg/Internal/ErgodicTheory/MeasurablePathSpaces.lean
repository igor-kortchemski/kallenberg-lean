/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Internal.FunctionalConvergence.CadlagPathStandardBorel
public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing

/-! # Auxiliary results: Path spaces with a measurable shift, averages of laws over time

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftInvariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [MeasurableSpace S]

/-- Check of `IsMeasurablePathSpace`: the shifts of such a space form a measurable flow. So the
theorems on measurable flows apply to it. -/
theorem isMeasurableFlow_shift {ι : Type*} [AddSemigroup ι] [MeasurableSpace ι] [MeasurableAdd ι] {U : Set (ι → S)}
    (hU : IsMeasurablePathSpace U) : IsMeasurableFlow hU.shift := by
  constructor
  · intro s t
    funext x
    apply Subtype.ext
    funext r
    change x.1 (r + (s + t)) = x.1 (r + s + t)
    rw [add_assoc]
  · refine Measurable.subtype_mk ?_
    rw [measurable_pi_iff]
    intro r
    have hm : Measurable fun p : U × ι => (p.1, r + p.2) :=
      measurable_fst.prodMk ((measurable_const_add r).comp measurable_snd)
    exact hU.measurable_eval.comp hm

/-- Every `t` is the limit from the right of `g n (k n t)`, where the index `k n t` is a natural
number which depends measurably on `t`. -/
private theorem exists_countable_approx_nnreal : ∃ (g : ℕ → ℕ → ℝ≥0) (k : ℕ → ℝ≥0 → ℕ),
    (∀ n, Measurable (k n)) ∧ ∀ t, Tendsto (fun n ↦ g n (k n t)) atTop (𝓝[>] t) := by
  refine ⟨fun n j ↦ ((j : ℝ≥0) + 1) / ((n : ℝ≥0) + 1), fun n t ↦ ⌊((n : ℝ≥0) + 1) * t⌋₊,
    fun n ↦ Nat.measurable_floor.comp (measurable_id.const_mul _), fun t ↦ ?_⟩
  have hpos (n : ℕ) : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
  have hlt (n : ℕ) : t < ((⌊((n : ℝ≥0) + 1) * t⌋₊ : ℝ≥0) + 1) / ((n : ℝ≥0) + 1) := by
    rw [lt_div_iff₀ (hpos n), mul_comm]
    exact Nat.lt_floor_add_one _
  have hle (n : ℕ) : ((⌊((n : ℝ≥0) + 1) * t⌋₊ : ℝ≥0) + 1) / ((n : ℝ≥0) + 1) ≤
      t + 1 / ((n : ℝ≥0) + 1) := by
    have h : (t + 1 / ((n : ℝ≥0) + 1)) * ((n : ℝ≥0) + 1) = ((n : ℝ≥0) + 1) * t + 1 := by
      rw [add_mul, one_div, inv_mul_cancel₀ (hpos n).ne', mul_comm t]
    rw [div_le_iff₀ (hpos n), h]
    exact add_le_add_left (Nat.floor_le zero_le) 1
  have hlim : Tendsto (fun n : ℕ ↦ t + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 t) := by
    have h := (tendsto_const_nhds (x := t) (f := (atTop : Filter ℕ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    rwa [add_zero] at h
  exact tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ (hlt n).le) hle, Eventually.of_forall hlt⟩

/-- On a set of right-continuous paths in a pseudo-metrizable space, the evaluation `(x, t) ↦ x t`
is measurable. -/
private theorem measurable_eval_of_isRightContinuous_subtype {S : Type*} [TopologicalSpace S]
    [TopologicalSpace.PseudoMetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    (U : Set (ℝ≥0 → S)) (hU : ∀ x ∈ U, IsRightContinuous x) :
    Measurable fun p : U × ℝ≥0 => (p.1 : ℝ≥0 → S) p.2 := by
  obtain ⟨g, k, hk, hlim⟩ := exists_countable_approx_nnreal
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (p : U × ℝ≥0) => (p.1 : ℝ≥0 → S) (g n (k n p.2)))
    (fun n ↦ ?_) (tendsto_pi_nhds.2 fun p => (hU p.1.1 p.1.2 p.2).tendsto.comp (hlim p.2))
  have h1 : Measurable fun q : ℕ × (U × ℝ≥0) => (q.2.1 : ℝ≥0 → S) (g n q.1) :=
    measurable_from_prod_countable_right fun j => (measurable_pi_apply (g n j)).comp
      (measurable_subtype_coe.comp measurable_fst)
  have hm : Measurable fun p : U × ℝ≥0 => (k n p.2, p) :=
    ((hk n).comp measurable_snd).prodMk measurable_id
  exact h1.comp hm

/-- Check of `IsMeasurablePathSpace`: the continuous paths and the right-continuous paths with left
limits, in a metrizable space, form such spaces. The shifts are the existing `ContinuousPath.shift`
and `CadlagPath.shift`. -/
theorem isMeasurablePathSpace_continuous_and_isCadlag [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] :
    IsMeasurablePathSpace {x : ℝ≥0 → S | Continuous x} ∧ IsMeasurablePathSpace {x : ℝ≥0 → S | IsCadlag x} := by
  constructor
  · refine ⟨fun t x hx => (ContinuousPath.shift t ⟨x, hx⟩).2, ?_⟩
    exact measurable_eval_of_isRightContinuous_subtype _ fun x hx => hx.isRightContinuous
  · refine ⟨fun t x hx => (CadlagPath.shift t ⟨x, hx⟩).2, ?_⟩
    exact measurable_eval_of_isRightContinuous_subtype _ fun x hx => hx.isRightContinuous

/-- The spaces of continuous paths and of right-continuous paths with left limits, in a Polish
space, are Borel spaces. This is the hypothesis of the last part of Theorem 25.25. -/
theorem standardBorelSpace_continuousPath_and_cadlagPath [TopologicalSpace S] [PolishSpace S] [BorelSpace S] :
    StandardBorelSpace (ContinuousPath S) ∧ StandardBorelSpace (CadlagPath S) := by
  constructor
  · let : MeasurableSpace C(ℝ≥0, S) := borel C(ℝ≥0, S)
    have : StandardBorelSpace C(ℝ≥0, S) :=
      Kallenberg.Internal.FunctionalConvergence.standardBorelSpace_continuousMap
    exact (MeasurableEquiv.continuousMapToFun ℝ≥0 S).symm.standardBorelSpace
  · have : StandardBorelSpace (CadlagMap ℝ≥0 S) :=
      Kallenberg.Internal.FunctionalConvergence.standardBorelSpace_cadlagMap_nnreal S
    exact (CadlagMap.measurableEquivSubtype ℝ≥0 S).symm.standardBorelSpace

/-- Measurability of `s ↦ μ.map (θ (s * t))` for a measurable flow and an s-finite measure `μ`. -/
theorem measurable_timeAveragedFamily {U : Type*} [MeasurableSpace U] {μ : Measure U} [SFinite μ]
    {θ : ℝ≥0 → U → U} (hθ : IsMeasurableFlow θ) (t : ℝ≥0) :
    Measurable fun s : ℝ≥0 => μ.map (θ (s * t)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hS : MeasurableSet {q : ℝ≥0 × U | θ (q.1 * t) q.2 ∈ A} := by
    have hm : Measurable fun q : ℝ≥0 × U => θ (q.1 * t) q.2 := by
      have h1 : Measurable fun q : ℝ≥0 × U => (q.2, q.1 * t) :=
        measurable_snd.prodMk (measurable_fst.mul measurable_const)
      exact hθ.measurable_uncurry.comp h1
    exact hA.preimage hm
  have hmeas := measurable_measure_prodMk_left (ν := μ) hS
  convert hmeas using 2 with s
  have hθs : Measurable (fun x : U => θ (s * t) x) :=
    hθ.measurable_uncurry.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply hθs hA]
  rfl

/-- Check of `Measure.timeAveragedMap`: the mass of `A` is `∫_0^1 μ (θ_{st}⁻¹ A) ds`. -/
theorem timeAveragedMap_apply {θ : ℝ≥0 → S → S} (hθ : IsMeasurableFlow θ) (μ : Measure S) [SFinite μ] (t : ℝ≥0) {A : Set S}
    (hA : MeasurableSet A) :
    μ.timeAveragedMap θ t A = ∫⁻ s in Set.Icc 0 1, μ (θ (s * t) ⁻¹' A) ∂lebesgueNNReal := by
  unfold Measure.timeAveragedMap
  rw [Measure.bind_apply hA (measurable_timeAveragedFamily hθ t).aemeasurable]
  refine lintegral_congr fun s => ?_
  exact Measure.map_apply (hθ.measurable_uncurry.comp (measurable_id.prodMk measurable_const)) hA

/-- The total mass of a time-averaged law is that of the original measure. -/
theorem timeAveragedMap_apply_univ {U : Type*} [MeasurableSpace U] {θ : ℝ≥0 → U → U}
    (hθ : IsMeasurableFlow θ) (μ : Measure U) [SFinite μ] (t : ℝ≥0) :
    μ.timeAveragedMap θ t Set.univ = μ Set.univ := by
  rw [timeAveragedMap_apply hθ μ t MeasurableSet.univ]
  have hfun : (fun s : ℝ≥0 => μ (θ (s * t) ⁻¹' (Set.univ : Set U))) = fun _ => μ Set.univ := by
    funext s
    rw [Set.preimage_univ]
  rw [hfun, lintegral_const, Measure.restrict_apply_univ, Kallenberg.Internal.Renewal.lebesgueNNReal_apply_Icc]
  simp

/-- The time average of a probability measure is a probability measure. -/
theorem isProbabilityMeasure_timeAveragedMap {U : Type*} [MeasurableSpace U] {θ : ℝ≥0 → U → U}
    (hθ : IsMeasurableFlow θ) (μ : Measure U) [IsProbabilityMeasure μ] (t : ℝ≥0) :
    IsProbabilityMeasure (μ.timeAveragedMap θ t) :=
  ⟨by rw [timeAveragedMap_apply_univ hθ μ t, measure_univ]⟩

end Kallenberg.Internal.ErgodicTheory
