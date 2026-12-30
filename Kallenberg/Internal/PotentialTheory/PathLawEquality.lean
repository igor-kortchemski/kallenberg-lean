/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.StochasticEquations.Definitions
import Kallenberg.Feller.Diffusion
import Kallenberg.Internal.PotentialTheory.CylinderSteps
import Kallenberg.Internal.PotentialTheory.PastIdentity
import Kallenberg.Internal.StochasticEquations.WeakMartingaleSolutions
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Auxiliary results: Smooth tests determine each successive marginal

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.CauchyUniqueness`. -/

@[expose] public section

open ContinuousMap Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty CompactlySupported

namespace Kallenberg.Internal.PotentialTheory

/-- The integral against a finite measure, as a functional on functions vanishing at infinity, is
Lipschitz with constant the total mass of the measure. -/
private lemma lipschitzWith_integral_zeroAtInfty {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] :
    LipschitzWith (μ Set.univ).toNNReal (fun g : C₀(Fin d → ℝ, ℝ) ↦ ∫ x, g x ∂μ) := by
  refine LipschitzWith.of_dist_le_mul fun g h ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hg : Integrable (fun x ↦ g x) μ := g.toBCF.integrable μ
  have hh : Integrable (fun x ↦ h x) μ := h.toBCF.integrable μ
  rw [← integral_sub hg hh]
  have hsub : (fun x ↦ g x - h x) = fun x ↦ (g - h).toBCF x := by
    funext x
    simp
  rw [hsub]
  have hbound := BoundedContinuousFunction.norm_integral_le_mul_norm (g - h).toBCF (μ := μ)
  rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at hbound
  have hreal : μ.real Set.univ = ((μ Set.univ).toNNReal : ℝ) := rfl
  rwa [hreal] at hbound

/-- Two finite measures on `Fin d → ℝ` which have the same integral against every smooth function
with compact support are equal. -/
private lemma measure_eq_of_integral_eq_on_smoothCompactSupport {d : ℕ}
    {ν ξ : Measure (Fin d → ℝ)} [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    (h : ∀ f ∈ smoothCompactSupport (Fin d → ℝ),
      ∫ x, (f : (Fin d → ℝ) → ℝ) x ∂ν = ∫ x, (f : (Fin d → ℝ) → ℝ) x ∂ξ) :
    ν = ξ := by
  have hcontν : Continuous (fun g : C₀(Fin d → ℝ, ℝ) ↦ ∫ x, g x ∂ν) :=
    (lipschitzWith_integral_zeroAtInfty ν).continuous
  have hcontξ : Continuous (fun g : C₀(Fin d → ℝ, ℝ) ↦ ∫ x, g x ∂ξ) :=
    (lipschitzWith_integral_zeroAtInfty ξ).continuous
  have heq : (fun g : C₀(Fin d → ℝ, ℝ) ↦ ∫ x, g x ∂ν) =
      (fun g : C₀(Fin d → ℝ, ℝ) ↦ ∫ x, g x ∂ξ) :=
    Continuous.ext_on (Kallenberg.dense_smoothCompactSupport (E := Fin d → ℝ)) hcontν hcontξ
      fun g hg ↦ h g hg
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : C₀(Fin d → ℝ, ℝ) :=
    { toFun := f
      continuous_toFun := f.continuous
      zero_at_infty' := f.hasCompactSupport.is_zero_at_infty }
  have hg : ∫ x, g x ∂ν = ∫ x, g x ∂ξ := congrFun heq g
  simpa [g] using hg

/-- In the setting of [kallenberg2021], Theorem 34.2, suppose that for every smooth compactly
supported initial datum there is a bounded classical solution of the Cauchy problem for the operator
with diffusion matrix `σσᵀ` and drift `b` on a common interval `[0, ε]` with `ε > 0`. Then the
equation with coefficients `(σ, b)` has uniqueness in law for every initial law. -/
theorem PathLawEquality.uniquenessInLaw_of_forall_exists_isCauchySolutionOn {d r : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ f ∈ smoothCompactSupport (Fin d → ℝ), ∃ u : ℝ → (Fin d → ℝ) → ℝ,
      (∃ C, ∀ t ∈ Set.Icc 0 ε, ∀ x, |u t x| ≤ C) ∧
      IsCauchySolutionOn (fun g x ↦ secondOrderOperator (σ x * (σ x).transpose) (b x) g x)
        0 f u (Set.Icc 0 ε))
    (μ : Measure (Fin d → ℝ)) : UniquenessInLaw (stateFunctional σ) (stateFunctional b) μ := by
  intro Q Q' hQ hQ' hQ0 hQ'0
  have instQ : IsProbabilityMeasure Q :=
    Kallenberg.Internal.StochasticEquations.isProbabilityMeasure_of_isWeakSolutionLaw hQ
  have instQ' : IsProbabilityMeasure Q' :=
    Kallenberg.Internal.StochasticEquations.isProbabilityMeasure_of_isWeakSolutionLaw hQ'
  refine CylinderSteps.determine (d := d) (ε := ε) (Q := Q) (R := Q') hε ?_ ?_
  · rw [hQ0, hQ'0]
  · intro s t hst hgap D hD hD_eq
    have instν : IsFiniteMeasure ((Q.restrict D).map (fun x ↦ x t)) :=
      Measure.isFiniteMeasure_map (Q.restrict D) (fun x ↦ x t)
    have instξ : IsFiniteMeasure ((Q'.restrict D).map (fun x ↦ x t)) :=
      Measure.isFiniteMeasure_map (Q'.restrict D) (fun x ↦ x t)
    refine measure_eq_of_integral_eq_on_smoothCompactSupport ?_
    intro f hf
    obtain ⟨u, ⟨C, hb⟩, hu⟩ := h f hf
    have hts_mem : (t : ℝ) - ↑s ∈ Set.Icc 0 ε :=
      ⟨sub_nonneg.2 (NNReal.coe_le_coe.2 hst), hgap⟩
    have hu_cont : Continuous (u ((t : ℝ) - ↑s)) :=
      (hu.contDiffOneTwoOn.contDiff ((t : ℝ) - ↑s) hts_mem).continuous
    have hQid : ∫ y, (f : (Fin d → ℝ) → ℝ) y ∂((Q.restrict D).map (fun x ↦ x t)) =
        ∫ x, (f : (Fin d → ℝ) → ℝ) (x t) ∂(Q.restrict D) :=
      integral_map (μ := Q.restrict D) (φ := fun x : C(ℝ≥0, Fin d → ℝ) ↦ x t)
        (ContinuousMap.measurable_eval (X := ℝ≥0) (Y := Fin d → ℝ) t).aemeasurable
        f.continuous.measurable.aestronglyMeasurable
    have hQ'id : ∫ y, (f : (Fin d → ℝ) → ℝ) y ∂((Q'.restrict D).map (fun x ↦ x t)) =
        ∫ x, (f : (Fin d → ℝ) → ℝ) (x t) ∂(Q'.restrict D) :=
      integral_map (μ := Q'.restrict D) (φ := fun x : C(ℝ≥0, Fin d → ℝ) ↦ x t)
        (ContinuousMap.measurable_eval (X := ℝ≥0) (Y := Fin d → ℝ) t).aemeasurable
        f.continuous.measurable.aestronglyMeasurable
    have hQpast : (∫ x in D, (f : (Fin d → ℝ) → ℝ) (x t) ∂Q) =
        ∫ x in D, u ((t : ℝ) - ↑s) (x s) ∂Q :=
      PastIdentity.onPast (σ := σ) (b := b) (Q := Q) (f := (f : (Fin d → ℝ) → ℝ)) (u := u) (c := C)
        hQ hε hb hu hst hgap hD
    have hQ'past : (∫ x in D, (f : (Fin d → ℝ) → ℝ) (x t) ∂Q') =
        ∫ x in D, u ((t : ℝ) - ↑s) (x s) ∂Q' :=
      PastIdentity.onPast (σ := σ) (b := b) (Q := Q') (f := (f : (Fin d → ℝ) → ℝ)) (u := u) (c := C)
        hQ' hε hb hu hst hgap hD
    have hQs : (∫ x in D, u ((t : ℝ) - ↑s) (x s) ∂Q) =
        ∫ y, u ((t : ℝ) - ↑s) y ∂((Q.restrict D).map (fun x ↦ x s)) :=
      (integral_map (μ := Q.restrict D) (φ := fun x : C(ℝ≥0, Fin d → ℝ) ↦ x s)
        (ContinuousMap.measurable_eval (X := ℝ≥0) (Y := Fin d → ℝ) s).aemeasurable
        hu_cont.measurable.aestronglyMeasurable).symm
    have hQ's : (∫ x in D, u ((t : ℝ) - ↑s) (x s) ∂Q') =
        ∫ y, u ((t : ℝ) - ↑s) y ∂((Q'.restrict D).map (fun x ↦ x s)) :=
      (integral_map (μ := Q'.restrict D) (φ := fun x : C(ℝ≥0, Fin d → ℝ) ↦ x s)
        (ContinuousMap.measurable_eval (X := ℝ≥0) (Y := Fin d → ℝ) s).aemeasurable
        hu_cont.measurable.aestronglyMeasurable).symm
    calc
      ∫ y, (f : (Fin d → ℝ) → ℝ) y ∂((Q.restrict D).map (fun x ↦ x t))
          = ∫ x, (f : (Fin d → ℝ) → ℝ) (x t) ∂(Q.restrict D) := hQid
      _ = ∫ x in D, (f : (Fin d → ℝ) → ℝ) (x t) ∂Q := rfl
      _ = ∫ x in D, u ((t : ℝ) - ↑s) (x s) ∂Q := hQpast
      _ = ∫ y, u ((t : ℝ) - ↑s) y ∂((Q.restrict D).map (fun x ↦ x s)) := hQs
      _ = ∫ y, u ((t : ℝ) - ↑s) y ∂((Q'.restrict D).map (fun x ↦ x s)) := by rw [hD_eq]
      _ = ∫ x in D, u ((t : ℝ) - ↑s) (x s) ∂Q' := hQ's.symm
      _ = ∫ x in D, (f : (Fin d → ℝ) → ℝ) (x t) ∂Q' := hQ'past.symm
      _ = ∫ x, (f : (Fin d → ℝ) → ℝ) (x t) ∂(Q'.restrict D) := rfl
      _ = ∫ y, (f : (Fin d → ℝ) → ℝ) y ∂((Q'.restrict D).map (fun x ↦ x t)) := hQ'id.symm

/-- In the setting of [kallenberg2021], Theorem 34.2, suppose that for every smooth compactly
supported initial datum there is a bounded classical solution of the Cauchy problem for the operator
with diffusion matrix `σσᵀ` and drift `b` on a common interval `[0, ε]` with `ε > 0`. Then the
equation with coefficients `(σ, b)` has uniqueness in law for every initial law. -/
theorem uniquenessInLaw_of_forall_exists_isCauchySolutionOn {d r : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ f ∈ smoothCompactSupport (Fin d → ℝ), ∃ u : ℝ → (Fin d → ℝ) → ℝ,
      (∃ C, ∀ t ∈ Set.Icc 0 ε, ∀ x, |u t x| ≤ C) ∧
      IsCauchySolutionOn (fun g x ↦ secondOrderOperator (σ x * (σ x).transpose) (b x) g x)
        0 f u (Set.Icc 0 ε))
    (μ : Measure (Fin d → ℝ)) : UniquenessInLaw (stateFunctional σ) (stateFunctional b) μ :=
  PathLawEquality.uniquenessInLaw_of_forall_exists_isCauchySolutionOn hε h μ

end Kallenberg.Internal.PotentialTheory
