/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.JumpPathDecomposition
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.PathVariation
public import Kallenberg.Internal.Semimartingales.PathJumpSum

/-! # The jump part of a path of locally finite variation

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.NormComparison`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

/-! ### Atomic sums along a monotone path -/

/-- For a nondecreasing right-continuous path `x`, the
Lebesgue--Stieltjes measure of its jump part is the restriction of `pathMeasure x` to its
atoms. -/
theorem pathMeasure_finiteVariationJumpPart_eq_restrict_atoms {x : ℝ≥0 → ℝ}
    (hmono : Monotone x) (hrc : IsRightContinuous x) :
    pathMeasure (fun t => finiteVariationJumpPart (fun (r : ℝ≥0) (_ : Unit) => x r) t ()) =
      (pathMeasure x).restrict (Measure.atoms (pathMeasure x)) :=
  (restrict_atoms_pathMeasure hmono hrc).1.symm

/-- For a nondecreasing right-continuous path `x`, the
Lebesgue--Stieltjes measure of its continuous part is the restriction of `pathMeasure x` to the
complement of its atoms. -/
theorem pathMeasure_finiteVariationContinuousPart_eq_restrict_atoms_compl {x : ℝ≥0 → ℝ}
    (hmono : Monotone x) (hrc : IsRightContinuous x) :
    pathMeasure (fun t => finiteVariationContinuousPart (fun (r : ℝ≥0) (_ : Unit) => x r) t ()) =
      (pathMeasure x).restrict (Measure.atoms (pathMeasure x))ᶜ :=
  (restrict_atoms_pathMeasure hmono hrc).2.symm

/-- If a nondecreasing right-continuous path has a
constant continuous part, then its Lebesgue--Stieltjes measure is purely atomic. -/
theorem isPurelyAtomic_pathMeasure_of_finiteVariationContinuousPart_eq_const {x : ℝ≥0 → ℝ}
    (hmono : Monotone x) (hrc : IsRightContinuous x) {c : ℝ}
    (hconst : ∀ t, finiteVariationContinuousPart (fun (r : ℝ≥0) (_ : Unit) => x r) t () = c) :
    (pathMeasure x).IsPurelyAtomic := by
  have h := pathMeasure_finiteVariationContinuousPart_eq_restrict_atoms_compl hmono hrc
  simp only [hconst, Kallenberg.Internal.StochasticCalculus.pathMeasure_const] at h
  exact Measure.restrict_eq_zero.1 h.symm

/-- If a nondecreasing right-continuous path has a
constant continuous part, then its Lebesgue--Stieltjes measure is carried by its countable set of
jump times. -/
theorem pathMeasure_jumpSet_compl_eq_zero_of_finiteVariationContinuousPart_eq_const {x : ℝ≥0 → ℝ}
    (hmono : Monotone x) (hrc : IsRightContinuous x) {c : ℝ}
    (hconst : ∀ t, finiteVariationContinuousPart (fun (r : ℝ≥0) (_ : Unit) => x r) t () = c) :
    (pathMeasure x) {s : ℝ≥0 | pathJump x s ≠ 0}ᶜ = 0 := by
  have hpa := isPurelyAtomic_pathMeasure_of_finiteVariationContinuousPart_eq_const hmono hrc hconst
  unfold Measure.IsPurelyAtomic at hpa
  rwa [atoms_pathMeasure_eq_setOf_pathJump_ne_zero hmono hrc] at hpa

/-- Congruence of the jump and continuous parts of processes for indistinguishability. -/
theorem indistinguishable_finiteVariationJumpPart_and_continuousPart
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {A B : ℝ≥0 → Ω → ℝ}
    (hAB : Indistinguishable P A B) :
    Indistinguishable P (finiteVariationJumpPart A) (finiteVariationJumpPart B) ∧
      Indistinguishable P (finiteVariationContinuousPart A) (finiteVariationContinuousPart B) := by
  constructor
  · filter_upwards [hAB] with ω hω t
    have hfun : (fun r ↦ A r ω) = fun r ↦ B r ω := funext hω
    simp only [finiteVariationJumpPart]
    exact tsum_congr fun s ↦ by rw [hfun]
  · filter_upwards [hAB] with ω hω t
    have hfun : (fun r ↦ A r ω) = fun r ↦ B r ω := funext hω
    simp only [finiteVariationContinuousPart]
    rw [hω t]
    congr 1
    exact tsum_congr fun s ↦ by rw [hfun]

/-- Check of `finiteVariationJumpPart`: for a right-continuous path of locally finite variation,
`A = A^c + A^d`, and `A^d` is a regular path with the same jumps as `A` and no continuous part. -/
theorem isCadlag_finiteVariationJumpPart_and_pathJump_eq {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hA : LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ)
    (hrc : IsRightContinuous fun t ↦ A t ω) :
    (∀ t, A t ω = finiteVariationContinuousPart A t ω + finiteVariationJumpPart A t ω) ∧
      (IsCadlag fun t ↦ finiteVariationJumpPart A t ω) ∧
      (∀ t, pathJump (fun s ↦ finiteVariationJumpPart A s ω) t = pathJump (fun s ↦ A s ω) t) ∧
      ∀ t, finiteVariationContinuousPart (finiteVariationJumpPart A) t ω = 0 := by
  let x : ℝ≥0 → ℝ := fun t ↦ A t ω
  let xc : ℝ≥0 → ℝ := fun t ↦ finiteVariationContinuousPart A t ω
  let xd : ℝ≥0 → ℝ := fun t ↦ finiteVariationJumpPart A t ω
  obtain ⟨-, hcont_xc, -, hvar_xc, -⟩ :=
    continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum (A := A) (ω := ω) hA hrc
  have hx_cad : IsCadlag x :=
    isCadlag_of_isRightContinuous_of_locallyBoundedVariationOn hA hrc
  have hdecomp : ∀ t, x t = xc t + xd t := by
    intro t
    simp only [x, xc, xd, finiteVariationContinuousPart, finiteVariationJumpPart]
    ring
  have hxd_sub : ∀ t, xd t = x t - xc t := by
    intro t
    simp only [x, xc, xd, finiteVariationContinuousPart, finiteVariationJumpPart]
    ring
  have hfun_xd : xd = fun t ↦ x t - xc t := funext hxd_sub
  have hxd_rc : IsRightContinuous xd := by
    rw [hfun_xd]
    exact hrc.sub hcont_xc.isRightContinuous
  have hxd_var : LocallyBoundedVariationOn xd Set.univ := by
    rw [hfun_xd]
    exact Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_sub hA hvar_xc
  have hxd_cad : IsCadlag xd :=
    isCadlag_of_isRightContinuous_of_locallyBoundedVariationOn hxd_var hxd_rc
  have hpathJump : ∀ t, pathJump xd t = pathJump x t := by
    intro t
    rw [hfun_xd]
    rw [pathJump_sub_of_isCadlag hx_cad hcont_xc.isCadlag, Kallenberg.Internal.Feller.pathJump_eq_zero_of_continuousAt hcont_xc.continuousAt, sub_zero]
  have hcont_jump_zero : ∀ t, finiteVariationContinuousPart (finiteVariationJumpPart A) t ω = 0 := by
    intro t
    simp only [finiteVariationContinuousPart]
    have htsum_eq :
        (∑' s : Set.Iic t, pathJump (fun r ↦ finiteVariationJumpPart A r ω) (s : ℝ≥0)) =
          ∑' s : Set.Iic t, pathJump x (s : ℝ≥0) := by
      refine tsum_congr fun s ↦ ?_
      exact hpathJump (s : ℝ≥0)
    rw [htsum_eq]
    change finiteVariationJumpPart A t ω -
      (∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) (s : ℝ≥0)) = 0
    simp only [finiteVariationJumpPart]
    ring
  exact ⟨hdecomp, hxd_cad, hpathJump, hcont_jump_zero⟩

end Kallenberg.Internal.Semimartingales
