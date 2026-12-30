/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions

/-! # Auxiliary results: A function of class C² is of class C^{1,2}

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.FeynmanKac`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

section ContDiffSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The time sections of a jointly `C²` function are `C²`. -/
private lemma contDiff_time_section {u : ℝ → E → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (x : E) : ContDiff ℝ 2 (fun t : ℝ => u t x) := by
  have h : ContDiff ℝ 2 (fun t : ℝ => (t, x)) := by fun_prop
  simpa [Function.comp_def, Function.uncurry] using hu.comp h

/-- The space sections of a jointly `C²` function are `C²`. -/
private lemma contDiff_space_section {u : ℝ → E → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) : ContDiff ℝ 2 (u t) := by
  have h : ContDiff ℝ 2 (fun x : E => (t, x)) := by fun_prop
  simpa [Function.comp_def, Function.uncurry] using hu.comp h

/-- The derivative of a time section is the joint derivative applied to the first basis vector. -/
private lemma fderiv_time_section {u : ℝ → E → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x : E) :
    fderiv ℝ (fun s : ℝ => u s x) t =
      (fderiv ℝ (Function.uncurry u) (t, x)).comp (ContinuousLinearMap.inl ℝ ℝ E) := by
  have hU : DifferentiableAt ℝ (Function.uncurry u) (t, x) :=
    (hu.differentiable (by simp)).differentiableAt
  have hφ : DifferentiableAt ℝ (fun s : ℝ => (s, x)) t := by fun_prop
  have hcomp := fderiv_comp (𝕜 := ℝ) t (f := fun s : ℝ => (s, x)) hU hφ
  have hφderiv : fderiv ℝ (fun s : ℝ => (s, x)) t = ContinuousLinearMap.inl ℝ ℝ E := by
    exact (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).fderiv
  simpa [Function.comp_def, Function.uncurry, hφderiv] using hcomp

/-- The derivative of a space section is the joint derivative precomposed with the second inclusion.
-/
private lemma fderiv_space_section {u : ℝ → E → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x : E) :
    fderiv ℝ (u t) x =
      (fderiv ℝ (Function.uncurry u) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have hU : DifferentiableAt ℝ (Function.uncurry u) (t, x) :=
    (hu.differentiable (by simp)).differentiableAt
  have hφ : DifferentiableAt ℝ (fun y : E => (t, y)) x := by fun_prop
  have hcomp := fderiv_comp (𝕜 := ℝ) x (f := fun y : E => (t, y)) hU hφ
  have hφderiv : fderiv ℝ (fun y : E => (t, y)) x = ContinuousLinearMap.inr ℝ ℝ E := by
    exact (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).fderiv
  simpa [Function.comp_def, Function.uncurry, hφderiv] using hcomp

/-- On a set where derivatives are unique, the restriction derivative is the joint derivative
applied to the first basis vector. -/
private lemma derivWithin_time_section {u : ℝ → E → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (x : E) {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) :
    derivWithin (fun s : ℝ => u s x) I t =
      (fderiv ℝ (Function.uncurry u) (t, x)) ((1 : ℝ), (0 : E)) := by
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => u s x) t :=
    (contDiff_time_section hu x).differentiable (by simp) t
  rw [hdiff.derivWithin (hI t ht)]
  rw [← fderiv_apply_one_eq_deriv]
  rw [fderiv_time_section hu]
  simp

/-- The second space derivative of a space section is the joint second derivative precomposed with
the second inclusion. -/
private lemma iteratedFDeriv_space_section {u : ℝ → E → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (x : E) :
    iteratedFDeriv ℝ 2 (u t) x =
      (iteratedFDeriv ℝ 2 (Function.uncurry u) (t, x)).compContinuousLinearMap
        (fun _ : Fin 2 => ContinuousLinearMap.inr ℝ ℝ E) := by
  let U : ℝ × E → ℝ := Function.uncurry u
  let inr : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  let F : ℝ × E → ℝ := fun z => U ((t, 0) + z)
  have huU : ContDiff ℝ 2 U := hu
  have hF : ContDiff ℝ 2 F := by
    have hadd : ContDiff ℝ 2 (fun z : ℝ × E => (t, 0) + z) := by fun_prop
    simpa [F, Function.comp_def] using huU.comp hadd
  have hfun : u t = F ∘ inr := by
    ext y
    simp [F, U, inr, Function.uncurry]
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
    (𝕜 := ℝ) (g := inr) (f := F) hF x (i := 2) (hi := by simp)
  have hshift : iteratedFDeriv ℝ 2 F (inr x) = iteratedFDeriv ℝ 2 U (t, x) := by
    simpa [F, inr] using iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := U) 2 (t, 0) (inr x)
  rw [hfun, hcomp, hshift]

/-- A function of class `C²` in the time and the space together is of class `C^{1,2}` on every set
of times where derivatives are unique. -/
theorem contDiffOneTwoOn_of_contDiff {u : ℝ → E → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    {I : Set ℝ} (hI : UniqueDiffOn ℝ I) : ContDiffOneTwoOn u I := by
  have hcont_fderiv : Continuous (fun p : ℝ × E => fderiv ℝ (u p.1) p.2) := by
    have hU : Continuous (fun p : ℝ × E => fderiv ℝ (Function.uncurry u) p) :=
      hu.continuous_fderiv (by simp)
    exact (hU.clm_comp_const (ContinuousLinearMap.inr ℝ ℝ E)).congr
      (fun p => (fderiv_space_section hu p.1 p.2).symm)
  have hcont_deriv : Continuous (fun p : ℝ × E =>
      (fderiv ℝ (Function.uncurry u) p) ((1 : ℝ), (0 : E))) := by
    have hU : Continuous (fun p : ℝ × E => fderiv ℝ (Function.uncurry u) p) :=
      hu.continuous_fderiv (by simp)
    exact hU.clm_apply continuous_const
  have hcont_iter : Continuous (fun p : ℝ × E =>
      (iteratedFDeriv ℝ 2 (Function.uncurry u) p).compContinuousLinearMap
        (fun _ : Fin 2 => ContinuousLinearMap.inr ℝ ℝ E)) := by
    have hU := hu.continuous_iteratedFDeriv (m := 2) (by simp)
    exact (ContinuousMultilinearMap.continuous_precomp
      (fun _ : Fin 2 => ContinuousLinearMap.inr ℝ ℝ E)).comp hU
  refine ⟨fun x => (contDiff_time_section hu x).differentiable (by simp) |>.differentiableOn,
    fun t _ => contDiff_space_section hu t, ?_, hcont_fderiv.continuousOn, ?_⟩
  · refine hcont_deriv.continuousOn.congr ?_
    intro p hp
    exact derivWithin_time_section hu p.2 hI hp.1
  · refine hcont_iter.continuousOn.congr ?_
    intro p _
    exact iteratedFDeriv_space_section hu p.1 p.2

end ContDiffSections

end Kallenberg.Internal.PotentialTheory
