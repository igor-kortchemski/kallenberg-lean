/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.BoundedMeasurable

/-! # Auxiliary results

Checks of the transition operator and of the space of bounded measurable functions.

Lemmas for the proofs of the statements of `Kallenberg.Feller.Operators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.Feller

section TransitionOperatorChecks

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], before Lemma 17.1: the transition operator of a probability kernel maps
bounded, measurable functions to measurable functions, and `0 ≤ f ≤ 1` implies `0 ≤ T f ≤ 1`. -/
theorem transitionOp_measurable_and_mem_Icc (κ : Kernel S S) [IsMarkovKernel κ] {f : S → ℝ}
    (hf : Measurable f) :
    ((∃ C, ∀ x, |f x| ≤ C) → Measurable (κ.transitionOp f)) ∧
      ((∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ x, 0 ≤ κ.transitionOp f x ∧ κ.transitionOp f x ≤ 1) := by
  constructor
  · intro _
    change Measurable (fun x ↦ ∫ y, f y ∂κ x)
    exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  · intro h x
    have h_nonneg : 0 ≤ κ.transitionOp f x := by
      change 0 ≤ ∫ y, f y ∂κ x
      exact integral_nonneg fun y ↦ (h y).1
    have h_le_one : κ.transitionOp f x ≤ 1 := by
      change (∫ y, f y ∂κ x) ≤ 1
      calc
        ∫ y, f y ∂κ x ≤ ∫ y, (1 : ℝ) ∂κ x :=
          integral_mono_of_nonneg (Eventually.of_forall fun y ↦ (h y).1) (integrable_const 1)
            (Eventually.of_forall fun y ↦ (h y).2)
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    exact ⟨h_nonneg, h_le_one⟩

/-- [kallenberg2021], before Lemma 17.1: for functions with values in `[0, ∞]`, `T f` is measurable.
On bounded, measurable functions `f ≥ 0` the two versions of the transition operator agree. -/
theorem transitionOpENNReal_measurable_and_eq (κ : Kernel S S) [IsMarkovKernel κ] :
    (∀ f : S → ℝ≥0∞, Measurable f → Measurable (κ.transitionOpENNReal f)) ∧
      ∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → (∀ x, 0 ≤ f x) → ∀ x,
        κ.transitionOpENNReal (fun y ↦ ENNReal.ofReal (f y)) x = ENNReal.ofReal (κ.transitionOp f x) := by
  constructor
  · intro f hf
    change Measurable (fun x ↦ ∫⁻ y, f y ∂κ x)
    exact Measurable.lintegral_kernel (κ := κ) hf
  · intro f hf ⟨C, hC⟩ hnonneg x
    have hInt : Integrable f (κ x) := by
      refine Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun y ↦ ?_)
      simpa [Real.norm_eq_abs] using hC y
    have hEq := ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hnonneg)
    change (∫⁻ y, ENNReal.ofReal (f y) ∂κ x) = ENNReal.ofReal (∫ y, f y ∂κ x)
    exact hEq.symm

/-- [kallenberg2021], before Lemma 17.1: the kernel `μ(x, ·) = δ_x` corresponds to the identity
operator. -/
theorem transitionOp_id {f : S → ℝ} (hf : Measurable f) :
    (Kernel.id : Kernel S S).transitionOp f = f := by
  funext x
  change (∫ y, f y ∂(Kernel.id : Kernel S S) x) = f x
  rw [Kernel.id_apply]
  exact integral_dirac' f x hf.stronglyMeasurable

/-- Check of `boundedMeasurable`: its elements are the bounded, measurable functions, and the norm
is the least bound of `|f|`. -/
theorem boundedMeasurable_spec :
    (∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
        ∃! F : boundedMeasurable S, ∀ x, F.1 x = f x) ∧
      ∀ F : boundedMeasurable S, Measurable (fun x ↦ F.1 x) ∧
        ∀ C : ℝ, 0 ≤ C → (‖F‖ ≤ C ↔ ∀ x, |F.1 x| ≤ C) := by
  constructor
  · intro f hf ⟨C, hC⟩
    have hmem : Memℓp f ∞ := by
      refine memℓp_infty ⟨C, ?_⟩
      rintro _ ⟨x, rfl⟩
      simpa [Real.norm_eq_abs] using hC x
    let F : boundedMeasurable S := ⟨⟨f, hmem⟩, by simpa [boundedMeasurable] using hf⟩
    refine ⟨F, fun x ↦ rfl, ?_⟩
    intro G hG
    apply Subtype.ext
    apply lp.ext
    funext x
    simpa [F] using hG x
  · intro F
    constructor
    · exact F.2
    · intro C hC
      constructor
      · intro h x
        have h' : ‖(F.1 : lp (fun _ : S ↦ ℝ) ∞)‖ ≤ C := by
          rw [Submodule.norm_coe F]
          exact h
        calc
          |F.1 x| = ‖F.1 x‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖(F.1 : lp (fun _ : S ↦ ℝ) ∞)‖ :=
              lp.norm_apply_le_norm (by simp) (F.1 : lp (fun _ : S ↦ ℝ) ∞) x
          _ ≤ C := h'
      · intro h
        rw [← Submodule.norm_coe F]
        refine lp.norm_le_of_forall_le hC fun x ↦ ?_
        rw [Real.norm_eq_abs]
        exact h x

end TransitionOperatorChecks

end Kallenberg.Internal.Feller
