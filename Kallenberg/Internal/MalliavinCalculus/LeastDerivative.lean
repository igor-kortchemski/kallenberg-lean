/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus

import Kallenberg.Internal.MalliavinCalculus.Closability
import Kallenberg.Internal.MalliavinCalculus.ClosedChain
import Kallenberg.Internal.MalliavinCalculus.GraphLimits
import Kallenberg.Internal.MalliavinCalculus.Mollification
import Kallenberg.Internal.MalliavinCalculus.SmoothCore
import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-! # Auxiliary results: Differentiable chain rule and leastness

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The chain rule on the closed derivative graph for a function that is differentiable with bounded
first partial derivatives. -/
private theorem chainRule_hasMalliavinDerivative {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {n : ℕ} {ξ : Fin n → Ω → ℝ} {U : Fin n → Ω → H} {f : (Fin n → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hfb : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C)
    (hξ : ∀ i, HasMalliavinDerivative ζ P p (ξ i) (U i)) :
    HasMalliavinDerivative ζ P p (fun ω ↦ f (fun i ↦ ξ i ω))
      (fun ω ↦ ∑ i, partialDeriv i f (fun j ↦ ξ j ω) • U i ω) := by
  classical
  obtain ⟨g, B, hg_cont, hg_grad, hg_dist, hg_lim, hg_grad_lim⟩ :=
    Mollification.smooth hf hfb
  obtain ⟨C, hC⟩ := hfb
  let x : Ω → (Fin n → ℝ) := fun ω i ↦ ξ i ω
  let Y : ℕ → Ω → ℝ := fun k ω ↦ g k (x ω)
  let Z : ℕ → Ω → H := fun k ω ↦ ∑ i, partialDeriv i (g k) (x ω) • U i ω
  let Y₀ : Ω → ℝ := fun ω ↦ f (x ω)
  let Z₀ : Ω → H := fun ω ↦ ∑ i, partialDeriv i f (x ω) • U i ω
  have hseq (k : ℕ) : HasMalliavinDerivative ζ P p (Y k) (Z k) :=
    hasMalliavinDerivative_chain_rule hζ hζm hp hp_top (hg_cont k)
      ⟨B, hg_grad k⟩ hξ
  have hYk_meas (k : ℕ) : AEStronglyMeasurable (Y k) P :=
    (hseq k).1.1.aestronglyMeasurable
  have hZk_meas (k : ℕ) : AEStronglyMeasurable (Z k) P :=
    (hseq k).2.1.1.aestronglyMeasurable
  have hY_tend (ω : Ω) : Tendsto (fun k ↦ Y k ω) atTop (𝓝 (Y₀ ω)) := hg_lim (x ω)
  have hZ_tend (ω : Ω) : Tendsto (fun k ↦ Z k ω) atTop (𝓝 (Z₀ ω)) := by
    apply tendsto_finsetSum
    intro i _hi
    exact (hg_grad_lim i (x ω)).smul_const (U i ω)
  have hY₀_meas : AEStronglyMeasurable Y₀ P :=
    aestronglyMeasurable_of_tendsto_ae atTop hYk_meas (Eventually.of_forall hY_tend)
  have hZ₀_meas : AEStronglyMeasurable Z₀ P :=
    aestronglyMeasurable_of_tendsto_ae atTop hZk_meas (Eventually.of_forall hZ_tend)
  let D : ℝ := |B| + |C|
  have hg_grad_le (k : ℕ) (i : Fin n) (z : Fin n → ℝ) :
      ‖partialDeriv i (g k) z‖ ≤ D :=
    (hg_grad k i z).trans
      ((le_abs_self B).trans (le_add_of_nonneg_right (abs_nonneg C)))
  have hf_grad_le (i : Fin n) (z : Fin n → ℝ) :
      ‖partialDeriv i f z‖ ≤ D :=
    (hC i z).trans
      ((le_abs_self C).trans (le_add_of_nonneg_left (abs_nonneg B)))
  have hYdiff_meas (k : ℕ) :
      AEStronglyMeasurable (fun ω ↦ Y k ω - Y₀ ω) P :=
    (hYk_meas k).sub hY₀_meas
  have hYle (k : ℕ) : ∀ᵐ ω ∂P, ‖Y k ω - Y₀ ω‖ ≤ (fun _ : Ω ↦ D) ω := by
    filter_upwards with ω
    calc
      ‖Y k ω - Y₀ ω‖ = ‖g k (x ω) - f (x ω)‖ := rfl
      _ ≤ B := hg_dist k (x ω)
      _ ≤ |B| := le_abs_self B
      _ ≤ D := le_add_of_nonneg_right (abs_nonneg C)
  have hYdiff_lim : ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ Y k ω - Y₀ ω) atTop (𝓝 ((fun _ : Ω ↦ (0 : ℝ)) ω)) :=
    Eventually.of_forall fun ω ↦ by
      simpa using (hY_tend ω).sub (tendsto_const_nhds (x := Y₀ ω))
  have hYlim : Tendsto (fun k ↦ eLpNorm (fun ω ↦ Y k ω - Y₀ ω) p P) atTop (𝓝 0) := by
    have h := GraphLimits.dominated (P := P) (p := p) hp hp_top
      (X := fun k ↦ fun ω ↦ Y k ω - Y₀ ω) (x := fun _ : Ω ↦ (0 : ℝ))
      (B := fun _ : Ω ↦ D) hYdiff_meas (memLp_const D) hYle hYdiff_lim
    refine h.congr' (Eventually.of_forall fun k ↦ ?_)
    exact eLpNorm_congr_ae (Eventually.of_forall fun ω ↦ by
      simp only [Pi.sub_apply, sub_zero])
  have hZdiff_meas (k : ℕ) :
      AEStronglyMeasurable (fun ω ↦ Z k ω - Z₀ ω) P :=
    (hZk_meas k).sub hZ₀_meas
  have hZle (k : ℕ) : ∀ᵐ ω ∂P,
      ‖Z k ω - Z₀ ω‖ ≤ (fun ω ↦ (2 * D) * ∑ i, ‖U i ω‖) ω := by
    filter_upwards with ω
    calc
      ‖Z k ω - Z₀ ω‖
          = ‖∑ i, (partialDeriv i (g k) (x ω) - partialDeriv i f (x ω)) • U i ω‖ := by
              congr 1
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro i _hi
              rw [sub_smul]
      _ ≤ ∑ i, ‖(partialDeriv i (g k) (x ω) - partialDeriv i f (x ω)) • U i ω‖ :=
              norm_sum_le _ _
      _ = ∑ i, ‖partialDeriv i (g k) (x ω) - partialDeriv i f (x ω)‖ * ‖U i ω‖ := by
              simp only [norm_smul]
      _ ≤ ∑ i, (2 * D) * ‖U i ω‖ := by
              apply Finset.sum_le_sum
              intro i _hi
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              calc
                ‖partialDeriv i (g k) (x ω) - partialDeriv i f (x ω)‖
                    ≤ ‖partialDeriv i (g k) (x ω)‖ + ‖partialDeriv i f (x ω)‖ :=
                      norm_sub_le _ _
                _ ≤ D + D := add_le_add (hg_grad_le k i (x ω)) (hf_grad_le i (x ω))
                _ = 2 * D := by ring
      _ = (2 * D) * ∑ i, ‖U i ω‖ := by rw [Finset.mul_sum]
  have hbZ : MemLp (fun ω ↦ (2 * D) * ∑ i, ‖U i ω‖) p P := by
    have hsum : MemLp (fun ω ↦ ∑ i, ‖U i ω‖) p P := by
      apply memLp_finsetSum Finset.univ
      intro i _hi
      exact (hξ i).2.1.1.norm
    exact hsum.const_mul (2 * D)
  have hZdiff_lim : ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ Z k ω - Z₀ ω) atTop (𝓝 ((fun _ : Ω ↦ (0 : H)) ω)) :=
    Eventually.of_forall fun ω ↦ by
      simpa using (hZ_tend ω).sub (tendsto_const_nhds (x := Z₀ ω))
  have hZlim : Tendsto (fun k ↦ eLpNorm (fun ω ↦ Z k ω - Z₀ ω) p P) atTop (𝓝 0) := by
    have h := GraphLimits.dominated (P := P) (p := p) hp hp_top
      (X := fun k ↦ fun ω ↦ Z k ω - Z₀ ω) (x := fun _ : Ω ↦ (0 : H))
      (B := fun ω ↦ (2 * D) * ∑ i, ‖U i ω‖) hZdiff_meas hbZ hZle hZdiff_lim
    refine h.congr' (Eventually.of_forall fun k ↦ ?_)
    exact eLpNorm_congr_ae (Eventually.of_forall fun ω ↦ by
      simp only [Pi.sub_apply, sub_zero])
  exact SmoothCore.closed hζm hp hp_top Y Z Y₀ Z₀ hseq hYlim hZlim

/-- [kallenberg2021], Theorem 21.1: the closure of the smooth-cylinder graph in `L^p` satisfies the
four requirements (closed and linear, single-valued almost surely, derivatives of the coordinates,
chain rule), and it is the least relation satisfying them. The chain rule is for differentiable
functions with bounded first partial derivatives. -/
theorem hasMalliavinDerivative_satisfiesMalliavinAxioms_and_least {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] [SeparableSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    SatisfiesMalliavinAxioms ζ P p (HasMalliavinDerivative ζ P p) ∧
      ∀ R, SatisfiesMalliavinAxioms ζ P p R →
        ∀ ξ U, HasMalliavinDerivative ζ P p ξ U → R ξ U := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hasMalliavinDerivative_ae_eq hζ hζm hp hp_top).2
    · intro ξ η U V hξU hηV hξη
      have hηV' : HasMalliavinDerivative ζ P p ξ V :=
        hasMalliavinDerivative_congr hηV hξη.symm Filter.EventuallyEq.rfl
      exact (hasMalliavinDerivative_ae_eq hζ hζm hp hp_top).1 ξ U V hξU hηV'
    · intro h
      exact hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ hp_top
        (isSmoothCylinderDerivative_coordinate ζ h)
    · intro n ξ U f hf hfb hξ
      exact chainRule_hasMalliavinDerivative hζ hζm hp hp_top hf hfb hξ
  · intro R hR ξ U hξU
    obtain ⟨hclosedR, -, hcoordR, hchainR⟩ := hR
    obtain ⟨-, -, ξs, Us, hsmooth, hξlim, hUlim⟩ := hξU
    refine hclosedR.2.2.2 ξs Us ξ U (fun n ↦ ?_) hξlim hUlim
    obtain ⟨m, h, f, hf, hfb, hξ_eq, hU_eq⟩ := hsmooth n
    have hchain := hchainR (fun i ↦ ζ (h i)) (fun i ↦ fun _ ↦ h i) f
      hf.differentiable_one hfb (fun i ↦ hcoordR (h i))
    rw [hξ_eq, hU_eq]
    simpa using hchain

end

end Kallenberg.Internal.MalliavinCalculus
