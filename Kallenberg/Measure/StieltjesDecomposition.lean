/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Supplements

/-! # Decomposition of a nondecreasing function

[kallenberg2021], 2.15.

Theorem 2.15 without the normalization `F 0 = 0` of
`Kallenberg.stieltjes_decomposition_iff_deriv_eq`. -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

/-- [kallenberg2021], Theorem 2.15, for an arbitrary right-continuous nondecreasing `F`. With
`Fa` the integral function of the density `f` based at `0`, `F` decomposes as `Fa` plus a
right-continuous nondecreasing function whose Stieltjes measure is singular with respect to
Lebesgue measure if and only if `F' = f` a.e. -/
theorem StieltjesFunction.exists_eq_integral_add_singular_iff_deriv_ae_eq
    (F : StieltjesFunction ℝ) (f : ℝ → ℝ≥0)
    (hf : LocallyIntegrable (fun x => (f x : ℝ)) volume) :
    let Fa : ℝ → ℝ := fun x => if 0 ≤ x then ∫ t in Set.Ioc 0 x, (f t : ℝ)
      else -(∫ t in Set.Ioc x 0, (f t : ℝ))
    (∃ Fs : StieltjesFunction ℝ, Fs.measure ⟂ₘ volume ∧ ∀ x, F x = Fa x + Fs x) ↔
      ∀ᵐ x ∂volume, deriv F x = (f x : ℝ) := by
  intro Fa
  let G : StieltjesFunction ℝ := F + StieltjesFunction.const ℝ (-F 0)
  have hG0 : G 0 = 0 := by simp [G]
  have hGd : ∀ x, deriv G x = deriv F x := fun x => by
    change deriv (fun y => F y + -F 0) x = deriv F x
    exact deriv_add_const _
  have key := Kallenberg.stieltjes_decomposition_iff_deriv_eq G hG0 f hf
  simp only [hGd] at key
  rw [← key]
  have hFa0 : Fa 0 = 0 := by simp [Fa]
  constructor
  · rintro ⟨Fs, hs, h⟩
    refine ⟨Fs + StieltjesFunction.const ℝ (-F 0), ?_, ?_, ?_⟩
    · have := h 0
      simp only [hFa0, zero_add] at this
      simp [this]
    · rw [StieltjesFunction.measure_add, StieltjesFunction.measure_const, add_zero]
      exact hs
    · intro x
      simp only [G, StieltjesFunction.add_apply, StieltjesFunction.const_apply, h x]
      ring
  · rintro ⟨Fs, -, hs, h⟩
    refine ⟨Fs + StieltjesFunction.const ℝ (F 0), ?_, fun x => ?_⟩
    · rw [StieltjesFunction.measure_add, StieltjesFunction.measure_const, add_zero]
      exact hs
    · have hx := h x
      simp only [G, StieltjesFunction.add_apply, StieltjesFunction.const_apply] at hx ⊢
      linarith
