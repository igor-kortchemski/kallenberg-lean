/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.WienerChaos.KernelContraction
public import Kallenberg.WienerChaos.TensorKernels
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-! # Contraction of kernels, Hermite polynomials and Wick products

[kallenberg2021], 14.21 to 14.25. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal TensorProduct

universe u v w

namespace InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section LpTensorBridge

variable {S : Type u} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]

/-- On `L²(μ)`, contraction in the last tensor factor is integration of the last variable against
`g`. The Bochner integral on the right is meaningful for almost every initial tuple by Fubini's
theorem. -/
theorem hilbertTensorPowerLinearIsometryEquivLp_tensorContract (n : ℕ)
    (f : HilbertTensorPower (H := Lp ℝ 2 μ) (n + 1)) (g : Lp ℝ 2 μ) :
    hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (tensorContract n g f) =ᵐ[
      Measure.pi (fun _ : Fin n ↦ μ)] fun x ↦
        ∫ s, hilbertTensorPowerLinearIsometryEquivLp (μ := μ) (n + 1) f
          (Fin.snoc x s) * g s ∂μ := by
  exact Kallenberg.Internal.WienerChaos.hilbertTensorPowerLinearIsometryEquivLp_tensorContract n f g

end LpTensorBridge

end InnerProductSpace

namespace Polynomial

/-- The monic probabilists' Hermite polynomial with real coefficients. -/
noncomputable def hermiteReal (n : ℕ) : Polynomial ℝ :=
  (hermite n).map (Int.castRingHom ℝ)

end Polynomial

namespace ProbabilityTheory

open InnerProductSpace

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Wick product of a finite tuple of coordinates, expanded over partial pairings represented by
involutions. -/
noncomputable def wickProduct (ζ : H → Ω → ℝ) {n : ℕ} (h : Fin n → H) (ω : Ω) : ℝ := by
  classical
  exact ∑ p : Equiv.Perm (Fin n),
    if p * p = 1 then
      ∏ i : Fin n,
        (if p i = i then ζ (h i) ω
         else if i < p i then -inner ℝ (h i) (h (p i))
         else 1)
    else 0

/-- Check of `wickProduct`: the empty Wick product is one. -/
@[simp] theorem wickProduct_empty (ζ : H → Ω → ℝ) (ω : Ω) :
    wickProduct ζ (Fin.elim0 : Fin 0 → H) ω = 1 := by
  classical
  simp [wickProduct]

/-- Check of `wickProduct`: a singleton Wick product is the corresponding coordinate. -/
@[simp] theorem wickProduct_singleton (ζ : H → Ω → ℝ) (h : Fin 1 → H) (ω : Ω) :
    wickProduct ζ h ω = ζ (h 0) ω := by
  classical
  simp [wickProduct]

/-- Check of `wickProduct`: the second Wick product subtracts the covariance. -/
theorem wickProduct_pair (ζ : H → Ω → ℝ) (h : Fin 2 → H) (ω : Ω) :
    wickProduct ζ h ω = ζ (h 0) ω * ζ (h 1) ω - inner ℝ (h 0) (h 1) := by
  classical
  have hperms : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  simp [wickProduct, hperms, hne, Fin.prod_univ_two, sub_eq_add_neg]

end ProbabilityTheory
