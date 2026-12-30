/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Kallenberg.Internal.WienerChaos.HermiteRecurrence

/-! # Auxiliary results: Unit and rescaled repeated tensors

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal TensorProduct

universe u w

namespace Kallenberg.Internal.WienerChaos

namespace HermitePowers

variable {Ω : Type w} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Wick product of a tuple with a new first entry, specialized to a constant tuple, satisfies
the two-step Hermite recurrence. -/
private theorem wickProduct_const_step (ζ : H → Ω → ℝ) (h : H) (n : ℕ) (ω : Ω) :
    wickProduct ζ (fun _ : Fin (n + 2) ↦ h) ω =
      ζ h ω * wickProduct ζ (fun _ : Fin (n + 1) ↦ h) ω -
        ((n + 1 : ℕ) : ℝ) * inner ℝ h h * wickProduct ζ (fun _ : Fin n ↦ h) ω := by
  have hcons : Fin.cons h (fun _ : Fin (n + 1) ↦ h) = fun _ : Fin (n + 2) ↦ h := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  have hsum : (∑ i : Fin (n + 1), inner ℝ h ((fun _ : Fin (n + 1) ↦ h) i) *
      wickProduct ζ ((fun _ : Fin (n + 1) ↦ h) ∘ i.succAbove) ω) =
      ((n + 1 : ℕ) : ℝ) * inner ℝ h h * wickProduct ζ (fun _ : Fin n ↦ h) ω := by
    have hterm : ∀ i : Fin (n + 1),
        inner ℝ h ((fun _ : Fin (n + 1) ↦ h) i) *
          wickProduct ζ ((fun _ : Fin (n + 1) ↦ h) ∘ i.succAbove) ω =
        inner ℝ h h * wickProduct ζ (fun _ : Fin n ↦ h) ω := fun _ ↦ rfl
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  conv_lhs => rw [← hcons]
  rw [WickSplit.cons ζ h (fun _ : Fin (n + 1) ↦ h) ω, hsum]

/-- The Wick product of a constant tuple of a unit vector is the monic probabilists' Hermite
polynomial evaluated at the corresponding coordinate. -/
theorem unit_wick (ζ : H → Ω → ℝ) (n : ℕ) {h : H} (hh : ‖h‖ = 1) (ω : Ω) :
    wickProduct ζ (fun _ : Fin n ↦ h) ω = (Polynomial.hermiteReal n).eval (ζ h ω) := by
  have hinner : inner ℝ h h = 1 := by
    rw [real_inner_self_eq_norm_sq, hh, one_pow]
  obtain ⟨h0, h1, -, -⟩ := hermiteReal_eval_zero_one_two_three (ζ h ω)
  induction n using Nat.twoStepInduction with
  | zero =>
      have hconst : (fun _ : Fin 0 ↦ h) = (Fin.elim0 : Fin 0 → H) := by
        funext i
        exact i.elim0
      rw [hconst, wickProduct_empty, h0]
  | one =>
      rw [wickProduct_singleton]
      simpa using h1.symm
  | more n ihn ihn1 =>
      rw [wickProduct_const_step ζ h n ω, ihn1, ihn, hermiteReal_succ (n + 1) (ζ h ω)]
      simp only [hinner, mul_one, Nat.succ_sub_one]

end HermitePowers

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Tensoring on the right unfolds to tensoring by the new factor in the completion. -/
private theorem tensorRight_apply (n : ℕ) (g : H) (x : HilbertTensorPower H n) :
    tensorRight n g x =
      ((x ⊗ₜ[ℝ] g : HilbertTensorPower H n ⊗[ℝ] H) :
        UniformSpace.Completion (HilbertTensorPower H n ⊗[ℝ] H)) := rfl

/-- `tensorRight` is homogeneous in the vector it tensors on the right. -/
private theorem tensorRight_smul (n : ℕ) (c : ℝ) (u : H) :
    tensorRight n (c • u) = c • tensorRight n u := by
  ext x
  change tensorRight n (c • u) x = c • tensorRight n u x
  rw [tensorRight_apply, tensorRight_apply, TensorProduct.tmul_smul,
    UniformSpace.Completion.coe_smul]
  rfl

/-- `constantTensor` is homogeneous in its vector with degree equal to the tensor order. -/
private theorem constantTensor_smul (c : ℝ) (u : H) (n : ℕ) :
    constantTensor (c • u) n = c ^ n • constantTensor u n := by
  induction n with
  | zero =>
      rw [pow_zero, one_smul]
      simp only [constantTensor]
      congr 1
      funext i
      exact i.elim0
  | succ n ih =>
      have hsucc : ∀ (g : H), constantTensor g (n + 1) =
          tensorRight n g (constantTensor g n) := fun _ ↦ rfl
      rw [hsucc (c • u), ih, map_smul, tensorRight_smul]
      change c ^ n • (c • tensorRight n u (constantTensor u n)) = _
      rw [smul_smul, ← pow_succ, ← hsucc u]

/-- [kallenberg2021], Theorem 14.25, equivalent normalization (16): for a nonzero vector, its
repeated-tensor integral is a norm power times a Hermite polynomial of its normalized coordinate. -/
theorem multipleWienerItoIntegral_constantTensor_hermiteReal
    {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (n : ℕ) {h : H} (hh : h ≠ 0) :
    hζ.multipleWienerItoIntegral n (constantTensor h n) =ᵐ[P] fun ω ↦
      ‖h‖ ^ n * (Polynomial.hermiteReal n).eval (ζ ((‖h‖⁻¹ : ℝ) • h) ω) := by
  let u : H := (‖h‖⁻¹ : ℝ) • h
  have hnorm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
  have hh_eq : h = ‖h‖ • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  have hct : constantTensor h n = ‖h‖ ^ n • constantTensor u n := by
    conv_lhs => rw [hh_eq]
    exact constantTensor_smul ‖h‖ u n
  have hwick : hζ.multipleWienerItoIntegral n (constantTensor u n) =ᵐ[P]
      fun ω ↦ (Polynomial.hermiteReal n).eval (ζ u ω) := by
    have hpure : constantTensor u n = pureTensor (fun _ : Fin n ↦ u) := rfl
    rw [hpure]
    filter_upwards [hζ.multipleWienerItoIntegral_pureTensor_wickProduct n (fun _ : Fin n ↦ u)]
      with ω hω
    rw [hω]
    exact HermitePowers.unit_wick ζ n hu ω
  rw [hct, map_smul]
  filter_upwards [Lp.coeFn_smul (‖h‖ ^ n) (hζ.multipleWienerItoIntegral n (constantTensor u n)),
    hwick] with ω hsmul hw
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hw]

end Kallenberg.Internal.WienerChaos
