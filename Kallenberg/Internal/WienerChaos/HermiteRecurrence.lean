/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-! # Auxiliary results: Derivative and monic recurrence

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

namespace Kallenberg.Internal.WienerChaos

private theorem derivative_hermite_succ (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      Polynomial.C (↑(n + 1) : ℤ) * Polynomial.hermite n := by
  induction n with
  | zero => simp [Polynomial.hermite_zero]
  | succ n ih =>
      rw [Polynomial.hermite_succ (n + 1), Polynomial.derivative_sub,
        Polynomial.derivative_mul, Polynomial.derivative_X, ih]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, one_mul]
      calc
        _ = Polynomial.hermite (n + 1) +
            Polynomial.C (↑(n + 1) : ℤ) *
              (Polynomial.X * Polynomial.hermite n -
                Polynomial.derivative (Polynomial.hermite n)) := by ring
        _ = Polynomial.hermite (n + 1) +
            Polynomial.C (↑(n + 1) : ℤ) * Polynomial.hermite (n + 1) := by
          rw [← Polynomial.hermite_succ n]
        _ = _ := by
          push_cast
          simp only [map_add, map_one]
          ring

private theorem hermite_succ_sub_natCast (n : ℕ) :
    Polynomial.hermite (n + 1) =
      Polynomial.X * Polynomial.hermite n -
        Polynomial.C (n : ℤ) * Polynomial.hermite (n - 1) := by
  cases n with
  | zero => simp [Polynomial.hermite_zero]
  | succ n =>
      rw [Polynomial.hermite_succ (n + 1), derivative_hermite_succ n]
      simp only [Nat.succ_sub_one]

/-- The three-term recurrence for monic probabilists' Hermite polynomials. At order zero, the final
term vanishes. -/
theorem hermiteReal_succ (n : ℕ) (x : ℝ) :
    (Polynomial.hermiteReal (n + 1)).eval x =
      x * (Polynomial.hermiteReal n).eval x - n * (Polynomial.hermiteReal (n - 1)).eval x := by
  simp only [Polynomial.hermiteReal, hermite_succ_sub_natCast, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X, map_natCast, Polynomial.map_natCast,
    Polynomial.eval_natCast]

/-- The first four monic probabilists' Hermite polynomials. -/
theorem hermiteReal_eval_zero_one_two_three (x : ℝ) :
    (Polynomial.hermiteReal 0).eval x = 1 ∧
      (Polynomial.hermiteReal 1).eval x = x ∧
      (Polynomial.hermiteReal 2).eval x = x ^ 2 - 1 ∧
      (Polynomial.hermiteReal 3).eval x = x ^ 3 - 3 * x := by
  have h0 : (Polynomial.hermiteReal 0).eval x = 1 := by
    simp [Polynomial.hermiteReal, Polynomial.hermite_zero]
  have h1 : (Polynomial.hermiteReal 1).eval x = x := by
    simp [Polynomial.hermiteReal]
  have h2 : (Polynomial.hermiteReal 2).eval x = x ^ 2 - 1 := by
    have h := hermiteReal_succ 1 x
    rw [h1, h0] at h
    norm_num at h
    calc
      _ = x * x - 1 := h
      _ = _ := by ring
  have h3 : (Polynomial.hermiteReal 3).eval x = x ^ 3 - 3 * x := by
    have h := hermiteReal_succ 2 x
    rw [h2, h1] at h
    norm_num at h
    calc
      _ = x * (x ^ 2 - 1) - 2 * x := h
      _ = _ := by ring
  exact ⟨h0, h1, h2, h3⟩

end Kallenberg.Internal.WienerChaos
