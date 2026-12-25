/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Additive functionals on nonnegative functions with compact support

An additive functional with values in `[0, ∞)` is linear over the nonnegative reals. Theorem 2.25
and Lemma 2.27 of [kallenberg2021] use this. -/

public section

open scoped NNReal CompactlySupported

namespace NNRealRMK

/-- An additive `ℝ≥0`-valued functional on compactly supported nonnegative
continuous functions is `ℝ≥0`-linear. Monotonicity follows from additivity; rational scalar
multiplication and rational approximation then give homogeneity. -/
theorem exists_linearMap_of_additive {X : Type*} [TopologicalSpace X]
    (Λ : C_c(X, ℝ≥0) → ℝ≥0) (hΛ : ∀ f g, Λ (f + g) = Λ f + Λ g) :
    ∃ L : C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0, ∀ f, L f = Λ f := by
  let A : C_c(X, ℝ≥0) →+ ℝ≥0 :=
    { toFun := Λ
      map_zero' := by
        apply add_left_cancel (a := Λ 0)
        simpa using (hΛ 0 0).symm
      map_add' := hΛ }
  have hmono : Monotone Λ := by
    intro f g hfg
    obtain ⟨h, rfl⟩ := CompactlySupportedContinuousMap.exists_add_of_le hfg
    rw [hΛ]
    exact le_add_right le_rfl
  have hrat (q : ℚ≥0) (f : C_c(X, ℝ≥0)) : Λ ((q : ℝ≥0) • f) = (q : ℝ≥0) • Λ f :=
    map_nnratCast_smul A ℝ≥0 ℝ≥0 q f
  have hsmul (c : ℝ≥0) (f : C_c(X, ℝ≥0)) : Λ (c • f) = c • Λ f := by
    apply le_antisymm
    · by_contra hnot
      have hlt : c • Λ f < Λ (c • f) := lt_of_not_ge hnot
      by_cases hf0 : Λ f = 0
      · obtain ⟨q, hcq, _⟩ := exists_rat_btwn (show (c : ℝ) < c + 1 by linarith)
        have hq0 : 0 ≤ q := Rat.cast_nonneg.1 (c.2.trans hcq.le)
        let r : ℚ≥0 := ⟨q, hq0⟩
        have hcr : c ≤ (r : ℝ≥0) := by exact_mod_cast hcq.le
        have hle : Λ (c • f) ≤ (r : ℝ≥0) • Λ f := by
          calc
            Λ (c • f) ≤ Λ ((r : ℝ≥0) • f) := hmono (by
            intro x
            exact smul_le_smul_of_nonneg_right hcr zero_le)
            _ = (r : ℝ≥0) • Λ f := hrat r f
        have hle0 : Λ (c • f) ≤ 0 := by simpa [hf0] using hle
        exact (not_lt_of_ge hle0) (by simpa [hf0] using hlt)
      · have hpos : (0 : ℝ) < (Λ f : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hf0)
        have hdiv : (c : ℝ) < (Λ (c • f) : ℝ) / (Λ f : ℝ) := by
          apply (lt_div_iff₀ hpos).mpr
          exact_mod_cast hlt
        obtain ⟨q, hcq, hq⟩ := exists_rat_btwn hdiv
        have hq0 : 0 ≤ q := Rat.cast_nonneg.1 (c.2.trans hcq.le)
        let r : ℚ≥0 := ⟨q, hq0⟩
        have hcr : c ≤ (r : ℝ≥0) := by exact_mod_cast hcq.le
        have hle : Λ (c • f) ≤ (r : ℝ≥0) • Λ f := by
          calc
            Λ (c • f) ≤ Λ ((r : ℝ≥0) • f) := hmono (by
            intro x
            exact smul_le_smul_of_nonneg_right hcr zero_le)
            _ = (r : ℝ≥0) • Λ f := hrat r f
        have hrlt : (r : ℝ≥0) • Λ f < Λ (c • f) := by
          apply NNReal.coe_lt_coe.mp
          change (q : ℝ) * (Λ f : ℝ) < (Λ (c • f) : ℝ)
          exact (lt_div_iff₀ hpos).mp hq
        exact (not_lt_of_ge hle) hrlt
    · by_cases hf0 : Λ f = 0
      · simp [hf0]
      · by_contra hnot
        have hlt : Λ (c • f) < c • Λ f := lt_of_not_ge hnot
        have hpos : (0 : ℝ) < (Λ f : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hf0)
        have hdiv : (Λ (c • f) : ℝ) / (Λ f : ℝ) < (c : ℝ) := by
          apply (div_lt_iff₀ hpos).mpr
          exact_mod_cast hlt
        obtain ⟨q, hq, hqc⟩ := exists_rat_btwn hdiv
        have hq0 : 0 ≤ q := Rat.cast_nonneg.1 ((div_nonneg (Λ (c • f)).2 hpos.le).trans hq.le)
        let r : ℚ≥0 := ⟨q, hq0⟩
        have hrc : (r : ℝ≥0) ≤ c := by exact_mod_cast hqc.le
        have hle : (r : ℝ≥0) • Λ f ≤ Λ (c • f) := by
          calc
            (r : ℝ≥0) • Λ f = Λ ((r : ℝ≥0) • f) := (hrat r f).symm
            _ ≤ Λ (c • f) := hmono (by
            intro x
            exact smul_le_smul_of_nonneg_right hrc zero_le)
        have hrlt : Λ (c • f) < (r : ℝ≥0) • Λ f := by
          apply NNReal.coe_lt_coe.mp
          change (Λ (c • f) : ℝ) < (q : ℝ) * (Λ f : ℝ)
          exact (div_lt_iff₀ hpos).mp hq
        exact (not_lt_of_ge hle) hrlt
  refine ⟨{ toFun := Λ, map_add' := hΛ, map_smul' := hsmul }, fun _ => rfl⟩

end NNRealRMK
