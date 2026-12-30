/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.ErgodicTheory.PointwiseErgodicTheorem
public import Kallenberg.Internal.ErgodicTheory.HarrisLebesgue
public import Kallenberg.Internal.ErgodicTheory.CadlagPathShift
public import Kallenberg.Internal.ErgodicTheory.ConditionalTotalVariationLimits
public import Kallenberg.Internal.ErgodicTheory.HarrisRecurrenceErgodicity
public import Kallenberg.Internal.JumpProcess.Points

/-! # Auxiliary results: averages along the paths in the positive-recurrent case

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.RecurrentLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Translation and bounds for integrals over intervals of `ℝ≥0` -/

/-- Translation of a Bochner integral over `(0, t]` in `ℝ≥0` by `u`. -/
private lemma setIntegral_Ioc_add_right_eq (g : ℝ≥0 → ℝ) (u t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g (s + u) ∂lebesgueNNReal = ∫ s in Set.Ioc u (u + t), g s ∂lebesgueNNReal := by
  rw [Kallenberg.Internal.BrownianCalculus.setIntegral_Ioc_lebesgueNNReal_eq (g := fun s ↦ g (s + u)) zero_le,
    Kallenberg.Internal.BrownianCalculus.setIntegral_Ioc_lebesgueNNReal_eq (g := g) (le_self_add)]
  calc ∫ x in (0 : ℝ)..(t : ℝ), g (x.toNNReal + u)
      = ∫ x in (0 : ℝ)..(t : ℝ), (fun r : ℝ ↦ g r.toNNReal) (x + u) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        have hx' : x ∈ Set.Icc (0 : ℝ) (t : ℝ) := by
          rwa [Set.uIcc_of_le (by exact_mod_cast (zero_le : (0 : ℝ≥0) ≤ t))] at hx
        have hx0 : (0 : ℝ) ≤ x := hx'.1
        change g (x.toNNReal + u) = g ((x + (u : ℝ)).toNNReal)
        rw [Real.toNNReal_add hx0 u.coe_nonneg, Real.toNNReal_coe]
    _ = ∫ x in (0 : ℝ) + (u : ℝ)..(t : ℝ) + (u : ℝ), (fun r : ℝ ↦ g r.toNNReal) x :=
        intervalIntegral.integral_comp_add_right (f := fun r : ℝ ↦ g r.toNNReal) (u : ℝ)
    _ = ∫ x in (u : ℝ)..((u + t : ℝ≥0) : ℝ), (fun r : ℝ ↦ g r.toNNReal) x := by
        rw [zero_add, add_comm (t : ℝ) (u : ℝ), ← NNReal.coe_add]

/-- A measurable function bounded by `C` is integrable on any interval `(a, b]` of `ℝ≥0`. -/
private lemma integrableOn_Ioc_of_bound {g : ℝ≥0 → ℝ} {C : ℝ} (hg_meas : Measurable g)
    (hg : ∀ s, |g s| ≤ C) (a b : ℝ≥0) :
    IntegrableOn g (Set.Ioc a b) lebesgueNNReal := by
  refine IntegrableOn.of_bound ?_ hg_meas.aestronglyMeasurable C (Eventually.of_forall fun s ↦ ?_)
  · rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_lt_top
  · rw [Real.norm_eq_abs]
    exact hg s

/-- A function bounded by `C` has an integral over `(a, b]` of absolute value at most `(b - a) C`.
-/
private lemma abs_setIntegral_Ioc_le {g : ℝ≥0 → ℝ} {C : ℝ} (hg : ∀ s, |g s| ≤ C) {a b : ℝ≥0} :
    |∫ s in Set.Ioc a b, g s ∂lebesgueNNReal| ≤ ((b - a : ℝ≥0) : ℝ) * C := by
  have hlt : lebesgueNNReal (Set.Ioc a b) < ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_lt_top
  have h := norm_setIntegral_le_of_norm_le_const hlt fun s _ ↦ (Real.norm_eq_abs (g s)).trans_le (hg s)
  rwa [Real.norm_eq_abs, measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ← ENNReal.coe_sub, ENNReal.coe_toReal,
    mul_comm] at h

/-- Splitting an integral over `(0, u + t]`: the integral over `(0, u]` plus the translated integral
over `(0, t]`. -/
private lemma setIntegral_Ioc_zero_add_eq {g : ℝ≥0 → ℝ} {C : ℝ} (hg_meas : Measurable g)
    (hg : ∀ s, |g s| ≤ C) (u t : ℝ≥0) :
    ∫ s in Set.Ioc 0 (u + t), g s ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 u, g s ∂lebesgueNNReal +
        ∫ s in Set.Ioc 0 t, g (s + u) ∂lebesgueNNReal := by
  have hsplit : Set.Ioc 0 (u + t) = Set.Ioc 0 u ∪ Set.Ioc u (u + t) :=
    (Set.Ioc_union_Ioc_eq_Ioc zero_le le_self_add).symm
  rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (integrableOn_Ioc_of_bound hg_meas hg 0 u)
    (integrableOn_Ioc_of_bound hg_meas hg u (u + t))]
  rw [← setIntegral_Ioc_add_right_eq g u t]

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S]

/-! ### Comparison of averages at shifted times and at the floor -/

/-- Translation of the integral of a bounded function along the shifts of a path: subtracting the
integrals over `(0, n]` gives the integral over `(0, u]` of the shifted and unshifted functions, so
the difference is at most `2 u C`. -/
private lemma abs_setIntegral_Ioc_shift_comp_sub_le {f : CadlagPath S → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ ω, |f ω| ≤ C) (ω : CadlagPath S) (u n : ℝ≥0) :
    |∫ s in Set.Ioc 0 n, f (ω.shift (s + u)) ∂lebesgueNNReal -
      ∫ s in Set.Ioc 0 n, f (ω.shift s) ∂lebesgueNNReal| ≤ 2 * (u : ℝ) * C := by
  have hshiftcurve : Measurable fun s : ℝ≥0 ↦ ω.shift s :=
    (measurable_eval_and_shift_cadlagPath (S := S)).2.1.comp (measurable_id.prodMk measurable_const)
  let g : ℝ≥0 → ℝ := fun s ↦ f (ω.shift s)
  have hg_meas : Measurable g := hf.comp hshiftcurve
  have hg : ∀ s, |g s| ≤ C := fun s ↦ hC (ω.shift s)
  have h1 := setIntegral_Ioc_zero_add_eq hg_meas hg u n
  have h2 := setIntegral_Ioc_zero_add_eq hg_meas hg n u
  rw [add_comm u n] at h1
  have hsub : ∫ s in Set.Ioc 0 n, g (s + u) ∂lebesgueNNReal -
      ∫ s in Set.Ioc 0 n, g s ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 u, g (s + n) ∂lebesgueNNReal -
      ∫ s in Set.Ioc 0 u, g s ∂lebesgueNNReal := by
    linarith
  have hA := abs_setIntegral_Ioc_le (a := 0) (b := u) hg
  have hB := abs_setIntegral_Ioc_le (a := 0) (b := u) (fun s ↦ hg (s + n))
  calc |∫ s in Set.Ioc 0 n, f (ω.shift (s + u)) ∂lebesgueNNReal -
        ∫ s in Set.Ioc 0 n, f (ω.shift s) ∂lebesgueNNReal|
      = |∫ s in Set.Ioc 0 n, g (s + u) ∂lebesgueNNReal -
          ∫ s in Set.Ioc 0 n, g s ∂lebesgueNNReal| := rfl
    _ = |∫ s in Set.Ioc 0 u, g (s + n) ∂lebesgueNNReal -
          ∫ s in Set.Ioc 0 u, g s ∂lebesgueNNReal| := by rw [hsub]
    _ ≤ |∫ s in Set.Ioc 0 u, g (s + n) ∂lebesgueNNReal| +
          |∫ s in Set.Ioc 0 u, g s ∂lebesgueNNReal| := by
        simpa using abs_sub_le (∫ s in Set.Ioc 0 u, g (s + n) ∂lebesgueNNReal) 0
          (∫ s in Set.Ioc 0 u, g s ∂lebesgueNNReal)
    _ ≤ ((u - 0 : ℝ≥0) : ℝ) * C + ((u - 0 : ℝ≥0) : ℝ) * C := by
        have := add_le_add hB hA
        simpa using this
    _ = 2 * (u : ℝ) * C := by
        rw [tsub_zero]
        ring

/-- For a bounded function along the shifts of a path, the time averages at `n` starting from
`θ_u ω` and from `ω` differ by at most `2 u C / n`. -/
private lemma abs_average_sub_average_shift_le {f : CadlagPath S → ℝ} {C : ℝ} (hf : Measurable f)
    (hC : ∀ ω, |f ω| ≤ C) (ω : CadlagPath S) (u : ℝ≥0) (n : ℕ) :
    |((n : ℝ)⁻¹ * ∫ s in Set.Ioc 0 (n : ℝ≥0), f ((ω.shift u).shift s) ∂lebesgueNNReal) -
      ((n : ℝ)⁻¹ * ∫ s in Set.Ioc 0 (n : ℝ≥0), f (ω.shift s) ∂lebesgueNNReal)| ≤
      2 * (u : ℝ) * C / (n : ℝ) := by
  have hshift : ∀ s : ℝ≥0, (ω.shift u).shift s = ω.shift (s + u) := fun s ↦ shift_shift_cadlagPath ω u s
  simp only [hshift]
  rw [← mul_sub, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg n)]
  have hI := abs_setIntegral_Ioc_shift_comp_sub_le hf hC ω u (n : ℝ≥0)
  calc (n : ℝ)⁻¹ * |∫ s in Set.Ioc 0 (n : ℝ≥0), f (ω.shift (s + u)) ∂lebesgueNNReal -
        ∫ s in Set.Ioc 0 (n : ℝ≥0), f (ω.shift s) ∂lebesgueNNReal|
      ≤ (n : ℝ)⁻¹ * (2 * (u : ℝ) * C) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = 2 * (u : ℝ) * C / (n : ℝ) := by
        rw [div_eq_mul_inv]
        ring

/-- Interpolation from integer times to real times: for `t ≥ 1`, the average over `(0, t]` and the
average over `(0, ⌊t⌋]` differ by at most `2 C / ⌊t⌋`. -/
private lemma abs_average_sub_nat_floor_le {f : CadlagPath S → ℝ} {C : ℝ} (hf : Measurable f)
    (hC : ∀ ω, |f ω| ≤ C) (ω : CadlagPath S) {t : ℝ≥0} (ht : 1 ≤ t) :
    |(t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (ω.shift s) ∂lebesgueNNReal -
      ((⌊t⌋₊ : ℕ) : ℝ)⁻¹ * ∫ s in Set.Ioc 0 (⌊t⌋₊ : ℝ≥0), f (ω.shift s) ∂lebesgueNNReal| ≤
      2 * C / (⌊t⌋₊ : ℝ) := by
  have hshiftcurve : Measurable fun s : ℝ≥0 ↦ ω.shift s :=
    (measurable_eval_and_shift_cadlagPath (S := S)).2.1.comp (measurable_id.prodMk measurable_const)
  let g : ℝ≥0 → ℝ := fun s ↦ f (ω.shift s)
  have hg_meas : Measurable g := hf.comp hshiftcurve
  have hg : ∀ s, |g s| ≤ C := fun s ↦ hC (ω.shift s)
  have hC0 : 0 ≤ C := (abs_nonneg (g 0)).trans (hg 0)
  set n : ℕ := ⌊t⌋₊ with hn_def
  have hn1 : 1 ≤ n := by
    rw [hn_def]
    exact Nat.le_floor (by exact_mod_cast ht)
  have hnt : (n : ℝ≥0) ≤ t := by
    rw [hn_def]
    exact Nat.floor_le zero_le
  have htn : t < (n : ℝ≥0) + 1 := by
    rw [hn_def]
    exact Nat.lt_floor_add_one t
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnt' : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast hnt
  have htpos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le hnpos hnt'
  change |(t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal -
      (n : ℝ)⁻¹ * ∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal| ≤ 2 * C / (n : ℝ)
  have hdecomp : ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal +
        ∫ s in Set.Ioc 0 (t - (n : ℝ≥0)), g (s + (n : ℝ≥0)) ∂lebesgueNNReal := by
    have h := setIntegral_Ioc_zero_add_eq hg_meas hg (n : ℝ≥0) (t - (n : ℝ≥0))
    have hsum : (n : ℝ≥0) + (t - (n : ℝ≥0)) = t := add_tsub_cancel_of_le hnt
    rwa [hsum] at h
  have hBt_sub : ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal -
      ∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 (t - (n : ℝ≥0)), g (s + (n : ℝ≥0)) ∂lebesgueNNReal := by
    rw [hdecomp]; ring
  have hBbound : |∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal| ≤ (n : ℝ) * C := by
    have := abs_setIntegral_Ioc_le (a := 0) (b := (n : ℝ≥0)) hg
    simpa using this
  have hDbound : |∫ s in Set.Ioc 0 (t - (n : ℝ≥0)), g (s + (n : ℝ≥0)) ∂lebesgueNNReal| ≤
      ((t - (n : ℝ≥0) : ℝ≥0) : ℝ) * C := by
    have h := abs_setIntegral_Ioc_le (a := 0) (b := t - (n : ℝ≥0))
      (fun s ↦ hg (s + (n : ℝ≥0)))
    simpa using h
  have hcoef : |(t : ℝ)⁻¹ - (n : ℝ)⁻¹| = (n : ℝ)⁻¹ - (t : ℝ)⁻¹ := by
    rw [abs_of_nonpos]
    · ring
    · have := inv_anti₀ hnpos hnt'
      linarith
  have htn_coe : ((t - (n : ℝ≥0) : ℝ≥0) : ℝ) = (t : ℝ) - (n : ℝ) := by
    rw [NNReal.coe_sub hnt]
    norm_cast
  have hmain : |(t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal -
      (n : ℝ)⁻¹ * ∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal| ≤
      2 * ((t : ℝ) - (n : ℝ)) * (t : ℝ)⁻¹ * C := by
    calc |(t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal -
          (n : ℝ)⁻¹ * ∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal|
        = |((t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal -
            (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal) +
            ((t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal -
            (n : ℝ)⁻¹ * ∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal)| := by ring_nf
      _ ≤ |(t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal -
            (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal| +
          |(t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal -
            (n : ℝ)⁻¹ * ∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal| := abs_add_le _ _
      _ = (t : ℝ)⁻¹ * |∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal -
            ∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal| +
          |(t : ℝ)⁻¹ - (n : ℝ)⁻¹| * |∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal| := by
            rw [← mul_sub, abs_mul, abs_inv, abs_of_pos htpos, ← sub_mul, abs_mul]
      _ = (t : ℝ)⁻¹ * |∫ s in Set.Ioc 0 (t - (n : ℝ≥0)), g (s + (n : ℝ≥0)) ∂lebesgueNNReal| +
          ((n : ℝ)⁻¹ - (t : ℝ)⁻¹) * |∫ s in Set.Ioc 0 (n : ℝ≥0), g s ∂lebesgueNNReal| := by
            rw [hcoef, hBt_sub]
      _ ≤ (t : ℝ)⁻¹ * (((t : ℝ) - (n : ℝ)) * C) +
          ((n : ℝ)⁻¹ - (t : ℝ)⁻¹) * ((n : ℝ) * C) := by
            have h1 : (0 : ℝ) ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr htpos.le
            have h2 : (0 : ℝ) ≤ (n : ℝ)⁻¹ - (t : ℝ)⁻¹ := by
              have := inv_anti₀ hnpos hnt'
              linarith
            exact add_le_add
              (mul_le_mul_of_nonneg_left (by rw [← htn_coe]; exact hDbound) h1)
              (mul_le_mul_of_nonneg_left hBbound h2)
      _ = 2 * ((t : ℝ) - (n : ℝ)) * (t : ℝ)⁻¹ * C := by
            have htn0 : (t : ℝ) ≠ 0 := ne_of_gt htpos
            have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnpos
            field_simp
            ring
  have hsub_lt_one : (t : ℝ) - (n : ℝ) < 1 := by
    have h : (t : ℝ) < (n : ℝ) + 1 := by exact_mod_cast htn
    linarith
  have hfin : 2 * ((t : ℝ) - (n : ℝ)) * (t : ℝ)⁻¹ * C ≤ 2 * C / (n : ℝ) := by
    have h1 : 2 * ((t : ℝ) - (n : ℝ)) * (t : ℝ)⁻¹ * C ≤ 2 * 1 * (t : ℝ)⁻¹ * C := by
      calc 2 * ((t : ℝ) - (n : ℝ)) * (t : ℝ)⁻¹ * C
          = ((t : ℝ) - (n : ℝ)) * (2 * (t : ℝ)⁻¹ * C) := by ring
        _ ≤ 1 * (2 * (t : ℝ)⁻¹ * C) :=
            mul_le_mul_of_nonneg_right hsub_lt_one.le (by positivity)
        _ = 2 * 1 * (t : ℝ)⁻¹ * C := by ring
    have hle : (t : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hnpos hnt'
    have h2 : 2 * 1 * (t : ℝ)⁻¹ * C ≤ 2 * (n : ℝ)⁻¹ * C := by
      calc 2 * 1 * (t : ℝ)⁻¹ * C = (2 * C) * (t : ℝ)⁻¹ := by ring
        _ ≤ (2 * C) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hle (by linarith)
        _ = 2 * (n : ℝ)⁻¹ * C := by ring
    have h3 : 2 * (n : ℝ)⁻¹ * C = 2 * C / (n : ℝ) := by
      rw [div_eq_mul_inv]
      ring
    linarith
  exact hmain.trans hfin

/-! ### Averages along the paths in the positive-recurrent case (Theorem 26.21 (i)) -/

section Main

variable {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ lam : Measure S}

/-- [kallenberg2021], Theorem 26.21 (i): let the process be positive-recurrent with invariant
distribution `λ`. For every bounded, measurable function `f` on the space of paths and every initial
distribution `μ`, `t⁻¹ ∫_0^t f(θ_s X) ds → E_λ f(X)` as `t → ∞`, almost surely for `P_μ`. The null
set can depend on `f` and `μ`. -/
theorem ae_tendsto_average_comp_shift (h : IsHarrisRecurrent κ P ρ) (hlam : IsInvariantLaw κ lam)
    {f : CadlagPath S → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ ω, |f ω| ≤ C) (μ : Measure S)
    [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ.bind P, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * ∫ s in Set.Iic t, f (ω.shift s) ∂lebesgueNNReal) atTop
      (𝓝 (∫ ω, f ω ∂lam.bind P)) := by
  have hMarkov : IsMarkovKernel P :=
    (isMarkovFamily_of_isConservativeFellerFamily h.isConservativeFellerFamily).1.isMarkovKernel
  have hlamProb : IsProbabilityMeasure lam := hlam.isProbabilityMeasure
  let Q : Measure (CadlagPath S) := lam.bind P
  have hQ : IsProbabilityMeasure Q := inferInstance
  obtain ⟨C, hC⟩ := hb
  let c : ℝ := ∫ ω, f ω ∂Q
  -- Step 1: the ergodic theorem under the invariant law `Q = P_λ`.
  have hflow : IsMeasurableFlow (CadlagPath.shift : ℝ≥0 → CadlagPath S → CadlagPath S) :=
    isMeasurableFlow_shift_cadlagPath
  have hpres : ∀ t : ℝ≥0, MeasurePreserving (CadlagPath.shift t) (Q.map id) (Q.map id) := by
    intro t
    rw [Measure.map_id]
    exact ⟨measurable_shift_cadlagPath t, map_shift_bind_of_invariant h.isConservativeFellerFamily hlam.invariant t⟩
  have hfint : Integrable f (Q.map id) := by
    rw [Measure.map_id]
    exact Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)
  have hae_erg := Kallenberg.ae_integrableOn_and_tendsto_inv_mul_setIntegral_condExp_jointInvariants
    (P := Q) (ξ := (id : CadlagPath S → CadlagPath S)) measurable_id hflow hpres hfint
  have htriv : ∀ A : Set (CadlagPath S),
      MeasurableSet[MeasurableSpace.jointInvariants (CadlagPath.shift : ℝ≥0 → CadlagPath S → CadlagPath S)] A →
      Q A = 0 ∨ Q A = 1 := by
    intro A hA
    have htail : MeasurableSet[MeasurableSpace.shiftTail (CadlagPath.shift : ℝ≥0 → CadlagPath S → CadlagPath S)] A := by
      rw [MeasurableSpace.shiftTail, MeasurableSpace.measurableSet_iInf]
      intro t
      obtain ⟨hAm, hAi⟩ := measurableSet_jointInvariants_iff.1 hA
      exact ⟨A, hAm, hAi t⟩
    exact (isStronglyErgodic_of_isHarrisRecurrent h).2.1 lam A htail
  have hcond :
      Q[fun ω ↦ f (id ω) | (MeasurableSpace.jointInvariants (CadlagPath.shift : ℝ≥0 → CadlagPath S → CadlagPath S)).comap id]
        =ᵐ[Q] fun _ ↦ c := by
    rw [MeasurableSpace.comap_id]
    have hT : MeasurableSpace.jointInvariants (CadlagPath.shift : ℝ≥0 → CadlagPath S → CadlagPath S) ≤
        (inferInstance : MeasurableSpace (CadlagPath S)) := inf_le_left
    exact condExp_ae_eq_integral_of_trivial hT (by simpa only [Measure.map_id, id_eq] using hfint) htriv
  have hQ_ae : ∀ᵐ ω ∂Q,
      Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (ω.shift s) ∂lebesgueNNReal) atTop (𝓝 c) := by
    filter_upwards [hae_erg, hcond] with ω hω hcondω
    have hω2 := hω.2
    rw [hcondω] at hω2
    simpa only [id_eq] using hω2
  -- Step 2: the event of convergence along the integers is a tail event.
  let a : ℕ → CadlagPath S → ℝ := fun n ω ↦
    (n : ℝ)⁻¹ * ∫ s in Set.Ioc 0 (n : ℝ≥0), f (ω.shift s) ∂lebesgueNNReal
  have ha_meas : ∀ n : ℕ, Measurable (a n) := by
    intro n
    have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
    have hjoint : Measurable fun p : CadlagPath S × ℝ≥0 ↦ f (p.1.shift p.2) :=
      hf.comp ((measurable_eval_and_shift_cadlagPath (S := S)).2.1.comp (measurable_snd.prodMk measurable_fst))
    have hint : StronglyMeasurable fun ω : CadlagPath S ↦
        ∫ s in Set.Ioc 0 (n : ℝ≥0), f (ω.shift s) ∂lebesgueNNReal :=
      StronglyMeasurable.integral_prod_right' (ν := lebesgueNNReal.restrict (Set.Ioc 0 (n : ℝ≥0)))
        (f := fun p : CadlagPath S × ℝ≥0 ↦ f (p.1.shift p.2)) hjoint.stronglyMeasurable
    exact measurable_const.mul hint.measurable
  let G : Set (CadlagPath S) := {ω | Tendsto (fun n : ℕ ↦ a n ω) atTop (𝓝 c)}
  have hG_meas : MeasurableSet G :=
    measurableSet_tendsto_fun (fun n ↦ ha_meas n) measurable_const
  have hG_tail : MeasurableSet[MeasurableSpace.shiftTail (CadlagPath.shift : ℝ≥0 → CadlagPath S → CadlagPath S)] G := by
    rw [MeasurableSpace.shiftTail, MeasurableSpace.measurableSet_iInf]
    intro u
    refine ⟨G, hG_meas, ?_⟩
    ext ω
    simp only [Set.mem_preimage, G, Set.mem_ofPred_eq]
    have hdiff : Tendsto (fun n : ℕ ↦ a n (ω.shift u) - a n ω) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero' (g := fun n : ℕ ↦ 2 * (u : ℝ) * C / (n : ℝ))
        (Eventually.of_forall fun n ↦ abs_nonneg _) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n _
        exact abs_average_sub_average_shift_le hf hC ω u n
      · exact tendsto_const_div_atTop_nhds_zero_nat (2 * (u : ℝ) * C)
    constructor
    · intro hω
      have hsub := hω.sub hdiff
      rw [sub_zero] at hsub
      refine hsub.congr fun n ↦ ?_
      ring
    · intro hω
      have hadd := hdiff.add hω
      rw [zero_add] at hadd
      refine hadd.congr fun n ↦ ?_
      ring
  have hQ_G : Q G = 1 := by
    have hae : ∀ᵐ ω ∂Q, ω ∈ G := by
      filter_upwards [hQ_ae] with ω hω
      exact (hω.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))).congr fun n ↦ by
        simp only [Function.comp_apply, a]
        norm_cast
    have hcompl : Q Gᶜ = 0 := ae_iff.1 hae
    exact (prob_compl_eq_zero_iff hG_meas).1 hcompl
  have hμ_G : (μ.bind P) G = 1 :=
    (measure_bind_eq_of_shiftTail h hG_tail μ lam).trans hQ_G
  -- Step 3: interpolation from integer times to real times.
  have hae_μ_int : ∀ᵐ ω ∂μ.bind P, Tendsto (fun n : ℕ ↦ a n ω) atTop (𝓝 c) := by
    have hcompl : (μ.bind P) Gᶜ = 0 := (prob_compl_eq_zero_iff hG_meas).2 hμ_G
    exact ae_iff.2 hcompl
  filter_upwards [hae_μ_int] with ω hω
  let B : ℝ≥0 → ℝ := fun t ↦ ∫ s in Set.Ioc 0 t, f (ω.shift s) ∂lebesgueNNReal
  let b : ℝ≥0 → ℝ := fun t ↦ (t : ℝ)⁻¹ * B t
  have hdiff_floor : Tendsto (fun t : ℝ≥0 ↦ b t - a (⌊t⌋₊) ω) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (g := fun t : ℝ≥0 ↦ 2 * C / ((⌊t⌋₊ : ℕ) : ℝ))
      (Eventually.of_forall fun t ↦ abs_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
      have h := abs_average_sub_nat_floor_le hf hC ω ht
      simpa only [B, b, a, Function.comp_apply] using h
    · have hfl : Tendsto (fun t : ℝ≥0 ↦ ((⌊t⌋₊ : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
      exact hfl.const_div_atTop (2 * C)
  have hfloor : Tendsto (fun t : ℝ≥0 ↦ a (⌊t⌋₊) ω) atTop (𝓝 c) :=
    hω.comp tendsto_nat_floor_atTop
  have hb : Tendsto b atTop (𝓝 c) := by
    have hsum := hdiff_floor.add hfloor
    rw [zero_add] at hsum
    refine hsum.congr fun t ↦ ?_
    ring
  refine hb.congr fun t ↦ ?_
  simp only [B, b]
  rw [setIntegral_congr_set (Iic_ae_eq_Ioc_zero t)]

end Main

end Kallenberg.Internal.ErgodicTheory
