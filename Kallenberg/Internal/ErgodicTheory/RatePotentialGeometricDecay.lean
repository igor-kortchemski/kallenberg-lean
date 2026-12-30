/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.CadlagPathShift
public import Kallenberg.Internal.ErgodicTheory.ConservativeFellerMarkov
public import Kallenberg.Internal.ErgodicTheory.ConstantRatePotentials
public import Kallenberg.Internal.ErgodicTheory.SupportingMeasureDensities
public import Kallenberg.Internal.ErgodicTheory.PotentialExponentialBounds
public import Kallenberg.Internal.ErgodicTheory.ContinuousRatePotentials

/-! # Auxiliary results: geometric decay of the powers of Q when U_h h is not identically 1

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeightedPotentials`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.ErgodicTheory

/-- For a kernel `Q` satisfying `IsRatePotentialKernel X P H Q`, the mass of `Q_x` is the rate
potential `U_H H(x)`. -/
theorem isRatePotentialKernel_apply_univ {S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → S} {P : Kernel S Ω} {H : S → ℝ≥0∞} {Q : Kernel S S}
    (hQ : IsRatePotentialKernel X P H Q) (x : S) :
    Q x Set.univ = ratePotential X P H H x := by
  simpa using hQ x (B := Set.univ) MeasurableSet.univ

/-- For a rate-potential kernel `Q`, `Q f = U_H (H f)` for every measurable `f ≥ 0`. -/
theorem isRatePotentialKernel_transitionOpENNReal {S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → S} {P : Kernel S Ω} {H : S → ℝ≥0∞} {Q : Kernel S S} [IsMarkovKernel P]
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) (hH : Measurable H)
    (hQ : IsRatePotentialKernel X P H Q) {f : S → ℝ≥0∞} (hf : Measurable f) (x : S) :
    Q.transitionOpENNReal f x = ratePotential X P H (fun y ↦ H y * f y) x :=
  (existsUnique_isRatePotentialKernel (X := X) (P := P) (h := H) hX hH).2 Q hQ f hf x

section GeometricDecay

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}
  {h k : S → ℝ≥0} {Q : Kernel S S}

/-- [kallenberg2021], Lemma 26.16 (i): let `h` be as in Lemma 26.15, with its function `k`, and let
`Q` be the kernel `Q_x B = U_h (h 1_B)(x)`. If `U_h h` is not identically `1`, there is a number `r`
in `(0, 1)` with `⨆ x, (Q ^ (n + 1)) x Set.univ ≤ r ^ n` for all `n ≥ 0`. -/
theorem exists_iSup_pow_le_of_isRatePotentialKernel (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ)
    (hhk : IsPotentialMinorant P ρ h k) (hQ : IsRatePotentialKernel (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun y ↦ h y) Q)
    (h1 : ¬ ∀ x, ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun y ↦ h y) (fun y ↦ h y) x = 1) :
    ∃ r : ℝ≥0, 0 < r ∧ r < 1 ∧ ∀ n : ℕ, ⨆ x, (Q ^ (n + 1)) x Set.univ ≤ (r : ℝ≥0∞) ^ n := by
  let X : ℝ≥0 → CadlagPath S → S := fun t ω ↦ ω.1 t
  let H : S → ℝ≥0∞ := fun y ↦ (h y : ℝ≥0∞)
  let u : S → ℝ≥0∞ := fun x ↦ ratePotential X P H H x
  have : IsMarkovKernel P :=
    (isMarkovFamily_of_isConservativeFellerFamily hP).1.isMarkovKernel
  have hX : Measurable fun p : ℝ≥0 × CadlagPath S ↦ X p.1 p.2 :=
    measurable_eval_and_shift_cadlagPath.1
  have hH_meas : Measurable H :=
    (ENNReal.continuous_coe.comp hhk.continuous_left).measurable
  have hk_meas : Measurable fun y : S ↦ (k y : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp hhk.continuous_right).measurable
  have hu_eq : ∀ x : S, Q x Set.univ = u x := fun x ↦
    isRatePotentialKernel_apply_univ (X := X) (P := P) (H := H) (Q := Q) hQ x
  have hu_le_one : ∀ x : S, u x ≤ 1 := fun x ↦
    ratePotential_self_le_one (X := X) (P := P) (h := H) hX hH_meas x
  have hH_le_one : ∃ C : ℝ≥0, ∀ y : S, H y ≤ C := by
    refine ⟨1, fun y ↦ ?_⟩
    exact ENNReal.coe_le_coe.mpr (hhk.left_mem y).2
  have hU_le_one : ∃ C : ℝ≥0, ∀ x : S, ratePotential X P H H x ≤ C :=
    ⟨1, fun x ↦ hu_le_one x⟩
  have hcont_u : Continuous u :=
    continuous_ratePotential hP hρ (f := H) (h := H) hH_meas hH_le_one hH_meas hH_le_one hU_le_one
  have hu_meas : Measurable u := hcont_u.measurable
  have hnot_all : ¬ ∀ x : S, u x = 1 := h1
  push Not at hnot_all
  obtain ⟨x₀, hx₀_ne⟩ := hnot_all
  let U : Set S := {x | u x < 1}
  have hU_open : IsOpen U := by
    simpa [U] using isOpen_lt hcont_u continuous_const
  have hU_nonempty : U.Nonempty := ⟨x₀, lt_of_le_of_ne (hu_le_one x₀) hx₀_ne⟩
  have hρ_open : ρ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_hasContinuousPositiveDensity hP.isFellerTransitionSemigroup hρ
  have hρU_ne : ρ U ≠ 0 := hρ_open.open_pos U hU_open hU_nonempty
  have hρU_pos : 0 < ρ U := pos_iff_ne_zero.mpr hρU_ne
  let g : S → ℝ≥0∞ := fun y ↦ (k y : ℝ≥0∞) * (H y * (1 - u y))
  let c : ℝ≥0∞ := ∫⁻ y, g y ∂ρ
  have hg_meas : Measurable g :=
    hk_meas.mul (hH_meas.mul (measurable_const.sub hu_meas))
  have hg_support : U ⊆ Function.support g := by
    intro y hy
    change g y ≠ 0
    have hk_ne : (k y : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.mpr (ne_of_gt (hhk.right_mem y).1)
    have hH_ne : H y ≠ 0 :=
      ENNReal.coe_ne_zero.mpr (ne_of_gt (hhk.left_mem y).1)
    have hsub_ne : (1 : ℝ≥0∞) - u y ≠ 0 := (tsub_pos_of_lt hy).ne'
    dsimp [g]
    exact mul_ne_zero hk_ne (mul_ne_zero hH_ne hsub_ne)
  have hρ_inter_pos : 0 < ρ (Function.support g ∩ U) :=
    lt_of_lt_of_le hρU_pos (measure_mono fun y hy ↦ ⟨hg_support hy, hy⟩)
  have h_setint_pos : 0 < ∫⁻ y in U, g y ∂ρ :=
    (setLIntegral_pos_iff (μ := ρ) (s := U) hg_meas).2 hρ_inter_pos
  have h_setint_le : ∫⁻ y in U, g y ∂ρ ≤ c := by
    simpa [c] using setLIntegral_le_lintegral (μ := ρ) U g
  have hc_pos : 0 < c := lt_of_lt_of_le h_setint_pos h_setint_le
  let c' : ℝ≥0 := (min c 1).toNNReal
  have hmin_ne_top : min c 1 ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right c 1)
  have hc'_pos : 0 < c' :=
    ENNReal.toNNReal_pos (ne_of_gt (lt_min hc_pos zero_lt_one)) hmin_ne_top
  have hc'_le_one : c' ≤ 1 := by
    calc c' = (min c 1).toNNReal := rfl
      _ ≤ (1 : ℝ≥0∞).toNNReal :=
          ENNReal.toNNReal_mono (b := (1 : ℝ≥0∞)) ENNReal.one_ne_top (min_le_right c 1)
      _ = 1 := by simp
  have hc'_le_c : (c' : ℝ≥0∞) ≤ c := by
    have hcoec : (c' : ℝ≥0∞) = min c 1 := by
      simp [c']
    rw [hcoec]
    exact min_le_left c 1
  let r : ℝ≥0 := max (1 - c') (1 / 2)
  have hr_pos : 0 < r :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ≥0) < 1 / 2) (le_max_right _ _)
  have hr_lt_one : r < 1 :=
    max_lt (tsub_lt_self (a := (1 : ℝ≥0)) (b := c') zero_lt_one hc'_pos) (by norm_num)
  have hQ_trans (f : S → ℝ≥0∞) (hf : Measurable f) (x : S) :
      Q.transitionOpENNReal f x = ratePotential X P H (fun y ↦ H y * f y) x :=
    isRatePotentialKernel_transitionOpENNReal (X := X) (P := P) (H := H) (Q := Q)
      hX hH_meas hQ hf x
  have hminor (x : S) : c * u x ≤ Q.transitionOpENNReal (fun y ↦ 1 - u y) x := by
    rw [hQ_trans (fun y ↦ 1 - u y) (measurable_const.sub hu_meas) x]
    have hle := hhk.le_ratePotential (fun y ↦ H y * (1 - u y))
      (hH_meas.mul (measurable_const.sub hu_meas)) x
    simpa [c, g, u, H] using hle
  have hQ_add (f₁ f₂ : S → ℝ≥0∞) (hf₁ : Measurable f₁) (x : S) :
      Q.transitionOpENNReal (f₁ + f₂) x =
        Q.transitionOpENNReal f₁ x + Q.transitionOpENNReal f₂ x := by
    simp only [Kernel.transitionOpENNReal, Pi.add_apply]
    exact lintegral_add_left hf₁ f₂
  have hu_add : (fun y : S ↦ (1 : ℝ≥0∞) - u y) + u = fun _ : S ↦ (1 : ℝ≥0∞) := by
    funext y
    exact tsub_add_cancel_of_le (hu_le_one y)
  have hQ_sum (x : S) :
      Q.transitionOpENNReal (fun y ↦ (1 : ℝ≥0∞) - u y) x + Q.transitionOpENNReal u x = u x := by
    rw [← hQ_add (fun y ↦ (1 : ℝ≥0∞) - u y) u (measurable_const.sub hu_meas) x, hu_add]
    simp [Kernel.transitionOpENNReal, hu_eq x]
  have hineq (x : S) :
      Q.transitionOpENNReal u x + (c' : ℝ≥0∞) * u x ≤ u x := by
    have h1' := hminor x
    have h2' : (c' : ℝ≥0∞) * u x ≤ c * u x := mul_le_mul_left hc'_le_c (u x)
    calc Q.transitionOpENNReal u x + (c' : ℝ≥0∞) * u x
        ≤ Q.transitionOpENNReal u x + c * u x := add_le_add_right h2' _
      _ = c * u x + Q.transitionOpENNReal u x := add_comm _ _
      _ ≤ Q.transitionOpENNReal (fun y ↦ (1 : ℝ≥0∞) - u y) x + Q.transitionOpENNReal u x :=
          add_le_add_left h1' _
      _ = u x := hQ_sum x
  have hQu_le (x : S) : Q.transitionOpENNReal u x ≤ (r : ℝ≥0∞) * u x := by
    have hux_ne_top : u x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hu_le_one x)
    have hb_ne_top : (c' : ℝ≥0∞) * u x ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hux_ne_top
    have hsub : Q.transitionOpENNReal u x ≤ u x - (c' : ℝ≥0∞) * u x :=
      ENNReal.le_sub_of_add_le_right hb_ne_top (hineq x)
    have hsub_eq : u x - (c' : ℝ≥0∞) * u x = ((1 - c' : ℝ≥0) : ℝ≥0∞) * u x := by
      have hsm := ENNReal.sub_mul (a := (1 : ℝ≥0∞)) (b := (c' : ℝ≥0∞)) (c := u x)
        (by intro _ _; exact hux_ne_top)
      rw [one_mul] at hsm
      have hcoe : ((1 - c' : ℝ≥0) : ℝ≥0∞) = (1 : ℝ≥0∞) - (c' : ℝ≥0∞) := by
        rw [ENNReal.coe_sub, ENNReal.coe_one]
      rw [hcoe, ← hsm]
    have hsub_le : u x - (c' : ℝ≥0∞) * u x ≤ (r : ℝ≥0∞) * u x := by
      rw [hsub_eq]
      exact mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left (1 - c') (1 / 2))) (u x)
    exact hsub.trans hsub_le
  have hpow : ∀ n : ℕ, ∀ x : S, (Q ^ (n + 1)) x Set.univ ≤ (r : ℝ≥0∞) ^ n * u x := by
    intro n
    induction n with
    | zero =>
        intro x
        rw [zero_add, pow_one, pow_zero, one_mul]
        exact le_of_eq (hu_eq x)
    | succ n ih =>
        intro x
        have hchap : (Q ^ (n + 2)) x Set.univ =
            ∫⁻ y, (Q ^ (n + 1)) y Set.univ ∂(Q x) := by
          have h := Kernel.pow_add_apply_eq_lintegral (κ := Q) 1 (n + 1) x
            (s := Set.univ) MeasurableSet.univ
          rw [pow_one] at h
          have hidx : 1 + (n + 1) = n + 2 := by omega
          rwa [hidx] at h
        calc (Q ^ (n + 2)) x Set.univ
            = ∫⁻ y, (Q ^ (n + 1)) y Set.univ ∂(Q x) := hchap
          _ ≤ ∫⁻ y, (r : ℝ≥0∞) ^ n * u y ∂(Q x) :=
              lintegral_mono fun y ↦ ih y
          _ = (r : ℝ≥0∞) ^ n * ∫⁻ y, u y ∂(Q x) :=
              lintegral_const_mul ((r : ℝ≥0∞) ^ n) hu_meas
          _ = (r : ℝ≥0∞) ^ n * Q.transitionOpENNReal u x := by
              rw [Kernel.transitionOpENNReal]
          _ ≤ (r : ℝ≥0∞) ^ n * ((r : ℝ≥0∞) * u x) :=
              mul_le_mul_right (hQu_le x) ((r : ℝ≥0∞) ^ n)
          _ = (r : ℝ≥0∞) ^ (n + 1) * u x := by
              rw [pow_succ]
              ring
  refine ⟨r, hr_pos, hr_lt_one, fun n ↦ ?_⟩
  refine iSup_le fun x ↦ ?_
  calc (Q ^ (n + 1)) x Set.univ
      ≤ (r : ℝ≥0∞) ^ n * u x := hpow n x
    _ ≤ (r : ℝ≥0∞) ^ n * 1 := mul_le_mul_right (hu_le_one x) ((r : ℝ≥0∞) ^ n)
    _ = (r : ℝ≥0∞) ^ n := mul_one _

end GeometricDecay

end Kallenberg.Internal.ErgodicTheory
