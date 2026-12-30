/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.StochasticEquations.Definitions

/-! # Auxiliary results: Time reversal error over one stopped interval

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.CauchyUniqueness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace SliceEstimate

variable {E : Type} [TopologicalSpace E]

/-- The compensated primitive of `u` along the path `x` up to `min t τ`, at parameter `z`. -/
noncomputable def compensated (u V : ℝ → E → ℝ) (x : C(ℝ≥0, E)) (τ : ℝ≥0)
    (z : ℝ) (t : ℝ≥0) : ℝ :=
  u z (x (min t τ)) - u z (x 0) -
    ∫ v in (0 : ℝ)..(↑(min t τ) : ℝ), V z (x v.toNNReal)

/-- The backward value of `u` along the path `x` at time `t`, shifted by `s` and `T` and stopped at
`τ`. -/
noncomputable def backward (u : ℝ → E → ℝ) (x : C(ℝ≥0, E)) (s T τ t : ℝ≥0) : ℝ :=
  u ((T : ℝ) - ↑(max s (min t τ))) (x (min t τ))

/-- The error of the backward value over one stopped interval `[p, q]` is bounded by `L` times its
length. -/
theorem cell {u V : ℝ → E → ℝ} {ε L : ℝ}
    (hv : ContinuousOn (Function.uncurry V) (Set.Icc 0 ε ×ˢ Set.univ))
    (hd : ∀ z ∈ Set.Icc 0 ε, ∀ y, HasDerivWithinAt (fun w ↦ u w y) (V z y) (Set.Icc 0 ε) z)
    (x : C(ℝ≥0, E)) {s T τ p q : ℝ≥0} (hs : s ≤ p) (hp : p ≤ q) (hq : q ≤ T)
    (he : (T : ℝ) - ↑s ≤ ε) (hl : 0 ≤ L)
    (ho : ∀ z ∈ Set.Icc ((T : ℝ) - ↑(min q τ)) ((T : ℝ) - ↑p),
      ∀ v ∈ Set.Ioc (p : ℝ) ↑(min q τ),
        |V ((T : ℝ) - ↑p) (x v.toNNReal) - V z (x (min q τ))| ≤ L) :
    let M := compensated u V x τ ((T : ℝ) - ↑p)
    let W := backward u x s T τ
    |(W q - W p) - (M q - M p)| ≤ L * ((q : ℝ) - ↑p) := by
  dsimp only
  set b : ℝ≥0 := min q τ with hb
  have hb' : min q τ = b := hb.symm
  have hbq : b ≤ q := by rw [hb]; exact min_le_left q τ
  have hbτ : b ≤ τ := by rw [hb]; exact min_le_right q τ
  have hpqR : (p : ℝ) ≤ (q : ℝ) := NNReal.coe_le_coe.mpr hp
  have hbqR : (b : ℝ) ≤ (q : ℝ) := NNReal.coe_le_coe.mpr hbq
  have hsp : (s : ℝ) ≤ (p : ℝ) := NNReal.coe_le_coe.mpr hs
  have hpT : (p : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr (hp.trans hq)
  have hbT : (b : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr (hbq.trans hq)
  by_cases hbp : b ≤ p
  · have hmin : min p τ = b := by
      apply le_antisymm
      · rw [hb]
        exact min_le_min hp le_rfl
      · exact le_min hbp hbτ
    have hM : compensated u V x τ ((T : ℝ) - ↑p) q =
        compensated u V x τ ((T : ℝ) - ↑p) p := by
      simp [compensated, hmin, hb']
    have hW : backward u x s T τ q = backward u x s T τ p := by
      simp [backward, hmin, hb']
    rw [hW, hM]
    simp only [sub_self, abs_zero]
    exact mul_nonneg hl (sub_nonneg.mpr hpqR)
  · have hpb : p < b := lt_of_not_ge hbp
    have hpτ : p < τ := lt_of_lt_of_le hpb hbτ
    have hminp : min p τ = p := min_eq_left hpτ.le
    have hmaxs_p : max s p = p := max_eq_right hs
    have hmaxs_b : max s b = b := max_eq_right (hs.trans hpb.le)
    have hz0_mem : (T : ℝ) - ↑p ∈ Set.Icc (0 : ℝ) ε := by
      constructor <;> linarith [hpT, hsp, he]
    have hIcc : Set.Icc ((T : ℝ) - ↑b) ((T : ℝ) - ↑p) ⊆ Set.Icc (0 : ℝ) ε := by
      intro z hz
      constructor
      · linarith [hz.1, hbT]
      · linarith [hz.2, hsp, he]
    let F : ℝ → ℝ := fun z => u z (x b)
    let g : ℝ → ℝ := fun v => V ((T : ℝ) - ↑p) (x v.toNNReal)
    have hFc : ContinuousOn F (Set.Icc ((T : ℝ) - ↑b) ((T : ℝ) - ↑p)) := by
      intro z hz
      exact ((hd z (hIcc hz) (x b)).mono hIcc).continuousWithinAt
    have hF_deriv : ∀ z ∈ Set.Ioo ((T : ℝ) - ↑b) ((T : ℝ) - ↑p),
        HasDerivAt F (V z (x b)) z := by
      intro z hz
      have hzI : z ∈ Set.Icc ((T : ℝ) - ↑b) ((T : ℝ) - ↑p) := Set.Ioo_subset_Icc_self hz
      have hz0 : 0 < z := by linarith [hz.1, hbT]
      have hzε : z < ε := by linarith [hz.2, hsp, he]
      exact (hd z (hIcc hzI) (x b)).hasDerivAt (Icc_mem_nhds hz0 hzε)
    have hpbR : (p : ℝ) < (b : ℝ) := NNReal.coe_lt_coe.mpr hpb
    have hab : (T : ℝ) - ↑b < (T : ℝ) - ↑p := by linarith [hpbR]
    obtain ⟨c, hc_mem, hc_slope⟩ :=
      exists_hasDerivAt_eq_slope F (fun z => V z (x b)) hab hFc hF_deriv
    have hden_ne : ((T : ℝ) - ↑p) - ((T : ℝ) - ↑b) ≠ 0 := by linarith [hpbR]
    have hF_pos : F ((T : ℝ) - ↑p) - F ((T : ℝ) - ↑b) =
        (((T : ℝ) - ↑p) - ((T : ℝ) - ↑b)) * V c (x b) := by
      rw [hc_slope]
      exact (mul_div_cancel₀ _ hden_ne).symm
    have hF_eq : F ((T : ℝ) - ↑b) - F ((T : ℝ) - ↑p) =
        -((b : ℝ) - (p : ℝ)) * V c (x b) := by
      have h1 : F ((T : ℝ) - ↑b) - F ((T : ℝ) - ↑p) =
          -(((b : ℝ) - (p : ℝ)) * V c (x b)) := by
        have hpos := hF_pos
        have hden : ((T : ℝ) - ↑p) - ((T : ℝ) - ↑b) = (b : ℝ) - (p : ℝ) := by ring
        rw [hden] at hpos
        rw [← neg_sub, hpos]
      rw [h1, neg_mul]
    have hφ_cont : Continuous (fun v : ℝ => ((T : ℝ) - ↑p, x v.toNNReal)) :=
      continuous_const.prodMk (x.continuous.comp continuous_real_toNNReal)
    have hg : Continuous g := by
      have h := hv.comp_continuous hφ_cont (fun v => ⟨hz0_mem, Set.mem_univ _⟩)
      simpa [g, Function.uncurry_def, Function.comp_def] using h
    have hI_sub : (∫ v in (0 : ℝ)..↑b, g v) - ∫ v in (0 : ℝ)..↑p, g v =
        ∫ v in ↑p..↑b, g v :=
      intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    have hWq : backward u x s T τ q = F ((T : ℝ) - ↑b) := by
      simp [backward, F, hb', hmaxs_b]
    have hWp : backward u x s T τ p = u ((T : ℝ) - ↑p) (x p) := by
      simp [backward, hminp, hmaxs_p]
    have hMq : compensated u V x τ ((T : ℝ) - ↑p) q =
        u ((T : ℝ) - ↑p) (x b) - u ((T : ℝ) - ↑p) (x 0) - ∫ v in (0 : ℝ)..↑b, g v := by
      simp [compensated, g, hb']
    have hMp : compensated u V x τ ((T : ℝ) - ↑p) p =
        u ((T : ℝ) - ↑p) (x p) - u ((T : ℝ) - ↑p) (x 0) - ∫ v in (0 : ℝ)..↑p, g v := by
      simp [compensated, g, hminp]
    have hErr : (backward u x s T τ q - backward u x s T τ p) -
        (compensated u V x τ ((T : ℝ) - ↑p) q - compensated u V x τ ((T : ℝ) - ↑p) p) =
        ∫ v in ↑p..↑b, (g v - V c (x b)) := by
      rw [hWq, hWp, hMq, hMp]
      have h1 : (F ((T : ℝ) - ↑b) - u ((T : ℝ) - ↑p) (x p)) -
          ((u ((T : ℝ) - ↑p) (x b) - u ((T : ℝ) - ↑p) (x 0) - (∫ v in (0 : ℝ)..↑b, g v)) -
            (u ((T : ℝ) - ↑p) (x p) - u ((T : ℝ) - ↑p) (x 0) - (∫ v in (0 : ℝ)..↑p, g v))) =
          (F ((T : ℝ) - ↑b) - F ((T : ℝ) - ↑p)) +
            ((∫ v in (0 : ℝ)..↑b, g v) - (∫ v in (0 : ℝ)..↑p, g v)) := by
        simp only [F]
        ring
      rw [h1, hF_eq, hI_sub]
      rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) intervalIntegrable_const]
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    rw [hErr]
    have hpoint : ∀ v ∈ Set.uIoc (↑p : ℝ) (↑b : ℝ), ‖g v - V c (x b)‖ ≤ L := by
      intro v hv
      rw [Set.uIoc_of_le hpbR.le] at hv
      have hcI : c ∈ Set.Icc ((T : ℝ) - ↑b) ((T : ℝ) - ↑p) := Set.Ioo_subset_Icc_self hc_mem
      have h := ho c hcI v hv
      simpa [g, hb', Real.norm_eq_abs] using h
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    rw [show |(↑b : ℝ) - ↑p| = (b : ℝ) - (p : ℝ) from abs_of_nonneg (by linarith [hpbR])] at hint
    have hmono : L * ((b : ℝ) - (p : ℝ)) ≤ L * ((q : ℝ) - (p : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith [hbqR]) hl
    calc
      |∫ v in ↑p..↑b, (g v - V c (x b))| = ‖∫ v in ↑p..↑b, (g v - V c (x b))‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ L * ((b : ℝ) - (p : ℝ)) := hint
      _ ≤ L * ((q : ℝ) - (p : ℝ)) := hmono

end SliceEstimate

end Kallenberg.Internal.PotentialTheory
