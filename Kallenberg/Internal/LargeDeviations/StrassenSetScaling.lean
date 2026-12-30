/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.PathEnergyDensities
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.BrownianCalculus.IdentityPath

/-! # Auxiliary results: The Strassen set

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.LargeDeviationChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

/-- The pushforward of `lebesgueNNReal` by `s ↦ a * s`, for `a > 0`, is `a⁻¹` times
`lebesgueNNReal`. -/
lemma lebesgueNNReal_map_const_mul_left {a : ℝ≥0} (ha : 0 < a) :
    Measure.map (fun s : ℝ≥0 => a * s) lebesgueNNReal = ((a⁻¹ : ℝ≥0) : ℝ≥0∞) • lebesgueNNReal := by
  have ha0 : a ≠ 0 := ha.ne'
  have hT : Measurable (fun s : ℝ≥0 => a * s) := measurable_const_mul a
  have hpre : ∀ t : ℝ≥0, (fun s : ℝ≥0 => a * s) ⁻¹' (Set.Ioc 0 t) = Set.Ioc 0 (t / a) := by
    intro t
    ext s
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨h0, ht⟩
      exact ⟨(mul_pos_iff_of_pos_left ha).mp h0, (le_div_iff₀ ha).mpr (by rwa [mul_comm])⟩
    · rintro ⟨h0, ht⟩
      exact ⟨(mul_pos_iff_of_pos_left ha).mpr h0, by rw [mul_comm]; exact (le_div_iff₀ ha).mp ht⟩
  refine Kallenberg.Internal.BrownianCalculus.measure_eq_of_Ioc_zero ?_ ?_ ?_ ?_
  · rw [Measure.map_apply hT (measurableSet_singleton 0)]
    have hpre0 : (fun s : ℝ≥0 => a * s) ⁻¹' ({0} : Set ℝ≥0) = {0} := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        exact (mul_eq_zero.mp h).resolve_left ha0
      · intro h
        simp [h]
    rw [hpre0]
    exact Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
  · rw [Measure.smul_apply, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0, smul_eq_mul, mul_zero]
  · intro t
    rw [Measure.map_apply hT measurableSet_Ioc, hpre t, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_ne_top
  · intro t
    rw [Measure.map_apply hT measurableSet_Ioc, hpre t, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc,
      Measure.smul_apply, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, smul_eq_mul]
    simp only [ENNReal.coe_zero, tsub_zero]
    rw [← ENNReal.coe_mul, ← div_eq_inv_mul]

/-- Change of variables on `ℝ≥0` for a nonnegative integral under `s ↦ a * s`. -/
lemma lintegral_comp_const_mul_left {a : ℝ≥0} (ha : 0 < a) {F : ℝ≥0 → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ s, F (a * s) ∂lebesgueNNReal = ((a⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ t, F t ∂lebesgueNNReal := by
  rw [← lintegral_map hF (measurable_const_mul a)]
  rw [lebesgueNNReal_map_const_mul_left ha, lintegral_smul_measure]
  rfl

/-- Change of variables on `ℝ≥0` for a nonnegative integral over `(0, t]` under `s ↦ a * s`. -/
lemma setLIntegral_Ioc_comp_const_mul_left {a t : ℝ≥0} (ha : 0 < a)
    {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s in Set.Ioc 0 t, F (a * s) ∂lebesgueNNReal =
      ((a⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ u in Set.Ioc 0 (a * t), F u ∂lebesgueNNReal := by
  have ha0 : a ≠ 0 := ha.ne'
  have hT : Measurable (fun s : ℝ≥0 => a * s) := measurable_const_mul a
  have hTemb : MeasurableEmbedding (fun s : ℝ≥0 => a * s) :=
    (Homeomorph.mulLeft₀ a ha0).measurableEmbedding
  have hpre : (fun s : ℝ≥0 => a * s) ⁻¹' (Set.Ioc 0 (a * t)) = Set.Ioc 0 t := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨h0, ht⟩
      refine ⟨(mul_pos_iff_of_pos_left ha).mp h0, ?_⟩
      have htmp : a⁻¹ * (a * s) ≤ a⁻¹ * (a * t) :=
        mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr ha.le)
      rwa [← mul_assoc, inv_mul_cancel₀ ha0, one_mul,
        ← mul_assoc, inv_mul_cancel₀ ha0, one_mul] at htmp
    · rintro ⟨h0, ht⟩
      exact ⟨mul_pos ha h0, mul_le_mul_of_nonneg_left ht ha.le⟩
  have hrestrict :
      (lebesgueNNReal.map (fun s : ℝ≥0 => a * s)).restrict (Set.Ioc 0 (a * t)) =
        (lebesgueNNReal.restrict (Set.Ioc 0 t)).map (fun s : ℝ≥0 => a * s) := by
    rw [hTemb.restrict_map lebesgueNNReal (Set.Ioc 0 (a * t)), hpre]
  calc
    ∫⁻ s in Set.Ioc 0 t, F (a * s) ∂lebesgueNNReal
        = ∫⁻ s, F (a * s) ∂(lebesgueNNReal.restrict (Set.Ioc 0 t)) := rfl
    _ = ∫⁻ u, F u ∂((lebesgueNNReal.restrict (Set.Ioc 0 t)).map (fun s : ℝ≥0 => a * s)) := by
          rw [lintegral_map hF hT]
    _ = ∫⁻ u, F u ∂((lebesgueNNReal.map (fun s : ℝ≥0 => a * s)).restrict (Set.Ioc 0 (a * t))) := by
          rw [hrestrict]
    _ = ∫⁻ u, F u ∂(((a⁻¹ : ℝ≥0) : ℝ≥0∞) • lebesgueNNReal.restrict (Set.Ioc 0 (a * t))) := by
          rw [lebesgueNNReal_map_const_mul_left ha, Measure.restrict_smul]
    _ = ((a⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ u in Set.Ioc 0 (a * t), F u ∂lebesgueNNReal := by
          rw [lintegral_smul_measure]
          rfl

/-- Change of variables on `ℝ≥0` for a Bochner integral over `(0, t]` under `s ↦ a * s`. -/
lemma setIntegral_Ioc_comp_const_mul_left {d : ℕ} {a t : ℝ≥0} (ha : 0 < a)
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hg : Measurable g) :
    ∫ s in Set.Ioc 0 t, g (a * s) ∂lebesgueNNReal =
      (a : ℝ)⁻¹ • ∫ u in Set.Ioc 0 (a * t), g u ∂lebesgueNNReal := by
  have ha0 : a ≠ 0 := ha.ne'
  have hT : Measurable (fun s : ℝ≥0 => a * s) := measurable_const_mul a
  have hTemb : MeasurableEmbedding (fun s : ℝ≥0 => a * s) :=
    (Homeomorph.mulLeft₀ a ha0).measurableEmbedding
  have hpre : (fun s : ℝ≥0 => a * s) ⁻¹' (Set.Ioc 0 (a * t)) = Set.Ioc 0 t := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨h0, ht⟩
      refine ⟨(mul_pos_iff_of_pos_left ha).mp h0, ?_⟩
      have htmp : a⁻¹ * (a * s) ≤ a⁻¹ * (a * t) :=
        mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr ha.le)
      rwa [← mul_assoc, inv_mul_cancel₀ ha0, one_mul,
        ← mul_assoc, inv_mul_cancel₀ ha0, one_mul] at htmp
    · rintro ⟨h0, ht⟩
      exact ⟨mul_pos ha h0, mul_le_mul_of_nonneg_left ht ha.le⟩
  have hrestrict :
      (lebesgueNNReal.map (fun s : ℝ≥0 => a * s)).restrict (Set.Ioc 0 (a * t)) =
        (lebesgueNNReal.restrict (Set.Ioc 0 t)).map (fun s : ℝ≥0 => a * s) := by
    rw [hTemb.restrict_map lebesgueNNReal (Set.Ioc 0 (a * t)), hpre]
  have hmain : ∫ u in Set.Ioc 0 (a * t), g u ∂lebesgueNNReal =
      (a : ℝ) • ∫ s in Set.Ioc 0 t, g (a * s) ∂lebesgueNNReal := by
    have hsm : lebesgueNNReal.restrict (Set.Ioc 0 (a * t)) =
        ((a : ℝ≥0) : ℝ≥0∞) • (lebesgueNNReal.restrict (Set.Ioc 0 t)).map (fun s : ℝ≥0 => a * s) := by
      rw [← hrestrict, lebesgueNNReal_map_const_mul_left ha, Measure.restrict_smul, smul_smul]
      have hsmul : ((a : ℝ≥0) : ℝ≥0∞) * ((a⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
        rw [← ENNReal.coe_mul, mul_inv_cancel₀ ha0, ENNReal.coe_one]
      rw [hsmul, one_smul]
    rw [hsm, integral_smul_measure]
    rw [show ((a : ℝ≥0) : ℝ≥0∞).toReal = (a : ℝ) by simp]
    rw [integral_map hT.aemeasurable hg.aestronglyMeasurable]
  calc ∫ s in Set.Ioc 0 t, g (a * s) ∂lebesgueNNReal
      = (a : ℝ)⁻¹ • ((a : ℝ) • ∫ s in Set.Ioc 0 t, g (a * s) ∂lebesgueNNReal) := by
          rw [smul_smul, inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr ha0), one_smul]
    _ = (a : ℝ)⁻¹ • ∫ u in Set.Ioc 0 (a * t), g u ∂lebesgueNNReal := by
          rw [hmain]

/-- Change of variables for Cameron–Martin densities under `s ↦ c • x (a * s)`. -/
theorem isCameronMartinDensity_comp_mul_smul {d : ℕ} {a : ℝ≥0} (ha : 0 < a) (c : ℝ)
    {f x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f x) :
    IsCameronMartinDensity (fun s => (c * (a : ℝ)) • f (a * s))
      (fun s => c • x (a * s)) := by
  have hf_comp : Measurable (fun s : ℝ≥0 => f (a * s)) :=
    hf.measurable.comp (measurable_const_mul a)
  refine ⟨?_, ?_, ?_⟩
  · change Measurable ((c * (a : ℝ)) • (fun s : ℝ≥0 => f (a * s)))
    exact hf_comp.const_smul (c * (a : ℝ))
  · intro t
    have hlin : ∫⁻ s in Set.Ioc 0 t, ‖(c * (a : ℝ)) • f (a * s)‖ₑ ^ 2 ∂lebesgueNNReal =
        ‖(c * (a : ℝ) : ℝ)‖ₑ ^ 2 * ∫⁻ s in Set.Ioc 0 t, ‖f (a * s)‖ₑ ^ 2 ∂lebesgueNNReal := by
      calc ∫⁻ s in Set.Ioc 0 t, ‖(c * (a : ℝ)) • f (a * s)‖ₑ ^ 2 ∂lebesgueNNReal
          = ∫⁻ s in Set.Ioc 0 t, ‖(c * (a : ℝ) : ℝ)‖ₑ ^ 2 * ‖f (a * s)‖ₑ ^ 2 ∂lebesgueNNReal := by
              refine lintegral_congr fun s => ?_
              simp only [enorm_smul, mul_pow]
        _ = ‖(c * (a : ℝ) : ℝ)‖ₑ ^ 2 * ∫⁻ s in Set.Ioc 0 t, ‖f (a * s)‖ₑ ^ 2 ∂lebesgueNNReal := by
              rw [lintegral_const_mul _ (hf_comp.enorm.pow_const 2)]
    rw [hlin, setLIntegral_Ioc_comp_const_mul_left ha (hf.measurable.enorm.pow_const 2)]
    refine ENNReal.mul_lt_top (ENNReal.pow_lt_top (enorm_lt_top (x := (c * (a : ℝ) : ℝ)))) ?_
    refine ENNReal.mul_lt_top ?_ (hf.lintegral_lt_top (a * t))
    exact ENNReal.coe_lt_top
  · intro t
    show c • x (a * t) = ∫ s in Set.Ioc 0 t, (c * (a : ℝ)) • f (a * s) ∂lebesgueNNReal
    calc c • x (a * t)
        = c • ∫ u in Set.Ioc 0 (a * t), f u ∂lebesgueNNReal := by rw [hf.eq_integral (a * t)]
      _ = c • ((a : ℝ) • ∫ s in Set.Ioc 0 t, f (a * s) ∂lebesgueNNReal) := by
            congr 1
            rw [setIntegral_Ioc_comp_const_mul_left ha hf.measurable, smul_smul,
              mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr ha.ne'), one_smul]
      _ = (c * (a : ℝ)) • ∫ s in Set.Ioc 0 t, f (a * s) ∂lebesgueNNReal := by rw [smul_smul]
      _ = ∫ s in Set.Ioc 0 t, (c * (a : ℝ)) • f (a * s) ∂lebesgueNNReal := by rw [← integral_smul]

/-- The inverse of the density change of variables: a density of `s ↦ c • x (a * s)` gives a
density of `x` when `a > 0` and `c ≠ 0`. -/
private lemma isCameronMartinDensity_comp_mul_left_smul_inv {d : ℕ} {a : ℝ≥0} (ha : 0 < a)
    {c : ℝ} (hc : c ≠ 0) {f x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hf : IsCameronMartinDensity f (fun s => c • x (a * s))) :
    IsCameronMartinDensity (fun s => (c⁻¹ * ((a⁻¹ : ℝ≥0) : ℝ)) • f (a⁻¹ * s)) x := by
  have h := isCameronMartinDensity_comp_mul_smul (a := a⁻¹) (inv_pos.mpr ha) (c := c⁻¹) hf
  have hfun : (fun s : ℝ≥0 => c⁻¹ • (fun t : ℝ≥0 => c • x (a * t)) (a⁻¹ * s)) = x := by
    funext s
    simp only [smul_smul, inv_mul_cancel₀ hc, one_smul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rwa [hfun] at h

/-- The energy is infinite when a path has no Cameron–Martin density. -/
private lemma pathEnergy_eq_top_of_not_exists_isCameronMartinDensity {d : ℕ}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (h : ¬ ∃ f, IsCameronMartinDensity f x) : pathEnergy x = ∞ := by
  by_contra hx
  have hlt : pathEnergy x < ∞ := lt_top_iff_ne_top.mpr hx
  obtain ⟨f, hf, -⟩ := (pathEnergy_lt_top_iff x).mp hlt
  exact h ⟨f, hf⟩

/-- Scaling a path by `c` and speeding up time by `a > 0` scales its energy by `c² a`. -/
theorem pathEnergy_comp_mul_smul {d : ℕ} {a : ℝ≥0} (ha : 0 < a) (c : ℝ)
    (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) :
    pathEnergy (fun s => c • x (a * s)) =
      ENNReal.ofReal (c ^ 2) * (a : ℝ≥0∞) * pathEnergy x := by
  by_cases hden : ∃ f, IsCameronMartinDensity f x
  · obtain ⟨f, hf⟩ := hden
    have hf' : IsCameronMartinDensity (fun s => (c * (a : ℝ)) • f (a * s))
        (fun s => c • x (a * s)) :=
      isCameronMartinDensity_comp_mul_smul ha c hf
    rw [pathEnergy_eq_of_isCameronMartinDensity hf', pathEnergy_eq_of_isCameronMartinDensity hf]
    have hnorm : (fun s : ℝ≥0 => ‖(c * (a : ℝ)) • f (a * s)‖ₑ ^ 2) =
        fun s => ENNReal.ofReal (c ^ 2) * (a : ℝ≥0∞) ^ 2 * ‖f (a * s)‖ₑ ^ 2 := by
      funext s
      rw [enorm_smul, mul_pow]
      have hcoef : ‖(c * (a : ℝ) : ℝ)‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) * (a : ℝ≥0∞) ^ 2 := by
        rw [enorm_mul, mul_pow]
        congr 1
        · rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg c), sq_abs]
        · rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg a.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      rw [hcoef]
    have hmeas : Measurable (fun s : ℝ≥0 => ‖f (a * s)‖ₑ ^ 2) :=
      (hf.measurable.comp (measurable_const_mul a)).enorm.pow_const 2
    rw [hnorm, lintegral_const_mul (ENNReal.ofReal (c ^ 2) * (a : ℝ≥0∞) ^ 2) hmeas]
    rw [lintegral_comp_const_mul_left ha (hf.measurable.enorm.pow_const 2)]
    have ha0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
    have hatop : (a : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    have hscalar : ENNReal.ofReal (c ^ 2) * (a : ℝ≥0∞) ^ 2 *
        (((a⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ u, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal) =
        ENNReal.ofReal (c ^ 2) * (a : ℝ≥0∞) * ∫⁻ u, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal := by
      rw [ENNReal.coe_inv ha.ne']
      have h1 : (a : ℝ≥0∞) ^ 2 * ((a : ℝ≥0∞)⁻¹ * ∫⁻ u, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal) =
          (a : ℝ≥0∞) * ∫⁻ u, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal := by
        rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel_right ha0 hatop]
      rw [mul_assoc, h1, ← mul_assoc]
    rw [hscalar, mul_div_assoc]
  · by_cases hc : c = 0
    · subst hc
      have hz : (fun s : ℝ≥0 => (0 : ℝ) • x (a * s)) = 0 := by
        funext s
        simp
      rw [hz, pathEnergy_zero]
      simp
    · have hno : ¬ ∃ g, IsCameronMartinDensity g (fun s => c • x (a * s)) := by
        rintro ⟨g, hg⟩
        exact hden ⟨_, isCameronMartinDensity_comp_mul_left_smul_inv ha hc hg⟩
      have hx_inf : pathEnergy x = ∞ := pathEnergy_eq_top_of_not_exists_isCameronMartinDensity hden
      have hy_inf : pathEnergy (fun s => c • x (a * s)) = ∞ :=
        pathEnergy_eq_top_of_not_exists_isCameronMartinDensity hno
      rw [hx_inf, hy_inf]
      have hc2 : 0 < c ^ 2 := by
        rw [← sq_abs]
        exact pow_pos (abs_pos.mpr hc) 2
      have hc0 : ENNReal.ofReal (c ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hc2).ne'
      have ha0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
      have hca0 : ENNReal.ofReal (c ^ 2) * (a : ℝ≥0∞) ≠ 0 := mul_ne_zero hc0 ha0
      rw [ENNReal.mul_top hca0]

/-- Check of `strassenSet`: a continuous path is in the Strassen set if and only if its energy is at
most `1 / 2`. -/
theorem mem_strassenSet_iff {d : ℕ} {x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} :
    x ∈ strassenSet d ↔ pathEnergy x ≤ 1 / 2 := by
  constructor
  · rintro ⟨f, hf, hfint⟩
    rw [pathEnergy_eq_of_isCameronMartinDensity hf]
    exact ENNReal.div_le_div_right hfint 2
  · intro hx
    have hfin : pathEnergy (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) < ∞ :=
      lt_of_le_of_lt hx (by norm_num)
    obtain ⟨f, hf, -⟩ := (pathEnergy_lt_top_iff (x : ℝ≥0 → EuclideanSpace ℝ (Fin d))).mp hfin
    refine ⟨f, hf, ?_⟩
    rw [pathEnergy_eq_of_isCameronMartinDensity hf] at hx
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))] at hx
    have hhalf : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
      rw [ENNReal.div_eq_inv_mul, mul_one]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    rwa [hhalf] at hx

/-- Step for [kallenberg2021], Theorem 24.18: if `a > 0` and `c ^ 2 * a ≤ 1`, the map
`x ↦ c • x (a ·)` maps the Strassen set into itself. -/
theorem smul_comp_mul_mem_strassenSet {d : ℕ} {a : ℝ≥0} (ha : 0 < a) (c : ℝ)
    (hca : c ^ 2 * (a : ℝ) ≤ 1) {x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hx : x ∈ strassenSet d) :
    (⟨fun s : ℝ≥0 => c • x (a * s), by fun_prop⟩ : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ∈
      strassenSet d := by
  rw [mem_strassenSet_iff]
  have hfun : ((⟨fun s : ℝ≥0 => c • x (a * s), by fun_prop⟩ :
      C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : ℝ≥0 → EuclideanSpace ℝ (Fin d)) =
      fun s : ℝ≥0 => c • (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (a * s) := rfl
  rw [hfun, pathEnergy_comp_mul_smul ha c (x : ℝ≥0 → EuclideanSpace ℝ (Fin d))]
  have hcoef_le : ENNReal.ofReal (c ^ 2) * (a : ℝ≥0∞) ≤ 1 := by
    have h1 : ENNReal.ofReal (c ^ 2) * (a : ℝ≥0∞) = ENNReal.ofReal (c ^ 2 * (a : ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_mul (sq_nonneg c)]
    rw [h1, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hca
  calc ENNReal.ofReal (c ^ 2) * (a : ℝ≥0∞) * pathEnergy x
      ≤ 1 * pathEnergy x := mul_le_mul_left hcoef_le _
    _ = pathEnergy x := one_mul _
    _ ≤ 1 / 2 := mem_strassenSet_iff.mp hx

/-- Every path `x` in the Strassen set satisfies `‖x s‖ ≤ √s`. -/
theorem norm_le_sqrt_of_mem_strassenSet {d : ℕ} {x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hx : x ∈ strassenSet d) (s : ℝ≥0) :
    ‖x s‖ ≤ Real.sqrt (s : ℝ) := by
  have hE : pathEnergy x ≤ 1 / 2 := mem_strassenSet_iff.mp hx
  have hfin : pathEnergy (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) < ∞ :=
    lt_of_le_of_lt hE (by norm_num)
  refine (norm_le_sqrt_mul_pathEnergy hfin s).trans (Real.sqrt_le_sqrt ?_)
  have hEreal : (pathEnergy (x : ℝ≥0 → EuclideanSpace ℝ (Fin d))).toReal ≤ ((1 / 2 : ℝ≥0∞)).toReal :=
    ENNReal.toReal_mono (by norm_num) hE
  norm_num at hEreal
  nlinarith [hEreal, NNReal.coe_nonneg s]

/-- Step for [kallenberg2021], Theorem 24.18: if `x` is in the Strassen set and `0 ≤ r < 1`, the
energy of `r x` is smaller than `1 / 2`. -/
theorem pathEnergy_smul_lt_half {d : ℕ} {x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hx : x ∈ strassenSet d) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    pathEnergy (r • x) < 1 / 2 := by
  have hE : pathEnergy x ≤ 1 / 2 := mem_strassenSet_iff.mp hx
  have hcoe : ((r • x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : ℝ≥0 → EuclideanSpace ℝ (Fin d)) =
      r • (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) := by simp
  rw [hcoe, pathEnergy_smul]
  have hr_enorm : ‖r‖ₑ = ENNReal.ofReal r := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg h0]
  rw [hr_enorm, ← ENNReal.ofReal_pow h0]
  have hlt1 : ENNReal.ofReal (r ^ 2) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact pow_lt_one₀ h0 h1 (by norm_num)
  have hhalf0 : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hhalftop : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  calc ENNReal.ofReal (r ^ 2) * pathEnergy x
      ≤ ENNReal.ofReal (r ^ 2) * (1 / 2) := mul_le_mul_right hE _
    _ < 1 * (1 / 2) := ENNReal.mul_lt_mul_left hhalf0 hhalftop hlt1
    _ = 1 / 2 := one_mul _

/-- [kallenberg2021], Theorem 24.18: in dimension one, the supremum of `x 1` over the Strassen
set is `1`. -/
theorem iSup_strassenSet_apply_one : ⨆ x ∈ strassenSet 1, ((x 1 0 : ℝ) : EReal) = 1 := by
  apply le_antisymm
  · refine iSup₂_le fun x hx => ?_
    have hnorm := norm_le_sqrt_of_mem_strassenSet hx 1
    have hcoord : |(x 1 0 : ℝ)| ≤ ‖x 1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x := x 1) (0 : Fin 1)
    have hreal : x 1 0 ≤ 1 := by
      calc x 1 0 ≤ |(x 1 0 : ℝ)| := le_abs_self _
        _ ≤ ‖x 1‖ := hcoord
        _ ≤ Real.sqrt (1 : ℝ) := hnorm
        _ = 1 := Real.sqrt_one
    simpa using EReal.coe_le_coe hreal
  · let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let x₀ : C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) :=
      ⟨fun s => (min (s : ℝ) 1) • e₀, by fun_prop⟩
    let f₀ : ℝ≥0 → EuclideanSpace ℝ (Fin 1) := (Set.Ioc 0 1).indicator (fun _ => e₀)
    have he₀_norm : ‖e₀‖ = 1 := by
      simp [e₀]
    have he₀_enorm : ‖e₀‖ₑ = 1 := by
      rw [← ofReal_norm, he₀_norm]
      simp
    have hnorm_f₀ : (fun s : ℝ≥0 => ‖f₀ s‖ₑ ^ 2) =
        (Set.Ioc 0 1).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext s
      by_cases hs : s ∈ Set.Ioc 0 1
      · simp [f₀, hs, he₀_enorm]
      · simp [f₀, hs]
    have hf₀ : IsCameronMartinDensity f₀ x₀ := by
      refine ⟨?_, ?_, ?_⟩
      · change Measurable ((Set.Ioc 0 1).indicator (fun _ => e₀))
        exact measurable_const.indicator measurableSet_Ioc
      · intro t
        have hsub : Set.Ioc 0 t ∩ Set.Ioc 0 1 = Set.Ioc 0 (min t 1) := by
          ext s
          simp only [Set.mem_inter_iff, Set.mem_Ioc]
          constructor
          · rintro ⟨⟨h0, ht⟩, _, h1⟩
            exact ⟨h0, le_min ht h1⟩
          · rintro ⟨h0, hmin⟩
            exact ⟨⟨h0, hmin.trans (min_le_left _ _)⟩, h0, hmin.trans (min_le_right _ _)⟩
        rw [hnorm_f₀, setLIntegral_indicator measurableSet_Ioc, Set.inter_comm, hsub,
          setLIntegral_one, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        simp
      · intro t
        have hsub : Set.Ioc 0 t ∩ Set.Ioc 0 1 = Set.Ioc 0 (min t 1) := by
          ext s
          simp only [Set.mem_inter_iff, Set.mem_Ioc]
          constructor
          · rintro ⟨⟨h0, ht⟩, _, h1⟩
            exact ⟨h0, le_min ht h1⟩
          · rintro ⟨h0, hmin⟩
            exact ⟨⟨h0, hmin.trans (min_le_left _ _)⟩, h0, hmin.trans (min_le_right _ _)⟩
        have h1 : ∫ s in Set.Ioc 0 t, f₀ s ∂lebesgueNNReal =
            ∫ s in Set.Ioc 0 t ∩ Set.Ioc 0 1, e₀ ∂lebesgueNNReal := by
          change ∫ s in Set.Ioc 0 t, (Set.Ioc 0 1).indicator (fun _ => e₀) s ∂lebesgueNNReal = _
          rw [setIntegral_indicator measurableSet_Ioc]
        rw [h1, hsub, setIntegral_const]
        have hreal : lebesgueNNReal.real (Set.Ioc 0 (min t 1)) = min (t : ℝ) 1 := by
          rw [Measure.real, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
          have hsub0 : ((min t 1 : ℝ≥0) : ℝ≥0∞) - ((0 : ℝ≥0) : ℝ≥0∞) =
              ((min t 1 : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.coe_zero, tsub_zero]
          rw [hsub0, ENNReal.coe_toReal]
          exact NNReal.coe_min t 1
        rw [hreal]
        rfl
    have hx₀_mem : x₀ ∈ strassenSet 1 := by
      refine ⟨f₀, hf₀, ?_⟩
      rw [hnorm_f₀, lintegral_indicator measurableSet_Ioc, setLIntegral_one,
        Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp
    have hx₀_val : x₀ 1 0 = 1 := by
      simp [x₀, e₀]
    refine le_iSup₂_of_le x₀ hx₀_mem ?_
    rw [hx₀_val]
    simp

end Kallenberg.Internal.LargeDeviations
