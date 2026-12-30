/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.BrownianCalculus.BrownianPathChecks
public import Kallenberg.Internal.JumpProcess.Points
public import Mathlib.Order.Interval.Set.Union

/-! # Auxiliary results: Densities and energies of paths, polygonal paths

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.LargeDeviationChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LargeDeviations

/-- Check of `pathAction`: the action is computed with any density of the path, since two densities
of the same path agree almost everywhere. -/
theorem pathAction_eq_of_isCameronMartinDensity {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f x) :
    pathAction b x = (∫⁻ s, ‖f s - b (x s)‖ₑ ^ 2 ∂lebesgueNNReal) / 2 := by
  refine le_antisymm (iInf₂_le f hf) ?_
  refine le_iInf₂ fun g hg => ?_
  have hgf : g =ᵐ[lebesgueNNReal] f :=
    (Kallenberg.Internal.BrownianCalculus.continuous_and_ae_eq_of_isCameronMartinDensity hg).2.2.2 f hf
  have hcongr : (fun s => ‖g s - b (x s)‖ₑ ^ 2) =ᵐ[lebesgueNNReal]
      (fun s => ‖f s - b (x s)‖ₑ ^ 2) := by
    filter_upwards [hgf] with s hs
    rw [hs]
  rw [lintegral_congr_ae hcongr]

/-- Check of `pathAction`: the action without drift is the energy. -/
theorem pathAction_zero {d : ℕ} (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) :
    pathAction 0 x = pathEnergy x := by
  unfold pathAction pathEnergy
  simp [sub_zero]

/-- Check of `pathEnergy`: the energy of a path on `[0, T]` is half the integral over `[0, T]` of
`|f|²`, for any density `f` of the path. -/
theorem pathEnergy_iicExtend_eq {d : ℕ} {T : ℝ≥0}
    {x : Set.Iic T → EuclideanSpace ℝ (Fin d)} {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) (hf2 : ∫⁻ s in Set.Ioc 0 T, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞)
    (hx : ∀ t : Set.Iic T, x t = ∫ s in Set.Ioc 0 (t : ℝ≥0), f s ∂lebesgueNNReal) :
    pathEnergy (Set.IicExtend x) = (∫⁻ s in Set.Ioc 0 T, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal) / 2 := by
  let g : ℝ≥0 → EuclideanSpace ℝ (Fin d) := (Set.Ioc 0 T).indicator f
  have hg_meas : Measurable g := hf.indicator measurableSet_Ioc
  have hnorm : (fun s => ‖g s‖ₑ ^ 2) = (Set.Ioc 0 T).indicator (fun s => ‖f s‖ₑ ^ 2) := by
    funext s
    by_cases hs : s ∈ Set.Ioc 0 T
    · simp [g, hs]
    · simp [g, hs]
  have hg_lt : ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖g s‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by
    intro t
    rw [hnorm, setLIntegral_indicator measurableSet_Ioc, Set.inter_comm]
    have hsub : Set.Ioc 0 t ∩ Set.Ioc 0 T = Set.Ioc 0 (min t T) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h0, ht⟩, _, hT⟩
        exact ⟨h0, le_min ht hT⟩
      · rintro ⟨h0, hmin⟩
        exact ⟨⟨h0, hmin.trans (min_le_left _ _)⟩, h0, hmin.trans (min_le_right _ _)⟩
    rw [hsub]
    exact (lintegral_mono_set (Set.Ioc_subset_Ioc_right (min_le_right _ _))).trans_lt hf2
  have hg_eq : ∀ t : ℝ≥0, Set.IicExtend x t = ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal := by
    intro t
    have hI : Set.IicExtend x t = x ⟨min t T, min_le_right t T⟩ := by
      show x ⟨min T t, min_le_left T t⟩ = x ⟨min t T, min_le_right t T⟩
      exact congrArg x (Subtype.ext (min_comm T t))
    rw [hI, hx ⟨min t T, min_le_right t T⟩]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Set.Ioc 0 t ∩ Set.Ioc 0 T = Set.Ioc 0 (min t T) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h0, ht⟩, _, hT⟩
        exact ⟨h0, le_min ht hT⟩
      · rintro ⟨h0, hmin⟩
        exact ⟨⟨h0, hmin.trans (min_le_left _ _)⟩, h0, hmin.trans (min_le_right _ _)⟩
    rw [hsub]
  have hg : IsCameronMartinDensity g (Set.IicExtend x) :=
    ⟨hg_meas, hg_lt, hg_eq⟩
  rw [← pathAction_zero, pathAction_eq_of_isCameronMartinDensity hg]
  congr 1
  simp only [Pi.zero_apply, sub_zero]
  rw [hnorm, lintegral_indicator measurableSet_Ioc]

/-! ### Integration of a density and pointwise estimates -/

/-- A density of a path is Bochner integrable on every `(0, t]`. -/
private lemma integrableOn_Ioc_of_isCameronMartinDensity {d : ℕ}
    {f x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f x) (t : ℝ≥0) :
    IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal :=
  (Kallenberg.Internal.BrownianCalculus.continuous_and_ae_eq_of_isCameronMartinDensity hf).2.2.1 t

/-- The energy of a path is half the integral of `|f|²` for any of its densities. -/
theorem pathEnergy_eq_of_isCameronMartinDensity {d : ℕ}
    {f x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f x) :
    pathEnergy x = (∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal) / 2 := by
  rw [← pathAction_zero, pathAction_eq_of_isCameronMartinDensity hf]
  simp [sub_zero]

/-- If `f` is a density of `x`, the increment of `x` over `(s, t]` is the integral of `f` there. -/
theorem sub_eq_setIntegral_of_isCameronMartinDensity {d : ℕ}
    {f x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f x)
    {s t : ℝ≥0} (hst : s ≤ t) :
    x t - x s = ∫ u in Set.Ioc s t, f u ∂lebesgueNNReal := by
  have hint := integrableOn_Ioc_of_isCameronMartinDensity hf
  have hunion : Set.Ioc 0 t = Set.Ioc 0 s ∪ Set.Ioc s t := by
    ext u
    simp only [Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro ⟨h0, ht⟩
      by_cases hs : u ≤ s
      · exact Or.inl ⟨h0, hs⟩
      · exact Or.inr ⟨lt_of_not_ge hs, ht⟩
    · rintro (⟨h0, hs⟩ | ⟨hsu, ht⟩)
      · exact ⟨h0, hs.trans hst⟩
      · exact ⟨lt_of_le_of_lt s.coe_nonneg hsu, ht⟩
  have hsub : Set.Ioc s t ⊆ Set.Ioc 0 t := by
    intro u hu
    exact ⟨lt_of_le_of_lt s.coe_nonneg hu.1, hu.2⟩
  have hdisj : Disjoint (Set.Ioc 0 s) (Set.Ioc s t) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    exact not_lt_of_ge h1.2 h2.1
  have hsum : ∫ u in Set.Ioc 0 t, f u ∂lebesgueNNReal =
      (∫ u in Set.Ioc 0 s, f u ∂lebesgueNNReal) + ∫ u in Set.Ioc s t, f u ∂lebesgueNNReal := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc (hint s) ((hint t).mono_set hsub)]
  rw [hf.eq_integral t, hf.eq_integral s, hsum, add_sub_cancel_left]

/-- Cauchy–Schwarz for a path and its density: the squared increment is bounded by the length of
the interval times the integral of `|f|²`. -/
theorem enorm_sub_sq_le_of_isCameronMartinDensity {d : ℕ}
    {f x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f x)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ‖x t - x s‖ₑ ^ 2 ≤
      ((t - s : ℝ≥0) : ℝ≥0∞) * ∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal := by
  have hsub : Set.Ioc s t ⊆ Set.Ioc 0 t := by
    intro u hu
    exact ⟨lt_of_le_of_lt s.coe_nonneg hu.1, hu.2⟩
  have hint : IntegrableOn f (Set.Ioc s t) lebesgueNNReal :=
    (integrableOn_Ioc_of_isCameronMartinDensity hf t).mono_set hsub
  have hnorm : ‖x t - x s‖ ≤ ∫ u in Set.Ioc s t, ‖f u‖ ∂lebesgueNNReal := by
    rw [sub_eq_setIntegral_of_isCameronMartinDensity hf hst]
    exact norm_integral_le_integral_norm f
  have hE : ‖x t - x s‖ₑ ≤ ∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ∂lebesgueNNReal := by
    calc ‖x t - x s‖ₑ = ENNReal.ofReal ‖x t - x s‖ := by simp
      _ ≤ ENNReal.ofReal (∫ u in Set.Ioc s t, ‖f u‖ ∂lebesgueNNReal) :=
          ENNReal.ofReal_le_ofReal hnorm
      _ = ∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ∂lebesgueNNReal :=
          ofReal_integral_norm_eq_lintegral_enorm hint
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq
    (lebesgueNNReal.restrict (Set.Ioc s t)) Real.HolderConjugate.two_two
    (f := fun u => ‖f u‖ₑ) (g := fun _ => (1 : ℝ≥0∞))
    hf.measurable.enorm.aemeasurable aemeasurable_const
  have hcs' : ∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ∂lebesgueNNReal ≤
      (∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ^ (2 : ℝ) ∂lebesgueNNReal) ^ (1 / 2 : ℝ) *
        (∫⁻ u in Set.Ioc s t, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂lebesgueNNReal) ^ (1 / 2 : ℝ) := by
    simpa only [Pi.mul_apply, mul_one] using hcs
  have h1 : ∫⁻ u in Set.Ioc s t, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂lebesgueNNReal =
      ((t - s : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.one_rpow, setLIntegral_one, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    rfl
  have hsq : ∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ^ (2 : ℝ) ∂lebesgueNNReal =
      ∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal := by
    simp
  have hbound : ‖x t - x s‖ₑ ≤
      (∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal) ^ (1 / 2 : ℝ) *
        ((t - s : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    calc ‖x t - x s‖ₑ ≤ ∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ∂lebesgueNNReal := hE
      _ ≤ (∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ^ (2 : ℝ) ∂lebesgueNNReal) ^ (1 / 2 : ℝ) *
          (∫⁻ u in Set.Ioc s t, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂lebesgueNNReal) ^ (1 / 2 : ℝ) := hcs'
      _ = _ := by rw [h1, hsq]
  calc ‖x t - x s‖ₑ ^ 2 ≤
        ((∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal) ^ (1 / 2 : ℝ) *
          ((t - s : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left' hbound 2
    _ = (∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal) * ((t - s : ℝ≥0) : ℝ≥0∞) := by
        rw [mul_pow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_natCast _ 2]
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num
    _ = ((t - s : ℝ≥0) : ℝ≥0∞) * ∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal := by
        rw [mul_comm]

/-- The squared increment of a path is bounded by the length of the interval times twice its
energy. -/
theorem enorm_sub_sq_le_mul_pathEnergy_of_isCameronMartinDensity {d : ℕ}
    {f x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f x)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ‖x t - x s‖ₑ ^ 2 ≤ ((t - s : ℝ≥0) : ℝ≥0∞) * (2 * pathEnergy x) := by
  calc ‖x t - x s‖ₑ ^ 2
      ≤ ((t - s : ℝ≥0) : ℝ≥0∞) * ∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal :=
        enorm_sub_sq_le_of_isCameronMartinDensity hf hst
    _ ≤ ((t - s : ℝ≥0) : ℝ≥0∞) * ∫⁻ u, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal := by
        have hmono : ∫⁻ u in Set.Ioc s t, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal ≤
            ∫⁻ u, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal :=
          setLIntegral_le_lintegral (Set.Ioc s t) (fun u => ‖f u‖ₑ ^ 2)
        exact mul_le_mul_right hmono ((t - s : ℝ≥0) : ℝ≥0∞)
    _ = ((t - s : ℝ≥0) : ℝ≥0∞) * (2 * pathEnergy x) := by
        congr 1
        rw [pathEnergy_eq_of_isCameronMartinDensity hf, mul_comm (2 : ℝ≥0∞)]
        exact (ENNReal.div_mul_cancel (a := (2 : ℝ≥0∞))
          (b := ∫⁻ u, ‖f u‖ₑ ^ 2 ∂lebesgueNNReal) (by norm_num) (by norm_num)).symm

/-- The energy is finite if and only if the path has a density in `L²(λ)`. -/
theorem pathEnergy_lt_top_iff {d : ℕ} (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) :
    pathEnergy x < ∞ ↔ ∃ f, IsCameronMartinDensity f x ∧
      ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by
  constructor
  · intro hx
    unfold pathEnergy at hx
    simp only [iInf_lt_top] at hx
    obtain ⟨f, hf, hfin⟩ := hx
    refine ⟨f, hf, ?_⟩
    have hmul : ((∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal) / 2) * 2 < ∞ :=
      ENNReal.mul_lt_top hfin (by norm_num)
    rwa [ENNReal.div_mul_cancel (a := (2 : ℝ≥0∞))
      (b := ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal) (by norm_num) (by norm_num)] at hmul
  · rintro ⟨f, hf, hfin⟩
    refine (iInf₂_le f hf).trans_lt ?_
    exact ENNReal.div_lt_top hfin.ne (by norm_num)

/-- The constant zero path has zero energy. -/
theorem pathEnergy_zero {d : ℕ} :
    pathEnergy (0 : ℝ≥0 → EuclideanSpace ℝ (Fin d)) = 0 := by
  have h : IsCameronMartinDensity (0 : ℝ≥0 → EuclideanSpace ℝ (Fin d))
      (0 : ℝ≥0 → EuclideanSpace ℝ (Fin d)) := by
    refine ⟨measurable_const, ?_, ?_⟩
    · intro t
      simp
    · intro t
      simp
  rw [pathEnergy_eq_of_isCameronMartinDensity h]
  simp

/-- Scaling a path by a real scalar scales its densities. -/
theorem isCameronMartinDensity_smul {d : ℕ} (c : ℝ)
    {f x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f x) :
    IsCameronMartinDensity (c • f) (c • x) := by
  refine ⟨hf.measurable.const_smul c, ?_, ?_⟩
  · intro t
    have h := hf.lintegral_lt_top t
    calc ∫⁻ s in Set.Ioc 0 t, ‖(c • f) s‖ₑ ^ 2 ∂lebesgueNNReal
        = ∫⁻ s in Set.Ioc 0 t, ‖(c : ℝ)‖ₑ ^ 2 * ‖f s‖ₑ ^ 2 ∂lebesgueNNReal := by
          refine lintegral_congr fun s => ?_
          simp only [Pi.smul_apply, enorm_smul, mul_pow]
      _ = ‖(c : ℝ)‖ₑ ^ 2 * ∫⁻ s in Set.Ioc 0 t, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal := by
          rw [lintegral_const_mul _ (hf.measurable.enorm.pow_const 2)]
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top (enorm_lt_top (x := (c : ℝ)))) h
  · intro t
    show c • x t = ∫ s in Set.Ioc 0 t, c • f s ∂lebesgueNNReal
    rw [hf.eq_integral t, integral_smul]

/-- The energy scales quadratically under scalar multiplication. -/
theorem pathEnergy_smul {d : ℕ} (c : ℝ) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) :
    pathEnergy (c • x) = ‖(c : ℝ)‖ₑ ^ 2 * pathEnergy x := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, enorm_zero, zero_pow two_ne_zero, zero_mul, pathEnergy_zero]
  · by_cases hden : ∃ f, IsCameronMartinDensity f x
    · obtain ⟨f, hf⟩ := hden
      have hcf : IsCameronMartinDensity (c • f) (c • x) := isCameronMartinDensity_smul c hf
      rw [pathEnergy_eq_of_isCameronMartinDensity hcf, pathEnergy_eq_of_isCameronMartinDensity hf]
      have hnorm : (fun s => ‖(c • f) s‖ₑ ^ 2) =
          fun s => ‖(c : ℝ)‖ₑ ^ 2 * ‖f s‖ₑ ^ 2 := by
        funext s
        simp only [Pi.smul_apply, enorm_smul, mul_pow]
      rw [hnorm, lintegral_const_mul _ (hf.measurable.enorm.pow_const 2)]
      rw [mul_div_assoc]
    · have hno : ¬ ∃ g, IsCameronMartinDensity g (c • x) := by
        rintro ⟨g, hg⟩
        refine hden ⟨c⁻¹ • g, ?_⟩
        have h1 := isCameronMartinDensity_smul c⁻¹ hg
        have hinv : c⁻¹ * c = (1 : ℝ) := inv_mul_cancel₀ hc
        simpa [smul_smul, hinv] using h1
      have hx : pathEnergy x = ∞ := by
        by_contra h
        obtain ⟨f, hf, -⟩ := (pathEnergy_lt_top_iff x).mp (lt_top_iff_ne_top.mpr h)
        exact hden ⟨f, hf⟩
      have hcx : pathEnergy (c • x) = ∞ := by
        by_contra h
        obtain ⟨g, hg, -⟩ := (pathEnergy_lt_top_iff (c • x)).mp (lt_top_iff_ne_top.mpr h)
        exact hno ⟨g, hg⟩
      rw [hx, hcx]
      have hc0 : ‖(c : ℝ)‖ₑ ^ 2 ≠ 0 := pow_ne_zero 2 (enorm_ne_zero.mpr hc)
      exact (ENNReal.mul_top hc0).symm

/-- If the energy is finite, the increment over `(s, t]` is bounded by `√(2 (t - s) E)`. -/
theorem norm_sub_le_sqrt_mul_pathEnergy {d : ℕ} {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : pathEnergy x < ∞) {s t : ℝ≥0} (hst : s ≤ t) :
    ‖x t - x s‖ ≤ Real.sqrt (2 * ((t - s : ℝ≥0) : ℝ) * (pathEnergy x).toReal) := by
  obtain ⟨f, hf, -⟩ := (pathEnergy_lt_top_iff x).mp hx
  have hsq := enorm_sub_sq_le_mul_pathEnergy_of_isCameronMartinDensity hf hst
  have hfin : ((t - s : ℝ≥0) : ℝ≥0∞) * (2 * pathEnergy x) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top (by norm_num) hx.ne)
  have hreal : ‖x t - x s‖ ^ 2 ≤
      2 * ((t - s : ℝ≥0) : ℝ) * (pathEnergy x).toReal := by
    have h := ENNReal.toReal_mono hfin hsq
    have hL : (‖x t - x s‖ₑ ^ 2).toReal = ‖x t - x s‖ ^ 2 := by
      rw [show ‖x t - x s‖ₑ = ENNReal.ofReal ‖x t - x s‖ by simp]
      rw [← ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) 2)]
    have hR : (((t - s : ℝ≥0) : ℝ≥0∞) * (2 * pathEnergy x)).toReal =
        2 * ((t - s : ℝ≥0) : ℝ) * (pathEnergy x).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_mul]
      norm_num
      ring
    rw [hL, hR] at h
    linarith
  exact Real.le_sqrt_of_sq_le hreal

/-- If the energy is finite, the value at time `t` is bounded by `√(2 t E)`. -/
theorem norm_le_sqrt_mul_pathEnergy {d : ℕ} {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : pathEnergy x < ∞) (t : ℝ≥0) :
    ‖x t‖ ≤ Real.sqrt (2 * (t : ℝ) * (pathEnergy x).toReal) := by
  obtain ⟨f, hf, -⟩ := (pathEnergy_lt_top_iff x).mp hx
  have hx0 : x 0 = 0 :=
    (Kallenberg.Internal.BrownianCalculus.continuous_and_ae_eq_of_isCameronMartinDensity hf).2.1
  have h := norm_sub_le_sqrt_mul_pathEnergy hx (s := 0) (t := t) zero_le
  simpa [hx0, sub_zero, tsub_zero] using h

/-- Stopping a path at `R` multiplies a density by the indicator of `(0, R]`. -/
theorem isCameronMartinDensity_stop {d : ℕ}
    {f x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f x) (R : ℝ≥0) :
    IsCameronMartinDensity ((Set.Ioc 0 R).indicator f) (fun t => x (min t R)) := by
  let g : ℝ≥0 → EuclideanSpace ℝ (Fin d) := (Set.Ioc 0 R).indicator f
  have hg_meas : Measurable g := hf.measurable.indicator measurableSet_Ioc
  have hnorm : (fun s => ‖g s‖ₑ ^ 2) = (Set.Ioc 0 R).indicator (fun s => ‖f s‖ₑ ^ 2) := by
    funext s
    by_cases hs : s ∈ Set.Ioc 0 R <;> simp [g, hs]
  have hg_lt : ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖g s‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by
    intro t
    rw [hnorm, setLIntegral_indicator measurableSet_Ioc]
    have hsub : Set.Ioc 0 R ∩ Set.Ioc 0 t = Set.Ioc 0 (min R t) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h0, hR⟩, _, ht⟩
        exact ⟨h0, le_min hR ht⟩
      · rintro ⟨h0, hmin⟩
        exact ⟨⟨h0, hmin.trans (min_le_left _ _)⟩, h0, hmin.trans (min_le_right _ _)⟩
    rw [hsub]
    exact (lintegral_mono_set (μ := lebesgueNNReal) (f := fun s => ‖f s‖ₑ ^ 2)
      (Set.Ioc_subset_Ioc_right (min_le_left _ _))).trans_lt (hf.lintegral_lt_top R)
  have hg_eq : ∀ t : ℝ≥0, (fun t => x (min t R)) t = ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal := by
    intro t
    show x (min t R) = _
    rw [hf.eq_integral (min t R), setIntegral_indicator measurableSet_Ioc]
    have hsub : Set.Ioc 0 t ∩ Set.Ioc 0 R = Set.Ioc 0 (min t R) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h0, ht⟩, _, hR⟩
        exact ⟨h0, le_min ht hR⟩
      · rintro ⟨h0, hmin⟩
        exact ⟨⟨h0, hmin.trans (min_le_left _ _)⟩, h0, hmin.trans (min_le_right _ _)⟩
    rw [hsub]
  exact ⟨hg_meas, hg_lt, hg_eq⟩

/-- Stopping a path at `R` does not increase its energy. -/
theorem pathEnergy_stop_le {d : ℕ} (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (R : ℝ≥0) :
    pathEnergy (fun t => x (min t R)) ≤ pathEnergy x := by
  by_cases hden : ∃ f, IsCameronMartinDensity f x
  · obtain ⟨f, hf⟩ := hden
    have hstop := isCameronMartinDensity_stop hf R
    rw [pathEnergy_eq_of_isCameronMartinDensity hstop, pathEnergy_eq_of_isCameronMartinDensity hf]
    have hnorm : (fun s => ‖((Set.Ioc 0 R).indicator f) s‖ₑ ^ 2) =
        (Set.Ioc 0 R).indicator (fun s => ‖f s‖ₑ ^ 2) := by
      funext s
      by_cases hs : s ∈ Set.Ioc 0 R <;> simp [hs]
    rw [hnorm, lintegral_indicator measurableSet_Ioc]
    have hmono : ∫⁻ s in Set.Ioc 0 R, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal ≤
        ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal :=
      setLIntegral_le_lintegral (Set.Ioc 0 R) (fun s => ‖f s‖ₑ ^ 2)
    exact ENNReal.div_le_div_right hmono 2
  · have hx : pathEnergy x = ∞ := by
      by_contra h
      obtain ⟨f, hf, -⟩ := (pathEnergy_lt_top_iff x).mp (lt_top_iff_ne_top.mpr h)
      exact hden ⟨f, hf⟩
    rw [hx]
    exact le_top

/-! ### Polygonal paths on a uniform grid -/

/-- The step size `T / N` of a uniform grid of `N` cells on `[0, T]`. -/
noncomputable def gridStep (T : ℝ≥0) (N : ℕ) : ℝ≥0 := T / (N : ℝ≥0)

/-- The step size is positive when `T > 0` and `N > 0`. -/
theorem gridStep_pos {T : ℝ≥0} {N : ℕ} (hT : 0 < T) (hN : 0 < N) : 0 < gridStep T N := by
  unfold gridStep
  exact div_pos hT (Nat.cast_pos.mpr hN)

/-- The `k`-th cell `(k T / N, (k + 1) T / N]` of the uniform grid. -/
def gridCell (T : ℝ≥0) (N : ℕ) (k : Fin N) : Set ℝ≥0 :=
  Set.Ioc (((k : ℕ) : ℝ≥0) * gridStep T N) ((((k : ℕ) : ℝ≥0) + 1) * gridStep T N)

/-- The piecewise constant density of a polygonal path with increments `v` on the uniform grid
of `N` cells on `[0, T]`. -/
noncomputable def polygonalDensity {d : ℕ} (T : ℝ≥0) (N : ℕ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ≥0 → EuclideanSpace ℝ (Fin d) :=
  fun s => ∑ k : Fin N, (gridCell T N k).indicator (fun _ => (gridStep T N)⁻¹ • v k) s

/-- The polygonal path with vertices `∑_{j < k} v_j` at the grid times `k T / N`, constant
after `T`; it is defined as the primitive of `polygonalDensity`. -/
noncomputable def polygonalPath {d : ℕ} (T : ℝ≥0) (N : ℕ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ≥0 → EuclideanSpace ℝ (Fin d) :=
  fun t => ∫ s in Set.Ioc 0 t, polygonalDensity T N v s ∂lebesgueNNReal

/-- The density of a polygonal path is measurable. -/
theorem measurable_polygonalDensity {d : ℕ} (T : ℝ≥0) (N : ℕ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) : Measurable (polygonalDensity T N v) := by
  unfold polygonalDensity gridCell
  exact Finset.measurable_sum Finset.univ fun k _ =>
    Measurable.indicator measurable_const measurableSet_Ioc

/-- Distinct grid cells are disjoint. -/
theorem gridCell_disjoint {T : ℝ≥0} {N : ℕ} {k l : Fin N} (hkl : k ≠ l) :
    Disjoint (gridCell T N k) (gridCell T N l) := by
  unfold gridCell
  rw [Set.disjoint_left]
  intro s hs hs'
  have hδ : 0 ≤ gridStep T N := zero_le
  rcases lt_or_gt_of_ne hkl with hkl | hlk
  · have hk : (k : ℕ) + 1 ≤ l := Nat.succ_le_of_lt hkl
    have hle : (((k : ℕ) : ℝ≥0) + 1) * gridStep T N ≤ (l : ℕ) * gridStep T N := by
      gcongr
      exact_mod_cast hk
    exact not_lt_of_ge (hs.2.trans hle) hs'.1
  · have hl : (l : ℕ) + 1 ≤ k := Nat.succ_le_of_lt hlk
    have hle : (((l : ℕ) : ℝ≥0) + 1) * gridStep T N ≤ (k : ℕ) * gridStep T N := by
      gcongr
      exact_mod_cast hl
    exact not_lt_of_ge (hs'.2.trans hle) hs.1

/-- The squared norm of the polygonal density is the sum of the squared norms on the cells. -/
theorem enorm_polygonalDensity_sq {d : ℕ} {T : ℝ≥0} {N : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) :
    ‖polygonalDensity T N v s‖ₑ ^ 2 =
      ∑ k : Fin N, (gridCell T N k).indicator
        (fun _ => ‖(gridStep T N)⁻¹ • v k‖ₑ ^ 2) s := by
  classical
  by_cases hmem : ∃ k : Fin N, s ∈ gridCell T N k
  · obtain ⟨k0, hk0⟩ := hmem
    have hsum : polygonalDensity T N v s = (gridStep T N)⁻¹ • v k0 := by
      unfold polygonalDensity
      rw [Finset.sum_eq_single k0]
      · rw [Set.indicator_of_mem hk0]
      · intro k _ hk
        rw [Set.indicator_of_notMem]
        intro hsk
        exact (Set.disjoint_left.mp (gridCell_disjoint hk)) hsk hk0
      · intro hnot
        exact absurd (Finset.mem_univ k0) hnot
    have hsum' : ∑ k : Fin N, (gridCell T N k).indicator
        (fun _ => ‖(gridStep T N)⁻¹ • v k‖ₑ ^ 2) s = ‖(gridStep T N)⁻¹ • v k0‖ₑ ^ 2 := by
      rw [Finset.sum_eq_single k0]
      · rw [Set.indicator_of_mem hk0]
      · intro k _ hk
        rw [Set.indicator_of_notMem]
        intro hsk
        exact (Set.disjoint_left.mp (gridCell_disjoint hk)) hsk hk0
      · intro hnot
        exact absurd (Finset.mem_univ k0) hnot
    rw [hsum, hsum']
  · have hzero : polygonalDensity T N v s = 0 := by
      unfold polygonalDensity
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Set.indicator_of_notMem]
      exact fun hsk => hmem ⟨k, hsk⟩
    have hzero' : ∑ k : Fin N, (gridCell T N k).indicator
        (fun _ => ‖(gridStep T N)⁻¹ • v k‖ₑ ^ 2) s = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Set.indicator_of_notMem]
      exact fun hsk => hmem ⟨k, hsk⟩
    rw [hzero, hzero']
    simp

/-- The polygonal path has the polygonal density as a Cameron–Martin density. -/
theorem isCameronMartinDensity_polygonalDensity {d : ℕ} {T : ℝ≥0} {N : ℕ}
    (hT : 0 < T) (hN : 0 < N) (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsCameronMartinDensity (polygonalDensity T N v) (polygonalPath T N v) := by
  have hδ : 0 < gridStep T N := gridStep_pos hT hN
  refine ⟨measurable_polygonalDensity T N v, ?_, fun t => rfl⟩
  intro t
  have hmeas : ∀ k : Fin N, Measurable ((gridCell T N k).indicator
      (fun _ => ‖(gridStep T N)⁻¹ • v k‖ₑ ^ 2)) := fun k =>
    Measurable.indicator measurable_const measurableSet_Ioc
  rw [show (fun s => ‖polygonalDensity T N v s‖ₑ ^ 2) =
      fun s => ∑ k : Fin N, (gridCell T N k).indicator
        (fun _ => ‖(gridStep T N)⁻¹ • v k‖ₑ ^ 2) s from funext (enorm_polygonalDensity_sq v)]
  rw [lintegral_finsetSum Finset.univ (fun k _ => hmeas k)]
  have hbound : ∀ k : Fin N,
      ∫⁻ s in Set.Ioc 0 t, (gridCell T N k).indicator
        (fun _ => ‖(gridStep T N)⁻¹ • v k‖ₑ ^ 2) s ∂lebesgueNNReal ≤
      ((gridStep T N : ℝ≥0) : ℝ≥0∞) * ‖(gridStep T N)⁻¹ • v k‖ₑ ^ 2 := by
    intro k
    have hcell_meas : MeasurableSet (gridCell T N k) := measurableSet_Ioc
    rw [setLIntegral_indicator hcell_meas, setLIntegral_const]
    have hsub : gridCell T N k ∩ Set.Ioc 0 t ⊆ gridCell T N k := Set.inter_subset_left
    have hmeas_sub : lebesgueNNReal (gridCell T N k ∩ Set.Ioc 0 t) ≤
        lebesgueNNReal (gridCell T N k) := measure_mono hsub
    have hcell : lebesgueNNReal (gridCell T N k) =
        ((gridStep T N : ℝ≥0) : ℝ≥0∞) := by
      unfold gridCell
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      have hright : (((k : ℕ) : ℝ≥0) + 1) * gridStep T N =
          ((k : ℕ) : ℝ≥0) * gridStep T N + gridStep T N := by ring
      rw [hright, ← ENNReal.coe_sub, add_tsub_cancel_left]
    calc ‖(gridStep T N)⁻¹ • v k‖ₑ ^ 2 * lebesgueNNReal (gridCell T N k ∩ Set.Ioc 0 t)
        ≤ ‖(gridStep T N)⁻¹ • v k‖ₑ ^ 2 * lebesgueNNReal (gridCell T N k) :=
          mul_le_mul_right hmeas_sub _
      _ = ((gridStep T N : ℝ≥0) : ℝ≥0∞) * ‖(gridStep T N)⁻¹ • v k‖ₑ ^ 2 := by
          rw [hcell, mul_comm]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ => hbound k) ?_
  refine ENNReal.sum_lt_top.mpr fun k _ => ?_
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
  exact ENNReal.pow_lt_top (enorm_lt_top (x := (gridStep T N)⁻¹ • v k))

/-- The length of the part of `(0, t]` in a cell `(a, a + δ]`, multiplied by `δ⁻¹`, is the
clamped cell weight `min 1 ((t - a) / δ)`. -/
private lemma cell_weight_nnreal {a t δ : ℝ≥0} (hδ : 0 < δ) :
    (min t (a + δ) - min t a) * δ⁻¹ = min 1 ((t - a) / δ) := by
  rw [div_eq_mul_inv]
  have hδinv : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
  rcases le_total t a with hta | hat
  · have htb : t ≤ a + δ := hta.trans (le_add_right le_rfl)
    rw [min_eq_left htb, min_eq_left hta, tsub_self, zero_mul, tsub_eq_zero_of_le hta]
    simp
  · rw [min_eq_right hat]
    rcases le_total t (a + δ) with htb | hbt
    · rw [min_eq_left htb]
      have hle : t - a ≤ δ := by
        have h := tsub_le_tsub_right htb a
        rwa [add_tsub_cancel_left] at h
      have hle' : (t - a) * δ⁻¹ ≤ 1 := by
        calc (t - a) * δ⁻¹ ≤ δ * δ⁻¹ := mul_le_mul_left hle δ⁻¹
          _ = 1 := hδinv
      rw [min_eq_right hle']
    · rw [min_eq_right hbt]
      have hge : 1 ≤ (t - a) * δ⁻¹ := by
        have h := tsub_le_tsub_right hbt a
        have hδle : δ ≤ t - a := by rwa [add_tsub_cancel_left] at h
        calc (1 : ℝ≥0) = δ * δ⁻¹ := hδinv.symm
          _ ≤ (t - a) * δ⁻¹ := mul_le_mul_left hδle δ⁻¹
      rw [min_eq_left hge, add_tsub_cancel_left, hδinv]

/-- The integral over `(0, t]` of the indicator of `(a, b]` times a constant. -/
private lemma setIntegral_Ioc_indicator_const {d : ℕ} {a b t : ℝ≥0} (hab : a ≤ b)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∫ s in Set.Ioc 0 t, (Set.Ioc a b).indicator (fun _ => w) s ∂lebesgueNNReal =
      (((min t b - min t a : ℝ≥0) : ℝ) • w) := by
  have hinter : Set.Ioc 0 t ∩ Set.Ioc a b = Set.Ioc (min t a) (min t b) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨h0, ht⟩, ha, hb⟩
      refine ⟨?_, ?_⟩
      · rcases le_total t a with hta | hat
        · rw [min_eq_left hta]
          exact lt_of_le_of_lt hta ha
        · rw [min_eq_right hat]
          exact ha
      · exact le_min ht hb
    · rintro ⟨hmin_lt, hmin_le⟩
      have hta : a < t := by
        by_contra h
        have hat : t ≤ a := le_of_not_gt h
        have htb : t ≤ b := hat.trans hab
        rw [min_eq_left hat] at hmin_lt
        rw [min_eq_left htb] at hmin_le
        exact not_lt_of_ge hmin_le hmin_lt
      have ha : a < u := by
        rwa [min_eq_right hta.le] at hmin_lt
      refine ⟨⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ a) ha, ?_⟩, ha, ?_⟩
      · exact le_trans hmin_le (min_le_left t b)
      · exact le_trans hmin_le (min_le_right t b)
  rw [setIntegral_indicator measurableSet_Ioc, hinter, setIntegral_const, measureReal_def,
    Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  rfl

/-- The primitive of the polygonal density is the clamped sum of the increments. -/
theorem integral_polygonalDensity {d : ℕ} {T : ℝ≥0} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, polygonalDensity T N v s ∂lebesgueNNReal =
      ∑ k : Fin N,
        (min 1 ((t - ((k : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N)) • v k := by
  have hδ : 0 < gridStep T N := gridStep_pos hT hN
  have hcell_meas : ∀ k : Fin N, MeasurableSet (gridCell T N k) := fun _ => measurableSet_Ioc
  have hint : ∀ k : Fin N, IntegrableOn ((gridCell T N k).indicator
      (fun _ => (gridStep T N)⁻¹ • v k)) (Set.Ioc 0 t) lebesgueNNReal := by
    intro k
    have hμ : lebesgueNNReal (gridCell T N k ∩ Set.Ioc 0 t) ≠ ∞ := by
      have hle : lebesgueNNReal (gridCell T N k ∩ Set.Ioc 0 t) ≤
          lebesgueNNReal (Set.Ioc 0 t) := measure_mono Set.inter_subset_right
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc] at hle
      simp only [ENNReal.coe_zero, tsub_zero] at hle
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    rw [integrableOn_indicator_iff (hcell_meas k).nullMeasurableSet]
    exact integrableOn_const hμ
  calc ∫ s in Set.Ioc 0 t, polygonalDensity T N v s ∂lebesgueNNReal
      = ∑ k : Fin N, ∫ s in Set.Ioc 0 t,
          (gridCell T N k).indicator (fun _ => (gridStep T N)⁻¹ • v k) s ∂lebesgueNNReal := by
        unfold polygonalDensity
        rw [integral_finsetSum Finset.univ (fun k _ => hint k)]
    _ = ∑ k : Fin N, ((((min t ((((k : ℕ) : ℝ≥0) + 1) * gridStep T N)
          - min t (((k : ℕ) : ℝ≥0) * gridStep T N) : ℝ≥0) : ℝ) •
          ((gridStep T N)⁻¹ • v k))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold gridCell
        have hle_cell : ((k : ℕ) : ℝ≥0) * gridStep T N ≤
            (((k : ℕ) : ℝ≥0) + 1) * gridStep T N := by
          rw [add_mul, one_mul]
          exact le_add_right le_rfl
        exact setIntegral_Ioc_indicator_const hle_cell ((gridStep T N)⁻¹ • v k)
    _ = ∑ k : Fin N,
        (min 1 ((t - ((k : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N)) • v k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        let a : ℝ≥0 := ((k : ℕ) : ℝ≥0) * gridStep T N
        have hright : (((k : ℕ) : ℝ≥0) + 1) * gridStep T N = a + gridStep T N := by
          unfold a; ring
        rw [hright]
        have hsmul : (((min t (a + gridStep T N) - min t a : ℝ≥0) : ℝ) •
              ((gridStep T N)⁻¹ • v k)) =
            (((min t (a + gridStep T N) - min t a : ℝ≥0) *
                (gridStep T N)⁻¹ : ℝ≥0) • v k) := by
          rw [NNReal.smul_def (gridStep T N)⁻¹, smul_smul, ← NNReal.coe_mul,
            ← NNReal.smul_def]
        rw [hsmul, cell_weight_nnreal hδ]

/-- The polygonal path is the clamped sum of the increments. -/
theorem polygonalPath_eq_sum {d : ℕ} {T : ℝ≥0} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    polygonalPath T N v t =
      ∑ k : Fin N,
        (min 1 ((t - ((k : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N)) • v k :=
  integral_polygonalDensity hT hN v t

/-- The weight of a cell before time `t` is `1` once the cell has ended. -/
private lemma polygonal_weight_eq_one_of_le {T : ℝ≥0} {N : ℕ} {j : Fin N} {t : ℝ≥0}
    (hδ : 0 < gridStep T N)
    (h : (((j : ℕ) : ℝ≥0) + 1) * gridStep T N ≤ t) :
    min 1 ((t - ((j : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N) = 1 := by
  have h' : ((j : ℕ) : ℝ≥0) * gridStep T N + gridStep T N ≤ t := by
    rwa [add_mul, one_mul] at h
  have hat : ((j : ℕ) : ℝ≥0) * gridStep T N ≤ t := by
    have hle : ((j : ℕ) : ℝ≥0) * gridStep T N ≤
        ((j : ℕ) : ℝ≥0) * gridStep T N + gridStep T N := le_add_right (le_refl _)
    exact hle.trans h'
  have hsub : gridStep T N ≤ t - ((j : ℕ) : ℝ≥0) * gridStep T N := by
    rw [le_tsub_iff_left hat]
    exact h'
  have hge : (1 : ℝ≥0) ≤ (t - ((j : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N := by
    rw [one_le_div hδ]
    exact hsub
  exact min_eq_left hge

/-- The weight of a cell is `0` before the cell starts. -/
private lemma polygonal_weight_eq_zero_of_le {T : ℝ≥0} {N : ℕ} {j : Fin N} {t : ℝ≥0}
    (h : t ≤ ((j : ℕ) : ℝ≥0) * gridStep T N) :
    min 1 ((t - ((j : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N) = 0 := by
  rw [tsub_eq_zero_of_le h, zero_div]
  simp

/-- Inside a cell, the weight is the unclamped affine ratio. -/
private lemma polygonal_weight_self {T : ℝ≥0} {N : ℕ} {j : Fin N} {t : ℝ≥0}
    (hδ : 0 < gridStep T N)
    (h : t ≤ (((j : ℕ) : ℝ≥0) + 1) * gridStep T N) :
    min 1 ((t - ((j : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N) =
      (t - ((j : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N := by
  have h' : t ≤ ((j : ℕ) : ℝ≥0) * gridStep T N + gridStep T N := by
    rwa [add_mul, one_mul] at h
  have hsub : t - ((j : ℕ) : ℝ≥0) * gridStep T N ≤ gridStep T N := by
    rw [tsub_le_iff_right, add_comm]
    exact h'
  have hle : (t - ((j : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N ≤ 1 := by
    rw [div_le_one hδ]
    exact hsub
  exact min_eq_right hle

/-- At the grid times `k T / N`, the polygonal path is the partial sum of the first `k`
increments. -/
theorem polygonalPath_grid {d : ℕ} {T : ℝ≥0} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ N) :
    polygonalPath T N v (((k : ℕ) : ℝ≥0) * gridStep T N) =
      ∑ j : Fin k, v ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
  rw [polygonalPath_eq_sum hT hN]
  have hδ : 0 < gridStep T N := gridStep_pos hT hN
  have hterm : ∀ j : Fin N,
      (min 1 (((((k : ℕ) : ℝ≥0) * gridStep T N) -
          ((j : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N) • v j) =
      (if (j : ℕ) < k then v j else 0) := by
    intro j
    by_cases hjk : (j : ℕ) < k
    · have h1 : (((j : ℕ) : ℝ≥0) + 1) * gridStep T N ≤
          ((k : ℕ) : ℝ≥0) * gridStep T N := by
        have hj1 : (((j : ℕ) : ℝ≥0) + 1) ≤ ((k : ℕ) : ℝ≥0) := by
          exact_mod_cast Nat.succ_le_of_lt hjk
        exact mul_le_mul_left hj1 _
      have hw := polygonal_weight_eq_one_of_le (j := j) (t := ((k : ℕ) : ℝ≥0) * gridStep T N) hδ h1
      simp only [hjk, ite_true, hw, one_smul]
    · have hsub : ((k : ℕ) : ℝ≥0) * gridStep T N -
          ((j : ℕ) : ℝ≥0) * gridStep T N = 0 := by
        have hle : k ≤ (j : ℕ) := le_of_not_gt hjk
        rw [← tsub_mul]
        have hz : ((k : ℕ) : ℝ≥0) - ((j : ℕ) : ℝ≥0) = 0 :=
          tsub_eq_zero_of_le (by exact_mod_cast hle)
        rw [hz, zero_mul]
      have hw : min 1 (((((k : ℕ) : ℝ≥0) * gridStep T N) -
          ((j : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N) = 0 := by
        rw [hsub, zero_div]
        simp
      simp only [hjk, ite_false, hw, zero_smul]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  let g : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun i => if h : i < N then (if i < k then v ⟨i, h⟩ else 0) else 0
  have hL : ∑ j : Fin N, (if (j : ℕ) < k then v j else 0) =
      ∑ i ∈ Finset.range N, g i := by
    rw [← Fin.sum_univ_eq_sum_range g N]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjN : (j : ℕ) < N := j.2
    simp only [g, hjN, dite_true]
  have hfilter : ∑ i ∈ Finset.range N, g i = ∑ i ∈ Finset.range k, g i := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr hk) ?_
    intro i hi hik
    have hik' : ¬ i < k := by
      simpa using hik
    have hiN : i < N := Finset.mem_range.mp hi
    simp only [g, hiN, dite_true, hik', ite_false]
  have hRHS : ∑ j : Fin k, v ⟨j.1, lt_of_lt_of_le j.2 hk⟩ =
      ∑ i ∈ Finset.range k, g i := by
    have h1 : ∑ j : Fin k, v ⟨j.1, lt_of_lt_of_le j.2 hk⟩ =
        ∑ j : Fin k, (if h : (j : ℕ) < N then v ⟨j.1, h⟩ else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjN : (j : ℕ) < N := lt_of_lt_of_le j.2 hk
      simp only [hjN, dite_true]
    rw [h1, Fin.sum_univ_eq_sum_range
      (fun i => if h : i < N then v ⟨i, h⟩ else 0) k]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hiN : i < N := lt_of_lt_of_le hik hk
    simp only [g, hiN, dite_true, hik, ite_true]
  rw [hL, hfilter, ← hRHS]

/-- On each grid cell the polygonal path is affine, with slope `v k / δ`. -/
theorem polygonalPath_affine {d : ℕ} {T : ℝ≥0} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin N) {t : ℝ≥0}
    (hleft : ((k : ℕ) : ℝ≥0) * gridStep T N ≤ t)
    (hright : t ≤ (((k : ℕ) : ℝ≥0) + 1) * gridStep T N) :
    polygonalPath T N v t =
      (∑ j : Fin k, v ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt k.2)⟩) +
        ((t - ((k : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N) • v k := by
  have hδ : 0 < gridStep T N := gridStep_pos hT hN
  have hdiff : polygonalPath T N v t -
      polygonalPath T N v (((k : ℕ) : ℝ≥0) * gridStep T N) =
      ((t - ((k : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N) • v k := by
    rw [polygonalPath_eq_sum hT hN, polygonalPath_eq_sum hT hN, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · have hself := polygonal_weight_self (j := k) (t := t) hδ hright
      have hzero : min 1 (((((k : ℕ) : ℝ≥0) * gridStep T N) -
            ((k : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N) = 0 := by
        rw [tsub_self, zero_div]
        simp
      rw [hself, hzero, zero_smul, sub_zero]
    · intro j _ hjk
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hj1 : (((j : ℕ) : ℝ≥0) + 1) ≤ ((k : ℕ) : ℝ≥0) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        have hle' : (((j : ℕ) : ℝ≥0) + 1) * gridStep T N ≤
            ((k : ℕ) : ℝ≥0) * gridStep T N := mul_le_mul_left hj1 _
        have h1 := polygonal_weight_eq_one_of_le (j := j) (t := t) hδ (hle'.trans hleft)
        have h2 := polygonal_weight_eq_one_of_le (j := j)
          (t := ((k : ℕ) : ℝ≥0) * gridStep T N) hδ hle'
        rw [h1, h2]
        simp
      · have hk1 : (((k : ℕ) : ℝ≥0) + 1) ≤ ((j : ℕ) : ℝ≥0) := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        have hle' : (((k : ℕ) : ℝ≥0) + 1) * gridStep T N ≤
            ((j : ℕ) : ℝ≥0) * gridStep T N := mul_le_mul_left hk1 _
        have h1 := polygonal_weight_eq_zero_of_le (j := j) (t := t) (hright.trans hle')
        have h2 : min 1 (((((k : ℕ) : ℝ≥0) * gridStep T N) -
              ((j : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N) = 0 := by
          have hle'' : ((k : ℕ) : ℝ≥0) * gridStep T N ≤
              ((j : ℕ) : ℝ≥0) * gridStep T N :=
            mul_le_mul_left (by exact_mod_cast hgt.le) _
          exact polygonal_weight_eq_zero_of_le hle''
        rw [h1, h2]
        simp
    · intro hknot
      exact absurd (Finset.mem_univ k) hknot
  have hgrid : polygonalPath T N v (((k : ℕ) : ℝ≥0) * gridStep T N) =
      ∑ j : Fin k, v ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt k.2)⟩ :=
    polygonalPath_grid hT hN v (Nat.le_of_lt k.2)
  rw [← hgrid, ← hdiff, add_comm, sub_add_cancel]

/-- After time `T`, the polygonal path is constant at the total increment. -/
theorem polygonalPath_eq_sum_of_le {d : ℕ} {T : ℝ≥0} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) {t : ℝ≥0} (ht : T ≤ t) :
    polygonalPath T N v t = ∑ j : Fin N, v j := by
  have hδ : 0 < gridStep T N := gridStep_pos hT hN
  have hNδ : (N : ℝ≥0) * gridStep T N = T := by
    unfold gridStep
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm (N : ℝ≥0) T, mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast hN.ne'), mul_one]
  rw [polygonalPath_eq_sum hT hN]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj1 : (((j : ℕ) : ℝ≥0) + 1) ≤ (N : ℝ≥0) := by
    exact_mod_cast Nat.succ_le_of_lt j.2
  have hle : (((j : ℕ) : ℝ≥0) + 1) * gridStep T N ≤ t := by
    calc (((j : ℕ) : ℝ≥0) + 1) * gridStep T N
        ≤ (N : ℝ≥0) * gridStep T N := mul_le_mul_left hj1 _
      _ = T := hNδ
      _ ≤ t := ht
  rw [polygonal_weight_eq_one_of_le hδ hle, one_smul]

/-- The energy of a polygonal path is half the sum of the squared increments divided by the
grid step. -/
theorem pathEnergy_polygonalPath {d : ℕ} {T : ℝ≥0} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    pathEnergy (polygonalPath T N v) =
      (∑ k : Fin N, ‖v k‖ₑ ^ 2) / (2 * (gridStep T N : ℝ≥0∞)) := by
  have hδ : 0 < gridStep T N := gridStep_pos hT hN
  have hdens := isCameronMartinDensity_polygonalDensity hT hN v
  rw [pathEnergy_eq_of_isCameronMartinDensity hdens]
  have hmeas : ∀ k : Fin N, Measurable ((gridCell T N k).indicator
      (fun _ => ‖(gridStep T N)⁻¹ • v k‖ₑ ^ 2)) := fun k =>
    Measurable.indicator measurable_const measurableSet_Ioc
  have hcell_meas : ∀ k : Fin N, MeasurableSet (gridCell T N k) := fun _ => measurableSet_Ioc
  have hcell : ∀ k : Fin N, lebesgueNNReal (gridCell T N k) =
      ((gridStep T N : ℝ≥0) : ℝ≥0∞) := by
    intro k
    unfold gridCell
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    have hright : (((k : ℕ) : ℝ≥0) + 1) * gridStep T N =
        ((k : ℕ) : ℝ≥0) * gridStep T N + gridStep T N := by ring
    rw [hright, ← ENNReal.coe_sub, add_tsub_cancel_left]
  have hInt : ∫⁻ s, ‖polygonalDensity T N v s‖ₑ ^ 2 ∂lebesgueNNReal =
      ∑ k : Fin N, ((gridStep T N : ℝ≥0) : ℝ≥0∞)⁻¹ * ‖v k‖ₑ ^ 2 := by
    rw [show (fun s => ‖polygonalDensity T N v s‖ₑ ^ 2) =
        fun s => ∑ k : Fin N, (gridCell T N k).indicator
          (fun _ => ‖(gridStep T N)⁻¹ • v k‖ₑ ^ 2) s from
        funext (enorm_polygonalDensity_sq v)]
    rw [lintegral_finsetSum Finset.univ (fun k _ => hmeas k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_indicator (hcell_meas k), setLIntegral_const, hcell k]
    have hnorm : ‖(gridStep T N)⁻¹ • v k‖ₑ ^ 2 =
        ((((gridStep T N : ℝ≥0) : ℝ≥0∞)⁻¹) ^ 2) * ‖v k‖ₑ ^ 2 := by
      rw [NNReal.smul_def, enorm_smul, mul_pow]
      congr 1
      rw [Real.enorm_of_nonneg (by positivity : (0 : ℝ) ≤ (((gridStep T N)⁻¹ : ℝ≥0) : ℝ)),
        ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hδ.ne']
    rw [hnorm]
    have hcancel : (((gridStep T N : ℝ≥0) : ℝ≥0∞)⁻¹) * ((gridStep T N : ℝ≥0) : ℝ≥0∞) = 1 :=
      ENNReal.inv_mul_cancel (by simp [hδ.ne']) ENNReal.coe_ne_top
    calc (((((gridStep T N : ℝ≥0) : ℝ≥0∞)⁻¹) ^ 2) * ‖v k‖ₑ ^ 2) *
          ((gridStep T N : ℝ≥0) : ℝ≥0∞)
        = ((gridStep T N : ℝ≥0) : ℝ≥0∞)⁻¹ * (((gridStep T N : ℝ≥0) : ℝ≥0∞)⁻¹ *
            ((gridStep T N : ℝ≥0) : ℝ≥0∞)) * ‖v k‖ₑ ^ 2 := by ring
      _ = ((gridStep T N : ℝ≥0) : ℝ≥0∞)⁻¹ * ‖v k‖ₑ ^ 2 := by rw [hcancel, mul_one]
  rw [hInt, div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul]
  have hterm : ∀ k : Fin N,
      (((gridStep T N : ℝ≥0) : ℝ≥0∞)⁻¹ * ‖v k‖ₑ ^ 2) * (2 : ℝ≥0∞)⁻¹ =
      ‖v k‖ₑ ^ 2 * (2 * ((gridStep T N : ℝ≥0) : ℝ≥0∞))⁻¹ := by
    intro k
    rw [ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
      (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))]
    ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_mul]

/-- The uniform grid cells cover `(0, T]`. -/
private lemma iUnion_gridCell {T : ℝ≥0} {N : ℕ} (hN : 0 < N) :
    (⋃ k : Fin N, gridCell T N k) = Set.Ioc 0 T := by
  have hNδ : (N : ℝ≥0) * gridStep T N = T := by
    unfold gridStep
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm (N : ℝ≥0) T, mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast hN.ne'), mul_one]
  apply Set.Subset.antisymm
  · intro u hu
    simp only [Set.mem_iUnion, gridCell, Set.mem_Ioc] at hu
    obtain ⟨k, hk1, hk2⟩ := hu
    refine ⟨lt_of_le_of_lt zero_le hk1, ?_⟩
    have hk2' : (((k : ℕ) : ℝ≥0) + 1) ≤ (N : ℝ≥0) := by
      exact_mod_cast Nat.succ_le_of_lt k.2
    have hle : (((k : ℕ) : ℝ≥0) + 1) * gridStep T N ≤ (N : ℝ≥0) * gridStep T N :=
      mul_le_mul_left hk2' _
    rw [hNδ] at hle
    exact hk2.trans hle
  · intro u hu
    have hu' : u ∈ Set.Ioc (((0 : ℕ) : ℝ≥0) * gridStep T N)
        (((N : ℕ) : ℝ≥0) * gridStep T N) := by
      simpa [hNδ] using hu
    have hsub := Ioc_subset_biUnion_Ioc N (fun i : ℕ => ((i : ℕ) : ℝ≥0) * gridStep T N) hu'
    simp only [Set.mem_iUnion, Finset.mem_range, gridCell, Set.mem_Ioc] at hsub ⊢
    obtain ⟨i, hi, hui⟩ := hsub
    have hui' : u ∈ gridCell T N ⟨i, hi⟩ := by
      simp only [gridCell, Set.mem_Ioc] at hui ⊢
      simpa only [Nat.cast_add, Nat.cast_one] using hui
    exact ⟨⟨i, hi⟩, hui'⟩

/-- The polygonal interpolation of a path `x` on the uniform grid of `N` cells on `[0, T]`. -/
noncomputable def polygonalInterpolation {d : ℕ} (T : ℝ≥0) (N : ℕ)
    (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) : ℝ≥0 → EuclideanSpace ℝ (Fin d) :=
  polygonalPath T N fun k : Fin N =>
    x ((((k : ℕ) : ℝ≥0) + 1) * gridStep T N) - x (((k : ℕ) : ℝ≥0) * gridStep T N)

/-- The polygonal interpolation agrees with `x` at the grid times, for a path starting at `0`. -/
theorem polygonalInterpolation_grid {d : ℕ} {T : ℝ≥0} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx0 : x 0 = 0) {k : ℕ} (hk : k ≤ N) :
    polygonalInterpolation T N x (((k : ℕ) : ℝ≥0) * gridStep T N) =
      x (((k : ℕ) : ℝ≥0) * gridStep T N) := by
  unfold polygonalInterpolation
  rw [polygonalPath_grid hT hN _ hk]
  let φ : ℕ → EuclideanSpace ℝ (Fin d) := fun i => x (((i : ℕ) : ℝ≥0) * gridStep T N)
  have hterm : ∀ j : Fin k,
      (x ((((j : ℕ) : ℝ≥0) + 1) * gridStep T N) -
        x (((j : ℕ) : ℝ≥0) * gridStep T N)) = φ (j + 1) - φ j := by
    intro j
    simp only [φ, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  have hsum : ∑ j : Fin k, (φ (j + 1) - φ j) =
      ∑ i ∈ Finset.range k, (φ (i + 1) - φ i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => φ (i + 1) - φ i) k]
  rw [hsum, Finset.sum_range_sub]
  simp [φ, hx0]

/-- Dividing an `ℝ≥0∞` quantity twice by nonzero finite numbers equals dividing by their product. -/
private lemma ennreal_div_div_eq_div_mul (a b c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ∞) :
    (a / b) / c = a / (c * b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)]
  ring

/-- The energy of the polygonal interpolation of a path is at most the energy of the path. -/
theorem pathEnergy_polygonalInterpolation_le {d : ℕ} {T : ℝ≥0} {N : ℕ}
    (hT : 0 < T) (hN : 0 < N) {f x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hf : IsCameronMartinDensity f x) :
    pathEnergy (polygonalInterpolation T N x) ≤ pathEnergy x := by
  have hδ : 0 < gridStep T N := gridStep_pos hT hN
  have hδ0 : ((gridStep T N : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp [hδ.ne']
  have hδtop : ((gridStep T N : ℝ≥0) : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  unfold polygonalInterpolation
  rw [pathEnergy_polygonalPath hT hN, pathEnergy_eq_of_isCameronMartinDensity hf]
  have hcell_le : ∀ k : Fin N,
      ‖x ((((k : ℕ) : ℝ≥0) + 1) * gridStep T N) -
          x (((k : ℕ) : ℝ≥0) * gridStep T N)‖ₑ ^ 2 ≤
      ((gridStep T N : ℝ≥0) : ℝ≥0∞) *
        ∫⁻ s in gridCell T N k, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal := by
    intro k
    have hle : ((k : ℕ) : ℝ≥0) * gridStep T N ≤
        (((k : ℕ) : ℝ≥0) + 1) * gridStep T N := by
      rw [add_mul, one_mul]
      exact le_add_right le_rfl
    have hdiff : (((k : ℕ) : ℝ≥0) + 1) * gridStep T N -
        ((k : ℕ) : ℝ≥0) * gridStep T N = gridStep T N := by
      rw [add_mul, one_mul, add_tsub_cancel_left]
    have h := enorm_sub_sq_le_of_isCameronMartinDensity hf hle
    rw [hdiff] at h
    simpa [gridCell] using h
  have hsum_div : ∑ k : Fin N,
      ‖x ((((k : ℕ) : ℝ≥0) + 1) * gridStep T N) -
          x (((k : ℕ) : ℝ≥0) * gridStep T N)‖ₑ ^ 2 /
        ((gridStep T N : ℝ≥0) : ℝ≥0∞) ≤
      ∑ k : Fin N, ∫⁻ s in gridCell T N k, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [ENNReal.div_le_iff hδ0 hδtop]
    simpa [mul_comm] using hcell_le k
  have hunion : (⋃ k : Fin N, gridCell T N k) = Set.Ioc 0 T := iUnion_gridCell hN
  have hdisj : Pairwise (Function.onFun Disjoint (gridCell T N)) := fun i j hij =>
    gridCell_disjoint hij
  have hsum_int : ∑ k : Fin N, ∫⁻ s in gridCell T N k, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal =
      ∫⁻ s in Set.Ioc 0 T, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal := by
    rw [← hunion]
    have hcell_meas : ∀ k : Fin N, MeasurableSet (gridCell T N k) := fun _ => measurableSet_Ioc
    rw [lintegral_iUnion (s := gridCell T N) hcell_meas hdisj (fun s => ‖f s‖ₑ ^ 2)]
    rw [tsum_fintype]
  have hI : ∫⁻ s in Set.Ioc 0 T, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal ≤
      ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal :=
    setLIntegral_le_lintegral (Set.Ioc 0 T) (fun s => ‖f s‖ₑ ^ 2)
  have h1 : (∑ k : Fin N,
      ‖x ((((k : ℕ) : ℝ≥0) + 1) * gridStep T N) -
          x (((k : ℕ) : ℝ≥0) * gridStep T N)‖ₑ ^ 2) /
        ((gridStep T N : ℝ≥0) : ℝ≥0∞) ≤
      ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal := by
    calc (∑ k : Fin N, _) / ((gridStep T N : ℝ≥0) : ℝ≥0∞)
        = (∑ k : Fin N, ‖x ((((k : ℕ) : ℝ≥0) + 1) * gridStep T N) -
            x (((k : ℕ) : ℝ≥0) * gridStep T N)‖ₑ ^ 2 /
              ((gridStep T N : ℝ≥0) : ℝ≥0∞)) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => (div_eq_mul_inv _ _).symm
      _ ≤ ∑ k : Fin N, ∫⁻ s in gridCell T N k, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal := hsum_div
      _ = ∫⁻ s in Set.Ioc 0 T, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal := hsum_int
      _ ≤ ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal := hI
  have h2 := ENNReal.div_le_div_right h1 2
  rw [ennreal_div_div_eq_div_mul _ ((gridStep T N : ℝ≥0) : ℝ≥0∞) 2
    (by norm_num) (by norm_num)] at h2
  simpa [mul_comm] using h2

/-- On each grid cell, the polygonal interpolation is within twice the oscillation of `x` on the
cell, measured from its left endpoint. -/
theorem norm_sub_polygonalInterpolation_le {d : ℕ} {T : ℝ≥0} {N : ℕ}
    (hT : 0 < T) (hN : 0 < N) {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : Continuous x)
    (hx0 : x 0 = 0) {k : Fin N} {s : ℝ≥0}
    (hs : s ∈ Set.Icc (((k : ℕ) : ℝ≥0) * gridStep T N)
      ((((k : ℕ) : ℝ≥0) + 1) * gridStep T N)) :
    ‖x s - polygonalInterpolation T N x s‖ ≤
      2 * sSup ((fun u => ‖x u - x (((k : ℕ) : ℝ≥0) * gridStep T N)‖) ''
        Set.Icc (((k : ℕ) : ℝ≥0) * gridStep T N)
          ((((k : ℕ) : ℝ≥0) + 1) * gridStep T N)) := by
  let a : ℝ≥0 := ((k : ℕ) : ℝ≥0) * gridStep T N
  let b : ℝ≥0 := (((k : ℕ) : ℝ≥0) + 1) * gridStep T N
  have hδ : 0 < gridStep T N := gridStep_pos hT hN
  have hab : a ≤ b := by
    dsimp [a, b]
    rw [add_mul, one_mul]
    exact le_add_right le_rfl
  have hb_eq : b = a + gridStep T N := by
    dsimp [a, b]
    rw [add_mul, one_mul]
  let M : ℝ := sSup ((fun u => ‖x u - x a‖) '' Set.Icc a b)
  have hbdd : BddAbove ((fun u => ‖x u - x a‖) '' Set.Icc a b) :=
    isCompact_Icc.bddAbove_image ((hx.sub continuous_const).norm.continuousOn)
  have hM_nonneg : 0 ≤ M := by
    have hmem : (0 : ℝ) ∈ (fun u => ‖x u - x a‖) '' Set.Icc a b :=
      ⟨a, ⟨le_rfl, hab⟩, by simp⟩
    simpa [M] using le_csSup hbdd hmem
  have hM_le : ∀ u ∈ Set.Icc a b, ‖x u - x a‖ ≤ M := fun u hu =>
    le_csSup hbdd ⟨u, hu, rfl⟩
  have hsum_eq : (∑ j : Fin k, (x ((((j : ℕ) : ℝ≥0) + 1) * gridStep T N) -
      x (((j : ℕ) : ℝ≥0) * gridStep T N))) = x a := by
    have h1 : polygonalInterpolation T N x a =
        ∑ j : Fin k, (x ((((j : ℕ) : ℝ≥0) + 1) * gridStep T N) -
          x (((j : ℕ) : ℝ≥0) * gridStep T N)) := by
      unfold polygonalInterpolation
      exact polygonalPath_grid hT hN _ (Nat.le_of_lt k.2)
    rw [← h1]
    exact polygonalInterpolation_grid hT hN hx0 (Nat.le_of_lt k.2)
  have haff : polygonalInterpolation T N x s =
      x a + (((s - a) / gridStep T N : ℝ≥0) : ℝ) • (x b - x a) := by
    have h := polygonalPath_affine hT hN
      (fun j : Fin N => x ((((j : ℕ) : ℝ≥0) + 1) * gridStep T N) -
        x (((j : ℕ) : ℝ≥0) * gridStep T N)) k hs.1 hs.2
    have h' : polygonalInterpolation T N x s =
        (∑ j : Fin k, (x ((((j : ℕ) : ℝ≥0) + 1) * gridStep T N) -
          x (((j : ℕ) : ℝ≥0) * gridStep T N))) +
        ((s - a) / gridStep T N) • (x b - x a) := by
      simpa [polygonalInterpolation, a, b] using h
    rw [h', hsum_eq]
    simp only [NNReal.smul_def]
  let r : ℝ := (((s - a) / gridStep T N : ℝ≥0) : ℝ)
  have hr0 : 0 ≤ r := NNReal.coe_nonneg _
  have hr1 : r ≤ 1 := by
    have hs2 : s ≤ a + gridStep T N := by
      simpa [a, add_mul, one_mul] using hs.2
    have hsub : s - a ≤ gridStep T N := by
      rw [tsub_le_iff_right, add_comm]
      exact hs2
    have hq : (s - a) / gridStep T N ≤ 1 := by
      rw [div_le_one hδ]
      exact hsub
    exact_mod_cast hq
  have hdecomp : x s - polygonalInterpolation T N x s =
      (1 - r) • (x s - x a) + r • (x s - x b) := by
    rw [haff]
    change x s - (x a + r • (x b - x a)) = _
    module
  have hnorm : ‖x s - polygonalInterpolation T N x s‖ ≤
      (1 - r) * ‖x s - x a‖ + r * ‖x s - x b‖ := by
    rw [hdecomp]
    calc ‖(1 - r) • (x s - x a) + r • (x s - x b)‖
        ≤ ‖(1 - r) • (x s - x a)‖ + ‖r • (x s - x b)‖ := norm_add_le _ _
      _ = |1 - r| * ‖x s - x a‖ + |r| * ‖x s - x b‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = (1 - r) * ‖x s - x a‖ + r * ‖x s - x b‖ := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg hr0]
  have hxa : ‖x s - x a‖ ≤ M := hM_le s hs
  have hab_norm : ‖x a - x b‖ ≤ M := by
    have h := hM_le b ⟨hab, le_rfl⟩
    rwa [norm_sub_rev] at h
  have hxb : ‖x s - x b‖ ≤ 2 * M := by
    have hEq : x s - x b = (x s - x a) + (x a - x b) := by abel
    rw [hEq]
    calc ‖(x s - x a) + (x a - x b)‖ ≤ ‖x s - x a‖ + ‖x a - x b‖ := norm_add_le _ _
      _ ≤ M + M := add_le_add hxa hab_norm
      _ = 2 * M := by ring
  calc ‖x s - polygonalInterpolation T N x s‖
      ≤ (1 - r) * ‖x s - x a‖ + r * ‖x s - x b‖ := hnorm
    _ ≤ (1 - r) * M + r * (2 * M) :=
        add_le_add (mul_le_mul_of_nonneg_left hxa (by linarith))
          (mul_le_mul_of_nonneg_left hxb hr0)
    _ ≤ 2 * M := by nlinarith [hM_nonneg, hr0, hr1]

end Kallenberg.Internal.LargeDeviations
