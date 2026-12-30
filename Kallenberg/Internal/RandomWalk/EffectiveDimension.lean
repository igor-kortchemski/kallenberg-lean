/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.RandomWalk.Definitions
import Kallenberg.Internal.RandomWalk.CharFunCriteria
import Kallenberg.Internal.RandomWalk.Walks
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # Auxiliary results ([kallenberg2021], 12.2 in the plane, and 12.8)

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RecurrenceCriteria`.

Let `V` be the span of the support of the step law `μ`. The orthogonal projection of the walk on `V`
is a random walk in `V`, and its step law has the transform `μ̂` restricted to `V`. A compactness
argument on the unit sphere of `V` gives `c ‖t‖² ≤ 1 - re μ̂(t)` for small `t` in `V`. The rest is
the integral of `‖t‖⁻²` over a ball, which is finite iff the dimension is at least `3`, and the
criteria of 12.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

-- These results keep all the binders of the main statements, also those that a proof does not use.
set_option linter.unusedSectionVars false

namespace Kallenberg.Internal.RandomWalk

/-! ### The span of the support -/

section Support

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Check of `effectiveDim`: a linear subspace carries `μ` iff it contains the span of the support
of `μ`. So the effective dimension is the least dimension of a linear subspace that carries `μ`. -/
theorem measure_compl_submodule_eq_zero_iff (μ : Measure E) [IsProbabilityMeasure μ] (V : Submodule ℝ E) :
    μ (V : Set E)ᶜ = 0 ↔ Submodule.span ℝ μ.support ≤ V := by
  rw [Submodule.span_le]
  refine ⟨fun h ↦ Measure.support_subset_of_isClosed V.closed_of_finiteDimensional h, fun h ↦ ?_⟩
  exact measure_mono_null (Set.compl_subset_compl.2 h) Measure.measure_compl_support

/-- Check of `effectiveDim`: it is `0` exactly for the walk that stays at `0`. -/
theorem effectiveDim_eq_zero_iff (μ : Measure E) [IsProbabilityMeasure μ] :
    μ.effectiveDim = 0 ↔ μ = Measure.dirac 0 := by
  rw [Measure.effectiveDim, Submodule.finrank_eq_zero, ← le_bot_iff,
    ← measure_compl_submodule_eq_zero_iff μ ⊥, Submodule.bot_coe]
  constructor
  · intro h
    have h1 : ∀ᵐ x ∂μ, x = 0 := by
      rw [ae_iff]
      exact h
    have h2 : μ.map id = μ.map fun _ ↦ (0 : E) := Measure.map_congr h1
    simpa [Measure.map_const] using h2
  · rintro rfl
    simp

end Support

/-! ### Estimates of the characteristic function -/

section CharFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma one_sub_re_charFun (μ : Measure E) [IsProbabilityMeasure μ] (t : E) :
    Integrable (fun x : E ↦ 1 - Real.cos (inner ℝ x t)) μ ∧
      1 - (charFun μ t).re = ∫ x, (1 - Real.cos (inner ℝ x t)) ∂μ := by
  have hi : Integrable (fun x : E ↦ Complex.exp (inner ℝ x t * Complex.I)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hc : Integrable (fun x : E ↦ Real.cos (inner ℝ x t)) μ := by
    simpa [Complex.exp_ofReal_mul_I_re] using hi.re
  refine ⟨(integrable_const 1).sub hc, ?_⟩
  have h : (charFun μ t).re = ∫ x, Real.cos (inner ℝ x t) ∂μ := by
    rw [charFun_apply, ← RCLike.re_eq_complex_re, ← integral_re hi]
    simp [Complex.exp_ofReal_mul_I_re]
  rw [integral_sub (integrable_const 1) hc, h]
  simp

/-- The lower bound near a fixed direction of the span of the support. -/
private lemma exists_nhds_le_one_sub_re_charFun (μ : Measure E) [IsProbabilityMeasure μ] {u₀ : E}
    (hu₀ : u₀ ∈ Submodule.span ℝ μ.support) (hne : u₀ ≠ 0) :
    ∃ W ∈ 𝓝 u₀, ∃ c > 0, ∃ η > 0, ∀ u ∈ W, ‖u‖ = 1 → ∀ s : ℝ, 0 ≤ s → s ≤ η →
      c * s ^ 2 ≤ 1 - (charFun μ (s • u)).re := by
  obtain ⟨x₀, hx₀, hx⟩ : ∃ x₀ ∈ μ.support, inner ℝ x₀ u₀ ≠ 0 := by
    by_contra! h
    have h1 : ∀ x ∈ Submodule.span ℝ μ.support, inner ℝ x u₀ = 0 := fun x hx ↦ by
      induction hx using Submodule.span_induction with
      | mem x hx => exact h x hx
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]
    exact hne (inner_self_eq_zero.1 (h1 u₀ hu₀))
  obtain ⟨a, ha0, ha⟩ := exists_between (abs_pos.2 hx)
  have hcont : Continuous fun p : E × E ↦ |inner ℝ p.1 p.2| := by fun_prop
  have hev : ∀ᶠ p in 𝓝 (x₀, u₀), a < |inner ℝ p.1 p.2| := hcont.continuousAt.eventually (lt_mem_nhds ha)
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨O, hOs, hO, hxO⟩ := mem_nhds_iff.1 (inter_mem hU (Metric.ball_mem_nhds x₀ one_pos))
  have hμO : 0 < μ.real O :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall x₀).1 hx₀ O (hO.mem_nhds hxO)).ne'
      (measure_ne_top _ _)
  have hR : 0 < ‖x₀‖ + 1 := by positivity
  refine ⟨W, hW, μ.real O * (2 / Real.pi ^ 2 * a ^ 2), by positivity, Real.pi / (‖x₀‖ + 1), by positivity,
    fun u hu hu1 s hs hsη ↦ ?_⟩
  obtain ⟨hint, heq⟩ := one_sub_re_charFun μ (s • u)
  have hpt (x : E) (hxO : x ∈ O) :
      2 / Real.pi ^ 2 * a ^ 2 * s ^ 2 ≤ 1 - Real.cos (inner ℝ x (s • u)) := by
    have h1 : a < |inner ℝ x u| := hUW (Set.mk_mem_prod (hOs hxO).1 hu)
    have h2 : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have h3 : ‖x - x₀‖ < 1 := mem_ball_iff_norm.1 (hOs hxO).2
      linarith [norm_le_norm_add_norm_sub' x x₀]
    have h4 : |inner ℝ x u| ≤ ‖x₀‖ + 1 := by
      have := abs_real_inner_le_norm x u
      rw [hu1, mul_one] at this
      exact this.trans h2
    have h5 : |inner ℝ x (s • u)| ≤ Real.pi := by
      rw [real_inner_smul_right, abs_mul, abs_of_nonneg hs]
      calc s * |inner ℝ x u| ≤ Real.pi / (‖x₀‖ + 1) * (‖x₀‖ + 1) := by gcongr
        _ = Real.pi := by field_simp
    have h6 := Real.cos_le_one_sub_mul_cos_sq h5
    have h7 : a ^ 2 * s ^ 2 ≤ (inner ℝ x (s • u)) ^ 2 := by
      rw [real_inner_smul_right, mul_pow, mul_comm, ← sq_abs (inner ℝ x u)]
      gcongr
    have h8 : 2 / Real.pi ^ 2 * (a ^ 2 * s ^ 2) ≤ 2 / Real.pi ^ 2 * (inner ℝ x (s • u)) ^ 2 := by gcongr
    linarith
  rw [heq]
  calc μ.real O * (2 / Real.pi ^ 2 * a ^ 2) * s ^ 2
      = ∫ _ in O, 2 / Real.pi ^ 2 * a ^ 2 * s ^ 2 ∂μ := by
        rw [setIntegral_const, smul_eq_mul]
        ring
    _ ≤ ∫ x in O, (1 - Real.cos (inner ℝ x (s • u))) ∂μ :=
        setIntegral_mono_on (integrable_const _) hint.integrableOn hO.measurableSet hpt
    _ ≤ ∫ x, (1 - Real.cos (inner ℝ x (s • u))) ∂μ :=
        setIntegral_le_integral hint (ae_of_all _ fun x ↦ sub_nonneg.2 (Real.cos_le_one _))

/-- On the span of the support of `μ`, the real part of `1 - μ̂` is at least a multiple of `‖t‖²`
near `0`. -/
private lemma exists_le_one_sub_re_charFun (μ : Measure E) [IsProbabilityMeasure μ] :
    ∃ c > 0, ∃ η > 0, ∀ t ∈ Submodule.span ℝ μ.support, ‖t‖ ≤ η →
      c * ‖t‖ ^ 2 ≤ 1 - (charFun μ t).re := by
  have hK : IsCompact ((Submodule.span ℝ μ.support : Set E) ∩ Metric.sphere 0 1) :=
    (isCompact_sphere (0 : E) 1).inter_left (Submodule.closed_of_finiteDimensional _)
  obtain ⟨c, hc, η, hη, h⟩ : ∃ c > 0, ∃ η > 0,
      ∀ u ∈ (Submodule.span ℝ μ.support : Set E) ∩ Metric.sphere 0 1, ‖u‖ = 1 → ∀ s : ℝ, 0 ≤ s → s ≤ η →
        c * s ^ 2 ≤ 1 - (charFun μ (s • u)).re := by
    refine hK.induction_on (p := fun S ↦ ∃ c > 0, ∃ η > 0, ∀ u ∈ S, ‖u‖ = 1 → ∀ s : ℝ, 0 ≤ s → s ≤ η →
        c * s ^ 2 ≤ 1 - (charFun μ (s • u)).re) ⟨1, one_pos, 1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro S T hST ⟨c, hc, η, hη, h⟩
      exact ⟨c, hc, η, hη, fun u hu ↦ h u (hST hu)⟩
    · rintro S T ⟨c, hc, η, hη, h⟩ ⟨c', hc', η', hη', h'⟩
      refine ⟨min c c', lt_min hc hc', min η η', lt_min hη hη', fun u hu hu1 s hs hsη ↦ ?_⟩
      rcases hu with hu | hu
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg s)).trans
          (h u hu hu1 s hs (hsη.trans (min_le_left _ _)))
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg s)).trans
          (h' u hu hu1 s hs (hsη.trans (min_le_right _ _)))
    · intro u hu
      have hu0 : u ≠ 0 := by
        rintro rfl
        simpa using hu.2
      obtain ⟨W, hW, h⟩ := exists_nhds_le_one_sub_re_charFun μ hu.1 hu0
      exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, h⟩
  refine ⟨c, hc, η, hη, fun t ht htη ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht0
  have h1 : ‖‖t‖⁻¹ • t‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h2 := h (‖t‖⁻¹ • t) ⟨Submodule.smul_mem _ _ ht, by simpa using h1⟩ h1 ‖t‖ (norm_nonneg t) htη
  rwa [smul_inv_smul₀ hn] at h2

private lemma norm_exp_sub_one_sub_le (u : ℝ) :
    ‖Complex.exp (u * Complex.I) - 1 - u * Complex.I‖ ≤ 3 * u ^ 2 := by
  have hn : ‖(u : ℂ) * Complex.I‖ = |u| := by simp
  rcases le_or_gt |u| 1 with h | h
  · have h1 := Complex.norm_exp_sub_one_sub_id_le (hn.trans_le h)
    rw [hn, sq_abs] at h1
    nlinarith [sq_nonneg u]
  · have h1 := norm_sub_le (Complex.exp (u * Complex.I) - 1) (u * Complex.I)
    have h2 := norm_sub_le (Complex.exp (u * Complex.I)) 1
    rw [Complex.norm_exp_ofReal_mul_I, norm_one] at h2
    rw [hn] at h1
    have h3 : |u| ≤ u ^ 2 := by
      rw [← sq_abs]
      nlinarith
    linarith

/-- For a centered law with a finite second moment, `1 - μ̂` is at most a multiple of `‖t‖²`. -/
private lemma norm_one_sub_charFun_le (μ : Measure E) [IsProbabilityMeasure μ] (hmean : ∫ x, x ∂μ = 0)
    (hsq : Integrable (fun x ↦ ‖x‖ ^ 2) μ) (t : E) :
    ‖1 - charFun μ t‖ ≤ 3 * (∫ x, ‖x‖ ^ 2 ∂μ) * ‖t‖ ^ 2 := by
  have hid : Integrable (fun x : E ↦ x) μ := by
    refine ((integrable_const (1 : ℝ)).add hsq).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  have hi : Integrable (fun x : E ↦ Complex.exp (inner ℝ x t * Complex.I)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hin : Integrable (fun x : E ↦ inner ℝ x t) μ := hid.inner_const t
  have hl : Integrable (fun x : E ↦ ((inner ℝ x t : ℝ) : ℂ) * Complex.I) μ := hin.ofReal.mul_const _
  have h0 : ∫ x : E, ((inner ℝ x t : ℝ) : ℂ) * Complex.I ∂μ = 0 := by
    have h1 : ∫ x : E, inner ℝ x t ∂μ = 0 := by
      simp_rw [real_inner_comm t]
      rw [integral_inner hid, hmean, inner_zero_right]
    have h2 : ∫ x : E, ((inner ℝ x t : ℝ) : ℂ) ∂μ = ((∫ x : E, inner ℝ x t ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [integral_mul_const, h2, h1]
    simp
  have hi1 : Integrable (fun x : E ↦ Complex.exp (inner ℝ x t * Complex.I) - 1) μ :=
    hi.sub (integrable_const _)
  have h : ∫ x : E, (Complex.exp (inner ℝ x t * Complex.I) - 1 - inner ℝ x t * Complex.I) ∂μ =
      -(1 - charFun μ t) := by
    rw [integral_sub hi1 hl,integral_sub hi (integrable_const _), h0, charFun_apply]
    simp
  rw [← norm_neg, ← h]
  calc _ ≤ ∫ x : E, 3 * ‖x‖ ^ 2 * ‖t‖ ^ 2 ∂μ := by
        refine norm_integral_le_of_norm_le ((hsq.const_mul 3).mul_const _) (ae_of_all _ fun x ↦ ?_)
        refine (norm_exp_sub_one_sub_le _).trans ?_
        have h1 : (inner ℝ x t) ^ 2 ≤ (‖x‖ * ‖t‖) ^ 2 := by
          rw [← sq_abs]
          gcongr
          exact abs_real_inner_le_norm x t
        rw [mul_pow] at h1
        linarith
    _ = _ := by rw [integral_mul_const, integral_const_mul]

/-- The pointwise bound for the integrand of [kallenberg2021], Corollary 12.7 (i). -/
private lemma le_extendedReInv {w : ℂ} {c C T : ℝ} (hc : 0 < c) (hC : 0 < C) (hT : 0 ≤ T) (h1 : c * T ≤ w.re)
    (h2 : ‖w‖ ≤ C * T) : ENNReal.ofReal (c / C ^ 2) * (ENNReal.ofReal T)⁻¹ ≤ extendedReInv w := by
  rcases hT.eq_or_lt with rfl | hT
  · have hw : w = 0 := by simpa using h2
    simp [extendedReInv, hw]
  have hre : 0 < w.re := (mul_pos hc hT).trans_le h1
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hre
  rw [extendedReInv, ite_eq_right hw, ← ENNReal.ofReal_inv_of_pos hT, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  calc c / C ^ 2 * T⁻¹ = c * T / (C * T) ^ 2 := by field_simp
    _ ≤ w.re / ‖w‖ ^ 2 := by gcongr

end CharFun

/-! ### The integral of `‖t‖⁻²` over a ball -/

section Radial

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_inv_sq_norm_lt_top (hd : 3 ≤ Module.finrank ℝ E) (r : ℝ) :
    ∫⁻ t in Metric.ball (0 : E) r, (ENNReal.ofReal (‖t‖ ^ 2))⁻¹ < ∞ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by lia)
  have hi : IntegrableOn (fun t : E ↦ (‖t‖ ^ 2)⁻¹) (Metric.ball 0 r) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by lia) ?_ (ae_of_all _ fun t ↦ ?_)
      (by fun_prop)
    · have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
      linarith
    · rw [Real.rpow_neg (norm_nonneg t), one_mul, Real.norm_of_nonneg (by positivity)]
      norm_cast
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hi.2
  refine ae_restrict_of_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure E)) 0)] with t ht
  have h0 : 0 < ‖t‖ ^ 2 := pow_pos (norm_pos_iff.2 ht) 2
  rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos h0]

private lemma lintegral_inv_sq_norm_eq_top (hd : Module.finrank ℝ E ≤ 2) {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Metric.ball (0 : E) r, (ENNReal.ofReal (‖t‖ ^ 2))⁻¹ = ∞ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h (t : E) : (ENNReal.ofReal (‖t‖ ^ 2))⁻¹ = ∞ := by simp [Subsingleton.elim t 0]
    simp_rw [h]
    rw [setLIntegral_const, ENNReal.top_mul (Metric.measure_ball_pos volume (0 : E) hr).ne']
  by_contra hne
  have hi : IntegrableOn (fun t : E ↦ (fun y : ℝ ↦ (y ^ 2)⁻¹) ‖t‖) (Metric.ball 0 r) volume := by
    refine ⟨by fun_prop, (lintegral_mono fun t ↦ ?_).trans_lt (lt_top_iff_ne_top.2 hne)⟩
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    have h0 : 0 < ‖t‖ ^ 2 := pow_pos (norm_pos_iff.2 ht) 2
    rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos h0]
  replace hi := (integrableOn_fun_norm_addHaar volume (f := fun y : ℝ ↦ (y ^ 2)⁻¹)).1 hi
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have h2 : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Set.Ioo 0 r) volume := by
    refine (hi.const_mul (max r 1)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : 0 < y := hy.1
    rw [Real.norm_of_nonneg (by positivity), smul_eq_mul]
    obtain h | h : Module.finrank ℝ E - 1 = 0 ∨ Module.finrank ℝ E - 1 = 1 := by lia
    · rw [h, pow_zero, one_mul]
      calc y⁻¹ = y * (y ^ 2)⁻¹ := by field_simp
        _ ≤ max r 1 * (y ^ 2)⁻¹ := by
          gcongr
          exact hy.2.le.trans (le_max_left _ _)
    · rw [h, pow_one]
      calc y⁻¹ = 1 * (y * (y ^ 2)⁻¹) := by field_simp
        _ ≤ max r 1 * (y * (y ^ 2)⁻¹) := by
          gcongr
          exact le_max_right _ _
  have h3 : IntervalIntegrable (fun y : ℝ ↦ y⁻¹) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le]
    exact h2
  rcases intervalIntegrable_inv_iff.1 h3 with h | h
  · exact hr.ne h
  · exact h Set.left_mem_uIcc

end Radial

/-! ### Projection of the walk on the span of the support -/

section Walk

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}

private lemma aemeasurable_one (hX : IsRandomWalk X P) : AEMeasurable (X 1) P := by
  refine (hX.identDistrib_step 0).aemeasurable_fst.congr ?_
  filter_upwards [hX.zero_ae] with ω h
  simp [h]

/-- The image of a random walk by a continuous linear map is a random walk. -/
theorem isRandomWalk_continuousLinearMap_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (hX : IsRandomWalk X P) (L : E →L[ℝ] F) :
    IsRandomWalk (fun n ω ↦ L (X n ω)) P := by
  have hL : Measurable L := L.continuous.measurable
  refine ⟨?_, ?_, fun n ↦ ?_⟩
  · filter_upwards [hX.zero_ae] with ω h
    rw [h, map_zero]
  · simpa only [Function.comp_def, map_sub] using hX.iIndepFun_step.comp (fun _ ↦ L) fun _ ↦ hL
  · simpa only [Function.comp_def, map_sub] using (hX.identDistrib_step n).comp hL

/-- A random walk stays almost surely in every linear subspace that contains the support of its step
law. -/
theorem ae_forall_mem_of_span_support_le (hX : IsRandomWalk X P) {V : Submodule ℝ E}
    (hV : Submodule.span ℝ (P.map (X 1)).support ≤ V) : ∀ᵐ ω ∂P, ∀ n, X n ω ∈ V := by
  have hm := aemeasurable_one hX
  have : IsProbabilityMeasure (P.map (X 1)) := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have hVm : MeasurableSet (V : Set E) := V.closed_of_finiteDimensional.measurableSet
  have h1 : ∀ᵐ ω ∂P, X 1 ω ∈ V :=
    ae_of_ae_map hm (p := fun x ↦ x ∈ V) ((measure_compl_submodule_eq_zero_iff _ V).2 hV)
  have h2 : ∀ᵐ ω ∂P, X 1 ω - X 0 ω ∈ V := by
    filter_upwards [h1, hX.zero_ae] with ω h h0
    simpa [h0] using h
  have h3 : ∀ᵐ ω ∂P, ∀ n, X (n + 1) ω - X n ω ∈ V :=
    ae_all_iff.2 fun n ↦ (hX.identDistrib_step n).symm.ae_snd (p := fun x ↦ x ∈ V) hVm h2
  filter_upwards [h3, ae_eq_sum_steps hX] with ω h h' n
  rw [h' n]
  exact Submodule.sum_mem _ fun k _ ↦ h k

/-- The transform of the step law of the projected walk. -/
private lemma charFun_map_orthogonalProjectionOnto (hX : IsRandomWalk X P) (V : Submodule ℝ E) (t : V) :
    charFun (P.map fun ω ↦ V.orthogonalProjectionOnto (X 1 ω)) t = charFun (P.map (X 1)) (t : E) := by
  have hm := aemeasurable_one hX
  have hm' : AEMeasurable (fun ω ↦ V.orthogonalProjectionOnto (X 1 ω)) P :=
    V.orthogonalProjectionOnto.continuous.measurable.comp_aemeasurable hm
  rw [charFun_apply, charFun_apply, integral_map hm' (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map hm (Continuous.aestronglyMeasurable (by fun_prop))]
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

/-- [kallenberg2021], Theorem 12.8, for a walk in a space of any larger dimension: effective
dimension at least `3` gives transience. -/
theorem isTransientWalk_of_three_le_effectiveDim (hX : IsRandomWalk X P)
    (hdim : 3 ≤ (P.map (X 1)).effectiveDim) : IsTransientWalk X P := by
  have hm := aemeasurable_one hX
  have : IsProbabilityMeasure (P.map (X 1)) := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  obtain ⟨c, hc, η, hη, hle⟩ := exists_le_one_sub_re_charFun (P.map (X 1))
  let V : Submodule ℝ E := Submodule.span ℝ (P.map (X 1)).support
  have hY := isRandomWalk_continuousLinearMap_comp hX V.orthogonalProjectionOnto
  have hlaw : HasLaw (fun ω ↦ V.orthogonalProjectionOnto (X 1 ω))
      (P.map fun ω ↦ V.orthogonalProjectionOnto (X 1 ω)) P := ⟨aemeasurable_one hY, rfl⟩
  have hYt : IsTransientWalk (fun n ω ↦ V.orthogonalProjectionOnto (X n ω)) P := by
    refine isTransientWalk_of_lintegral_inv_lt_top hY hlaw hη ?_
    calc _ ≤ ∫⁻ t in Metric.ball (0 : V) η, (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal (‖t‖ ^ 2))⁻¹ := by
          refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun t ht ↦ ?_
          rw [charFun_map_orthogonalProjectionOnto hX V t, ← ENNReal.mul_inv (by simp) (by simp),
            ← ENNReal.ofReal_mul hc.le]
          exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal
            (hle t t.2 (mem_ball_zero_iff.1 ht).le))
      _ = (ENNReal.ofReal c)⁻¹ * ∫⁻ t in Metric.ball (0 : V) η, (ENNReal.ofReal (‖t‖ ^ 2))⁻¹ :=
          lintegral_const_mul' _ _ (by simpa using hc)
      _ < ∞ := ENNReal.mul_lt_top (by simpa using hc) (lintegral_inv_sq_norm_lt_top V hdim η)
  filter_upwards [hYt] with ω h
  exact tendsto_atTop_mono (fun n ↦ V.norm_orthogonalProjectionOnto_apply_le (X n ω)) h

/-- [kallenberg2021], Theorem 12.8: a random walk in `ℝᵈ` of effective dimension `d ≥ 3` is
transient. -/
theorem isTransientWalk_of_effectiveDim_eq {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsRandomWalk X P) (hdim : (P.map (X 1)).effectiveDim = d) (hd : 3 ≤ d) : IsTransientWalk X P :=
  isTransientWalk_of_three_le_effectiveDim hX (hd.trans_eq hdim.symm)

/-- [kallenberg2021], Theorem 12.2, for a walk of effective dimension at most `2` in a space of any
dimension: if the steps have mean zero and a finite second moment, then the walk is recurrent. -/
theorem isRecurrentWalk_of_effectiveDim_le_two (hX : IsRandomWalk X P)
    (hdim : (P.map (X 1)).effectiveDim ≤ 2) (hmean : ∫ ω, X 1 ω ∂P = 0)
    (hsq : Integrable (fun ω ↦ ‖X 1 ω‖ ^ 2) P) : IsRecurrentWalk X P := by
  have hm := aemeasurable_one hX
  have : IsProbabilityMeasure (P.map (X 1)) := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  obtain ⟨c, hc, η, hη, hle⟩ := exists_le_one_sub_re_charFun (P.map (X 1))
  have hmean' : ∫ x, x ∂(P.map (X 1)) = 0 := by
    rw [integral_map hm (by fun_prop), hmean]
  have hsq' : Integrable (fun x ↦ ‖x‖ ^ 2) (P.map (X 1)) :=
    (integrable_map_measure (by fun_prop) hm).2 hsq
  have hub := norm_one_sub_charFun_le (P.map (X 1)) hmean' hsq'
  set M : ℝ := ∫ x, ‖x‖ ^ 2 ∂(P.map (X 1))
  have hM : 0 ≤ M := integral_nonneg fun x ↦ by positivity
  let V : Submodule ℝ E := Submodule.span ℝ (P.map (X 1)).support
  have hY := isRandomWalk_continuousLinearMap_comp hX V.orthogonalProjectionOnto
  have hlaw : HasLaw (fun ω ↦ V.orthogonalProjectionOnto (X 1 ω))
      (P.map fun ω ↦ V.orthogonalProjectionOnto (X 1 ω)) P := ⟨aemeasurable_one hY, rfl⟩
  have hYr : IsRecurrentWalk (fun n ω ↦ V.orthogonalProjectionOnto (X n ω)) P := by
    refine isRecurrentWalk_of_lintegral_extendedReInv_eq_top hY hlaw hη (top_le_iff.1 ?_)
    have hk : ENNReal.ofReal (c / (3 * M + 1) ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    calc ∞ = ENNReal.ofReal (c / (3 * M + 1) ^ 2) *
          ∫⁻ t in Metric.ball (0 : V) η, (ENNReal.ofReal (‖t‖ ^ 2))⁻¹ := by
          rw [lintegral_inv_sq_norm_eq_top V hdim hη, ENNReal.mul_top hk]
      _ = ∫⁻ t in Metric.ball (0 : V) η,
          ENNReal.ofReal (c / (3 * M + 1) ^ 2) * (ENNReal.ofReal (‖t‖ ^ 2))⁻¹ :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ _ := by
          refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun t ht ↦ ?_
          rw [charFun_map_orthogonalProjectionOnto hX V t]
          refine le_extendedReInv hc (by positivity) (by positivity) ?_ ?_
          · simpa using hle t t.2 (mem_ball_zero_iff.1 ht).le
          · refine (hub t).trans ?_
            rw [Submodule.norm_coe]
            gcongr
            linarith
  filter_upwards [hYr, ae_forall_mem_of_span_support_le hX (V := V) le_rfl] with ω h hω
  have h1 (n : ℕ) : ‖V.orthogonalProjectionOnto (X n ω)‖ₑ = ‖X n ω‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, V.norm_orthogonalProjectionOnto_apply (hω n)]
  simpa only [h1] using h

/-- [kallenberg2021], Theorem 12.2, `d = 2`: a random walk in `ℝ²` whose steps have mean zero and a
finite second moment is recurrent. -/
theorem isRecurrentWalk_of_integral_eq_zero_of_integrable_sq {X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsRandomWalk X P) (hmean : ∫ ω, X 1 ω ∂P = 0) (hsq : Integrable (fun ω ↦ ‖X 1 ω‖ ^ 2) P) :
    IsRecurrentWalk X P :=
  isRecurrentWalk_of_effectiveDim_le_two hX ((Submodule.finrank_le _).trans (by simp)) hmean hsq

end Walk

end Kallenberg.Internal.RandomWalk
