/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.CylinderDensity
public import Kallenberg.Internal.MalliavinCalculus.GaussianModels
public import Kallenberg.Internal.MalliavinCalculus.GraphLimits
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Auxiliary results: Gaussian averaging and strong continuity

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`.

The Gaussian average of a function `F` of an isonormal process `ζ` at the angle `(a, b)` is
`x ↦ ∫ y, F (a ζ(x) + b ζ(y)) ∂P`. For `a ^ 2 + b ^ 2 = 1` it is a contraction of `L^p`, for
`1 ≤ p < ∞`, and it is strongly continuous at `(1, 0)`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MalliavinCalculus.GaussianRotation

variable {Ω : Type*} {H : Type*} {E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] {ζ : H → Ω → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {p : ℝ≥0∞}

/-- The Gaussian average of `F` at the angle `(a, b)`: the integral of `F (a ζ(x) + b ζ(y))` over
the independent copy `y`. -/
noncomputable def avg (ζ : H → Ω → ℝ) (P : Measure Ω) (a b : ℝ) (F : (H → ℝ) → E) (x : Ω) : E :=
  ∫ y, F (fun h ↦ a * ζ h x + b * ζ h y) ∂P

/-- Integration over the second variable is a contraction of `L^p`, for a probability measure. -/
private lemma eLpNorm_integral_le (hp : 1 ≤ p) (ht : p ≠ ∞) {W : Ω × Ω → E}
    (hW : AEStronglyMeasurable W (P.prod P)) :
    eLpNorm (fun x ↦ ∫ y, W (x, y) ∂P) p P ≤ eLpNorm W p (P.prod P) := by
  have h0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpos : 0 < p.toReal := ENNReal.toReal_pos h0 ht
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ht hW.integral_prod_right',
    eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ht hW,
    lintegral_prod _ (hW.enorm.pow_const p.toReal)]
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  filter_upwards [hW.prodMk_left] with x hx
  calc ‖∫ y, W (x, y) ∂P‖ₑ ^ p.toReal
      ≤ (eLpNorm (fun y ↦ W (x, y)) p P) ^ p.toReal := by
        refine ENNReal.rpow_le_rpow ?_ hpos.le
        calc ‖∫ y, W (x, y) ∂P‖ₑ ≤ ∫⁻ y, ‖W (x, y)‖ₑ ∂P := enorm_integral_le_lintegral_enorm _
          _ = eLpNorm (fun y ↦ W (x, y)) 1 P := (eLpNorm_one_eq_lintegral_enorm hx).symm
          _ ≤ eLpNorm (fun y ↦ W (x, y)) p P := eLpNorm_le_eLpNorm_of_exponent_le hp
    _ = ∫⁻ y, ‖W (x, y)‖ₑ ^ p.toReal ∂P := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ht hx, ← ENNReal.rpow_mul,
          one_div_mul_cancel hpos.ne', ENNReal.rpow_one]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma measurable_rot (hm : ∀ h, Measurable (ζ h)) (a b : ℝ) :
    Measurable (fun (w : Ω × Ω) (h : H) ↦ a * ζ h w.1 + b * ζ h w.2) :=
  Measurable.of_eval fun h ↦
    (((hm h).comp measurable_fst).const_mul a).add (((hm h).comp measurable_snd).const_mul b)

variable (hz : IsIsonormal ζ P) (hm : ∀ h, Measurable (ζ h)) (hp : 1 ≤ p) (ht : p ≠ ∞)
include hz hm hp ht

/-- Gaussian averaging at an angle `(a, b)` with `a ^ 2 + b ^ 2 = 1` is a contraction from `L^p` of
the path law to `L^p(P)`, for `1 ≤ p < ∞`. -/
theorem contract {a b : ℝ} (hu : a ^ 2 + b ^ 2 = 1) {F G : (H → ℝ) → E}
    (hf : MemLp F p (P.map fun x h ↦ ζ h x)) (hg : MemLp G p (P.map fun x h ↦ ζ h x)) :
    eLpNorm (avg ζ P a b F - avg ζ P a b G) p P ≤ eLpNorm (F - G) p (P.map fun x h ↦ ζ h x) := by
  have hrot := measurable_rot hm a b
  rw [← GaussianModels.rotated hz hm hu] at hf hg ⊢
  have hf' := hf.comp_of_map hrot.aemeasurable
  have hg' := hg.comp_of_map hrot.aemeasurable
  rw [eLpNorm_map_measure (hf.sub hg).aestronglyMeasurable hrot.aemeasurable]
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    (eLpNorm_integral_le hp ht (hf'.sub hg').aestronglyMeasurable)
  filter_upwards [(hf'.integrable hp).prod_right_ae, (hg'.integrable hp).prod_right_ae]
    with x hfx hgx
  exact (integral_sub hfx hgx).symm

/-- The Gaussian average of an `L^p` function of the process, at an angle `(a, b)` with
`a ^ 2 + b ^ 2 = 1`, is in `L^p(P)`. -/
theorem memLp_avg {a b : ℝ} (hu : a ^ 2 + b ^ 2 = 1) {F : (H → ℝ) → E}
    (hf : MemLp F p (P.map fun x h ↦ ζ h x)) : MemLp (avg ζ P a b F) p P := by
  have h := contract hz hm hp ht hu hf (MemLp.zero (ε := E))
  have h0 : avg ζ P a b (0 : (H → ℝ) → E) = 0 := by
    funext x
    simp [avg]
  rw [h0, sub_zero, sub_zero] at h
  exact h.trans_lt hf

/-- Strong continuity of Gaussian averaging: the averages of an `L^p` function `F` at angles tending
to `(1, 0)` converge to `F` in `L^p`, for `1 ≤ p < ∞`. -/
theorem approx [CompleteSpace E] {a b : ℕ → ℝ} (hu : ∀ n, a n ^ 2 + b n ^ 2 = 1)
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 0)) {F : (H → ℝ) → E}
    (hf : MemLp F p (P.map fun x h ↦ ζ h x)) :
    Tendsto (fun n ↦ eLpNorm (avg ζ P (a n) (b n) F - (fun x ↦ F (fun h ↦ ζ h x))) p P)
      atTop (𝓝 0) := by
  have hpath : Measurable (fun x h ↦ ζ h x) := Measurable.of_eval hm
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨n, i, g, hgc, hgd, hgF⟩ := CylinderDensity.dense hp ht hf hε3
  let G : (H → ℝ) → E := fun z ↦ g (fun j ↦ z (i j))
  change eLpNorm (G - F) p _ < ε / 3 at hgF
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hgd.continuous
  have hproj : Measurable (fun (z : H → ℝ) (j : Fin n) ↦ z (i j)) := by fun_prop
  have hGm : StronglyMeasurable G := hgd.continuous.stronglyMeasurable.comp_measurable hproj
  have hG : MemLp G p (P.map fun x h ↦ ζ h x) :=
    MemLp.of_bound hGm.aestronglyMeasurable C (.of_forall fun z ↦ hC _)
  -- on the cylinder, dominated convergence, first in the independent copy, then in `x`
  have hlim (x : Ω) : Tendsto (fun k ↦ avg ζ P (a k) (b k) G x) atTop (𝓝 (G fun h ↦ ζ h x)) := by
    have hconst : ∫ _, G (fun h ↦ ζ h x) ∂P = G fun h ↦ ζ h x := by simp
    rw [← hconst]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun k ↦ ?_)
      (integrable_const C) (fun k ↦ .of_forall fun y ↦ hC _) (.of_forall fun y ↦ ?_)
    · exact (hGm.comp_measurable ((measurable_rot hm (a k) (b k)).comp
        measurable_prodMk_left)).aestronglyMeasurable
    · refine (hgd.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun j ↦ ?_)
      simpa using (ha.mul_const (ζ (i j) x)).add (hb.mul_const (ζ (i j) y))
  have hGlim : Tendsto (fun k ↦ eLpNorm (avg ζ P (a k) (b k) G - fun x ↦ G fun h ↦ ζ h x) p P)
      atTop (𝓝 0) := by
    refine GraphLimits.dominated hp ht
      (fun k ↦ (memLp_avg hz hm hp ht (hu k) hG).aestronglyMeasurable) (memLp_const C)
      (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall hlim)
    have h := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun y ↦ G fun h ↦ a k * ζ h x + b k * ζ h y) (.of_forall fun y ↦ hC _)
    rwa [probReal_univ, mul_one] at h
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hGlim _ hε3] with k hk
  have h1 : eLpNorm (avg ζ P (a k) (b k) F - avg ζ P (a k) (b k) G) p P ≤ ε / 3 := by
    refine (contract hz hm hp ht (hu k) hf hG).trans ?_
    rw [eLpNorm_sub_comm]
    exact hgF.le
  have h3 : eLpNorm ((G - F) ∘ fun x h ↦ ζ h x) p P ≤ ε / 3 := by
    rw [← eLpNorm_map_measure (hG.sub hf).aestronglyMeasurable hpath.aemeasurable]
    exact hgF.le
  calc eLpNorm (avg ζ P (a k) (b k) F - fun x ↦ F fun h ↦ ζ h x) p P
      = eLpNorm ((avg ζ P (a k) (b k) F - avg ζ P (a k) (b k) G) +
          (avg ζ P (a k) (b k) G - fun x ↦ G fun h ↦ ζ h x) +
          (G - F) ∘ fun x h ↦ ζ h x) p P := by
        congr 1
        funext x
        simp
    _ ≤ eLpNorm (avg ζ P (a k) (b k) F - avg ζ P (a k) (b k) G) p P +
          eLpNorm (avg ζ P (a k) (b k) G - fun x ↦ G fun h ↦ ζ h x) p P +
          eLpNorm ((G - F) ∘ fun x h ↦ ζ h x) p P :=
        (eLpNorm_add_le hp).trans (add_le_add_left (eLpNorm_add_le hp) _)
    _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add h1 hk) h3
    _ = ε := ENNReal.add_thirds ε

end Kallenberg.Internal.MalliavinCalculus.GaussianRotation
