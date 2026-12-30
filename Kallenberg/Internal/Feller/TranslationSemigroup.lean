/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.Feller.SemigroupChecks
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.UrysohnsLemma

/-! # Auxiliary results: the translation semigroup of the line and its generator

Lemmas for the proofs of the statements of `Kallenberg.Feller.Operators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

/-! ### The translation operator -/

/-- Precomposition with a cocompact map does not increase the uniform norm. -/
private lemma norm_comp_le (f : C₀(ℝ, ℝ)) (g : CocompactMap ℝ ℝ) :
    ‖f.comp g‖ ≤ ‖f‖ := by
  have hcomp : (f.comp g).toBCF = f.toBCF.compContinuous g.toContinuousMap := by
    ext x
    rfl
  calc
    ‖f.comp g‖ = ‖(f.comp g).toBCF‖ := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm
    _ = ‖f.toBCF.compContinuous g.toContinuousMap‖ := by rw [hcomp]
    _ ≤ ‖f.toBCF‖ := BoundedContinuousFunction.norm_compContinuous_le _ _
    _ = ‖f‖ := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

/-- The translation operator `T_t f (x) = f (x + t)` on `C₀(ℝ, ℝ)`. -/
private noncomputable def translOp (t : ℝ≥0) : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ) :=
  LinearMap.mkContinuous
    (ZeroAtInftyContinuousMap.compLinearMap
      (Homeomorph.toCocompactMap (Homeomorph.addRight (t : ℝ))))
    1 (fun f => by
      rw [one_mul]
      exact norm_comp_le f _)

/-- The formula `T_t f (x) = f (x + t)`. -/
private lemma translOp_apply (t : ℝ≥0) (f : C₀(ℝ, ℝ)) (x : ℝ) :
    translOp t f x = f (x + (t : ℝ)) := by
  rfl

/-- `T_t` does not increase the uniform norm. -/
private lemma norm_translOp_apply_le (t : ℝ≥0) (f : C₀(ℝ, ℝ)) :
    ‖translOp t f‖ ≤ ‖f‖ :=
  norm_comp_le f _

/-- The translation operators form a Feller semigroup. -/
private lemma translOp_isFellerSemigroup : IsFellerSemigroup (translOp : ℝ≥0 → C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ)) where
  zero := by
    ext f x
    simp [translOp_apply]
  add := by
    intro s t
    ext f x
    simp [translOp_apply, add_assoc]
  nonneg := by
    intro t f hf x
    rw [translOp_apply]
    exact hf _
  norm_le_one := by
    intro t
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    simpa using norm_translOp_apply_le t f
  tendsto_zero := by
    intro f x
    have h1 : Tendsto (fun t : ℝ≥0 => x + (t : ℝ)) (𝓝 0) (𝓝 (x + 0)) :=
      tendsto_const_nhds.add (continuous_subtype_val.tendsto 0)
    have h2 := (f.continuous.tendsto (x + 0)).comp h1
    simpa [translOp_apply, Function.comp_def] using h2

/-- The translation semigroup is conservative. -/
private lemma translOp_isConservativeSemigroup : IsConservativeSemigroup (translOp : ℝ≥0 → C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ)) := by
  intro t x
  refine IsGreatest.isLUB ⟨?_, ?_⟩
  · obtain ⟨h, hh1, -, hhcomp, hhrange⟩ :=
      exists_continuous_one_zero_of_isCompact (s := {x + (t : ℝ)}) (t := ∅)
        isCompact_singleton isClosed_empty (Set.disjoint_empty _)
    let F : C₀(ℝ, ℝ) :=
      { toFun := h
        continuous_toFun := h.continuous
        zero_at_infty' := hhcomp.is_zero_at_infty }
    have hFp : F (x + (t : ℝ)) = 1 := by
      simpa [F] using hh1 (Set.mem_singleton (x + (t : ℝ)))
    refine ⟨F, fun y => (hhrange y).2, ?_⟩
    rw [translOp_apply]
    exact hFp
  · rintro r ⟨f, hf, rfl⟩
    rw [translOp_apply]
    exact hf _

/-! ### The generator of the translation semigroup -/

/-- A norm-convergent difference quotient of the translation semigroup gives a right derivative
at every point. -/
private lemma hasDerivWithinAt_Ioi_of_tendsto_transl {f g : C₀(ℝ, ℝ)}
    (h : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (translOp t f - f)) (𝓝[>] 0) (𝓝 g)) :
    ∀ x : ℝ, HasDerivWithinAt f (g x) (Set.Ioi x) x := by
  intro x
  have hnorm : Tendsto (fun t : ℝ≥0 => ‖((t : ℝ)⁻¹ • (translOp t f - f)) - g‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp h
  have hconv : Tendsto (fun t : ℝ≥0 => ((t : ℝ)⁻¹ • (translOp t f - f)) x) (𝓝[>] 0) (𝓝 (g x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hnorm
    have hle := norm_apply_le_norm_zeroAtInfty (((t : ℝ)⁻¹ • (translOp t f - f)) - g) x
    simpa using hle
  have hconv' : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * (f (x + (t : ℝ)) - f x))
      (𝓝[>] 0) (𝓝 (g x)) := by
    refine hconv.congr fun t => ?_
    simp [translOp_apply, smul_eq_mul]
  let F : ℝ → ℝ := fun u => u⁻¹ * (f (x + u) - f x)
  have hconvR : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
    have h1 : Tendsto (fun t : ℝ≥0 => F (t : ℝ)) (𝓝[>] (0 : ℝ≥0)) (𝓝 (g x)) := hconv'
    have h2 : Tendsto F ((𝓝[>] (0 : ℝ≥0)).map (fun t : ℝ≥0 => (t : ℝ))) (𝓝 (g x)) :=
      tendsto_map'_iff.mpr h1
    have hmap : (𝓝[>] (0 : ℝ≥0)).map (fun t : ℝ≥0 => (t : ℝ)) = 𝓝[>] (0 : ℝ) := by
      simp
    rwa [hmap] at h2
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Set.Ioi x \ {x} = Set.Ioi x := by simp
  rw [hset]
  have hback : Tendsto (fun y : ℝ => y - x) (𝓝[>] x) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun y : ℝ => y - x) := continuous_id.sub continuous_const
      simpa using (hcont.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact sub_pos.mpr hy
  have hcomp : Tendsto (fun y : ℝ => (y - x)⁻¹ * (f (x + (y - x)) - f x))
      (𝓝[>] x) (𝓝 (g x)) := hconvR.comp hback
  have hfun : slope f x = fun y : ℝ => (y - x)⁻¹ * (f (x + (y - x)) - f x) := by
    funext y
    simp [slope_def_module, smul_eq_mul]
  rw [hfun]
  exact hcomp

/-- If a continuous function has a continuous right derivative everywhere, it is differentiable with
that derivative everywhere. -/
private lemma hasDerivAt_of_hasDerivWithinAt_Ioi {f g : ℝ → ℝ}
    (hfcont : Continuous f) (hgcont : Continuous g)
    (hderiv : ∀ x, HasDerivWithinAt f (g x) (Set.Ioi x) x) :
    ∀ x, HasDerivAt f (g x) x := by
  intro x
  let a : ℝ := x - 1
  have hintFTC : ∀ u : ℝ, ∫ y in a..u, g y = f u - f a := by
    intro u
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (hfcont.continuousOn) (fun y _ => hderiv y) (hgcont.intervalIntegrable a u)
  have hderivInt : HasDerivAt (fun u : ℝ => ∫ y in a..u, g y) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hgcont.intervalIntegrable a x)
      (hgcont.stronglyMeasurableAtFilter volume (𝓝 x)) (hgcont.continuousAt)
  have heq : (fun u : ℝ => ∫ y in a..u, g y) = fun u : ℝ => f u - f a := by
    funext u
    exact hintFTC u
  rw [heq] at hderivInt
  simpa using (hasDerivAt_sub_const_iff (f a)).mp hderivInt

/-- If `f` is differentiable everywhere with derivative `g ∈ C₀(ℝ)`, then the difference quotients
converge to `g` in the uniform norm. -/
private lemma tendsto_translOp_of_hasDerivAt {f g : C₀(ℝ, ℝ)}
    (hderiv : ∀ x : ℝ, HasDerivAt f (g x) x) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (translOp t f - f)) (𝓝[>] 0) (𝓝 g) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have huc : UniformContinuous (fun x : ℝ => g x) :=
    ZeroAtInftyContinuousMap.uniformContinuous g
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) hε2
  have hsmall : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, (t : ℝ) < δ := by
    have hcont : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      (continuous_subtype_val.tendsto (0 : ℝ≥0)).mono_left nhdsWithin_le_nhds
    exact hcont.eventually (Iio_mem_nhds hδpos)
  filter_upwards [self_mem_nhdsWithin, hsmall] with t htpos htδ
  have htposR : 0 < (t : ℝ) := by exact_mod_cast htpos
  have hnorm : ‖((t : ℝ)⁻¹ • (translOp t f - f)) - g‖ ≤ ε / 2 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    rw [BoundedContinuousFunction.norm_le hε2.le]
    intro x
    change ‖((((t : ℝ)⁻¹ • (translOp t f - f)) - g) x)‖ ≤ ε / 2
    rw [ZeroAtInftyContinuousMap.sub_apply]
    have hux : ((t : ℝ)⁻¹ • (translOp t f - f)) x = (t : ℝ)⁻¹ * (f (x + (t : ℝ)) - f x) := by
      simp [translOp_apply, smul_eq_mul]
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (f := fun y : ℝ => f y)
      (f' := fun y : ℝ => g y) (a := x) (b := x + (t : ℝ)) (by linarith)
      f.continuous.continuousOn (fun y _ => hderiv y)
    have hceq' : g c = (t : ℝ)⁻¹ * (f (x + (t : ℝ)) - f x) := by
      rw [hceq]
      have hsub : x + (t : ℝ) - x = (t : ℝ) := add_sub_cancel_left _ _
      rw [hsub, div_eq_inv_mul]
    have huxc : ((t : ℝ)⁻¹ • (translOp t f - f)) x = g c := by
      rw [hux, ← hceq']
    have hdist : dist c x < δ := by
      rw [Real.dist_eq]
      have hc' : |c - x| < (t : ℝ) := by
        rw [abs_of_pos (sub_pos.mpr hc.1)]
        linarith [hc.2]
      exact lt_trans hc' htδ
    have hgclose : ‖g c - g x‖ < ε / 2 := by
      simpa [Real.dist_eq, Real.norm_eq_abs] using hδ hdist
    rw [huxc]
    exact le_of_lt hgclose
  rw [dist_eq_norm]
  exact hnorm.trans_lt (half_lt_self hε)

/-! ### The translation semigroup and its generator -/

/-- Check of `IsFellerSemigroup` and `semigroupGenerator`: the translations `T_t f (x) = f(x + t)`
of `ℝ` form a conservative Feller semigroup. Its generator is `f ↦ f'`, and the domain is the set of
all differentiable `f ∈ C₀(ℝ)` with `f' ∈ C₀(ℝ)`. -/
theorem exists_translation_semigroup :
    ∃ T : ℝ≥0 → C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ), (∀ t f x, T t f x = f (x + t)) ∧ IsFellerSemigroup T ∧ IsConservativeSemigroup T ∧
      ∀ f g : C₀(ℝ, ℝ), (f, g) ∈ (semigroupGenerator T).graph ↔ ∀ x, HasDerivAt f (g x) x := by
  refine ⟨translOp, ?_, translOp_isFellerSemigroup, translOp_isConservativeSemigroup, ?_⟩
  · intro t f x
    exact translOp_apply t f x
  · intro f g
    constructor
    · intro h
      have hTend := (mem_graph_semigroupGenerator_iff translOp f g).mp h
      have hright := hasDerivWithinAt_Ioi_of_tendsto_transl hTend
      exact hasDerivAt_of_hasDerivWithinAt_Ioi f.continuous g.continuous hright
    · intro h
      exact (mem_graph_semigroupGenerator_iff translOp f g).mpr (tendsto_translOp_of_hasDerivAt h)

end Kallenberg.Internal.Feller
