/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.GeneratorResolvent

/-! # Auxiliary results ([kallenberg2021], 17.12 and the maximum principle)

Lemmas for the proofs of the statements of `Kallenberg.Feller.HilleYosida`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S]

/-- A nonzero function in `C₀(S, ℝ)` attains its norm in absolute value. -/
theorem exists_abs_apply_eq_norm (f : C₀(S, ℝ)) (hf : f ≠ 0) :
    ∃ x : S, |f x| = ‖f‖ := by
  have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hmem : f ⁻¹' Metric.ball (0 : ℝ) (‖f‖ / 2) ∈ Filter.cocompact S :=
    zero_at_infty f (Metric.ball_mem_nhds 0 (half_pos hpos))
  obtain ⟨K, hKcompact, hKsub⟩ := Filter.mem_cocompact.mp hmem
  have hKne : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hle : ‖f‖ ≤ ‖f‖ / 2 := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (f := f.toBCF) (by positivity)).2 fun y ↦ ?_
      have hy : y ∈ Kᶜ := by simp [h]
      have hy' : f y ∈ Metric.ball (0 : ℝ) (‖f‖ / 2) := hKsub hy
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy'
      simpa [Real.norm_eq_abs] using le_of_lt hy'
    linarith
  obtain ⟨x, hxK, hxmax⟩ := hKcompact.exists_isMaxOn hKne (continuous_abs.comp f.continuous).continuousOn
  have hhalf : ‖f‖ / 2 ≤ |f x| := by
    by_contra hlt
    have hlt' : |f x| < ‖f‖ / 2 := not_le.mp hlt
    have hle : ‖f‖ ≤ ‖f‖ / 2 := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (f := f.toBCF) (by positivity)).2 fun y ↦ ?_
      by_cases hy : y ∈ K
      · have hyx : |f y| ≤ |f x| := hxmax hy
        have : |f y| < ‖f‖ / 2 := lt_of_le_of_lt hyx hlt'
        simpa [Real.norm_eq_abs] using le_of_lt this
      · have hy' : f y ∈ Metric.ball (0 : ℝ) (‖f‖ / 2) := hKsub hy
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy'
        simpa [Real.norm_eq_abs] using le_of_lt hy'
    linarith
  refine ⟨x, le_antisymm ?_ ?_⟩
  · simpa [Real.norm_eq_abs] using f.toBCF.norm_coe_le_norm x
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (f := f.toBCF) (by positivity)).2 fun y ↦ ?_
    by_cases hy : y ∈ K
    · simpa [Real.norm_eq_abs] using hxmax hy
    · have hy' : f y ∈ Metric.ball (0 : ℝ) (‖f‖ / 2) := hKsub hy
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy'
      have : |f y| ≤ |f x| := le_of_lt (lt_of_lt_of_le hy' hhalf)
      simpa [Real.norm_eq_abs] using this

/-- [kallenberg2021], before Lemma 17.12: an operator on `C₀(S)` which satisfies the
positive-maximum principle is dissipative. -/
theorem isDissipative_of_positiveMaximumPrinciple {A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)}
    (hA : A.PositiveMaximumPrinciple) : A.IsDissipative := by
  intro lam _hlam f
  rcases eq_or_ne (f : C₀(S, ℝ)) 0 with hf | hf
  · have hf' : f = 0 := Subtype.ext hf
    simp [hf']
  · obtain ⟨x, hx⟩ := exists_abs_apply_eq_norm (f : C₀(S, ℝ)) hf
    have hnorm_nonneg : 0 ≤ ‖(f : C₀(S, ℝ))‖ := norm_nonneg _
    by_cases hsign : 0 ≤ (f : C₀(S, ℝ)) x
    · have hfx : (f : C₀(S, ℝ)) x = ‖(f : C₀(S, ℝ))‖ := by
        rw [← hx, abs_of_nonneg hsign]
      have hle : ∀ y, (f : C₀(S, ℝ)) y ≤ (f : C₀(S, ℝ)) x := fun y ↦ by
        rw [hfx]
        calc (f : C₀(S, ℝ)) y ≤ |(f : C₀(S, ℝ)) y| := le_abs_self _
          _ ≤ ‖(f : C₀(S, ℝ))‖ := (f : C₀(S, ℝ)).toBCF.norm_coe_le_norm y
      have hAx : A f x ≤ 0 := hA f x (by rw [hfx]; exact hnorm_nonneg) hle
      have hval : (lam • (f : C₀(S, ℝ)) - A f) x =
          lam * (f : C₀(S, ℝ)) x - A f x := by simp
      have hge : lam * ‖(f : C₀(S, ℝ))‖ ≤ (lam • (f : C₀(S, ℝ)) - A f) x := by
        rw [hval, hfx]
        nlinarith
      calc lam * ‖(f : C₀(S, ℝ))‖ ≤ (lam • (f : C₀(S, ℝ)) - A f) x := hge
        _ ≤ |(lam • (f : C₀(S, ℝ)) - A f) x| := le_abs_self _
        _ = ‖(lam • (f : C₀(S, ℝ)) - A f) x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖lam • (f : C₀(S, ℝ)) - A f‖ := by
          simpa using (lam • (f : C₀(S, ℝ)) - A f).toBCF.norm_coe_le_norm x
    · have hneg : (f : C₀(S, ℝ)) x < 0 := lt_of_not_ge hsign
      have hfx : (f : C₀(S, ℝ)) x = -‖(f : C₀(S, ℝ))‖ := by
        rw [← hx, abs_of_neg hneg, neg_neg]
      let nf : A.domain := -f
      have hnfnonneg : 0 ≤ (nf : C₀(S, ℝ)) x := by
        have hnf : (nf : C₀(S, ℝ)) = -(f : C₀(S, ℝ)) := rfl
        rw [hnf, ZeroAtInftyContinuousMap.coe_neg, Pi.neg_apply, hfx, neg_neg]
        exact hnorm_nonneg
      have hle : ∀ y, (nf : C₀(S, ℝ)) y ≤ (nf : C₀(S, ℝ)) x := fun y ↦ by
        have hnf : (nf : C₀(S, ℝ)) = -(f : C₀(S, ℝ)) := rfl
        rw [hnf, ZeroAtInftyContinuousMap.coe_neg, Pi.neg_apply, Pi.neg_apply, hfx, neg_neg]
        calc -(f : C₀(S, ℝ)) y ≤ |(f : C₀(S, ℝ)) y| := neg_le_abs _
          _ ≤ ‖(f : C₀(S, ℝ))‖ := (f : C₀(S, ℝ)).toBCF.norm_coe_le_norm y
      have hAnf : A nf x ≤ 0 := hA nf x hnfnonneg hle
      have hAneg : A nf = - A f := by simpa [nf] using A.map_neg f
      have hAx_nonneg : 0 ≤ A f x := by
        rw [hAneg] at hAnf
        simp only [ZeroAtInftyContinuousMap.coe_neg, Pi.neg_apply] at hAnf
        linarith
      have hval : (lam • (f : C₀(S, ℝ)) - A f) x =
          lam * (f : C₀(S, ℝ)) x - A f x := by simp
      have hle_neg : (lam • (f : C₀(S, ℝ)) - A f) x ≤ -(lam * ‖(f : C₀(S, ℝ))‖) := by
        rw [hval, hfx]
        nlinarith
      have hLle : lam * ‖(f : C₀(S, ℝ))‖ ≤ |(lam • (f : C₀(S, ℝ)) - A f) x| := by
        have hneg' : lam * ‖(f : C₀(S, ℝ))‖ ≤ -(lam • (f : C₀(S, ℝ)) - A f) x := by
          linarith
        exact hneg'.trans (neg_le_abs _)
      calc lam * ‖(f : C₀(S, ℝ))‖ ≤ |(lam • (f : C₀(S, ℝ)) - A f) x| := hLle
        _ = ‖(lam • (f : C₀(S, ℝ)) - A f) x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖lam • (f : C₀(S, ℝ)) - A f‖ := by
          simpa using (lam • (f : C₀(S, ℝ)) - A f).toBCF.norm_coe_le_norm x

/-- The positive part `y ↦ max (f y) 0` of a function in `C₀(S, ℝ)`. -/
private noncomputable def posPartZeroAtInfty (f : C₀(S, ℝ)) : C₀(S, ℝ) where
  toFun := fun y ↦ max (f y) 0
  continuous_toFun := f.continuous.max continuous_const
  zero_at_infty' := by
    have h : Tendsto (fun y ↦ max (f y) 0) (Filter.cocompact S) (𝓝 (max 0 0)) :=
      Filter.Tendsto.max (zero_at_infty f) tendsto_const_nhds
    simpa using h

/-- Step for [kallenberg2021], Theorem 17.11, necessity of (iii): the generator of a Feller
semigroup satisfies the positive-maximum principle. -/
theorem positiveMaximumPrinciple_semigroupGenerator {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hT : IsFellerSemigroup T) :
    (semigroupGenerator T).PositiveMaximumPrinciple := by
  intro f x hf0 hmax
  let P : C₀(S, ℝ) := posPartZeroAtInfty (f : C₀(S, ℝ))
  have hP_nonneg : ∀ y, 0 ≤ P y := fun y ↦ le_max_right _ _
  have hf_le_P : ∀ y, (f : C₀(S, ℝ)) y ≤ P y := fun y ↦ le_max_left _ _
  have hP_le_fx : ∀ y, P y ≤ (f : C₀(S, ℝ)) x := fun y ↦ max_le (hmax y) hf0
  have hnormP : ‖P‖ = (f : C₀(S, ℝ)) x := by
    refine le_antisymm ?_ ?_
    · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (f := P.toBCF) hf0).2 fun y ↦ ?_
      simpa [Real.norm_eq_abs, abs_of_nonneg (hP_nonneg y)] using hP_le_fx y
    · have hPx : P x = (f : C₀(S, ℝ)) x := max_eq_left hf0
      calc (f : C₀(S, ℝ)) x = P x := hPx.symm
        _ ≤ |P x| := le_abs_self _
        _ = ‖P x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖P‖ := by simpa using P.toBCF.norm_coe_le_norm x
  have hT_contraction : ∀ h : ℝ≥0, T h (f : C₀(S, ℝ)) x ≤ (f : C₀(S, ℝ)) x := by
    intro h
    have h1 : T h (f : C₀(S, ℝ)) x ≤ T h P x := by
      have hsub : ∀ y, 0 ≤ (P - (f : C₀(S, ℝ))) y := fun y ↦
        sub_nonneg.mpr (hf_le_P y)
      have hnonneg := hT.nonneg h (P - (f : C₀(S, ℝ))) hsub x
      simpa using hnonneg
    have h2 : T h P x ≤ ‖P‖ :=
      (le_abs_self (T h P x)).trans (abs_semigroup_apply_le hT P h x)
    exact h1.trans (h2.trans_eq hnormP)
  have hev : Continuous (fun g : C₀(S, ℝ) ↦ g x) := by
    have h1 : Continuous (fun g : C₀(S, ℝ) ↦ g.toBCF) :=
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
    have h2 : Continuous (fun g : BoundedContinuousFunction S ℝ ↦ g x) :=
      (BoundedContinuousFunction.evalCLM (𝕜 := ℝ) x).continuous
    exact h2.comp h1
  have hlim : Tendsto (fun h : ℝ≥0 ↦ ((h : ℝ)⁻¹ • (T h (f : C₀(S, ℝ)) - (f : C₀(S, ℝ)))) x)
      (𝓝[>] 0) (𝓝 ((semigroupGenerator T f) x)) :=
    (hev.tendsto _).comp f.2.choose_spec
  have hevent : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0,
      ((h : ℝ)⁻¹ • (T h (f : C₀(S, ℝ)) - (f : C₀(S, ℝ)))) x ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hhpos : 0 < (h : ℝ) := by exact_mod_cast hh
    have hval : ((h : ℝ)⁻¹ • (T h (f : C₀(S, ℝ)) - (f : C₀(S, ℝ)))) x =
        (h : ℝ)⁻¹ * (T h (f : C₀(S, ℝ)) x - (f : C₀(S, ℝ)) x) := by
      simp
    rw [hval]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hhpos.le)
      (sub_nonpos.mpr (hT_contraction h))
  exact le_of_tendsto hlim hevent

/-- [kallenberg2021], Lemma 17.12: let `(A, 𝒟)` be the generator of a Feller semigroup, and let
`(A', 𝒟')` be an extension of it which satisfies the positive-maximum principle. Then
`(A', 𝒟') = (A, 𝒟)`. -/
theorem semigroupGenerator_eq_of_le [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hT : IsFellerSemigroup T)
    {A' : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)} (hle : semigroupGenerator T ≤ A')
    (hA' : A'.PositiveMaximumPrinciple) :
    semigroupGenerator T = A' := by
  have hdiss : A'.IsDissipative := isDissipative_of_positiveMaximumPrinciple hA'
  have hdom : (semigroupGenerator T).domain = A'.domain := by
    refine le_antisymm hle.1 ?_
    intro x hx'
    let x' : A'.domain := ⟨x, hx'⟩
    let g : C₀(S, ℝ) := x - A' x'
    let R : C₀(S, ℝ) := fellerResolvent T 1 g
    obtain ⟨hr, hAR⟩ := fellerResolvent_mem_domain hT zero_lt_one g
    have hR' := hle.1 hr
    let R' : A'.domain := ⟨R, hR'⟩
    have hA'R : A' R' = R - g := by
      have h1 : A' R' = semigroupGenerator T ⟨R, hr⟩ :=
        (hle.2 (x := ⟨R, hr⟩) (y := R') rfl).symm
      have hAR' : semigroupGenerator T ⟨R, hr⟩ = R - g := by
        dsimp only [R]
        rw [hAR, one_smul]
      rw [h1, hAR']
    let y' : A'.domain := x' - R'
    have hyzero : (1 : ℝ) • (y' : C₀(S, ℝ)) - A' y' = 0 := by
      have hsub : A' y' = A' x' - A' R' := by
        change A' (x' - R') = A' x' - A' R'
        exact A'.map_sub x' R'
      rw [hsub, hA'R]
      change (1 : ℝ) • (x - R) - (A' x' - (R - g)) = 0
      dsimp only [g]
      module
    have hdiss_y := hdiss 1 zero_lt_one y'
    rw [hyzero, norm_zero] at hdiss_y
    have hy0 : (y' : C₀(S, ℝ)) = 0 := by
      have hnorm0 : ‖(y' : C₀(S, ℝ))‖ = 0 := by
        have hnorm_nonneg : 0 ≤ ‖(y' : C₀(S, ℝ))‖ := norm_nonneg _
        linarith
      exact norm_eq_zero.mp hnorm0
    have hx_eq_R : x = R := by
      have hy'coe : (y' : C₀(S, ℝ)) = x - R := rfl
      rw [hy'coe] at hy0
      exact sub_eq_zero.mp hy0
    rw [hx_eq_R]
    exact hr
  exact LinearPMap.eq_of_le_of_domain_eq hle hdom

end Kallenberg.Internal.Feller
