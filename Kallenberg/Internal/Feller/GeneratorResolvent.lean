/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.SemigroupContinuityEquations

/-! # Auxiliary results

[kallenberg2021], 17.4 (iii) and 17.6 (ii): the generator and the resolvent.

Lemmas for the proofs of the statements of `Kallenberg.Feller.Generator`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- Used for [kallenberg2021], Theorem 17.4 (iii): the generator satisfies the dissipativity
estimate `lam * ‖u‖ ≤ ‖lam * u - A u‖` on its domain, for every positive `lam`. -/
theorem norm_le_of_mem_domain (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    (u : (semigroupGenerator T).domain) :
    lam * ‖(u : C₀(S, ℝ))‖ ≤ ‖lam • (u : C₀(S, ℝ)) - semigroupGenerator T u‖ := by
  let k := u.2.choose
  let B : ℝ≥0 → ℝ := fun h ↦ ‖lam • (u : C₀(S, ℝ)) - k‖ +
    ‖(h : ℝ)⁻¹ • (T h u - (u : C₀(S, ℝ))) - k‖
  have hlim : Tendsto B (𝓝[>] 0) (𝓝 ‖lam • (u : C₀(S, ℝ)) - k‖) := by
    have hk : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ • (T h u - (u : C₀(S, ℝ))) - k)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [k, sub_self] using u.2.choose_spec.sub_const k
    simpa only [B, norm_zero, add_zero] using tendsto_const_nhds.add hk.norm
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hhreal : 0 < (h : ℝ) := by exact_mod_cast hh
  have hmain : (1 + lam * (h : ℝ)) * ‖(u : C₀(S, ℝ))‖ ≤
      ‖(u : C₀(S, ℝ))‖ + (h : ℝ) * ‖lam • (u : C₀(S, ℝ)) - k‖ +
        ‖T h u - (u : C₀(S, ℝ)) - (h : ℝ) • k‖ := by
    calc
      (1 + lam * (h : ℝ)) * ‖(u : C₀(S, ℝ))‖ =
          ‖(1 + lam * (h : ℝ)) • (u : C₀(S, ℝ))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ = ‖T h u + (h : ℝ) • (lam • (u : C₀(S, ℝ)) - k) -
          (T h u - (u : C₀(S, ℝ)) - (h : ℝ) • k)‖ := by
        congr 1
        module
      _ ≤ ‖T h u + (h : ℝ) • (lam • (u : C₀(S, ℝ)) - k)‖ +
          ‖T h u - (u : C₀(S, ℝ)) - (h : ℝ) • k‖ := norm_sub_le _ _
      _ ≤ (‖(u : C₀(S, ℝ))‖ + (h : ℝ) * ‖lam • (u : C₀(S, ℝ)) - k‖) +
          ‖T h u - (u : C₀(S, ℝ)) - (h : ℝ) • k‖ := by
        gcongr
        calc
          ‖T h u + (h : ℝ) • (lam • (u : C₀(S, ℝ)) - k)‖ ≤
              ‖T h u‖ + ‖(h : ℝ) • (lam • (u : C₀(S, ℝ)) - k)‖ := norm_add_le _ _
          _ ≤ ‖(u : C₀(S, ℝ))‖ + (h : ℝ) * ‖lam • (u : C₀(S, ℝ)) - k‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.coe_nonneg]
            exact add_le_add (norm_semigroup_le hT _ _) le_rfl
  have herr : (h : ℝ) * ‖(h : ℝ)⁻¹ • (T h u - (u : C₀(S, ℝ))) - k‖ =
      ‖T h u - (u : C₀(S, ℝ)) - (h : ℝ) • k‖ := by
    have heq : (h : ℝ)⁻¹ • (T h u - (u : C₀(S, ℝ))) - k =
        (h : ℝ)⁻¹ • (T h u - (u : C₀(S, ℝ)) - (h : ℝ) • k) := by
      calc
        (h : ℝ)⁻¹ • (T h u - (u : C₀(S, ℝ))) - k =
            (h : ℝ)⁻¹ • (T h u - (u : C₀(S, ℝ))) - (h : ℝ)⁻¹ • ((h : ℝ) • k) := by
          rw [smul_smul, inv_mul_cancel₀ hhreal.ne', one_smul]
        _ = _ := (smul_sub _ _ _).symm
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hhreal), ← mul_assoc,
      mul_inv_cancel₀ hhreal.ne', one_mul]
  dsimp only [B]
  apply le_of_mul_le_mul_right ?_ hhreal
  nlinarith

/-- The average over an initial interval of an exponentially weighted orbit converges to its
value at zero. -/
private lemma tendsto_average_weighted_semigroup (hT : IsFellerSemigroup T) {lam : ℝ}
    (g : C₀(S, ℝ)) :
    Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ •
      ∫ s in Set.Iic h, Real.exp (-lam * s) • T s g ∂lebesgueNNReal) (𝓝[>] 0) (𝓝 g) := by
  let q : ℝ → C₀(S, ℝ) := fun s ↦ Real.exp (-lam * s) • T s.toNNReal g
  have hTcont : Continuous fun t : ℝ≥0 ↦ T t g := (continuous_and_sub_eq_integral hT).1 g
  have hq : Continuous q := by
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (hTcont.comp continuous_real_toNNReal)
  have hderiv : HasDerivAt (fun u : ℝ ↦ ∫ x in 0..u, q x) (q 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
  have hcoe : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact hx
  have hq0 : q 0 = g := by simp [q, hT.zero]
  have havg : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ • ∫ x in 0..(h : ℝ), q x)
      (𝓝[>] 0) (𝓝 g) := by
    simpa only [Function.comp_def, zero_add, intervalIntegral.integral_same, sub_zero, hq0]
      using hderiv.tendsto_slope_zero_right.comp hcoe
  apply havg.congr'
  filter_upwards with h
  congr 1
  rw [← integral_indicator measurableSet_Iic]
  simpa only [q, Real.toNNReal_coe] using (integral_indicator_Iic_lebesgueNNReal q h).symm

/-- Step for [kallenberg2021], Theorem 17.4 (iii): a resolvent value belongs to the generator
domain, and the generator acts on it by `A (R_lam g) = lam * R_lam g - g`. -/
theorem fellerResolvent_mem_domain (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    (g : C₀(S, ℝ)) :
    ∃ h : fellerResolvent T lam g ∈ (semigroupGenerator T).domain,
      semigroupGenerator T ⟨fellerResolvent T lam g, h⟩ =
        lam • fellerResolvent T lam g - g := by
  let R := fellerResolvent T lam g
  let a : ℝ≥0 → ℝ := fun h ↦ Real.exp (lam * (h : ℝ))
  let I : ℝ≥0 → C₀(S, ℝ) := fun h ↦
    ∫ s in Set.Iic h, Real.exp (-lam * s) • T s g ∂lebesgueNNReal
  have havg : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ • I h) (𝓝[>] 0) (𝓝 g) :=
    tendsto_average_weighted_semigroup hT g
  have ha : Tendsto a (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous a := by fun_prop
    simpa only [a, NNReal.coe_zero, mul_zero, Real.exp_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hder : HasDerivAt (fun x : ℝ ↦ Real.exp (lam * x)) lam 0 := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero, one_mul, mul_one] using
      (Real.hasDerivAt_exp (lam * (0 : ℝ))).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul lam)
  have hcoe : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact hx
  have hs : Tendsto (fun h : ℝ≥0 ↦ ((a h - 1) / (h : ℝ))) (𝓝[>] 0) (𝓝 lam) := by
    have hd := hder.tendsto_slope_zero_right.comp hcoe
    simpa only [Function.comp_def, zero_add, mul_zero, Real.exp_zero, a, div_eq_inv_mul, smul_eq_mul] using hd
  have hlim : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ • (T h R - R)) (𝓝[>] 0)
      (𝓝 (lam • R - g)) := by
    have hc : Tendsto (fun h : ℝ≥0 ↦ ((a h - 1) / (h : ℝ)) • R - a h • ((h : ℝ)⁻¹ • I h))
        (𝓝[>] 0) (𝓝 (lam • R - g)) := by
      simpa only [one_smul] using (hs.smul_const R).sub (ha.smul havg)
    apply hc.congr
    intro h
    dsimp only [a, I, R]
    rw [apply_fellerResolvent_eq hT hlam]
    simp only [div_eq_mul_inv]
    module
  have hmem : R ∈ (semigroupGenerator T).domain := ⟨lam • R - g, hlim⟩
  refine ⟨hmem, ?_⟩
  exact tendsto_nhds_unique (⟨R, hmem⟩ : (semigroupGenerator T).domain).2.choose_spec hlim

/-- [kallenberg2021], Theorem 17.4 (iii): the graph of the generator consists precisely of
the pairs `(R_lam g, lam * R_lam g - g)`. -/
theorem mem_graph_semigroupGenerator_iff_resolvent (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    (p : C₀(S, ℝ) × C₀(S, ℝ)) :
    p ∈ (semigroupGenerator T).graph ↔
      ∃ g : C₀(S, ℝ), p = (fellerResolvent T lam g, lam • fellerResolvent T lam g - g) := by
  rcases p with ⟨x, y⟩
  constructor
  · intro hp
    obtain ⟨f, hfst, hsnd⟩ := (LinearPMap.mem_graph_iff (semigroupGenerator T)).mp hp
    let g : C₀(S, ℝ) := lam • (f : C₀(S, ℝ)) - semigroupGenerator T f
    obtain ⟨hr, hAr⟩ := fellerResolvent_mem_domain hT hlam g
    let r : (semigroupGenerator T).domain := ⟨fellerResolvent T lam g, hr⟩
    let u : (semigroupGenerator T).domain := f - r
    have hu : lam • (u : C₀(S, ℝ)) - semigroupGenerator T u = 0 := by
      dsimp only [u, r]
      rw [LinearPMap.map_sub]
      simp only [Submodule.coe_sub]
      change lam • ((f : C₀(S, ℝ)) - fellerResolvent T lam g) -
        (semigroupGenerator T f - semigroupGenerator T ⟨fellerResolvent T lam g, hr⟩) = 0
      rw [hAr]
      dsimp only [g]
      module
    have hn := norm_le_of_mem_domain hT hlam u
    rw [hu, norm_zero] at hn
    have hu0 : (u : C₀(S, ℝ)) = 0 := by
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg (u : C₀(S, ℝ))]
    have hfr : f = r := by
      apply Subtype.ext
      change (f : C₀(S, ℝ)) - (r : C₀(S, ℝ)) = 0 at hu0
      exact sub_eq_zero.mp hu0
    have hfrval : (f : C₀(S, ℝ)) = fellerResolvent T lam g := congrArg Subtype.val hfr
    refine ⟨g, Prod.ext ?_ ?_⟩
    · exact hfst.symm.trans hfrval
    · rw [← hsnd, ← hfrval]
      dsimp only [g]
      module
  · rintro ⟨g, hp⟩
    rw [hp]
    obtain ⟨hr, hAr⟩ := fellerResolvent_mem_domain hT hlam g
    exact (LinearPMap.mem_graph_iff (semigroupGenerator T)).mpr ⟨⟨fellerResolvent T lam g, hr⟩, rfl, hAr⟩

/-- Step for [kallenberg2021], Theorem 17.4 (iii): for positive `lam`, the generator domain is
the range of the resolvent at `lam`. -/
theorem domain_semigroupGenerator_eq_range (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) :
    ((semigroupGenerator T).domain : Set C₀(S, ℝ)) = Set.range (fellerResolvent T lam) := by
  ext f
  constructor
  · intro hf
    let u : (semigroupGenerator T).domain := ⟨f, hf⟩
    have hp := LinearPMap.mem_graph (semigroupGenerator T) u
    obtain ⟨g, hg⟩ := (mem_graph_semigroupGenerator_iff_resolvent hT hlam
      ((u : C₀(S, ℝ)), semigroupGenerator T u)).mp hp
    refine ⟨g, ?_⟩
    exact (congrArg Prod.fst hg).symm
  · rintro ⟨g, rfl⟩
    exact (fellerResolvent_mem_domain hT hlam g).choose

/-- Step for [kallenberg2021], Theorem 17.4 (iii): for `f` in the generator domain and every `g`,
`R_lam g = f` iff `lam * f - A f = g`. -/
theorem fellerResolvent_eq_iff (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    (f : (semigroupGenerator T).domain) (g : C₀(S, ℝ)) :
    fellerResolvent T lam g = f ↔ lam • (f : C₀(S, ℝ)) - semigroupGenerator T f = g := by
  constructor
  · intro h
    obtain ⟨hr, hAr⟩ := fellerResolvent_mem_domain hT hlam g
    have heq : (⟨fellerResolvent T lam g, hr⟩ : (semigroupGenerator T).domain) = f := Subtype.ext h
    rw [heq, h] at hAr
    rw [hAr]
    module
  · intro h
    have hp := LinearPMap.mem_graph (semigroupGenerator T) f
    obtain ⟨g', hg'⟩ := (mem_graph_semigroupGenerator_iff_resolvent hT hlam
      ((f : C₀(S, ℝ)), semigroupGenerator T f)).mp hp
    have hfst := congrArg Prod.fst hg'
    have hsnd := congrArg Prod.snd hg'
    simp only at hfst hsnd
    rw [← hfst] at hsnd
    have hgg' : g = g' := by
      have heq : lam • (f : C₀(S, ℝ)) - g = lam • (f : C₀(S, ℝ)) - g' := by
        rw [← h, ← hsnd]
        module
      exact sub_right_inj.mp heq
    rw [hgg']
    exact hfst.symm

/-- [kallenberg2021], Theorem 17.4 (iii): the generator is the unique partially defined
operator whose inverse-resolvent relation holds at every positive rate. -/
theorem existsUnique_operator_inverse_resolvent (hT : IsFellerSemigroup T) :
    (∃! A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ), ∀ lam : ℝ, 0 < lam →
        (A.domain : Set C₀(S, ℝ)) = Set.range (fellerResolvent T lam) ∧
          ∀ (f : A.domain) (g : C₀(S, ℝ)), fellerResolvent T lam g = f ↔ lam • (f : C₀(S, ℝ)) - A f = g) ∧
      ∀ lam : ℝ, 0 < lam →
        ((semigroupGenerator T).domain : Set C₀(S, ℝ)) = Set.range (fellerResolvent T lam) ∧
          ∀ (f : (semigroupGenerator T).domain) (g : C₀(S, ℝ)),
            fellerResolvent T lam g = f ↔ lam • (f : C₀(S, ℝ)) - semigroupGenerator T f = g := by
  have hgen : ∀ lam : ℝ, 0 < lam →
      ((semigroupGenerator T).domain : Set C₀(S, ℝ)) = Set.range (fellerResolvent T lam) ∧
        ∀ (f : (semigroupGenerator T).domain) (g : C₀(S, ℝ)),
          fellerResolvent T lam g = f ↔ lam • (f : C₀(S, ℝ)) - semigroupGenerator T f = g :=
    fun lam hlam ↦ ⟨domain_semigroupGenerator_eq_range hT hlam,
      fun f g ↦ fellerResolvent_eq_iff hT hlam f g⟩
  refine ⟨⟨semigroupGenerator T, hgen, ?_⟩, hgen⟩
  intro A hA
  have hdom : A.domain = (semigroupGenerator T).domain := by
    apply SetLike.ext'
    exact (hA 1 zero_lt_one).1.trans (hgen 1 zero_lt_one).1.symm
  apply LinearPMap.ext hdom
  intro x hxA hxG
  have hxrange : x ∈ Set.range (fellerResolvent T 1) := by
    rw [← (hA 1 zero_lt_one).1]
    exact hxA
  obtain ⟨g, hg⟩ := hxrange
  have hAeq := ((hA 1 zero_lt_one).2 ⟨x, hxA⟩ g).mp hg
  have hGeq := ((hgen 1 zero_lt_one).2 ⟨x, hxG⟩ g).mp hg
  simp only [one_smul] at hAeq hGeq
  exact sub_right_inj.mp (hAeq.trans hGeq.symm)

/-- [kallenberg2021], Theorem 17.6 (ii): right differentiability of an orbit at zero,
membership in the generator domain, and membership in a resolvent range are equivalent. -/
theorem differentiableAt_zero_tfae (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    (f : C₀(S, ℝ)) :
    [DifferentiableWithinAt ℝ (fun s : ℝ ↦ T s.toNNReal f) (Set.Ici 0) 0,
      f ∈ (semigroupGenerator T).domain,
      f ∈ Set.range (fellerResolvent T lam)].TFAE := by
  tfae_have 2 ↔ 3 := by
    rw [← domain_semigroupGenerator_eq_range hT hlam]
    rfl
  tfae_have 2 → 1 := by
    intro hf
    simpa using (hasDerivWithinAt_fellerSemigroup hT ⟨f, hf⟩ 0).1.differentiableWithinAt
  tfae_have 1 → 2 := by
    intro hd
    have hd' := (hd.hasDerivWithinAt).mono Set.Ioi_subset_Ici_self
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hd'
    have hreal : Tendsto (fun x : ℝ ↦ (x.toNNReal : ℝ)⁻¹ • (T x.toNNReal f - f)) (𝓝[>] 0)
        (𝓝 (derivWithin (fun s : ℝ ↦ T s.toNNReal f) (Set.Ici 0) 0)) := by
      apply hslope.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : 0 ≤ x := hx.le
      simp only [slope_def_module, sub_zero, Real.toNNReal_zero, hT.zero,
        ContinuousLinearMap.id_apply, Real.coe_toNNReal _ hx0]
    exact ⟨derivWithin (fun s : ℝ ↦ T s.toNNReal f) (Set.Ici 0) 0,
      tendsto_nhdsGT_zero_iff_toNNReal.mpr hreal⟩
  tfae_finish

end Kallenberg.Internal.Feller
