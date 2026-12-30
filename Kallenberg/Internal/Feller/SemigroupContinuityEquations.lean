/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.ResolventEquation
public import Kallenberg.Internal.Feller.ResolventRangeDensity
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Auxiliary results

[kallenberg2021], 17.4 (iv) and 17.6: strong continuity, forward and backward equations.

Lemmas for the proofs of the statements of `Kallenberg.Feller.Generator`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- Singletons have measure zero for Lebesgue measure on the nonnegative half-line. -/
private local instance instNullSingletonClassLebesgueNNReal : NullSingletonClass lebesgueNNReal :=
  ⟨Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton⟩

/-- Step for [kallenberg2021], Theorem 17.4 (iii): for `lam > 0`,
`T_h R_lam g = e^{lam h} (R_lam g - ∫_0^h e^{-lam s} T_s g ds)`. -/
theorem apply_fellerResolvent_eq (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    (g : C₀(S, ℝ)) (h : ℝ≥0) :
    T h (fellerResolvent T lam g) = Real.exp (lam * h) •
      (fellerResolvent T lam g -
        ∫ s in Set.Iic h, Real.exp (-lam * s) • T s g ∂lebesgueNNReal) := by
  let q : ℝ → C₀(S, ℝ) := fun s ↦ Real.exp (-lam * s) • T s.toNNReal g
  have hq : Integrable (fun s : ℝ≥0 ↦ q s) lebesgueNNReal := by
    simpa only [q, Real.toNNReal_coe] using integrable_weighted_semigroup hT hlam g
  have hcomm : T h (fellerResolvent T lam g) = fellerResolvent T lam (T h g) := by
    have hc := congrArg (fun L : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) ↦ L g)
      (semigroup_comp_resolvent hT hlam h)
    simpa only [ContinuousLinearMap.comp_apply] using hc
  have hshift : T h (fellerResolvent T lam g) =
      Real.exp (lam * h) • ∫ s : ℝ≥0, q ((h : ℝ) + (s : ℝ)) ∂lebesgueNNReal := by
    rw [hcomm, (fellerResolvent_eq_integral hT hlam (T h g)).2, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with s
    simp only [q, ← ContinuousLinearMap.comp_apply, ← hT.add, add_comm s h,
      Real.toNNReal_coe, ← NNReal.coe_add, smul_smul]
    congr 1
    rw [← Real.exp_add]
    congr 1
    simp only [NNReal.coe_add]
    ring
  have hRq : fellerResolvent T lam g = ∫ s : ℝ≥0, q s ∂lebesgueNNReal := by
    simpa only [q, Real.toNNReal_coe] using (fellerResolvent_eq_integral hT hlam g).2
  have hdecomp := integral_add_compl (s := Set.Iic h) measurableSet_Iic hq
  simp only [Set.compl_Iic] at hdecomp
  have htail : (∫ s in Set.Ioi h, q s ∂lebesgueNNReal) =
      ∫ s in Set.Ici h, q s ∂lebesgueNNReal := integral_Ici_eq_integral_Ioi.symm
  have hsub : fellerResolvent T lam g -
        ∫ s in Set.Iic h, Real.exp (-lam * s) • T s g ∂lebesgueNNReal =
      ∫ s in Set.Ici h, q s ∂lebesgueNNReal := by
    rw [hRq, ← htail]
    simp only [q, Real.toNNReal_coe] at hdecomp ⊢
    rw [← hdecomp]
    abel
  rw [hshift, integral_add_lebesgueNNReal,
    setIntegral_Ici_eq_indicator_lebesgueNNReal, integral_indicator measurableSet_Ici, hsub]

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- The norm of an exponentially weighted orbit integral over an initial interval. -/
private lemma norm_weighted_integral_Iic_le (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    (g : C₀(S, ℝ)) (h : ℝ≥0) :
    ‖∫ s in Set.Iic h, Real.exp (-lam * s) • T s g ∂lebesgueNNReal‖ ≤ (h : ℝ) * ‖g‖ := by
  let q : ℝ → C₀(S, ℝ) := fun s ↦ Real.exp (-lam * s) • T s.toNNReal g
  have heq : (∫ s in Set.Iic h, Real.exp (-lam * s) • T s g ∂lebesgueNNReal) =
      ∫ s in 0..(h : ℝ), q s := by
    rw [← integral_indicator measurableSet_Iic]
    simpa only [q, Real.toNNReal_coe] using integral_indicator_Iic_lebesgueNNReal q h
  rw [heq]
  calc
    ‖∫ s in 0..(h : ℝ), q s‖ ≤ ‖g‖ * |(h : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le h.coe_nonneg] at hx
      have hx0 : 0 ≤ x := hx.1.le
      have hexp : Real.exp (-lam * x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hx0)
      simp only [q, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.toNNReal_of_nonneg hx0]
      calc
        Real.exp (-lam * x) * ‖T ⟨x, hx0⟩ g‖ ≤ 1 * ‖g‖ := by
          exact mul_le_mul hexp (norm_semigroup_le hT g _) (norm_nonneg _) zero_le_one
        _ = ‖g‖ := one_mul _
    _ = (h : ℝ) * ‖g‖ := by
      rw [sub_zero, abs_of_nonneg h.coe_nonneg, mul_comm]

/-- A resolvent value is norm-continuous under the semigroup at time zero. -/
private lemma tendsto_semigroup_resolvent_zero (hT : IsFellerSemigroup T) {lam : ℝ}
    (hlam : 0 < lam) (g : C₀(S, ℝ)) :
    Tendsto (fun h : ℝ≥0 ↦ T h (fellerResolvent T lam g)) (𝓝 0)
      (𝓝 (fellerResolvent T lam g)) := by
  let R := fellerResolvent T lam g
  let B : ℝ≥0 → ℝ := fun h ↦
    (Real.exp (lam * h) - 1) * ‖R‖ + Real.exp (lam * h) * ((h : ℝ) * ‖g‖)
  have hB : Tendsto B (𝓝 0) (𝓝 0) := by
    have hc : Continuous B := by fun_prop
    simpa only [B, NNReal.coe_zero, mul_zero, Real.exp_zero, sub_self, zero_mul, zero_add] using
      hc.tendsto 0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun h ↦ norm_nonneg _) (fun h ↦ ?_) hB
  rw [apply_fellerResolvent_eq hT hlam]
  have hexp : 1 ≤ Real.exp (lam * (h : ℝ)) :=
    Real.one_le_exp (mul_nonneg hlam.le h.coe_nonneg)
  calc
    ‖Real.exp (lam * (h : ℝ)) •
        (R - ∫ s in Set.Iic h, Real.exp (-lam * s) • T s g ∂lebesgueNNReal) - R‖ =
        ‖(Real.exp (lam * (h : ℝ)) - 1) • R -
          Real.exp (lam * (h : ℝ)) •
            ∫ s in Set.Iic h, Real.exp (-lam * s) • T s g ∂lebesgueNNReal‖ := by
      congr 1
      module
    _ ≤ ‖(Real.exp (lam * (h : ℝ)) - 1) • R‖ +
        ‖Real.exp (lam * (h : ℝ)) •
          ∫ s in Set.Iic h, Real.exp (-lam * s) • T s g ∂lebesgueNNReal‖ := norm_sub_le _ _
    _ = (Real.exp (lam * (h : ℝ)) - 1) * ‖R‖ + Real.exp (lam * (h : ℝ)) *
        ‖∫ s in Set.Iic h, Real.exp (-lam * s) • T s g ∂lebesgueNNReal‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (sub_nonneg.mpr hexp)]
    _ ≤ B h := by
      dsimp only [B]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (norm_weighted_integral_Iic_le hT hlam g h)
          (Real.exp_pos _).le)

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- Semigroup operators do not increase distances. -/
private lemma dist_semigroup_le (hT : IsFellerSemigroup T) (r : ℝ≥0) (a b : C₀(S, ℝ)) :
    dist (T r a) (T r b) ≤ dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_semigroup_le hT _ _

/-- Every orbit is continuous in norm at time zero. -/
private lemma tendsto_semigroup_zero (hT : IsFellerSemigroup T) (f : C₀(S, ℝ)) :
    Tendsto (fun h : ℝ≥0 ↦ T h f) (𝓝 0) (𝓝 f) := by
  have hdense := (range_fellerResolvent_eq_and_dense hT).2 1 zero_lt_one
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := hdense.exists_dist_lt f (show 0 < ε / 3 by positivity)
  obtain ⟨a, rfl⟩ := hg
  have ha := Metric.tendsto_nhds.1 (tendsto_semigroup_resolvent_zero hT zero_lt_one a)
    (ε / 3) (by positivity)
  filter_upwards [ha] with h hh
  calc
    dist (T h f) f ≤ dist (T h f) (fellerResolvent T 1 a) +
        dist (fellerResolvent T 1 a) f := dist_triangle _ _ _
    _ ≤ (dist (T h f) (T h (fellerResolvent T 1 a)) +
        dist (T h (fellerResolvent T 1 a)) (fellerResolvent T 1 a)) +
        dist (fellerResolvent T 1 a) f := by
      gcongr
      exact dist_triangle _ _ _
    _ ≤ (dist f (fellerResolvent T 1 a) + ε / 3) +
        dist (fellerResolvent T 1 a) f := by
      exact add_le_add (add_le_add (dist_semigroup_le hT h f _) hh.le) le_rfl
    _ < ε := by
      rw [dist_comm (fellerResolvent T 1 a) f]
      linarith

/-- Every orbit of a Feller semigroup is continuous in norm. -/
private lemma continuous_semigroup (hT : IsFellerSemigroup T) (f : C₀(S, ℝ)) :
    Continuous fun t : ℝ≥0 ↦ T t f := by
  rw [continuous_iff_continuousAt]
  intro t
  let d : ℝ≥0 → ℝ≥0 := fun s ↦ max (s - t) (t - s)
  have hd : Tendsto d (𝓝 t) (𝓝 0) := by
    have hc : Continuous d := by fun_prop
    simpa only [d, tsub_self, max_self] using hc.tendsto t
  have hlim : Tendsto (fun s ↦ dist (T (d s) f) f) (𝓝 t) (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.mp (tendsto_semigroup_zero hT f)).comp hd
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun s ↦ dist_nonneg) (Eventually.of_forall fun s ↦ ?_) hlim
  by_cases hts : t ≤ s
  · have hdval : d s = s - t := by
      dsimp only [d]
      rw [tsub_eq_zero_of_le hts, max_eq_left (zero_le : (0 : ℝ≥0) ≤ s - t)]
    have hsem : T (d s) (T t f) = T s f := by
      rw [← ContinuousLinearMap.comp_apply, ← hT.add, hdval, tsub_add_cancel_of_le hts]
    have hcomm : T (d s) (T t f) = T t (T (d s) f) := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        ← hT.add, ← hT.add, add_comm]
    calc
      dist (T s f) (T t f) = dist (T (d s) (T t f)) (T t f) := by rw [hsem]
      _ = dist (T t (T (d s) f)) (T t f) := by rw [hcomm]
      _ ≤ dist (T (d s) f) f := dist_semigroup_le hT t _ _
  · have hst : s ≤ t := le_of_not_ge hts
    have hdval : d s = t - s := by
      dsimp only [d]
      rw [tsub_eq_zero_of_le hst, max_eq_right (zero_le : (0 : ℝ≥0) ≤ t - s)]
    have hsem : T (d s) (T s f) = T t f := by
      rw [← ContinuousLinearMap.comp_apply, ← hT.add, hdval, tsub_add_cancel_of_le hst]
    have hcomm : T (d s) (T s f) = T s (T (d s) f) := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        ← hT.add, ← hT.add, add_comm]
    calc
      dist (T s f) (T t f) = dist (T s f) (T (d s) (T s f)) := by rw [hsem]
      _ = dist (T s (T (d s) f)) (T s f) := by rw [hcomm, dist_comm]
      _ ≤ dist (T (d s) f) f := dist_semigroup_le hT s _ _

/-- Joint convergence of times and vectors gives convergence of the semigroup values. -/
theorem tendsto_apply_of_tendsto (hT : IsFellerSemigroup T) {ι : Type*} {l : Filter ι} {s : ι → ℝ≥0} {t : ℝ≥0}
    {f : ι → C₀(S, ℝ)} {g : C₀(S, ℝ)} (hs : Tendsto s l (𝓝 t)) (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun n ↦ T (s n) (f n)) l (𝓝 (T t g)) := by
  have htime : Tendsto (fun n ↦ T (s n) g) l (𝓝 (T t g)) :=
    (continuous_semigroup hT g).continuousAt.tendsto.comp hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf' := Metric.tendsto_nhds.1 hf (ε / 2) (by positivity)
  have ht' := Metric.tendsto_nhds.1 htime (ε / 2) (by positivity)
  filter_upwards [hf', ht'] with n hn htn
  calc
    dist (T (s n) (f n)) (T t g) ≤ dist (T (s n) (f n)) (T (s n) g) +
        dist (T (s n) g) (T t g) := dist_triangle _ _ _
    _ ≤ dist (f n) g + dist (T (s n) g) (T t g) :=
      add_le_add (dist_semigroup_le hT (s n) (f n) g) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hn htn
    _ = ε := by ring

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- [kallenberg2021], Theorem 17.4 (iv): semigroup operators preserve the generator domain and
commute with the generator there. -/
theorem semigroupGenerator_comm (hT : IsFellerSemigroup T) (t : ℝ≥0)
    (f : (semigroupGenerator T).domain) :
    ∃ h : T t f ∈ (semigroupGenerator T).domain,
      semigroupGenerator T ⟨T t f, h⟩ = T t (semigroupGenerator T f) := by
  have hlim : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ • (T h (T t f) - T t f)) (𝓝[>] 0)
      (𝓝 (T t (semigroupGenerator T f))) := by
    have hc := (T t).continuous.continuousAt.tendsto.comp f.2.choose_spec
    apply hc.congr
    intro h
    simp only [Function.comp_apply, map_smul, map_sub]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← hT.add, ← hT.add, add_comm]
  have hmem : T t f ∈ (semigroupGenerator T).domain :=
    ⟨T t (semigroupGenerator T f), hlim⟩
  refine ⟨hmem, ?_⟩
  exact tendsto_nhds_unique (⟨T t f, hmem⟩ : (semigroupGenerator T).domain).2.choose_spec hlim

/-- Convergence at zero from the right is unchanged by extending a function from the nonnegative
reals to all real arguments with `Real.toNNReal`. -/
theorem tendsto_nhdsGT_zero_iff_toNNReal {E : Type*} [TopologicalSpace E] {F : ℝ≥0 → E} {a : E} :
    Tendsto F (𝓝[>] 0) (𝓝 a) ↔ Tendsto (fun x : ℝ ↦ F x.toNNReal) (𝓝[>] 0) (𝓝 a) := by
  constructor
  · intro h
    have hr : Tendsto Real.toNNReal (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (continuous_real_toNNReal.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Real.toNNReal_pos.mpr hx
    exact h.comp hr
  · intro h
    have hr : Tendsto (fun x : ℝ≥0 ↦ (x : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hx
    simpa only [Function.comp_def, Real.toNNReal_coe] using h.comp hr

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- A domain vector has the expected right-hand derivative at every nonnegative time. -/
private lemma hasDerivWithinAt_semigroup_right (hT : IsFellerSemigroup T)
    (f : (semigroupGenerator T).domain) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ T s.toNNReal f) (T t (semigroupGenerator T f))
      (Set.Ioi (t : ℝ)) (t : ℝ) := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have hg : Tendsto (fun h : ℝ ↦ (h.toNNReal : ℝ)⁻¹ • (T h.toNNReal f - f)) (𝓝[>] 0)
      (𝓝 (semigroupGenerator T f)) :=
    tendsto_nhdsGT_zero_iff_toNNReal.mp f.2.choose_spec
  have ht : Tendsto (fun y : ℝ ↦ y - (t : ℝ)) (𝓝[>] (t : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun y : ℝ ↦ y - (t : ℝ)) := continuous_id.sub continuous_const
      simpa using (hc.tendsto (t : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact sub_pos.mpr hy
  have hc := (T t).continuous.continuousAt.tendsto.comp (hg.comp ht)
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : 0 ≤ y := t.coe_nonneg.trans hy.le
  have hd0 : 0 ≤ y - (t : ℝ) := sub_nonneg.mpr hy.le
  have hnn : (y - (t : ℝ)).toNNReal + t = y.toNNReal := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, Real.coe_toNNReal _ hd0, Real.coe_toNNReal _ hy0]
    ring
  have hsem : T y.toNNReal f = T (y - (t : ℝ)).toNNReal (T t f) := by
    rw [← hnn, hT.add]
    rfl
  have hcomm : T t (T (y - (t : ℝ)).toNNReal f) = T (y - (t : ℝ)).toNNReal (T t f) := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← hT.add, ← hT.add, add_comm]
  simp only [Function.comp_apply, slope_def_module, map_smul, map_sub]
  rw [hsem, Real.coe_toNNReal _ hd0, hcomm, Real.toNNReal_coe]

/-- [kallenberg2021], Theorem 17.6 (i): every orbit is continuous, and a domain orbit is the
integral of its generator orbit. -/
theorem continuous_and_sub_eq_integral (hT : IsFellerSemigroup T) :
    (∀ f : C₀(S, ℝ), Continuous fun t ↦ T t f) ∧
      ∀ (f : (semigroupGenerator T).domain) (t : ℝ≥0),
        T t f - f = ∫ s in Set.Iic t, T s (semigroupGenerator T f) ∂lebesgueNNReal := by
  refine ⟨continuous_semigroup hT, fun f t ↦ ?_⟩
  let F : ℝ → C₀(S, ℝ) := fun s ↦ T s.toNNReal f
  let G : ℝ → C₀(S, ℝ) := fun s ↦ T s.toNNReal (semigroupGenerator T f)
  have hFcont : Continuous F := (continuous_semigroup hT f).comp continuous_real_toNNReal
  have hGcont : Continuous G :=
    (continuous_semigroup hT (semigroupGenerator T f)).comp continuous_real_toNNReal
  have hInt : (∫ y in 0..(t : ℝ), G y) = F (t : ℝ) - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right hFcont.continuousOn
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) (t : ℝ) := by
        simpa only [min_eq_left t.coe_nonneg, max_eq_right t.coe_nonneg] using hx
      simpa only [F, G, Real.coe_toNNReal _ hx'.1.le] using
        hasDerivWithinAt_semigroup_right hT f x.toNNReal
    · exact hGcont.intervalIntegrable _ _
  rw [← integral_indicator measurableSet_Iic]
  have hconvert := integral_indicator_Iic_lebesgueNNReal G t
  have hconvert' : (∫ x : ℝ≥0, (Set.Iic t).indicator
      (fun s : ℝ≥0 ↦ T s (semigroupGenerator T f)) x ∂lebesgueNNReal) = ∫ y in 0..(t : ℝ), G y := by
    simpa only [G, Real.toNNReal_coe] using hconvert
  rw [hconvert', hInt]
  simp only [F, Real.toNNReal_coe, Real.toNNReal_zero, hT.zero, ContinuousLinearMap.id_apply]

/-- [kallenberg2021], Theorem 17.6 (ii): a domain orbit has the expected derivative within the
nonnegative real times, and the semigroup and generator commute on the domain. -/
theorem hasDerivWithinAt_fellerSemigroup (hT : IsFellerSemigroup T)
    (f : (semigroupGenerator T).domain) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ T s.toNNReal f) (T t (semigroupGenerator T f)) (Set.Ici 0) t ∧
      ∃ h : T t f ∈ (semigroupGenerator T).domain,
        T t (semigroupGenerator T f) = semigroupGenerator T ⟨T t f, h⟩ := by
  have hderiv : HasDerivWithinAt (fun s : ℝ ↦ T s.toNNReal f)
      (T t (semigroupGenerator T f)) (Set.Ici 0) (t : ℝ) := by
    by_cases ht : t = 0
    · subst t
      simpa only [NNReal.coe_zero] using (hasDerivWithinAt_semigroup_right hT f 0).Ici_of_Ioi
    · let F : ℝ → C₀(S, ℝ) := fun s ↦ T s.toNNReal f
      let G : ℝ → C₀(S, ℝ) := fun s ↦ T s.toNNReal (semigroupGenerator T f)
      have hGcont : Continuous G :=
        (continuous_semigroup hT (semigroupGenerator T f)).comp continuous_real_toNNReal
      have hrep (x : ℝ) (hx : 0 ≤ x) : F x = f + ∫ y in 0..x, G y := by
        have hf := (continuous_and_sub_eq_integral hT).2 f x.toNNReal
        rw [← integral_indicator measurableSet_Iic] at hf
        have hconvert := integral_indicator_Iic_lebesgueNNReal G x.toNNReal
        have hconvert' : (∫ y : ℝ≥0, (Set.Iic x.toNNReal).indicator
            (fun s : ℝ≥0 ↦ T s (semigroupGenerator T f)) y ∂lebesgueNNReal) =
            ∫ y in 0..(x.toNNReal : ℝ), G y := by
          simpa only [G, Real.toNNReal_coe] using hconvert
        rw [hconvert'] at hf
        have hf' : F x - f = ∫ y in 0..x, G y := by
          simpa only [F, Real.coe_toNNReal _ hx] using hf
        exact (sub_eq_iff_eq_add.mp hf').trans (add_comm _ _)
      have htpos : (0 : ℝ) < (t : ℝ) := by
        exact_mod_cast (pos_iff_ne_zero.mpr ht)
      have hdint : HasDerivAt (fun u : ℝ ↦ ∫ y in 0..u, G y) (G (t : ℝ)) (t : ℝ) :=
        intervalIntegral.integral_hasDerivAt_right (hGcont.intervalIntegrable _ _)
          (hGcont.stronglyMeasurableAtFilter _ _) hGcont.continuousAt
      have hdF : HasDerivAt F (G (t : ℝ)) (t : ℝ) := by
        apply (HasDerivAt.const_add (f : C₀(S, ℝ)) hdint).congr_of_eventuallyEq
        filter_upwards [Ici_mem_nhds htpos] with x hx
        exact hrep x hx
      have hdF' : HasDerivAt F (T t (semigroupGenerator T f)) (t : ℝ) := by
        simpa only [G, Real.toNNReal_coe] using hdF
      exact hdF'.hasDerivWithinAt
  refine ⟨hderiv, ?_⟩
  obtain ⟨hmem, hcomm⟩ := semigroupGenerator_comm hT t f
  exact ⟨hmem, hcomm.symm⟩

end Kallenberg.Internal.Feller
