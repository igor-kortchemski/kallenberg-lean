/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.PotentialZeroAtInfty
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.FeynmanKacGenerator
public import Kallenberg.Feller.Dynkin
public import Kallenberg.Internal.Feller.SmoothCompactSupport
public import Kallenberg.Martingale.ContinuousTime
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Auxiliary results: Uniqueness in the Cauchy problem for a diffusion that does not explode

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.FeynmanKac`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

/-! ### A Feller semigroup applied to a function which depends on the time -/

section TimeDependent

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- Let `A` be the generator of a Feller semigroup `T`, and let `W_s`, in the domain of `A`, have
the right derivative `W'_s` in the norm of `C₀(S)`. If `W`, `W'` and `A W` are continuous, then
`T_h W_h - W_0 = ∫_0^h T_r (W'_r + A W_r) dr`. -/
theorem semigroup_apply_sub_eq_integral_of_hasDerivWithinAt (hT : IsFellerSemigroup T) {W W' B : ℝ≥0 → C₀(S, ℝ)} (hW : Continuous W)
    (hW' : Continuous W') (hB : Continuous B) (h : ℝ≥0)
    (hder : ∀ r : ℝ≥0, r < h → HasDerivWithinAt (fun s : ℝ ↦ W s.toNNReal) (W' r) (Set.Ioi (r : ℝ)) r)
    (hdom : ∀ r, ∃ hr : W r ∈ (semigroupGenerator T).domain, semigroupGenerator T ⟨W r, hr⟩ = B r) :
    T h (W h) - W 0 = ∫ r in 0..(h : ℝ), T r.toNNReal (W' r.toNNReal + B r.toNNReal) := by
  have hcomp : ∀ {G : ℝ≥0 → C₀(S, ℝ)}, Continuous G → Continuous fun s : ℝ ↦ T s.toNNReal (G s.toNNReal) := fun {G} hG ↦ by
    rw [continuous_iff_continuousAt]
    intro s₀
    exact Kallenberg.Internal.Feller.tendsto_apply_of_tendsto hT (continuous_real_toNNReal.tendsto s₀)
      ((hG.comp continuous_real_toNNReal).tendsto s₀)
  have hd : ∀ s ∈ Set.Ioo (min (0 : ℝ) h) (max (0 : ℝ) h), HasDerivWithinAt (fun s : ℝ ↦ T s.toNNReal (W s.toNNReal))
      (T s.toNNReal (W' s.toNNReal + B s.toNNReal)) (Set.Ioi s) s := by
    intro s hs
    rw [min_eq_left h.coe_nonneg, max_eq_right h.coe_nonneg] at hs
    have hsc : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ hs.1.le
    have h1 := hder s.toNNReal (by rw [← NNReal.coe_lt_coe, hsc]; exact hs.2)
    rw [hsc] at h1
    obtain ⟨hr, hBr⟩ := hdom s.toNNReal
    have h2 := (hasDerivWithinAt_fellerSemigroup hT ⟨_, hr⟩ s.toNNReal).1
    rw [hsc, hBr] at h2
    have h2' : HasDerivWithinAt (fun r : ℝ ↦ T r.toNNReal (W s.toNNReal)) (T s.toNNReal (B s.toNNReal)) (Set.Ioi s) s :=
      h2.mono fun r hr ↦ hs.1.le.trans (le_of_lt hr)
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h1 h2' ⊢
    rw [map_add]
    have h3 : Tendsto (fun r : ℝ ↦ T r.toNNReal (slope (fun s : ℝ ↦ W s.toNNReal) s r)) (𝓝[>] s) (𝓝 (T s.toNNReal (W' s.toNNReal))) :=
      Kallenberg.Internal.Feller.tendsto_apply_of_tendsto hT ((continuous_real_toNNReal.tendsto s).mono_left nhdsWithin_le_nhds) h1
    refine (h3.add h2').congr fun r ↦ ?_
    simp only [slope_def_module, map_smul, map_sub]
    rw [← smul_add]
    congr 1
    abel
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hcomp hW).continuousOn hd
    ((hcomp (hW'.add hB)).intervalIntegrable 0 h)
  rw [key, Real.toNNReal_coe, Real.toNNReal_zero, hT.zero]
  rfl

/-- The preceding formula on the interval `[s, s + h]`. -/
private lemma semigroup_apply_sub_eq_integral_add (hT : IsFellerSemigroup T) {W W' B : ℝ≥0 → C₀(S, ℝ)} (hW : Continuous W)
    (hW' : Continuous W') (hB : Continuous B) {t : ℝ≥0}
    (hder : ∀ r : ℝ≥0, r < t → HasDerivWithinAt (fun s : ℝ ↦ W s.toNNReal) (W' r) (Set.Ioi (r : ℝ)) r)
    (hdom : ∀ r, ∃ hr : W r ∈ (semigroupGenerator T).domain, semigroupGenerator T ⟨W r, hr⟩ = B r) (s h : ℝ≥0) (hsh : s + h ≤ t) :
    T h (W (s + h)) - W s = ∫ r in 0..(h : ℝ), T r.toNNReal (W' (s + r.toNNReal) + B (s + r.toNNReal)) := by
  have hc : Continuous fun r : ℝ≥0 ↦ s + r := by fun_prop
  have h1 := semigroup_apply_sub_eq_integral_of_hasDerivWithinAt hT (W := fun r ↦ W (s + r)) (W' := fun r ↦ W' (s + r))
    (B := fun r ↦ B (s + r)) (hW.comp hc) (hW'.comp hc) (hB.comp hc) h (fun r hr ↦ ?_) (fun r ↦ hdom (s + r))
  · simpa only [add_zero] using h1
  · have h2 := hder (s + r) ((by gcongr : s + r < s + h).trans_le hsh)
    rw [NNReal.coe_add] at h2
    have h3 : HasDerivWithinAt (fun x : ℝ ↦ (s : ℝ) + x) 1 (Set.Ioi (r : ℝ)) r := (hasDerivWithinAt_id _ _).const_add _
    have h4 := HasDerivWithinAt.scomp (r : ℝ) h2 h3 fun x hx ↦ add_lt_add_right (Set.mem_Ioi.1 hx) _
    rw [one_smul] at h4
    refine h4.congr (fun x hx ↦ ?_) ?_
    · simp only [Function.comp_apply]
      rw [Real.toNNReal_add s.coe_nonneg (r.coe_nonneg.trans (le_of_lt hx)), Real.toNNReal_coe]
    · simp only [Function.comp_apply]
      rw [Real.toNNReal_add s.coe_nonneg r.coe_nonneg, Real.toNNReal_coe, Real.toNNReal_coe]

end TimeDependent

/-! ### The martingale of a function which depends on the time -/

section Martingale

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}

private lemma setIntegral_Iic_eq_intervalIntegral (y : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Set.Iic t, y s ∂lebesgueNNReal = ∫ r in 0..(t : ℝ), y r.toNNReal := by
  rw [← integral_indicator measurableSet_Iic]
  simpa only [Real.toNNReal_coe] using Kallenberg.Internal.Feller.integral_indicator_Iic_lebesgueNNReal (fun r : ℝ ↦ y r.toNNReal) t

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma isRightContinuous_toOnePoint_path {G : ℝ≥0 → C₀(S, ℝ)} (hG : Continuous G) {x : ℝ≥0 → OnePoint S}
    (hx : IsRightContinuous x) : IsRightContinuous fun r ↦ (G r).toOnePoint (x r) := by
  intro r₀
  have h1 : Tendsto (fun r ↦ (G r₀).toOnePoint (x r)) (𝓝[>] r₀) (𝓝 ((G r₀).toOnePoint (x r₀))) :=
    ((G r₀).toOnePoint.continuous.tendsto _).comp (hx r₀)
  have h2 : Tendsto (fun r ↦ (G r - G r₀).toOnePoint (x r)) (𝓝[>] r₀) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun r ↦ ‖G r - G r₀‖) (fun r ↦ Kallenberg.Internal.Feller.abs_toOnePoint_le _ _) ?_
    exact (tendsto_iff_norm_sub_tendsto_zero.1 (hG.tendsto r₀)).mono_left nhdsWithin_le_nhds
  have h3 := h2.add h1
  rw [zero_add] at h3
  refine h3.congr fun r ↦ ?_
  change Kallenberg.Internal.Feller.evalOnePointCLM (x r) (G r - G r₀) + Kallenberg.Internal.Feller.evalOnePointCLM (x r) (G r₀) = _
  rw [map_sub, sub_add_cancel]
  rfl

/-- The process `e^{-V_r} G_r(X_r)`, with `V_r = ∫_0^r v(X_u) du`. -/
private noncomputable def discounted (v : S → ℝ) (G : ℝ≥0 → C₀(S, ℝ)) (r : ℝ≥0) (ω : FellerPath S) : ℝ :=
  Real.exp (-∫ u in Set.Iic r, (ω.1 u).elim 0 v ∂lebesgueNNReal) * (G r).toOnePoint (ω.1 r)

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma isRightContinuous_discounted {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x) (hvb : ∃ C, ∀ x, v x ≤ C)
    {G : ℝ≥0 → C₀(S, ℝ)} (hG : Continuous G) (ω : FellerPath S) : IsRightContinuous fun r ↦ discounted v G r ω := fun r ↦
  ((Real.continuous_exp.comp (continuous_setIntegral_elim hv hv0 hvb ω).neg).continuousWithinAt).mul
    (isRightContinuous_toOnePoint_path hG ω.2.isCadlag.isRightContinuous r)

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma abs_discounted_le {v : S → ℝ} (hv0 : ∀ x, 0 ≤ v x) {G : ℝ≥0 → C₀(S, ℝ)} {C : ℝ} (hC : ∀ r, ‖G r‖ ≤ C) (r : ℝ≥0)
    (ω : FellerPath S) : |discounted v G r ω| ≤ C := by
  rw [discounted, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-∫ u in Set.Iic r, (ω.1 u).elim 0 v ∂lebesgueNNReal) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact setIntegral_elim_nonneg hv0 r ω
  calc _ ≤ 1 * |(G r).toOnePoint (ω.1 r)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ C := by rw [one_mul]; exact (Kallenberg.Internal.Feller.abs_toOnePoint_le _ _).trans (hC r)

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
private lemma measurable_discounted {v : S → ℝ} (hv : Continuous v) (G : ℝ≥0 → C₀(S, ℝ)) (r : ℝ≥0) :
    Measurable[fellerFiltration S r] (discounted v G r) :=
  (Real.measurable_exp.comp (adapted_setIntegral_elim hv r).neg).mul
    ((G r).toOnePoint.continuous.measurable.comp (Kallenberg.Internal.Feller.adapted_eval r))

/-- 
`E_x (∫_0^h e^{-V_{s+u}} k_{s+u}(X_{s+u}) du ; F) = E_x (e^{-V_s} (∫_0^h T'_u k_{s+u} du)(X_s) ; F)`
for `F ∈ 𝓕_s`. -/
private lemma setIntegral_integral_discounted (hQ : IsFellerFamily T Q) {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hvb : ∃ C, ∀ x, v x ≤ C) {T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hTs : IsFellerSemigroup T')
    (hT' : ∀ t (f : C₀(S, ℝ)) (x : S), T' t f x = feynmanKacTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
      (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 f) x)
    {k : ℝ≥0 → C₀(S, ℝ)} (hk : Continuous k) {C : ℝ} (hC : ∀ r, ‖k r‖ ≤ C) (s h : ℝ≥0) (x : OnePoint S) {F : Set (FellerPath S)}
    (hF : MeasurableSet[fellerFiltration S s] F) :
    ∫ ω in F, ∫ u in Set.Iic h, discounted v k (s + u) ω ∂lebesgueNNReal ∂Q x =
      ∫ ω in F, Real.exp (-∫ u in Set.Iic s, (ω.1 u).elim 0 v ∂lebesgueNNReal) *
        (∫ r in 0..(h : ℝ), T' r.toNNReal (k (s + r.toNNReal))).toOnePoint (ω.1 s) ∂Q x := by
  have hP : IsProbabilityMeasure (Q x) := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1.isProbabilityMeasure x
  have hfin := Kallenberg.Internal.Feller.isFiniteMeasure_restrict_Iic_lebesgueNNReal h
  have hTk : Continuous fun u : ℝ≥0 ↦ T' u (k (s + u)) := by
    rw [continuous_iff_continuousAt]
    intro s₀
    exact Kallenberg.Internal.Feller.tendsto_apply_of_tendsto hTs tendsto_id ((hk.comp (continuous_const.add continuous_id)).tendsto s₀)
  have hTkb : ∀ u, ‖T' u (k (s + u))‖ ≤ C := fun u ↦
    (Kallenberg.Internal.Feller.norm_apply_le_of_norm_le_one (hTs.norm_le_one u) _).trans (hC _)
  have hle : ∀ r, Measurable (discounted v k r) := fun r ↦ (measurable_discounted hv k r).mono ((fellerFiltration S).le r) le_rfl
  have h1 : Measurable fun p : ℝ≥0 × FellerPath S ↦ discounted v k (s + p.1) p.2 :=
    (Kallenberg.Internal.Feller.measurable_uncurry_of_isRightContinuous hle (isRightContinuous_discounted hv hv0 hvb hk)).comp
      ((measurable_fst.const_add s).prodMk measurable_snd)
  let Ψ : ℝ≥0 → FellerPath S → ℝ := fun u ω ↦
    Real.exp (-∫ u in Set.Iic s, (ω.1 u).elim 0 v ∂lebesgueNNReal) * (T' u (k (s + u))).toOnePoint (ω.1 s)
  have hE : Measurable fun ω : FellerPath S ↦ Real.exp (-∫ u in Set.Iic s, (ω.1 u).elim 0 v ∂lebesgueNNReal) :=
    Real.measurable_exp.comp (measurable_setIntegral_elim hv s).neg
  have h2 : Measurable fun p : ℝ≥0 × FellerPath S ↦ Ψ p.1 p.2 :=
    Kallenberg.Internal.Feller.measurable_uncurry_of_isRightContinuous (Y := Ψ)
      (fun u ↦ hE.mul ((T' u (k (s + u))).toOnePoint.continuous.measurable.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval s)))
      fun ω ↦ (continuous_const.mul ((Kallenberg.Internal.Feller.evalOnePointCLM (ω.1 s)).continuous.comp hTk)).isRightContinuous
  have hΨb : ∀ u ω, |Ψ u ω| ≤ C := fun u ω ↦ by
    have h3 : Real.exp (-∫ u in Set.Iic s, (ω.1 u).elim 0 v ∂lebesgueNNReal) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact setIntegral_elim_nonneg hv0 s ω
    simp only [Ψ, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ 1 * |(T' u (k (s + u))).toOnePoint (ω.1 s)| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      _ ≤ C := by rw [one_mul]; exact (Kallenberg.Internal.Feller.abs_toOnePoint_le _ _).trans (hTkb u)
  have hint1 : Integrable (Function.uncurry fun (ω : FellerPath S) (u : ℝ≥0) ↦ discounted v k (s + u) ω)
      (((Q x).restrict F).prod (lebesgueNNReal.restrict (Set.Iic h))) :=
    Integrable.of_bound (h1.comp measurable_swap).aestronglyMeasurable C (ae_of_all _ fun p ↦ abs_discounted_le hv0 hC _ _)
  have hint2 : Integrable (Function.uncurry fun (ω : FellerPath S) (u : ℝ≥0) ↦ Ψ u ω)
      (((Q x).restrict F).prod (lebesgueNNReal.restrict (Set.Iic h))) :=
    Integrable.of_bound (h2.comp measurable_swap).aestronglyMeasurable C (ae_of_all _ fun p ↦ hΨb _ _)
  rw [integral_integral_swap hint1]
  have h4 : ∀ u, ∫ ω in F, discounted v k (s + u) ω ∂Q x = ∫ ω in F, Ψ u ω ∂Q x := fun u ↦ by
    have h5 := setIntegral_exp_neg_mul_elim_add hQ hv hv0 hvb hT' s u (k (s + u)) x hF
    simp only [elim_zero_eq_toOnePoint] at h5
    exact h5
  simp only [h4]
  rw [← integral_integral_swap hint2]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Ψ]
  rw [integral_const_mul]
  congr 1
  rw [setIntegral_Iic_eq_intervalIntegral]
  exact (Kallenberg.Internal.Feller.evalOnePointCLM (ω.1 s)).intervalIntegral_comp_comm
    ((hTk.comp continuous_real_toNNReal).intervalIntegrable 0 h)

/-- The process `Z_s = e^{-V_s} W_s(X_s) - ∫_0^s e^{-V_r} k_r(X_r) dr`, stopped at the time `t`. -/
private noncomputable def discountedMartingale (v : S → ℝ) (W k : ℝ≥0 → C₀(S, ℝ)) (t s : ℝ≥0) (ω : FellerPath S) : ℝ :=
  discounted v W (min s t) ω - ∫ r in Set.Iic (min s t), discounted v k r ω ∂lebesgueNNReal

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma isRightContinuous_discountedMartingale {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x) (hvb : ∃ C, ∀ x, v x ≤ C)
    {W k : ℝ≥0 → C₀(S, ℝ)} (hW : Continuous W) (hk : Continuous k) {C : ℝ} (hC : ∀ r, ‖k r‖ ≤ C) (t : ℝ≥0) (ω : FellerPath S) :
    IsRightContinuous fun s ↦ discountedMartingale v W k t s ω := by
  have h0 : IsRightContinuous fun s ↦ discounted v W s ω - ∫ r in Set.Iic s, discounted v k r ω ∂lebesgueNNReal := fun s ↦
    (isRightContinuous_discounted hv hv0 hvb hW ω s).sub (Kallenberg.Internal.Feller.continuous_setIntegral_Iic
      (Kallenberg.Internal.Feller.measurable_of_isRightContinuous_nnreal (isRightContinuous_discounted hv hv0 hvb hk ω))
      fun r ↦ abs_discounted_le hv0 hC r ω).continuousWithinAt
  intro s
  rcases lt_or_ge s t with hst | hst
  · refine (h0 s).congr_of_eventuallyEq ?_ (by simp only [discountedMartingale, min_eq_left hst.le])
    filter_upwards [Ioo_mem_nhdsGT hst] with u hu
    simp only [discountedMartingale, min_eq_left hu.2.le]
  · refine (continuousWithinAt_const (b := discountedMartingale v W k t t ω)).congr_of_eventuallyEq ?_
      (by simp only [discountedMartingale, min_eq_right hst, min_self])
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [discountedMartingale, min_eq_right (hst.trans (le_of_lt hu)), min_self]

/-- If `T'_h W_{s+h} - W_s = ∫_0^h T'_r k_{s+r} dr` for `s + h ≤ t`, where `T'` is the Feynman-Kac
semigroup, then `Z` is a martingale. -/
private lemma martingale_discountedMartingale (hQ : IsFellerFamily T Q) {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hvb : ∃ C, ∀ x, v x ≤ C) {T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hTs : IsFellerSemigroup T')
    (hT' : ∀ t (f : C₀(S, ℝ)) (x : S), T' t f x = feynmanKacTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
      (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 f) x)
    {W k : ℝ≥0 → C₀(S, ℝ)} (hk : Continuous k) {C D : ℝ} (hC : ∀ r, ‖k r‖ ≤ C) (hD : ∀ r, ‖W r‖ ≤ D) (t : ℝ≥0)
    (hWk : ∀ s h, s + h ≤ t → T' h (W (s + h)) - W s = ∫ r in 0..(h : ℝ), T' r.toNNReal (k (s + r.toNNReal))) (x : OnePoint S) :
    Martingale (discountedMartingale v W k t) (fellerFiltration S) (Q x) := by
  have hP : IsProbabilityMeasure (Q x) := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1.isProbabilityMeasure x
  have hrc := isRightContinuous_discounted hv hv0 hvb hk
  have had : ∀ s, Measurable[fellerFiltration S s] (discountedMartingale v W k t s) := fun s ↦ by
    refine Measurable.mono ?_ ((fellerFiltration S).mono (min_le_left s t)) le_rfl
    exact (measurable_discounted hv W _).sub (Kallenberg.Internal.Feller.measurable_setIntegral_Iic (m := fellerFiltration S (min s t))
      (fun r hr ↦ (measurable_discounted hv k r).mono ((fellerFiltration S).mono hr) le_rfl) hrc)
  have hWi : ∀ r, Integrable (discounted v W r) (Q x) := fun r ↦ Integrable.of_bound
    ((measurable_discounted hv W r).mono ((fellerFiltration S).le r) le_rfl).aestronglyMeasurable D
    (ae_of_all _ fun ω ↦ abs_discounted_le hv0 hD r ω)
  have hint : ∀ s, Integrable (discountedMartingale v W k t s) (Q x) := fun s ↦ by
    refine Integrable.of_bound ((had s).mono ((fellerFiltration S).le s) le_rfl).aestronglyMeasurable
      (D + C * lebesgueNNReal.real (Set.Iic (min s t))) (ae_of_all _ fun ω ↦ ?_)
    exact (norm_sub_le _ _).trans (add_le_add (abs_discounted_le hv0 hD _ ω)
      (norm_setIntegral_le_of_norm_le_const (Kallenberg.Internal.Feller.lebesgueNNReal_Iic_lt_top _) fun r _ ↦ abs_discounted_le hv0 hC r ω))
  -- The equality of the means on `[0, t]`.
  have key : ∀ s h, s + h ≤ t → ∀ F, MeasurableSet[fellerFiltration S s] F →
      ∫ ω in F, discountedMartingale v W k t (s + h) ω ∂Q x = ∫ ω in F, discountedMartingale v W k t s ω ∂Q x := by
    intro s h hsh F hF
    have hst : s ≤ t := le_self_add.trans hsh
    have hincr : ∀ ω, discountedMartingale v W k t (s + h) ω - discountedMartingale v W k t s ω =
        (discounted v W (s + h) ω - discounted v W s ω) - ∫ u in Set.Iic h, discounted v k (s + u) ω ∂lebesgueNNReal := fun ω ↦ by
      have h1 := Kallenberg.Internal.Feller.setIntegral_Iic_sub_setIntegral_Iic (y := fun r ↦ discounted v k r ω)
        (Kallenberg.Internal.Feller.measurable_of_isRightContinuous_nnreal (hrc ω)) (fun r ↦ abs_discounted_le hv0 hC r ω)
        (le_self_add : s ≤ s + h)
      rw [add_tsub_cancel_left] at h1
      rw [← h1]
      simp only [discountedMartingale, min_eq_left hsh, min_eq_left hst]
      ring
    have hd : IntegrableOn (fun ω ↦ discounted v W (s + h) ω - discounted v W s ω) F (Q x) := ((hWi _).sub (hWi _)).integrableOn
    have hI : IntegrableOn (fun ω ↦ ∫ u in Set.Iic h, discounted v k (s + u) ω ∂lebesgueNNReal) F (Q x) := by
      refine (hd.sub ((hint (s + h)).sub (hint s)).integrableOn).congr (ae_of_all _ fun ω ↦ ?_)
      simp only [Pi.sub_apply, hincr]
      ring
    refine sub_eq_zero.1 ?_
    rw [← integral_sub (hint (s + h)).integrableOn (hint s).integrableOn]
    simp only [hincr]
    rw [integral_sub hd hI, setIntegral_integral_discounted hQ hv hv0 hvb hTs hT' hk hC s h x hF, ← hWk s h hsh,
      integral_sub (hWi _).integrableOn (hWi _).integrableOn]
    have h2 : ∫ ω in F, discounted v W (s + h) ω ∂Q x = ∫ ω in F,
        Real.exp (-∫ u in Set.Iic s, (ω.1 u).elim 0 v ∂lebesgueNNReal) * (T' h (W (s + h))).toOnePoint (ω.1 s) ∂Q x := by
      have h5 := setIntegral_exp_neg_mul_elim_add hQ hv hv0 hvb hT' s h (W (s + h)) x hF
      simp only [elim_zero_eq_toOnePoint] at h5
      exact h5
    have h3 : Integrable (discounted v (fun _ ↦ T' h (W (s + h))) s) (Q x) := Integrable.of_bound
      ((measurable_discounted hv _ s).mono ((fellerFiltration S).le s) le_rfl).aestronglyMeasurable D
      (ae_of_all _ fun ω ↦ abs_discounted_le hv0
        (fun _ ↦ (Kallenberg.Internal.Feller.norm_apply_le_of_norm_le_one (hTs.norm_le_one h) _).trans (hD _)) s ω)
    rw [h2, sub_eq_zero]
    refine Eq.trans (integral_sub h3.integrableOn (hWi s).integrableOn).symm (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    change _ = _ * Kallenberg.Internal.Feller.evalOnePointCLM (ω.1 s) _
    rw [map_sub, mul_sub]
    rfl
  refine ⟨fun s ↦ (had s).stronglyMeasurable, fun s s' hss' ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((fellerFiltration S).le s) (hint s') (fun _ _ _ ↦ (hint s).integrableOn)
    (fun F hF _ ↦ ?_) (had s).stronglyMeasurable.aestronglyMeasurable).symm
  have hmin : ∀ r, discountedMartingale v W k t r = discountedMartingale v W k t (min r t) := fun r ↦ by
    funext ω
    simp only [discountedMartingale, min_assoc, min_self]
  rcases le_total s t with hst | hst
  · obtain ⟨h, hh⟩ := exists_add_of_le (le_min hss' hst : s ≤ min s' t)
    rw [hmin s', hh]
    exact (key s h (hh ▸ min_le_right _ _) F hF).symm
  · rw [hmin s', hmin s, min_eq_right hst, min_eq_right (hst.trans hss')]

/-- Optional sampling for a bounded time `min σ t`, for the martingale `Z`. -/
private lemma integral_stoppedValue_discountedMartingale (hQ : IsFellerFamily T Q) {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hvb : ∃ C, ∀ x, v x ≤ C) {T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hTs : IsFellerSemigroup T')
    (hT' : ∀ t (f : C₀(S, ℝ)) (x : S), T' t f x = feynmanKacTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
      (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 f) x)
    {W k : ℝ≥0 → C₀(S, ℝ)} (hW : Continuous W) (hk : Continuous k) {C D : ℝ} (hC : ∀ r, ‖k r‖ ≤ C) (hD : ∀ r, ‖W r‖ ≤ D) (t : ℝ≥0)
    (hWk : ∀ s h, s + h ≤ t → T' h (W (s + h)) - W s = ∫ r in 0..(h : ℝ), T' r.toNNReal (k (s + r.toNNReal))) (x : S)
    {σ : FellerPath S → WithTop ℝ≥0} (hσ : IsStoppingTime (fellerFiltration S) σ) :
    Integrable (stoppedValue (discountedMartingale v W k t) fun ω ↦ min (σ ω) t) (Q x) ∧
      ∫ ω, stoppedValue (discountedMartingale v W k t) (fun ω ↦ min (σ ω) t) ω ∂Q x = W 0 x := by
  have hP : IsProbabilityMeasure (Q x) := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1.isProbabilityMeasure x
  have hM := martingale_discountedMartingale hQ hv hv0 hvb hTs hT' hk hC hD t hWk x
  have hrc := isRightContinuous_discountedMartingale hv hv0 hvb hW hk hC t
  have hFrc : (fellerFiltration S).IsRightContinuous := by
    unfold fellerFiltration Filtration.pathRightCont
    infer_instance
  have h0 : IsStoppingTime (fellerFiltration S) fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const _ 0
  have hτ : IsStoppingTime (fellerFiltration S) fun ω ↦ min (σ ω) (t : WithTop ℝ≥0) := hσ.min (isStoppingTime_const _ t)
  have hbdd : IsAEBoundedTime (Q x) fun ω ↦ min (σ ω) (t : WithTop ℝ≥0) := ⟨t, ae_of_all _ fun ω ↦ min_le_right _ _⟩
  have hle : h0.ambientSpace ≤ (inferInstance : MeasurableSpace (FellerPath S)) := fun A hA ↦ hA.1
  have h3 : (fun ω : FellerPath S ↦ min ((0 : ℝ≥0) : WithTop ℝ≥0) (min (σ ω) (t : WithTop ℝ≥0))) =
      fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0) := funext fun ω ↦ min_eq_left (by simp)
  obtain ⟨hi, h1⟩ := submartingale_stoppedValue_min_le_condExp hM.submartingale (ae_of_all _ hrc) h0 hτ hbdd
  obtain ⟨-, h2⟩ := submartingale_stoppedValue_min_le_condExp hM.neg.submartingale
    (ae_of_all _ fun ω ↦ (hrc ω).continuous_comp continuous_neg) h0 hτ hbdd
  rw [h3, stoppedValue_const] at h1 h2
  have hi0 := hM.integrable 0
  have h4 := integral_mono_ae hi0 integrable_condExp h1
  have h5 := integral_mono_ae hi0.neg integrable_condExp h2
  rw [integral_condExp hle] at h4 h5
  have h6 : ∫ ω, stoppedValue (-discountedMartingale v W k t) (fun ω ↦ min (σ ω) t) ω ∂Q x =
      -∫ ω, stoppedValue (discountedMartingale v W k t) (fun ω ↦ min (σ ω) t) ω ∂Q x := integral_neg _
  have h7 : ∫ ω, (-discountedMartingale v W k t) 0 ω ∂Q x = -∫ ω, discountedMartingale v W k t 0 ω ∂Q x := integral_neg _
  have h5' : ∫ ω, (-discountedMartingale v W k t) 0 ω ∂Q x ≤
    ∫ ω, stoppedValue (-discountedMartingale v W k t) (fun ω ↦ min (σ ω) t) ω ∂Q x := h5
  rw [h6, h7] at h5'
  refine ⟨hi, (le_antisymm (neg_le_neg_iff.1 h5') h4).trans ?_⟩
  -- The value at the time `0`.
  have hnull : lebesgueNNReal.restrict (Set.Iic (0 : ℝ≥0)) = 0 := by
    rw [show Set.Iic (0 : ℝ≥0) = {0} by ext x; simp, Measure.restrict_eq_zero, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]
  have h8 : ∀ ω, discountedMartingale v W k t 0 ω = (W 0).toOnePoint (ω.1 0) := fun ω ↦ by
    simp only [discountedMartingale, discounted, min_eq_left (zero_le : (0 : ℝ≥0) ≤ t), hnull, integral_zero_measure, neg_zero,
      Real.exp_zero, one_mul, sub_zero]
  simp only [h8]
  have h := Kallenberg.Internal.Feller.isFellerProcess_canonical hQ (Measure.dirac (x : OnePoint S))
  rw [Measure.dirac_bind Q.measurable] at h
  obtain ⟨-, h9, -⟩ := h
  rw [← integral_map (φ := fun y : FellerPath S ↦ y.1 0) (f := (W 0).toOnePoint)
      (Kallenberg.Internal.Feller.measurable_fellerPath_eval 0).aemeasurable (W 0).toOnePoint.continuous.measurable.aestronglyMeasurable, h9,
      integral_dirac, ZeroAtInftyContinuousMap.toOnePoint_coe]

end Martingale

/-! ### Approximation of a function of class `C²` with compact support -/

section Approximation

open scoped ContDiff Convolution

private lemma exists_dist_lt_of_hasCompactSupport {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {h : E → F} (hc : Continuous h)
    (hs : HasCompactSupport h) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x y : E, dist x y < δ → dist (h x) (h y) < ε := by
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1 (hs.uniformContinuous_of_continuous hc) ε hε
  exact ⟨δ, hδ, fun x y hxy ↦ h1 hxy⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private lemma fderiv_normed_convolution (φ : ContDiffBump (0 : E)) {h : E → F} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    fderiv ℝ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) =
      φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ h := by
  funext x
  rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed.locallyIntegrable hh x).fderiv]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  ext z
  simp

private lemma norm_normed_convolution_sub_le (φ : ContDiffBump (0 : E)) {h : E → F} (hh : Continuous h) {δ ε : ℝ}
    (hδ : ∀ x y : E, dist x y < δ → dist (h x) (h y) < ε) (hφ : φ.rOut ≤ δ) (x : E) :
    ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x - h x‖ ≤ ε := by
  rw [← dist_eq_norm]
  exact φ.dist_normed_convolution_le hh.aestronglyMeasurable fun y hy ↦ (hδ y x ((Metric.mem_ball.1 hy).trans_le hφ)).le

private lemma normed_convolution_eq_zero (φ : ContDiffBump (0 : E)) {f : E → ℝ} (hf : Continuous f) (hφ : φ.rOut ≤ 1) {x : E}
    (hx : x ∉ Metric.cthickening 1 (tsupport f)) : (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x = 0 := by
  have h0 : ∀ y ∈ Metric.ball x φ.rOut, f y = 0 := fun y hy ↦ by
    by_contra hne
    refine hx (Metric.mem_cthickening_of_dist_le x y 1 _ (subset_tsupport f hne) ?_)
    rw [dist_comm]
    exact (Metric.mem_ball.1 hy).le.trans hφ
  have hx0 := h0 x (Metric.mem_ball_self φ.rOut_pos)
  have h1 := φ.dist_normed_convolution_le (μ := volume) (g := f) (x₀ := x) (ε := 0) hf.aestronglyMeasurable
    fun y hy ↦ by rw [h0 y hy, hx0, dist_self]
  rw [hx0] at h1
  exact dist_le_zero.1 h1

private lemma exists_norm_fderiv_normed_convolution_sub_le {h : E → F} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0 : E), φ.rOut ≤ δ → ∀ x,
      ‖fderiv ℝ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x - fderiv ℝ h x‖ ≤ ε := by
  have hc1 : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  obtain ⟨δ, hδ, h1⟩ := exists_dist_lt_of_hasCompactSupport hc1 (hc.fderiv ℝ) hε
  refine ⟨δ, hδ, fun φ hφ x ↦ ?_⟩
  rw [fderiv_normed_convolution φ hh hc]
  exact norm_normed_convolution_sub_le φ hc1 h1 hφ x

private lemma exists_contDiff_approx_aux {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ x ∉ Metric.cthickening 1 (tsupport f), g x = 0) ∧
      (∀ x, |g x - f x| ≤ ε) ∧ (∀ x, ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ ε) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ f) x‖ ≤ ε := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hf1' : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hs1 : HasCompactSupport (fderiv ℝ f) := hfc.fderiv ℝ
  obtain ⟨δ₀, hδ₀, hu0⟩ := exists_dist_lt_of_hasCompactSupport hf.continuous hfc hε
  obtain ⟨δ₁, hδ₁, hu1⟩ := exists_norm_fderiv_normed_convolution_sub_le hf1' hfc hε
  obtain ⟨δ₂, hδ₂, hu2⟩ := exists_norm_fderiv_normed_convolution_sub_le hf1 hs1 hε
  obtain ⟨δ, hδ0, hδa, hδb, hδc, hδd⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ δ₀ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ :=
    ⟨min 1 (min δ₀ (min δ₁ δ₂)), lt_min one_pos (lt_min hδ₀ (lt_min hδ₁ hδ₂)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ContDiffBump (0 : E), φ.rOut = δ :=
    ⟨{ rIn := δ / 2, rOut := δ, rIn_pos := half_pos hδ0, rIn_lt_rOut := half_lt_self hδ0 }, rfl⟩
  have e0 : ContDiff ℝ ∞ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf.continuous.locallyIntegrable
  have e1 : HasCompactSupport (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) :=
    φ.hasCompactSupport_normed.convolution _ hfc
  have e2 := norm_normed_convolution_sub_le φ hf.continuous hu0 (hφ.le.trans hδb)
  have e3 := hu1 φ (hφ.le.trans hδc)
  have e4 := hu2 φ (hφ.le.trans hδd)
  have e5 : ∀ x ∉ Metric.cthickening 1 (tsupport f), (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x = 0 := fun x hx ↦
    normed_convolution_eq_zero φ hf.continuous (hφ.le.trans hδa) hx
  rw [← fderiv_normed_convolution φ hf1' hfc] at e4
  generalize (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) = g at e0 e1 e2 e3 e4 e5
  exact ⟨g, e0, e1, e5, e2, e3, e4⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- A function of class `C²` with compact support is a limit, uniformly with its first two
derivatives, of smooth functions whose supports are in a fixed compact set. -/
theorem exists_contDiff_approx_of_contDiff_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ x ∉ Metric.cthickening 1 (tsupport f), g x = 0) ∧
      (∀ x, |g x - f x| ≤ ε) ∧ (∀ x, ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ ε) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ f) x‖ ≤ ε := by
  borelize E
  exact exists_contDiff_approx_aux hf hfc hε

end Approximation

/-! ### The elliptic operator on functions of class `C²` -/

section Elliptic

variable {d : ℕ} {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
  {c : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma ellipticOperator_eq (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticOperator a b c f x =
      1 / 2 * ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b x i * fderiv ℝ f x (EuclideanSpace.single i 1) - c x * f x := by
  simp [ellipticOperator, iteratedFDeriv_two_apply]

/-- The value of the elliptic operator at `x` only depends on the function near `x`. -/
theorem ellipticOperator_congr_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 x] g) :
    ellipticOperator a b c f x = ellipticOperator a b c g x := by
  rw [ellipticOperator_eq, ellipticOperator_eq, h.fderiv.fderiv_eq, h.fderiv_eq, h.eq_of_nhds]

private lemma ellipticOperator_zero (x : EuclideanSpace ℝ (Fin d)) : ellipticOperator a b c (fun _ ↦ 0) x = 0 := by
  have h1 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = fun _ ↦ 0 := by funext; simp
  rw [ellipticOperator_eq, h1]
  simp

private lemma ellipticOperator_one_fun (x : EuclideanSpace ℝ (Fin d)) : ellipticOperator a b c (fun _ ↦ 1) x = -c x := by
  have h1 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = fun _ ↦ 0 := by funext; simp
  rw [ellipticOperator_eq, h1]
  simp

private lemma ellipticOperator_coord (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticOperator a b c (fun y ↦ y i) x = b x i - c x * x i := by
  have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) = fun _ ↦ EuclideanSpace.proj i :=
    funext fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv
  rw [ellipticOperator_eq, h1]
  simp

private lemma ellipticOperator_coord_mul (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticOperator a b c (fun y ↦ y i * y j) x =
      1 / 2 * (a x i j + a x j i) + (b x i * x j + b x j * x i) - c x * (x i * x j) := by
  have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i * y j) =
      fun y ↦ y i • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) + y j • EuclideanSpace.proj i :=
    funext fun y ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.mul (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
        y i • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) + y j • EuclideanSpace.proj i) x =
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) +
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.smul_const _).add ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.smul_const _)).fderiv
  have h3 : ∀ k l : Fin d, ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) + (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) =
      (if i = k then 1 else 0) * (if j = l then 1 else 0) + (if j = k then 1 else 0) * (if i = l then 1 else 0) := fun k l ↦ by
    change (EuclideanSpace.single k (1 : ℝ)) i * (EuclideanSpace.single l (1 : ℝ)) j +
      (EuclideanSpace.single k (1 : ℝ)) j * (EuclideanSpace.single l (1 : ℝ)) i = _
    simp
  rw [ellipticOperator_eq, h1, h2]
  simp only [h3]
  simp [mul_add, Finset.sum_add_distrib]
  ring

variable {T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}

/-- If the generator is given by an elliptic operator on the smooth functions with compact support,
then the coefficients `c`, `b_i` and `a_ij + a_ji` are continuous on every compact set. -/
private lemma continuousOn_coefficients (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    (hA : ∀ (f : smoothCompactSupport (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
      semigroupGenerator T ⟨f, hD f.2⟩ x = ellipticOperator a b c f.1 x) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ContinuousOn c K ∧ (∀ i, ContinuousOn (fun x ↦ b x i) K) ∧ ∀ i j, ContinuousOn (fun x ↦ a x i j + a x j i) K := by
  obtain ⟨χ, hχs, hχc, -, -, U, hU, hKU, hχ1⟩ := Kallenberg.Internal.Feller.exists_smooth_cutoff hK
  let χ' := Kallenberg.Internal.Feller.smoothCompactSupportOfContDiff χ hχs hχc
  have key : ∀ (p : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p → ContinuousOn (ellipticOperator a b c p) K := by
    intro p hp
    refine (semigroupGenerator T ⟨_, hD (Kallenberg.Internal.Feller.mulSmooth χ' p hp).2⟩).continuous.continuousOn.congr fun x hx ↦ ?_
    refine Eq.trans ?_ (hA (Kallenberg.Internal.Feller.mulSmooth χ' p hp) x).symm
    refine ellipticOperator_congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds (hKU hx)] with y hy
    rw [Kallenberg.Internal.Feller.mulSmooth_apply]
    change p y = χ y * p y
    rw [hχ1 y hy, one_mul]
  have hcoord : ∀ i : Fin d, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y : EuclideanSpace ℝ (Fin d) ↦ y i := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hcc : ∀ i : Fin d, Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ y i := fun i ↦ (hcoord i).continuous
  have h1 : ContinuousOn c K := (key (fun _ ↦ 1) contDiff_const).neg.congr fun x _ ↦ by
    simp only [Pi.neg_apply, ellipticOperator_one_fun, neg_neg]
  have h2 : ∀ i, ContinuousOn (fun x ↦ b x i) K := fun i ↦
    ((key _ (hcoord i)).add (h1.mul (hcc i).continuousOn)).congr fun x _ ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, ellipticOperator_coord]
      ring
  refine ⟨h1, h2, fun i j ↦ ?_⟩
  refine ((((key _ ((hcoord i).mul (hcoord j))).sub (((h2 i).mul (hcc j).continuousOn).add ((h2 j).mul (hcc i).continuousOn))).add
    (h1.mul ((hcc i).mul (hcc j)).continuousOn)).const_smul (2 : ℝ)).congr fun x _ ↦ ?_
  have h3 := ellipticOperator_coord_mul (a := a) (b := b) (c := c) i j x
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  change _ = 2 * (ellipticOperator a b c (fun y ↦ y i * y j) x - _ + _)
  rw [h3]
  ring

private lemma ellipticOperator_eq_symm {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticOperator a b c f x =
      1 / 4 * ∑ i, ∑ j, (a x i j + a x j i) * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b x i * fderiv ℝ f x (EuclideanSpace.single i 1) - c x * f x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have h1 : ∑ i, ∑ j, a x j i * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm.eq]
  rw [ellipticOperator_eq]
  simp only [add_mul, Finset.sum_add_distrib, h1]
  ring

/-- On functions of class `C²` which vanish off a compact set `K`, the elliptic operator is
Lipschitz for the norm of `C²`. -/
private lemma exists_abs_ellipticOperator_sub_le (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    (hA : ∀ (f : smoothCompactSupport (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
      semigroupGenerator T ⟨f, hD f.2⟩ x = ellipticOperator a b c f.1 x) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f g : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 g → (∀ x ∉ K, f x = 0) → (∀ x ∉ K, g x = 0) →
      ∀ ε : ℝ, (∀ x, |f x - g x| ≤ ε) → (∀ x, ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ ε) →
      (∀ x, ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x‖ ≤ ε) →
      ∀ x, |ellipticOperator a b c f x - ellipticOperator a b c g x| ≤ M * ε := by
  obtain ⟨h1, h2, h3⟩ := continuousOn_coefficients hD hA hK
  have hN : ContinuousOn (fun x ↦ 1 / 4 * ∑ i, ∑ j, |a x i j + a x j i| + ∑ i, |b x i| + |c x|) K :=
    ((continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ (h3 i j).abs)).add
      (continuousOn_finsetSum _ fun i _ ↦ (h2 i).abs)).add h1.abs
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hN
  refine ⟨max M 0, le_max_right _ _, fun f g hf hg hf0 hg0 ε h0 hd1 hd2 x ↦ ?_⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h0 x)
  by_cases hx : x ∈ K
  · have hs1 : ∀ i : Fin d, ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := fun i ↦ by simp
    have e1 : ∀ i, |fderiv ℝ f x (EuclideanSpace.single i 1) - fderiv ℝ g x (EuclideanSpace.single i 1)| ≤ ε := fun i ↦ by
      rw [← sub_apply]
      exact ((fderiv ℝ f x - fderiv ℝ g x).le_of_opNorm_le_of_le (hd1 x) (hs1 i)).trans_eq (mul_one _)
    have e2 : ∀ i j, |fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ε := fun i j ↦ by
      rw [← sub_apply, ← sub_apply]
      have h4 := ((fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x).le_of_opNorm_le_of_le (hd2 x) (hs1 i)).trans_eq (mul_one _)
      exact (((fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x) (EuclideanSpace.single i 1)).le_of_opNorm_le_of_le h4
        (hs1 j)).trans_eq (mul_one _)
    have heq : ellipticOperator a b c f x - ellipticOperator a b c g x =
        1 / 4 * ∑ i, ∑ j, (a x i j + a x j i) * (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ∑ i, b x i * (fderiv ℝ f x (EuclideanSpace.single i 1) - fderiv ℝ g x (EuclideanSpace.single i 1)) - c x * (f x - g x) := by
      rw [ellipticOperator_eq_symm hf, ellipticOperator_eq_symm hg]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have e3 : |∑ i, ∑ j, (a x i j + a x j i) * (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| ≤ (∑ i, ∑ j, |a x i j + a x j i|) * ε := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (e2 i j) (abs_nonneg _)
    have e4 : |∑ i, b x i * (fderiv ℝ f x (EuclideanSpace.single i 1) - fderiv ℝ g x (EuclideanSpace.single i 1))| ≤
        (∑ i, |b x i|) * ε := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (e1 i) (abs_nonneg _)
    have e5 : |c x * (f x - g x)| ≤ |c x| * ε := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h0 x) (abs_nonneg _)
    have e6 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hM x hx).trans (le_max_left M 0))) hε
    rw [heq]
    refine le_trans ?_ e6
    rw [abs_le] at e3 e4 e5 ⊢
    constructor <;> linarith [e3.1, e3.2, e4.1, e4.2, e5.1, e5.2]
  · have hn : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hx
    have hz : ∀ h : EuclideanSpace ℝ (Fin d) → ℝ, (∀ x ∉ K, h x = 0) → ellipticOperator a b c h x = 0 := fun h hh ↦ by
      rw [ellipticOperator_congr_of_eventuallyEq (g := fun _ ↦ 0) (by filter_upwards [hn] with y hy using hh y hy), ellipticOperator_zero]
    rw [hz f hf0, hz g hg0, sub_self, abs_zero]
    exact mul_nonneg (le_max_right _ _) hε

/-- Step for [kallenberg2021], Theorem 34.1 (i): if the domain of the generator of a Feller
semigroup on `ℝ^d` contains the smooth functions with compact support, and the generator is given by
an elliptic operator on them, then the domain contains the functions of class `C²` with compact
support, and the generator is given by the same elliptic operator on them. No regularity of the
coefficients is assumed. -/
theorem exists_mem_domain_generator_eq_ellipticOperator (hT : IsFellerSemigroup T)
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    (hA : ∀ (f : smoothCompactSupport (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
      semigroupGenerator T ⟨f, hD f.2⟩ x = ellipticOperator a b c f.1 x) (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) :
    ∃ h : f ∈ (semigroupGenerator T).domain, ∀ x, semigroupGenerator T ⟨f, h⟩ x = ellipticOperator a b c f x := by
  set K := Metric.cthickening 1 (tsupport f) with hKdef
  have hK : IsCompact K := hfc.isCompact.cthickening
  have hf0 : ∀ x ∉ K, f x = 0 := fun x hx ↦ by
    by_contra hne
    exact hx (Metric.self_subset_cthickening _ (subset_tsupport f hne))
  obtain ⟨M, hM0, hM⟩ := exists_abs_ellipticOperator_sub_le hD hA hK
  have hεn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ Nat.one_div_pos_of_nat
  choose g hgs hgc hgK hg0 hg1 hg2 using fun n : ℕ ↦ exists_contDiff_approx_of_contDiff_two hf hfc (hεn n)
  let G : ℕ → smoothCompactSupport (EuclideanSpace ℝ (Fin d)) := fun n ↦
    Kallenberg.Internal.Feller.smoothCompactSupportOfContDiff (g n) (hgs n) (hgc n)
  let B : ℕ → C₀(EuclideanSpace ℝ (Fin d), ℝ) := fun n ↦ semigroupGenerator T ⟨G n, hD (G n).2⟩
  have hBf : ∀ n x, |B n x - ellipticOperator a b c f x| ≤ M * (1 / ((n : ℝ) + 1)) := fun n x ↦ by
    have h1 : B n x = ellipticOperator a b c (g n) x := hA (G n) x
    rw [h1]
    exact hM (g n) f (by exact_mod_cast contDiff_infty.1 (hgs n) 2) hf (hgK n) hf0 _ (hg0 n) (hg1 n) (hg2 n) x
  have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlimM : Tendsto (fun n : ℕ ↦ M * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by simpa using hlim.const_mul M
  have hcauchy : CauchySeq B := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ ↦ 2 * (M * (1 / ((N : ℝ) + 1)))) (fun n m N hn hm ↦ ?_) (by simpa using hlimM.const_mul 2)
    rw [dist_eq_norm]
    refine norm_zeroAtInfty_le _ (by have := hεn N; positivity) fun x ↦ ?_
    have h1 : ∀ k, N ≤ k → M * (1 / ((k : ℝ) + 1)) ≤ M * (1 / ((N : ℝ) + 1)) := fun k hk ↦
      mul_le_mul_of_nonneg_left (Nat.one_div_le_one_div hk) hM0
    have h2 := (hBf n x).trans (h1 n hn)
    have h3 := (hBf m x).trans (h1 m hm)
    rw [ZeroAtInftyContinuousMap.sub_apply]
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  obtain ⟨B₀, hB₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hGf : Tendsto (fun n ↦ ((G n : smoothCompactSupport _) : C₀(EuclideanSpace ℝ (Fin d), ℝ))) atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_zeroAtInfty_le _ (hεn n).le fun x ↦ ?_) hlim
    exact hg0 n x
  have hgraph : (f, B₀) ∈ (semigroupGenerator T).graph := by
    have hcl : _root_.IsClosed ((semigroupGenerator T).graph : Set (C₀(EuclideanSpace ℝ (Fin d), ℝ) × C₀(EuclideanSpace ℝ (Fin d), ℝ))) :=
      Kallenberg.isClosed_semigroupGenerator hT
    refine hcl.mem_of_tendsto (hGf.prodMk_nhds hB₀) (Eventually.of_forall fun n ↦ ?_)
    exact (semigroupGenerator T).mem_graph ⟨G n, hD (G n).2⟩
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1 hgraph
  have hy1' : (y : C₀(EuclideanSpace ℝ (Fin d), ℝ)) = f := hy1
  have hmem : f ∈ (semigroupGenerator T).domain := hy1' ▸ y.2
  refine ⟨hmem, fun x ↦ ?_⟩
  have hyf : y = ⟨f, hmem⟩ := Subtype.ext hy1'
  rw [← hyf, hy2]
  have h1 : Tendsto (fun n ↦ B n x) atTop (𝓝 (B₀ x)) :=
    ((Kallenberg.Internal.Feller.evalOnePointCLM (x : OnePoint (EuclideanSpace ℝ (Fin d)))).continuous.tendsto B₀).comp hB₀
  refine tendsto_nhds_unique h1 ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hBf n x) hlimM

end Elliptic

/-! ### Functions of class `C^{1,2}` on `[0, ∞) × E` -/

section OneTwo

/-- A jointly continuous function which vanishes at the time `τ₀` is small for `τ` near `τ₀`,
uniformly on compact sets of the space. -/
private lemma eventually_le_of_continuous {E : Type*} [TopologicalSpace E] {F : ℝ≥0 × E → ℝ} (hF : Continuous F) {K : Set E}
    (hK : IsCompact K) (τ₀ : ℝ≥0) (h0 : ∀ x, F (τ₀, x) = 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ τ in 𝓝 τ₀, ∀ x ∈ K, F (τ, x) ≤ ε := by
  refine hK.eventually_forall_of_forall_eventually fun x _ ↦ ?_
  have h3 := hF.tendsto (τ₀, x)
  rw [h0 x] at h3
  exact (h3.eventually (gt_mem_nhds hε)).mono fun p hp ↦ hp.le

private lemma continuous_coe_prod {E : Type*} [TopologicalSpace E] : Continuous fun p : ℝ≥0 × E ↦ ((p.1 : ℝ), p.2) := by fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E → ℝ}

private lemma continuous_derivWithin_of_oneTwo (hu : ContDiffOneTwoOn u (Set.Ici 0)) :
    Continuous fun p : ℝ≥0 × E ↦ derivWithin (fun s ↦ u s p.2) (Set.Ici 0) p.1 :=
  hu.continuousOn_derivWithin.comp_continuous continuous_coe_prod fun p ↦ ⟨p.1.coe_nonneg, Set.mem_univ _⟩

private lemma continuous_derivWithin_toNNReal (hu : ContDiffOneTwoOn u (Set.Ici 0)) :
    Continuous fun p : E × ℝ ↦ derivWithin (fun s ↦ u s p.1) (Set.Ici 0) p.2.toNNReal :=
  (continuous_derivWithin_of_oneTwo hu).comp ((continuous_real_toNNReal.comp continuous_snd).prodMk continuous_fst)

private lemma sub_eq_integral_of_oneTwo (hu : ContDiffOneTwoOn u (Set.Ici 0)) (τ : ℝ≥0) (x : E) :
    u τ x - u 0 x = ∫ s in 0..(τ : ℝ), derivWithin (fun s ↦ u s x) (Set.Ici 0) s.toNNReal := by
  have hc : Continuous fun s : ℝ ↦ derivWithin (fun s ↦ u s x) (Set.Ici 0) s.toNNReal :=
    (continuous_derivWithin_toNNReal hu).comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun s ↦ u s x) ?_ (fun s hs ↦ ?_) (hc.intervalIntegrable 0 τ)).symm
  · refine (hu.differentiableOn x).continuousOn.mono ?_
    rw [Set.uIcc_of_le τ.coe_nonneg]
    exact Set.Icc_subset_Ici_self
  · rw [min_eq_left τ.coe_nonneg] at hs
    rw [Real.coe_toNNReal _ hs.1.le]
    exact ((hu.differentiableOn x) s hs.1.le).hasDerivWithinAt.mono fun r hr ↦ hs.1.le.trans (le_of_lt hr)

private lemma continuous_of_oneTwo (hu : ContDiffOneTwoOn u (Set.Ici 0)) : Continuous fun p : ℝ≥0 × E ↦ u p.1 p.2 := by
  have h1 : Continuous fun p : ℝ≥0 × E ↦ ∫ s in 0..(p.1 : ℝ), derivWithin (fun s ↦ u s p.2) (Set.Ici 0) s.toNNReal := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ≥0 × E) (s : ℝ) ↦ derivWithin (fun s ↦ u s p.2) (Set.Ici 0) s.toNNReal) ?_ (NNReal.continuous_coe.comp continuous_fst)
    exact (continuous_derivWithin_toNNReal hu).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have h2 : Continuous fun p : ℝ≥0 × E ↦ u 0 p.2 := (hu.contDiff 0 (Set.mem_Ici.2 le_rfl)).continuous.comp continuous_snd
  refine (h1.add h2).congr fun p ↦ ?_
  simp only [Pi.add_apply]
  rw [← sub_eq_integral_of_oneTwo hu, sub_add_cancel]

private lemma norm_fderiv_fderiv_sub_le (f g : E → ℝ) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun v w ↦ ?_
  have h1 := (iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  rw [sub_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at h1
  simpa [Fin.prod_univ_two, mul_assoc] using h1

/-- The iterated derivatives of orders `0`, `1` and `2` of `u_τ - u_τ₀` are small on a compact set,
for `τ` near `τ₀`. -/
private lemma eventually_norm_iteratedFDeriv_sub_le (hu : ContDiffOneTwoOn u (Set.Ici 0)) {K : Set E} (hK : IsCompact K) (τ₀ : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ τ : ℝ≥0 in 𝓝 τ₀, ∀ x ∈ K, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun y ↦ u τ y - u τ₀ y) x‖ ≤ ε := by
  have hu2 : ∀ τ : ℝ≥0, ContDiff ℝ 2 (u τ) := fun τ ↦ hu.contDiff τ τ.coe_nonneg
  have h1 : Continuous fun p : ℝ≥0 × E ↦ fderiv ℝ (u p.1) p.2 :=
    hu.continuousOn_fderiv.comp_continuous continuous_coe_prod fun p ↦ ⟨p.1.coe_nonneg, Set.mem_univ _⟩
  -- The functions are given explicitly: otherwise the unification unfolds `iteratedFDeriv`.
  have h2 := ContinuousOn.comp_continuous (g := fun p : ℝ × E ↦ iteratedFDeriv ℝ 2 (u p.1) p.2) (f := fun p : ℝ≥0 × E ↦ ((p.1 : ℝ), p.2))
    hu.continuousOn_iteratedFDeriv continuous_coe_prod fun p ↦ ⟨p.1.coe_nonneg, Set.mem_univ _⟩
  have hs : Continuous fun p : ℝ≥0 × E ↦ (τ₀, p.2) := continuous_const.prodMk continuous_snd
  have l0 : Continuous fun p : ℝ≥0 × E ↦ ‖u p.1 p.2 - u τ₀ p.2‖ := ((continuous_of_oneTwo hu).sub ((continuous_of_oneTwo hu).comp hs)).norm
  have l1 : Continuous fun p : ℝ≥0 × E ↦ ‖fderiv ℝ (u p.1) p.2 - fderiv ℝ (u τ₀) p.2‖ := (h1.sub (h1.comp hs)).norm
  have l2 : Continuous fun p : ℝ≥0 × E ↦ ‖iteratedFDeriv ℝ 2 (u p.1) p.2 - iteratedFDeriv ℝ 2 (u τ₀) p.2‖ := (h2.sub (h2.comp hs)).norm
  filter_upwards [eventually_le_of_continuous l0 hK τ₀ (fun x ↦ by simp) hε, eventually_le_of_continuous l1 hK τ₀ (fun x ↦ by simp) hε,
    eventually_le_of_continuous l2 hK τ₀ (fun x ↦ by simp) hε] with τ e0 e1 e2 x hx j hj
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    exact e0 x hx
  · rw [norm_iteratedFDeriv_one, fderiv_fun_sub ((hu2 τ).differentiable (by simp) x) ((hu2 τ₀).differentiable (by simp) x)]
    exact e1 x hx
  · have h3 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := 2) (x := x) (hu2 τ).contDiffAt (hu2 τ₀).contDiffAt
    change ‖iteratedFDeriv ℝ 2 (u τ - u τ₀) x‖ ≤ ε
    rw [h3]
    exact e2 x hx

/-- The product of `u_τ` and of a function `χ` of class `C²` with compact support is continuous in
`τ`, for the norm of `C²`. -/
private lemma eventually_norm_jet_mul_sub_le (hu : ContDiffOneTwoOn u (Set.Ici 0)) {χ : E → ℝ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (τ₀ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ : ℝ≥0 in 𝓝 τ₀, (∀ x, |χ x * u τ x - χ x * u τ₀ x| ≤ ε) ∧
      (∀ x, ‖fderiv ℝ (fun y ↦ χ y * u τ y) x - fderiv ℝ (fun y ↦ χ y * u τ₀ y) x‖ ≤ ε) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ fun y ↦ χ y * u τ y) x - fderiv ℝ (fderiv ℝ fun y ↦ χ y * u τ₀ y) x‖ ≤ ε := by
  have hb : ∀ i : ℕ, i ≤ 2 → ∃ C, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ C := fun i hi ↦
    (hχc.iteratedFDeriv i).exists_bound_of_continuous (hχ.continuous_iteratedFDeriv (by exact_mod_cast hi))
  obtain ⟨C₀, hC₀⟩ := hb 0 (by norm_num)
  obtain ⟨C₁, hC₁⟩ := hb 1 (by norm_num)
  obtain ⟨C₂, hC₂⟩ := hb 2 (by norm_num)
  set C := max C₀ (max C₁ (max C₂ 1)) with hC
  have hC1 : 1 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCb : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ C := fun i hi x ↦ by
    interval_cases i
    · exact (hC₀ x).trans (le_max_left _ _)
    · exact (hC₁ x).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hC₂ x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hC0 : 0 < C := one_pos.trans_le hC1
  have hu2 : ∀ τ : ℝ≥0, ContDiff ℝ 2 (u τ) := fun τ ↦ hu.contDiff τ τ.coe_nonneg
  have hm : ∀ τ : ℝ≥0, ContDiff ℝ 2 fun y ↦ χ y * u τ y := fun τ ↦ hχ.mul (hu2 τ)
  filter_upwards [eventually_norm_iteratedFDeriv_sub_le hu hχc.isCompact τ₀ (ε := ε / (4 * C)) (by positivity)] with τ hτ
  set w : E → ℝ := fun y ↦ u τ y - u τ₀ y with hw
  have hw2 : ContDiff ℝ 2 w := (hu2 τ).sub (hu2 τ₀)
  have hεC : C * (ε / (4 * C)) = ε / 4 := by field_simp
  have hterm : ∀ i ≤ 2, ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ j w x‖ ≤ ε / 4 := fun i hi j hj x ↦ by
    by_cases hx : x ∈ tsupport χ
    · rw [← hεC]
      exact mul_le_mul (hCb i hi x) (hτ x hx j hj) (norm_nonneg _) hC0.le
    · have h1 : iteratedFDeriv ℝ i χ x = 0 := by
        by_contra hne
        exact hx (support_iteratedFDeriv_subset i hne)
      rw [h1, norm_zero, zero_mul]
      positivity
  have hsub : (fun y ↦ χ y * w y) = (fun y ↦ χ y * u τ y) - fun y ↦ χ y * u τ₀ y := by
    funext y
    simp only [hw, Pi.sub_apply, mul_sub]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h1 := hterm 0 (by norm_num) 0 (by norm_num) x
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero, ← norm_mul] at h1
    rw [← mul_sub]
    exact h1.trans (by linarith)
  · have h1 := norm_iteratedFDeriv_mul_le hχ hw2 x (n := 1) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    have h2 := hterm 0 (by norm_num) 1 (by norm_num) x
    have h3 := hterm 1 (by norm_num) 0 (by norm_num) x
    rw [hsub, norm_iteratedFDeriv_one, fderiv_sub ((hm τ).differentiable (by simp) x) ((hm τ₀).differentiable (by simp) x)] at h1
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero] at h1
    linarith
  · refine (norm_fderiv_fderiv_sub_le _ _ x).trans ?_
    have h1 := norm_iteratedFDeriv_mul_le hχ hw2 x (n := 2) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1
    have h2 := hterm 0 (by norm_num) 2 (by norm_num) x
    have h3 := hterm 1 (by norm_num) 1 (by norm_num) x
    have h4 := hterm 2 (by norm_num) 0 (by norm_num) x
    rw [hsub, iteratedFDeriv_sub_apply (hm τ).contDiffAt (hm τ₀).contDiffAt] at h1
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat, one_mul, Nat.sub_zero,
      Nat.add_one_sub_one] at h1
    linarith

end OneTwo

/-! ### The solution, multiplied by a cutoff function, as a curve in `C₀` -/

section Curve

private lemma continuous_of_eventually_abs_le {S : Type*} [TopologicalSpace S] {G : ℝ≥0 → C₀(S, ℝ)}
    (h : ∀ τ₀ : ℝ≥0, ∀ ε > 0, ∀ᶠ τ in 𝓝 τ₀, ∀ x, |G τ x - G τ₀ x| ≤ ε) : Continuous G := by
  rw [continuous_iff_continuousAt]
  intro τ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h τ₀ (ε / 2) (half_pos hε)] with τ hτ
  rw [dist_eq_norm]
  exact (norm_zeroAtInfty_le (G τ - G τ₀) (half_pos hε).le hτ).trans_lt (half_lt_self hε)

/-- Let `G` be a curve in `C₀(S)` with the continuous derivative `G'`. Then `s ↦ G_{t - s}` has the
right derivative `-G'_{t - s}` for `s < t`. -/
private lemma hasDerivWithinAt_reverse {S : Type*} [TopologicalSpace S] {G G' : ℝ≥0 → C₀(S, ℝ)} (hG' : Continuous G')
    (hint : ∀ τ : ℝ≥0, G τ - G 0 = ∫ s in 0..(τ : ℝ), G' s.toNNReal) {t r : ℝ≥0} (hr : r < t) :
    HasDerivWithinAt (fun s : ℝ ↦ G (t - s.toNNReal)) (-G' (t - r)) (Set.Ioi (r : ℝ)) r := by
  have hc : Continuous fun s : ℝ ↦ G' s.toNNReal := hG'.comp continuous_real_toNNReal
  have h1 : HasDerivAt (fun y : ℝ ↦ G 0 + ∫ s in 0..y, G' s.toNNReal) (G' ((t : ℝ) - r).toNNReal) ((t : ℝ) - r) :=
    ((hc.integral_hasStrictDerivAt 0 ((t : ℝ) - r)).hasDerivAt).const_add _
  have h2 : HasDerivAt (fun s : ℝ ↦ (t : ℝ) - s) (-1) r := by simpa using (hasDerivAt_id (r : ℝ)).const_sub (t : ℝ)
  have h3 := h1.scomp (r : ℝ) h2
  have hsub : ∀ s : ℝ, 0 ≤ s → ((t : ℝ) - s).toNNReal = t - s.toNNReal := fun s hs ↦ by
    rw [NNReal.sub_def, Real.coe_toNNReal _ hs]
  have h4 : ∀ s : ℝ, 0 ≤ s → s ≤ t → G (t - s.toNNReal) = G 0 + ∫ q in 0..((t : ℝ) - s), G' q.toNNReal := fun s hs hst ↦ by
    have h5 := hint ((t : ℝ) - s).toNNReal
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)] at h5
    rw [← h5, ← hsub s hs]
    abel
  rw [hsub _ r.coe_nonneg, Real.toNNReal_coe, neg_smul, one_smul] at h3
  refine h3.hasDerivWithinAt.congr_of_eventuallyEq ?_ (h4 r r.coe_nonneg (NNReal.coe_le_coe.2 hr.le))
  filter_upwards [Ioo_mem_nhdsGT (NNReal.coe_lt_coe.2 hr)] with s hs
  exact h4 s (r.coe_nonneg.trans hs.1.le) hs.2.le

variable {d : ℕ} {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
  {c : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}

/-- Let `u` be of class `C^{1,2}` and let `χ` be a function of class `C²` with compact support. Then
`τ ↦ χ u_τ` is a curve of class `C¹` in `C₀`, with values in the domain of the generator `A`, and
`A (χ u_τ)` is continuous in `τ`. -/
private lemma exists_cutoff_curve (hT : IsFellerSemigroup T)
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    (hA : ∀ (f : smoothCompactSupport (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
      semigroupGenerator T ⟨f, hD f.2⟩ x = ellipticOperator a b c f.1 x) {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOneTwoOn u (Set.Ici 0)) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ) :
    ∃ G G' B : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ), Continuous G ∧ Continuous G' ∧ Continuous B ∧ (∀ τ y, G τ y = χ y * u τ y) ∧
      (∀ τ y, G' τ y = χ y * derivWithin (fun s ↦ u s y) (Set.Ici 0) τ) ∧
      (∀ τ, ∃ h : G τ ∈ (semigroupGenerator T).domain, semigroupGenerator T ⟨G τ, h⟩ = B τ) ∧
      (∀ τ y, B τ y = ellipticOperator a b c (fun z ↦ χ z * u τ z) y) ∧
      ∀ τ : ℝ≥0, G τ - G 0 = ∫ s in 0..(τ : ℝ), G' s.toNNReal := by
  have hu2 : ∀ τ : ℝ≥0, ContDiff ℝ 2 (u τ) := fun τ ↦ hu.contDiff τ τ.coe_nonneg
  have hm : ∀ τ : ℝ≥0, ContDiff ℝ 2 fun y ↦ χ y * u τ y := fun τ ↦ hχ.mul (hu2 τ)
  let mk : ∀ h : EuclideanSpace ℝ (Fin d) → ℝ, Continuous h → C₀(EuclideanSpace ℝ (Fin d), ℝ) := fun h hh ↦
    { toFun := fun y ↦ χ y * h y
      continuous_toFun := hχ.continuous.mul hh
      zero_at_infty' := (hχc.mul_right (f' := h)).is_zero_at_infty }
  have hdc := continuous_derivWithin_of_oneTwo hu
  let G : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) := fun τ ↦ mk (u τ) (hu2 τ).continuous
  let G' : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) := fun τ ↦
    mk (fun y ↦ derivWithin (fun s ↦ u s y) (Set.Ici 0) τ) (hdc.comp (continuous_const.prodMk continuous_id))
  have hGv : ∀ τ y, G τ y = χ y * u τ y := fun τ y ↦ rfl
  have hG'v : ∀ τ y, G' τ y = χ y * derivWithin (fun s ↦ u s y) (Set.Ici 0) τ := fun τ y ↦ rfl
  have hdom : ∀ τ, ∃ h : G τ ∈ (semigroupGenerator T).domain, ∀ y,
      semigroupGenerator T ⟨G τ, h⟩ y = ellipticOperator a b c (fun z ↦ χ z * u τ z) y := fun τ ↦
    exists_mem_domain_generator_eq_ellipticOperator hT hD hA (G τ) (hm τ) (hχc.mul_right (f' := u τ))
  choose hmem hval using hdom
  have hG'c : Continuous G' := by
    refine continuous_of_eventually_abs_le fun τ₀ ε hε ↦ ?_
    have hs : Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ (τ₀, p.2) := continuous_const.prodMk continuous_snd
    have hχ2 : Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ χ p.2 := hχ.continuous.comp continuous_snd
    have l0 : Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ ‖G' p.1 p.2 - G' τ₀ p.2‖ :=
      ((hχ2.mul hdc).sub (hχ2.mul (hdc.comp hs))).norm
    filter_upwards [eventually_le_of_continuous l0 hχc.isCompact τ₀ (fun x ↦ by simp) hε] with τ hτ x
    by_cases hx : x ∈ tsupport χ
    · exact hτ x hx
    · rw [hG'v, hG'v, image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul, sub_self, abs_zero]
      exact hε.le
  refine ⟨G, G', fun τ ↦ semigroupGenerator T ⟨G τ, hmem τ⟩, ?_, hG'c, ?_, hGv, hG'v, fun τ ↦ ⟨hmem τ, rfl⟩, hval, fun τ ↦ ?_⟩
  · refine continuous_of_eventually_abs_le fun τ₀ ε hε ↦ ?_
    filter_upwards [eventually_norm_jet_mul_sub_le hu hχ hχc τ₀ hε] with τ hτ
    exact hτ.1
  · obtain ⟨M, hM0, hM⟩ := exists_abs_ellipticOperator_sub_le hD hA hχc.isCompact
    refine continuous_of_eventually_abs_le fun τ₀ ε hε ↦ ?_
    have hM1 : 0 < M + 1 := by positivity
    have hz : ∀ (τ : ℝ≥0), ∀ y ∉ tsupport χ, χ y * u τ y = 0 := fun τ y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    filter_upwards [eventually_norm_jet_mul_sub_le hu hχ hχc τ₀ (div_pos hε hM1)] with τ hτ x
    rw [hval, hval]
    refine (hM _ _ (hm τ) (hm τ₀) (hz τ) (hz τ₀) _ hτ.1 hτ.2.1 hτ.2.2 x).trans ?_
    rw [mul_div_assoc', div_le_iff₀ hM1]
    nlinarith
  · ext y
    have h1 := (Kallenberg.Internal.Feller.evalOnePointCLM (y : OnePoint (EuclideanSpace ℝ (Fin d)))).intervalIntegral_comp_comm
      ((hG'c.comp continuous_real_toNNReal).intervalIntegrable (μ := volume) 0 (τ : ℝ))
    refine Eq.trans ?_ h1
    change χ y * u τ y - χ y * u 0 y = ∫ s in 0..(τ : ℝ), χ y * derivWithin (fun s ↦ u s y) (Set.Ici 0) s.toNNReal
    rw [intervalIntegral.integral_const_mul, ← sub_eq_integral_of_oneTwo hu, mul_sub]

end Curve

/-! ### Localization at the escape time -/

section Uniqueness

/-- If a path started from `x` is, at the time `escapeTime R`, at a point of `S`, then this point is
at distance at least `R` from `x`. -/
private lemma le_dist_of_escapeTime_eq {S : Type*} [MetricSpace S] {x : S} {R : ℝ} (hR : 0 ≤ R) {ω : FellerPath S} (h0 : ω.1 0 = x)
    {θ : ℝ≥0} (hθ : escapeTime R ω.1 = θ) {y : S} (hy : ω.1 θ = y) : R ≤ dist y x := by
  by_contra! hlt
  have hU : ((↑) : S → OnePoint S) '' Metric.ball x R ∈ 𝓝 (ω.1 θ) := by
    rw [hy]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (Metric.isOpen_ball.mem_nhds hlt)
  have h1 : ∀ᶠ s in 𝓝[>] θ, ω.1 s ∈ ((↑) : S → OnePoint S) '' Metric.ball x R := ω.2.isCadlag.isRightContinuous θ hU
  obtain ⟨δ, hδ, hδ1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one θ)).1 h1
  have hle : (δ : WithTop ℝ≥0) ≤ escapeTime R ω.1 := by
    rw [(Kallenberg.Internal.Feller.escapeTime_spec x hR).1 ω.1 h0]
    refine le_sInf ?_
    rintro _ ⟨s, hs, rfl⟩
    refine WithTop.coe_le_coe.2 ?_
    by_contra! hsδ
    have hθs : θ ≤ s := by
      rw [← WithTop.coe_le_coe, ← hθ, (Kallenberg.Internal.Feller.escapeTime_spec x hR).1 ω.1 h0]
      exact sInf_le ⟨s, hs, rfl⟩
    refine hs (Set.image_mono Metric.ball_subset_closedBall ?_)
    rcases hθs.eq_or_lt with h2 | h2
    · rw [← h2, hy]
      exact ⟨y, hlt, rfl⟩
    · exact hδ1 ⟨h2, hsδ⟩
  rw [hθ] at hle
  exact absurd (WithTop.coe_le_coe.1 hle) (not_le.2 hδ)

variable {d : ℕ} [MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin d)))]
    [BorelSpace (OnePoint (EuclideanSpace ℝ (Fin d)))] {T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    {Q : Kernel (OnePoint (EuclideanSpace ℝ (Fin d))) (FellerPath (EuclideanSpace ℝ (Fin d)))}

private lemma ae_eval_zero_eq (hQ : IsFellerFamily T Q) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂Q x, ω.1 0 = (x : OnePoint (EuclideanSpace ℝ (Fin d))) := by
  have h := Kallenberg.Internal.Feller.isFellerProcess_canonical hQ (Measure.dirac (x : OnePoint (EuclideanSpace ℝ (Fin d))))
  rw [Measure.dirac_bind Q.measurable] at h
  obtain ⟨-, h9, -⟩ := h
  refine ae_of_ae_map (f := fun ω : FellerPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 0)
    (p := fun y ↦ y = (x : OnePoint (EuclideanSpace ℝ (Fin d)))) (Kallenberg.Internal.Feller.measurable_fellerPath_eval 0).aemeasurable ?_
  rw [h9]
  exact (ae_dirac_iff (p := fun y ↦ y = (x : OnePoint (EuclideanSpace ℝ (Fin d)))) (measurableSet_singleton _)).2 rfl

/-- Step for [kallenberg2021], Theorem 34.1 (i): the optional sampling of the martingale of
`u_{t - s}`, at the time where the path leaves a ball with center `x`. The variable `Ψ` is bounded,
has the mean `u(t, x)`, and it is `e^{-V_t} f(X_t)` if the path stays in this ball up to the time
`t`, as long as it is in `ℝ^d`. -/
private lemma exists_localized_variable (hQ : IsFellerFamily T Q)
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : ∀ (f : smoothCompactSupport (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
      semigroupGenerator T ⟨f, hD f.2⟩ x = ellipticOperator a b c f.1 x)
    {v f : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x) {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsCauchySolutionOn (ellipticOperator a b c) v f u (Set.Ici 0)) {C : ℝ} (hub : ∀ t, 0 ≤ t → ∀ x, |u t x| ≤ C) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ∃ Ψ : FellerPath (EuclideanSpace ℝ (Fin d)) → ℝ, Integrable Ψ (Q x) ∧ ∫ ω, Ψ ω ∂Q x = u t x ∧
      ∀ᵐ ω ∂Q x, |Ψ ω| ≤ C ∧ ((∀ s ≤ t, ∀ y : EuclideanSpace ℝ (Fin d), ω.1 s = (y : OnePoint (EuclideanSpace ℝ (Fin d))) → dist y x < R) →
        Ψ ω = Real.exp (-∫ s in Set.Iic t, (ω.1 s).elim 0 v ∂lebesgueNNReal) * (ω.1 t).elim 0 f) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hub 0 le_rfl x)
  have hT := hQ.isFellerSemigroup
  have hK : IsCompact (Metric.closedBall x R) := isCompact_closedBall x R
  -- The potential, cut at a level which it does not reach on the ball.
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hv.continuousOn
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ min (v y) (max M 0) with hw
  have hwc : Continuous w := hv.min continuous_const
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦ le_min (hv0 y) (le_max_right _ _)
  have hwb : ∀ y, w y ≤ max M 0 := fun y ↦ min_le_right _ _
  have hwv : ∀ y ∈ Metric.closedBall x R, w y = v y := fun y hy ↦
    min_eq_left ((le_abs_self _).trans ((hM y hy).trans (le_max_left _ _)))
  -- The cutoff function, the curve `G_τ = χ u_τ`, and the Feynman-Kac semigroup of `w`.
  obtain ⟨χ, hχs, hχc, hχ0, hχ1, U, hU, hKU, hχU⟩ := Kallenberg.Internal.Feller.exists_smooth_cutoff hK
  have hχ2 : ContDiff ℝ 2 χ := by exact_mod_cast contDiff_infty.1 hχs 2
  obtain ⟨G, G', B, hG, hG', hB, hGv, hG'v, hGB, hBv, hGint⟩ := exists_cutoff_curve hT hD hA hu.contDiffOneTwoOn hχ2 hχc
  obtain ⟨T', hTs, hT', hdom, hgen⟩ := exists_isFellerSemigroup_feynmanKacTransition hQ hwc hw0 ⟨_, hwb⟩
  obtain ⟨L, hL, -⟩ := exists_mul_continuousLinearMap hwc (le_max_right M 0) fun y ↦ by
    rw [abs_of_nonneg (hw0 y)]
    exact hwb y
  have hrev : Continuous fun s : ℝ≥0 ↦ t - s := continuous_const.sub continuous_id
  have hBL : Continuous fun τ ↦ B τ - L (G τ) := hB.sub (L.continuous.comp hG)
  have hH : Continuous fun τ ↦ -G' τ + (B τ - L (G τ)) := hG'.neg.add hBL
  have hGd : ∀ τ, ∃ h : G τ ∈ (semigroupGenerator T').domain, semigroupGenerator T' ⟨G τ, h⟩ = B τ - L (G τ) := fun τ ↦ by
    obtain ⟨h, hh⟩ := hGB τ
    have h' : G τ ∈ (semigroupGenerator T').domain := by
      rw [hdom]
      exact h
    refine ⟨h', ?_⟩
    ext y
    rw [hgen ⟨G τ, h'⟩ ⟨G τ, h⟩ rfl y, hh, ZeroAtInftyContinuousMap.sub_apply, hL]
  set W : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) := fun s ↦ G (t - s) with hW
  set k : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) := fun s ↦ -G' (t - s) + (B (t - s) - L (G (t - s))) with hk
  have hWc : Continuous W := hG.comp hrev
  have hkc : Continuous k := hH.comp hrev
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hH.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hG.continuousOn
  have hkb : ∀ s, ‖k s‖ ≤ C₁ := fun s ↦ hC₁ (t - s) ⟨zero_le, tsub_le_self⟩
  have hWb : ∀ s, ‖W s‖ ≤ C₂ := fun s ↦ hC₂ (t - s) ⟨zero_le, tsub_le_self⟩
  have hWk : ∀ s h, s + h ≤ t → T' h (W (s + h)) - W s = ∫ r in 0..(h : ℝ), T' r.toNNReal (k (s + r.toNNReal)) := fun s h hsh ↦
    semigroup_apply_sub_eq_integral_add hTs (W := W) (W' := fun s ↦ -G' (t - s)) (B := fun s ↦ B (t - s) - L (G (t - s))) hWc
      (hG'.neg.comp hrev) (hBL.comp hrev) (fun r hr ↦ hasDerivWithinAt_reverse hG' hGint hr) (fun r ↦ hGd (t - r)) s h hsh
  -- By the equation, `k` vanishes on the ball.
  have hk0 : ∀ s, ∀ y ∈ Metric.closedBall x R, k s y = 0 := fun s y hy ↦ by
    have hyU : U ∈ 𝓝 y := hU.mem_nhds (hKU hy)
    have h1 : ellipticOperator a b c (fun z ↦ χ z * u ((t - s : ℝ≥0) : ℝ) z) y = ellipticOperator a b c (u ((t - s : ℝ≥0) : ℝ)) y := by
      refine ellipticOperator_congr_of_eventuallyEq ?_
      filter_upwards [hyU] with z hz
      rw [hχU z hz, one_mul]
    have h2 := (hu.hasDerivWithinAt ((t - s : ℝ≥0) : ℝ) (t - s).coe_nonneg y).derivWithin (uniqueDiffOn_Ici 0 _ (t - s).coe_nonneg)
    change -(G' (t - s) y) + (B (t - s) y - L (G (t - s)) y) = 0
    rw [hG'v, hBv, hL, hGv, h1, h2, hχU y (hKU hy), hwv y hy]
    ring
  -- Optional sampling.
  have hσ : IsStoppingTime (fellerFiltration (EuclideanSpace ℝ (Fin d))) fun ω ↦ escapeTime R ω.1 := isStoppingTime_escapeTime hR
  obtain ⟨hi, hmean⟩ := integral_stoppedValue_discountedMartingale hQ hwc hw0 ⟨_, hwb⟩ hTs hT' hWc hkc hkb hWb t hWk x hσ
  refine ⟨_, hi, hmean.trans ?_, ?_⟩
  · change G (t - 0) x = u t x
    rw [tsub_zero, hGv, hχU x (hKU (Metric.mem_closedBall_self hR.le)), one_mul]
  have hnull : NullSingletonClass lebesgueNNReal := ⟨Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton⟩
  filter_upwards [ae_eval_zero_eq hQ x] with ω hω0
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ≥0, min (escapeTime R ω.1) (t : WithTop ℝ≥0) = θ :=
    ⟨_, (WithTop.coe_untop _ (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))).symm⟩
  have hθt : θ ≤ t := WithTop.coe_le_coe.1 (hθ ▸ min_le_right _ _)
  have hθσ : (θ : WithTop ℝ≥0) ≤ escapeTime R ω.1 := hθ ▸ min_le_left _ _
  have hball : ∀ s < θ, ∃ z ∈ Metric.closedBall x R, (z : OnePoint (EuclideanSpace ℝ (Fin d))) = ω.1 s := fun s hs ↦
    Kallenberg.Internal.Feller.mem_closedBall_of_lt_escapeTime hR.le hω0 ((WithTop.coe_lt_coe.2 hs).trans_le hθσ)
  have hint0 : ∫ r in Set.Iic θ, discounted w k r ω ∂lebesgueNNReal = 0 := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
    obtain ⟨z, hz, hzω⟩ := hball r hr
    rw [discounted, ← hzω, ZeroAtInftyContinuousMap.toOnePoint_coe, hk0 r z hz, mul_zero]
  have hΨ : stoppedValue (discountedMartingale w W k t) (fun ω ↦ min (escapeTime R ω.1) (t : WithTop ℝ≥0)) ω = discounted w W θ ω := by
    change discountedMartingale w W k t (min (escapeTime R ω.1) (t : WithTop ℝ≥0)).untopA ω = _
    rw [hθ, WithTop.untopA, WithTop.untopD_coe, discountedMartingale, min_eq_left hθt, hint0, sub_zero]
  rw [hΨ]
  refine ⟨?_, fun hdist ↦ ?_⟩
  · rw [discounted, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-∫ u in Set.Iic θ, (ω.1 u).elim 0 w ∂lebesgueNNReal) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact setIntegral_elim_nonneg hw0 θ ω
    have h2 : ∀ y : OnePoint (EuclideanSpace ℝ (Fin d)), |(W θ).toOnePoint y| ≤ C := fun y ↦ by
      induction y using OnePoint.rec with
      | infty => rw [ZeroAtInftyContinuousMap.toOnePoint_infty, abs_zero]; exact hC0
      | coe y =>
        rw [ZeroAtInftyContinuousMap.toOnePoint_coe]
        change |G (t - θ) y| ≤ C
        rw [hGv, abs_mul, abs_of_nonneg (hχ0 y)]
        exact (mul_le_mul (hχ1 y) (hub _ (t - θ).coe_nonneg y) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (mul_le_mul h1 (h2 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rcases eq_or_ne (ω.1 θ) OnePoint.infty with hinf | hinf
    · have h1 : ω.1 t = OnePoint.infty := ω.2.absorbing θ (.inl hinf) t hθt
      rw [discounted, hinf, h1, ZeroAtInftyContinuousMap.toOnePoint_infty, mul_zero]
      exact (mul_zero _).symm
    · obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hinf
      have hyR := hdist θ hθt y hy.symm
      have hlt : (t : WithTop ℝ≥0) < escapeTime R ω.1 := by
        by_contra! hle
        rw [min_eq_left hle] at hθ
        exact absurd (le_dist_of_escapeTime_eq hR.le hω0 hθ hy.symm) (not_le.2 hyR)
      have hθeq : θ = t := by
        rw [min_eq_right hlt.le] at hθ
        exact (WithTop.coe_injective hθ).symm
      subst hθeq
      have hV : ∫ s in Set.Iic θ, (ω.1 s).elim 0 w ∂lebesgueNNReal = ∫ s in Set.Iic θ, (ω.1 s).elim 0 v ∂lebesgueNNReal := by
        refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
        have hsσ : (s : WithTop ℝ≥0) < escapeTime R ω.1 := lt_of_le_of_lt (WithTop.coe_le_coe.2 (Set.mem_Iic.1 hs)) hlt
        obtain ⟨z, hz, hzω⟩ := Kallenberg.Internal.Feller.mem_closedBall_of_lt_escapeTime hR.le hω0 hsσ
        simp only [← hzω]
        exact hwv z hz
      rw [discounted, hV, ← hy, ZeroAtInftyContinuousMap.toOnePoint_coe]
      change _ * G (θ - θ) y = _ * f y
      rw [tsub_self, hGv, hχU y (hKU (Metric.mem_closedBall.2 hyR.le)), one_mul, NNReal.coe_zero, hu.initial]

/-- [kallenberg2021], Theorem 34.1 (i) (Feynman, Kac), for a diffusion which does not explode: let
`A` be the generator of a Feller process in `ℝ^d` whose paths are bounded on bounded intervals of
time, as long as they are in `ℝ^d`, given by the elliptic operator with coefficients `a, b, c` on
the smooth functions with compact support. Let `v ≥ 0` be continuous. Then every bounded solution
`u` of class `C^{1,2}` of `∂u/∂t = A u - v u`, `u(0, ·) = f`, is given by
`u(t, x) = E_x (e^{-V_t} f(X_t))`, `V_t = ∫_0^t v(X_s) ds`. -/
theorem eq_feynmanKacTransition_of_isCauchySolutionOn {d : ℕ} [MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin d)))]
    [BorelSpace (OnePoint (EuclideanSpace ℝ (Fin d)))] {T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    {Q : Kernel (OnePoint (EuclideanSpace ℝ (Fin d))) (FellerPath (EuclideanSpace ℝ (Fin d)))} (hQ : IsFellerFamily T Q)
    (hnoExplosion : ∀ x : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0,
      Bornology.IsBounded {y : EuclideanSpace ℝ (Fin d) | ∃ s : ℝ≥0, s ≤ t ∧ ω.1 s = (y : OnePoint (EuclideanSpace ℝ (Fin d)))})
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : ∀ (f : smoothCompactSupport (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
      semigroupGenerator T ⟨f, hD f.2⟩ x = ellipticOperator a b c f.1 x)
    {v f : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x) {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsCauchySolutionOn (ellipticOperator a b c) v f u (Set.Ici 0)) (hub : ∃ C, ∀ t, 0 ≤ t → ∀ x, |u t x| ≤ C) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    u t x = feynmanKacTransition Q (fun t (ω : FellerPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
      (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 f) x := by
  have hP : IsProbabilityMeasure (Q x) := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1.isProbabilityMeasure x
  obtain ⟨C, hC⟩ := hub
  rw [feynmanKacTransition_eq_integral]
  choose Ψ hΨi hΨm hΨ using fun n : ℕ ↦ exists_localized_variable hQ hD hA hv hv0 hu hC t x (R := (n : ℝ) + 1) (by positivity)
  have hlim : Tendsto (fun n ↦ ∫ ω, Ψ n ω ∂Q x) atTop
      (𝓝 (∫ ω, Real.exp (-∫ s in Set.Iic t, (ω.1 s).elim 0 v ∂lebesgueNNReal) * (ω.1 t).elim 0 f ∂Q x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun n ↦ (hΨi n).aestronglyMeasurable) (integrable_const C)
      (fun n ↦ (hΨ n).mono fun ω hω ↦ hω.1) ?_
    filter_upwards [hnoExplosion x, ae_all_iff.2 hΨ] with ω hω hΨω
    obtain ⟨r, hr⟩ := (hω t).subset_ball x
    obtain ⟨N, hN⟩ := exists_nat_ge r
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine ((hΨω n).2 fun s hs y hy ↦ ?_).symm
    have h1 : dist y x < r := hr ⟨s, hs, hy⟩
    have h2 : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    linarith
  simp only [hΨm] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

end Uniqueness

end Kallenberg.Internal.PotentialTheory
