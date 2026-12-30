/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.PotentialTheory.PotentialZeroAtInfty
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Kallenberg.Feller.Diffusion
public import Kallenberg.Feller.Generator
public import Kallenberg.Feller.Operators
public import Kallenberg.Feller.Regularization
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.SpaceTimeRegularity

/-! # Auxiliary results

An exploding diffusion for which the Cauchy problem has two bounded solutions.

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.FeynmanKac`.

The flow of the vector field `x ↦ ‖x‖² x` is `x ↦ (1 - 2 t ‖x‖²)^(-1/2) x`, up to the explosion time
`1 / (2 ‖x‖²)`. Its semigroup on `C₀` is built on every finite-dimensional inner product space; in
dimension `1` the vector field is `x³ d/dx`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

section Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The number `1 - 2 t ‖x‖²`, positive before the explosion of the flow started from `x`. -/
private noncomputable def flowGap (t : ℝ) (x : E) : ℝ := 1 - 2 * t * ‖x‖ ^ 2

/-- The flow of the vector field `x ↦ ‖x‖² x`, before its explosion. -/
private noncomputable def flowPoint (t : ℝ) (x : E) : E := (√(flowGap t x))⁻¹ • x

open scoped Classical in
/-- The function `f` along the flow, with the value `0` after the explosion. -/
private noncomputable def flowFun (f : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  if 0 < flowGap t x then f (flowPoint t x) else 0

private lemma flowFun_of_pos {f : E → ℝ} {t : ℝ} {x : E} (h : 0 < flowGap t x) : flowFun f t x = f (flowPoint t x) := ite_eq_left h

private lemma flowFun_of_nonpos {f : E → ℝ} {t : ℝ} {x : E} (h : flowGap t x ≤ 0) : flowFun f t x = 0 := ite_eq_right h.not_gt

omit [InnerProductSpace ℝ E] in
private lemma continuous_flowGap : Continuous fun p : ℝ × E ↦ flowGap p.1 p.2 := by
  unfold flowGap
  fun_prop

private lemma norm_flowPoint_sq {t : ℝ} {x : E} (h : 0 < flowGap t x) : ‖flowPoint t x‖ ^ 2 = ‖x‖ ^ 2 / flowGap t x := by
  rw [flowPoint, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt h.le]
  ring

private lemma flowFun_zero (f : E → ℝ) (x : E) : flowFun f 0 x = f x := by
  have h : flowGap 0 x = 1 := by simp [flowGap]
  rw [flowFun_of_pos (by rw [h]; exact one_pos), flowPoint, h]
  simp

/-- The semigroup property of the flow. -/
private lemma flowFun_add (f : E → ℝ) {s t : ℝ} (ht : 0 ≤ t) (x : E) :
    flowFun f (s + t) x = flowFun (flowFun f t) s x := by
  have hadd : flowGap (s + t) x = flowGap s x - 2 * t * ‖x‖ ^ 2 := by unfold flowGap; ring
  rcases lt_or_ge 0 (flowGap s x) with hs | hs
  · have hgap : flowGap t (flowPoint s x) = flowGap (s + t) x / flowGap s x := by
      rw [hadd, flowGap, norm_flowPoint_sq hs]
      field_simp
    rw [flowFun_of_pos hs]
    rcases lt_or_ge 0 (flowGap (s + t) x) with hst | hst
    · have h2 : 0 < flowGap t (flowPoint s x) := by rw [hgap]; exact div_pos hst hs
      rw [flowFun_of_pos hst, flowFun_of_pos h2]
      congr 1
      rw [flowPoint, flowPoint, hgap, flowPoint, smul_smul, Real.sqrt_div hst.le]
      congr 1
      have h3 : √(flowGap s x) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
      have h4 : √(flowGap (s + t) x) ≠ 0 := (Real.sqrt_pos.2 hst).ne'
      field_simp
    · rw [flowFun_of_nonpos hst, flowFun_of_nonpos]
      rw [hgap]
      exact div_nonpos_of_nonpos_of_nonneg hst hs.le
  · rw [flowFun_of_nonpos hs, flowFun_of_nonpos]
    rw [hadd]
    have : 0 ≤ 2 * t * ‖x‖ ^ 2 := by positivity
    linarith

/-- If `f` is small outside a ball, then it is small along the flow as soon as the flow has left the
ball. -/
private lemma abs_flowFun_le {f : E → ℝ} {R ε : ℝ} (hε : 0 ≤ ε) (hf : ∀ y, R ≤ ‖y‖ → |f y| ≤ ε) {t : ℝ} {x : E}
    (h : R ^ 2 * flowGap t x ≤ ‖x‖ ^ 2) : |flowFun f t x| ≤ ε := by
  rcases lt_or_ge 0 (flowGap t x) with hs | hs
  · rw [flowFun_of_pos hs]
    refine hf _ ?_
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rwa [norm_flowPoint_sq hs, le_div_iff₀ hs]
  · rw [flowFun_of_nonpos hs]
    simpa using hε

omit [InnerProductSpace ℝ E] in
/-- After the explosion, and near it, the flow is outside every ball. -/
private lemma eventually_flowGap_lt {t : ℝ} {x : E} (h : flowGap t x ≤ 0) (R : ℝ) :
    ∀ᶠ p : ℝ × E in 𝓝 (t, x), R ^ 2 * flowGap p.1 p.2 < ‖p.2‖ ^ 2 := by
  have hx : 0 < ‖x‖ ^ 2 := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [flowGap] at h
      linarith
    · positivity
  have h1 : Continuous fun p : ℝ × E ↦ R ^ 2 * flowGap p.1 p.2 := continuous_const.mul continuous_flowGap
  have h2 : Continuous fun p : ℝ × E ↦ ‖p.2‖ ^ 2 := by fun_prop
  refine (h1.tendsto (t, x)).eventually_lt (h2.tendsto (t, x)) ?_
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) h).trans_lt hx

private lemma continuousAt_flowPoint {t : ℝ} {x : E} (h : 0 < flowGap t x) :
    ContinuousAt (fun p : ℝ × E ↦ flowPoint p.1 p.2) (t, x) := by
  unfold flowPoint
  refine ContinuousAt.smul (ContinuousAt.inv₀ ?_ (Real.sqrt_pos.2 h).ne') continuous_snd.continuousAt
  exact (Real.continuous_sqrt.comp continuous_flowGap).continuousAt

/-- Along the flow, the derivative of `f` is that of `f` in the direction of the vector field. -/
private lemma hasDerivAt_flowFun {f : E → ℝ} (hf : Differentiable ℝ f) {R : ℝ} (hR : ∀ y, R ≤ ‖y‖ → |f y| ≤ 0) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ flowFun f s x) (flowFun (fun y ↦ fderiv ℝ f y (‖y‖ ^ 2 • y)) t x) t := by
  have hc : Continuous fun s : ℝ ↦ (s, x) := by fun_prop
  rcases lt_or_ge 0 (flowGap t x) with hs | hs
  · have hev : ∀ᶠ s in 𝓝 t, 0 < flowGap s x :=
      ((continuous_flowGap.comp hc).tendsto t).eventually_const_lt hs
    have hsq : √(flowGap t x) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    have h1 : HasDerivAt (fun s ↦ flowGap s x) (-(2 * ‖x‖ ^ 2)) t := by
      have := (((hasDerivAt_id t).const_mul 2).mul_const (‖x‖ ^ 2)).const_sub 1
      simpa [flowGap] using this
    have h2 : HasDerivAt (fun s ↦ flowPoint s x) (‖flowPoint t x‖ ^ 2 • flowPoint t x) t := by
      have h3 := ((h1.sqrt hs.ne').fun_inv hsq).smul_const x
      refine h3.congr_deriv ?_
      rw [norm_flowPoint_sq hs, flowPoint, smul_smul]
      congr 1
      have h4 : √(flowGap t x) ^ 2 = flowGap t x := Real.sq_sqrt hs.le
      rw [h4]
      field_simp
    rw [flowFun_of_pos hs]
    refine ((hf _).hasFDerivAt.comp_hasDerivAt t h2).congr_of_eventuallyEq ?_
    filter_upwards [hev] with s h
    exact flowFun_of_pos h
  · rw [flowFun_of_nonpos hs]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(hc.tendsto t).eventually (eventually_flowGap_lt hs R)] with s h
    simpa using abs_flowFun_le le_rfl hR h.le

section Proper

variable [ProperSpace E]

omit [InnerProductSpace ℝ E] in
private lemma exists_radius (f : C₀(E, ℝ)) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 0 ≤ R ∧ ∀ y, R ≤ ‖y‖ → |f y| ≤ ε := by
  have h := f.zero_at_infty'
  rw [← Metric.cobounded_eq_cocompact] at h
  have h1 : ∀ᶠ y in Bornology.cobounded E, |f y| < ε := by
    have := h.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
    filter_upwards [this] with y hy
    simpa using hy
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := E)).eventually_iff.1 h1
  exact ⟨max R 0, le_max_right _ _, fun y hy ↦ (hR ((le_max_left _ _).trans hy)).le⟩

private lemma continuous_flowFun (f : C₀(E, ℝ)) : Continuous fun p : ℝ × E ↦ flowFun f p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ ↦ ?_
  rcases lt_or_ge 0 (flowGap t x) with hs | hs
  · have hev : ∀ᶠ p : ℝ × E in 𝓝 (t, x), 0 < flowGap p.1 p.2 :=
      (continuous_flowGap.tendsto (t, x)).eventually_const_lt hs
    have h1 : ContinuousAt (fun p : ℝ × E ↦ f (flowPoint p.1 p.2)) (t, x) :=
      ContinuousAt.comp (g := f) (map_continuous f).continuousAt (continuousAt_flowPoint hs)
    refine h1.congr ?_
    filter_upwards [hev] with p hp
    exact (flowFun_of_pos hp).symm
  · rw [ContinuousAt, flowFun_of_nonpos hs, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, -, hR⟩ := exists_radius f (half_pos hε)
    filter_upwards [eventually_flowGap_lt hs R] with p hp
    rw [Real.dist_eq, sub_zero]
    exact (abs_flowFun_le (half_pos hε).le hR hp.le).trans_lt (half_lt_self hε)

omit [ProperSpace E] in
private lemma abs_flowFun_le_norm (f : C₀(E, ℝ)) (t : ℝ) (x : E) : |flowFun f t x| ≤ ‖f‖ := by
  rcases lt_or_ge 0 (flowGap t x) with hs | hs
  · rw [flowFun_of_pos hs]
    exact Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f _
  · rw [flowFun_of_nonpos hs]
    simp

/-- The function `f ∈ C₀` along the flow is in `C₀`. -/
private noncomputable def flowZeroAtInfty (t : ℝ≥0) (f : C₀(E, ℝ)) : C₀(E, ℝ) where
  toFun := flowFun f t
  continuous_toFun := (continuous_flowFun f).comp (by fun_prop : Continuous fun x : E ↦ ((t : ℝ), x))
  zero_at_infty' := by
    rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, hR0, hR⟩ := exists_radius f (half_pos hε)
    filter_upwards [(hasBasis_cobounded_norm (E := E)).mem_of_mem (i := R) trivial] with x hx
    rw [Real.dist_eq, sub_zero]
    refine (abs_flowFun_le (half_pos hε).le hR ?_).trans_lt (half_lt_self hε)
    have h1 : flowGap (t : ℝ) x ≤ 1 := by
      have : 0 ≤ 2 * (t : ℝ) * ‖x‖ ^ 2 := by positivity
      unfold flowGap
      linarith
    calc R ^ 2 * flowGap (t : ℝ) x ≤ R ^ 2 * 1 := by gcongr
      _ = R ^ 2 := mul_one _
      _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hR0 hx 2

variable (E) in
/-- The semigroup of the flow of the vector field `x ↦ ‖x‖² x`, killed at its explosion. -/
private noncomputable def flowSemigroup (t : ℝ≥0) : C₀(E, ℝ) →L[ℝ] C₀(E, ℝ) :=
  LinearMap.mkContinuous
    { toFun := flowZeroAtInfty t
      map_add' := fun f g ↦ by
        ext x
        change flowFun (⇑(f + g)) t x = flowFun f t x + flowFun g t x
        unfold flowFun
        split_ifs <;> simp
      map_smul' := fun c f ↦ by
        ext x
        change flowFun (⇑(c • f)) t x = c * flowFun f t x
        unfold flowFun
        split_ifs <;> simp }
    1 fun f ↦ by
      rw [one_mul]
      exact norm_zeroAtInfty_le _ (norm_nonneg _) (abs_flowFun_le_norm f t)

private lemma flowSemigroup_apply (t : ℝ≥0) (f : C₀(E, ℝ)) (x : E) : flowSemigroup E t f x = flowFun f t x := rfl

private lemma isFellerSemigroup_flowSemigroup : IsFellerSemigroup (flowSemigroup E) where
  zero := by
    ext f x
    rw [flowSemigroup_apply, NNReal.coe_zero, flowFun_zero]
    rfl
  add s t := by
    ext f x
    rw [flowSemigroup_apply, NNReal.coe_add, flowFun_add _ (NNReal.coe_nonneg t)]
    rfl
  nonneg t f hf x := by
    rw [flowSemigroup_apply]
    unfold flowFun
    split_ifs
    · exact hf _
    · exact le_rfl
  norm_le_one t := LinearMap.mkContinuous_norm_le _ zero_le_one _
  tendsto_zero f x := by
    have h1 : Continuous fun t : ℝ≥0 ↦ flowFun f t x :=
      (continuous_flowFun f).comp (by fun_prop : Continuous fun t : ℝ≥0 ↦ ((t : ℝ), x))
    have h2 := h1.tendsto 0
    simp only [NNReal.coe_zero, flowFun_zero] at h2
    exact h2

/-- The derivative of `f` along the vector field `x ↦ ‖x‖² x`, for `f` smooth with compact support.
-/
private noncomputable def flowDeriv (f : smoothCompactSupport E) : C₀(E, ℝ) where
  toFun y := fderiv ℝ f.1 y (‖y‖ ^ 2 • y)
  continuous_toFun := (f.2.1.continuous_fderiv (by simp)).clm_apply (by fun_prop)
  zero_at_infty' := by
    have h : HasCompactSupport fun y ↦ fderiv ℝ f.1 y (‖y‖ ^ 2 • y) :=
      (f.2.2.fderiv (𝕜 := ℝ)).mono fun y hy h0 ↦ hy (by simp [h0])
    exact h.is_zero_at_infty

omit [ProperSpace E] in
private lemma exists_radius_eq_zero (f : smoothCompactSupport E) : ∃ R : ℝ, ∀ y, R ≤ ‖y‖ → |f.1 y| ≤ 0 := by
  obtain ⟨R, hR⟩ := f.2.2.isCompact.isBounded.exists_norm_le
  refine ⟨R + 1, fun y hy ↦ ?_⟩
  have h : y ∉ tsupport f.1 := fun h ↦ by linarith [hR y h]
  simp [image_eq_zero_of_notMem_tsupport h]

variable [SecondCountableTopology E]

/-- The generator of the flow, on the smooth functions with compact support, is the derivative along
the vector field. -/
private lemma mem_graph_flowSemigroup (f : smoothCompactSupport E) :
    (f.1, flowDeriv f) ∈ (semigroupGenerator (flowSemigroup E)).graph := by
  rw [mem_graph_semigroupGenerator_iff, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont := (continuous_and_sub_eq_integral (isFellerSemigroup_flowSemigroup (E := E))).1 (flowDeriv f)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhds_nhds.1 (hcont.tendsto 0) (ε / 2) (half_pos hε)
  rw [isFellerSemigroup_flowSemigroup.zero] at hδ'
  obtain ⟨R, hR⟩ := exists_radius_eq_zero f
  refine ⟨δ, hδ, fun {h} hh hhδ ↦ ?_⟩
  have hh0 : (0 : ℝ) < h := hh
  have hhδ' : (h : ℝ) < δ := by simpa [NNReal.dist_eq] using hhδ
  rw [dist_eq_norm]
  refine (norm_zeroAtInfty_le _ (half_pos hε).le fun x ↦ ?_).trans_lt (half_lt_self hε)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivWithinAt (fun s ↦ flowFun f.1 s x - s * flowDeriv f x)
      (flowFun (flowDeriv f) s x - flowDeriv f x) (Set.Icc 0 h) s := fun s _ ↦ by
    have h1 := hasDerivAt_flowFun (f.2.1.differentiable (by simp)) hR s x
    have h2 := h1.sub ((hasDerivAt_id s).mul_const (flowDeriv f x))
    rw [one_mul] at h2
    exact h2.hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖flowFun (flowDeriv f) s x - flowDeriv f x‖ ≤ ε / 2 := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs.1
    lift s to ℝ≥0 using hs0
    have h1 : dist s 0 < δ := by
      simpa [NNReal.dist_eq] using hs.2.trans_lt hhδ'
    have h2 := hδ' h1
    rw [dist_eq_norm] at h2
    exact (Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty _ x).trans h2.le
  have hmv := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Set.left_mem_Icc.2 hh0.le) (Set.right_mem_Icc.2 hh0.le)
  simp only [flowFun_zero, zero_mul, sub_zero, Real.norm_eq_abs, abs_of_pos hh0] at hmv
  change |(h : ℝ)⁻¹ * (flowFun f.1 h x - f.1 x) - flowDeriv f x| ≤ ε / 2
  have heq : (h : ℝ)⁻¹ * (flowFun f.1 h x - f.1 x) - flowDeriv f x =
      (h : ℝ)⁻¹ * (flowFun f.1 h x - h * flowDeriv f x - f.1 x) := by
    field_simp
    ring
  rw [heq, abs_mul, abs_of_pos (inv_pos.2 hh0), inv_mul_le_iff₀ hh0]
  linarith

private lemma smoothCompactSupport_le_domain :
    smoothCompactSupport E ≤ (semigroupGenerator (flowSemigroup E)).domain := fun f hf ↦ by
  obtain ⟨y, hy, -⟩ := (LinearPMap.mem_graph_iff _).1 (mem_graph_flowSemigroup ⟨f, hf⟩)
  have h : (y : C₀(E, ℝ)) = f := hy
  exact h ▸ y.2

private lemma semigroupGenerator_flowSemigroup (f : smoothCompactSupport E) (hf : f.1 ∈ (semigroupGenerator (flowSemigroup E)).domain)
    (x : E) : semigroupGenerator (flowSemigroup E) ⟨f, hf⟩ x = fderiv ℝ f.1 x (‖x‖ ^ 2 • x) := by
  obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff _).1 (mem_graph_flowSemigroup f)
  have h : y = ⟨f, hf⟩ := Subtype.ext hy
  rw [← h, hy']
  rfl

private lemma isLocalOnSmooth_flowSemigroup : (semigroupGenerator (flowSemigroup E)).IsLocalOnSmooth := by
  rintro ⟨f, hfD⟩ x hf hx
  change f ∈ smoothCompactSupport E at hf
  have h1 : (f : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := hx
  refine (semigroupGenerator_flowSemigroup ⟨f, hf⟩ hfD x).trans ?_
  change fderiv ℝ f x (‖x‖ ^ 2 • x) = 0
  rw [h1.fderiv_eq, fderiv_fun_const]
  rfl

end Proper

end Flow

section LineCase

/-- The vector field `x ↦ ‖x‖² x` in dimension `1` is `x³ d/dx`. -/
private lemma norm_sq_smul_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 • x = x 0 ^ 3 • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i
  fin_cases i
  simp [EuclideanSpace.norm_sq_eq]
  ring

private lemma ellipticOperator_cube (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ellipticOperator (fun _ ↦ 0) (fun x _ ↦ x 0 ^ 3) (fun _ ↦ 0) f x = x 0 ^ 3 * fderiv ℝ f x (EuclideanSpace.single 0 1) := by
  simp [ellipticOperator]

/-- A bounded solution of `∂u/∂t = x³ ∂u/∂x` which starts from `0` and is not `0`. -/
private noncomputable def explodingSolution (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if x 0 = 0 then 0 else expNegInvGlue (t - (2 * x 0 ^ 2)⁻¹)

private lemma eventually_ne_zero {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≠ 0) : ∀ᶠ y : EuclideanSpace ℝ (Fin 1) in 𝓝 x, y 0 ≠ 0 :=
  (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0).continuousAt.eventually_ne hx

private lemma contDiff_explodingSolution : ContDiff ℝ 2 (Function.uncurry explodingSolution) := by
  refine contDiff_iff_contDiffAt.2 fun ⟨t, x⟩ ↦ ?_
  by_cases hx : x 0 = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.1 * (2 * p.2 0 ^ 2) := by fun_prop
    have h1 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin 1) in 𝓝 (t, x), p.1 * (2 * p.2 0 ^ 2) < 1 :=
      (hc.tendsto (t, x)).eventually_lt_const (by simp [hx])
    filter_upwards [h1] with p hp
    change explodingSolution p.1 p.2 = 0
    unfold explodingSolution
    split_ifs with h
    · rfl
    · refine expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ?_)
      have h2 : 0 < 2 * p.2 0 ^ 2 := by positivity
      rw [← one_div, le_div_iff₀ h2]
      exact hp.le
  · have h1 : ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.1 - (2 * p.2 0 ^ 2)⁻¹) (t, x) := by
      have h0 : ContDiff ℝ 2 fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2 0 :=
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp contDiff_snd
      exact contDiffAt_fst.sub ((contDiff_const.mul (h0.pow 2)).contDiffAt.inv (by positivity))
    have h2 : ContDiff ℝ 2 expNegInvGlue := expNegInvGlue.contDiff (n := 2)
    refine (h2.contDiffAt.comp (t, x) h1).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (t, x)).eventually (eventually_ne_zero hx)] with p hp
    exact ite_eq_right hp

private lemma hasDerivAt_explodingSolution (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasDerivAt (fun s ↦ explodingSolution s x) (x 0 ^ 3 * fderiv ℝ (explodingSolution t) x (EuclideanSpace.single 0 1)) t := by
  by_cases hx : x 0 = 0
  · simpa [explodingSolution, hx] using hasDerivAt_const t (0 : ℝ)
  · have hg : HasDerivAt expNegInvGlue (deriv expNegInvGlue (t - (2 * x 0 ^ 2)⁻¹)) (t - (2 * x 0 ^ 2)⁻¹) :=
      ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have h1 : HasDerivAt (fun r : ℝ ↦ t - (2 * r ^ 2)⁻¹) ((x 0 ^ 3)⁻¹) (x 0) := by
      have h2 := ((((hasDerivAt_id (x 0)).fun_pow 2).const_mul 2).fun_inv (by simpa using hx)).const_sub t
      refine h2.congr_deriv ?_
      simp only [id]
      field_simp
      norm_num
    have h3 : HasFDerivAt (explodingSolution t)
        ((deriv expNegInvGlue (t - (2 * x 0 ^ 2)⁻¹) * (x 0 ^ 3)⁻¹) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x := by
      have h4 := (HasDerivAt.comp (x 0) hg h1).comp_hasFDerivAt x
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_zero hx] with y hy
      exact ite_eq_right hy
    have h5 := HasDerivAt.comp t hg ((hasDerivAt_id t).sub_const ((2 * x 0 ^ 2)⁻¹))
    have h6 : (fun s ↦ explodingSolution s x) = expNegInvGlue ∘ fun s ↦ id s - (2 * x 0 ^ 2)⁻¹ := by
      ext s
      exact ite_eq_right hx
    rw [h6, h3.fderiv]
    refine h5.congr_deriv ?_
    simp
    field_simp

private lemma abs_explodingSolution_le (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : |explodingSolution t x| ≤ 1 := by
  unfold explodingSolution
  split_ifs
  · simp
  · rw [abs_of_nonneg (expNegInvGlue.nonneg _)]
    unfold expNegInvGlue
    split_ifs with h
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))

private lemma explodingSolution_zero (x : EuclideanSpace ℝ (Fin 1)) : explodingSolution 0 x = 0 := by
  unfold explodingSolution
  split_ifs
  · rfl
  · refine expNegInvGlue.zero_of_nonpos ?_
    rw [zero_sub, neg_nonpos]
    positivity

/-- [kallenberg2021], Theorem 34.1 (i), does not hold for a diffusion which can explode, if its
generator is read as a differential operator applied to functions of class `C²`. In `ℝ`, move along
the flow of `x³ d/dx`, which goes from `x ≠ 0` to infinity in the time `1 / (2 x²)`, and send the
path to `∞` at that time. For `v = 0` and `f = 0` the function `u(t, x) = g(t - 1 / (2 x²))`,
`u(t, 0) = 0`, with `g(s) = e^{-1/s}` for `s > 0` and `g(s) = 0` for `s ≤ 0`, is a bounded solution
of class `C^{1,2}`, and it is not `0`. -/
theorem exists_isCauchySolutionOn_ne_feynmanKacTransition [MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin 1)))]
    [BorelSpace (OnePoint (EuclideanSpace ℝ (Fin 1)))] :
    ∃ (T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin 1), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin 1), ℝ))
      (Q : Kernel (OnePoint (EuclideanSpace ℝ (Fin 1))) (FellerPath (EuclideanSpace ℝ (Fin 1))))
      (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin 1)) ≤ (semigroupGenerator T).domain) (u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsFellerFamily T Q ∧
      (∀ x, ∀ᵐ ω ∂Q x, ContinuousOn ω.1 {t : ℝ≥0 | (t : WithTop ℝ≥0) < terminalTime ω.1}) ∧
      (∀ (f : smoothCompactSupport (EuclideanSpace ℝ (Fin 1))) (x : EuclideanSpace ℝ (Fin 1)),
        semigroupGenerator T ⟨f, hD f.2⟩ x = ellipticOperator (fun _ ↦ 0) (fun x _ ↦ x 0 ^ 3) (fun _ ↦ 0) f.1 x) ∧
      IsCauchySolutionOn (ellipticOperator (d := 1) (fun _ ↦ 0) (fun x _ ↦ x 0 ^ 3) (fun _ ↦ 0)) (fun _ ↦ 0) (fun _ ↦ 0) u (Set.Ici 0) ∧
      (∃ C, ∀ t x, |u t x| ≤ C) ∧
      ∃ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)),
        u t x ≠ feynmanKacTransition Q (fun t (ω : FellerPath (EuclideanSpace ℝ (Fin 1))) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
          (fun y ↦ y.elim 0 fun _ ↦ 0) t (fun y ↦ y.elim 0 fun _ ↦ 0) x := by
  obtain ⟨Q, hQ, -⟩ := existsUnique_isFellerFamily (isFellerSemigroup_flowSemigroup (E := EuclideanSpace ℝ (Fin 1)))
  refine ⟨flowSemigroup _, Q, smoothCompactSupport_le_domain, explodingSolution, hQ, fun x ↦ ?_, fun f x ↦ ?_, ⟨?_, ?_, ?_⟩,
    ⟨1, abs_explodingSolution_le⟩, 1, EuclideanSpace.single 0 1, ?_⟩
  · have h := (ae_continuousOn_iff_isLocalOnSmooth hQ smoothCompactSupport_le_domain).2 isLocalOnSmooth_flowSemigroup (Measure.dirac x)
    rwa [Measure.dirac_bind Q.measurable] at h
  · rw [semigroupGenerator_flowSemigroup, ellipticOperator_cube, norm_sq_smul_eq, map_smul, smul_eq_mul]
  · exact contDiffOneTwoOn_of_contDiff contDiff_explodingSolution (uniqueDiffOn_Ici 0)
  · intro t _ x
    rw [ellipticOperator_cube, zero_mul, sub_zero]
    exact (hasDerivAt_explodingSolution t x).hasDerivWithinAt
  · exact explodingSolution_zero
  · have h0 : ∀ y : OnePoint (EuclideanSpace ℝ (Fin 1)), (y.elim (0 : ℝ) fun _ ↦ 0) = 0 := fun y ↦ by
      induction y using OnePoint.rec <;> rfl
    have h1 : 0 < explodingSolution 1 (EuclideanSpace.single 0 1) := by
      rw [explodingSolution, ite_eq_right (by simp)]
      exact expNegInvGlue.pos_of_pos (by norm_num)
    simp only [feynmanKacTransition, h0, mul_zero, integral_zero]
    exact h1.ne'

end LineCase

end Kallenberg.Internal.PotentialTheory
