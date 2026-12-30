/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Measure.Groups
public import Kallenberg.Internal.JumpProcess.Points
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Auxiliary results ([kallenberg2021], 17.4: the resolvent as an integral, resolvent equation)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Generator`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- Extension by zero to the one-point compactification preserves the uniform metric. -/
theorem isometry_toOnePoint :
    Isometry (ZeroAtInftyContinuousMap.toOnePoint : C₀(S, ℝ) → C(OnePoint S, ℝ)) := by
  rw [isometry_iff_dist_eq]
  intro f g
  apply le_antisymm
  · refine (ContinuousMap.dist_le dist_nonneg).2 fun y ↦ ?_
    induction y using OnePoint.rec with
    | infty => simp only [ZeroAtInftyContinuousMap.toOnePoint_infty, dist_self]; exact dist_nonneg
    | coe x =>
        change dist (f x) (g x) ≤ dist f g
        rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
        exact BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) x
  · rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun x ↦ ?_
    exact ContinuousMap.dist_apply_le_dist (f := f.toOnePoint) (g := g.toOnePoint) (x : OnePoint S)

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- Every orbit of a Feller semigroup is right-continuous at every point of the state space. -/
theorem continuousWithinAt_semigroup (hT : IsFellerSemigroup T) (f : C₀(S, ℝ)) (x : S)
    (t : ℝ≥0) : ContinuousWithinAt (fun s ↦ T s f x) (Set.Ici t) t := by
  have hsub : Tendsto (fun s : ℝ≥0 ↦ s - t) (𝓝[Set.Ici t] t) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ≥0 ↦ s - t) := continuous_id.sub continuous_const
    simpa only [tsub_self] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ici t) (a := t))
  have hlim := (hT.tendsto_zero (T t f) x).comp hsub
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change T (s - t) (T t f) x = T s f x
  change t ≤ s at hs
  rw [← ContinuousLinearMap.comp_apply, ← hT.add, tsub_add_cancel_of_le hs]

/-- A real-valued function on the nonnegative half-line is measurable when it is right-continuous.
-/
theorem measurable_of_rightContinuous {g : ℝ≥0 → ℝ}
    (hg : ∀ t, ContinuousWithinAt g (Set.Ici t) t) : Measurable g := by
  let k : ℕ → ℝ≥0 → ℕ := fun n t ↦ ⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊
  let u : ℕ → ℝ≥0 → ℝ≥0 := fun n t ↦ (k n t : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hk (n : ℕ) : Measurable (k n) := by
    dsimp [k]
    fun_prop
  have hu (n : ℕ) (t : ℝ≥0) : t ≤ u n t ∧ (u n t : ℝ) < (t : ℝ) + ((2 : ℝ) ^ n)⁻¹ := by
    constructor
    · rw [← NNReal.coe_le_coe]
      change (t : ℝ) ≤ (k n t : ℝ) / (2 : ℝ) ^ n
      refine (le_div_iff₀ (by positivity)).2 ?_
      exact Nat.le_ceil _
    · change (k n t : ℝ) / (2 : ℝ) ^ n < (t : ℝ) + ((2 : ℝ) ^ n)⁻¹
      calc
        (k n t : ℝ) / (2 : ℝ) ^ n < ((t : ℝ) * (2 : ℝ) ^ n + 1) / (2 : ℝ) ^ n := by
          gcongr
          exact Nat.ceil_lt_add_one (by positivity)
        _ = (t : ℝ) + ((2 : ℝ) ^ n)⁻¹ := by field_simp
  have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num))
  have hu_lim (t : ℝ≥0) : Tendsto (fun n ↦ u n t) atTop (𝓝[Set.Ici t] t) := by
    have hreal : Tendsto (fun n ↦ (u n t : ℝ)) atTop (𝓝 (t : ℝ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hpow)
        (fun n ↦ (hu n t).1) (fun n ↦ (hu n t).2.le)
    exact tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp hreal,
      Eventually.of_forall fun n ↦ (hu n t).1⟩
  have hgu (n : ℕ) : Measurable (fun t ↦ g (u n t)) := by
    have hF : Measurable (fun m : ℕ ↦ g ((m : ℝ≥0) / (2 : ℝ≥0) ^ n)) :=
      measurable_of_countable _
    exact hF.comp (hk n)
  apply measurable_of_tendsto_metrizable hgu
  rw [tendsto_pi_nhds]
  intro t
  exact (hg t).tendsto.comp (hu_lim t)

/-- The space of continuous real functions vanishing at infinity is second countable. -/
theorem secondCountableTopology_zeroAtInfty : SecondCountableTopology C₀(S, ℝ) := by
  let : SecondCountableTopology (OnePoint S) :=
    Internal.Measure.secondCountableTopology_onePoint S
  exact isometry_toOnePoint.isEmbedding.secondCountableTopology

/-- Orbits of a Feller semigroup are strongly measurable as functions into the Banach space. -/
theorem stronglyMeasurable_semigroup (hT : IsFellerSemigroup T) (f : C₀(S, ℝ)) :
    StronglyMeasurable (fun t : ℝ≥0 ↦ T t f) := by
  let : SecondCountableTopology C₀(S, ℝ) := secondCountableTopology_zeroAtInfty
  let : SecondCountableTopology (OnePoint S) :=
    Internal.Measure.secondCountableTopology_onePoint S
  borelize C₀(S, ℝ)
  apply Measurable.stronglyMeasurable
  apply isometry_toOnePoint.isClosedEmbedding.measurableEmbedding.measurable_comp_iff.1
  rw [ContinuousMap.measurable_iff_eval]
  intro y
  induction y using OnePoint.rec with
  | infty =>
      simpa only [Function.comp_apply, ZeroAtInftyContinuousMap.toOnePoint_infty] using
        (measurable_const : Measurable (fun _ : ℝ≥0 ↦ (0 : ℝ)))
  | coe x =>
      exact measurable_of_rightContinuous fun t ↦ continuousWithinAt_semigroup hT f x t

/-- Lebesgue measure on the nonnegative half-line is σ-finite. -/
private local instance instSigmaFiniteLebesgueNNReal : SigmaFinite lebesgueNNReal :=
  Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- Integration over the nonnegative reals is integration over the corresponding real interval. -/
theorem integral_lebesgueNNReal_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    (∫ t : ℝ≥0, g t ∂lebesgueNNReal) = ∫ t in Set.Ici 0, g t := by
  change (∫ t : Set.Ici (0 : ℝ), g t ∂Measure.comap Subtype.val volume) = _
  exact integral_subtype_comap measurableSet_Ici g

/-- Integrability over the nonnegative reals is integrability over the corresponding real interval.
-/
theorem integrable_lebesgueNNReal_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} :
    Integrable (fun t : ℝ≥0 ↦ g t) lebesgueNNReal ↔ IntegrableOn g (Set.Ici 0) := by
  change Integrable (fun t : Set.Ici (0 : ℝ) ↦ g t) (Measure.comap Subtype.val volume) ↔ _
  exact (integrableOn_iff_comap_subtypeVal measurableSet_Ici).symm

/-- The exponential weight is integrable on the nonnegative half-line. -/
theorem integrable_exp_weight {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun t : ℝ≥0 ↦ Real.exp (-lam * t)) lebesgueNNReal := by
  rw [integrable_lebesgueNNReal_iff (g := fun t : ℝ ↦ Real.exp (-lam * t))]
  exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0)

/-- The integral of the exponential weight is the reciprocal rate. -/
theorem integral_exp_weight {lam : ℝ} (hlam : 0 < lam) :
    (∫ t : ℝ≥0, Real.exp (-lam * t) ∂lebesgueNNReal) = lam⁻¹ := by
  rw [integral_lebesgueNNReal_eq_setIntegral (g := fun t : ℝ ↦ Real.exp (-lam * t)),
    integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hlam)]
  simp

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- A Feller semigroup is norm-bounded on every vector. -/
theorem norm_semigroup_le (hT : IsFellerSemigroup T) (f : C₀(S, ℝ)) (t : ℝ≥0) :
    ‖T t f‖ ≤ ‖f‖ := by
  simpa using (T t).le_of_opNorm_le (hT.norm_le_one t) f

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- A semigroup contracts the absolute value at each point. -/
theorem abs_semigroup_apply_le (hT : IsFellerSemigroup T) (f : C₀(S, ℝ)) (t : ℝ≥0) (x : S) :
    |T t f x| ≤ ‖f‖ :=
  ((T t f).toBCF.norm_coe_le_norm x).trans (norm_semigroup_le hT f t)

/-- The exponentially weighted orbit is Bochner integrable in the Banach space. -/
theorem integrable_weighted_semigroup (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    (f : C₀(S, ℝ)) : Integrable (fun t : ℝ≥0 ↦ Real.exp (-lam * t) • T t f) lebesgueNNReal := by
  have hs := stronglyMeasurable_semigroup hT f
  refine (integrable_exp_weight hlam).const_mul ‖f‖ |>.mono' (by fun_prop) ?_
  filter_upwards with t
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-lam * (t : ℝ)) * ‖T t f‖ ≤ Real.exp (-lam * (t : ℝ)) * ‖f‖ :=
      mul_le_mul_of_nonneg_left (norm_semigroup_le hT f t) (Real.exp_pos _).le
    _ = ‖f‖ * Real.exp (-lam * (t : ℝ)) := mul_comm _ _

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- Every exponentially weighted scalar orbit is integrable. -/
theorem integrable_weighted_semigroup_apply (hT : IsFellerSemigroup T) {lam : ℝ}
    (hlam : 0 < lam) (f : C₀(S, ℝ)) (x : S) :
    Integrable (fun t : ℝ≥0 ↦ Real.exp (-lam * t) * T t f x) lebesgueNNReal := by
  have hs : StronglyMeasurable (fun t : ℝ≥0 ↦ T t f x) :=
    measurable_of_rightContinuous (fun t ↦ continuousWithinAt_semigroup hT f x t) |>.stronglyMeasurable
  refine (integrable_exp_weight hlam).const_mul ‖f‖ |>.mono' (by fun_prop) ?_
  filter_upwards with t
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-lam * (t : ℝ)) * |T t f x| ≤ Real.exp (-lam * (t : ℝ)) * ‖T t f‖ := by
      gcongr
      exact (T t f).toBCF.norm_coe_le_norm x
    _ ≤ Real.exp (-lam * (t : ℝ)) * ‖f‖ :=
      mul_le_mul_of_nonneg_left (norm_semigroup_le hT f t) (Real.exp_pos _).le
    _ = ‖f‖ * Real.exp (-lam * (t : ℝ)) := mul_comm _ _

/-- Evaluation at a point is a bounded linear functional on functions vanishing at infinity. -/
private noncomputable def evalZeroAtInfty (x : S) : C₀(S, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f : C₀(S, ℝ) ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by simpa using f.toBCF.norm_coe_le_norm x

/-- The resolvent integral defines a bounded linear operator on the Banach space. -/
private noncomputable def resolventIntegral (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) :
    C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ t : ℝ≥0, Real.exp (-lam * t) • T t f ∂lebesgueNNReal
      map_add' := fun f g ↦ by
        simp_rw [map_add, smul_add]
        exact integral_add (integrable_weighted_semigroup hT hlam f)
          (integrable_weighted_semigroup hT hlam g)
      map_smul' := fun c f ↦ by
        simp_rw [map_smul, smul_comm (Real.exp _) c]
        exact integral_smul c _ }
    lam⁻¹ fun f ↦ by
      calc
        ‖∫ t : ℝ≥0, Real.exp (-lam * t) • T t f ∂lebesgueNNReal‖ ≤
            ∫ t : ℝ≥0, ‖f‖ * Real.exp (-lam * t) ∂lebesgueNNReal := by
          apply norm_integral_le_of_norm_le ((integrable_exp_weight hlam).const_mul ‖f‖)
          filter_upwards with t
          simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul_of_nonneg_left (norm_semigroup_le hT f t) (Real.exp_pos _).le).trans_eq
            (mul_comm _ _)
        _ = lam⁻¹ * ‖f‖ := by rw [integral_const_mul, integral_exp_weight hlam, mul_comm]

/-- The value of the resolvent integral at a point is the corresponding scalar integral. -/
private lemma resolventIntegral_apply_eval (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    (f : C₀(S, ℝ)) (x : S) :
    resolventIntegral hT hlam f x = ∫ t : ℝ≥0, Real.exp (-lam * t) * T t f x ∂lebesgueNNReal := by
  change evalZeroAtInfty x (∫ t : ℝ≥0, Real.exp (-lam * t) • T t f ∂lebesgueNNReal) = _
  rw [← (evalZeroAtInfty x).integral_comp_comm (integrable_weighted_semigroup hT hlam f)]
  rfl

/-- The resolvent is the bounded linear operator defined by the Banach-valued integral. -/
private lemma fellerResolvent_eq_resolventIntegral (hT : IsFellerSemigroup T) {lam : ℝ}
    (hlam : 0 < lam) : fellerResolvent T lam = resolventIntegral hT hlam := by
  let R := resolventIntegral hT hlam
  have h : ∃ R : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), ∀ f x,
      R f x = ∫ t : ℝ≥0, Real.exp (-lam * t) * T t f x ∂lebesgueNNReal :=
    ⟨R, fun f x ↦ resolventIntegral_apply_eval hT hlam f x⟩
  rw [fellerResolvent, dite_eq_left h]
  ext f x
  exact (h.choose_spec f x).trans (resolventIntegral_apply_eval hT hlam f x).symm

/-- The semigroup commutes with its resolvent. -/
theorem semigroup_comp_resolvent (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    (s : ℝ≥0) : T s ∘L fellerResolvent T lam = fellerResolvent T lam ∘L T s := by
  apply ContinuousLinearMap.ext
  intro f
  change T s (fellerResolvent T lam f) = fellerResolvent T lam (T s f)
  rw [fellerResolvent_eq_resolventIntegral hT hlam]
  change T s (∫ t : ℝ≥0, Real.exp (-lam * t) • T t f ∂lebesgueNNReal) =
    ∫ t : ℝ≥0, Real.exp (-lam * t) • T t (T s f) ∂lebesgueNNReal
  rw [← (T s).integral_comp_comm (integrable_weighted_semigroup hT hlam f)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [map_smul]
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    ← hT.add, ← hT.add, add_comm]

/-- Translation of Lebesgue measure shifts an integral over an open half-line. -/
private lemma setIntegral_add_right_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (a d : ℝ) :
    (∫ x in Set.Ioi a, g (x + d)) = ∫ x in Set.Ioi (a + d), g x := by
  have he : MeasurableEmbedding (fun x : ℝ ↦ x + d) :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hpre : (fun x : ℝ ↦ x + d) ⁻¹' Set.Ioi (a + d) = Set.Ioi a := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [← hpre, ← he.setIntegral_map, map_add_right_eq_self]

/-- Translation changes a nonnegative half-line integral into an integral over a shifted real
interval. -/
theorem integral_add_lebesgueNNReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t : ℝ≥0) :
    (∫ s : ℝ≥0, g ((t : ℝ) + (s : ℝ)) ∂lebesgueNNReal) = ∫ u in Set.Ici (t : ℝ), g u := by
  rw [integral_lebesgueNNReal_eq_setIntegral (g := fun s : ℝ ↦ g ((t : ℝ) + s))]
  have h := setIntegral_add_right_Ioi g 0 (t : ℝ)
  simp only [zero_add] at h
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  simpa only [add_comm] using h

/-- An indicator integral on the nonnegative half-line is an interval integral. -/
theorem integral_indicator_Iic_lebesgueNNReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) (u : ℝ≥0) :
    (∫ t : ℝ≥0, (Set.Iic u).indicator (fun t : ℝ≥0 ↦ g t) t ∂lebesgueNNReal) =
      ∫ t in 0..(u : ℝ), g t := by
  have hfun : (fun t : ℝ≥0 ↦ (Set.Iic u).indicator (fun t : ℝ≥0 ↦ g t) t) =
      (fun t : ℝ≥0 ↦ (Set.Iic (u : ℝ)).indicator g (t : ℝ)) := by
    funext t
    simp only [Set.indicator_apply, Set.mem_Iic, NNReal.coe_le_coe]
  rw [hfun, integral_lebesgueNNReal_eq_setIntegral
      (g := fun t : ℝ ↦ (Set.Iic (u : ℝ)).indicator g t),
    integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm, Set.Ici_inter_Iic, intervalIntegral.integral_of_le u.coe_nonneg,
    integral_Icc_eq_integral_Ioc]

/-- The interval integral of an exponential with a nonzero rate. -/
theorem intervalIntegral_exp_mul {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    (∫ t in 0..u, Real.exp (c * t)) = (Real.exp (c * u) - 1) / c := by
  have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.exp (c * y) / c) (Real.exp (c * x)) x := by
    have h := ((Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id x).const_mul c)).div_const c
    convert h using 1
    · ext y
      rfl
    · field_simp
  rw [intervalIntegral.integral_deriv_eq_sub' _ (funext fun x ↦ (hderiv x).deriv)
    (fun x _ ↦ (hderiv x).differentiableAt) (by fun_prop)]
  simp only [mul_zero, Real.exp_zero]
  ring

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- The two-time exponentially weighted orbit is integrable for Fubini's theorem. -/
private lemma integrable_double_weighted_semigroup (hT : IsFellerSemigroup T) {lam nu : ℝ}
    (hlam : 0 < lam) (hnu : 0 < nu) (f : C₀(S, ℝ)) (x : S) :
    Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ Real.exp (-lam * p.1) * Real.exp (-nu * p.2) *
      T (p.1 + p.2) f x) (lebesgueNNReal.prod lebesgueNNReal) := by
  have hm : Measurable (fun t : ℝ≥0 ↦ T t f x) :=
    measurable_of_rightContinuous fun t ↦ continuousWithinAt_semigroup hT f x t
  have he (c : ℝ) : Measurable (fun t : ℝ≥0 ↦ Real.exp (c * t)) := by fun_prop
  have hF : StronglyMeasurable (fun p : ℝ≥0 × ℝ≥0 ↦ Real.exp (-lam * p.1) *
      Real.exp (-nu * p.2) * T (p.1 + p.2) f x) := by
    apply Measurable.stronglyMeasurable
    exact (((he _).comp measurable_fst).mul ((he _).comp measurable_snd)).mul
      (hm.comp (measurable_fst.add measurable_snd))
  have hdom : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ ‖f‖ *
      (Real.exp (-lam * p.1) * Real.exp (-nu * p.2))) (lebesgueNNReal.prod lebesgueNNReal) :=
    ((integrable_exp_weight hlam).mul_prod (integrable_exp_weight hnu)).const_mul ‖f‖
  refine hdom.mono' hF.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-lam * (p.1 : ℝ)) * Real.exp (-nu * (p.2 : ℝ)) * |T (p.1 + p.2) f x| ≤
        Real.exp (-lam * (p.1 : ℝ)) * Real.exp (-nu * (p.2 : ℝ)) * ‖f‖ := by
      gcongr
      exact abs_semigroup_apply_le hT f (p.1 + p.2) x
    _ = ‖f‖ * (Real.exp (-lam * (p.1 : ℝ)) * Real.exp (-nu * (p.2 : ℝ))) := by ring

/-- The composition of two resolvents is the two-time exponentially weighted orbit integral. -/
private lemma resolvent_comp_apply_eq_double (hT : IsFellerSemigroup T) {lam nu : ℝ}
    (hlam : 0 < lam) (hnu : 0 < nu) (f : C₀(S, ℝ)) (x : S) :
    (fellerResolvent T lam ∘L fellerResolvent T nu) f x =
      ∫ s : ℝ≥0, ∫ t : ℝ≥0, Real.exp (-lam * s) * Real.exp (-nu * t) * T (s + t) f x
        ∂lebesgueNNReal ∂lebesgueNNReal := by
  change fellerResolvent T lam (fellerResolvent T nu f) x = _
  have hlam_apply : fellerResolvent T lam (fellerResolvent T nu f) x =
      ∫ s : ℝ≥0, Real.exp (-lam * s) * T s (fellerResolvent T nu f) x ∂lebesgueNNReal := by
    rw [fellerResolvent_eq_resolventIntegral hT hlam]
    exact resolventIntegral_apply_eval hT hlam _ _
  rw [hlam_apply]
  have hnu_apply (g : C₀(S, ℝ)) (y : S) : fellerResolvent T nu g y =
      ∫ t : ℝ≥0, Real.exp (-nu * t) * T t g y ∂lebesgueNNReal := by
    rw [fellerResolvent_eq_resolventIntegral hT hnu]
    exact resolventIntegral_apply_eval hT hnu _ _
  have hcomm (s : ℝ≥0) : T s (fellerResolvent T nu f) = fellerResolvent T nu (T s f) := by
    simpa using congrArg (fun L : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) ↦ L f)
      (semigroup_comp_resolvent hT hnu s)
  simp_rw [hcomm]
  simp_rw [hnu_apply]
  simp_rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with t
  rw [← ContinuousLinearMap.comp_apply, ← hT.add, add_comm]
  ring

/-- Resolvents at positive rates commute. -/
private lemma resolvent_comp_comm (hT : IsFellerSemigroup T) {lam nu : ℝ}
    (hlam : 0 < lam) (hnu : 0 < nu) :
    fellerResolvent T lam ∘L fellerResolvent T nu = fellerResolvent T nu ∘L fellerResolvent T lam := by
  ext f x
  rw [resolvent_comp_apply_eq_double hT hlam hnu, resolvent_comp_apply_eq_double hT hnu hlam]
  rw [integral_integral_swap (integrable_double_weighted_semigroup hT hlam hnu f x)]
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with s
  rw [add_comm, mul_comm (Real.exp (-lam * (s : ℝ)))]

/-- The integral over the half-line `[t, ∞)` in `ℝ`, for `t ≥ 0`, as the integral of an indicator
over `ℝ≥0`. -/
theorem setIntegral_Ici_eq_indicator_lebesgueNNReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) (t : ℝ≥0) :
    (∫ u in Set.Ici (t : ℝ), g u) =
      ∫ u : ℝ≥0, (Set.Ici t).indicator (fun u : ℝ≥0 ↦ g u) u ∂lebesgueNNReal := by
  symm
  have hfun : (fun u : ℝ≥0 ↦ (Set.Ici t).indicator (fun u : ℝ≥0 ↦ g u) u) =
      (fun u : ℝ≥0 ↦ (Set.Ici (t : ℝ)).indicator g (u : ℝ)) := by
    funext u
    simp only [Set.indicator_apply, Set.mem_Ici, NNReal.coe_le_coe]
  rw [hfun, integral_lebesgueNNReal_eq_setIntegral
      (g := fun u : ℝ ↦ (Set.Ici (t : ℝ)).indicator g u),
    integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Set.Ici_subset_Ici.2 t.coe_nonneg)]

/-- The resolvent composition is an integral over the triangular region bounded by `t ≤ u`. -/
private lemma resolvent_comp_apply_eq_triangle (hT : IsFellerSemigroup T) {lam nu : ℝ}
    (hlam : 0 < lam) (hnu : 0 < nu) (f : C₀(S, ℝ)) (x : S) :
    (fellerResolvent T lam ∘L fellerResolvent T nu) f x =
      ∫ t : ℝ≥0, ∫ u : ℝ≥0, Real.exp ((lam - nu) * t) *
        (Set.Ici t).indicator (fun u : ℝ≥0 ↦ Real.exp (-lam * u) * T u f x) u
          ∂lebesgueNNReal ∂lebesgueNNReal := by
  rw [resolvent_comp_apply_eq_double hT hlam hnu]
  rw [integral_integral_swap (integrable_double_weighted_semigroup hT hlam hnu f x)]
  apply integral_congr_ae
  filter_upwards with t
  let g : ℝ → ℝ := fun u ↦ Real.exp (-lam * u) * T u.toNNReal f x
  calc
    (∫ s : ℝ≥0, Real.exp (-lam * s) * Real.exp (-nu * t) * T (s + t) f x ∂lebesgueNNReal) =
        Real.exp ((lam - nu) * t) * ∫ s : ℝ≥0, g ((t : ℝ) + (s : ℝ)) ∂lebesgueNNReal := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with s
      dsimp [g]
      simp only [← NNReal.coe_add, Real.toNNReal_coe]
      have he : Real.exp (-lam * (s : ℝ)) * Real.exp (-nu * (t : ℝ)) =
          Real.exp ((lam - nu) * (t : ℝ)) * Real.exp (-lam * ((t : ℝ) + (s : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [he, mul_assoc, add_comm s t, NNReal.coe_add]
    _ = Real.exp ((lam - nu) * t) * ∫ u in Set.Ici (t : ℝ), g u := by
      rw [integral_add_lebesgueNNReal]
    _ = Real.exp ((lam - nu) * t) *
        ∫ u : ℝ≥0, (Set.Ici t).indicator (fun u : ℝ≥0 ↦ g u) u ∂lebesgueNNReal := by
      rw [setIntegral_Ici_eq_indicator_lebesgueNNReal]
    _ = ∫ u : ℝ≥0, Real.exp ((lam - nu) * t) *
        (Set.Ici t).indicator (fun u : ℝ≥0 ↦ g u) u ∂lebesgueNNReal := by
      rw [← integral_const_mul]
    _ = ∫ u : ℝ≥0, Real.exp ((lam - nu) * t) *
        (Set.Ici t).indicator (fun u : ℝ≥0 ↦ Real.exp (-lam * u) * T u f x) u ∂lebesgueNNReal := by
      simp [g]

/-- The shifted exponential integral on the nonnegative half-line. -/
private lemma integral_exp_weight_Ici {lam : ℝ} (hlam : 0 < lam) (t : ℝ≥0) :
    (∫ u : ℝ≥0, (Set.Ici t).indicator (fun u : ℝ≥0 ↦ Real.exp (-lam * u)) u
      ∂lebesgueNNReal) = Real.exp (-lam * t) * lam⁻¹ := by
  rw [← setIntegral_Ici_eq_indicator_lebesgueNNReal (g := fun u : ℝ ↦ Real.exp (-lam * u)) t,
    integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam)]
  simp [div_eq_mul_inv]

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- The triangularly truncated two-time orbit is integrable. -/
private lemma integrable_triangle (hT : IsFellerSemigroup T) {lam nu : ℝ}
    (hlam : 0 < lam) (hnu : 0 < nu) (f : C₀(S, ℝ)) (x : S) :
    Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ Real.exp ((lam - nu) * p.1) *
      (Set.Ici p.1).indicator (fun u : ℝ≥0 ↦ Real.exp (-lam * u) * T u f x) p.2)
      (lebesgueNNReal.prod lebesgueNNReal) := by
  have hm : Measurable (fun u : ℝ≥0 ↦ Real.exp (-lam * u) * T u f x) := by
    have ht : Measurable (fun u : ℝ≥0 ↦ T u f x) :=
      measurable_of_rightContinuous fun u ↦ continuousWithinAt_semigroup hT f x u
    fun_prop
  have hset : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.2 ∈ Set.Ici p.1} :=
    measurableSet_le'
  have he (c : ℝ) : Measurable (fun t : ℝ≥0 ↦ Real.exp (c * t)) := by fun_prop
  have hF : StronglyMeasurable (fun p : ℝ≥0 × ℝ≥0 ↦ Real.exp ((lam - nu) * p.1) *
      (Set.Ici p.1).indicator (fun u : ℝ≥0 ↦ Real.exp (-lam * u) * T u f x) p.2) := by
    apply Measurable.stronglyMeasurable
    exact ((he _).comp measurable_fst).mul ((hm.comp measurable_snd).indicator hset)
  rw [integrable_prod_iff hF.aestronglyMeasurable]
  constructor
  · filter_upwards with t
    exact (integrable_weighted_semigroup_apply hT hlam f x).indicator measurableSet_Ici |>.const_mul _
  have hdom : Integrable (fun t : ℝ≥0 ↦ (‖f‖ * lam⁻¹) * Real.exp (-nu * t)) lebesgueNNReal :=
    (integrable_exp_weight hnu).const_mul (‖f‖ * lam⁻¹)
  refine hdom.mono' hF.norm.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun u ↦ norm_nonneg _)]
  have hint : Integrable (fun u : ℝ≥0 ↦
      (Set.Ici t).indicator (fun u : ℝ≥0 ↦ Real.exp (-lam * u) * |T u f x|) u) lebesgueNNReal := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using
      (integrable_weighted_semigroup_apply hT hlam f x).norm.indicator measurableSet_Ici
  have hmajor : Integrable (fun u : ℝ≥0 ↦ ‖f‖ *
      (Set.Ici t).indicator (fun u : ℝ≥0 ↦ Real.exp (-lam * u)) u) lebesgueNNReal :=
    ((integrable_exp_weight hlam).indicator measurableSet_Ici).const_mul ‖f‖
  calc
    (∫ u : ℝ≥0, ‖Real.exp ((lam - nu) * t) *
        (Set.Ici t).indicator (fun u : ℝ≥0 ↦ Real.exp (-lam * u) * T u f x) u‖ ∂lebesgueNNReal) =
        Real.exp ((lam - nu) * t) * ∫ u : ℝ≥0,
          (Set.Ici t).indicator (fun u : ℝ≥0 ↦ Real.exp (-lam * u) * |T u f x|) u
            ∂lebesgueNNReal := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      by_cases hu : u ∈ Set.Ici t <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp ((lam - nu) * t) * (‖f‖ * (Real.exp (-lam * t) * lam⁻¹)) := by
      gcongr
      calc
        (∫ u : ℝ≥0, (Set.Ici t).indicator (fun u : ℝ≥0 ↦ Real.exp (-lam * u) * |T u f x|) u
            ∂lebesgueNNReal) ≤ ∫ u : ℝ≥0, ‖f‖ *
            (Set.Ici t).indicator (fun u : ℝ≥0 ↦ Real.exp (-lam * u)) u ∂lebesgueNNReal := by
          apply integral_mono_ae hint hmajor
          filter_upwards with u
          by_cases hu : u ∈ Set.Ici t
          · simp only [Set.indicator_of_mem hu]
            calc
              Real.exp (-lam * (u : ℝ)) * |T u f x| ≤ Real.exp (-lam * (u : ℝ)) * ‖f‖ :=
                mul_le_mul_of_nonneg_left (abs_semigroup_apply_le hT f u x) (Real.exp_pos _).le
              _ = ‖f‖ * Real.exp (-lam * (u : ℝ)) := mul_comm _ _
          · simp [Set.indicator_of_notMem hu]
        _ = ‖f‖ * (Real.exp (-lam * t) * lam⁻¹) := by rw [integral_const_mul, integral_exp_weight_Ici hlam]
    _ = (‖f‖ * lam⁻¹) * Real.exp (-nu * t) := by
      calc
        Real.exp ((lam - nu) * (t : ℝ)) * (‖f‖ * (Real.exp (-lam * (t : ℝ)) * lam⁻¹)) =
            (‖f‖ * lam⁻¹) * (Real.exp ((lam - nu) * (t : ℝ)) * Real.exp (-lam * (t : ℝ))) := by ring
        _ = (‖f‖ * lam⁻¹) * Real.exp (-nu * (t : ℝ)) := by
          have he : Real.exp ((lam - nu) * (t : ℝ)) * Real.exp (-lam * (t : ℝ)) =
              Real.exp (-nu * (t : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [he]

/-- The scalar identity obtained by integrating an exponential over a finite interval. -/
private lemma exp_mul_sub_div {lam nu : ℝ} (h : lam - nu ≠ 0) (u z : ℝ) :
    (Real.exp ((lam - nu) * u) - 1) / (lam - nu) * (Real.exp (-lam * u) * z) =
      (Real.exp (-lam * u) * z - Real.exp (-nu * u) * z) / (nu - lam) := by
  have h' : nu - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h))
  have he : Real.exp (lam * u - nu * u) * Real.exp (-(lam * u)) = Real.exp (-(nu * u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [div_mul_eq_mul_div, div_eq_div_iff h h']
  ring_nf
  linear_combination - (lam - nu) * z * he

/-- Evaluation of the triangular integral gives the pointwise resolvent equation. -/
private lemma integral_triangle_eq_sub_div (hT : IsFellerSemigroup T) {lam nu : ℝ}
    (hlam : 0 < lam) (hnu : 0 < nu) (hne : lam ≠ nu) (f : C₀(S, ℝ)) (x : S) :
    (∫ t : ℝ≥0, ∫ u : ℝ≥0, Real.exp ((lam - nu) * t) *
      (Set.Ici t).indicator (fun u : ℝ≥0 ↦ Real.exp (-lam * u) * T u f x) u
        ∂lebesgueNNReal ∂lebesgueNNReal) =
      (fellerResolvent T lam f x - fellerResolvent T nu f x) / (nu - lam) := by
  have hsub : lam - nu ≠ 0 := sub_ne_zero.mpr hne
  rw [integral_integral_swap (integrable_triangle hT hlam hnu f x)]
  calc
    (∫ u : ℝ≥0, ∫ t : ℝ≥0, Real.exp ((lam - nu) * t) *
        (Set.Ici t).indicator (fun u : ℝ≥0 ↦ Real.exp (-lam * u) * T u f x) u
          ∂lebesgueNNReal ∂lebesgueNNReal) =
        ∫ u : ℝ≥0, (Real.exp (-lam * u) * T u f x - Real.exp (-nu * u) * T u f x) /
          (nu - lam) ∂lebesgueNNReal := by
      apply integral_congr_ae
      filter_upwards with u
      calc
        (∫ t : ℝ≥0, Real.exp ((lam - nu) * t) *
            (Set.Ici t).indicator (fun u : ℝ≥0 ↦ Real.exp (-lam * u) * T u f x) u
              ∂lebesgueNNReal) =
            ∫ t : ℝ≥0, (Set.Iic u).indicator (fun t : ℝ≥0 ↦ Real.exp ((lam - nu) * t)) t *
              (Real.exp (-lam * u) * T u f x) ∂lebesgueNNReal := by
          apply integral_congr_ae
          filter_upwards with t
          by_cases ht : t ≤ u <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, ht]
        _ = (∫ t in 0..(u : ℝ), Real.exp ((lam - nu) * t)) *
              (Real.exp (-lam * u) * T u f x) := by
          rw [integral_mul_const, integral_indicator_Iic_lebesgueNNReal
            (g := fun t : ℝ ↦ Real.exp ((lam - nu) * t)) u]
        _ = (Real.exp ((lam - nu) * u) - 1) / (lam - nu) *
              (Real.exp (-lam * u) * T u f x) := by
          rw [intervalIntegral_exp_mul hsub]
        _ = (Real.exp (-lam * u) * T u f x - Real.exp (-nu * u) * T u f x) / (nu - lam) :=
          exp_mul_sub_div hsub _ _
    _ = (∫ u : ℝ≥0, Real.exp (-lam * u) * T u f x - Real.exp (-nu * u) * T u f x
          ∂lebesgueNNReal) / (nu - lam) := by rw [integral_div]
    _ = ((∫ u : ℝ≥0, Real.exp (-lam * u) * T u f x ∂lebesgueNNReal) -
          (∫ u : ℝ≥0, Real.exp (-nu * u) * T u f x ∂lebesgueNNReal)) / (nu - lam) := by
      rw [integral_sub (integrable_weighted_semigroup_apply hT hlam f x)
        (integrable_weighted_semigroup_apply hT hnu f x)]
    _ = (fellerResolvent T lam f x - fellerResolvent T nu f x) / (nu - lam) := by
      rw [fellerResolvent_eq_resolventIntegral hT hlam, fellerResolvent_eq_resolventIntegral hT hnu,
        resolventIntegral_apply_eval, resolventIntegral_apply_eval]

/-- The resolvent equation in operator form. -/
private lemma resolvent_sub (hT : IsFellerSemigroup T) {lam nu : ℝ} (hlam : 0 < lam)
    (hnu : 0 < nu) : fellerResolvent T lam - fellerResolvent T nu =
      (nu - lam) • (fellerResolvent T lam ∘L fellerResolvent T nu) := by
  by_cases hne : lam = nu
  · subst nu
    simp
  · ext f x
    change fellerResolvent T lam f x - fellerResolvent T nu f x =
      (nu - lam) * (fellerResolvent T lam ∘L fellerResolvent T nu) f x
    rw [resolvent_comp_apply_eq_triangle hT hlam hnu, integral_triangle_eq_sub_div hT hlam hnu hne]
    have h : nu - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    field_simp

end Kallenberg.Internal.Feller

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- [kallenberg2021], before Theorem 17.4: a Feller resolvent is given pointwise by its
exponentially weighted orbit integral. -/
theorem fellerResolvent_apply (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) (f : C₀(S, ℝ)) (x : S) :
    (∀ t, ContinuousWithinAt (fun s ↦ T s f x) (Set.Ici t) t) ∧
      Integrable (fun t : ℝ≥0 ↦ Real.exp (-lam * t) * T t f x) lebesgueNNReal ∧
      fellerResolvent T lam f x = ∫ t : ℝ≥0, Real.exp (-lam * t) * T t f x ∂lebesgueNNReal := by
  refine ⟨Internal.Feller.continuousWithinAt_semigroup hT f x,
    Internal.Feller.integrable_weighted_semigroup_apply hT hlam f x, ?_⟩
  rw [Internal.Feller.fellerResolvent_eq_resolventIntegral hT hlam]
  exact Internal.Feller.resolventIntegral_apply_eval hT hlam f x

/-- [kallenberg2021], before Theorem 17.4: a Feller resolvent is the exponentially weighted orbit
integral in the Banach space. -/
theorem fellerResolvent_eq_integral (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) (f : C₀(S, ℝ)) :
    Integrable (fun t : ℝ≥0 ↦ Real.exp (-lam * t) • T t f) lebesgueNNReal ∧
      fellerResolvent T lam f = ∫ t : ℝ≥0, Real.exp (-lam * t) • T t f ∂lebesgueNNReal := by
  refine ⟨Internal.Feller.integrable_weighted_semigroup hT hlam f, ?_⟩
  rw [Internal.Feller.fellerResolvent_eq_resolventIntegral hT hlam]
  rfl

/-- [kallenberg2021], formula (2) of Chapter 17: the resolvent equation and commutation with the
semigroup. -/
theorem fellerResolvent_sub (hT : IsFellerSemigroup T) {lam nu : ℝ} (hlam : 0 < lam) (hnu : 0 < nu) :
    fellerResolvent T lam - fellerResolvent T nu = (nu - lam) • (fellerResolvent T lam ∘L fellerResolvent T nu) ∧
      fellerResolvent T lam ∘L fellerResolvent T nu = fellerResolvent T nu ∘L fellerResolvent T lam ∧
      ∀ t, T t ∘L fellerResolvent T lam = fellerResolvent T lam ∘L T t := by
  exact ⟨Internal.Feller.resolvent_sub hT hlam hnu, Internal.Feller.resolvent_comp_comm hT hlam hnu,
    fun t ↦ Internal.Feller.semigroup_comp_resolvent hT hlam t⟩

end Kallenberg.Internal.Feller
