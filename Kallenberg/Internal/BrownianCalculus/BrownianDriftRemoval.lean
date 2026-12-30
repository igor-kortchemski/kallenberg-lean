/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.IntegralCovariation
public import Kallenberg.Internal.BrownianCalculus.MonotoneLimit
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.GirsanovBrownianMotion
public import Kallenberg.Internal.BrownianCalculus.IsotropicMartingales
public import Kallenberg.Internal.BrownianCalculus.NovikovCondition
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Auxiliary results: removal of the drift of a Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Novikov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-! ### Lebesgue measure on `[0, ∞)` and the path `t ↦ t` -/

/-- Lebesgue measure on `[0, ∞)` is sigma-finite. -/
local instance brownianDriftSigmaFiniteLebesgueNNReal : SigmaFinite lebesgueNNReal :=
  Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-! ### Integrals over `(0, t]` of progressive processes -/

/-- The squared norm of a vector is the `ENNReal` of the squared real norm. -/
private lemma enorm_sq_eq_ofReal_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    (x : E) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x)]

/-- The function `x ↦ x` is bounded by `halfExp x` for `x ∈ [0, ∞]`. -/
private lemma self_le_halfExp (x : ℝ≥0∞) : x ≤ halfExp x := by
  by_cases hx : x = ∞
  · simp [hx, halfExp_top_and_halfExp_coe.1]
  · obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 hx
    calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (Real.exp ((r : ℝ) / 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h := Real.two_mul_le_exp (x := (r : ℝ) / 2)
        linarith
      _ = halfExp (r : ℝ≥0∞) := (halfExp_top_and_halfExp_coe.2 r).symm

/-- A coordinate of a strongly progressive Euclidean process is strongly progressive. -/
private lemma isStronglyProgressive_coord {d : ℕ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hV : IsStronglyProgressive 𝓕 V) (i : Fin d) :
    IsStronglyProgressive 𝓕 (fun t ω => V t ω i) := fun t =>
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable (hV t)

/-- The squared norm of a strongly progressive Euclidean process is strongly progressive. -/
private lemma isStronglyProgressive_norm_sq {d : ℕ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hV : IsStronglyProgressive 𝓕 V) :
    IsStronglyProgressive 𝓕 (fun t ω => ‖V t ω‖ ^ 2) := fun t =>
  (continuous_norm.pow 2).comp_stronglyMeasurable (hV t)

/-- Time sections of a strongly progressive Euclidean process are measurable. -/
private lemma measurable_section_euclidean_of_isStronglyProgressive {d : ℕ}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hV : IsStronglyProgressive 𝓕 V) (ω : Ω) :
    Measurable fun s : ℝ≥0 => V s ω := by
  have hcoord : ∀ i : Fin d, Measurable fun s : ℝ≥0 => V s ω i := fun i =>
    measurable_section_of_isStronglyProgressive (isStronglyProgressive_coord hV i) ω
  exact (WithLp.measurable_toLp (p := 2) (Fin d → ℝ)).comp (measurable_pi_iff.mpr hcoord)

/-- The Bochner integral over `(0, t]` of a strongly progressive process is strongly measurable with
respect to the σ-field at time `t`. -/
private lemma stronglyMeasurable_integral_Ioc_of_isStronglyProgressive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : ℝ≥0 → Ω → E} (hV : IsStronglyProgressive 𝓕 V) (t : ℝ≥0) :
    StronglyMeasurable[𝓕 t] (fun ω => ∫ s in Set.Ioc 0 t, V s ω ∂lebesgueNNReal) := by
  let _ : MeasurableSpace Ω := 𝓕 t
  let φ : Ω × ℝ≥0 → Set.Iic t × Ω := fun p =>
    (⟨min p.2 t, show min p.2 t ∈ Set.Iic t from min_le_right p.2 t⟩, p.1)
  have hφ : Measurable φ := by
    refine Measurable.prodMk ?_ measurable_fst
    have hminm : Measurable fun p : Ω × ℝ≥0 => min p.2 t :=
      (measurable_id.min measurable_const).comp measurable_snd
    exact Measurable.subtype_mk hminm (h := fun p => show min p.2 t ∈ Set.Iic t from min_le_right p.2 t)
  have hbase : StronglyMeasurable (fun p : Ω × ℝ≥0 => V (min p.2 t) p.1) :=
    (hV t).comp_measurable hφ
  let S : Set (Ω × ℝ≥0) := {p | p.2 ∈ Set.Ioc 0 t}
  have hS : MeasurableSet S := measurableSet_Ioc.preimage measurable_snd
  have hind : StronglyMeasurable (fun p : Ω × ℝ≥0 => (Set.Ioc 0 t).indicator (fun s => V s p.1) p.2) := by
    have hEq : (fun p : Ω × ℝ≥0 => (Set.Ioc 0 t).indicator (fun s => V s p.1) p.2) =
        S.indicator (fun p => V (min p.2 t) p.1) := by
      funext p
      by_cases hp : p.2 ∈ Set.Ioc 0 t
      · have hmin : min p.2 t = p.2 := min_eq_left hp.2
        rw [Set.indicator_of_mem (show p ∈ S from hp), Set.indicator_of_mem hp, hmin]
      · rw [Set.indicator_of_notMem (show p ∉ S from hp), Set.indicator_of_notMem hp]
    rw [hEq]
    exact hbase.indicator hS
  have hInt := hind.integral_prod_right' (ν := lebesgueNNReal)
  have hfun : (fun ω => ∫ s, (Set.Ioc 0 t).indicator (fun s => V s ω) s ∂lebesgueNNReal) =
      (fun ω => ∫ s in Set.Ioc 0 t, V s ω ∂lebesgueNNReal) := by
    funext ω
    rw [integral_indicator measurableSet_Ioc]
  simpa only [hfun] using hInt

/-- Finite total energy gives an integrable squared norm process. -/
private lemma integrable_norm_sq_of_lintegral_lt_top {d : ℕ}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hV : IsStronglyProgressive 𝓕 V) {ω : Ω}
    (hq : ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) :
    Integrable (fun s => ‖V s ω‖ ^ 2) lebesgueNNReal := by
  have hsec : Measurable fun s : ℝ≥0 => V s ω :=
    measurable_section_euclidean_of_isStronglyProgressive hV ω
  have hmeas : Measurable fun s : ℝ≥0 => ‖V s ω‖ ^ 2 :=
    (continuous_norm.pow 2).measurable.comp hsec
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun s => sq_nonneg _)]
  simpa only [enorm_sq_eq_ofReal_norm_sq] using hq

/-- Finite total energy gives integrable coordinates on every finite interval. -/
private lemma integrableOn_coord_of_lintegral_lt_top {d : ℕ}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hV : IsStronglyProgressive 𝓕 V) {ω : Ω} {t : ℝ≥0}
    (hq : ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) (i : Fin d) :
    IntegrableOn (fun s => V s ω i) (Set.Ioc 0 t) lebesgueNNReal := by
  let μ : Measure ℝ≥0 := lebesgueNNReal.restrict (Set.Ioc 0 t)
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by simp [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0])
  have hInt : Integrable (fun s => ‖V s ω‖ ^ 2) μ :=
    (integrable_norm_sq_of_lintegral_lt_top hV hq).integrableOn
  have hnorm : Integrable (fun s => ‖V s ω‖) μ := by
    have hsum : Integrable (fun s => (1 : ℝ) + ‖V s ω‖ ^ 2) μ := (integrable_const 1).add hInt
    refine hsum.mono' ?_ (.of_forall fun s => ?_)
    · exact (((continuous_norm.measurable.comp
        (measurable_section_euclidean_of_isStronglyProgressive hV ω))).aestronglyMeasurable)
    · change ‖‖V s ω‖‖ ≤ (1 : ℝ) + ‖V s ω‖ ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      nlinarith [norm_nonneg (V s ω), sq_nonneg (‖V s ω‖ - 1 / 2)]
  have hcoord_meas : AEStronglyMeasurable (fun s => V s ω i) μ :=
    (measurable_section_of_isStronglyProgressive (isStronglyProgressive_coord hV i) ω).aestronglyMeasurable
  exact hnorm.mono hcoord_meas (.of_forall fun s => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      PiLp.norm_apply_le (V s ω) i)

/-- Integrating a continuous function times an integrable function over `(0, t]` preserves
integrability. -/
private lemma integrableOn_mul_continuous_of_integrableOn {f g : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal) (hg : Continuous g) :
    IntegrableOn (fun s => g s * f s) (Set.Ioc 0 t) lebesgueNNReal := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 t) (f := g) hg.continuousOn
  have hbdd : ∀ᵐ s ∂(lebesgueNNReal.restrict (Set.Ioc 0 t)), ‖g s‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun s hs => hC s ⟨bot_le, hs.2⟩
  have hgmeas : AEStronglyMeasurable g (lebesgueNNReal.restrict (Set.Ioc 0 t)) := hg.aestronglyMeasurable
  exact (hf.mul_bdd hgmeas hbdd).congr (Eventually.of_forall fun s => by ring)

/-- The integral of the squared norm is the sum of the integrals of the squared coordinates. -/
private lemma sum_integral_coord_sq_eq_norm_sq {d : ℕ}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hV : IsStronglyProgressive 𝓕 V) {ω : Ω} {t : ℝ≥0}
    (hq : ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) :
    ∑ i : Fin d, ∫ s in Set.Ioc 0 t, (V s ω i) ^ 2 ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal := by
  have hIntNorm : IntegrableOn (fun s => ‖V s ω‖ ^ 2) (Set.Ioc 0 t) lebesgueNNReal :=
    (integrable_norm_sq_of_lintegral_lt_top hV hq).integrableOn
  have hsec : Measurable fun s : ℝ≥0 => V s ω :=
    measurable_section_euclidean_of_isStronglyProgressive hV ω
  have hIntCoord (i : Fin d) : IntegrableOn (fun s => (V s ω i) ^ 2) (Set.Ioc 0 t) lebesgueNNReal := by
    have hmeas : AEStronglyMeasurable (fun s => (V s ω i) ^ 2)
        (lebesgueNNReal.restrict (Set.Ioc 0 t)) :=
      ((measurable_section_of_isStronglyProgressive (isStronglyProgressive_coord hV i) ω).pow_const 2).aestronglyMeasurable
    refine hIntNorm.mono' hmeas (.of_forall fun s => ?_)
    change ‖(V s ω i) ^ 2‖ ≤ ‖V s ω‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : ‖V s ω i‖ ≤ ‖V s ω‖ := PiLp.norm_apply_le (V s ω) i
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [← integral_finsetSum Finset.univ (fun i _ => hIntCoord i)]
  refine integral_congr_ae (.of_forall fun s => ?_)
  exact (EuclideanSpace.real_norm_sq_eq (V s ω)).symm

/-! ### Proportionality to the identity path and continuity of the truncated integral -/

/-- A function integrable for `lebesgueNNReal` is integrable after extension by zero. -/
private lemma integrable_extendNNReal_of_integrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ≥0 → E} (hf : Integrable f lebesgueNNReal) :
    Integrable (extendNNReal f) volume := by
  have hmeasEmb : MeasurableEmbedding NNReal.toReal :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hIci : IntegrableOn (extendNNReal f) (Set.Ici (0:ℝ)) volume := by
    rw [hmeasEmb.integrableOn_iff_comap (s := Set.Ici (0:ℝ))
      (by intro x hx; exact ⟨⟨x, hx⟩, rfl⟩)]
    rw [show (NNReal.toReal ⁻¹' Set.Ici (0:ℝ)) = Set.univ by ext x; simp]
    have hcomp : (extendNNReal f) ∘ NNReal.toReal = f := by
      funext x
      exact extendNNReal_coe f x
    rw [hcomp, IntegrableOn, Measure.restrict_univ]
    simpa only [lebesgueNNReal] using hf
  have hsupp : Function.support (extendNNReal f) ⊆ Set.Ici (0:ℝ) := by
    intro x hx
    simp only [Function.mem_support] at hx
    by_contra h
    apply hx
    have h0 : ¬ (0 ≤ x) := h
    simp [extendNNReal, h0]
  exact (integrableOn_iff_integrable_of_support_subset (μ := volume) hsupp).mp hIci

/-- The truncated integral of a function integrable for Lebesgue measure on `[0, ∞)` is continuous.
-/
private lemma continuous_setIntegral_Ioc_of_integrable {f : ℝ≥0 → ℝ}
    (hf : Integrable f lebesgueNNReal) :
    Continuous fun t : ℝ≥0 => ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal := by
  have hfext : Integrable (extendNNReal f) volume := integrable_extendNNReal_of_integrable hf
  have hInt : ∀ a b : ℝ, IntervalIntegrable (extendNNReal f) volume a b := fun a b =>
    hfext.intervalIntegrable (a := a) (b := b)
  have hcont : Continuous fun r : ℝ => ∫ x in (0:ℝ)..r, extendNNReal f x ∂volume :=
    intervalIntegral.continuous_primitive hInt 0
  have hEq : (fun t : ℝ≥0 => ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal) =
      (fun r : ℝ => ∫ x in (0:ℝ)..r, extendNNReal f x ∂volume) ∘ NNReal.toReal := by
    funext t
    rw [Function.comp_apply, setIntegral_Ioc_eq_integral_extendNNReal f t,
      intervalIntegral.integral_of_le (show (0:ℝ) ≤ (t:ℝ) from t.2)]
  rw [hEq]
  exact hcont.comp continuous_subtype_val

/-- The squared norm integral is adapted. -/
private lemma stronglyAdapted_integral_norm_sq {d : ℕ}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hV : IsStronglyProgressive 𝓕 V) :
    StronglyAdapted 𝓕 (fun t ω => ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal) :=
  fun t => stronglyMeasurable_integral_Ioc_of_isStronglyProgressive (isStronglyProgressive_norm_sq hV) t

/-- The squared norm integral is continuous on finite-energy paths. -/
private lemma continuous_integral_norm_sq {d : ℕ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hV : IsStronglyProgressive 𝓕 V) {ω : Ω} (hq : ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) :
    Continuous fun t : ℝ≥0 => ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal :=
  continuous_setIntegral_Ioc_of_integrable (integrable_norm_sq_of_lintegral_lt_top hV hq)

/-- The squared norm integral is nondecreasing on finite-energy paths. -/
private lemma monotone_integral_norm_sq {d : ℕ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hV : IsStronglyProgressive 𝓕 V) {ω : Ω} (hq : ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) :
    Monotone fun t : ℝ≥0 => ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal := by
  have hInt : Integrable (fun s => ‖V s ω‖ ^ 2) lebesgueNNReal :=
    integrable_norm_sq_of_lintegral_lt_top hV hq
  intro s t hst
  refine setIntegral_mono_set hInt.integrableOn (.of_forall fun s => sq_nonneg _) ?_
  exact .of_forall fun x hx => ⟨hx.1, hx.2.trans hst⟩

/-- The `ENNReal` of the truncated squared norm integral is its lower integral. -/
private lemma ofReal_integral_norm_sq_Ioc_eq {d : ℕ}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hV : IsStronglyProgressive 𝓕 V) {ω : Ω}
    (hq : ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) (t : ℝ≥0) :
    ENNReal.ofReal (∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal) =
      ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal := by
  have hInt : Integrable (fun s => ‖V s ω‖ ^ 2) lebesgueNNReal :=
    integrable_norm_sq_of_lintegral_lt_top hV hq
  rw [ofReal_integral_eq_lintegral_ofReal hInt.integrableOn
    (ae_restrict_of_ae (Eventually.of_forall fun s => sq_nonneg _))]
  refine setLIntegral_congr_fun measurableSet_Ioc (fun s _ => ?_)
  exact (enorm_sq_eq_ofReal_norm_sq (V s ω)).symm

/-- The terminal value of the squared norm integral is the total lower integral of the squared norm.
-/
private lemma terminalValue_integral_norm_sq {d : ℕ}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hV : IsStronglyProgressive 𝓕 V) {ω : Ω}
    (hq : ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) :
    terminalValue (fun t ω => ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal) ω =
      ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal := by
  have hsec : Measurable fun s : ℝ≥0 => ‖V s ω‖ ^ 2 :=
    (continuous_norm.pow 2).measurable.comp (measurable_section_euclidean_of_isStronglyProgressive hV ω)
  have hterm : terminalValue (fun t ω => ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal) ω =
      ⨆ t : ℝ≥0, ENNReal.ofReal (∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal) := rfl
  rw [hterm]
  have h := iSup_ofReal_setIntegral_Ioc_eq (f := fun s => ‖V s ω‖ ^ 2) hsec
    (fun s => sq_nonneg _) (by simpa only [enorm_sq_eq_ofReal_norm_sq] using hq)
  simp_rw [ofReal_integral_norm_sq_Ioc_eq hV hq] at h ⊢
  simpa only [enorm_sq_eq_ofReal_norm_sq] using h

/-! ### Covariations of exponential martingales -/

variable [𝓕.IsRightContinuous]

/-- If `E = exp (M - [M] / 2)` and `C = [M, N]`, then `[E, N] = E · C`. -/
private lemma isCovariation_realExponential_of_isCovariation
    (h𝓕 : 𝓕.IsCompleteFor P) {M R N C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hR : IsCovariation 𝓕 P M M R)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hMN : IsCovariation 𝓕 P M N C) :
    IsCovariation 𝓕 P (realExponential M R) N
      (finiteVariationIntegral (realExponential M R) C) := by
  classical
  let E : ℝ≥0 → Ω → ℝ := realExponential M R
  have hEclm : IsContinuousLocalMartingale 𝓕 P E := isContinuousLocalMartingale_realExponential h𝓕 hM hR
  obtain ⟨I, hI, hEind⟩ := exists_isSemimartingaleIntegral_realExponential h𝓕 hM hR
  obtain ⟨hIclm, hI0⟩ := isContinuousLocalMartingale_of_isSemimartingaleIntegral h𝓕 hM hI
  obtain ⟨M', A', V', I', hdec', hI', hVA', hVV', hJind⟩ := hI
  have hMdec : IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ => (0 : ℝ)) :=
    isContinuousSemimartingaleDecomposition_self hM
  obtain ⟨hMM', h0A'⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hMdec hdec'
  have hI'M : IsStochasticIntegral 𝓕 P M V' I' :=
    isStochasticIntegral_congr h𝓕 hI' hMM'.symm (Indistinguishable.refl P I')
  have hIcov : IsCovariation 𝓕 P I' N (finiteVariationIntegral V' C) :=
    hI'M.isCovariation N C hN hMN
  have hμ_eq : ∀ᵐ ω ∂P, integratorMeasure 𝓕 P M' A' ω =
      pathMeasure (fun t => covariation 𝓕 P M' M' t ω) := by
    filter_upwards [h0A'] with ω hω
    simp only [integratorMeasure]
    have hvar : pathVariationMeasure (fun t => A' t ω) = 0 := by
      have hfun : (fun t => A' t ω) = fun _ => (0 : ℝ) := funext fun t => (hω t).symm
      rw [hfun, pathVariationMeasure_const 0]
    rw [hvar, add_zero]
  have hVV'_path : ∀ᵐ ω ∂P,
      ∀ᵐ s ∂pathMeasure (fun t => covariation 𝓕 P M' M' t ω), E s ω = V' s ω := by
    filter_upwards [hVV', hμ_eq] with ω h1 h2
    have h1' : ∀ᵐ s ∂integratorMeasure 𝓕 P M' A' ω, E s ω = V' s ω := h1
    rwa [h2] at h1'
  have hK' : IsCovariation 𝓕 P M' M' R :=
    IsCovariation.congr h𝓕 hR hMM' hMM' (Indistinguishable.refl P R)
  have hCovR : Indistinguishable P (covariation 𝓕 P M' M') R :=
    isCovariation_unique h𝓕 hI'.integrator hI'.integrator
      ((isCovariation_covariation h𝓕 hI'.integrator hI'.integrator).1) hK'
  have hRpath_eq : ∀ᵐ ω ∂P,
      pathMeasure (fun t => covariation 𝓕 P M' M' t ω) = pathMeasure (fun t => R t ω) :=
    (pathMeasure_congr_of_indistinguishable hCovR).1
  have hVV'_R : ∀ᵐ ω ∂P, ∀ᵐ s ∂pathMeasure (fun t => R t ω), E s ω = V' s ω := by
    filter_upwards [hVV'_path, hRpath_eq] with ω h1 h2
    rwa [h2] at h1
  have hNN : IsCovariation 𝓕 P N N (covariation 𝓕 P N N) :=
    (isCovariation_covariation h𝓕 hN hN).1
  have hAC : ∀ᵐ ω ∂P, pathVariationMeasure (fun t => C t ω) ≪ pathMeasure (fun t => R t ω) :=
    ae_absolutelyContinuous_covariation h𝓕 hM hN hMN hR hNN
  have hFVeq : Indistinguishable P (finiteVariationIntegral V' C) (finiteVariationIntegral E C) := by
    filter_upwards [hVV'_R, hAC, hMN.hasLocallyFiniteVariation, hMN.continuous] with
      ω hVR hACω hCvarω hCcontω t
    have hCrc : IsRightContinuous fun s => C s ω := hCcontω.isRightContinuous
    have hEqμ : (fun s : ℝ≥0 => V' s ω) =ᵐ[(pathVariationMeasure (fun s => C s ω)).restrict (Set.Ioc 0 t)]
        (fun s : ℝ≥0 => E s ω) :=
      ae_restrict_of_ae (hACω.ae_eq hVR).symm
    simpa only [finiteVariationIntegral] using pathIntegral_congr_ae hCvarω hCrc hEqμ
  have hIcovE : IsCovariation 𝓕 P I' N (finiteVariationIntegral E C) :=
    IsCovariation.congr h𝓕 hIcov (Indistinguishable.refl P I') (Indistinguishable.refl P N) hFVeq
  have hFV0 : Indistinguishable P (fun t ω => finiteVariationIntegral V' A' t ω) (fun _ _ => 0) := by
    filter_upwards [h0A'] with ω hω t
    simp only [finiteVariationIntegral]
    have hfun : (fun s => A' s ω) = fun _ => 0 := funext fun s => (hω s).symm
    rw [hfun]
    exact finiteVariationIntegral_zero_right V' t ω
  have hII' : Indistinguishable P I I' := by
    filter_upwards [hJind, hFV0] with ω h1 h2 t
    rw [h1 t, h2 t, add_zero]
  have hI_N : IsCovariation 𝓕 P I N (finiteVariationIntegral E C) :=
    IsCovariation.congr h𝓕 hIcovE hII'.symm (Indistinguishable.refl P N) (Indistinguishable.refl P _)
  have hEsubI : Indistinguishable P (fun t ω => E t ω - E 0 ω) I := by
    filter_upwards [hEind, hR.zero] with ω hEω hR0ω t
    have hE0 : E 0 ω = Real.exp (M 0 ω) := by
      simp [E, realExponential, hR0ω]
    have hEt : E t ω = Real.exp (M 0 ω) + I t ω := hEω t
    rw [hE0, hEt]
    ring
  have hsubcov : IsCovariation 𝓕 P (fun t ω => E t ω - E 0 ω) N (finiteVariationIntegral E C) :=
    IsCovariation.congr h𝓕 hI_N hEsubI.symm (Indistinguishable.refl P N) (Indistinguishable.refl P _)
  exact (isCovariation_sub_initial_iff h𝓕 hEclm hN).1.mpr hsubcov

/-- The integral `V^i · B^i` is a martingale integrand of finite total energy. -/
private lemma isMartingaleIntegrand_coord_of_lintegral_lt_top
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {B V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec 𝓕 P B) (hV : IsStronglyProgressive 𝓕 V)
    (hq : ∀ᵐ ω ∂P, ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) (i : Fin d) :
    IsMartingaleIntegrand 𝓕 P (fun t ω => B t ω i) (fun t ω => V t ω i) := by
  have hiso := (isIsotropicWithRate_brownian h𝓕).1 d B hB
  have hBi_clm : IsContinuousLocalMartingale 𝓕 P (fun t ω => B t ω i) :=
    (isContinuousLocalMartingale_euclidean_iff h𝓕).1 hiso.isContinuousLocalMartingale i
  have hcov := (isCovariation_covariation h𝓕 hBi_clm hBi_clm).2 _ (hiso.isCovariation_self i)
  refine ⟨isStronglyProgressive_coord hV i, ?_⟩
  filter_upwards [hq, hcov] with ω hqω hcovω t
  have hpath : (fun s => covariation 𝓕 P (fun t ω => B t ω i) (fun t ω => B t ω i) s ω) =
      fun s : ℝ≥0 => (s : ℝ) := by
    funext s
    rw [← hcovω s]
  rw [increasingIntegral, hpath, pathMeasure_coe_eq_lebesgueNNReal]
  refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (lt_of_le_of_lt (lintegral_mono fun s => ?_) hqω)
  exact pow_le_pow_left₀ zero_le (PiLp.enorm_apply_le (V s ω) i) 2

/-- The covariation of the sum of stochastic integrals `J^i` with a Brownian coordinate `B^k`. -/
private lemma isCovariation_sum_with_brownian_coord
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {B V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec 𝓕 P B)
    {J : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ i, IsStochasticIntegral 𝓕 P (fun t ω => B t ω i) (fun t ω => V t ω i) (J i))
    (k : Fin d) :
    IsCovariation 𝓕 P (fun t ω => ∑ i, J i t ω) (fun t ω => B t ω k)
      (finiteVariationIntegral (fun s ω => V s ω k) (fun t _ => (t : ℝ))) := by
  have hiso := (isIsotropicWithRate_brownian h𝓕).1 d B hB
  have hBclm : ∀ i, IsContinuousLocalMartingale 𝓕 P (fun t ω => B t ω i) := fun i =>
    (isContinuousLocalMartingale_euclidean_iff h𝓕).1 hiso.isContinuousLocalMartingale i
  have hJclm : ∀ i, IsContinuousLocalMartingale 𝓕 P (J i) := fun i =>
    (hJ i).isContinuousLocalMartingale
  have hcovBk (i : Fin d) : IsCovariation 𝓕 P (fun t ω => B t ω i) (fun t ω => B t ω k)
      (fun t _ => if i = k then (t : ℝ) else 0) := by
    by_cases hik : i = k
    · subst hik
      simpa using hiso.isCovariation_self i
    · simpa [hik] using hiso.isCovariation_of_ne i k hik
  let W : Fin d → ℝ≥0 → Ω → ℝ := fun i =>
    finiteVariationIntegral (fun s ω => V s ω i) (fun t _ => if i = k then (t : ℝ) else 0)
  have hJB (i : Fin d) : IsCovariation 𝓕 P (J i) (fun t ω => B t ω k) (W i) :=
    (hJ i).isCovariation (fun t ω => B t ω k) (fun t _ => if i = k then (t : ℝ) else 0) (hBclm k) (hcovBk i)
  have hsum := (isCovariation_finsetSum_left h𝓕 hJclm (hBclm k) hJB Finset.univ
    (fun _ : Fin d => (1 : ℝ))).2
  refine IsCovariation.congr h𝓕 hsum ?_ (Indistinguishable.refl P _) ?_
  · filter_upwards with ω u
    simp
  · filter_upwards with ω u
    rw [Finset.sum_eq_single k]
    · simp [W]
    · intro i _ hik
      simp [W, hik, finiteVariationIntegral_zero_right]
    · simp

/-- The quadratic variation of the sum of stochastic integrals `J^i` is the squared norm integral.
-/
private lemma isCovariation_sum_self_eq_integral_norm_sq
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {B V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec 𝓕 P B) (hV : IsStronglyProgressive 𝓕 V)
    {J : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ i, IsStochasticIntegral 𝓕 P (fun t ω => B t ω i) (fun t ω => V t ω i) (J i))
    (hq : ∀ᵐ ω ∂P, ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) :
    IsCovariation 𝓕 P (fun t ω => ∑ i, J i t ω) (fun t ω => ∑ i, J i t ω)
      (fun t ω => ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal) := by
  have hiso := (isIsotropicWithRate_brownian h𝓕).1 d B hB
  have hJclm : ∀ i, IsContinuousLocalMartingale 𝓕 P (J i) := fun i =>
    (hJ i).isContinuousLocalMartingale
  let D : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j =>
    if i = j then finiteVariationIntegral (fun s ω => V s ω i * V s ω i) (fun t _ => (t : ℝ))
    else fun _ _ => 0
  have hD (i j : Fin d) : IsCovariation 𝓕 P (J i) (J j) (D i j) := by
    by_cases hij : i = j
    · subst hij
      have h := isCovariation_isStochasticIntegral h𝓕 (hJ i) (hJ i) (hiso.isCovariation_self i)
      simpa [D] using h
    · have h := isCovariation_isStochasticIntegral h𝓕 (hJ i) (hJ j)
        (hiso.isCovariation_of_ne i j hij)
      refine IsCovariation.congr h𝓕 h (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_
      filter_upwards with ω t
      rw [finiteVariationIntegral_zero_right (fun t ω => V t ω i * V t ω j) t ω]
      simp [D, hij]
  have hsum := isCovariation_finsetSum_self h𝓕 hJclm hD Finset.univ (fun _ : Fin d => (1 : ℝ))
  refine IsCovariation.congr h𝓕 hsum ?_ ?_ ?_
  · filter_upwards with ω t
    simp
  · filter_upwards with ω t
    simp
  · filter_upwards [hq] with ω hqω t
    have hsumD : (∑ i : Fin d, ∑ j : Fin d, (1 : ℝ) * 1 * D i j t ω) =
        ∑ i : Fin d, finiteVariationIntegral (fun s ω => V s ω i * V s ω i)
          (fun t _ => (t : ℝ)) t ω := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [D]
      · intro j _ hji
        have hij' : i ≠ j := Ne.symm hji
        simp [D, hij']
      · simp
    rw [hsumD]
    have hterm (i : Fin d) :
        finiteVariationIntegral (fun s ω => V s ω i * V s ω i) (fun t _ => (t : ℝ)) t ω =
          ∫ s in Set.Ioc 0 t, (V s ω i) ^ 2 ∂lebesgueNNReal := by
      simp only [finiteVariationIntegral]
      rw [pathIntegral_coe_eq]
      refine integral_congr_ae (.of_forall fun s => ?_)
      ring
    simp_rw [hterm]
    exact sum_integral_coord_sq_eq_norm_sq hV hqω

/-! ### Terminal limits and local densities -/

omit [𝓕.IsRightContinuous] in
/-- A uniformly integrable martingale has a terminal conditional expectation process at infinity. -/
private lemma exists_terminal_condExp_of_uniformIntegrable_martingale {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z 𝓕 P) (hUI : UniformIntegrable Z 1 P)
    (hZ_nn : ∀ t, ∀ᵐ ω ∂P, 0 ≤ Z t ω) :
    ∃ η : Ω → ℝ, Integrable η P ∧ 0 ≤ᵐ[P] η ∧ (∀ t, Z t =ᵐ[P] P[η | 𝓕 t]) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Z (n : ℝ≥0) ω) atTop (𝓝 (η ω)) := by
  have hTF := Kallenberg.martingale_uniformIntegrable_tfae hZ
  obtain ⟨ξ, hξ_int, hξ_tend⟩ := (hTF.1.out 1 3).mp hUI
  have hZξ : ∀ t, Z t =ᵐ[P] P[ξ | 𝓕 t] := hTF.2 ξ hξ_int hξ_tend
  have hξ_nn : 0 ≤ᵐ[P] ξ := ae_nonneg_of_tendsto_eLpNorm_one hZ_nn hξ_int hξ_tend
  let 𝓕ℕ : Filtration ℕ m :=
    { seq := fun n => 𝓕 (n : ℝ≥0)
      mono' := fun a b hab => 𝓕.mono (by exact_mod_cast hab)
      le' := fun n => 𝓕.le (n : ℝ≥0) }
  let η : Ω → ℝ := P[ξ | ⨆ n : ℕ, 𝓕 (n : ℝ≥0)]
  have hη_int : Integrable η P := integrable_condExp
  have hη_nn : 0 ≤ᵐ[P] η := condExp_nonneg hξ_nn
  have hle_𝓕t : ∀ t : ℝ≥0, 𝓕 t ≤ (⨆ n : ℕ, 𝓕 (n : ℝ≥0)) := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact (𝓕.mono hn).trans (le_iSup (fun n : ℕ => (𝓕 (n : ℝ≥0) : MeasurableSpace Ω)) n)
  have hle : (⨆ n : ℕ, 𝓕 (n : ℝ≥0)) ≤ m := iSup_le fun n => 𝓕.le (n : ℝ≥0)
  have hZη : ∀ t, Z t =ᵐ[P] P[η | 𝓕 t] := by
    intro t
    calc Z t =ᵐ[P] P[ξ | 𝓕 t] := hZξ t
      _ =ᵐ[P] P[P[ξ | ⨆ n : ℕ, 𝓕 (n : ℝ≥0)] | 𝓕 t] :=
        (condExp_condExp_of_le (hle_𝓕t t) hle).symm
  have hη_tend : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (P[ξ | 𝓕 (n : ℝ≥0)]) ω) atTop (𝓝 (η ω)) := by
    have h := (Kallenberg.tendsto_condExp_atTop 𝓕ℕ hξ_int).1
    simpa [𝓕ℕ, η] using h
  have hZ_nat : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Z (n : ℝ≥0) ω) atTop (𝓝 (η ω)) := by
    have hZξ_nat : ∀ᵐ ω ∂P, ∀ n : ℕ, Z (n : ℝ≥0) ω = (P[ξ | 𝓕 (n : ℝ≥0)]) ω :=
      ae_all_iff.2 fun n => hZξ (n : ℝ≥0)
    filter_upwards [hZξ_nat, hη_tend] with ω hZω hηω
    have hEq : (fun n : ℕ => Z (n : ℝ≥0) ω) = fun n : ℕ => (P[ξ | 𝓕 (n : ℝ≥0)]) ω := by
      funext n
      exact hZω n
    rw [hEq]
    exact hηω
  exact ⟨η, hη_int, hη_nn, hZη, hZ_nat⟩

omit [IsProbabilityMeasure P] in
/-- A nonnegative integrable random variable with integral `1` defines a probability measure by
density. -/
private lemma isProbabilityMeasure_withDensity_of_integral_eq_one {ζ : Ω → ℝ}
    (hζ_int : Integrable ζ P) (hζ_nn : 0 ≤ᵐ[P] ζ) (hζ_one : ∫ ω, ζ ω ∂P = 1) :
    IsProbabilityMeasure (P.withDensity fun ω => ENNReal.ofReal (ζ ω)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hζ_int hζ_nn, hζ_one]
  simp

omit [𝓕.IsRightContinuous] in
/-- A process `Z` whose time-`t` value is the conditional expectation of `ζ` given `𝓕 t` is a local
density of `ζ · P`. -/
private lemma isLocalDensity_of_condExp {ζ : Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hZ_ad : StronglyAdapted 𝓕 Z) (hZ_nn : ∀ t, ∀ᵐ ω ∂P, 0 ≤ Z t ω)
    (hζ_int : Integrable ζ P) (hζ_nn : 0 ≤ᵐ[P] ζ)
    (hZ_eq : ∀ t, Z t =ᵐ[P] P[ζ | 𝓕 t]) :
    IsLocalDensity 𝓕 P (P.withDensity fun ω => ENNReal.ofReal (ζ ω)) Z := by
  have hZ_int (t : ℝ≥0) : Integrable (Z t) P := by
    have h : Integrable (P[ζ | 𝓕 t]) P := integrable_condExp
    exact h.congr (hZ_eq t).symm
  refine ⟨hZ_ad, hZ_nn, fun t A hA => ?_⟩
  have hA' : MeasurableSet A := (𝓕.le t) A hA
  calc
    (P.withDensity fun ω => ENNReal.ofReal (ζ ω)) A
        = ∫⁻ ω in A, ENNReal.ofReal (ζ ω) ∂P := withDensity_apply _ hA'
    _ = ENNReal.ofReal (∫ ω in A, ζ ω ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hζ_int.integrableOn (ae_restrict_of_ae hζ_nn)]
    _ = ENNReal.ofReal (∫ ω in A, P[ζ | 𝓕 t] ω ∂P) := by
      rw [setIntegral_condExp (𝓕.le t) hζ_int hA]
    _ = ENNReal.ofReal (∫ ω in A, Z t ω ∂P) := by
      congr 1
      exact setIntegral_congr_ae hA' ((hZ_eq t).symm.mono fun x hx _ => hx)
    _ = ∫⁻ ω in A, ENNReal.ofReal (Z t ω) ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal (hZ_int t).integrableOn (ae_restrict_of_ae (hZ_nn t))]

/-! ### Transfer of Brownian motion along indistinguishability -/

/-- Independence of a σ-field is unchanged when replacing a function by an almost everywhere equal
one. -/
private lemma indep_comap_of_ae_eq {α : Type*} [MeasurableSpace α] {Q : Measure Ω}
    {𝓗 : MeasurableSpace Ω} {f g : Ω → α} (hfg : f =ᵐ[Q] g)
    (h : Indep (MeasurableSpace.comap g inferInstance) 𝓗 Q) :
    Indep (MeasurableSpace.comap f inferInstance) 𝓗 Q := by
  rw [Indep_iff] at h ⊢
  intro A B hA hB
  obtain ⟨S, hS, rfl⟩ := hA
  have hfgS : (fun ω => ω ∈ f ⁻¹' S) =ᵐ[Q] (fun ω => ω ∈ g ⁻¹' S) := by
    filter_upwards [hfg] with ω hω
    simp [hω]
  have hAeq : Q (f ⁻¹' S) = Q (g ⁻¹' S) := measure_congr hfgS
  have hIeq : Q ((f ⁻¹' S) ∩ B) = Q ((g ⁻¹' S) ∩ B) := by
    apply measure_congr
    filter_upwards [hfgS] with ω hω
    simp [hω]
  rw [hIeq, hAeq]
  exact h (g ⁻¹' S) B ⟨S, hS, rfl⟩ hB

/-- A Brownian motion with adaptedness is unchanged by replacing the paths by an indistinguishable
process. -/
private lemma isFiltrationBrownianVec_of_indistinguishable {d : ℕ} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
    {B D : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec 𝓕 Q B) (hD_ad : Adapted 𝓕 D)
    (hDB : ∀ᵐ ω ∂Q, ∀ t, D t ω = B t ω) :
    IsFiltrationBrownianVec 𝓕 Q D := by
  have hDB_t : ∀ t, D t =ᵐ[Q] B t := fun t =>
    hDB.mono fun ω hω => hω t
  have hBv := (Kallenberg.isBrownianVec_iff (P := Q)).1 hB.isBrownianVec
  have hD_cont : ∀ᵐ ω ∂Q, Continuous fun t => D t ω := by
    filter_upwards [hBv.2.2, hDB] with ω hc hω
    have hfun : (fun t => D t ω) = fun t => B t ω := funext fun t => hω t
    rw [hfun]
    exact hc
  have hreal : ∀ i, IsBrownianReal (fun t ω => D t ω i) Q := by
    intro i
    refine ⟨(hB.isBrownianVec.isBrownianReal i).toIsPreBrownianReal.congr ?_, ?_⟩
    · intro t
      filter_upwards [hDB_t t] with ω hω
      rw [hω]
    · filter_upwards [hD_cont] with ω hc
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hc
  have hiInd : iIndepFun (fun i ω (t : ℝ≥0) => D t ω i) Q := by
    have hEq : ∀ i : Fin d, (fun ω (t : ℝ≥0) => B t ω i) =ᵐ[Q] (fun ω (t : ℝ≥0) => D t ω i) := by
      intro i
      filter_upwards [hDB] with ω hω
      funext t
      rw [hω t]
    exact (iIndepFun_congr (μ := Q) hEq).mp hB.isBrownianVec.iIndepFun
  refine ⟨⟨hreal, hiInd⟩, hD_ad, fun s => ?_⟩
  have hind := hB.hasIndepFutureIncrements.indep s
  have hfg : (fun ω (t : ℝ≥0) => D (s + t) ω - D s ω) =ᵐ[Q]
      (fun ω (t : ℝ≥0) => B (s + t) ω - B s ω) := by
    filter_upwards [hDB] with ω hω
    funext t
    rw [hω (s + t), hω s]
  exact indep_comap_of_ae_eq hfg hind

/-! ### Associativity identities along the identity path -/

omit [𝓕.IsRightContinuous] in
/-- The nested Stieltjes integral `∫ E d(∫ V^i dt)` is `∫ (E V^i) dt`. -/
private lemma finiteVariationIntegral_assoc_identity {d : ℕ}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hV : IsStronglyProgressive 𝓕 V)
    {E : ℝ≥0 → Ω → ℝ} {ω : Ω} (hEcont : Continuous fun s => E s ω)
    (hq : ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) (i : Fin d) (t : ℝ≥0) :
    finiteVariationIntegral E
        (fun t ω => finiteVariationIntegral (fun s ω => V s ω i) (fun t _ => (t : ℝ)) t ω) t ω =
      finiteVariationIntegral (fun s ω => E s ω * V s ω i) (fun t _ => (t : ℝ)) t ω := by
  have hx : LocallyBoundedVariationOn (fun t : ℝ≥0 => (t : ℝ)) Set.univ :=
    locallyBoundedVariationOn_of_monotone NNReal.coe_mono
  have hrc : IsRightContinuous (fun t : ℝ≥0 => (t : ℝ)) := NNReal.continuous_coe.isRightContinuous
  have hv : ∀ t : ℝ≥0, IntegrableOn (fun s => V s ω i) (Set.Ioc 0 t)
      (pathVariationMeasure (fun t : ℝ≥0 => (t : ℝ))) := by
    intro t
    rw [pathVariationMeasure_coe]
    exact integrableOn_coord_of_lintegral_lt_top hV hq i
  have hu : IntegrableOn (fun s => E s ω * V s ω i) (Set.Ioc 0 t)
      (pathVariationMeasure (fun t : ℝ≥0 => (t : ℝ))) := by
    rw [pathVariationMeasure_coe]
    exact integrableOn_mul_continuous_of_integrableOn (integrableOn_coord_of_lintegral_lt_top (t := t) hV hq i) hEcont
  simpa only [finiteVariationIntegral] using pathIntegral_pathIntegral hx hrc hv hu

omit [𝓕.IsRightContinuous] in
/-- The inverse integral `∫ E⁻¹ d(∫ E V^i dt)` is `∫ V^i dt`. -/
private lemma finiteVariationIntegral_inv_assoc {d : ℕ}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hV : IsStronglyProgressive 𝓕 V)
    {E : ℝ≥0 → Ω → ℝ} {ω : Ω} (hEcont : Continuous fun s => E s ω) (hEpos : ∀ s, 0 < E s ω)
    (hq : ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) (i : Fin d) (t : ℝ≥0) :
    finiteVariationIntegral (fun s ω => (E s ω)⁻¹)
        (fun t ω => finiteVariationIntegral (fun s ω => E s ω * V s ω i) (fun t _ => (t : ℝ)) t ω) t ω =
      ∫ s in Set.Ioc 0 t, V s ω i ∂lebesgueNNReal := by
  have hx : LocallyBoundedVariationOn (fun t : ℝ≥0 => (t : ℝ)) Set.univ :=
    locallyBoundedVariationOn_of_monotone NNReal.coe_mono
  have hrc : IsRightContinuous (fun t : ℝ≥0 => (t : ℝ)) := NNReal.continuous_coe.isRightContinuous
  have hv : ∀ t : ℝ≥0, IntegrableOn (fun s => E s ω * V s ω i) (Set.Ioc 0 t)
      (pathVariationMeasure (fun t : ℝ≥0 => (t : ℝ))) := by
    intro t
    rw [pathVariationMeasure_coe]
    exact integrableOn_mul_continuous_of_integrableOn (integrableOn_coord_of_lintegral_lt_top (t := t) hV hq i) hEcont
  have hu : IntegrableOn (fun s => (E s ω)⁻¹ * (E s ω * V s ω i)) (Set.Ioc 0 t)
      (pathVariationMeasure (fun t : ℝ≥0 => (t : ℝ))) := by
    rw [pathVariationMeasure_coe]
    refine (integrableOn_coord_of_lintegral_lt_top (t := t) hV hq i).congr ?_
    filter_upwards with s
    field_simp [ne_of_gt (hEpos s)]
  have h := pathIntegral_pathIntegral hx hrc hv hu
  calc
    finiteVariationIntegral (fun s ω => (E s ω)⁻¹)
        (fun t ω => finiteVariationIntegral (fun s ω => E s ω * V s ω i) (fun t _ => (t : ℝ)) t ω) t ω
        = pathIntegral (fun s => (E s ω)⁻¹ * (E s ω * V s ω i)) (fun t : ℝ≥0 => (t : ℝ)) t := by
          simpa only [finiteVariationIntegral] using h
    _ = pathIntegral (fun s => V s ω i) (fun t : ℝ≥0 => (t : ℝ)) t := by
      refine pathIntegral_congr _ fun s _ _ => ?_
      field_simp [ne_of_gt (hEpos s)]
    _ = ∫ s in Set.Ioc 0 t, V s ω i ∂lebesgueNNReal := pathIntegral_coe_eq (fun s => V s ω i) t

/-- The covariation of a Brownian coordinate with `E = exp (∑_j J^j - R / 2)` is `∫ E V^i dt`. -/
private lemma isCovariation_brownian_realExponential_sum
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {B V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec 𝓕 P B) (hV : IsStronglyProgressive 𝓕 V)
    {J : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ i, IsStochasticIntegral 𝓕 P (fun t ω => B t ω i) (fun t ω => V t ω i) (J i))
    {q : Ω → ℝ≥0∞} (hq_eq : ∀ ω, q ω = ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal)
    (hq_lt_top : ∀ᵐ ω ∂P, q ω < ∞) (hE_cont : ∀ᵐ ω ∂P,
      Continuous fun t => realExponential (fun t ω => ∑ j, J j t ω)
        (fun t ω => ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal) t ω)
    (i : Fin d) :
    IsCovariation 𝓕 P (fun t ω => B t ω i)
      (realExponential (fun t ω => ∑ j, J j t ω) (fun t ω => ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal))
      (finiteVariationIntegral (fun s ω =>
        realExponential (fun t ω => ∑ j, J j t ω)
          (fun t ω => ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal) s ω * V s ω i)
        (fun t _ => (t : ℝ))) := by
  let N : ℝ≥0 → Ω → ℝ := fun t ω => ∑ j, J j t ω
  let R : ℝ≥0 → Ω → ℝ := fun t ω => ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal
  let E : ℝ≥0 → Ω → ℝ := realExponential N R
  have hNclm : IsContinuousLocalMartingale 𝓕 P N := by
    have h := isContinuousLocalMartingale_finsetSum h𝓕 (fun j => (hJ j).isContinuousLocalMartingale)
      Finset.univ (fun _ : Fin d => (1 : ℝ))
    simpa [N] using h
  have hq_lt_top' : ∀ᵐ ω ∂P, ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞ :=
    hq_lt_top.mono fun ω hω => by simpa only [hq_eq ω] using hω
  have hNN : IsCovariation 𝓕 P N N R :=
    isCovariation_sum_self_eq_integral_norm_sq h𝓕 hB hV hJ hq_lt_top' 
  have hNB := isCovariation_sum_with_brownian_coord h𝓕 hB hJ i
  have hiso := (isIsotropicWithRate_brownian h𝓕).1 d B hB
  have hBclm : IsContinuousLocalMartingale 𝓕 P (fun t ω => B t ω i) :=
    (isContinuousLocalMartingale_euclidean_iff h𝓕).1 hiso.isContinuousLocalMartingale i
  have hExpcov : IsCovariation 𝓕 P E (fun t ω => B t ω i)
      (finiteVariationIntegral E (fun t ω => finiteVariationIntegral (fun s ω => V s ω i) (fun t _ => (t : ℝ)) t ω)) :=
    isCovariation_realExponential_of_isCovariation h𝓕 hNclm hNN hBclm hNB
  have hExpcov_comm := isCovariation_comm.1 hExpcov
  have hC_ind : Indistinguishable P
      (finiteVariationIntegral E (fun t ω => finiteVariationIntegral (fun s ω => V s ω i) (fun t _ => (t : ℝ)) t ω))
      (finiteVariationIntegral (fun s ω => E s ω * V s ω i) (fun t _ => (t : ℝ))) := by
    filter_upwards [hq_lt_top, hE_cont] with ω hqω hEω t
    have hqω' : ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by simpa only [hq_eq ω] using hqω
    have hEω' : Continuous fun s => E s ω := hEω
    exact finiteVariationIntegral_assoc_identity hV hEω' hqω' i t
  exact IsCovariation.congr h𝓕 hExpcov_comm (Indistinguishable.refl P _) (Indistinguishable.refl P _) hC_ind

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The drift-subtracted Brownian motion is adapted. -/
private lemma adapted_sub_integral_of_isStronglyProgressive {d : ℕ}
    {B V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec 𝓕 P B) (hV : IsStronglyProgressive 𝓕 V) :
    Adapted 𝓕 (fun t ω => B t ω - ∫ s in Set.Ioc 0 t, V s ω ∂lebesgueNNReal) := by
  intro t
  let _ : MeasurableSpace Ω := 𝓕 t
  have hBmeas : Measurable (fun ω => B t ω) := hB.hasIndepFutureIncrements.adapted t
  have hIntmeas : Measurable (fun ω => ∫ s in Set.Ioc 0 t, V s ω ∂lebesgueNNReal) :=
    (stronglyMeasurable_integral_Ioc_of_isStronglyProgressive hV t).measurable
  exact hBmeas.sub hIntmeas

omit [𝓕.IsRightContinuous] in
/-- The coordinates of the Euclidean Bochner integral are the integrals of the coordinates. -/
private lemma integral_euclidean_apply_of_lintegral_lt_top {d : ℕ}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hV : IsStronglyProgressive 𝓕 V) {ω : Ω} {t : ℝ≥0}
    (hq : ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) (i : Fin d) :
    (∫ s in Set.Ioc 0 t, V s ω ∂lebesgueNNReal) i =
      ∫ s in Set.Ioc 0 t, V s ω i ∂lebesgueNNReal := by
  have hcoords : ∀ j : Fin d, Integrable (fun s => V s ω j) (lebesgueNNReal.restrict (Set.Ioc 0 t)) :=
    fun j => integrableOn_coord_of_lintegral_lt_top (t := t) hV hq j
  exact eval_integral_piLp (f := fun s => V s ω) (μ := lebesgueNNReal.restrict (Set.Ioc 0 t)) hcoords i

/-- [kallenberg2021], Corollary 19.26 (Girsanov): let `B` be an `𝓕`-Brownian motion in `ℝ^d` for
`P`, and `V` a progressive process in `ℝ^d` with `E exp (∫_0^∞ |V|² / 2) < ∞`. The integrals
`J i = V^i · B^i` exist, and `𝓔(V · B)_t = exp (∑_i J^i_t - ∫_0^t |V|² / 2)` has an almost sure
limit `ζ` as `t → ∞`. Then (i) `Q = ζ · P` is a probability measure; (ii) `B_t - ∫_0^t V_s ds` is an
`𝓕`-Brownian motion for `Q`, on the whole of `[0, ∞)`. Moreover `𝓔(V · B)` is the density process of
`Q`. -/
theorem isFiltrationBrownianVec_sub_integral_and_isLocalDensity_realExponential (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {B V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsFiltrationBrownianVec 𝓕 P B) (hV : IsStronglyProgressive 𝓕 V)
    (hint : ∫⁻ ω, halfExp (∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal) ∂P < ∞) :
    (∃ J : Fin d → ℝ≥0 → Ω → ℝ, ∀ i, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω i) (fun t ω ↦ V t ω i) (J i)) ∧
      ∀ J : Fin d → ℝ≥0 → Ω → ℝ, (∀ i, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω i) (fun t ω ↦ V t ω i) (J i)) →
        ∀ E : ℝ≥0 → Ω → ℝ, E = realExponential (fun t ω ↦ ∑ i, J i t ω) (fun t ω ↦ ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal) →
          (∃ ζ : Ω → ℝ, ∀ᵐ ω ∂P, Tendsto (fun t ↦ E t ω) atTop (𝓝 (ζ ω))) ∧
            ∀ ζ : Ω → ℝ, (∀ᵐ ω ∂P, Tendsto (fun t ↦ E t ω) atTop (𝓝 (ζ ω))) →
              IsProbabilityMeasure (P.withDensity fun ω ↦ ENNReal.ofReal (ζ ω)) ∧
                IsFiltrationBrownianVec 𝓕 (P.withDensity fun ω ↦ ENNReal.ofReal (ζ ω))
                  (fun t ω ↦ B t ω - ∫ s in Set.Ioc 0 t, V s ω ∂lebesgueNNReal) ∧
                IsLocalDensity 𝓕 P (P.withDensity fun ω ↦ ENNReal.ofReal (ζ ω)) E := by
  classical
  let q : Ω → ℝ≥0∞ := fun ω => ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal
  have hint_q : ∫⁻ ω, halfExp (q ω) ∂P < ∞ := by simpa only [q] using hint
  have hcoord_prog : ∀ i : Fin d, IsStronglyProgressive 𝓕 (fun t ω => V t ω i) :=
    fun i => isStronglyProgressive_coord hV i
  have hV_meas_coord : ∀ i : Fin d, Measurable fun p : Ω × ℝ≥0 => V p.2 p.1 i := fun i =>
    (IsStronglyProgressive.measurable_uncurry (hcoord_prog i)).comp measurable_swap
  have hV_meas : Measurable fun p : Ω × ℝ≥0 => V p.2 p.1 :=
    (WithLp.measurable_toLp (p := 2) (Fin d → ℝ)).comp (measurable_pi_iff.mpr hV_meas_coord)
  have hq_meas : Measurable q := by
    have hF : Measurable fun p : Ω × ℝ≥0 => ‖V p.2 p.1‖ₑ ^ 2 := hV_meas.enorm.pow_const 2
    simpa only [q] using hF.lintegral_prod_right' (ν := lebesgueNNReal)
  have hq_lt_top : ∀ᵐ ω ∂P, q ω < ∞ := by
    have hhalf_meas : AEMeasurable (fun ω => halfExp (q ω)) P :=
      measurable_halfExp.comp_aemeasurable hq_meas.aemeasurable
    filter_upwards [ae_lt_top' hhalf_meas hint_q.ne] with ω hω
    refine lt_top_iff_ne_top.2 fun h => hω.ne ?_
    rw [h, halfExp_top_and_halfExp_coe.1]
  have hq_lt_top' : ∀ᵐ ω ∂P, ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := hq_lt_top
  have hJ_exists : ∃ J : Fin d → ℝ≥0 → Ω → ℝ,
      ∀ i, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω i) (fun t ω ↦ V t ω i) (J i) := by
    have hiso := (isIsotropicWithRate_brownian h𝓕).1 d B hB
    have hBclm : ∀ i : Fin d, IsContinuousLocalMartingale 𝓕 P (fun t ω => B t ω i) :=
      fun i => (isContinuousLocalMartingale_euclidean_iff h𝓕).1 hiso.isContinuousLocalMartingale i
    choose J hJ _ using fun i => exists_isStochasticIntegral h𝓕 (hBclm i)
      (isMartingaleIntegrand_coord_of_lintegral_lt_top h𝓕 hB hV hq_lt_top i)
    exact ⟨J, hJ⟩
  refine ⟨hJ_exists, ?_⟩
  intro J hJ E hEdef
  subst E
  let N : ℝ≥0 → Ω → ℝ := fun t ω => ∑ i, J i t ω
  let R : ℝ≥0 → Ω → ℝ := fun t ω => ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal
  let E : ℝ≥0 → Ω → ℝ := realExponential N R
  change (∃ ζ : Ω → ℝ, ∀ᵐ ω ∂P, Tendsto (fun t => E t ω) atTop (𝓝 (ζ ω))) ∧
    ∀ ζ : Ω → ℝ, (∀ᵐ ω ∂P, Tendsto (fun t => E t ω) atTop (𝓝 (ζ ω))) →
      IsProbabilityMeasure (P.withDensity fun ω => ENNReal.ofReal (ζ ω)) ∧
        IsFiltrationBrownianVec 𝓕 (P.withDensity fun ω => ENNReal.ofReal (ζ ω))
          (fun t ω => B t ω - ∫ s in Set.Ioc 0 t, V s ω ∂lebesgueNNReal) ∧
        IsLocalDensity 𝓕 P (P.withDensity fun ω => ENNReal.ofReal (ζ ω)) E
  have hNclm : IsContinuousLocalMartingale 𝓕 P N := by
    have h := isContinuousLocalMartingale_finsetSum h𝓕 (fun i => (hJ i).isContinuousLocalMartingale)
      Finset.univ (fun _ : Fin d => (1 : ℝ))
    simpa [N] using h
  have hN0 : ∀ᵐ ω ∂P, N 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 fun i => (hJ i).zero] with ω hω
    simp [N, hω]
  have hNN : IsCovariation 𝓕 P N N R :=
    isCovariation_sum_self_eq_integral_norm_sq h𝓕 hB hV hJ hq_lt_top'
  have hR_adapted : StronglyAdapted 𝓕 R := stronglyAdapted_integral_norm_sq hV
  have hR_zero : ∀ ω, R 0 ω = 0 := fun ω => by simp [R]
  have hR_cont : ∀ᵐ ω ∂P, Continuous fun t => R t ω := by
    filter_upwards [hq_lt_top] with ω hω
    exact continuous_integral_norm_sq hV hω
  have hR_mono : ∀ᵐ ω ∂P, Monotone fun t => R t ω := by
    filter_upwards [hq_lt_top] with ω hω
    exact monotone_integral_norm_sq hV hω
  have hR_terminal : ∀ᵐ ω ∂P, terminalValue R ω = q ω := by
    filter_upwards [hq_lt_top] with ω hω
    exact terminalValue_integral_norm_sq hV hω
  have hE_cont : ∀ᵐ ω ∂P, Continuous fun t => E t ω := by
    filter_upwards [hR_cont, hNclm.continuous] with ω hRω hNω
    exact Real.continuous_exp.comp (hNω.sub (hRω.div_const 2))
  have hE_adapted : StronglyAdapted 𝓕 E := fun t =>
    Real.continuous_exp.comp_stronglyMeasurable
      ((hNclm.stronglyAdapted t).sub ((hR_adapted t).div stronglyMeasurable_const))
  have hE_nn : ∀ t, ∀ᵐ ω ∂P, 0 ≤ E t ω := fun t =>
    Eventually.of_forall fun ω => (Real.exp_pos _).le
  have hNT : ∫⁻ ω, halfExp (terminalValue R ω) ∂P < ∞ := by
    have hEq : ∀ᵐ ω ∂P, halfExp (terminalValue R ω) = halfExp (q ω) :=
      hR_terminal.mono fun ω hω => congrArg halfExp hω
    have hEq' : ∫⁻ ω, halfExp (terminalValue R ω) ∂P = ∫⁻ ω, halfExp (q ω) ∂P :=
      lintegral_congr_ae hEq
    rw [hEq']
    exact hint_q
  have hMartUI : Martingale E 𝓕 P ∧ UniformIntegrable E 1 P :=
    martingale_and_uniformIntegrable_realExponential h𝓕 hNclm hN0 hNN hNT
  have hMart : Martingale E 𝓕 P := hMartUI.1
  have hUI : UniformIntegrable E 1 P := hMartUI.2
  have hE0 : ∀ᵐ ω ∂P, E 0 ω = 1 := by
    filter_upwards [hN0] with ω hω
    simp [E, realExponential, hω, hR_zero ω]
  have hE0_one : ∫ ω, E 0 ω ∂P = 1 := by
    calc ∫ ω, E 0 ω ∂P = ∫ ω, (1 : ℝ) ∂P := integral_congr_ae hE0
      _ = 1 := by simp [Measure.real_def]
  have hE_int_one : ∀ t : ℝ≥0, ∫ ω, E t ω ∂P = 1 := by
    intro t
    have hset := hMart.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le)
      (s := Set.univ) (MeasurableSet.univ)
    rw [setIntegral_univ, setIntegral_univ] at hset
    rw [← hset]
    exact hE0_one
  have hexists_ζ : ∃ ζ : Ω → ℝ, ∀ᵐ ω ∂P, Tendsto (fun t => E t ω) atTop (𝓝 (ζ ω)) := by
    have hconv : ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun t => E t ω) atTop (𝓝 l) := by
      have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => E t ω :=
        hE_cont.mono fun ω hω => hω.isRightContinuous
      obtain ⟨C, hC⟩ := hUI.2
      exact Kallenberg.Internal.Martingale.submartingale_ae_exists_tendsto_atTop hMart.submartingale hrc hC
    let ζ : Ω → ℝ := fun ω =>
      if h : ∃ l : ℝ, Tendsto (fun t => E t ω) atTop (𝓝 l) then h.choose else 0
    refine ⟨ζ, ?_⟩
    filter_upwards [hconv] with ω hω
    have hζ : ζ ω = hω.choose := by simp [ζ, hω]
    rw [hζ]
    exact hω.choose_spec
  refine ⟨hexists_ζ, ?_⟩
  intro ζ hζ_lim
  obtain ⟨η, hη_int, hη_nn, hEη, hE_nat_tend⟩ :=
    exists_terminal_condExp_of_uniformIntegrable_martingale hMart hUI hE_nn
  have hζ_nat : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => E (n : ℝ≥0) ω) atTop (𝓝 (ζ ω)) :=
    hζ_lim.mono fun ω hω => hω.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have hζη : ζ =ᵐ[P] η := by
    filter_upwards [hζ_nat, hE_nat_tend] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  have hζ_int : Integrable ζ P := hη_int.congr hζη.symm
  have hζ_nn : 0 ≤ᵐ[P] ζ := by
    filter_upwards [hη_nn, hζη] with ω h1 h2
    rw [h2]
    exact h1
  have hη_one : ∫ ω, η ω ∂P = 1 := by
    have h1 : ∫ ω, P[η | 𝓕 0] ω ∂P = ∫ ω, η ω ∂P :=
      integral_condExp (μ := P) (m := 𝓕 0) (f := η) (𝓕.le 0)
    have h2 : ∫ ω, P[η | 𝓕 0] ω ∂P = ∫ ω, E 0 ω ∂P :=
      integral_congr_ae (hEη 0).symm
    rw [← h1, h2, hE0_one]
  have hζ_one : ∫ ω, ζ ω ∂P = 1 := by
    calc ∫ ω, ζ ω ∂P = ∫ ω, η ω ∂P := integral_congr_ae hζη
      _ = 1 := hη_one
  let Q : Measure Ω := P.withDensity fun ω => ENNReal.ofReal (ζ ω)
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_withDensity_of_integral_eq_one hζ_int hζ_nn hζ_one
  have hE_eq_cond : ∀ t, E t =ᵐ[P] P[ζ | 𝓕 t] := by
    intro t
    calc E t =ᵐ[P] P[η | 𝓕 t] := hEη t
      _ =ᵐ[P] P[ζ | 𝓕 t] := condExp_congr_ae hζη.symm
  have hZ : IsLocalDensity 𝓕 P Q E :=
    isLocalDensity_of_condExp hE_adapted hE_nn hζ_int hζ_nn hE_eq_cond
  have hQP : Q ≪ P := withDensity_absolutelyContinuous P _
  let C : Fin d → ℝ≥0 → Ω → ℝ := fun i =>
    finiteVariationIntegral (fun s ω => E s ω * V s ω i) (fun t _ => (t : ℝ))
  have hC_cov : ∀ i, IsCovariation 𝓕 P (fun t ω => B t ω i) E (C i) := by
    intro i
    have h := isCovariation_brownian_realExponential_sum h𝓕 hB hV hJ (fun ω => rfl) hq_lt_top
      (by simpa [E, N, R] using hE_cont) i
    simpa [C, E, N, R] using h
  let Btilde : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω =>
    WithLp.toLp 2 fun i => girsanovTransform (fun t ω => B t ω i) E (C i) t ω
  have hBtilde : IsFiltrationBrownianVec 𝓕 Q Btilde := by
    have : IsProbabilityMeasure Q := hQprob
    exact isFiltrationBrownianVec_girsanovTransform h𝓕 hZ hE_cont hB hC_cov
  let D : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω =>
    B t ω - ∫ s in Set.Ioc 0 t, V s ω ∂lebesgueNNReal
  have hDBP : ∀ᵐ ω ∂P, ∀ t, D t ω = Btilde t ω := by
    filter_upwards [hq_lt_top, hE_cont] with ω hqω hEω t
    have hqω' : ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := hqω
    have hEpos : ∀ s, 0 < E s ω := fun s => Real.exp_pos _
    refine PiLp.ext fun i => ?_
    have hDcoord : (D t ω) i = B t ω i - ∫ s in Set.Ioc 0 t, V s ω i ∂lebesgueNNReal := by
      simp only [D]
      rw [PiLp.sub_apply, integral_euclidean_apply_of_lintegral_lt_top hV hqω' i]
    rw [hDcoord]
    have hBtilde_apply : (Btilde t ω) i = girsanovTransform (fun t ω => B t ω i) E (C i) t ω := by
      simp [Btilde]
    rw [hBtilde_apply]
    simp only [girsanovTransform]
    rw [show finiteVariationIntegral (fun s ω => (E s ω)⁻¹) (C i) t ω =
        finiteVariationIntegral (fun s ω => (E s ω)⁻¹)
          (fun t ω => finiteVariationIntegral (fun s ω => E s ω * V s ω i) (fun t _ => (t : ℝ)) t ω) t ω
        from rfl]
    rw [finiteVariationIntegral_inv_assoc hV hEω hEpos hqω' i t]
  have hDBP_fun : (fun ω (t : ℝ≥0) => D t ω) =ᵐ[P] (fun ω (t : ℝ≥0) => Btilde t ω) := by
    filter_upwards [hDBP] with ω hω
    funext t
    exact hω t
  have hDBQ_fun : (fun ω (t : ℝ≥0) => D t ω) =ᵐ[Q] (fun ω (t : ℝ≥0) => Btilde t ω) :=
    hQP.ae_eq hDBP_fun
  have hDBQ : ∀ᵐ ω ∂Q, ∀ t, D t ω = Btilde t ω := by
    filter_upwards [hDBQ_fun] with ω hω t
    exact congrFun hω t
  have hD_ad : Adapted 𝓕 D := adapted_sub_integral_of_isStronglyProgressive hB hV
  have hD_brownian : IsFiltrationBrownianVec 𝓕 Q D := by
    have : IsProbabilityMeasure Q := hQprob
    exact isFiltrationBrownianVec_of_indistinguishable hBtilde hD_ad hDBQ
  exact ⟨hQprob, hD_brownian, hZ⟩

end Kallenberg.Internal.BrownianCalculus
