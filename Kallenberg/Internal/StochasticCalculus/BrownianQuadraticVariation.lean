/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Stopped
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Moments.Variance

/-! # Auxiliary results

Brownian motion is a continuous local martingale with quadratic variation t.

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.CovariationChecks`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-! ### Gaussian increments -/

/-- The second moment of `N(0, v)` is `v`. -/
private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, x * x ∂(gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_of_integral_eq_zero (μ := gaussianReal 0 v) (X := id) aemeasurable_id
    (by simp)
  rw [variance_id_gaussianReal] at h
  simpa [pow_two] using h.symm

omit [IsProbabilityMeasure P] in
/-- The increment over `[s, t]` of a Brownian motion has law `N(0, t - s)`. -/
private lemma hasLaw_sub_of_isBrownianReal {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 (t - s)) P := by
  have h1 := hB.hasLaw_sub t s
  have h2 : nndist t.1 s.1 = t - s := by
    ext
    rw [coe_nndist, NNReal.coe_sub hst, Real.dist_eq]
    exact abs_of_nonneg (sub_nonneg.2 hst)
  rwa [h2] at h1

/-! ### Conditional expectations of increments -/

omit [IsProbabilityMeasure P] in
/-- A single increment of a process with independent future increments is independent of the past.
-/
private lemma indep_sub_of_hasIndepFutureIncrements {B : ℝ≥0 → Ω → ℝ}
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (𝓕 s) P := by
  refine indep_of_indep_of_le_left (hB𝓕.indep s) ?_
  have e : (fun ω ↦ B t ω - B s ω) =
      (fun y : ℝ≥0 → ℝ ↦ y (t - s)) ∘ fun ω (u : ℝ≥0) ↦ B (s + u) ω - B s ω := by
    funext ω
    simp only [Function.comp_apply, add_tsub_cancel_of_le hst]
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply (t - s)).comap_le

/-- A centered increment independent of the past has conditional expectation `0`. -/
private lemma condExp_eq_zero_of_indep {X : Ω → ℝ} {s t : ℝ≥0}
    (hX : Indep (MeasurableSpace.comap X inferInstance) (𝓕 s) P)
    (hXlaw : HasLaw X (gaussianReal 0 (t - s)) P) (hXm : Measurable X) :
    condExp (𝓕 s) P X =ᵐ[P] fun _ ↦ 0 := by
  have hsm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] X :=
    (comap_measurable X).stronglyMeasurable
  have h := condExp_indep_eq (μ := P) (m₁ := MeasurableSpace.comap X inferInstance)
    (m₂ := 𝓕 s) (f := X) hXm.comap_le (𝓕.le s) hsm hX
  refine h.trans ?_
  filter_upwards with ω
  rw [hXlaw.integral_eq, integral_id_gaussianReal]

/-- For an increment `X` independent of the past with law `N(0, t - s)`,
`𝔼[X² - (t - s) | 𝓕 s] = 0`. -/
private lemma condExp_sq_sub_eq_zero_of_indep {X : Ω → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hX : Indep (MeasurableSpace.comap X inferInstance) (𝓕 s) P)
    (hXlaw : HasLaw X (gaussianReal 0 (t - s)) P) (hXm : Measurable X) :
    condExp (𝓕 s) P (fun ω ↦ X ω * X ω - ((t : ℝ) - (s : ℝ))) =ᵐ[P] fun _ ↦ 0 := by
  have hXc : Measurable[MeasurableSpace.comap X inferInstance] X := comap_measurable X
  have hfm : Measurable[MeasurableSpace.comap X inferInstance]
      (fun ω ↦ X ω * X ω - ((t : ℝ) - (s : ℝ))) :=
    (hXc.mul hXc).sub measurable_const
  have h := condExp_indep_eq (μ := P) (m₁ := MeasurableSpace.comap X inferInstance)
    (m₂ := 𝓕 s) (f := fun ω ↦ X ω * X ω - ((t : ℝ) - (s : ℝ)))
    hXm.comap_le (𝓕.le s) hfm.stronglyMeasurable hX
  have hXmem : MemLp X 2 P :=
    hXlaw.memLp (memLp_id_gaussianReal' (μ := 0) (v := t - s) 2 (by norm_num))
  have hXsq_int : Integrable (fun ω ↦ X ω * X ω) P := MemLp.integrable_mul hXmem hXmem
  have hsq : ∫ ω, X ω * X ω ∂P = ((t - s : ℝ≥0) : ℝ) := by
    have hcomp := hXlaw.integral_comp (f := fun x : ℝ ↦ x * x) (by fun_prop)
    rw [show (fun x : ℝ ↦ x * x) ∘ X = fun ω ↦ X ω * X ω from rfl] at hcomp
    rw [hcomp]
    exact integral_sq_gaussianReal_zero (t - s)
  have hmean : ∫ ω, (X ω * X ω - ((t : ℝ) - (s : ℝ))) ∂P = 0 := by
    rw [integral_sub hXsq_int (integrable_const _), hsq, integral_const, probReal_univ,
      one_smul, NNReal.coe_sub hst, sub_self]
  refine h.trans ?_
  filter_upwards with ω
  exact hmean

/-! ### Martingales -/

/-- An `𝓕`-Brownian motion is a martingale. -/
private lemma martingale_brownian {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) : Martingale B 𝓕 P := by
  have hBm : ∀ t, Measurable (B t) := fun t ↦ (hB𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hmem (t : ℝ≥0) : MemLp (B t) 2 P :=
    (hB.hasLaw_eval t).memLp (memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num))
  refine ⟨hB𝓕.adapted.stronglyAdapted, fun s t hst ↦ ?_⟩
  let D : Ω → ℝ := fun ω ↦ B t ω - B s ω
  have hDm : Measurable D := (hBm t).sub (hBm s)
  have hD_law : HasLaw D (gaussianReal 0 (t - s)) P := hasLaw_sub_of_isBrownianReal hB hst
  have hD_indep : Indep (MeasurableSpace.comap D inferInstance) (𝓕 s) P :=
    indep_sub_of_hasIndepFutureIncrements hB𝓕 hst
  have hDmem : MemLp D 2 P :=
    hD_law.memLp (memLp_id_gaussianReal' (μ := 0) (v := t - s) 2 (by norm_num))
  have hDint : Integrable D P := hDmem.integrable (by norm_num)
  have hBs_int : Integrable (B s) P := (hmem s).integrable (by norm_num)
  have hdecomp : B t = B s + D := by
    funext ω
    simp only [D, Pi.add_apply]
    ring
  rw [hdecomp]
  have hcond_Bs : condExp (𝓕 s) P (B s) =ᵐ[P] B s :=
    EventuallyEq.of_eq (l := ae P)
      (condExp_of_stronglyMeasurable (𝓕.le s) (hB𝓕.adapted.stronglyAdapted s) hBs_int)
  have hcond_D : condExp (𝓕 s) P D =ᵐ[P] fun _ ↦ 0 :=
    condExp_eq_zero_of_indep hD_indep hD_law hDm
  have hadd := condExp_add hBs_int hDint (𝓕 s) (μ := P)
  refine hadd.trans ?_
  filter_upwards [hcond_Bs, hcond_D] with ω h1 h2
  simp [h1, h2]

/-- `t ↦ B t² - t` is a martingale for an `𝓕`-Brownian motion `B`. -/
private lemma martingale_brownian_sq_sub {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) :
    Martingale (fun t ω ↦ B t ω * B t ω - (t : ℝ)) 𝓕 P := by
  have hBm : ∀ t, Measurable (B t) := fun t ↦ (hB𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hmem (t : ℝ≥0) : MemLp (B t) 2 P :=
    (hB.hasLaw_eval t).memLp (memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num))
  refine ⟨?_, fun s t hst ↦ ?_⟩
  · intro t
    have hm : Measurable[𝓕 t] (fun ω ↦ B t ω * B t ω - (t : ℝ)) :=
      ((hB𝓕.adapted t).mul (hB𝓕.adapted t)).sub measurable_const
    exact hm.stronglyMeasurable
  · change condExp (𝓕 s) P (fun ω ↦ B t ω * B t ω - (t : ℝ)) =ᵐ[P]
      fun ω ↦ B s ω * B s ω - (s : ℝ)
    let D : Ω → ℝ := fun ω ↦ B t ω - B s ω
    have hDm : Measurable D := (hBm t).sub (hBm s)
    have hD_law : HasLaw D (gaussianReal 0 (t - s)) P := hasLaw_sub_of_isBrownianReal hB hst
    have hD_indep : Indep (MeasurableSpace.comap D inferInstance) (𝓕 s) P :=
      indep_sub_of_hasIndepFutureIncrements hB𝓕 hst
    have hDmem : MemLp D 2 P :=
      hD_law.memLp (memLp_id_gaussianReal' (μ := 0) (v := t - s) 2 (by norm_num))
    have hDint : Integrable D P := hDmem.integrable (by norm_num)
    have hBs_sq_int : Integrable (fun ω ↦ B s ω * B s ω) P :=
      MemLp.integrable_mul (hmem s) (hmem s)
    have hNs_int : Integrable (fun ω ↦ B s ω * B s ω - (s : ℝ)) P :=
      hBs_sq_int.sub (integrable_const _)
    have hD2_int : Integrable (fun ω ↦ D ω * D ω) P := MemLp.integrable_mul hDmem hDmem
    have hD2sub_int : Integrable (fun ω ↦ D ω * D ω - ((t : ℝ) - (s : ℝ))) P :=
      hD2_int.sub (integrable_const _)
    have hcross_int : Integrable (fun ω ↦ 2 * B s ω * D ω) P := by
      have h2Bs : MemLp (fun ω ↦ 2 * B s ω) 2 P := (hmem s).const_mul (2 : ℝ)
      refine (MemLp.integrable_mul h2Bs hDmem).congr ?_
      filter_upwards with ω
      rw [Pi.mul_apply]
    have hinc_int : Integrable
        (fun ω ↦ D ω * D ω - ((t : ℝ) - (s : ℝ)) + 2 * B s ω * D ω) P :=
      hD2sub_int.add hcross_int
    have hdecomp : (fun ω ↦ B t ω * B t ω - (t : ℝ)) =
        (fun ω ↦ B s ω * B s ω - (s : ℝ)) +
          (fun ω ↦ D ω * D ω - ((t : ℝ) - (s : ℝ)) + 2 * B s ω * D ω) := by
      funext ω
      simp only [Pi.add_apply, D]
      ring
    rw [hdecomp]
    have hNs_sm : StronglyMeasurable[𝓕 s] (fun ω ↦ B s ω * B s ω - (s : ℝ)) :=
      (((hB𝓕.adapted s).mul (hB𝓕.adapted s)).sub measurable_const).stronglyMeasurable
    have hcond_Ns : condExp (𝓕 s) P (fun ω ↦ B s ω * B s ω - (s : ℝ)) =ᵐ[P]
        fun ω ↦ B s ω * B s ω - (s : ℝ) :=
      EventuallyEq.of_eq (l := ae P)
        (condExp_of_stronglyMeasurable (𝓕.le s) hNs_sm hNs_int)
    have hcond_D2sub : condExp (𝓕 s) P
        (fun ω ↦ D ω * D ω - ((t : ℝ) - (s : ℝ))) =ᵐ[P] fun _ ↦ 0 :=
      condExp_sq_sub_eq_zero_of_indep hst hD_indep hD_law hDm
    have hcond_cross : condExp (𝓕 s) P (fun ω ↦ 2 * B s ω * D ω) =ᵐ[P] fun _ ↦ 0 := by
      have h2Bs_sm : StronglyMeasurable[𝓕 s] (fun ω ↦ 2 * B s ω) :=
        (measurable_const.mul (hB𝓕.adapted s)).stronglyMeasurable
      have hD_cond : condExp (𝓕 s) P D =ᵐ[P] fun _ ↦ 0 :=
        condExp_eq_zero_of_indep hD_indep hD_law hDm
      have hcross_mul : Integrable ((fun ω ↦ 2 * B s ω) * D) P := by
        refine hcross_int.congr ?_
        filter_upwards with ω
        rw [Pi.mul_apply]
      have hfg_eq : (fun ω ↦ 2 * B s ω * D ω) = ((fun ω ↦ 2 * B s ω) * D) := by
        funext ω
        rw [Pi.mul_apply]
      have hcross_cond := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓕 s)
        (f := fun ω ↦ 2 * B s ω) (g := D) h2Bs_sm hcross_mul hDint
      rw [hfg_eq]
      refine hcross_cond.trans ?_
      filter_upwards [hD_cond] with ω hω
      rw [Pi.mul_apply]
      simp [hω]
    have hcond_inc : condExp (𝓕 s) P
        (fun ω ↦ D ω * D ω - ((t : ℝ) - (s : ℝ)) + 2 * B s ω * D ω) =ᵐ[P] fun _ ↦ 0 := by
      have hshape : (fun ω ↦ D ω * D ω - ((t : ℝ) - (s : ℝ)) + 2 * B s ω * D ω) =
          (fun ω ↦ D ω * D ω - ((t : ℝ) - (s : ℝ))) + (fun ω ↦ 2 * B s ω * D ω) := rfl
      rw [hshape]
      have hadd := condExp_add hD2sub_int hcross_int (𝓕 s) (μ := P)
      refine hadd.trans ?_
      filter_upwards [hcond_D2sub, hcond_cross] with ω h1 h2
      simp [h1, h2]
    have hadd := condExp_add hNs_int hinc_int (𝓕 s) (μ := P)
    refine hadd.trans ?_
    filter_upwards [hcond_Ns, hcond_inc] with ω h1 h2
    simp [h1, h2]

/-! ### The check -/

/-- Check of `IsCovariation`: an `𝓕`-Brownian motion is a continuous local martingale with quadratic
variation `[B]_t = t`. -/
theorem isCovariation_brownian {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) :
    IsContinuousLocalMartingale 𝓕 P B ∧ IsCovariation 𝓕 P B B fun t _ ↦ (t : ℝ) := by
  refine ⟨?_, ?_⟩
  · exact
      { toIsLocalMartingale := isLocalMartingale_of_martingale (martingale_brownian hB hB𝓕)
        continuous := hB.cont }
  · refine
      { continuous := ae_of_all P fun _ ↦ NNReal.continuous_coe
        zero := ae_of_all P fun _ ↦ rfl
        hasLocallyFiniteVariation := ?_
        isLocalMartingale :=
          isLocalMartingale_of_martingale (martingale_brownian_sq_sub hB hB𝓕) }
    exact ae_of_all P fun _ ↦
      MonotoneOn.locallyBoundedVariationOn (s := Set.univ) (NNReal.coe_mono.monotoneOn Set.univ)

end Kallenberg.Internal.StochasticCalculus
