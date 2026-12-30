/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Brownian.StrongMarkov
public import Mathlib.Probability.ConditionalExpectation

/-! # Auxiliary results: three Brownian martingales and the moments at an optional time

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodEmbedding`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}

/-! ### Moment and integrability helpers -/

private lemma ennreal_four_div_two : (4 : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) = 2 := by
  rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) by norm_num,
    show ((2 : ℕ) : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_div]
  · norm_num
  · norm_num

private lemma ennreal_six_div_three : (6 : ℝ≥0∞) / ((3 : ℕ) : ℝ≥0∞) = 2 := by
  rw [show (6 : ℝ≥0∞) = ((6 : ℝ≥0) : ℝ≥0∞) by norm_num,
    show ((3 : ℕ) : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_div]
  · norm_num
  · norm_num

private lemma memLp_pow_of_memLp {X : Ω → ℝ} {p : ℝ≥0∞} (hX : MemLp X p P) (k : ℕ) :
    MemLp (fun ω => X ω ^ k) (p / k) P := by
  have h1 := hX.norm_rpow_div (k : ℝ≥0∞)
  simp only [ENNReal.toReal_natCast] at h1
  refine h1.congr_norm (hX.aestronglyMeasurable.pow k) (Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs]

private lemma memLp_sq_of_memLp_four {X : Ω → ℝ} (hX : MemLp X 4 P) :
    MemLp (fun ω => X ω ^ 2) 2 P := by
  have h := memLp_pow_of_memLp hX 2
  rwa [ennreal_four_div_two] at h

private lemma memLp_cube_of_memLp_six {X : Ω → ℝ} (hX : MemLp X 6 P) :
    MemLp (fun ω => X ω ^ 3) 2 P := by
  have h := memLp_pow_of_memLp hX 3
  rwa [ennreal_six_div_three] at h

private lemma iteratedDeriv_three_and_four_exp_quad (v : ℝ) :
    iteratedDeriv 3 (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) 0 = 0 ∧
      iteratedDeriv 4 (fun t : ℝ => Real.exp (v * t ^ 2 / 2)) 0 = 3 * v ^ 2 := by
  let f : ℝ → ℝ := fun t => Real.exp (v * t ^ 2 / 2)
  have hf : ∀ t : ℝ, HasDerivAt f (v * t * f t) t := by
    intro t
    have hpoly : HasDerivAt (fun t : ℝ => v * t ^ 2 / 2) (v * t) t := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun t : ℝ => v * t ^ 2) (v * (2 * t)) t := h1.const_mul v
      have h3 : HasDerivAt (fun t : ℝ => v * t ^ 2 / 2) (v * (2 * t) / 2) t := h2.div_const 2
      convert h3 using 1
      ring
    have he := (Real.hasDerivAt_exp (v * t ^ 2 / 2)).comp t hpoly
    simpa [f, Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using he
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => v * t * f t) ((v + v ^ 2 * t ^ 2) * f t) t := by
    intro t
    have ht := hf t
    have h : HasDerivAt (fun t : ℝ => v * t) v t := by
      simpa using (hasDerivAt_id t).const_mul v
    have hm := h.mul ht
    convert hm using 1
    ring
  have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (v + v ^ 2 * t ^ 2) * f t)
      ((3 * v ^ 2 * t + v ^ 3 * t ^ 3) * f t) t := by
    intro t
    have ht := hf t
    have hpoly : HasDerivAt (fun t : ℝ => v + v ^ 2 * t ^ 2) (v ^ 2 * (2 * t)) t := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun t : ℝ => v ^ 2 * t ^ 2) (v ^ 2 * (2 * t)) t := h1.const_mul (v^2)
      exact h2.const_add v
    have hm := hpoly.mul ht
    convert hm using 1
    ring
  have h4 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * f t)
      ((3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * f t) t := by
    intro t
    have ht := hf t
    have hpoly : HasDerivAt (fun t : ℝ => 3 * v ^ 2 * t + v ^ 3 * t ^ 3)
        (3 * v ^ 2 + 3 * v ^ 3 * t ^ 2) t := by
      have h1 : HasDerivAt (fun t : ℝ => 3 * v ^ 2 * t) (3 * v ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul (3 * v ^ 2)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      have h3 : HasDerivAt (fun t : ℝ => v ^ 3 * t ^ 3) (v ^ 3 * (3 * t ^ 2)) t := h2.const_mul (v^3)
      have h4 : HasDerivAt (fun t : ℝ => 3 * v ^ 2 * t + v ^ 3 * t ^ 3)
          (3 * v ^ 2 + v ^ 3 * (3 * t ^ 2)) t := h1.add h3
      convert h4 using 1
      ring
    have hm := hpoly.mul ht
    convert hm using 1
    ring
  have heq1 : deriv f = fun t => v * t * f t := funext fun t => (hf t).deriv
  have heq2 : deriv (fun t => v * t * f t) = fun t => (v + v ^ 2 * t ^ 2) * f t :=
    funext fun t => (h2 t).deriv
  have heq3 : deriv (fun t => (v + v ^ 2 * t ^ 2) * f t) =
      fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * f t :=
    funext fun t => (h3 t).deriv
  have heq4 : deriv (fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * f t) =
      fun t => (3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * f t :=
    funext fun t => (h4 t).deriv
  constructor
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    simp only [iteratedDeriv_zero]
    rw [heq1, heq2, heq3]
    simp [f]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    simp only [iteratedDeriv_zero]
    rw [heq1, heq2, heq3, heq4]
    simp [f]

private lemma integral_pow_three_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 v) = 0 := by
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) (by simp) 3
  rw [mgf_id_gaussianReal] at h
  have hval : iteratedDeriv 3 (fun t : ℝ => Real.exp (0 * t + (v : ℝ) * t ^ 2 / 2)) 0 = 0 := by
    simpa using (iteratedDeriv_three_and_four_exp_quad (v : ℝ)).1
  rw [hval] at h
  simpa using h.symm

private lemma integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) (by simp) 4
  rw [mgf_id_gaussianReal] at h
  have hval : iteratedDeriv 4 (fun t : ℝ => Real.exp (0 * t + (v : ℝ) * t ^ 2 / 2)) 0 =
      3 * (v : ℝ) ^ 2 := by
    simpa using (iteratedDeriv_three_and_four_exp_quad (v : ℝ)).2
  rw [hval] at h
  simpa using h.symm

/-! ### Brownian increment facts -/

private lemma hasLaw_increment_of_isBrownianReal {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => B t ω - B s ω) (gaussianReal 0 (t - s)) P := by
  have h1 := hB.toIsPreBrownianReal.hasLaw_sub t s
  have h2 : nndist t.1 s.1 = t - s := by
    ext
    rw [coe_nndist, NNReal.coe_sub hst, Real.dist_eq]
    exact abs_of_nonneg (sub_nonneg.2 hst)
  rwa [h2] at h1

private lemma measurable_of_isFiltrationBrownianReal (hB : IsFiltrationBrownianReal 𝓕 P B)
    (t : ℝ≥0) : Measurable (B t) :=
  (hB.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl

private lemma memLp_of_isFiltrationBrownianReal (hB : IsFiltrationBrownianReal 𝓕 P B) (t : ℝ≥0)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (B t) p P :=
  (hB.isBrownianReal.toIsPreBrownianReal.hasLaw_eval t).memLp (memLp_id_gaussianReal' p hp)

private lemma indep_increment_of_isFiltrationBrownianReal [IsProbabilityMeasure P]
    (hB : IsFiltrationBrownianReal 𝓕 P B) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P :=
  (Kallenberg.hasIndepFutureIncrements_iff_forall_le.1 hB.hasIndepFutureIncrements).2 s t hst

private lemma condExp_comp_eq_integral_of_indep [IsProbabilityMeasure P] {s : ℝ≥0} {X : Ω → ℝ}
    {μ : Measure ℝ} (hXm : Measurable X) (hXlaw : HasLaw X μ P)
    (hXind : Indep (MeasurableSpace.comap X inferInstance) (𝓕 s) P)
    {f : ℝ → ℝ} (hf : Measurable f) :
    P[fun ω => f (X ω) | 𝓕 s] =ᵐ[P] fun _ => ∫ x, f x ∂μ := by
  have hsm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω => f (X ω)) :=
    (hf.comp (comap_measurable X)).stronglyMeasurable
  have h := condExp_indep_eq (μ := P) (m₁ := MeasurableSpace.comap X inferInstance)
    (m₂ := 𝓕 s) (f := fun ω => f (X ω)) hXm.comap_le (𝓕.le s) hsm hXind
  refine h.trans (.of_forall fun _ => ?_)
  simpa [Function.comp_def] using hXlaw.integral_comp hf.aestronglyMeasurable

private lemma condExp_sub_powers [IsProbabilityMeasure P] (hB : IsFiltrationBrownianReal 𝓕 P B)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (P[fun ω => B t ω - B s ω | 𝓕 s] =ᵐ[P] fun _ => 0) ∧
      (P[fun ω => (B t ω - B s ω) ^ 2 | 𝓕 s] =ᵐ[P] fun _ => ((t - s : ℝ≥0) : ℝ)) ∧
        (P[fun ω => (B t ω - B s ω) ^ 3 | 𝓕 s] =ᵐ[P] fun _ => 0) ∧
          (P[fun ω => (B t ω - B s ω) ^ 4 | 𝓕 s] =ᵐ[P] fun _ => 3 * ((t - s : ℝ≥0) : ℝ) ^ 2) := by
  let D : Ω → ℝ := fun ω => B t ω - B s ω
  have hDm : Measurable D := (measurable_of_isFiltrationBrownianReal hB t).sub
    (measurable_of_isFiltrationBrownianReal hB s)
  have hDlaw : HasLaw D (gaussianReal 0 (t - s)) P :=
    hasLaw_increment_of_isBrownianReal hB.isBrownianReal hst
  have hDind : Indep (MeasurableSpace.comap D inferInstance) (𝓕 s) P :=
    indep_increment_of_isFiltrationBrownianReal hB hst
  have hD1 : P[D | 𝓕 s] =ᵐ[P] fun _ => 0 := by
    have h := condExp_comp_eq_integral_of_indep (P := P) (𝓕 := 𝓕) (s := s)
      hDm hDlaw hDind measurable_id
    simpa using h
  have hD2 : P[fun ω => D ω ^ 2 | 𝓕 s] =ᵐ[P] fun _ => ((t - s : ℝ≥0) : ℝ) := by
    have h := condExp_comp_eq_integral_of_indep (P := P) (𝓕 := 𝓕) (s := s)
      hDm hDlaw hDind (f := fun x : ℝ => x ^ 2) (by fun_prop)
    refine h.trans (.of_forall fun _ => ?_)
    have hv := variance_of_integral_eq_zero (μ := gaussianReal 0 (t - s)) (X := id)
      aemeasurable_id (by simp)
    rw [variance_id_gaussianReal] at hv
    exact hv.symm
  have hD3 : P[fun ω => D ω ^ 3 | 𝓕 s] =ᵐ[P] fun _ => 0 := by
    have h := condExp_comp_eq_integral_of_indep (P := P) (𝓕 := 𝓕) (s := s)
      hDm hDlaw hDind (f := fun x : ℝ => x ^ 3) (by fun_prop)
    simpa [integral_pow_three_gaussianReal] using h
  have hD4 : P[fun ω => D ω ^ 4 | 𝓕 s] =ᵐ[P] fun _ => 3 * ((t - s : ℝ≥0) : ℝ) ^ 2 := by
    have h := condExp_comp_eq_integral_of_indep (P := P) (𝓕 := 𝓕) (s := s)
      hDm hDlaw hDind (f := fun x : ℝ => x ^ 4) (by fun_prop)
    refine h.trans (.of_forall fun _ => ?_)
    rw [integral_pow_four_gaussianReal]
  exact ⟨by simpa [D] using hD1, by simpa [D] using hD2,
    by simpa [D] using hD3, by simpa [D] using hD4⟩

private lemma condExp_const_mul_eq_zero {s : ℝ≥0} {c : ℝ} {g : Ω → ℝ}
    (hg : P[g | 𝓕 s] =ᵐ[P] fun _ => 0) :
    P[fun ω => c * g ω | 𝓕 s] =ᵐ[P] fun _ => 0 := by
  have h := condExp_smul (μ := P) (m := 𝓕 s) c g
  have hfun : (fun ω => c * g ω) = c • g := by
    funext ω
    simp [Pi.smul_apply]
  rw [hfun]
  refine h.trans ?_
  filter_upwards [hg] with ω hω
  simp [hω]

/-! ### Optional sampling at a bounded stopping time -/

/-- For a continuous martingale starting from `0` almost surely, the stopped value at the minimum of
a stopping time and a fixed time has integral `0` and is integrable. -/
private lemma stoppedValue_min_integral_eq_zero [IsProbabilityMeasure P] {M : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} (hM : Martingale M 𝓕 P) (hcont : ∀ᵐ ω ∂P, Continuous fun s => M s ω)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    Integrable (stoppedValue M (fun ω => min (t : WithTop ℝ≥0) (τ ω))) P ∧
      ∫ ω, stoppedValue M (fun ω => min (t : WithTop ℝ≥0) (τ ω)) ω ∂P = 0 := by
  let σ : Ω → WithTop ℝ≥0 := fun ω => min (t : WithTop ℝ≥0) (τ ω)
  have hσ : IsStoppingTime 𝓕 σ := (isStoppingTime_const 𝓕 t).min hτ
  have hσ_le : ∀ ω, σ ω ≤ (t : WithTop ℝ≥0) := fun ω => min_le_left _ _
  have hσ_weak : IsWeaklyOptional 𝓕 σ := fun s _ => hσ.measurableSet_lt s
  obtain ⟨ρ, hρ_stop, hρ_count, hρ_spec⟩ := Kallenberg.exists_isStoppingTime_antitone hσ_weak
  let η : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (ρ n ω) (t : WithTop ℝ≥0)
  have hη_stop (n : ℕ) : IsStoppingTime 𝓕 (η n) := (hρ_stop n).min_const t
  have hη_count (n : ℕ) : (Set.range (η n)).Countable := by
    refine ((hρ_count n).image fun x : WithTop ℝ≥0 => min x (t : WithTop ℝ≥0)).mono ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨ρ n ω, ⟨ω, rfl⟩, rfl⟩
  have hη_le (n : ℕ) (ω : Ω) : η n ω ≤ (t : WithTop ℝ≥0) := min_le_right _ _
  have hη_ge (n : ℕ) (ω : Ω) : σ ω ≤ η n ω := by
    have hρ_ge : σ ω ≤ ρ n ω :=
      le_of_tendsto (hρ_spec ω).2
        (Eventually.mono (eventually_ge_atTop n) fun m hm => (hρ_spec ω).1 hm)
    exact le_min hρ_ge (hσ_le ω)
  have hη_tend (ω : Ω) : Tendsto (fun n => η n ω) atTop (𝓝 (σ ω)) := by
    have hmin := (hρ_spec ω).2.min (tendsto_const_nhds (x := (t : WithTop ℝ≥0)))
    have hmin_eq : min (σ ω) (t : WithTop ℝ≥0) = σ ω := min_eq_left (hσ_le ω)
    rw [hmin_eq] at hmin
    simpa [η] using hmin
  have hcond (n : ℕ) : stoppedValue M (η n) =ᵐ[P] P[M t | (hη_stop n).measurableSpace] :=
    MeasureTheory.Martingale.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      hM (hη_stop n) (hη_le n) (hη_count n)
  have hUI_cond : UniformIntegrable (fun n => P[M t | (hη_stop n).measurableSpace]) 1 P :=
    (hM.integrable t).uniformIntegrable_condExp (fun n => (hη_stop n).measurableSpace_le)
  have hUI_f : UniformIntegrable (fun n => stoppedValue M (η n)) 1 P :=
    (uniformIntegrable_congr_ae (f := fun n => P[M t | (hη_stop n).measurableSpace])
      (g := fun n => stoppedValue M (η n)) (fun n => (hcond n).symm)).1 hUI_cond
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => stoppedValue M (η n) ω) atTop
      (𝓝 (stoppedValue M σ ω)) := by
    filter_upwards [hcont] with ω hω
    have hσfin : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hσ_le ω)
    have hunten : Tendsto (fun n => (η n ω).untopA) atTop (𝓝 ((σ ω).untopA)) :=
      (WithTop.tendsto_untopA hσfin).comp (hη_tend ω)
    have hcomp := (hω.tendsto ((σ ω).untopA)).comp hunten
    simpa [stoppedValue, Function.comp_def] using hcomp
  have hmem : MemLp (stoppedValue M σ) 1 P := hUI_f.memLp_of_ae_tendsto hconv
  have hL1 : Tendsto (fun n => eLpNorm (stoppedValue M (η n) - stoppedValue M σ) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => hUI_f.aestronglyMeasurable n) hmem hUI_f.1 hconv
  have hGint : Integrable (stoppedValue M σ) P := memLp_one_iff_integrable.mp hmem
  have hInt_tend : Tendsto (fun n => ∫ ω, stoppedValue M (η n) ω ∂P) atTop
      (𝓝 (∫ ω, stoppedValue M σ ω ∂P)) :=
    tendsto_integral_of_L1' _ (Eventually.of_forall fun n => memLp_one_iff_integrable.mp (hUI_f.memLp n)) hL1
  have hint_eq (n : ℕ) : ∫ ω, stoppedValue M (η n) ω ∂P = ∫ ω, M 0 ω ∂P := by
    calc
      ∫ ω, stoppedValue M (η n) ω ∂P =
          ∫ ω, (P[M t | (hη_stop n).measurableSpace]) ω ∂P :=
        integral_congr_ae (hcond n)
      _ = ∫ ω, M t ω ∂P := integral_condExp (hη_stop n).measurableSpace_le
      _ = ∫ ω, (P[M t | 𝓕 0]) ω ∂P := (integral_condExp (𝓕.le 0)).symm
      _ = ∫ ω, M 0 ω ∂P := integral_congr_ae (hM.condExp_ae_eq zero_le)
  have hM0int : ∫ ω, M 0 ω ∂P = 0 := by
    rw [integral_congr_ae hM0, integral_zero]
  have htend0 : Tendsto (fun n => ∫ ω, stoppedValue M (η n) ω ∂P) atTop (𝓝 0) := by
    rw [show (fun n => ∫ ω, stoppedValue M (η n) ω ∂P) = fun _ => ∫ ω, M 0 ω ∂P from
      funext hint_eq, hM0int]
    exact tendsto_const_nhds
  have hlim_eq : ∫ ω, stoppedValue M σ ω ∂P = 0 := tendsto_nhds_unique hInt_tend htend0
  exact ⟨hGint, hlim_eq⟩

/-! ### Lemma 22.2: three Brownian martingales -/

/-- [kallenberg2021], Lemma 22.2: for an `𝓕`-Brownian motion `B`, the processes `B_t`, `B_t² - t`
and `B_t⁴ - 6 t B_t² + 3 t²` are `𝓕`-martingales. The filtration induced by `B` is a special case.
-/
theorem martingale_and_sq_sub_and_pow_four_of_isFiltrationBrownianReal
    (hB : IsFiltrationBrownianReal 𝓕 P B) :
    Martingale B 𝓕 P ∧ Martingale (fun t ω => B t ω ^ 2 - (t : ℝ)) 𝓕 P ∧
      Martingale (fun t ω => B t ω ^ 4 - 6 * (t : ℝ) * B t ω ^ 2 + 3 * (t : ℝ) ^ 2) 𝓕 P := by
  have : IsProbabilityMeasure P :=
    (hB.isBrownianReal.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hadapted : Adapted 𝓕 B := hB.hasIndepFutureIncrements.adapted
  let M2 : ℝ≥0 → Ω → ℝ := fun t ω => B t ω ^ 2 - (t : ℝ)
  let M3 : ℝ≥0 → Ω → ℝ := fun t ω => B t ω ^ 4 - 6 * (t : ℝ) * B t ω ^ 2 + 3 * (t : ℝ) ^ 2
  have hstrong1 : StronglyAdapted 𝓕 B := hadapted.stronglyAdapted
  have hstrong2 : StronglyAdapted 𝓕 M2 := by
    intro t
    exact (((hadapted t).pow_const 2).sub
      (measurable_const : Measurable[𝓕 t] fun _ : Ω => (t : ℝ))).stronglyMeasurable
  have hstrong3 : StronglyAdapted 𝓕 M3 := by
    intro t
    have hpow4 : Measurable[𝓕 t] fun ω => B t ω ^ 4 := (hadapted t).pow_const 4
    have hpow2 : Measurable[𝓕 t] fun ω => B t ω ^ 2 := (hadapted t).pow_const 2
    have h1 : Measurable[𝓕 t] fun ω => (6 * (t : ℝ)) * B t ω ^ 2 :=
      hpow2.const_mul (6 * (t : ℝ))
    have h2 : Measurable[𝓕 t] fun _ : Ω => 3 * (t : ℝ) ^ 2 := measurable_const
    exact ((hpow4.sub h1).add h2).stronglyMeasurable
  have hcond1 (s t : ℝ≥0) (hst : s ≤ t) : P[B t | 𝓕 s] =ᵐ[P] B s := by
    let D : Ω → ℝ := fun ω => B t ω - B s ω
    have hpow := condExp_sub_powers hB hst
    have hDcond : P[D | 𝓕 s] =ᵐ[P] fun _ => 0 := by simpa [D] using hpow.1
    have hDlaw : HasLaw D (gaussianReal 0 (t - s)) P :=
      hasLaw_increment_of_isBrownianReal hB.isBrownianReal hst
    have hDmem : MemLp D 2 P := hDlaw.memLp (memLp_id_gaussianReal' 2 (by norm_num))
    have hD_int : Integrable D P := hDmem.integrable (by norm_num)
    have hBs_int : Integrable (B s) P :=
      (memLp_of_isFiltrationBrownianReal hB s (p := 2) (by norm_num)).integrable (by norm_num)
    have hBs_cond : P[B s | 𝓕 s] = B s :=
      condExp_of_stronglyMeasurable (𝓕.le s) (hstrong1 s) hBs_int
    have hsplit : B t = D + B s := by
      funext ω; simp [D]
    have hadd : P[B t | 𝓕 s] =ᵐ[P] P[D | 𝓕 s] + P[B s | 𝓕 s] := by
      rw [hsplit]
      exact condExp_add hD_int hBs_int (𝓕 s) (μ := P)
    refine hadd.trans ?_
    filter_upwards [hDcond, hBs_cond.eventuallyEq] with ω hω1 hω2
    simp [hω1, hω2]
  have hcond2 (s t : ℝ≥0) (hst : s ≤ t) : P[M2 t | 𝓕 s] =ᵐ[P] M2 s := by
    let D : Ω → ℝ := fun ω => B t ω - B s ω
    have hpow := condExp_sub_powers hB hst
    have hDcond : P[D | 𝓕 s] =ᵐ[P] fun _ => 0 := by simpa [D] using hpow.1
    have hD2cond : P[fun ω => D ω ^ 2 | 𝓕 s] =ᵐ[P] fun _ => ((t - s : ℝ≥0) : ℝ) := by
      simpa [D] using hpow.2.1
    have hadapt_s := hadapted s
    have hDlaw : HasLaw D (gaussianReal 0 (t - s)) P :=
      hasLaw_increment_of_isBrownianReal hB.isBrownianReal hst
    have hDmem4 : MemLp D 4 P := hDlaw.memLp (memLp_id_gaussianReal' 4 (by norm_num))
    have hDmem2 : MemLp D 2 P := hDlaw.memLp (memLp_id_gaussianReal' 2 (by norm_num))
    have hD_int : Integrable D P := hDmem2.integrable (by norm_num)
    have hD2_int : Integrable (fun ω => D ω ^ 2) P :=
      (memLp_sq_of_memLp_four hDmem4).integrable (by norm_num)
    have hBs2_mem : MemLp (fun ω => B s ω ^ 2) 2 P :=
      memLp_sq_of_memLp_four (memLp_of_isFiltrationBrownianReal hB s (p := 4) (by norm_num))
    have hBs2_int : Integrable (fun ω => B s ω ^ 2) P := hBs2_mem.integrable (by norm_num)
    have hBs_mem2 : MemLp (B s) 2 P :=
      memLp_of_isFiltrationBrownianReal hB s (p := 2) (by norm_num)
    have hBsD_int : Integrable (fun ω => B s ω * D ω) P :=
      MemLp.integrable_mul hBs_mem2 hDmem2
    have hBsD2_int : Integrable (fun ω => 2 * B s ω * D ω) P := by
      convert hBsD_int.const_mul 2 using 1
      funext ω; ring
    have hself_int : Integrable (M2 s) P := by
      have h : M2 s = fun ω => B s ω ^ 2 - (s : ℝ) := rfl
      rw [h]
      exact hBs2_int.sub (integrable_const _)
    have hself : P[M2 s | 𝓕 s] = M2 s :=
      condExp_of_stronglyMeasurable (𝓕.le s) (hstrong2 s) hself_int
    have hBsD_cond : P[fun ω => 2 * B s ω * D ω | 𝓕 s] =ᵐ[P] fun _ => 0 := by
      have hmul := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓕 s)
        (f := fun ω => 2 * B s ω) (g := D)
        (hadapt_s.const_mul 2).stronglyMeasurable hBsD2_int hD_int
      change P[(fun ω => 2 * B s ω) * D | 𝓕 s] =ᵐ[P] fun _ => 0
      filter_upwards [hmul, hDcond] with ω hω1 hω2
      simp [hω1, hω2]
    have hD2sub_int : Integrable (fun ω => D ω ^ 2 - ((t - s : ℝ≥0) : ℝ)) P :=
      hD2_int.sub (integrable_const _)
    have hD2sub_cond : P[fun ω => D ω ^ 2 - ((t - s : ℝ≥0) : ℝ) | 𝓕 s] =ᵐ[P] fun _ => 0 := by
      have hsub := condExp_sub hD2_int (integrable_const ((t - s : ℝ≥0) : ℝ)) (𝓕 s) (μ := P)
      have hconst : P[(fun _ : Ω => ((t - s : ℝ≥0) : ℝ)) | 𝓕 s] =
          fun _ : Ω => ((t - s : ℝ≥0) : ℝ) :=
        condExp_const (𝓕.le s) ((t - s : ℝ≥0) : ℝ) (μ := P)
      refine hsub.trans ?_
      filter_upwards [hconst.eventuallyEq, hD2cond] with ω hc hd
      simp [hc, hd]
    have hsplit : M2 t = M2 s + ((fun ω => 2 * B s ω * D ω) + fun ω => D ω ^ 2 - ((t - s : ℝ≥0) : ℝ)) := by
      funext ω
      rw [NNReal.coe_sub hst]
      simp [M2, D]
      ring
    have hadd1 : P[M2 t | 𝓕 s] =ᵐ[P] P[M2 s | 𝓕 s] +
        P[(fun ω => 2 * B s ω * D ω) + fun ω => D ω ^ 2 - ((t - s : ℝ≥0) : ℝ) | 𝓕 s] := by
      rw [hsplit]
      exact condExp_add hself_int (hBsD2_int.add hD2sub_int) (𝓕 s) (μ := P)
    have hadd2 : P[(fun ω => 2 * B s ω * D ω) + fun ω => D ω ^ 2 - ((t - s : ℝ≥0) : ℝ) | 𝓕 s] =ᵐ[P]
        P[fun ω => 2 * B s ω * D ω | 𝓕 s] + P[fun ω => D ω ^ 2 - ((t - s : ℝ≥0) : ℝ) | 𝓕 s] :=
      condExp_add hBsD2_int hD2sub_int (𝓕 s) (μ := P)
    refine hadd1.trans ?_
    filter_upwards [hadd2, hself.eventuallyEq, hBsD_cond, hD2sub_cond] with ω h12 h0 h1 h2
    simp [h12, h0, h1, h2]
  have hcond3 (s t : ℝ≥0) (hst : s ≤ t) : P[M3 t | 𝓕 s] =ᵐ[P] M3 s := by
    let D : Ω → ℝ := fun ω => B t ω - B s ω
    let T1 : Ω → ℝ := fun ω => 4 * (B s ω ^ 3 * D ω)
    let T2 : Ω → ℝ := fun ω => B s ω * (4 * D ω ^ 3 - 12 * (t : ℝ) * D ω)
    let T3 : Ω → ℝ := fun ω => (6 * B s ω ^ 2 - 6 * (t : ℝ)) * (D ω ^ 2 - ((t - s : ℝ≥0) : ℝ))
    let T4 : Ω → ℝ := fun ω => D ω ^ 4 - 3 * ((t - s : ℝ≥0) : ℝ) ^ 2
    have hpow := condExp_sub_powers hB hst
    have hDcond1 : P[D | 𝓕 s] =ᵐ[P] fun _ => 0 := by simpa [D] using hpow.1
    have hDcond2 : P[fun ω => D ω ^ 2 | 𝓕 s] =ᵐ[P] fun _ => ((t - s : ℝ≥0) : ℝ) := by
      simpa [D] using hpow.2.1
    have hDcond3 : P[fun ω => D ω ^ 3 | 𝓕 s] =ᵐ[P] fun _ => 0 := by
      simpa [D] using hpow.2.2.1
    have hDcond4 : P[fun ω => D ω ^ 4 | 𝓕 s] =ᵐ[P] fun _ => 3 * ((t - s : ℝ≥0) : ℝ) ^ 2 := by
      simpa [D] using hpow.2.2.2
    have hadapt_s := hadapted s
    have hDlaw : HasLaw D (gaussianReal 0 (t - s)) P :=
      hasLaw_increment_of_isBrownianReal hB.isBrownianReal hst
    have hDmem6 : MemLp D 6 P := hDlaw.memLp (memLp_id_gaussianReal' 6 (by norm_num))
    have hDmem4 : MemLp D 4 P := hDlaw.memLp (memLp_id_gaussianReal' 4 (by norm_num))
    have hDmem2 : MemLp D 2 P := hDlaw.memLp (memLp_id_gaussianReal' 2 (by norm_num))
    have hBs_mem6 : MemLp (B s) 6 P :=
      memLp_of_isFiltrationBrownianReal hB s (p := 6) (by norm_num)
    have hBs_mem4 : MemLp (B s) 4 P :=
      memLp_of_isFiltrationBrownianReal hB s (p := 4) (by norm_num)
    have hBs_mem2 : MemLp (B s) 2 P :=
      memLp_of_isFiltrationBrownianReal hB s (p := 2) (by norm_num)
    have hD_int : Integrable D P := hDmem2.integrable (by norm_num)
    have hD2_int : Integrable (fun ω => D ω ^ 2) P :=
      (memLp_sq_of_memLp_four hDmem4).integrable (by norm_num)
    have hD3_int : Integrable (fun ω => D ω ^ 3) P :=
      (memLp_cube_of_memLp_six hDmem6).integrable (by norm_num)
    have hD4_int : Integrable (fun ω => D ω ^ 4) P := by
      have h := (memLp_sq_of_memLp_four hDmem4).integrable_sq
      convert h using 1
      funext ω
      ring
    have hBs2_mem : MemLp (fun ω => B s ω ^ 2) 2 P := memLp_sq_of_memLp_four hBs_mem4
    have hBs2_int : Integrable (fun ω => B s ω ^ 2) P := hBs2_mem.integrable (by norm_num)
    have hBs3_mem : MemLp (fun ω => B s ω ^ 3) 2 P := memLp_cube_of_memLp_six hBs_mem6
    have hBs4_int : Integrable (fun ω => B s ω ^ 4) P := by
      have h := hBs2_mem.integrable_sq
      convert h using 1
      funext ω
      ring
    have hBsD_int : Integrable (fun ω => B s ω * D ω) P :=
      MemLp.integrable_mul hBs_mem2 hDmem2
    have hBs3D_int : Integrable (fun ω => B s ω ^ 3 * D ω) P :=
      MemLp.integrable_mul hBs3_mem hDmem2
    have hBsD3_int : Integrable (fun ω => B s ω * D ω ^ 3) P :=
      MemLp.integrable_mul hBs_mem2 (memLp_cube_of_memLp_six hDmem6)
    have hBs2D2_int : Integrable (fun ω => B s ω ^ 2 * D ω ^ 2) P :=
      MemLp.integrable_mul hBs2_mem (memLp_sq_of_memLp_four hDmem4)
    have hBsD_cond : P[fun ω => B s ω * D ω | 𝓕 s] =ᵐ[P] fun _ => 0 := by
      have hmul := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓕 s)
        (f := B s) (g := D) (hadapt_s.stronglyMeasurable) hBsD_int hD_int
      change P[B s * D | 𝓕 s] =ᵐ[P] fun _ => 0
      filter_upwards [hmul, hDcond1] with ω hω1 hω2
      simp [hω1, hω2]
    have hBsD3_cond : P[fun ω => B s ω * D ω ^ 3 | 𝓕 s] =ᵐ[P] fun _ => 0 := by
      have hmul := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓕 s)
        (f := B s) (g := fun ω => D ω ^ 3) (hadapt_s.stronglyMeasurable) hBsD3_int hD3_int
      change P[B s * (fun ω => D ω ^ 3) | 𝓕 s] =ᵐ[P] fun _ => 0
      filter_upwards [hmul, hDcond3] with ω hω1 hω2
      simp [hω1, hω2]
    have hBs3D_cond : P[fun ω => B s ω ^ 3 * D ω | 𝓕 s] =ᵐ[P] fun _ => 0 := by
      have hmul := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓕 s)
        (f := fun ω => B s ω ^ 3) (g := D)
        ((hadapt_s.pow_const 3).stronglyMeasurable) hBs3D_int hD_int
      change P[(fun ω => B s ω ^ 3) * D | 𝓕 s] =ᵐ[P] fun _ => 0
      filter_upwards [hmul, hDcond1] with ω hω1 hω2
      simp [hω1, hω2]
    have hBs2D2sub_int : Integrable (fun ω => B s ω ^ 2 * (D ω ^ 2 - ((t - s : ℝ≥0) : ℝ))) P := by
      have h : (fun ω => B s ω ^ 2 * (D ω ^ 2 - ((t - s : ℝ≥0) : ℝ))) =
          fun ω => B s ω ^ 2 * D ω ^ 2 - B s ω ^ 2 * ((t - s : ℝ≥0) : ℝ) := by
        funext ω; ring
      rw [h]
      exact hBs2D2_int.sub (hBs2_int.mul_const _)
    have hD2sub_int : Integrable (fun ω => D ω ^ 2 - ((t - s : ℝ≥0) : ℝ)) P :=
      hD2_int.sub (integrable_const _)
    have hD2sub_cond : P[fun ω => D ω ^ 2 - ((t - s : ℝ≥0) : ℝ) | 𝓕 s] =ᵐ[P] fun _ => 0 := by
      have hsub := condExp_sub hD2_int (integrable_const ((t - s : ℝ≥0) : ℝ)) (𝓕 s) (μ := P)
      have hconst : P[(fun _ : Ω => ((t - s : ℝ≥0) : ℝ)) | 𝓕 s] =
          fun _ : Ω => ((t - s : ℝ≥0) : ℝ) :=
        condExp_const (𝓕.le s) ((t - s : ℝ≥0) : ℝ) (μ := P)
      refine hsub.trans ?_
      filter_upwards [hconst.eventuallyEq, hDcond2] with ω hc hd
      simp [hc, hd]
    have hBs2D2sub_cond : P[fun ω => B s ω ^ 2 * (D ω ^ 2 - ((t - s : ℝ≥0) : ℝ)) | 𝓕 s] =ᵐ[P] fun _ => 0 := by
      have hmul := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓕 s)
        (f := fun ω => B s ω ^ 2) (g := fun ω => D ω ^ 2 - ((t - s : ℝ≥0) : ℝ))
        ((hadapt_s.pow_const 2).stronglyMeasurable) hBs2D2sub_int hD2sub_int
      change P[(fun ω => B s ω ^ 2) * (fun ω => D ω ^ 2 - ((t - s : ℝ≥0) : ℝ)) | 𝓕 s] =ᵐ[P]
        fun _ => 0
      filter_upwards [hmul, hD2sub_cond] with ω hω1 hω2
      simp [hω1, hω2]
    have hD4sub_int : Integrable (fun ω => D ω ^ 4 - 3 * ((t - s : ℝ≥0) : ℝ) ^ 2) P :=
      hD4_int.sub (integrable_const _)
    have hD4sub_cond : P[fun ω => D ω ^ 4 - 3 * ((t - s : ℝ≥0) : ℝ) ^ 2 | 𝓕 s] =ᵐ[P] fun _ => 0 := by
      have hsub := condExp_sub hD4_int (integrable_const (3 * ((t - s : ℝ≥0) : ℝ) ^ 2)) (𝓕 s) (μ := P)
      have hconst : P[(fun _ : Ω => 3 * ((t - s : ℝ≥0) : ℝ) ^ 2) | 𝓕 s] =
          fun _ : Ω => 3 * ((t - s : ℝ≥0) : ℝ) ^ 2 :=
        condExp_const (𝓕.le s) (3 * ((t - s : ℝ≥0) : ℝ) ^ 2) (μ := P)
      refine hsub.trans ?_
      filter_upwards [hconst.eventuallyEq, hDcond4] with ω hc hd
      simp [hc, hd]
    have hT1_int : Integrable T1 P := by
      change Integrable (fun ω => 4 * (B s ω ^ 3 * D ω)) P
      exact hBs3D_int.const_mul 4
    have hT2_int : Integrable T2 P := by
      change Integrable (fun ω => B s ω * (4 * D ω ^ 3 - 12 * (t : ℝ) * D ω)) P
      have h : (fun ω => B s ω * (4 * D ω ^ 3 - 12 * (t : ℝ) * D ω)) =
          fun ω => 4 * (B s ω * D ω ^ 3) - (12 * (t : ℝ)) * (B s ω * D ω) := by
        funext ω; ring
      rw [h]
      exact (hBsD3_int.const_mul 4).sub (hBsD_int.const_mul (12 * (t : ℝ)))
    have hT3_int : Integrable T3 P := by
      change Integrable (fun ω => (6 * B s ω ^ 2 - 6 * (t : ℝ)) *
        (D ω ^ 2 - ((t - s : ℝ≥0) : ℝ))) P
      have h : (fun ω => (6 * B s ω ^ 2 - 6 * (t : ℝ)) *
          (D ω ^ 2 - ((t - s : ℝ≥0) : ℝ))) =
          fun ω => 6 * (B s ω ^ 2 * (D ω ^ 2 - ((t - s : ℝ≥0) : ℝ))) -
            (6 * (t : ℝ)) * (D ω ^ 2 - ((t - s : ℝ≥0) : ℝ)) := by
        funext ω; ring
      rw [h]
      exact hBs2D2sub_int.const_mul 6 |>.sub (hD2sub_int.const_mul (6 * (t : ℝ)))

    have hT4_int : Integrable T4 P := by
      change Integrable (fun ω => D ω ^ 4 - 3 * ((t - s : ℝ≥0) : ℝ) ^ 2) P
      exact hD4sub_int
    have hself_int : Integrable (M3 s) P := by
      have h : M3 s = fun ω => B s ω ^ 4 - (6 * (s : ℝ)) * B s ω ^ 2 + (3 * (s : ℝ) ^ 2) := by
        funext ω; simp [M3]
      rw [h]
      exact (hBs4_int.sub (hBs2_int.const_mul (6 * (s : ℝ)))).add (integrable_const _)
    have hself : P[M3 s | 𝓕 s] = M3 s :=
      condExp_of_stronglyMeasurable (𝓕.le s) (hstrong3 s) hself_int
    have hT1_cond : P[T1 | 𝓕 s] =ᵐ[P] fun _ => 0 := by
      change P[fun ω => 4 * (B s ω ^ 3 * D ω) | 𝓕 s] =ᵐ[P] fun _ => 0
      exact condExp_const_mul_eq_zero (s := s) (c := 4) hBs3D_cond
    have hT2_cond : P[T2 | 𝓕 s] =ᵐ[P] fun _ => 0 := by
      have hfun : T2 = fun ω => 4 * (B s ω * D ω ^ 3) - (12 * (t : ℝ)) * (B s ω * D ω) := by
        funext ω; simp [T2]; ring
      have hsub := condExp_sub (hBsD3_int.const_mul 4) (hBsD_int.const_mul (12 * (t : ℝ))) (𝓕 s) (μ := P)
      have hc1 : P[fun ω => 4 * (B s ω * D ω ^ 3) | 𝓕 s] =ᵐ[P] fun _ => 0 :=
        condExp_const_mul_eq_zero (s := s) (c := 4) hBsD3_cond
      have hc2 : P[fun ω => (12 * (t : ℝ)) * (B s ω * D ω) | 𝓕 s] =ᵐ[P] fun _ => 0 :=
        condExp_const_mul_eq_zero (s := s) (c := 12 * (t : ℝ)) hBsD_cond
      have hlin : P[T2 | 𝓕 s] =ᵐ[P]
          P[fun ω => 4 * (B s ω * D ω ^ 3) | 𝓕 s] -
            P[fun ω => (12 * (t : ℝ)) * (B s ω * D ω) | 𝓕 s] := by
        rw [hfun]
        exact hsub
      refine hlin.trans ?_
      filter_upwards [hc1, hc2] with ω h1 h2
      simp [h1, h2]
    have hT3_cond : P[T3 | 𝓕 s] =ᵐ[P] fun _ => 0 := by
      have hf : StronglyMeasurable[𝓕 s] (fun ω => 6 * B s ω ^ 2 - 6 * (t : ℝ)) :=
        (((hadapt_s.pow_const 2).const_mul 6).sub
          (measurable_const : Measurable[𝓕 s] fun _ : Ω => 6 * (t : ℝ))).stronglyMeasurable
      have hmul := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓕 s)
        (f := fun ω => 6 * B s ω ^ 2 - 6 * (t : ℝ))
        (g := fun ω => D ω ^ 2 - ((t - s : ℝ≥0) : ℝ))
        hf hT3_int hD2sub_int
      change P[(fun ω => 6 * B s ω ^ 2 - 6 * (t : ℝ)) *
        (fun ω => D ω ^ 2 - ((t - s : ℝ≥0) : ℝ)) | 𝓕 s] =ᵐ[P] fun _ => 0
      filter_upwards [hmul, hD2sub_cond] with ω h1 h2
      simp [h1, h2]
    have hT4_cond : P[T4 | 𝓕 s] =ᵐ[P] fun _ => 0 := by
      simpa [T4] using hD4sub_cond
    have hpowM3 : M3 t = M3 s + T1 + T2 + T3 + T4 := by
      funext ω
      have hBD : B t ω = B s ω + D ω := by simp [D]
      simp only [M3, T1, T2, T3, T4, Pi.add_apply, hBD]
      rw [NNReal.coe_sub hst]
      ring
    have h12_int : Integrable (M3 s + T1 + T2) P := (hself_int.add hT1_int).add hT2_int
    have h123_int : Integrable (M3 s + T1 + T2 + T3) P := h12_int.add hT3_int
    have hstep4 : P[M3 t | 𝓕 s] =ᵐ[P] P[M3 s + T1 + T2 + T3 | 𝓕 s] + P[T4 | 𝓕 s] := by
      rw [hpowM3]
      exact condExp_add h123_int hT4_int (𝓕 s) (μ := P)
    have hstep3 : P[M3 s + T1 + T2 + T3 | 𝓕 s] =ᵐ[P]
        P[M3 s + T1 + T2 | 𝓕 s] + P[T3 | 𝓕 s] :=
      condExp_add h12_int hT3_int (𝓕 s) (μ := P)
    have hstep2 : P[M3 s + T1 + T2 | 𝓕 s] =ᵐ[P] P[M3 s + T1 | 𝓕 s] + P[T2 | 𝓕 s] :=
      condExp_add (hself_int.add hT1_int) hT2_int (𝓕 s) (μ := P)
    have hstep1 : P[M3 s + T1 | 𝓕 s] =ᵐ[P] P[M3 s | 𝓕 s] + P[T1 | 𝓕 s] :=
      condExp_add hself_int hT1_int (𝓕 s) (μ := P)
    refine hstep4.trans ?_
    filter_upwards [hstep3, hstep2, hstep1, hself.eventuallyEq, hT1_cond, hT2_cond, hT3_cond, hT4_cond] with
      ω h3 h2 h1 h0 ht1 ht2 ht3 ht4
    simp [h3, h2, h1, h0, ht1, ht2, ht3, ht4]
  refine ⟨⟨hstrong1, fun s t hst => hcond1 s t hst⟩, ?_, ?_⟩
  · refine ⟨hstrong2, fun s t hst => hcond2 s t hst⟩
  · refine ⟨hstrong3, fun s t hst => hcond3 s t hst⟩

private lemma withTop_eq_coe_untopD {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : τ ω < ⊤) :
    τ ω = ((WithTop.untopD (0 : ℝ≥0) (τ ω) : ℝ≥0) : WithTop ℝ≥0) := by
  cases hτ : τ ω with
  | top => simp [hτ] at h
  | coe r => rw [WithTop.untopD_coe]

private lemma tendsto_min_nat_nnreal (r : ℝ≥0) :
    Tendsto (fun n : ℕ => min (n : ℝ≥0) r) atTop (𝓝 r) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (r : ℝ)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [min_eq_right]
  exact_mod_cast (le_of_lt hN).trans (Nat.cast_le.mpr hn)

/-- [kallenberg2021], Lemma 22.3: let `B` be an `𝓕`-Brownian motion and `τ` an `𝓕`-optional time
such that the stopped process `B^τ` is bounded: one constant bounds all its values, almost surely.
Then `τ` is almost surely finite, `E B_τ = 0`, `E τ = E B_τ²` and `E τ² ≤ 4 E B_τ⁴`. The finiteness
of `τ` gives a meaning to `B_τ`. -/
theorem integral_stoppedValue_eq_zero_and_lintegral_eq_of_isFiltrationBrownianReal
    (hB : IsFiltrationBrownianReal 𝓕 P B) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {C : ℝ} (hC : ∀ᵐ ω ∂P, ∀ t, |stoppedProcess B τ t ω| ≤ C) :
    (∀ᵐ ω ∂P, τ ω < ⊤) ∧ Integrable (stoppedValue B τ) P ∧ ∫ ω, stoppedValue B τ ω ∂P = 0 ∧
      ∫⁻ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ∂P = ∫⁻ ω, ‖stoppedValue B τ ω‖ₑ ^ 2 ∂P ∧
        ∫⁻ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P ≤ 4 * ∫⁻ ω, ‖stoppedValue B τ ω‖ₑ ^ 4 ∂P := by
  have : IsProbabilityMeasure P :=
    (hB.isBrownianReal.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let M2 : ℝ≥0 → Ω → ℝ := fun t ω => B t ω ^ 2 - (t : ℝ)
  let M3 : ℝ≥0 → Ω → ℝ := fun t ω => B t ω ^ 4 - 6 * (t : ℝ) * B t ω ^ 2 + 3 * (t : ℝ) ^ 2
  let st : ℝ≥0 → Ω → ℝ := fun t ω => ((min (t : WithTop ℝ≥0) (τ ω)).untopA : ℝ)
  let tr : Ω → ℝ := fun ω => (((τ ω).untopD 0 : ℝ≥0) : ℝ)
  have hM := martingale_and_sq_sub_and_pow_four_of_isFiltrationBrownianReal hB
  have hM1 : Martingale B 𝓕 P := hM.1
  have hM2 : Martingale M2 𝓕 P := hM.2.1
  have hM3 : Martingale M3 𝓕 P := hM.2.2
  have hcontB : ∀ᵐ ω ∂P, Continuous fun s => B s ω := hB.isBrownianReal.cont
  have hcontM2 : ∀ᵐ ω ∂P, Continuous fun s => M2 s ω := by
    filter_upwards [hcontB] with ω hω
    have hc : Continuous fun s : ℝ≥0 => (s : ℝ) := NNReal.continuous_coe
    have hterm : Continuous fun s : ℝ≥0 => B s ω ^ 2 - (s : ℝ) := (hω.pow 2).sub hc
    simpa [M2] using hterm
  have hcontM3 : ∀ᵐ ω ∂P, Continuous fun s => M3 s ω := by
    filter_upwards [hcontB] with ω hω
    have hc : Continuous fun s : ℝ≥0 => (s : ℝ) := NNReal.continuous_coe
    have hterm : Continuous fun s : ℝ≥0 => B s ω ^ 4 - 6 * (s : ℝ) * B s ω ^ 2 + 3 * (s : ℝ) ^ 2 :=
      ((hω.pow 4).sub ((hc.const_mul 6).mul (hω.pow 2))).add ((hc.pow 2).const_mul 3)
    simpa [M3] using hterm
  have h0B : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.isBrownianReal.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have h0M2 : ∀ᵐ ω ∂P, M2 0 ω = 0 := by
    filter_upwards [h0B] with ω hω
    simp [M2, hω]
  have h0M3 : ∀ᵐ ω ∂P, M3 0 ω = 0 := by
    filter_upwards [h0B] with ω hω
    simp [M3, hω]
  have hC' : ∀ᵐ ω ∂P, 0 ≤ C ∧ ∀ t, |stoppedProcess B τ t ω| ≤ C := by
    filter_upwards [hC] with ω hω
    exact ⟨(abs_nonneg _).trans (hω 0), hω⟩
  have hI1 (t : ℝ≥0) : Integrable (stoppedProcess B τ t) P := by
    change Integrable (stoppedValue B fun ω => min (t : WithTop ℝ≥0) (τ ω)) P
    exact (stoppedValue_min_integral_eq_zero hM1 hcontB h0B hτ t).1
  have hI1_zero (t : ℝ≥0) : ∫ ω, stoppedProcess B τ t ω ∂P = 0 := by
    change ∫ ω, stoppedValue B (fun ω => min (t : WithTop ℝ≥0) (τ ω)) ω ∂P = 0
    exact (stoppedValue_min_integral_eq_zero hM1 hcontB h0B hτ t).2
  have hI2 (t : ℝ≥0) :
      Integrable (stoppedValue M2 fun ω => min (t : WithTop ℝ≥0) (τ ω)) P :=
    (stoppedValue_min_integral_eq_zero hM2 hcontM2 h0M2 hτ t).1
  have hI2_zero (t : ℝ≥0) :
      ∫ ω, stoppedValue M2 (fun ω => min (t : WithTop ℝ≥0) (τ ω)) ω ∂P = 0 :=
    (stoppedValue_min_integral_eq_zero hM2 hcontM2 h0M2 hτ t).2
  have hI3 (t : ℝ≥0) :
      Integrable (stoppedValue M3 fun ω => min (t : WithTop ℝ≥0) (τ ω)) P :=
    (stoppedValue_min_integral_eq_zero hM3 hcontM3 h0M3 hτ t).1
  have hI3_zero (t : ℝ≥0) :
      ∫ ω, stoppedValue M3 (fun ω => min (t : WithTop ℝ≥0) (τ ω)) ω ∂P = 0 :=
    (stoppedValue_min_integral_eq_zero hM3 hcontM3 h0M3 hτ t).2
  have hSqBound (t : ℝ≥0) : ∀ᵐ ω ∂P, ‖(stoppedProcess B τ t ω) ^ 2‖ ≤ C ^ 2 := by
    filter_upwards [hC'] with ω hω
    have hb : |stoppedProcess B τ t ω| ≤ C := hω.2 t
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hSqInt (t : ℝ≥0) : Integrable (fun ω => (stoppedProcess B τ t ω) ^ 2) P := by
    have hmeas : AEStronglyMeasurable (fun ω => (stoppedProcess B τ t ω) ^ 2) P :=
      (hI1 t).aestronglyMeasurable.pow 2
    exact memLp_one_iff_integrable.mp (MemLp.of_bound hmeas (C ^ 2) (hSqBound t))
  have hPow4Bound (t : ℝ≥0) : ∀ᵐ ω ∂P, ‖(stoppedProcess B τ t ω) ^ 4‖ ≤ C ^ 4 := by
    filter_upwards [hC'] with ω hω
    have hb : |stoppedProcess B τ t ω| ≤ C := hω.2 t
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 4
  have hPow4Int (t : ℝ≥0) : Integrable (fun ω => (stoppedProcess B τ t ω) ^ 4) P := by
    have hmeas : AEStronglyMeasurable (fun ω => (stoppedProcess B τ t ω) ^ 4) P :=
      (hI1 t).aestronglyMeasurable.pow 4
    exact memLp_one_iff_integrable.mp (MemLp.of_bound hmeas (C ^ 4) (hPow4Bound t))
  have hval2 (t : ℝ≥0) :
      stoppedValue M2 (fun ω => min (t : WithTop ℝ≥0) (τ ω)) =
        fun ω => (stoppedProcess B τ t ω) ^ 2 - st t ω := by
    funext ω
    simp [M2, st, stoppedValue, stoppedProcess]
  have hst_int (t : ℝ≥0) : Integrable (st t) P := by
    have h : st t = (fun ω => (stoppedProcess B τ t ω) ^ 2) -
        stoppedValue M2 (fun ω => min (t : WithTop ℝ≥0) (τ ω)) := by
      funext ω
      rw [Pi.sub_apply, hval2 t]
      ring
    rw [h]
    exact (hSqInt t).sub (hI2 t)
  have hst_nonneg (t : ℝ≥0) : ∀ᵐ ω ∂P, 0 ≤ st t ω :=
    Eventually.of_forall fun ω => by simp [st]
  have hsq_eq (t : ℝ≥0) : ∫ ω, st t ω ∂P = ∫ ω, (stoppedProcess B τ t ω) ^ 2 ∂P := by
    have hz := hI2_zero t
    rw [hval2 t, integral_sub (hSqInt t) (hst_int t)] at hz
    linarith
  have hbound_st (t : ℝ≥0) : ∫ ω, st t ω ∂P ≤ C ^ 2 := by
    rw [hsq_eq t]
    have hmono : ∫ ω, (stoppedProcess B τ t ω) ^ 2 ∂P ≤ ∫ ω, (C ^ 2 : ℝ) ∂P := by
      refine integral_mono_ae (hSqInt t) (integrable_const _) ?_
      filter_upwards [hC'] with ω hω
      have hb : |stoppedProcess B τ t ω| ≤ C := hω.2 t
      rw [← sq_abs (stoppedProcess B τ t ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    simpa using hmono
  let A : Set Ω := {ω | τ ω = ⊤}
  have hA_meas : MeasurableSet A := by
    have hlt : MeasurableSet {ω | τ ω < ⊤} := by
      have hset : {ω | τ ω < ⊤} = ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro h
          cases hτω : τ ω with
          | top => simp [hτω] at h
          | coe r =>
            obtain ⟨n, hn⟩ := exists_nat_gt (r : ℝ)
            exact ⟨n, by exact_mod_cast le_of_lt hn⟩
        · rintro ⟨n, hn⟩
          exact lt_of_le_of_lt hn (WithTop.coe_lt_top (n : ℝ≥0))
      rw [hset]
      exact MeasurableSet.iUnion fun n =>
        (𝓕.le (n : ℝ≥0)) _ (hτ.measurableSet_le (n : ℝ≥0))
    have hcompl : MeasurableSet {ω | τ ω < ⊤}ᶜ := hlt.compl
    simpa [A, Set.compl_ofPred, not_lt, top_le_iff] using hcompl
  have hP_A_zero : P A = 0 := by
    by_contra hne
    have hApos : 0 < P A := pos_iff_ne_zero.mpr hne
    have hAreal_pos : 0 < P.real A := by
      rw [Measure.real]
      exact ENNReal.toReal_pos hne (measure_ne_top P A)
    let t0 : ℝ≥0 := ⟨C ^ 2 / P.real A + 1, by positivity⟩
    have ht_gt : C ^ 2 < (t0 : ℝ) * P.real A := by
      have ht_eq : (t0 : ℝ) = C ^ 2 / P.real A + 1 := rfl
      rw [ht_eq, add_mul, div_mul_cancel₀ _ hAreal_pos.ne', one_mul]
      linarith
    have hlow : (t0 : ℝ) * P.real A ≤ ∫ ω, st t0 ω ∂P := by
      have hpoint : ∀ ω, A.indicator (fun _ : Ω => (t0 : ℝ)) ω ≤ st t0 ω := by
        intro ω
        by_cases hω : ω ∈ A
        · have hτtop : τ ω = ⊤ := hω
          have hval : st t0 ω = (t0 : ℝ) := by
            simp only [st, hτtop]
            rw [min_eq_left le_top, WithTop.untopA_eq_untop WithTop.coe_ne_top]
            rfl
          rw [Set.indicator_of_mem hω, hval]
        · simp only [Set.indicator_of_notMem hω]
          exact NNReal.coe_nonneg _
      have hmono := integral_mono_ae ((integrable_const (t0 : ℝ)).indicator hA_meas) (hst_int t0)
        (Eventually.of_forall hpoint)
      have hIntInd : ∫ ω, A.indicator (fun _ : Ω => (t0 : ℝ)) ω ∂P = (t0 : ℝ) * P.real A := by
        rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul]
        ring
      rwa [hIntInd] at hmono
    have hb := hbound_st t0
    linarith
  have hτfin : ∀ᵐ ω ∂P, τ ω < ⊤ := by
    rw [ae_iff]
    have hset : {ω | ¬ τ ω < ⊤} = A := by
      ext ω; simp [A, not_lt, top_le_iff]
    rw [hset]
    exact hP_A_zero
  have hsr_tend : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => st (n : ℝ≥0) ω) atTop (𝓝 (tr ω)) := by
    filter_upwards [hτfin] with ω hτω
    let r : ℝ≥0 := (τ ω).untopD 0
    have hτcoeeq : τ ω = (r : WithTop ℝ≥0) := by
      simpa [r] using withTop_eq_coe_untopD (τ := τ) (ω := ω) hτω
    have hmin_eq (n : ℕ) : st (n : ℝ≥0) ω = ((min (n : ℝ≥0) r : ℝ≥0) : ℝ) := by
      have hnn : ((min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA : ℝ≥0) = min (n : ℝ≥0) r := by
        rw [hτcoeeq, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top]
        rfl
      simp only [st]
      exact congrArg (fun q : ℝ≥0 => (q : ℝ)) hnn
    have h := (NNReal.continuous_coe.tendsto r).comp (tendsto_min_nat_nnreal r)
    simpa [tr, r, hmin_eq, Function.comp_def] using h
  have hsr_mono : ∀ᵐ ω ∂P, Monotone fun n : ℕ => st (n : ℝ≥0) ω := by
    filter_upwards [hτfin] with ω hτω
    let r : ℝ≥0 := (τ ω).untopD 0
    have hτcoeeq : τ ω = (r : WithTop ℝ≥0) := by
      simpa [r] using withTop_eq_coe_untopD (τ := τ) (ω := ω) hτω
    have hmin_eq (n : ℕ) : st (n : ℝ≥0) ω = ((min (n : ℝ≥0) r : ℝ≥0) : ℝ) := by
      have hnn : ((min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA : ℝ≥0) = min (n : ℝ≥0) r := by
        rw [hτcoeeq, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top]
        rfl
      simp only [st]
      exact congrArg (fun q : ℝ≥0 => (q : ℝ)) hnn
    intro m n hmn
    dsimp only
    rw [hmin_eq m, hmin_eq n]
    exact_mod_cast (min_le_min_right r (by exact_mod_cast hmn : (m : ℝ≥0) ≤ (n : ℝ≥0)))
  have hconvB : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => stoppedProcess B τ (n : ℝ≥0) ω) atTop
      (𝓝 (stoppedValue B τ ω)) := by
    filter_upwards [hcontB, hτfin] with ω hcontω hτω
    let r : ℝ≥0 := (τ ω).untopD 0
    have hτcoeeq : τ ω = (r : WithTop ℝ≥0) := by
      simpa [r] using withTop_eq_coe_untopD (τ := τ) (ω := ω) hτω
    have hmin_eq (n : ℕ) : (min (n : WithTop ℝ≥0) (τ ω)).untopA = min (n : ℝ≥0) r := by
      change (min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA = min (n : ℝ≥0) r
      rw [hτcoeeq, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top]
      rfl
    have hτ_untop : (τ ω).untopA = r := by
      rw [hτcoeeq, WithTop.untopA_eq_untop WithTop.coe_ne_top]
      rfl
    have hmin_tend : Tendsto (fun n : ℕ => (min (n : WithTop ℝ≥0) (τ ω)).untopA) atTop
        (𝓝 r) := by
      simpa [hmin_eq] using tendsto_min_nat_nnreal r
    have hcomp := (hcontω.tendsto r).comp hmin_tend
    simpa [stoppedProcess, stoppedValue, Function.comp_def, hτ_untop] using hcomp
  have hstmB : AEStronglyMeasurable (stoppedValue B τ) P :=
    aestronglyMeasurable_of_tendsto_ae (μ := P) atTop
      (fun n : ℕ => (hI1 (n : ℝ≥0)).aestronglyMeasurable) hconvB
  have hbound_Bτ : ∀ᵐ ω ∂P, ‖stoppedValue B τ ω‖ ≤ C := by
    filter_upwards [hC', hconvB] with ω hCω hlimω
    have hlim_norm : Tendsto (fun n : ℕ => ‖stoppedProcess B τ (n : ℝ≥0) ω‖) atTop
        (𝓝 ‖stoppedValue B τ ω‖) := (continuous_norm.tendsto _).comp hlimω
    refine le_of_tendsto hlim_norm (Eventually.of_forall fun n => ?_)
    simpa [Real.norm_eq_abs] using hCω.2 (n : ℝ≥0)
  have h_int_Bτ : Integrable (stoppedValue B τ) P :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hstmB C hbound_Bτ)
  have hInt_tend_B : Tendsto (fun n : ℕ => ∫ ω, stoppedProcess B τ (n : ℝ≥0) ω ∂P) atTop
      (𝓝 (∫ ω, stoppedValue B τ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : Ω => C)
      (fun n => (hI1 (n : ℝ≥0)).aestronglyMeasurable) (integrable_const C) ?_ hconvB
    intro n
    filter_upwards [hC'] with ω hω
    simpa [Real.norm_eq_abs] using hω.2 (n : ℝ≥0)
  have hInt_B_zero : ∫ ω, stoppedValue B τ ω ∂P = 0 := by
    have hconst : (fun n : ℕ => ∫ ω, stoppedProcess B τ (n : ℝ≥0) ω ∂P) = fun _ => 0 := by
      funext n
      exact hI1_zero (n : ℝ≥0)
    rw [hconst] at hInt_tend_B
    exact tendsto_nhds_unique hInt_tend_B tendsto_const_nhds
  have h_int_Bτ_sq : Integrable (fun ω => (stoppedValue B τ ω) ^ 2) P := by
    have hmeas : AEStronglyMeasurable (fun ω => (stoppedValue B τ ω) ^ 2) P := hstmB.pow 2
    have hbound : ∀ᵐ ω ∂P, ‖(stoppedValue B τ ω) ^ 2‖ ≤ C ^ 2 := by
      filter_upwards [hbound_Bτ] with ω hω
      have hb : |stoppedValue B τ ω| ≤ C := by simpa [Real.norm_eq_abs] using hω
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    exact memLp_one_iff_integrable.mp (MemLp.of_bound hmeas (C ^ 2) hbound)
  have h_int_Bτ_pow4 : Integrable (fun ω => (stoppedValue B τ ω) ^ 4) P := by
    have hmeas : AEStronglyMeasurable (fun ω => (stoppedValue B τ ω) ^ 4) P := hstmB.pow 4
    have hbound : ∀ᵐ ω ∂P, ‖(stoppedValue B τ ω) ^ 4‖ ≤ C ^ 4 := by
      filter_upwards [hbound_Bτ] with ω hω
      have hb : |stoppedValue B τ ω| ≤ C := by simpa [Real.norm_eq_abs] using hω
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 4
    exact memLp_one_iff_integrable.mp (MemLp.of_bound hmeas (C ^ 4) hbound)
  have hconv_sq : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (stoppedProcess B τ (n : ℝ≥0) ω) ^ 2) atTop
      (𝓝 ((stoppedValue B τ ω) ^ 2)) := by
    filter_upwards [hconvB] with ω hω
    exact hω.pow 2
  have hsq_tend : Tendsto (fun n : ℕ => ∫ ω, (stoppedProcess B τ (n : ℝ≥0) ω) ^ 2 ∂P) atTop
      (𝓝 (∫ ω, (stoppedValue B τ ω) ^ 2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : Ω => C ^ 2)
      (fun n => (hSqInt (n : ℝ≥0)).aestronglyMeasurable) (integrable_const _) ?_ hconv_sq
    intro n
    exact hSqBound (n : ℝ≥0)
  have hconv4 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (stoppedProcess B τ (n : ℝ≥0) ω) ^ 4) atTop
      (𝓝 ((stoppedValue B τ ω) ^ 4)) := by
    filter_upwards [hconvB] with ω hω
    exact hω.pow 4
  have hD_tend : Tendsto (fun n : ℕ => ∫ ω, (stoppedProcess B τ (n : ℝ≥0) ω) ^ 4 ∂P) atTop
      (𝓝 (∫ ω, (stoppedValue B τ ω) ^ 4 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : Ω => C ^ 4)
      (fun n => (hPow4Int (n : ℝ≥0)).aestronglyMeasurable) (integrable_const _) ?_ hconv4
    intro n
    exact hPow4Bound (n : ℝ≥0)
  have hval3 (t : ℝ≥0) :
      stoppedValue M3 (fun ω => min (t : WithTop ℝ≥0) (τ ω)) =
        fun ω => (stoppedProcess B τ t ω) ^ 4 - 6 * st t ω * (stoppedProcess B τ t ω) ^ 2 +
          3 * (st t ω) ^ 2 := by
    funext ω
    simp only [M3, st, stoppedValue, stoppedProcess]
  have hstB2_int (t : ℝ≥0) : Integrable (fun ω => st t ω * (stoppedProcess B τ t ω) ^ 2) P :=
    (hst_int t).mul_bdd (hSqInt t).aestronglyMeasurable (hSqBound t)
  have hst2_int (t : ℝ≥0) : Integrable (fun ω => (st t ω) ^ 2) P := by
    have hcomb : Integrable (fun ω => (stoppedProcess B τ t ω) ^ 4 -
        6 * (st t ω * (stoppedProcess B τ t ω) ^ 2) + 3 * (st t ω) ^ 2) P := by
      convert hI3 t using 1
      funext ω
      rw [hval3 t]
      ring
    have htmp : Integrable (fun ω => (stoppedProcess B τ t ω) ^ 4 -
        6 * (st t ω * (stoppedProcess B τ t ω) ^ 2) -
        ((stoppedProcess B τ t ω) ^ 4 - 6 * (st t ω * (stoppedProcess B τ t ω) ^ 2) +
          3 * (st t ω) ^ 2)) P :=
      ((hPow4Int t).sub ((hstB2_int t).const_mul 6)).sub hcomb
    convert htmp.const_mul (-1 / 3) using 1
    funext ω
    ring
  have hst2_le_4B4 (t : ℝ≥0) :
      ∫ ω, (st t ω) ^ 2 ∂P ≤ 4 * ∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P := by
    have hzero := hI3_zero t
    rw [hval3 t] at hzero
    have h6int : Integrable (fun ω => 6 * (st t ω * (stoppedProcess B τ t ω) ^ 2)) P :=
      (hstB2_int t).const_mul 6
    have h3int : Integrable (fun ω => 3 * (st t ω) ^ 2) P :=
      (hst2_int t).const_mul 3
    have hsplitfun : (fun ω => (stoppedProcess B τ t ω) ^ 4 -
        6 * st t ω * (stoppedProcess B τ t ω) ^ 2 + 3 * (st t ω) ^ 2) =
        (fun ω => (stoppedProcess B τ t ω) ^ 4) - (fun ω => 6 * (st t ω * (stoppedProcess B τ t ω) ^ 2)) +
          (fun ω => 3 * (st t ω) ^ 2) := by
      funext ω
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [hsplitfun, integral_add' ((hPow4Int t).sub h6int) h3int,
      integral_sub' (hPow4Int t) h6int, integral_const_mul, integral_const_mul] at hzero
    have h3A_le : 3 * ∫ ω, (st t ω) ^ 2 ∂P ≤ 6 * ∫ ω, st t ω * (stoppedProcess B τ t ω) ^ 2 ∂P := by
      have hB4_nonneg : 0 ≤ ∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P :=
        integral_nonneg fun ω => by positivity
      linarith
    have hA_nonneg : 0 ≤ ∫ ω, (st t ω) ^ 2 ∂P :=
      integral_nonneg fun ω => by positivity
    have hD_nonneg : 0 ≤ ∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P :=
      integral_nonneg fun ω => by positivity
    have hst_memLp2 : MemLp (st t) 2 P :=
      (memLp_two_iff_integrable_sq (hst_int t).aestronglyMeasurable).2 (hst2_int t)
    have hB2_memLp2 : MemLp (fun ω => (stoppedProcess B τ t ω) ^ 2) 2 P := by
      refine (memLp_two_iff_integrable_sq (hSqInt t).aestronglyMeasurable).2 ?_
      convert hPow4Int t using 1
      funext ω
      ring
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (hst_nonneg t)
      (ae_of_all _ fun ω => sq_nonneg (stoppedProcess B τ t ω))
      (by simpa using hst_memLp2) (by simpa using hB2_memLp2)
    have hr1 : ∫ ω, (st t ω) ^ (2 : ℝ) ∂P = ∫ ω, (st t ω) ^ 2 ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [Real.rpow_two]
    have hr2 : ∫ ω, ((stoppedProcess B τ t ω) ^ 2) ^ (2 : ℝ) ∂P =
        ∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [Real.rpow_two]
      ring
    rw [hr1, hr2] at hCS
    have hsqrt1 : (∫ ω, (st t ω) ^ 2 ∂P) ^ (1 / 2 : ℝ) =
        Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P) := by
      rw [Real.sqrt_eq_rpow]
    have hsqrt2 : (∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P) ^ (1 / 2 : ℝ) =
        Real.sqrt (∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P) := by
      rw [Real.sqrt_eq_rpow]
    rw [hsqrt1, hsqrt2] at hCS
    have hA_le_4D : ∫ ω, (st t ω) ^ 2 ∂P ≤ 4 * ∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P := by
      by_cases hA0 : ∫ ω, (st t ω) ^ 2 ∂P = 0
      · rw [hA0]
        exact mul_nonneg (by norm_num) hD_nonneg
      · have hApos : 0 < ∫ ω, (st t ω) ^ 2 ∂P := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
        have hsqrtApos : 0 < Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P) := Real.sqrt_pos.mpr hApos
        have hineq1 : 3 * ∫ ω, (st t ω) ^ 2 ∂P ≤
            6 * (Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P) *
              Real.sqrt (∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P)) := by
          calc 3 * ∫ ω, (st t ω) ^ 2 ∂P
              ≤ 6 * ∫ ω, st t ω * (stoppedProcess B τ t ω) ^ 2 ∂P := h3A_le
            _ ≤ 6 * (Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P) *
                Real.sqrt (∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P)) := by gcongr
        have hineq2 : ∫ ω, (st t ω) ^ 2 ∂P ≤
            2 * (Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P) *
              Real.sqrt (∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P)) := by linarith
        have hsqrtA_sq : Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P) =
            ∫ ω, (st t ω) ^ 2 ∂P := by
          rw [← pow_two, Real.sq_sqrt hA_nonneg]
        have htmp : Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P) ≤
            Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P) *
              (2 * Real.sqrt (∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P)) := by
          calc Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P)
              = ∫ ω, (st t ω) ^ 2 ∂P := hsqrtA_sq
            _ ≤ 2 * (Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P) *
                Real.sqrt (∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P)) := hineq2
            _ = Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P) *
                (2 * Real.sqrt (∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P)) := by ring
        have hineq3 : Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P) ≤
            2 * Real.sqrt (∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P) :=
          (mul_le_mul_iff_right₀ hsqrtApos).mp htmp
        calc ∫ ω, (st t ω) ^ 2 ∂P
            = (Real.sqrt (∫ ω, (st t ω) ^ 2 ∂P)) ^ 2 := (Real.sq_sqrt hA_nonneg).symm
          _ ≤ (2 * Real.sqrt (∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P)) ^ 2 := by gcongr
          _ = 4 * (Real.sqrt (∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P)) ^ 2 := by ring
          _ = 4 * ∫ ω, (stoppedProcess B τ t ω) ^ 4 ∂P := by rw [Real.sq_sqrt hD_nonneg]
    exact hA_le_4D
  have hst_tend_enn : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ENNReal.ofReal (st (n : ℝ≥0) ω)) atTop
      (𝓝 (ENNReal.ofReal (tr ω))) := by
    filter_upwards [hsr_tend] with ω hω
    exact (ENNReal.continuous_ofReal.tendsto _).comp hω
  have hst_mono_enn : ∀ᵐ ω ∂P, Monotone fun n : ℕ => ENNReal.ofReal (st (n : ℝ≥0) ω) := by
    filter_upwards [hsr_mono] with ω hω
    intro m n hmn
    exact ENNReal.ofReal_le_ofReal (hω hmn)
  have hlin_st_tend : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (st (n : ℝ≥0) ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (tr ω) ∂P)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hst_int (n : ℝ≥0)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      hst_mono_enn hst_tend_enn
  have hA1_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (∫ ω, st (n : ℝ≥0) ω ∂P)) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (tr ω) ∂P)) := by
    refine hlin_st_tend.congr' (Eventually.of_forall fun n => ?_)
    exact (ofReal_integral_eq_lintegral_ofReal (hst_int (n : ℝ≥0))
      (Eventually.of_forall fun ω => by simp [st])).symm
  have hsq_tend_enn : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (∫ ω, (stoppedProcess B τ (n : ℝ≥0) ω) ^ 2 ∂P)) atTop
      (𝓝 (ENNReal.ofReal (∫ ω, (stoppedValue B τ ω) ^ 2 ∂P))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hsq_tend
  have hlin_st_eq : ∫⁻ ω, ENNReal.ofReal (tr ω) ∂P =
      ENNReal.ofReal (∫ ω, (stoppedValue B τ ω) ^ 2 ∂P) := by
    have hseq_eq : (fun n : ℕ => ENNReal.ofReal (∫ ω, st (n : ℝ≥0) ω ∂P)) =
        fun n : ℕ => ENNReal.ofReal (∫ ω, (stoppedProcess B τ (n : ℝ≥0) ω) ^ 2 ∂P) := by
      funext n
      rw [hsq_eq]
    rw [hseq_eq] at hA1_tend
    exact tendsto_nhds_unique hA1_tend hsq_tend_enn
  have hlin_eq_target : ∫⁻ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ∂P =
      ∫⁻ ω, ‖stoppedValue B τ ω‖ₑ ^ 2 ∂P := by
    have hleft_target : ∫⁻ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ∂P =
        ∫⁻ ω, ENNReal.ofReal (tr ω) ∂P := by
      refine lintegral_congr fun ω => ?_
      simp only [tr]
      exact (ENNReal.ofReal_coe_nnreal).symm
    have hright_target : ∫⁻ ω, ‖stoppedValue B τ ω‖ₑ ^ 2 ∂P =
        ENNReal.ofReal (∫ ω, (stoppedValue B τ ω) ^ 2 ∂P) := by
      have hcongr : ∫⁻ ω, ‖stoppedValue B τ ω‖ₑ ^ 2 ∂P =
          ∫⁻ ω, ENNReal.ofReal ((stoppedValue B τ ω) ^ 2) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        congr 1
        exact sq_abs (stoppedValue B τ ω)
      rw [hcongr]
      exact (ofReal_integral_eq_lintegral_ofReal h_int_Bτ_sq
        (Eventually.of_forall fun ω => sq_nonneg _)).symm
    rw [hleft_target, hlin_st_eq, hright_target]
  have hst_sq_tend_enn : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ENNReal.ofReal ((st (n : ℝ≥0) ω) ^ 2))
      atTop (𝓝 (ENNReal.ofReal ((tr ω) ^ 2))) := by
    filter_upwards [hsr_tend] with ω hω
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)
  have hst_sq_mono_enn : ∀ᵐ ω ∂P, Monotone fun n : ℕ => ENNReal.ofReal ((st (n : ℝ≥0) ω) ^ 2) := by
    filter_upwards [hsr_mono] with ω hω
    intro m n hmn
    refine ENNReal.ofReal_le_ofReal ?_
    exact pow_le_pow_left₀ (by simp [st]) (hω hmn) 2
  have hlin_sq_tend : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal ((st (n : ℝ≥0) ω) ^ 2) ∂P)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal ((tr ω) ^ 2) ∂P)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hst2_int (n : ℝ≥0)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      hst_sq_mono_enn hst_sq_tend_enn
  have hA2_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (∫ ω, (st (n : ℝ≥0) ω) ^ 2 ∂P))
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal ((tr ω) ^ 2) ∂P)) := by
    refine hlin_sq_tend.congr' (Eventually.of_forall fun n => ?_)
    exact (ofReal_integral_eq_lintegral_ofReal (hst2_int (n : ℝ≥0))
      (Eventually.of_forall fun ω => sq_nonneg _)).symm
  have hD_tend_enn : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (∫ ω, (stoppedProcess B τ (n : ℝ≥0) ω) ^ 4 ∂P)) atTop
      (𝓝 (ENNReal.ofReal (∫ ω, (stoppedValue B τ ω) ^ 4 ∂P))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hD_tend
  have hA_le : ∀ n : ℕ, ENNReal.ofReal (∫ ω, (st (n : ℝ≥0) ω) ^ 2 ∂P) ≤
      4 * ENNReal.ofReal (∫ ω, (stoppedProcess B τ (n : ℝ≥0) ω) ^ 4 ∂P) := by
    intro n
    have hreal := hst2_le_4B4 (n : ℝ≥0)
    calc ENNReal.ofReal (∫ ω, (st (n : ℝ≥0) ω) ^ 2 ∂P)
        ≤ ENNReal.ofReal (4 * ∫ ω, (stoppedProcess B τ (n : ℝ≥0) ω) ^ 4 ∂P) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = 4 * ENNReal.ofReal (∫ ω, (stoppedProcess B τ (n : ℝ≥0) ω) ^ 4 ∂P) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
  have hD_tend_enn4 : Tendsto (fun n : ℕ =>
      4 * ENNReal.ofReal (∫ ω, (stoppedProcess B τ (n : ℝ≥0) ω) ^ 4 ∂P)) atTop
      (𝓝 (4 * ENNReal.ofReal (∫ ω, (stoppedValue B τ ω) ^ 4 ∂P))) :=
    (ENNReal.continuous_const_mul (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).tendsto _ |>.comp hD_tend_enn
  have hlin_sq_le_aux : ∫⁻ ω, ENNReal.ofReal ((tr ω) ^ 2) ∂P ≤
      4 * ENNReal.ofReal (∫ ω, (stoppedValue B τ ω) ^ 4 ∂P) :=
    le_of_tendsto_of_tendsto hA2_tend hD_tend_enn4 (Eventually.of_forall hA_le)
  have hlin_sq_le_target : ∫⁻ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P ≤
      4 * ∫⁻ ω, ‖stoppedValue B τ ω‖ₑ ^ 4 ∂P := by
    have hleft : ∫⁻ ω, (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P =
        ∫⁻ ω, ENNReal.ofReal ((tr ω) ^ 2) ∂P := by
      refine lintegral_congr fun ω => ?_
      simp only [tr]
      rw [ENNReal.ofReal_pow (NNReal.coe_nonneg ((τ ω).untopD 0)), ENNReal.ofReal_coe_nnreal]
    have hright : ∫⁻ ω, ‖stoppedValue B τ ω‖ₑ ^ 4 ∂P =
        ENNReal.ofReal (∫ ω, (stoppedValue B τ ω) ^ 4 ∂P) := by
      have hcongr : ∫⁻ ω, ‖stoppedValue B τ ω‖ₑ ^ 4 ∂P =
          ∫⁻ ω, ENNReal.ofReal ((stoppedValue B τ ω) ^ 4) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        congr 1
        calc |stoppedValue B τ ω| ^ 4 = (|stoppedValue B τ ω| ^ 2) ^ 2 := by ring
          _ = (stoppedValue B τ ω ^ 2) ^ 2 := by rw [sq_abs]
          _ = stoppedValue B τ ω ^ 4 := by ring
      rw [hcongr]
      exact (ofReal_integral_eq_lintegral_ofReal h_int_Bτ_pow4
        (Eventually.of_forall fun ω => by positivity)).symm
    rw [hleft, hright]
    exact hlin_sq_le_aux
  exact ⟨hτfin, h_int_Bτ, hInt_B_zero, hlin_eq_target, hlin_sq_le_target⟩

end Kallenberg.Internal.FunctionalConvergence
