/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticEquations.SolutionPathSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # The change of time of a path given by a function of the state

For a measurable function `c` with values in a compact subset of `(0, ∞)`, the clock
`V_u(x) = ∫_0^u c(x_r)⁻² dr` of a continuous path `x` is strictly increasing and continuous, with a
continuous inverse `τ`. The path `x ∘ τ` is a measurable function of `x`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.StochasticEquations

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

variable {d : ℕ}

/-- The density `c(x_r)⁻²` of the clock of the time change, as a nonnegative real number. -/
noncomputable def scalingDensity (c : (Fin d → ℝ) → ℝ) (x : C(ℝ≥0, Fin d → ℝ)) (r : ℝ≥0) : ℝ≥0 :=
  ⟨(c (x r))⁻¹ ^ 2, sq_nonneg _⟩

private lemma scalingDensity_coe_ennreal (c : (Fin d → ℝ) → ℝ) (x : C(ℝ≥0, Fin d → ℝ)) (r : ℝ≥0) :
    (scalingDensity c x r : ℝ≥0∞) = ENNReal.ofReal ((c (x r))⁻¹ ^ 2) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  rfl

/-- The clock `V_u(x) = ∫_0^u c(x_r)⁻² dr` of the time change. -/
noncomputable def timeChangeClock (c : (Fin d → ℝ) → ℝ) (x : C(ℝ≥0, Fin d → ℝ)) (u : ℝ≥0) : ℝ≥0 :=
  ⟨∫ r in Set.Ioc 0 u, (scalingDensity c x r : ℝ) ∂lebesgueNNReal,
    setIntegral_nonneg measurableSet_Ioc fun r _ ↦ (scalingDensity c x r).2⟩

/-- The clock as a real number. -/
@[local simp] theorem timeChangeClock_coe (c : (Fin d → ℝ) → ℝ) (x : C(ℝ≥0, Fin d → ℝ)) (u : ℝ≥0) :
    (timeChangeClock c x u : ℝ) = ∫ r in Set.Ioc 0 u, (c (x r))⁻¹ ^ 2 ∂lebesgueNNReal := rfl

/-- The clock starts at `0`. -/
theorem timeChangeClock_zero (c : (Fin d → ℝ) → ℝ) (x : C(ℝ≥0, Fin d → ℝ)) :
    timeChangeClock c x 0 = 0 := by
  apply Subtype.ext
  simp [timeChangeClock]

private lemma measurable_scalingDensity {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    (x : C(ℝ≥0, Fin d → ℝ)) : Measurable (fun r : ℝ≥0 ↦ (c (x r))⁻¹ ^ 2) := by
  exact ((Measurable.inv (hc_meas.comp x.continuous.measurable)).pow_const 2)

private lemma measurable_scalingDensity_nn {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    (x : C(ℝ≥0, Fin d → ℝ)) : Measurable (scalingDensity c x) := by
  have h : Measurable fun r : ℝ≥0 ↦ (c (x r))⁻¹ ^ 2 := measurable_scalingDensity hc_meas x
  exact h.subtype_mk (h := fun r ↦ sq_nonneg _)

private lemma integrableOn_scalingDensity {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) (v u : ℝ≥0) :
    IntegrableOn (fun r : ℝ≥0 ↦ (c (x r))⁻¹ ^ 2) (Set.Ioc v u) lebesgueNNReal := by
  have hfin : lebesgueNNReal (Set.Ioc v u) < ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_lt_top
  refine IntegrableOn.of_bound hfin (measurable_scalingDensity hc_meas x).aestronglyMeasurable
    (ε⁻¹ ^ 2) (Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : ε ≤ c (x r) := (hc (x r)).1
  have hpos : 0 < c (x r) := lt_of_lt_of_le hε h1
  have hinv : (c (x r))⁻¹ ≤ ε⁻¹ := inv_anti₀ hε h1
  exact pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv 2

private lemma lebesgueNNReal_real_Ioc {v u : ℝ≥0} (hvu : v ≤ u) :
    lebesgueNNReal.real (Set.Ioc v u) = (u : ℝ) - (v : ℝ) := by
  rw [Measure.real_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ← ENNReal.coe_sub,
    ENNReal.coe_toReal]
  exact NNReal.coe_sub hvu

private lemma timeChangeClock_sub_eq {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) {v u : ℝ≥0} (hvu : v ≤ u) :
    (timeChangeClock c x u : ℝ) - (timeChangeClock c x v : ℝ) =
      ∫ r in Set.Ioc v u, (c (x r))⁻¹ ^ 2 ∂lebesgueNNReal := by
  have hset : Set.Ioc (0 : ℝ≥0) u = Set.Ioc 0 v ∪ Set.Ioc v u :=
    (Set.Ioc_union_Ioc_eq_Ioc bot_le hvu).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) v) (Set.Ioc v u) := by
    refine Set.disjoint_left.mpr fun r hr1 hr2 ↦ ?_
    exact (not_lt_of_ge hr1.2) hr2.1
  rw [timeChangeClock_coe, timeChangeClock_coe, hset,
    setIntegral_union hdisj measurableSet_Ioc
      (integrableOn_scalingDensity hc_meas hε hc x 0 v)
      (integrableOn_scalingDensity hc_meas hε hc x v u)]
  ring

/-- If `c ≤ K`, the clock increases at least at the rate `K⁻²`. -/
theorem timeChangeClock_sub_ge {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) {v u : ℝ≥0} (hvu : v ≤ u) :
    ((K : ℝ)⁻¹ ^ 2) * ((u : ℝ) - (v : ℝ)) ≤
      (timeChangeClock c x u : ℝ) - (timeChangeClock c x v : ℝ) := by
  rw [timeChangeClock_sub_eq hc_meas hε hc x hvu]
  have hKpos : 0 < K := lt_of_lt_of_le hε (((hc 0).1).trans (hc 0).2)
  have hfin : lebesgueNNReal (Set.Ioc v u) < ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_lt_top
  have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ ((K : ℝ)⁻¹ ^ 2)) (Set.Ioc v u) lebesgueNNReal :=
    integrableOn_const hfin.ne
  have hmono : ∫ r in Set.Ioc v u, ((K : ℝ)⁻¹ ^ 2) ∂lebesgueNNReal ≤
      ∫ r in Set.Ioc v u, (c (x r))⁻¹ ^ 2 ∂lebesgueNNReal := by
    refine setIntegral_mono_on hconst (integrableOn_scalingDensity hc_meas hε hc x v u)
      measurableSet_Ioc fun r _ ↦ ?_
    have h1 : c (x r) ≤ K := (hc (x r)).2
    have hpos : 0 < c (x r) := lt_of_lt_of_le hε (hc (x r)).1
    have hinv : K⁻¹ ≤ (c (x r))⁻¹ := inv_anti₀ hpos h1
    exact pow_le_pow_left₀ (inv_nonneg.mpr hKpos.le) hinv 2
  calc ((K : ℝ)⁻¹ ^ 2) * ((u : ℝ) - (v : ℝ))
      = ((u : ℝ) - (v : ℝ)) * ((K : ℝ)⁻¹ ^ 2) := by ring
    _ = ∫ r in Set.Ioc v u, ((K : ℝ)⁻¹ ^ 2) ∂lebesgueNNReal := by
        rw [setIntegral_const, smul_eq_mul, lebesgueNNReal_real_Ioc hvu]
    _ ≤ _ := hmono

private lemma timeChangeClock_sub_le {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) {v u : ℝ≥0} (hvu : v ≤ u) :
    (timeChangeClock c x u : ℝ) - (timeChangeClock c x v : ℝ) ≤
      ((ε : ℝ)⁻¹ ^ 2) * ((u : ℝ) - (v : ℝ)) := by
  rw [timeChangeClock_sub_eq hc_meas hε hc x hvu]
  have hfin : lebesgueNNReal (Set.Ioc v u) < ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_lt_top
  have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ ((ε : ℝ)⁻¹ ^ 2)) (Set.Ioc v u) lebesgueNNReal :=
    integrableOn_const hfin.ne
  have hmono : ∫ r in Set.Ioc v u, (c (x r))⁻¹ ^ 2 ∂lebesgueNNReal ≤
      ∫ r in Set.Ioc v u, ((ε : ℝ)⁻¹ ^ 2) ∂lebesgueNNReal := by
    refine setIntegral_mono_on (integrableOn_scalingDensity hc_meas hε hc x v u) hconst
      measurableSet_Ioc fun r _ ↦ ?_
    have h1 : ε ≤ c (x r) := (hc (x r)).1
    have hpos : 0 < c (x r) := lt_of_lt_of_le hε h1
    have hinv : (c (x r))⁻¹ ≤ ε⁻¹ := inv_anti₀ hε h1
    exact pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv 2
  calc ∫ r in Set.Ioc v u, (c (x r))⁻¹ ^ 2 ∂lebesgueNNReal
      ≤ ∫ r in Set.Ioc v u, ((ε : ℝ)⁻¹ ^ 2) ∂lebesgueNNReal := hmono
    _ = ((u : ℝ) - (v : ℝ)) * ((ε : ℝ)⁻¹ ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, lebesgueNNReal_real_Ioc hvu]
    _ = ((ε : ℝ)⁻¹ ^ 2) * ((u : ℝ) - (v : ℝ)) := by ring

/-- The clock is monotone. -/
theorem timeChangeClock_mono {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) : Monotone (timeChangeClock c x) := by
  intro v u hvu
  rw [← NNReal.coe_le_coe]
  have h := timeChangeClock_sub_ge hc_meas hε hc x hvu
  have hcoef : 0 ≤ ((K : ℝ)⁻¹ ^ 2) := sq_nonneg _
  have hprod : 0 ≤ ((K : ℝ)⁻¹ ^ 2) * ((u : ℝ) - (v : ℝ)) :=
    mul_nonneg hcoef (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hvu))
  linarith

private lemma timeChangeClock_continuous {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) : Continuous (timeChangeClock c x) := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [Metric.continuousAt_iff]
  intro δ hδ
  let C : ℝ := (ε : ℝ)⁻¹ ^ 2 + 1
  have hCpos : 0 < C := by positivity
  have hCle : ((ε : ℝ)⁻¹ ^ 2) ≤ C := by
    have : C = (ε : ℝ)⁻¹ ^ 2 + 1 := rfl
    linarith
  refine ⟨δ / C, div_pos hδ hCpos, fun v hv ↦ ?_⟩
  have hv' : |(v : ℝ) - (u : ℝ)| < δ / C := by
    simpa [NNReal.dist_eq] using hv
  rw [NNReal.dist_eq]
  rcases le_total v u with hvu | huv
  · have hup := timeChangeClock_sub_le hc_meas hε hc x hvu
    have hnonneg : 0 ≤ (timeChangeClock c x u : ℝ) - (timeChangeClock c x v : ℝ) := by
      have h := timeChangeClock_sub_ge hc_meas hε hc x hvu
      have hcoef : 0 ≤ ((K : ℝ)⁻¹ ^ 2) := sq_nonneg _
      exact le_trans (mul_nonneg hcoef (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hvu))) h
    have hVle : (timeChangeClock c x v : ℝ) ≤ (timeChangeClock c x u : ℝ) := by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hVle), neg_sub]
    have hle : ((ε : ℝ)⁻¹ ^ 2) * ((u : ℝ) - (v : ℝ)) ≤ C * |(v : ℝ) - (u : ℝ)| := by
      rw [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hvu)), neg_sub]
      exact mul_le_mul_of_nonneg_right hCle (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hvu))
    have hmul : C * |(v : ℝ) - (u : ℝ)| < C * (δ / C) :=
      mul_lt_mul_of_pos_left hv' hCpos
    rw [mul_div_cancel₀ _ hCpos.ne'] at hmul
    linarith
  · have hup := timeChangeClock_sub_le hc_meas hε hc x huv
    have hnonneg : 0 ≤ (timeChangeClock c x v : ℝ) - (timeChangeClock c x u : ℝ) := by
      have h := timeChangeClock_sub_ge hc_meas hε hc x huv
      have hcoef : 0 ≤ ((K : ℝ)⁻¹ ^ 2) := sq_nonneg _
      exact le_trans (mul_nonneg hcoef (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv))) h
    rw [abs_of_nonneg hnonneg]
    have hle : ((ε : ℝ)⁻¹ ^ 2) * ((v : ℝ) - (u : ℝ)) ≤ C * |(v : ℝ) - (u : ℝ)| := by
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv))]
      exact mul_le_mul_of_nonneg_right hCle (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv))
    have hmul : C * |(v : ℝ) - (u : ℝ)| < C * (δ / C) :=
      mul_lt_mul_of_pos_left hv' hCpos
    rw [mul_div_cancel₀ _ hCpos.ne'] at hmul
    linarith

/-- The inverse `τ_t(x) = inf {u ; V_u(x) ≥ t}` of the clock. -/
noncomputable def timeChangeInverse (c : (Fin d → ℝ) → ℝ) (x : C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) : ℝ≥0 :=
  sInf {u : ℝ≥0 | t ≤ timeChangeClock c x u}

private lemma timeChangeClock_nonempty {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) :
    ({u : ℝ≥0 | t ≤ timeChangeClock c x u}).Nonempty := by
  have hKpos : 0 < K := lt_of_lt_of_le hε (((hc 0).1).trans (hc 0).2)
  have hKne : K ≠ 0 := hKpos.ne'
  let u : ℝ≥0 := ⟨(t : ℝ) * K ^ 2, mul_nonneg t.2 (sq_nonneg K)⟩
  refine ⟨u, ?_⟩
  have hge := timeChangeClock_sub_ge hc_meas hε hc x (v := 0) (u := u) bot_le
  have hV0 : (timeChangeClock c x 0 : ℝ) = 0 := by simp
  have hu : (u : ℝ) = (t : ℝ) * K ^ 2 := rfl
  have hcalc : ((K : ℝ)⁻¹ ^ 2) * (u : ℝ) = (t : ℝ) := by
    rw [hu]
    field_simp [hKne]
  simp only [NNReal.coe_zero, sub_zero] at hge
  rw [hV0, sub_zero, hcalc] at hge
  change t ≤ timeChangeClock c x u
  exact NNReal.coe_le_coe.mpr hge

private lemma le_timeChangeClock_timeChangeInverse {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) :
    t ≤ timeChangeClock c x (timeChangeInverse c x t) := by
  let S : Set ℝ≥0 := {u | t ≤ timeChangeClock c x u}
  have hne : S.Nonempty := timeChangeClock_nonempty hc_meas hε hc x t
  have hclosed : IsClosed S := isClosed_le continuous_const (timeChangeClock_continuous hc_meas hε hc x)
  exact hclosed.csInf_mem hne (OrderBot.bddBelow S)

/-- The inverse of the clock is at most `u` iff the clock at `u` is at least `t`. -/
theorem timeChangeInverse_le_iff {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) (t u : ℝ≥0) :
    timeChangeInverse c x t ≤ u ↔ t ≤ timeChangeClock c x u := by
  constructor
  · intro h
    exact le_trans (le_timeChangeClock_timeChangeInverse hc_meas hε hc x t)
      (timeChangeClock_mono hc_meas hε hc x h)
  · intro h
    exact csInf_le (OrderBot.bddBelow _) h

/-- The clock at the time `τ_t` is `t`. -/
theorem timeChangeClock_timeChangeInverse {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) :
    timeChangeClock c x (timeChangeInverse c x t) = t := by
  refine le_antisymm ?_ (le_timeChangeClock_timeChangeInverse hc_meas hε hc x t)
  by_contra hle
  have hlt : t < timeChangeClock c x (timeChangeInverse c x t) := lt_of_not_ge hle
  let a := timeChangeInverse c x t
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ a) with h | h
    · change t < timeChangeClock c x a at hlt
      rw [show a = 0 from h.symm, timeChangeClock_zero] at hlt
      exact absurd hlt (not_lt_of_ge bot_le)
    · exact h
  have hopen : IsOpen {u : ℝ≥0 | t < timeChangeClock c x u} :=
    isOpen_lt continuous_const (timeChangeClock_continuous hc_meas hε hc x)
  have hmem : a ∈ {u : ℝ≥0 | t < timeChangeClock c x u} := hlt
  have hnhds : {u : ℝ≥0 | t < timeChangeClock c x u} ∈ 𝓝[<] a :=
    mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem)
  have hne : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ha_pos⟩
  obtain ⟨u, huS, hua⟩ := Filter.nonempty_of_mem (Filter.inter_mem hnhds self_mem_nhdsWithin)
  have hle : a ≤ u := (timeChangeInverse_le_iff hc_meas hε hc x t u).2 huS.le
  exact absurd hle (not_le.mpr hua)

private lemma timeChangeInverse_zero {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) :
    timeChangeInverse c x 0 = 0 := by
  have h := (timeChangeInverse_le_iff hc_meas hε hc x 0 0).2 (bot_le : (0 : ℝ≥0) ≤ timeChangeClock c x 0)
  exact le_antisymm h bot_le

/-- The inverse of the clock is monotone. -/
theorem timeChangeInverse_mono {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) : Monotone (timeChangeInverse c x) := by
  intro t s hts
  rw [timeChangeInverse_le_iff hc_meas hε hc x t (timeChangeInverse c x s),
    timeChangeClock_timeChangeInverse hc_meas hε hc x s]
  exact hts

private lemma timeChangeInverse_strictMono {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) : StrictMono (timeChangeInverse c x) := by
  intro t s hts
  rw [lt_iff_le_and_ne]
  refine ⟨timeChangeInverse_mono hc_meas hε hc x hts.le, fun hEq ↦ ?_⟩
  have h1 : t = s := by
    calc t = timeChangeClock c x (timeChangeInverse c x t) :=
          (timeChangeClock_timeChangeInverse hc_meas hε hc x t).symm
      _ = timeChangeClock c x (timeChangeInverse c x s) := by rw [hEq]
      _ = s := timeChangeClock_timeChangeInverse hc_meas hε hc x s
  exact (ne_of_lt hts) h1

private lemma timeChangeInverse_sub_le {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) {t s : ℝ≥0} (hts : t ≤ s) :
    (timeChangeInverse c x s : ℝ) - (timeChangeInverse c x t : ℝ) ≤ K ^ 2 * ((s : ℝ) - (t : ℝ)) := by
  have hKpos : 0 < K := lt_of_lt_of_le hε (((hc 0).1).trans (hc 0).2)
  have hKne : K ≠ 0 := hKpos.ne'
  have hτle : timeChangeInverse c x t ≤ timeChangeInverse c x s :=
    timeChangeInverse_mono hc_meas hε hc x hts
  have hge := timeChangeClock_sub_ge hc_meas hε hc x hτle
  have hVs := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) (timeChangeClock_timeChangeInverse hc_meas hε hc x s)
  have hVt := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) (timeChangeClock_timeChangeInverse hc_meas hε hc x t)
  rw [hVs, hVt] at hge
  have hmul := mul_le_mul_of_nonneg_left hge (sq_nonneg (K : ℝ))
  have hcancel : K ^ 2 * (((K : ℝ)⁻¹ ^ 2) *
      ((timeChangeInverse c x s : ℝ) - (timeChangeInverse c x t : ℝ))) =
      (timeChangeInverse c x s : ℝ) - (timeChangeInverse c x t : ℝ) := by
    field_simp [hKne]
  calc (timeChangeInverse c x s : ℝ) - (timeChangeInverse c x t : ℝ)
      = K ^ 2 * (((K : ℝ)⁻¹ ^ 2) *
          ((timeChangeInverse c x s : ℝ) - (timeChangeInverse c x t : ℝ))) := hcancel.symm
    _ ≤ K ^ 2 * ((s : ℝ) - (t : ℝ)) := hmul

private lemma continuous_timeChangeInverse {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) : Continuous (timeChangeInverse c x) := by
  rw [Metric.continuous_iff]
  intro t δ hδ
  let C : ℝ := K ^ 2 + 1
  have hCpos : 0 < C := by positivity
  have hK2le : K ^ 2 ≤ C := by
    have : C = K ^ 2 + 1 := rfl
    linarith
  refine ⟨δ / C, div_pos hδ hCpos, fun s hs ↦ ?_⟩
  have hs' : |(s : ℝ) - (t : ℝ)| < δ / C := by
    simpa [NNReal.dist_eq] using hs
  rw [NNReal.dist_eq]
  rcases le_total t s with hts | hst
  · have hsub := timeChangeInverse_sub_le hc_meas hε hc x hts
    have hnonneg : 0 ≤ (timeChangeInverse c x s : ℝ) - (timeChangeInverse c x t : ℝ) :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr (timeChangeInverse_mono hc_meas hε hc x hts))
    rw [abs_of_nonneg hnonneg]
    have hle : K ^ 2 * ((s : ℝ) - (t : ℝ)) ≤ C * |(s : ℝ) - (t : ℝ)| := by
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
      exact mul_le_mul_of_nonneg_right hK2le (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))
    have hmul : C * |(s : ℝ) - (t : ℝ)| < C * (δ / C) :=
      mul_lt_mul_of_pos_left hs' hCpos
    rw [mul_div_cancel₀ _ hCpos.ne'] at hmul
    linarith
  · have hsub := timeChangeInverse_sub_le hc_meas hε hc x hst
    have hnonneg : 0 ≤ (timeChangeInverse c x t : ℝ) - (timeChangeInverse c x s : ℝ) :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr (timeChangeInverse_mono hc_meas hε hc x hst))
    have hneg : (timeChangeInverse c x s : ℝ) - (timeChangeInverse c x t : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hneg, neg_sub]
    have hle : K ^ 2 * ((t : ℝ) - (s : ℝ)) ≤ C * |(s : ℝ) - (t : ℝ)| := by
      have hdiff : |(s : ℝ) - (t : ℝ)| = (t : ℝ) - (s : ℝ) := by
        rw [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hst))]
        ring
      rw [hdiff]
      exact mul_le_mul_of_nonneg_right hK2le (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
    have hmul : C * |(s : ℝ) - (t : ℝ)| < C * (δ / C) :=
      mul_lt_mul_of_pos_left hs' hCpos
    rw [mul_div_cancel₀ _ hCpos.ne'] at hmul
    linarith

/-- Step for [kallenberg2021], Proposition 32.13: the time-change map `Θ_c(x) = x ∘ τ` of a
continuous path `x`, where `τ` is the inverse of the clock `V_u = ∫_0^u c(x_r)⁻² dr`. -/
noncomputable def timeChangePath (c : (Fin d → ℝ) → ℝ) (x : C(ℝ≥0, Fin d → ℝ)) : C(ℝ≥0, Fin d → ℝ) :=
  ContinuousMap.ofPath fun t ↦ x (timeChangeInverse c x t)

/-- On a continuous path, the time-change map is `x ∘ τ`. -/
theorem timeChangePath_apply {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) :
    timeChangePath c x t = x (timeChangeInverse c x t) := by
  unfold timeChangePath
  rw [ContinuousMap.ofPath]
  have hcont : Continuous fun t : ℝ≥0 ↦ x (timeChangeInverse c x t) :=
    x.continuous.comp (continuous_timeChangeInverse hc_meas hε hc x)
  rw [dite_eq_left hcont]
  rfl

/-- The time-change map preserves the initial value. -/
theorem timeChangePath_zero {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) :
    timeChangePath c x 0 = x 0 := by
  rw [timeChangePath_apply hc_meas hε hc x 0, timeChangeInverse_zero hc_meas hε hc x]

/-- The clock at the time `u` is measurable for the σ-field at `u` of the evaluations. -/
theorem measurable_timeChangeClock_evalFiltration {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    (u : ℝ≥0) :
    Measurable[evalFiltration (Fin d → ℝ) u]
      fun x : C(ℝ≥0, Fin d → ℝ) ↦ timeChangeClock c x u := by
  let _ : MeasurableSpace C(ℝ≥0, Fin d → ℝ) := evalFiltration (Fin d → ℝ) u
  let φ : (Set.Iic u × C(ℝ≥0, Fin d → ℝ)) × ℝ≥0 → Set.Iic u × C(ℝ≥0, Fin d → ℝ) :=
    fun q ↦ (⟨min q.2 u, Set.mem_Iic.mpr (min_le_right q.2 u)⟩, q.1.2)
  have hφ : Measurable φ := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_snd.min measurable_const).subtype_mk (h := fun q ↦ Set.mem_Iic.mpr (min_le_right q.2 u))
    · exact measurable_snd.comp measurable_fst
  let F : (Set.Iic u × C(ℝ≥0, Fin d → ℝ)) × ℝ≥0 → ℝ := fun q ↦
    if q.2 ∈ Set.Ioc 0 u then (c ((φ q).2 (φ q).1))⁻¹ ^ 2 else 0
  have hF : Measurable F := by
    refine Measurable.ite ((measurableSet_Ioc (a := (0 : ℝ≥0)) (b := u)).preimage measurable_snd) ?_ measurable_const
    exact (Measurable.inv (hc_meas.comp (measurable_eval_prod.comp hφ))).pow_const 2
  have hint : StronglyMeasurable fun p : Set.Iic u × C(ℝ≥0, Fin d → ℝ) ↦
      ∫ r : ℝ≥0, F (p, r) ∂lebesgueNNReal :=
    hF.stronglyMeasurable.integral_prod_right' (ν := lebesgueNNReal)
  have hcomp : StronglyMeasurable fun x : C(ℝ≥0, Fin d → ℝ) ↦
      ∫ r : ℝ≥0, F ((⟨u, Set.mem_Iic.mpr le_rfl⟩, x), r) ∂lebesgueNNReal := by
    have hm : Measurable fun x : C(ℝ≥0, Fin d → ℝ) ↦
        ((⟨u, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic u), x) :=
      measurable_const.prodMk measurable_id
    have h := hint.comp_measurable hm
    simpa [Function.comp_def] using h
  have heq : (fun x : C(ℝ≥0, Fin d → ℝ) ↦
      ∫ r : ℝ≥0, F ((⟨u, Set.mem_Iic.mpr le_rfl⟩, x), r) ∂lebesgueNNReal) =
      fun x ↦ (timeChangeClock c x u : ℝ) := by
    funext x
    have hEq : (fun r : ℝ≥0 ↦ F ((⟨u, Set.mem_Iic.mpr le_rfl⟩, x), r)) =
        Set.indicator (Set.Ioc 0 u) (fun r : ℝ≥0 ↦ (c (x r))⁻¹ ^ 2) := by
      funext r
      by_cases hr : r ∈ Set.Ioc 0 u
      · have hφr : φ ((⟨u, Set.mem_Iic.mpr le_rfl⟩, x), r) =
            (⟨r, Set.mem_Iic.mpr hr.2⟩, x) := by
          apply Prod.ext
          · apply Subtype.ext
            simp [φ, min_eq_left hr.2]
          · rfl
        simp only [F]
        rw [ite_eq_left hr, hφr, Set.indicator_of_mem hr]
      · simp only [F]
        rw [ite_eq_right hr, Set.indicator_of_notMem hr]
    rw [hEq, integral_indicator measurableSet_Ioc, timeChangeClock_coe]
  have hmeas_real : Measurable fun x : C(ℝ≥0, Fin d → ℝ) ↦ (timeChangeClock c x u : ℝ) := by
    rw [← heq]
    exact hcomp.measurable
  exact hmeas_real.subtype_mk (h := fun x ↦ (timeChangeClock c x u).2)

private lemma measurable_timeChangeClock {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    (u : ℝ≥0) :
    Measurable fun x : C(ℝ≥0, Fin d → ℝ) ↦ timeChangeClock c x u := by
  have h := measurable_timeChangeClock_evalFiltration (c := c) hc_meas u
  exact h.mono (Filtration.le (evalFiltration (Fin d → ℝ)) u) le_rfl

private lemma measurable_timeChangeInverse {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K) (t : ℝ≥0) :
    Measurable fun x : C(ℝ≥0, Fin d → ℝ) ↦ timeChangeInverse c x t := by
  refine measurable_of_Iic fun u ↦ ?_
  have hset : (fun x : C(ℝ≥0, Fin d → ℝ) ↦ timeChangeInverse c x t) ⁻¹' Set.Iic u =
      {x | t ≤ timeChangeClock c x u} := by
    ext x
    exact timeChangeInverse_le_iff hc_meas hε hc x t u
  rw [hset]
  exact measurableSet_le measurable_const (measurable_timeChangeClock hc_meas u)

private lemma measurable_apply_timeChangeInverse {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K) (t : ℝ≥0) :
    Measurable fun x : C(ℝ≥0, Fin d → ℝ) ↦ x (timeChangeInverse c x t) := by
  have hprod : Measurable fun x : C(ℝ≥0, Fin d → ℝ) ↦ (timeChangeInverse c x t, x) :=
    (measurable_timeChangeInverse hc_meas hε hc t).prodMk measurable_id
  have heval : Measurable fun p : ℝ≥0 × C(ℝ≥0, Fin d → ℝ) ↦ p.2 p.1 :=
    (ContinuousEval.continuous_eval (F := C(ℝ≥0, Fin d → ℝ)) (X := ℝ≥0) (Y := Fin d → ℝ) |>.comp
      continuous_swap).measurable
  exact heval.comp hprod

/-- The time-change map is measurable on the path space. -/
theorem measurable_timeChangePath {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K) :
    Measurable (timeChangePath c) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  have hEq : (fun x : C(ℝ≥0, Fin d → ℝ) ↦ (timeChangePath c x) t) =
      fun x ↦ x (timeChangeInverse c x t) := by
    funext x
    exact timeChangePath_apply hc_meas hε hc x t
  rw [hEq]
  exact measurable_apply_timeChangeInverse hc_meas hε hc t

private lemma timeChangeClock_coe_ennreal {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) (u : ℝ≥0) :
    (timeChangeClock c x u : ℝ≥0∞) =
      ∫⁻ r in Set.Ioc 0 u, ENNReal.ofReal ((c (x r))⁻¹ ^ 2) ∂lebesgueNNReal := by
  rw [← ENNReal.ofReal_coe_nnreal, timeChangeClock_coe]
  have hint : IntegrableOn (fun r : ℝ≥0 ↦ (c (x r))⁻¹ ^ 2) (Set.Ioc 0 u) lebesgueNNReal :=
    integrableOn_scalingDensity hc_meas hε hc x 0 u
  have hnn : 0 ≤ᵐ[lebesgueNNReal.restrict (Set.Ioc 0 u)] fun r ↦ (c (x r))⁻¹ ^ 2 :=
    Eventually.of_forall fun r ↦ sq_nonneg _
  have h := ofReal_integral_eq_lintegral_ofReal hint hnn
  exact h

private lemma timeChangeInverse_preimage_Iic {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) :
    timeChangeInverse c x ⁻¹' Set.Iic t = Set.Iic (timeChangeClock c x t) := by
  ext s
  simp only [Set.mem_preimage, Set.mem_Iic]
  exact timeChangeInverse_le_iff hc_meas hε hc x s t

private lemma timeChangeInverse_preimage_Ioc {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) :
    timeChangeInverse c x ⁻¹' Set.Ioc 0 (timeChangeInverse c x t) = Set.Ioc 0 t := by
  ext s
  simp only [Set.mem_preimage, Set.mem_Ioc]
  constructor
  · rintro ⟨h0, hle⟩
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hs0 : s = 0 := le_antisymm (not_lt.mp hnot) bot_le
      subst s
      rw [timeChangeInverse_zero hc_meas hε hc x] at h0
      exact absurd h0 (lt_irrefl 0)
    · have hmono := timeChangeClock_mono hc_meas hε hc x hle
      rw [timeChangeClock_timeChangeInverse hc_meas hε hc x s,
          timeChangeClock_timeChangeInverse hc_meas hε hc x t] at hmono
      exact hmono
  · rintro ⟨h0, hle⟩
    refine ⟨?_, timeChangeInverse_mono hc_meas hε hc x hle⟩
    have hlt : timeChangeInverse c x 0 < timeChangeInverse c x s :=
      timeChangeInverse_strictMono hc_meas hε hc x h0
    rwa [timeChangeInverse_zero hc_meas hε hc x] at hlt

private lemma map_timeChangeInverse_eq_withDensity {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K) (x : C(ℝ≥0, Fin d → ℝ)) :
    lebesgueNNReal.map (timeChangeInverse c x) =
      lebesgueNNReal.withDensity (fun r : ℝ≥0 ↦ (scalingDensity c x r : ℝ≥0∞)) := by
  have hmeas : Measurable (timeChangeInverse c x) :=
    (continuous_timeChangeInverse hc_meas hε hc x).measurable
  refine Kallenberg.Internal.JumpProcess.measure_ext_of_Iic (fun t ↦ ?_) fun t ↦ ?_
  · rw [Measure.map_apply hmeas measurableSet_Iic,
      timeChangeInverse_preimage_Iic hc_meas hε hc x t, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
    exact ENNReal.coe_ne_top
  · rw [Measure.map_apply hmeas measurableSet_Iic,
      timeChangeInverse_preimage_Iic hc_meas hε hc x t, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic,
      withDensity_apply _ measurableSet_Iic]
    have hset : Set.Iic t =ᵐ[lebesgueNNReal] Set.Ioc 0 t := by
      rw [ae_eq_set]
      constructor
      · refine measure_mono_null ?_ (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
        intro r hr
        simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, Set.mem_singleton_iff] at hr ⊢
        by_contra h0
        have hpos : 0 < r := lt_of_le_of_ne (bot_le : (0 : ℝ≥0) ≤ r) (Ne.symm h0)
        exact hr.2 ⟨hpos, hr.1⟩
      · have hempty : Set.Ioc 0 t \ Set.Iic t = ∅ := by
          ext r
          exact ⟨fun h ↦ absurd h.1.2 h.2, False.elim⟩
        rw [hempty]
        exact measure_empty
    calc (timeChangeClock c x t : ℝ≥0∞)
        = ∫⁻ r in Set.Ioc 0 t, ENNReal.ofReal ((c (x r))⁻¹ ^ 2) ∂lebesgueNNReal :=
          timeChangeClock_coe_ennreal hc_meas hε hc x t
      _ = ∫⁻ r in Set.Iic t, ENNReal.ofReal ((c (x r))⁻¹ ^ 2) ∂lebesgueNNReal :=
          (setLIntegral_congr hset).symm
      _ = ∫⁻ r in Set.Iic t, (scalingDensity c x r : ℝ≥0∞) ∂lebesgueNNReal := by
          refine lintegral_congr fun r ↦ ?_
          exact (scalingDensity_coe_ennreal c x r).symm

/-- Change of variables for the inverse `τ` of the clock:
`∫⁻_0^t g(τ_s) c(x_{τ_s})² ds = ∫⁻_0^{τ_t} g dr`. -/
theorem lintegral_timeChangePath_comp {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) (t : ℝ≥0) :
    (∫⁻ s in Set.Ioc 0 t, g (timeChangeInverse c x s) *
        ENNReal.ofReal ((c (x (timeChangeInverse c x s))) ^ 2) ∂lebesgueNNReal) =
      ∫⁻ r in Set.Ioc 0 (timeChangeInverse c x t), g r ∂lebesgueNNReal := by
  let τ : ℝ≥0 → ℝ≥0 := timeChangeInverse c x
  let F : ℝ≥0 → ℝ≥0∞ := fun r ↦ g r * ENNReal.ofReal ((c (x r)) ^ 2)
  have hF : Measurable F := by
    refine hg.mul ?_
    exact ENNReal.measurable_ofReal.comp ((hc_meas.comp x.continuous.measurable).pow_const 2)
  have hτ : Measurable τ := (continuous_timeChangeInverse hc_meas hε hc x).measurable
  have hmap := setLIntegral_map (μ := lebesgueNNReal) (f := F) (g := τ)
    (s := Set.Ioc 0 (τ t)) measurableSet_Ioc hF hτ
  rw [timeChangeInverse_preimage_Ioc hc_meas hε hc x t] at hmap
  rw [map_timeChangeInverse_eq_withDensity hc_meas hε hc x] at hmap
  have hρ : Measurable fun r : ℝ≥0 ↦ (scalingDensity c x r : ℝ≥0∞) := by
    have h : Measurable fun r : ℝ≥0 ↦ ENNReal.ofReal ((c (x r))⁻¹ ^ 2) :=
      ENNReal.measurable_ofReal.comp (measurable_scalingDensity hc_meas x)
    convert h using 1
    funext r
    exact scalingDensity_coe_ennreal c x r
  rw [setLIntegral_withDensity_eq_setLIntegral_mul lebesgueNNReal hρ hF measurableSet_Ioc] at hmap
  have hprod : ((fun r : ℝ≥0 ↦ (scalingDensity c x r : ℝ≥0∞)) * F) = g := by
    funext r
    have hpos : c (x r) ≠ 0 := (lt_of_lt_of_le hε (hc (x r)).1).ne'
    have ha : 0 ≤ (c (x r))⁻¹ ^ 2 := sq_nonneg _
    calc ((fun r : ℝ≥0 ↦ (scalingDensity c x r : ℝ≥0∞)) * F) r
        = (scalingDensity c x r : ℝ≥0∞) * F r := rfl
      _ = ENNReal.ofReal ((c (x r))⁻¹ ^ 2) *
            (g r * ENNReal.ofReal ((c (x r)) ^ 2)) := by rw [scalingDensity_coe_ennreal]
      _ = (ENNReal.ofReal ((c (x r))⁻¹ ^ 2) * ENNReal.ofReal ((c (x r)) ^ 2)) * g r := by
          rw [mul_comm (g r), mul_assoc]
      _ = ENNReal.ofReal (((c (x r))⁻¹ ^ 2) * (c (x r)) ^ 2) * g r := by
          rw [← ENNReal.ofReal_mul ha]
      _ = ENNReal.ofReal 1 * g r := by
          congr 1
          field_simp [hpos]
      _ = g r := by simp
  rw [hprod] at hmap
  exact hmap.symm

/-- Change of variables for the inverse `τ` of the clock:
`∫_0^t h(τ_s) c(x_{τ_s})² ds = ∫_0^{τ_t} h dr`. -/
theorem integral_timeChangePath_comp {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) {h : ℝ≥0 → ℝ} (hh : Measurable h) (t : ℝ≥0) :
    (∫ s in Set.Ioc 0 t, h (timeChangeInverse c x s) *
        (c (x (timeChangeInverse c x s))) ^ 2 ∂lebesgueNNReal) =
      ∫ r in Set.Ioc 0 (timeChangeInverse c x t), h r ∂lebesgueNNReal := by
  let τ : ℝ≥0 → ℝ≥0 := timeChangeInverse c x
  let F : ℝ≥0 → ℝ := fun r ↦ h r * (c (x r)) ^ 2
  have hF : Measurable F :=
    hh.mul ((hc_meas.comp x.continuous.measurable).pow_const 2)
  have hτ : Measurable τ := (continuous_timeChangeInverse hc_meas hε hc x).measurable
  have hmap := setIntegral_map (μ := lebesgueNNReal) (g := τ) (f := F)
    (s := Set.Ioc 0 (τ t)) measurableSet_Ioc hF.aestronglyMeasurable hτ.aemeasurable
  rw [timeChangeInverse_preimage_Ioc hc_meas hε hc x t] at hmap
  rw [map_timeChangeInverse_eq_withDensity hc_meas hε hc x] at hmap
  rw [setIntegral_withDensity_eq_setIntegral_smul (measurable_scalingDensity_nn hc_meas x) F measurableSet_Ioc] at hmap
  have hprod : ∀ r : ℝ≥0, (scalingDensity c x r) • F r = h r := by
    intro r
    have hpos : c (x r) ≠ 0 := (lt_of_lt_of_le hε (hc (x r)).1).ne'
    change (c (x r))⁻¹ ^ 2 * (h r * (c (x r)) ^ 2) = h r
    field_simp [hpos]
  simp_rw [hprod] at hmap
  exact hmap.symm

/-- The clock is strictly increasing. -/
theorem timeChangeClock_strictMono {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) : StrictMono (timeChangeClock c x) := by
  intro v u hvu
  have hKpos : 0 < K := lt_of_lt_of_le hε (((hc 0).1).trans (hc 0).2)
  have hKne : K ≠ 0 := hKpos.ne'
  have hcoef : 0 < ((K : ℝ)⁻¹ ^ 2) := sq_pos_of_ne_zero (inv_ne_zero hKne)
  have hdiff : 0 < (u : ℝ) - (v : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hvu)
  have hge := timeChangeClock_sub_ge hc_meas hε hc x hvu.le
  have hpos : 0 < ((K : ℝ)⁻¹ ^ 2) * ((u : ℝ) - (v : ℝ)) := mul_pos hcoef hdiff
  rw [← NNReal.coe_lt_coe]
  linarith

/-- The inverse of the clock at the value of the clock at `u` is `u`. -/
theorem timeChangeInverse_timeChangeClock {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) (u : ℝ≥0) :
    timeChangeInverse c x (timeChangeClock c x u) = u := by
  have hst := timeChangeClock_timeChangeInverse hc_meas hε hc x (timeChangeClock c x u)
  exact (timeChangeClock_strictMono hc_meas hε hc x).injective hst

/-- The time `u` is at most the inverse of the clock at `t` iff the clock at `u` is at most `t`. -/
theorem le_timeChangeInverse_iff {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) (t u : ℝ≥0) :
    u ≤ timeChangeInverse c x t ↔ timeChangeClock c x u ≤ t := by
  constructor
  · intro h
    have hmono := timeChangeClock_mono hc_meas hε hc x h
    rwa [timeChangeClock_timeChangeInverse hc_meas hε hc x t] at hmono
  · intro h
    have hmono := timeChangeInverse_mono hc_meas hε hc x h
    rwa [timeChangeInverse_timeChangeClock hc_meas hε hc x u] at hmono

end Kallenberg.Internal.StochasticEquations
