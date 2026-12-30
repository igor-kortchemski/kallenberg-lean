/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Remainder
-- `import all` for the private `integrable_indicator_ball_coord_mul`, `integrable_levyRemainder`
import all Kallenberg.Internal.InfinitelyDivisible.Remainder
public import Kallenberg.Compensator.Definitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.StochasticCalculus.DefinitionsCovariation

/-! # Auxiliary results: Centered truncation and the exponent identity

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ProcessCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open Kallenberg.Internal.InfinitelyDivisible
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Kallenberg.Internal.LevyProcesses.CutLaw

variable {d : ℕ}

/-- The characteristic triple obtained from `T` by restricting the Lévy measure to the closed ball
of radius `r` and setting the drift to zero. -/
noncomputable def small (T : LevyTriple d) (r : ℝ) : LevyTriple d where
  cov := T.cov
  drift := 0
  levy := T.levy.restrict {x | ‖x‖ ≤ r}
  posSemidef := T.posSemidef
  isLevyMeasure := by
    constructor
    · rw [Measure.restrict_apply (measurableSet_singleton 0)]
      by_cases h : (0 : EuclideanSpace ℝ (Fin d)) ∈ {x | ‖x‖ ≤ r}
      · rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h)]
        exact T.isLevyMeasure.zero
      · have hdisj : Disjoint ({0} : Set (EuclideanSpace ℝ (Fin d))) {x | ‖x‖ ≤ r} :=
          Set.disjoint_singleton_left.mpr h
        rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, measure_empty]
    · calc
        ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂(T.levy.restrict {x | ‖x‖ ≤ r})
            ≤ ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂T.levy :=
              lintegral_mono' Measure.restrict_le_self le_rfl
        _ < ∞ := T.isLevyMeasure.lintegral_lt_top

/-- The covariance, drift and Lévy measure of `small T r`. -/
theorem small_cov_drift_levy (T : LevyTriple d) (r : ℝ) :
    (small T r).cov = T.cov ∧ (small T r).drift = 0 ∧
      (small T r).levy = T.levy.restrict {x | ‖x‖ ≤ r} :=
  ⟨rfl, rfl, rfl⟩

private lemma truncCov_small_apply (T : LevyTriple d) (r h : ℝ) (i j : Fin d) :
    (small T r).truncCov h i j =
      T.cov i j + ∫ x in ({x | ‖x‖ ≤ h} ∩ {x | ‖x‖ ≤ r}), x i * x j ∂T.levy := by
  rw [LevyTriple.truncCov]
  change T.cov i j +
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x i * x j ∂(T.levy.restrict {x | ‖x‖ ≤ r}) =
    _
  rw [Measure.restrict_restrict (measurableSet_le (by fun_prop) measurable_const)]

/-- The truncated covariance of `small T r` at radius `1` agrees with the truncated covariance of
`T` at radius `r`, for `r ≤ 1`. -/
theorem cov (T : LevyTriple d) {r : ℝ} (hr' : r ≤ 1) :
    (small T r).truncCov 1 = T.truncCov r := by
  have hset : {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ (1 : ℝ)} ∩ {x | ‖x‖ ≤ r} =
      {x | ‖x‖ ≤ r} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hr', h⟩⟩
  ext i j
  rw [truncCov_small_apply, hset, LevyTriple.truncCov]

private lemma truncCov_small_self (T : LevyTriple d) (r : ℝ) :
    (small T r).truncCov r = T.truncCov r := by
  ext i j
  rw [truncCov_small_apply, Set.inter_self, LevyTriple.truncCov]

private lemma truncDrift_small (T : LevyTriple d) {r : ℝ} (hr' : r ≤ 1) :
    (small T r).truncDrift r = 0 := by
  rw [LevyTriple.truncDrift]
  have hmeas1 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖ ∧ ‖x‖ ≤ 1} :=
    (measurableSet_lt measurable_const
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) => ‖x‖)).inter
      (measurableSet_le
        (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) measurable_const)
  have h1 : ∫ x in {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖ ∧ ‖x‖ ≤ 1},
      x ∂(small T r).levy = 0 := by
    change ∫ x in {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖ ∧ ‖x‖ ≤ 1},
      x ∂(T.levy.restrict {x | ‖x‖ ≤ r}) = 0
    rw [Measure.restrict_restrict hmeas1]
    have hset : {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖ ∧ ‖x‖ ≤ 1} ∩ {x | ‖x‖ ≤ r} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hxr, _⟩, hxle⟩
      exact not_lt_of_ge hxle hxr
    rw [hset, Measure.restrict_empty]
    simp
  have h2 : ∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ r},
      x ∂(small T r).levy = 0 := by
    have hset : {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ r} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx1, hxr⟩
      linarith
    rw [hset, Measure.restrict_empty]
    simp
  have hdrift : (small T r).drift = 0 := rfl
  rw [hdrift, h1, h2]
  simp

/-- The Lévy–Khinchin exponent of `T` splits into the exponent of the small-jump triple `small T r`,
the large-jump integral and the truncated drift term. -/
theorem split (T : LevyTriple d) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (u : EuclideanSpace ℝ (Fin d)) :
    levyExponent T u = levyExponent (small T r) u +
      (∫ x in {x | r < ‖x‖}, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy) +
      (⟪T.truncDrift r, u⟫ : ℂ) * I := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ r}
  have hs : MeasurableSet s := measurableSet_le (by fun_prop) measurable_const
  have hR : Integrable (levyRemainder r u) T.levy :=
    integrable_levyRemainder r hr u T.isLevyMeasure
  have hmeas_large : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hcompl : ∫ x in sᶜ, levyRemainder r u x ∂T.levy =
      ∫ x in {x | r < ‖x‖}, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy := by
    have hset : sᶜ = {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖} := by
      ext x
      simp [s, not_le]
    rw [hset]
    refine setIntegral_congr_fun hmeas_large fun x hx => ?_
    have hxnot : x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ r} := by
      simp only [Set.mem_ofPred_eq, not_le]
      exact hx
    simp [levyRemainder, Set.indicator, hxnot]
  have hsplit : (∫ x in s, levyRemainder r u x ∂T.levy) +
        (∫ x in {x | r < ‖x‖}, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy) =
      ∫ x, levyRemainder r u x ∂T.levy := by
    rw [← hcompl]
    exact integral_add_compl hs hR
  have hT := levyExponent_eq_levyRemainder T hr u
  have hS := levyExponent_eq_levyRemainder (small T r) hr u
  have hdrift : (small T r).truncDrift r = 0 := truncDrift_small T hr'
  have hcov : (small T r).truncCov r = T.truncCov r := truncCov_small_self T r
  rw [hT, hS, hdrift, hcov]
  have hIs : (∫ x, levyRemainder r u x ∂(small T r).levy) =
      ∫ x in s, levyRemainder r u x ∂T.levy := rfl
  rw [hIs, ← hsplit, real_inner_comm (T.truncDrift r) u]
  simp
  ring

/-- The truncated covariances `T.truncCov (r n)` converge to the covariance `T.cov` as `r n → 0`
through `(0, 1]`. -/
theorem limit (T : LevyTriple d) {r : ℕ → ℝ}
    (hb : ∀ n, 0 < r n ∧ r n ≤ 1) (hz : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ T.truncCov (r n)) atTop (𝓝 T.cov) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hmeas_ball : ∀ n : ℕ,
      MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ r n} :=
    fun n => measurableSet_le (by fun_prop) measurable_const
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n x => {x | ‖x‖ ≤ r n}.indicator (fun x => x i * x j) x
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => ‖{x | ‖x‖ ≤ (1 : ℝ)}.indicator (fun x => x i * x j) x‖
  have hbound_int : Integrable bound T.levy :=
    (integrable_indicator_ball_coord_mul (d := d) T.isLevyMeasure (h := 1) i j).norm
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) T.levy := by
    intro n
    exact ((by fun_prop : Continuous
        (fun x : EuclideanSpace ℝ (Fin d) => x i * x j)).aestronglyMeasurable).indicator
      (hmeas_ball n)
  have h_bound : ∀ n, ∀ᵐ x ∂T.levy, ‖F n x‖ ≤ bound x := by
    intro n
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ r n}
    · have hx1 : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ (1 : ℝ)} := by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        exact hx.trans (hb n).2
      simp [F, bound, Set.indicator_of_mem hx, Set.indicator_of_mem hx1]
    · have hFx : F n x = 0 := by
        simp [F, Set.indicator_of_notMem hx]
      rw [hFx, norm_zero]
      positivity
  have h_lim : ∀ᵐ x ∂T.levy, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ)) := by
    refine ae_of_all _ fun x => ?_
    by_cases hx0 : x = 0
    · subst hx0
      have hzero : ∀ n, F n 0 = 0 := by
        intro n
        have hmem : (0 : EuclideanSpace ℝ (Fin d)) ∈ {x | ‖x‖ ≤ r n} := by
          simp [(hb n).1.le]
        simp [F, Set.indicator_of_mem hmem]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      simp [hzero n]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hev : ∀ᶠ n in atTop, r n < ‖x‖ := hz.eventually (Iio_mem_nhds hpos)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hnot : x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ r n} := by
        simp only [Set.mem_ofPred_eq, not_le]
        exact hn
      have hFn : F n x = 0 := by
        simp [F, Set.indicator_of_notMem hnot]
      simp [hFn]
  have hconv : Tendsto (fun n => ∫ x, F n x ∂T.levy) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_integral_of_dominated_convergence (μ := T.levy) (F := F)
      (f := fun _ => (0 : ℝ)) bound hF_meas hbound_int h_bound h_lim
    simpa using h
  have hlim_int : Tendsto (fun n => ∫ x in {x | ‖x‖ ≤ r n}, x i * x j ∂T.levy)
      atTop (𝓝 0) := by
    refine hconv.congr' (Eventually.of_forall fun n => ?_)
    exact (integral_indicator (μ := T.levy)
      (f := fun x : EuclideanSpace ℝ (Fin d) => x i * x j)
      (s := {x | ‖x‖ ≤ r n}) (hmeas_ball n))
  have htotal : Tendsto
      (fun n => T.cov i j + ∫ x in {x | ‖x‖ ≤ r n}, x i * x j ∂T.levy)
      atTop (𝓝 (T.cov i j + 0)) := tendsto_const_nhds.add hlim_int
  simpa [LevyTriple.truncCov, add_zero] using htotal

end Kallenberg.Internal.LevyProcesses.CutLaw
