/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.Internal.StochasticIntegrators.ElementaryNormAndPasting
public import Kallenberg.Internal.BrownianCalculus.GaussianDensityLocalization
public import Kallenberg.Semimartingales.SemimartingaleIntegral
public import Kallenberg.Semimartingales.Tightness
public import Kallenberg.Semimartingales.ChangeOfMeasure
public import Kallenberg.Semimartingales.Quasimartingales

/-! # Semi-martingales are the stochastic integrators

Proof of [kallenberg2021], Theorem 20.22 (Bichteler, Dellacherie). The condition on the elementary
integrals gives the tightness of the integrals of the elementary processes bounded by `1`. Two
changes of measure, with bounded positive densities, make the stopped process integrable and the
expectations of these integrals bounded from above. So the process is a quasi-martingale for the new
measure, and a semi-martingale for both measures. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-! ### The sign function -/

/-- The real sign function has absolute value at most one. -/
private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

/-- Multiplication of a real number by its sign gives its absolute value. -/
private lemma real_sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]
    ring

/-- The real sign function is measurable. -/
private lemma measurable_real_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-! ### Elementary integrals of a measurable or integrable process -/

/-- An elementary integral is measurable when the integrator is measurable at every deterministic
time. -/
private lemma measurable_elementaryIntegral (V : StepProcess 𝓕) (hV : V.IsElementary) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : ∀ t, Measurable (Z t)) (T : ℝ≥0) : Measurable (V.integral Z T) := by
  classical
  choose a ha using hV.exists_time_eq
  change Measurable (fun ω ↦ ∑ k : Fin V.length, V.coeff k ω *
    (stoppedProcess Z (V.time k.succ) T ω - stoppedProcess Z (V.time k.castSucc) T ω))
  simp only [stoppedProcess, ha]
  exact Finset.measurable_sum _ fun k _ ↦ (measurable_stepProcess_coeff V k).mul ((hZ _).sub (hZ _))

/-- An elementary integral bounded by one is integrable if the integrator is integrable at every
deterministic time. -/
private lemma integrable_elementaryIntegral (V : StepProcess 𝓕) (hV : V.IsElementary)
    (hVone : ∀ t ω, |V.toProcess t ω| ≤ 1) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : ∀ t, Integrable (Z t) P) (T : ℝ≥0) : Integrable (V.integral Z T) P := by
  classical
  choose a ha using hV.exists_time_eq
  change Integrable (fun ω ↦ ∑ k : Fin V.length, V.coeff k ω *
    (stoppedProcess Z (V.time k.succ) T ω - stoppedProcess Z (V.time k.castSucc) T ω)) P
  simp only [stoppedProcess, ha]
  apply integrable_finsetSum
  intro k _hk
  by_cases hka : a k.castSucc = a k.succ
  · have hzero : (fun ω ↦ V.coeff k ω * (Z (min (T : WithTop ℝ≥0) (a k.succ)).untopA ω -
        Z (min (T : WithTop ℝ≥0) (a k.castSucc)).untopA ω)) = 0 := by
      funext ω
      simp [hka]
    rw [hzero]
    exact integrable_zero _ _ _
  · have hlt (ω : Ω) : V.time k.castSucc ω < V.time k.succ ω := by
      refine lt_of_le_of_ne (V.mono ω k.castSucc_le_succ) ?_
      rw [ha k.castSucc ω, ha k.succ ω]
      exact hka
    have hcoeff (ω : Ω) : ‖V.coeff k ω‖ ≤ 1 := by
      obtain ⟨s, hs⟩ := Kallenberg.Internal.Semimartingales.exists_toProcess_eq_coeff V k (hlt ω)
      rw [Real.norm_eq_abs, ← hs]
      exact hVone s ω
    exact (hZ _).sub (hZ _) |>.bdd_mul (measurable_stepProcess_coeff V k).aestronglyMeasurable
      (.of_forall hcoeff)

/-! ### Change of measure with a bounded positive density -/

/-- The density obtained by dividing a positive random variable by its expectation. -/
private noncomputable def normalizedDensity (P : Measure Ω) (ρ : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ ρ ω / ∫ x, ρ x ∂P

/-- The probability measure with a normalized positive density. -/
private noncomputable def normalizedProbability (P : Measure Ω) (ρ : Ω → ℝ) : Measure Ω :=
  P.withDensity fun ω ↦ ENNReal.ofReal (normalizedDensity P ρ ω)

/-- For a bounded positive variable `ρ` on a probability space: `ρ` is integrable with positive
expectation, and the normalized density is positive and bounded, with expectation `1`. -/
private lemma normalizedDensity_spec [IsProbabilityMeasure P] {ρ : Ω → ℝ} (hρ : Measurable ρ)
    (hpos : ∀ ω, 0 < ρ ω) {C : ℝ} (hC : ∀ ω, ρ ω ≤ C) :
    Integrable ρ P ∧ 0 < ∫ ω, ρ ω ∂P ∧
      (∀ ω, 0 < normalizedDensity P ρ ω) ∧
      (∀ ω, normalizedDensity P ρ ω ≤ C / ∫ x, ρ x ∂P) ∧
      (∫ ω, normalizedDensity P ρ ω ∂P) = 1 := by
  have hint : Integrable ρ P := .of_bound hρ.aestronglyMeasurable C (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (hpos ω)]
    exact hC ω)
  have hsupp : Function.support ρ = Set.univ := Set.eq_univ_of_forall fun ω ↦ (hpos ω).ne'
  have hc : 0 < ∫ ω, ρ ω ∂P := by
    apply (integral_pos_iff_support_of_nonneg (fun ω ↦ (hpos ω).le) hint).2
    rw [hsupp, measure_univ]
    norm_num
  have hdn (ω : Ω) : 0 < normalizedDensity P ρ ω := div_pos (hpos ω) hc
  refine ⟨hint, hc, hdn, fun ω ↦ ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (hC ω) hc.le
  · change (∫ ω, ρ ω / ∫ x, ρ x ∂P ∂P) = 1
    rw [integral_div, div_self hc.ne']

/-- A normalized positive density defines a probability measure. -/
private lemma isProbabilityMeasure_normalizedProbability [IsProbabilityMeasure P] {ρ : Ω → ℝ}
    (hρ : Measurable ρ) (hpos : ∀ ω, 0 < ρ ω) {C : ℝ} (hC : ∀ ω, ρ ω ≤ C) :
    IsProbabilityMeasure (normalizedProbability P ρ) := by
  obtain ⟨hint, hc, hdn, -, hone⟩ := normalizedDensity_spec (P := P) hρ hpos hC
  refine ⟨?_⟩
  rw [normalizedProbability, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simp only [normalizedDensity]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const _) (.of_forall fun ω ↦ (hdn ω).le)]
  rw [integral_div, div_self hc.ne']
  simp

/-- Integration against a normalized positive density is integration against its real density. -/
private lemma integral_normalizedProbability [IsProbabilityMeasure P] {ρ : Ω → ℝ}
    (hρ : Measurable ρ) (hpos : ∀ ω, 0 < ρ ω) {C : ℝ} (hC : ∀ ω, ρ ω ≤ C) (f : Ω → ℝ) :
    ∫ ω, f ω ∂normalizedProbability P ρ = ∫ ω, normalizedDensity P ρ ω * f ω ∂P := by
  obtain ⟨-, hc, hdn, -, -⟩ := normalizedDensity_spec (P := P) hρ hpos hC
  rw [normalizedProbability]
  change (∫ ω, f ω ∂P.withDensity fun ω ↦ ENNReal.ofReal (ρ ω / ∫ x, ρ x ∂P)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (hρ.div_const _).ennreal_ofReal (.of_forall fun ω ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (div_pos (hpos _) hc).le, smul_eq_mul, normalizedDensity]

/-- Normalized positive-density measures are equivalent to their base measure. -/
private lemma normalizedProbability_absolutelyContinuous [IsProbabilityMeasure P] {ρ : Ω → ℝ}
    (hρ : Measurable ρ) (hpos : ∀ ω, 0 < ρ ω) {C : ℝ} (hC : ∀ ω, ρ ω ≤ C) :
    normalizedProbability P ρ ≪ P ∧ P ≪ normalizedProbability P ρ := by
  obtain ⟨-, -, hdn, -, -⟩ := normalizedDensity_spec (P := P) hρ hpos hC
  refine ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous'
    (hρ.div_const _).ennreal_ofReal.aemeasurable (.of_forall fun ω ↦ ?_)⟩
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  exact hdn ω

/-- Integrability transfers to a normalized positive density when the corresponding weighted
function is integrable. -/
private lemma integrable_normalizedProbability [IsProbabilityMeasure P] {ρ : Ω → ℝ}
    (hρ : Measurable ρ) (hpos : ∀ ω, 0 < ρ ω) {C : ℝ} (hC : ∀ ω, ρ ω ≤ C)
    {f : Ω → ℝ} (hf : Integrable (fun ω ↦ ρ ω * f ω) P) : Integrable f (normalizedProbability P ρ) := by
  obtain ⟨-, hc, hdn, -, -⟩ := normalizedDensity_spec (P := P) hρ hpos hC
  change Integrable f (P.withDensity fun ω ↦ ENNReal.ofReal (ρ ω / ∫ x, ρ x ∂P))
  rw [integrable_withDensity_iff (hρ.div_const _).ennreal_ofReal
    (.of_forall fun ω ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun ω ↦ f ω * (ENNReal.ofReal (ρ ω / ∫ x, ρ x ∂P)).toReal) =
      fun ω ↦ (∫ x, ρ x ∂P)⁻¹ * (ρ ω * f ω) := by
    funext ω
    rw [ENNReal.toReal_ofReal (div_pos (hpos _) hc).le]
    ring
  rw [heq]
  exact hf.const_mul _

/-! ### Tightness of the elementary integrals -/

/-- The laws of the elementary integrals on `[0, T]` of the elementary processes bounded by `1`. -/
private noncomputable def elementaryIntegralLaws (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) : Set (Measure ℝ) :=
  {μ | ∃ V : StepProcess 𝓕, V.IsElementary ∧ (∀ t ω, |V.toProcess t ω| ≤ 1) ∧
    μ = P.map (V.integral X T)}

/-- Step for [kallenberg2021], Theorem 20.22: under its condition at time `T`, the laws of the
elementary integrals on `[0, T]` of the elementary processes bounded by `1` form a tight set. -/
private lemma isTightMeasureSet_elementaryIntegralLaws [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (T : ℝ≥0)
    (hcond : ∀ V : ℕ → StepProcess 𝓕, (∀ n, (V n).IsElementary) →
      Tendsto (fun n ↦ essSup (totalSup (V n).toProcess) P) atTop (𝓝 0) →
      TendstoInMeasure P (fun n ↦ (V n).integral X T) atTop fun _ ↦ 0) :
    IsTightMeasureSet (elementaryIntegralLaws (𝓕 := 𝓕) P X T) := by
  classical
  rw [isTightMeasureSet_iff_tendsto_measure_norm_gt]
  by_contra hlim
  let f : ℝ → ℝ≥0∞ := fun r ↦ ⨆ μ ∈ elementaryIntegralLaws (𝓕 := 𝓕) P X T, μ {x | r < ‖x‖}
  have hmeas (V : StepProcess 𝓕) (hV : V.IsElementary) : Measurable (V.integral X T) :=
    measurable_elementaryIntegral V hV (fun t ↦ (hX t).mono (𝓕.le t) le_rfl) T
  have hset (r : ℝ) : MeasurableSet {x : ℝ | r < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hf_le_one (r : ℝ) : f r ≤ 1 := by
    refine iSup_le fun μ ↦ iSup_le fun hμ ↦ ?_
    rcases hμ with ⟨V, hV, -, rfl⟩
    rw [Measure.map_apply (hmeas V hV) (hset r)]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hupper : ∃ ε : ℝ≥0∞, 0 < ε ∧ ¬ ∀ᶠ r in atTop, f r < ε := by
    by_contra! h
    apply hlim
    refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun r ↦ ha.trans_le zero_le, ?_⟩
    intro ε hε
    exact h ε hε
  obtain ⟨ε, hε, hfreq_not⟩ := hupper
  have hfreq : ∃ᶠ r in atTop, ε ≤ f r :=
    (not_eventually.1 hfreq_not).mono fun _ hr ↦ le_of_not_gt hr
  have hεtop : ε ≠ ∞ := by
    intro htop
    apply hfreq_not
    exact .of_forall fun r ↦ (hf_le_one r).trans_lt (by simp [htop])
  have hex (n : ℕ) : ∃ (r : ℝ) (V : StepProcess 𝓕), (n : ℝ) + 1 ≤ r ∧ V.IsElementary ∧
      (∀ t ω, |V.toProcess t ω| ≤ 1) ∧ ε / 2 < (P.map (V.integral X T)) {x | r < ‖x‖} := by
    obtain ⟨r, hnr, hr⟩ := frequently_atTop.1 hfreq ((n : ℝ) + 1)
    have hhalf : ε / 2 < f r := (ENNReal.half_lt_self hε.ne' hεtop).trans_le hr
    obtain ⟨μ, hμ⟩ := lt_iSup_iff.1 hhalf
    obtain ⟨hμmem, hμtail⟩ := lt_iSup_iff.1 hμ
    rcases hμmem with ⟨V, hV, hVone, rfl⟩
    exact ⟨r, V, hnr, hV, hVone, hμtail⟩
  choose r V hrn hV hVone htail using hex
  let _ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  choose W hWelem hWproc hWint using fun n ↦
    exists_isElementary_integral_eq_const_mul (V n) (hV n) (r n)⁻¹
  have hr (n : ℕ) : 0 < r n := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact hn.trans_le (hrn n)
  have hWone (n : ℕ) (t : ℝ≥0) (ω : Ω) : |(W n).toProcess t ω| ≤ 1 / ((n : ℝ) + 1) := by
    rw [hWproc n t ω]
    simp only [abs_mul, abs_of_pos (inv_pos.mpr (hr n))]
    calc
      (r n)⁻¹ * |(V n).toProcess t ω| ≤ (r n)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (hVone n t ω) (inv_nonneg.mpr (hr n).le)
      _ = 1 / r n := by rw [mul_one, one_div]
      _ ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (hrn n)
  have hWnorm (n : ℕ) : essSup (totalSup (W n).toProcess) P ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    apply essSup_le_of_ae_le
    · filter_upwards with ω
      refine iSup_le fun t ↦ ?_
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hWone n t ω)
    · isBoundedDefault
  have hWlim : Tendsto (fun n ↦ essSup (totalSup (W n).toProcess) P) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have henn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hreal
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henn
      (fun _ ↦ zero_le) hWnorm
  have htail_map (n : ℕ) : ε / 2 < P {ω | r n < ‖(V n).integral X T ω‖} := by
    have h := htail n
    rw [Measure.map_apply (hmeas (V n) (hV n)) (hset (r n))] at h
    exact h
  have hsubset (n : ℕ) : {ω | r n < ‖(V n).integral X T ω‖} ⊆
      {ω | 1 ≤ ‖(W n).integral X T ω - (fun _ : Ω ↦ (0 : ℝ)) ω‖ₑ} := by
    intro ω hω
    have hnorm : r n < |(V n).integral X T ω| := by simpa [Real.norm_eq_abs] using hω
    have hscaled : 1 < |(r n)⁻¹ * (V n).integral X T ω| := by
      have hdiv : 1 < |(V n).integral X T ω| / r n :=
        (lt_div_iff₀ (hr n)).2 (by simpa only [one_mul] using hnorm)
      calc
        1 < |(V n).integral X T ω| / r n := hdiv
        _ = |(r n)⁻¹ * (V n).integral X T ω| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (hr n))]
          ring
    change 1 ≤ ‖(W n).integral X T ω - (fun _ : Ω ↦ (0 : ℝ)) ω‖ₑ
    rw [sub_zero, hWint n X T ω]
    simp only [Real.enorm_eq_ofReal_abs]
    exact ENNReal.one_le_ofReal.2 hscaled.le
  have hconv := (tendstoInMeasure_iff_enorm.1 (hcond W hWelem hWlim)) 1 zero_lt_one (by simp)
  have hzero : ε / 2 ≤ 0 := ge_of_tendsto hconv (.of_forall fun n ↦
    (htail_map n).le.trans (measure_mono (hsubset n)))
  exact (not_le_of_gt (ENNReal.half_pos hε.ne')) hzero

/-- Tightness of the laws of the elementary integrals is preserved by a change of measure with a
bounded positive density. -/
private lemma isTightMeasureSet_elementaryIntegralLaws_normalizedProbability [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (T : ℝ≥0) {ρ : Ω → ℝ}
    (hρ : Measurable ρ) (hpos : ∀ ω, 0 < ρ ω) {C : ℝ} (hC : ∀ ω, ρ ω ≤ C)
    (htight : IsTightMeasureSet (elementaryIntegralLaws (𝓕 := 𝓕) P X T)) :
    IsTightMeasureSet (elementaryIntegralLaws (𝓕 := 𝓕) (normalizedProbability P ρ) X T) := by
  classical
  obtain ⟨-, hc, hdn, hdC, -⟩ := normalizedDensity_spec (P := P) hρ hpos hC
  let Q := normalizedProbability P ρ
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_normalizedProbability hρ hpos hC
  let D : ℝ := C / ∫ ω, ρ ω ∂P
  rw [isTightMeasureSet_iff_tendsto_measure_norm_gt] at htight ⊢
  have hmul : Tendsto (fun r ↦ ENNReal.ofReal D *
      (⨆ μ ∈ elementaryIntegralLaws (𝓕 := 𝓕) P X T, μ {x | r < ‖x‖})) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul htight (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ ↦ zero_le) fun r ↦ ?_
  refine iSup_le fun μ ↦ iSup_le fun hμ ↦ ?_
  rcases hμ with ⟨V, hV, hVone, rfl⟩
  have hmeas : Measurable (V.integral X T) :=
    measurable_elementaryIntegral V hV (fun t ↦ (hX t).mono (𝓕.le t) le_rfl) T
  have hset : MeasurableSet {x : ℝ | r < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  calc
    ((normalizedProbability P ρ).map (V.integral X T)) {x | r < ‖x‖} =
        ∫⁻ ω in (V.integral X T) ⁻¹' {x | r < ‖x‖}, ENNReal.ofReal (normalizedDensity P ρ ω) ∂P := by
      rw [Measure.map_apply hmeas hset, normalizedProbability, withDensity_apply _ (hmeas hset)]
    _ ≤ ∫⁻ _ω in (V.integral X T) ⁻¹' {x | r < ‖x‖}, ENNReal.ofReal D ∂P := by
      apply lintegral_mono_ae
      filter_upwards with ω
      exact ENNReal.ofReal_le_ofReal (hdC ω)
    _ = ENNReal.ofReal D * P ((V.integral X T) ⁻¹' {x | r < ‖x‖}) := by
      rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal D * ⨆ μ ∈ elementaryIntegralLaws (𝓕 := 𝓕) P X T, μ {x | r < ‖x‖} := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      rw [← Measure.map_apply hmeas hset]
      exact le_iSup_of_le (P.map (V.integral X T))
        (le_iSup_of_le ⟨V, hV, hVone, rfl⟩ le_rfl)

/-- If the laws of the elementary integrals on `[0, T]` form a tight set, then almost surely
`X_{t ∧ T} - X_0` is bounded in `t`. -/
private lemma ae_totalSup_stopped_sub_initial_lt_top [IsProbabilityMeasure P]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) (T : ℝ≥0)
    (htight : IsTightMeasureSet (elementaryIntegralLaws (𝓕 := 𝓕) P X T)) :
    ∀ᵐ ω ∂P, totalSup (fun t ω ↦ stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) t ω - X 0 ω) ω < ∞ := by
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) t ω - X 0 ω
  have hYad : Adapted 𝓕 Y :=
    (stronglyAdapted_stoppedProcess_of_rc h𝓕 (fun t ↦ (hX t).stronglyMeasurable) hrc
      (isStoppingTime_const 𝓕 T)).adapted.sub (fun t ↦ (hX 0).mono (𝓕.mono zero_le) le_rfl)
  have hYrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω := by
    filter_upwards [hrc] with ω hω
    exact (isRightContinuous_stoppedProcess hω (fun _ ↦ (T : WithTop ℝ≥0))).fun_sub IsRightContinuous.const
  apply ae_totalSup_lt_top_of_isTightMeasureSet hYad hYrc
  refine htight.subset ?_
  rintro μ ⟨τ, hτ, hfin, rfl⟩
  have hfin' : (Set.range fun ω ↦ (τ ω : WithTop ℝ≥0)).Finite := by
    rw [show (fun ω ↦ (τ ω : WithTop ℝ≥0)) = (fun x : ℝ≥0 ↦ (x : WithTop ℝ≥0)) ∘ τ from rfl,
      Set.range_comp]
    exact hfin.image _
  obtain ⟨V, hV, hVone, -, hVint⟩ := exists_isElementary_eq_indicator_optionalTime
    (𝓕 := 𝓕) hτ hfin'
  refine ⟨V, hV, hVone, Measure.map_congr (.of_forall fun ω ↦ ?_)⟩
  change stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) (τ ω) ω - X 0 ω = V.integral X T ω
  rw [hVint]
  simp only [stoppedProcess, min_comm]

/-- If almost surely `X_{t ∧ T} - X_0` is bounded in `t`, then some real random variable bounds
almost surely all `|X_{t ∧ T}|`. -/
private lemma exists_measurable_dominator_stoppedProcess [IsProbabilityMeasure P]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) (T : ℝ≥0)
    (hfin : ∀ᵐ ω ∂P, totalSup (fun t ω ↦ stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) t ω - X 0 ω) ω < ∞) :
    ∃ ξ : Ω → ℝ, Measurable ξ ∧ (∀ ω, 0 ≤ ξ ω) ∧
      ∀ᵐ ω ∂P, ∀ t, |stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) t ω| ≤ ξ ω := by
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) t ω - X 0 ω
  let ξ : Ω → ℝ := fun ω ↦ (totalSup Y ω).toReal + |X 0 ω|
  have hYad : Adapted 𝓕 Y :=
    (stronglyAdapted_stoppedProcess_of_rc h𝓕 (fun t ↦ (hX t).stronglyMeasurable) hrc
      (isStoppingTime_const 𝓕 T)).adapted.sub (fun t ↦ (hX 0).mono (𝓕.mono zero_le) le_rfl)
  have hYrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω := by
    filter_upwards [hrc] with ω hω
    exact (isRightContinuous_stoppedProcess hω (fun _ ↦ (T : WithTop ℝ≥0))).fun_sub IsRightContinuous.const
  let _ : P.IsComplete := h𝓕.isComplete
  have hm : AEMeasurable (fun ω ↦ totalSup Y ω) P := aemeasurable_totalSup Y
    (fun t ↦ (hYad t).mono (𝓕.le t) le_rfl |>.aemeasurable) hYrc
  have hreal : Measurable fun ω ↦ (totalSup Y ω).toReal :=
    (aemeasurable_iff_measurable.mp hm).ennreal_toReal
  refine ⟨ξ, by
    dsimp only [ξ]
    exact hreal.add (by simpa only [Real.norm_eq_abs] using ((hX 0).mono (𝓕.le 0) le_rfl).norm),
    fun ω ↦ add_nonneg (ENNReal.toReal_nonneg) (abs_nonneg _), ?_⟩
  filter_upwards [hfin] with ω hω t
  have hle : |Y t ω| ≤ (totalSup Y ω).toReal := by
    have h := ENNReal.toReal_mono hω.ne (le_iSup (fun s ↦ ‖Y s ω‖ₑ) t)
    rwa [toReal_enorm, Real.norm_eq_abs] at h
  calc
    |stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) t ω| =
        |(stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) t ω - X 0 ω) + X 0 ω| := by
      congr 1
      ring
    _ ≤ |Y t ω| + |X 0 ω| := abs_add_le _ _
    _ ≤ (totalSup Y ω).toReal + |X 0 ω| := add_le_add_left hle _

/-! ### Elementary integrals in `L¹` -/

/-- An elementary integral as an element of `L¹`, given integrability of the integrator at all
deterministic times. -/
private noncomputable def elementaryIntegralL1 (P : Measure Ω) (V : StepProcess 𝓕)
    (hV : V.IsElementary) (hVone : ∀ t ω, |V.toProcess t ω| ≤ 1) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : ∀ t, Integrable (Z t) P) (T : ℝ≥0) : Lp ℝ 1 P :=
  (memLp_one_iff_integrable.2 (integrable_elementaryIntegral V hV hVone hZ T)).toLp (V.integral Z T)

/-- The convex set in `L¹` formed by bounded elementary integrals. -/
private noncomputable def elementaryIntegralL1Set (P : Measure Ω) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : ∀ t, Integrable (Z t) P) (T : ℝ≥0) : Set (Lp ℝ 1 P) :=
  {ξ | ∃ (V : StepProcess 𝓕) (hV : V.IsElementary) (hVone : ∀ t ω, |V.toProcess t ω| ≤ 1),
    ξ = elementaryIntegralL1 P V hV hVone hZ T}

/-- The elementary integrals on `[0, T]` of the elementary processes bounded by `1` form a convex
subset of `L¹`. -/
private lemma convex_elementaryIntegralL1Set [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ t, Integrable (Z t) P) (T : ℝ≥0) :
    Convex ℝ (elementaryIntegralL1Set (𝓕 := 𝓕) P hZ T) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  intro ξ hξ ζ hζ a b ha hb hab
  rcases hξ with ⟨V, hV, hVone, rfl⟩
  rcases hζ with ⟨W, hW, hWone, rfl⟩
  obtain ⟨U, hU, hUproc, hUint⟩ := exists_isElementary_eq_const_mul_add_const_mul V W hV hW a b
  have hUone (t : ℝ≥0) (ω : Ω) : |U.toProcess t ω| ≤ 1 := by
    rw [hUproc t ω]
    calc
      |a * V.toProcess t ω + b * W.toProcess t ω| ≤ |a * V.toProcess t ω| + |b * W.toProcess t ω| := abs_add_le _ _
      _ = a * |V.toProcess t ω| + b * |W.toProcess t ω| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hVone t ω) ha) (mul_le_mul_of_nonneg_left (hWone t ω) hb)
      _ = 1 := by linarith
  refine ⟨U, hU, hUone, Lp.ext ?_⟩
  have hUi := memLp_one_iff_integrable.2 (integrable_elementaryIntegral U hU hUone hZ T)
  have hVi := memLp_one_iff_integrable.2 (integrable_elementaryIntegral V hV hVone hZ T)
  have hWi := memLp_one_iff_integrable.2 (integrable_elementaryIntegral W hW hWone hZ T)
  filter_upwards [Lp.coeFn_add (a • elementaryIntegralL1 P V hV hVone hZ T)
    (b • elementaryIntegralL1 P W hW hWone hZ T),
    Lp.coeFn_smul a (elementaryIntegralL1 P V hV hVone hZ T),
    Lp.coeFn_smul b (elementaryIntegralL1 P W hW hWone hZ T),
    hUi.coeFn_toLp, hVi.coeFn_toLp, hWi.coeFn_toLp] with ω hadd haV hbW hUcoe hVcoe hWcoe
  rw [hadd]
  simp only [Pi.add_apply]
  rw [haV, hbW]
  simp only [Pi.smul_apply, smul_eq_mul]
  change a * (hVi.toLp (V.integral Z T)) ω + b * (hWi.toLp (W.integral Z T)) ω =
    (hUi.toLp (U.integral Z T)) ω
  rw [hVcoe, hWcoe, hUcoe, hUint Z T ω]

/-- The laws of the variables of `elementaryIntegralL1Set` are the measures of
`elementaryIntegralLaws`. -/
private lemma image_map_elementaryIntegralL1Set {Z : ℝ≥0 → Ω → ℝ}
    (hZ : ∀ t, Integrable (Z t) P) (T : ℝ≥0) :
    (fun ξ : Lp ℝ 1 P ↦ P.map ξ) '' elementaryIntegralL1Set (𝓕 := 𝓕) P hZ T =
      elementaryIntegralLaws (𝓕 := 𝓕) P Z T := by
  classical
  ext μ
  constructor
  · rintro ⟨ξ, ⟨V, hV, hVone, rfl⟩, rfl⟩
    exact ⟨V, hV, hVone, Measure.map_congr
      (memLp_one_iff_integrable.2 (integrable_elementaryIntegral V hV hVone hZ T)).coeFn_toLp⟩
  · rintro ⟨V, hV, hVone, rfl⟩
    refine ⟨elementaryIntegralL1 P V hV hVone hZ T, ⟨V, hV, hVone, rfl⟩, ?_⟩
    exact Measure.map_congr (memLp_one_iff_integrable.2
      (integrable_elementaryIntegral V hV hVone hZ T)).coeFn_toLp

/-! ### The quasi-variation -/

/-- Step for [kallenberg2021], Theorem 20.22: if the elementary integrals on `[0, T]` of the
elementary processes bounded by `1` have expectation at most `C`, and `ξ` bounds the process `Z`,
stopped at `T`, then the quasi-variation of `Z` is at most `C + E ξ`. -/
private lemma quasiVariation_le_of_elementaryIntegral_bound [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} (hZad : Adapted 𝓕 Z) (hZint : ∀ t, Integrable (Z t) P)
    {ξ : Ω → ℝ} (hξint : Integrable ξ P)
    (hbound : ∀ᵐ ω ∂P, ∀ t, |Z t ω| ≤ ξ ω) (T : ℝ≥0)
    (hZstop : stoppedProcess Z (fun _ ↦ (T : WithTop ℝ≥0)) = Z) {C : ℝ}
    (hC : ∀ (V : StepProcess 𝓕) (_hV : V.IsElementary) (_hVone : ∀ t ω, |V.toProcess t ω| ≤ 1),
      ∫ ω, V.integral Z T ω ∂P ≤ C) :
    quasiVariation 𝓕 P Z ≤ ENNReal.ofReal (C + ∫ ω, ξ ω ∂P) := by
  classical
  unfold quasiVariation
  refine iSup_le fun n ↦ iSup_le fun t ↦ iSup_le fun ht₀ ↦ iSup_le fun ht ↦ ?_
  let u : Fin (n + 1) → ℝ≥0 := fun k ↦ t k
  have hu : StrictMono u := fun _ _ h ↦ ht h
  let d : ℕ → Ω → ℝ := fun k ω ↦ Z (t k) ω - (P[Z (t (k + 1)) | 𝓕 (t k)]) ω
  let e : Fin n → Ω → ℝ := fun k ω ↦ -Real.sign (d k ω)
  have hdmeas (k : Fin n) : Measurable[𝓕 (t k.castSucc)] (d k) :=
    (hZad _).sub stronglyMeasurable_condExp.measurable
  have hemeas (k : Fin n) : Measurable[𝓕 (t k.castSucc)] (e k) :=
    measurable_real_sign.comp (hdmeas k) |>.neg
  have heone (k : Fin n) (ω : Ω) : |e k ω| ≤ 1 := by
    dsimp only [e]
    rw [abs_neg]
    exact abs_real_sign_le_one _
  obtain ⟨V, hV, hVone, -, hVint⟩ := exists_isElementary_eq_sum_indicator_Ioc u hu e hemeas
    zero_le_one heone
  have heglobal (k : Fin n) : Measurable (e k) := (hemeas k).mono (𝓕.le _) le_rfl
  have heInt (k : Fin n) : Integrable (fun ω ↦ e k ω * (Z (t (k + 1)) ω - Z (t k.castSucc) ω)) P :=
    (hZint _).sub (hZint _) |>.bdd_mul (heglobal k).aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact heone k ω)
  have hstop (a : ℝ≥0) (ω : Ω) : stoppedProcess Z (fun _ ↦ (a : WithTop ℝ≥0)) T ω = Z a ω :=
    (congrArg (fun r : WithTop ℝ≥0 ↦ Z r.untopA ω) (min_comm _ _)).trans (congrFun (congrFun hZstop a) ω)
  have hVval (ω : Ω) : V.integral Z T ω =
      ∑ k : Fin n, e k ω * (Z (t (k + 1)) ω - Z (t k.castSucc) ω) := by
    rw [hVint]
    apply Finset.sum_congr rfl
    intro k _hk
    change e k ω * (stoppedProcess Z (fun _ ↦ (t (k + 1) : WithTop ℝ≥0)) T ω -
      stoppedProcess Z (fun _ ↦ (t k.castSucc : WithTop ℝ≥0)) T ω) = _
    rw [hstop, hstop]
  have hterm (k : Fin n) :
      ∫ ω, e k ω * (Z (t (k + 1)) ω - Z (t k.castSucc) ω) ∂P = ∫ ω, |d k ω| ∂P := by
    let g : Ω → ℝ := fun ω ↦ Real.sign (d k ω)
    have hgstrong : StronglyMeasurable[𝓕 (t k.castSucc)] g := by
      exact (measurable_real_sign.comp (hdmeas k)).stronglyMeasurable
    have hgone : ∀ ω, ‖g ω‖ ≤ 1 := fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_real_sign_le_one _
    have hgm : AEStronglyMeasurable g P := (hgstrong.mono (𝓕.le _)).aestronglyMeasurable
    have hgNext : Integrable (fun ω ↦ g ω * Z (t (k + 1)) ω) P :=
      (hZint _).bdd_mul hgm (.of_forall hgone)
    have hgNow : Integrable (fun ω ↦ g ω * Z (t k.castSucc) ω) P :=
      (hZint _).bdd_mul hgm (.of_forall hgone)
    have hgCond : Integrable (fun ω ↦ g ω * (P[Z (t (k + 1)) | 𝓕 (t k.castSucc)]) ω) P :=
      integrable_condExp.bdd_mul hgm (.of_forall hgone)
    have hpull : ∫ ω, g ω * (P[Z (t (k + 1)) | 𝓕 (t k.castSucc)]) ω ∂P =
        ∫ ω, g ω * Z (t (k + 1)) ω ∂P := by
      calc
        ∫ ω, g ω * (P[Z (t (k + 1)) | 𝓕 (t k.castSucc)]) ω ∂P =
            ∫ ω, (P[fun ω ↦ g ω * Z (t (k + 1)) ω | 𝓕 (t k.castSucc)]) ω ∂P := by
          apply integral_congr_ae
          exact (condExp_mul_of_stronglyMeasurable_left hgstrong hgNext (hZint _)).symm
        _ = ∫ ω, g ω * Z (t (k + 1)) ω ∂P := integral_condExp (𝓕.le _)
    calc
      ∫ ω, e k ω * (Z (t (k + 1)) ω - Z (t k.castSucc) ω) ∂P =
          ∫ ω, g ω * (Z (t k.castSucc) ω - Z (t (k + 1)) ω) ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        dsimp only [e, g]
        ring
      _ = (∫ ω, g ω * Z (t k.castSucc) ω ∂P) - ∫ ω, g ω * Z (t (k + 1)) ω ∂P := by
        simp_rw [mul_sub]
        exact integral_sub hgNow hgNext
      _ = (∫ ω, g ω * Z (t k.castSucc) ω ∂P) -
          ∫ ω, g ω * (P[Z (t (k + 1)) | 𝓕 (t k.castSucc)]) ω ∂P := by rw [hpull]
      _ = ∫ ω, g ω * d k ω ∂P := by
        rw [← integral_sub hgNow hgCond]
        apply integral_congr_ae
        filter_upwards with ω
        dsimp only [d]
        simp only [Fin.val_castSucc]
        ring
      _ = ∫ ω, |d k ω| ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        exact real_sign_mul_self _
  have hVsum : ∫ ω, V.integral Z T ω ∂P = ∑ k ∈ Finset.range n, ∫ ω, |d k ω| ∂P := by
    calc
      ∫ ω, V.integral Z T ω ∂P =
          ∫ ω, ∑ k : Fin n, e k ω * (Z (t (k + 1)) ω - Z (t k.castSucc) ω) ∂P :=
        integral_congr_ae (.of_forall hVval)
      _ = ∑ k : Fin n, ∫ ω, e k ω * (Z (t (k + 1)) ω - Z (t k.castSucc) ω) ∂P :=
        integral_finsetSum _ fun k _ ↦ heInt k
      _ = ∑ k : Fin n, ∫ ω, |d k ω| ∂P := Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = ∑ k ∈ Finset.range n, ∫ ω, |d k ω| ∂P := by
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ∫ ω, |d k ω| ∂P) n]
  have hreal : (∑ k ∈ Finset.range n, ∫ ω, |d k ω| ∂P) + ∫ ω, |Z (t n) ω| ∂P ≤
      C + ∫ ω, ξ ω ∂P := by
    rw [← hVsum]
    refine add_le_add (hC V hV hVone) ?_
    exact integral_mono_ae (hZint _).abs hξint (hbound.mono fun ω hω ↦ hω (t n))
  have hdint (k : ℕ) : Integrable (d k) P := (hZint _).sub integrable_condExp
  calc
    (∑ k ∈ Finset.range n, ∫⁻ ω, ‖Z (t k) ω - (P[Z (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P) +
        ∫⁻ ω, ‖Z (t n) ω‖ₑ ∂P =
      (∑ k ∈ Finset.range n, ENNReal.ofReal (∫ ω, |d k ω| ∂P)) +
        ENNReal.ofReal (∫ ω, |Z (t n) ω| ∂P) := by
      congr 1
      · apply Finset.sum_congr rfl
        intro k _hk
        change (∫⁻ ω, ‖d k ω‖ₑ ∂P) = _
        simp_rw [Real.enorm_eq_ofReal_abs]
        rw [← ofReal_integral_eq_lintegral_ofReal (hdint k).abs
          (.of_forall fun ω ↦ abs_nonneg _)]
      · simp_rw [Real.enorm_eq_ofReal_abs]
        rw [← ofReal_integral_eq_lintegral_ofReal (hZint _).abs
          (.of_forall fun ω ↦ abs_nonneg _)]
    _ = ENNReal.ofReal ((∑ k ∈ Finset.range n, ∫ ω, |d k ω| ∂P) + ∫ ω, |Z (t n) ω| ∂P) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ integral_nonneg_of_ae (.of_forall fun ω ↦ abs_nonneg _)),
        ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ ↦ integral_nonneg_of_ae (.of_forall fun ω ↦ abs_nonneg _))
          (integral_nonneg_of_ae (.of_forall fun ω ↦ abs_nonneg _))]
    _ ≤ ENNReal.ofReal (C + ∫ ω, ξ ω ∂P) := ENNReal.ofReal_le_ofReal hreal

/-! ### Semi-martingales -/

/-- A sub-martingale is a local sub-martingale. -/
private lemma isLocalSubmartingale_of_submartingale [IsProbabilityMeasure P] {S : ℝ≥0 → Ω → ℝ}
    (hS : Submartingale S 𝓕 P) : IsLocalSubmartingale 𝓕 P S := by
  refine ⟨fun t ↦ (hS.stronglyAdapted t).measurable, fun _ _ ↦ ⊤,
    isLocalizingSequence_const_top 𝓕 P, fun _ ↦ ?_⟩
  simp only [stoppedProcess_const_top]
  exact hS.sub_martingale (martingale_const_fun 𝓕 P (hS.stronglyAdapted 0) (hS.integrable 0))

/-- A super-martingale with right-continuous paths is a semi-martingale. -/
private lemma isSemimartingale_of_supermartingale [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {Y : ℝ≥0 → Ω → ℝ} (hY : Supermartingale Y 𝓕 P)
    (hYc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω) : IsSemimartingale 𝓕 P Y := by
  have hYnegRc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ -Y t ω := by
    filter_upwards [hYc] with ω hω
    simpa [Function.comp_def] using hω.continuous_comp continuous_neg
  obtain ⟨M, A, hdec, -⟩ := isSpecialSemimartingale_of_isLocalSubmartingale h𝓕
    (isLocalSubmartingale_of_submartingale hY.neg) hYnegRc
  have h := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.2
    (fun t ω ↦ -Y t ω) (fun t ω ↦ -Y t ω) ⟨M, A, hdec.toIsSemimartingaleDecomposition⟩
    ⟨M, A, hdec.toIsSemimartingaleDecomposition⟩ (-1) 0
  simpa using h

/-- Step for [kallenberg2021], Theorem 20.22: under its condition at time `T`, the process stopped
at `T` is a semi-martingale. -/
private lemma isSemimartingale_stoppedProcess_of_cond [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) (T : ℝ≥0)
    (hcond : ∀ V : ℕ → StepProcess 𝓕, (∀ n, (V n).IsElementary) →
      Tendsto (fun n ↦ essSup (totalSup (V n).toProcess) P) atTop (𝓝 0) →
      TendstoInMeasure P (fun n ↦ (V n).integral X T) atTop fun _ ↦ 0) :
    IsSemimartingale 𝓕 P (stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0))) := by
  classical
  let Z : ℝ≥0 → Ω → ℝ := stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0))
  have hZad : Adapted 𝓕 Z :=
    (stronglyAdapted_stoppedProcess_of_rc h𝓕 (fun t ↦ (hX t).stronglyMeasurable) hrc
      (isStoppingTime_const 𝓕 T)).adapted
  have hZstop : stoppedProcess Z (fun _ ↦ (T : WithTop ℝ≥0)) = Z := by
    dsimp only [Z]
    exact stoppedProcess_stoppedProcess_of_le_right (fun _ ↦ le_rfl)
  have htightP : IsTightMeasureSet (elementaryIntegralLaws (𝓕 := 𝓕) P X T) :=
    isTightMeasureSet_elementaryIntegralLaws hX T hcond
  have hfin := ae_totalSup_stopped_sub_initial_lt_top h𝓕 hX hrc T htightP
  obtain ⟨ξ, hξmeas, -, hboundP⟩ := exists_measurable_dominator_stoppedProcess h𝓕 hX hrc T hfin
  obtain ⟨ρ, hρ, hρpos, ⟨Cρ, hρC⟩, hρξ⟩ := exists_bounded_pos_integrable_mul (P := P) hξmeas
  let Q : Measure Ω := normalizedProbability P ρ
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_normalizedProbability hρ hρpos hρC
  obtain ⟨hQP, hPQ⟩ := normalizedProbability_absolutelyContinuous (P := P) hρ hρpos hρC
  have hQ𝓕 : 𝓕.IsCompleteFor Q := Kallenberg.Internal.BrownianCalculus.isCompleteFor_of_absolutelyContinuous h𝓕 hPQ hQP
  have hξQ : Integrable ξ Q := integrable_normalizedProbability hρ hρpos hρC hρξ
  have hboundQ : ∀ᵐ ω ∂Q, ∀ t, |Z t ω| ≤ ξ ω := hQP.ae_le hboundP
  have hZintQ (t : ℝ≥0) : Integrable (Z t) Q := by
    refine Integrable.mono' hξQ ((hZad t).mono (𝓕.le t) le_rfl).aestronglyMeasurable ?_
    filter_upwards [hboundQ] with ω hω
    rw [Real.norm_eq_abs]
    exact hω t
  have hint (V : StepProcess 𝓕) : V.integral Z T = V.integral X T := by
    have hhor (τ : Ω → WithTop ℝ≥0) (ω : Ω) : stoppedProcess Z τ T ω = stoppedProcess X τ T ω := by
      dsimp only [Z]
      rw [stoppedProcess_stoppedProcess]
      simp only [stoppedProcess, Pi.inf_apply]
      rw [min_left_comm, min_self, min_comm]
    funext ω
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hhor, hhor]
  have htightQ : IsTightMeasureSet (elementaryIntegralLaws (𝓕 := 𝓕) Q Z T) := by
    simp only [elementaryIntegralLaws, hint]
    exact isTightMeasureSet_elementaryIntegralLaws_normalizedProbability hX T hρ hρpos hρC htightP
  have htightQL1 : IsTightMeasureSet ((fun ξ : Lp ℝ 1 Q ↦ Q.map ξ) ''
      elementaryIntegralL1Set (𝓕 := 𝓕) Q hZintQ T) := by
    rwa [image_map_elementaryIntegralL1Set]
  obtain ⟨σ, hσ, hσpos, ⟨Cσ, hσC⟩, hbdd⟩ :=
    exists_bounded_pos_bddAbove_integral_mul (convex_elementaryIntegralL1Set hZintQ T) htightQL1
  let R : Measure Ω := normalizedProbability Q σ
  let _ : IsProbabilityMeasure R := isProbabilityMeasure_normalizedProbability hσ hσpos hσC
  obtain ⟨hRQ, hQR⟩ := normalizedProbability_absolutelyContinuous (P := Q) hσ hσpos hσC
  have hPR : P ≪ R := hPQ.trans hQR
  have hRP : R ≪ P := hRQ.trans hQP
  have hR𝓕 : 𝓕.IsCompleteFor R := Kallenberg.Internal.BrownianCalculus.isCompleteFor_of_absolutelyContinuous h𝓕 hPR hRP
  have hσξQ : Integrable (fun ω ↦ σ ω * ξ ω) Q :=
    hξQ.bdd_mul hσ.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hσpos ω)]
      exact hσC ω)
  have hξR : Integrable ξ R := integrable_normalizedProbability hσ hσpos hσC hσξQ
  have hboundR : ∀ᵐ ω ∂R, ∀ t, |Z t ω| ≤ ξ ω := hRQ.ae_le hboundQ
  have hZintR (t : ℝ≥0) : Integrable (Z t) R := by
    refine Integrable.mono' hξR ((hZad t).mono (𝓕.le t) le_rfl).aestronglyMeasurable ?_
    filter_upwards [hboundR] with ω hω
    rw [Real.norm_eq_abs]
    exact hω t
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨-, hc, -, -, -⟩ := normalizedDensity_spec (P := Q) hσ hσpos hσC
  have hExpectR (V : StepProcess 𝓕) (hV : V.IsElementary) (hVone : ∀ t ω, |V.toProcess t ω| ≤ 1) :
      ∫ ω, V.integral Z T ω ∂R ≤ B / ∫ ω, σ ω ∂Q := by
    have hmem : elementaryIntegralL1 Q V hV hVone hZintQ T ∈
        elementaryIntegralL1Set (𝓕 := 𝓕) Q hZintQ T := ⟨V, hV, hVone, rfl⟩
    have hboundσ : ∫ ω, σ ω * (elementaryIntegralL1 Q V hV hVone hZintQ T) ω ∂Q ≤ B :=
      hB ⟨elementaryIntegralL1 Q V hV hVone hZintQ T, hmem, rfl⟩
    have hboundσ' : ∫ ω, σ ω * V.integral Z T ω ∂Q ≤ B := by
      calc
        ∫ ω, σ ω * V.integral Z T ω ∂Q =
            ∫ ω, σ ω * (elementaryIntegralL1 Q V hV hVone hZintQ T) ω ∂Q := by
          apply integral_congr_ae
          filter_upwards [(memLp_one_iff_integrable.2
            (integrable_elementaryIntegral V hV hVone hZintQ T)).coeFn_toLp] with ω hω
          simp only [elementaryIntegralL1, hω]
        _ ≤ B := hboundσ
    rw [integral_normalizedProbability hσ hσpos hσC]
    calc
      ∫ ω, normalizedDensity Q σ ω * V.integral Z T ω ∂Q =
          (∫ ω, σ ω ∂Q)⁻¹ * ∫ ω, σ ω * V.integral Z T ω ∂Q := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with ω
        dsimp only [normalizedDensity]
        ring
      _ ≤ (∫ ω, σ ω ∂Q)⁻¹ * B := mul_le_mul_of_nonneg_left hboundσ' (inv_nonneg.mpr hc.le)
      _ = B / ∫ ω, σ ω ∂Q := by ring
  have hquasiLe : quasiVariation 𝓕 R Z ≤ ENNReal.ofReal (B / (∫ ω, σ ω ∂Q) + ∫ ω, ξ ω ∂R) :=
    quasiVariation_le_of_elementaryIntegral_bound hZad hZintR hξR hboundR T hZstop hExpectR
  have hquasi : IsQuasimartingale 𝓕 R Z :=
    { adapted := hZad
      integrable := hZintR
      isRightContinuous := by
        filter_upwards [hRP.ae_le hrc] with ω hω
        exact isRightContinuous_stoppedProcess hω (fun _ ↦ (T : WithTop ℝ≥0))
      quasiVariation_lt_top := hquasiLe.trans_lt ENNReal.ofReal_lt_top }
  obtain ⟨Y, W, ⟨hY, hYc⟩, ⟨hW, hWc⟩, hInd⟩ :=
    (isQuasimartingale_iff_exists_supermartingale_sub hR𝓕).1 hquasi
  have hYW : IsSemimartingale 𝓕 R (fun t ω ↦ Y t ω - W t ω) := by
    have h := (isSemimartingale_of_isLocalMartingale_and_linear hR𝓕).2.2 Y W
      (isSemimartingale_of_supermartingale hR𝓕 hY (hYc.mono fun _ h ↦ h.1.isRightContinuous))
      (isSemimartingale_of_supermartingale hR𝓕 hW (hWc.mono fun _ h ↦ h.1.isRightContinuous)) 1 (-1)
    simpa [sub_eq_add_neg] using h
  obtain ⟨M, A, hdec⟩ := hYW
  have hZsemiR : IsSemimartingale 𝓕 R Z :=
    ⟨M, A, { hdec with adapted := hZad, indistinguishable := hInd.trans hdec.indistinguishable }⟩
  exact isSemimartingale_of_forall_measure_eq_zero (P := R) (Q := P) hR𝓕
    (fun _ _ _ _ hRA ↦ hPR hRA) hZsemiR

/-! ### Continuity of the elementary integrals of a semi-martingale -/

/-- An elementary process has finite total supremum everywhere. -/
private lemma totalSup_lt_top_of_isElementary {V : StepProcess 𝓕} (hV : V.IsElementary) (ω : Ω) :
    totalSup V.toProcess ω < ∞ := by
  obtain ⟨C, hC⟩ := hV.bounded
  calc
    totalSup V.toProcess ω ≤ ENNReal.ofReal C := iSup_le fun t ↦ by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hC t ω)
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Convergence of essential suprema gives almost-everywhere convergence of total suprema. -/
private lemma ae_tendsto_totalSup (V : ℕ → StepProcess 𝓕)
    (hlim : Tendsto (fun n ↦ essSup (totalSup (V n).toProcess) P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ totalSup (V n).toProcess ω) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.2 (fun n ↦ ENNReal.ae_le_essSup (μ := P)
    (totalSup (V n).toProcess))] with ω hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) (fun n ↦ hω n)

/-- If numbers of `[0, ∞]` tend to `0`, their real values have a common upper bound. -/
private lemma exists_real_bound_of_tendsto_toReal {a : ℕ → ℝ≥0∞}
    (hlim : Tendsto a atTop (𝓝 0)) : ∃ C : ℝ, ∀ n, (a n).toReal ≤ C := by
  have hreal : Tendsto (fun n ↦ (a n).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hreal).exists_norm_le
  exact ⟨C, fun n ↦ by simpa [Real.norm_of_nonneg ENNReal.toReal_nonneg] using hC _ (Set.mem_range_self n)⟩

/-- If `Y*_T → 0` in probability, then `Y_T → 0` in probability. -/
private lemma tendstoInMeasure_of_runningSup {Y : ℕ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (h : TendstoInMeasure P (fun n ↦ runningSup (Y n) T) atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ↦ Y n T) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_enorm]
  intro ε hε _hεtop
  have h' := (tendstoInMeasure_zero_iff (fun n ↦ runningSup (Y n) T)).1 h ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun n ↦ zero_le) (fun n ↦ measure_mono fun ω hω ↦ ?_)
  have hω' : ε ≤ ‖Y n T ω‖ₑ := by simpa using hω
  exact hω'.trans (le_iSup₂ (f := fun s (_ : s ≤ T) ↦ ‖Y n s ω‖ₑ) T le_rfl)

/-- Step for [kallenberg2021], Theorem 20.22, the direct implication: if `X` is a semi-martingale
and elementary processes tend uniformly to `0`, then their elementary integrals with respect to `X`
tend to `0` in probability. -/
private lemma tendstoInMeasure_integral_of_isSemimartingale [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hsm : IsSemimartingale 𝓕 P X)
    (V : ℕ → StepProcess 𝓕) (hV : ∀ n, (V n).IsElementary)
    (hlim : Tendsto (fun n ↦ essSup (totalSup (V n).toProcess) P) atTop (𝓝 0)) (T : ℝ≥0) :
    TendstoInMeasure P (fun n ↦ (V n).integral X T) atTop fun _ ↦ 0 := by
  classical
  have hnorm := ae_tendsto_totalSup V hlim
  have hbound : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n, ∀ s : ℝ≥0, 0 < s → s ≤ T → |(V n).toProcess s ω| ≤ C := by
    filter_upwards [hnorm] with ω hω
    obtain ⟨C, hC⟩ := exists_real_bound_of_tendsto_toReal hω
    refine ⟨C, fun n s _ _ ↦ ?_⟩
    have hle := ENNReal.toReal_mono (totalSup_lt_top_of_isElementary (hV n) ω).ne
      (le_iSup (fun u ↦ ‖(V n).toProcess u ω‖ₑ) s)
    rw [toReal_enorm, Real.norm_eq_abs] at hle
    exact hle.trans (hC n)
  have hpath : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → s ≤ T →
      Tendsto (fun n ↦ (V n).toProcess s ω) atTop (𝓝 0) := by
    filter_upwards [hnorm] with ω hω s _ _
    exact tendsto_zero_iff_enorm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
      (fun _ ↦ zero_le) fun n ↦ le_iSup (fun u ↦ ‖(V n).toProcess u ω‖ₑ) s)
  have hrun : TendstoInMeasure P (fun n ↦ runningSup ((V n).integral X) T) atTop (fun _ ↦ 0) :=
    Kallenberg.Internal.Semimartingales.tendstoInMeasure_runningSup_predictableIntegral_of_ae_bounded h𝓕
      (fun n ↦ (isPredictableIntegral_stepProcess h𝓕 hsm (V n)).2) hbound hpath
  exact tendstoInMeasure_of_runningSup hrun

/-- [kallenberg2021], Theorem 20.22: adapted right-continuous processes are semi-martingales exactly
when their elementary integrals are continuous at zero in probability. -/
theorem isSemimartingale_iff_forall_isElementary_tendstoInMeasure_integral [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    IsSemimartingale 𝓕 P X ↔ ∀ V : ℕ → StepProcess 𝓕, (∀ n, (V n).IsElementary) →
      Tendsto (fun n ↦ essSup (totalSup (V n).toProcess) P) atTop (𝓝 0) →
        ∀ t : ℝ≥0, 0 < t → TendstoInMeasure P (fun n ↦ (V n).integral X t) atTop fun _ ↦ 0 := by
  constructor
  · intro hsm V hV hlim t _
    exact tendstoInMeasure_integral_of_isSemimartingale h𝓕 hsm V hV hlim t
  · intro hcond
    apply isSemimartingale_of_forall_stoppedProcess_nat h𝓕 hX
    intro n
    cases n with
    | zero =>
        have hzero : stoppedProcess X (fun _ ↦ (0 : WithTop ℝ≥0)) = fun _ ω ↦ X 0 ω := by
          funext t ω
          simpa using (stoppedProcess_eq_of_ge (u := X) (τ := fun _ ↦ (0 : WithTop ℝ≥0))
            (i := t) (ω := ω) bot_le)
        have hconst := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 (fun _ ω ↦ X 0 ω)
          (Kallenberg.Internal.Semimartingales.isLocalMartingale_const_of_stronglyMeasurable (hX 0).stronglyMeasurable)
          (.of_forall fun _ ↦ IsCadlag.const)
        simpa only [Nat.cast_zero, WithTop.coe_zero, hzero] using hconst
    | succ n =>
        simpa only [Nat.cast_add, Nat.cast_one] using
          (isSemimartingale_stoppedProcess_of_cond h𝓕 hX hrc (n + 1)
            (fun V hV hlim ↦ hcond V hV hlim (n + 1) (by positivity)))

end Kallenberg.Internal.StochasticIntegrators
