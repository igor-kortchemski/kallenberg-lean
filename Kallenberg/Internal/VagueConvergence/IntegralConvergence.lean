/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
public import Kallenberg.LimitTheorems.StrongLaws
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results

Convergence of the integrals of functions with a null set of discontinuities; limits of point
processes.

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.RandomMeasureConvergence`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.VagueConvergence

/-! ### Integrals of indicators -/

/-- The integral of a constant multiple of an indicator, for a function with values in `ℝ≥0`. -/
theorem lintegral_indicator_const_nnreal {S : Type*} [MeasurableSpace S] {U : Set S} (hU : MeasurableSet U) (c : ℝ≥0) (μ : Measure S) :
    ∫⁻ s, (U.indicator (fun _ ↦ c) s : ℝ≥0) ∂μ = c * μ U := by
  simp_rw [ENNReal.coe_indicator]
  exact lintegral_indicator_const hU _

/-! ### Integrals of functions with a null set of discontinuities -/

section Integrals

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ : ∀ n, Ω n → Measure S}
  {ζ : Ω' → Measure S}

/-- [kallenberg2021], Lemma 23.17: if `ξ_n → ζ` in distribution for the vague topology, then
`ξ_n f → ζ f` in distribution for every bounded measurable function `f ≥ 0` with bounded support
whose set of discontinuities is almost surely `ζ`-null. It is needed that `f` is bounded, see
`exists_tendstoInLawVague_not_tendstoInDistribution_lintegral`. -/
theorem tendstoInDistribution_lintegral_of_tendstoInLawVague (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    (h : TendstoInLawVague ξ atTop ζ P P') {f : S → ℝ≥0} (hf : Measurable f) (hfb : ∃ C : ℝ≥0, ∀ s, f s ≤ C)
    (hfs : Bornology.IsBounded (Function.support f)) (hfd : ∀ᵐ ω ∂P', ζ ω {s | ¬ ContinuousAt f s} = 0) :
    TendstoInDistribution (fun n ω ↦ ∫⁻ s, f s ∂ξ n ω) atTop (fun ω ↦ ∫⁻ s, f s ∂ζ ω) P P' := by
  let _ : BorelSpace (BoundedlyFiniteMeasure S) := borelSpace_boundedlyFiniteMeasure
  let _ : TopologicalSpace.MetrizableSpace (BoundedlyFiniteMeasure S) := metrizableSpace_boundedlyFiniteMeasure
  let _ : MetricSpace (BoundedlyFiniteMeasure S) := TopologicalSpace.metrizableSpaceMetric _
  let _ : MetricSpace ℝ≥0∞ := TopologicalSpace.metrizableSpaceMetric _
  have hmeas : Measurable (Measure.boundedlyFiniteVersion : Measure S → BoundedlyFiniteMeasure S) :=
    measurable_boundedlyFiniteVersion (S := S)
  have hX : ∀ n, Measurable (fun ω : Ω n ↦ (ξ n ω).boundedlyFiniteVersion) :=
    fun n ↦ hmeas.comp (hξ n).measurable
  have hZ : Measurable (fun ω : Ω' ↦ (ζ ω).boundedlyFiniteVersion) :=
    hmeas.comp hζ.measurable
  have hconvD : TendstoInDistribution (fun n ω ↦ (ξ n ω).boundedlyFiniteVersion) atTop
      (fun ω ↦ (ζ ω).boundedlyFiniteVersion) P P' :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto (E := BoundedlyFiniteMeasure S) ℝ
      (fun n ↦ (hX n).aemeasurable) hZ.aemeasurable).mpr h
  let g : BoundedlyFiniteMeasure S → ℝ≥0∞ := fun μ ↦ ∫⁻ s, f s ∂(μ : Measure S)
  have hg : Measurable g :=
    (Measure.measurable_lintegral hf.coe_nnreal_ennreal).comp measurable_subtype_coe
  obtain ⟨C, hC⟩ := hfb
  have hcont : ∀ᵐ ω ∂P', ContinuousAt g ((ζ ω).boundedlyFiniteVersion) := by
    filter_upwards [hfd, hζ.ae_isBoundedlyFinite] with ω hω hfin
    have hval : ((ζ ω).boundedlyFiniteVersion : Measure S) = ζ ω :=
      coe_boundedlyFiniteVersion_of_isBoundedlyFinite hfin
    have hd : ((ζ ω).boundedlyFiniteVersion : Measure S) {s | ¬ ContinuousAt f s} = 0 := by rwa [hval]
    exact tendsto_lintegral_of_tendsto_of_measure_not_continuousAt_eq_zero (l := 𝓝 ((ζ ω).boundedlyFiniteVersion))
      (μ := fun μ => μ) (ν := (ζ ω).boundedlyFiniteVersion) tendsto_id hf hC hfs hd
  have hconv_g : TendstoInDistribution
      (fun n ω ↦ g ((ξ n ω).boundedlyFiniteVersion)) atTop (fun ω ↦ g ((ζ ω).boundedlyFiniteVersion)) P P' :=
    Kallenberg.continuousMapping_ae (fun n ω ↦ (ξ n ω).boundedlyFiniteVersion) (fun ω ↦ (ζ ω).boundedlyFiniteVersion)
      hX hZ g hg hcont hconvD
  refine hconv_g.congr ?_ ?_
  · intro n
    filter_upwards [(hξ n).ae_isBoundedlyFinite] with ω hfin
    simp only [g, coe_boundedlyFiniteVersion_of_isBoundedlyFinite hfin]
  · filter_upwards [hζ.ae_isBoundedlyFinite] with ω hfin
    simp only [g, coe_boundedlyFiniteVersion_of_isBoundedlyFinite hfin]

end Integrals

/-! ### Counterexample -/

/-- The non-random measures `(n + 1)⁻¹ δ_{1/(n + 1)²}`. -/
private noncomputable def counterMeasure (n : ℕ) : Measure ℝ :=
  ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (1 / ((n : ℝ) + 1) ^ 2)

/-- The function equal to `1/x` on `(0, 1]` and zero elsewhere. -/
private noncomputable def counterFunction : ℝ → ℝ≥0 :=
  fun x => if 0 < x ∧ x ≤ 1 then (x⁻¹).toNNReal else 0

/-- The counterexample function is measurable. -/
private lemma counterFunction_measurable : Measurable counterFunction := by
  classical
  have hg : Measurable (fun x : ℝ => (x⁻¹).toNNReal) :=
    continuous_real_toNNReal.measurable.comp measurable_inv
  have hset : MeasurableSet {x : ℝ | 0 < x ∧ x ≤ 1} := measurableSet_Ioc
  have hfun : counterFunction = fun x : ℝ =>
      if 0 < x ∧ x ≤ 1 then (x⁻¹).toNNReal else 0 := rfl
  rw [hfun]
  exact Measurable.ite hset hg measurable_const

/-- The counterexample function has bounded support. -/
private lemma counterFunction_support_bounded : Bornology.IsBounded (Function.support counterFunction) := by
  classical
  refine (Metric.isBounded_Ioc (0 : ℝ) 1).subset ?_
  intro x hx
  simp only [Function.mem_support, counterFunction] at hx
  split_ifs at hx with h
  · exact h
  · exact absurd rfl hx

/-- The value of the counterexample function at `1/(n + 1)²`. -/
private lemma counterFunction_point {n : ℕ} :
    counterFunction (1 / ((n : ℝ) + 1) ^ 2) = (((n + 1 : ℕ) : ℝ≥0) ^ 2) := by
  have hxpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
  have hxle : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hinv : (1 / ((n : ℝ) + 1) ^ 2)⁻¹ = ((n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [one_div, inv_inv]
    push_cast
    ring
  have hpow : Real.toNNReal (((n + 1 : ℕ) : ℝ) ^ 2) = (((n + 1 : ℕ) : ℝ≥0) ^ 2) := by
    rw [Real.toNNReal_pow (by positivity), Real.toNNReal_natCast]
  rw [counterFunction, ite_eq_left ⟨hxpos, hxle⟩, hinv, hpow]

/-- The integral of the counterexample function against the counterexample measures. -/
private lemma counterMeasure_lintegral_counterFunction (n : ℕ) :
    ∫⁻ s, counterFunction s ∂counterMeasure n = ((n + 1 : ℕ) : ℝ≥0∞) := by
  rw [counterMeasure, lintegral_smul_measure,
    lintegral_dirac' _ counterFunction_measurable.coe_nnreal_ennreal, counterFunction_point]
  simp only [smul_eq_mul]
  rw [ENNReal.coe_pow]
  set a : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)
  have h0 : a ≠ 0 := by simp [a]
  have ht : a ≠ ∞ := by simp [a]
  change a⁻¹ * a ^ 2 = a
  rw [pow_two, ← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]

/-- The counterexample measures are finite, hence boundedly finite. -/
private lemma counterMeasure_isBoundedlyFinite (n : ℕ) : (counterMeasure n).IsBoundedlyFinite := by
  classical
  have : IsFiniteMeasure (counterMeasure n) := ⟨by simp [counterMeasure]⟩
  infer_instance

/-- The constant sequence of counterexample measures is a random measure. -/
private lemma counterMeasure_isRandomMeasure (n : ℕ) :
    IsRandomMeasure (fun _ : Unit ↦ counterMeasure n) (Measure.dirac ()) := by
  refine ⟨measurable_const, ?_⟩
  filter_upwards with _
  exact counterMeasure_isBoundedlyFinite n

/-- The counterexample measures converge vaguely to zero. -/
private lemma counterMeasure_vague_tendsto :
    Tendsto (fun n ↦ (counterMeasure n).boundedlyFiniteVersion) atTop
      (𝓝 ((0 : Measure ℝ).boundedlyFiniteVersion)) := by
  rw [tendsto_boundedlyFiniteMeasure_iff]
  intro φ hφ
  have hcoe_n : ∀ n, ((counterMeasure n).boundedlyFiniteVersion : Measure ℝ) = counterMeasure n :=
    fun n => coe_boundedlyFiniteVersion_of_isBoundedlyFinite (counterMeasure_isBoundedlyFinite n)
  have hcoe_zero : (((0 : Measure ℝ).boundedlyFiniteVersion : Measure ℝ)) = 0 :=
    coe_boundedlyFiniteVersion_of_isBoundedlyFinite (by infer_instance)
  simp only [hcoe_n, hcoe_zero, lintegral_zero_measure]
  obtain ⟨C, hC⟩ := hφ.exists_le
  have hphi_int : ∀ n, ∫⁻ s, φ s ∂counterMeasure n =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * φ (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [counterMeasure, lintegral_smul_measure,
      lintegral_dirac' _ hφ.continuous.measurable.coe_nnreal_ennreal]
    simp only [smul_eq_mul]
  simp_rw [hphi_int]
  have h_inv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      using ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have h_bound_tendsto : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (C : ℝ≥0∞)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const h_inv (Or.inr (ENNReal.coe_ne_top (r := C)))
    simpa using h
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h_bound_tendsto) ε hε] with n hn
  calc
    ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * φ (1 / ((n : ℝ) + 1) ^ 2)
        ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (C : ℝ≥0∞) := by
          gcongr
          exact hC _
    _ ≤ ε := hn

/-- The counterexample measures converge in law, vaguely, to zero. -/
private lemma counterMeasure_tendstoInLawVague :
    TendstoInLawVague (fun n (_ : Unit) ↦ counterMeasure n) atTop (fun _ : Unit ↦ (0 : Measure ℝ))
      (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) := by
  intro F
  have hF : Tendsto (fun n ↦ F ((counterMeasure n).boundedlyFiniteVersion)) atTop
      (𝓝 (F ((0 : Measure ℝ).boundedlyFiniteVersion))) :=
    (F.continuous.tendsto _).comp counterMeasure_vague_tendsto
  simpa only [MeasureTheory.integral_dirac] using hF

/-- The integrals of the counterexample function do not converge in distribution to zero. -/
private lemma not_tendstoInDistribution_counter :
    ¬ TendstoInDistribution (fun n (_ : Unit) ↦ ∫⁻ s, counterFunction s ∂counterMeasure n) atTop
      (fun _ : Unit ↦ ∫⁻ s, counterFunction s ∂(0 : Measure ℝ)) (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) := by
  intro h
  have hzero : ∫⁻ s, counterFunction s ∂(0 : Measure ℝ) = 0 := lintegral_zero_measure _
  have hlim := h.tendsto
  simp_rw [counterMeasure_lintegral_counterFunction, hzero] at hlim
  simp only [Measure.map_dirac', measurable_const] at hlim
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
    (F := Set.Ici (1 : ℝ≥0∞)) isClosed_Ici
  simp [ProbabilityMeasure.coe_mk, Measure.dirac_apply' _ measurableSet_Ici, limsup_const] at hport

/-- [kallenberg2021], Lemma 23.17: the statement does not hold for all measurable functions `f ≥ 0`
with bounded support. On the line, take `f x = 1/x` for `0 < x ≤ 1` and `f x = 0` elsewhere, and the
non-random measures `ξ_n = (n + 1)⁻¹ δ_{1/(n + 1)²}`. They converge to `0`, but `ξ_n f = n + 1`. -/
theorem exists_tendstoInLawVague_not_tendstoInDistribution_lintegral :
    ∃ (μ : ℕ → Measure ℝ) (f : ℝ → ℝ≥0), (∀ n, IsRandomMeasure (fun _ : Unit ↦ μ n) (Measure.dirac ())) ∧ Measurable f ∧
      Bornology.IsBounded (Function.support f) ∧ (0 : Measure ℝ) {s | ¬ ContinuousAt f s} = 0 ∧
        TendstoInLawVague (fun n (_ : Unit) ↦ μ n) atTop (fun _ : Unit ↦ (0 : Measure ℝ)) (fun _ ↦ Measure.dirac ())
          (Measure.dirac ()) ∧
        ¬ TendstoInDistribution (fun n (_ : Unit) ↦ ∫⁻ s, f s ∂μ n) atTop (fun _ : Unit ↦ ∫⁻ s, f s ∂(0 : Measure ℝ))
          (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) := by
  exact ⟨counterMeasure, counterFunction, counterMeasure_isRandomMeasure, counterFunction_measurable,
    counterFunction_support_bounded, by simp, counterMeasure_tendstoInLawVague, not_tendstoInDistribution_counter⟩

end Kallenberg.Internal.VagueConvergence
