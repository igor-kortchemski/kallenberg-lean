/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Kallenberg.Internal.LimitTheorems.ImportsConvergence

/-! # Convergence in probability and in distribution, uniform integrability

[kallenberg2021], 5.1 to 5.11.

For Lemma 5.11 (ii), two versions are given: a literal reading, written as a proposition with a
counterexample, and a modified statement, which is proved. -/

@[expose] public section

open Filter TopologicalSpace MeasureTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

section Moments
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- [kallenberg2021], Lemma 5.1: the second-moment lower tail bound, allowing an infinite second
moment. -/
theorem second_moment_lower_tail [IsProbabilityMeasure P] {X : Ω → ℝ} (_hX : Measurable X)
    (_hpos : ∀ᵐ ω ∂P, 0 ≤ X ω) (_hint : Integrable X P)
    (_hmean : 0 < ∫ ω, X ω ∂P) {r : ℝ} (_hr : 0 < r) :
    ENNReal.ofReal (max (1 - r) 0) ^ 2 * (ENNReal.ofReal (∫ ω, X ω ∂P)) ^ 2 /
        (∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P) ≤
      P {ω | r * (∫ ω, X ω ∂P) < X ω} := by
  by_cases hr1 : 1 ≤ r
  · simp [max_eq_right (sub_nonpos.mpr hr1)]
  · have hr1' : 0 ≤ 1 - r := sub_nonneg.mpr (le_of_not_ge hr1)
    rw [max_eq_left hr1', ← mul_pow, ← ENNReal.ofReal_mul hr1']
    have heq : (1 - r) * (∫ ω, X ω ∂P) =
        (∫ ω, X ω ∂P) - r * (∫ ω, X ω ∂P) := by ring
    rw [heq]
    exact ENNReal.div_le_of_le_mul
      (MeasureTheory.ofReal_mean_sub_sq_le_tail_mul_second_moment _hX _hpos _hint
        (mul_pos _hr _hmean).le)

/-- [kallenberg2021], Lemma 5.1: Markov's bound at a positive multiple of the mean. -/
theorem mean_multiple_upper_tail [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (hpos : ∀ᵐ ω ∂P, 0 ≤ X ω) (hint : Integrable X P)
    (hmean : 0 < ∫ ω, X ω ∂P) {r : ℝ} (hr : 0 < r) :
    P {ω | r * (∫ ω, X ω ∂P) < X ω} ≤ (ENNReal.ofReal r)⁻¹ := by
  have ht : 0 < r * (∫ ω, X ω ∂P) := mul_pos hr hmean
  calc
    P {ω | r * (∫ ω, X ω ∂P) < X ω} ≤
        P {ω | ENNReal.ofReal (r * (∫ ω, X ω ∂P)) ≤ ENNReal.ofReal (X ω)} :=
      measure_mono (fun _ hx ↦ ENNReal.ofReal_le_ofReal hx.le)
    _ ≤ (∫⁻ ω, ENNReal.ofReal (X ω) ∂P) /
        ENNReal.ofReal (r * (∫ ω, X ω ∂P)) :=
      meas_ge_le_lintegral_div hX.ennreal_ofReal.aemeasurable
        (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top
    _ = (ENNReal.ofReal r)⁻¹ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint hpos,
        ← ENNReal.ofReal_div_of_pos ht]
      have heq : (∫ ω, X ω ∂P) / (r * (∫ ω, X ω ∂P)) = 1 / r := by
        field_simp
      rw [heq, ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_one, one_div]
end Moments

section Convergence
variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [PseudoMetricSpace S] [MeasurableSpace S]
    {X : ℕ → Ω → S} {Z : Ω → S}

/-- [kallenberg2021], Lemma 5.2(i): convergence in probability uses strict positive distance
thresholds. -/
theorem tendstoInMeasure_iff_strict_distance_tail [IsProbabilityMeasure P] [BorelSpace S] [SecondCountableTopology S] :
    TendstoInMeasure P X atTop Z ↔ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P {ω | ε < dist (X n ω) (Z ω)}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist]
  constructor
  · intro h ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ zero_le) (fun n ↦ measure_mono (fun ω (hx : ε < dist (X n ω) (Z ω)) ↦ hx.le))
  · intro h ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (by positivity))
      (fun _ ↦ zero_le) (fun n ↦ measure_mono (fun ω (hx : ε ≤ dist (X n ω) (Z ω)) ↦
        lt_of_lt_of_le (half_lt_self hε) hx))

/-- [kallenberg2021], Lemma 5.2(i–ii): convergence in probability is equivalent to convergence of
the truncated mean distance. -/
theorem tendstoInMeasure_iff_truncated_distance_mean [IsProbabilityMeasure P] [BorelSpace S] [SecondCountableTopology S]
    (_hX : ∀ n, Measurable (X n)) (_hZ : Measurable Z) :
    TendstoInMeasure P X atTop Z ↔
      Tendsto (fun n ↦ ∫ ω, min (dist (X n ω) (Z ω)) 1 ∂P) atTop (𝓝 0) := by
  exact MeasureTheory.tendstoInMeasure_iff_integral_min_dist _hX _hZ

/-- [kallenberg2021], Lemma 5.2(i–iii): every subsequence has a further almost surely convergent
subsequence. -/
theorem tendstoInMeasure_iff_subsequence_ae [IsProbabilityMeasure P] [BorelSpace S] [SecondCountableTopology S]
    (hX : ∀ n, Measurable (X n)) (_hZ : Measurable Z) :
    TendstoInMeasure P X atTop Z ↔
      ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (ns (ms n)) ω) atTop (𝓝 (Z ω)) := by
  exact exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ (hX n).aestronglyMeasurable)

/-- [kallenberg2021], Lemma 5.2: almost sure convergence implies convergence in probability. -/
theorem tendstoInMeasure_of_almostSure_tendsto [IsProbabilityMeasure P] [BorelSpace S] [SecondCountableTopology S]
    (hX : ∀ n, Measurable (X n)) (_hZ : Measurable Z)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω))) :
    TendstoInMeasure P X atTop Z := by
  exact tendstoInMeasure_of_tendsto_ae (fun n ↦ (hX n).aestronglyMeasurable) h

/-- [kallenberg2021], Lemma 5.3: a measurable map continuous at the limit almost surely preserves
convergence in probability. -/
theorem tendstoInMeasure_comp_of_ae_continuousAt [IsProbabilityMeasure P] [BorelSpace S] [SecondCountableTopology S]
    {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T] [BorelSpace T]
    [SecondCountableTopology T] (hX : ∀ n, Measurable (X n)) (_hZ : Measurable Z)
    {f : S → T} (hf : Measurable f) (hcont : ∀ᵐ ω ∂P, ContinuousAt f (Z ω))
    (h : TendstoInMeasure P X atTop Z) :
    TendstoInMeasure P (fun n ↦ f ∘ X n) atTop (f ∘ Z) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff
    (fun n ↦ (hf.comp (hX n)).aestronglyMeasurable)]
  intro ns hns
  obtain ⟨ms, hms, hae⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [hae, hcont] with ω hω hcω
  exact hcω.tendsto.comp hω

/-- [kallenberg2021], Lemma 5.2: convergence in probability is invariant under homeomorphisms, hence
under compatible changes of metric. -/
theorem tendstoInMeasure_homeomorph_iff [IsProbabilityMeasure P] [BorelSpace S] [SecondCountableTopology S]
    {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T] [BorelSpace T]
    [SecondCountableTopology T] (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (e : S ≃ₜ T) :
    TendstoInMeasure P (fun n ↦ e ∘ X n) atTop (e ∘ Z) ↔
      TendstoInMeasure P X atTop Z := by
  constructor
  · intro h
    simpa only [Function.comp_def, e.symm_apply_apply] using
      tendstoInMeasure_comp_of_ae_continuousAt
        (fun n ↦ e.continuous.measurable.comp (hX n))
        (e.continuous.measurable.comp hZ) e.symm.continuous.measurable
        (Filter.Eventually.of_forall (fun _ ↦ e.symm.continuous.continuousAt)) h
  · exact tendstoInMeasure_comp_of_ae_continuousAt hX hZ e.continuous.measurable
      (Filter.Eventually.of_forall (fun _ ↦ e.continuous.continuousAt))
end Convergence

/-- [kallenberg2021], Lemma 5.4: convergence in probability in a countable product is coordinatewise
convergence, using a compatible product pseudometric. -/
theorem tendstoInMeasure_countable_product_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Type*} [∀ k, PseudoMetricSpace (S k)] [∀ k, MeasurableSpace (S k)]
    [∀ k, BorelSpace (S k)] [∀ k, SecondCountableTopology (S k)]
    {X : ℕ → Ω → (∀ k, S k)} {Z : Ω → (∀ k, S k)}
    (_hX : ∀ n, Measurable (X n)) (_hZ : Measurable Z) :
    letI : PseudoMetricSpace (∀ k, S k) := pseudoMetrizableSpacePseudoMetric (∀ k, S k)
    TendstoInMeasure P X atTop Z ↔
      ∀ k, TendstoInMeasure P (fun n ω ↦ X n ω k) atTop (fun ω ↦ Z ω k) := by
  let : PseudoMetricSpace (∀ k, S k) := pseudoMetrizableSpacePseudoMetric (∀ k, S k)
  constructor
  · intro h k
    exact tendstoInMeasure_comp_of_ae_continuousAt _hX _hZ
      (measurable_pi_apply k)
      (Filter.Eventually.of_forall (fun _ ↦ (continuous_apply k).continuousAt)) h
  · intro h
    rw [exists_seq_tendstoInMeasure_atTop_iff
      (fun n ↦ (_hX n).aestronglyMeasurable)]
    intro ns hns
    obtain ⟨ms, hms, hae⟩ := MeasureTheory.exists_seq_tendsto_ae_coordinates
      (fun k ↦ (h k).comp hns.tendsto_atTop)
    refine ⟨ms, hms, ?_⟩
    filter_upwards [hae] with ω hω
    exact tendsto_pi_nhds.mpr hω

section Arithmetic
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℕ → Ω → ℝ} {Z W : Ω → ℝ}

/-- [kallenberg2021], Corollary 5.5(i): real linear combinations preserve convergence in
probability. -/
theorem tendstoInMeasure_linear_combination
    (_hX : ∀ n, Measurable (X n)) (_hY : ∀ n, Measurable (Y n))
    (_hZ : Measurable Z) (_hW : Measurable W)
    (_hXZ : TendstoInMeasure P X atTop Z) (_hYW : TendstoInMeasure P Y atTop W)
    (a b : ℝ) : TendstoInMeasure P (fun n ω ↦ a * X n ω + b * Y n ω)
      atTop (fun ω ↦ a * Z ω + b * W ω) := by
  exact tendstoInMeasure_comp_of_ae_continuousAt
    (fun n ↦ (_hX n).prodMk (_hY n)) (_hZ.prodMk _hW)
    (f := fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) (by fun_prop)
    (Filter.Eventually.of_forall (fun _ ↦ by fun_prop))
    (_hXZ.prod_mk_of_measurable _hX _hY _hYW)

/-- [kallenberg2021], Corollary 5.5(ii): products preserve convergence in probability. -/
theorem tendstoInMeasure_product
    (_hX : ∀ n, Measurable (X n)) (_hY : ∀ n, Measurable (Y n))
    (_hZ : Measurable Z) (_hW : Measurable W)
    (_hXZ : TendstoInMeasure P X atTop Z) (_hYW : TendstoInMeasure P Y atTop W) :
    TendstoInMeasure P (fun n ω ↦ X n ω * Y n ω) atTop (fun ω ↦ Z ω * W ω) := by
  exact tendstoInMeasure_comp_of_ae_continuousAt
    (fun n ↦ (_hX n).prodMk (_hY n)) (_hZ.prodMk _hW)
    (f := fun p : ℝ × ℝ ↦ p.1 * p.2) (by fun_prop)
    (Filter.Eventually.of_forall (fun _ ↦ by fun_prop))
    (_hXZ.prod_mk_of_measurable _hX _hY _hYW)

/-- [kallenberg2021], Corollary 5.5(iii): quotients preserve convergence in probability when all
denominators are almost surely nonzero. -/
theorem tendstoInMeasure_quotient
    (_hX : ∀ n, Measurable (X n)) (_hY : ∀ n, Measurable (Y n))
    (_hZ : Measurable Z) (_hW : Measurable W)
    (_hXZ : TendstoInMeasure P X atTop Z) (_hYW : TendstoInMeasure P Y atTop W)
    (_hYnz : ∀ n, ∀ᵐ ω ∂P, Y n ω ≠ 0) (_hWnz : ∀ᵐ ω ∂P, W ω ≠ 0) :
    TendstoInMeasure P (fun n ω ↦ X n ω / Y n ω) atTop (fun ω ↦ Z ω / W ω) := by
  have _ := _hYnz
  apply tendstoInMeasure_comp_of_ae_continuousAt
    (fun n ↦ (_hX n).prodMk (_hY n)) (_hZ.prodMk _hW)
    (f := fun p : ℝ × ℝ ↦ p.1 / p.2) (by fun_prop) _
    (_hXZ.prod_mk_of_measurable _hX _hY _hYW)
  filter_upwards [_hWnz] with ω hω
  exact continuousAt_fst.div continuousAt_snd hω
end Arithmetic

section Completeness
variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    {X : ℕ → Ω → S}

/-- [kallenberg2021], Lemma 5.6: the double probability-tail criterion agrees with the truncated
mean-distance criterion. -/
theorem cauchyInProbability_iff_truncated_distance_mean
    (_hX : ∀ n, Measurable (X n)) :
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun mn : ℕ × ℕ ↦ P {ω | ε < dist (X mn.1 ω) (X mn.2 ω)})
      (atTop ×ˢ atTop) (𝓝 0)) ↔
    Tendsto (fun mn : ℕ × ℕ ↦ ∫ ω, min (dist (X mn.1 ω) (X mn.2 ω)) 1 ∂P)
      (atTop ×ˢ atTop) (𝓝 0) := by
  exact MeasureTheory.tendsto_tail_iff_integral_min_one
    (fun mn ↦ (_hX mn.1).dist (_hX mn.2)) (fun _ _ ↦ dist_nonneg)

/-- [kallenberg2021], Lemma 5.6(i–ii): in a complete separable space a sequence is Cauchy in
probability exactly when it converges in probability to a measurable limit. -/
theorem cauchyInProbability_iff_exists_limit [CompleteSpace S]
    (_hX : ∀ n, Measurable (X n)) :
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun mn : ℕ × ℕ ↦ P {ω | ε < dist (X mn.1 ω) (X mn.2 ω)})
      (atTop ×ˢ atTop) (𝓝 0)) ↔
    ∃ Z : Ω → S, Measurable Z ∧ TendstoInMeasure P X atTop Z := by
  exact MeasureTheory.probability_cauchy_iff_exists_measurable_limit _hX

/-- [kallenberg2021], Lemma 5.6: an almost surely Cauchy sequence in a complete separable space has
a measurable almost sure limit, and conversely. -/
theorem almostSure_cauchy_iff_exists_limit [CompleteSpace S]
    (_hX : ∀ n, Measurable (X n)) :
    (∀ᵐ ω ∂P, CauchySeq (fun n ↦ X n ω)) ↔
      ∃ Z : Ω → S, Measurable Z ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω)) := by
  have _ := (inferInstance : IsProbabilityMeasure P)
  constructor
  · intro h
    obtain ⟨Z, hZ, hlim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
      (fun n ↦ (_hX n).stronglyMeasurable.aestronglyMeasurable)
      (h.mono fun ω hω ↦ cauchySeq_tendsto_of_complete hω)
    exact ⟨Z, hZ.measurable, hlim⟩
  · rintro ⟨Z, hZ, hlim⟩
    have _ := hZ
    exact hlim.mono fun ω hω ↦ hω.cauchySeq
end Completeness

end Kallenberg

namespace MeasureTheory
/-- [kallenberg2021], Lemma 5.7: convergence in distribution to a constant is convergence in
probability. -/
theorem tendstoInMeasure_iff_tendstoInDistribution_const
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} (hX : ∀ n, AEMeasurable (X n) μ) (s : E) :
    TendstoInMeasure μ X atTop (fun _ ↦ s) ↔
      TendstoInDistribution X atTop (fun _ ↦ s) (fun _ ↦ μ) μ := by
  constructor
  · intro h
    exact h.tendstoInDistribution hX
  · intro h
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hF : IsClosed {x : E | ε ≤ dist x s} :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    have hlim : limsup (fun n ↦ μ.map (X n) {x : E | ε ≤ dist x s}) atTop ≤
        μ.map (fun _ ↦ s) {x : E | ε ≤ dist x s} :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
    have heq (n : ℕ) : μ.map (X n) {x : E | ε ≤ dist x s} =
        μ {ω | ε ≤ dist (X n ω) s} := by
      rw [Measure.map_apply_of_aemeasurable (hX n) hF.measurableSet]
      rfl
    have hzero : (Measure.dirac s) {x : E | ε ≤ dist x s} = 0 := by
      rw [Measure.dirac_apply' _ hF.measurableSet]
      simp [not_le_of_gt hε]
    simp_rw [heq] at hlim
    rw [Measure.map_const] at hlim
    have hlim0 : limsup (fun n ↦ μ {ω | ε ≤ dist (X n ω) s}) atTop ≤ 0 := by
      simpa [hzero] using hlim
    exact tendsto_of_le_liminf_of_limsup_le bot_le hlim0

end MeasureTheory

namespace Kallenberg
section Distribution
variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace S] [MeasurableSpace S]
    {X : ℕ → Ω → S} {Z : Ω → S}

/-- [kallenberg2021], Lemma 5.7: convergence in probability implies convergence in distribution. -/
theorem tendstoInDistribution_of_tendstoInProbability [BorelSpace S] [SecondCountableTopology S]
    (hX : ∀ n, Measurable (X n)) (_hZ : Measurable Z)
    (h : TendstoInMeasure P X atTop Z) :
    TendstoInDistribution X atTop Z (fun _ ↦ P) P := by
  exact h.tendstoInDistribution (fun n ↦ (hX n).aemeasurable)

/-- [kallenberg2021], Lemma 5.7: for an almost surely constant limit, convergence in probability and
distribution agree. -/
theorem tendstoInProbability_iff_distribution_of_ae_constant [BorelSpace S] [SecondCountableTopology S]
    (hX : ∀ n, Measurable (X n)) (_hZ : Measurable Z)
    (hc : ∃ c, Z =ᵐ[P] fun _ ↦ c) :
    TendstoInMeasure P X atTop Z ↔ TendstoInDistribution X atTop Z (fun _ ↦ P) P := by
  obtain ⟨c, hc⟩ := hc
  constructor
  · exact fun h ↦ h.tendstoInDistribution (fun n ↦ (hX n).aemeasurable)
  · intro h
    have hconst := h.congr (fun _ ↦ Filter.EventuallyEq.rfl) hc
    exact TendstoInMeasure.congr_right hc.symm
      ((MeasureTheory.tendstoInMeasure_iff_tendstoInDistribution_const
        (fun n ↦ (hX n).aemeasurable) c).mpr hconst)
end Distribution
end Kallenberg

namespace MeasureTheory
/-- [kallenberg2021], Lemma 5.8: the laws of a distributionally convergent sequence form a tight
family, also on different probability spaces. -/
theorem isTightMeasureSet_range_map_of_tendstoInDistribution
    {Ω : ℕ → Type*} {Ω' E : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {μ : ∀ n, Measure (Ω n)} {μ' : Measure Ω'}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure μ']
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {X : ∀ n, Ω n → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z μ μ') :
    IsTightMeasureSet (Set.range (fun n ↦ (μ n).map (X n))) := by
  let laws : ℕ → ProbabilityMeasure E := fun n ↦ ⟨(μ n).map (X n), inferInstance⟩
  let law : ProbabilityMeasure E := ⟨μ'.map Z, inferInstance⟩
  have hl : Tendsto laws atTop (𝓝 law) := h.tendsto
  have hK : IsCompact (insert law (Set.range laws)) := hl.isCompact_insert_range
  have hc : IsCompact (closure (Set.range laws)) :=
    hK.closure_of_subset (Set.subset_insert law (Set.range laws))
  have ht := isTightMeasureSet_of_isCompact_closure (S := Set.range laws) hc
  have heq : {x : Measure E | ∃ p ∈ Set.range laws, (p : Measure E) = x} =
      Set.range (fun n ↦ (μ n).map (X n)) := by
    ext ν
    constructor
    · rintro ⟨p, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨laws n, ⟨n, rfl⟩, rfl⟩
  rwa [← heq]

end MeasureTheory

namespace Kallenberg
/-- [kallenberg2021], Lemma 5.8: convergence in distribution of Euclidean random vectors implies the
uniform norm-tail tightness condition. -/
theorem norm_tail_tight_of_tendstoInDistribution
    {d : ℕ} {Ω : ℕ → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} {Q : Measure Ω'}
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    {X : ∀ n, Ω n → EuclideanSpace ℝ (Fin d)} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n, Measurable (X n)) (_hZ : Measurable Z)
    (h : TendstoInDistribution X atTop Z P Q) :
    Tendsto (fun r : ℝ ↦ ⨆ n, P n {ω | r < ‖X n ω‖}) atTop (𝓝 0) := by
  have ht := MeasureTheory.isTightMeasureSet_range_map_of_tendstoInDistribution h
  have htail := tendsto_measure_norm_gt_of_isTightMeasureSet ht
  simpa only [iSup_range, Measure.map_apply (hX _) (isOpen_lt continuous_const
    continuous_norm).measurableSet, Set.preimage_ofPred_eq] using htail

/-- [kallenberg2021], Lemma 5.9(i–ii): tightness of Euclidean random vectors is equivalent to
convergence in probability to zero after multiplication by every nonnegative null scalar sequence.
-/
theorem norm_tail_tight_iff_null_scalar_tendstoInMeasure
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (_hX : ∀ n, Measurable (X n)) :
    Tendsto (fun r : ℝ ↦ ⨆ n, P {ω | r < ‖X n ω‖}) atTop (𝓝 0) ↔
      ∀ c : ℕ → ℝ, (∀ n, 0 ≤ c n) → Tendsto c atTop (𝓝 0) →
        TendstoInMeasure P (fun n ω ↦ c n • X n ω) atTop (fun _ ↦ 0) := by
  exact MeasureTheory.norm_tail_iff_null_scalings _hX
end Kallenberg

namespace MeasureTheory
/-- [kallenberg2021], Lemma 5.10: the non-strict tail seminorm criterion is equivalent to uniform
integrability. -/
theorem uniformIntegrable_iff_tail_eLpNorm
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ι → Ω → ℝ} (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    MeasureTheory.UniformIntegrable f 1 μ ↔
      ∀ ε > 0, ∃ C : ℝ≥0, ∀ i,
        MeasureTheory.eLpNorm ({ω | C ≤ ‖f i ω‖₊}.indicator (f i)) 1 μ ≤ ε := by
  constructor
  · intro h ε hε
    exact h.spec one_ne_zero ENNReal.one_ne_top hε
  · intro h
    exact MeasureTheory.uniformIntegrable_of le_rfl ENNReal.one_ne_top hf h

end MeasureTheory

namespace Kallenberg
section UniformIntegrability
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ}

/-- [kallenberg2021], Lemma 5.10(i): Mathlib uniform integrability agrees with vanishing supremum of
strict tail expectations. -/
theorem uniformIntegrable_iff_strict_tail_mean
    (_hX : ∀ i, Measurable (X i)) :
    UniformIntegrable X 1 P ↔
      Tendsto (fun r : ℝ ↦ ⨆ i, ∫⁻ ω in {ω | r < |X i ω|},
        ENNReal.ofReal |X i ω| ∂P) atTop (𝓝 0) := by
  exact MeasureTheory.uniformIntegrable_iff_tendsto_strict_tail _hX

/-- [kallenberg2021], Lemma 5.10(i–ii): uniform integrability is bounded absolute means and uniform
absolute continuity of those means, with real epsilon and delta. -/
theorem uniformIntegrable_iff_bounded_mean_small_sets
    (_hX : ∀ i, Measurable (X i)) :
    UniformIntegrable X 1 P ↔
      (⨆ i, ∫⁻ ω, ENNReal.ofReal |X i ω| ∂P) < ∞ ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ A : Set Ω, MeasurableSet A → P A ≤ ENNReal.ofReal δ →
          ∀ i, (∫⁻ ω in A, ENNReal.ofReal |X i ω| ∂P) ≤ ENNReal.ofReal ε := by
  have _ := (inferInstance : IsProbabilityMeasure P)
  exact MeasureTheory.uniformIntegrable_iff_real_small_sets _hX
end UniformIntegrability

/-- [kallenberg2021], Lemma 5.11(i): the extended mean of a nonnegative distributional limit is
bounded by the lower limit of the extended means, on possibly different spaces. -/
theorem lintegral_ofReal_le_liminf_of_tendstoInDistribution
    {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {μ : ∀ n, Measure (Ω n)} {μ' : Measure Ω'}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure μ']
    {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (_hX : ∀ n, Measurable (X n)) (_hZ : Measurable Z)
    -- Sign hypotheses are retained for source fidelity: `ENNReal.ofReal` already
    -- truncates negative values, so the extended-mean inequality itself does not use them.
    (_hX_nonneg : ∀ n, ∀ᵐ ω ∂μ n, 0 ≤ X n ω) (_hZ_nonneg : ∀ᵐ ω ∂μ', 0 ≤ Z ω)
    (h : TendstoInDistribution X atTop Z μ μ') :
    (∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ') ≤
      liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (X n ω) ∂μ n) atTop := by
  have h_opens : ∀ G : Set ℝ, IsOpen G →
      μ'.map Z G ≤ liminf (fun n ↦ (μ n).map (X n) G) atTop := by
    intro G hG
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hG
  have hlim := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := μ'.map Z) (μs := fun n ↦ (μ n).map (X n)) (f := fun x ↦ max x 0)
    (continuous_id.max continuous_const) (fun x ↦ le_max_right x 0) h_opens
  rw [lintegral_map' (f := fun x : ℝ ↦ ENNReal.ofReal (max x 0)) (by fun_prop)
    h.aemeasurable_limit] at hlim
  have hn (n : ℕ) := lintegral_map' (μ := μ n) (g := X n)
    (f := fun x : ℝ ↦ ENNReal.ofReal (max x 0)) (by fun_prop) (h.forall_aemeasurable n)
  simp_rw [hn] at hlim
  simpa using hlim

section Means
variable {Ω : ℕ → Type*} {Ω' : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} {Q : Measure Ω'}
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}

/-- [kallenberg2021], Lemma 5.11(ii), literal reading, as a proposition: for nonnegative random
variables converging in distribution (possibly on different spaces), finite convergence of the
extended means is equivalent to uniform tail integrability. No term is assumed integrable; see
`Kallenberg.not_meanConvergenceIffUniformTailsWithoutIntegrability`. -/
def MeanConvergenceIffUniformTailsWithoutIntegrability : Prop :=
  ∀ (Ω : ℕ → Type) (Ω' : Type) [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    (P : ∀ n, Measure (Ω n)) (Q : Measure Ω') [∀ n, IsProbabilityMeasure (P n)]
    [IsProbabilityMeasure Q] (X : ∀ n, Ω n → ℝ) (Z : Ω' → ℝ),
    (∀ n, Measurable (X n)) → Measurable Z →
    (∀ n, ∀ᵐ ω ∂P n, 0 ≤ X n ω) → (∀ᵐ ω ∂Q, 0 ≤ Z ω) →
    TendstoInDistribution X atTop Z P Q →
    (((∫⁻ ω, ENNReal.ofReal (Z ω) ∂Q) < ∞ ∧
      Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P n) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (Z ω) ∂Q))) ↔
    Tendsto (fun r : ℝ ↦ ⨆ n, ∫⁻ ω in {ω | r < |X n ω|},
      ENNReal.ofReal |X n ω| ∂P n) atTop (𝓝 0))

/-- [kallenberg2021], Lemma 5.11(ii), modified statement: for nonnegative integrable variables `X n`
converging in distribution to a nonnegative `Z`, possibly on different spaces, the means converge to
`E Z < ∞` iff the tail expectations tend to `0` uniformly in `n`. -/
theorem mean_convergence_iff_uniform_tails
    (_hX : ∀ n, Measurable (X n)) (_hZ : Measurable Z)
    (_hXpos : ∀ n, ∀ᵐ ω ∂P n, 0 ≤ X n ω) (_hZpos : ∀ᵐ ω ∂Q, 0 ≤ Z ω)
    (_hint : ∀ n, Integrable (X n) (P n))
    (_h : TendstoInDistribution X atTop Z P Q) :
    ((∫⁻ ω, ENNReal.ofReal (Z ω) ∂Q) < ∞ ∧
      Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P n) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (Z ω) ∂Q))) ↔
    Tendsto (fun r : ℝ ↦ ⨆ n, ∫⁻ ω in {ω | r < |X n ω|},
      ENNReal.ofReal |X n ω| ∂P n) atTop (𝓝 0) := by
  have hmeanX n : (∫⁻ ω, ENNReal.ofReal (X n ω) ∂P n) =
      ∫⁻ ω, ENNReal.ofReal |X n ω| ∂P n := by
    apply lintegral_congr_ae
    exact (_hXpos n).mono fun ω hω ↦ by simp only [abs_of_nonneg hω]
  have hmeanZ : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂Q) =
      ∫⁻ ω, ENNReal.ofReal |Z ω| ∂Q := by
    apply lintegral_congr_ae
    exact _hZpos.mono fun ω hω ↦ by simp only [abs_of_nonneg hω]
  simp_rw [hmeanX, hmeanZ]
  exact _h.abs_mean_iff_uniform_tail _hX _hZ _hint
end Means

/-- [kallenberg2021], Lemma 5.11(ii), modified statement: for nonnegative integrable variables `X n`
on one space converging in distribution to a nonnegative `Z`, the means converge to `E Z < ∞` iff
the sequence is uniformly integrable in Mathlib's sense. -/
theorem mean_convergence_iff_uniformIntegrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (_hX : ∀ n, Measurable (X n)) (_hZ : Measurable Z)
    (_hXpos : ∀ n, ∀ᵐ ω ∂P, 0 ≤ X n ω) (_hZpos : ∀ᵐ ω ∂P, 0 ≤ Z ω)
    (_hint : ∀ n, Integrable (X n) P)
    (_h : TendstoInDistribution X atTop Z (fun _ ↦ P) P) :
    ((∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) < ∞ ∧
      Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P))) ↔ UniformIntegrable X 1 P := by
  exact (mean_convergence_iff_uniform_tails _hX _hZ _hXpos _hZpos _hint _h).trans
    (uniformIntegrable_iff_strict_tail_mean _hX).symm

/-- [kallenberg2021], Lemma 5.11(ii), counterexample to the literal reading, with random variables
on the discrete natural numbers. -/
theorem not_meanConvergenceIffUniformTailsWithoutIntegrability_nat :
    ¬ (∀ (P : Measure ℕ) (_hP : IsProbabilityMeasure P),
      letI := _hP;
      ∀ (X : ℕ → ℕ → ℝ) (Z : ℕ → ℝ),
        (∀ n, Measurable (X n)) → Measurable Z →
        (∀ n, ∀ᵐ ω ∂P, 0 ≤ X n ω) → (∀ᵐ ω ∂P, 0 ≤ Z ω) →
        TendstoInDistribution X atTop Z (fun _ ↦ P) P →
        (((∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) < ∞ ∧
          Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P) atTop
            (𝓝 (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P))) ↔
        Tendsto (fun r : ℝ ↦ ⨆ n, ∫⁻ ω in {ω | r < |X n ω|},
          ENNReal.ofReal |X n ω| ∂P) atTop (𝓝 0))) := by
  -- Witness: P{k} = 2^(-(k+1)), X 0 k = 2^(k+1), X (n+1) = Z = 0.
  -- The first mean is infinite, all later means vanish, and every uniform tail mean is infinite.
  intro h
  obtain ⟨P, hP, Y, hYpos, hY⟩ := Internal.LimitTheorems.exists_nonintegrable_nonnegative_nat
  let := hP
  let X : ℕ → ℕ → ℝ := fun n k ↦ if n = 0 then Y k else 0
  have hXm n : Measurable (X n) := measurable_of_countable _
  have hev : ∀ᶠ n : ℕ in atTop, X n = fun _ ↦ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [X, ne_of_gt hn]
  have hd : TendstoInDistribution X atTop (fun _ ↦ (0 : ℝ)) (fun _ ↦ P) P := by
    apply tendstoInDistribution_of_ae_tendsto (fun n ↦ (hXm n).aemeasurable)
      measurable_const.aemeasurable
    exact Filter.Eventually.of_forall fun k ↦ tendsto_const_nhds.congr'
      (hev.mono fun n hn ↦ congrFun hn k |>.symm)
  have hi := h P hP X (fun _ ↦ 0) hXm measurable_const
    (fun n ↦ Filter.Eventually.of_forall fun k ↦ by
      dsimp [X]; split_ifs <;> simp_all) (Filter.Eventually.of_forall fun _ ↦ le_rfl) hd
  have hl : (∫⁻ k, ENNReal.ofReal (0 : ℝ) ∂P) < ∞ ∧
      Tendsto (fun n ↦ ∫⁻ k, ENNReal.ofReal (X n k) ∂P) atTop
        (𝓝 (∫⁻ k, ENNReal.ofReal (0 : ℝ) ∂P)) := by
    constructor
    · simp
    · apply tendsto_const_nhds.congr'
      filter_upwards [hev] with n hn
      simp [hn]
  have hu := (uniformIntegrable_iff_strict_tail_mean hXm).mpr (hi.mp hl)
  have hint := memLp_one_iff_integrable.mp (hu.memLp 0)
  exact hY (by simpa [X] using hint)

/-- [kallenberg2021], Lemma 5.11(ii): the literal reading does not hold, by the counterexample on
the discrete space `ℕ`. -/
theorem not_meanConvergenceIffUniformTailsWithoutIntegrability :
    ¬ MeanConvergenceIffUniformTailsWithoutIntegrability := by
  intro h
  apply not_meanConvergenceIffUniformTailsWithoutIntegrability_nat
  intro P hP X Z hX hZ hXp hZp hd
  exact h (fun _ ↦ ℕ) ℕ (fun _ ↦ P) P X Z hX hZ hXp hZp hd

end Kallenberg
