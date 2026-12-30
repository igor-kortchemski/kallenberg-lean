/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.RandomWalk.LadderDefinitions
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Integration

/-! # Auxiliary results ([kallenberg2021], 12.9)

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.WaldReflection`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomWalk

section General

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- An orthogonal series in `L²` with summable square norms, whose partial sums converge almost
surely: the limit is in `L²` and its second moment is the sum of the second moments of the terms. -/
private theorem memLp_and_hasSum_integral_sq_of_orthogonal [IsFiniteMeasure P] {D : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hD : ∀ k, MemLp (D k) 2 P) (horth : ∀ i j, i < j → ∫ ω, D i ω * D j ω ∂P = 0)
    (hsum : Summable fun k ↦ ∫ ω, D k ω ^ 2 ∂P)
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, D k ω) atTop (𝓝 (Y ω))) :
    MemLp Y 2 P ∧ HasSum (fun k ↦ ∫ ω, D k ω ^ 2 ∂P) (∫ ω, Y ω ^ 2 ∂P) := by
  let d : ℕ → Lp ℝ 2 P := fun k ↦ (hD k).toLp (D k)
  have hdD : ∀ k, d k =ᵐ[P] D k := fun k ↦ (hD k).coeFn_toLp
  have hsq : ∀ f : Lp ℝ 2 P, ‖f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
    intro f
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [sq])
  have hinner : ∀ i j, inner ℝ (d i) (d j) = ∫ ω, D i ω * D j ω ∂P := by
    intro i j
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hdD i, hdD j] with ω h1 h2
    simp [h1, h2, mul_comm]
  have hnorm : ∀ k, ‖d k‖ ^ 2 = ∫ ω, D k ω ^ 2 ∂P := by
    intro k
    rw [← real_inner_self_eq_norm_sq, hinner]
    simp [sq]
  have horth' : ∀ i j, i ≠ j → inner ℝ (d i) (d j) = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · rw [hinner, horth i j h]
    · rw [real_inner_comm, hinner, horth j i h]
  have hort : OrthogonalFamily ℝ (fun k ↦ Submodule.span ℝ {d k})
      fun k ↦ (Submodule.span ℝ {d k}).subtypeₗᵢ := by
    refine OrthogonalFamily.of_pairwise fun i j hij ↦ ?_
    refine Submodule.isOrtho_span.2 ?_
    rintro u rfl v rfl
    exact horth' i j hij
  let v : ∀ k, Submodule.span ℝ {d k} := fun k ↦ ⟨d k, Submodule.mem_span_singleton_self _⟩
  have hsumd : Summable d := by
    have := (hort.summable_iff_norm_sq_summable v).2 (by simpa [v, hnorm] using hsum)
    simpa [v] using this
  obtain ⟨f, hf⟩ := hsumd
  have hlim : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, d k) atTop (𝓝 f) := hf.tendsto_sum_nat
  have hpart : ∀ n, ‖∑ k ∈ Finset.range n, d k‖ ^ 2 = ∑ k ∈ Finset.range n, ∫ ω, D k ω ^ 2 ∂P := by
    intro n
    have := hort.norm_sum v (Finset.range n)
    simpa [v, hnorm] using this
  have hcoe : ∀ n, (∑ k ∈ Finset.range n, d k : Lp ℝ 2 P) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range n, D k ω := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 P
    | succ n ih =>
      rw [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range n, d k) (d n), ih, hdD n] with ω h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Finset.sum_range_succ]
  have hm1 : TendstoInMeasure P (fun n ω ↦ ∑ k ∈ Finset.range n, D k ω) atTop f :=
    (tendstoInMeasure_of_tendsto_Lp hlim).congr_left hcoe
  have hm2 : TendstoInMeasure P (fun n ω ↦ ∑ k ∈ Finset.range n, D k ω) atTop Y :=
    tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (memLp_finsetSum (Finset.range n) fun k _ ↦ hD k).aestronglyMeasurable) hY
  have hfY : f =ᵐ[P] Y := tendstoInMeasure_ae_unique hm1 hm2
  refine ⟨(memLp_congr_ae hfY).1 (Lp.memLp f), ?_⟩
  have hlim2 : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ∫ ω, D k ω ^ 2 ∂P) atTop (𝓝 (‖f‖ ^ 2)) := by
    simpa only [hpart] using (hlim.norm.pow 2)
  have h3 : ‖f‖ ^ 2 = ∫ ω, Y ω ^ 2 ∂P := by
    rw [hsq]
    exact integral_congr_ae (hfY.mono fun ω h ↦ by simp only [h])
  rw [← h3]
  exact (hsum.hasSum_iff_tendsto_nat).2 hlim2

/-- For an almost surely finite time, the mean is the sum of the tails. -/
private theorem hasSum_measureReal_lt {τ : Ω → ℕ∞} (hm : ∀ k : ℕ, MeasurableSet {ω | (k : ℕ∞) < τ ω})
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hτ1 : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) :
    HasSum (fun k : ℕ ↦ P.real {ω | (k : ℕ∞) < τ ω}) (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal := by
  have h1 : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P = ∑' k : ℕ, P {ω | (k : ℕ∞) < τ ω} := by
    calc ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P
        = ∫⁻ ω, ∑' k : ℕ, {ω | (k : ℕ∞) < τ ω}.indicator (1 : Ω → ℝ≥0∞) ω ∂P := by
          refine lintegral_congr_ae (hfin.mono fun ω hω ↦ ?_)
          obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hω
          have : ∀ k ∉ Finset.range n, {ω | (k : ℕ∞) < τ ω}.indicator (1 : Ω → ℝ≥0∞) ω = 0 := by
            intro k hk
            simpa [← hn] using hk
          simp only
          rw [tsum_eq_sum this, Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞))]
          · simp [← hn]
          · intro k hk
            simpa [← hn, Set.indicator_apply] using hk
      _ = ∑' k : ℕ, P {ω | (k : ℕ∞) < τ ω} := by
          rw [lintegral_tsum fun k ↦ (measurable_one.indicator (hm k)).aemeasurable]
          exact tsum_congr fun k ↦ lintegral_indicator_one (hm k)
  have h2 : ∑' k : ℕ, P {ω | (k : ℕ∞) < τ ω} ≠ ∞ := h1 ▸ hτ1.ne
  rw [h1, ENNReal.tsum_toReal_eq fun k ↦ ENNReal.ne_top_of_tsum_ne_top h2 k]
  exact ENNReal.hasSum_toReal h2

end General

section Steps

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The value of a sequence at a finite time is the sum of the steps before this time. -/
private theorem hasSum_indicator_step {τ : Ω → ℕ∞} {ω : Ω} (h0 : X 0 ω = 0) (hω : τ ω ≠ ⊤) :
    HasSum (fun k : ℕ ↦ {ω | (k : ℕ∞) < τ ω}.indicator (fun ω ↦ X (k + 1) ω - X k ω) ω)
      (stoppedValue X τ ω) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hω
  have h1 : stoppedValue X τ ω = X n ω := by
    simp only [stoppedValue, ← hn]
    rfl
  have h2 : X n ω = ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < τ ω}.indicator (fun ω ↦ X (k + 1) ω - X k ω) ω := by
    rw [Finset.sum_congr rfl (g := fun k ↦ X (k + 1) ω - X k ω), Finset.sum_range_sub (X · ω), h0, sub_zero]
    intro k hk
    exact Set.indicator_of_mem (by simpa [← hn] using hk) _
  rw [h1, h2]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ Set.indicator_of_notMem ?_ _
  simpa [← hn] using hk

private theorem measurable_of_isStoppingTime {𝓕 : Filtration ℕ m} {τ : Ω → ℕ∞} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable τ := by
  have hle : ∀ n : ℕ, MeasurableSet {ω | τ ω ≤ (n : ℕ∞)} := fun n ↦ 𝓕.le n _ (hτ n)
  refine measurable_to_countable' fun x ↦ ?_
  induction x using ENat.recTopCoe with
  | top =>
    have : τ ⁻¹' {⊤} = (⋃ n : ℕ, {ω | τ ω ≤ (n : ℕ∞)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro h ⟨n, hn⟩
        simp [h] at hn
      · intro h
        by_contra hne
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
        exact h ⟨n, hn.ge⟩
    rw [this]
    exact (MeasurableSet.iUnion hle).compl
  | coe n => exact 𝓕.le n _ (hτ.measurableSet_eq n)

private theorem ae_ne_top_of_lintegral {τ : Ω → ℕ∞} (hτ : AEMeasurable τ P)
    (hτ1 : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
  have hm : AEMeasurable (fun ω ↦ (τ ω : ℝ≥0∞)) P :=
    (Measurable.of_discrete (f := ((↑) : ℕ∞ → ℝ≥0∞))).comp_aemeasurable hτ
  filter_upwards [ae_lt_top' hm hτ1.ne] with ω h
  exact ENat.toENNReal_ne_top.1 h.ne

private theorem step_identDistrib (hX : IsRandomWalk X P) (k : ℕ) :
    IdentDistrib (fun ω ↦ X (k + 1) ω - X k ω) (X 1) P P := by
  have h := hX.identDistrib_step k
  have h1 : (fun ω ↦ X 1 ω - X 0 ω) =ᵐ[P] X 1 := hX.zero_ae.mono fun ω h ↦ by simp [h]
  exact h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd h1)

/-- A function of the step `k` can be integrated separately from a variable known at time `k`. -/
private theorem integral_mul_comp_step {𝓕 : Filtration ℕ m} (hX : IsRandomWalkFor X 𝓕 P) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (k : ℕ) {Z : Ω → ℝ} (hZ : Measurable[𝓕 k] Z) :
    ∫ ω, Z ω * φ (X (k + 1) ω - X k ω) ∂P = (∫ ω, Z ω ∂P) * ∫ ω, φ (X 1 ω) ∂P := by
  have hid := step_identDistrib hX.isRandomWalk k
  have hind : IndepFun Z (fun ω ↦ X (k + 1) ω - X k ω) P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (hX.indep_step k) hZ.comap_le)
  have h1 := (hind.comp measurable_id hφ).integral_fun_mul_eq_mul_integral
    (hZ.mono (𝓕.le k) le_rfl).aestronglyMeasurable
    (hφ.comp_aemeasurable hid.aemeasurable_fst).aestronglyMeasurable
  have h2 := (hid.comp hφ).integral_eq
  simp only [Function.comp_def, id] at h1 h2
  rw [h1, h2]

/-- The mean of a function of the step `k` on the event `{k < τ}`. -/
private theorem integral_indicator_comp_step {𝓕 : Filtration ℕ m} (hX : IsRandomWalkFor X 𝓕 P) {φ : ℝ → ℝ}
    (hφ : Measurable φ) {τ : Ω → ℕ∞} (hτ : IsStoppingTime 𝓕 τ) (k : ℕ) :
    ∫ ω, {ω | (k : ℕ∞) < τ ω}.indicator (fun ω ↦ φ (X (k + 1) ω - X k ω)) ω ∂P =
      P.real {ω | (k : ℕ∞) < τ ω} * ∫ ω, φ (X 1 ω) ∂P := by
  have hA : MeasurableSet[𝓕 k] {ω | (k : ℕ∞) < τ ω} := hτ.measurableSet_gt k
  have h := integral_mul_comp_step hX hφ k
    (Z := {ω | (k : ℕ∞) < τ ω}.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hA)
  rw [integral_indicator_const _ (𝓕.le k _ hA), smul_eq_mul, mul_one] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : (k : ℕ∞) < τ ω <;> simp [hω]

end Steps

section Wald

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

-- The proof does not use that `P` has mass `1`; the main statement has this binder.
set_option linter.unusedSectionVars false in
/-- [kallenberg2021], Theorem 12.9 (i) (Wald): let `X` be a real `𝓕`-random walk with integrable
steps, and `τ` an `𝓕`-optional time with `E τ < ∞`. Then `X_τ` is integrable and
`E X_τ = E ξ₁ · E τ`. The time is almost surely finite, so the value of `X_τ` where `τ = ⊤` plays no
role. -/
theorem integral_stoppedValue_eq_mul {𝓕 : Filtration ℕ m} (hX : IsRandomWalkFor X 𝓕 P)
    (hint : Integrable (X 1) P) {τ : Ω → ℕ∞} (hτ : IsStoppingTime 𝓕 τ)
    (hτ1 : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) :
    Integrable (stoppedValue X τ) P ∧
      ∫ ω, stoppedValue X τ ω ∂P = (∫ ω, X 1 ω ∂P) * (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal := by
  have hA : ∀ k : ℕ, MeasurableSet {ω | (k : ℕ∞) < τ ω} := fun k ↦ 𝓕.le k _ (hτ.measurableSet_gt k)
  have hfin := ae_ne_top_of_lintegral (measurable_of_isStoppingTime hτ).aemeasurable hτ1
  have htail := hasSum_measureReal_lt hA hfin hτ1
  let D : ℕ → Ω → ℝ := fun k ↦ {ω | (k : ℕ∞) < τ ω}.indicator (fun ω ↦ X (k + 1) ω - X k ω)
  have hDsum : ∀ᵐ ω ∂P, HasSum (fun k ↦ D k ω) (stoppedValue X τ ω) := by
    filter_upwards [hX.isRandomWalk.zero_ae, hfin] with ω h0 hω using hasSum_indicator_step h0 hω
  have hDint : ∀ k, Integrable (D k) P := fun k ↦
    ((step_identDistrib hX.isRandomWalk k).integrable_iff.2 hint).indicator (hA k)
  have hDnorm : ∀ k, ∫ ω, ‖D k ω‖ ∂P = P.real {ω | (k : ℕ∞) < τ ω} * ∫ ω, |X 1 ω| ∂P := by
    intro k
    rw [← integral_indicator_comp_step hX continuous_abs.measurable hτ k]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [D, norm_indicator_eq_indicator_norm, Real.norm_eq_abs]
  have hDnsum : Summable fun k ↦ ∫ ω, ‖D k ω‖ ∂P := by
    simp only [hDnorm]
    exact htail.summable.mul_right _
  have hYm : AEStronglyMeasurable (stoppedValue X τ) P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (integrable_finsetSum (Finset.range n) fun k _ ↦ hDint k).aestronglyMeasurable)
      (hDsum.mono fun ω h ↦ h.tendsto_sum_nat)
  refine ⟨⟨hYm, ?_⟩, ?_⟩
  · calc ∫⁻ ω, ‖stoppedValue X τ ω‖ₑ ∂P ≤ ∫⁻ ω, ∑' k, ‖D k ω‖ₑ ∂P := by
          refine lintegral_mono_ae (hDsum.mono fun ω h ↦ ?_)
          rw [← h.tsum_eq]
          exact enorm_tsum_le_tsum_enorm
      _ = ∑' k, ENNReal.ofReal (∫ ω, ‖D k ω‖ ∂P) := by
          rw [lintegral_tsum fun k ↦ (hDint k).aestronglyMeasurable.enorm]
          exact tsum_congr fun k ↦ (ofReal_integral_norm_eq_lintegral_enorm (hDint k)).symm
      _ < ∞ := hDnsum.tsum_ofReal_lt_top
  · have h1 := hasSum_integral_of_summable_integral_norm hDint hDnsum
    have h2 : ∀ k, ∫ ω, D k ω ∂P = P.real {ω | (k : ℕ∞) < τ ω} * ∫ ω, X 1 ω ∂P := fun k ↦
      integral_indicator_comp_step hX measurable_id hτ k
    have h3 : ∫ ω, ∑' k, D k ω ∂P = ∫ ω, stoppedValue X τ ω ∂P :=
      integral_congr_ae (hDsum.mono fun ω h ↦ h.tsum_eq)
    simp only [h2, h3] at h1
    rw [h1.unique (htail.mul_right _), mul_comm]

/-- [kallenberg2021], Theorem 12.9 (ii) (Wald): let `X` be a real `𝓕`-random walk whose steps have
mean `0` and a finite variance, and `τ` an `𝓕`-optional time with `E τ < ∞`. Then `X_τ` is square
integrable and `E X_τ² = Var(ξ₁) · E τ`. -/
theorem integral_stoppedValue_sq_eq_mul {𝓕 : Filtration ℕ m} (hX : IsRandomWalkFor X 𝓕 P)
    (hL2 : MemLp (X 1) 2 P) (hmean : ∫ ω, X 1 ω ∂P = 0) {τ : Ω → ℕ∞} (hτ : IsStoppingTime 𝓕 τ)
    (hτ1 : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) :
    MemLp (stoppedValue X τ) 2 P ∧
      ∫ ω, stoppedValue X τ ω ^ 2 ∂P = Var[X 1; P] * (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal := by
  have hA' : ∀ k : ℕ, MeasurableSet[𝓕 k] {ω | (k : ℕ∞) < τ ω} := fun k ↦ hτ.measurableSet_gt k
  have hA : ∀ k : ℕ, MeasurableSet {ω | (k : ℕ∞) < τ ω} := fun k ↦ 𝓕.le k _ (hA' k)
  have hfin := ae_ne_top_of_lintegral (measurable_of_isStoppingTime hτ).aemeasurable hτ1
  have htail := hasSum_measureReal_lt hA hfin hτ1
  let D : ℕ → Ω → ℝ := fun k ↦ {ω | (k : ℕ∞) < τ ω}.indicator (fun ω ↦ X (k + 1) ω - X k ω)
  have hDsum : ∀ᵐ ω ∂P, HasSum (fun k ↦ D k ω) (stoppedValue X τ ω) := by
    filter_upwards [hX.isRandomWalk.zero_ae, hfin] with ω h0 hω using hasSum_indicator_step h0 hω
  have hDL2 : ∀ k, MemLp (D k) 2 P := fun k ↦
    ((step_identDistrib hX.isRandomWalk k).memLp_iff.2 hL2).indicator (hA k).nullMeasurableSet
  have hDsq : ∀ k, ∫ ω, D k ω ^ 2 ∂P = P.real {ω | (k : ℕ∞) < τ ω} * Var[X 1; P] := by
    intro k
    have h : ∫ ω, {ω | (k : ℕ∞) < τ ω}.indicator (fun ω ↦ (X (k + 1) ω - X k ω) ^ 2) ω ∂P =
        P.real {ω | (k : ℕ∞) < τ ω} * ∫ ω, X 1 ω ^ 2 ∂P :=
      integral_indicator_comp_step hX (φ := fun x ↦ x ^ 2) (measurable_id.pow_const 2) hτ k
    rw [variance_of_integral_eq_zero hL2.aestronglyMeasurable.aemeasurable hmean, ← h]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : (k : ℕ∞) < τ ω <;> simp [D, hω]
  have horth : ∀ i j, i < j → ∫ ω, D i ω * D j ω ∂P = 0 := by
    intro i j hij
    have hstep : Measurable[𝓕 j] fun ω ↦ X (i + 1) ω - X i ω :=
      ((hX.adapted (i + 1)).mono (𝓕.mono hij) le_rfl).sub ((hX.adapted i).mono (𝓕.mono hij.le) le_rfl)
    have hDi : Measurable[𝓕 j] (D i) := hstep.indicator (𝓕.mono hij.le _ (hA' i))
    have h := integral_mul_comp_step hX measurable_id j
      (Z := {ω | (j : ℕ∞) < τ ω}.indicator (D i)) (hDi.indicator (hA' j))
    simp only [id, hmean, mul_zero] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : (j : ℕ∞) < τ ω <;> simp [D, hω]
  have hsum : HasSum (fun k ↦ ∫ ω, D k ω ^ 2 ∂P) ((∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal * Var[X 1; P]) := by
    simp only [hDsq]
    exact htail.mul_right _
  obtain ⟨h1, h2⟩ := memLp_and_hasSum_integral_sq_of_orthogonal hDL2 horth hsum.summable
    (hDsum.mono fun ω h ↦ h.tendsto_sum_nat)
  exact ⟨h1, by rw [h2.unique hsum, mul_comm]⟩

/-- The first two moments of a random walk at a fixed time. -/
private theorem moments_walk (hX : IsRandomWalk X P) (hL2 : MemLp (X 1) 2 P) (n : ℕ) :
    MemLp (X n) 2 P ∧ ∫ ω, X n ω ∂P = n * ∫ ω, X 1 ω ∂P ∧
      ∫ ω, X n ω ^ 2 ∂P = n * Var[X 1; P] + (n * ∫ ω, X 1 ω ∂P) ^ 2 := by
  let S : ℕ → Ω → ℝ := fun k ω ↦ X (k + 1) ω - X k ω
  have hS : ∀ k, IdentDistrib (S k) (X 1) P P := step_identDistrib hX
  have hSL2 : ∀ k, MemLp (S k) 2 P := fun k ↦ (hS k).memLp_iff.2 hL2
  have hsum : (∑ k ∈ Finset.range n, S k) =ᵐ[P] X n := by
    filter_upwards [hX.zero_ae] with ω h0
    rw [Finset.sum_apply, Finset.sum_range_sub (X · ω), h0, sub_zero]
  have hL : MemLp (X n) 2 P := (memLp_congr_ae hsum).1 (memLp_finsetSum' (Finset.range n) fun k _ ↦ hSL2 k)
  have hmean : ∫ ω, X n ω ∂P = n * ∫ ω, X 1 ω ∂P := by
    rw [← integral_congr_ae hsum]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ ↦ (hSL2 k).integrable one_le_two,
      Finset.sum_congr rfl fun k _ ↦ (hS k).integral_eq]
    simp
  have hvar : Var[X n; P] = n * Var[X 1; P] := by
    rw [← variance_congr hsum, IndepFun.variance_sum (fun k _ ↦ hSL2 k)
      (fun i _ j _ hij ↦ hX.iIndepFun_step.indepFun hij),
      Finset.sum_congr rfl fun k _ ↦ (hS k).variance_eq]
    simp
  refine ⟨hL, hmean, ?_⟩
  have h := variance_eq_sub hL
  simp only [Pi.pow_apply] at h
  rw [← hmean, ← hvar, h]
  ring

omit [IsProbabilityMeasure P] in
/-- Integration of a function of two independent variables, one variable after the other. -/
private theorem integral_comp_of_indepFun [IsFiniteMeasure P] {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {U : Ω → S} {V : Ω → T} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hind : IndepFun U V P) {g : S × T → ℝ} (hg : Measurable g) :
    ((∀ t, Integrable (fun ω ↦ g (U ω, t)) P) → Integrable (fun ω ↦ ∫ ω', ‖g (U ω', V ω)‖ ∂P) P →
      Integrable (fun ω ↦ g (U ω, V ω)) P) ∧
    (Integrable (fun ω ↦ g (U ω, V ω)) P →
      ∫ ω, g (U ω, V ω) ∂P = ∫ ω, ∫ ω', g (U ω', V ω) ∂P ∂P) := by
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hU hV).1 hind
  have hUV : AEMeasurable (fun ω ↦ (U ω, V ω)) P := hU.prodMk hV
  have hsec : ∀ t, Measurable fun x ↦ g (x, t) := fun t ↦ hg.comp measurable_prodMk_right
  have hiff : Integrable (fun ω ↦ g (U ω, V ω)) P ↔ Integrable g ((P.map U).prod (P.map V)) := by
    rw [← hprod]
    exact (integrable_map_measure hg.aestronglyMeasurable hUV).symm
  constructor
  · intro h1 h2
    rw [hiff, integrable_prod_iff' hg.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun t ↦ (integrable_map_measure (hsec t).aestronglyMeasurable hU).2 (h1 t), ?_⟩
    have hm : StronglyMeasurable fun t ↦ ∫ x, ‖g (x, t)‖ ∂(P.map U) :=
      hg.norm.stronglyMeasurable.integral_prod_left'
    rw [integrable_map_measure hm.aestronglyMeasurable hV]
    refine h2.congr (ae_of_all _ fun ω ↦ ?_)
    exact (integral_map hU (hsec (V ω)).norm.aestronglyMeasurable).symm
  · intro h
    have hm : StronglyMeasurable fun t ↦ ∫ x, g (x, t) ∂(P.map U) :=
      hg.stronglyMeasurable.integral_prod_left'
    calc ∫ ω, g (U ω, V ω) ∂P = ∫ z, g z ∂((P.map U).prod (P.map V)) := by
          rw [← hprod, integral_map hUV hg.aestronglyMeasurable]
      _ = ∫ t, ∫ x, g (x, t) ∂(P.map U) ∂(P.map V) := integral_prod_symm _ (hiff.1 h)
      _ = ∫ ω, ∫ x, g (x, V ω) ∂(P.map U) ∂P := integral_map hV hm.aestronglyMeasurable
      _ = ∫ ω, ∫ ω', g (U ω', V ω) ∂P ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦ integral_map hU (hsec (V ω)).aestronglyMeasurable)

/-- [kallenberg2021], Theorem 12.9 (iii) (Wald): let `X` be a real random walk whose steps have a
finite variance, and `τ` a random time independent of the whole process `X`, with `E τ² < ∞`. Then
`X_τ` is square integrable and `Var(X_τ) = Var(ξ₁) · E τ + (E ξ₁)² · Var(τ)`. The book also assumes
that `X` is an `𝓕`-random walk and `τ` an `𝓕`-optional time; neither is needed. The time is almost
surely finite, and `Var(τ)` is the variance of its value in `ℕ`. -/
theorem variance_stoppedValue_eq_add (hX : IsRandomWalk X P) (hL2 : MemLp (X 1) 2 P) {τ : Ω → ℕ∞}
    (hτm : AEMeasurable τ P) (hind : IndepFun (fun ω n ↦ X n ω) τ P)
    (hτ2 : ∫⁻ ω, (τ ω : ℝ≥0∞) ^ 2 ∂P < ∞) :
    MemLp (stoppedValue X τ) 2 P ∧
      Var[stoppedValue X τ; P] = Var[X 1; P] * (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal +
        (∫ ω, X 1 ω ∂P) ^ 2 * Var[fun ω ↦ ((τ ω).toNat : ℝ); P] := by
  have hmom := moments_walk hX hL2
  have hcoe : AEMeasurable (fun ω ↦ (τ ω : ℝ≥0∞)) P :=
    (Measurable.of_discrete (f := ((↑) : ℕ∞ → ℝ≥0∞))).comp_aemeasurable hτm
  have hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
    filter_upwards [ae_lt_top' (hcoe.pow_const 2) hτ2.ne] with ω h htop
    simp [htop] at h
  -- the time as a real variable
  let T : Ω → ℝ := fun ω ↦ ((τ ω).toNat : ℝ)
  have hTm : AEMeasurable T P :=
    (Measurable.of_discrete (f := fun t : ℕ∞ ↦ (t.toNat : ℝ))).comp_aemeasurable hτm
  have hTL2 : MemLp T 2 P := by
    refine (memLp_two_iff_integrable_sq hTm.aestronglyMeasurable).2
      ⟨(hTm.pow_const 2).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae (hfin.mono fun ω hω ↦ ?_)) hτ2
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hω
    simp [T, ← hn, enorm_pow]
  have hTint : Integrable T P := hTL2.integrable one_le_two
  have hTmean : (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal = ∫ ω, T ω ∂P := by
    rw [← integral_toReal hcoe (hfin.mono fun ω hω ↦ ENat.toENNReal_lt_top.2 hω.lt_top)]
    refine integral_congr_ae (hfin.mono fun ω hω ↦ ?_)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hω
    simp [T, ← hn]
  -- the stopped value as a function of the path and the time
  let g : (ℕ → ℝ) × ℕ∞ → ℝ := fun z ↦ z.1 z.2.toNat
  have hg : Measurable g := measurable_from_prod_countable_left fun t ↦ measurable_pi_apply t.toNat
  have hU : AEMeasurable (fun ω n ↦ X n ω) P :=
    AEMeasurable.of_eval fun n ↦ (hmom n).1.aestronglyMeasurable.aemeasurable
  have hstop : (fun ω ↦ g (fun n ↦ X n ω, τ ω)) =ᵐ[P] stoppedValue X τ := by
    filter_upwards [hfin] with ω hω
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hω
    simp only [g, stoppedValue, ← hn]
    rfl
  have hsqT : Integrable (fun ω ↦ T ω * Var[X 1; P] + (T ω * ∫ ω, X 1 ω ∂P) ^ 2) P := by
    refine (hTint.mul_const _).add ?_
    simp only [mul_pow]
    exact hTL2.integrable_sq.mul_const _
  have hsq := integral_comp_of_indepFun hU hτm hind (hg.pow_const 2)
  have hin2 : ∀ ω, ∫ ω', g (fun n ↦ X n ω', τ ω) ^ 2 ∂P =
      T ω * Var[X 1; P] + (T ω * ∫ ω, X 1 ω ∂P) ^ 2 := fun ω ↦ (hmom (τ ω).toNat).2.2
  have hint2 : Integrable (fun ω ↦ g (fun n ↦ X n ω, τ ω) ^ 2) P := by
    refine hsq.1 (fun t ↦ (hmom t.toNat).1.integrable_sq) ?_
    simp only [norm_pow, Real.norm_eq_abs, sq_abs, hin2]
    exact hsqT
  have hgL2 : MemLp (fun ω ↦ g (fun n ↦ X n ω, τ ω)) 2 P :=
    (memLp_two_iff_integrable_sq (hg.comp_aemeasurable (hU.prodMk hτm)).aestronglyMeasurable).2 hint2
  have hE2 : ∫ ω, g (fun n ↦ X n ω, τ ω) ^ 2 ∂P =
      (∫ ω, T ω ∂P) * Var[X 1; P] + (∫ ω, T ω ^ 2 ∂P) * (∫ ω, X 1 ω ∂P) ^ 2 := by
    rw [hsq.2 hint2]
    simp only [hin2, mul_pow]
    rw [integral_add (hTint.mul_const _) (hTL2.integrable_sq.mul_const _), integral_mul_const,
      integral_mul_const]
  have hE1 : ∫ ω, g (fun n ↦ X n ω, τ ω) ∂P = (∫ ω, T ω ∂P) * ∫ ω, X 1 ω ∂P := by
    rw [(integral_comp_of_indepFun hU hτm hind hg).2 (hgL2.integrable one_le_two), ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ (hmom (τ ω).toNat).2.1)
  refine ⟨(memLp_congr_ae hstop).1 hgL2, ?_⟩
  have h1 := variance_eq_sub hgL2
  have h2 := variance_eq_sub hTL2
  simp only [Pi.pow_apply] at h1 h2
  change _ = _ + _ * Var[T; P]
  rw [← variance_congr hstop, h1, h2, hE1, hE2, hTmean]
  ring

end Wald

end Kallenberg.Internal.RandomWalk
