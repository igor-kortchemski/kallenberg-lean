/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.CDF
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Kallenberg.Internal.LimitTheorems.ImportsStrongLaws

/-! # Strong laws, weak convergence and coupling

[kallenberg2021], 5.23 to 5.33.

Sequences are indexed from 0: `range n` contains the first `n` observations. For 5.32 and 5.33 the
literal reading, for a complete target that need not be separable, is also written as a proposition;
`Kallenberg.Counterexamples.ReferenceMeasures` shows that it fails for some targets that are not
separable. The theorems assume a nonempty separable complete target. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function TopologicalSpace BoundedContinuousFunction
open scoped Topology ENNReal NNReal

universe u v w

section StrongLaws
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
  (hind : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
include hX hind hid

/-- [kallenberg2021], Theorem 5.23: for i.i.d. real variables and `0 < p < 1`, the sums
`n^(-1/p) ∑_{k<n} X k` have almost surely a finite limit iff `E|X 0|^p < ∞`. -/
theorem Kallenberg.marcinkiewiczZygmund_lt_one_iff (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    (∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 l)) ↔
    Integrable (fun ω ↦ |X 0 ω| ^ p) P := by
  constructor
  · exact Kallenberg.Internal.LimitTheorems.integrable_abs_rpow_of_ae_tendsto X hX hind hid hp
  · intro hmoment
    filter_upwards [Kallenberg.Internal.LimitTheorems.ae_tendsto_rpow_neg_mul_sum_of_lt_one X hind
      hid hp hp1 hmoment] with ω hω
    exact ⟨0, hω⟩

/-- [kallenberg2021], Theorem 5.23: for i.i.d. real variables with `E|X 0|^p < ∞`, where
`0 < p < 1`, the sums `n^(-1/p) ∑_{k<n} X k` converge almost surely to zero. -/
theorem Kallenberg.marcinkiewiczZygmund_lt_one_limit (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hmoment : Integrable (fun ω ↦ |X 0 ω| ^ p) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  have _ := (inferInstance : IsProbabilityMeasure P)
  have _ := hX
  exact Kallenberg.Internal.LimitTheorems.ae_tendsto_rpow_neg_mul_sum_of_lt_one X hind hid hp hp1
    hmoment

/-- [kallenberg2021], Theorem 5.23: the averages of i.i.d. real variables have almost surely a
finite limit iff the variables are integrable. -/
theorem Kallenberg.strongLaw_one_iff :
    (∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 l)) ↔
    Integrable (X 0) P := by
  exact ⟨Kallenberg.Internal.LimitTheorems.integrable_of_ae_tendsto_inv_mul_sum X hX hind hid,
    Kallenberg.Internal.LimitTheorems.ae_exists_tendsto_inv_mul_sum_of_integrable X hind hid⟩

/-- [kallenberg2021], Theorem 5.23: the averages of integrable i.i.d. real variables converge almost
surely to the common expectation. -/
theorem Kallenberg.strongLaw_one_limit (hmoment : Integrable (X 0) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω)
      atTop (𝓝 (∫ ω, X 0 ω ∂P)) := by
  -- Retain the probability-space and measurability conventions of the book.
  have _ := (inferInstance : IsProbabilityMeasure P)
  have _ := hX
  simpa [smul_eq_mul] using
    ProbabilityTheory.strong_law_ae X hmoment (fun _ _ h ↦ hind.indepFun h) hid

/-- [kallenberg2021], Theorem 5.23: for i.i.d. real variables and `1 < p < 2`, the sums
`n^(-1/p) ∑_{k<n} X k` have almost surely a finite limit iff `E|X 0|^p < ∞` and the common mean is
zero. -/
theorem Kallenberg.marcinkiewiczZygmund_gt_one_iff (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) :
    (∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 l)) ↔
    Integrable (fun ω ↦ |X 0 ω| ^ p) P ∧ (∫ ω, X 0 ω ∂P) = 0 := by
  constructor
  · intro h
    exact ⟨Kallenberg.Internal.LimitTheorems.integrable_abs_rpow_of_ae_tendsto X hX hind hid
        (zero_lt_one.trans hp1) h,
      Kallenberg.Internal.LimitTheorems.integral_eq_zero_of_ae_tendsto_rpow_neg_mul_sum X hX hind
        hid hp1 h⟩
  · rintro ⟨hmoment, hmean⟩
    filter_upwards [Kallenberg.Internal.LimitTheorems.ae_tendsto_rpow_neg_mul_sum_of_one_lt X hX hind
      hid hp1 hp2 hmoment hmean] with ω hω
    exact ⟨0, hω⟩

/-- [kallenberg2021], Theorem 5.23: for i.i.d. real variables with mean zero and `E|X 0|^p < ∞`,
where `1 < p < 2`, the sums `n^(-1/p) ∑_{k<n} X k` converge almost surely to zero. -/
theorem Kallenberg.marcinkiewiczZygmund_gt_one_limit (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (hmoment : Integrable (fun ω ↦ |X 0 ω| ^ p) P) (hmean : (∫ ω, X 0 ω ∂P) = 0) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (-1 / p) * ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  exact Kallenberg.Internal.LimitTheorems.ae_tendsto_rpow_neg_mul_sum_of_one_lt X hX hind hid hp1 hp2
    hmoment hmean
end StrongLaws

section EmpiricalDistributions
/-- [kallenberg2021], Proposition 5.24: the empirical distribution function counts
observations at most `x` among the first `n`, divided by `n` (value zero at `n = 0`). -/
noncomputable def ProbabilityTheory.empiricalCDF (sample : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, if sample k ≤ x then 1 else 0

/-- [kallenberg2021], Proposition 5.24: empirical distribution functions of an iid
real sequence converge uniformly almost surely to the common distribution function. -/
theorem Kallenberg.glivenkoCantelli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ⨆ x : ℝ, |empiricalCDF (fun k ↦ X k ω) n x - cdf (P.map (X 0)) x|)
      atTop (𝓝 0) := by
  filter_upwards [Kallenberg.Internal.LimitTheorems.ae_tendsto_iSup_abs_inv_mul_sum_indicator_sub_cdf
    X hX hind hid] with ω hω
  refine hω.congr fun n ↦ iSup_congr fun x ↦ ?_
  have e : empiricalCDF (fun k ↦ X k ω) n x = (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, (Iic x).indicator (1 : ℝ → ℝ) (X k ω) := by
    unfold empiricalCDF
    congr 1
  rw [e]

end EmpiricalDistributions

namespace MeasureTheory.ProbabilityMeasure

/-- [kallenberg2021], Theorem 5.25: the law-level open-set criterion uses
extended nonnegative probabilities and their lower limits. -/
theorem portmanteau_open {S : Type*} [MeasurableSpace S] [MetricSpace S] [BorelSpace S]
    (μs : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S) :
    Tendsto μs atTop (𝓝 μ) ↔ ∀ G : Set S, IsOpen G →
      (μ : Measure S) G ≤ atTop.liminf (fun n ↦ (μs n : Measure S) G) := by
  constructor
  · exact fun h _ hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG
  · exact MeasureTheory.tendsto_of_forall_isOpen_le_liminf'

/-- [kallenberg2021], Theorem 5.25: the law-level closed-set criterion uses
extended nonnegative probabilities and their upper limits. -/
theorem portmanteau_closed {S : Type*} [MeasurableSpace S] [MetricSpace S] [BorelSpace S]
    (μs : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S) :
    Tendsto μs atTop (𝓝 μ) ↔ ∀ F : Set S, IsClosed F →
      atTop.limsup (fun n ↦ (μs n : Measure S) F) ≤ (μ : Measure S) F := by
  constructor
  · exact fun h _ hF ↦ ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF
  · exact MeasureTheory.tendsto_of_forall_isClosed_limsup_le'

/-- [kallenberg2021], Theorem 5.25: the law-level continuity-set criterion is
convergence on measurable sets with boundary null for the limiting law. -/
theorem portmanteau_null_frontier {S : Type*} [MeasurableSpace S] [MetricSpace S]
    [BorelSpace S] (μs : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S) :
    Tendsto μs atTop (𝓝 μ) ↔ ∀ B : Set S, MeasurableSet B →
      (μ : Measure S) (frontier B) = 0 →
        Tendsto (fun n ↦ (μs n : Measure S) B) atTop (𝓝 ((μ : Measure S) B)) := by
  constructor
  · intro h B _ hB
    exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hB
  · intro h
    apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf'
    intro G hG
    exact MeasureTheory.le_liminf_measure_open_of_forall_tendsto_measure
      (fun hB hnull ↦ h _ hB hnull) G hG
end MeasureTheory.ProbabilityMeasure

section PortmanteauRandomElements
variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {Ω₀ : Type*} [MeasurableSpace Ω₀]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  (X : (n : ℕ) → Ω n → S) (Z : Ω₀ → S)
  (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
include hX hZ

/-- [kallenberg2021], Theorem 5.25 (i)–(ii): convergence in distribution is
equivalent to the lower probability bound for every open set. -/
theorem Kallenberg.portmanteau_open :
    TendstoInDistribution X atTop Z P P₀ ↔ ∀ G : Set S, IsOpen G →
      P₀ (Z ⁻¹' G) ≤ atTop.liminf (fun n ↦ P n (X n ⁻¹' G)) := by
  constructor
  · intro h G hG
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_apply (hX _) hG.measurableSet,
      Measure.map_apply hZ hG.measurableSet] using
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hG
  · intro h
    refine ⟨fun n ↦ (hX n).aemeasurable, hZ.aemeasurable, ?_⟩
    apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf'
    intro G hG
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_apply (hX _) hG.measurableSet,
      Measure.map_apply hZ hG.measurableSet] using h G hG

/-- [kallenberg2021], Theorem 5.25 (i)–(iii): convergence in distribution is
equivalent to the upper probability bound for every closed set. -/
theorem Kallenberg.portmanteau_closed :
    TendstoInDistribution X atTop Z P P₀ ↔ ∀ F : Set S, IsClosed F →
      atTop.limsup (fun n ↦ P n (X n ⁻¹' F)) ≤ P₀ (Z ⁻¹' F) := by
  constructor
  · intro h F hF
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_apply (hX _) hF.measurableSet,
      Measure.map_apply hZ hF.measurableSet] using
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  · intro h
    refine ⟨fun n ↦ (hX n).aemeasurable, hZ.aemeasurable, ?_⟩
    apply MeasureTheory.tendsto_of_forall_isClosed_limsup_le'
    intro F hF
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_apply (hX _) hF.measurableSet,
      Measure.map_apply hZ hF.measurableSet] using h F hF

/-- [kallenberg2021], Theorem 5.25 (i)–(iv): convergence in distribution is
equivalent to convergence of probabilities of all continuity sets of the limit. -/
theorem Kallenberg.portmanteau_null_frontier :
    TendstoInDistribution X atTop Z P P₀ ↔ ∀ B : Set S, MeasurableSet B →
      P₀ (Z ⁻¹' frontier B) = 0 →
        Tendsto (fun n ↦ P n (X n ⁻¹' B)) atTop (𝓝 (P₀ (Z ⁻¹' B))) := by
  constructor
  · intro h B hB hnull
    have hnull' : P₀.map Z (frontier B) = 0 := by
      simpa only [Measure.map_apply hZ isClosed_frontier.measurableSet] using hnull
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_apply (hX _) hB,
      Measure.map_apply hZ hB] using
      ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto hnull'
  · intro h
    refine ⟨fun n ↦ (hX n).aemeasurable, hZ.aemeasurable, ?_⟩
    apply (ProbabilityMeasure.portmanteau_null_frontier _ _).mpr
    intro B hB hnull
    have hnull' : P₀ (Z ⁻¹' frontier B) = 0 := by
      simpa only [ProbabilityMeasure.coe_mk,
        Measure.map_apply hZ isClosed_frontier.measurableSet] using hnull
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_apply (hX _) hB,
      Measure.map_apply hZ hB] using h B hB hnull'

end PortmanteauRandomElements

section Subspaces
variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
  (A : Set S) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {Ω₀ : Type*} [MeasurableSpace Ω₀]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  (X : (n : ℕ) → Ω n → A) (Z : Ω₀ → A)
  (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
include hX hZ

/-- [kallenberg2021], Corollary 5.26: weak convergence in a metric subspace
implies weak convergence after the inclusion in the ambient space. -/
theorem Kallenberg.convergenceInDistribution_subspace_to_ambient
    (hconv : TendstoInDistribution X atTop Z P P₀) :
    TendstoInDistribution (fun n ω ↦ (X n ω : S)) atTop (fun ω ↦ (Z ω : S)) P P₀ := by
  have _ := hX
  have _ := hZ
  exact hconv.continuous_comp continuous_subtype_val

/-- [kallenberg2021], Corollary 5.26: ambient weak convergence of random elements
valued in an arbitrary subspace implies weak convergence within that subspace. -/
theorem Kallenberg.convergenceInDistribution_ambient_to_subspace
    (hconv : TendstoInDistribution (fun n ω ↦ (X n ω : S)) atTop
      (fun ω ↦ (Z ω : S)) P P₀) :
    TendstoInDistribution X atTop Z P P₀ := by
  apply (Kallenberg.portmanteau_open X Z hX hZ).mpr
  intro G hG
  obtain ⟨U, hU, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hG
  exact (Kallenberg.portmanteau_open _ _
    (fun n ↦ measurable_subtype_coe.comp (hX n))
    (measurable_subtype_coe.comp hZ)).mp hconv U hU
end Subspaces

section ContinuousMapping
variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {Ω₀ : Type*} [MeasurableSpace Ω₀]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  (X : (n : ℕ) → Ω n → S) (Z : Ω₀ → S)
  (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
include hX hZ

/-- [kallenberg2021], Theorem 5.27: varying measurable maps preserve weak
convergence when they preserve sequential limits at the almost sure limit set. -/
theorem Kallenberg.continuousMapping_varying
    {T : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
    (f : ℕ → S → T) (g : S → T) (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (C : Set S) (hC : MeasurableSet C)
    (hseq : ∀ (s : ℕ → S) (z : S), z ∈ C → Tendsto s atTop (𝓝 z) →
      Tendsto (fun n ↦ f n (s n)) atTop (𝓝 (g z)))
    (hconv : TendstoInDistribution X atTop Z P P₀) (hmem : ∀ᵐ ω ∂P₀, Z ω ∈ C) :
    TendstoInDistribution (fun n ↦ f n ∘ X n) atTop (g ∘ Z) P P₀ := by
  refine ⟨fun n ↦ ((hf n).comp (hX n)).aemeasurable,
    (hg.comp hZ).aemeasurable, ?_⟩
  have H := Kallenberg.Internal.LimitTheorems.tendsto_map_of_diagonal
    (fun n ↦ (⟨(P n).map (X n), inferInstance⟩ : ProbabilityMeasure S))
    (⟨P₀.map Z, inferInstance⟩ : ProbabilityMeasure S) f g hf hg hconv.tendsto
    (((ae_map_iff hZ.aemeasurable hC).mpr hmem).mono
      (fun z hz s hs ↦ hseq s z hz hs))
  · simpa only [ProbabilityMeasure.map, ProbabilityMeasure.coe_mk,
      Measure.map_map (hf _) (hX _), Measure.map_map hg hZ] using H

/-- [kallenberg2021], Theorem 5.27: a measurable map continuous at almost every
value of the limiting random element preserves convergence in distribution. -/
theorem Kallenberg.continuousMapping_ae
    {T : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
    (g : S → T) (hg : Measurable g) (hcont : ∀ᵐ ω ∂P₀, ContinuousAt g (Z ω))
    (hconv : TendstoInDistribution X atTop Z P P₀) :
    TendstoInDistribution (fun n ↦ g ∘ X n) atTop (g ∘ Z) P P₀ := by
  exact Kallenberg.continuousMapping_varying X Z hX hZ (fun _ ↦ g) g
    (fun _ ↦ hg) hg {z | ContinuousAt g z} (measurableSet_of_continuousAt g)
    (fun s z hz hs ↦ hz.tendsto.comp hs) hconv hcont

end ContinuousMapping

section Randomization
variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {Ω₀ : Type*} [MeasurableSpace Ω₀]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  (X : (n : ℕ) → Ω n → S) (Z : Ω₀ → S)
  (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
include hX hZ

/-- [kallenberg2021], Corollary 5.28: weakly convergent random elements mixed
through sequentially weakly continuous varying probability kernels have convergent mixtures. -/
theorem Kallenberg.randomization_weakConvergence
    {T : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
    (κ : ℕ → Kernel S T) (κ₀ : Kernel S T) [∀ n, IsMarkovKernel (κ n)] [IsMarkovKernel κ₀]
    (hκ : ∀ (s : ℕ → S) (z : S), Tendsto s atTop (𝓝 z) →
      Tendsto (fun n ↦ (κ n (s n)).toProbabilityMeasure) atTop
        (𝓝 (κ₀ z).toProbabilityMeasure))
    (hconv : TendstoInDistribution X atTop Z P P₀) :
    Tendsto (β := ProbabilityMeasure T) (fun n ↦ (⟨((P n).map (X n)).bind (κ n),
      isProbabilityMeasure_bind (κ n).measurable.aemeasurable
        (ae_of_all _ fun _ ↦ inferInstance)⟩ : ProbabilityMeasure T)) atTop
      (𝓝 (⟨(P₀.map Z).bind κ₀,
        isProbabilityMeasure_bind κ₀.measurable.aemeasurable
          (ae_of_all _ fun _ ↦ inferInstance)⟩ : ProbabilityMeasure T)) := by
  have _ := hX
  have _ := hZ
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro b
  have hf (n : ℕ) : Measurable (fun x ↦ ∫ y, b y ∂κ n x) :=
    b.continuous.measurable.stronglyMeasurable.integral_kernel.measurable
  have hg : Measurable (fun x ↦ ∫ y, b y ∂κ₀ x) :=
    b.continuous.measurable.stronglyMeasurable.integral_kernel.measurable
  have H := Kallenberg.Internal.LimitTheorems.tendsto_integral_of_diagonal_bounded
    (fun n ↦ (⟨(P n).map (X n), inferInstance⟩ : ProbabilityMeasure S))
    (⟨P₀.map Z, inferInstance⟩ : ProbabilityMeasure S)
    (fun n x ↦ ∫ y, b y ∂κ n x) (fun x ↦ ∫ y, b y ∂κ₀ x)
    hf hg hconv.tendsto ‖b‖ (norm_nonneg _)
    (fun n x ↦ b.norm_integral_le_norm (κ n x))
    (fun x ↦ b.norm_integral_le_norm (κ₀ x))
    (fun z s hs ↦ ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hκ s z hs) b)
  simpa only [ProbabilityMeasure.coe_mk,
    Kallenberg.Internal.LimitTheorems.integral_bind_kernel _ _ b (b.integrable _)] using H
end Randomization

section Approximation
/-- [kallenberg2021], Theorem 5.29: two successive weak approximation limits
and vanishing iterated truncated-distance errors imply the target weak convergence. -/
theorem Kallenberg.convergenceInDistribution_of_approximation
    {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SeparableSpace S]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω₁ : ℕ → Type*} [∀ k, MeasurableSpace (Ω₁ k)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : (k : ℕ) → Measure (Ω₁ k)} [∀ k, IsProbabilityMeasure (Q k)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (X : (n : ℕ) → Ω n → S) (Z : Ω₀ → S)
    (Y : ℕ → (n : ℕ) → Ω n → S) (W : (k : ℕ) → Ω₁ k → S)
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (hY : ∀ k n, Measurable (Y k n)) (hW : ∀ k, Measurable (W k))
    (h₁ : TendstoInDistribution W atTop Z Q P₀)
    (h₂ : ∀ k, TendstoInDistribution (Y k) atTop (W k) P (Q k))
    (h₃ : Tendsto (fun k ↦ atTop.limsup
      (fun n ↦ ∫ ω, min (dist (Y k n ω) (X n ω)) 1 ∂P n)) atTop (𝓝 0)) :
    TendstoInDistribution X atTop Z P P₀ := by
  refine ⟨fun n ↦ (hX n).aemeasurable, hZ.aemeasurable, ?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f hb ⟨L, hL⟩
  let b : S →ᵇ ℝ := ⟨⟨f, hL.continuous⟩, hb⟩
  have hbmeas : Measurable f := hL.continuous.measurable
  simp only [ProbabilityMeasure.coe_mk,
    integral_map (hX _).aemeasurable hbmeas.aestronglyMeasurable,
    integral_map hZ.aemeasurable hbmeas.aestronglyMeasurable]
  have hbi (n : ℕ) (V : Ω n → S) (hV : Measurable V) :
      Integrable (fun ω ↦ f (V ω)) (P n) :=
    (b.integrable ((P n).map V)).comp_aemeasurable hV.aemeasurable
  have hei (k n : ℕ) : Integrable (fun ω ↦ min (dist (Y k n ω) (X n ω)) 1) (P n) := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
      (((hY k n).dist (hX n)).min measurable_const).aestronglyMeasurable
    exact ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
      exact min_le_right _ _
  apply Kallenberg.Internal.LimitTheorems.tendsto_of_approximation_limsup
    (fun n ↦ ∫ ω, f (X n ω) ∂P n)
    (fun k n ↦ ∫ ω, f (Y k n ω) ∂P n)
    (fun k ↦ ∫ ω, f (W k ω) ∂Q k) (∫ ω, f (Z ω) ∂P₀)
    (fun k n ↦ ∫ ω, min (dist (Y k n ω) (X n ω)) 1 ∂P n)
    (max (L : ℝ) (2 * ‖b‖)) (le_trans L.coe_nonneg (le_max_left _ _))
  · intro k n
    simpa using integral_mono (hei k n) (integrable_const (1 : ℝ))
      (fun ω ↦ min_le_right (dist (Y k n ω) (X n ω)) 1)
  · intro k n
    rw [Real.dist_eq, ← integral_sub (hbi _ _ (hX n)) (hbi _ _ (hY k n))]
    calc
      |∫ ω, f (X n ω) - f (Y k n ω) ∂P n| ≤
          ∫ ω, |f (X n ω) - f (Y k n ω)| ∂P n := abs_integral_le_integral_abs
      _ ≤ ∫ ω, max (L : ℝ) (2 * ‖b‖) * min (dist (Y k n ω) (X n ω)) 1 ∂P n := by
        apply integral_mono ((hbi _ _ (hX n)).sub (hbi _ _ (hY k n))).abs
          ((hei k n).const_mul _)
        intro ω
        simpa only [Real.dist_eq, Pi.sub_apply, b, BoundedContinuousFunction.coe_mk,
          dist_comm (X n ω) (Y k n ω)] using!
          Kallenberg.Internal.LimitTheorems.dist_bounded_lipschitz_le_min b L hL (X n ω) (Y k n ω)
      _ = _ := integral_const_mul _ _
  · exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun k ↦ (hW k).aemeasurable) hZ.aemeasurable).mp h₁ b
  · intro k
    exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (hY k n).aemeasurable) (hW k).aemeasurable).mp (h₂ k) b
  · exact h₃

end Approximation

section RandomSequences
variable {S : ℕ → Type*} [∀ k, MetricSpace (S k)] [∀ k, MeasurableSpace (S k)]
  [∀ k, BorelSpace (S k)] [∀ k, SeparableSpace (S k)]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {Ω₀ : Type*} [MeasurableSpace Ω₀]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  (X : (n : ℕ) → Ω n → (k : ℕ) → S k) (Z : Ω₀ → (k : ℕ) → S k)
  (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
include hX hZ

/-- [kallenberg2021], Theorem 5.30: weak convergence implies convergence of
expectations of finite products of bounded continuous coordinate tests. -/
theorem Kallenberg.randomSequences_productTests_of_tendsto
    (hconv : TendstoInDistribution X atTop Z P P₀)
    (m : ℕ) (f : (k : Fin m) → S k →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ ω, ∏ k : Fin m, f k (X n ω k) ∂P n) atTop
      (𝓝 (∫ ω, ∏ k : Fin m, f k (Z ω k) ∂P₀)) := by
  have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hX n).aemeasurable) hZ.aemeasurable).mp hconv
  simpa only [BoundedContinuousFunction.prod_apply,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] using
    h (∏ k : Fin m, (f k).compContinuous ⟨fun s : (j : ℕ) → S j ↦ s k,
      continuous_apply (k : ℕ)⟩)

/-- [kallenberg2021], Theorem 5.30: convergence of expectations of every finite
product of bounded continuous coordinate tests implies weak convergence. -/
theorem Kallenberg.randomSequences_tendsto_of_productTests
    (htests : ∀ (m : ℕ) (f : (k : Fin m) → S k →ᵇ ℝ),
      Tendsto (fun n ↦ ∫ ω, ∏ k : Fin m, f k (X n ω k) ∂P n) atTop
        (𝓝 (∫ ω, ∏ k : Fin m, f k (Z ω k) ∂P₀))) :
    TendstoInDistribution X atTop Z P P₀ := by
  refine ⟨fun n ↦ (hX n).aemeasurable, hZ.aemeasurable, ?_⟩
  apply Kallenberg.Internal.LimitTheorems.tendsto_of_initial_marginals
  intro m
  apply Kallenberg.Internal.LimitTheorems.tendsto_of_tensorTests
  intro f
  have hp : Measurable (fun x : (k : ℕ) → S k ↦ fun k : Fin m ↦ x k) := by fun_prop
  have hf : StronglyMeasurable (fun x : (k : Fin m) → S k ↦ ∏ k, f k (x k)) := by fun_prop
  have hf' : StronglyMeasurable (fun x : (k : ℕ) → S k ↦ ∏ k : Fin m, f k (x k)) := by fun_prop
  simpa only [ProbabilityMeasure.map, ProbabilityMeasure.coe_mk,
    integral_map hp.aemeasurable hf.aestronglyMeasurable,
    integral_map (hX _).aemeasurable hf'.aestronglyMeasurable,
    integral_map hZ.aemeasurable hf'.aestronglyMeasurable] using htests m f

/-- [kallenberg2021], Theorem 5.30: convergence of every initial finite-dimensional
marginal implies weak convergence on the countable product. -/
theorem Kallenberg.randomSequences_of_finiteDimensional
    (hfin : ∀ m : ℕ, TendstoInDistribution
      (fun n ω (k : Fin m) ↦ X n ω k) atTop (fun ω (k : Fin m) ↦ Z ω k) P P₀) :
    TendstoInDistribution X atTop Z P P₀ := by
  refine ⟨fun n ↦ (hX n).aemeasurable, hZ.aemeasurable, ?_⟩
  apply Kallenberg.Internal.LimitTheorems.tendsto_of_initial_marginals
  intro m
  have hp : Measurable (fun x : (k : ℕ) → S k ↦ fun k : Fin m ↦ x k) := by fun_prop
  simpa only [ProbabilityMeasure.map, ProbabilityMeasure.coe_mk,
    Measure.map_map hp (hX _), Measure.map_map hp hZ, Function.comp_def] using (hfin m).tendsto

/-- [kallenberg2021], Theorem 5.30: for independent coordinates in both the
approximants and the limit, coordinatewise weak convergence suffices. -/
theorem Kallenberg.randomSequences_of_independent_coordinates
    (hindX : ∀ n, iIndepFun (fun k ω ↦ X n ω k) (P n))
    (hindZ : iIndepFun (fun k ω ↦ Z ω k) P₀)
    (hcoord : ∀ k, TendstoInDistribution (fun n ω ↦ X n ω k) atTop (fun ω ↦ Z ω k) P P₀) :
    TendstoInDistribution X atTop Z P P₀ := by
  apply Kallenberg.randomSequences_tendsto_of_productTests X Z hX hZ
  intro m f
  have hIX (n : ℕ) : iIndepFun (fun k : Fin m ↦ fun ω ↦ X n ω k) (P n) :=
    iIndepFun.precomp Fin.val_injective (hindX n)
  have hIZ : iIndepFun (fun k : Fin m ↦ fun ω ↦ Z ω k) P₀ :=
    iIndepFun.precomp Fin.val_injective hindZ
  have hEqX (n : ℕ) : (∫ ω, ∏ k : Fin m, f k (X n ω k) ∂P n) =
      ∏ k : Fin m, ∫ ω, f k (X n ω k) ∂P n :=
    (hIX n).integral_fun_prod_comp
      (fun k ↦ ((measurable_pi_apply (k : ℕ)).comp (hX n)).aemeasurable)
      (fun k ↦ (f k).continuous.measurable.aestronglyMeasurable)
  have hEqZ : (∫ ω, ∏ k : Fin m, f k (Z ω k) ∂P₀) =
      ∏ k : Fin m, ∫ ω, f k (Z ω k) ∂P₀ :=
    hIZ.integral_fun_prod_comp
      (fun k ↦ ((measurable_pi_apply (k : ℕ)).comp hZ).aemeasurable)
      (fun k ↦ (f k).continuous.measurable.aestronglyMeasurable)
  simp_rw [hEqX, hEqZ]
  apply tendsto_finsetProd
  intro k _
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ ((measurable_pi_apply (k : ℕ)).comp (hX n)).aemeasurable)
    ((measurable_pi_apply (k : ℕ)).comp hZ).aemeasurable).mp (hcoord k) (f k)
end RandomSequences

section Coupling
/-- [kallenberg2021], Theorem 5.31: a weakly convergent sequence in a separable
metric space admits equal-law copies on an explicitly quantified new probability space,
with measurable copies converging almost surely there. -/
theorem Kallenberg.skorohodDudley
    {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SeparableSpace S]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (X : (n : ℕ) → Ω n → S) (Z : Ω₀ → S)
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (hconv : TendstoInDistribution X atTop Z P P₀) :
    ∃ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (P' : @Measure Ω' mΩ'),
      letI := mΩ'
      IsProbabilityMeasure P' ∧ ∃ (Y : ℕ → Ω' → S) (W : Ω' → S),
        (∀ n, Measurable (Y n)) ∧ Measurable W ∧
        IdentDistrib W Z P' P₀ ∧ (∀ n, IdentDistrib (Y n) (X n) P' (P n)) ∧
        (∀ᵐ ω ∂P', Tendsto (fun n ↦ Y n ω) atTop (𝓝 (W ω))) := by
  obtain ⟨Ω', mΩ', P', hP', Y, W, hY, hW, hWlaw, hYlaw, hlim⟩ :=
    Kallenberg.Internal.LimitTheorems.exists_skorohod_coupling _ _ hconv.tendsto
  exact ⟨Ω', mΩ', P', hP', Y, W, hY, hW, ⟨hW.aemeasurable, hZ.aemeasurable, hWlaw⟩,
    fun n ↦ ⟨(hY n).aemeasurable, (hX n).aemeasurable, hYlaw n⟩, hlim⟩

end Coupling

/-- [kallenberg2021], Proposition 5.32, literal reading, as a proposition; it fails for some
complete metric spaces, see `Kallenberg.exists_completeSpace_not_representationOfLimits`, and holds
for nonempty separable ones, see `Kallenberg.representationOfLimits`: a measurable set of laws
detects convergence in probability and supports a universal selector. The target is a complete
metric space with its Borel σ-field; it need not be separable, and the selector need not be jointly
measurable. -/
def Kallenberg.RepresentationOfLimitsForArbitraryTarget {S : Type u} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [CompleteSpace S] {U : Type v} [MeasurableSpace U]
    (f : ℕ → U × ProbabilityMeasure U → S) (_hf : ∀ n, Measurable (f n)) : Prop :=
    ∃ A : Set (ProbabilityMeasure U), MeasurableSet A ∧
      ∃ g : U × A → S,
        ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ : Ω → U), Measurable ξ → ∀ μ : ProbabilityMeasure U, P.map ξ = (μ : Measure U) →
          ((∃ η : Ω → S, Measurable η ∧
            TendstoInMeasure P (fun n ω ↦ f n (ξ ω, μ)) atTop η) ↔ μ ∈ A) ∧
          (∀ h : μ ∈ A, Measurable (fun ω ↦ g (ξ ω, ⟨μ, h⟩)) ∧
            TendstoInMeasure P (fun n ω ↦ f n (ξ ω, μ)) atTop
              (fun ω ↦ g (ξ ω, ⟨μ, h⟩)))

section RepresentationOfLimits
variable {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [CompleteSpace S]
  {U : Type v} [MeasurableSpace U]
  (f : ℕ → U × ProbabilityMeasure U → S) (hf : ∀ n, Measurable (f n))
include hf

/-- [kallenberg2021], Proposition 5.32, modified statement: in a nonempty separable complete target
the selector is measurable on the product with the convergence domain, using the evaluation
sigma-field on probability measures. -/
theorem Kallenberg.representationOfLimits [SeparableSpace S] [Nonempty S] :
    ∃ A : Set (ProbabilityMeasure U), MeasurableSet A ∧
      ∃ g : U × A → S, Measurable g ∧
        ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ : Ω → U), Measurable ξ → ∀ μ : ProbabilityMeasure U, P.map ξ = (μ : Measure U) →
          ((∃ η : Ω → S, Measurable η ∧
            TendstoInMeasure P (fun n ω ↦ f n (ξ ω, μ)) atTop η) ↔ μ ∈ A) ∧
          (∀ h : μ ∈ A, TendstoInMeasure P (fun n ω ↦ f n (ξ ω, μ)) atTop
            (fun ω ↦ g (ξ ω, ⟨μ, h⟩))) := by
  let κ : Kernel (ProbabilityMeasure U) U :=
    Kallenberg.Internal.LimitTheorems.probabilityMeasureEvalKernel
  let Z : ℕ → ProbabilityMeasure U × U → S := fun n z ↦ f n (z.2, z.1)
  have hZ : ∀ n, Measurable (Z n) := by
    intro n
    exact (hf n).comp (measurable_snd.prodMk measurable_fst)
  obtain ⟨A, hA, G, hG, hdom, hlim⟩ :=
    Kallenberg.Internal.LimitTheorems.exists_measurable_probabilityLimit κ Z hZ
  refine ⟨A, hA, fun z : U × A ↦ G (z.2, z.1),
    hG.comp ((measurable_subtype_coe.comp measurable_snd).prodMk measurable_fst), ?_⟩
  intro Ω mΩ P hP ξ hξ μ hlaw
  let κt : Kernel Unit Ω := Kernel.const Unit P
  let Zt : ℕ → Unit × Ω → S := fun n z ↦ f n (ξ z.2, μ)
  have hZt : ∀ n, Measurable (Zt n) := by
    intro n
    exact (hf n).comp (((hξ.comp measurable_snd).prodMk measurable_const))
  have hpair (m n : ℕ) :
      Kallenberg.Internal.LimitTheorems.pairDistIntegral κt Zt () m n =
        Kallenberg.Internal.LimitTheorems.pairDistIntegral κ Z μ m n := by
    let F : ℕ → U → S := fun k u ↦ f k (u, μ)
    have hFm (k : ℕ) : Measurable (F k) := (hf k).comp (measurable_id.prodMk measurable_const)
    have hg : Measurable (fun u ↦ min (dist (F m u) (F n u)) 1) :=
      ((hFm m).dist (hFm n)).min measurable_const
    change (∫ ω, min (dist (F m (ξ ω)) (F n (ξ ω))) 1 ∂P) = ∫ u, min (dist (F m u) (F n u)) 1 ∂μ
    calc
      (∫ ω, min (dist (F m (ξ ω)) (F n (ξ ω))) 1 ∂P) =
          ∫ u, min (dist (F m u) (F n u)) 1 ∂(P.map ξ) := by
        symm
        exact integral_map hξ.aemeasurable hg.aestronglyMeasurable
      _ = _ := by rw [hlaw]
  have hdomain_iff : () ∈ Kallenberg.Internal.LimitTheorems.probabilityLimitDomain κt Zt ↔
      μ ∈ Kallenberg.Internal.LimitTheorems.probabilityLimitDomain κ Z := by
    simp only [Kallenberg.Internal.LimitTheorems.probabilityLimitDomain,
      Kallenberg.Internal.LimitTheorems.ProbabilityLimitGood, Set.mem_ofPred_eq]
    apply forall_congr'
    intro k
    apply exists_congr
    intro N
    apply forall_congr'
    intro m
    apply forall_congr'
    intro hm
    apply forall_congr'
    intro n
    apply forall_congr'
    intro hn
    rw [hpair]
  constructor
  · constructor
    · rintro ⟨η, hη, hηlim⟩
      have hdomt := Kallenberg.Internal.LimitTheorems.mem_probabilityLimitDomain_of_tendstoInMeasure
        κt Zt hZt (v := ()) hη (by simpa [κt, Zt] using hηlim)
      apply (hdom μ).mp
      exact (Kallenberg.Internal.LimitTheorems.mem_probabilityLimitDomain_iff κ Z hZ μ).mpr
        (hdomain_iff.mp hdomt)
    · intro hμ
      refine ⟨fun ω ↦ G (μ, ξ ω),
        hG.comp (measurable_const.prodMk hξ), ?_⟩
      have hcanonical : TendstoInMeasure (μ : Measure U) (fun n u ↦ f n (u, μ)) atTop
          (fun u ↦ G (μ, u)) := by
        simpa [κ, Z] using hlim μ hμ
      have hmapped : TendstoInMeasure (P.map ξ) (fun n u ↦ f n (u, μ)) atTop
          (fun u ↦ G (μ, u)) := by
        rw [hlaw]
        exact hcanonical
      intro ε hε
      have hsets (n : ℕ) : MeasurableSet {u | ε ≤ edist (f n (u, μ)) (G (μ, u))} :=
        measurableSet_le measurable_const (((hf n).comp
          (measurable_id.prodMk measurable_const)).edist
          (hG.comp (measurable_const.prodMk measurable_id)))
      have hc := hmapped ε hε
      convert hc using 1
      ext n
      exact (Measure.map_apply hξ (hsets n)).symm
  · intro hμ
    have hcanonical : TendstoInMeasure (μ : Measure U) (fun n u ↦ f n (u, μ)) atTop
        (fun u ↦ G (μ, u)) := by
      simpa [κ, Z] using hlim μ hμ
    have hmapped : TendstoInMeasure (P.map ξ) (fun n u ↦ f n (u, μ)) atTop
        (fun u ↦ G (μ, u)) := by
      rw [hlaw]
      exact hcanonical
    intro ε hε
    have hsets (n : ℕ) : MeasurableSet {u | ε ≤ edist (f n (u, μ)) (G (μ, u))} :=
      measurableSet_le measurable_const (((hf n).comp
        (measurable_id.prodMk measurable_const)).edist
        (hG.comp (measurable_const.prodMk measurable_id)))
    have hc := hmapped ε hε
    convert hc using 1
    ext n
    exact (Measure.map_apply hξ (hsets n)).symm
end RepresentationOfLimits

/-- [kallenberg2021], Corollary 5.33, literal reading, as a proposition; it fails for some complete
metric spaces, see `Kallenberg.exists_completeSpace_not_strickerYor`, and holds for nonempty
separable ones, see `Kallenberg.strickerYor`: the parameters admitting a probability limit form a
measurable set and have a jointly measurable limit process. The target is a complete metric space
with its Borel σ-field; it need not be separable. -/
def Kallenberg.StrickerYorForArbitraryTarget {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [CompleteSpace S] {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → T × Ω → S)
    (_hX : ∀ n, Measurable (X n)) : Prop :=
    ∃ A : Set T, MeasurableSet A ∧ ∃ Y : A × Ω → S, Measurable Y ∧
      (∀ t : T, (∃ η : Ω → S, Measurable η ∧
        TendstoInMeasure P (fun n ω ↦ X n (t, ω)) atTop η) ↔ t ∈ A) ∧
      (∀ t : A, TendstoInMeasure P (fun n ω ↦ X n (t, ω)) atTop
        (fun ω ↦ Y (t, ω)))

section ProcessLimits
variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [CompleteSpace S]
  {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  (X : ℕ → T × Ω → S) (hX : ∀ n, Measurable (X n))
include hX

/-- [kallenberg2021], Corollary 5.33, modified statement: for a nonempty separable complete target,
probability limits have a jointly measurable selector on precisely the measurable convergence
domain. -/
theorem Kallenberg.strickerYor [SeparableSpace S] [Nonempty S] :
    ∃ A : Set T, MeasurableSet A ∧ ∃ Y : A × Ω → S, Measurable Y ∧
      (∀ t : T, (∃ η : Ω → S, Measurable η ∧
        TendstoInMeasure P (fun n ω ↦ X n (t, ω)) atTop η) ↔ t ∈ A) ∧
      (∀ t : A, TendstoInMeasure P (fun n ω ↦ X n (t, ω)) atTop
        (fun ω ↦ Y (t, ω))) := by
  let κ : Kernel T Ω := Kernel.const T P
  obtain ⟨A, hA, G, hG, hdom, hlim⟩ :=
    Kallenberg.Internal.LimitTheorems.exists_measurable_probabilityLimit κ X hX
  let Y : A × Ω → S := fun z ↦ G (z.1, z.2)
  have hY : Measurable Y :=
    hG.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  refine ⟨A, hA, Y, hY, ?_, ?_⟩
  · intro t
    simpa [κ] using hdom t
  · intro t
    simpa [κ, Y] using hlim t.1 t.2
end ProcessLimits
