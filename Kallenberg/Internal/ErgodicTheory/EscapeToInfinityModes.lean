/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Compactness.SigmaCompact

/-! # Auxiliary results: the two forms of X_t → ∞, in probability and almost surely

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SupportingMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}
variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ≥0 → Ω → S}

omit [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
private lemma eventually_notMem_of_tendsto_indicator_one {K : Set S} {x : ℝ≥0 → S}
    (h : Tendsto (fun t ↦ K.indicator (fun _ ↦ (1 : ℝ)) (x t)) atTop (𝓝 0)) :
    ∀ᶠ t in atTop, x t ∉ K := by
  filter_upwards [Metric.tendsto_nhds.mp h (1 / 2) (by norm_num)] with t ht
  intro hx
  have h1 : K.indicator (fun _ ↦ (1 : ℝ)) (x t) = 1 := Set.indicator_of_mem hx _
  rw [h1] at ht
  norm_num at ht

omit [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
private lemma tendsto_indicator_one_of_eventually_notMem {K : Set S} {x : ℝ≥0 → S}
    (h : ∀ᶠ t in atTop, x t ∉ K) :
    Tendsto (fun t ↦ K.indicator (fun _ ↦ (1 : ℝ)) (x t)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with t ht
  exact (Set.indicator_of_notMem ht _).symm

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
private lemma tendsto_cocompact_of_compactExhaustion
    (C : CompactExhaustion S) (x : ℝ≥0 → S)
    (h : ∀ n : ℕ, ∀ᶠ t in atTop, x t ∉ C n) :
    Tendsto x atTop (cocompact S) := by
  refine Filter.hasBasis_cocompact.tendsto_right_iff.2 fun K hK ↦ ?_
  obtain ⟨n, hn⟩ := C.exists_superset_of_isCompact hK
  filter_upwards [h n] with t ht
  exact Set.mem_compl fun hxK ↦ ht (hn hxK)

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
/-- [kallenberg2021], before Theorem 26.20: `X_t → ∞` in probability means that `1_K(X_t) → 0` in
probability for every compact set `K`. -/
theorem tendstoInfinityInProbability_iff :
    TendstoInfinityInProbability X μ ↔ ∀ K : Set S, IsCompact K →
      TendstoInMeasure μ (fun t ω ↦ K.indicator (fun _ ↦ (1 : ℝ)) (X t ω)) atTop fun _ ↦ 0 := by
  constructor
  · intro h K hK
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h hK) (fun _ ↦ zero_le) (fun t ↦ ?_)
    refine measure_mono ?_
    intro ω hω
    by_contra hωK
    have hx : X t ω ∉ K := hωK
    change ε ≤ ‖K.indicator (fun _ ↦ (1 : ℝ)) (X t ω) - 0‖ at hω
    rw [Set.indicator_of_notMem hx] at hω
    simp at hω
    linarith
  · intro h K hK
    have h1 := (tendstoInMeasure_iff_norm.mp (h K hK)) 1 zero_lt_one
    have hset : ∀ t : ℝ≥0, {ω : Ω | X t ω ∈ K} =
        {ω : Ω | (1 : ℝ) ≤ ‖K.indicator (fun _ ↦ (1 : ℝ)) (X t ω) - 0‖} := by
      intro t
      ext ω
      by_cases hx : X t ω ∈ K
      · simp [hx]
      · simp [hx]
    simpa only [hset] using h1

omit [T2Space S] [MeasurableSpace S] [BorelSpace S] in
/-- [kallenberg2021], before Theorem 26.20: `X_t → ∞` almost surely means that `1_K(X_t) → 0` almost
surely for every compact set `K`. One null set serves all the compact sets. The book also assumes
that `S` is Hausdorff; it is not needed. -/
theorem ae_tendsto_cocompact_iff :
    (∀ᵐ ω ∂μ, Tendsto (fun t ↦ X t ω) atTop (cocompact S)) ↔ ∀ K : Set S, IsCompact K →
      ∀ᵐ ω ∂μ, Tendsto (fun t ↦ K.indicator (fun _ ↦ (1 : ℝ)) (X t ω)) atTop (𝓝 0) := by
  constructor
  · intro h K hK
    filter_upwards [h] with ω hω
    exact tendsto_indicator_one_of_eventually_notMem
      (Filter.hasBasis_cocompact.tendsto_right_iff.1 hω K hK)
  · intro h
    let C : CompactExhaustion S := CompactExhaustion.choice S
    have hC : ∀ᵐ ω ∂μ, ∀ n : ℕ,
        Tendsto (fun t ↦ (C n).indicator (fun _ ↦ (1 : ℝ)) (X t ω)) atTop (𝓝 0) := by
      rw [ae_all_iff]
      exact fun n ↦ h (C n) (C.isCompact n)
    filter_upwards [hC] with ω hω
    refine tendsto_cocompact_of_compactExhaustion C (fun t ↦ X t ω) ?_
    intro n
    exact eventually_notMem_of_tendsto_indicator_one (hω n)

end Kallenberg.Internal.ErgodicTheory
