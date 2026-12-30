/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.GoodRateExponentialTightness

/-! # Auxiliary results: The contraction principle

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.ContractionPrinciples`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

/-- For a function `f : S → T` and a set `A : Set T`, the infimum over `y ∈ A` of the fiber rate
`y ↦ ⨅ (x : S) (_ : f x = y), I x` equals the infimum of `I` over `f ⁻¹' A`. -/
theorem iInf_fiber_eq_iInf_preimage {S T : Type*} {I : S → ℝ≥0∞} (f : S → T) (A : Set T) :
    (⨅ y ∈ A, ⨅ (x : S) (_ : f x = y), I x) = ⨅ x ∈ f ⁻¹' A, I x := by
  apply le_antisymm
  · refine le_iInf₂ fun x hx => ?_
    have hx' : f x ∈ A := hx
    calc
      (⨅ y ∈ A, ⨅ (x : S) (_ : f x = y), I x)
          ≤ ⨅ (x' : S) (_ : f x' = f x), I x' := iInf₂_le (f x) hx'
      _ ≤ I x := iInf₂_le x (show f x = f x from rfl)
  · refine le_iInf₂ fun y hy => ?_
    refine le_iInf fun x => le_iInf fun hxy => ?_
    have hx : x ∈ f ⁻¹' A := by
      rw [Set.mem_preimage, hxy]
      exact hy
    exact iInf₂_le x hx

section Contraction

variable {ι S T : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] [TopologicalSpace T] [MeasurableSpace T]
  [BorelSpace T] {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} {f : S → T}

/-- [kallenberg2021], Theorem 24.11 (i), first part: a continuous image of laws satisfying a large
deviation principle satisfies it with the raw rate given by the infimum of `I` over each fiber. -/
theorem hasLargeDeviationPrinciple_map {I : S → ℝ≥0∞} (h : HasLargeDeviationPrinciple μ ε l I) (hf : Continuous f) :
    HasLargeDeviationPrinciple (fun i ↦ (μ i).map f) ε l fun y ↦ ⨅ (x : S) (_ : f x = y), I x := by
  refine ⟨h.tendsto_speed, ?_, ?_⟩
  · intro G hG
    have hGm : MeasurableSet G := hG.measurableSet
    have hpre : IsOpen (f ⁻¹' G) := hG.preimage hf
    have hinf := iInf_fiber_eq_iInf_preimage (I := I) f G
    have hmap : ∀ i, (μ i).map f G = μ i (f ⁻¹' G) := fun i => Measure.map_apply hf.measurable hGm
    calc
      -((⨅ y ∈ G, ⨅ (x : S) (_ : f x = y), I x : ℝ≥0∞) : EReal)
          = -((⨅ x ∈ f ⁻¹' G, I x : ℝ≥0∞) : EReal) := by rw [hinf]
      _ ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i (f ⁻¹' G))) l :=
          h.le_liminf_of_isOpen (f ⁻¹' G) hpre
      _ = liminf (fun i ↦ (ε i : EReal) * ENNReal.log ((μ i).map f G)) l := by
          simp only [hmap]
  · intro F hF
    have hFm : MeasurableSet F := hF.measurableSet
    have hpre : IsClosed (f ⁻¹' F) := hF.preimage hf
    have hinf := iInf_fiber_eq_iInf_preimage (I := I) f F
    have hmap : ∀ i, (μ i).map f F = μ i (f ⁻¹' F) := fun i => Measure.map_apply hf.measurable hFm
    calc
      limsup (fun i ↦ (ε i : EReal) * ENNReal.log ((μ i).map f F)) l
          = limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i (f ⁻¹' F))) l := by
              simp only [hmap]
      _ ≤ -((⨅ x ∈ f ⁻¹' F, I x : ℝ≥0∞) : EReal) := h.limsup_le_of_isClosed (f ⁻¹' F) hpre
      _ = -((⨅ y ∈ F, ⨅ (x : S) (_ : f x = y), I x : ℝ≥0∞) : EReal) := by rw [hinf]

omit [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableSpace T] [BorelSpace T] in
/-- [kallenberg2021], Theorem 24.11 (i), second part: the infimum of a good rate over the fibers of
a continuous map is a good rate. -/
theorem isGoodRateFunction_iInf_fiber [T2Space S] [T2Space T] {I : S → ℝ≥0∞} (hI : IsGoodRateFunction I) (hf : Continuous f) :
    IsGoodRateFunction fun y ↦ ⨅ (x : S) (_ : f x = y), I x := by
  intro r
  let J : T → ℝ≥0∞ := fun y ↦ ⨅ (x : S) (_ : f x = y), I x
  have hset : {y | J y ≤ r} = f '' {x | I x ≤ r} := by
    ext y
    constructor
    · intro hy
      have hy' : J y ≤ (r : ℝ≥0∞) := hy
      have hne : (f ⁻¹' {y}).Nonempty := by
        by_contra hne
        have hempty : f ⁻¹' {y} = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
        have htop : J y = ⊤ := by
          refine iInf_eq_top.mpr fun x => iInf_eq_top.mpr fun hxy => ?_
          have hx : x ∈ f ⁻¹' {y} := by simpa using hxy
          simp [hempty] at hx
        rw [htop] at hy'
        exact ENNReal.coe_ne_top (top_le_iff.1 hy')
      have hclosed : IsClosed (f ⁻¹' {y}) := (isClosed_singleton (x := y)).preimage hf
      obtain ⟨x, hxF, hx_min⟩ := exists_mem_eq_iInf_of_isGoodRateFunction hI hclosed hne
      have hfx : f x = y := by simpa using hxF
      have hinf_eq : (⨅ z ∈ f ⁻¹' {y}, I z) = J y := by
        simp only [J, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨x, ?_, hfx⟩
      show I x ≤ (r : ℝ≥0∞)
      rw [hx_min, hinf_eq]
      exact hy'
    · rintro ⟨x, hxI, rfl⟩
      change (⨅ (x' : S) (_ : f x' = f x), I x') ≤ (r : ℝ≥0∞)
      exact (iInf₂_le x (show f x = f x from rfl)).trans hxI
  rw [hset]
  exact (hI r).image hf

end Contraction

end Kallenberg.Internal.LargeDeviations
