/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.StrongMarkovProperty
public import Kallenberg.Internal.Feller.CanonicalFellerLaws
public import Kallenberg.Martingale.OptionalTimes

/-! # Auxiliary results ([kallenberg2021], 17.18: the zero-one law)

Lemmas for the proofs of the statements of `Kallenberg.Feller.StrongMarkov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- [kallenberg2021], Corollary 17.18 (Blumenthal): for a Feller family `Q`, `Q x A` is `0` or `1`
for every event `A` of the right-continuous σ-field at time `0`. -/
theorem blumenthal_zero_one (hQ : IsFellerFamily T Q) (x : OnePoint S) {A : Set (FellerPath S)}
    (hA : MeasurableSet[fellerFiltration S 0] A) : Q x A = 0 ∨ Q x A = 1 := by
  let ξ : FellerPath S → ℝ := A.indicator fun _ => (1 : ℝ)
  have hA_full : MeasurableSet A := (fellerFiltration S).le 0 A hA
  have hξ_full : Measurable ξ := measurable_const.indicator hA_full
  have hξ_mem : ∀ y, ξ y = 0 ∨ ξ y = 1 := by
    intro y
    by_cases hy : y ∈ A <;> simp [ξ, hy]
  have hbdd : ∃ C, ∀ y, |ξ y| ≤ C :=
    ⟨1, fun y => by rcases hξ_mem y with h | h <;> simp [h]⟩
  have hbdd1 : ∀ y, ‖ξ y‖ ≤ (1 : ℝ) := fun y => by
    rw [Real.norm_eq_abs]
    rcases hξ_mem y with h | h <;> simp [h]
  let τ₀ : FellerPath S → WithTop ℝ≥0 := fun _ => (0 : ℝ≥0)
  let σ₀ : FellerPath S → ℝ≥0 := fun _ => (0 : ℝ≥0)
  have hτ₀ : IsStoppingTime (fellerFiltration S) τ₀ := isStoppingTime_const (fellerFiltration S) (0 : ℝ≥0)
  have hτ₀_amb : hτ₀.ambientSpace = fellerFiltration S 0 := by
    obtain ⟨h, hh⟩ := Kallenberg.ambientSpace_const (fellerFiltration S) (0 : ℝ≥0)
    exact hh
  have hσ₀ : ∀ y, τ₀ y ≠ ⊤ → τ₀ y = σ₀ y := by
    intro y _
    simp [τ₀, σ₀]
  have hsm := condExp_comp_fellerShift_ae_eq (T := T) (Q := Q) hQ (Measure.dirac x) hτ₀ hσ₀ hξ_full hbdd
  rw [Measure.dirac_bind Q.measurable] at hsm
  have hν_ind : ({y : FellerPath S | τ₀ y ≠ ⊤}.indicator fun y => ξ (y.shift (σ₀ y))) = ξ := by
    funext y
    have hy : y ∈ {y : FellerPath S | τ₀ y ≠ ⊤} := by simp [τ₀]
    rw [Set.indicator_of_mem hy]
    have hshift : y.shift (σ₀ y) = y := by
      refine Subtype.ext ?_
      funext t
      simp [fellerShift_apply, σ₀]
    rw [hshift]
  rw [hν_ind, hτ₀_amb] at hsm
  have hMQ := isMarkovKernel_of_isFellerFamily hQ
  have hQx : IsProbabilityMeasure (Q x) := hMQ.1.isProbabilityMeasure x
  have hm : fellerFiltration S 0 ≤ (inferInstance : MeasurableSpace (FellerPath S)) :=
    (fellerFiltration S).le 0
  have hξ_m : Measurable[fellerFiltration S 0] ξ := by
    exact measurable_const.indicator hA
  have hcond : (Q x)[ξ | fellerFiltration S 0] = ξ := by
    exact condExp_of_stronglyMeasurable hm hξ_m.stronglyMeasurable
      (Integrable.of_bound hξ_full.aestronglyMeasurable 1 (ae_of_all _ hbdd1))
  have hsm' : ∀ᵐ y ∂Q x, ξ y = ∫ z, ξ z ∂Q (y.1 0) := by
    filter_upwards [hsm] with y hy
    have hne : τ₀ y ≠ ⊤ := by simp [τ₀]
    have h := hy hne
    rw [hcond] at h
    simpa [σ₀] using h
  have hconst : ∫ z, ξ z ∂Q x = (Q x).real A := by
    exact integral_indicator_one hA_full
  have hsm'' : ∀ᵐ y ∂Q x, ξ y = (Q x).real A := by
    filter_upwards [hsm', hMQ.2 x] with y hy hy0
    rw [hy, hy0, hconst]
  set c : ℝ := (Q x).real A
  have hzero_or_one : c = 0 ∨ c = 1 := by
    have hex : ∃ y, ξ y = c := hsm''.exists
    obtain ⟨y, hy⟩ := hex
    rcases hξ_mem y with h | h
    · left; rw [← hy, h]
    · right; rw [← hy, h]
  rcases hzero_or_one with hc | hc
  · left
    exact (measureReal_eq_zero_iff (μ := Q x) (s := A)).1 hc
  · right
    rw [← ENNReal.toReal_eq_one_iff]
    exact hc

/-- [kallenberg2021], after Corollary 17.18: `Q x {τ = 0}` is `0` or `1` for every optional time `τ`
of the right-continuous filtration. -/
theorem measure_stoppingTime_eq_zero_or_one (hQ : IsFellerFamily T Q) (x : OnePoint S) {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (fellerFiltration S) τ) : Q x {y | τ y = 0} = 0 ∨ Q x {y | τ y = 0} = 1 := by
  have hmeas : MeasurableSet[fellerFiltration S 0] {y : FellerPath S | τ y = 0} := by
    convert hτ (0 : ℝ≥0) using 1
    ext y
    simp
  exact blumenthal_zero_one hQ x hmeas

end Kallenberg.Internal.Feller
