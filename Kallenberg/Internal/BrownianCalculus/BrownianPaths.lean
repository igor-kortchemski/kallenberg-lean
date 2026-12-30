/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.Martingale.HittingTimes

/-! # Basic Brownian path facts -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A Brownian motion in `ℝᵈ` starts from zero almost surely. -/
theorem eval_zero_ae_eq_zero_of_isBrownianVec {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) :
    ∀ᵐ ω ∂P, B 0 ω = 0 := by
  filter_upwards [ae_all_iff.2 fun i ↦ (hB.isBrownianReal i).eval_zero_ae_eq_zero] with ω hω
  refine PiLp.ext fun i => ?_
  simpa using hω i

/-- Almost surely, a planar Brownian motion is continuous. -/
theorem ae_continuous_brownianVec_fin_two {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hB : IsBrownianVec B P) : ∀ᵐ ω ∂P, Continuous fun t => B t ω := by
  filter_upwards [ae_all_iff.2 fun i => (hB.isBrownianReal i).cont] with ω hω
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi hω)

/-- `hittingPos X B ω = ⊤` iff `X` never visits `B` at a positive time. -/
theorem hittingPos_eq_top_iff {Ω S : Type*} {X : ℝ≥0 → Ω → S} {B : Set S} {ω : Ω} :
    hittingPos X B ω = ⊤ ↔ ∀ t : ℝ≥0, 0 < t → X t ω ∉ B := by
  constructor
  · intro h t ht htB
    have hlt : hittingPos X B ω < (⊤ : WithTop ℝ≥0) :=
      Kallenberg.Internal.Martingale.hittingPos_lt_iff.2 ⟨t, ht, htB, WithTop.coe_lt_top t⟩
    rw [h] at hlt
    exact (lt_irrefl _ hlt).elim
  · intro h
    by_contra hne
    have hlt : hittingPos X B ω < (⊤ : WithTop ℝ≥0) := WithTop.lt_top_iff_ne_top.mpr hne
    obtain ⟨r, hr0, hrB, -⟩ := Kallenberg.Internal.Martingale.hittingPos_lt_iff.1 hlt
    exact h r hr0 hrB

end Kallenberg.Internal.BrownianCalculus
