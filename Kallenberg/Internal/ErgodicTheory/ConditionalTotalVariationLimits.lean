/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.HarrisRecurrenceErgodicity
public import Kallenberg.Internal.ErgodicTheory.ConservativeFellerMarkov
public import Kallenberg.Internal.ErgodicTheory.StrongErgodicityMarkov

/-! # Auxiliary results: convergence in total variation to the stationary law, under conditioning

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.RecurrentLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ lam : Measure S}

/-- Step for [kallenberg2021], Theorem 26.20 (i): if a conservative Feller family preserves a
measure `lam`, then the law `lam.bind P` on paths is invariant under every shift. The measure `lam`
need not be finite. -/
theorem map_shift_bind_of_invariant (hP : IsConservativeFellerFamily κ P) (hκ : ∀ t, (κ t).Invariant lam) (t : ℝ≥0) :
    (lam.bind P).map (CadlagPath.shift t) = lam.bind P := by
  obtain ⟨hM, hκ_eq⟩ := isMarkovFamily_of_isConservativeFellerFamily hP
  rw [map_shift_bind_of_isMarkovFamily hM t lam, ← hκ_eq t, (hκ t).def]

/-- [kallenberg2021], Theorem 26.20 (i): let the process be positive-recurrent with invariant
distribution `λ`, that is, Harris recurrent with the invariant distribution `λ`, see
`isPositiveRecurrent_iff`. For every initial distribution `μ` and every event `A` with `P_μ A > 0`,
the law of `θ_t X` under `P_μ(· | A)` tends to `P_λ` in total variation as `t → ∞`. -/
theorem tendsto_etvDist_cond_map_shift (h : IsHarrisRecurrent κ P ρ) (hlam : IsInvariantLaw κ lam) (μ : Measure S) [IsProbabilityMeasure μ]
    {A : Set (CadlagPath S)} (hA : MeasurableSet A) (hA0 : (μ.bind P) A ≠ 0) :
    Tendsto (fun t ↦ etvDist ((μ.bind P)[|A].map (CadlagPath.shift t)) (lam.bind P)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure lam := hlam.isProbabilityMeasure
  obtain ⟨hStrong, -, hMix, -⟩ := isStronglyErgodic_of_isHarrisRecurrent h
  have hMix' : Tendsto (fun t ↦ etvDist ((μ.bind P)[|A].map (CadlagPath.shift t)) ((μ.bind P).map (CadlagPath.shift t)))
      atTop (𝓝 0) :=
    (hMix μ hA hA0).congr fun t ↦ etvDist_comm _ _
  have hStrong' : Tendsto (fun t ↦ etvDist ((μ.bind P).map (CadlagPath.shift t)) (lam.bind P)) atTop (𝓝 0) :=
    (hStrong μ lam).congr fun t ↦ by
      rw [map_shift_bind_of_invariant h.isConservativeFellerFamily hlam.invariant t]
  have hSum : Tendsto (fun t ↦ etvDist ((μ.bind P)[|A].map (CadlagPath.shift t)) ((μ.bind P).map (CadlagPath.shift t)) +
      etvDist ((μ.bind P).map (CadlagPath.shift t)) (lam.bind P)) atTop (𝓝 0) := by
    simpa using hMix'.add hStrong'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ ↦ zero_le) fun t ↦ ?_
  exact etvDist_triangle _ ((μ.bind P).map (CadlagPath.shift t)) _
