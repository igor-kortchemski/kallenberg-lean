/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.ChargeIdentity
public import Kallenberg.Internal.PotentialTheory.DiagonalHeat
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Basic

/-! # Auxiliary results: Absence of atoms

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.EquilibriumMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Theorem 34.14 (ii): in dimension `d ≥ 2` the equilibrium measure is diffuse.
-/
theorem nullSingletonClass_equilibriumMeasure (hd : 2 ≤ d) (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hG : IsGreenian Q D) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ D) :
    NullSingletonClass (equilibriumMeasure Q D K) := by
  refine ⟨fun x => ?_⟩
  by_cases hxK : x ∈ K
  · have hxD : x ∈ D := hKD hxK
    have hpot_eq := greenPotential_equilibriumMeasure hQ hD hG hK hKD hxD
    have hprob : IsProbabilityMeasure (Q x) := (hQ x).iIndepFun.isProbabilityMeasure
    have hpot_le : greenPotential Q D (equilibriumMeasure Q D K) x ≤ 1 := by
      rw [hpot_eq]
      calc
        Q x {ω | hittingPos (fun t ω ↦ ω.1 t) K ω < domainExitTime D ω} ≤ Q x Set.univ :=
          measure_mono (Set.subset_univ _)
        _ = 1 := hprob.measure_univ
    have hpot_lt : greenPotential Q D (equilibriumMeasure Q D K) x < ⊤ :=
      lt_of_le_of_lt hpot_le ENNReal.one_lt_top
    have hmeas : Measurable (fun y => greenFunction Q D x y) :=
      (measurable_greenFunction hQ hD).comp (measurable_const.prodMk measurable_id)
    have hae_lt : ∀ᵐ y ∂(equilibriumMeasure Q D K), greenFunction Q D x y < ⊤ :=
      ae_lt_top hmeas (ne_of_lt hpot_lt)
    have hnull : equilibriumMeasure Q D K {y | ¬ greenFunction Q D x y < ⊤} = 0 :=
      ae_iff.1 hae_lt
    have hself : greenFunction Q D x x = ⊤ :=
      (greenFunction_self_eq_top_iff hQ hD hG hxD).2 hd
    have hxmem : x ∈ {y | ¬ greenFunction Q D x y < ⊤} := by
      simp [hself]
    exact measure_mono_null (Set.singleton_subset_iff.2 hxmem) hnull
  · have hμ := isEquilibriumMeasure_equilibriumMeasure hQ hD hG hK hKD
    refine measure_mono_null ?_ hμ.measure_compl_frontier
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact fun hfront => hxK (hK.isClosed.frontier_subset hfront)

end Kallenberg.Internal.PotentialTheory
