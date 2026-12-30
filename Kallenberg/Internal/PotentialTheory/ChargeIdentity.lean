/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.EquilibriumLaw
public import Kallenberg.Internal.PotentialTheory.PotentialIdentity
import Kallenberg.Internal.PotentialTheory.FiniteLastExit
import Kallenberg.Internal.PotentialTheory.LastVisits
import Kallenberg.Internal.PotentialTheory.RandomEvaluation
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Auxiliary results: Uniqueness and hitting probability

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.EquilibriumMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D K : Set (EuclideanSpace ℝ (Fin d))}

namespace ChargeIdentity

/-- If a measure `μ` reproduces the quitting kernel of `K` in `D` through its Green potential
kernel, then its Green potential is the probability of hitting `K` before leaving `D`. -/
private lemma greenPotential_eq_hitting_of_quittingKernel_eq
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    (hK : IsCompact K) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : ∀ x ∈ D, quittingKernel Q D K x = μ.withDensity (greenFunction Q D x))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    greenPotential Q D μ x =
      Q x {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) K ω <
        domainExitTime D ω} := by
  have huniv : quittingKernel Q D K x Set.univ = greenPotential Q D μ x := by
    rw [h x hx, withDensity_apply _ MeasurableSet.univ]
    simp [greenPotential]
  have hqk : quittingKernel Q D K x Set.univ =
      Q x {ω | 0 < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤} := by
    rw [quittingKernel_apply Q hD hK.isClosed x MeasurableSet.univ]
    congr 1
    ext ω
    simp
  have hae_fin : ∀ᵐ ω ∂Q x, lastExitTime D K ω < ⊤ :=
    ae_lastExitTime_lt_top hQ hD hG hK x
  have hmeas_set : Q x {ω | 0 < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤} =
      Q x {ω | 0 < lastExitTime D K ω} := by
    refine measure_congr ?_
    filter_upwards [hae_fin] with ω hω
    simp [hω]
  have hpos : Q x {ω | 0 < lastExitTime D K ω} =
      Q x {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) K ω <
        domainExitTime D ω} := by
    congr 1
    ext ω
    exact lastExitTime_pos_iff D K ω
  rw [← huniv, hqk, hmeas_set, hpos]

end ChargeIdentity

/-- [kallenberg2021], the display in the proof of Theorem 34.14: `P_x {τ_K < ζ_D} = G^D μ_K^D(x)`
for `x ∈ D`: the Green potential of the equilibrium measure is the probability of hitting `K` before
leaving `D`. The boundary of `K` need not be regular. -/
theorem greenPotential_equilibriumMeasure (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    greenPotential Q D (equilibriumMeasure Q D K) x = Q x {ω | hittingPos (fun t ω ↦ ω.1 t) K ω < domainExitTime D ω} := by
  exact ChargeIdentity.greenPotential_eq_hitting_of_quittingKernel_eq hQ hD hG hK
    (isEquilibriumMeasure_equilibriumMeasure hQ hD hG hK hKD).quittingKernel_eq hx

/-- [kallenberg2021], Theorem 34.14 (i), and check of `equilibriumMeasure`: `μ_K^D` is the only
measure `μ` on `D` with `L_K^D(x, dy) = g^D(x, y) μ(dy)` for every `x ∈ D`. Here `μ` is not assumed
finite, nor carried by `K`. -/
theorem eq_equilibriumMeasure_of_quittingKernel_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ D) {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ Dᶜ = 0)
    (h : ∀ x ∈ D, quittingKernel Q D K x = μ.withDensity (greenFunction Q D x)) : μ = equilibriumMeasure Q D K := by
  have hμ₀ : IsEquilibriumMeasure Q D K (equilibriumMeasure Q D K) :=
    isEquilibriumMeasure_equilibriumMeasure hQ hD hG hK hKD
  have hμ₀D : (equilibriumMeasure Q D K) Dᶜ = 0 := by
    have hsub : Dᶜ ⊆ (frontier K)ᶜ := by
      intro y hy
      simp only [Set.mem_compl_iff] at hy ⊢
      intro hfront
      exact hy (hKD (hK.isClosed.frontier_subset hfront))
    refine le_antisymm ?_ zero_le
    calc
      (equilibriumMeasure Q D K) Dᶜ ≤ (equilibriumMeasure Q D K) (frontier K)ᶜ :=
        measure_mono hsub
      _ = 0 := hμ₀.measure_compl_frontier
  have hpot : ∀ x ∈ D,
      greenPotential Q D μ x = greenPotential Q D (equilibriumMeasure Q D K) x := by
    intro x hx
    rw [ChargeIdentity.greenPotential_eq_hitting_of_quittingKernel_eq hQ hD hG hK h hx,
      ChargeIdentity.greenPotential_eq_hitting_of_quittingKernel_eq hQ hD hG hK hμ₀.quittingKernel_eq hx]
  have heq : ∀ᵐ x ∂volume.restrict D,
      greenPotential Q D μ x = greenPotential Q D (equilibriumMeasure Q D K) x := by
    rw [ae_restrict_iff' hD.measurableSet]
    exact ae_of_all _ fun x hx => hpot x hx
  have hfin : ∀ᵐ x ∂volume.restrict D, greenPotential Q D μ x < ⊤ := by
    rw [ae_restrict_iff' hD.measurableSet]
    refine ae_of_all _ fun x hx => ?_
    rw [ChargeIdentity.greenPotential_eq_hitting_of_quittingKernel_eq hQ hD hG hK h hx]
    have hprob : IsProbabilityMeasure (Q x) :=
      (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
    refine lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ?_
    rw [hprob.measure_univ]
    exact ENNReal.one_lt_top
  exact eq_of_greenPotential_ae_eq hQ hD hμ hμ₀D heq hfin

end Kallenberg.Internal.PotentialTheory
