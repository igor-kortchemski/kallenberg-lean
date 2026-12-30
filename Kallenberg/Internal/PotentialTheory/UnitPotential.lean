/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Internal.PotentialTheory.EquilibriumLaw
import Kallenberg.Internal.PotentialTheory.ChargeIdentity
import Kallenberg.Internal.PotentialTheory.Sweep
import Kallenberg.Internal.PotentialTheory.TraceHit
import Kallenberg.Internal.PotentialTheory.RegularUnions
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws

/-! # Auxiliary results: Regular conductor characterization

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.EquilibriumMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Theorem 34.14 (iii): if moreover `K` has a regular boundary, then `μ_K^D` is
the only measure `μ` on `K` with `G^D μ = 1` on `K`, among all the measures on `K`. -/
theorem greenPotential_equilibriumMeasure_eq_one_and_unique (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D) :
    equilibriumMeasure Q D K Kᶜ = 0 ∧ (∀ x ∈ K, greenPotential Q D (equilibriumMeasure Q D K) x = 1) ∧
      ∀ μ : Measure (EuclideanSpace ℝ (Fin d)), μ Kᶜ = 0 → (∀ x ∈ K, greenPotential Q D μ x = 1) →
        μ = equilibriumMeasure Q D K := by
  have hKcomp : IsCompact K := hK.1
  have hKreg : IsRegularClosedIn Q D K := hK.2
  have hKD : K ⊆ D := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hKreg).1
  have hσfin : IsEquilibriumMeasure Q D K (equilibriumMeasure Q D K) :=
    isEquilibriumMeasure_equilibriumMeasure hQ hD hG hKcomp hKD
  have hσA : (equilibriumMeasure Q D K) Kᶜ = 0 := by
    refine le_antisymm ?_ zero_le
    calc
      (equilibriumMeasure Q D K) Kᶜ ≤ (equilibriumMeasure Q D K) (frontier K)ᶜ := by
        apply measure_mono
        intro y hy
        simp only [Set.mem_compl_iff] at hy ⊢
        intro hfront
        exact hy (hKcomp.isClosed.frontier_subset hfront)
      _ = 0 := hσfin.measure_compl_frontier
  have hpot : ∀ x ∈ K, greenPotential Q D (equilibriumMeasure Q D K) x = 1 := by
    intro x hx
    have hxD : x ∈ D := hKD hx
    rw [greenPotential_equilibriumMeasure hQ hD hG hKcomp hKD hxD]
    have hprob : IsProbabilityMeasure (Q x) :=
      (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
    have hae := TraceHit.instant hQ hD hKreg hx
    have hset : Q x {ω | hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) K ω <
        domainExitTime D ω} = Q x Set.univ := by
      apply MeasureTheory.measure_congr
      filter_upwards [hae] with ω hω
      change (hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) K ω <
        domainExitTime D ω) = True
      rw [hω.1]
      exact eq_true hω.2
    rw [hset, hprob.measure_univ]
  refine ⟨hσA, hpot, ?_⟩
  intro μ hμK hμpot
  have hμD : μ Dᶜ = 0 := by
    have hsub : Dᶜ ⊆ Kᶜ := Set.compl_subset_compl.mpr hKD
    exact le_antisymm ((measure_mono hsub).trans_eq hμK) zero_le
  have hfin : ∀ x ∈ K, greenPotential Q D μ x < ⊤ := by
    intro x hx
    rw [hμpot x hx]
    exact ENNReal.one_lt_top
  have hsw := greenPotential_bind_hittingKernel_and_unique hQ hD hKreg hμD hfin
  have hμeq : μ = μ.bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) K) :=
    hsw.2.2 μ hμK (fun _ _ => rfl)
  have hσeq : equilibriumMeasure Q D K =
      μ.bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) K) := by
    refine hsw.2.2 (equilibriumMeasure Q D K) hσA (fun x hx => ?_)
    exact (hμpot x hx).trans (hpot x hx).symm
  exact hμeq.trans hσeq.symm

end Kallenberg.Internal.PotentialTheory
