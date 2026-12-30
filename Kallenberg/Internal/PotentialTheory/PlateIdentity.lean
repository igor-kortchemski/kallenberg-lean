/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Internal.PotentialTheory.PlatePotentials
import Kallenberg.Internal.PotentialTheory.RegularUnions
import Kallenberg.Internal.PotentialTheory.Sweep
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Auxiliary results: Uniqueness by adding positive measures

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Condenser`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Corollary 34.17, uniqueness for signed measures that need not be finite: let
`α` and `β` be any two measures on `B ∪ K`, with `G^D β` finite on `B ∪ K`, `G^D α = G^D β` on `B`
and `G^D α = 1 + G^D β` on `K`. Then `α + μ H_B^D = β + μ`, where `μ = μ_K^{D \ B}`. The difference
`α - β` need not be defined as a signed measure, both masses can be infinite; where it is, it equals
`μ - μ H_B^D`. -/
theorem add_bind_hittingKernel_eq_add_equilibriumMeasure (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {B K : Set (EuclideanSpace ℝ (Fin d))} (hB : IsRegularClosedIn Q D B) (hK : K ∈ regularCompacts Q D) (hBK : Disjoint B K)
    {α β : Measure (EuclideanSpace ℝ (Fin d))} (hα : α (B ∪ K)ᶜ = 0) (hβ : β (B ∪ K)ᶜ = 0) (hfin : ∀ x ∈ B ∪ K, greenPotential Q D β x < ⊤)
    (h0 : ∀ x ∈ B, greenPotential Q D α x = greenPotential Q D β x) (h1 : ∀ x ∈ K, greenPotential Q D α x = 1 + greenPotential Q D β x) :
    α + (equilibriumMeasure Q (D \ B) K).bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B) =
      β + equilibriumMeasure Q (D \ B) K := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set E := B ∪ K
  let H := hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B
  let μ := equilibriumMeasure Q (D \ B) K
  let η := μ.bind H
  have hSreg : IsRegularClosedIn Q D S :=
    RegularUnions.union_isRegularClosedIn Q hB hK.2
  have hSD : S ⊆ D :=
    (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hSreg).1
  have hplates := PlatePotentials.plates hQ hD hG hB hK hBK
  change μ Kᶜ = 0 ∧ η Bᶜ = 0 ∧ IsFiniteMeasure η ∧
    (∀ x ∈ S, greenPotential Q D μ x < ⊤ ∧ greenPotential Q D η x < ⊤) ∧
    (∀ x ∈ B, greenPotential Q D μ x = greenPotential Q D η x) ∧
    (∀ x ∈ K, greenPotential Q D μ x = 1 + greenPotential Q D η x) at hplates
  rcases hplates with ⟨hμK, hηB, _, hpotfin, hBeq, hKeq⟩
  have hηS : η Sᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left) hηB
  have hμS : μ Sᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right) hμK
  have hαηS : (α + η) Sᶜ = 0 := by
    rw [Measure.add_apply, hα, hηS, add_zero]
  have hβμS : (β + μ) Sᶜ = 0 := by
    rw [Measure.add_apply, hβ, hμS, add_zero]
  have hβD : β Dᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hSD) hβ
  have hμD : μ Dᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (Set.subset_union_right.trans hSD)) hμK
  have hβμD : (β + μ) Dᶜ = 0 := by
    rw [Measure.add_apply, hβD, hμD, add_zero]
  have hfinβμ : ∀ x ∈ S, greenPotential Q D (β + μ) x < ⊤ := by
    intro x hx
    rw [greenPotential, lintegral_add_measure]
    exact ENNReal.add_lt_top.mpr ⟨hfin x hx, (hpotfin x hx).1⟩
  have hpot_eq : ∀ x ∈ S, greenPotential Q D (β + μ) x = greenPotential Q D (α + η) x := by
    intro x hx
    have hβμ : greenPotential Q D (β + μ) x =
        greenPotential Q D β x + greenPotential Q D μ x := by
      rw [greenPotential, lintegral_add_measure]
      rfl
    have hαη : greenPotential Q D (α + η) x =
        greenPotential Q D α x + greenPotential Q D η x := by
      rw [greenPotential, lintegral_add_measure]
      rfl
    rw [hβμ, hαη]
    rcases hx with hxB | hxK
    · rw [h0 x hxB, ← hBeq x hxB]
    · rw [h1 x hxK, hKeq x hxK]
      ac_rfl
  have hsw := greenPotential_bind_hittingKernel_and_unique (B := S) hQ hD hSreg hβμD hfinβμ
  have hβμ_eq : (β + μ) =
      (β + μ).bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) S) :=
    hsw.2.2 (β + μ) hβμS (fun _ _ => rfl)
  have hαη_eq : (α + η) =
      (β + μ).bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) S) :=
    hsw.2.2 (α + η) hαηS hpot_eq
  exact hαη_eq.trans hβμ_eq.symm

end Kallenberg.Internal.PotentialTheory
