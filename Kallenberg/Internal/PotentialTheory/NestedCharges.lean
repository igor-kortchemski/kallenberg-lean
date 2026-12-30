/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.UnitPotential
import Kallenberg.Internal.PotentialTheory.EquilibriumLaw
import Kallenberg.Internal.PotentialTheory.GreenSymmetry
import Kallenberg.Internal.PotentialTheory.Sweep
import Kallenberg.Internal.PotentialTheory.HittingKernelChecks
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Kallenberg.Internal.PotentialTheory.RegularUnions
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict

/-! # Auxiliary results: Sweeping between nested compact sets

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.GreenCapacity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The equilibrium measure of a regular compact set is the sweep of the equilibrium measure of
a larger regular compact set by the hitting kernel. -/
private lemma equilibriumMeasure_eq_bind_hittingKernel_of_subset
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K B : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D) (hB : B ∈ regularCompacts Q D)
    (hKB : K ⊆ B) :
    equilibriumMeasure Q D K =
      (equilibriumMeasure Q D B).bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) K) := by
  classical
  let μB := equilibriumMeasure Q D B
  let H := hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) K
  have hBD : B ⊆ D := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB.2).1
  have hBunit := greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD hG hB
  have hKunit := greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD hG hK
  have hμBD : μB Dᶜ = 0 := by
    refine le_antisymm ?_ zero_le
    have hsub : Dᶜ ⊆ Bᶜ := Set.compl_subset_compl.mpr hBD
    exact (measure_mono hsub).trans_eq hBunit.1
  have hfin : ∀ x ∈ K, greenPotential Q D μB x < ⊤ := by
    intro x hx
    rw [hBunit.2.1 x (hKB hx)]
    exact ENNReal.one_lt_top
  have hsw := greenPotential_bind_hittingKernel_and_unique (B := K) hQ hD hK.2 (μ := μB) hμBD hfin
  refine (hKunit.2.2 (μB.bind H) hsw.1 ?_).symm
  intro x hx
  rw [← hsw.2.1 x hx]
  exact hBunit.2.1 x (hKB hx)

/-- The equilibrium measure of a regular compact set is the image of the equilibrium measure of
a larger regular compact set by the quitting kernel. -/
private lemma equilibriumMeasure_eq_bind_quittingKernel_of_subset
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K B : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D) (hB : B ∈ regularCompacts Q D)
    (hKB : K ⊆ B) :
    equilibriumMeasure Q D K =
      (equilibriumMeasure Q D B).bind (quittingKernel Q D K) := by
  classical
  let μK := equilibriumMeasure Q D K
  let μB := equilibriumMeasure Q D B
  let L := quittingKernel Q D K
  have hKD : K ⊆ D := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hK.2).1
  have hBD : B ⊆ D := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB.2).1
  have hKunit := greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD hG hK
  have hBunit := greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD hG hB
  have hKae : ∀ᵐ y ∂μK, y ∈ K := by
    rw [ae_iff]
    exact hKunit.1
  have hBae : ∀ᵐ x ∂μB, x ∈ B := by
    rw [ae_iff]
    exact hBunit.1
  have hBaeD : ∀ᵐ x ∂μB, x ∈ D := hBae.mono fun x hx => hBD hx
  have hσK : IsEquilibriumMeasure Q D K μK :=
    isEquilibriumMeasure_equilibriumMeasure hQ hD hG hK.1 hKD
  have hf_meas : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      greenFunction Q D p.1 p.2 := measurable_greenFunction hQ hD
  have hinner_ae : ∀ᵐ y ∂μK, (∫⁻ x in B, greenFunction Q D x y ∂μB) = 1 := by
    filter_upwards [hKae] with y hy
    calc
      (∫⁻ x in B, greenFunction Q D x y ∂μB)
          = ∫⁻ x, greenFunction Q D x y ∂μB := by
              rw [Measure.restrict_eq_self_of_ae_mem hBae]
      _ = ∫⁻ x, greenFunction Q D y x ∂μB := by
              refine lintegral_congr fun x => ?_
              exact greenFunction_comm hQ hD x y
      _ = greenPotential Q D μB y := rfl
      _ = 1 := hBunit.2.1 y (hKB hy)
  apply Measure.ext
  intro A hA
  have hLin : ∀ᵐ x ∂μB, L x A = ∫⁻ y in A, greenFunction Q D x y ∂μK := by
    filter_upwards [hBaeD] with x hx
    rw [hσK.quittingKernel_eq x hx, withDensity_apply _ hA]
  have hae_inner : ∀ᵐ y ∂(μK.restrict A), (∫⁻ x in B, greenFunction Q D x y ∂μB) = 1 :=
    ae_restrict_of_ae hinner_ae
  have hswap := (lintegral_lintegral_swap (μ := μB.restrict B) (ν := μK.restrict A)
      (f := fun x y : EuclideanSpace ℝ (Fin d) => greenFunction Q D x y) hf_meas.aemeasurable).symm
  calc
    μK A = ∫⁻ y in A, 1 ∂μK := (setLIntegral_one A).symm
    _ = ∫⁻ y in A, (∫⁻ x in B, greenFunction Q D x y ∂μB) ∂μK := by
          exact (lintegral_congr_ae hae_inner).symm
    _ = ∫⁻ x in B, ∫⁻ y in A, greenFunction Q D x y ∂μK ∂μB := hswap
    _ = ∫⁻ x, ∫⁻ y in A, greenFunction Q D x y ∂μK ∂μB := by
          rw [Measure.restrict_eq_self_of_ae_mem hBae]
    _ = ∫⁻ x, L x A ∂μB := by
          exact (lintegral_congr_ae hLin).symm
    _ = (μB.bind L) A := (Measure.bind_apply hA (Kernel.aemeasurable L)).symm

/-- [kallenberg2021], Proposition 34.15 (i): for compact sets `K ⊆ B` in a Greenian open set `D`,
both with regular boundary, `μ_K^D = μ_B^D H_K^D = μ_B^D L_K^D`. -/
theorem equilibriumMeasure_eq_bind_hittingKernel_and_eq_bind_quittingKernel (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K B : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D) (hB : B ∈ regularCompacts Q D) (hKB : K ⊆ B) :
    equilibriumMeasure Q D K = (equilibriumMeasure Q D B).bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) K) ∧
      equilibriumMeasure Q D K = (equilibriumMeasure Q D B).bind (quittingKernel Q D K) := by
  exact ⟨equilibriumMeasure_eq_bind_hittingKernel_of_subset hQ hD hG hK hB hKB,
    equilibriumMeasure_eq_bind_quittingKernel_of_subset hQ hD hG hK hB hKB⟩

/-- [kallenberg2021], Proposition 34.15 (ii): under the same hypotheses,
`C_K^D = ∫_B P_x {τ_K < ζ_D} μ_B^D(dx)`. -/
theorem greenCapacity_eq_lintegral (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) {K B : Set (EuclideanSpace ℝ (Fin d))}
    (hK : K ∈ regularCompacts Q D) (hB : B ∈ regularCompacts Q D) (hKB : K ⊆ B) :
    greenCapacity Q D K =
      ∫⁻ x in B, Q x {ω | hittingPos (fun t ω ↦ ω.1 t) K ω < domainExitTime D ω} ∂equilibriumMeasure Q D B := by
  classical
  let μK := equilibriumMeasure Q D K
  let μB := equilibriumMeasure Q D B
  let H := hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) K
  have hhit : μK = μB.bind H := equilibriumMeasure_eq_bind_hittingKernel_of_subset hQ hD hG hK hB hKB
  have hKD : K ⊆ D := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hK.2).1
  have hKcl : IsClosed K := hK.1.isClosed
  have hBunit := greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD hG hB
  have hBae : ∀ᵐ x ∂μB, x ∈ B := by
    rw [ae_iff]
    exact hBunit.1
  have hH_univ : ∀ x : EuclideanSpace ℝ (Fin d),
      H x Set.univ = Q x {ω | hittingPos (fun t ω ↦ ω.1 t) K ω < domainExitTime D ω} := by
    intro x
    have hmeas := measurableSet_hittingPos_lt_domainExitTime_and_measurable_eval hD hKcl
    have hKD_inter : K ∩ D = K := Set.inter_eq_left.mpr hKD
    have hmeasK := hmeas.1
    have hXK := hmeas.2
    rw [hKD_inter] at hmeasK hXK
    rw [hittingKernel_apply_of_measurable Q hmeasK hXK x]
    rw [Measure.map_apply hXK MeasurableSet.univ]
    simp
  calc
    greenCapacity Q D K = μK Set.univ := rfl
    _ = (μB.bind H) Set.univ := by rw [hhit]
    _ = ∫⁻ x, H x Set.univ ∂μB := Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable H)
    _ = ∫⁻ x, Q x {ω | hittingPos (fun t ω ↦ ω.1 t) K ω < domainExitTime D ω} ∂μB := by
          refine lintegral_congr fun x => ?_
          exact hH_univ x
    _ = ∫⁻ x in B, Q x {ω | hittingPos (fun t ω ↦ ω.1 t) K ω < domainExitTime D ω} ∂μB := by
          rw [Measure.restrict_eq_self_of_ae_mem hBae]

end Kallenberg.Internal.PotentialTheory
