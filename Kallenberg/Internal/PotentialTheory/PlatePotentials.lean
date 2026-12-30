/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.BallGreen
public import Kallenberg.Internal.PotentialTheory.UnitPotential
import Kallenberg.Internal.PotentialTheory.RegularUnions
import Kallenberg.Internal.PotentialTheory.TraceHit
import Kallenberg.Internal.PotentialTheory.Sweep
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.GreenSymmetry
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Auxiliary results: Separated conductors and swept charge

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Condenser`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.PlatePotentials

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D B K : Set (EuclideanSpace ℝ (Fin d))}

/-- The equilibrium measure of `K` in `D \ B` and its hitting sweep to `B` are carried by `K` and
`B`, the sweep is finite, and both potentials are finite on `B ∪ K`, agree on `B`, and differ by
`1` on `K`. -/
theorem plates (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    (hB : IsRegularClosedIn Q D B) (hK : K ∈ regularCompacts Q D) (hBK : Disjoint B K) :
    let μ := equilibriumMeasure Q (D \ B) K
    let η := μ.bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B)
    μ Kᶜ = 0 ∧ η Bᶜ = 0 ∧ IsFiniteMeasure η ∧
    (∀ x ∈ B ∪ K, greenPotential Q D μ x < ⊤ ∧ greenPotential Q D η x < ⊤) ∧
    (∀ x ∈ B, greenPotential Q D μ x = greenPotential Q D η x) ∧
    (∀ x ∈ K, greenPotential Q D μ x = 1 + greenPotential Q D η x) := by
  classical
  let μ := equilibriumMeasure Q (D \ B) K
  let H := hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B
  let η := μ.bind H
  have hμfin : IsFiniteMeasure μ := inferInstance
  change μ Kᶜ = 0 ∧ η Bᶜ = 0 ∧ IsFiniteMeasure η ∧
    (∀ x ∈ B ∪ K, greenPotential Q D μ x < ⊤ ∧ greenPotential Q D η x < ⊤) ∧
    (∀ x ∈ B, greenPotential Q D μ x = greenPotential Q D η x) ∧
    (∀ x ∈ K, greenPotential Q D μ x = 1 + greenPotential Q D η x)
  have hDB : IsOpen (D \ B) :=
    (Kallenberg.Internal.PotentialTheory.RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB).2
  have hKD : K ⊆ D :=
    (Kallenberg.Internal.PotentialTheory.RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hK.2).1
  have hKDB : K ⊆ D \ B := by
    intro x hx
    refine ⟨hKD hx, ?_⟩
    intro hxB
    exact Set.disjoint_left.mp hBK hxB hx
  have hKreg : K ∈ regularCompacts Q (D \ B) := by
    have hKr := hK
    rw [Kallenberg.Internal.PotentialTheory.mem_regularCompacts_iff Q] at hKr
    rw [Kallenberg.Internal.PotentialTheory.mem_regularCompacts_iff Q]
    exact ⟨hKr.1, hKDB, hKr.2.2⟩
  have hG' : IsGreenian Q (D \ B) := by
    rcases hG with h3 | hfin
    · exact Or.inl h3
    refine Or.inr ?_
    intro x hx
    filter_upwards [hfin x hx.1] with ω hω
    exact lt_of_le_of_lt (Kallenberg.Internal.PotentialTheory.domainExitTime_le_of_subset Set.sdiff_subset ω) hω
  have hμdata :=
    Kallenberg.Internal.PotentialTheory.greenPotential_equilibriumMeasure_eq_one_and_unique
      hQ hDB hG' hKreg
  have hμK : μ Kᶜ = 0 := hμdata.1
  have hμD : μ Dᶜ = 0 := by
    refine le_antisymm ?_ zero_le
    exact (measure_mono (Set.compl_subset_compl.mpr hKD)).trans_eq hμK
  have hμK_ae : ∀ᵐ y ∂μ, y ∈ K := by
    rw [ae_iff]
    change μ Kᶜ = 0
    exact hμK
  have hμD_ae : ∀ᵐ y ∂μ, y ∈ D := by
    rw [ae_iff]
    change μ Dᶜ = 0
    exact hμD
  obtain ⟨C, hCcl, hCD⟩ := hB.exists_isClosed_inter_eq
  have hBmeas : MeasurableSet B := by
    rw [← hCD]
    exact hCcl.measurableSet.inter hD.measurableSet
  have hHlaw : ∀ x ∈ D, H x Bᶜ = 0 ∧ H x Set.univ ≤ 1 := by
    intro x hx
    have h := Kallenberg.Internal.PotentialTheory.TraceHit.law hQ hD hB hx
    exact ⟨h.1, h.2.1⟩
  have hηB : η Bᶜ = 0 := by
    dsimp only [η]
    rw [Measure.bind_apply hBmeas.compl (Kernel.aemeasurable H)]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hμD_ae] with x hx
    exact (hHlaw x hx).1
  have hηB_ae : ∀ᵐ y ∂η, y ∈ B := by
    rw [ae_iff]
    change η Bᶜ = 0
    exact hηB
  have hηfin : IsFiniteMeasure η := by
    constructor
    have hμuniv : μ Set.univ < ⊤ := hμfin.measure_univ_lt_top
    dsimp only [η]
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable H)]
    calc
      (∫⁻ x, H x Set.univ ∂μ) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hμD_ae] with x hx
        exact (hHlaw x hx).2
      _ = μ Set.univ := by simp
      _ < ⊤ := hμuniv
  have hηuniv : η Set.univ < ⊤ := hηfin.measure_univ_lt_top
  obtain ⟨C, hC⟩ :=
    Kallenberg.Internal.PotentialTheory.BallGreen.separated hQ hD hG hK.1 hKD hDB hKDB
  have hGμB : ∀ x ∈ B, greenPotential Q D μ x < ⊤ := by
    intro x hxB
    have hxnot : x ∉ D \ B := fun h => h.2 hxB
    calc
      greenPotential Q D μ x = ∫⁻ y, greenFunction Q D x y ∂μ := rfl
      _ ≤ ∫⁻ _, (C : ℝ≥0∞) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hμK_ae] with y hy
        exact hC x hxnot y hy
      _ = (C : ℝ≥0∞) * μ Set.univ := by rw [lintegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hμfin.measure_univ_lt_top
  have hGηK : ∀ x ∈ K, greenPotential Q D η x < ⊤ := by
    intro x hxK
    calc
      greenPotential Q D η x = ∫⁻ y, greenFunction Q D x y ∂η := rfl
      _ ≤ ∫⁻ _, (C : ℝ≥0∞) ∂η := by
        refine lintegral_mono_ae ?_
        filter_upwards [hηB_ae] with y hyB
        rw [greenFunction_comm hQ hD x y]
        exact hC y (fun h => h.2 hyB) x hxK
      _ = (C : ℝ≥0∞) * η Set.univ := by rw [lintegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hηuniv
  have hsplit : ∀ x, greenPotential Q D μ x =
      greenPotential Q (D \ B) μ x + greenPotential Q D η x := by
    intro x
    exact Kallenberg.Internal.PotentialTheory.Sweep.split hQ hD hB hμD x
  have hBeq : ∀ x ∈ B, greenPotential Q D μ x = greenPotential Q D η x := by
    intro x hxB
    have hxnot : x ∉ D \ B := fun h => h.2 hxB
    have hzero : greenPotential Q (D \ B) μ x = 0 := by
      unfold greenPotential
      calc
        (∫⁻ y, greenFunction Q (D \ B) x y ∂μ) = ∫⁻ _, 0 ∂μ := by
          refine lintegral_congr fun y => ?_
          exact Kallenberg.Internal.PotentialTheory.GreenSymmetry.greenFunction_eq_zero_of_notMem Q (D \ B) x y (Or.inl hxnot)
        _ = 0 := lintegral_zero
    have hs := hsplit x
    rw [hzero, zero_add] at hs
    exact hs
  have hKeq : ∀ x ∈ K, greenPotential Q D μ x = 1 + greenPotential Q D η x := by
    intro x hxK
    have h1 : greenPotential Q (D \ B) μ x = 1 := by
      simpa only [μ] using hμdata.2.1 x hxK
    have hs := hsplit x
    rw [h1] at hs
    exact hs
  refine ⟨hμK, hηB, hηfin, ?_, hBeq, hKeq⟩
  intro x hx
  rcases hx with hxB | hxK
  · refine ⟨hGμB x hxB, ?_⟩
    rw [← hBeq x hxB]
    exact hGμB x hxB
  · refine ⟨?_, hGηK x hxK⟩
    rw [hKeq x hxK]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hGηK x hxK⟩

end Kallenberg.Internal.PotentialTheory.PlatePotentials
