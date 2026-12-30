/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.NeighborhoodCharge
public import Kallenberg.Internal.PotentialTheory.ExcursionBind
public import Kallenberg.Internal.PotentialTheory.EquilibriumLaw
public import Kallenberg.Internal.PotentialTheory.MeanCount
-- `import all` for the private `isGreenian_of_subset`
import all Kallenberg.Internal.PotentialTheory.MeanCount
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.AE

/-! # Auxiliary results: Quitting law in the larger domain

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DomainDependence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D D' : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], the display in the proof of Theorem 34.19: for open sets `D ⊆ D'`, where `D'`
is Greenian, and a compact set `K ⊆ D`, `L_K^{D,D'}(x, dy) = g^{D'}(x, y) μ_K^D(dy)` for every
`x ∈ D'`. For `D' = D` it is Theorem 34.14 (i). -/
theorem extendedQuittingKernel_eq_withDensity (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hD' : IsOpen D') (hG : IsGreenian Q D')
    (hDD' : D ⊆ D') {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D') :
    extendedQuittingKernel Q D D' K x = (equilibriumMeasure Q D K).withDensity (greenFunction Q D' x) := by
  -- Choose a compact set `F` with `K ⊆ interior F ⊆ F ⊆ D`.
  obtain ⟨ε, hε, hεD⟩ := hK.exists_cthickening_subset_open hD hKD
  let F : Set (EuclideanSpace ℝ (Fin d)) := Metric.cthickening (ε / 2) K
  have hFcomp : IsCompact F := hK.cthickening (r := ε / 2)
  have hFsub : F ⊆ D := (Metric.cthickening_mono (by linarith) K).trans hεD
  have hKF : K ⊆ interior F := by
    refine (Metric.self_subset_thickening (by linarith : (0 : ℝ) < ε / 2) K).trans ?_
    exact Metric.thickening_subset_interior_cthickening (ε / 2) K
  -- Factor the extended quitting kernel of `K` through the extended hitting kernel `η` of `F`.
  let η : Measure (EuclideanSpace ℝ (Fin d)) := (extendedHittingKernel Q D D' F) x
  have hfactor : extendedQuittingKernel Q D D' K x = η.bind (quittingKernel Q D K) :=
    (ExcursionBind.factor hQ hD hD' hDD' hFcomp hFsub hK hKD hKF x).2
  -- `D` is Greenian, so `μ_K^D` is an equilibrium measure, and `η` is finite and carried by `D`.
  have hGD : IsGreenian Q D := MeanCount.isGreenian_of_subset hDD' hG
  have heq : IsEquilibriumMeasure Q D K (equilibriumMeasure Q D K) :=
    isEquilibriumMeasure_equilibriumMeasure hQ hD hGD hK hKD
  obtain ⟨C, hC⟩ := MeanCount.bound hQ hD hD' hDD' hG hFcomp hFsub
  have hηfin : IsFiniteMeasure η := ⟨(hC x).trans_lt ENNReal.coe_lt_top⟩
  have extendedLawFiniteMeasure : IsFiniteMeasure η := hηfin
  have hηsupp : η Fᶜ = 0 := MeanCount.support hQ hD hD' hDD' hFcomp hFsub x
  have hηDcompl : η Dᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hFsub) hηsupp
  -- The equilibrium measure is carried by `frontier K ⊆ K ⊆ interior F`.
  have hμint : (equilibriumMeasure Q D K) (interior F)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (hK.isClosed.frontier_subset.trans hKF))
      heq.measure_compl_frontier
  refine Measure.ext fun A hA => ?_
  rw [hfactor, withDensity_apply _ hA, Measure.bind_apply hA (Kernel.aemeasurable _)]
  -- Replace the inner quitting law by the equilibrium law at `η`-a.e. start.
  have h1 : (fun y : EuclideanSpace ℝ (Fin d) => quittingKernel Q D K y A) =ᵐ[η]
      fun y => ∫⁻ z in A, greenFunction Q D y z ∂(equilibriumMeasure Q D K) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hηDcompl] with y hy
    have hyD : y ∈ D := by simpa using hy
    rw [heq.quittingKernel_eq y hyD, withDensity_apply _ hA]
  -- Introduce the indicator on `A` in the second variable and swap the integrals.
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun y z => A.indicator (fun z => greenFunction Q D y z) z
  have hL : ∫⁻ y, ∫⁻ z in A, greenFunction Q D y z ∂(equilibriumMeasure Q D K) ∂η =
      ∫⁻ y, ∫⁻ z, g y z ∂(equilibriumMeasure Q D K) ∂η :=
    lintegral_congr fun y => (lintegral_indicator hA (fun z => greenFunction Q D y z)).symm
  have hmeasg : Measurable (Function.uncurry g) := by
    have hEq : Function.uncurry g =
        Set.indicator (Set.univ ×ˢ A)
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => greenFunction Q D p.1 p.2) := by
      funext p
      rcases p with ⟨y, z⟩
      by_cases hz : z ∈ A
      · have hmem : (y, z) ∈ Set.univ ×ˢ A := ⟨Set.mem_univ y, hz⟩
        rw [Set.indicator_of_mem hmem]
        show g y z = greenFunction Q D y z
        rw [show g y z = A.indicator (fun z => greenFunction Q D y z) z from rfl,
          Set.indicator_of_mem hz]
      · have hmem : (y, z) ∉ Set.univ ×ˢ A := fun h => hz h.2
        rw [Set.indicator_of_notMem hmem]
        show g y z = 0
        rw [show g y z = A.indicator (fun z => greenFunction Q D y z) z from rfl,
          Set.indicator_of_notMem hz]
    rw [hEq]
    exact (measurable_greenFunction hQ hD).indicator (MeasurableSet.univ.prod hA)
  have hswap : ∫⁻ y, ∫⁻ z, g y z ∂(equilibriumMeasure Q D K) ∂η =
      ∫⁻ z, ∫⁻ y, g y z ∂η ∂(equilibriumMeasure Q D K) :=
    lintegral_lintegral_swap (μ := η) (ν := equilibriumMeasure Q D K) hmeasg.aemeasurable
  have hinner : ∀ z, ∫⁻ y, g y z ∂η =
      A.indicator (fun z => ∫⁻ y, greenFunction Q D y z ∂η) z := by
    intro z
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      exact lintegral_congr fun y => by
        simp only [g]
        rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have hzero : ∀ y, g y z = 0 := fun y => by
        simp only [g]
        rw [Set.indicator_of_notMem hz]
      simp only [hzero, lintegral_zero]
  have hR : ∫⁻ z, ∫⁻ y, g y z ∂η ∂(equilibriumMeasure Q D K) =
      ∫⁻ z in A, ∫⁻ y, greenFunction Q D y z ∂η ∂(equilibriumMeasure Q D K) := by
    rw [← lintegral_indicator hA (fun z => ∫⁻ y, greenFunction Q D y z ∂η)]
    exact lintegral_congr hinner
  -- By symmetry of the Green function and the potential formula on `interior F`, the inner
  -- integral equals `g^{D'}(x, z)` on `interior F`, a full set for the equilibrium measure.
  have hpot_ae : (fun z => ∫⁻ y, greenFunction Q D y z ∂η) =ᵐ[equilibriumMeasure Q D K]
      fun z => greenFunction Q D' x z := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμint] with z hz
    have hzint : z ∈ interior F := by simpa using hz
    have hpot : (∫⁻ y, greenFunction Q D y z ∂η) = greenPotential Q D η z := by
      rw [greenPotential]
      exact lintegral_congr fun y => greenFunction_comm hQ hD y z
    rw [hpot]
    exact NeighborhoodCharge.potential hQ hD hD' hDD' hG hFcomp hFsub hx hzint
  calc ∫⁻ y, quittingKernel Q D K y A ∂η
      = ∫⁻ y, ∫⁻ z in A, greenFunction Q D y z ∂(equilibriumMeasure Q D K) ∂η :=
        lintegral_congr_ae h1
    _ = ∫⁻ y, ∫⁻ z, g y z ∂(equilibriumMeasure Q D K) ∂η := hL
    _ = ∫⁻ z, ∫⁻ y, g y z ∂η ∂(equilibriumMeasure Q D K) := hswap
    _ = ∫⁻ z in A, ∫⁻ y, greenFunction Q D y z ∂η ∂(equilibriumMeasure Q D K) := hR
    _ = ∫⁻ z in A, greenFunction Q D' x z ∂(equilibriumMeasure Q D K) :=
        setLIntegral_congr_fun_ae hA (by
          filter_upwards [hpot_ae] with z hz _
          exact hz)

end Kallenberg.Internal.PotentialTheory
