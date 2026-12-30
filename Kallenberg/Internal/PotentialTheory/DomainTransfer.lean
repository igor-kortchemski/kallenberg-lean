/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Internal.PotentialTheory.ExtendedLaw
import Kallenberg.Internal.PotentialTheory.UnitPotential
import Kallenberg.Internal.PotentialTheory.Sweep
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Kallenberg.Internal.PotentialTheory.GreenSymmetry
import Kallenberg.Internal.PotentialTheory.RegularUnions
-- `import all` for the private `isGreenian_of_subset`
import all Kallenberg.Internal.PotentialTheory.MeanCount
import Kallenberg.Internal.PotentialTheory.NeighborhoodCharge
import Kallenberg.Internal.PotentialTheory.ExcursionBind
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-! # Auxiliary results: Both equilibrium transfers

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DomainDependence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D D' : Set (EuclideanSpace ℝ (Fin d))}

/-- The quitting identity for equilibrium measures under a domain inclusion. -/
private lemma equilibriumMeasure_eq_bind_extendedQuittingKernel (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hD' : IsOpen D') (hG : IsGreenian Q D') (hDD' : D ⊆ D') {K K' : Set (EuclideanSpace ℝ (Fin d))}
    (hK : K ∈ regularCompacts Q D) (hK' : K' ∈ regularCompacts Q D') (hKK' : K ⊆ K') :
    equilibriumMeasure Q D K = (equilibriumMeasure Q D' K').bind (extendedQuittingKernel Q D D' K) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let m : Measure E := equilibriumMeasure Q D K
  let ρ : Measure E := equilibriumMeasure Q D' K'
  have hKcomp : IsCompact K := hK.1
  have hKD : K ⊆ D := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hK.2).1
  have hK'D' : K' ⊆ D' := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD' hK'.2).1
  have hGD : IsGreenian Q D := MeanCount.isGreenian_of_subset hDD' hG
  have hm_supp : m Kᶜ = 0 :=
    (greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD hGD hK).1
  have hmK'c : m K'ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hKK') hm_supp
  have hρ_supp : ρ K'ᶜ = 0 :=
    (greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD' hG hK').1
  have hρ_pot : ∀ y ∈ K', greenPotential Q D' ρ y = 1 :=
    (greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD' hG hK').2.1
  have hρD' : ρ D'ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hK'D') hρ_supp
  refine Measure.ext fun A hA => ?_
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  -- Replace the quitting kernel at `ρ`-a.e. start by the density formula.
  have h1 : ∀ᵐ x ∂ρ, extendedQuittingKernel Q D D' K x A = ∫⁻ y in A, greenFunction Q D' x y ∂m := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρD'] with x hx
    have hxD' : x ∈ D' := by simpa using hx
    rw [extendedQuittingKernel_eq_withDensity hQ hD hD' hG hDD' hKcomp hKD hxD',
      withDensity_apply _ hA]
  -- Introduce indicators and swap the integrals.
  let g : E → E → ℝ≥0∞ := fun x y => A.indicator (fun y => greenFunction Q D' x y) y
  have hmeasg : Measurable (Function.uncurry g) := by
    have hEq : Function.uncurry g =
        Set.indicator (Set.univ ×ˢ A)
          (fun p : E × E => greenFunction Q D' p.1 p.2) := by
      funext p
      rcases p with ⟨x, y⟩
      by_cases hy : y ∈ A
      · have hmem : (x, y) ∈ Set.univ ×ˢ A := ⟨Set.mem_univ x, hy⟩
        rw [Set.indicator_of_mem hmem]
        show g x y = greenFunction Q D' x y
        rw [show g x y = A.indicator (fun y => greenFunction Q D' x y) y from rfl,
          Set.indicator_of_mem hy]
      · have hmem : (x, y) ∉ Set.univ ×ˢ A := fun h => hy h.2
        rw [Set.indicator_of_notMem hmem]
        show g x y = 0
        rw [show g x y = A.indicator (fun y => greenFunction Q D' x y) y from rfl,
          Set.indicator_of_notMem hy]
    rw [hEq]
    exact (measurable_greenFunction hQ hD').indicator (MeasurableSet.univ.prod hA)
  have hL : ∫⁻ x, ∫⁻ y in A, greenFunction Q D' x y ∂m ∂ρ =
      ∫⁻ x, ∫⁻ y, g x y ∂m ∂ρ :=
    lintegral_congr fun x => (lintegral_indicator hA (fun y => greenFunction Q D' x y)).symm
  have hswap : ∫⁻ x, ∫⁻ y, g x y ∂m ∂ρ = ∫⁻ y, ∫⁻ x, g x y ∂ρ ∂m :=
    lintegral_lintegral_swap (μ := ρ) (ν := m) hmeasg.aemeasurable
  have hinner : ∀ y, ∫⁻ x, g x y ∂ρ =
      A.indicator (fun y => ∫⁻ x, greenFunction Q D' x y ∂ρ) y := by
    intro y
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      exact lintegral_congr fun x => by
        simp only [g]
        rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hzero : ∀ x, g x y = 0 := fun x => by
        simp only [g]
        rw [Set.indicator_of_notMem hy]
      simp only [hzero, lintegral_zero]
  have hR : ∫⁻ y, ∫⁻ x, g x y ∂ρ ∂m =
      ∫⁻ y, A.indicator (fun y => ∫⁻ x, greenFunction Q D' x y ∂ρ) y ∂m :=
    lintegral_congr hinner
  have hpot : ∫⁻ y, A.indicator (fun y => ∫⁻ x, greenFunction Q D' x y ∂ρ) y ∂m = m A := by
    have hpt : ∀ᵐ y ∂m, A.indicator (fun y => ∫⁻ x, greenFunction Q D' x y ∂ρ) y =
        A.indicator (fun _ => (1 : ℝ≥0∞)) y := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hmK'c] with y hyK'
      have hyK' : y ∈ K' := by simpa using hyK'
      have hval : (∫⁻ x, greenFunction Q D' x y ∂ρ) = 1 := by
        calc ∫⁻ x, greenFunction Q D' x y ∂ρ
            = ∫⁻ x, greenFunction Q D' y x ∂ρ :=
              lintegral_congr fun x => greenFunction_comm hQ hD' x y
          _ = greenPotential Q D' ρ y := rfl
          _ = 1 := hρ_pot y hyK'
      by_cases hyA : y ∈ A
      · rw [Set.indicator_of_mem hyA, Set.indicator_of_mem hyA]
        exact hval
      · rw [Set.indicator_of_notMem hyA, Set.indicator_of_notMem hyA]
    rw [lintegral_congr_ae hpt, lintegral_indicator hA]
    simp
  have hchain : ∫⁻ x, extendedQuittingKernel Q D D' K x A ∂ρ = m A := by
    calc ∫⁻ x, extendedQuittingKernel Q D D' K x A ∂ρ
        = ∫⁻ x, ∫⁻ y in A, greenFunction Q D' x y ∂m ∂ρ := lintegral_congr_ae h1
      _ = ∫⁻ x, ∫⁻ y, g x y ∂m ∂ρ := hL
      _ = ∫⁻ y, ∫⁻ x, g x y ∂ρ ∂m := hswap
      _ = ∫⁻ y, A.indicator (fun y => ∫⁻ x, greenFunction Q D' x y ∂ρ) y ∂m := hR
      _ = m A := hpot
  exact hchain.symm

/-- The hitting identity for equilibrium measures under a domain inclusion. -/
private lemma equilibriumMeasure_eq_bind_extendedHittingKernel (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hD' : IsOpen D') (hG : IsGreenian Q D') (hDD' : D ⊆ D') {K K' : Set (EuclideanSpace ℝ (Fin d))}
    (hK : K ∈ regularCompacts Q D) (hK' : K' ∈ regularCompacts Q D') (hKK' : K ⊆ K') :
    equilibriumMeasure Q D K = (equilibriumMeasure Q D' K').bind (extendedHittingKernel Q D D' K) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let m : Measure E := equilibriumMeasure Q D K
  let ρ : Measure E := equilibriumMeasure Q D' K'
  have hKcomp : IsCompact K := hK.1
  have hKD : K ⊆ D := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hK.2).1
  have hK'D' : K' ⊆ D' := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD' hK'.2).1
  have hGD : IsGreenian Q D := MeanCount.isGreenian_of_subset hDD' hG
  obtain ⟨ε, hε, hεD⟩ := hKcomp.exists_cthickening_subset_open hD hKD
  let F : Set E := Metric.cthickening (ε / 2) K
  have hFcomp : IsCompact F := hKcomp.cthickening (r := ε / 2)
  have hFsub : F ⊆ D := (Metric.cthickening_mono (by linarith) K).trans hεD
  have hKF : K ⊆ interior F := by
    refine (Metric.self_subset_thickening (by linarith : (0 : ℝ) < ε / 2) K).trans ?_
    exact Metric.thickening_subset_interior_cthickening (ε / 2) K
  let η : Measure E := ρ.bind (extendedHittingKernel Q D D' F)
  let H : Kernel E E :=
    hittingKernel Q (fun t (ω : ContinuousPath E) ↦ ω.1 t) (domainExitTime D) K
  have hρ_supp : ρ K'ᶜ = 0 :=
    (greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD' hG hK').1
  have hρ_pot : ∀ y ∈ K', greenPotential Q D' ρ y = 1 :=
    (greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD' hG hK').2.1
  have hρD' : ρ D'ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hK'D') hρ_supp
  have hηD : η Dᶜ = 0 := by
    rw [Measure.bind_apply hD.measurableSet.compl (Kernel.aemeasurable _)]
    have hzero : ∀ x, (extendedHittingKernel Q D D' F) x Dᶜ = 0 := fun x =>
      le_antisymm
        ((measure_mono (Set.compl_subset_compl.mpr hFsub)).trans_eq
          (MeanCount.support hQ hD hD' hDD' hFcomp hFsub x)) zero_le
    simp only [hzero, lintegral_zero]
  have hηpot : ∀ y ∈ K, greenPotential Q D η y = 1 := by
    intro y hyK
    have hyint : y ∈ interior F := hKF hyK
    have hfmeas : Measurable fun z : E => greenFunction Q D y z :=
      (measurable_greenFunction hQ hD).comp (measurable_const.prodMk measurable_id)
    have hstep1 : greenPotential Q D η y =
        ∫⁻ x, ∫⁻ z, greenFunction Q D y z ∂(extendedHittingKernel Q D D' F x) ∂ρ := by
      rw [greenPotential]
      change ∫⁻ z, greenFunction Q D y z ∂(ρ.bind (extendedHittingKernel Q D D' F)) = _
      exact Measure.lintegral_bind (Kernel.aemeasurable _) hfmeas.aemeasurable
    have hinner : ∀ᵐ x ∂ρ,
        (∫⁻ z, greenFunction Q D y z ∂(extendedHittingKernel Q D D' F x)) =
          greenFunction Q D' x y := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρD'] with x hx
      have hxD' : x ∈ D' := by simpa using hx
      exact NeighborhoodCharge.potential hQ hD hD' hDD' hG hFcomp hFsub hxD' hyint
    have hpot_eq : greenPotential Q D η y = greenPotential Q D' ρ y := by
      rw [hstep1]
      calc ∫⁻ x, ∫⁻ z, greenFunction Q D y z ∂(extendedHittingKernel Q D D' F x) ∂ρ
          = ∫⁻ x, greenFunction Q D' x y ∂ρ := lintegral_congr_ae hinner
        _ = ∫⁻ x, greenFunction Q D' y x ∂ρ :=
            lintegral_congr fun x => greenFunction_comm hQ hD' x y
        _ = greenPotential Q D' ρ y := rfl
    exact hpot_eq.trans (hρ_pot y (hKK' hyK))
  have hηfin : ∀ y ∈ K, greenPotential Q D η y < ⊤ := fun y hyK => by
    rw [hηpot y hyK]
    exact ENNReal.one_lt_top
  have hsw := greenPotential_bind_hittingKernel_and_unique hQ hD hK.2 hηD hηfin
  have hm_supp : m Kᶜ = 0 :=
    (greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD hGD hK).1
  have hm_pot : ∀ y ∈ K, greenPotential Q D m y = 1 :=
    (greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD hGD hK).2.1
  have hm_eq : m = η.bind H :=
    hsw.2.2 m hm_supp fun y hyK => (hηpot y hyK).trans (hm_pot y hyK).symm
  have hbind_eq : ρ.bind (extendedHittingKernel Q D D' K) = η.bind H := by
    refine Measure.ext fun A hA => ?_
    have hL : (ρ.bind (extendedHittingKernel Q D D' K)) A =
        ∫⁻ x, ∫⁻ y, H y A ∂(extendedHittingKernel Q D D' F x) ∂ρ := by
      rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
      calc ∫⁻ x, (extendedHittingKernel Q D D' K) x A ∂ρ
          = ∫⁻ x, (((extendedHittingKernel Q D D' F) x).bind H) A ∂ρ := by
            refine lintegral_congr fun x => ?_
            rw [(ExcursionBind.factor hQ hD hD' hDD' hFcomp hFsub hKcomp hKD hKF x).1]
        _ = ∫⁻ x, ∫⁻ y, H y A ∂(extendedHittingKernel Q D D' F x) ∂ρ := by
            refine lintegral_congr fun x => ?_
            exact Measure.bind_apply hA (Kernel.aemeasurable H)
    have hR : (η.bind H) A =
        ∫⁻ x, ∫⁻ y, H y A ∂(extendedHittingKernel Q D D' F x) ∂ρ := by
      rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
      change ∫⁻ y, H y A ∂(ρ.bind (extendedHittingKernel Q D D' F)) =
        ∫⁻ x, ∫⁻ y, H y A ∂(extendedHittingKernel Q D D' F x) ∂ρ
      exact Measure.lintegral_bind (Kernel.aemeasurable _) (Kernel.measurable_coe H hA).aemeasurable
    exact hL.trans hR.symm
  exact hm_eq.trans hbind_eq.symm

/-- [kallenberg2021], Theorem 34.19: let `D ⊆ D'` be open sets, `D'` Greenian, and let `K ⊆ K'` be
compact sets with regular boundary, `K ⊆ D` and `K' ⊆ D'`. Then
`μ_K^D = μ_{K'}^{D'} H_K^{D,D'} = μ_{K'}^{D'} L_K^{D,D'}`. That `D` is Greenian follows from the
hypotheses. -/
theorem equilibriumMeasure_eq_bind_extendedHittingKernel_and_eq_bind_extendedQuittingKernel (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hD' : IsOpen D') (hG : IsGreenian Q D') (hDD' : D ⊆ D') {K K' : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D)
    (hK' : K' ∈ regularCompacts Q D') (hKK' : K ⊆ K') :
    equilibriumMeasure Q D K = (equilibriumMeasure Q D' K').bind (extendedHittingKernel Q D D' K) ∧
      equilibriumMeasure Q D K = (equilibriumMeasure Q D' K').bind (extendedQuittingKernel Q D D' K) := by
  exact ⟨equilibriumMeasure_eq_bind_extendedHittingKernel hQ hD hD' hG hDD' hK hK' hKK',
    equilibriumMeasure_eq_bind_extendedQuittingKernel hQ hD hD' hG hDD' hK hK' hKK'⟩

end Kallenberg.Internal.PotentialTheory
