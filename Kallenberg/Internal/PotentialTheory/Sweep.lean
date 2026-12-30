/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.GreenSplit
public import Kallenberg.Internal.PotentialTheory.PotentialIdentity

import Kallenberg.Internal.PotentialTheory.GreenSymmetry
import Kallenberg.Internal.PotentialTheory.TraceHit
import Kallenberg.Internal.PotentialTheory.PotentialMass
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Kallenberg.Internal.PotentialTheory.RegularUnions
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Connected.Basic

/-! # Auxiliary results: Existence and uniqueness of sweeping

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Sweeping`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- The Green potential of `μ` splits along the hitting decomposition: the potential in `D` is the
sum of the potential of `μ` in `D \ B` and the potential of the swept measure `μ H_B^D`. -/
theorem Sweep.split {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D B : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hB : IsRegularClosedIn Q D B)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hm : μ Dᶜ = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    greenPotential Q D μ x = greenPotential Q (D \ B) μ x +
      greenPotential Q D
        (μ.bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B)) x := by
  classical
  let K : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B
  obtain ⟨C, hCcl, hCD⟩ := hB.exists_isClosed_inter_eq
  have hBmeas : MeasurableSet B := by
    rw [← hCD]
    exact hCcl.measurableSet.inter hD.measurableSet
  have hU : IsOpen (D \ B) :=
    (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB).2
  have hμD : ∀ᵐ z ∂μ, z ∈ D := by
    rw [ae_iff]
    change μ Dᶜ = 0
    exact hm
  have hmeas_left : Measurable fun z : EuclideanSpace ℝ (Fin d) =>
      greenFunction Q (D \ B) z x :=
    (measurable_greenFunction hQ hU).comp (measurable_id.prodMk measurable_const)
  have hinner : ∀ z ∈ D,
      (∫⁻ w in B, greenFunction Q D w x ∂K z) =
        ∫⁻ w, greenFunction Q D x w ∂K z := by
    intro z hz
    have hsupp : K z Bᶜ = 0 := (TraceHit.law hQ hD hB hz).1
    calc
      (∫⁻ w in B, greenFunction Q D w x ∂K z)
          = ∫⁻ w, B.indicator (fun w => greenFunction Q D w x) w ∂K z := by
            rw [lintegral_indicator hBmeas]
      _ = ∫⁻ w, greenFunction Q D w x ∂K z := by
            refine lintegral_congr_ae ?_
            filter_upwards [show ∀ᵐ w ∂K z, w ∈ B from by
              rw [ae_iff]
              exact hsupp] with w hw
            rw [Set.indicator_of_mem hw]
      _ = ∫⁻ w, greenFunction Q D x w ∂K z := by
            refine lintegral_congr fun w => ?_
            exact greenFunction_comm hQ hD w x
  have htarget_meas : Measurable fun w : EuclideanSpace ℝ (Fin d) =>
      greenFunction Q D x w :=
    (measurable_greenFunction hQ hD).comp (measurable_const.prodMk measurable_id)
  have hbind :
      (∫⁻ w, greenFunction Q D x w ∂(μ.bind K)) =
        ∫⁻ z, ∫⁻ w, greenFunction Q D x w ∂K z ∂μ :=
    Measure.lintegral_bind (Kernel.aemeasurable K) htarget_meas.aemeasurable
  calc
    greenPotential Q D μ x
        = ∫⁻ z, greenFunction Q D x z ∂μ := rfl
    _ = ∫⁻ z, greenFunction Q D z x ∂μ := by
          refine lintegral_congr fun z => ?_
          exact greenFunction_comm hQ hD x z
    _ = ∫⁻ z in D, greenFunction Q D z x ∂μ := by
          rw [Measure.restrict_eq_self_of_ae_mem hμD]
    _ = ∫⁻ z in D,
          (greenFunction Q (D \ B) z x +
            ∫⁻ w in B, greenFunction Q D w x ∂K z) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
          exact greenFunction_eq_add_lintegral_hittingKernel hQ hD hB hz x
    _ = (∫⁻ z in D, greenFunction Q (D \ B) z x ∂μ) +
          (∫⁻ z in D, ∫⁻ w in B, greenFunction Q D w x ∂K z ∂μ) := by
          rw [lintegral_add_left hmeas_left]
    _ = greenPotential Q (D \ B) μ x +
          (∫⁻ z in D, ∫⁻ w, greenFunction Q D x w ∂K z ∂μ) := by
          congr 1
          · calc
              (∫⁻ z in D, greenFunction Q (D \ B) z x ∂μ)
                  = ∫⁻ z, greenFunction Q (D \ B) z x ∂μ := by
                    rw [Measure.restrict_eq_self_of_ae_mem hμD]
              _ = ∫⁻ z, greenFunction Q (D \ B) x z ∂μ := by
                    refine lintegral_congr fun z => ?_
                    exact greenFunction_comm hQ hU z x
              _ = greenPotential Q (D \ B) μ x := rfl
          · refine setLIntegral_congr_fun hD.measurableSet ?_
            intro z hz
            exact hinner z hz
    _ = greenPotential Q (D \ B) μ x + greenPotential Q D (μ.bind K) x := by
          rw [Measure.restrict_eq_self_of_ae_mem hμD, ← hbind]
          rfl

namespace Sweep

/-- A measure on `B` with finite potential on `B`, equal to the potential of `μ` there, is
σ-finite and has finite potential Lebesgue-almost everywhere on `D`. -/
private lemma candidate_sigma_and_finite {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D B : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hB : IsRegularClosedIn Q D B)
    {μ ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∀ x ∈ B, greenPotential Q D μ x < ⊤) (hρsupp : ρ Bᶜ = 0)
    (hval : ∀ x ∈ B, greenPotential Q D μ x = greenPotential Q D ρ x) :
    SigmaFinite ρ ∧ ∀ᵐ x ∂volume.restrict D, greenPotential Q D ρ x < ⊤ := by
  have hBD : B ⊆ D := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB).1
  have hρB : ∀ᵐ y ∂ρ, y ∈ B := by
    rw [ae_iff]
    exact hρsupp
  have hρfinB : ∀ y ∈ B, greenPotential Q D ρ y < ⊤ := by
    intro y hy
    rw [← hval y hy]
    exact hfin y hy
  have hfin_ae : ∀ᵐ y ∂ρ, greenPotential Q D ρ y < ⊤ := by
    filter_upwards [hρB] with y hy
    exact hρfinB y hy
  have hw : ∀ᵐ y ∂ρ, ∃ x ∈ D, greenPotential Q D ρ x < ⊤ ∧
      y ∈ connectedComponentIn D x := by
    filter_upwards [hρB] with y hy
    have hyD : y ∈ D := hBD hy
    exact ⟨y, hyD, hρfinB y hy, mem_connectedComponentIn hyD⟩
  have : SigmaFinite ρ := PotentialMass.sigma hQ hD hw
  exact ⟨inferInstance, PotentialMass.propagate hQ hD hfin_ae⟩

/-- On `D`, the Green potential of a measure carried by `B` with the prescribed values on `B`
is the hitting integral of those values. -/
private lemma candidate_potential_eq {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D B : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hB : IsRegularClosedIn Q D B)
    {μ ρ : Measure (EuclideanSpace ℝ (Fin d))} (hρsupp : ρ Bᶜ = 0)
    (hval : ∀ z ∈ B, greenPotential Q D μ z = greenPotential Q D ρ z)
    [SigmaFinite ρ] {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    greenPotential Q D ρ x =
      ∫⁻ z in B, greenPotential Q D μ z ∂
        hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B x := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let K : Kernel E E := hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B
  obtain ⟨C, hCcl, hCD⟩ := hB.exists_isClosed_inter_eq
  have hBmeas : MeasurableSet B := by
    rw [← hCD]
    exact hCcl.measurableSet.inter hD.measurableSet
  have hU : IsOpen (D \ B) :=
    (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB).2
  have hU_meas : Measurable fun y : E => greenFunction Q (D \ B) x y :=
    (measurable_greenFunction hQ hU).comp (measurable_const.prodMk measurable_id)
  have hzero : (∫⁻ y, greenFunction Q (D \ B) x y ∂ρ) = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [show ∀ᵐ y ∂ρ, y ∈ B from by
      rw [ae_iff]
      exact hρsupp] with y hy
    exact GreenSymmetry.greenFunction_eq_zero_of_notMem Q (D \ B) x y (Or.inr (fun h => h.2 hy))
  let f : E → E → ℝ≥0∞ := fun z y => B.indicator (fun w => greenFunction Q D w y) z
  have hf_meas : Measurable (Function.uncurry f) := by
    have hEq : Function.uncurry f =
        (B ×ˢ (Set.univ : Set E)).indicator
          (fun p : E × E => greenFunction Q D p.1 p.2) := by
      ext p
      change (B.indicator (fun w => greenFunction Q D w p.2) p.1) =
        (B ×ˢ (Set.univ : Set E)).indicator
          (fun q : E × E => greenFunction Q D q.1 q.2) p
      by_cases hp : p.1 ∈ B <;> simp [Set.indicator, hp, Set.mem_prod]
    rw [hEq]
    exact (measurable_greenFunction hQ hD).indicator (hBmeas.prod MeasurableSet.univ)
  have hKmass : (K x) Set.univ ≤ 1 := (TraceHit.law hQ hD hB hx).2.1
  have : IsFiniteMeasure (K x) := ⟨hKmass.trans_lt ENNReal.one_lt_top⟩
  have hinner_z : ∀ z : E,
      (∫⁻ y, f z y ∂ρ) = if z ∈ B then greenPotential Q D ρ z else 0 := by
    intro z
    by_cases hz : z ∈ B
    · have hzfun : (fun y : E => f z y) = fun y => greenFunction Q D z y := by
        funext y
        simp [f, hz]
      rw [hzfun]
      simp [hz, greenPotential]
    · have hzfun : (fun y : E => f z y) = fun _ => 0 := by
        funext y
        simp [f, hz]
      rw [hzfun]
      simp [hz]
      exact lintegral_zero
  calc
    greenPotential Q D ρ x
        = ∫⁻ y, greenFunction Q D x y ∂ρ := rfl
    _ = ∫⁻ y, (greenFunction Q (D \ B) x y +
          ∫⁻ z in B, greenFunction Q D z y ∂K x) ∂ρ := by
          refine lintegral_congr fun y => ?_
          exact greenFunction_eq_add_lintegral_hittingKernel hQ hD hB hx y
    _ = (∫⁻ y, greenFunction Q (D \ B) x y ∂ρ) +
          (∫⁻ y, ∫⁻ z in B, greenFunction Q D z y ∂K x ∂ρ) := by
          rw [lintegral_add_left hU_meas]
    _ = ∫⁻ y, ∫⁻ z in B, greenFunction Q D z y ∂K x ∂ρ := by
          rw [hzero, zero_add]
    _ = ∫⁻ y, ∫⁻ z, f z y ∂K x ∂ρ := by
          refine lintegral_congr fun y => ?_
          exact (lintegral_indicator hBmeas (fun w => greenFunction Q D w y)).symm
    _ = ∫⁻ z, ∫⁻ y, f z y ∂ρ ∂K x := by
          exact (lintegral_lintegral_swap (μ := K x) (ν := ρ) (f := f)
            hf_meas.aemeasurable).symm
    _ = ∫⁻ z, (if z ∈ B then greenPotential Q D ρ z else 0) ∂K x := by
          refine lintegral_congr fun z => ?_
          exact hinner_z z
    _ = ∫⁻ z in B, greenPotential Q D ρ z ∂K x := by
          rw [← lintegral_indicator hBmeas]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ B <;> simp [Set.indicator, hz]
    _ = ∫⁻ z in B, greenPotential Q D μ z ∂K x := by
          refine setLIntegral_congr_fun hBmeas ?_
          intro z hz
          exact (hval z hz).symm

end Sweep

/-- In [kallenberg2021], Theorem 34.12, let `B` be closed in the open set `D`, with regular
boundary, and let `μ` be carried by `D` with Green potential finite at every point of `B`. Then
`μ H_B^D` is the unique measure carried by `B` with the same Green potential as `μ` on `B`. It is
not needed that `D` be Greenian or that `μ` be finite. -/
theorem greenPotential_bind_hittingKernel_and_unique {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsRegularClosedIn Q D B) {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ Dᶜ = 0)
    (hfin : ∀ x ∈ B, greenPotential Q D μ x < ⊤) :
    (μ.bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B)) Bᶜ = 0 ∧
      (∀ x ∈ B, greenPotential Q D μ x =
        greenPotential Q D
          (μ.bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B)) x) ∧
      ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), ν Bᶜ = 0 →
        (∀ x ∈ B, greenPotential Q D μ x = greenPotential Q D ν x) →
        ν = μ.bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let K : Kernel E E := hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B
  let μ' : Measure E := μ.bind K
  obtain ⟨C, hCcl, hCD⟩ := hB.exists_isClosed_inter_eq
  have hBmeas : MeasurableSet B := by
    rw [← hCD]
    exact hCcl.measurableSet.inter hD.measurableSet
  have hBD : B ⊆ D := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB).1
  have hμD : ∀ᵐ z ∂μ, z ∈ D := by
    rw [ae_iff]
    change μ Dᶜ = 0
    exact hμ
  have hμ'supp : μ' Bᶜ = 0 := by
    rw [Measure.bind_apply hBmeas.compl (Kernel.aemeasurable K)]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hμD] with z hz
    exact (TraceHit.law hQ hD hB hz).1
  have hμ'eq : ∀ x ∈ B, greenPotential Q D μ x = greenPotential Q D μ' x := by
    intro x hx
    have hsplit := Sweep.split hQ hD hB hμ x
    have hxnot : x ∉ D \ B := fun h => h.2 hx
    have hzero : greenPotential Q (D \ B) μ x = 0 := by
      unfold greenPotential
      calc
        (∫⁻ y, greenFunction Q (D \ B) x y ∂μ)
            = ∫⁻ _, 0 ∂μ := by
              refine lintegral_congr fun y => ?_
              exact GreenSymmetry.greenFunction_eq_zero_of_notMem Q (D \ B) x y (Or.inl hxnot)
        _ = 0 := lintegral_zero
    rw [hzero, zero_add] at hsplit
    exact hsplit
  refine ⟨hμ'supp, hμ'eq, ?_⟩
  intro ν hνsupp hvalν
  have hKdata := Sweep.candidate_sigma_and_finite hQ hD hB hfin hμ'supp hμ'eq
  have hνdata := Sweep.candidate_sigma_and_finite hQ hD hB hfin hνsupp hvalν
  have : SigmaFinite μ' := hKdata.1
  have : SigmaFinite ν := hνdata.1
  have hpotμ' : ∀ x ∈ D, greenPotential Q D μ' x =
      ∫⁻ z in B, greenPotential Q D μ z ∂K x :=
    fun x hx => Sweep.candidate_potential_eq hQ hD hB hμ'supp hμ'eq hx
  have hpotν : ∀ x ∈ D, greenPotential Q D ν x =
      ∫⁻ z in B, greenPotential Q D μ z ∂K x :=
    fun x hx => Sweep.candidate_potential_eq hQ hD hB hνsupp hvalν hx
  have heq : ∀ᵐ x ∂volume.restrict D,
      greenPotential Q D ν x = greenPotential Q D μ' x := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact (hpotν x hx).trans (hpotμ' x hx).symm
  have hνD : ν Dᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hBD) hνsupp
  have hμ'D : μ' Dᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr hBD) hμ'supp
  exact eq_of_greenPotential_ae_eq hQ hD hνD hμ'D heq hνdata.2

end Kallenberg.Internal.PotentialTheory
