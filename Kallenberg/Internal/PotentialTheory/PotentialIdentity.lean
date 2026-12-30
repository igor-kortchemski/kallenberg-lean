/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Internal.PotentialTheory.ComponentHeat
import Kallenberg.Internal.PotentialTheory.GreenSymmetry
public import Kallenberg.Internal.PotentialTheory.PotentialMass
public import Kallenberg.Internal.PotentialTheory.PotentialTests
-- `import all` for the private `greenPotential_dirac`
import all Kallenberg.Internal.PotentialTheory.PotentialTests
public import Kallenberg.Internal.PotentialTheory.ShortOccupation
import Kallenberg.PotentialTheory.SuperharmonicFunctions
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # Auxiliary results: Uniqueness by local testing

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Sweeping`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

namespace PotentialIdentity

/-- In every connected component of `D`, there is a point at which the Green potentials of `μ`
and `ν` agree and are finite. -/
private lemma exists_good_point_in_component
    (hD : IsOpen D) {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (heq : ∀ᵐ x ∂volume.restrict D, greenPotential Q D μ x = greenPotential Q D ν x)
    (hfin : ∀ᵐ x ∂volume.restrict D, greenPotential Q D μ x < ⊤)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) :
    ∃ x ∈ D, greenPotential Q D μ x = greenPotential Q D ν x ∧
      greenPotential Q D μ x < ⊤ ∧ y ∈ connectedComponentIn D x := by
  let C := connectedComponentIn D y
  have hCD : C ⊆ D := connectedComponentIn_subset D y
  have hC_open : IsOpen C := hD.connectedComponentIn
  have hC_ne : C.Nonempty := ⟨y, mem_connectedComponentIn hy⟩
  have hvol : volume C ≠ 0 := (hC_open.measure_pos volume hC_ne).ne'
  have hgood : ∀ᵐ x ∂volume.restrict D,
      greenPotential Q D μ x = greenPotential Q D ν x ∧ greenPotential Q D μ x < ⊤ :=
    heq.and hfin
  have hgoodC : ∀ᵐ x ∂volume.restrict C,
      greenPotential Q D μ x = greenPotential Q D ν x ∧ greenPotential Q D μ x < ⊤ :=
    ae_restrict_of_ae_restrict_of_subset hCD hgood
  obtain ⟨x, hxC, hxeq, hxfin⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume) (s := C) hvol hgoodC
  refine ⟨x, hCD hxC, hxeq, hxfin, ?_⟩
  have hyC : y ∈ connectedComponentIn D y := mem_connectedComponentIn hy
  rwa [connectedComponentIn_eq hxC] at hyC

/-- If two measures on an open set have equal finite Green potentials almost everywhere, then
they coincide on some ball around each interior point. -/
private lemma local_restrict_eq
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [SigmaFinite μ] [SigmaFinite ν]
    (hμ : μ Dᶜ = 0) (hν : ν Dᶜ = 0)
    (heq : ∀ᵐ x ∂volume.restrict D, greenPotential Q D μ x = greenPotential Q D ν x)
    (hfin : ∀ᵐ x ∂volume.restrict D, greenPotential Q D μ x < ⊤)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball y r ⊆ D ∧
      μ.restrict (Metric.ball y r) = ν.restrict (Metric.ball y r) := by
  obtain ⟨x, hxD, hxeq, hxfin, hycomp⟩ :=
    exists_good_point_in_component hD heq hfin hy
  have hxy : 0 < greenFunction Q D x y := (ComponentHeat.greenFunction_pos_iff_mem_connectedComponentIn hQ hD hxD y).2 hycomp
  have hdirac_all : ∀ z, greenPotential Q D (Measure.dirac x) z = greenFunction Q D x z :=
    fun z ↦ congrFun (PotentialTests.greenPotential_dirac hQ hD x) z
  have hdirac_y : greenPotential Q D (Measure.dirac x) y = greenFunction Q D x y := hdirac_all y
  obtain ⟨c, hc0', hc_lt_g⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hxy
  have hc0 : 0 < c := ENNReal.coe_pos.mp hc0'
  have hexc : IsExcessiveOn Q (greenPotential Q D (Measure.dirac x)) D :=
    isExcessiveOn_greenPotential hQ hD (Measure.dirac x)
  have hlsc : LowerSemicontinuousOn (greenPotential Q D (Measure.dirac x)) D :=
    ((isExcessiveOn_iff_isSuperharmonicOn_and_lowerSemicontinuousOn hQ hD _).1 hexc).2
  have hdirac_lt_y : (c : ℝ≥0∞) < greenPotential Q D (Measure.dirac x) y := by
    rw [hdirac_y]
    exact hc_lt_g
  have hev : ∀ᶠ z in 𝓝 y, (c : ℝ≥0∞) < greenPotential Q D (Measure.dirac x) z := by
    have h := lowerSemicontinuousWithinAt_iff.1 (hlsc y hy) (c : ℝ≥0∞) hdirac_lt_y
    rwa [hD.nhdsWithin_eq hy] at h
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 hev
  have hUD_mem : U ∩ D ∈ 𝓝 y :=
    Filter.inter_mem (hUo.mem_nhds hyU) (hD.mem_nhds hy)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hUD_mem
  have hB_D : Metric.ball y r ⊆ D := hball.trans Set.inter_subset_right
  have hB_U : Metric.ball y r ⊆ U := hball.trans Set.inter_subset_left
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z => ENNReal.ofReal (r - dist z y)
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hw_cont : Continuous w :=
    ENNReal.continuous_ofReal.comp
      (continuous_const.sub (continuous_id.dist continuous_const))
  have hw_meas : Measurable w := hw_cont.measurable
  have hR_ofReal : (R : ℝ≥0∞) = ENNReal.ofReal r :=
    (ENNReal.ofReal_eq_coe_nnreal hr.le).symm
  have hw_le_R : ∀ z, w z ≤ (R : ℝ≥0∞) := by
    intro z
    rw [hR_ofReal]
    exact ENNReal.ofReal_le_ofReal (by linarith [dist_nonneg (x := z) (y := y)])
  have hw_pos_of_mem_ball : ∀ z ∈ Metric.ball y r, 0 < w z := by
    intro z hz
    change 0 < ENNReal.ofReal (r - dist z y)
    rw [ENNReal.ofReal_pos]
    exact sub_pos.2 (Metric.mem_ball.1 hz)
  have hw_eq_zero_of_notMem_ball : ∀ z, z ∉ Metric.ball y r → w z = 0 := by
    intro z hz
    change ENNReal.ofReal (r - dist z y) = 0
    rw [ENNReal.ofReal_eq_zero]
    have hge : r ≤ dist z y := by
      simpa [Metric.mem_ball] using hz
    linarith
  let M0 : ℝ≥0 := R / c
  have hw_le_g : ∀ z, w z ≤ (M0 : ℝ≥0∞) * greenFunction Q D x z := by
    intro z
    by_cases hz : z ∈ Metric.ball y r
    · have hgz : (c : ℝ≥0∞) < greenFunction Q D x z := by
        have h := hU z (hB_U hz)
        rwa [hdirac_all z] at h
      calc
        w z ≤ (R : ℝ≥0∞) := hw_le_R z
        _ = (M0 : ℝ≥0∞) * (c : ℝ≥0∞) := by
              rw [← ENNReal.coe_mul]
              congr 1
              exact (div_mul_cancel₀ R hc0.ne').symm
        _ ≤ (M0 : ℝ≥0∞) * greenFunction Q D x z := by gcongr
    · rw [hw_eq_zero_of_notMem_ball z hz]
      exact zero_le
  have hgf_meas : Measurable fun z : EuclideanSpace ℝ (Fin d) => greenFunction Q D x z :=
    (measurable_greenFunction hQ hD).comp (measurable_const.prodMk measurable_id)
  have hμw_fin : IsFiniteMeasure (μ.withDensity w) := by
    constructor
    have h : (μ.withDensity w) Set.univ = ∫⁻ z, w z ∂μ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h]
    calc
      ∫⁻ z, w z ∂μ ≤ ∫⁻ z, (M0 : ℝ≥0∞) * greenFunction Q D x z ∂μ :=
        lintegral_mono hw_le_g
      _ = (M0 : ℝ≥0∞) * ∫⁻ z, greenFunction Q D x z ∂μ :=
        lintegral_const_mul _ hgf_meas
      _ = (M0 : ℝ≥0∞) * greenPotential Q D μ x := rfl
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hxfin
  have hmeq : μ.withDensity w = ν.withDensity w := by
    have : IsFiniteMeasure (μ.withDensity w) := hμw_fin
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure (μ := μ.withDensity w)
      (ν := ν.withDensity w) ?_
    intro b
    let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z => w z * (b z : ℝ≥0∞)
    have hb_meas : Measurable fun z : EuclideanSpace ℝ (Fin d) => (b z : ℝ≥0∞) :=
      b.continuous.measurable.coe_nnreal_ennreal
    have hb_cont : Continuous fun z : EuclideanSpace ℝ (Fin d) => (b z : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp b.continuous
    have hf_meas : Measurable f := hw_meas.mul hb_meas
    have hf_cont : Continuous f := by
      have hf_eq : f = fun z : EuclideanSpace ℝ (Fin d) =>
          ENNReal.ofReal ((r - dist z y) * (b z : ℝ)) := by
        funext z
        rw [show f z = ENNReal.ofReal (r - dist z y) * (b z : ℝ≥0∞) from rfl,
          ← ENNReal.ofReal_coe_nnreal (p := b z)]
        exact (ENNReal.ofReal_mul' (NNReal.coe_nonneg (b z))).symm
      rw [hf_eq]
      have hdist : Continuous fun z : EuclideanSpace ℝ (Fin d) => dist z y :=
        continuous_id.dist continuous_const
      have hbR : Continuous fun z : EuclideanSpace ℝ (Fin d) => (b z : ℝ) :=
        NNReal.continuous_coe.comp b.continuous
      exact ENNReal.continuous_ofReal.comp
        ((continuous_const.sub hdist).mul hbR)
    have h1 : ∫⁻ z, (b z : ℝ≥0∞) ∂(μ.withDensity w) = ∫⁻ z, f z ∂μ := by
      rw [lintegral_withDensity_eq_lintegral_mul μ hw_meas hb_meas]
      rfl
    have h2 : ∫⁻ z, (b z : ℝ≥0∞) ∂(ν.withDensity w) = ∫⁻ z, f z ∂ν := by
      rw [lintegral_withDensity_eq_lintegral_mul ν hw_meas hb_meas]
      rfl
    rw [h1, h2]
    let Mb : ℝ≥0 := nndist b 0
    have hMb : ∀ z, b z ≤ Mb := fun z => BoundedContinuousFunction.NNReal.upper_bound b z
    let A : ℝ≥0 := R * Mb
    let B : ℝ≥0 := M0 * Mb
    let M : ℝ≥0 := max A B
    have hf_le_M : ∀ z, f z ≤ (M : ℝ≥0∞) := by
      intro z
      have hmul : w z * (b z : ℝ≥0∞) ≤ (R : ℝ≥0∞) * (Mb : ℝ≥0∞) := by
        gcongr
        · exact hw_le_R z
        · exact hMb z
      have hwb : f z ≤ (A : ℝ≥0∞) := by
        simpa [f, A, ENNReal.coe_mul] using hmul
      exact hwb.trans (ENNReal.coe_le_coe.2 (le_max_left _ _))
    have hf_le_green : ∀ z, f z ≤ (M : ℝ≥0∞) * greenFunction Q D x z := by
      intro z
      have hmul : w z * (b z : ℝ≥0∞) ≤
          ((M0 : ℝ≥0∞) * greenFunction Q D x z) * (Mb : ℝ≥0∞) := by
        gcongr
        · exact hw_le_g z
        · exact hMb z
      have hB_le : f z ≤ (B : ℝ≥0∞) * greenFunction Q D x z := by
        calc
          f z = w z * (b z : ℝ≥0∞) := rfl
          _ ≤ ((M0 : ℝ≥0∞) * greenFunction Q D x z) * (Mb : ℝ≥0∞) := hmul
          _ = (B : ℝ≥0∞) * greenFunction Q D x z := by
                rw [mul_right_comm, ← ENNReal.coe_mul]
      calc
        f z ≤ (B : ℝ≥0∞) * greenFunction Q D x z := hB_le
        _ ≤ (M : ℝ≥0∞) * greenFunction Q D x z := by
              gcongr
              exact le_max_right _ _
    have hlim_mu := PotentialTests.recover hQ hD hμ hxfin f hf_cont hf_le_M hf_le_green
    have hlim_nu : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞)⁻¹ * ∫⁻ y, ∫⁻ s in Set.Ioc 0 t,
        killedTransitionENNReal Q (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) => ω.1 t)
          (domainExitTime D) s f y ∂lebesgueNNReal ∂ν)
        (𝓝[>] 0) (𝓝 (∫⁻ z, f z ∂ν)) :=
      PotentialTests.recover hQ hD hν (hxeq ▸ hxfin) f hf_cont hf_le_M hf_le_green
    have hEqOn : ∀ t : ℝ≥0, 0 < t →
        (t : ℝ≥0∞)⁻¹ * ∫⁻ y, ∫⁻ s in Set.Ioc 0 t,
          killedTransitionENNReal Q (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) => ω.1 t)
            (domainExitTime D) s f y ∂lebesgueNNReal ∂μ =
        (t : ℝ≥0∞)⁻¹ * ∫⁻ y, ∫⁻ s in Set.Ioc 0 t,
          killedTransitionENNReal Q (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) => ω.1 t)
            (domainExitTime D) s f y ∂lebesgueNNReal ∂ν := by
      intro t ht
      rw [ShortOccupation.equal hQ hD hμ hν heq hfin f hf_meas ht]
    have hlim_nu_mu : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞)⁻¹ * ∫⁻ y, ∫⁻ s in Set.Ioc 0 t,
        killedTransitionENNReal Q (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) => ω.1 t)
          (domainExitTime D) s f y ∂lebesgueNNReal ∂μ)
        (𝓝[>] 0) (𝓝 (∫⁻ z, f z ∂ν)) := by
      refine hlim_nu.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hEqOn t ht).symm
    exact tendsto_nhds_unique hlim_mu hlim_nu_mu
  have hB_meas : MeasurableSet (Metric.ball y r) := Metric.isOpen_ball.measurableSet
  have hB_withDensity :
      (μ.restrict (Metric.ball y r)).withDensity w =
        (ν.restrict (Metric.ball y r)).withDensity w := by
    rw [← restrict_withDensity hB_meas w, ← restrict_withDensity hB_meas w, hmeq]
  have hμ_ne_zero : ∀ᵐ z ∂μ.restrict (Metric.ball y r), w z ≠ 0 := by
    filter_upwards [ae_restrict_mem hB_meas] with z hz
    exact (hw_pos_of_mem_ball z hz).ne'
  have hν_ne_zero : ∀ᵐ z ∂ν.restrict (Metric.ball y r), w z ≠ 0 := by
    filter_upwards [ae_restrict_mem hB_meas] with z hz
    exact (hw_pos_of_mem_ball z hz).ne'
  have hw_ne_top : ∀ᵐ z ∂μ.restrict (Metric.ball y r), w z ≠ ⊤ :=
    ae_of_all _ fun z => ENNReal.ofReal_ne_top
  have hw_ne_top' : ∀ᵐ z ∂ν.restrict (Metric.ball y r), w z ≠ ⊤ :=
    ae_of_all _ fun z => ENNReal.ofReal_ne_top
  refine ⟨r, hr, hB_D, ?_⟩
  calc
    μ.restrict (Metric.ball y r)
        = ((μ.restrict (Metric.ball y r)).withDensity w).withDensity (fun z => (w z)⁻¹) :=
          (withDensity_inv_same hw_meas hμ_ne_zero hw_ne_top).symm
    _ = ((ν.restrict (Metric.ball y r)).withDensity w).withDensity (fun z => (w z)⁻¹) := by
          rw [hB_withDensity]
    _ = ν.restrict (Metric.ball y r) :=
          withDensity_inv_same hw_meas hν_ne_zero hw_ne_top'

end PotentialIdentity

/-- [kallenberg2021], Theorem 34.11: if two measures supported on an open set have equal and
finite Green potentials Lebesgue-almost everywhere on that set, then they are equal. -/
theorem eq_of_greenPotential_ae_eq
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ Dᶜ = 0) (hν : ν Dᶜ = 0)
    (heq : ∀ᵐ x ∂volume.restrict D, greenPotential Q D μ x = greenPotential Q D ν x)
    (hfin : ∀ᵐ x ∂volume.restrict D, greenPotential Q D μ x < ⊤) : μ = ν := by
  have hpoint : ∀ y ∈ D, ∃ x ∈ D, greenPotential Q D μ x = greenPotential Q D ν x ∧
      greenPotential Q D μ x < ⊤ ∧ y ∈ connectedComponentIn D x :=
    fun y hy => PotentialIdentity.exists_good_point_in_component hD heq hfin hy
  have hw_mu : ∀ᵐ y ∂μ, ∃ x ∈ D, greenPotential Q D μ x < ⊤ ∧ y ∈ connectedComponentIn D x := by
    have hμD : ∀ᵐ y ∂μ, y ∈ D := by
      rw [ae_iff]
      change μ Dᶜ = 0
      exact hμ
    filter_upwards [hμD] with y hy
    obtain ⟨x, hxD, _, hxfin, hycomp⟩ := hpoint y hy
    exact ⟨x, hxD, hxfin, hycomp⟩
  have hw_nu : ∀ᵐ y ∂ν, ∃ x ∈ D, greenPotential Q D ν x < ⊤ ∧ y ∈ connectedComponentIn D x := by
    have hνD : ∀ᵐ y ∂ν, y ∈ D := by
      rw [ae_iff]
      change ν Dᶜ = 0
      exact hν
    filter_upwards [hνD] with y hy
    obtain ⟨x, hxD, hxeq, hxfin, hycomp⟩ := hpoint y hy
    refine ⟨x, hxD, ?_, hycomp⟩
    rwa [hxeq] at hxfin
  have : SigmaFinite μ := PotentialMass.sigma hQ hD hw_mu
  have : SigmaFinite ν := PotentialMass.sigma hQ hD hw_nu
  have hcover : ∀ y ∈ D, ∃ r : ℝ, 0 < r ∧ Metric.ball y r ⊆ D ∧
      μ.restrict (Metric.ball y r) = ν.restrict (Metric.ball y r) :=
    fun y hy => PotentialIdentity.local_restrict_eq hQ hD hμ hν heq hfin hy
  let ι := {B : Set (EuclideanSpace ℝ (Fin d)) // IsOpen B ∧ B ⊆ D ∧
      μ.restrict B = ν.restrict B}
  let U : ι → Set (EuclideanSpace ℝ (Fin d)) := fun i => i.1
  have hUo : ∀ i, IsOpen (U i) := fun i => i.2.1
  have hDU : D ⊆ ⋃ i, U i := by
    intro y hy
    obtain ⟨r, hr, hB_D, hB_eq⟩ := hcover y hy
    let i : ι := ⟨Metric.ball y r, Metric.isOpen_ball, hB_D, hB_eq⟩
    exact Set.mem_iUnion.2 ⟨i, Metric.mem_ball_self hr⟩
  have hD_lindelof : IsLindelof D := HereditarilyLindelofSpace.isLindelof D
  obtain ⟨s, hs_count, hDs⟩ := hD_lindelof.elim_countable_subcover U hUo hDU
  have hrestrict_cover : μ.restrict (⋃ i ∈ s, U i) = ν.restrict (⋃ i ∈ s, U i) :=
    (Measure.restrict_biUnion_congr (μ := μ) (ν := ν) (t := U) hs_count).2
      fun i _ => i.2.2.2
  have hD_eq_union : D = ⋃ i ∈ s, U i :=
    Set.Subset.antisymm hDs (Set.iUnion₂_subset fun i _ => i.2.2.1)
  have hrestrict_D : μ.restrict D = ν.restrict D := by
    rw [hD_eq_union]
    exact hrestrict_cover
  have hμD : ∀ᵐ y ∂μ, y ∈ D := by
    rw [ae_iff]
    change μ Dᶜ = 0
    exact hμ
  have hνD : ∀ᵐ y ∂ν, y ∈ D := by
    rw [ae_iff]
    change ν Dᶜ = 0
    exact hν
  calc
    μ = μ.restrict D := (Measure.restrict_eq_self_of_ae_mem hμD).symm
    _ = ν.restrict D := hrestrict_D
    _ = ν := Measure.restrict_eq_self_of_ae_mem hνD

end Kallenberg.Internal.PotentialTheory
