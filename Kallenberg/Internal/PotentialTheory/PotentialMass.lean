/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Internal.PotentialTheory.ComponentHeat
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
import Kallenberg.Internal.PotentialTheory.ExcessiveSuperharmonicity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.LocallyConnected

/-! # Auxiliary results: Local finiteness and propagation

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Sweeping`: a measure whose
Green potential is finite at one point is locally finite on the component of this point, and
finiteness of the potential propagates from almost every point of the measure to Lebesgue-almost
every point of the domain. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.PotentialMass

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- If the Green potential of an arbitrary measure `μ` is finite at one point `x` of the open set
`D`, then every point of the connected component of `x` in `D` has an open neighborhood of finite
`μ`-measure. -/
theorem localMass (hQ : IsBrownianFamily Q) (hD : IsOpen D) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hf : greenPotential Q D μ x < ⊤)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ connectedComponentIn D x) :
    ∃ U ∈ 𝓝 y, IsOpen U ∧ μ U < ⊤ := by
  have hyD : y ∈ D := connectedComponentIn_subset D x hy
  have hpos : 0 < greenPotential Q D (Measure.dirac x) y := by
    rw [greenPotential, lintegral_dirac, greenFunction_comm hQ hD]
    exact (ComponentHeat.greenFunction_pos_iff_mem_connectedComponentIn hQ hD hx y).2 hy
  obtain ⟨a, ha0, hay⟩ := exists_between hpos
  have hlsc := ((isExcessiveOn_iff_isSuperharmonicOn_and_lowerSemicontinuousOn hQ hD _).1
    (isExcessiveOn_greenPotential hQ hD (Measure.dirac x))).2
  have hev : ∀ᶠ z in 𝓝 y, a < greenPotential Q D (Measure.dirac x) z := by
    have h := lowerSemicontinuousWithinAt_iff.1 (hlsc y hyD) a hay
    rwa [hD.nhdsWithin_eq hyD] at h
  obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 hev
  refine ⟨U, hUo.mem_nhds hyU, hUo, ?_⟩
  have hle : a * μ U ≤ greenPotential Q D μ x := by
    have hm : Measurable fun z ↦ greenFunction Q D x z :=
      (measurable_greenFunction hQ hD).comp (measurable_const.prodMk measurable_id)
    refine le_trans ?_ (mul_meas_ge_le_lintegral hm a)
    gcongr
    intro z hz
    have h := (hU z hz).le
    rw [greenPotential, lintegral_dirac, greenFunction_comm hQ hD] at h
    exact h
  exact ENNReal.lt_top_of_mul_ne_top_right (hle.trans_lt hf).ne ha0.ne'

/-- A measure is σ-finite if almost every point is in the component in `D` of some point where the
Green potential is finite. -/
theorem sigma (hQ : IsBrownianFamily Q) (hD : IsOpen D) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hw : ∀ᵐ y ∂μ, ∃ x ∈ D, greenPotential Q D μ x < ⊤ ∧ y ∈ connectedComponentIn D x) : SigmaFinite μ := by
  obtain ⟨T, hTc, hTS, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable
    {U : Set (EuclideanSpace ℝ (Fin d)) | IsOpen U ∧ μ U < ⊤} fun U hU ↦ hU.1
  have hnull : μ (⋃₀ T)ᶜ = 0 := by
    rw [hTU]
    filter_upwards [hw] with y ⟨x, hx, hfx, hy⟩
    obtain ⟨U, hU, hUo, hUf⟩ := localMass hQ hD hx hfx hy
    exact ⟨U, ⟨hUo, hUf⟩, mem_of_mem_nhds hU⟩
  refine Measure.sigmaFinite_of_countable (S := insert (⋃₀ T)ᶜ T) (hTc.insert _) ?_ ?_
  · rintro s (rfl | hs)
    · rw [hnull]
      exact ENNReal.zero_lt_top
    · exact (hTS hs).2
  · rw [Set.sUnion_insert, Set.compl_union_self]

/-- If the Green potential of a σ-finite measure `μ` is finite `μ`-almost everywhere, then it is
finite Lebesgue-almost everywhere on the open set `D`. -/
theorem propagate (hQ : IsBrownianFamily Q) (hD : IsOpen D) {μ : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite μ]
    (hf : ∀ᵐ y ∂μ, greenPotential Q D μ y < ⊤) :
    ∀ᵐ x ∂volume.restrict D, greenPotential Q D μ x < ⊤ := by
  obtain ⟨T, hTD, hTc, hTU⟩ := TopologicalSpace.isOpen_biUnion_countable D (connectedComponentIn D)
    fun _ _ ↦ hD.connectedComponentIn
  have hDU : D = ⋃ c ∈ T, connectedComponentIn D c := by
    rw [hTU]
    exact Set.Subset.antisymm (fun z hz ↦ Set.mem_biUnion hz (mem_connectedComponentIn hz))
      (Set.iUnion₂_subset fun c _ ↦ connectedComponentIn_subset D c)
  have key : ∀ c ∈ T, ∀ᵐ x ∂volume.restrict (connectedComponentIn D c), greenPotential Q D μ x < ⊤ := by
    intro c _
    have hCm : MeasurableSet (connectedComponentIn D c) := hD.connectedComponentIn.measurableSet
    by_cases hC : μ (connectedComponentIn D c) = 0
    · filter_upwards [ae_restrict_mem hCm] with x hx
      have hxD : x ∈ D := connectedComponentIn_subset D c hx
      have h0 : greenPotential Q D μ x = 0 := by
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hC] with y hy
        by_contra hne
        refine hy ?_
        rw [connectedComponentIn_eq hx]
        exact (ComponentHeat.greenFunction_pos_iff_mem_connectedComponentIn hQ hD hxD y).1 (pos_iff_ne_zero.2 hne)
      rw [h0]
      exact ENNReal.zero_lt_top
    · obtain ⟨z, hz, hfz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hC (ae_restrict_of_ae hf)
      have hzD : z ∈ D := connectedComponentIn_subset D c hz
      have hm : Measurable (greenPotential Q D μ) := measurable_greenPotential hQ hD μ
      have hle := (isExcessiveOn_greenPotential hQ hD μ).le 1 z hzD
      rw [killedTransitionENNReal_eq_lintegral hQ hD one_pos hm hzD] at hle
      have hae := ae_lt_top ((measurable_killedDensity_right hQ hD 1 z).ennreal_ofReal.mul hm) (hle.trans_lt hfz).ne
      filter_upwards [ae_restrict_mem hCm, ae_restrict_of_ae hae] with x hx hxf
      rw [connectedComponentIn_eq hz] at hx
      exact ENNReal.lt_top_of_mul_ne_top_right hxf.ne
        (ENNReal.ofReal_pos.2 (ComponentHeat.killedDensity_pos_of_mem_connectedComponentIn hQ hD hzD hx one_pos)).ne'
  have h := (ae_restrict_biUnion_iff (μ := volume) (connectedComponentIn D) hTc
    fun x ↦ greenPotential Q D μ x < ⊤).2 key
  rwa [← hDU] at h

end Kallenberg.Internal.PotentialTheory.PotentialMass
