/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsExchangeableLimits
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
import Kallenberg.Exchangeability.GaussianDrivers
import Kallenberg.Internal.Exchangeability.BridgeJumpCoefficients
import Kallenberg.Internal.VagueConvergence.MeasureVersion
import Kallenberg.Internal.VagueConvergence.WeakVagueTopology
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Topology.Order.Compact

/-! # Auxiliary results: Tightness by total mass alone

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.DirectingPairs`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

private lemma bridgeJumpMeasure_finiteVersion_mem_Icc
    (s : ℝ) {b : ℕ → ℝ} (hb : Summable fun j ↦ b j ^ 2) {r : ℝ≥0} (hr : (1 : ℝ≥0) ≤ r)
    (hle : bridgeJumpMeasure s b Set.univ ≤ (r : ℝ≥0∞)) :
    (bridgeJumpMeasure s b).finiteVersion ∈
      {μ : FiniteMeasure ℝ | μ.mass ≤ r ∧ μ (Set.Icc (-(r : ℝ)) (r : ℝ))ᶜ = 0} := by
  have hfin : IsFiniteMeasure (bridgeJumpMeasure s b) :=
    isFiniteMeasure_bridgeJumpMeasure s hb
  have hcoe : ((bridgeJumpMeasure s b).finiteVersion : Measure ℝ) = bridgeJumpMeasure s b :=
    Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure hfin
  refine ⟨?_, ?_⟩
  · have hmass : (((bridgeJumpMeasure s b).finiteVersion).mass : ℝ≥0∞) =
        bridgeJumpMeasure s b Set.univ := by
      rw [FiniteMeasure.ennreal_mass, hcoe]
    exact ENNReal.coe_le_coe.mp (hmass.trans_le hle)
  · rw [FiniteMeasure.null_iff_toMeasure_null, hcoe]
    let I : Set ℝ := Set.Icc (-(r : ℝ)) (r : ℝ)
    have hI : MeasurableSet I := measurableSet_Icc
    have hbj_abs : ∀ j, |b j| ≤ (r : ℝ) := by
      intro j
      have hterm : ENNReal.ofReal (b j ^ 2) ≤ bridgeJumpMeasure s b Set.univ := by
        rw [(bridgeJumpMeasure_singleton_and_univ s b).2.2]
        exact (ENNReal.le_tsum (f := fun j ↦ ENNReal.ofReal (b j ^ 2)) j).trans le_add_self
      have hterm_r : ENNReal.ofReal (b j ^ 2) ≤ (r : ℝ≥0∞) := hterm.trans hle
      have hsq_nn : b j ^ 2 ≤ (r : ℝ≥0) := ENNReal.ofReal_le_coe.mp hterm_r
      have hsq : b j ^ 2 ≤ (r : ℝ) := by exact_mod_cast hsq_nn
      by_contra hnot
      have hlt : (r : ℝ) < |b j| := lt_of_not_ge hnot
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hrsq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      have hlt_sq : (r : ℝ) ^ 2 < |b j| ^ 2 := by nlinarith [abs_nonneg (b j)]
      nlinarith [sq_abs (b j)]
    have h0not : (0 : ℝ) ∉ Iᶜ := by
      simp [I, r.coe_nonneg]
    have hbj_not : ∀ j, b j ∉ Iᶜ := by
      intro j
      simp only [Set.mem_compl_iff, not_not, I, Set.mem_Icc]
      exact abs_le.mp (hbj_abs j)
    have hzero : (ENNReal.ofReal (s ^ 2) • Measure.dirac (0 : ℝ)) Iᶜ = 0 := by
      rw [Measure.smul_apply, Measure.dirac_apply' _ hI.compl]
      simp [h0not]
    have hsum : (Measure.sum fun j ↦ ENNReal.ofReal (b j ^ 2) • Measure.dirac (b j)) Iᶜ = 0 := by
      rw [Measure.sum_apply _ hI.compl]
      refine ENNReal.tsum_eq_zero.mpr fun j ↦ ?_
      rw [Measure.smul_apply, Measure.dirac_apply' _ hI.compl]
      simp [hbj_not j]
    rw [bridgeJumpMeasure, Measure.add_apply, hzero, hsum, add_zero]

/-- In the proof of [kallenberg2021], Theorem 27.12, almost everywhere measurable random measures
that are almost surely of the form (12) with square-summable jumps are weakly tight on `ℝ` if and
only if `sup_i P_i {ν_i ℝ > r} → 0` as `r → ∞`. For probability measures `P_i`, this is tightness of
the total masses. An atom at `x ≠ 0` has mass at least `x²`, so a measure of total mass at most `r`
is supported on `[-√r, √r]`. The family `n² δ_n` is an example where the total masses are unbounded
and weak tightness fails. -/
theorem isWeaklyTight_iff_tendsto_measure_univ_of_eq_bridgeJumpMeasure {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} {ν : ∀ i, Ω i → Measure ℝ} (hν : ∀ i, AEMeasurable (ν i) (P i))
    (h : ∀ i, ∀ᵐ ω ∂P i, ∃ (s : ℝ) (b : ℕ → ℝ), Summable (fun j ↦ b j ^ 2) ∧ ν i ω = bridgeJumpMeasure s b) :
    IsWeaklyTight ν P ↔ Tendsto (fun r : ℝ≥0 ↦ ⨆ i, P i {ω | (r : ℝ≥0∞) < ν i ω Set.univ}) atTop (𝓝 0) := by
  classical
  let : BorelSpace (FiniteMeasure ℝ) := Kallenberg.Internal.VagueConvergence.borelSpace_finiteMeasure
  constructor
  · intro htight
    rw [IsWeaklyTight, isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨K, hK, hKle⟩ := htight ε hε
    have hmass : BddAbove (FiniteMeasure.mass '' K) :=
      hK.bddAbove_image (FiniteMeasure.continuous_mass (Ω := ℝ)).continuousOn
    obtain ⟨r₀, hr₀⟩ := hmass
    have hKmass : ∀ μ ∈ K, μ.mass ≤ r₀ := fun μ hμ ↦
      @hr₀ μ.mass (Set.mem_image_of_mem FiniteMeasure.mass hμ)
    refine eventually_atTop.2 ⟨r₀, fun r hr ↦ ?_⟩
    refine iSup_le fun i ↦ ?_
    let g : Ω i → FiniteMeasure ℝ := fun ω ↦ (ν i ω).finiteVersion
    have hg : AEMeasurable g (P i) :=
      Kallenberg.Internal.VagueConvergence.measurable_finiteVersion.comp_aemeasurable (hν i)
    have hpre : P i {ω | g ω ∉ K} = ((P i).map g) Kᶜ := by
      rw [Measure.map_apply_of_aemeasurable hg hK.isClosed.measurableSet.compl]
      rfl
    have hbound : ((P i).map g) Kᶜ ≤ ε := hKle ((P i).map g) (Set.mem_range_self i)
    have hae : {ω | (r : ℝ≥0∞) < ν i ω Set.univ} ≤ᵐ[P i] {ω | g ω ∉ K} := by
      filter_upwards [h i] with ω hω
      intro hlt hmem
      obtain ⟨s, b, hb, hνeq⟩ := hω
      have hfin : IsFiniteMeasure (ν i ω) := by
        rw [hνeq]
        exact isFiniteMeasure_bridgeJumpMeasure s hb
      have hcoe : ((ν i ω).finiteVersion : Measure ℝ) = ν i ω :=
        Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure hfin
      have hmass_le : ((ν i ω).finiteVersion).mass ≤ r₀ := hKmass _ hmem
      have hmass_le' : ((ν i ω).finiteVersion).mass ≤ r := hmass_le.trans hr
      have hle_r : ν i ω Set.univ ≤ (r : ℝ≥0∞) := by
        rw [← hcoe, ← FiniteMeasure.ennreal_mass]
        exact ENNReal.coe_le_coe.mpr hmass_le'
      exact (not_lt.mpr hle_r) hlt
    calc
      P i {ω | (r : ℝ≥0∞) < ν i ω Set.univ} ≤ P i {ω | g ω ∉ K} := measure_mono_ae hae
      _ = ((P i).map g) Kᶜ := hpre
      _ ≤ ε := hbound
  · intro hlim
    rw [IsWeaklyTight, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨a, ha⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.mp hlim) (ε / 2) hε2)
    let r : ℝ≥0 := max a 1
    have hr1 : (1 : ℝ≥0) ≤ r := le_max_right a 1
    have hra : a ≤ r := le_max_left a 1
    have hsup : (⨆ i, P i {ω | (r : ℝ≥0∞) < ν i ω Set.univ}) ≤ ε / 2 := ha r hra
    let I : Set ℝ := Set.Icc (-(r : ℝ)) (r : ℝ)
    have hI : IsCompact I := isCompact_Icc
    let K : Set (FiniteMeasure ℝ) :=
      {μ : FiniteMeasure ℝ | μ.mass ≤ r ∧ μ Iᶜ = 0}
    have hK : IsCompact K := by
      change IsCompact {μ : FiniteMeasure ℝ | μ.mass ≤ r ∧ μ Iᶜ = 0}
      exact isCompact_setOfPred_finiteMeasure_le_of_isCompact r hI
    refine ⟨K, hK, fun μ hμ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hμ
    let g : Ω i → FiniteMeasure ℝ := fun ω ↦ (ν i ω).finiteVersion
    have hg : AEMeasurable g (P i) :=
      Kallenberg.Internal.VagueConvergence.measurable_finiteVersion.comp_aemeasurable (hν i)
    have hpre : ((P i).map g) Kᶜ = P i {ω | g ω ∉ K} := by
      rw [Measure.map_apply_of_aemeasurable hg hK.isClosed.measurableSet.compl]
      rfl
    rw [hpre]
    have hae : {ω | g ω ∉ K} ≤ᵐ[P i] {ω | (r : ℝ≥0∞) < ν i ω Set.univ} := by
      filter_upwards [h i] with ω hω
      intro hnotmem
      obtain ⟨s, b, hb, hνeq⟩ := hω
      by_contra hnotlt
      apply hnotmem
      have hle : bridgeJumpMeasure s b Set.univ ≤ (r : ℝ≥0∞) := by
        rw [← hνeq]
        exact not_lt.mp hnotlt
      have hmem_bridge := bridgeJumpMeasure_finiteVersion_mem_Icc s hb hr1 hle
      simpa [g, hνeq, K, I] using hmem_bridge
    calc
      P i {ω | g ω ∉ K} ≤ P i {ω | (r : ℝ≥0∞) < ν i ω Set.univ} := measure_mono_ae hae
      _ ≤ ⨆ j, P j {ω | (r : ℝ≥0∞) < ν j ω Set.univ} :=
          le_iSup (fun j ↦ P j {ω | (r : ℝ≥0∞) < ν j ω Set.univ}) i
      _ ≤ ε / 2 := hsup
      _ ≤ ε := ENNReal.half_le_self

end Kallenberg.Internal.Exchangeability
