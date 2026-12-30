/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.InvariantScattering
public import Kallenberg.Internal.ParticleSystems.MarkKernels
public import Kallenberg.Internal.ParticleSystems.PositionKernel
public import Kallenberg.Internal.ErgodicTheory.TotalVariationSmoothing
-- `import all` for the private `tendsto_measure_natCast_lt`
import all Kallenberg.Internal.ErgodicTheory.TotalVariationSmoothing
import Kallenberg.Internal.Measure.TotalVariation
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.VagueConvergence.VagueCompactness
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.MetricSpace.Bounded

/-! # Auxiliary results: Uniform local count tails

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ConstantVelocities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

section ConstantVelocities

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {ζ : Ω → Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Corollary 30.15 (i): let `ξ` be a stationary point process on `ℝ^d` with an
almost surely finite sample intensity, and let its points move with independent constant velocities
of law `μ`. Then the point processes `ξ_t` of the positions at the times `t ≥ 0` are vaguely tight,
all together. -/
theorem isVaguelyTight_positionsAt (hξ : IsStationaryRandomMeasure ξ P) (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞)
    (hζ : IsRandomization ζ ξ (Kernel.const _ μ) P) :
    IsVaguelyTight (fun (t : ℝ≥0) ω ↦ (ζ ω).positionsAt t) (fun _ ↦ P) := by
  classical
  have hμ : IsProbabilityMeasure μ := by
    have h := hζ.isMarkovKernel
    rwa [Kallenberg.Internal.ParticleSystems.isMarkovKernel_randomizationKernel_const_iff] at h
  have hrand : ∀ t : ℝ≥0, IsRandomMeasure (fun ω ↦ (ζ ω).positionsAt (t : ℝ)) P := fun t =>
    (Kallenberg.Internal.ParticleSystems.isKernelTransform_positionsAt hξ hfin hζ (t : ℝ)).target.toIsRandomMeasure
  refine (Kallenberg.isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral hrand).mpr ⟨?_, ?_⟩
  · intro B hB hBb
    have hvolB_ne : volume B ≠ ∞ := hBb.measure_lt_top.ne
    refine Kallenberg.Internal.Measure.tendsto_zero_of_forall_le_add ?_
    intro δ hδ
    have hZm : Measurable (sampleIntensity ξ P) :=
      (Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity ξ P).mono
        (Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le hξ.measurable) le_rfl
    have htail : Tendsto (fun M : ℕ ↦ P {ω | (M : ℝ≥0∞) < sampleIntensity ξ P ω}) atTop (𝓝 0) :=
      Kallenberg.Internal.ErgodicTheory.tendsto_measure_natCast_lt hZm hfin
    obtain ⟨M₀, hM₀⟩ :=
      (ENNReal.tendsto_atTop_zero.1 htail) (δ / 2) (ENNReal.half_pos hδ.ne')
    let M : ℕ := M₀
    let H : Set Ω := {ω | sampleIntensity ξ P ω ≤ (M : ℝ≥0∞)}
    have hH_inv : MeasurableSet[(MeasurableSpace.jointInvariants
        (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] H :=
      Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity ξ P measurableSet_Iic
    have hH_comap : MeasurableSet[MeasurableSpace.comap ξ inferInstance] H :=
      (MeasurableSpace.comap_mono (Kallenberg.Internal.ErgodicTheory.jointInvariants_le _)) H hH_inv
    have hH_meas : MeasurableSet H :=
      (Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le hξ.measurable) H hH_inv
    have hHc : P Hᶜ ≤ δ / 2 := by
      have hMeq : Hᶜ = {ω | (M : ℝ≥0∞) < sampleIntensity ξ P ω} := by
        ext ω
        simp [H]
      rw [hMeq]
      exact hM₀ M le_rfl
    have hc_ne : volume B * (M : ℝ≥0∞) ≠ ∞ :=
      ENNReal.mul_ne_top hvolB_ne (ENNReal.natCast_lt_top M).ne
    have hint_M : ∫⁻ ω in H, sampleIntensity ξ P ω ∂P ≤ (M : ℝ≥0∞) := by
      calc ∫⁻ ω in H, sampleIntensity ξ P ω ∂P
          ≤ ∫⁻ _ in H, (M : ℝ≥0∞) ∂P :=
              setLIntegral_mono measurable_const fun ω hω ↦ hω
        _ = (M : ℝ≥0∞) * P H := setLIntegral_const _ _
        _ ≤ (M : ℝ≥0∞) := mul_le_of_le_one_right' prob_le_one
    have hmean_t : ∀ t : ℝ≥0,
        ∫⁻ ω in H, (ζ ω).positionsAt (t : ℝ) B ∂P ≤ volume B * (M : ℝ≥0∞) := by
      intro t
      rw [PositionKernel.mean hζ (t : ℝ) hB hH_comap,
          Kallenberg.Internal.ErgodicTheory.setLIntegral_conv_apply hξ (μ.map ((t : ℝ) • ·)) hH_inv hB]
      exact mul_le_mul_right hint_M (volume B)
    let ψ : ℝ≥0 → ℝ≥0∞ := fun r ↦ (volume B * (M : ℝ≥0∞)) / (r : ℝ≥0∞)
    have hψ : Tendsto ψ atTop (𝓝 0) := by
      rw [ENNReal.tendsto_atTop_zero]
      intro ε hε
      by_cases hεtop : ε = ∞
      · exact ⟨0, fun r _ ↦ by simp [ψ, hεtop]⟩
      · have hdiv_ne : volume B * (M : ℝ≥0∞) / ε ≠ ∞ :=
          ENNReal.div_ne_top hc_ne hε.ne'
        refine ⟨(volume B * (M : ℝ≥0∞) / ε).toNNReal, fun r hr ↦ ?_⟩
        have hr' : volume B * (M : ℝ≥0∞) / ε ≤ (r : ℝ≥0∞) := by
          rw [← ENNReal.coe_toNNReal hdiv_ne]
          exact ENNReal.coe_le_coe.mpr hr
        have hle : volume B * (M : ℝ≥0∞) ≤ (r : ℝ≥0∞) * ε :=
          (ENNReal.div_le_iff hε.ne' hεtop).1 hr'
        exact ENNReal.div_le_of_le_mul (by rw [← mul_comm (r : ℝ≥0∞) ε]; exact hle)
    refine ⟨ψ, hψ, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with r hr
    have hrpos : (0 : ℝ≥0) < r := lt_of_lt_of_le zero_lt_one hr
    have hr0 : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hrpos.ne'
    have hφ : (⨆ t : ℝ≥0, P {ω | (r : ℝ≥0∞) < (ζ ω).positionsAt (t : ℝ) B}) ≤ ψ r + δ := by
      apply iSup_le
      intro t
      have hS_meas : MeasurableSet {ω | (r : ℝ≥0∞) < (ζ ω).positionsAt (t : ℝ) B} :=
        ((Measure.measurable_coe hB).comp (hrand t).measurable) measurableSet_Ioi
      have hmeas_f : Measurable (fun ω ↦ (ζ ω).positionsAt (t : ℝ) B) :=
        (Measure.measurable_coe hB).comp (hrand t).measurable
      have hMarkov : P {ω | (r : ℝ≥0∞) < (ζ ω).positionsAt (t : ℝ) B} ≤
          P Hᶜ + ψ r := by
        have hsub : {ω | (r : ℝ≥0∞) < (ζ ω).positionsAt (t : ℝ) B} ⊆
            Hᶜ ∪ ({ω | (r : ℝ≥0∞) < (ζ ω).positionsAt (t : ℝ) B} ∩ H) := by
          intro ω hω
          by_cases h : ω ∈ H
          · exact Or.inr ⟨hω, h⟩
          · exact Or.inl h
        calc P {ω | (r : ℝ≥0∞) < (ζ ω).positionsAt (t : ℝ) B}
            ≤ P (Hᶜ ∪ ({ω | (r : ℝ≥0∞) < (ζ ω).positionsAt (t : ℝ) B} ∩ H)) :=
              measure_mono hsub
          _ ≤ P Hᶜ + P ({ω | (r : ℝ≥0∞) < (ζ ω).positionsAt (t : ℝ) B} ∩ H) :=
              measure_union_le _ _
          _ = P Hᶜ + (P.restrict H) {ω | (r : ℝ≥0∞) < (ζ ω).positionsAt (t : ℝ) B} := by
              rw [Measure.restrict_apply hS_meas]
          _ ≤ P Hᶜ + (∫⁻ ω in H, (ζ ω).positionsAt (t : ℝ) B ∂P) / (r : ℝ≥0∞) := by
              gcongr
              calc (P.restrict H) {ω | (r : ℝ≥0∞) < (ζ ω).positionsAt (t : ℝ) B}
                  ≤ (P.restrict H) {ω | (r : ℝ≥0∞) ≤ (ζ ω).positionsAt (t : ℝ) B} :=
                    measure_mono (fun ω (hω : (r : ℝ≥0∞) < (ζ ω).positionsAt (t : ℝ) B) ↦
                      show (r : ℝ≥0∞) ≤ (ζ ω).positionsAt (t : ℝ) B from hω.le)
                _ ≤ (∫⁻ ω, (ζ ω).positionsAt (t : ℝ) B ∂(P.restrict H)) / (r : ℝ≥0∞) :=
                    meas_ge_le_lintegral_div hmeas_f.aemeasurable hr0 ENNReal.coe_ne_top
                _ = (∫⁻ ω in H, (ζ ω).positionsAt (t : ℝ) B ∂P) / (r : ℝ≥0∞) := rfl
          _ ≤ P Hᶜ + (volume B * (M : ℝ≥0∞)) / (r : ℝ≥0∞) := by
              gcongr
              exact hmean_t t
      calc P {ω | (r : ℝ≥0∞) < (ζ ω).positionsAt (t : ℝ) B}
          ≤ P Hᶜ + ψ r := hMarkov
        _ ≤ δ / 2 + ψ r := by gcongr
        _ ≤ ψ r + δ := by
            rw [add_comm]
            gcongr
            exact ENNReal.half_le_self
    exact hφ
  · intro B hB hBb
    refine le_antisymm ?_ zero_le
    have hK : IsCompact (closure B) := hBb.isCompact_closure
    have hzero : ∀ t : ℝ≥0,
        ∫⁻ ω, min (((ζ ω).positionsAt (t : ℝ)) (B \ closure B)) 1 ∂P = 0 := by
      intro t
      simp [Set.sdiff_eq_empty.mpr subset_closure]
    calc ⨅ (K : Set (EuclideanSpace ℝ (Fin d))) (_ : IsCompact K),
            ⨆ (t : ℝ≥0), ∫⁻ ω, min (((ζ ω).positionsAt (t : ℝ)) (B \ K)) 1 ∂P
        ≤ ⨆ (t : ℝ≥0), ∫⁻ ω, min (((ζ ω).positionsAt (t : ℝ)) (B \ closure B)) 1 ∂P :=
          (iInf_le _ (closure B)).trans (iInf_le _ hK)
      _ = 0 := by simp [hzero]

end ConstantVelocities

end Kallenberg.Internal.ParticleSystems
