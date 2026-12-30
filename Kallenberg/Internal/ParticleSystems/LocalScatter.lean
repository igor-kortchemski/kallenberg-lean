/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.MotionLaws
public import Kallenberg.Internal.ParticleSystems.MarkKernels
public import Kallenberg.Internal.ParticleSystems.SmallArrivals
public import Kallenberg.Internal.ParticleSystems.TransformVariation
public import Kallenberg.Internal.VagueConvergence.LocalTotalVariation
public import Kallenberg.Internal.ErgodicTheory.TotalVariationSmoothing
-- `import all` for the private `map_eq_comp_of_hasCondDistrib`, `map_restrict_poissonKernel_eq`
import all Kallenberg.Internal.VagueConvergence.LocalTotalVariation
-- `import all` for the private `tendsto_measure_natCast_lt`
import all Kallenberg.Internal.ErgodicTheory.TotalVariationSmoothing
-- `import all` for the private `etvDist_le_two_mul_of_forall_apply_le`
import all Kallenberg.Internal.ErgodicTheory.AveragedLawErgodicity
import Kallenberg.Internal.Measure.AsymptoticInvariance
import Kallenberg.Internal.Measure.TotalVariation
import Kallenberg.Internal.InfinitelyDivisible.LevyIto
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.ErgodicTheory.InvariantSmoothing
import Kallenberg.ErgodicTheory.WeightFunctions

/-! # Auxiliary results: Local variation of transformed laws

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.InvariantScattering`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

variable {d : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin d)

/-- The intensity of the transform of `μ` by independent displacements of law `ν` is the convolution
`μ ∗ ν`. -/
private lemma bind_displacementKernel (μ ν : Measure D) [SFinite ν] : μ.bind (displacementKernel ν) = μ ∗ ν := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.bind_apply hs (displacementKernel ν).aemeasurable, Kallenberg.Internal.Measure.conv_apply_eq_lintegral_left μ ν hs]
  refine lintegral_congr fun x ↦ ?_
  rw [displacementKernel_apply ν x, Measure.map_apply (measurable_const_add x) hs]

/-- The law of the restriction to `B` of a random measure `Y` with a given conditional law, as an
integral of the kernel. -/
private lemma map_restrict_apply_eq_lintegral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → Measure D} {κ : Kernel (Measure D) (Measure D)} [IsMarkovKernel κ] (h : HasCondDistrib Y X κ P)
    (hY : Measurable Y) {B : Set D} (hB : MeasurableSet B) {A : Set (Measure D)} (hA : MeasurableSet A) :
    P.map (fun ω ↦ (Y ω).restrict B) A = ∫⁻ μ, κ μ ((fun m : Measure D ↦ m.restrict B) ⁻¹' A) ∂(P.map X) := by
  have hR := Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB
  have h1 : P.map (fun ω ↦ (Y ω).restrict B) = (P.map Y).map fun m : Measure D ↦ m.restrict B :=
    (Measure.map_map hR hY).symm
  rw [h1, Measure.map_apply hR hA, Kallenberg.Internal.VagueConvergence.map_eq_comp_of_hasCondDistrib h,
    Measure.bind_apply (hR hA) κ.aemeasurable]

/-- For a fixed configuration `μ`, the law on `B` of the displaced points exceeds the Poisson law of
intensity `lam` by at most the largest arrival probability times the mean number of arrivals, plus
twice the distance of the intensities. -/
private lemma transformKernel_le {μ lam ν : Measure D} [IsProbabilityMeasure ν] (hf : μ.IsBoundedlyFinite) (hp : μ.IsPointMeasure)
    (hc : (μ ∗ ν).IsBoundedlyFinite) (hl : lam.IsBoundedlyFinite) {B : Set D} (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    {A : Set (Measure D)} (hA : MeasurableSet A) :
    transformKernel (displacementKernel ν) μ ((fun m : Measure D ↦ m.restrict B) ⁻¹' A) ≤
      poissonKernel D lam ((fun m : Measure D ↦ m.restrict B) ⁻¹' A) +
        ((⨆ x : D, ν ((x + ·) ⁻¹' B)) * (lam B + etvDist ((μ ∗ ν).restrict B) (lam.restrict B)) +
          2 * etvDist ((μ ∗ ν).restrict B) (lam.restrict B)) := by
  have hκ : IsMarkovKernel (displacementKernel ν) := isMarkovKernel_displacementKernel_iff.2 inferInstance
  have hK : IsMarkovKernel (poissonKernel D) := (Kallenberg.isPoissonKernel_poissonKernel (S := D)).1.isMarkovKernel
  have hR := Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB
  have hbind := bind_displacementKernel μ ν
  have hcB : (μ ∗ ν) B < ∞ := hc.measure_lt_top_of_isBounded hb
  have hlB : lam B < ∞ := hl.measure_lt_top_of_isBounded hb
  have hfin1 : IsFiniteMeasure ((μ ∗ ν).restrict B) := isFiniteMeasure_restrict.2 hcB.ne
  have hfin2 : IsFiniteMeasure (lam.restrict B) := isFiniteMeasure_restrict.2 hlB.ne
  have h1 := TransformVariation.bound (κ := displacementKernel ν) hf hp hB (by rwa [hbind]) hA
  rw [hbind] at h1
  have hsup : (⨆ x : D, displacementKernel ν x B) = ⨆ x : D, ν ((x + ·) ⁻¹' B) := by
    refine iSup_congr fun x ↦ ?_
    rw [displacementKernel_apply ν x, Measure.map_apply (measurable_const_add x) hB]
  rw [hsup] at h1
  have h2 : poissonKernel D ((μ ∗ ν).restrict B) A ≤
      poissonKernel D (lam.restrict B) A + 2 * etvDist ((μ ∗ ν).restrict B) (lam.restrict B) :=
    (Kallenberg.Internal.Measure.apply_le_add_etvDist hA).trans
      (by gcongr; exact Kallenberg.Internal.VagueConvergence.etvDist_poissonKernel_le _ _)
  have h3 : (μ ∗ ν) B ≤ lam B + etvDist ((μ ∗ ν).restrict B) (lam.restrict B) := by
    have h := Kallenberg.Internal.Measure.apply_le_add_etvDist (μ := (μ ∗ ν).restrict B) (ν := lam.restrict B) MeasurableSet.univ
    rwa [Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h
  have h4 : poissonKernel D lam ((fun m : Measure D ↦ m.restrict B) ⁻¹' A) = poissonKernel D (lam.restrict B) A := by
    rw [← Kallenberg.Internal.VagueConvergence.map_restrict_poissonKernel_eq hB hl, Measure.map_apply hR hA]
  rw [h4]
  calc _ ≤ _ := h1
    _ ≤ (poissonKernel D (lam.restrict B) A + 2 * etvDist ((μ ∗ ν).restrict B) (lam.restrict B)) +
        (⨆ x : D, ν ((x + ·) ⁻¹' B)) * (lam B + etvDist ((μ ∗ ν).restrict B) (lam.restrict B)) := by gcongr
    _ = _ := by ring

/-- If `F ≤ G + e` outside a set `E`, for functions with values in `[0, 1]`, then the integrals
differ by at most `e + P E`. The set `E` need not be measurable. -/
private lemma lintegral_le_add_measure {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Ω → ℝ≥0∞} (hG : Measurable G) (hF : ∀ ω, F ω ≤ 1) {e : ℝ≥0∞} {E : Set Ω}
    (h : ∀ᵐ ω ∂P, ω ∉ E → F ω ≤ G ω + e) : ∫⁻ ω, F ω ∂P ≤ ∫⁻ ω, G ω ∂P + (e + P E) := by
  calc ∫⁻ ω, F ω ∂P ≤ ∫⁻ ω, ((G ω + e) + E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂P := by
        refine lintegral_mono_ae (h.mono fun ω hω ↦ ?_)
        by_cases hE : ω ∈ E
        · rw [Set.indicator_of_mem hE]
          exact (hF ω).trans le_add_self
        · exact (hω hE).trans le_self_add
    _ = (∫⁻ ω, G ω ∂P + e) + ∫⁻ ω, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P := by
        rw [lintegral_add_left (hG.add_const e), lintegral_add_left hG, lintegral_const, measure_univ, mul_one]
    _ ≤ (∫⁻ ω, G ω ∂P + e) + P E := by
        gcongr
        exact (lintegral_indicator_const_le _ _).trans_eq (one_mul _)
    _ = _ := add_assoc _ _ _

section Scattering

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {d : ℕ}
  [NeZero d] {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {ξ' : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} {ζ η : Ω' → Measure (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Corollary 30.13 (ii) (Dobrushin): let `ξ` be a stationary point process on
`ℝ^d`, `d ≥ 1`, whose sample intensity `ξ̄` is almost surely finite. For each `n`, let `ξ'_n` be
obtained from `ξ` by moving the points independently, with displacements of law `ν_n`, and let `ζ`
be a Cox process directed by a random measure with the law of `ξ̄ λ^d`. If the `ν_n` are
asymptotically invariant, then `ξ'_n → ζ` in distribution, locally in total variation: for every
bounded Borel set `B`, the laws of the restrictions to `B` converge in total variation. -/
theorem tendstoInLawLocalTotalVariation_of_isKernelTransform_displacementKernel (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (hξ' : ∀ n, IsKernelTransform (ξ' n) ξ (displacementKernel (ν n)) P) (hζ : IsCoxProcess ζ η P')
    (hη : IdentDistrib η (fun ω ↦ sampleIntensity ξ P ω • volume) P' P) (hν : Measure.IsAsymptoticallyInvariant ν atTop) :
    TendstoInLawLocalTotalVariation ξ' atTop ζ (fun _ ↦ P) P' := by
  have hP' : IsProbabilityMeasure P' := ⟨by
    have h := hη.measure_mem_eq MeasurableSet.univ
    rwa [Set.preimage_univ, Set.preimage_univ, measure_univ (μ := P)] at h⟩
  have hνp : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ isMarkovKernel_displacementKernel_iff.1 (hξ' n).isMarkovKernel
  have hκ : ∀ n, IsMarkovKernel (displacementKernel (ν n)) := fun n ↦ (hξ' n).isMarkovKernel
  have hT : ∀ n, IsMarkovKernel (transformKernel (displacementKernel (ν n))) := fun n ↦
    (Kallenberg.isTransformKernel_transformKernel _).1.isMarkovKernel
  have hK : IsMarkovKernel (poissonKernel (EuclideanSpace ℝ (Fin d))) :=
    (Kallenberg.isPoissonKernel_poissonKernel (S := EuclideanSpace ℝ (Fin d))).1.isMarkovKernel
  intro B hB hb
  have hR := Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB
  have hs : Measurable (sampleIntensity ξ P) :=
    (Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity ξ P).mono
      (Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le hξ.measurable) le_rfl
  have hL : Measurable fun ω ↦ sampleIntensity ξ P ω • (volume : Measure (EuclideanSpace ℝ (Fin d))) := hs.smul_measure _
  have hLB : Measurable fun ω ↦ (sampleIntensity ξ P ω • (volume : Measure (EuclideanSpace ℝ (Fin d)))) B :=
    (Measure.measurable_coe hB).comp hL
  have hLfin : ∀ᵐ ω ∂P, (sampleIntensity ξ P ω • (volume : Measure (EuclideanSpace ℝ (Fin d)))) B < ∞ := by
    filter_upwards [hfin] with ω hω
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hω hb.measure_lt_top
  have hu : Tendsto (fun n ↦ ⨆ x : EuclideanSpace ℝ (Fin d), ν n ((x + ·) ⁻¹' B)) atTop (𝓝 0) :=
    SmallArrivals.escape (.inr hν) hB hb
  have hdist := Kallenberg.tendstoInMeasureLocalTotalVariation_conv_sampleIntensity_smul_volume hξ hfin hν B hB hb
  -- the bound at a fixed time, for a level `r` of the intensity on `B` and a level `δ` of the distance of the intensities
  have hbound : ∀ (n r : ℕ) (δ : ℝ≥0∞),
      etvDist (P.map fun ω ↦ (ξ' n ω).restrict B) (P'.map fun ω ↦ (ζ ω).restrict B) ≤
        2 * (((⨆ x : EuclideanSpace ℝ (Fin d), ν n ((x + ·) ⁻¹' B)) * (r + δ) + 2 * δ) +
          (P {ω | (r : ℝ≥0∞) < (sampleIntensity ξ P ω • (volume : Measure (EuclideanSpace ℝ (Fin d)))) B} +
            P {ω | δ ≤ etvDist ((ξ ω ∗ ν n).restrict B)
              ((sampleIntensity ξ P ω • (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict B)})) := by
    intro n r δ
    have hp1 : IsProbabilityMeasure (P.map fun ω ↦ (ξ' n ω).restrict B) :=
      (Measure.isProbabilityMeasure_map_iff (hR.comp (hξ' n).target.measurable).aemeasurable).2 inferInstance
    have hp2 : IsProbabilityMeasure (P'.map fun ω ↦ (ζ ω).restrict B) :=
      (Measure.isProbabilityMeasure_map_iff (hR.comp hζ.measurable).aemeasurable).2 inferInstance
    refine Kallenberg.Internal.ErgodicTheory.etvDist_le_two_mul_of_forall_apply_le fun A hA ↦ ?_
    have hG : Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦
        poissonKernel (EuclideanSpace ℝ (Fin d)) μ ((fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦ m.restrict B) ⁻¹' A) :=
      Kernel.measurable_coe _ (hR hA)
    have hF : Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦
        transformKernel (displacementKernel (ν n)) μ ((fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦ m.restrict B) ⁻¹' A) :=
      Kernel.measurable_coe _ (hR hA)
    rw [map_restrict_apply_eq_lintegral (hξ' n).hasCondDistrib (hξ' n).target.measurable hB hA,
      map_restrict_apply_eq_lintegral hζ.hasCondDistrib hζ.measurable hB hA, hη.map_eq, lintegral_map hF hξ.measurable,
      lintegral_map hG hL]
    refine (lintegral_le_add_measure (hG.comp hL) (fun ω ↦ prob_le_one) ?_).trans
      (add_le_add_right (add_le_add_right (measure_union_le _ _) _) _)
    filter_upwards [hfin, hξ.ae_isBoundedlyFinite, (hξ' n).source.ae_isPointMeasure,
      (Kallenberg.isStationaryRandomMeasure_conv hξ hfin (ν n)).ae_isBoundedlyFinite] with ω h1 h2 h3 h4 hE
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hE
    have hl : (sampleIntensity ξ P ω • (volume : Measure (EuclideanSpace ℝ (Fin d)))).IsBoundedlyFinite := ⟨fun C hC ↦ by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top h1 hC.measure_lt_top⟩
    refine (transformKernel_le h2 h3 h4 hl hB hb hA).trans ?_
    simp only [Function.comp_apply]
    gcongr
    · exact hE.1
    · exact hE.2.le
    · exact hE.2.le
  -- the limit
  refine Kallenberg.Internal.Measure.tendsto_zero_of_forall_le_add fun ε hε ↦ ?_
  let δ : ℝ≥0∞ := min (ε / 8) 1
  have hδ0 : 0 < δ := lt_min (ENNReal.div_pos hε.ne' (by simp)) one_pos
  have hδt : δ ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨r, hr⟩ := (ENNReal.tendsto_nhds_zero.1 (Kallenberg.Internal.ErgodicTheory.tendsto_measure_natCast_lt hLB hLfin) δ hδ0).exists
  refine ⟨fun n ↦ 2 * ((⨆ x : EuclideanSpace ℝ (Fin d), ν n ((x + ·) ⁻¹' B)) * (r + δ) +
    P {ω | δ ≤ etvDist ((ξ ω ∗ ν n).restrict B)
      ((sampleIntensity ξ P ω • (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict B)}), ?_, Eventually.of_forall fun n ↦ ?_⟩
  · have h1 := ENNReal.Tendsto.mul_const hu (b := (r : ℝ≥0∞) + δ)
      (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top r, hδt⟩))
    have h2 := ENNReal.Tendsto.const_mul (a := 2) (h1.add (hdist δ hδ0)) (Or.inr (by simp))
    simpa using h2
  · refine (hbound n r δ).trans ?_
    have h8 : 6 * δ ≤ ε := by
      calc 6 * δ ≤ 8 * (ε / 8) := by
            gcongr
            · norm_num
            · exact min_le_left _ _
        _ = ε := ENNReal.mul_div_cancel (by simp) (by simp)
    calc _ ≤ 2 * (((⨆ x : EuclideanSpace ℝ (Fin d), ν n ((x + ·) ⁻¹' B)) * (r + δ) + 2 * δ) +
          (δ + P {ω | δ ≤ etvDist ((ξ ω ∗ ν n).restrict B)
              ((sampleIntensity ξ P ω • (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict B)})) := by gcongr
      _ = 2 * ((⨆ x : EuclideanSpace ℝ (Fin d), ν n ((x + ·) ⁻¹' B)) * (r + δ) +
          P {ω | δ ≤ etvDist ((ξ ω ∗ ν n).restrict B)
            ((sampleIntensity ξ P ω • (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict B)}) + 6 * δ := by ring
      _ ≤ _ := by gcongr

end Scattering

end Kallenberg.Internal.ParticleSystems
