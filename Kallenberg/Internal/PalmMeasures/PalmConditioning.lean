/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.AverageKernels
-- `import all` for the private `lintegral_restrict_ae_eq_lintegral_palmMeasureOnMap`
import all Kallenberg.Internal.PalmMeasures.AverageKernels
public import Kallenberg.Internal.PalmMeasures.InvariantAgreement
public import Kallenberg.Internal.PalmMeasures.InvariantIntensity
public import Kallenberg.Internal.PalmMeasures.PalmMass
import Kallenberg.Internal.PalmMeasures.StationaryShifts
import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
import Kallenberg.Internal.Exchangeability.SecondMomentTightness
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Basic.ENNReal.Inv

/-! # Auxiliary results: Extended conditional expectation under the Palm law

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.ModifiedPalmLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### Helpers -/

/-- If two measures have the same trim on a σ-field, then every nonnegative function measurable for
that σ-field has the same integral for both measures. -/
private theorem lintegral_eq_of_trim_eq {α : Type*} {m m0 : MeasurableSpace α} {μ ν : Measure α}
    (hm : m ≤ m0) (htrim : μ.trim hm = ν.trim hm) {g : α → ℝ≥0∞} (hg : Measurable[m] g) :
    ∫⁻ a, g a ∂μ = ∫⁻ a, g a ∂ν := by
  calc
    ∫⁻ a, g a ∂μ = ∫⁻ a, g a ∂(μ.trim hm) := (lintegral_trim hm hg).symm
    _ = ∫⁻ a, g a ∂(ν.trim hm) := by rw [htrim]
    _ = ∫⁻ a, g a ∂ν := lintegral_trim hm hg

/-- The invariant σ-field of pairs of a measure and a mark, for Euclidean shifts. -/
private noncomputable abbrev vaddPairInvEuclidean (d : ℕ) (T : Type*) [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] :
    MeasurableSpace (Measure (EuclideanSpace ℝ (Fin d)) × T) :=
  Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T

section Target

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- [kallenberg2021], Theorem 31.6: the conditional expectation of `f` for the modified Palm
distribution, given the invariant σ-field, taken at `(ξ, η)`, is almost surely
`E(∫_{[0,1)^d} f(θ_{-x} (ξ, η)) ξ(dx) | 𝓘_{ξ,η}) / ξ̄`. -/
theorem condLExp_modifiedPalmDistribution_ae_eq_div_sampleIntensity [IsProbabilityMeasure P]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hf : Measurable f) :
    (fun ω ↦ (modifiedPalmDistribution ξ η P)⁻[f |
      Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ ω, η ω)) =ᵐ[P]
      fun ω ↦ P⁻[fun ω ↦ ∫⁻ x in euclideanCube 1, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω |
        (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap fun ω ↦ (ξ ω, η ω)] ω /
          sampleIntensity ξ P ω := by
  let X : Ω → Measure (EuclideanSpace ℝ (Fin d)) × T := fun ω ↦ (ξ ω, η ω)
  let C : Set (EuclideanSpace ℝ (Fin d)) := euclideanCube 1
  let s : Ω → ℝ≥0∞ := sampleIntensity ξ P
  let g : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞ :=
    (modifiedPalmDistribution ξ η P)⁻[f | vaddPairInvEuclidean d T]
  let H : Ω → ℝ≥0∞ :=
    fun ω ↦ ∫⁻ x in C, f (Measure.vaddPair (-x) (X ω)) ∂ξ ω
  let Hm : Ω → ℝ≥0∞ :=
    fun ω ↦ ∫⁻ z, f z ∂palmMeasureOnMap (T := T) C ((ξ ω).boundedlyFiniteVersion, η ω)
  have hX : Measurable X := hξ.measurable.prodMk hη
  have hI : vaddPairInvEuclidean d T ≤ (inferInstance : MeasurableSpace (Measure (EuclideanSpace ℝ (Fin d)) × T)) :=
    Kallenberg.Internal.ErgodicTheory.jointInvariants_le
      (Measure.vaddPair : EuclideanSpace ℝ (Fin d) →
        Measure (EuclideanSpace ℝ (Fin d)) × T → Measure (EuclideanSpace ℝ (Fin d)) × T)
  have hJ : (vaddPairInvEuclidean d T).comap X ≤ m := (MeasurableSpace.comap_mono hI).trans hX.comap_le
  have hQ : IsProbabilityMeasure (modifiedPalmDistribution ξ η P) :=
    PalmMass.probability hξ hη.aemeasurable hpos
  have hC : MeasurableSet C :=
    Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1
  have htrim : (modifiedPalmDistribution ξ η P).trim hI = (P.map X).trim hI := by
    refine @Measure.ext _ (vaddPairInvEuclidean d T) _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq hI hA, trim_measurableSet_eq hI hA]
    exact modifiedPalmDistribution_apply_of_measurableSet_vaddPairInvariants hξ hst hpos hA
  have hg_meas_I : Measurable[vaddPairInvEuclidean d T] g :=
    measurable_condLExp (vaddPairInvEuclidean d T) (modifiedPalmDistribution ξ η P) f
  have hg_meas : Measurable g := hg_meas_I.mono hI le_rfl
  have hL_meas : Measurable[(vaddPairInvEuclidean d T).comap X] (fun ω ↦ g (X ω)) :=
    hg_meas_I.comp (comap_measurable (m := vaddPairInvEuclidean d T) X)
  have hs_meas_J : Measurable[(vaddPairInvEuclidean d T).comap X] s := by
    simpa only [X, s] using
      (InvariantIntensity.intensityMeas (P := P) (ξ := ξ) (η := η))
  have hsinv_J : Measurable[(vaddPairInvEuclidean d T).comap X] (fun ω ↦ (s ω)⁻¹) := measurable_inv.comp hs_meas_J
  have hHm_meas : Measurable Hm := by
    have hpair : Measurable fun ω : Ω ↦ ((ξ ω).boundedlyFiniteVersion, η ω) :=
      (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable).prodMk hη
    have hcomp : Measurable fun p : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T ↦
        ∫⁻ z, f z ∂palmMeasureOnMap (T := T) C p :=
      (Measure.measurable_lintegral hf).comp (measurable_palmMeasureOnMap (T := T) hC)
    exact hcomp.comp hpair
  have hH_eq : H =ᵐ[P] Hm := by
    simpa only [H, Hm, C, X] using
      lintegral_restrict_ae_eq_lintegral_palmMeasureOnMap (P := P) hξ (B := C) (f := f) hf
  have hsmul_eq : (fun ω ↦ (s ω)⁻¹ * H ω) =ᵐ[P] fun ω ↦ (s ω)⁻¹ * Hm ω := by
    filter_upwards [hH_eq] with ω hω
    rw [hω]
  have htest : ∀ A, MeasurableSet[vaddPairInvEuclidean d T] A →
      ∫⁻ ω in X ⁻¹' A, g (X ω) ∂P =
        ∫⁻ ω in X ⁻¹' A, (fun ω ↦ (s ω)⁻¹ * H ω) ω ∂P := by
    intro A hA
    have hA_iff := Kallenberg.measurableSet_jointInvariants_iff.mp hA
    have hA_meas : MeasurableSet A := hA_iff.1
    have hA_inv : ∀ x, Measure.vaddPair x ⁻¹' A = A := hA_iff.2
    have hApre_meas : MeasurableSet (X ⁻¹' A) := hX hA_meas
    calc
      ∫⁻ ω in X ⁻¹' A, g (X ω) ∂P
          = ∫⁻ ω, (X ⁻¹' A).indicator (fun ω ↦ g (X ω)) ω ∂P :=
              (lintegral_indicator hApre_meas (fun ω ↦ g (X ω))).symm
      _ = ∫⁻ ω, (A.indicator g) (X ω) ∂P := by
              refine lintegral_congr fun ω ↦ ?_
              by_cases hω : X ω ∈ A <;> simp [Set.indicator, hω]
      _ = ∫⁻ z, (A.indicator g) z ∂(P.map X) :=
              (lintegral_map (hg_meas.indicator hA_meas) hX).symm
      _ = ∫⁻ z, (A.indicator g) z ∂(modifiedPalmDistribution ξ η P) :=
              (lintegral_eq_of_trim_eq hI htrim (hg_meas_I.indicator hA)).symm
      _ = ∫⁻ z in A, g z ∂(modifiedPalmDistribution ξ η P) :=
              lintegral_indicator hA_meas g
      _ = ∫⁻ z in A, f z ∂(modifiedPalmDistribution ξ η P) := by
              exact setLIntegral_condLExp hI (modifiedPalmDistribution ξ η P) f hA
      _ = ∫⁻ z, (A.indicator f) z ∂(modifiedPalmDistribution ξ η P) :=
              (lintegral_indicator hA_meas f).symm
      _ = ∫⁻ ω, (s ω)⁻¹ * ∫⁻ x in C,
            (A.indicator f) (Measure.vaddPair (-x) (X ω)) ∂ξ ω ∂P := by
              simpa only [s, C, X] using
                (lintegral_modifiedPalmDistribution (P := P) (ξ := ξ) (η := η)
                  hξ hη.aemeasurable (hf.indicator hA_meas))
      _ = ∫⁻ ω, (X ⁻¹' A).indicator (fun ω ↦ (s ω)⁻¹ * H ω) ω ∂P := by
              refine lintegral_congr fun ω ↦ ?_
              by_cases hω : X ω ∈ A
              · have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦
                    (A.indicator f) (Measure.vaddPair (-x) (X ω))) =
                    fun x ↦ f (Measure.vaddPair (-x) (X ω)) := by
                  funext x
                  have hx : Measure.vaddPair (-x) (X ω) ∈ A :=
                    (Set.ext_iff.1 (hA_inv (-x)) (X ω)).mpr hω
                  simp [Set.indicator, hx]
                have hmem : ω ∈ X ⁻¹' A := hω
                simp only [Set.indicator_of_mem hmem, hcongr, H]
              · have hzero : (fun x : EuclideanSpace ℝ (Fin d) ↦
                    (A.indicator f) (Measure.vaddPair (-x) (X ω))) = 0 := by
                  funext x
                  have hx : Measure.vaddPair (-x) (X ω) ∉ A := fun h ↦
                    hω ((Set.ext_iff.1 (hA_inv (-x)) (X ω)).mp h)
                  simp [Set.indicator, hx]
                have hmem : ω ∉ X ⁻¹' A := hω
                simp only [Set.indicator_of_notMem hmem, hzero, lintegral_zero_fun, mul_zero]
      _ = ∫⁻ ω in X ⁻¹' A, (fun ω ↦ (s ω)⁻¹ * H ω) ω ∂P :=
              lintegral_indicator hApre_meas _
  have hL_eq : (fun ω ↦ g (X ω)) =ᵐ[P]
      P⁻[fun ω ↦ (s ω)⁻¹ * Hm ω | (vaddPairInvEuclidean d T).comap X] := by
    refine ae_eq_condLExp hJ P (fun ω ↦ (s ω)⁻¹ * Hm ω) hL_meas ?_
    intro B hB
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    calc
      ∫⁻ ω in X ⁻¹' A, g (X ω) ∂P
          = ∫⁻ ω in X ⁻¹' A, (fun ω ↦ (s ω)⁻¹ * H ω) ω ∂P := htest A hA
      _ = ∫⁻ ω in X ⁻¹' A, (fun ω ↦ (s ω)⁻¹ * Hm ω) ω ∂P :=
            setLIntegral_congr_fun_ae (hX (hI A hA))
              (hsmul_eq.mono fun ω hω _ ↦ hω)
  have hW_eq : (fun ω ↦ (s ω)⁻¹ * P⁻[Hm | (vaddPairInvEuclidean d T).comap X] ω) =ᵐ[P]
      P⁻[fun ω ↦ (s ω)⁻¹ * Hm ω | (vaddPairInvEuclidean d T).comap X] := by
    have hPcond_J : Measurable[(vaddPairInvEuclidean d T).comap X] P⁻[Hm | (vaddPairInvEuclidean d T).comap X] := measurable_condLExp ((vaddPairInvEuclidean d T).comap X) P Hm
    have hW_meas : Measurable[(vaddPairInvEuclidean d T).comap X] (fun ω ↦ (s ω)⁻¹ * P⁻[Hm | (vaddPairInvEuclidean d T).comap X] ω) :=
      hsinv_J.mul hPcond_J
    refine ae_eq_condLExp hJ P (fun ω ↦ (s ω)⁻¹ * Hm ω) hW_meas ?_
    intro B hB
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    let w : Ω → ℝ≥0∞ := (X ⁻¹' A).indicator fun ω ↦ (s ω)⁻¹
    have hw_meas : Measurable[(vaddPairInvEuclidean d T).comap X] w := hsinv_J.indicator ⟨A, hA, rfl⟩
    have hlin := Kallenberg.Internal.Exchangeability.lintegral_mul_condLExp hJ P hHm_meas hw_meas
    have hleft : ∫⁻ ω, w ω * P⁻[Hm | (vaddPairInvEuclidean d T).comap X] ω ∂P =
        ∫⁻ ω in X ⁻¹' A, (fun ω ↦ (s ω)⁻¹ * P⁻[Hm | (vaddPairInvEuclidean d T).comap X] ω) ω ∂P := by
      rw [← lintegral_indicator (hX (hI A hA)) (fun ω ↦ (s ω)⁻¹ * P⁻[Hm | (vaddPairInvEuclidean d T).comap X] ω)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ X ⁻¹' A <;> simp [w, Set.indicator, hω]
    have hright : ∫⁻ ω, w ω * Hm ω ∂P =
        ∫⁻ ω in X ⁻¹' A, (fun ω ↦ (s ω)⁻¹ * Hm ω) ω ∂P := by
      rw [← lintegral_indicator (hX (hI A hA)) (fun ω ↦ (s ω)⁻¹ * Hm ω)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ X ⁻¹' A <;> simp [w, Set.indicator, hω]
    exact hleft.symm.trans (hlin.trans hright)
  have hcond_eq : P⁻[H | (vaddPairInvEuclidean d T).comap X] =ᵐ[P] P⁻[Hm | (vaddPairInvEuclidean d T).comap X] := condLExp_congr_ae hH_eq
  have hR_eq : (fun ω ↦ P⁻[H | (vaddPairInvEuclidean d T).comap X] ω / s ω) =ᵐ[P]
      fun ω ↦ (s ω)⁻¹ * P⁻[Hm | (vaddPairInvEuclidean d T).comap X] ω := by
    filter_upwards [hcond_eq] with ω hω
    rw [ENNReal.div_eq_inv_mul, hω]
  have hmain : (fun ω ↦ g (X ω)) =ᵐ[P] fun ω ↦ P⁻[H | (vaddPairInvEuclidean d T).comap X] ω / s ω :=
    hL_eq.trans (hW_eq.symm.trans hR_eq.symm)
  simpa only [vaddPairInvEuclidean, g, X, H, s, C] using hmain

end Target

end Kallenberg.Internal.PalmMeasures
