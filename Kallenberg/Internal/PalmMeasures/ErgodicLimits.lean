/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.SpatialWeak
public import Kallenberg.Internal.PalmMeasures.SpatialStrong
public import Kallenberg.Internal.PalmMeasures.PointWeak
public import Kallenberg.Internal.PalmMeasures.PointStrong
public import Kallenberg.Internal.PalmMeasures.InvariantAgreement
public import Kallenberg.Internal.PalmMeasures.PalmMass
public import Kallenberg.Internal.PalmMeasures.StationaryShifts
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
import Kallenberg.Internal.ErgodicTheory.ShiftTailMixing
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! # Auxiliary results: Four constant limits under joint ergodicity

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- If a probability measure is trivial on the invariant sets of a family, then the conditional
expectation given that invariant σ-field is the constant equal to the integral. -/
private theorem condExp_eq_integral_of_forall_invariants
    {S A : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    (T : A → S → S)
    (hT : ∀ I : Set S, MeasurableSet I → (∀ t, T t ⁻¹' I = I) → μ I = 0 ∨ μ Iᶜ = 0)
    {f : S → ℝ} (hf : Integrable f μ) :
    μ[f | MeasurableSpace.jointInvariants T] =ᵐ[μ] fun _ ↦ ∫ x, f x ∂μ :=
  Kallenberg.Internal.ErgodicTheory.condExp_ae_eq_integral_of_trivial
    (Kallenberg.Internal.ErgodicTheory.jointInvariants_le T) hf fun I hI ↦ by
    obtain ⟨hIm, hIinv⟩ := Kallenberg.measurableSet_jointInvariants_iff.mp hI
    rcases hT I hIm hIinv with h0 | h0
    · exact Or.inl h0
    · exact Or.inr ((prob_compl_eq_zero_iff hIm).1 h0)

/-- The stationarity of the pair follows from the ergodicity of its law under the joint shifts. -/
private theorem isVAddStationaryPair_of_ergodicFamily
    {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T] {d : ℕ}
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    (herg : ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) × T → _)
      (P.map fun ω ↦ (ξ ω, η ω))) :
    IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P := by
  intro t
  let X : Ω → Measure (EuclideanSpace ℝ (Fin d)) × T := fun ω ↦ (ξ ω, η ω)
  have hX : AEMeasurable X P := hξ.measurable.aemeasurable.prodMk hη
  refine ⟨?_, hX, ?_⟩
  · exact ((measurable_vaddPair_const (T := T) t).comp_aemeasurable hX)
  · calc
      P.map (fun ω ↦ Measure.vaddPair t (X ω)) = (P.map X).map (Measure.vaddPair t) := by
        simpa only [Function.comp_def] using
          (AEMeasurable.map_map_of_aemeasurable
            (measurable_vaddPair_const (T := T) t).aemeasurable hX).symm
      _ = P.map X := (herg.measurePreserving t).map_eq

/-- The modified Palm distribution is trivial on the invariant sets of the pair. -/
private theorem modifiedPalmDistribution_measure_eq_zero_or
    {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T] {d : ℕ}
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    [IsProbabilityMeasure P] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    (herg : ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) × T → _)
      (P.map fun ω ↦ (ξ ω, η ω))) :
    ∀ I : Set (Measure (EuclideanSpace ℝ (Fin d)) × T),
      MeasurableSet[Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] I →
      modifiedPalmDistribution ξ η P I = 0 ∨ modifiedPalmDistribution ξ η P Iᶜ = 0 := by
  intro I hI
  obtain ⟨hIm, hIinv⟩ := Kallenberg.measurableSet_jointInvariants_iff.mp hI
  have hQI : modifiedPalmDistribution ξ η P I = (P.map fun ω ↦ (ξ ω, η ω)) I :=
    modifiedPalmDistribution_apply_of_measurableSet_vaddPairInvariants hξ hst hpos hI
  have hQIc : modifiedPalmDistribution ξ η P Iᶜ = (P.map fun ω ↦ (ξ ω, η ω)) Iᶜ :=
    modifiedPalmDistribution_apply_of_measurableSet_vaddPairInvariants hξ hst hpos hI.compl
  rcases herg.measure_eq_zero_or hIm hIinv with h0 | h0
  · exact Or.inl (hQI.trans h0)
  · exact Or.inr (hQIc.trans h0)

set_option linter.style.haveILetI false in
/-- In the ergodic case, the conditional expectation of a bounded measurable function for the
modified Palm distribution, evaluated at the pair, is almost surely its integral. -/
private theorem point_condExp_ae_eq_integral
    {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T] {d : ℕ}
    [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    (herg : ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) × T → _)
      (P.map fun ω ↦ (ξ ω, η ω)))
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    ∀ᵐ ω ∂P, (modifiedPalmDistribution ξ η P)[f |
        Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ ω, η ω) =
      ∫ z, f z ∂(modifiedPalmDistribution ξ η P) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let X : Ω → Measure E × T := fun ω ↦ (ξ ω, η ω)
  let Q : Measure (Measure E × T) := modifiedPalmDistribution ξ η P
  have hX : AEMeasurable X P := by
    simpa only [E, X] using hξ.measurable.aemeasurable.prodMk hη
  have hst : IsVAddStationaryPair E ξ η P := isVAddStationaryPair_of_ergodicFamily hξ hη herg
  have hQprob : IsProbabilityMeasure Q := by
    simpa only [Q] using PalmMass.probability hξ hη hpos
  haveI : IsProbabilityMeasure Q := hQprob
  have hfintQ : Integrable f Q :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs] using hfC z)
  have hQzero : ∀ I : Set (Measure E × T), MeasurableSet I →
      (∀ t : E, Measure.vaddPair t ⁻¹' I = I) → Q I = 0 ∨ Q Iᶜ = 0 := by
    intro I hI hIinv
    exact modifiedPalmDistribution_measure_eq_zero_or hξ hst hpos herg I
      (by simpa only [Measure.vaddPairInvariants] using
        Kallenberg.measurableSet_jointInvariants_iff.mpr ⟨hI, hIinv⟩)
  let g : Measure E × T → ℝ :=
    @MeasureTheory.condExp (Measure E × T) ℝ (Measure.vaddPairInvariants E E T) Prod.instMeasurableSpace _ _ Q f
  have hQcond : g =ᵐ[Q] fun _ ↦ ∫ z, f z ∂Q := by
    simpa only [g, Measure.vaddPairInvariants] using
      condExp_eq_integral_of_forall_invariants (T := (Measure.vaddPair : E → Measure E × T → Measure E × T))
        hQzero hfintQ
  let c : ℝ := ∫ z, f z ∂Q
  have hq : MeasurableSet[Measure.vaddPairInvariants E E T] {z | g z = c} := by
    have hg : StronglyMeasurable[Measure.vaddPairInvariants E E T] g := by
      simpa only [g] using stronglyMeasurable_condExp (μ := Q) (m := Measure.vaddPairInvariants E E T) (f := f)
    change MeasurableSet[Measure.vaddPairInvariants E E T] (g ⁻¹' {c})
    exact hg.measurable (measurableSet_singleton c)
  have hQae : ∀ᵐ z ∂Q, g z = c := by
    filter_upwards [hQcond] with z hz
    simpa only [c] using hz
  have hPae : ∀ᵐ ω ∂P, g (X ω) = c := by
    simpa only [Q] using (InvariantAgreement.events hξ hst hpos hq).1 hQae
  simpa only [g, X, Q, c] using hPae

section PalmAveraging

variable {Ω Ω' T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
  [MeasurableSpace T] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
  {ξ' : Ω' → Measure (EuclideanSpace ℝ (Fin d))} {η' : Ω' → T}
  {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ}

set_option linter.style.haveILetI false in
/-- [kallenberg2021], Theorem 31.6 (i), in the ergodic case: the spatial averages of a bounded
measurable function along the shifts of a modified Palm version converge in probability to the
constant integral of the function for the law of the pair. -/
theorem tendstoInMeasure_average_modifiedPalmVersion_integral [IsProbabilityMeasure P]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    (herg : ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) × T → _)
      (P.map fun ω ↦ (ξ ω, η ω)))
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    (hver : IsModifiedPalmVersion ξ' η' P' ξ η P)
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : Measure.IsAsymptoticallyInvariant μ atTop)
    (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    TendstoInMeasure P' (fun n ω ↦ ⨍ x, f (Measure.vaddPair x (ξ' ω, η' ω)) ∂μ n) atTop
      fun _ ↦ ∫ ω, f (ξ ω, η ω) ∂P := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let X : Ω → Measure E × T := fun ω ↦ (ξ ω, η ω)
  let X' : Ω' → Measure E × T := fun ω ↦ (ξ' ω, η' ω)
  let R : Measure (Measure E × T) := P.map X
  let Q : Measure (Measure E × T) := modifiedPalmDistribution ξ η P
  have hX : AEMeasurable X P := by
    simpa only [E, X] using hξ.measurable.aemeasurable.prodMk hη
  have hst : IsVAddStationaryPair E ξ η P := isVAddStationaryPair_of_ergodicFamily hξ hη herg
  have hRprob : IsProbabilityMeasure R := by
    simpa only [R] using (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  haveI : IsProbabilityMeasure R := hRprob
  have hfintR : Integrable f R :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs] using hfC z)
  let g : Measure E × T → ℝ :=
    @MeasureTheory.condExp (Measure E × T) ℝ (Measure.vaddPairInvariants E E T) Prod.instMeasurableSpace _ _ R f
  have hRcond : g =ᵐ[R] fun _ ↦ ∫ z, f z ∂R := by
    simpa only [g, Measure.vaddPairInvariants] using
      condExp_eq_integral_of_forall_invariants (T := (Measure.vaddPair : E → Measure E × T → Measure E × T))
        (fun I hI hIinv ↦ herg.measure_eq_zero_or hI hIinv) hfintR
  let c : ℝ := ∫ ω, f (ξ ω, η ω) ∂P
  have hcR : (∫ z, f z ∂R) = c := by
    simpa only [R, X, c] using integral_map hX hf.aestronglyMeasurable
  have hq : MeasurableSet[Measure.vaddPairInvariants E E T] {z | g z = c} := by
    have hg : StronglyMeasurable[Measure.vaddPairInvariants E E T] g := by
      simpa only [g] using stronglyMeasurable_condExp (μ := R) (m := Measure.vaddPairInvariants E E T) (f := f)
    change MeasurableSet[Measure.vaddPairInvariants E E T] (g ⁻¹' {c})
    exact hg.measurable (measurableSet_singleton c)
  have hq_amb : MeasurableSet {z | g z = c} :=
    (Kallenberg.measurableSet_jointInvariants_iff.mp (by simpa only [Measure.vaddPairInvariants] using hq)).1
  have hRae : ∀ᵐ z ∂R, g z = c := by
    filter_upwards [hRcond] with z hz
    rwa [hcR] at hz
  have hRae' : ∀ᵐ z ∂Measure.map X P, g z = c := by simpa only [R] using hRae
  have hPae : ∀ᵐ ω ∂P, g (X ω) = c := (ae_map_iff hX hq_amb).1 hRae'
  have hQae : ∀ᵐ z ∂Q, g z = c := by
    simpa only [Q] using (InvariantAgreement.events hξ hst hpos hq).2 hPae
  have hX' : AEMeasurable X' P' := by
    change AEMeasurable (fun ω ↦ (ξ' ω, η' ω)) P'
    exact (show HasLaw (fun ω ↦ (ξ' ω, η' ω)) (modifiedPalmDistribution ξ η P) P' from hver).aemeasurable
  have hmap_eq : P'.map X' = Q := by
    simpa only [X', Q, IsModifiedPalmVersion] using hver.map_eq
  have hQae' : ∀ᵐ z ∂P'.map X', g z = c := by simpa only [hmap_eq] using hQae
  have hP'ae : ∀ᵐ ω ∂P', g (X' ω) = c := (ae_map_iff hX' hq_amb).1 hQae'
  have hconv := tendstoInMeasure_average_modifiedPalmVersion_condExp hξ hst hpos hver hμ hf hfC
  refine TendstoInMeasure.congr_right ?_ hconv
  filter_upwards [hP'ae] with ω hω
  simpa only [X', c] using hω

set_option linter.style.haveILetI false in
/-- [kallenberg2021], Theorem 31.6 (i), in the ergodic case, almost sure convergence for the
averages over convex sets. -/
theorem ae_tendsto_average_modifiedPalmVersion_integral [IsProbabilityMeasure P]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    (herg : ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) × T → _)
      (P.map fun ω ↦ (ξ ω, η ω)))
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    (hver : IsModifiedPalmVersion ξ' η' P' ξ η P)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B)
    (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    ∀ᵐ ω ∂P', Tendsto (fun n ↦ ⨍ x in B n, f (Measure.vaddPair x (ξ' ω, η' ω)) ∂volume) atTop
      (𝓝 (∫ ω, f (ξ ω, η ω) ∂P)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let X : Ω → Measure E × T := fun ω ↦ (ξ ω, η ω)
  let X' : Ω' → Measure E × T := fun ω ↦ (ξ' ω, η' ω)
  let R : Measure (Measure E × T) := P.map X
  let Q : Measure (Measure E × T) := modifiedPalmDistribution ξ η P
  have hX : AEMeasurable X P := by
    simpa only [E, X] using hξ.measurable.aemeasurable.prodMk hη
  have hst : IsVAddStationaryPair E ξ η P := isVAddStationaryPair_of_ergodicFamily hξ hη herg
  have hRprob : IsProbabilityMeasure R := by
    simpa only [R] using (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  haveI : IsProbabilityMeasure R := hRprob
  have hfintR : Integrable f R :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs] using hfC z)
  let g : Measure E × T → ℝ :=
    @MeasureTheory.condExp (Measure E × T) ℝ (Measure.vaddPairInvariants E E T) Prod.instMeasurableSpace _ _ R f
  have hRcond : g =ᵐ[R] fun _ ↦ ∫ z, f z ∂R := by
    simpa only [g, Measure.vaddPairInvariants] using
      condExp_eq_integral_of_forall_invariants (T := (Measure.vaddPair : E → Measure E × T → Measure E × T))
        (fun I hI hIinv ↦ herg.measure_eq_zero_or hI hIinv) hfintR
  let c : ℝ := ∫ ω, f (ξ ω, η ω) ∂P
  have hcR : (∫ z, f z ∂R) = c := by
    simpa only [R, X, c] using integral_map hX hf.aestronglyMeasurable
  have hq : MeasurableSet[Measure.vaddPairInvariants E E T] {z | g z = c} := by
    have hg : StronglyMeasurable[Measure.vaddPairInvariants E E T] g := by
      simpa only [g] using stronglyMeasurable_condExp (μ := R) (m := Measure.vaddPairInvariants E E T) (f := f)
    change MeasurableSet[Measure.vaddPairInvariants E E T] (g ⁻¹' {c})
    exact hg.measurable (measurableSet_singleton c)
  have hq_amb : MeasurableSet {z | g z = c} :=
    (Kallenberg.measurableSet_jointInvariants_iff.mp (by simpa only [Measure.vaddPairInvariants] using hq)).1
  have hRae : ∀ᵐ z ∂R, g z = c := by
    filter_upwards [hRcond] with z hz
    rwa [hcR] at hz
  have hRae' : ∀ᵐ z ∂Measure.map X P, g z = c := by simpa only [R] using hRae
  have hPae : ∀ᵐ ω ∂P, g (X ω) = c := (ae_map_iff hX hq_amb).1 hRae'
  have hQae : ∀ᵐ z ∂Q, g z = c := by
    simpa only [Q] using (InvariantAgreement.events hξ hst hpos hq).2 hPae
  have hX' : AEMeasurable X' P' := by
    change AEMeasurable (fun ω ↦ (ξ' ω, η' ω)) P'
    exact (show HasLaw (fun ω ↦ (ξ' ω, η' ω)) (modifiedPalmDistribution ξ η P) P' from hver).aemeasurable
  have hmap_eq : P'.map X' = Q := by
    simpa only [X', Q, IsModifiedPalmVersion] using hver.map_eq
  have hQae' : ∀ᵐ z ∂P'.map X', g z = c := by simpa only [hmap_eq] using hQae
  have hP'ae : ∀ᵐ ω ∂P', g (X' ω) = c := (ae_map_iff hX' hq_amb).1 hQae'
  have hconv := ae_tendsto_average_modifiedPalmVersion_condExp hξ hst hpos hver hB hf hfC
  filter_upwards [hconv, hP'ae] with ω hlim hω
  change Tendsto (fun n ↦ ⨍ x in B n, f (Measure.vaddPair x (ξ' ω, η' ω)) ∂volume) atTop
    (𝓝 (g (X' ω))) at hlim
  rw [hω] at hlim
  simpa only [c] using hlim

set_option linter.style.haveILetI false in
/-- In the jointly ergodic case of [kallenberg2021], Theorem 31.6 (ii), suppose `0 < ξ̄ < ∞` almost
surely. For bounded measurable `f`, the point averages of `f(θ_{-x} (ξ, η))` with asymptotically
invariant weights converge in probability to the integral of `f` for the modified Palm distribution.
-/
theorem tendstoInMeasure_average_point_integral [IsProbabilityMeasure P]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    (herg : ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) × T → _)
      (P.map fun ω ↦ (ξ ω, η ω)))
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    {p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0} (hp : ∀ n, IsWeightFunction (p n))
    (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (p n x : ℝ≥0∞)) atTop)
    (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    TendstoInMeasure P (fun n ω ↦ ⨍ x, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂(ξ ω).withDensity fun x ↦ (p n x : ℝ≥0∞)) atTop
      fun _ ↦ ∫ z, f z ∂(modifiedPalmDistribution ξ η P) := by
  have hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P :=
    isVAddStationaryPair_of_ergodicFamily hξ hη herg
  have hPae := point_condExp_ae_eq_integral hξ hη herg hpos hf hfC
  have hconv := tendstoInMeasure_average_point_condExp hξ hst hpos hp hinv hf hfC
  exact TendstoInMeasure.congr_right hPae hconv

set_option linter.style.haveILetI false in
/-- In the jointly ergodic case of [kallenberg2021], Theorem 31.6 (ii), suppose `0 < ξ̄ < ∞` almost
surely. For bounded measurable `f`, the point averages of `f(θ_{-x} (ξ, η))` over increasing
bounded, convex Borel sets whose inner radius tends to infinity converge almost surely to the
integral of `f` for the modified Palm distribution. -/
theorem ae_tendsto_average_point_integral [IsProbabilityMeasure P]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    (herg : ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) × T → _)
      (P.map fun ω ↦ (ξ ω, η ω)))
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B)
    (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨍ x in B n, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω) atTop
      (𝓝 (∫ z, f z ∂(modifiedPalmDistribution ξ η P))) := by
  have hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P :=
    isVAddStationaryPair_of_ergodicFamily hξ hη herg
  have hPae := point_condExp_ae_eq_integral hξ hη herg hpos hf hfC
  have hconv := ae_tendsto_average_point_condExp hξ hst hpos hB hf hfC
  filter_upwards [hconv, hPae] with ω hlim hω
  rw [hω] at hlim
  exact hlim

end PalmAveraging

end Kallenberg.Internal.PalmMeasures
