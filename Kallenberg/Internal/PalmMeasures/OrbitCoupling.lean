/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.ErgodicTheory.ShiftCoupling
public import Kallenberg.Internal.PalmMeasures.PairFlow
public import Kallenberg.Internal.PalmMeasures.InvariantAgreement
public import Kallenberg.Internal.PalmMeasures.PalmMass

/-! # Auxiliary results: Two extension couplings and projection

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmShiftCouplings`.

The shifts of the pairs of a boundedly finite measure and a mark form a measurable action of the
group `ℝ^d`, see `PairFlow.flow`. So two random pairs with the same law on the invariant σ-field are
coupled by a random shift, on an extension of the space of the first pair, see
`OrbitCoupling.exists_extension`. The modified Palm version and the original pair have the same law
on this σ-field, see `OrbitCoupling.map_apply_eq`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.PalmMeasures

section Action

variable {T : Type*} [MeasurableSpace T] {d : ℕ} [AddAction (EuclideanSpace ℝ (Fin d)) T]

/-- The σ-field of `ℝ^d`, for the multiplicative notation. -/
local instance orbitCouplingMeasurableSpace : MeasurableSpace (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin d)))

/-- The σ-field of `ℝ^d`, for the multiplicative notation, is the Borel σ-field. -/
local instance orbitCouplingBorelSpace : BorelSpace (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  inferInstanceAs (BorelSpace (EuclideanSpace ℝ (Fin d)))

/-- The space `ℝ^d`, in the multiplicative notation, is second countable. -/
local instance orbitCouplingSecondCountableTopology : SecondCountableTopology (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  inferInstanceAs (SecondCountableTopology (EuclideanSpace ℝ (Fin d)))

/-- The shifts of the pairs with a boundedly finite measure, as an action of `ℝ^d` in the
multiplicative notation. -/
@[instance_reducible]
private noncomputable def orbitCouplingMulAction :
    MulAction (Multiplicative (EuclideanSpace ℝ (Fin d))) (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) where
  smul g y := PairFlow.act g.toAdd y
  one_smul y := by
    change PairFlow.act (0 : EuclideanSpace ℝ (Fin d)) y = y
    have h : Measure.vaddPair (0 : EuclideanSpace ℝ (Fin d)) (PairFlow.incl y) = PairFlow.incl y := by
      simp [Measure.vaddPair, vadd_eq_add]
    rw [PairFlow.act, h, PairFlow.retract_incl]
  mul_smul g g' y := by
    change PairFlow.act (g.toAdd + g'.toAdd) y = PairFlow.act g.toAdd (PairFlow.act g'.toAdd y)
    rw [← PairFlow.retract_incl (PairFlow.act (g.toAdd + g'.toAdd) y), PairFlow.incl_act, ← vaddPair_add, ← PairFlow.incl_act, ← PairFlow.incl_act, PairFlow.retract_incl]

variable [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]

/-- Let `X` and `Y` be random pairs of a measure on `ℝ^d` and a mark, such that the measures are
almost surely boundedly finite. If `X` and `Y` have the same law on the invariant σ-field of the
pairs, then `θ_σ X` has the law of `Y` for some random vector `σ`, defined on an extension of the
space of `X`. -/
theorem OrbitCoupling.exists_extension {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type v}
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : Ω → Measure (EuclideanSpace ℝ (Fin d)) × T}
    {Y : Ω' → Measure (EuclideanSpace ℝ (Fin d)) × T} (hX : AEMeasurable X P) (hY : AEMeasurable Y P')
    (hXb : ∀ᵐ ω ∂P, (X ω).1.IsBoundedlyFinite) (hYb : ∀ᵐ ω ∂P', (Y ω).1.IsBoundedlyFinite)
    (hXY : ∀ I, MeasurableSet[Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] I →
      P.map X I = P'.map Y I) :
    ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω) (σ : Ω₁ → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P ∧ Function.Surjective π ∧ Measurable σ ∧
        IdentDistrib (fun ω ↦ Measure.vaddPair (σ ω) (X (π ω))) Y P₁ P' := by
  let act : MulAction (Multiplicative (EuclideanSpace ℝ (Fin d))) (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :=
    orbitCouplingMulAction
  have hsmul : MeasurableSMul₂ (Multiplicative (EuclideanSpace ℝ (Fin d))) (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :=
    ⟨(PairFlow.flow (d := d) (T := T)).measurable_uncurry.comp measurable_swap⟩
  have hrX : AEMeasurable (fun ω ↦ PairFlow.retract (X ω)) P := PairFlow.measurable_retract.comp_aemeasurable hX
  have hrY : AEMeasurable (fun ω ↦ PairFlow.retract (Y ω)) P' := PairFlow.measurable_retract.comp_aemeasurable hY
  have hiX : ∀ᵐ ω ∂P, PairFlow.incl (hrX.mk _ ω) = X ω := by
    filter_upwards [hrX.ae_eq_mk, hXb] with ω h hb
    rw [← h, PairFlow.incl_retract hb]
  have hiY : ∀ᵐ ω ∂P', PairFlow.incl (hrY.mk _ ω) = Y ω := by
    filter_upwards [hrY.ae_eq_mk, hYb] with ω h hb
    rw [← h, PairFlow.incl_retract hb]
  have hinv : ∀ A, MeasurableSet[MeasurableSpace.invariantsSMul (Multiplicative (EuclideanSpace ℝ (Fin d)))
      (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T)] A → P (hrX.mk _ ⁻¹' A) = P' (hrY.mk _ ⁻¹' A) := by
    intro A hA
    rw [← Kallenberg.jointInvariants_smul] at hA
    obtain ⟨hAm, hAinv⟩ := Kallenberg.measurableSet_jointInvariants_iff.1 hA
    have hA' : MeasurableSet[MeasurableSpace.jointInvariants (PairFlow.act (d := d) (T := T))] A :=
      Kallenberg.measurableSet_jointInvariants_iff.2 ⟨hAm, fun x ↦ hAinv (Multiplicative.ofAdd x)⟩
    have h := hXY _ (PairFlow.pull hA')
    rw [Measure.map_apply_of_aemeasurable hX (PairFlow.measurable_retract hAm), Measure.map_apply_of_aemeasurable hY (PairFlow.measurable_retract hAm)] at h
    have h₁ : P (hrX.mk _ ⁻¹' A) = P (X ⁻¹' (PairFlow.retract ⁻¹' A)) := measure_congr (hrX.ae_eq_mk.symm.preimage A)
    have h₂ : P' (hrY.mk _ ⁻¹' A) = P' (Y ⁻¹' (PairFlow.retract ⁻¹' A)) := measure_congr (hrY.ae_eq_mk.symm.preimage A)
    rw [h₁, h₂, h]
  obtain ⟨Ω₁, m₁, P₁, π, γ, hP₁, hπ, hsurj, hγ, hid⟩ :=
    (Kallenberg.eq_on_invariantsSMul_iff_exists_extension_smul hrX.measurable_mk hrY.measurable_mk).1 hinv
  refine ⟨Ω₁, m₁, P₁, π, fun ω ↦ (γ ω).toAdd, hP₁, hπ, hsurj, hγ, ?_⟩
  have hid' := hid.comp (PairFlow.measurable_incl (d := d) (T := T))
  have hleft : (PairFlow.incl ∘ fun ω ↦ γ ω • hrX.mk _ (π ω)) =ᵐ[P₁] fun ω ↦ Measure.vaddPair (γ ω).toAdd (X (π ω)) := by
    filter_upwards [hπ.quasiMeasurePreserving.ae hiX] with ω h
    change PairFlow.incl (PairFlow.act (γ ω).toAdd (hrX.mk _ (π ω))) = _
    rw [PairFlow.incl_act, h]
  exact ((IdentDistrib.of_ae_eq hid'.aemeasurable_fst hleft).symm.trans hid').trans
    (IdentDistrib.of_ae_eq hid'.aemeasurable_snd hiY)

end Action

section ShiftCoupling

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {T : Type*}
  [MeasurableSpace T] {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T} {ξ' : Ω' → Measure (EuclideanSpace ℝ (Fin d))}
  {η' : Ω' → T}

/-- If the pair `(ξ, η)` is stationary, with `0 < ξ̄ < ∞` almost surely, then a modified Palm
version `(ξ', η')` has the law of `(ξ, η)` on the invariant σ-field of the pairs. -/
theorem OrbitCoupling.map_apply_eq [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) (hver : IsModifiedPalmVersion ξ' η' P' ξ η P)
    {I : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)}
    (hI : MeasurableSet[Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] I) :
    P'.map (fun ω ↦ (ξ' ω, η' ω)) I = P.map (fun ω ↦ (ξ ω, η ω)) I := by
  rw [HasLaw.map_eq hver, modifiedPalmDistribution_apply_of_measurableSet_vaddPairInvariants hξ hst hpos hI]

/-- If the pair `(ξ, η)` is stationary, with `0 < ξ̄ < ∞` almost surely, then the measure `ξ'` of a
modified Palm version `(ξ', η')` is almost surely boundedly finite. -/
theorem OrbitCoupling.ae_isBoundedlyFinite [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) (hver : IsModifiedPalmVersion ξ' η' P' ξ η P) :
    ∀ᵐ ω ∂P', (ξ' ω).IsBoundedlyFinite := by
  have hm : MeasurableSet {z : Measure (EuclideanSpace ℝ (Fin d)) × T | z.1.IsBoundedlyFinite} :=
    measurable_fst BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
  have hinv : MeasurableSet[Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T]
      {z | z.1.IsBoundedlyFinite} :=
    measurableSet_vaddPairInvariants_iff.2 ⟨hm, fun x ↦ Set.ext fun z ↦ PairFlow.isBoundedlyFinite_vaddPair x z⟩
  have h := (InvariantAgreement.events hξ hst hpos hinv).2 hξ.ae_isBoundedlyFinite
  rw [← HasLaw.map_eq hver] at h
  exact (ae_map_iff (HasLaw.aemeasurable hver) hm).1 h

/-- In the setting of [kallenberg2021], Lemma 31.7 (Thorisson), let `(ξ, η)` be stationary, with
`0 < ξ̄ < ∞` almost surely, and let `(ξ', η')` be a modified Palm version. Then `θ_σ (ξ', η')` has
the law of `(ξ, η)` for some random vector `σ` on an extension of the space of `(ξ', η')`, and
`θ_τ (ξ, η)` has the law of `(ξ', η')` for some random vector `τ` on an extension of the space of
`(ξ, η)`. Each extension has a surjective measure-preserving projection. -/
theorem exists_extension_identDistrib_vaddPair_modifiedPalmVersion [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) (hver : IsModifiedPalmVersion ξ' η' P' ξ η P) :
    (∃ (Ω₁ : Type v) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω') (σ : Ω₁ → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P' ∧ Function.Surjective π ∧ Measurable σ ∧
        IdentDistrib (fun ω ↦ Measure.vaddPair (σ ω) (ξ' (π ω), η' (π ω))) (fun ω ↦ (ξ ω, η ω)) P₁ P) ∧
    ∃ (Ω₂ : Type u) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π : Ω₂ → Ω) (τ : Ω₂ → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P₂ ∧ MeasurePreserving π P₂ P ∧ Function.Surjective π ∧ Measurable τ ∧
        IdentDistrib (fun ω ↦ Measure.vaddPair (τ ω) (ξ (π ω), η (π ω))) (fun ω ↦ (ξ' ω, η' ω)) P₂ P' := by
  have hX : AEMeasurable (fun ω ↦ (ξ ω, η ω)) P := (hst 0).aemeasurable_snd
  have hX' : AEMeasurable (fun ω ↦ (ξ' ω, η' ω)) P' := HasLaw.aemeasurable hver
  have hP' : IsProbabilityMeasure P' := isProbabilityMeasure_of_isModifiedPalmVersion hξ hX.snd hpos hver
  have hb := OrbitCoupling.ae_isBoundedlyFinite hξ hst hpos hver
  exact ⟨OrbitCoupling.exists_extension hX' hX hb hξ.ae_isBoundedlyFinite fun _ hI ↦ OrbitCoupling.map_apply_eq hξ hst hpos hver hI,
    OrbitCoupling.exists_extension hX hX' hξ.ae_isBoundedlyFinite hb fun _ hI ↦ (OrbitCoupling.map_apply_eq hξ hst hpos hver hI).symm⟩

/-- For the second coordinate in [kallenberg2021], Lemma 31.7 (Thorisson), `θ_σ η'` has the law of
`η` and `θ_τ η` has the law of `η'`, for some random vectors `σ` and `τ` on extensions of the spaces
of `η'` and `η`, respectively. This follows by taking the second coordinate in
`exists_extension_identDistrib_vaddPair_modifiedPalmVersion`. -/
theorem exists_extension_identDistrib_vadd_modifiedPalmVersion [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) (hver : IsModifiedPalmVersion ξ' η' P' ξ η P) :
    (∃ (Ω₁ : Type v) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω') (σ : Ω₁ → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P' ∧ Function.Surjective π ∧ Measurable σ ∧
        IdentDistrib (fun ω ↦ σ ω +ᵥ η' (π ω)) η P₁ P) ∧
    ∃ (Ω₂ : Type u) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π : Ω₂ → Ω) (τ : Ω₂ → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P₂ ∧ MeasurePreserving π P₂ P ∧ Function.Surjective π ∧ Measurable τ ∧
        IdentDistrib (fun ω ↦ τ ω +ᵥ η (π ω)) η' P₂ P' := by
  obtain ⟨⟨Ω₁, m₁, P₁, π₁, σ, hP₁, hπ₁, hs₁, hσ, h₁⟩, Ω₂, m₂, P₂, π₂, τ, hP₂, hπ₂, hs₂, hτ, h₂⟩ :=
    exists_extension_identDistrib_vaddPair_modifiedPalmVersion hξ hst hpos hver
  exact ⟨⟨Ω₁, m₁, P₁, π₁, σ, hP₁, hπ₁, hs₁, hσ, h₁.comp measurable_snd⟩,
    Ω₂, m₂, P₂, π₂, τ, hP₂, hπ₂, hs₂, hτ, h₂.comp measurable_snd⟩

end ShiftCoupling

end Kallenberg.Internal.PalmMeasures
