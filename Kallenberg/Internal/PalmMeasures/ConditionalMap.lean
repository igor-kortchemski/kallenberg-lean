/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields

/-! # Auxiliary results: Pullback with arbitrary trimmed measures

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.ModifiedPalmLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

namespace ConditionalMap

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
  [AddAction (EuclideanSpace ℝ (Fin d)) T]

/-- The trimmed law of the pair of a random measure and a mark is σ-finite if and only if the
trimmed source law is σ-finite. -/
theorem sigmaFinite_trim_map_iff (hξ : Measurable ξ) (hη : Measurable η)
    (hI : Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T ≤
      (inferInstance : MeasurableSpace (Measure (EuclideanSpace ℝ (Fin d)) × T)))
    (hJ : (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap
      (fun ω ↦ (ξ ω, η ω)) ≤ m) :
    SigmaFinite ((P.map fun ω ↦ (ξ ω, η ω)).trim hI) ↔
      SigmaFinite (P.trim hJ) := by
  let X : Ω → Measure (EuclideanSpace ℝ (Fin d)) × T := fun ω ↦ (ξ ω, η ω)
  have hX : Measurable X := hξ.prodMk hη
  have hX_I : Measurable[
      (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap X,
      Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] X :=
    comap_measurable (m := Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) T) X
  constructor
  · intro hR
    have : SigmaFinite ((P.map X).trim hI) := hR
    rw [sigmaFinite_iff]
    refine ⟨{
      set := fun n ↦ X ⁻¹' spanningSets ((P.map X).trim hI) n
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ ?_
      spanning := ?_ }⟩
    · have hA_meas_I : MeasurableSet[
          Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T]
          (spanningSets ((P.map X).trim hI) n) :=
        measurableSet_spanningSets _ n
      have hA_meas : MeasurableSet (spanningSets ((P.map X).trim hI) n) := hI _ hA_meas_I
      have hB_meas : MeasurableSet[
          (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap X]
          (X ⁻¹' spanningSets ((P.map X).trim hI) n) :=
        hX_I hA_meas_I
      rw [trim_measurableSet_eq hJ hB_meas, ← Measure.map_apply hX hA_meas,
        ← trim_measurableSet_eq hI hA_meas_I]
      exact measure_spanningSets_lt_top _ n
    · rw [← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ]
  · intro hP
    have : SigmaFinite (P.trim hJ) := hP
    have hB_meas : ∀ n, MeasurableSet[
        (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap X]
        (spanningSets (P.trim hJ) n) := fun n ↦ measurableSet_spanningSets _ n
    choose A hA_meas hA_pre using fun n ↦ (MeasurableSpace.measurableSet_comap (f := X)).mp (hB_meas n)
    rw [sigmaFinite_iff]
    refine ⟨{
      set := fun n ↦ A n ∪ (⋃ k, A k)ᶜ
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ ?_
      spanning := ?_ }⟩
    · have hC_meas_I : MeasurableSet[
          Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T]
          (A n ∪ (⋃ k, A k)ᶜ) :=
        (hA_meas n).union (MeasurableSet.iUnion hA_meas).compl
      have hC_meas : MeasurableSet (A n ∪ (⋃ k, A k)ᶜ) := hI _ hC_meas_I
      have hpre : X ⁻¹' (A n ∪ (⋃ k, A k)ᶜ) = spanningSets (P.trim hJ) n := by
        rw [Set.preimage_union, Set.preimage_compl, Set.preimage_iUnion]
        simp_rw [hA_pre]
        rw [iUnion_spanningSets, Set.compl_univ, Set.union_empty]
      rw [trim_measurableSet_eq hI hC_meas_I, Measure.map_apply hX hC_meas, hpre,
        ← trim_measurableSet_eq hJ (hB_meas n)]
      exact measure_spanningSets_lt_top _ n
    · apply Set.eq_univ_of_forall
      intro z
      by_cases hz : ∃ k, z ∈ A k
      · obtain ⟨k, hk⟩ := hz
        exact Set.mem_iUnion.mpr ⟨k, Or.inl hk⟩
      · refine Set.mem_iUnion.mpr ⟨0, Or.inr ?_⟩
        simp only [Set.mem_compl_iff, Set.mem_iUnion]
        exact hz

end ConditionalMap

section Target

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- The limit in 31.6 (i), read under the law of `(ξ, η)`. The conditional expectation of `f` for
the law of `(ξ, η)`, given the invariant σ-field, taken at `(ξ, η)`, is almost surely
`E(f(ξ, η) | 𝓘_{ξ,η})`. -/
theorem condExp_map_vaddPairInvariants_ae_eq_condExp_comap [AddAction (EuclideanSpace ℝ (Fin d)) T]
    (hξ : Measurable ξ) (hη : Measurable η) {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ}
    (hf : AEStronglyMeasurable f (P.map fun ω ↦ (ξ ω, η ω))) :
    (fun ω ↦ (P.map fun ω ↦ (ξ ω, η ω))[f |
      Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ ω, η ω)) =ᵐ[P]
      P[fun ω ↦ f (ξ ω, η ω) |
        (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap fun ω ↦ (ξ ω, η ω)] := by
  let X : Ω → Measure (EuclideanSpace ℝ (Fin d)) × T := fun ω ↦ (ξ ω, η ω)
  have hX : Measurable X := hξ.prodMk hη
  have hI : Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T ≤
      (inferInstance : MeasurableSpace (Measure (EuclideanSpace ℝ (Fin d)) × T)) :=
    Kallenberg.Internal.ErgodicTheory.jointInvariants_le _
  have hJ : (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap X ≤ m :=
    (MeasurableSpace.comap_mono hI).trans hX.comap_le
  have hσ : SigmaFinite ((P.map X).trim hI) ↔ SigmaFinite (P.trim hJ) :=
    ConditionalMap.sigmaFinite_trim_map_iff hξ hη hI hJ
  by_cases hPσ : SigmaFinite (P.trim hJ)
  · have : SigmaFinite (P.trim hJ) := hPσ
    have hRσ : SigmaFinite ((P.map X).trim hI) := hσ.mpr hPσ
    by_cases hfi : Integrable (fun ω ↦ f (X ω)) P
    · have : SigmaFinite ((P.map X).trim hI) := hRσ
      have hfiR : Integrable f (P.map X) :=
        (integrable_map_measure hf hX.aemeasurable).mpr hfi
      have hcond_meas_R : AEStronglyMeasurable ((P.map X)[f |
          Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T])
          (P.map X) :=
        integrable_condExp.1
      have hcond_int_P : Integrable (fun ω ↦ (P.map X)[f |
          Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (X ω)) P :=
        (integrable_map_measure hcond_meas_R hX.aemeasurable).mp integrable_condExp
      have hX_I : Measurable[
          (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap X,
          Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] X :=
        comap_measurable (m := Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) T) X
      have hcond_meas_J : AEStronglyMeasurable[
          (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap X]
          (fun ω ↦ (P.map X)[f |
            Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (X ω)) P :=
        ((stronglyMeasurable_condExp (m := Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d)) T)).comp_measurable hX_I).aestronglyMeasurable
      have hset {s : Set Ω} (hs : MeasurableSet[
          (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap X] s) :
          ∫ x in s, (P.map X)[f |
            Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (X x) ∂P =
          ∫ x in s, f (X x) ∂P := by
        obtain ⟨A, hA_I, rfl⟩ := (MeasurableSpace.measurableSet_comap (f := X)).mp hs
        have hA_amb : MeasurableSet A := hI A hA_I
        calc
          ∫ x in X ⁻¹' A, (P.map X)[f |
              Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (X x) ∂P
              = ∫ y in A, (P.map X)[f |
                  Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] y
                  ∂(P.map X) :=
                (setIntegral_map hA_amb hcond_meas_R hX.aemeasurable).symm
          _ = ∫ y in A, f y ∂(P.map X) :=
                setIntegral_condExp hI hfiR hA_I
          _ = ∫ x in X ⁻¹' A, f (X x) ∂P :=
                setIntegral_map hA_amb hf hX.aemeasurable
      exact ae_eq_condExp_of_forall_setIntegral_eq hJ hfi (fun _ _ _ ↦ hcond_int_P.integrableOn)
        (fun s hs _ ↦ hset hs) hcond_meas_J
    · have hniR : ¬ Integrable f (P.map X) := fun h ↦
        hfi ((integrable_map_measure hf hX.aemeasurable).mp h)
      have hL : (P.map X)[f |
          Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] = 0 :=
        condExp_of_not_integrable hniR
      have hR : P[fun ω ↦ f (X ω) |
          (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap X] = 0 :=
        condExp_of_not_integrable hfi
      dsimp only [X] at hL hR ⊢
      rw [hL, hR]
      exact EventuallyEq.rfl
  · have hRσ : ¬ SigmaFinite ((P.map X).trim hI) := fun h ↦ hPσ (hσ.mp h)
    have hL : (P.map X)[f |
        Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] = 0 :=
      condExp_of_not_sigmaFinite hI hRσ
    have hR : P[fun ω ↦ f (X ω) |
        (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap X] = 0 :=
      condExp_of_not_sigmaFinite hJ hPσ
    dsimp only [X] at hL hR ⊢
    rw [hL, hR]
    exact EventuallyEq.rfl

end Target

end Kallenberg.Internal.PalmMeasures
