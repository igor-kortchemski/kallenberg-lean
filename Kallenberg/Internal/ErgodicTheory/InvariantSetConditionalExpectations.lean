/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.InvariantFunctions
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
public import Kallenberg.Internal.ErgodicTheory.FlowInvariantSigmaFields
public import Kallenberg.Internal.ErgodicTheory.StationaryProcess
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Auxiliary results

Almost invariant and exactly invariant sets give the same conditional expectations.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftInvariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- Let `𝓖₁ ≤ 𝓖₂ ≤ m`, and let every `𝓖₂`-measurable set be almost everywhere equal to a
`𝓖₁`-measurable one. Then the conditional expectations of every real function given `𝓖₁` and given
`𝓖₂` are almost everywhere equal. -/
theorem condExp_eq_of_forall_measurableSet_ae_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {𝓖₁ 𝓖₂ : MeasurableSpace Ω} (h₁₂ : 𝓖₁ ≤ 𝓖₂) (h₂ : 𝓖₂ ≤ m)
    (h : ∀ s, MeasurableSet[𝓖₂] s → ∃ t, MeasurableSet[𝓖₁] t ∧ s =ᵐ[P] t) (g : Ω → ℝ) :
    P[g | 𝓖₁] =ᵐ[P] P[g | 𝓖₂] := by
  have h₁ : 𝓖₁ ≤ m := h₁₂.trans h₂
  by_cases hg : Integrable g P
  · refine ae_eq_condExp_of_forall_setIntegral_eq h₂ hg ?_ ?_ ?_
    · intro s _ _
      exact integrable_condExp.integrableOn
    · intro s hs _
      rcases h s hs with ⟨t, ht, hst⟩
      calc
        ∫ x in s, (P[g | 𝓖₁]) x ∂P = ∫ x in t, (P[g | 𝓖₁]) x ∂P := setIntegral_congr_set hst
        _ = ∫ x in t, g x ∂P := setIntegral_condExp h₁ hg ht
        _ = ∫ x in s, g x ∂P := setIntegral_congr_set hst.symm
    · exact ((stronglyMeasurable_condExp (μ := P) (f := g) (m := 𝓖₁)).mono h₁₂).aestronglyMeasurable
  · rw [condExp_of_not_integrable (μ := P) (m := 𝓖₁) (f := g) hg,
      condExp_of_not_integrable (μ := P) (m := 𝓖₂) (f := g) hg]

/-- [kallenberg2021], Lemma 25.4 for flows on `ℝ^d`: for a measurable flow `T` with times in
`EuclideanSpace ℝ (Fin d)` and a σ-finite measure `μ`, every measurable almost invariant set is
`μ`-a.e. equal to a measurable exactly invariant set. -/
theorem exists_measurableSet_jointInvariants_ae_eq_of_forall_preimage_ae_eq {d : ℕ} {S : Type*}
    [MeasurableSpace S] {T : EuclideanSpace ℝ (Fin d) → S → S} (hT : IsMeasurableFlow T)
    {μ : Measure S} [SFinite μ] {A : Set S} (hA : MeasurableSet A)
    (hA_ae : ∀ s, T s ⁻¹' A =ᵐ[μ] A) :
    ∃ I, MeasurableSet[MeasurableSpace.jointInvariants T] I ∧ A =ᵐ[μ] I := by
  let E := EuclideanSpace ℝ (Fin d)
  let I : Set S := {x : S | ∀ᵐ s ∂(volume : Measure E), T s x ∈ A}
  have hIeq : I = {x : S | volume ((Prod.mk x) ⁻¹' {p : S × E | T p.2 p.1 ∉ A}) = 0} := by
    ext x
    change (∀ᵐ s ∂(volume : Measure E), T s x ∈ A) ↔
      volume ((Prod.mk x) ⁻¹' {p : S × E | T p.2 p.1 ∉ A}) = 0
    have hset : {s : E | ¬ T s x ∈ A} =
        (Prod.mk x) ⁻¹' {p : S × E | T p.2 p.1 ∉ A} := by
      ext s
      simp
    rw [ae_iff, hset]
  have hI_meas : MeasurableSet I := by
    rw [hIeq]
    have hcompl_meas : MeasurableSet {p : S × E | T p.2 p.1 ∉ A} :=
      (hT.measurable_uncurry hA).compl
    have hfn : Measurable fun x : S => volume ((Prod.mk x) ⁻¹' {p : S × E | T p.2 p.1 ∉ A}) :=
      measurable_measure_prodMk_left (ν := (volume : Measure E)) hcompl_meas
    exact hfn (measurableSet_singleton 0)
  have hI_inv : ∀ u : E, T u ⁻¹' I = I := by
    intro u
    ext x
    change (∀ᵐ s ∂(volume : Measure E), T s (T u x) ∈ A) ↔
      ∀ᵐ s ∂(volume : Measure E), T s x ∈ A
    have hfun : (fun s : E => T s (T u x) ∈ A) = fun s : E => T (s + u) x ∈ A := by
      funext s
      rw [show T s (T u x) = T (s + u) x from (congrFun (hT.add s u) x).symm]
    rw [hfun]
    exact ae_add_right_iff (ν := (volume : Measure E)) (p := fun k : E => T k x ∈ A) u
  have hI_joint : MeasurableSet[MeasurableSpace.jointInvariants T] I := by
    rw [measurableSet_jointInvariants_iff]
    exact ⟨hI_meas, hI_inv⟩
  have hI_ae : A =ᵐ[μ] I := by
    have h_forall_s : ∀ᵐ s ∂(volume : Measure E), ∀ᵐ x ∂μ, (T s x ∈ A ↔ x ∈ A) :=
      Filter.Eventually.of_forall fun s => by
        simpa only [Set.mem_preimage] using EventuallyEqSet.mem_iff (hA_ae s)
    have hp_meas : MeasurableSet {z : S × E | T z.2 z.1 ∈ A ↔ z.1 ∈ A} := by
      have h1 : MeasurableSet {z : S × E | T z.2 z.1 ∈ A} :=
        hT.measurable_uncurry hA
      have h2 : MeasurableSet {z : S × E | z.1 ∈ A} :=
        hA.preimage measurable_fst
      have heq : {z : S × E | T z.2 z.1 ∈ A ↔ z.1 ∈ A} =
          ({z : S × E | T z.2 z.1 ∈ A} ∩ {z : S × E | z.1 ∈ A}) ∪
            (({z : S × E | T z.2 z.1 ∈ A})ᶜ ∩ ({z : S × E | z.1 ∈ A})ᶜ) := by
        ext z
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
        tauto
      rw [heq]
      exact (h1.inter h2).union (h1.compl.inter h2.compl)
    have h_all : ∀ᵐ x ∂μ, ∀ᵐ s ∂(volume : Measure E), (T s x ∈ A ↔ x ∈ A) :=
      (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure E)) hp_meas).2 h_forall_s
    rw [eventuallyEqSet_iff]
    refine h_all.mono fun x hx => ?_
    constructor
    · intro hxA
      change ∀ᵐ s ∂(volume : Measure E), T s x ∈ A
      exact hx.mono fun s hs => hs.mpr hxA
    · intro hxI
      by_contra hxA
      have hnotmem : ∀ᵐ s ∂(volume : Measure E), T s x ∉ A :=
        hx.mono fun s hs hTA => hxA (hs.mp hTA)
      have hzero_mem : volume {s : E | T s x ∈ A} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        exact hnotmem
      have hzero_notmem : volume {s : E | T s x ∉ A} = 0 := by
        have hmem : ∀ᵐ s ∂(volume : Measure E), T s x ∈ A := by
          simpa only [I, Set.mem_ofPred_eq] using hxI
        rw [ae_iff] at hmem
        simpa only [Set.mem_ofPred_eq] using hmem
      have hle : volume (Set.univ : Set E) ≤
          volume {s : E | T s x ∈ A} + volume {s : E | T s x ∉ A} := by
        have huniv : (Set.univ : Set E) = {s : E | T s x ∈ A} ∪ {s : E | T s x ∉ A} := by
          ext s
          simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
          by_cases h : T s x ∈ A <;> simp [h]
        rw [huniv]
        exact measure_union_le _ _
      rw [hzero_mem, hzero_notmem, add_zero] at hle
      have hvol_ne : volume (Set.univ : Set E) ≠ 0 :=
        isOpen_univ.measure_ne_zero (volume : Measure E) Set.univ_nonempty
      exact hvol_ne (nonpos_iff_eq_zero.mp hle)
  exact ⟨I, hI_joint, hI_ae⟩

/-- Used for [kallenberg2021], Corollary 25.18: a measurable function that is almost everywhere
invariant under every map `T s` is measurable for `measurableJointAEInvariants T μ`. -/
theorem measurable_measurableJointAEInvariants {A S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    {T : A → S → S} {μ : Measure S} {f : S → U}
    (hf : Measurable f) (h : ∀ s, f ∘ T s =ᵐ[μ] f) :
    Measurable[MeasurableSpace.measurableJointAEInvariants T μ] f := by
  intro B hB
  rw [MeasurableSpace.measurableJointAEInvariants, MeasurableSpace.measurableSet_inf]
  refine ⟨hf hB, ?_⟩
  change NullMeasurableSet (f ⁻¹' B) μ ∧ ∀ s, T s ⁻¹' (f ⁻¹' B) =ᵐ[μ] f ⁻¹' B
  refine ⟨(hf hB).nullMeasurableSet, fun s => ?_⟩
  simpa only [Set.preimage_comp] using (h s).preimage B

/-- Used for [kallenberg2021], Corollary 25.18: for a measurable flow on `ℝ^d` and a finite measure,
the conditional expectations given the measurable almost invariant sets and given the exactly
invariant sets are almost everywhere equal. -/
theorem condExp_measurableJointAEInvariants_eq_condExp_jointInvariants {d : ℕ} {S : Type*}
    [MeasurableSpace S] {T : EuclideanSpace ℝ (Fin d) → S → S} (hT : IsMeasurableFlow T)
    {μ : Measure S} [IsFiniteMeasure μ] (g : S → ℝ) :
    μ[g | MeasurableSpace.measurableJointAEInvariants T μ] =ᵐ[μ]
      μ[g | MeasurableSpace.jointInvariants T] := by
  refine (condExp_eq_of_forall_measurableSet_ae_eq (P := μ)
    (𝓖₁ := MeasurableSpace.jointInvariants T)
    (𝓖₂ := MeasurableSpace.measurableJointAEInvariants T μ) ?_ ?_ ?_ g).symm
  · intro I hI
    rw [MeasurableSpace.measurableJointAEInvariants, MeasurableSpace.measurableSet_inf]
    rw [measurableSet_jointInvariants_iff] at hI
    refine ⟨hI.1, ?_⟩
    change NullMeasurableSet I μ ∧ ∀ s, T s ⁻¹' I =ᵐ[μ] I
    refine ⟨hI.1.nullMeasurableSet, fun s => ?_⟩
    rw [hI.2 s]
  · rw [MeasurableSpace.measurableJointAEInvariants]
    exact inf_le_left
  · intro s hs
    rw [MeasurableSpace.measurableJointAEInvariants, MeasurableSpace.measurableSet_inf] at hs
    have hs_ae : ∀ t, T t ⁻¹' s =ᵐ[μ] s := hs.2.2
    exact exists_measurableSet_jointInvariants_ae_eq_of_forall_preimage_ae_eq hT hs.1 hs_ae

/-- Check of `processInvariants`: for a stationary sequence, it gives the same conditional
expectations as the exactly invariant σ-field. -/
theorem condExp_processInvariants_nat {S : Type*} [MeasurableSpace S] {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n)) (hst : IsStationaryProcess X P) (g : Ω → ℝ) :
    P[g | processInvariants X P] =ᵐ[P]
      P[g | (MeasurableSpace.invariants (shiftPath 1 : (ℕ → S) → ℕ → S)).comap fun ω n ↦ X n ω] := by
  let path : Ω → ℕ → S := fun ω n => X n ω
  let Q : Measure (ℕ → S) := P.map path
  have hpath_meas : Measurable path := measurable_pi_iff.mpr hX
  have hQmp : MeasurePreserving (shiftPath 1 : (ℕ → S) → ℕ → S) Q Q :=
    IsStationaryProcess.measurePreserving_shiftPath hst
  let 𝓖₁ : MeasurableSpace Ω :=
    (MeasurableSpace.invariants (shiftPath 1 : (ℕ → S) → ℕ → S)).comap path
  let 𝓖₂ : MeasurableSpace Ω := processInvariants X P
  have h₁₂ : 𝓖₁ ≤ 𝓖₂ := by
    intro B hB
    rcases hB with ⟨I, hI, rfl⟩
    refine ⟨I, ?_, rfl⟩
    rw [MeasurableSpace.measurableJointAEInvariants, MeasurableSpace.measurableSet_inf]
    rw [MeasurableSpace.measurableSet_invariants] at hI
    refine ⟨hI.1, hI.1.nullMeasurableSet, fun n => ?_⟩
    have hfixed : Function.IsFixedPt (Set.preimage (shiftPath 1 : (ℕ → S) → ℕ → S)) I := hI.2
    have hback : shiftPath (S := S) n ⁻¹' I = I := by
      have hiter := hfixed.preimage_iterate n
      rw [shiftPath_iterate n] at hiter
      exact hiter
    rw [hback]
  have hcover : ∀ s, MeasurableSet[𝓖₂] s → ∃ t, MeasurableSet[𝓖₁] t ∧ s =ᵐ[P] t := by
    intro B hB
    rcases hB with ⟨A, hA, rfl⟩
    rw [MeasurableSpace.measurableJointAEInvariants, MeasurableSpace.measurableSet_inf] at hA
    have hA_ae1 : shiftPath (S := S) 1 ⁻¹' A =ᵐ[Q] A := hA.2.2 1
    have hA_aeinv : MeasurableSet[MeasurableSpace.aeInvariants (shiftPath 1 : (ℕ → S) → ℕ → S) Q] A :=
      ⟨hA.1.nullMeasurableSet, hA_ae1⟩
    have hcomp :=
      Kallenberg.Internal.ErgodicTheory.aeInvariants_eq_completionWithin hQmp.quasiMeasurePreserving
    rw [hcomp] at hA_aeinv
    change ∃ I : Set (ℕ → S),
      MeasurableSet[MeasurableSpace.invariants (shiftPath 1 : (ℕ → S) → ℕ → S)] I ∧ A =ᵐ[Q] I at hA_aeinv
    rcases hA_aeinv with ⟨I, hI, hAI⟩
    refine ⟨path ⁻¹' I, ⟨I, hI, rfl⟩, ?_⟩
    exact (hpath_meas.quasiMeasurePreserving P).preimage_ae_eq hAI
  have h₂ : 𝓖₂ ≤ m := by
    have hle : MeasurableSpace.measurableJointAEInvariants (fun t : ℕ => shiftPath (S := S) t) Q ≤
        (inferInstance : MeasurableSpace (ℕ → S)) := by
      rw [MeasurableSpace.measurableJointAEInvariants]
      exact inf_le_left
    exact (MeasurableSpace.comap_mono hle).trans hpath_meas.comap_le
  exact (condExp_eq_of_forall_measurableSet_ae_eq h₁₂ h₂ hcover g).symm

end Kallenberg.Internal.ErgodicTheory
