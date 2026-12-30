/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.MeasurablePathSpaces
public import Kallenberg.Internal.ErgodicTheory.WeakErgodicityEquivalences

/-! # Auxiliary results: Weak ergodicity on a space of paths with measurable shifts

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeakErgodicity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [MeasurableSpace S]

/-- For path laws on a set `U` of paths with measurable shifts, the Markov property at a fixed time
for an invariant event and a past event. -/
private theorem measure_inter_preimage_shift_subtype_eq {U : Set (ℝ≥0 → S)} (hU : IsMeasurablePathSpace U)
    {κ : ℝ≥0 → Kernel S S} {P : Kernel S U}
    (hP : ∀ x, IsPathLaw (fun s t ↦ κ (t - s)) (Measure.dirac x) ((P x).map Subtype.val))
    (x : S) (t : ℝ≥0) {B I : Set U}
    (hB : MeasurableSet[(Filtration.piLE (X := fun _ : ℝ≥0 ↦ S) t).comap Subtype.val] B)
    (hI : MeasurableSet[MeasurableSpace.jointInvariants hU.shift] I) :
    P x (B ∩ I) = ∫⁻ ω in B, P (ω.1 t) I ∂P x := by
  let Q : Kernel S (ℝ≥0 → S) := P.map Subtype.val
  have hQx : ∀ z : S, Q z = (P z).map Subtype.val := fun z ↦
    Kernel.map_apply P measurable_subtype_coe z
  have hQ : ∀ z : S, IsPathLaw (fun s t ↦ κ (t - s)) (Measure.dirac z) (Q z) := fun z ↦ by
    rw [hQx z]
    exact hP z
  obtain ⟨B'', hB'', hBpre⟩ := MeasurableSpace.measurableSet_comap.1 hB
  obtain ⟨hImeas, hIinv⟩ := measurableSet_jointInvariants_iff.1 hI
  obtain ⟨A'', hA'', hApre⟩ := MeasurableSpace.measurableSet_comap.1 hImeas
  have hB''amb : MeasurableSet B'' := (Filtration.piLE (X := fun _ : ℝ≥0 ↦ S)).le t B'' hB''
  have hAinv_pre : (Subtype.val : U → (ℝ≥0 → S)) ⁻¹' (shiftPath t ⁻¹' A'') =
      (Subtype.val : U → (ℝ≥0 → S)) ⁻¹' A'' := by
    have hshift_val : (Subtype.val : U → (ℝ≥0 → S)) ⁻¹' (shiftPath t ⁻¹' A'') =
        (hU.shift t) ⁻¹' ((Subtype.val : U → (ℝ≥0 → S)) ⁻¹' A'') := rfl
    rw [hshift_val, hApre, hIinv t, ← hApre]
  have hL : P x (B ∩ I) = Q x (B'' ∩ shiftPath t ⁻¹' A'') := by
    have hpre : (Subtype.val : U → (ℝ≥0 → S)) ⁻¹' (B'' ∩ shiftPath t ⁻¹' A'') = B ∩ I := by
      rw [Set.preimage_inter, hBpre, hAinv_pre, hApre]
    rw [← hpre, ← Measure.map_apply measurable_subtype_coe (hB''amb.inter (measurable_shiftPath t hA'')),
      ← hQx x]
  have hmarkov : Q x (B'' ∩ shiftPath t ⁻¹' A'') = ∫⁻ ω in B'', Q (ω t) A'' ∂Q x :=
    measure_inter_preimage_shiftPath_eq (μ := κ) (P := Q) hQ x t hB'' hA''
  have hR : ∫⁻ ω in B, P (ω.1 t) I ∂P x = ∫⁻ y in B'', Q (y t) A'' ∂Q x := by
    let f : (ℝ≥0 → S) → ℝ≥0∞ := fun y ↦ Q (y t) A''
    have hf : Measurable f := (Q.measurable_coe hA'').comp (measurable_pi_apply t)
    have hBamb : MeasurableSet B := by
      rw [← hBpre]
      exact measurable_subtype_coe hB''amb
    have hchange : ∫⁻ y in B'', f y ∂Q x = ∫⁻ ω in B, P (ω.1 t) I ∂P x := by
      rw [hQx x, setLIntegral_map hB''amb hf measurable_subtype_coe, hBpre]
      refine setLIntegral_congr_fun hBamb fun z _ ↦ ?_
      simp only [f]
      rw [hQx (z.1 t), Measure.map_apply measurable_subtype_coe hA'', hApre]
    exact hchange.symm
  exact hL.trans (hmarkov.trans hR.symm)

/-- [kallenberg2021], Theorem 26.11, in continuous time: let `U` be a set of paths `ℝ₊ → S` on which
the shifts act measurably, for example the right-continuous paths with left limits in a metrizable
space. For a Markov process with paths in `U`, transition kernels `κ t` and laws `P_x`, these are
equivalent: (i) the invariant σ-field is trivial under `P_μ`, for every initial distribution `μ`;
(ii) `P_μ` is weakly mixing for every `μ`; (iii) every bounded, measurable function with `f = κ_t f`
for all `t` is a constant; (iv) the distance in total variation between `∫_0^1 P_μ ∘ θ_{st}⁻¹ ds`
and `∫_0^1 P_ν ∘ θ_{st}⁻¹ ds` tends to `0` as `t → ∞`, for all `μ` and `ν`. On the set of all paths
the shifts are not jointly measurable, and the equivalence can fail, see
`exists_jointInvariants_trivial_and_not_isWeaklyErgodic`. That the `κ t` form a semigroup follows
from `hP`. -/
theorem isWeaklyErgodic_tfae {U : Set (ℝ≥0 → S)} (hU : IsMeasurablePathSpace U) {κ : ℝ≥0 → Kernel S S} {P : Kernel S U}
    (hP : ∀ x, IsPathLaw (fun s t ↦ κ (t - s)) (Measure.dirac x) ((P x).map Subtype.val)) :
    List.TFAE [
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (A : Set U),
        MeasurableSet[MeasurableSpace.jointInvariants hU.shift] A → (μ.bind P) A = 0 ∨ (μ.bind P) A = 1,
      ∀ (μ : Measure S) [IsProbabilityMeasure μ], IsWeaklyShiftMixing hU.shift (μ.bind P),
      ∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → (∀ t x, f x = (κ t).transitionOp f x) → ∃ c, ∀ x, f x = c,
      IsWeaklyErgodic hU.shift P] := by
  have hPmk : IsMarkovKernel P := ⟨fun x ↦
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1 (hP x).isProbabilityMeasure⟩
  let X : ℝ≥0 → U → S := fun t z ↦ z.1 t
  let 𝓕 : ℝ≥0 → MeasurableSpace U := fun t ↦ (Filtration.piLE (X := fun _ : ℝ≥0 ↦ S) t).comap Subtype.val
  have hX : ∀ t, Measurable (X t) := fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe
  have hX0 : ∀ t ω, X 0 (hU.shift t ω) = X t ω := fun t ω ↦ by
    show (shiftPath t ω.1) 0 = ω.1 t
    simp [shiftPath]
  have h𝓕mono : Monotone 𝓕 := fun a b hab ↦
    MeasurableSpace.comap_mono ((Filtration.piLE (X := fun _ : ℝ≥0 ↦ S)).mono hab)
  have h𝓕m : ⨆ t, 𝓕 t = (inferInstance : MeasurableSpace U) := by
    change ⨆ t, (Filtration.piLE (X := fun _ : ℝ≥0 ↦ S) t).comap Subtype.val =
      (inferInstance : MeasurableSpace (ℝ≥0 → S)).comap Subtype.val
    rw [← MeasurableSpace.comap_iSup, iSup_filtration_piLE]
  have hmap : ∀ t : ℝ≥0, P.map (X t) = κ t := by
    intro t
    refine Kernel.ext fun x ↦ ?_
    have h1 : ((P x).map Subtype.val).map (fun y : ℝ≥0 → S ↦ y t) = κ t x := by
      have hprob : IsProbabilityMeasure ((P x).map Subtype.val) := (hP x).isProbabilityMeasure
      have h := Kallenberg.Internal.Markov.map_eq_bind_initial (μ := κ)
        (P := (P x).map Subtype.val) (X := fun t (y : ℝ≥0 → S) ↦ y t)
        (𝓕 := Filtration.piLE (X := fun _ : ℝ≥0 ↦ S)) (hP x).hasTransitionKernels t
      rw [h] at *
      have hbot : ((P x).map Subtype.val).map (fun y : ℝ≥0 → S ↦ y (0 : ℝ≥0)) = Measure.dirac x := by
        simpa using (hP x).map_bot
      rw [hbot, Measure.dirac_bind (κ t).measurable x]
    rw [Kernel.map_apply _ (hX t), ← h1,
      Measure.map_map (measurable_pi_apply t) measurable_subtype_coe]
    rfl
  have hM : ∀ (x : S) (a : ℝ≥0) ⦃B : Set U⦄, MeasurableSet[𝓕 a] B →
      ∀ ⦃I : Set U⦄, MeasurableSet[MeasurableSpace.jointInvariants hU.shift] I →
      P x (B ∩ I) = ∫⁻ ω in B, P (X a ω) I ∂P x :=
    fun x a B hB I hI ↦ measure_inter_preimage_shift_subtype_eq hU hP x a hB hI
  have hcore := isWeaklyErgodic_comp_tfae (T := hU.shift) (π := id) (ρ := id) (X := X) (P := P) (𝓕 := 𝓕)
    (isMeasurableFlow_shift hU) measurable_id (fun _ _ ↦ rfl) hX hX0 h𝓕mono h𝓕m hM
  simpa only [hmap, id_eq] using hcore

end Kallenberg.Internal.ErgodicTheory
