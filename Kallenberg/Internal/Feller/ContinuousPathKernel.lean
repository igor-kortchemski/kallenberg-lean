/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.DiffusionLocality

/-! # Auxiliary results ([kallenberg2021], 17.24: the canonical Feller diffusion)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Diffusion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

/-- A kernel whose laws give outer measure zero to `Γᶜ` lifts uniquely to a kernel on the subtype
`Γ`, with the same pushforward along the inclusion. -/
theorem existsUnique_kernel_map_val {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {Γ : Set β}
    (Q : Kernel α β) (hΓ : ∀ x, Q x Γᶜ = 0) :
    ∃! Q' : Kernel α Γ, Q'.map Subtype.val = Q := by
  have himage (x : α) (s : Set Γ) (hs : MeasurableSet s) :
      NullMeasurableSet (Subtype.val '' s) (Q x) := by
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    rw [Set.image_preimage_eq_inter_range, Subtype.range_val]
    have hnull : Q x (B ∩ Γᶜ) = 0 := measure_mono_null Set.inter_subset_right (hΓ x)
    have hae : B =ᵐ[Q x] (B ∩ Γ) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null ?_ hnull, ?_⟩
      · intro y hy
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff] at hy ⊢
        exact ⟨hy.1, fun hΓy ↦ hy.2 ⟨hy.1, hΓy⟩⟩
      · have hempty : (B ∩ Γ) \ B = ∅ := Set.sdiff_eq_empty.2 Set.inter_subset_left
        rw [hempty]; simp
    exact hB.nullMeasurableSet.congr hae
  have hcomap_apply (x : α) (B : Set β) (hB : MeasurableSet B) :
      Measure.comap (Subtype.val : Γ → β) (Q x) (Subtype.val ⁻¹' B) = Q x B := by
    rw [Measure.comap_preimage (Subtype.val : Γ → β) (Q x) Subtype.val_injective measurable_subtype_coe
      (fun s hs ↦ himage x s hs) hB, Subtype.range_val]
    exact measure_inter_conull (hΓ x)
  have hmeas : Measurable fun x ↦ Measure.comap (Subtype.val : Γ → β) (Q x) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    have h : (fun x ↦ Measure.comap (Subtype.val : Γ → β) (Q x) (Subtype.val ⁻¹' B)) = fun x ↦ Q x B :=
      funext fun x ↦ hcomap_apply x B hB
    rw [h]
    exact Q.measurable_coe hB
  let Q' : Kernel α Γ := ⟨fun x ↦ Measure.comap (Subtype.val : Γ → β) (Q x), hmeas⟩
  refine ⟨Q', ?_, ?_⟩
  · refine Kernel.ext fun x ↦ Measure.ext fun B hB ↦ ?_
    rw [Kernel.map_apply' Q' measurable_subtype_coe x hB]
    exact hcomap_apply x B hB
  · intro Q'' hQ''
    refine Kernel.ext fun x ↦ Measure.ext fun s hs ↦ ?_
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    change Q'' x (Subtype.val ⁻¹' B) = Measure.comap (Subtype.val : Γ → β) (Q x) (Subtype.val ⁻¹' B)
    rw [hcomap_apply x B hB]
    calc Q'' x (Subtype.val ⁻¹' B)
        = (Q'' x).map Subtype.val B := (Measure.map_apply measurable_subtype_coe hB).symm
      _ = (Q''.map Subtype.val) x B := by rw [Kernel.map_apply Q'' measurable_subtype_coe x]
      _ = Q x B := by rw [hQ'']

section Target

variable {d : ℕ} [MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin d)))]
  [BorelSpace (OnePoint (EuclideanSpace ℝ (Fin d)))]
  {T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
  {Q : Kernel (OnePoint (EuclideanSpace ℝ (Fin d))) (FellerPath (EuclideanSpace ℝ (Fin d)))}

/-- [kallenberg2021], Theorem 17.24, closing sentences: if the generator is local on `Ĉ^∞`, the
canonical space can be replaced by the set of paths that are continuous on `[0, ζ)`. The laws `P_x`
come from a unique kernel to this smaller space. The coordinate process on it is called a canonical
Feller diffusion. -/
theorem existsUnique_kernel_continuousOn (hQ : IsFellerFamily T Q)
    (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain)
    (hloc : (semigroupGenerator T).IsLocalOnSmooth) :
    ∃! Q' : Kernel (OnePoint (EuclideanSpace ℝ (Fin d)))
        {x : FellerPath (EuclideanSpace ℝ (Fin d)) // ContinuousOn x.1 {t : ℝ≥0 | (t : WithTop ℝ≥0) < terminalTime x.1}},
      Q'.map Subtype.val = Q := by
  have hΓ : ∀ x : OnePoint (EuclideanSpace ℝ (Fin d)),
      Q x {y : FellerPath (EuclideanSpace ℝ (Fin d)) |
        ContinuousOn y.1 {t : ℝ≥0 | (t : WithTop ℝ≥0) < terminalTime y.1}}ᶜ = 0 := by
    intro x
    have h1 := (ae_continuousOn_iff_isLocalOnSmooth hQ hD).2 hloc (Measure.dirac x)
    rw [Measure.dirac_bind Q.measurable, ae_iff] at h1
    simpa only [Set.compl_ofPred] using h1
  exact existsUnique_kernel_map_val Q hΓ

end Target

end Kallenberg.Internal.Feller
