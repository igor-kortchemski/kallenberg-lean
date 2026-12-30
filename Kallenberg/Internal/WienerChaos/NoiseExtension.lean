/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
public import Kallenberg.Internal.WienerChaos.CompletionNoise
public import Kallenberg.Internal.WienerChaos.GaussianClosure
public import Kallenberg.Internal.WienerChaos.NoiseDifference
import Kallenberg.BrownianCalculus.DefinitionChecks
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Probability.Independence.Basic

/-! # Auxiliary results: Extension by the orthogonal residual

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`.

A centered Gaussian process with the covariance `⟪φ s, φ t⟫` is realized as an isonormal process on
the closed span of the vectors `φ t` in the completion of the space. An independent isonormal
process, evaluated at the orthogonal residual, extends it to the whole space. -/

@[expose] public section

open MeasureTheory ProbabilityTheory UniformSpace

universe u v

namespace Kallenberg.Internal.WienerChaos.NoiseExtension

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The projections of a family of vectors to its closed span have a dense span in this closed span.
-/
private theorem topologicalClosure_span_projection_eq_top {T : Type*} (j : T → E) (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (hK : K = (Submodule.span ℝ (Set.range j)).topologicalClosure) :
    (Submodule.span ℝ (Set.range fun t ↦ K.orthogonalProjectionOnto (j t))).topologicalClosure = ⊤ := by
  refine Submodule.dense_iff_topologicalClosure_eq_top.1 fun k ↦ ?_
  have hk : (k : E) ∈ closure (Submodule.span ℝ (Set.range j) : Set E) := by
    rw [← Submodule.topologicalClosure_coe, ← hK]
    exact k.2
  have h1 := image_closure_subset_closure_image K.orthogonalProjectionOnto.continuous (Set.mem_image_of_mem _ hk)
  rw [K.orthogonalProjectionOnto_mem_subspace_eq_self k] at h1
  refine closure_mono ?_ h1
  have h2 := Submodule.image_span_subset_span K.orthogonalProjectionOnto.toLinearMap (Set.range j)
  rw [← Set.range_comp] at h2
  exact h2

/-- The inner product is the sum of the inner products of the projections and of the residuals. -/
private theorem inner_projection_add_inner_residual (K : Submodule ℝ E) [K.HasOrthogonalProjection] (y z : E) :
    inner ℝ (K.orthogonalProjectionOnto y) (K.orthogonalProjectionOnto z) + inner ℝ (y - K.starProjection y) (z - K.starProjection z) =
      inner ℝ y z := by
  have h1 := K.starProjection_inner_eq_zero y _ (K.starProjection_apply_mem z)
  have h2 := K.starProjection_inner_eq_zero z _ (K.starProjection_apply_mem y)
  rw [inner_sub_left] at h1 h2
  rw [Submodule.coe_inner, K.coe_orthogonalProjectionOnto_apply, K.coe_orthogonalProjectionOnto_apply, inner_sub_left, inner_sub_right,
    inner_sub_right]
  rw [real_inner_comm, real_inner_comm (K.starProjection y) (K.starProjection z)] at h2
  linarith

end Projection

/-- If the covariance of a centered Gaussian process `X` is `⟪φ s, φ t⟫` for vectors `φ t` of a real
inner product space `H`, then on an extension of the probability space there is an isonormal
Gaussian process `ζ` on `H` with `X t = ζ (φ t)` almost surely, for every `t`. -/
theorem exists_extension_isIsonormal_ae_eq {T : Type*} {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) {φ : T → H}
    (hφ : ∀ s t, cov[X s, X t; P] = inner ℝ (φ s) (φ t)) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ζ : H → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ h, Measurable (ζ h)) ∧ IsIsonormal ζ P' ∧
        ∀ t, ∀ᵐ ω ∂P', X t (π ω) = ζ (φ t) ω := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let j : T → Completion H := fun t ↦ (φ t : Completion H)
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℝ (Completion H), K = (Submodule.span ℝ (Set.range j)).topologicalClosure := ⟨_, rfl⟩
  have hKc : CompleteSpace K := by
    rw [hK]
    exact completeSpace_coe_iff_isComplete.2 (Submodule.isClosed_topologicalClosure _).isComplete
  have hj (t : T) : K.starProjection (j t) = j t := by
    refine Submodule.starProjection_eq_self_iff.2 ?_
    rw [hK]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t, rfl⟩)
  -- The process on the closed span, on the given probability space.
  obtain ⟨A, hA, hAm, hAX⟩ := GaussianClosure.realize hX h0 (fun t ↦ K.orthogonalProjectionOnto (j t))
    (topologicalClosure_span_projection_eq_top j K hK) (fun s t ↦ by
      rw [Submodule.coe_inner, K.coe_orthogonalProjectionOnto_apply, K.coe_orthogonalProjectionOnto_apply, hj, hj, hφ s t]
      exact (Completion.inner_coe _ _).symm)
  -- The independent noise on the completion.
  obtain ⟨ρ, hρ, hW⟩ := CompletionNoise.noise H
  obtain ⟨hA', hW'⟩ := CompletionNoise.lift hA hW
  have hi : IndepFun (fun (ω : Ω × ((ℝ × Completion H) → ℝ)) k ↦ A k ω.1) (fun ω (h : Completion H) ↦ ω.2 (0, h)) (P.prod ρ) :=
    indepFun_prod (X := fun ω k ↦ A k ω) (Y := fun (w : (ℝ × Completion H) → ℝ) (h : Completion H) ↦ w (0, h))
      (measurable_pi_iff.2 hAm) (measurable_pi_iff.2 fun h ↦ measurable_pi_apply (0, h))
  have hD := NoiseDifference.pair hA' hW' hi
  let g : H → WithLp 2 (K × Completion H) := fun h ↦
    WithLp.toLp 2 (K.orthogonalProjectionOnto (h : Completion H), (h : Completion H) - K.starProjection (h : Completion H))
  refine ⟨Ω × ((ℝ × Completion H) → ℝ), inferInstance, P.prod ρ, Prod.fst,
    fun h ω ↦ A (K.orthogonalProjectionOnto (h : Completion H)) ω.1 - ω.2 (0, (h : Completion H) - K.starProjection (h : Completion H)),
    inferInstance, measurePreserving_fst, fun ω ↦ ⟨(ω, 0), rfl⟩, fun h ↦ ?_, ⟨?_, fun h ↦ ?_, fun h k ↦ ?_⟩, fun t ↦ ?_⟩
  · exact ((hAm _).comp measurable_fst).sub ((measurable_pi_apply _).comp measurable_snd)
  · exact hD.isGaussianProcess.comp_right g
  · exact hD.integral_eval (g h)
  · refine (hD.covariance_eval (g h) (g k)).trans ?_
    rw [WithLp.prod_inner_apply]
    exact (inner_projection_add_inner_residual K _ _).trans (Completion.inner_coe h k)
  · have h1 : ∀ᵐ w ∂ρ, w ((0 : ℝ), (0 : Completion H)) = 0 := by
      simpa using (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hW 0 0 0 0).1
    have h2 := (measurePreserving_fst (μ := P) (ν := ρ)).quasiMeasurePreserving.ae (hAX t)
    have h3 := (measurePreserving_snd (μ := P) (ν := ρ)).quasiMeasurePreserving.ae h1
    filter_upwards [h2, h3] with ω h4 h5
    have h6 : (φ t : Completion H) - K.starProjection (φ t : Completion H) = 0 := sub_eq_zero.2 (hj t).symm
    rw [h6, h5, sub_zero]
    exact h4.symm

end Kallenberg.Internal.WienerChaos.NoiseExtension

namespace Kallenberg.Internal.WienerChaos

/-- If the covariance of a centered Gaussian process `X` is `⟪φ s, φ t⟫` for vectors `φ t` of a real
inner product space `H`, then on an extension of the probability space there is an isonormal
Gaussian process `ζ` on `H` with `X t = ζ (φ t)` almost surely, for every `t`. -/
alias exists_extension_isIsonormal_ae_eq := NoiseExtension.exists_extension_isIsonormal_ae_eq

end Kallenberg.Internal.WienerChaos
