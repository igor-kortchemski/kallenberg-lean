/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsScattering
public import Kallenberg.Internal.ParticleSystems.ProjectionSpace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Auxiliary results: Full rank and transversality

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.FlatGeometry`: independent
standard Gaussian vectors are almost surely linearly independent, and the subspace that they
generate is almost surely transverse to a given subspace of complementary or smaller dimension. -/

@[expose] public section

open MeasureTheory ProbabilityTheory AffineSubspace Submodule

namespace Kallenberg.Internal.ParticleSystems.GaussianFrames

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {k : ℕ} [MeasurableSpace E] [BorelSpace E]

/-- A proper linear subspace is a null set of the standard Gaussian measure. -/
private theorem ae_notMem_of_ne_top {W : Submodule ℝ E} (hW : W ≠ ⊤) :
    ∀ᵐ x ∂(stdGaussian E), x ∉ W := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp hW)
  have hL : innerSL ℝ w ≠ 0 := fun h ↦ hw0 <| by
    have := congrArg (fun f : StrongDual ℝ E ↦ f w) h
    simpa using this
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ w)
  have hvar : (Var[innerSL ℝ w; stdGaussian E]).toNNReal ≠ 0 := by
    rw [variance_dual_stdGaussian, Ne, Real.toNNReal_eq_zero, not_le]
    exact pow_pos (norm_pos_iff.mpr hL) 2
  have hnull : NullSingletonClass ((stdGaussian E).map (innerSL ℝ w)) := by
    rw [hmap]
    exact nullSingletonClass_gaussianReal hvar
  have hae := ae_of_ae_map (innerSL ℝ w).continuous.aemeasurable
    (Measure.ae_ne ((stdGaussian E).map (innerSL ℝ w)) 0)
  filter_upwards [hae] with x hx hxW
  exact hx ((Submodule.mem_orthogonal' W w).mp hw x hxW)

/-- The images of `n` independent standard Gaussian vectors under a surjective linear map onto a
space of dimension at least `n` are almost surely linearly independent. -/
private theorem ae_linearIndependent_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E →L[ℝ] F) (hf : Function.Surjective f) (n : ℕ)
    (hn : n ≤ Module.finrank ℝ F) :
    ∀ᵐ v ∂(Measure.pi fun _ : Fin n ↦ stdGaussian E), LinearIndependent ℝ (f ∘ v) := by
  induction n with
  | zero => exact ae_of_all _ fun v ↦ linearIndependent_empty_type
  | succ n ih =>
    have hmeas : MeasurableSet
        {p : E × (Fin n → E) | LinearIndependent ℝ (f ∘ (Fin.cons p.1 p.2 : Fin (n + 1) → E))} := by
      have hcont : Continuous
          fun p : E × (Fin n → E) ↦ f ∘ (Fin.cons p.1 p.2 : Fin (n + 1) → E) := by
        refine continuous_pi fun i ↦ f.continuous.comp ?_
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa using continuous_fst
        · simp only [Fin.cons_succ]
          exact (continuous_apply j).comp continuous_snd
      exact (isOpen_setOfPred_linearIndependent.preimage hcont).measurableSet
    have hprod : ∀ᵐ p ∂((stdGaussian E).prod (Measure.pi fun _ : Fin n ↦ stdGaussian E)),
        LinearIndependent ℝ (f ∘ (Fin.cons p.1 p.2 : Fin (n + 1) → E)) := by
      rw [Measure.ae_prod_iff_ae_ae hmeas, Measure.ae_ae_comm hmeas]
      filter_upwards [ih (Nat.le_of_succ_le hn)] with v hv
      have hW : (Submodule.span ℝ (Set.range (f ∘ v))).comap (f : E →ₗ[ℝ] F) ≠ ⊤ := by
        intro htop
        have hspan : Submodule.span ℝ (Set.range (f ∘ v)) = ⊤ := by
          refine eq_top_iff.mpr fun y _ ↦ ?_
          obtain ⟨x, rfl⟩ := hf y
          have hx : x ∈ (Submodule.span ℝ (Set.range (f ∘ v))).comap (f : E →ₗ[ℝ] F) :=
            htop ▸ Submodule.mem_top
          exact hx
        have hcard := finrank_span_eq_card hv
        rw [hspan, finrank_top, Fintype.card_fin] at hcard
        omega
      filter_upwards [ae_notMem_of_ne_top hW] with x hx
      have hcons : f ∘ (Fin.cons x v : Fin (n + 1) → E) = Fin.cons (f x) (f ∘ v) := by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      rw [hcons]
      exact hv.finCons hx
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ stdGaussian E) 0
    filter_upwards [hmp.quasiMeasurePreserving.ae hprod] with v hv
    have hv' : (Fin.cons (v 0) (fun j ↦ v (Fin.succ j)) : Fin (n + 1) → E) = v :=
      Fin.cons_self_tail v
    rw [← hv']
    exact hv

/-- If `k ≤ dim E`, then `k` independent standard Gaussian vectors are almost surely linearly
independent. -/
theorem frames (hk : k ≤ Module.finrank ℝ E) :
    ∀ᵐ v ∂(Measure.pi fun _ : Fin k ↦ stdGaussian E), LinearIndependent ℝ v :=
  ae_linearIndependent_comp (ContinuousLinearMap.id ℝ E) Function.surjective_id k hk

omit [MeasurableSpace E] [BorelSpace E] in
/-- The linear subspaces of dimension `k` that are transverse to a given subspace form an open set.
-/
private theorem isOpen_disjoint (H : Submodule ℝ E) :
    IsOpen {V : Grassmannian E k | Disjoint V.toSubmodule H} := by
  have hproj : Continuous (Grassmannian.projection (E := E) (k := k)) :=
    (MetricSpace.isometry_induced _ Submodule.Grassmannian.projection_injective).continuous
  have hcont : Continuous fun V : Grassmannian E k ↦
      (ContinuousLinearMap.id ℝ E - V.projection) ∘L H.subtypeL :=
    (continuous_const.sub hproj).clm_comp continuous_const
  convert ContinuousLinearMap.isOpen_injective.preimage hcont using 1
  ext V
  have hiff (x : E) : x - V.projection x = 0 ↔ x ∈ V.toSubmodule := by
    rw [sub_eq_zero, eq_comm]
    exact Submodule.starProjection_eq_self_iff
  change Disjoint V.toSubmodule H ↔
    Function.Injective ((ContinuousLinearMap.id ℝ E - V.projection) ∘L H.subtypeL)
  rw [injective_iff_map_eq_zero, Submodule.disjoint_def]
  constructor
  · intro h x hx
    exact Subtype.ext (h x ((hiff x).mp hx) x.2)
  · intro h x hxV hxH
    exact congrArg Subtype.val (h ⟨x, hxH⟩ ((hiff x).mpr hxV))

/-- If `dim H + k ≤ dim E`, then almost every linear subspace of dimension `k`, for the uniform
measure, meets `H` only at `0`. -/
theorem transverse (H : Submodule ℝ E) (h : Module.finrank ℝ H + k ≤ Module.finrank ℝ E) :
    ∀ᵐ V ∂Grassmannian.uniformMeasure E k, Disjoint V.toSubmodule H := by
  have hker : (Hᗮ.orthogonalProjectionOnto : E →L[ℝ] Hᗮ).ker = H := by
    rw [Submodule.ker_orthogonalProjectionOnto, Submodule.orthogonal_orthogonal]
  have hsurj : Function.Surjective (Hᗮ.orthogonalProjectionOnto : E →L[ℝ] Hᗮ) := fun y ↦
    ⟨y, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have hrank : k ≤ Module.finrank ℝ Hᗮ := by
    have := H.finrank_add_finrank_orthogonal
    omega
  have hae := ae_linearIndependent_comp _ hsurj k hrank
  have hS : MeasurableSet {v : Fin k → E | LinearIndependent ℝ v} :=
    isOpen_setOfPred_linearIndependent.measurableSet
  have hsub : ∀ᵐ v ∂((Measure.pi fun _ : Fin k ↦ stdGaussian E).comap
      (Subtype.val : {v : Fin k → E // LinearIndependent ℝ v} → Fin k → E)),
      LinearIndependent ℝ ((Hᗮ.orthogonalProjectionOnto : E →L[ℝ] Hᗮ) ∘ v.1) := by
    refine ae_of_ae_map measurable_subtype_coe.aemeasurable
      (p := fun v ↦ LinearIndependent ℝ ((Hᗮ.orthogonalProjectionOnto : E →L[ℝ] Hᗮ) ∘ v)) ?_
    have hmap := map_comap_subtype_coe hS (Measure.pi fun _ : Fin k ↦ stdGaussian E)
    exact hmap ▸ ae_restrict_of_ae hae
  rw [Grassmannian.uniformMeasure, ae_map_iff ProjectionSpace.continuous_span.measurable.aemeasurable
    (isOpen_disjoint H).measurableSet]
  filter_upwards [hsub] with v hv
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range v.1)) ≤
      Module.finrank ℝ ((Submodule.span ℝ (Set.range v.1)).map
        ((Hᗮ.orthogonalProjectionOnto : E →L[ℝ] Hᗮ) : E →ₗ[ℝ] Hᗮ)) := by
    rw [Submodule.map_span, ← Set.range_comp, finrank_span_eq_card v.2]
    exact (finrank_span_eq_card hv).ge
  have hdisj := Submodule.disjoint_ker_of_finrank_le _ hle
  exact hker ▸ hdisj

end Kallenberg.Internal.ParticleSystems.GaussianFrames
