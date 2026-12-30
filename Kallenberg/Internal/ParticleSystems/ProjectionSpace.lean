/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsScattering
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Trace
import Mathlib.Order.Filter.Map
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Separation.Hausdorff

/-! # Auxiliary results: Compact projection model and frame map

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.FlatGeometry`. -/

@[expose] public section

open Filter
open scoped Topology RealInnerProductSpace

namespace Kallenberg.Internal.ParticleSystems

open AffineSubspace Submodule

section ProjectionSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- The range of the projection map from the Grassmannian is the set of symmetric idempotent
continuous endomorphisms of trace `k`. -/
theorem ProjectionSpace.range_projection :
    Set.range (Grassmannian.projection (E := E) (k := k)) =
      {p | p ∘L p = p ∧ (p : E →ₗ[ℝ] E).IsSymmetric ∧
        LinearMap.trace ℝ E (p : E →ₗ[ℝ] E) = k} := by
  ext p
  constructor
  · rintro ⟨V, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · ext x
      exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem V.1 x)
    · exact Submodule.starProjection_isSymmetric V.1
    · have hproj : LinearMap.IsProj V.1 (V.projection : E →ₗ[ℝ] E) :=
        { map_mem := fun x => Submodule.starProjection_apply_mem V.1 x
          map_id := fun x hx => Submodule.starProjection_eq_self_iff.mpr hx }
      have htr := LinearMap.IsProj.trace hproj
      rw [V.2] at htr
      exact htr
  · rintro ⟨hcomp, hsym, htrace⟩
    let q : E →ₗ[ℝ] E := (p : E →ₗ[ℝ] E)
    have hidemp : IsIdempotentElem q := by
      rw [IsIdempotentElem]
      ext x
      change q (q x) = q x
      have := congrArg (fun f : E →L[ℝ] E => f x) hcomp
      simpa [q, ContinuousLinearMap.comp_apply] using this
    have hsymproj : q.IsSymmetricProjection := ⟨hidemp, hsym⟩
    obtain ⟨horth, hq⟩ :=
      LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hsymproj
    have hproj : LinearMap.IsProj (LinearMap.range q) q :=
      (LinearMap.isProj_range_iff_isIdempotentElem q).mpr hidemp
    have htrproj := LinearMap.IsProj.trace hproj
    have hfin : Module.finrank ℝ (LinearMap.range q) = k := by
      have hcast : (Module.finrank ℝ (LinearMap.range q) : ℝ) = (k : ℝ) := by
        rw [← htrproj, htrace]
      exact Nat.cast_injective hcast
    refine ⟨⟨LinearMap.range q, hfin⟩, ?_⟩
    ext x
    exact congrArg (fun f : E →ₗ[ℝ] E => f x) hq.symm

/-- The space `Φ_k` of the linear subspaces of dimension `k` is compact. -/
theorem compactSpace_grassmannian : CompactSpace (Grassmannian E k) := by
  have hiso : Isometry (Grassmannian.projection (E := E) (k := k)) :=
    MetricSpace.isometry_induced _ Submodule.Grassmannian.projection_injective
  have hembed : Topology.IsEmbedding (Grassmannian.projection (E := E) (k := k)) :=
    hiso.isEmbedding
  rw [← isCompact_univ_iff, hembed.isCompact_iff, Set.image_univ, ProjectionSpace.range_projection]
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · have hcomp : IsClosed {p : E →L[ℝ] E | p ∘L p = p} := by
      exact isClosed_eq (Continuous.clm_comp continuous_id continuous_id) continuous_id
    have hsym : IsClosed {p : E →L[ℝ] E | (p : E →ₗ[ℝ] E).IsSymmetric} := by
      have hset : {p : E →L[ℝ] E | (p : E →ₗ[ℝ] E).IsSymmetric} =
          ⋂ (x : E), ⋂ (y : E),
            {p : E →L[ℝ] E | ⟪(p : E →ₗ[ℝ] E) x, y⟫ = ⟪x, (p : E →ₗ[ℝ] E) y⟫} := by
        ext p
        simp [LinearMap.IsSymmetric]
      rw [hset]
      refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
      have hx : Continuous fun p : E →L[ℝ] E => (p : E →ₗ[ℝ] E) x :=
        (ContinuousLinearMap.apply ℝ E x).continuous
      have hy : Continuous fun p : E →L[ℝ] E => (p : E →ₗ[ℝ] E) y :=
        (ContinuousLinearMap.apply ℝ E y).continuous
      exact isClosed_eq (Continuous.inner hx continuous_const)
        (Continuous.inner continuous_const hy)
    have htrace : IsClosed {p : E →L[ℝ] E | LinearMap.trace ℝ E (p : E →ₗ[ℝ] E) = k} := by
      have hcont : Continuous fun p : E →L[ℝ] E => LinearMap.trace ℝ E (p : E →ₗ[ℝ] E) := by
        have hlin : (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ) =
            fun p : E →L[ℝ] E => LinearMap.trace ℝ E (p : E →ₗ[ℝ] E) := rfl
        rw [← hlin]
        exact ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
      exact isClosed_eq hcont continuous_const
    exact hcomp.inter (hsym.inter htrace)
  · have hsub : {p : E →L[ℝ] E | p ∘L p = p ∧ (p : E →ₗ[ℝ] E).IsSymmetric ∧
        LinearMap.trace ℝ E (p : E →ₗ[ℝ] E) = k} ⊆ Metric.closedBall 0 1 := by
      intro p hp
      rw [← ProjectionSpace.range_projection] at hp
      obtain ⟨V, rfl⟩ := hp
      rw [Metric.mem_closedBall, dist_zero_right]
      exact Submodule.starProjection_norm_le V.1
    exact (Metric.isBounded_closedBall).subset hsub

/-- The map from linearly independent `k`-frames to the span of the frame is continuous. -/
theorem ProjectionSpace.continuous_span :
    Continuous (Grassmannian.ofLinearIndependent (E := E) (k := k)) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  let f : {v : Fin k → E // LinearIndependent ℝ v} → Grassmannian E k :=
    Grassmannian.ofLinearIndependent
  refine (isCompact_univ_iff.mpr compactSpace_grassmannian).tendsto_nhds_of_unique_mapClusterPt
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) ?_
  intro V _ hV
  let m := comap f (𝓝 V) ⊓ 𝓝 v₀
  have hm : NeBot m := by
    rw [Filter.neBot_inf_comap_iff_map']
    exact hV
  have hfm : Tendsto f m (𝓝 V) := tendsto_inf_left tendsto_comap
  have hvid : Tendsto (fun v : {v : Fin k → E // LinearIndependent ℝ v} => v) m (𝓝 v₀) :=
    tendsto_inf_right tendsto_id
  have hval : Tendsto (fun v : {v : Fin k → E // LinearIndependent ℝ v} => (v : Fin k → E))
      m (𝓝 ((v₀ : Fin k → E))) :=
    (continuous_subtype_val.tendsto _).comp hvid
  have hiso : Isometry (Grassmannian.projection (E := E) (k := k)) :=
    MetricSpace.isometry_induced _ Submodule.Grassmannian.projection_injective
  have hP : Tendsto (fun v : {v : Fin k → E // LinearIndependent ℝ v} => (f v).projection)
      m (𝓝 V.projection) :=
    (hiso.continuous.tendsto V).comp hfm
  have heval : Continuous fun p : (E →L[ℝ] E) × E => p.1 p.2 :=
    Continuous.clm_apply continuous_fst continuous_snd
  have hmem : ∀ j : Fin k, (v₀ : Fin k → E) j ∈ V.toSubmodule := by
    intro j
    have hx : Tendsto (fun v : {v : Fin k → E // LinearIndependent ℝ v} => (v : Fin k → E) j)
        m (𝓝 ((v₀ : Fin k → E) j)) := by
      exact ((continuous_apply j).tendsto _).comp hval
    have heval_t : Tendsto
        (fun v : {v : Fin k → E // LinearIndependent ℝ v} => (f v).projection ((v : Fin k → E) j))
        m (𝓝 (V.projection ((v₀ : Fin k → E) j))) := by
      have hp : Tendsto
          (fun v : {v : Fin k → E // LinearIndependent ℝ v} => ((f v).projection, (v : Fin k → E) j))
          m (𝓝 (V.projection, (v₀ : Fin k → E) j)) := by
        simpa [nhds_prod_eq] using hP.prodMk hx
      exact (heval.tendsto _).comp hp
    have heq : (fun v : {v : Fin k → E // LinearIndependent ℝ v} =>
          (f v).projection ((v : Fin k → E) j)) =ᶠ[m]
        (fun v : {v : Fin k → E // LinearIndependent ℝ v} => (v : Fin k → E) j) := by
      refine Filter.Eventually.of_forall fun v => ?_
      exact Submodule.starProjection_eq_self_iff.mpr
        (Submodule.subset_span (Set.mem_range_self j))
    have hcol : V.projection ((v₀ : Fin k → E) j) = (v₀ : Fin k → E) j :=
      tendsto_nhds_unique_of_eventuallyEq heval_t hx heq
    exact Submodule.starProjection_eq_self_iff.mp hcol
  have hle : (f v₀).toSubmodule ≤ V.toSubmodule := by
    change Submodule.span ℝ (Set.range (v₀ : Fin k → E)) ≤ V.toSubmodule
    rw [Submodule.span_le]
    rintro x ⟨j, rfl⟩
    exact hmem j
  have hfin : (f v₀).toSubmodule = V.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hle ((f v₀).2.trans V.2.symm)
  exact Subtype.ext hfin.symm

end ProjectionSpace

end Kallenberg.Internal.ParticleSystems
