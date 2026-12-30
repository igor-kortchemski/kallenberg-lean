/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsScattering
public import Kallenberg.Internal.ParticleSystems.GaussianFrames
public import Kallenberg.Internal.ParticleSystems.ProjectionSpace
-- `import all` for the private `isometry_projection`
import all Kallenberg.Internal.ParticleSystems.FlatShifts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Topology.MetricSpace.Isometry

/-! # Auxiliary results: Gaussian invariance and uniqueness

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.FlatGeometry`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology Pointwise

namespace Kallenberg.Internal.ParticleSystems

open AffineSubspace Submodule

section UniformDirections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Conjugating a continuous endomorphism by a linear isometry equivalence preserves its operator
norm. -/
private theorem norm_conj_comp (g : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] E) :
    ‖(g.toContinuousLinearEquiv : E →L[ℝ] E).comp
        (A.comp (g.symm.toContinuousLinearEquiv : E →L[ℝ] E))‖ = ‖A‖ := by
  let gL : E →L[ℝ] E := (g.toContinuousLinearEquiv : E →L[ℝ] E)
  let gLinv : E →L[ℝ] E := (g.symm.toContinuousLinearEquiv : E →L[ℝ] E)
  have hgL : ∀ x, ‖gL x‖ = ‖x‖ := fun x ↦ g.norm_map x
  have hgLinv : ∀ x, ‖gLinv x‖ = ‖x‖ := fun x ↦ g.symm.norm_map x
  have hsymm : ∀ x, gLinv (gL x) = x := fun x ↦ g.symm_apply_apply x
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound (f := gL.comp (A.comp gLinv)) (norm_nonneg A)
    intro x
    calc
      ‖(gL.comp (A.comp gLinv)) x‖ = ‖gL (A (gLinv x))‖ := rfl
      _ = ‖A (gLinv x)‖ := hgL _
      _ ≤ ‖A‖ * ‖gLinv x‖ := A.le_opNorm _
      _ = ‖A‖ * ‖x‖ := by rw [hgLinv]
  · apply ContinuousLinearMap.opNorm_le_bound (f := A) (norm_nonneg (gL.comp (A.comp gLinv)))
    intro x
    calc
      ‖A x‖ = ‖gL (A x)‖ := (hgL _).symm
      _ = ‖(gL.comp (A.comp gLinv)) (gL x)‖ := by
            simp [ContinuousLinearMap.comp_apply, hsymm]
      _ ≤ ‖(gL.comp (A.comp gLinv))‖ * ‖gL x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖(gL.comp (A.comp gLinv))‖ * ‖x‖ := by rw [hgL]

/-- A linear isometry equivalence of `E` induces an isometry of the Grassmannian. -/
private theorem isometry_map (g : E ≃ₗᵢ[ℝ] E) :
    Isometry (Grassmannian.map (E := E) (k := k) g) := by
  apply Isometry.of_dist_eq
  intro V W
  change dist (Grassmannian.projection (Grassmannian.map g V))
      (Grassmannian.projection (Grassmannian.map g W)) =
    dist (Grassmannian.projection V) (Grassmannian.projection W)
  have hproj (U : Grassmannian E k) :
      Grassmannian.projection (Grassmannian.map g U) =
        (g.toContinuousLinearEquiv : E →L[ℝ] E).comp
          ((Grassmannian.projection U).comp
            (g.symm.toContinuousLinearEquiv : E →L[ℝ] E)) := by
    ext x
    simp [Grassmannian.projection, Grassmannian.map, starProjection_map_apply]
  rw [hproj V, hproj W, dist_eq_norm, dist_eq_norm]
  let gL : E →L[ℝ] E := (g.toContinuousLinearEquiv : E →L[ℝ] E)
  let gLinv : E →L[ℝ] E := (g.symm.toContinuousLinearEquiv : E →L[ℝ] E)
  have hsub : gL.comp (V.projection.comp gLinv) - gL.comp (W.projection.comp gLinv) =
      gL.comp ((V.projection - W.projection).comp gLinv) := by
    ext x
    simp [ContinuousLinearMap.comp_apply]
  rw [hsub]
  exact norm_conj_comp g (V.projection - W.projection)

/-- The group of linear isometry equivalences acts transitively on the Grassmannian. -/
private theorem exists_map_eq (V W : Grassmannian E k) :
    ∃ g : E ≃ₗᵢ[ℝ] E, Grassmannian.map g V = W := by
  let bV : OrthonormalBasis (Fin k) ℝ V.1 :=
    (stdOrthonormalBasis ℝ V.1).reindex (finCongr V.2)
  let bW : OrthonormalBasis (Fin k) ℝ W.1 :=
    (stdOrthonormalBasis ℝ W.1).reindex (finCongr W.2)
  let e : V.1 ≃ₗᵢ[ℝ] W.1 := bV.repr.trans bW.repr.symm
  let L : V.1 →ₗᵢ[ℝ] E := W.1.subtypeₗᵢ.comp e.toLinearIsometry
  let g : E ≃ₗᵢ[ℝ] E := L.extend.toLinearIsometryEquiv rfl
  refine ⟨g, ?_⟩
  apply Subtype.ext
  change V.1.map (g.toLinearEquiv : E →ₗ[ℝ] E) = W.1
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro y ⟨x, hx, rfl⟩
    let xs : V.1 := ⟨x, hx⟩
    have hgx : g x = L xs := by
      change (L.extend.toLinearIsometryEquiv rfl) x = L xs
      rw [LinearIsometry.toLinearIsometryEquiv_apply]
      exact LinearIsometry.extend_apply L xs
    change g x ∈ W.1
    rw [hgx]
    change (W.1.subtypeₗᵢ (e xs)) ∈ W.1
    exact (e xs).2
  · exact ((g.toLinearEquiv.finrank_map_eq V.1).trans V.2).trans W.2.symm

omit [FiniteDimensional ℝ E] in
/-- Applying a linear isometry equivalence columnwise preserves linear independence. -/
private theorem linearIndependent_map_iff (g : E ≃ₗᵢ[ℝ] E) (v : Fin k → E) :
    LinearIndependent ℝ (fun i ↦ g (v i)) ↔ LinearIndependent ℝ v := by
  constructor
  · intro hv
    have hker : LinearMap.ker (g.symm.toLinearEquiv : E →ₗ[ℝ] E) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      exact g.symm.injective
    have h := hv.map' (g.symm.toLinearEquiv : E →ₗ[ℝ] E) hker
    have hcomp : (g.symm.toLinearEquiv : E →ₗ[ℝ] E) ∘ (fun i ↦ g (v i)) = v := by
      funext i
      exact g.symm_apply_apply (v i)
    rwa [hcomp] at h
  · intro hv
    have hker : LinearMap.ker (g.toLinearEquiv : E →ₗ[ℝ] E) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      exact g.injective
    have h := hv.map' (g.toLinearEquiv : E →ₗ[ℝ] E) hker
    simpa [Function.comp_def] using h

/-- For `k ≤ dim E`, the uniform measure on the Grassmannian is a probability measure. -/
private theorem uniformMeasure_isProbabilityMeasure [MeasurableSpace E] [BorelSpace E]
    (hk : k ≤ Module.finrank ℝ E) :
    IsProbabilityMeasure (Grassmannian.uniformMeasure E k) := by
  refine ⟨?_⟩
  let μ : Measure (Fin k → E) := Measure.pi fun _ : Fin k ↦ stdGaussian E
  let L : Set (Fin k → E) := {v | LinearIndependent ℝ v}
  have hL : MeasurableSet L :=
    (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := E) (ι := Fin k)).measurableSet
  have hcomp : μ Lᶜ = 0 := by
    have h := GaussianFrames.frames (E := E) (k := k) hk
    rwa [ae_iff] at h
  have hLm : μ L = 1 := by
    have hu := measure_union (μ := μ) (s₁ := L) (s₂ := Lᶜ) disjoint_compl_right hL.compl
    rw [Set.union_compl_self, measure_univ, hcomp, add_zero] at hu
    exact hu.symm
  let S := {v : Fin k → E // LinearIndependent ℝ v}
  let e : S → (Fin k → E) := Subtype.val
  have he_meas : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hL
  have hcomap : (μ.comap e) Set.univ = 1 := by
    rw [he_meas.comap_apply]
    have himg : (e '' (Set.univ : Set S)) = L := by
      ext v
      constructor
      · rintro ⟨⟨w, hw⟩, -, rfl⟩
        exact hw
      · intro hv
        exact ⟨⟨v, hv⟩, Set.mem_univ _, rfl⟩
    rw [himg, hLm]
  rw [Grassmannian.uniformMeasure]
  change ((μ.comap e).map Grassmannian.ofLinearIndependent) Set.univ = 1
  rw [Measure.map_apply ProjectionSpace.continuous_span.measurable MeasurableSet.univ]
  simpa using hcomap

/-- The uniform measure on the Grassmannian is invariant under linear isometry equivalences. -/
private theorem uniformMeasure_map_eq [MeasurableSpace E] [BorelSpace E] (g : E ≃ₗᵢ[ℝ] E) :
    (Grassmannian.uniformMeasure E k).map (Grassmannian.map g) =
      Grassmannian.uniformMeasure E k := by
  let μ : Measure (Fin k → E) := Measure.pi fun _ : Fin k ↦ stdGaussian E
  let S := {v : Fin k → E // LinearIndependent ℝ v}
  let e : S → (Fin k → E) := Subtype.val
  let φ : (Fin k → E) → (Fin k → E) := fun v i ↦ g (v i)
  have hφ_meas : Measurable φ := by
    apply measurable_pi_iff.mpr
    intro i
    exact g.continuous.measurable.comp (measurable_pi_apply i)
  have hφ_lin : ∀ v : (Fin k → E), LinearIndependent ℝ v → LinearIndependent ℝ (φ v) :=
    fun v hv ↦ (linearIndependent_map_iff g v).mpr hv
  let φ_s : S → S := fun v ↦ ⟨φ v.1, hφ_lin v.1 v.2⟩
  have hφs_meas : Measurable φ_s := by
    apply Measurable.subtype_mk
    exact hφ_meas.comp measurable_subtype_coe
  have hL_meas : MeasurableSet {v : Fin k → E | LinearIndependent ℝ v} :=
    (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := E) (ι := Fin k)).measurableSet
  have he_meas : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hL_meas
  have hφ_pre : φ ⁻¹' {v : Fin k → E | LinearIndependent ℝ v} =
      {v : Fin k → E | LinearIndependent ℝ v} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact linearIndependent_map_iff g v
  have hφ_inv : μ.map φ = μ := by
    have hmap : μ.map φ = Measure.pi fun _ : Fin k ↦ (stdGaussian E).map g := by
      exact Measure.pi_map_pi (μ := fun _ : Fin k ↦ stdGaussian E)
        (f := fun _ ↦ (g : E → E)) (fun _ ↦ g.continuous.measurable.aemeasurable)
    rw [hmap]
    congr 1
    funext _
    exact stdGaussian_map g
  have hrange : Set.range e = {v : Fin k → E | LinearIndependent ℝ v} := by
    ext v
    constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩
      exact hw
    · intro hv
      exact ⟨⟨v, hv⟩, rfl⟩
  have hcomap_inv : (μ.comap e).map φ_s = μ.comap e := by
    apply he_meas.map_injective
    calc
      ((μ.comap e).map φ_s).map e = (μ.comap e).map (e ∘ φ_s) :=
        Measure.map_map he_meas.measurable hφs_meas
      _ = (μ.comap e).map (φ ∘ e) := rfl
      _ = ((μ.comap e).map e).map φ :=
        (Measure.map_map hφ_meas he_meas.measurable).symm
      _ = (μ.restrict {v : Fin k → E | LinearIndependent ℝ v}).map φ := by
            rw [he_meas.map_comap, hrange]
      _ = μ.restrict {v : Fin k → E | LinearIndependent ℝ v} := by
            rw [← hφ_pre, ← Measure.restrict_map hφ_meas hL_meas, hφ_inv, hφ_pre]
      _ = (μ.comap e).map e := by
            rw [he_meas.map_comap, hrange]
  rw [Grassmannian.uniformMeasure]
  change ((μ.comap e).map Grassmannian.ofLinearIndependent).map (Grassmannian.map g) =
    (μ.comap e).map Grassmannian.ofLinearIndependent
  rw [Measure.map_map (isometry_map g).continuous.measurable ProjectionSpace.continuous_span.measurable]
  have hcomm : Grassmannian.map g ∘ Grassmannian.ofLinearIndependent =
      Grassmannian.ofLinearIndependent ∘ φ_s := by
    funext v
    apply Subtype.ext
    dsimp [Grassmannian.map, Grassmannian.ofLinearIndependent, φ_s]
    rw [Submodule.map_span]
    congr 1
    dsimp [φ]
    exact (Set.range_comp' (fun x : E => (g.toLinearEquiv : E →ₗ[ℝ] E) x) v.1).symm
  rw [hcomm, ← Measure.map_map ProjectionSpace.continuous_span.measurable hφs_meas, hcomap_inv]

/-- Any invariant measure assigns the same mass to the closed ball of a fixed radius around every
subspace. -/
private theorem closedBall_measure_eq_of_invariant
    {μ : Measure (Grassmannian E k)}
    (hμ : ∀ g : E ≃ₗᵢ[ℝ] E, μ.map (Grassmannian.map g) = μ)
    (V W : Grassmannian E k) (r : ℝ) :
    μ (Metric.closedBall V r) = μ (Metric.closedBall W r) := by
  obtain ⟨g, hg⟩ := exists_map_eq (E := E) (k := k) V W
  have hiso := isometry_map (E := E) (k := k) g
  have hmap_meas : Measurable (Grassmannian.map (E := E) (k := k) g) :=
    hiso.continuous.measurable
  have hpre : (Grassmannian.map (E := E) (k := k) g) ⁻¹' Metric.closedBall W r =
      Metric.closedBall V r := by
    ext U
    simp only [Set.mem_preimage, Metric.mem_closedBall]
    rw [← hg, hiso.dist_eq]
  have h : μ (Metric.closedBall W r) = μ (Metric.closedBall V r) := by
    calc
      μ (Metric.closedBall W r) = (μ.map (Grassmannian.map g)) (Metric.closedBall W r) := by
        rw [hμ g]
      _ = μ ((Grassmannian.map g) ⁻¹' Metric.closedBall W r) :=
        Measure.map_apply hmap_meas measurableSet_closedBall
      _ = μ (Metric.closedBall V r) := by rw [hpre]
  exact h.symm

/-- Two invariant probability measures assign the same mass to closed balls of the same radius. -/
private theorem closedBall_measure_eq_of_invariant_probability
    {μ ν : Measure (Grassmannian E k)}
    (hμprob : IsProbabilityMeasure μ)
    (hμ : ∀ g : E ≃ₗᵢ[ℝ] E, μ.map (Grassmannian.map g) = μ)
    (hνprob : IsProbabilityMeasure ν)
    (hν : ∀ g : E ≃ₗᵢ[ℝ] E, ν.map (Grassmannian.map g) = ν)
    (V : Grassmannian E k) (r : ℝ) :
    μ (Metric.closedBall V r) = ν (Metric.closedBall V r) := by
  have : CompactSpace (Grassmannian E k) :=
    compactSpace_grassmannian (E := E) (k := k)
  let S : Set (Grassmannian E k × Grassmannian E k) := {p | dist p.1 p.2 ≤ r}
  have hS : MeasurableSet S := by
    have hcont : Continuous fun p : Grassmannian E k × Grassmannian E k ↦ dist p.1 p.2 :=
      continuous_dist
    exact (isClosed_le hcont continuous_const).measurableSet
  have hconstν : ∀ x : Grassmannian E k, ν (Metric.closedBall x r) =
      ν (Metric.closedBall V r) :=
    fun x ↦ closedBall_measure_eq_of_invariant (E := E) (k := k) hν x V r
  have hconstμ : ∀ y : Grassmannian E k, μ (Metric.closedBall y r) =
      μ (Metric.closedBall V r) :=
    fun y ↦ closedBall_measure_eq_of_invariant (E := E) (k := k) hμ y V r
  have hprod : (μ.prod ν) S = ν (Metric.closedBall V r) := by
    rw [Measure.prod_apply hS]
    have hpre : ∀ x : Grassmannian E k, Prod.mk x ⁻¹' S = Metric.closedBall x r := by
      intro x
      ext y
      simp [S, Metric.mem_closedBall, dist_comm]
    simp_rw [hpre]
    simp_rw [hconstν]
    rw [lintegral_const, measure_univ, mul_one]
  have hprod' : (μ.prod ν) S = μ (Metric.closedBall V r) := by
    rw [Measure.prod_apply_symm hS]
    have hpre : ∀ y : Grassmannian E k,
        (fun x : Grassmannian E k ↦ (x, y)) ⁻¹' S = Metric.closedBall y r := by
      intro y
      ext x
      simp [S, Metric.mem_closedBall, dist_comm]
    simp_rw [hpre]
    simp_rw [hconstμ]
    rw [lintegral_const, measure_univ, mul_one]
  exact hprod'.symm.trans hprod

/-- If two probability measures on the ambient continuous operators have equal closed-ball masses
at all centers in the projection range of the Grassmannian, then they are equal. -/
private theorem eq_of_forall_closedBall_eq_of_mem_range
    {μ ν : Measure (E →L[ℝ] E)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hball : ∀ x ∈ Set.range (Grassmannian.projection (E := E) (k := k)), ∀ r : ℝ, 0 < r →
      μ (Metric.closedBall x r) = ν (Metric.closedBall x r))
    (hμrange : ∀ᵐ x ∂μ, x ∈ Set.range (Grassmannian.projection (E := E) (k := k)))
    (hνrange : ∀ᵐ x ∂ν, x ∈ Set.range (Grassmannian.projection (E := E) (k := k))) :
    μ = ν := by
  let σ : Measure (E →L[ℝ] E) := μ + ν
  have : IsFiniteMeasure σ := inferInstance
  have : IsLocallyFiniteMeasure σ := inferInstance
  have hμ_σ : μ ≪ σ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν_σ : ν ≪ σ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hμ_rn : σ.withDensity (μ.rnDeriv σ) = μ := Measure.withDensity_rnDeriv_eq μ σ hμ_σ
  have hν_rn : σ.withDensity (ν.rnDeriv σ) = ν := Measure.withDensity_rnDeriv_eq ν σ hν_σ
  have hrange_ae : ∀ᵐ x ∂σ, x ∈ Set.range (Grassmannian.projection (E := E) (k := k)) := by
    have hμc : μ (Set.range (Grassmannian.projection (E := E) (k := k)))ᶜ = 0 :=
      ae_iff.mp hμrange
    have hνc : ν (Set.range (Grassmannian.projection (E := E) (k := k)))ᶜ = 0 :=
      ae_iff.mp hνrange
    rw [ae_iff]
    change σ (Set.range (Grassmannian.projection (E := E) (k := k)))ᶜ = 0
    simp [σ, hμc, hνc]
  have hf_ae : μ.rnDeriv σ =ᵐ[σ] ν.rnDeriv σ := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ σ,
      Besicovitch.ae_tendsto_rnDeriv ν σ, hrange_ae] with x hxμ hxν hxr
    apply tendsto_nhds_unique_of_eventuallyEq hxμ hxν
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with r hr
    rw [hball x hxr r hr]
  calc
    μ = σ.withDensity (μ.rnDeriv σ) := hμ_rn.symm
    _ = σ.withDensity (ν.rnDeriv σ) := withDensity_congr_ae hf_ae
    _ = ν := hν_rn

/-- Two probability measures on the Grassmannian that are invariant under all linear isometry
equivalences are equal. -/
private theorem eq_of_invariant_probability
    {μ ν : Measure (Grassmannian E k)}
    (hμprob : IsProbabilityMeasure μ)
    (hμ : ∀ g : E ≃ₗᵢ[ℝ] E, μ.map (Grassmannian.map g) = μ)
    (hνprob : IsProbabilityMeasure ν)
    (hν : ∀ g : E ≃ₗᵢ[ℝ] E, ν.map (Grassmannian.map g) = ν) :
    μ = ν := by
  have : IsProbabilityMeasure μ := hμprob
  have : IsProbabilityMeasure ν := hνprob
  have : CompactSpace (Grassmannian E k) := compactSpace_grassmannian (E := E) (k := k)
  let p : Grassmannian E k → (E →L[ℝ] E) := Grassmannian.projection
  have hp_iso : Isometry p := isometry_projection (E := E) (k := k)
  have hp_closed : Topology.IsClosedEmbedding p := hp_iso.isClosedEmbedding
  have hp_meas : Measurable p := hp_iso.continuous.measurable
  have hp_emb : MeasurableEmbedding p := hp_closed.measurableEmbedding
  have hballP : ∀ x ∈ Set.range p, ∀ r : ℝ, 0 < r →
      (μ.map p) (Metric.closedBall x r) = (ν.map p) (Metric.closedBall x r) := by
    rintro x ⟨V, rfl⟩ r _
    have hpre : p ⁻¹' Metric.closedBall (p V) r = Metric.closedBall V r := by
      ext U
      simp only [Set.mem_preimage, Metric.mem_closedBall]
      rw [hp_iso.dist_eq U V]
    rw [Measure.map_apply hp_meas measurableSet_closedBall,
      Measure.map_apply hp_meas measurableSet_closedBall, hpre]
    exact closedBall_measure_eq_of_invariant_probability hμprob hμ hνprob hν V r
  have hrangeμ : ∀ᵐ x ∂(μ.map p), x ∈ Set.range p :=
    ae_map_mem_range hp_closed.isClosed_range.measurableSet hp_meas.aemeasurable
  have hrangeν : ∀ᵐ x ∂(ν.map p), x ∈ Set.range p :=
    ae_map_mem_range hp_closed.isClosed_range.measurableSet hp_meas.aemeasurable
  have hP : μ.map p = ν.map p :=
    eq_of_forall_closedBall_eq_of_mem_range (E := E) (k := k) hballP hrangeμ hrangeν
  exact hp_emb.map_injective hP

/-- [kallenberg2021], before Theorem 30.18: for `k ≤ dim E`, `uniformMeasure E k` is the unique
probability measure on `Φ_k` that is invariant under all linear isometry equivalences. -/
theorem isProbabilityMeasure_and_forall_map_eq_iff_eq_uniformMeasure
    [MeasurableSpace E] [BorelSpace E] (hk : k ≤ Module.finrank ℝ E)
    {ν : Measure (Grassmannian E k)} :
    (IsProbabilityMeasure ν ∧ ∀ g : E ≃ₗᵢ[ℝ] E, ν.map (Grassmannian.map g) = ν) ↔
      ν = Grassmannian.uniformMeasure E k := by
  constructor
  · rintro ⟨hνprob, hν⟩
    exact eq_of_invariant_probability (μ := ν) (ν := Grassmannian.uniformMeasure E k)
      hνprob hν (uniformMeasure_isProbabilityMeasure (E := E) (k := k) hk)
      (fun g ↦ uniformMeasure_map_eq (E := E) (k := k) g)
  · rintro rfl
    exact ⟨uniformMeasure_isProbabilityMeasure (E := E) (k := k) hk,
      fun g ↦ uniformMeasure_map_eq (E := E) (k := k) g⟩

end UniformDirections

end Kallenberg.Internal.ParticleSystems
