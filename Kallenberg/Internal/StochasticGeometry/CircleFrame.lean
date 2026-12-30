/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.CircleEmbedding
-- opened for the private definitions `ambientChart`, `ambientToFun`, `radial` and their lemmas
import all Kallenberg.Internal.StochasticGeometry.CircleEmbedding
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # Auxiliary results: Circle embedding and unit frame

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TangentProjections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

local instance circleFrameFinrankRealComplexFact : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

private abbrev E := EuclideanSpace ℝ (Fin 1)

namespace CircleFrame

/-- The real linear isometry from `ℂ` to the Euclidean plane given by the real and imaginary parts.
-/
noncomputable def planeIsometry : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- On a complex number, `planeIsometry` is the pair of its real and imaginary parts. -/
theorem planeIsometry_apply (z : ℂ) :
    planeIsometry z = !₂[z.re, z.im] := by
  ext i
  fin_cases i <;> simp [planeIsometry, Complex.isometryOfOrthonormal_apply]

/-- The inverse of `planeIsometry` sends a plane vector to the complex number with those real and
imaginary parts. -/
theorem planeIsometry_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planeIsometry.symm v = ⟨v 0, v 1⟩ := by
  apply Complex.ext <;> simp [planeIsometry, Complex.isometryOfOrthonormal_symm_apply]

private lemma planeIsometry_image_preimage (s : Set ℂ) :
    planeIsometry.symm ⁻¹' s = planeIsometry '' s :=
  (Equiv.image_eq_preimage_symm planeIsometry.toEquiv s).symm

private noncomputable def planeChart (b : OpenPartialHomeomorph ℂ ℂ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  (planeIsometry.symm.toHomeomorph.transOpenPartialHomeomorph b).trans
    planeIsometry.toHomeomorph.toOpenPartialHomeomorph

private lemma planeChart_apply (b : OpenPartialHomeomorph ℂ ℂ) (v : EuclideanSpace ℝ (Fin 2)) :
    planeChart b v = planeIsometry (b (planeIsometry.symm v)) := by
  simp [planeChart]

private lemma planeChart_symm_apply (b : OpenPartialHomeomorph ℂ ℂ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (planeChart b).symm v = planeIsometry (b.symm (planeIsometry.symm v)) := by
  simp [planeChart]

private lemma planeChart_source (b : OpenPartialHomeomorph ℂ ℂ) :
    (planeChart b).source = planeIsometry '' b.source := by
  rw [show (planeChart b).source = planeIsometry.symm ⁻¹' b.source by simp [planeChart],
    planeIsometry_image_preimage]

private lemma planeChart_target (b : OpenPartialHomeomorph ℂ ℂ) :
    (planeChart b).target = planeIsometry '' b.target := by
  rw [show (planeChart b).target = planeIsometry.symm ⁻¹' b.target by simp [planeChart],
    planeIsometry_image_preimage]

private lemma contMDiffOn_planeChart_toFun (b : OpenPartialHomeomorph ℂ ℂ)
    (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ ℂ) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (planeChart b) (planeChart b).source := by
  let T := planeIsometry
  have hb_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b b.source :=
    contMDiffOn_of_mem_maximalAtlas hb
  have hleft : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞
      (T.symm : EuclideanSpace ℝ (Fin 2) → ℂ) :=
    T.symm.toContinuousLinearEquiv.contDiff.contMDiff
  have hright : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (T : ℂ → EuclideanSpace ℝ (Fin 2)) :=
    T.toContinuousLinearEquiv.contDiff.contMDiff
  have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞
      (fun v => b (T.symm v)) (T.symm ⁻¹' b.source) :=
    hb_smooth.comp hleft.contMDiffOn (fun v hv => hv)
  have h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun v => T (b (T.symm v))) (T.symm ⁻¹' b.source) :=
    hright.comp_contMDiffOn h1
  rw [planeChart_source, ← planeIsometry_image_preimage]
  exact h2.congr (fun v _ => (planeChart_apply b v))

private lemma contMDiffOn_planeChart_symm (b : OpenPartialHomeomorph ℂ ℂ)
    (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ ℂ) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (planeChart b).symm (planeChart b).target := by
  let T := planeIsometry
  have hb_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b.symm b.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hb
  have hleft : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞
      (T.symm : EuclideanSpace ℝ (Fin 2) → ℂ) :=
    T.symm.toContinuousLinearEquiv.contDiff.contMDiff
  have hright : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (T : ℂ → EuclideanSpace ℝ (Fin 2)) :=
    T.toContinuousLinearEquiv.contDiff.contMDiff
  have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞
      (fun v => b.symm (T.symm v)) (T.symm ⁻¹' b.target) :=
    hb_smooth.comp hleft.contMDiffOn (fun v hv => hv)
  have h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun v => T (b.symm (T.symm v))) (T.symm ⁻¹' b.target) :=
    hright.comp_contMDiffOn h1
  rw [planeChart_target, ← planeIsometry_image_preimage]
  exact h2.congr (fun v _ => (planeChart_symm_apply b v))

private lemma planeChart_mem_maximalAtlas (b : OpenPartialHomeomorph ℂ ℂ)
    (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ ℂ) :
    planeChart b ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (EuclideanSpace ℝ (Fin 2)) := by
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn (planeChart b)
    (contMDiffOn_planeChart_toFun b hb) (contMDiffOn_planeChart_symm b hb)

/-- The embedding of the unit circle into the Euclidean plane by its real and imaginary parts. -/
theorem planeEmbedding :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) := by
  refine ⟨?_, ?_⟩
  · refine IsImmersionOfComplement.isImmersion (F := ℝ) ?_
    intro x
    let e : (E × ℝ) ≃L[ℝ] ℂ :=
      ContinuousLinearEquiv.ofFinrankEq (by
        rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
          Complex.finrank_real_complex])
    let c : OpenPartialHomeomorph Circle E := chartAt E x
    have hc : c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle := IsManifold.chart_mem_maximalAtlas x
    have hx : x ∈ c.source := mem_chart_source E x
    let b := CircleEmbedding.ambientChart c e
    have hbmem : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ ℂ :=
      CircleEmbedding.ambientChart_mem_maximalAtlas c e hc
    let pc := planeChart b
    have hpc : pc ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (EuclideanSpace ℝ (Fin 2)) :=
      planeChart_mem_maximalAtlas b hbmem
    have hfx : (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x ∈ pc.source := by
      rw [planeChart_source]
      refine ⟨(x : ℂ), ?_, ?_⟩
      · exact CircleEmbedding.circle_mem_ambientSource c hx
      · exact planeIsometry_apply (x : ℂ)
    have hsource : c.source ⊆ (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) ⁻¹' pc.source := by
      intro z hz
      rw [Set.mem_preimage, planeChart_source]
      refine ⟨(z : ℂ), CircleEmbedding.circle_mem_ambientSource c hz, ?_⟩
      exact planeIsometry_apply (z : ℂ)
    have hwritten : Set.EqOn
        ((pc.extend 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∘
          (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) ∘ (c.extend (𝓡 1)).symm)
        ((e.trans planeIsometry.toContinuousLinearEquiv) ∘ fun u : E => (u, 0))
        (c.extend (𝓡 1)).target := by
      intro u hu
      have hu' : u ∈ c.target := by
        simpa [OpenPartialHomeomorph.extend_target] using hu
      have hsymm : (c.extend (𝓡 1)).symm u = c.symm u := by
        simp
      simp only [Function.comp_apply, hsymm]
      have hleft : (pc.extend 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          (!₂[((c.symm u : Circle) : ℂ).re, ((c.symm u : Circle) : ℂ).im]) =
          pc (!₂[((c.symm u : Circle) : ℂ).re, ((c.symm u : Circle) : ℂ).im]) := by
        rw [OpenPartialHomeomorph.extend_coe]
        simp
      rw [hleft]
      change planeIsometry (b (planeIsometry.symm
        (!₂[((c.symm u : Circle) : ℂ).re, ((c.symm u : Circle) : ℂ).im]))) =
        planeIsometry (e (u, 0))
      rw [show (!₂[((c.symm u : Circle) : ℂ).re, ((c.symm u : Circle) : ℂ).im]) =
          planeIsometry ((c.symm u : Circle) : ℂ) by
        rw [planeIsometry_apply]]
      rw [planeIsometry.symm_apply_apply]
      change planeIsometry (CircleEmbedding.ambientToFun c e ((c.symm u : Circle) : ℂ)) =
        planeIsometry (e (u, 0))
      rw [CircleEmbedding.ambientToFun_circle c e (c.symm u), c.right_inv hu']
    exact IsImmersionAtOfComplement.mk_of_charts
      (e.trans planeIsometry.toContinuousLinearEquiv) c pc hx hfx hc hpc hsource hwritten
  · have hφ_eq : (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) =
        planeIsometry.toHomeomorph ∘ (fun z : Circle ↦ (z : ℂ)) := by
      funext z
      rw [Function.comp_apply]
      exact (planeIsometry_apply (z : ℂ)).symm
    rw [hφ_eq]
    exact planeIsometry.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal

/-- The velocity of the plane embedding of the circle is the plane isometry applied to the velocity
of the complex embedding. -/
theorem planeEmbedding_velocity (x : Circle) (u : TangentSpace (𝓡 1) x) :
    mvfderiv (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x u =
      planeIsometry (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x u) := by
  have hφ : (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) =
      (planeIsometry : ℂ → EuclideanSpace ℝ (Fin 2)) ∘ (fun z : Circle ↦ (z : ℂ)) := by
    funext z
    rw [Function.comp_apply]
    exact (planeIsometry_apply (z : ℂ)).symm
  have hf_mdiff : MDifferentiableAt (I := 𝓡 1) (I' := 𝓘(ℝ, ℂ))
      (fun z : Circle ↦ (z : ℂ)) x := by
    have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) :=
      contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)
    exact h.mdifferentiableAt (by simp)
  have hT_mdiff : MDifferentiableAt (I := 𝓘(ℝ, ℂ))
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (planeIsometry : ℂ → EuclideanSpace ℝ (Fin 2)) ((fun z : Circle ↦ (z : ℂ)) x) := by
    have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (planeIsometry : ℂ → EuclideanSpace ℝ (Fin 2)) :=
      planeIsometry.toContinuousLinearEquiv.contDiff.contMDiff
    exact h.mdifferentiableAt (by simp)
  rw [hφ, mvfderiv_comp_apply x hT_mdiff hf_mdiff u]
  simp only [mvfderiv, mfderiv_eq_fderiv]
  have hfderiv : fderiv ℝ (planeIsometry : ℂ → EuclideanSpace ℝ (Fin 2))
      ((fun z : Circle ↦ (z : ℂ)) x) =
      planeIsometry.toContinuousLinearEquiv.toContinuousLinearMap := by
    have h : (planeIsometry : ℂ → EuclideanSpace ℝ (Fin 2)) =
        ⇑planeIsometry.toContinuousLinearEquiv.toContinuousLinearMap := by
      ext z
      rfl
    rw [h]
    exact ContinuousLinearMap.fderiv _
  rw [hfderiv]
  simp only [NormedSpace.fromTangentSpace, tangentSpaceCastModel]
  rfl

end CircleFrame

/-- Check of `IsOrthogonalRetractionOn` on the circle: `z ↦ z / |z|` is the orthogonal projection
onto the unit circle, on the complement of `0`. -/
theorem isOrthogonalRetractionOn_circle {π : ℂ → Circle} (hπ : ∀ z : ℂ, z ≠ 0 → (π z : ℂ) = (‖z‖⁻¹ : ℝ) • z) :
    IsOrthogonalRetractionOn (𝓡 1) (fun z : Circle ↦ (z : ℂ)) {0}ᶜ π := by
  have hrad : Set.EqOn π CircleEmbedding.radial {0}ᶜ := by
    intro z hz
    have hz0 : z ≠ 0 := by simpa using hz
    apply Subtype.ext
    rw [hπ z hz0, CircleEmbedding.radial_coe_eq z hz0]
  have hrad_cont : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ CircleEmbedding.radial {0}ᶜ := by
    simpa [Set.compl_singleton_eq] using
      (CircleEmbedding.contMDiffOn_radial :
        ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ CircleEmbedding.radial {w : ℂ | w ≠ 0})
  have hrange (x : Circle) :
      embeddedTangentSpace (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x = (ℝ ∙ (x : ℂ))ᗮ := by
    have hfun : (fun z : Circle ↦ (z : ℂ)) = Subtype.val := rfl
    rw [embeddedTangentSpace, hfun]
    exact range_mvfderiv_subtypeVal (E := ℂ) (n := 1) x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_compl_singleton
  · intro y hy
    rcases hy with ⟨z, rfl⟩
    simp
  · exact hrad_cont.congr (fun z hz => hrad hz)
  · intro x
    exact (hrad (show (x : ℂ) ∈ {0}ᶜ by simp)).trans (CircleEmbedding.radial_self x)
  · intro y hy
    have hy0 : y ≠ 0 := by simpa using hy
    have hnorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
    have hres : y - (π y : ℂ) = (‖y‖ - 1) • (π y : ℂ) := by
      rw [hπ y hy0]
      have hscalar : (1 - ‖y‖⁻¹ : ℝ) = (‖y‖ - 1) * ‖y‖⁻¹ := by
        field_simp [hnorm]
      calc y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
        _ = ((‖y‖ - 1) * ‖y‖⁻¹) • y := by rw [hscalar]
        _ = (‖y‖ - 1) • (‖y‖⁻¹ • y) := by rw [mul_smul]
    rw [hrange (π y), hres]
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [inner_smul_right]
    have hvw : inner ℝ (π y : ℂ) w = 0 :=
      hw (π y : ℂ) (Submodule.mem_span_singleton_self _)
    rw [inner_eq_zero_symm.mpr hvw]
    simp

end Kallenberg.Internal.StochasticGeometry
