/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! # Auxiliary results: Constant probes on vector spaces

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricRateOperators`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- Every constant bilinear form on a finite-dimensional vector space is the value of a smooth
bilinear form. -/
private lemma exists_smoothBilinearForm_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (b : F →L[ℝ] F →L[ℝ] ℝ) :
    ∃ B : SmoothBilinearForm 𝓘(ℝ, F) F, ∀ x, B x = b := by
  refine FrameCalculus.exists_smoothBilinearForm_eq (I := 𝓘(ℝ, F)) (S := F) (fun _ ↦ b) ?_
  intro x v w hv hw
  have hv' : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (v : F → F) z := by
    filter_upwards [hv] with z hz
    exact contMDiffAt_vectorSpace_iff_contDiffAt.mp hz
  have hw' : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (w : F → F) z := by
    filter_upwards [hw] with z hz
    exact contMDiffAt_vectorSpace_iff_contDiffAt.mp hz
  have h1 : ContDiffAt ℝ ∞ (fun y : F ↦ b (v y)) x :=
    b.contDiff.contDiffAt.comp x hv'.self_of_nhds
  have hcont : ContDiffAt ℝ ∞ (fun y : F ↦ b (v y) (w y)) x :=
    h1.clm_apply hw'.self_of_nhds
  exact hcont.contMDiffAt

/-- The components of a smooth bilinear form on a vector space at constant vectors are smooth. -/
private lemma contMDiff_bilinearForm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : SmoothBilinearForm 𝓘(ℝ, F) F) (u v : F) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (fun x : F ↦ b x u v) := by
  intro x₀
  let U : ∀ y : F, TangentSpace 𝓘(ℝ, F) y := fun _ => u
  let V : ∀ y : F, TangentSpace 𝓘(ℝ, F) y := fun _ => v
  have hu : ContMDiffAt 𝓘(ℝ, F) (𝓘(ℝ, F)).tangent ∞
      (fun y : F => Bundle.TotalSpace.mk' F (E := TangentSpace 𝓘(ℝ, F)) y (U y)) x₀ := by
    rw [contMDiffAt_vectorSpace_iff_contDiffAt]
    exact contDiffAt_const
  have hv : ContMDiffAt 𝓘(ℝ, F) (𝓘(ℝ, F)).tangent ∞
      (fun y : F => Bundle.TotalSpace.mk' F (E := TangentSpace 𝓘(ℝ, F)) y (V y)) x₀ := by
    rw [contMDiffAt_vectorSpace_iff_contDiffAt]
    exact contDiffAt_const
  have hb : ContMDiffAt 𝓘(ℝ, F) ((𝓘(ℝ, F)).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun m : F => Bundle.TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x : F => TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ) m (b m)) x₀ :=
    b.contMDiff.contMDiffAt
  have happ : ContMDiffAt 𝓘(ℝ, F) ((𝓘(ℝ, F)).prod 𝓘(ℝ, ℝ)) ∞
      (fun m : F => Bundle.TotalSpace.mk' ℝ (E := fun x : F => Bundle.Trivial F ℝ x) m (b m u v)) x₀ := by
    refine ContMDiffAt.clm_bundle_apply₂ (b := id) (E₁ := TangentSpace 𝓘(ℝ, F)) (E₂ := TangentSpace 𝓘(ℝ, F))
      (E₃ := fun x : F => Bundle.Trivial F ℝ x) (F₁ := F) (F₂ := F) (F₃ := ℝ)
      (ψ := fun m => b m) (v := fun m => U m) (w := fun m => V m) ?_ ?_ ?_
    · simpa using hb
    · simpa using hu
    · simpa using hv
  have hsec := (Bundle.contMDiffAt_section (F := ℝ) (E := fun x : F => Bundle.Trivial F ℝ x) x₀).mp happ
  have htriv : trivializationAt ℝ (fun x : F => Bundle.Trivial F ℝ x) x₀ = Bundle.Trivial.trivialization F ℝ := rfl
  have heq : (fun x : F => ((trivializationAt ℝ (fun x : F => Bundle.Trivial F ℝ x) x₀)
      (⟨x, b x u v⟩ : Bundle.TotalSpace ℝ (fun x : F => Bundle.Trivial F ℝ x))).2) =
      fun x : F => b x u v := by
    funext x
    rw [htriv, Bundle.Trivial.trivialization_apply]
  rw [heq] at hsec
  exact hsec

/-- Decomposition of a bilinear form on a finite-dimensional vector space in a basis. -/
private lemma bilinearForm_decomp_basis {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Fintype ι] (e : Module.Basis ι ℝ F) (A : F →L[ℝ] F →L[ℝ] ℝ) :
    A = ∑ i, ∑ j, A (e i) (e j) •
      ((LinearMap.toContinuousLinearMap (e.coord i)).smulRight (LinearMap.toContinuousLinearMap (e.coord j))) := by
  classical
  ext u v
  conv_lhs => rw [← e.sum_repr u]
  conv_lhs => rw [← e.sum_repr v]
  simp only [sum_apply, smul_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hL : (((LinearMap.toContinuousLinearMap (e.coord i)).smulRight
      (LinearMap.toContinuousLinearMap (e.coord j))) u) v = e.repr u i * e.repr v j := by
    rw [ContinuousLinearMap.smulRight_apply]
    change (LinearMap.toContinuousLinearMap (e.coord i)) u • (LinearMap.toContinuousLinearMap (e.coord j)) v = _
    rw [LinearMap.coe_toContinuousLinearMap']
    simp [Module.Basis.coord_apply]
  rw [hL]
  ring

/-- A continuous linear form on finite sums of bilinear forms. -/
private lemma continuousLinearMap_apply_sum_sum {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype ι] (c : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] ℝ)
    (L : ι → ι → F →L[ℝ] F →L[ℝ] ℝ) (a : ι → ι → ℝ) :
    c (∑ i, ∑ j, a i j • L i j) = ∑ i, ∑ j, a i j * c (L i j) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul]

/-- Check of `IsMeasurableVectorField`: on a vector space it is the measurability of the map `a`. -/
theorem isMeasurableVectorField_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (a : F → F) : IsMeasurableVectorField 𝓘(ℝ, F) (S := F) a ↔ Measurable a := by
  constructor
  · intro ha
    classical
    let d := Module.finrank ℝ F
    let e : Module.Basis (Fin d) ℝ F := Module.finBasis ℝ F
    have hcoord : ∀ i : Fin d, Measurable (fun x : F => e.repr (a x) i) := by
      intro i
      let ℓ : F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (e.coord i)
      let f : C^∞⟮𝓘(ℝ, F), F; ℝ⟯ := ⟨ℓ, ℓ.contDiff.contMDiff⟩
      have h := ha f
      have hf : (fun x : F => mvfderiv 𝓘(ℝ, F) (f : F → ℝ) x (a x)) = fun x : F => e.repr (a x) i := by
        funext x
        change mvfderiv 𝓘(ℝ, F) (ℓ : F → ℝ) x (a x) = e.coord i (a x)
        rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
        rfl
      rw [hf] at h
      exact h
    have hsum : (fun x : F => ∑ i : Fin d, e.repr (a x) i • e i) = a := by
      funext x
      exact e.sum_repr (a x)
    rw [← hsum]
    exact Finset.measurable_sum _ (fun i _ => (hcoord i).smul_const (e i))
  · intro ha f
    have hf : ContDiff ℝ ∞ (f : F → ℝ) := f.contMDiff.contDiff
    have hcont : Continuous fun p : (F →L[ℝ] ℝ) × F => p.1 p.2 :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := ℝ)).continuous
    have hmeas : Measurable (fun x : F => (fderiv ℝ (f : F → ℝ) x, a x)) :=
      ((hf.continuous_fderiv (by simp)).measurable).prod ha
    have hcomp : Measurable fun x : F => fderiv ℝ (f : F → ℝ) x (a x) := hcont.measurable.comp hmeas
    convert hcomp using 1
    funext x
    rw [mvfderiv_eq_fderiv]
    rfl

/-- Check of `IsMeasurableTensorField`: on a vector space it is the measurability of `⟨c, b⟩` for
the constant forms `b`, that is, of the components of `c`. -/
theorem isMeasurableTensorField_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (c : F → (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] ℝ) : IsMeasurableTensorField 𝓘(ℝ, F) (S := F) c ↔ ∀ b : F →L[ℝ] F →L[ℝ] ℝ, Measurable fun x ↦ c x b := by
  constructor
  · intro hc b
    obtain ⟨B, hB⟩ := exists_smoothBilinearForm_const (F := F) b
    have h : Measurable fun x : F => c x (B x) := hc B
    have heq : (fun x : F => c x (B x)) = (fun x : F => c x b) := by
      funext x
      rw [hB x]
    rw [heq] at h
    exact h
  · intro hc b
    classical
    change Measurable fun x : F => c x (b x)
    let d := Module.finrank ℝ F
    let e : Module.Basis (Fin d) ℝ F := Module.finBasis ℝ F
    let coord : Fin d → (F →L[ℝ] ℝ) := fun i => LinearMap.toContinuousLinearMap (e.coord i)
    let L : Fin d → Fin d → (F →L[ℝ] F →L[ℝ] ℝ) := fun i j => (coord i).smulRight (coord j)
    have hdecomp : ∀ A : F →L[ℝ] F →L[ℝ] ℝ, A = ∑ i, ∑ j, A (e i) (e j) • L i j := fun A => by
      simpa only [L, coord] using bilinearForm_decomp_basis e A
    have hbmeas : ∀ i j, Measurable fun x : F => b x (e i) (e j) := fun i j =>
      (contMDiff_bilinearForm_apply b (e i) (e j)).continuous.measurable
    have hLmeas : ∀ i j, Measurable fun x : F => c x (L i j) := fun i j => hc (L i j)
    have hfun : (fun x : F => c x (b x)) = fun x : F => ∑ i, ∑ j, (b x (e i) (e j)) * c x (L i j) := by
      funext x
      conv_lhs => rw [hdecomp (b x)]
      exact continuousLinearMap_apply_sum_sum (c x) L (fun i j => b x (e i) (e j))
    rw [hfun]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (hbmeas i j).mul (hLmeas i j)

/-- Check of `IsSmoothTensorField`: on a vector space it is the smoothness of `⟨c, b⟩` for the
constant forms `b`, that is, of the components of `c`. -/
theorem isSmoothTensorField_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (c : F → (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] ℝ) : IsSmoothTensorField 𝓘(ℝ, F) (S := F) c ↔ ∀ b : F →L[ℝ] F →L[ℝ] ℝ, ContDiff ℝ ∞ fun x ↦ c x b := by
  constructor
  · intro hc b
    obtain ⟨B, hB⟩ := exists_smoothBilinearForm_const (F := F) b
    have h : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (fun x : F => c x (B x)) := hc B
    have hdiff : ContDiff ℝ ∞ (fun x : F => c x (B x)) := h.contDiff
    have heq : (fun x : F => c x (B x)) = (fun x : F => c x b) := by
      funext x
      rw [hB x]
    rw [heq] at hdiff
    exact hdiff
  · intro hc b
    classical
    change ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ fun x : F => c x (b x)
    let d := Module.finrank ℝ F
    let e : Module.Basis (Fin d) ℝ F := Module.finBasis ℝ F
    let coord : Fin d → (F →L[ℝ] ℝ) := fun i => LinearMap.toContinuousLinearMap (e.coord i)
    let L : Fin d → Fin d → (F →L[ℝ] F →L[ℝ] ℝ) := fun i j => (coord i).smulRight (coord j)
    have hdecomp : ∀ A : F →L[ℝ] F →L[ℝ] ℝ, A = ∑ i, ∑ j, A (e i) (e j) • L i j := fun A => by
      simpa only [L, coord] using bilinearForm_decomp_basis e A
    have hfun : (fun x : F => c x (b x)) = fun x : F => ∑ i, ∑ j, (b x (e i) (e j)) * c x (L i j) := by
      funext x
      conv_lhs => rw [hdecomp (b x)]
      exact continuousLinearMap_apply_sum_sum (c x) L (fun i j => b x (e i) (e j))
    have hsum : ContDiff ℝ ∞ (fun x : F => ∑ i, ∑ j, (b x (e i) (e j)) * c x (L i j)) := by
      refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
      exact ((contMDiff_bilinearForm_apply b (e i) (e j)).contDiff).mul (hc (L i j))
    rw [hfun]
    exact hsum.contMDiff

end Kallenberg.Internal.StochasticGeometry
