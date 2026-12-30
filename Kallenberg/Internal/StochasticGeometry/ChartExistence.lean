/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldFoundations
public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! # Auxiliary results: Interior charts and dimension

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionCalculus`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The extended chart at `x`, viewed as an open partial homeomorphism onto the interior of its
target. -/
private noncomputable def chartInteriorOpenPartialHomeomorph (x : S) :
    OpenPartialHomeomorph S E where
  toFun := extChartAt I x
  invFun := (extChartAt I x).symm
  source := (extChartAt I x).source ∩ (extChartAt I x) ⁻¹' interior (extChartAt I x).target
  target := interior (extChartAt I x).target
  map_source' := fun _ hy => hy.2
  map_target' := by
    intro y hy
    have hyt : y ∈ (extChartAt I x).target := interior_subset hy
    refine ⟨(extChartAt I x).map_target hyt, ?_⟩
    change (extChartAt I x) ((extChartAt I x).symm y) ∈ interior (extChartAt I x).target
    rw [(extChartAt I x).right_inv hyt]
    exact hy
  left_inv' := fun _ hy => (extChartAt I x).left_inv hy.1
  right_inv' := fun _ hy => (extChartAt I x).right_inv (interior_subset hy)
  continuousOn_toFun := (continuousOn_extChartAt (I := I) (x := x)).mono (fun _ hy => hy.1)
  continuousOn_invFun := (continuousOn_extChartAt_symm (I := I) x).mono interior_subset
  open_source := (continuousOn_extChartAt (I := I) (x := x)).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := I) x) isOpen_interior
  open_target := isOpen_interior

private lemma chartInteriorOpenPartialHomeomorph_apply (x : S) (y : S) :
    chartInteriorOpenPartialHomeomorph (I := I) x y = extChartAt I x y :=
  rfl

private lemma chartInteriorOpenPartialHomeomorph_symm_apply (x : S) (y : E) :
    (chartInteriorOpenPartialHomeomorph (I := I) x).symm y = (extChartAt I x).symm y :=
  rfl

private lemma chartInteriorOpenPartialHomeomorph_target (x : S) :
    (chartInteriorOpenPartialHomeomorph (I := I) x).target =
      interior (extChartAt I x).target :=
  rfl

/-- The point `x` lies in the source of the restricted chart around it. -/
private lemma mem_chartInteriorOpenPartialHomeomorph_source [BoundarylessManifold I S] (x : S) :
    x ∈ (chartInteriorOpenPartialHomeomorph (I := I) x).source := by
  refine ⟨mem_extChartAt_source (I := I) x, ?_⟩
  exact (ModelWithCorners.isInteriorPoint_iff (I := I) (x := x)).1
    (BoundarylessManifold.isInteriorPoint (I := I) (x := x))

/-- The continuous linear equivalence from `E` to the standard Fin model of its dimension. -/
private noncomputable def finModelEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun ℝ])

/-- The open partial homeomorphism from the restricted extended chart to the standard Fin model. -/
private noncomputable def chartLocalHomeomorph [FiniteDimensional ℝ E] (x : S) :
    OpenPartialHomeomorph S (Fin (Module.finrank ℝ E) → ℝ) :=
  (chartInteriorOpenPartialHomeomorph (I := I) x).trans
    (finModelEquiv E).toHomeomorph.toOpenPartialHomeomorph

private lemma chartLocalHomeomorph_apply [FiniteDimensional ℝ E] (x : S) (y : S) :
    chartLocalHomeomorph (I := I) x y = finModelEquiv E (extChartAt I x y) := by
  dsimp only [chartLocalHomeomorph]
  rw [OpenPartialHomeomorph.trans_apply]
  simp only [Homeomorph.toOpenPartialHomeomorph_apply, ContinuousLinearEquiv.coe_toHomeomorph,
    chartInteriorOpenPartialHomeomorph_apply]

private lemma chartLocalHomeomorph_symm_apply [FiniteDimensional ℝ E] (x : S)
    (y : Fin (Module.finrank ℝ E) → ℝ) :
    (chartLocalHomeomorph (I := I) x).symm y =
      (extChartAt I x).symm ((finModelEquiv E).symm y) := by
  dsimp only [chartLocalHomeomorph]
  rw [OpenPartialHomeomorph.coe_trans_symm]
  change (chartInteriorOpenPartialHomeomorph (I := I) x).symm
    ((finModelEquiv E).toHomeomorph.symm y) = _
  rw [chartInteriorOpenPartialHomeomorph_symm_apply]
  rw [← ContinuousLinearEquiv.toHomeomorph_symm]
  simp only [ContinuousLinearEquiv.coe_toHomeomorph]

private lemma chartLocalHomeomorph_source [FiniteDimensional ℝ E] (x : S) :
    (chartLocalHomeomorph (I := I) x).source =
      (chartInteriorOpenPartialHomeomorph (I := I) x).source := by
  dsimp only [chartLocalHomeomorph]
  rw [OpenPartialHomeomorph.trans_source]
  simp only [Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ]

private lemma chartLocalHomeomorph_target [FiniteDimensional ℝ E] (x : S) :
    (chartLocalHomeomorph (I := I) x).target =
      (finModelEquiv E).symm ⁻¹' (chartInteriorOpenPartialHomeomorph (I := I) x).target := by
  dsimp only [chartLocalHomeomorph]
  rw [OpenPartialHomeomorph.trans_target]
  rw [Homeomorph.toOpenPartialHomeomorph_target, Set.univ_inter]
  rw [Homeomorph.toOpenPartialHomeomorph_symm_apply]
  rw [← ContinuousLinearEquiv.toHomeomorph_symm]
  simp only [ContinuousLinearEquiv.coe_toHomeomorph]

/-- Local coordinates around any point of a boundaryless manifold, in the Fin model of the
dimension of `E`. -/
private noncomputable def localCoordinatesOfPoint [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    [BoundarylessManifold I S] (x : S) :
    LocalCoordinates I S (Module.finrank ℝ E) := by
  let φ := chartLocalHomeomorph (I := I) x
  refine ⟨φ, ?_, ?_⟩
  · have hsrc : φ.source ⊆ (extChartAt I x).source := by
      rw [chartLocalHomeomorph_source]
      exact fun _ hy => hy.1
    have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I x) (extChartAt I x).source := by
      simpa only [extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := x)
    have hL : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞
        (finModelEquiv E : E → Fin (Module.finrank ℝ E) → ℝ) :=
      ((finModelEquiv E : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))).contMDiff
    have hfun : (φ : S → Fin (Module.finrank ℝ E) → ℝ) =
        finModelEquiv E ∘ extChartAt I x := by
      funext y
      exact chartLocalHomeomorph_apply (I := I) x y
    rw [hfun]
    exact hL.comp_contMDiffOn (hchart.mono hsrc)
  · have hchart : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I x).symm
        (interior (extChartAt I x).target) :=
      (contMDiffOn_extChartAt_symm (I := I) x).mono interior_subset
    have hL : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) 𝓘(ℝ, E) ∞
        ((finModelEquiv E).symm : (Fin (Module.finrank ℝ E) → ℝ) → E) :=
      ((finModelEquiv E).symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E).contMDiff
    have hLtarget : ContMDiffOn 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) 𝓘(ℝ, E) ∞
        ((finModelEquiv E).symm : (Fin (Module.finrank ℝ E) → ℝ) → E)
        ((finModelEquiv E).symm ⁻¹' interior (extChartAt I x).target) :=
      hL.contMDiffOn.mono (Set.subset_univ _)
    have hfun : (φ.symm : (Fin (Module.finrank ℝ E) → ℝ) → S) =
        (extChartAt I x).symm ∘ (finModelEquiv E).symm := by
      funext y
      exact chartLocalHomeomorph_symm_apply (I := I) x y
    rw [hfun, chartLocalHomeomorph_target, chartInteriorOpenPartialHomeomorph_target]
    exact hchart.comp hLtarget (by intro y hy; exact hy)

/-- The point `x` lies in the source of its constructed local coordinates. -/
private lemma mem_localCoordinatesOfPoint_source [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    [BoundarylessManifold I S] (x : S) :
    x ∈ (localCoordinatesOfPoint (I := I) x).source := by
  change x ∈ (chartLocalHomeomorph (I := I) x).source
  rw [chartLocalHomeomorph_source]
  exact mem_chartInteriorOpenPartialHomeomorph_source (I := I) x

/-- Check of `LocalCoordinates`: in a manifold without boundary there are local coordinates near
every point, and their number is the dimension. -/
theorem exists_localCoordinates_mem_source [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    [BoundarylessManifold I S] (x : S) :
    (∃ z : LocalCoordinates I S (Module.finrank ℝ E), x ∈ z.source) ∧
      ∀ (n : ℕ) (z : LocalCoordinates I S n), x ∈ z.source → n = Module.finrank ℝ E := by
  constructor
  · exact ⟨localCoordinatesOfPoint (I := I) x, mem_localCoordinatesOfPoint_source (I := I) x⟩
  · intro n z hx
    obtain ⟨A, _⟩ := CoordinateFrame.mvfderiv_isInvertible z hx
    have h1 : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ (Fin n → ℝ) :=
      A.toLinearEquiv.finrank_eq
    have h2 : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    have h3 : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
      (tangentSpaceCastModel (I := I) x).toLinearEquiv.finrank_eq
    calc
      n = Module.finrank ℝ (Fin n → ℝ) := h2.symm
      _ = Module.finrank ℝ (TangentSpace I x) := h1.symm
      _ = Module.finrank ℝ E := h3

end Kallenberg.Internal.StochasticGeometry
