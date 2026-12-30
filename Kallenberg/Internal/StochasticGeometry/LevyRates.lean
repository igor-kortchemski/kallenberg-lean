/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.StochasticGeometry.MaximalDiffusions
public import Kallenberg.Internal.StochasticGeometry.ConvolutionDrift
public import Kallenberg.Internal.StochasticGeometry.InvariantLaws
public import Kallenberg.Internal.StochasticGeometry.InvariantMetric
public import Kallenberg.Internal.StochasticGeometry.GermHessian
-- `import all` for the private `dL_comp_dInvL`
import all Kallenberg.Internal.StochasticGeometry.InvariantMetric
-- `import all` for the private `mvfderiv_congr_of_eventuallyEq`
import all Kallenberg.Internal.StochasticGeometry.GermHessian
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
import Kallenberg.Internal.StochasticGeometry.TensorRates

/-! # Auxiliary results: Stationary increments and constant frame components

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InvariantDiffusions`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace LevyRates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The `i`-th coordinate covector of a chart, as a field of covectors on the group. -/
private noncomputable def coordCovector {d : ℕ} (z : LocalCoordinates I G d) (i : Fin d) :
    ∀ y : G, TangentSpace I y →L[ℝ] ℝ :=
  fun y => mvfderiv I (fun z' : G => z z' i) y

/-- Pull back a bilinear form along a linear map between tangent spaces. -/
private noncomputable def pullLinearMap {x y : G}
    (L : TangentSpace I y →L[ℝ] TangentSpace I x) :
    (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ]
      (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) where
  toFun b := ((L.precomp ℝ).comp (b.comp L))
  map_add' b₁ b₂ := by ext u w; simp
  map_smul' c b := by ext u w; simp

omit [Group G] in
/-- Evaluation of `pullLinearMap`. -/
private lemma pullLinearMap_apply {x y : G}
    (L : TangentSpace I y →L[ℝ] TangentSpace I x)
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (u w : TangentSpace I y) :
    pullLinearMap L b u w = b (L u) (L w) := by
  simp [pullLinearMap]

/-- For a Lie group there are compactly supported smooth functions vanishing at the identity whose
differentials at the identity are the coordinate covectors of a chart. -/
private lemma exists_coordinate_tests
    [FiniteDimensional ℝ E] [LieGroup I ∞ G] [BoundarylessManifold I G] [T2Space G]
    [SecondCountableTopology G] :
    ∃ (z : LocalCoordinates I G (Module.finrank ℝ E)) (_ : (1 : G) ∈ z.source)
      (f : Fin (Module.finrank ℝ E) → C^∞⟮I, G; ℝ⟯),
      (∀ i, HasCompactSupport (f i : G → ℝ)) ∧
        (∀ i, f i 1 = 0) ∧
          (∀ i, mvfderiv I (f i : G → ℝ) 1 = coordCovector z i 1) := by
  classical
  let d := Module.finrank ℝ E
  obtain ⟨⟨z, hz⟩, -⟩ :=
    Kallenberg.Internal.StochasticGeometry.exists_localCoordinates_mem_source (I := I) (S := G) (1 : G)
  let U : Set G := z.source
  have hUopen : IsOpen U := z.toOpenPartialHomeomorph.open_source
  obtain ⟨q, hqcompact, hqsupp, -, hqoneSet⟩ :=
    SmoothCutoff.cutoff (I := I) (K := ({1} : Set G)) (U := U) isCompact_singleton hUopen
      (by simpa using hz)
  rw [nhdsSet_singleton] at hqoneSet
  let ffun : Fin d → G → ℝ := fun i y => q y * (z y i - z 1 i)
  have hz_at (y : G) (hy : y ∈ U) : ContMDiffAt I 𝓘(ℝ, Fin d → ℝ) ∞ (fun z' : G => z z') y :=
    z.contMDiffOn.contMDiffAt (hUopen.mem_nhds hy)
  have hsub_tsupport (i : Fin d) : tsupport (ffun i) ⊆ tsupport (q : G → ℝ) := by
    refine closure_mono fun y hy => ?_
    by_contra hq0
    have hq0' : q y = 0 := by simpa [Function.mem_support] using hq0
    exact hy (by simp [ffun, hq0'])
  have hffun_smooth : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ffun i) := by
    intro i
    refine contMDiff_of_tsupport fun y hy => ?_
    have hyU : y ∈ U := hqsupp (hsub_tsupport i hy)
    have hzi : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z' : G => z z' i) y :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contMDiff.contMDiffAt).comp y
        (hz_at y hyU)
    exact q.contMDiff.contMDiffAt.mul (hzi.sub contMDiffAt_const)
  let f : Fin d → C^∞⟮I, G; ℝ⟯ := fun i => ⟨ffun i, hffun_smooth i⟩
  have hf_compact : ∀ i, HasCompactSupport (f i : G → ℝ) := by
    intro i
    refine hqcompact.mono ?_
    intro y hy
    by_contra hqne
    have hq0 : q y = 0 := not_not.mp hqne
    exact hy (by simp [f, ffun, hq0])
  have hf_zero : ∀ i, f i 1 = 0 := by
    intro i
    change q 1 * (z 1 i - z 1 i) = 0
    simp
  have hf_deriv : ∀ i, mvfderiv I (f i : G → ℝ) 1 = coordCovector z i 1 := by
    intro i
    have hgerm : (fun y : G => (f i : G → ℝ) y) =ᶠ[𝓝 (1 : G)] fun y => z y i - z 1 i := by
      filter_upwards [hqoneSet] with y hy
      change q y * (z y i - z 1 i) = z y i - z 1 i
      rw [hy, one_mul]
    have h1 : mvfderiv I (f i : G → ℝ) 1 = mvfderiv I (fun y : G => z y i - z 1 i) 1 :=
      mvfderiv_congr_of_eventuallyEq hgerm
    have hzi_md : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y : G => z y i) 1 :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contMDiff.contMDiffAt).comp 1
        (hz_at 1 hz)).mdifferentiableAt (by simp)
    have h2 : mvfderiv I (fun y : G => z y i - z 1 i) 1 = mvfderiv I (fun y : G => z y i) 1 := by
      have hEq : (fun y : G => z y i - z 1 i) = (fun y : G => z y i) - (fun _ : G => z 1 i) := rfl
      rw [hEq, mvfderiv_sub hzi_md mdifferentiableAt_const, mvfderiv_const, sub_zero]
    exact h1.trans h2
  exact ⟨z, hz, f, hf_compact, hf_zero, hf_deriv⟩

/-- Expansion of a bilinear form at the identity in the coordinate covectors. -/
private lemma bilinearForm_eq_sum_coord {d : ℕ} (z : LocalCoordinates I G d)
    (hz : (1 : G) ∈ z.source)
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ) :
    b = ∑ i : Fin d, ∑ j : Fin d,
      b (z.coordVector i 1) (z.coordVector j 1) •
        tensorForm I (coordCovector z i) (coordCovector z j) 1 := by
  ext u w
  rw [eq_sum_apply_coordVector z hz b u w]
  simp [tensorForm, coordCovector]

/-- Expansion of the pull-back of a bilinear form in the coordinate covectors. -/
private lemma pull_expansion {d : ℕ} {x : G} (z : LocalCoordinates I G d)
    (hz : (1 : G) ∈ z.source)
    (L : TangentSpace I x →L[ℝ] TangentSpace I (1 : G))
    (q : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ) :
    q (pullLinearMap L b) = ∑ i : Fin d, ∑ j : Fin d,
      b (z.coordVector i 1) (z.coordVector j 1) *
        q (pullLinearMap L (tensorForm I (coordCovector z i) (coordCovector z j) 1)) := by
  conv_lhs => rw [bilinearForm_eq_sum_coord z hz b]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The derivative of a product of two functions vanishing at the identity vanishes at the
identity. -/
private lemma mvfderiv_mul_apply_eq_zero [LieGroup I ∞ G] {d : ℕ}
    (f : Fin d → C^∞⟮I, G; ℝ⟯) (hf0 : ∀ i, f i 1 = 0)
    (i j : Fin d) (w : TangentSpace I (1 : G)) :
    mvfderiv I ((f i * f j : C^∞⟮I, G; ℝ⟯) : G → ℝ) 1 w = 0 := by
  have h := mvfderiv_mul (I := I) (𝕜 := ℝ) (x := (1 : G))
    ((f i).contMDiff.mdifferentiableAt (x := (1 : G)) (by simp))
    ((f j).contMDiff.mdifferentiableAt (x := (1 : G)) (by simp))
  have hw := congrArg (fun L : TangentSpace I (1 : G) →L[ℝ] ℝ => L w) h
  simpa [hf0 i, hf0 j] using hw

/-- The Hessian at the identity of a product of two functions vanishing at the identity is the
sum of the two pure products of their differentials. -/
private lemma hessian_mul_eq_tensorForms [LieGroup I ∞ G] {d : ℕ} (z : LocalCoordinates I G d)
    (D : HessianConnection I G) (f : Fin d → C^∞⟮I, G; ℝ⟯) (hf0 : ∀ i, f i 1 = 0)
    (hdf : ∀ i, mvfderiv I (f i : G → ℝ) 1 = coordCovector z i 1)
    (i j : Fin d) :
    D.hessian (f i * f j) 1 =
      tensorForm I (coordCovector z i) (coordCovector z j) 1 +
        tensorForm I (coordCovector z j) (coordCovector z i) 1 := by
  ext u w
  rw [GermHessian.mul D (f i) (f j) 1 u w]
  simp [hf0 i, hf0 j, hdf i, hdf j, tensorForm]
  ring

/-- The pull-back of the swapped pure tensor is the transpose of the pull-back. -/
private lemma pull_symm {d : ℕ} {x : G} (z : LocalCoordinates I G d)
    (L : TangentSpace I x →L[ℝ] TangentSpace I (1 : G)) (i j : Fin d) (u w : TangentSpace I x) :
    pullLinearMap L (tensorForm I (coordCovector z j) (coordCovector z i) 1) u w =
      pullLinearMap L (tensorForm I (coordCovector z i) (coordCovector z j) 1) w u := by
  simp [pullLinearMap_apply, tensorForm, coordCovector]
  ring

/-- The `back` equation for a product of test functions gives the value of the pulled-back tensor
on the pure product of the two differentials. -/
private lemma pull_beta_eq_of_back_prod [LieGroup I ∞ G] {d : ℕ} {x : G}
    (z : LocalCoordinates I G d) (D : HessianConnection I G) (f : Fin d → C^∞⟮I, G; ℝ⟯)
    (hf0 : ∀ i, f i 1 = 0)
    (hdf : ∀ i, mvfderiv I (f i : G → ℝ) 1 = coordCovector z i 1)
    (L : TangentSpace I x →L[ℝ] TangentSpace I (1 : G)) (v : TangentSpace I x)
    (q : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hsymm : ∀ b b' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      (∀ u w, b' u w = b w u) → q b' = q b)
    (i j : Fin d) {dij : ℝ}
    (hback : mvfderiv I ((f i * f j : C^∞⟮I, G; ℝ⟯) : G → ℝ) 1 (L v) +
      1 / 2 * q (pullLinearMap L (D.hessian (f i * f j) 1)) = dij) :
    q (pullLinearMap L (tensorForm I (coordCovector z i) (coordCovector z j) 1)) = dij := by
  have hderiv := mvfderiv_mul_apply_eq_zero (I := I) f hf0 i j (L v)
  have hH := hessian_mul_eq_tensorForms (I := I) z D f hf0 hdf i j
  have hqH : q (pullLinearMap L (D.hessian (f i * f j) 1)) = 2 * dij := by
    rw [hderiv, zero_add] at hback
    linarith
  have hlin : q (pullLinearMap L (D.hessian (f i * f j) 1)) =
      q (pullLinearMap L (tensorForm I (coordCovector z i) (coordCovector z j) 1)) +
        q (pullLinearMap L (tensorForm I (coordCovector z j) (coordCovector z i) 1)) := by
    rw [hH]
    simp only [map_add]
  have hsym : q (pullLinearMap L (tensorForm I (coordCovector z j) (coordCovector z i) 1)) =
      q (pullLinearMap L (tensorForm I (coordCovector z i) (coordCovector z j) 1)) :=
    hsymm _ _ (pull_symm z L i j)
  linarith

/-- If two linear forms on bilinear forms at the identity agree on the pure products of the
coordinate covectors, they agree everywhere. -/
private lemma pull_eq_of_tensorForm {d : ℕ} {x : G} (z : LocalCoordinates I G d)
    (hz : (1 : G) ∈ z.source)
    (L : TangentSpace I x →L[ℝ] TangentSpace I (1 : G))
    (q : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (Q₀ : (TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hQ : ∀ i j : Fin d, q (pullLinearMap L (tensorForm I (coordCovector z i) (coordCovector z j) 1)) =
      Q₀ (tensorForm I (coordCovector z i) (coordCovector z j) 1))
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ) :
    q (pullLinearMap L b) = Q₀ b := by
  have hexp : Q₀ b = ∑ i : Fin d, ∑ j : Fin d,
      b (z.coordVector i 1) (z.coordVector j 1) *
        Q₀ (tensorForm I (coordCovector z i) (coordCovector z j) 1) := by
    conv_lhs => rw [bilinearForm_eq_sum_coord z hz b]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [pull_expansion z hz L q b, hexp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hQ i j]

/-- The pairing at the identity with the coordinate vector frame evaluates on a pure product of
coordinate covectors to the corresponding coefficient. -/
private lemma pairing_eq_of_sum {d : ℕ} (z : LocalCoordinates I G d) (hz : (1 : G) ∈ z.source)
    (w : Fin d → Fin d → ℝ)
    (Q₀ : (TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hQ₀ : ∀ b, Q₀ b = ∑ p : Fin d × Fin d,
      w p.1 p.2 * b (z.coordVector p.1 1) (z.coordVector p.2 1))
    (i j : Fin d) :
    Q₀ (tensorForm I (coordCovector z i) (coordCovector z j) 1) = w i j := by
  classical
  rw [hQ₀]
  rw [Fintype.sum_prod_type]
  have hterm (k l : Fin d) :
      w k l * (tensorForm I (coordCovector z i) (coordCovector z j) 1
          (z.coordVector k 1)) (z.coordVector l 1) =
        w k l * ((if k = i then (1 : ℝ) else 0) * (if l = j then 1 else 0)) := by
    have hk : coordCovector z i 1 (z.coordVector k 1) = if k = i then 1 else 0 := by
      have h := (mvfderiv_coordVector (I := I) (z := z) hz k).1 i
      simpa [coordCovector] using h
    have hl : coordCovector z j 1 (z.coordVector l 1) = if l = j then 1 else 0 := by
      have h := (mvfderiv_coordVector (I := I) (z := z) hz l).1 j
      simpa [coordCovector] using h
    have hval : tensorForm I (coordCovector z i) (coordCovector z j) 1
        (z.coordVector k 1) (z.coordVector l 1) =
        coordCovector z i 1 (z.coordVector k 1) * coordCovector z j 1 (z.coordVector l 1) := by
      simp [tensorForm]
    rw [hval, hk, hl]
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [hlj]
    · intro hj; simp at hj
  · intro k _ hki
    simp [hki]
  · intro hi; simp at hi

end LevyRates

end Kallenberg.Internal.StochasticGeometry

namespace Kallenberg.Internal.StochasticGeometry

/-- [kallenberg2021], Theorem 35.25: the process `X` in a Lie group with stationary left
increments independent of the past in the filtration `𝓕` is continuous if and only if its local
drift and local diffusion rates are given by a smooth left-invariant vector field and a smooth
left-invariant tensor field. -/
theorem isContinuousLeftLevyProcess_iff_exists_isLeftInvariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [BoundarylessManifold I G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I G} (hρ : IsLeftInvariantMetric ρ)
    {D : HessianConnection I G} (hD : D.IsRiemannianConnection ρ) {X : ℝ≥0 → Ω → G} {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)}
    (hA : IsLocalDrift D 𝓕 P X A) {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : IsLocalDiffusionRate I 𝓕 P X C) :
    IsContinuousLeftLevyProcess X 𝓕 P ↔ ∃ (a : Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯)
      (c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ), IsLeftInvariantVectorField I a ∧ IsSmoothTensorField I c ∧
        IsLeftInvariantTensorField I c ∧ ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A t ω = a (X t ω) ∧ C t ω = c (X t ω) := by
  classical
  constructor
  · intro hX
    let d := Module.finrank ℝ E
    obtain ⟨z, hz, f, hf_compact, hf_zero, hdf⟩ := LevyRates.exists_coordinate_tests (I := I) (G := G)
    choose dfval hdfval using fun i : Fin d =>
      ConvolutionDrift.deterministic h𝓕 hρ hD hA hC hX (f i) (hf_compact i)
    have hprod_compact : ∀ i j : Fin d, HasCompactSupport ((f i * f j : C^∞⟮I, G; ℝ⟯) : G → ℝ) := by
      intro i j
      exact (hf_compact i).mul_right
    choose dprodval hdprodval using fun i j : Fin d =>
      ConvolutionDrift.deterministic h𝓕 hρ hD hA hC hX (f i * f j) (hprod_compact i j)
    have hdet_all : ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal,
        (∀ i : Fin d, ConvolutionDrift.back (X t ω) (A t ω) (C t ω) (f i) D = dfval i) ∧
          (∀ i j : Fin d, ConvolutionDrift.back (X t ω) (A t ω) (C t ω) (f i * f j) D = dprodval i j) := by
      have h1 : ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ᵐ t ∂lebesgueNNReal,
          ConvolutionDrift.back (X t ω) (A t ω) (C t ω) (f i) D = dfval i :=
        ae_all_iff.2 hdfval
      have h2 : ∀ᵐ ω ∂P, ∀ i j : Fin d, ∀ᵐ t ∂lebesgueNNReal,
          ConvolutionDrift.back (X t ω) (A t ω) (C t ω) (f i * f j) D = dprodval i j :=
        ae_all_iff.2 fun i => ae_all_iff.2 fun j => hdprodval i j
      filter_upwards [h1, h2] with ω hω1 hω2
      have hω1' : ∀ᵐ t ∂lebesgueNNReal, ∀ i : Fin d,
          ConvolutionDrift.back (X t ω) (A t ω) (C t ω) (f i) D = dfval i :=
        ae_all_iff.2 hω1
      have hω2' : ∀ᵐ t ∂lebesgueNNReal, ∀ i j : Fin d,
          ConvolutionDrift.back (X t ω) (A t ω) (C t ω) (f i * f j) D = dprodval i j :=
        ae_all_iff.2 fun i => ae_all_iff.2 fun j => hω2 i j
      filter_upwards [hω1', hω2'] with t ht1 ht2
      exact ⟨ht1, ht2⟩
    have hnorm : IsNormableSpace ℝ (TangentSpace I (1 : G)) := instIsNormableSpaceTangentSpace I 1
    let Q₀ : (TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      TensorRates.pairing (Finset.univ : Finset (Fin d × Fin d))
        (fun p => dprodval p.1 p.2) (fun p => z.coordVector p.1 1) (fun p => z.coordVector p.2 1)
    have hQ₀_sum : ∀ b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ,
        Q₀ b = ∑ p : Fin d × Fin d,
          dprodval p.1 p.2 * b (z.coordVector p.1 1) (z.coordVector p.2 1) := by
      intro b
      rw [TensorRates.pairing_apply]
    have hQ₀_beta : ∀ i j : Fin d,
        Q₀ (tensorForm I (LevyRates.coordCovector z i) (LevyRates.coordCovector z j) 1) = dprodval i j :=
      fun i j => LevyRates.pairing_eq_of_sum z hz dprodval Q₀ hQ₀_sum i j
    let vecCoord : Fin d → ℝ := fun i => dfval i - 1 / 2 * Q₀ (D.hessian (f i) 1)
    let u₀ : TangentSpace I (1 : G) := ∑ i : Fin d, vecCoord i • z.coordVector i 1
    obtain ⟨a, ha_left, ha_one⟩ := InvariantFrame.frame (I := I) (G := G) u₀
    obtain ⟨c, hc_smooth, hc_left, hc_one⟩ := InvariantMetric.tensor (I := I) (G := G) Q₀
    refine ⟨a, c, ha_left, hc_smooth, hc_left, ?_⟩
    filter_upwards [hdet_all] with ω hω
    filter_upwards [hω] with t ht
    let x : G := X t ω
    let v : TangentSpace I x := A t ω
    let q : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ := C t ω
    let L : TangentSpace I x →L[ℝ] TangentSpace I (1 : G) := mfderiv I I (fun y : G => x⁻¹ * y) x
    let Lp : TangentSpace I (1 : G) →L[ℝ] TangentSpace I x := mfderiv I I (fun y : G => x * y) 1
    have hsymm : ∀ b b' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
        (∀ u w, b' u w = b w u) → q b' = q b := by
      intro b b' hbb'
      exact hC.symm t ω b b' hbb'
    have hback_f (i : Fin d) :
        mvfderiv I (f i : G → ℝ) 1 (L v) +
          1 / 2 * q (LevyRates.pullLinearMap L (D.hessian (f i) 1)) = dfval i := by
      have hi := ht.1 i
      dsimp only [ConvolutionDrift.back] at hi
      dsimp only [x, v, q, L, LevyRates.pullLinearMap]
      exact hi
    have hback_prod (i j : Fin d) :
        mvfderiv I ((f i * f j : C^∞⟮I, G; ℝ⟯) : G → ℝ) 1 (L v) +
          1 / 2 * q (LevyRates.pullLinearMap L (D.hessian (f i * f j) 1)) = dprodval i j := by
      have hij := ht.2 i j
      dsimp only [ConvolutionDrift.back] at hij
      dsimp only [x, v, q, L, LevyRates.pullLinearMap]
      exact hij
    have hQ_beta : ∀ i j : Fin d,
        q (LevyRates.pullLinearMap L (tensorForm I (LevyRates.coordCovector z i) (LevyRates.coordCovector z j) 1)) =
          Q₀ (tensorForm I (LevyRates.coordCovector z i) (LevyRates.coordCovector z j) 1) := by
      intro i j
      rw [hQ₀_beta i j]
      exact LevyRates.pull_beta_eq_of_back_prod z D f hf_zero hdf L v q hsymm i j (hback_prod i j)
    have hQe : ∀ b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ,
        q (LevyRates.pullLinearMap L b) = Q₀ b :=
      fun b => LevyRates.pull_eq_of_tensorForm z hz L q Q₀ hQ_beta b
    have hcoord (i : Fin d) : mvfderiv I (fun y : G => z y i) 1 (L v) = vecCoord i := by
      have h := hback_f i
      have hdfi : mvfderiv I (f i : G → ℝ) 1 = mvfderiv I (fun y : G => z y i) 1 := by
        simpa [LevyRates.coordCovector] using hdf i
      rw [hdfi] at h
      rw [hQe (D.hessian (f i) 1)] at h
      simp only [vecCoord]
      linarith
    have hLv : L v = u₀ := by
      have hexp := CoordinateFrame.expand (I := I) z hz (L v)
      rw [hexp]
      exact Finset.sum_congr rfl fun i _ => by rw [hcoord i]
    have hLpL : ∀ w : TangentSpace I x, Lp (L w) = w := by
      intro w
      let wE : E := w
      have h := congrArg (fun K : E →L[ℝ] E => K wE) (dL_comp_dInvL (I := I) x)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
      exact h
    have hv : v = a x := by
      calc
        v = Lp (L v) := (hLpL v).symm
        _ = Lp u₀ := by rw [hLv]
        _ = a x := by
          have h := ha_left x 1
          rw [mul_one x] at h
          rw [ha_one] at h
          simpa [Lp] using h
    have hcx : c x = q := by
      ext b
      have hc' := hc_left x 1
      rw [mul_one x] at hc'
      have hleft : c x b = c 1 (LevyRates.pullLinearMap Lp b) := hc' b
      have h1 : c x b = Q₀ (LevyRates.pullLinearMap Lp b) := by
        rw [hleft, hc_one]
      have h2 : Q₀ (LevyRates.pullLinearMap Lp b) = q (LevyRates.pullLinearMap L (LevyRates.pullLinearMap Lp b)) :=
        (hQe (LevyRates.pullLinearMap Lp b)).symm
      have h3 : LevyRates.pullLinearMap L (LevyRates.pullLinearMap Lp b) = b := by
        ext u w
        rw [LevyRates.pullLinearMap_apply, LevyRates.pullLinearMap_apply]
        rw [hLpL u, hLpL w]
      calc
        c x b = Q₀ (LevyRates.pullLinearMap Lp b) := h1
        _ = q (LevyRates.pullLinearMap L (LevyRates.pullLinearMap Lp b)) := h2
        _ = q b := by rw [h3]
    exact ⟨hv, hcx.symm⟩
  · rintro ⟨a, c, ha, hc_smooth, hc_left, he⟩
    exact InvariantLaws.increments h𝓕 hρ hD hA hC a c ha hc_smooth hc_left he

end Kallenberg.Internal.StochasticGeometry
