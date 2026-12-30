/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.Internal.StochasticGeometry.TraceBasis
public import Kallenberg.Internal.StochasticGeometry.GradientField
import Kallenberg.Internal.StochasticGeometry.MetricPairing
-- `import all` for the private `bilinearForm_frame_apply`, `metric_frame_isInvertible`
import all Kallenberg.Internal.StochasticGeometry.GradientField

/-! # Auxiliary results: Smooth positive metric contraction

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TraceClocks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace TraceTensor

/-- The linear trace of a bilinear form on the tangent space at `x`, bundled as a continuous linear
form on the finite-dimensional space of bilinear forms. -/
noncomputable def tr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] (ρ : SmoothRiemannianMetric I S) (x : S) :
    (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b ↦ metricTrace ρ x b
      map_add' := fun b₁ b₂ ↦ by
        simp [metricTrace]
      map_smul' := fun c b ↦ by
        simp [metricTrace, map_smul] }

/-- The bundled trace is `metricTrace`. -/
theorem apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] (ρ : SmoothRiemannianMetric I S) (x : S)
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    tr ρ x b = metricTrace ρ x b := rfl

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- In local coordinates, the coordinate vectors at a point of the domain form a basis of the
tangent space. -/
private lemma coordVector_basis {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) :
    ∃ e : Module.Basis (Fin n) ℝ (TangentSpace I x), ∀ i, e i = z.coordVector i x := by
  have hli : LinearIndependent ℝ fun i : Fin n ↦ z.coordVector i x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h1 := congrArg (fun u : TangentSpace I x ↦ mvfderiv I (fun y ↦ z y k) x u) hg
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, (mvfderiv_coordVector z hx _).1] at h1
    simpa using h1
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun i : Fin n ↦ z.coordVector i x) := by
    intro u _
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun i ↦ mvfderiv I (fun y ↦ z y i) x u, (CoordinateFrame.expand z hx u).symm⟩
  exact ⟨Module.Basis.mk hli hsp, fun i ↦ Module.Basis.mk_apply hli hsp i⟩

end Coordinates

section Positive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S]

/-- The trace of a nonnegative bilinear form for a Riemannian metric is nonnegative. -/
theorem positive (ρ : SmoothRiemannianMetric I S) (x : S)
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (h : ∀ u, 0 ≤ b u u) :
    0 ≤ tr ρ x b := by
  obtain ⟨z, hz⟩ := exists_isNormalAt ρ x
  obtain ⟨e, he⟩ := coordVector_basis z hz.mem_source
  have horth : ∀ i j, ρ.inner x (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    have hmat := congrFun (congrFun hz.metricMatrix_eq_one i) j
    simpa [LocalCoordinates.metricMatrix, he, Matrix.one_apply] using hmat
  rw [apply ρ x b, metricTrace_eq_sum ρ x e horth b]
  exact Finset.sum_nonneg fun i _ ↦ h (e i)

end Positive

section Square

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The trace of `df ⊗ df` is the squared norm of the gradient of `f`. -/
theorem square (ρ : SmoothRiemannianMetric I S) (f : C^∞⟮I, S; ℝ⟯) (x : S) :
    tr ρ x (tensorForm I (mvfderiv I f) (mvfderiv I f) x) =
      ρ.inner x (metricGradient ρ f x) (metricGradient ρ f x) := by
  set df : TangentSpace I x →L[ℝ] ℝ := mvfderiv I f x
  set g : TangentSpace I x := metricGradient ρ f x
  have hT : (ρ.inner x).inverse.comp (tensorForm I (mvfderiv I f) (mvfderiv I f) x) = df.smulRight g := by
    ext v
    simp [tensorForm, ContinuousLinearMap.smulRight_apply, map_smul, metricGradient, g, df]
  rw [apply ρ x, metricTrace, hT]
  change LinearMap.trace ℝ (TangentSpace I x) (df.toLinearMap.smulRight g) = _
  rw [LinearMap.trace_smulRight]
  exact (MetricPairing.inner_metricGradient ρ f x g).symm

end Square

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The trace of an endomorphism of a finite-dimensional normed space, as a continuous linear form.
-/
private noncomputable def traceEnd (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.trace ℝ E A.toLinearMap
      map_add' := fun A B ↦ by simp
      map_smul' := fun c A ↦ by simp }

/-- In a tangent frame, `metricTrace` is the trace of the frame endomorphism `G⁻¹ B`. -/
private lemma metricTrace_eq_frame_trace (ρ : SmoothRiemannianMetric I S) (x₀ y : S)
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (b : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :
    metricTrace ρ y b =
      LinearMap.trace ℝ E (((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, ρ.inner y⟩).2).inverse.comp
        ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, b⟩).2)).toLinearMap := by
  let e := trivializationAt E (TangentSpace I) x₀
  let F2 := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀
  let G : E →L[ℝ] E →L[ℝ] ℝ := (F2 ⟨y, ρ.inner y⟩).2
  let B : E →L[ℝ] E →L[ℝ] ℝ := (F2 ⟨y, b⟩).2
  let F : E ≃L[ℝ] TangentSpace I y := (e.continuousLinearEquivAt ℝ y hy).symm
  let Fl : E →L[ℝ] TangentSpace I y := F
  let Fs : TangentSpace I y →L[ℝ] E := F.symm
  have hF : ∀ v : E, F v = e.symm y v := fun v ↦ by
    rw [show F v = e.symmL ℝ y v from by
      change ((e.continuousLinearEquivAt ℝ y hy).symm : E → TangentSpace I y) v = _
      rw [Bundle.Trivialization.symm_continuousLinearEquivAt_eq e hy]]
    exact e.symmL_apply hy v
  have hG : ∀ v w : E, G v w = ρ.inner y (F v) (F w) := by
    intro v w
    rw [bilinearForm_frame_apply x₀ y hy (ρ.inner y) v w, ← hF v, ← hF w]
  have hB : ∀ v w : E, B v w = b (F v) (F w) := by
    intro v w
    rw [bilinearForm_frame_apply x₀ y hy b v w, ← hF v, ← hF w]
  let T : TangentSpace I y →L[ℝ] TangentSpace I y := (ρ.inner y).inverse.comp b
  have hcomp : G.inverse.comp B = Fs.comp (T.comp Fl) := by
    ext v
    have hinvG : G.IsInvertible := metric_frame_isInvertible ρ x₀ y hy
    refine (hinvG.inverse_apply_eq (x := F.symm (T (F v)))).2 ?_
    ext w
    calc
      B v w = b (F v) (F w) := hB v w
      _ = ρ.inner y ((ρ.inner y).inverse (b (F v))) (F w) := by
        rw [(PositiveMetric.invertible ρ y).self_apply_inverse (b (F v))]
      _ = ρ.inner y (T (F v)) (F w) := rfl
      _ = ρ.inner y (F (F.symm (T (F v)))) (F w) := by rw [F.apply_symm_apply]
      _ = G (F.symm (T (F v))) w := (hG (F.symm (T (F v))) w).symm
  change LinearMap.trace ℝ (TangentSpace I y) T.toLinearMap =
    LinearMap.trace ℝ E (G.inverse.comp B).toLinearMap
  rw [hcomp]
  symm
  let Flₗ : E →ₗ[ℝ] TangentSpace I y := Fl.toLinearMap
  let Fsₗ : TangentSpace I y →ₗ[ℝ] E := Fs.toLinearMap
  let Gₗ : TangentSpace I y →ₗ[ℝ] E := Fsₗ.comp T.toLinearMap
  have hcomm := LinearMap.trace_comp_comm' (R := ℝ) (M := E) (N := TangentSpace I y) Flₗ Gₗ
  have hgf : Gₗ.comp Flₗ = ((Fs.comp (T.comp Fl) : E →L[ℝ] E)).toLinearMap := by
    ext v
    rfl
  have hfg : Flₗ.comp Gₗ = T.toLinearMap := by
    ext v
    simp [Flₗ, Fsₗ, Gₗ, Fl, Fs, F]
  rw [← hgf, ← hfg]
  exact hcomm

/-- The trace `tr ρ` of a Riemannian metric is a smooth tensor field. -/
theorem smooth (ρ : SmoothRiemannianMetric I S) : IsSmoothTensorField I (tr ρ) := by
  intro b x₀
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let G : S → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, ρ.inner y⟩).2
  let B : S → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, b y⟩).2
  have hG : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ G x₀ :=
    (Bundle.contMDiffAt_section (E := fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀).1 (ρ.contMDiff x₀)
  have hB : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B x₀ :=
    (Bundle.contMDiffAt_section (E := fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀).1 (b.contMDiff x₀)
  have hx₀ : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hinv : ContMDiffAt I 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E) ∞ (fun y ↦ (G y).inverse) x₀ :=
    (metric_frame_isInvertible ρ x₀ x₀ hx₀).contDiffAt_map_inverse.contMDiffAt.comp x₀ hG
  have hT : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (fun y ↦ (G y).inverse.comp (B y)) x₀ :=
    hinv.clm_comp hB
  have htrace : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ LinearMap.trace ℝ E (((G y).inverse.comp (B y)) : E →L[ℝ] E).toLinearMap) x₀ :=
    (traceEnd E).contMDiff.contMDiffAt.comp x₀ hT
  refine htrace.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hx₀] with y hy
  rw [apply]
  exact metricTrace_eq_frame_trace ρ x₀ y hy (b y)

end Smooth

end TraceTensor

end Kallenberg.Internal.StochasticGeometry
