/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.Internal.StochasticGeometry.OrthogonalProbes
public import Kallenberg.Internal.StochasticGeometry.TraceFreeSpan
public import Kallenberg.Internal.StochasticGeometry.BracketOrder
public import Kallenberg.Internal.StochasticGeometry.TraceTensor
import Kallenberg.StochasticGeometry.ManifoldIntegrals
import Kallenberg.Internal.StochasticGeometry.FormBundles
import Kallenberg.Internal.StochasticGeometry.MetricPairing

/-! # Auxiliary results: Zero brackets of trace-free forms

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TraceClocks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Gradients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The gradient of a sum of two smooth functions. -/
private lemma metricGradient_add (ρ : SmoothRiemannianMetric I S) (f g : C^∞⟮I, S; ℝ⟯) (x : S) :
    metricGradient ρ (f + g : C^∞⟮I, S; ℝ⟯) x = metricGradient ρ f x + metricGradient ρ g x := by
  refine ((eq_metricGradient_iff ρ _ x _).2 fun w ↦ ?_).symm
  simp only [ContMDiffMap.coe_add, mvfderiv_add
    (f.contMDiff.mdifferentiable (by simp) x) (g.contMDiff.mdifferentiable (by simp) x),
    add_apply, map_add, MetricPairing.inner_metricGradient]

/-- The gradient of a difference of two smooth functions. -/
private lemma metricGradient_sub (ρ : SmoothRiemannianMetric I S) (f g : C^∞⟮I, S; ℝ⟯) (x : S) :
    metricGradient ρ (f - g : C^∞⟮I, S; ℝ⟯) x = metricGradient ρ f x - metricGradient ρ g x := by
  refine ((eq_metricGradient_iff ρ _ x _).2 fun w ↦ ?_).symm
  simp only [ContMDiffMap.coe_sub, mvfderiv_sub
    (f.contMDiff.mdifferentiable (by simp) x) (g.contMDiff.mdifferentiable (by simp) x),
    sub_apply, map_sub, MetricPairing.inner_metricGradient]

/-- If the gradients of `f` and `g` are orthogonal at a point, then those of `f + g` and `f - g`
have the same norm there. -/
private lemma inner_add_eq_inner_sub (ρ : SmoothRiemannianMetric I S) (f g : C^∞⟮I, S; ℝ⟯) (x : S)
    (h : ρ.inner x (metricGradient ρ f x) (metricGradient ρ g x) = 0) :
    ρ.inner x (metricGradient ρ (f + g : C^∞⟮I, S; ℝ⟯) x) (metricGradient ρ (f + g : C^∞⟮I, S; ℝ⟯) x) =
      ρ.inner x (metricGradient ρ (f - g : C^∞⟮I, S; ℝ⟯) x)
        (metricGradient ρ (f - g : C^∞⟮I, S; ℝ⟯) x) := by
  have h' : ρ.inner x (metricGradient ρ g x) (metricGradient ρ f x) = 0 := by rw [ρ.symm, h]
  rw [metricGradient_add, metricGradient_sub]
  simp only [map_add, map_sub, add_apply, sub_apply, h, h']
  ring

end Gradients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous]

/-- The square of the differential of a smooth function, as a smooth bilinear form whose covariation
has the versions of the quadratic variation of the function along the process. -/
private lemma exists_square (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → S} (hM : IsManifoldSemimartingale I 𝓕 P M)
    (f : C^∞⟮I, S; ℝ⟯) :
    ∃ q : SmoothBilinearForm I S, (∀ (x : S) (w : TangentSpace I x), q x w w = mvfderiv I f x w * mvfderiv I f x w) ∧
      ∀ C : ℝ≥0 → Ω → ℝ, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (M t ω)) (fun t ω ↦ f (M t ω)) C →
        IsManifoldCovariation I 𝓕 P M q C := by
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv f
  obtain ⟨q, hq⟩ := exists_smoothBilinearForm_eq_tensorForm α α
  refine ⟨q, fun x w ↦ by rw [(hq x).2, hα], fun C hC ↦ ?_⟩
  have h1 : (q : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
      tensorForm I (fun x ↦ mvfderiv I f x) fun x ↦ mvfderiv I f x := by
    funext x
    ext u v
    rw [(hq x).2 u v, hα x]
    rfl
  rw [h1]
  exact (isManifoldCovariation_tensorForm_iff h𝓕 hM f f C).2 hC

/-- For two functions with gradients orthogonal everywhere, an isotropic martingale has covariation
zero for a smooth form whose quadratic form is the product of the two differentials. -/
private lemma exists_product (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S}
    {M : ℝ≥0 → Ω → S} (hM : IsIsotropicMartingale ρ D 𝓕 P M) (f g : C^∞⟮I, S; ℝ⟯)
    (hfg : ∀ y, ρ.inner y (metricGradient ρ f y) (metricGradient ρ g y) = 0) :
    ∃ d : SmoothBilinearForm I S, IsManifoldCovariation I 𝓕 P M d 0 ∧
      ∀ (x : S) (w : TangentSpace I x), d x w w = mvfderiv I f x w * mvfderiv I g x w := by
  have hX := hM.isConnectionMartingale.isManifoldSemimartingale
  obtain ⟨q, hq, hqC⟩ := exists_square h𝓕 hX (f + g)
  obtain ⟨r, hr, hrC⟩ := exists_square h𝓕 hX (f - g)
  obtain ⟨C, hC, hC'⟩ := hM.exists_covariation (f + g) (f - g) fun y ↦ inner_add_eq_inner_sub ρ f g y (hfg y)
  refine ⟨(1 / 4 : ℝ) • q + (-(1 / 4) : ℝ) • r, ?_, fun x w ↦ ?_⟩
  · have h := isManifoldCovariation_smul_add_smul h𝓕 (hqC C hC) (hrC C hC') (1 / 4) (-(1 / 4))
    have h0 : (fun t ω ↦ 1 / 4 * C t ω + -(1 / 4) * C t ω) = (0 : ℝ≥0 → Ω → ℝ) := by
      funext t ω
      simp only [Pi.zero_apply]
      ring
    rwa [h0] at h
  · change 1 / 4 * q x w w + -(1 / 4) * r x w w = _
    rw [hq, hr]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
      mvfderiv_add (f.contMDiff.mdifferentiable (by simp) x) (g.contMDiff.mdifferentiable (by simp) x),
      mvfderiv_sub (f.contMDiff.mdifferentiable (by simp) x) (g.contMDiff.mdifferentiable (by simp) x),
      add_apply, sub_apply]
    ring

/-- The covariation of the zero form is zero. -/
private lemma covariation_zero (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → S} (hM : IsManifoldSemimartingale I 𝓕 P M) :
    ∃ d : SmoothBilinearForm I S, IsManifoldCovariation I 𝓕 P M d 0 ∧
      ∀ (x : S) (w : TangentSpace I x), d x w w = 0 := by
  obtain ⟨V, hV⟩ := (exists_isManifoldCovariation_and_unique h𝓕 hM (0 : SmoothBilinearForm I S)).1
  refine ⟨(0 : ℝ) • 0 + (0 : ℝ) • 0, ?_, fun x w ↦ ?_⟩
  · have h := isManifoldCovariation_smul_add_smul h𝓕 hV hV 0 0
    have h0 : (fun t ω ↦ 0 * V t ω + 0 * V t ω) = (0 : ℝ≥0 → Ω → ℝ) := by
      funext t ω
      simp
    rwa [h0] at h
  · change (0 : ℝ) * _ + 0 * _ = 0
    simp

/-- The covariation of a smooth bilinear form whose trace for the metric vanishes everywhere is zero
along an isotropic martingale. -/
theorem TraceIdentity.zero (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S}
    {M : ℝ≥0 → Ω → S} (hM : IsIsotropicMartingale ρ D 𝓕 P M) (b : SmoothBilinearForm I S)
    (hb : ∀ x, metricTrace ρ x (b x) = 0) : IsManifoldCovariation I 𝓕 P M b 0 := by
  classical
  have hX := hM.isConnectionMartingale.isManifoldSemimartingale
  refine BracketOrder.vanish h𝓕 hX ρ b fun x ↦ ?_
  obtain ⟨n, u, v, a, huv, hsum⟩ := TraceFreeSpan.span ρ x (b x) (hb x)
  have hsel : ∀ i, ∃ d : SmoothBilinearForm I S, IsManifoldCovariation I 𝓕 P M d 0 ∧
      ∀ w : TangentSpace I x, d x w w = ρ.inner x (u i) w * ρ.inner x (v i) w := fun i ↦ by
    obtain ⟨f, g, hf, hg, hfg⟩ := OrthogonalProbes.probes ρ x (u i) (v i) (huv i)
    obtain ⟨d, hd, hdx⟩ := exists_product h𝓕 hM f g hfg
    refine ⟨d, hd, fun w ↦ ?_⟩
    rw [hdx, ← hf, ← hg, MetricPairing.inner_metricGradient, MetricPairing.inner_metricGradient]
  choose d hd hdx using hsel
  have hfin : ∀ s : Finset (Fin n), ∃ e : SmoothBilinearForm I S, IsManifoldCovariation I 𝓕 P M e 0 ∧
      ∀ w : TangentSpace I x, e x w w = ∑ i ∈ s, a i * (ρ.inner x (u i) w * ρ.inner x (v i) w) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨e, he, hex⟩ := covariation_zero h𝓕 hX
      exact ⟨e, he, fun w ↦ by rw [hex, Finset.sum_empty]⟩
    | insert i s hi ih =>
      obtain ⟨e, he, hex⟩ := ih
      refine ⟨a i • d i + (1 : ℝ) • e, ?_, fun w ↦ ?_⟩
      · have h := isManifoldCovariation_smul_add_smul h𝓕 (hd i) he (a i) 1
        have h0 : (fun t ω ↦ a i * (0 : ℝ≥0 → Ω → ℝ) t ω + 1 * (0 : ℝ≥0 → Ω → ℝ) t ω) =
            (0 : ℝ≥0 → Ω → ℝ) := by
          funext t ω
          simp
        rwa [h0] at h
      · change a i * d i x w w + 1 * e x w w = _
        rw [hdx, hex, Finset.sum_insert hi, one_mul]
  obtain ⟨e, he, hex⟩ := hfin Finset.univ
  exact ⟨e, he, fun w ↦ (hsum w).trans (hex w).symm⟩

end Kallenberg.Internal.StochasticGeometry
