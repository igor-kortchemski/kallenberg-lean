/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
import Kallenberg.Markov.ProcessLaws
import Kallenberg.Internal.Feller.SemigroupChecks

/-! # Auxiliary results: Uniform limits in the generator graph

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.DiffusionKernels`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section UniformGenerator

variable {S : Type*} [TopologicalSpace S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] {κ : Kernel (OnePoint S) (FellerPath S)}

omit [T2Space S] [BorelSpace (OnePoint S)] in
private lemma map_eval_eq_kernel
    {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    (hlaw : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) ((κ x).map Subtype.val))
    (t : ℝ≥0) (x : OnePoint S) :
    (κ x).map (fun y : FellerPath S => y.1 t) = μ t x := by
  let Q : Measure (ℝ≥0 → OnePoint S) := (κ x).map Subtype.val
  have hprob : IsProbabilityMeasure Q := (hlaw x).isProbabilityMeasure
  have h1 := Kallenberg.map_eq_bind_initial (P := Q) (μ := μ)
    (X := fun (t : ℝ≥0) (ω : ℝ≥0 → OnePoint S) => ω t)
    (𝓕 := Filtration.piLE) (hlaw x).hasTransitionKernels t
  have hbot : Q.map (fun ω : ℝ≥0 → OnePoint S => ω 0) = Measure.dirac x := (hlaw x).map_bot
  rw [hbot] at h1
  rw [Measure.dirac_bind (Kernel.measurable (μ t))] at h1
  have hcomp : Q.map (fun ω : ℝ≥0 → OnePoint S => ω t) =
      (κ x).map (fun y : FellerPath S => y.1 t) := by
    dsimp [Q]
    rw [Measure.map_map (measurable_pi_apply t) measurable_subtype_coe]
    rfl
  rwa [hcomp] at h1

private lemma integral_eval_eq_apply
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} (hμ : HasFellerKernels T μ)
    (hlaw : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) ((κ x).map Subtype.val))
    (t : ℝ≥0) (g : C₀(S, ℝ)) (x : S) :
    ∫ y : FellerPath S, g.toOnePoint (y.1 t) ∂κ (x : OnePoint S) = T t g x := by
  have hmap : (κ (x : OnePoint S)).map (fun y : FellerPath S => y.1 t) = μ t (x : OnePoint S) :=
    map_eval_eq_kernel hlaw t (x : OnePoint S)
  have heval_meas : Measurable fun y : FellerPath S => y.1 t :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have hmeas : Measurable (g.toOnePoint : OnePoint S → ℝ) := g.toOnePoint.continuous.measurable
  calc
    ∫ y : FellerPath S, g.toOnePoint (y.1 t) ∂κ (x : OnePoint S)
        = ∫ z : OnePoint S, g.toOnePoint z ∂((κ (x : OnePoint S)).map fun y : FellerPath S => y.1 t) :=
          (integral_map heval_meas.aemeasurable hmeas.aestronglyMeasurable).symm
    _ = ∫ z : OnePoint S, g.toOnePoint z ∂μ t (x : OnePoint S) := by rw [hmap]
    _ = T t g x := (hμ.apply_eq t g x).symm

private lemma integral_elim_eq_apply
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (h : IsFellerFamily T κ)
    (g : C₀(S, ℝ)) (f : S → ℝ) (hg : ∀ x, g x = f x) (t : ℝ≥0) (x : S) :
    ∫ y : FellerPath S, (y.1 t).elim 0 f ∂κ x = T t g x := by
  obtain ⟨μ, hμ, hlaw⟩ := h.exists_kernels
  have h_elim : ∀ z : OnePoint S, z.elim 0 f = g.toOnePoint z := by
    intro z
    induction z using OnePoint.rec with
    | infty => simp
    | coe s => simp [hg s]
  have hcongr : ∫ y : FellerPath S, (y.1 t).elim 0 f ∂κ x =
      ∫ y : FellerPath S, g.toOnePoint (y.1 t) ∂κ x := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact h_elim (y.1 t)
  rw [hcongr]
  exact integral_eval_eq_apply hμ hlaw t g x

private noncomputable def zeroAtInftyOfCompactlySupportedSmooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H S]
    (f : C^∞⟮I, S; ℝ⟯) (hf : HasCompactSupport f) : C₀(S, ℝ) where
  toContinuousMap := ⟨f, f.contMDiff.continuous⟩
  zero_at_infty' := hf.is_zero_at_infty

/-- Check of `HasSmoothGenerator`: for a Feller diffusion it says that the generator of Chapter 17
is defined on the smooth functions with compact support, where it is `G`. -/
theorem IsFellerFamily_hasSmoothGenerator_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H S]
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (h : IsFellerFamily T κ) (G : C^∞⟮I, S; ℝ⟯ → S → ℝ) :
    HasSmoothGenerator I κ G ↔ ∀ f : C^∞⟮I, S; ℝ⟯, HasCompactSupport f →
      ∃ g g' : C₀(S, ℝ), (∀ x, g x = f x) ∧ (∀ x, g' x = G f x) ∧ (g, g') ∈ (semigroupGenerator T).graph := by
  constructor
  · intro hG f hf
    let g : C₀(S, ℝ) := zeroAtInftyOfCompactlySupportedSmooth f hf
    have hg : ∀ x : S, g x = f x := fun _ => rfl
    have hG_rewrite : TendstoUniformly (fun (t : ℝ≥0) (x : S) => (T t g x - g x) / t) (G f) (𝓝[>] 0) := by
      refine (tendstoUniformly_congr ?_).mp (hG f hf)
      filter_upwards with t
      funext x
      have hint : ∫ y : FellerPath S, (y.1 t).elim 0 f ∂κ x = T t g x :=
        integral_elim_eq_apply h g f hg t x
      rw [hint, hg x]
    have hG_cont : Continuous (G f) := by
      refine TendstoUniformly.continuous hG_rewrite ?_
      exact Filter.Frequently.of_forall fun t =>
        ((T t g).continuous.sub g.continuous).div_const (t : ℝ)
    have hG_zero : Tendsto (G f) (cocompact S) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      rw [Metric.tendstoUniformly_iff] at hG_rewrite
      have hev := hG_rewrite (ε / 2) hε2
      obtain ⟨t₀, ht₀, ht₀pos⟩ := (hev.and self_mem_nhdsWithin).exists
      let D : C₀(S, ℝ) := (t₀ : ℝ)⁻¹ • (T t₀ g - g)
      have hDzero : ∀ᶠ x in cocompact S, dist (D x) 0 < ε / 2 :=
        Metric.tendsto_nhds.mp D.zero_at_infty' (ε / 2) hε2
      filter_upwards [hDzero] with x hx
      have hDx : D x = (T t₀ g x - g x) / t₀ := by
        change (t₀ : ℝ)⁻¹ * (T t₀ g x - g x) = (T t₀ g x - g x) / t₀
        rw [div_eq_mul_inv, mul_comm]
      have h1 : |G f x - (T t₀ g x - g x) / t₀| < ε / 2 := by
        rw [← Real.dist_eq]
        exact ht₀ x
      have h2 : |D x| < ε / 2 := by
        simpa [Real.dist_eq] using hx
      calc
        dist (G f x) 0 = |G f x| := by rw [Real.dist_eq, sub_zero]
        _ = |(G f x - (T t₀ g x - g x) / t₀) + (T t₀ g x - g x) / t₀| := by ring_nf
        _ ≤ |G f x - (T t₀ g x - g x) / t₀| + |(T t₀ g x - g x) / t₀| := abs_add_le _ _
        _ = |G f x - (T t₀ g x - g x) / t₀| + |D x| := by rw [hDx]
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    let g' : C₀(S, ℝ) :=
      { toContinuousMap := ⟨G f, hG_cont⟩
        zero_at_infty' := hG_zero }
    refine ⟨g, g', hg, fun x => rfl, ?_⟩
    rw [Kallenberg.Internal.Feller.mem_graph_semigroupGenerator_iff]
    rw [ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly]
    have hTu : TendstoUniformly (fun (t : ℝ≥0) (x : S) => (T t g x - g x) / t) (g' : S → ℝ) (𝓝[>] 0) := by
      rw [← tendstoUniformlyOn_univ]
      exact (TendstoUniformly.tendstoUniformlyOn hG_rewrite).congr_right (fun x _ => rfl)
    refine (tendstoUniformly_congr ?_).mpr hTu
    filter_upwards with t
    funext x
    change (t : ℝ)⁻¹ * (T t g x - g x) = (T t g x - g x) / t
    rw [div_eq_mul_inv, mul_comm]
  · intro hR f hf
    obtain ⟨g, g', hg, hg', hgraph⟩ := hR f hf
    have hT : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (T t g - g)) (𝓝[>] 0) (𝓝 g') :=
      (Kallenberg.Internal.Feller.mem_graph_semigroupGenerator_iff T g g').mp hgraph
    have hTu : TendstoUniformly (fun (t : ℝ≥0) (x : S) => ((t : ℝ)⁻¹ • (T t g - g)) x) (g' : S → ℝ) (𝓝[>] 0) :=
      (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly).mp hT
    have hTu' : TendstoUniformly (fun (t : ℝ≥0) (x : S) => ((t : ℝ)⁻¹ • (T t g - g)) x) (G f) (𝓝[>] 0) := by
      rw [← tendstoUniformlyOn_univ]
      exact (TendstoUniformly.tendstoUniformlyOn hTu).congr_right (fun x _ => hg' x)
    refine (tendstoUniformly_congr ?_).mp hTu'
    filter_upwards with t
    funext x
    have hint : ∫ y : FellerPath S, (y.1 t).elim 0 f ∂κ x = T t g x :=
      integral_elim_eq_apply h g f hg t x
    rw [hint, ← hg x]
    change (t : ℝ)⁻¹ * (T t g x - g x) = (T t g x - g x) / t
    rw [div_eq_mul_inv, mul_comm]

end UniformGenerator

end Kallenberg.Internal.StochasticGeometry
