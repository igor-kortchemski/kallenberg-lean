/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.TensorDensity
public import Kallenberg.Internal.OneDimensionalDiffusions.CemeteryPair
import Kallenberg.Internal.Measure.Groups
import Kallenberg.Feller.Compactification
import Mathlib.MeasureTheory.Integral.Prod

/-! # Auxiliary results: Product transition operators

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Products`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

section ProductConstruction

variable {S S' : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [TopologicalSpace S'] [LocallyCompactSpace S'] [SecondCountableTopology S'] [T2Space S']
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
  [MeasurableSpace (OnePoint S')] [BorelSpace (OnePoint S')]
  [SecondCountableTopology (OnePoint S)] [SecondCountableTopology (OnePoint S')]
  {T₁ : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {T₂ : ℝ≥0 → C₀(S', ℝ) →L[ℝ] C₀(S', ℝ)}

/-- The span of pure tensor products in `C₀(S × S', ℝ)`. -/
private def tensorSpan : Submodule ℝ C₀(S × S', ℝ) :=
  Submodule.span ℝ {h : C₀(S × S', ℝ) | ∃ (f : C₀(S, ℝ)) (g : C₀(S', ℝ)), ∀ p, h p = f p.1 * g p.2}

omit [LocallyCompactSpace S] [SecondCountableTopology S] [LocallyCompactSpace S'] [SecondCountableTopology S'] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] [MeasurableSpace (OnePoint S')] [BorelSpace (OnePoint S')] [SecondCountableTopology (OnePoint S)] [SecondCountableTopology (OnePoint S')] in
/-- On the product of the compacts, a pure tensor `f ⊗ g` extended by zero at infinity equals the
product of `f` and `g` extended by zero. -/
private lemma toOnePoint_prodMk_mul {f : C₀(S, ℝ)} {g : C₀(S', ℝ)} {h : C₀(S × S', ℝ)}
    (hh : ∀ p, h p = f p.1 * g p.2) (q : OnePoint S × OnePoint S') :
    h.toOnePoint (OnePoint.prodMk q.1 q.2) = f.toOnePoint q.1 * g.toOnePoint q.2 := by
  rcases q with ⟨x, y⟩
  induction x using OnePoint.rec with
  | infty =>
      induction y using OnePoint.rec with
      | infty => simp [OnePoint.prodMk]
      | coe b => simp [OnePoint.prodMk]
  | coe a =>
      induction y using OnePoint.rec with
      | infty => simp [OnePoint.prodMk]
      | coe b =>
          change h.toOnePoint (((a, b) : S × S') : OnePoint (S × S')) =
            f.toOnePoint (a : OnePoint S) * g.toOnePoint (b : OnePoint S')
          rw [ZeroAtInftyContinuousMap.toOnePoint_coe, ZeroAtInftyContinuousMap.toOnePoint_coe,
            ZeroAtInftyContinuousMap.toOnePoint_coe]
          exact hh (a, b)

/-- The pointwise value of the candidate product semigroup at `p : S × S'`. -/
private noncomputable def productIntegral (μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S))
    (μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')) (t : ℝ≥0) (h : C₀(S × S', ℝ)) (p : S × S') : ℝ :=
  ∫ q : OnePoint S × OnePoint S', h.toOnePoint (OnePoint.prodMk q.1 q.2)
    ∂((μ₁ t (p.1 : OnePoint S)).prod (μ₂ t (p.2 : OnePoint S')))

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [LocallyCompactSpace S'] [SecondCountableTopology S'] [T2Space S'] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] [MeasurableSpace (OnePoint S')] [BorelSpace (OnePoint S')] [SecondCountableTopology (OnePoint S)] [SecondCountableTopology (OnePoint S')] in
/-- A bound `‖f‖ ≤ C` for a function in `C₀`, from a pointwise bound. -/
private lemma norm_le_of_forall_abs_le {f : C₀(S × S', ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p, |f p| ≤ C) : ‖f‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le hC).mpr fun p => ?_
  simpa [Real.norm_eq_abs] using h p

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
/-- The integrand is integrable against the product of two probability measures. -/
private lemma integrable_productIntegrand
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂)
    (t : ℝ≥0) (h : C₀(S × S', ℝ)) (p : S × S') :
    Integrable (fun q : OnePoint S × OnePoint S' => h.toOnePoint (OnePoint.prodMk q.1 q.2))
      ((μ₁ t (p.1 : OnePoint S)).prod (μ₂ t (p.2 : OnePoint S'))) := by
  have hmarkov₁ : IsMarkovKernel (μ₁ t) := hμ₁.isTransitionSemigroup.isMarkovKernel t
  have hmarkov₂ : IsMarkovKernel (μ₂ t) := hμ₂.isTransitionSemigroup.isMarkovKernel t
  have hmeas : AEStronglyMeasurable (fun q : OnePoint S × OnePoint S' =>
      h.toOnePoint (OnePoint.prodMk q.1 q.2))
      ((μ₁ t (p.1 : OnePoint S)).prod (μ₂ t (p.2 : OnePoint S'))) := by
    apply Continuous.aestronglyMeasurable
    exact h.toOnePoint.continuous.comp CemeteryPair.continuousPair
  apply Integrable.of_bound hmeas ‖h‖
  filter_upwards with q
  exact Kallenberg.Internal.Feller.abs_toOnePoint_le h (OnePoint.prodMk q.1 q.2)

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private lemma productIntegral_add
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂)
    (t : ℝ≥0) (h₁ h₂ : C₀(S × S', ℝ)) (p : S × S') :
    productIntegral μ₁ μ₂ t (h₁ + h₂) p = productIntegral μ₁ μ₂ t h₁ p + productIntegral μ₁ μ₂ t h₂ p := by
  have hcongr : (fun q : OnePoint S × OnePoint S' => (h₁ + h₂).toOnePoint (OnePoint.prodMk q.1 q.2))
      = fun q => h₁.toOnePoint (OnePoint.prodMk q.1 q.2) + h₂.toOnePoint (OnePoint.prodMk q.1 q.2) := by
    funext q
    rw [ZeroAtInftyContinuousMap.toOnePoint_add, ContinuousMap.add_apply]
  simp only [productIntegral]
  rw [hcongr, integral_add (integrable_productIntegrand hμ₁ hμ₂ t h₁ p)
    (integrable_productIntegrand hμ₁ hμ₂ t h₂ p)]

omit [LocallyCompactSpace S] [SecondCountableTopology S] [LocallyCompactSpace S'] [SecondCountableTopology S'] [BorelSpace (OnePoint S)] [BorelSpace (OnePoint S')] [SecondCountableTopology (OnePoint S)] [SecondCountableTopology (OnePoint S')] in
private lemma productIntegral_smul
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (t : ℝ≥0) (c : ℝ) (h : C₀(S × S', ℝ)) (p : S × S') :
    productIntegral μ₁ μ₂ t (c • h) p = c * productIntegral μ₁ μ₂ t h p := by
  have hcongr : (fun q : OnePoint S × OnePoint S' => (c • h).toOnePoint (OnePoint.prodMk q.1 q.2))
      = fun q => c * h.toOnePoint (OnePoint.prodMk q.1 q.2) := by
    funext q
    rw [ZeroAtInftyContinuousMap.toOnePoint_smul]
    rfl
  simp only [productIntegral]
  rw [hcongr, integral_const_mul]

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private lemma productIntegral_sub
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂)
    (t : ℝ≥0) (h₁ h₂ : C₀(S × S', ℝ)) (p : S × S') :
    productIntegral μ₁ μ₂ t (h₁ - h₂) p =
      productIntegral μ₁ μ₂ t h₁ p - productIntegral μ₁ μ₂ t h₂ p := by
  have hsub : h₁ - h₂ = h₁ + (-1 : ℝ) • h₂ := by
    ext q
    simp [sub_eq_add_neg]
  rw [hsub, productIntegral_add hμ₁ hμ₂ t h₁ ((-1 : ℝ) • h₂) p,
    productIntegral_smul (μ₁ := μ₁) (μ₂ := μ₂) t (-1 : ℝ) h₂ p]
  ring

omit [LocallyCompactSpace S] [SecondCountableTopology S] [LocallyCompactSpace S'] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] [SecondCountableTopology (OnePoint S')] in
private lemma productIntegral_tensor
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂)
    (t : ℝ≥0) {f : C₀(S, ℝ)} {g : C₀(S', ℝ)} {h : C₀(S × S', ℝ)}
    (hh : ∀ p, h p = f p.1 * g p.2) (p : S × S') :
    productIntegral μ₁ μ₂ t h p = T₁ t f p.1 * T₂ t g p.2 := by
  have hmarkov₁ : IsMarkovKernel (μ₁ t) := hμ₁.isTransitionSemigroup.isMarkovKernel t
  have hmarkov₂ : IsMarkovKernel (μ₂ t) := hμ₂.isTransitionSemigroup.isMarkovKernel t
  have hcongr : (fun q : OnePoint S × OnePoint S' => h.toOnePoint (OnePoint.prodMk q.1 q.2))
      = fun q => f.toOnePoint q.1 * g.toOnePoint q.2 := by
    funext q
    exact toOnePoint_prodMk_mul hh q
  have h1 : productIntegral μ₁ μ₂ t h p =
      ∫ q : OnePoint S × OnePoint S', f.toOnePoint q.1 * g.toOnePoint q.2
        ∂((μ₁ t (p.1 : OnePoint S)).prod (μ₂ t (p.2 : OnePoint S'))) := by
    simp only [productIntegral, hcongr]
  rw [h1, integral_prod_mul]
  have hf : (∫ x : OnePoint S, f.toOnePoint x ∂μ₁ t (p.1 : OnePoint S)) = T₁ t f p.1 := by
    rw [← Kallenberg.Internal.Feller.toOnePoint_apply_eq_integral hμ₁ t f (p.1 : OnePoint S)]
    rw [ZeroAtInftyContinuousMap.toOnePoint_coe]
  have hg : (∫ y : OnePoint S', g.toOnePoint y ∂μ₂ t (p.2 : OnePoint S')) = T₂ t g p.2 := by
    rw [← Kallenberg.Internal.Feller.toOnePoint_apply_eq_integral hμ₂ t g (p.2 : OnePoint S')]
    rw [ZeroAtInftyContinuousMap.toOnePoint_coe]
  rw [hf, hg]

omit [LocallyCompactSpace S] [SecondCountableTopology S] [LocallyCompactSpace S'] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] [SecondCountableTopology (OnePoint S')] in
private lemma abs_productIntegral_le
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂)
    (t : ℝ≥0) (h : C₀(S × S', ℝ)) (p : S × S') :
    |productIntegral μ₁ μ₂ t h p| ≤ ‖h‖ := by
  have hmarkov₁ : IsMarkovKernel (μ₁ t) := hμ₁.isTransitionSemigroup.isMarkovKernel t
  have hmarkov₂ : IsMarkovKernel (μ₂ t) := hμ₂.isTransitionSemigroup.isMarkovKernel t
  have hbound : ∀ᵐ q ∂((μ₁ t (p.1 : OnePoint S)).prod (μ₂ t (p.2 : OnePoint S'))),
      ‖h.toOnePoint (OnePoint.prodMk q.1 q.2)‖ ≤ ‖h‖ :=
    Filter.Eventually.of_forall fun q => Kallenberg.Internal.Feller.abs_toOnePoint_le h (OnePoint.prodMk q.1 q.2)
  have hnorm := norm_integral_le_of_norm_le_const hbound
  have hreal : ((μ₁ t (p.1 : OnePoint S)).prod (μ₂ t (p.2 : OnePoint S'))).real Set.univ = 1 := by
    simp [Measure.real]
  rw [hreal, mul_one] at hnorm
  simpa [productIntegral, Real.norm_eq_abs] using hnorm

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private lemma exists_zeroAtInfty_of_mem_tensorSpan
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂) (t : ℝ≥0)
    {h : C₀(S × S', ℝ)} (hh : h ∈ tensorSpan (S := S) (S' := S')) :
    ∃ k : C₀(S × S', ℝ), ∀ p, k p = productIntegral μ₁ μ₂ t h p := by
  refine Submodule.span_induction
    (p := fun h _ => ∃ k : C₀(S × S', ℝ), ∀ p, k p = productIntegral μ₁ μ₂ t h p) ?_ ?_ ?_ ?_ hh
  · intro h hmem
    obtain ⟨f, g, hfg⟩ := hmem
    obtain ⟨k, hk⟩ := TensorDensity.tensor (T₁ t f) (T₂ t g)
    refine ⟨k, fun p => ?_⟩
    rw [hk p, productIntegral_tensor hμ₁ hμ₂ t hfg p]
  · refine ⟨0, fun p => ?_⟩
    simp [productIntegral]
  · intro h₁ h₂ _ _ hk₁ hk₂
    obtain ⟨k₁, hk₁⟩ := hk₁
    obtain ⟨k₂, hk₂⟩ := hk₂
    refine ⟨k₁ + k₂, fun p => ?_⟩
    rw [ZeroAtInftyContinuousMap.coe_add, Pi.add_apply,
      productIntegral_add hμ₁ hμ₂ t h₁ h₂ p, hk₁ p, hk₂ p]
  · intro c h' _ hk
    obtain ⟨k, hk⟩ := hk
    refine ⟨c • k, fun p => ?_⟩
    rw [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      productIntegral_smul (μ₁ := μ₁) (μ₂ := μ₂) t c h' p, hk p]

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [LocallyCompactSpace S'] [SecondCountableTopology S'] [T2Space S'] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] [MeasurableSpace (OnePoint S')] [BorelSpace (OnePoint S')] [SecondCountableTopology (OnePoint S)] [SecondCountableTopology (OnePoint S')] in
private lemma tendsto_apply_of_tendsto {u : ℕ → C₀(S × S', ℝ)} {h : C₀(S × S', ℝ)}
    (hu : Tendsto u atTop (𝓝 h)) (p : S × S') :
    Tendsto (fun n => u n p) atTop (𝓝 (h p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn
  rw [Real.dist_eq]
  have hdiff : |u n p - h p| ≤ ‖u n - h‖ := by
    rw [← Real.norm_eq_abs]
    exact Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty (u n - h) p
  exact hdiff.trans_lt (by simpa [dist_eq_norm, Real.norm_eq_abs] using hn)

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private lemma tendsto_productIntegral_of_tendsto
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂) (t : ℝ≥0)
    {u : ℕ → C₀(S × S', ℝ)} {h : C₀(S × S', ℝ)} (hu : Tendsto u atTop (𝓝 h)) (p : S × S') :
    Tendsto (fun n => productIntegral μ₁ μ₂ t (u n) p) atTop (𝓝 (productIntegral μ₁ μ₂ t h p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn
  rw [Real.dist_eq]
  have hsub : productIntegral μ₁ μ₂ t (u n) p - productIntegral μ₁ μ₂ t h p =
      productIntegral μ₁ μ₂ t (u n - h) p :=
    (productIntegral_sub hμ₁ hμ₂ t (u n) h p).symm
  rw [hsub]
  exact (abs_productIntegral_le hμ₁ hμ₂ t (u n - h) p).trans_lt
    (by simpa [dist_eq_norm] using hn)

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private lemma exists_zeroAtInfty_of_productIntegral
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂) (t : ℝ≥0)
    (h : C₀(S × S', ℝ)) :
    ∃ k : C₀(S × S', ℝ), ∀ p, k p = productIntegral μ₁ μ₂ t h p := by
  have hchoice : ∀ n : ℕ, ∃ x : tensorSpan (S := S) (S' := S'),
      dist h (x : C₀(S × S', ℝ)) < 1 / (n + 1 : ℝ) := by
    intro n
    obtain ⟨y, hyball, hmem⟩ := Metric.dense_iff.mp (TensorDensity.dense (S := S) (S' := S')) h
      (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨⟨y, hmem⟩, by simpa [Metric.mem_ball, dist_comm] using hyball⟩
  choose x hx using hchoice
  have hx_tendsto : Tendsto (fun n : ℕ => (x n : C₀(S × S', ℝ))) atTop (𝓝 h) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ε hε]
      with n hn
    have hn' : 1 / (n + 1 : ℝ) < ε := by
      have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      simpa [Real.dist_eq, abs_of_nonneg hpos] using hn
    simpa [dist_comm] using (hx n).trans hn'
  have hx_cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (x m : C₀(S × S', ℝ)) (x n : C₀(S × S', ℝ)) < ε := by
    simpa [Metric.cauchySeq_iff] using hx_tendsto.cauchySeq
  choose kseq hkseq using fun n : ℕ => exists_zeroAtInfty_of_mem_tensorSpan hμ₁ hμ₂ t (x n).2
  have hk_cauchy : CauchySeq kseq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hx_cauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist : dist (kseq m) (kseq n) ≤ dist (x m : C₀(S × S', ℝ)) (x n : C₀(S × S', ℝ)) := by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_le_of_forall_abs_le (norm_nonneg _) fun p => by
        have hval : (kseq m - kseq n) p = productIntegral μ₁ μ₂ t
            ((x m : C₀(S × S', ℝ)) - (x n : C₀(S × S', ℝ))) p := by
          rw [ZeroAtInftyContinuousMap.coe_sub, Pi.sub_apply, hkseq m p, hkseq n p]
          exact (productIntegral_sub hμ₁ hμ₂ t (x m : C₀(S × S', ℝ)) (x n : C₀(S × S', ℝ)) p).symm
        rw [hval]
        exact abs_productIntegral_le hμ₁ hμ₂ t ((x m : C₀(S × S', ℝ)) - (x n : C₀(S × S', ℝ))) p
    exact hdist.trans_lt (hN m hm n hn)
  obtain ⟨k, hk_tendsto⟩ := cauchySeq_tendsto_of_complete hk_cauchy
  refine ⟨k, fun p => ?_⟩
  have hleft : Tendsto (fun n : ℕ => kseq n p) atTop (𝓝 (k p)) := tendsto_apply_of_tendsto hk_tendsto p
  have hright : Tendsto (fun n : ℕ => kseq n p) atTop (𝓝 (productIntegral μ₁ μ₂ t h p)) := by
    refine (tendsto_productIntegral_of_tendsto hμ₁ hμ₂ t hx_tendsto p).congr' ?_
    filter_upwards with n
    exact (hkseq n p).symm
  exact tendsto_nhds_unique hleft hright

private noncomputable def productLinearMap
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂) (t : ℝ≥0) :
    C₀(S × S', ℝ) →ₗ[ℝ] C₀(S × S', ℝ) where
  toFun h := (exists_zeroAtInfty_of_productIntegral hμ₁ hμ₂ t h).choose
  map_add' h₁ h₂ := by
    ext p
    change (exists_zeroAtInfty_of_productIntegral hμ₁ hμ₂ t (h₁ + h₂)).choose p = _
    rw [(exists_zeroAtInfty_of_productIntegral hμ₁ hμ₂ t (h₁ + h₂)).choose_spec p,
        ZeroAtInftyContinuousMap.coe_add, Pi.add_apply,
        (exists_zeroAtInfty_of_productIntegral hμ₁ hμ₂ t h₁).choose_spec p,
        (exists_zeroAtInfty_of_productIntegral hμ₁ hμ₂ t h₂).choose_spec p]
    exact productIntegral_add hμ₁ hμ₂ t h₁ h₂ p
  map_smul' c h := by
    ext p
    change (exists_zeroAtInfty_of_productIntegral hμ₁ hμ₂ t (c • h)).choose p = _
    rw [(exists_zeroAtInfty_of_productIntegral hμ₁ hμ₂ t (c • h)).choose_spec p,
        ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        (exists_zeroAtInfty_of_productIntegral hμ₁ hμ₂ t h).choose_spec p]
    exact productIntegral_smul (μ₁ := μ₁) (μ₂ := μ₂) t c h p

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private lemma norm_productLinearMap_le
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂) (t : ℝ≥0)
    (h : C₀(S × S', ℝ)) : ‖productLinearMap hμ₁ hμ₂ t h‖ ≤ ‖h‖ := by
  refine norm_le_of_forall_abs_le (norm_nonneg h) fun p => ?_
  have hval : productLinearMap hμ₁ hμ₂ t h p = productIntegral μ₁ μ₂ t h p :=
    (exists_zeroAtInfty_of_productIntegral hμ₁ hμ₂ t h).choose_spec p
  rw [hval]
  exact abs_productIntegral_le hμ₁ hμ₂ t h p

private noncomputable def productOperator
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂) (t : ℝ≥0) :
    C₀(S × S', ℝ) →L[ℝ] C₀(S × S', ℝ) :=
  (productLinearMap hμ₁ hμ₂ t).mkContinuous 1 fun h => by
    rw [one_mul]
    exact norm_productLinearMap_le hμ₁ hμ₂ t h

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private lemma norm_productOperator_le_one
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂) (t : ℝ≥0) :
    ‖productOperator hμ₁ hμ₂ t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le (productLinearMap hμ₁ hμ₂ t) zero_le_one fun h => by
    rw [one_mul]
    exact norm_productLinearMap_le hμ₁ hμ₂ t h

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private lemma productOperator_apply_eq_integral
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂) (t : ℝ≥0)
    (h : C₀(S × S', ℝ)) (p : S × S') :
    productOperator hμ₁ hμ₂ t h p = productIntegral μ₁ μ₂ t h p := by
  change (productLinearMap hμ₁ hμ₂ t).mkContinuous 1 _ h p = _
  rw [LinearMap.mkContinuous_apply]
  exact (exists_zeroAtInfty_of_productIntegral hμ₁ hμ₂ t h).choose_spec p

omit [LocallyCompactSpace S] [SecondCountableTopology S] [LocallyCompactSpace S'] [SecondCountableTopology S'] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] [MeasurableSpace (OnePoint S')] [BorelSpace (OnePoint S')] [SecondCountableTopology (OnePoint S)] [SecondCountableTopology (OnePoint S')] in
private lemma nonneg_toOnePoint_prodMk {h : C₀(S × S', ℝ)} (hh : ∀ p, 0 ≤ h p)
    (q : OnePoint S × OnePoint S') : 0 ≤ h.toOnePoint (OnePoint.prodMk q.1 q.2) := by
  rcases q with ⟨x, y⟩
  induction x using OnePoint.rec with
  | infty => simp [OnePoint.prodMk]
  | coe a =>
      induction y using OnePoint.rec with
      | infty => simp [OnePoint.prodMk]
      | coe b =>
          change 0 ≤ h.toOnePoint (((a, b) : S × S') : OnePoint (S × S'))
          rw [ZeroAtInftyContinuousMap.toOnePoint_coe]
          exact hh (a, b)

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private lemma productOperator_zero
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂) :
    productOperator hμ₁ hμ₂ 0 = ContinuousLinearMap.id ℝ C₀(S × S', ℝ) := by
  ext h p
  rw [productOperator_apply_eq_integral]
  change productIntegral μ₁ μ₂ 0 h p = h p
  have hμ₁0 : μ₁ 0 = Kernel.id := hμ₁.isTransitionSemigroup.zero
  have hμ₂0 : μ₂ 0 = Kernel.id := hμ₂.isTransitionSemigroup.zero
  simp only [productIntegral, hμ₁0, hμ₂0, Kernel.id_apply, Measure.dirac_prod_dirac]
  rw [integral_dirac']
  · simp [OnePoint.prodMk]
  · exact (h.toOnePoint.continuous.comp CemeteryPair.continuousPair).stronglyMeasurable

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private lemma productOperator_add (h₁ : IsFellerSemigroup T₁) (h₂ : IsFellerSemigroup T₂)
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂) (s t : ℝ≥0) :
    productOperator hμ₁ hμ₂ (s + t) =
      (productOperator hμ₁ hμ₂ s).comp (productOperator hμ₁ hμ₂ t) := by
  apply ContinuousLinearMap.ext_on (TensorDensity.dense (S := S) (S' := S'))
  intro h hmem
  obtain ⟨f, g, hfg⟩ := hmem
  ext p
  rw [ContinuousLinearMap.comp_apply, productOperator_apply_eq_integral,
    productOperator_apply_eq_integral]
  have hA : productIntegral μ₁ μ₂ (s + t) h p = T₁ (s + t) f p.1 * T₂ (s + t) g p.2 :=
    productIntegral_tensor hμ₁ hμ₂ (s + t) hfg p
  have hB : productIntegral μ₁ μ₂ s (productOperator hμ₁ hμ₂ t h) p =
      T₁ s (T₁ t f) p.1 * T₂ s (T₂ t g) p.2 := by
    refine productIntegral_tensor hμ₁ hμ₂ s ?_ p
    intro q
    rw [productOperator_apply_eq_integral, productIntegral_tensor hμ₁ hμ₂ t hfg q]
  rw [hA, hB, h₁.add, h₂.add]
  rfl

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private lemma productOperator_nonneg
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂) (t : ℝ≥0)
    (h : C₀(S × S', ℝ)) (hh : ∀ p, 0 ≤ h p) (p : S × S') :
    0 ≤ productOperator hμ₁ hμ₂ t h p := by
  rw [productOperator_apply_eq_integral]
  exact integral_nonneg fun q => nonneg_toOnePoint_prodMk hh q

omit [LocallyCompactSpace S] [SecondCountableTopology S] [LocallyCompactSpace S'] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] [SecondCountableTopology (OnePoint S')] in
private lemma tendsto_productIntegral_tensor (h₁ : IsFellerSemigroup T₁) (h₂ : IsFellerSemigroup T₂)
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂)
    {f : C₀(S, ℝ)} {g : C₀(S', ℝ)} {h : C₀(S × S', ℝ)}
    (hfg : ∀ p, h p = f p.1 * g p.2) (p : S × S') :
    Tendsto (fun t : ℝ≥0 => productIntegral μ₁ μ₂ t h p) (𝓝 0) (𝓝 (h p)) := by
  have hlim : Tendsto (fun t : ℝ≥0 => T₁ t f p.1 * T₂ t g p.2) (𝓝 0) (𝓝 (f p.1 * g p.2)) :=
    (h₁.tendsto_zero f p.1).mul (h₂.tendsto_zero g p.2)
  rw [(hfg p).symm] at hlim
  refine hlim.congr' ?_
  filter_upwards with t
  exact (productIntegral_tensor hμ₁ hμ₂ t hfg p).symm

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private lemma tendsto_productIntegral_of_mem_tensorSpan
    (h₁ : IsFellerSemigroup T₁) (h₂ : IsFellerSemigroup T₂)
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂)
    {h : C₀(S × S', ℝ)} (hh : h ∈ tensorSpan (S := S) (S' := S')) (p : S × S') :
    Tendsto (fun t : ℝ≥0 => productIntegral μ₁ μ₂ t h p) (𝓝 0) (𝓝 (h p)) := by
  refine Submodule.span_induction
    (p := fun h _ => Tendsto (fun t => productIntegral μ₁ μ₂ t h p) (𝓝 0) (𝓝 (h p))) ?_ ?_ ?_ ?_ hh
  · intro h hmem
    obtain ⟨f, g, hfg⟩ := hmem
    exact tendsto_productIntegral_tensor h₁ h₂ hμ₁ hμ₂ hfg p
  · have hzero : (fun t : ℝ≥0 => productIntegral μ₁ μ₂ t 0 p) = fun _ => 0 := by
      funext t
      simp [productIntegral]
    rw [hzero]
    exact tendsto_const_nhds
  · intro h₁' h₂' _ _ ht₁ ht₂
    have hsum : Tendsto (fun t => productIntegral μ₁ μ₂ t h₁' p + productIntegral μ₁ μ₂ t h₂' p)
        (𝓝 0) (𝓝 (h₁' p + h₂' p)) := ht₁.add ht₂
    rw [show h₁' p + h₂' p = (h₁' + h₂') p by rw [ZeroAtInftyContinuousMap.coe_add, Pi.add_apply]] at hsum
    refine hsum.congr' ?_
    filter_upwards with t
    exact (productIntegral_add hμ₁ hμ₂ t h₁' h₂' p).symm
  · intro c h' _ ht
    have hscaled : Tendsto (fun t => c * productIntegral μ₁ μ₂ t h' p) (𝓝 0) (𝓝 (c * h' p)) :=
      tendsto_const_nhds.mul ht
    rw [show c * h' p = (c • h') p by rw [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]] at hscaled
    refine hscaled.congr' ?_
    filter_upwards with t
    exact (productIntegral_smul (μ₁ := μ₁) (μ₂ := μ₂) t c h' p).symm

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private lemma productOperator_tendsto_zero (h₁ : IsFellerSemigroup T₁) (h₂ : IsFellerSemigroup T₂)
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂)
    (h : C₀(S × S', ℝ)) (p : S × S') :
    Tendsto (fun t : ℝ≥0 => productOperator hμ₁ hμ₂ t h p) (𝓝 0) (𝓝 (h p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨h₀, hh₀ball, hh₀mem⟩ := Metric.dense_iff.mp (TensorDensity.dense (S := S) (S' := S')) h
    (ε / 3) (by positivity)
  have hdist : ‖h - h₀‖ < ε / 3 := by
    have := Metric.mem_ball.mp hh₀ball
    simpa [dist_eq_norm, norm_sub_rev] using this
  have hconv₀ := tendsto_productIntegral_of_mem_tensorSpan h₁ h₂ hμ₁ hμ₂ hh₀mem p
  filter_upwards [Metric.tendsto_nhds.mp hconv₀ (ε / 3) (by positivity)] with t ht
  have h1 : dist (productOperator hμ₁ hμ₂ t h p) (productOperator hμ₁ hμ₂ t h₀ p) ≤ ‖h - h₀‖ := by
    rw [dist_eq_norm]
    have hsub : productOperator hμ₁ hμ₂ t h p - productOperator hμ₁ hμ₂ t h₀ p =
        (productOperator hμ₁ hμ₂ t (h - h₀)) p := by
      rw [map_sub]
      rfl
    rw [hsub]
    calc ‖(productOperator hμ₁ hμ₂ t (h - h₀)) p‖
        ≤ ‖productOperator hμ₁ hμ₂ t (h - h₀)‖ := Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty _ _
      _ ≤ ‖productOperator hμ₁ hμ₂ t‖ * ‖h - h₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖h - h₀‖ := by gcongr; exact norm_productOperator_le_one hμ₁ hμ₂ t
      _ = ‖h - h₀‖ := one_mul _
  have h2 : dist (productOperator hμ₁ hμ₂ t h₀ p) (h₀ p) < ε / 3 := by
    rw [productOperator_apply_eq_integral]
    exact ht
  have h3 : dist (h₀ p) (h p) ≤ ‖h - h₀‖ := by
    rw [dist_comm, dist_eq_norm]
    simpa using Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty (h - h₀) p
  calc dist (productOperator hμ₁ hμ₂ t h p) (h p)
      ≤ dist (productOperator hμ₁ hμ₂ t h p) (productOperator hμ₁ hμ₂ t h₀ p) +
        dist (productOperator hμ₁ hμ₂ t h₀ p) (h₀ p) + dist (h₀ p) (h p) := by
          linarith [dist_triangle (productOperator hμ₁ hμ₂ t h p) (productOperator hμ₁ hμ₂ t h₀ p) (h p),
            dist_triangle (productOperator hμ₁ hμ₂ t h₀ p) (h₀ p) (h p)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [h1, h2, h3, hdist]
    _ = ε := by ring

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private theorem isFellerSemigroup_productOperator (h₁ : IsFellerSemigroup T₁) (h₂ : IsFellerSemigroup T₂)
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂) :
    IsFellerSemigroup fun t => productOperator hμ₁ hμ₂ t where
  zero := productOperator_zero hμ₁ hμ₂
  add := productOperator_add h₁ h₂ hμ₁ hμ₂
  nonneg := productOperator_nonneg hμ₁ hμ₂
  norm_le_one := norm_productOperator_le_one hμ₁ hμ₂
  tendsto_zero := productOperator_tendsto_zero h₁ h₂ hμ₁ hμ₂

omit [SecondCountableTopology S] [SecondCountableTopology S'] [SecondCountableTopology (OnePoint S)] in
private theorem isProductSemigroup_productOperator
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂) :
    IsProductSemigroup T₁ T₂ fun t => productOperator hμ₁ hμ₂ t := by
  intro t f g h hfg p
  rw [productOperator_apply_eq_integral]
  exact productIntegral_tensor hμ₁ hμ₂ t hfg p

end ProductConstruction

namespace ProductOperators

section Unique

variable {S S' : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [TopologicalSpace S'] [LocallyCompactSpace S'] [SecondCountableTopology S'] [T2Space S']
  {T₁ : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {T₂ : ℝ≥0 → C₀(S', ℝ) →L[ℝ] C₀(S', ℝ)}

/-- Two product semigroups of `T₁` and `T₂` are equal, by equality on the dense span of pure tensor
products; no Feller assumption on either product is needed. -/
theorem unique {T T' : ℝ≥0 → C₀(S × S', ℝ) →L[ℝ] C₀(S × S', ℝ)}
    (h : IsProductSemigroup T₁ T₂ T) (h' : IsProductSemigroup T₁ T₂ T') : T = T' := by
  have _ : SecondCountableTopology S := inferInstance
  have _ : SecondCountableTopology S' := inferInstance
  funext t
  apply ContinuousLinearMap.ext_on (TensorDensity.dense (S := S) (S' := S'))
  intro hk hmem
  obtain ⟨f, g, hfg⟩ := hmem
  ext p
  rw [h t f g hk hfg p, h' t f g hk hfg p]

end Unique

end ProductOperators

section Main

variable {S S' : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [TopologicalSpace S'] [LocallyCompactSpace S'] [SecondCountableTopology S'] [T2Space S']
  {T₁ : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {T₂ : ℝ≥0 → C₀(S', ℝ) →L[ℝ] C₀(S', ℝ)}

/-- [kallenberg2021], Lemma 33.16, for the semigroups: two Feller semigroups `T₁` on `C₀(S)` and
`T₂` on `C₀(S')` have exactly one product on `C₀(S × S')`, and it is a Feller semigroup. -/
theorem existsUnique_isFellerSemigroup_isProductSemigroup (h₁ : IsFellerSemigroup T₁)
    (h₂ : IsFellerSemigroup T₂) :
    ∃! T : ℝ≥0 → C₀(S × S', ℝ) →L[ℝ] C₀(S × S', ℝ), IsFellerSemigroup T ∧ IsProductSemigroup T₁ T₂ T := by
  let productOperatorsMeasurableSpaceS : MeasurableSpace (OnePoint S) := borel (OnePoint S)
  have hBorelS : BorelSpace (OnePoint S) := ⟨rfl⟩
  let productOperatorsMeasurableSpaceS' : MeasurableSpace (OnePoint S') := borel (OnePoint S')
  have hBorelS' : BorelSpace (OnePoint S') := ⟨rfl⟩
  have hSecondCountableS : SecondCountableTopology (OnePoint S) :=
    Kallenberg.Internal.Measure.secondCountableTopology_onePoint S
  have hSecondCountableS' : SecondCountableTopology (OnePoint S') :=
    Kallenberg.Internal.Measure.secondCountableTopology_onePoint S'
  obtain ⟨μ₁, hμ₁, -⟩ := Kallenberg.existsUnique_hasFellerKernels (T := T₁) h₁
  obtain ⟨μ₂, hμ₂, -⟩ := Kallenberg.existsUnique_hasFellerKernels (T := T₂) h₂
  refine ⟨fun t => productOperator hμ₁ hμ₂ t, ?_, ?_⟩
  · exact ⟨isFellerSemigroup_productOperator h₁ h₂ hμ₁ hμ₂, isProductSemigroup_productOperator hμ₁ hμ₂⟩
  · intro T hT
    exact ProductOperators.unique hT.2 (isProductSemigroup_productOperator hμ₁ hμ₂)

end Main

end Kallenberg.Internal.OneDimensionalDiffusions
