/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IntegralGradients
public import Kallenberg.MalliavinCalculus.ProcessExpansions
public import Kallenberg.MalliavinCalculus.DivergenceDomain
public import Kallenberg.Internal.MalliavinCalculus.AmbientProjection
public import Kallenberg.Internal.MalliavinCalculus.DivergenceClosure
import all Kallenberg.Internal.MalliavinCalculus.CreationPairing -- private `integral_mul_eq_inner`
import all Kallenberg.Internal.MalliavinCalculus.DivergenceClosure -- private `integral_prod_eq_inner`
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
public import Kallenberg.Internal.MalliavinCalculus.SingleDivergence
public import Kallenberg.Internal.MalliavinCalculus.TensorGradient
public import Kallenberg.Internal.WienerChaos.ProcessVersions
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Auxiliary results: Projection and summation of divergences

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.ChaosDuality`.

The pairing of a process with a derivative is the limit of the pairings of the partial sums of its
chaos expansion. This gives the chaos projections of a divergence. Conversely, it shows that the sum
of the divergences of the terms is a divergence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-- The pairing of a process with the derivative of `ξ` is the limit of the pairings of `ξ` with the
partial sums of the divergences of the terms of its chaos expansion. -/
theorem DivergenceSeries.pairing (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    (hX : IsLpProcessVersion ζ P X Y) {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ} (hf : HasProcessChaosExpansion hζ X f)
    {ξ : Ω → ℝ} {U : Ω → Lp ℝ 2 μ} (hU : HasMalliavinDerivative ζ P 2 ξ U) :
    Tendsto (fun N : ℕ ↦ inner ℝ (hU.1.1.toLp ξ)
      (∑ n ∈ Finset.range N, hζ.kernelIntegral (symmetrizedKernel (f n)))) atTop (𝓝 (∫ ω, inner ℝ (U ω) (Y ω) ∂P)) := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨-, -, Z, hZ, hlim⟩ := hf
  obtain ⟨V, hV⟩ := SingleDivergence.realize hζ hU
  let S (N : ℕ) (q : T × Ω) : ℝ := ∑ n ∈ Finset.range N, Z n q.1 q.2
  have hS (N : ℕ) : MemLp (S N) 2 (μ.prod P) := memLp_finsetSum (Finset.range N) fun n _ ↦ (hZ n).2.1
  have hconv : Tendsto (fun N ↦ (hS N).toLp (S N)) atTop (𝓝 (hX.1.toLp (Function.uncurry X))) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' S hS (Function.uncurry X) hX.1).2 (hlim.congr fun N ↦ ?_)
    exact eLpNorm_sub_comm (Function.uncurry X) (S N) 2 (μ.prod P)
  -- the pairing on the product space, for a class given by a function
  have hpair {y : T × Ω → ℝ} (hy : MemLp y 2 (μ.prod P)) :
      inner ℝ (hV.1.toLp (Function.uncurry V)) (hy.toLp y) = ∫ q, y q * V q.1 q.2 ∂(μ.prod P) := by
    rw [← CreationPairing.integral_mul_eq_inner hV.1]
    refine integral_congr_ae ?_
    filter_upwards [hy.coeFn_toLp] with q hq
    rw [hq]
    exact mul_comm _ _
  have hX' : inner ℝ (hV.1.toLp (Function.uncurry V)) (hX.1.toLp (Function.uncurry X)) = ∫ ω, inner ℝ (U ω) (Y ω) ∂P := by
    rw [hpair]
    exact DivergenceClosure.integral_prod_eq_inner hX.1 hV.1 (ProcessRealization.section hX) (ProcessRealization.section hV)
  rw [← hX']
  refine (tendsto_const_nhds.inner hconv).congr fun N ↦ ?_
  have hint (n : ℕ) : Integrable (fun q : T × Ω ↦ Z n q.1 q.2 * V q.1 q.2) (μ.prod P) :=
    (hZ n).2.1.integrable_mul hV.1
  rw [hpair, inner_sum]
  simp only [S, Finset.sum_mul]
  rw [integral_finsetSum _ fun n _ ↦ hint n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [SingleDivergence.pairing hζ (hZ n) hU hV, ← CreationPairing.integral_mul_eq_inner hU.1.1]

/-- The chaos projections of a divergence of a process, for any representative of its class: the
projection of order zero is zero, and the projection of order `n + 1` is the divergence of the term
of order `n` of the chaos expansion of the process. -/
theorem DivergenceSeries.orders (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    (hX : IsLpProcessVersion ζ P X Y) {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ} (hf : HasProcessChaosExpansion hζ X f)
    {γ : Ω → ℝ} (hγ : HasDivergence ζ P Y γ) (h : MemLp γ 2 P) :
    chaosProjection hζ 0 (h.toLp γ) = 0 ∧
      ∀ n : ℕ, chaosProjection hζ (n + 1) (h.toLp γ) = hζ.kernelIntegral (symmetrizedKernel (f n)) := by
  -- the candidate for the projection of each order
  let c : ℕ → Lp ℝ 2 P := fun k ↦ Nat.casesOn k 0 fun n ↦ hζ.kernelIntegral (symmetrizedKernel (f n))
  have hc (k : ℕ) : ∃ g : HilbertTensorPower (Lp ℝ 2 μ) k, c k = hζ.multipleWienerItoIntegral k g := by
    cases k with
    | zero => exact ⟨0, (map_zero _).symm⟩
    | succ n => exact ⟨_, rfl⟩
  have hderiv (k : ℕ) (g : HilbertTensorPower (Lp ℝ 2 μ) k) :
      ∃ U, HasMalliavinDerivative ζ P 2 (hζ.multipleWienerItoIntegral k g) U := by
    cases k with
    | zero => exact ⟨0, (TensorGradient.zero hζ g).1⟩
    | succ n =>
      obtain ⟨U, hU, -⟩ := TensorGradient.exists_hasMalliavinDerivative_and_hasDivergence_multipleWienerItoIntegral hζ n g
      exact ⟨U, hU⟩
  have htest (k : ℕ) (g : HilbertTensorPower (Lp ℝ 2 μ) k) :
      inner ℝ (hζ.multipleWienerItoIntegral k g) (h.toLp γ) = inner ℝ (hζ.multipleWienerItoIntegral k g) (c k) := by
    obtain ⟨U, hU⟩ := hderiv k g
    have h1 := DivergenceSeries.pairing hζ hX hf hU
    have h2 : ∫ ω, inner ℝ (U ω) (Y ω) ∂P = inner ℝ (hζ.multipleWienerItoIntegral k g) (h.toLp γ) := by
      rw [hγ.2.2 _ _ hU, real_inner_comm]
      simpa only [mul_comm] using CreationPairing.integral_mul_eq_inner h (hζ.multipleWienerItoIntegral k g)
    rw [h2, Lp.toLp_coeFn] at h1
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop k] with N hN
    have hs : ∑ n ∈ Finset.range N, hζ.kernelIntegral (symmetrizedKernel (f n)) = ∑ j ∈ Finset.range (N + 1), c j := by
      rw [Finset.sum_range_succ']
      exact (add_zero _).symm
    rw [hs, inner_sum, Finset.sum_eq_single_of_mem k (Finset.mem_range.2 (Nat.lt_succ_of_le hN))]
    intro j _ hjk
    obtain ⟨g', hg'⟩ := hc j
    rw [hg']
    exact multipleWienerItoIntegral_orthogonal hζ g g' hjk.symm
  have hproj (k : ℕ) : chaosProjection hζ k (h.toLp γ) = c k := by
    have hck : c k ∈ (homogeneousChaos hζ k).toSubmodule := (AmbientProjection.range_iff hζ k _).2 (hc k)
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hck fun y hy ↦ ?_
    obtain ⟨g, rfl⟩ := (AmbientProjection.range_iff hζ k y).1 hy
    rw [real_inner_comm, inner_sub_right, htest, sub_self]
  exact ⟨hproj 0, fun n ↦ hproj (n + 1)⟩

private theorem inner_kernelIntegral_eq_zero (hζ : IsIsonormal ζ P) (f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ) {j k : ℕ}
    (hjk : j ≠ k) : inner ℝ (hζ.kernelIntegral (symmetrizedKernel (f j)))
      (hζ.kernelIntegral (symmetrizedKernel (f k))) = 0 :=
  multipleWienerItoIntegral_orthogonal hζ _ _ fun h ↦ hjk (Nat.succ_injective h)

/-- [kallenberg2021], Theorem 21.15. Let the process `X`, a version of `Y`, have the chaos expansion
`X_t = ∑ₙ ζⁿ fₙ(·, t)`. (i) `Y` is in the domain of the divergence if and only if the series
`∑ₙ (n + 1)! ‖f̃ₙ‖²` converges, where `f̃ₙ` is the symmetrization of `fₙ` in all its `n + 1`
variables. (ii), (iii) In that case the divergence `γ` is `∑ₙ ζⁿ⁺¹ f̃ₙ` in `L²(P)`, and its squared
norm is the sum of that series. By `hasDivergence_of_isKernelIntegralProcess`, the terms are the
divergences of the terms of the expansion of `X`. The divergence is taken as a class in `L²(P)`. -/
theorem exists_hasDivergence_iff_summable_symmetrizedKernel (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    (hX : IsLpProcessVersion ζ P X Y) {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ} (hf : HasProcessChaosExpansion hζ X f) :
    ((∃ γ : Ω → ℝ, HasDivergence ζ P Y γ) ↔
        Summable fun n : ℕ ↦
          ((n + 1).factorial : ℝ) * ∫ x, symmetrizedKernel (f n) x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ) ∧
      ∀ γ : Lp ℝ 2 P, HasDivergence ζ P Y γ →
        HasSum (fun n : ℕ ↦ hζ.kernelIntegral (symmetrizedKernel (f n))) γ ∧
        HasSum (fun n : ℕ ↦
          ((n + 1).factorial : ℝ) * ∫ x, symmetrizedKernel (f n) x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ) (‖γ‖ ^ 2) := by
  let b (n : ℕ) : Lp ℝ 2 P := hζ.kernelIntegral (symmetrizedKernel (f n))
  have hb (n : ℕ) : ‖b n‖ ^ 2 =
      ((n + 1).factorial : ℝ) * ∫ x, symmetrizedKernel (f n) x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ := by
    obtain ⟨-, -, Z, hZ, -⟩ := hf
    exact (SingleDivergence.term hζ (hZ n)).2.2
  have horth (j k : ℕ) (hjk : j ≠ k) : inner ℝ (b j) (b k) = 0 := inner_kernelIntegral_eq_zero hζ f hjk
  simp only [← hb]
  have hmain (γ : Lp ℝ 2 P) (hγ : HasDivergence ζ P Y γ) : HasSum b γ ∧ HasSum (fun n ↦ ‖b n‖ ^ 2) (‖γ‖ ^ 2) := by
    obtain ⟨h0, h1⟩ := DivergenceSeries.orders hζ hX hf hγ hγ.2.1.1
    rw [Lp.toLp_coeFn] at h0
    simp only [Lp.toLp_coeFn] at h1
    have hs : HasSum b γ := by
      have h := (hasSum_nat_add_iff' 1).2
        (AmbientProjection.series hζ ⟨γ, mem_lpMeas_iff_aestronglyMeasurable.2 hγ.2.1.2⟩)
      simpa only [Finset.sum_range_one, h0, h1, sub_zero] using h
    refine ⟨hs, ?_⟩
    have hin (n : ℕ) : inner ℝ γ (b n) = ‖b n‖ ^ 2 := by
      have h2 := hs.mapL (innerSL ℝ (b n))
      have h3 := hasSum_single (f := fun j ↦ innerSL ℝ (b n) (b j)) n fun j hj ↦ horth n j hj.symm
      rw [real_inner_comm, ← real_inner_self_eq_norm_sq]
      exact h2.unique h3
    have h4 := hs.mapL (innerSL ℝ γ)
    simpa only [innerSL_apply_apply, hin, real_inner_self_eq_norm_sq] using h4
  refine ⟨⟨?_, fun hsum ↦ ?_⟩, hmain⟩
  · rintro ⟨γ, hγ⟩
    exact (hmain (hγ.2.1.1.toLp γ) (hγ.congr (ae_eq_refl _) hγ.2.1.1.coeFn_toLp.symm)).2.summable
  · have hfam : OrthogonalFamily ℝ (fun n ↦ Submodule.span ℝ {b n}) fun n ↦ (Submodule.span ℝ {b n}).subtypeₗᵢ := by
      rw [orthogonalFamily_iff_pairwise]
      intro j k hjk
      refine Submodule.isOrtho_span.2 ?_
      rintro _ rfl _ rfl
      exact horth j k hjk
    obtain ⟨γ, hγ⟩ : Summable b :=
      (hfam.summable_iff_norm_sq_summable fun n ↦ ⟨b n, Submodule.mem_span_singleton_self _⟩).2 hsum
    have hmem : γ ∈ lpMeas ℝ ℝ (processMeasurableSpace ζ) 2 P :=
      (Kallenberg.Internal.WienerChaos.ProcessVersions.closed (processMeasurableSpace ζ) P).mem_of_tendsto hγ
        (.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦ hζ.multipleWienerItoIntegral_mem_lpMeas (n + 1) _)
    refine ⟨γ, hX.2.2.1, ⟨Lp.memLp γ, mem_lpMeas_iff_aestronglyMeasurable.1 hmem⟩, fun ξ U hU ↦ ?_⟩
    have hlim : Tendsto (fun N : ℕ ↦ inner ℝ (hU.1.1.toLp ξ) (∑ n ∈ Finset.range N, b n)) atTop
        (𝓝 (inner ℝ (hU.1.1.toLp ξ) γ)) := tendsto_const_nhds.inner hγ.tendsto_sum_nat
    rw [tendsto_nhds_unique (DivergenceSeries.pairing hζ hX hf hU) hlim, ← CreationPairing.integral_mul_eq_inner hU.1.1]

end Kallenberg.Internal.MalliavinCalculus
