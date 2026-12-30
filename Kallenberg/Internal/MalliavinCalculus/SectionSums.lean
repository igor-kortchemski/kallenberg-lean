/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.MalliavinCalculus.ProcessExpansions
public import Kallenberg.Internal.MalliavinCalculus.AmbientProjection
public import Kallenberg.Internal.MalliavinCalculus.SectionIsometry
public import Kallenberg.Internal.WienerChaos.ProcessVersions
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Auxiliary results: Unconditional sums at almost every time

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.AdaptedChaos`.

A series of processes of integrals that converges in `L²(μ ⊗ P)` converges in `L²(P)` at almost
every time, along a subsequence of the partial sums. The limit is then measurable for the isonormal
process, and its chaos decomposition is the series of the integrals of the sections. So the whole
series is summable at almost every time. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Topology

universe w

namespace Kallenberg.Internal.MalliavinCalculus

/-- If a subsequence of the partial sums of a series of multiple integrals, one of each order,
converges in `L²(P)`, then the whole series is summable, with the same limit. -/
private theorem hasSum_of_tendsto_subseq {Ω H : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (g : ∀ n : ℕ, HilbertTensorPower H n) {φ : ℕ → ℕ} (hφ : StrictMono φ) {y : Lp ℝ 2 P}
    (hy : Tendsto (fun j ↦ ∑ k ∈ Finset.range (φ j), hζ.multipleWienerItoIntegral k (g k)) atTop (𝓝 y)) :
    HasSum (fun n ↦ hζ.multipleWienerItoIntegral n (g n)) y := by
  have hmem : y ∈ lpMeas ℝ ℝ (processMeasurableSpace ζ) 2 P :=
    (WienerChaos.ProcessVersions.closed (processMeasurableSpace ζ) P).mem_of_tendsto hy
      (Eventually.of_forall fun j ↦ Submodule.sum_mem _ fun k _ ↦ hζ.multipleWienerItoIntegral_mem_lpMeas k (g k))
  have hproj (n : ℕ) : chaosProjection hζ n y = hζ.multipleWienerItoIntegral n (g n) := by
    refine tendsto_nhds_unique (((chaosProjection hζ n).continuous.tendsto y).comp hy)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop n] with j hj
    rw [Function.comp_apply, map_sum, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hj)]
    · exact ((AmbientProjection.action hζ n n _).trans (ite_eq_left rfl)).symm
    · exact fun k _ hk ↦ (AmbientProjection.action hζ n k _).trans (ite_eq_right hk)
  simpa only [hproj] using AmbientProjection.series hζ ⟨y, hmem⟩

/-- The statement of `SectionSums.sections` for a σ-finite measure on an arbitrary time space. -/
private theorem sections_of_sigmaFinite {Ω : Type*} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} {ζ : Lp ℝ 2 μ → Ω → ℝ}
    (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ} {Z : ℕ → T → Ω → ℝ}
    (hx : MemLp (Function.uncurry X) 2 (μ.prod P)) (hz : ∀ n, IsKernelIntegralProcess hζ (f n) (Z n))
    (hl : Tendsto (fun N ↦ eLpNorm (fun q : T × Ω ↦ X q.1 q.2 - ∑ n ∈ Finset.range N, Z n q.1 q.2) 2
      (μ.prod P)) atTop (𝓝 0)) :
    ∀ᵐ t ∂μ, ∃ h : MemLp (X t) 2 P,
      HasSum (fun n ↦ hζ.kernelIntegral fun x : Fin n → T ↦ f n (Fin.snoc x t)) (h.toLp (X t)) := by
  have hprob : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨V, hV⟩ := SectionIsometry.sections μ P
  let S : ℕ → T × Ω → ℝ := fun N q ↦ ∑ k ∈ Finset.range N, Z k q.1 q.2
  have hS (N : ℕ) : MemLp (S N) 2 (μ.prod P) := memLp_finsetSum _ fun k _ ↦ (hz k).2.1
  let x : Lp (Lp ℝ 2 P) 2 μ := V (hx.toLp _)
  let s : ℕ → Lp (Lp ℝ 2 P) 2 μ := fun N ↦ V ((hS N).toLp _)
  have hconv : Tendsto s atTop (𝓝 x) := by
    refine (V.continuous.tendsto _).comp ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' S hS _ hx).mpr ?_)
    refine hl.congr fun N ↦ ?_
    rw [← eLpNorm_neg]
    congr 1
    funext q
    simp [S, Function.uncurry]
  have hs : ∀ᵐ t ∂μ, ∀ N, s N t = ∑ k ∈ Finset.range N,
      hζ.kernelIntegral fun x : Fin k → T ↦ f k (Fin.snoc x t) := by
    refine ae_all_iff.mpr fun N ↦ ?_
    filter_upwards [hV ((hS N).toLp _), Measure.ae_ae_of_ae_prod (hS N).coeFn_toLp,
      ae_all_iff.mpr fun k ↦ (hz k).2.2.2] with t h1 h2 h3
    apply Lp.ext
    filter_upwards [h1, h2, ae_all_iff.mpr h3, Lp.coeFn_finsetSum (Finset.range N) fun k ↦
      hζ.kernelIntegral fun x : Fin k → T ↦ f k (Fin.snoc x t)] with ω k1 k2 k3 k4
    rw [k4, Finset.sum_apply]
    exact (k1.symm.trans k2).trans (Finset.sum_congr rfl fun k _ ↦ k3 k)
  obtain ⟨φ, hφ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
  filter_upwards [hV (hx.toLp _), Measure.ae_ae_of_ae_prod hx.coeFn_toLp, hs, hae] with t h1 h2 h3 h4
  have hxt : x t =ᵐ[P] X t := h1.symm.trans h2
  have hmem : MemLp (X t) 2 P := (memLp_congr_ae hxt).mp (Lp.memLp _)
  refine ⟨hmem, ?_⟩
  have hcl : hmem.toLp (X t) = x t := Lp.ext (hmem.coeFn_toLp.trans hxt.symm)
  rw [hcl]
  exact hasSum_of_tendsto_subseq hζ (fun n ↦ tensorOfKernel μ fun x : Fin n → T ↦ f n (Fin.snoc x t)) hφ
    (h4.congr fun j ↦ h3 (φ j))

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- If the partial sums of a series of processes of integrals converge to `X` in `L²(λ ⊗ P)`, then
for almost every `t`, the variable `X t` is square integrable and is the unconditional sum in
`L²(P)` of the integrals of the sections of the kernels at `t`. The kernels need not be symmetric.
-/
theorem SectionSums.sections {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ}
    (hζ : IsIsonormal ζ P) {X : ℝ≥0 → Ω → ℝ} {f : ∀ n : ℕ, (Fin (n + 1) → ℝ≥0) → ℝ} {Z : ℕ → ℝ≥0 → Ω → ℝ}
    (hx : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod P)) (hz : ∀ n, IsKernelIntegralProcess hζ (f n) (Z n))
    (hl : Tendsto (fun N ↦ eLpNorm (fun q : ℝ≥0 × Ω ↦ X q.1 q.2 - ∑ n ∈ Finset.range N, Z n q.1 q.2) 2
      (lebesgueNNReal.prod P)) atTop (𝓝 0)) :
    ∀ᵐ t ∂lebesgueNNReal, ∃ h : MemLp (X t) 2 P,
      HasSum (fun n ↦ hζ.kernelIntegral fun x : Fin n → ℝ≥0 ↦ f n (Fin.snoc x t)) (h.toLp (X t)) :=
  sections_of_sigmaFinite hζ hx hz hl

end Kallenberg.Internal.MalliavinCalculus
