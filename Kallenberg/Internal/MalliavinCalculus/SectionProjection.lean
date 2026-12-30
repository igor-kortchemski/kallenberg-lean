/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosKernels
public import Kallenberg.Internal.MalliavinCalculus.AmbientProjection
public import Kallenberg.Internal.MalliavinCalculus.KernelPermutation
public import Kallenberg.Internal.MalliavinCalculus.KernelSections
public import Kallenberg.Internal.MalliavinCalculus.SectionIsometry
public import Kallenberg.Internal.WienerChaos.SymmetricSeries
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Auxiliary results: Project a process series and recover kernels

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.ProcessExpansions`.

A process expansion converges in `L²(μ ⊗ P)`, which is the iterated space `L²(μ; L²(P))`. The
projection on a chaos acts on this space time by time, and it stabilizes along the partial sums.
This gives the chaos decomposition of the process at almost every time, and hence the uniqueness of
the kernels. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-- The expansion of a process is, at almost every time, the chaos decomposition of the variable:
for almost every `t`, the variable `X t` is square integrable, and for every `n` its projection on
the chaos of order `n` is the integral of the section of `fₙ` at `t`. -/
theorem SectionProjection.project (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ}
    {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ} (hf : HasProcessChaosExpansion hζ X f) :
    ∀ᵐ t ∂μ, ∃ h : MemLp (X t) 2 P, ∀ n : ℕ,
      chaosProjection hζ n (h.toLp (X t)) = hζ.kernelIntegral fun x : Fin n → T ↦ f n (Fin.snoc x t) := by
  have hprob : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hX, -, Z, hZ, hlim⟩ := hf
  obtain ⟨V, hV⟩ := SectionIsometry.sections μ P
  let S : ℕ → T × Ω → ℝ := fun N q ↦ ∑ k ∈ Finset.range N, Z k q.1 q.2
  have hS (N : ℕ) : MemLp (S N) 2 (μ.prod P) := memLp_finsetSum _ fun k _ ↦ (hZ k).2.1
  let x : Lp (Lp ℝ 2 P) 2 μ := V (hX.toLp _)
  let s : ℕ → Lp (Lp ℝ 2 P) 2 μ := fun N ↦ V ((hS N).toLp _)
  have hconv : Tendsto s atTop (𝓝 x) := by
    refine (V.continuous.tendsto _).comp ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' S hS _ hX).mpr ?_)
    refine hlim.congr fun N ↦ ?_
    rw [← eLpNorm_neg]
    congr 1
    funext q
    simp [S, Function.uncurry]
  have hs : ∀ᵐ t ∂μ, ∀ N, s N t = ∑ k ∈ Finset.range N,
      hζ.kernelIntegral fun x : Fin k → T ↦ f k (Fin.snoc x t) := by
    refine ae_all_iff.mpr fun N ↦ ?_
    filter_upwards [hV ((hS N).toLp _), Measure.ae_ae_of_ae_prod (hS N).coeFn_toLp,
      ae_all_iff.mpr fun k ↦ (hZ k).2.2.2] with t h1 h2 h3
    apply Lp.ext
    filter_upwards [h1, h2, ae_all_iff.mpr h3, Lp.coeFn_finsetSum (Finset.range N) fun k ↦
      hζ.kernelIntegral fun x : Fin k → T ↦ f k (Fin.snoc x t)] with ω k1 k2 k3 k4
    rw [k4, Finset.sum_apply]
    refine (k1.symm.trans k2).trans (Finset.sum_congr rfl fun k _ ↦ k3 k)
  have hproj : ∀ᵐ t ∂μ, ∀ n, chaosProjection hζ n (x t) =
      hζ.kernelIntegral fun x : Fin n → T ↦ f n (Fin.snoc x t) := by
    refine ae_all_iff.mpr fun n ↦ ?_
    let L := (chaosProjection hζ n).compLpL 2 μ
    have hL (N : ℕ) (hN : n < N) : ∀ᵐ t ∂μ, L (s N) t =
        hζ.kernelIntegral fun x : Fin n → T ↦ f n (Fin.snoc x t) := by
      filter_upwards [(chaosProjection hζ n).coeFn_compLpL (p := 2) (s N), hs] with t h1 h2
      refine h1.trans ?_
      rw [h2, map_sum, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hN)]
      · exact (AmbientProjection.action hζ n n _).trans (ite_eq_left rfl)
      · exact fun k _ hk ↦ (AmbientProjection.action hζ n k _).trans (ite_eq_right hk)
    have hx : L x = L (s (n + 1)) := by
      refine tendsto_nhds_unique ((L.continuous.tendsto x).comp hconv)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop n] with N hN
      apply Lp.ext
      filter_upwards [hL N hN, hL (n + 1) n.lt_succ_self] with t h1 h2
      exact h2.trans h1.symm
    filter_upwards [(chaosProjection hζ n).coeFn_compLpL (p := 2) x, hL (n + 1) n.lt_succ_self]
      with t h1 h2
    refine h1.symm.trans (Eq.trans ?_ h2)
    exact congrArg (fun y : Lp (Lp ℝ 2 P) 2 μ ↦ y t) hx
  filter_upwards [hV (hX.toLp _), Measure.ae_ae_of_ae_prod hX.coeFn_toLp, hproj] with t h1 h2 h3
  have hxt : x t =ᵐ[P] X t := h1.symm.trans h2
  have hmem : MemLp (X t) 2 P := (memLp_congr_ae hxt).mp (Lp.memLp _)
  refine ⟨hmem, fun n ↦ ?_⟩
  rw [← h3 n]
  congr 1
  exact Lp.ext (hmem.coeFn_toLp.trans hxt.symm)

/-- [kallenberg2021], Corollary 14.27, uniqueness of the kernels: two expansions of the same process
have the same kernels, up to null sets. -/
theorem hasProcessChaosExpansion_ae_eq (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {f g : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ}
    (hf : HasProcessChaosExpansion hζ X f) (hg : HasProcessChaosExpansion hζ X g) (n : ℕ) :
    f n =ᵐ[Measure.pi fun _ : Fin (n + 1) ↦ μ] g n := by
  have hfm : MemLp (f n) 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) := (hf.2.2.choose_spec.1 n).1
  have hgm : MemLp (g n) 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) := (hg.2.2.choose_spec.1 n).1
  obtain ⟨e, he, -⟩ := KernelSections.split μ n
  have htensor : tensorOfKernel μ (f n) = tensorOfKernel μ (g n) := by
    apply e.injective
    apply Lp.ext
    filter_upwards [SectionProjection.project hζ hf, SectionProjection.project hζ hg, he _ hfm, he _ hgm,
      (KernelSections.symmetry hfm).mp (hf.2.1 n), (KernelSections.symmetry hgm).mp (hg.2.1 n)]
      with t ⟨_, h1⟩ ⟨_, h2⟩ h3 h4 h5 h6
    rw [h3.2, h4.2]
    exact WienerChaos.SymmetricSeries.eq_of_integral_eq hζ
      ((isSymmetricTensor_tensorOfKernel_iff h3.1).mpr h5)
      ((isSymmetricTensor_tensorOfKernel_iff h4.1).mpr h6) ((h1 n).symm.trans (h2 n))
  have hrec := KernelPermutation.recover hfm
  rw [htensor] at hrec
  exact hrec.symm.trans (KernelPermutation.recover hgm)

/-- The expansion of a process is, at almost every time, the chaos decomposition of the variable:
for almost every `t`, the variable `X t` is square integrable, and for every `n` its projection on
the chaos of order `n` is the integral of the section of `fₙ` at `t`. -/
theorem ae_chaosProjection_of_hasProcessChaosExpansion (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ}
    {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ} (hf : HasProcessChaosExpansion hζ X f) :
    ∀ᵐ t ∂μ, ∃ h : MemLp (X t) 2 P, ∀ n : ℕ,
      chaosProjection hζ n (h.toLp (X t)) = hζ.kernelIntegral fun x : Fin n → T ↦ f n (Fin.snoc x t) :=
  SectionProjection.project hζ hf

end Kallenberg.Internal.MalliavinCalculus
