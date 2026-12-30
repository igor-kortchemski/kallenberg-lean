/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.Internal.FunctionalConvergence.LogWindows
public import Kallenberg.Internal.FunctionalConvergence.ClockLimit
public import Kallenberg.Internal.FunctionalConvergence.ClockChoice
import Kallenberg.Internal.FunctionalConvergence.CadlagPathStandardBorel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/-! # Auxiliary results: Complete metric on both time domains

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodSpace`.

A Cauchy sequence of paths has a subsequence whose successive terms are close along time changes
with geometrically decreasing distortion. The time changes compose to a limit, the realigned paths
converge uniformly on every ball of the time axis, and the limit is a càdlàg path. -/

@[expose] public section

open Filter
open scoped Topology Uniformity
open Kallenberg.Internal.FunctionalConvergence.ClockFit

namespace Kallenberg.Internal.FunctionalConvergence.HorizonLimit

/-- A locally uniform limit of càdlàg functions with values in a complete space is càdlàg. -/
private lemma isCadlag_of_tendstoLocallyUniformly {T S : Type*} [TopologicalSpace T] [Preorder T] [PseudoMetricSpace S] [CompleteSpace S]
    {f : ℕ → T → S} {w : T → S} (hf : ∀ n, IsCadlag (f n)) (h : TendstoLocallyUniformly f w atTop) : IsCadlag w := by
  rw [Metric.tendstoLocallyUniformly_iff] at h
  refine ⟨fun t ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨V, hV, hn⟩ := h (ε / 3) (by positivity) t
    obtain ⟨n, hn⟩ := hn.exists
    filter_upwards [mem_nhdsWithin_of_mem_nhds hV, Metric.tendsto_nhds.1 ((hf n).isRightContinuous t) (ε / 3) (by positivity)]
      with r hrV hr
    have h1 := hn r hrV
    have h2 := hn t (mem_of_mem_nhds hV)
    rw [dist_comm] at h2
    linarith [dist_triangle4 (w r) (f n r) (f n t) (w t)]
  · rcases (𝓝[<] t).eq_or_neBot with hb | hb
    · exact ⟨w t, by rw [hb]; exact tendsto_bot⟩
    · refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
      obtain ⟨V, hV, hn⟩ := h (ε / 4) (by positivity) t
      obtain ⟨n, hn⟩ := hn.exists
      obtain ⟨l, hl⟩ := (hf n).tendsto_nhdsLT t
      refine ⟨w '' (V ∩ {r | dist (f n r) l < ε / 4}),
        image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds hV) (Metric.tendsto_nhds.1 hl (ε / 4) (by positivity))), ?_⟩
      rintro _ ⟨r, ⟨hrV, hr⟩, rfl⟩ _ ⟨s, ⟨hsV, hs⟩, rfl⟩
      have h1 := hn r hrV
      have h2 := hn s hsV
      rw [dist_comm] at h2
      rw [Set.mem_ofPred_eq] at hr hs
      linarith [dist_triangle4 (w r) (f n r) (f n s) (w s), dist_triangle_right (f n r) (f n s) l]

/-- Functions whose successive errors are at most `(1 / 2) ^ n` on the ball of radius `n` converge
locally uniformly. -/
private lemma exists_tendstoLocallyUniformly {T S : Type*} [PseudoMetricSpace T] [PseudoMetricSpace S] [CompleteSpace S] (o : T)
    {f : ℕ → T → S} (hf : ∀ (n : ℕ) t, dist t o ≤ n → dist (f n t) (f (n + 1) t) ≤ (1 / 2 : ℝ) ^ n) :
    ∃ w : T → S, TendstoLocallyUniformly f w atTop := by
  -- one limit for all the balls that contain `t`
  have hlim (t : T) : ∃ y, ∀ n : ℕ, dist t o ≤ n → dist (f n t) y ≤ 2 * (1 / 2 : ℝ) ^ n := by
    obtain ⟨N, hN⟩ := exists_nat_ge (dist t o)
    have hstep (M : ℕ) (hM : dist t o ≤ M) (n : ℕ) : dist (f (M + n) t) (f (M + (n + 1)) t) ≤ (1 / 2 : ℝ) ^ M * (1 / 2) ^ n := by
      rw [← pow_add]
      exact hf (M + n) t (hM.trans (by exact_mod_cast Nat.le_add_right M n))
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) _ (by norm_num) (hstep N hN))
    have hy' : Tendsto (fun n ↦ f n t) atTop (𝓝 y) := by
      rw [← tendsto_add_atTop_iff_nat N]
      simpa only [add_comm] using hy
    refine ⟨y, fun M hM ↦ ?_⟩
    have hyM : Tendsto (fun n ↦ f (M + n) t) atTop (𝓝 y) := by
      simpa only [add_comm] using (tendsto_add_atTop_iff_nat M).2 hy'
    have := dist_le_of_le_geometric_of_tendsto₀ (1 / 2) _ (by norm_num) (hstep M hM) hyM
    rw [add_zero] at this
    exact this.trans (le_of_eq (by ring))
  choose w hw using hlim
  refine ⟨w, Metric.tendstoLocallyUniformly_iff.2 fun ε hε t ↦ ⟨Metric.ball t 1, Metric.ball_mem_nhds t one_pos, ?_⟩⟩
  have h0 : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 2
  filter_upwards [h0.eventually_lt_const hε, tendsto_natCast_atTop_atTop.eventually_ge_atTop (dist t o + 1)] with n hn hnt s hs
  rw [dist_comm]
  exact (hw s n (by linarith [dist_triangle s t o, Metric.mem_ball.1 hs])).trans_lt hn

section Time

variable {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T] [OrderTopology T] [DenselyOrdered T] [ProperSpace T]
  {S : Type*} [MetricSpace S] [CompleteSpace S]

/-- A sequence of paths whose successive terms are close, with geometrically decreasing errors on
increasing windows, converges for the Skorohod topology. -/
private lemma exists_tendsto (a : Axis T) {z : ℕ → CadlagMap T S}
    (hz : ∀ n : ℕ, LogWindows.rel ((n : ℝ) + 3) ((1 / 2 : ℝ) ^ n) (z n) (z (n + 1))) : ∃ x, Tendsto z atTop (𝓝 x) := by
  choose φ hφ hzφ using hz
  obtain ⟨ψ, g, -, hψ, hψ2, hg⟩ := ClockLimit.exists_orderIso_tendstoUniformly a φ hφ
  obtain ⟨w, hw⟩ := exists_tendstoLocallyUniformly (⊥ : T) (f := fun n t ↦ z n (ψ n t)) fun n t ht ↦ by
    have h := hzφ n (ψ n t) (by linarith [dist_triangle (ψ n t) t ⊥, hψ2 n t])
    rw [dist_comm]
    simpa only [hψ, OrderIso.trans_apply] using h
  have hcad : IsCadlag w := isCadlag_of_tendstoLocallyUniformly
    (fun n ↦ isCadlag_comp_of_monotone (z n).isCadlag (ψ n).continuous (ψ n).monotone) hw
  refine ⟨⟨w ∘ g.symm, isCadlag_comp_of_monotone hcad g.symm.continuous g.symm.monotone⟩,
    tendsto_cadlagMap_iff_exists_orderIso.2 ⟨fun n ↦ g.symm.trans (ψ n), ?_, hw.comp g.symm g.symm.continuous⟩⟩
  have h := (hg.comp g.symm).tendstoLocallyUniformly
  have hid : g ∘ g.symm = id := funext g.apply_symm_apply
  rwa [hid] at h

end Time

/-- On a time axis, a uniform structure that induces the Skorohod topology and has the relations
`LogWindows.rel L e`, `e > 0`, as a basis of entourages is complete, if the space of values is
complete. -/
theorem completeSpace_of_hasBasis_rel {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T] [OrderTopology T] [DenselyOrdered T]
    [ProperSpace T] {S : Type*} [MetricSpace S] [CompleteSpace S] (a : Kallenberg.Internal.FunctionalConvergence.ClockFit.Axis T)
    (U : UniformSpace (CadlagMap T S)) (ht : CadlagMap.skorohodTopology = U.toTopologicalSpace) (hc : (𝓤[U]).IsCountablyGenerated)
    (hb : (𝓤[U]).HasBasis (fun p : ℝ × ℝ => 0 < p.2)
      (fun p => {q | Kallenberg.Internal.FunctionalConvergence.LogWindows.rel p.1 p.2 q.1 q.2})) :
    @CompleteSpace (CadlagMap T S) U := by
  refine @UniformSpace.complete_of_cauchySeq_tendsto _ U hc fun u hu ↦ ?_
  obtain ⟨k, hk, huk⟩ := @CauchySeq.subseq_mem _ U
    (fun n : ℕ ↦ Prod.swap ⁻¹' {q | LogWindows.rel ((n : ℝ) + 3) ((1 / 2 : ℝ) ^ n) q.1 q.2})
    (fun n ↦ @symm_le_uniformity _ U _ (hb.mem_of_mem (i := ((n : ℝ) + 3, (1 / 2 : ℝ) ^ n)) (by positivity))) u hu
  obtain ⟨x, hx⟩ := exists_tendsto a (z := u ∘ k) huk
  rw [ht] at hx
  exact ⟨x, @tendsto_nhds_of_cauchySeq_of_subseq _ _ U _ _ hu _ _ _ _ hk.tendsto_atTop _ hx⟩

end Kallenberg.Internal.FunctionalConvergence.HorizonLimit
