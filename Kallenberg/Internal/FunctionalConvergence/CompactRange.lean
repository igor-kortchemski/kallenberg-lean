/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.SkorohodSpace
import Kallenberg.Internal.LevyProcesses.CadlagPaths

/-! # Auxiliary results: Compact containment for all evaluations

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathCompactness`. -/

@[expose] public section

open Filter
open scoped NNReal Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence

/-- The space of càdlàg paths on `ℝ≥0` with values in a metrizable space is metrizable for the
Skorohod topology. -/
theorem metrizableSpace_cadlagMap_nnreal {S : Type*} [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S] :
    TopologicalSpace.MetrizableSpace (CadlagMap ℝ≥0 S) := by
  let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  obtain ⟨U, hU, hCG, -⟩ :=
    Kallenberg.Internal.FunctionalConvergence.LogWindows.exists_uniformSpace_skorohodTopology (T := ℝ≥0) (S := S) Kallenberg.Internal.FunctionalConvergence.ClockFit.axis_nnreal
  have hU' : (U.replaceTopology hU).toTopologicalSpace = (inferInstance : TopologicalSpace (CadlagMap ℝ≥0 S)) := rfl
  have hCG' : (𝓤[(U.replaceTopology hU)]).IsCountablyGenerated := hCG
  have hP : TopologicalSpace.PseudoMetrizableSpace (CadlagMap ℝ≥0 S) :=
    ⟨⟨U.replaceTopology hU, hU', hCG'⟩⟩
  have hT0 : T0Space (CadlagMap ℝ≥0 S) :=
    Kallenberg.Internal.FunctionalConvergence.t0Space_cadlagMap (T := ℝ≥0) (E := S)
  exact hP.toMetrizableSpace

/-- [kallenberg2021], Theorem A5.4 (iii): if a set `B` of càdlàg paths is relatively compact for the
Skorohod topology, then for every `t` the values `x s`, for all `x ∈ B` and all `s ≤ t` together,
form a relatively compact set in `S`. -/
theorem isCompact_closure_biUnion_eval_of_isCompact_closure {S : Type*} [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S]
    {B : Set (CadlagMap ℝ≥0 S)} (hB : IsCompact (closure B)) (t : ℝ≥0) :
    IsCompact (closure (⋃ s ∈ Set.Iic t, (fun x : CadlagMap ℝ≥0 S ↦ x s) '' B)) := by
  classical
  let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  let : TopologicalSpace.MetrizableSpace (CadlagMap ℝ≥0 S) := metrizableSpace_cadlagMap_nnreal
  rw [isCompact_iff_isSeqCompact]
  intro y hy
  have hchoose : ∀ n : ℕ, ∃ p : CadlagMap ℝ≥0 S × ℝ≥0,
      p.2 ≤ t ∧ p.1 ∈ B ∧ dist (y n) (p.1 p.2) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.1 (hy n) (1 / ((n : ℝ) + 1)) hpos
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_image] at hz
    obtain ⟨sn, hsn, xn, hxn, rfl⟩ := hz
    exact ⟨(xn, sn), hsn, hxn, hdist⟩
  choose p hp_mem hBmem hdist using hchoose
  have hxmem : ∀ n, (p n).1 ∈ closure B := fun n => subset_closure (hBmem n)
  obtain ⟨xlim, hxlim_mem, φ, hφmono, hφconv⟩ := hB.tendsto_subseq hxmem
  have hφconv' : Tendsto (fun n => (p (φ n)).1) atTop (𝓝 xlim) := by
    simpa only [Function.comp_def] using hφconv
  obtain ⟨ψ, hψid, hψconv⟩ :=
    (Kallenberg.Internal.FunctionalConvergence.tendsto_cadlagMap_iff_exists_orderIso
      (T := ℝ≥0) (E := S) (l := atTop) (x := fun n => (p (φ n)).1) (y := xlim)).1 hφconv'
  let T0 : ℝ≥0 := t + 1
  have htT0 : t < T0 := lt_add_of_pos_right t zero_lt_one
  have hψT0 : Tendsto (fun n => ψ n T0) atTop (𝓝 T0) := by
    have h := hψid.tendstoLocallyUniformlyOn (s := Set.univ)
    simpa using h.tendsto_at (Set.mem_univ T0)
  have hclock_le : ∀ᶠ n in atTop, (ψ n).symm ((p (φ n)).2) ≤ T0 := by
    filter_upwards [hψT0.eventually (Ioi_mem_nhds htT0)] with n hn
    have hle : (p (φ n)).2 ≤ t := hp_mem (φ n)
    exact (ψ n).symm_apply_le.2 (hle.trans hn.le)
  let r : ℕ → ℝ≥0 := fun n => (ψ n).symm ((p (φ n)).2)
  let u : ℕ → ℝ≥0 := fun n => min (r n) T0
  have hu_mem : ∀ n, u n ∈ Set.Icc (0 : ℝ≥0) T0 := fun n => ⟨bot_le, min_le_right _ _⟩
  have hu_eq_r : ∀ᶠ n in atTop, u n = r n := hclock_le.mono fun n hn => min_eq_left hn
  obtain ⟨ρ, -, θ, hθmono, hθconv⟩ := isCompact_Icc.tendsto_subseq hu_mem
  have hτε_tend : Tendsto (fun k => θ k) atTop atTop := hθmono.tendsto_atTop
  have hcase : ∃ ε : ℕ → ℕ, StrictMono ε ∧
      Tendsto (fun k => u (θ (ε k))) atTop (𝓝 ρ) ∧
      ((∀ k, u (θ (ε k)) < ρ) ∨ (∀ k, ρ ≤ u (θ (ε k)))) := by
    by_cases hlt : ∀ᶠ k in atTop, u (θ k) < ρ
    · obtain ⟨ε, hεmono, hεlt⟩ := extraction_of_eventually_atTop hlt
      refine ⟨ε, hεmono, ?_, Or.inl hεlt⟩
      simpa only [Function.comp_def] using hθconv.comp hεmono.tendsto_atTop
    · have hfreq : ∃ᶠ k in atTop, ρ ≤ u (θ k) :=
        (Filter.not_eventually.1 hlt).mono fun k hk => le_of_not_gt hk
      obtain ⟨ε, hεmono, hεge⟩ := extraction_of_frequently_atTop hfreq
      refine ⟨ε, hεmono, ?_, Or.inr hεge⟩
      simpa only [Function.comp_def] using hθconv.comp hεmono.tendsto_atTop
  obtain ⟨ε, hεmono, hvconv, hcases⟩ := hcase
  let v : ℕ → ℝ≥0 := fun k => u (θ (ε k))
  have hv_mem : ∀ k, v k ∈ Set.Icc (0 : ℝ≥0) T0 := fun k => hu_mem (θ (ε k))
  have hτεε_tend : Tendsto (fun k => θ (ε k)) atTop atTop :=
    hθmono.tendsto_atTop.comp hεmono.tendsto_atTop
  have hv_eq_r : ∀ᶠ k in atTop, v k = r (θ (ε k)) := hτεε_tend.eventually hu_eq_r
  have hxlim_tend : ∃ a : S, Tendsto (fun k => xlim (v k)) atTop (𝓝 a) := by
    rcases hcases with hlt | hge
    · refine ⟨Function.leftLim xlim ρ, ?_⟩
      have hv_within : Tendsto v atTop (𝓝[<] ρ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hvconv
          (Eventually.of_forall hlt)
      exact (xlim.isCadlag.tendsto_nhdsLT_leftLim ρ).comp hv_within
    · refine ⟨xlim ρ, ?_⟩
      have hv_within : Tendsto v atTop (𝓝[≥] ρ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hvconv
          (Eventually.of_forall hge)
      exact (Kallenberg.Internal.LevyProcesses.tendsto_nhdsGE_of_isCadlag xlim.isCadlag ρ).comp hv_within
  obtain ⟨a, ha⟩ := hxlim_tend
  let F : ℕ → ℝ≥0 → S := fun n s => (p (φ n)).1 (ψ n s)
  have hF_unif : TendstoUniformlyOn F xlim atTop (Set.Icc (0 : ℝ≥0) T0) :=
    (tendstoLocallyUniformly_iff_forall_isCompact.1 hψconv) (Set.Icc (0 : ℝ≥0) T0) isCompact_Icc
  have hdist_aligned : Tendsto (fun k => dist (xlim (v k)) (F (θ (ε k)) (v k))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hev : ∀ᶠ k in atTop, ∀ a ∈ Set.Icc (0 : ℝ≥0) T0,
        dist (xlim a) (F (θ (ε k)) a) < δ :=
      hτεε_tend.eventually ((Metric.tendstoUniformlyOn_iff.1 hF_unif) δ hδ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun k hk => ?_⟩
    have hlt := hN k hk (v k) (hv_mem k)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have hF_eq_z : ∀ᶠ k in atTop,
      F (θ (ε k)) (v k) = (p (φ (θ (ε k)))).1 ((p (φ (θ (ε k)))).2) := by
    filter_upwards [hv_eq_r] with k hk
    have hψr : ψ (θ (ε k)) (v k) = (p (φ (θ (ε k)))).2 := by
      rw [hk]
      exact (ψ (θ (ε k))).apply_symm_apply _
    simp only [F, hψr]
  let z : ℕ → S := fun k => (p (φ (θ (ε k)))).1 ((p (φ (θ (ε k)))).2)
  let Y : ℕ → ℕ := fun k => φ (θ (ε k))
  have hdist_Fz : Tendsto (fun k => dist (F (θ (ε k)) (v k)) (z k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.1 hF_eq_z
    refine ⟨N, fun k hk => ?_⟩
    have hk' := hN k hk
    rw [hk', dist_self]
    simpa using hδ
  have hdist_xlim_z : Tendsto (fun k => dist (xlim (v k)) (z k)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg)
      (fun k => dist_triangle (xlim (v k)) (F (θ (ε k)) (v k)) (z k))
      (by simpa using hdist_aligned.add hdist_Fz)
  have hz_tend : Tendsto z atTop (𝓝 a) := ha.congr_dist hdist_xlim_z
  have hY_tend : Tendsto Y atTop atTop :=
    hφmono.tendsto_atTop.comp hτεε_tend
  have hdist_z_y : Tendsto (fun k => dist (z k) (y (Y k))) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k => 1 / ((Y k : ℝ) + 1))
      (fun _ => dist_nonneg) (fun k => ?_) ?_
    · rw [dist_comm]
      simpa only [z, Y] using (hdist (Y k)).le
    · simpa only [Function.comp_def, Y] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hY_tend
  have hy_tend : Tendsto (fun k => y (Y k)) atTop (𝓝 a) := hz_tend.congr_dist hdist_z_y
  refine ⟨a, ?_, Y, hφmono.comp (hθmono.comp hεmono), ?_⟩
  · exact isClosed_closure.mem_of_tendsto hy_tend (Eventually.of_forall fun k => hy (Y k))
  · simpa only [Y, Function.comp_def] using hy_tend

end Kallenberg.Internal.FunctionalConvergence
