/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.SkorohodSpace
public import Kallenberg.Internal.FunctionalConvergence.ContinuousLimits
public import Kallenberg.Internal.FunctionalConvergence.PartitionTransport
public import Kallenberg.Internal.FunctionalConvergence.GridApproximation
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Constructions
import Mathlib.Topology.UniformSpace.Defs

/-! # Auxiliary results: Filter convergence by a common grid

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathCompactness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence

/-- [kallenberg2021], Lemma 23.10 (i): Skorohod convergence is characterized by convergence at a
dense set of continuity times of the limit and by convergence of the limsup of the modified moduli.
-/
theorem tendsto_cadlagMap_iff_modifiedModulus {ι S : Type*} [PseudoMetricSpace S] {l : Filter ι}
    {x : ι → CadlagMap ℝ≥0 S} {y : CadlagMap ℝ≥0 S} {A : Set ℝ≥0}
    (hA : Dense A) (hAy : ∀ t ∈ A, ContinuousAt y t) :
    Tendsto x l (𝓝 y) ↔ (∀ t ∈ A, Tendsto (fun i ↦ x i t) l (𝓝 (y t))) ∧
      ∀ t : ℝ≥0, 0 < t → Tendsto (fun h ↦ limsup (fun i ↦ modifiedModulus (x i) t h) l) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro hxy
    refine ⟨?_, ?_⟩
    · intro t ht
      exact (ContinuousLimits.eval (hAy t ht)).tendsto.comp hxy
    · intro t ht
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      obtain ⟨d, hdpos, hnear⟩ := PartitionTransport.exists_pos_eventually_modifiedModulus_le (S := S) y t hε
      have hx_near : ∀ᶠ i in l, modifiedModulus (x i) t d ≤ ε := hxy.eventually hnear
      have hh_event : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h ≤ d := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hdpos)] with h hh
        exact hh.le
      filter_upwards [hh_event] with h hhle
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hx_near] with i hi
      exact (PartitionTransport.modifiedModulus_mono (S := S) (x i) le_rfl hhle).trans hi
  · rintro ⟨hpt, hmod⟩
    obtain ⟨U, htop, _, hbasis⟩ := LogWindows.exists_uniformSpace_skorohodTopology (S := S) (ClockFit.axis_nnreal)
    have hU_tendsto : Tendsto (fun i => (y, x i)) l (𝓤[U]) := by
      intro E hE
      rw [Filter.mem_map']
      obtain ⟨V, hV, hVsym, hVV⟩ := comp_symm_mem_uniformity_sets hE
      obtain ⟨W, hW, hWsym, hWW⟩ := comp_symm_mem_uniformity_sets hV
      have hWsubV : W ⊆ V := (subset_comp_self_of_mem_uniformity hW).trans hWW
      have hW3 : SetRel.comp W (SetRel.comp W W) ⊆ E :=
        (SetRel.comp_subset_comp hWsubV hWW).trans hVV
      obtain ⟨⟨L, e⟩, he, hrelW⟩ := hbasis.mem_iff.mp hW
      let T : ℝ≥0 := Real.toNNReal L + 2
      have hTpos : (0 : ℝ≥0) < T := by positivity
      have hεpos : (0 : ℝ≥0∞) < ENNReal.ofReal e := ENNReal.ofReal_pos.mpr he
      have hmod_ev :
          ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
            limsup (fun i => modifiedModulus (x i) T h) l < ENNReal.ofReal e :=
        (hmod T hTpos).eventually (Iio_mem_nhds hεpos)
      have hy_ev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), modifiedModulus y T h < ENNReal.ofReal e :=
        (tendsto_modifiedModulus y T).eventually (Iio_mem_nhds hεpos)
      have hh_ev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h ∧
          modifiedModulus y T h < ENNReal.ofReal e ∧
          limsup (fun i => modifiedModulus (x i) T h) l < ENNReal.ofReal e := by
        filter_upwards [self_mem_nhdsWithin, hy_ev, hmod_ev] with h hh hy hm
        exact ⟨hh, hy, hm⟩
      obtain ⟨h, hhpos, hy_bound, hlim_bound⟩ := hh_ev.exists
      obtain ⟨G, hg, hGA, happrox⟩ := GridApproximation.exists_finset_rel_step (S := S) hA L e h he hhpos
      let stepY : CadlagMap ℝ≥0 S := StepSampler.step G hg (fun r : ↥G => y r)
      let stepX : ι → CadlagMap ℝ≥0 S := fun i => StepSampler.step G hg (fun r : ↥G => x i r)
      have hy_rel : LogWindows.rel L e y stepY := happrox y hy_bound
      have hx_rel_ev : ∀ᶠ i in l, LogWindows.rel L e (x i) (stepX i) := by
        have hx_mod_ev : ∀ᶠ i in l, modifiedModulus (x i) T h < ENNReal.ofReal e :=
          eventually_lt_of_limsup_lt hlim_bound
        filter_upwards [hx_mod_ev] with i hi
        exact happrox (x i) hi
      have hsample : Tendsto (fun i => (fun r : ↥G => x i r)) l (𝓝 (fun r : ↥G => y r)) := by
        rw [tendsto_pi_nhds]
        intro r
        exact hpt r.1 (hGA r.1 r.2)
      have hstep : Tendsto stepX l (𝓝 stepY) :=
        ((StepSampler.continuous_step (S := S) G hg).tendsto (fun r : ↥G => y r)).comp hsample
      have hrel_mem : {q : CadlagMap ℝ≥0 S × CadlagMap ℝ≥0 S | LogWindows.rel L e q.1 q.2} ∈ 𝓤[U] :=
        hbasis.mem_of_mem he
      have hrel_nhds_U : {z : CadlagMap ℝ≥0 S | LogWindows.rel L e stepY z} ∈
          @nhds _ U.toTopologicalSpace stepY := by
        rw [show @nhds (CadlagMap ℝ≥0 S) U.toTopologicalSpace stepY =
          comap (Prod.mk stepY) (𝓤[U]) from @UniformSpace.nhds_eq_comap_uniformity _ U stepY]
        simpa using preimage_mem_comap hrel_mem
      have hrel_nhds : {z : CadlagMap ℝ≥0 S | LogWindows.rel L e stepY z} ∈ 𝓝 stepY := by
        rw [htop]
        exact hrel_nhds_U
      have hstep_rel_ev : ∀ᶠ i in l, LogWindows.rel L e stepY (stepX i) :=
        hstep.eventually hrel_nhds
      filter_upwards [hx_rel_ev, hstep_rel_ev] with i hxi hstepi
      have hyW : (y, stepY) ∈ W := hrelW hy_rel
      have hstepiW : (stepY, stepX i) ∈ W := hrelW hstepi
      have hstepxW : (stepX i, x i) ∈ W := hWsym.symm (x i) (stepX i) (hrelW hxi)
      have hcomp : (y, x i) ∈ SetRel.comp W (SetRel.comp W W) :=
        ⟨stepY, hyW, stepX i, hstepiW, hstepxW⟩
      exact hW3 hcomp
    rw [htop, show @nhds (CadlagMap ℝ≥0 S) U.toTopologicalSpace y =
      comap (Prod.mk y) (𝓤[U]) from @UniformSpace.nhds_eq_comap_uniformity _ U y, tendsto_comap_iff]
    simpa [Function.comp_def] using hU_tendsto

end Kallenberg.Internal.FunctionalConvergence
