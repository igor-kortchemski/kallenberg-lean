/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathCompactness
public import Kallenberg.Internal.FunctionalConvergence.ContinuousLimits
public import Kallenberg.Internal.FunctionalConvergence.DenseSteps
import Kallenberg.FunctionalConvergence.PathSpaceChecks
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Auxiliary results: Almost sure continuity under arbitrary filters

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence

/-- The real line clipped to the interval `[-C, C]`. -/
private def realClip (C : ℝ) (y : ℝ) : ℝ := max (-C) (min C y)

/-- Clipping to a closed interval is continuous. -/
private lemma continuous_realClip (C : ℝ) : Continuous (realClip C) := by
  unfold realClip
  exact continuous_const.max (continuous_const.min continuous_id)

/-- Clipping to `[-C, C]` is the identity on points whose absolute value is at most `C`. -/
private lemma realClip_eq_of_abs_le {C y : ℝ} (hy : |y| ≤ C) : realClip C y = y := by
  rw [abs_le] at hy
  unfold realClip
  rw [min_eq_right hy.2, max_eq_right hy.1]

/-- Clipping to `[-C, C]` stays inside `[-C, C]` when `C ≥ 0`. -/
private lemma abs_realClip_le {C y : ℝ} (hC : 0 ≤ C) : |realClip C y| ≤ C := by
  unfold realClip
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

/-- The continuous bounded function obtained by clipping the identity of `ℝ` to `[-C, C]`. -/
private def clipBoundedContinuous (C : ℝ) (hC : 0 ≤ C) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    (⟨realClip C, continuous_realClip C⟩ : C(ℝ, ℝ)) (2 * C) (by
      intro x y
      rw [Real.dist_eq]
      calc
        |realClip C x - realClip C y| ≤ |realClip C x| + |realClip C y| := abs_sub _ _
        _ ≤ C + C := add_le_add (abs_realClip_le hC) (abs_realClip_le hC)
        _ = 2 * C := by ring)

/-- Pushforward of convergence in distribution by a measurable map which is almost surely continuous
at the limit. -/
theorem WeakTests.push
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {Ω' : Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {D E : Type*}
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [TopologicalSpace.SeparableSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ∀ i, Ω i → D} {Z : Ω' → D} (h : TendstoInDistribution X l Z P Q)
    {g : D → E} (hm : Measurable g) (hc : ∀ᵐ ω ∂Q, ContinuousAt g (Z ω)) :
    TendstoInDistribution (fun i => g ∘ X i) l (g ∘ Z) P Q := by
  classical
  have hXm : ∀ i, AEMeasurable (fun ω => g (X i ω)) (P i) :=
    fun i => hm.comp_aemeasurable (h.forall_aemeasurable i)
  have hZm : AEMeasurable (fun ω => g (Z ω)) Q :=
    hm.comp_aemeasurable h.aemeasurable_limit
  refine ⟨hXm, hZm, ?_⟩
  let ν : ProbabilityMeasure D := ⟨Q.map Z, inferInstance⟩
  let νs : ι → ProbabilityMeasure D := fun i => ⟨(P i).map (X i), inferInstance⟩
  have hνlim : Tendsto νs l (𝓝 ν) := h.tendsto
  have hmap_cont : Tendsto (fun μ : ProbabilityMeasure D => μ.map g) (𝓝 ν) (𝓝 (ν.map g)) := by
    apply tendsto_of_forall_isOpen_le_liminf'
    intro G hG
    let U : Set D := interior (g ⁻¹' G)
    have hUopen : IsOpen U := isOpen_interior
    have hGmeas : MeasurableSet G := hG.measurableSet
    have hνG : ((ν.map g : ProbabilityMeasure E) : Measure E) G = (ν : Measure D) (g ⁻¹' G) := by
      rw [show ((ν.map g : ProbabilityMeasure E) : Measure E) = (ν : Measure D).map g from rfl]
      exact Measure.map_apply_of_aemeasurable hm.aemeasurable hGmeas
    have hν_eq : (ν : Measure D) (g ⁻¹' G) = (ν : Measure D) U := by
      have hνGrom : (ν : Measure D) (g ⁻¹' G) = Q (Z ⁻¹' (g ⁻¹' G)) :=
        Measure.map_apply_of_aemeasurable h.aemeasurable_limit (hm hGmeas)
      have hνUrom : (ν : Measure D) U = Q (Z ⁻¹' U) :=
        Measure.map_apply_of_aemeasurable h.aemeasurable_limit hUopen.measurableSet
      rw [hνGrom, hνUrom]
      apply le_antisymm
      · have hsub : Z ⁻¹' (g ⁻¹' G) ⊆ Z ⁻¹' U ∪ {ω | ¬ ContinuousAt g (Z ω)} := by
          intro ω hω
          by_cases hcont : ContinuousAt g (Z ω)
          · left
            have hmem : g ⁻¹' G ∈ 𝓝 (Z ω) := hcont.preimage_mem_nhds (hG.mem_nhds hω)
            exact mem_interior_iff_mem_nhds.2 hmem
          · right
            exact hcont
        have hnull : Q {ω | ¬ ContinuousAt g (Z ω)} = 0 := ae_iff.1 hc
        calc
          Q (Z ⁻¹' (g ⁻¹' G)) ≤ Q (Z ⁻¹' U ∪ {ω | ¬ ContinuousAt g (Z ω)}) := measure_mono hsub
          _ ≤ Q (Z ⁻¹' U) + Q {ω | ¬ ContinuousAt g (Z ω)} := measure_union_le _ _
          _ = Q (Z ⁻¹' U) := by simp [hnull]
      · exact measure_mono (Set.preimage_mono interior_subset)
    have hport : (ν : Measure D) U ≤ (𝓝 ν).liminf (fun μ : ProbabilityMeasure D => (μ : Measure D) U) :=
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        (μ := ν) (μs := fun μ : ProbabilityMeasure D => μ) tendsto_id hUopen
    have hle_liminf : (𝓝 ν).liminf (fun μ : ProbabilityMeasure D => (μ : Measure D) U) ≤
        (𝓝 ν).liminf (fun μ : ProbabilityMeasure D => ((μ.map g : ProbabilityMeasure E) : Measure E) G) := by
      refine Filter.liminf_le_liminf (f := 𝓝 ν)
        (u := fun μ : ProbabilityMeasure D => ((μ.map g : ProbabilityMeasure E) : Measure E) G)
        (v := fun μ : ProbabilityMeasure D => (μ : Measure D) U) ?_
      filter_upwards with μ
      calc
        (μ : Measure D) U ≤ (μ : Measure D) (g ⁻¹' G) := measure_mono interior_subset
        _ = ((μ.map g : ProbabilityMeasure E) : Measure E) G := by
          rw [show ((μ.map g : ProbabilityMeasure E) : Measure E) = (μ : Measure D).map g from rfl]
          exact (Measure.map_apply_of_aemeasurable hm.aemeasurable hGmeas).symm
    calc
      ((ν.map g : ProbabilityMeasure E) : Measure E) G
          = (ν : Measure D) (g ⁻¹' G) := hνG
      _ = (ν : Measure D) U := hν_eq
      _ ≤ (𝓝 ν).liminf (fun μ : ProbabilityMeasure D => (μ : Measure D) U) := hport
      _ ≤ (𝓝 ν).liminf (fun μ : ProbabilityMeasure D => ((μ.map g : ProbabilityMeasure E) : Measure E) G) := hle_liminf
  have hcomp := hmap_cont.comp hνlim
  have hfun_eq : (fun i => (νs i).map g) =
      fun i => (⟨(P i).map (g ∘ X i), inferInstance⟩ : ProbabilityMeasure E) := by
    funext i
    apply Subtype.ext
    exact AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (h.forall_aemeasurable i)
  have hlim_eq : ν.map g = (⟨Q.map (g ∘ Z), inferInstance⟩ : ProbabilityMeasure E) := by
    apply Subtype.ext
    exact AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h.aemeasurable_limit
  rw [← hfun_eq, ← hlim_eq]
  exact hcomp

/-- [kallenberg2021], Theorem 23.9 (iii): if the limit `Z` is almost surely continuous, then
convergence in distribution for the Skorohod topology and for the locally uniform topology are the
same. The space `S` need not be complete, and the convergence is along any filter. -/
theorem tendstoInDistribution_cadlagMap_iff_tendstoLocallyUniformlyInDistribution
    {Ω' S : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Z : Ω' → CadlagMap ℝ≥0 S} {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : ∀ i, Ω i → CadlagMap ℝ≥0 S}
    (hZ : ∀ᵐ ω ∂P', Continuous (Z ω)) :
    TendstoInDistribution X l Z P P' ↔ TendstoLocallyUniformlyInDistribution X l Z P P' := by
  constructor
  · intro h
    let hmet := (DenseSteps.metrizableSpace_and_separableSpace (T := ℝ≥0) (S := S) ClockFit.axis_nnreal).1
    let hsep := (DenseSteps.metrizableSpace_and_separableSpace (T := ℝ≥0) (S := S) ClockFit.axis_nnreal).2
    let _ : TopologicalSpace.MetrizableSpace (CadlagMap ℝ≥0 S) := hmet
    let _ : TopologicalSpace.SeparableSpace (CadlagMap ℝ≥0 S) := hsep
    refine ⟨h.forall_aemeasurable, h.aemeasurable_limit, ?_⟩
    intro f hf_meas hf_cont hf_bdd
    have hc : ∀ᵐ ω ∂P', ContinuousAt f (Z ω) := by
      filter_upwards [hZ] with ω hω
      have hloc : Tendsto (id : CadlagMap ℝ≥0 S → CadlagMap ℝ≥0 S) (𝓝 (Z ω))
          (@nhds _ (CadlagMap.locallyUniformTopology ℝ≥0 S) (Z ω)) := by
        rw [Kallenberg.tendsto_locallyUniformTopology_iff]
        intro K hK
        have hlu : TendstoLocallyUniformly (fun (x : CadlagMap ℝ≥0 S) (t : ℝ≥0) => x t) (Z ω) (𝓝 (Z ω)) :=
          (tendsto_cadlagMap_iff_tendstoLocallyUniformly hω).1 tendsto_id
        exact (tendstoLocallyUniformly_iff_forall_isCompact.mp hlu) K hK
      have hf_tendsto : Tendsto f (@nhds _ (CadlagMap.locallyUniformTopology ℝ≥0 S) (Z ω)) (𝓝 (f (Z ω))) :=
        @Continuous.continuousAt _ _ (CadlagMap.locallyUniformTopology ℝ≥0 S) inferInstance f (Z ω) hf_cont
      have hcomp : Tendsto (f ∘ id) (𝓝 (Z ω)) (𝓝 (f (Z ω))) := hf_tendsto.comp hloc
      exact hcomp
    have hpush : TendstoInDistribution (fun i => f ∘ X i) l (f ∘ Z) P P' :=
      WeakTests.push h hf_meas hc
    obtain ⟨C, hC⟩ := hf_bdd
    let C' : ℝ := max C 0
    have hC' : 0 ≤ C' := le_max_right C 0
    have hint := (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto
      (E := ℝ) (𝕜 := ℝ) (X := fun i => f ∘ X i) (Z := f ∘ Z) (μ := P) (μ' := P')
      hpush.forall_aemeasurable hpush.aemeasurable_limit).1 hpush
    have hconv := hint (clipBoundedContinuous C' hC')
    simp only [Function.comp_apply] at hconv
    have hlim_eq : ∫ ω, (clipBoundedContinuous C' hC') (f (Z ω)) ∂P' = ∫ ω, f (Z ω) ∂P' := by
      apply integral_congr_ae
      filter_upwards with ω
      exact realClip_eq_of_abs_le (le_trans (hC (Z ω)) (le_max_left C 0))
    rw [hlim_eq] at hconv
    refine Tendsto.congr' ?_ hconv
    filter_upwards with i
    apply integral_congr_ae
    filter_upwards with ω
    exact realClip_eq_of_abs_le (le_trans (hC (X i ω)) (le_max_left C 0))
  · intro h
    let hmet := (DenseSteps.metrizableSpace_and_separableSpace (T := ℝ≥0) (S := S) ClockFit.axis_nnreal).1
    let hsep := (DenseSteps.metrizableSpace_and_separableSpace (T := ℝ≥0) (S := S) ClockFit.axis_nnreal).2
    let _ : TopologicalSpace.MetrizableSpace (CadlagMap ℝ≥0 S) := hmet
    let _ : TopologicalSpace.SeparableSpace (CadlagMap ℝ≥0 S) := hsep
    apply (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto
      (E := CadlagMap ℝ≥0 S) (𝕜 := ℝ) (X := X) (Z := Z) (μ := P) (μ' := P')
      h.forall_aemeasurable h.aemeasurable_limit).2
    intro g
    have hg_meas : Measurable (g : CadlagMap ℝ≥0 S → ℝ) := g.continuous.measurable
    have hg_loc : Continuous[CadlagMap.locallyUniformTopology ℝ≥0 S, inferInstance] (g : CadlagMap ℝ≥0 S → ℝ) :=
      continuous_le_dom (locallyUniformTopology_le_skorohodTopology (T := ℝ≥0) (E := S)) g.continuous
    have hg_bdd : ∃ C, ∀ x, |g x| ≤ C := ⟨‖g‖, fun x => by
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x⟩
    exact h.tendsto (g : CadlagMap ℝ≥0 S → ℝ) hg_meas hg_loc hg_bdd

end Kallenberg.Internal.FunctionalConvergence
