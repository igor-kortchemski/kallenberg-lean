/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.LocalTime.PositiveMeasureGraph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! # Auxiliary results: An adapted process equal to zero almost surely, and not additive

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.AdditivityCounterexample`.

For Brownian motion `X` in `ℝ`, the law of `(X_1, X_2 - X_1)` is absolutely continuous
(`map_shift_one_absolutelyContinuous_volume`). Hence, if the graph of `g` meets every compact subset
of the plane of positive measure, it is not almost sure that `X_2 - X_1 ≠ g (X_1)`
(`not_ae_shift_one_ne`): an event of probability one contains a set of paths which is compact for
the uniform convergence on compact sets and has a positive probability, and the image of this set in
the plane is compact. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

/-- The law of `(X_1, X_2 - X_1)` under the Brownian law `P_x` in `ℝ` is absolutely continuous. The
pair is written with the path shifted by the time `1`. -/
theorem map_shift_one_absolutelyContinuous_volume {Q : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q) (x : ℝ) :
    (Q x).map (fun ω ↦ ((ω.shift 1).1 0, (ω.shift 1).1 1 - (ω.shift 1).1 0)) ≪ (volume : Measure (ℝ × ℝ)) := by
  have hT := isTranslationFamily_of_isRealBrownianFamily hQ
  have hW : Measurable fun ω : ContinuousPath ℝ ↦ (ω.1 0, ω.1 1 - ω.1 0) :=
    (measurable_continuousPath_eval 0).prodMk ((measurable_continuousPath_eval 1).sub (measurable_continuousPath_eval 0))
  have hs : Measurable fun ω : ContinuousPath ℝ ↦ ω.shift 1 := measurable_continuousPath_shift measurable_const
  refine Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_
  have h := hT.lintegral_shift x 1 (measurable_one.indicator (hW hB))
  have e : (Q x).map (fun ω ↦ ((ω.shift 1).1 0, (ω.shift 1).1 1 - (ω.shift 1).1 0)) B =
      ∫⁻ ω, ((fun ω : ContinuousPath ℝ ↦ (ω.1 0, ω.1 1 - ω.1 0)) ⁻¹' B).indicator 1 (ω.shift 1) ∂Q x := by
    rw [show (fun ω : ContinuousPath ℝ ↦ ((ω.shift 1).1 0, (ω.shift 1).1 1 - (ω.shift 1).1 0)) =
      (fun ω ↦ (ω.1 0, ω.1 1 - ω.1 0)) ∘ fun ω ↦ ω.shift 1 from rfl, Measure.map_apply (hW.comp hs) hB]
    exact (lintegral_indicator_one (hs (hW hB))).symm
  rw [e, h]
  simp only [lintegral_indicator_one (hW hB)]
  -- For almost every `y`, the section of `B` at `y` is a null set, and so is the event under `P_y`.
  have hy : ∀ᵐ y ∂(volume : Measure ℝ), Q y ((fun ω : ContinuousPath ℝ ↦ (ω.1 0, ω.1 1 - ω.1 0)) ⁻¹' B) = 0 := by
    rw [Measure.volume_eq_prod] at hB0
    filter_upwards [Measure.measure_ae_null_of_prod_null hB0] with y hy
    have hc : Measurable fun z : ℝ ↦ (y, z) := measurable_prodMk_left
    have h2 : volume ((fun z : ℝ ↦ z - y) ⁻¹' (Prod.mk y ⁻¹' B)) = 0 := by
      rw [(measurePreserving_sub_right volume y).measure_preimage (hc hB).nullMeasurableSet]
      exact hy
    have h3 := map_eval_absolutelyContinuous_volume_real hQ y zero_lt_one h2
    rw [Measure.map_apply (measurable_continuousPath_eval 1) ((measurable_sub_const y) (hc hB))] at h3
    refine measure_mono_null_ae ?_ h3
    filter_upwards [hT.ae_eval_zero y] with ω hω h4
    have h5 : (ω.1 0, ω.1 1 - ω.1 0) ∈ B := h4
    rw [hω] at h5
    exact h5
  have hy' := ae_of_ae_map (measurable_continuousPath_eval 1).aemeasurable
    ((map_eval_absolutelyContinuous_volume_real hQ x zero_lt_one).ae_le hy)
  rw [lintegral_congr_ae hy', lintegral_zero]

/-- If the graph of `g` meets every compact subset of the plane of positive measure, then, under
each Brownian law `P_x`, it is not almost sure that `X_2 - X_1 ≠ g (X_1)`. No measurability of `g`
is assumed. -/
theorem not_ae_shift_one_ne {Q : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q) {g : ℝ → ℝ}
    (hg : ∀ K : Set (ℝ × ℝ), IsCompact K → volume K ≠ 0 → ∃ u, (u, g u) ∈ K) (x : ℝ) :
    ¬ ∀ᵐ ω ∂Q x, (ω.shift 1).1 1 - (ω.shift 1).1 0 ≠ g ((ω.shift 1).1 0) := by
  intro h
  have := (isTranslationFamily_of_isRealBrownianFamily hQ).isMarkovKernel
  have : PolishSpace C(ℝ≥0, ℝ) := Kallenberg.Internal.FunctionalConvergence.polishSpace_continuousMap
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (mem_ae_iff.1 h)
  -- The law of the path on the Polish space of continuous maps.
  let f : ContinuousPath ℝ → C(ℝ≥0, ℝ) := fun ω ↦ ⟨ω.1, ω.2⟩
  let e : C(ℝ≥0, ℝ) → ContinuousPath ℝ := fun w ↦ ⟨w, w.continuous⟩
  have hf : Measurable f := ContinuousMap.measurable_iff_eval.2 fun t ↦ measurable_continuousPath_eval t
  have he : Measurable e := measurable_continuousPath_of_eval fun t ↦ ContinuousMap.measurable_iff_eval.1 measurable_id t
  have : IsProbabilityMeasure ((Q x).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have h1 : (Q x).map f (e ⁻¹' Nᶜ) = 1 := by
    rw [Measure.map_apply hf (he hNm.compl)]
    exact (prob_compl_eq_one_iff hNm).2 hN0
  obtain ⟨C, hCN, hC, hC0⟩ := (he hNm.compl).exists_lt_isCompact (μ := (Q x).map f) (r := 0) (by rw [h1]; exact one_pos)
  let V : C(ℝ≥0, ℝ) → ℝ × ℝ := fun w ↦ (w (0 + 1), w (1 + 1) - w (0 + 1))
  have hV : Continuous V := by fun_prop
  have hK : IsCompact (V '' C) := hC.image hV
  have hpos : volume (V '' C) ≠ 0 := by
    intro h0
    have h2 := map_shift_one_absolutelyContinuous_volume hQ x h0
    have hm : Measurable fun ω : ContinuousPath ℝ ↦ ((ω.shift 1).1 0, (ω.shift 1).1 1 - (ω.shift 1).1 0) :=
      (measurable_continuousPath_eval (0 + 1)).prodMk
        ((measurable_continuousPath_eval (1 + 1)).sub (measurable_continuousPath_eval (0 + 1)))
    rw [Measure.map_apply hm hK.measurableSet] at h2
    rw [Measure.map_apply hf hC.measurableSet] at hC0
    refine hC0.ne' (measure_mono_null (fun ω hω ↦ ?_) h2)
    exact Set.mem_image_of_mem V (show f ω ∈ C from hω)
  obtain ⟨u, w, hwC, hw⟩ := hg _ hK hpos
  refine hCN hwC (hN fun hne ↦ hne ?_)
  have hw1 : w (0 + 1) = u := congrArg Prod.fst hw
  have hw2 : w (1 + 1) - w (0 + 1) = g u := congrArg Prod.snd hw
  change w (1 + 1) - w (0 + 1) = g (w (0 + 1))
  rw [hw2, hw1]

/-- An injective map from `ℝ` to `(1, 2)`. -/
private noncomputable def unitTime (x : ℝ) : ℝ≥0 := (3 / 2 + Real.arctan x / Real.pi).toNNReal

private lemma one_lt_arctan (x : ℝ) : 1 < 3 / 2 + Real.arctan x / Real.pi := by
  have h : -(1 / 2) < Real.arctan x / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.neg_pi_div_two_lt_arctan x]
  linarith

private lemma one_le_unitTime (x : ℝ) : 1 ≤ unitTime x := by
  rw [unitTime, Real.one_le_toNNReal]
  exact (one_lt_arctan x).le

private lemma unitTime_injective : Function.Injective unitTime := by
  intro x y h
  have h1 := (Real.toNNReal_eq_toNNReal_iff (by linarith [one_lt_arctan x]) (by linarith [one_lt_arctan y])).1 h
  exact Real.arctan_injective ((div_left_inj' Real.pi_ne_zero).1 (add_left_cancel h1))

open Classical in
/-- The process equal to `1` at the time `unitTime (X_0)` if `X_1 - X_0 = g (X_0)`, and to `0`
otherwise. -/
private noncomputable def graphProcess (g : ℝ → ℝ) (t : ℝ≥0) (ω : ContinuousPath ℝ) : ℝ :=
  if t = unitTime (ω.1 0) ∧ ω.1 1 - ω.1 0 = g (ω.1 0) then 1 else 0

private lemma adapted_graphProcess (g : ℝ → ℝ) : Adapted (Filtration.pathRightCont Continuous) (graphProcess g) := by
  classical
  intro t
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases h : ∃ x, unitTime x = t
  · obtain ⟨x, rfl⟩ := h
    have h0 := adapted_pathRightCont.measurable_le (zero_le (a := unitTime x)) (measurableSet_singleton x)
    have h1 := adapted_pathRightCont.measurable_le (one_le_unitTime x) (measurableSet_singleton (x + g x))
    convert! MeasurableSet.inter h0 h1 using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, unitTime_injective.eq_iff]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, by linarith⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, by linarith⟩
  · convert! MeasurableSet.empty using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h' ↦ (h ⟨_, h'.symm⟩).elim

private lemma indistinguishable_graphProcess {Q : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q) (g : ℝ → ℝ) (x : ℝ) :
    Indistinguishable (Q x) (graphProcess g) fun _ _ ↦ 0 := by
  have h1 : ∀ᵐ ω ∂Q x, ω.1 1 ≠ x + g x :=
    ae_of_ae_map (measurable_continuousPath_eval 1).aemeasurable
      ((map_eval_absolutelyContinuous_volume_real hQ x zero_lt_one).ae_le (Measure.ae_ne volume (x + g x)))
  filter_upwards [(isTranslationFamily_of_isRealBrownianFamily hQ).ae_eval_zero x, h1] with ω h0 h1 t
  refine ite_eq_right fun h ↦ h1 ?_
  have h2 := h.2
  rw [h0] at h2
  linarith

/-- In the definition of a continuous additive functional, a null set that does not depend on `t` is
more than a null set for each `t`: for Brownian motion in `ℝ` there is an adapted process `A` which
is almost surely `0` at all times, under every `P_x`, and which is not a continuous additive
functional. This is a remark on the definition in [kallenberg2021], before Lemma 29.19. -/
theorem exists_indistinguishable_zero_not_isContinuousPathAdditiveFunctional {Q : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q) :
    ∃ A : ℝ≥0 → ContinuousPath ℝ → ℝ, Adapted (Filtration.pathRightCont Continuous) A ∧
      (∀ x, Indistinguishable (Q x) A fun _ _ ↦ 0) ∧ ¬ IsContinuousPathAdditiveFunctional Q A := by
  obtain ⟨g, hg⟩ := exists_graph_inter_nonempty_of_isCompact
  refine ⟨graphProcess g, adapted_graphProcess g, indistinguishable_graphProcess hQ g, fun hA ↦ not_ae_shift_one_ne hQ hg 0 ?_⟩
  filter_upwards [hA.ae_add 0 1, indistinguishable_graphProcess hQ g 0] with ω hadd h0 h
  have h1 := hadd (unitTime ((ω.shift 1).1 0)) (WithTop.coe_lt_top _)
  rw [h0, h0, zero_add, graphProcess, ite_eq_left ⟨rfl, h⟩] at h1
  exact zero_ne_one h1

end Kallenberg.Internal.LocalTime
