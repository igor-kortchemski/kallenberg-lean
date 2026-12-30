/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
public import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.Feller.MeanEscapeTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Auxiliary results: Geometric tails and passage comparison

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`: the
comparison of the passage times from two starting points, and a uniform bound for the mean of an
optional time which has, from every state of a set, a probability bounded below to be past at a
fixed time. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions
namespace UniformTrials

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- For a diffusion, a state `z` is reached before the time `t` with a larger probability from a
state `y` between `x` and `z` than from `x`. -/
theorem pass (h : IsDiffusion I P) {x y z : EReal} (hy : y ∈ Set.uIcc x z) (t : ℝ≥0) :
    P x {w | firstHitTime z w.1 ≤ t} ≤ P y {w | firstHitTime z w.1 ≤ t} := by
  have := h.isMarkovKernel
  have hτ := HitEvents.hit y
  have hA : MeasurableSet {w : ContinuousPath EReal | firstHitTime z w.1 ≤ t} := (HitEvents.hit z).measurable' measurableSet_Iic
  have hF : MeasurableSet[hτ.ambientSpace] {w : ContinuousPath EReal | firstHitTime y w.1 ≤ t} :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace hτ measurableSet_Iic
  have hF' : MeasurableSet {w : ContinuousPath EReal | firstHitTime y w.1 ≤ t} := hF.1
  have hf : ∀ w ∈ {w : ContinuousPath EReal | firstHitTime y w.1 ≤ t}, firstHitTime y w.1 ≠ ⊤ :=
    fun w hw ↦ ne_top_of_le_ne_top WithTop.coe_ne_top hw
  have hg : Measurable ({w : ContinuousPath EReal | firstHitTime z w.1 ≤ t}.indicator fun _ ↦ (1 : ℝ≥0∞)) := measurable_const.indicator hA
  have hs := Restart.restart h x hτ hF hf hg
  simp only [lintegral_indicator_const hA, one_mul] at hs
  calc P x {w | firstHitTime z w.1 ≤ t}
      = ∫⁻ w, {w : ContinuousPath EReal | firstHitTime z w.1 ≤ t}.indicator (fun _ ↦ (1 : ℝ≥0∞)) w ∂P x := by
        rw [lintegral_indicator_const hA, one_mul]
    _ ≤ ∫⁻ w in {w | firstHitTime y w.1 ≤ t}, {w : ContinuousPath EReal | firstHitTime z w.1 ≤ t}.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (w.shift ((firstHitTime y w.1).untopD 0)) ∂P x := by
        rw [← lintegral_indicator hF']
        refine lintegral_mono_ae ?_
        filter_upwards [h.ae_eval_zero x] with w hw
        by_cases hz : firstHitTime z w.1 ≤ t
        · have hyz : firstHitTime y w.1 ≤ firstHitTime z w.1 := HitEvents.cross w (by rw [hw]; exact hy)
          have hyt : w ∈ {w : ContinuousPath EReal | firstHitTime y w.1 ≤ t} := hyz.trans hz
          obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hf w hyt)
          have hzs : w.shift s ∈ {w : ContinuousPath EReal | firstHitTime z w.1 ≤ t} := by
            rw [← hs] at hyz
            refine le_trans ?_ hz
            rw [HitEvents.residual w z s hyz]
            exact le_add_self
          rw [Set.indicator_of_mem hyt, ← hs, WithTop.untopD_coe, Set.indicator_of_mem hzs]
          exact Set.indicator_le_self' (fun _ _ ↦ zero_le) w
        · rw [Set.indicator_of_notMem (show w ∉ {w : ContinuousPath EReal | firstHitTime z w.1 ≤ t} from hz)]
          exact zero_le
    _ = ∫⁻ w in {w | firstHitTime y w.1 ≤ t}, P (w.1 ((firstHitTime y w.1).untopD 0)) {w | firstHitTime z w.1 ≤ t} ∂P x := hs
    _ = ∫⁻ _ in {w | firstHitTime y w.1 ≤ t}, P y {w | firstHitTime z w.1 ≤ t} ∂P x := by
        refine setLIntegral_congr_fun hF' fun w hw ↦ ?_
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hf w hw)
        simp only [← hs, WithTop.untopD_coe]
        rw [((firstHitTime_eq_coe_iff w.2 y s).1 hs.symm).1]
    _ ≤ P y {w | firstHitTime z w.1 ≤ t} := by
        rw [setLIntegral_const]
        exact mul_le_of_le_one_right' prob_le_one

/-- The restart formula at a fixed time. -/
private lemma restart_const (h : IsDiffusion I P) (x : EReal) (r : ℝ≥0) {F : Set (ContinuousPath EReal)}
    (hF : MeasurableSet[Filtration.pathRightCont (S := EReal) Continuous r] F) {g : ContinuousPath EReal → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w in F, g (w.shift r) ∂P x = ∫⁻ w in F, ∫⁻ v, g v ∂P (w.1 r) ∂P x := by
  obtain ⟨hτ, he⟩ := Kallenberg.Internal.Martingale.ambientSpace_const (Filtration.pathRightCont (S := EReal) Continuous) r
  exact Restart.restart h x hτ (F := F) (by rw [he]; exact hF) (fun _ _ ↦ WithTop.coe_ne_top) hg

/-- Let `τ` be an optional time of a diffusion which, from the states of `D`, is additive under the
shift as long as it is not past, the path being then in `D`. If for some time `r` the probability
that `τ ≤ r` is bounded below on `D` by a positive constant, then the mean of `τ` is bounded on `D`.
The measurability of `D` is not needed. -/
theorem bound (h : IsDiffusion I P) {D : Set EReal} {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (ht : IsStoppingTime (Filtration.pathRightCont Continuous) τ)
    (hs : ∀ x ∈ D, ∀ᵐ w ∂P x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ w → w.1 t ∈ D ∧ τ w = t + τ (w.shift t))
    (hp : ∃ r : ℝ≥0, ∃ d : ℝ≥0∞, 0 < d ∧ ∀ x ∈ D, d ≤ P x {w | τ w ≤ r}) :
    ∃ C : ℝ≥0, ∀ x ∈ D, ∫⁻ w, timeToENNReal (τ w) ∂P x ≤ C := by
  have := h.isMarkovKernel
  obtain ⟨r, d, hd0, hr, hd1, hp⟩ : ∃ r : ℝ≥0, ∃ d : ℝ≥0∞, d ≠ 0 ∧ 1 ≤ r ∧ d ≤ 1 ∧ ∀ x ∈ D, d ≤ P x {w | τ w ≤ r} := by
    obtain ⟨r, d, hd, hp⟩ := hp
    refine ⟨r + 1, min d 1, (lt_min hd one_pos).ne', le_add_self, min_le_right _ _, fun x hx ↦ ?_⟩
    refine (min_le_left _ _).trans ((hp x hx).trans (measure_mono fun w hw ↦ ?_))
    exact le_trans (Set.mem_ofPred_eq ▸ hw) (WithTop.coe_le_coe.2 le_self_add)
  have hdt : d ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hd1
  have hT : Measurable fun w ↦ timeToENNReal (τ w) := Internal.Feller.measurable_timeToENNReal_comp fun t ↦ ht.measurable' measurableSet_Ioi
  have hF : MeasurableSet[Filtration.pathRightCont (S := EReal) Continuous r] {w | (r : WithTop ℝ≥0) < τ w} := by
    have : {w | (r : WithTop ℝ≥0) < τ w} = {w | τ w ≤ r}ᶜ := by
      ext w
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      exact not_le.symm
    rw [this]
    exact (ht r).compl
  have hF' : MeasurableSet {w | (r : WithTop ℝ≥0) < τ w} := ht.measurable' measurableSet_Ioi
  have key : ∀ n : ℕ, ∀ x ∈ D, ∫⁻ w, min (timeToENNReal (τ w)) (n * r) ∂P x ≤ r / d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      have hg : Measurable fun w ↦ min (timeToENNReal (τ w)) (n * r) := hT.min measurable_const
      have h1 : d + P x {w | (r : WithTop ℝ≥0) < τ w} ≤ 1 := by
        have : {w | τ w ≤ r} = {w | (r : WithTop ℝ≥0) < τ w}ᶜ := by
          ext w
          rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
          exact not_lt.symm
        rw [← prob_add_prob_compl (μ := P x) hF', add_comm, ← this]
        gcongr
        exact hp x hx
      calc ∫⁻ w, min (timeToENNReal (τ w)) ((n + 1 : ℕ) * r) ∂P x
          ≤ ∫⁻ w, r + {w | (r : WithTop ℝ≥0) < τ w}.indicator (fun w ↦ min (timeToENNReal (τ (w.shift r))) (n * r)) w ∂P x := by
            refine lintegral_mono_ae ?_
            filter_upwards [hs x hx] with w hw
            by_cases hwr : (r : WithTop ℝ≥0) < τ w
            · rw [Set.indicator_of_mem (show w ∈ {w | (r : WithTop ℝ≥0) < τ w} from hwr), (hw r hwr).2, TimeValues.add, ← min_add_add_left]
              refine min_le_min le_rfl (le_of_eq ?_)
              push_cast
              ring
            · rw [Set.indicator_of_notMem (show w ∉ {w | (r : WithTop ℝ≥0) < τ w} from hwr), add_zero]
              refine (min_le_left _ _).trans ?_
              rw [← not_lt, Internal.Feller.coe_lt_timeToENNReal_iff]
              exact hwr
        _ = r + ∫⁻ w in {w | (r : WithTop ℝ≥0) < τ w}, min (timeToENNReal (τ (w.shift r))) (n * r) ∂P x := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator hF']
        _ = r + ∫⁻ w in {w | (r : WithTop ℝ≥0) < τ w}, ∫⁻ v, min (timeToENNReal (τ v)) (n * r) ∂P (w.1 r) ∂P x := by
            rw [restart_const h x r hF hg]
        _ ≤ r + ∫⁻ _ in {w | (r : WithTop ℝ≥0) < τ w}, r / d ∂P x := by
            gcongr 1
            refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
            filter_upwards [hs x hx] with w hw hwr
            exact ih _ (hw r hwr).1
        _ = r / d * (d + P x {w | (r : WithTop ℝ≥0) < τ w}) := by
            rw [setLIntegral_const, mul_add, ENNReal.div_mul_cancel hd0 hdt]
        _ ≤ r / d := mul_le_of_le_one_right' h1
  have hC : (r : ℝ≥0∞) / d ≠ ∞ := ENNReal.div_ne_top ENNReal.coe_ne_top hd0
  refine ⟨((r : ℝ≥0∞) / d).toNNReal, fun x hx ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  have hsup : ∀ a : ℝ≥0∞, a = ⨆ n : ℕ, min a (n * r) := by
    intro a
    refine le_antisymm (le_of_forall_lt fun b hb ↦ ?_) (iSup_le fun n ↦ min_le_left _ _)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne_top
    refine lt_iSup_iff.2 ⟨n, lt_min hb (hn.trans_le ?_)⟩
    exact le_mul_of_one_le_right' (by exact_mod_cast hr)
  calc ∫⁻ w, timeToENNReal (τ w) ∂P x = ∫⁻ w, ⨆ n : ℕ, min (timeToENNReal (τ w)) (n * r) ∂P x := lintegral_congr fun w ↦ hsup _
    _ = ⨆ n : ℕ, ∫⁻ w, min (timeToENNReal (τ w)) (n * r) ∂P x := by
        refine lintegral_iSup (fun n ↦ hT.min measurable_const) fun m n hmn w ↦ ?_
        dsimp only
        gcongr
    _ ≤ r / d := iSup_le fun n ↦ key n x hx

end UniformTrials
end Internal.OneDimensionalDiffusions
end Kallenberg
