/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.RandomEvaluation
import Kallenberg.Internal.JumpProcess.Points
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Terminal averaging on path space

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.EquilibriumMeasures`. The
main lemma is the terminal averaging on path space: the normalized occupation of the time window
that precedes the last exit time by at most `e` converges, as `e → 0`, to the evaluation at the last
exit time. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.WindowLimit

/-- A property that holds near `b > 0` holds on the whole window `[b - e, b)` for all small `e > 0`.
-/
private lemma eventually_window {p : ℝ≥0 → Prop} {b : ℝ≥0} (hb : 0 < b) (hp : ∀ᶠ s in 𝓝 b, p s) :
    ∀ᶠ e : ℝ≥0 in 𝓝[>] 0, 0 < e ∧ e ≤ b ∧ ∀ s ∈ Set.Ico (b - e) b, p s := by
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hp ⟨0, hb⟩
  have h1 : ∀ᶠ e : ℝ≥0 in 𝓝[>] 0, e < b - l :=
    nhdsWithin_le_nhds (Iio_mem_nhds (tsub_pos_of_lt hl))
  filter_upwards [h1, self_mem_nhdsWithin] with e he h0
  refine ⟨h0, (he.trans_le tsub_le_self).le, fun s hs ↦ hsub ⟨?_, hs.2.le⟩⟩
  exact (lt_tsub_comm.1 he).trans_le hs.1

/-- The averages of `f` over the windows `[b - e, b)` converge to `f b` if `f` is continuous at
`b > 0`. -/
private lemma tendsto_average {f : ℝ≥0 → ℝ≥0∞} {b : ℝ≥0} (hb : 0 < b) (hf : ContinuousAt f b) :
    Tendsto (fun e : ℝ≥0 ↦ (e : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ico (b - e) b, f s ∂lebesgueNNReal)
      (𝓝[>] 0) (𝓝 (f b)) := by
  have hvol : ∀ e : ℝ≥0, e ≤ b → lebesgueNNReal (Set.Ico (b - e) b) = e := fun e he ↦ by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico, ← ENNReal.coe_sub, tsub_tsub_cancel_of_le he]
  have hcancel : ∀ (e : ℝ≥0) (c : ℝ≥0∞), 0 < e → (e : ℝ≥0∞)⁻¹ * (c * e) = c := fun e c he ↦ by
    rw [mul_comm c, ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using he.ne') ENNReal.coe_ne_top, one_mul]
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨c, hac, hc⟩ := exists_between ha
    filter_upwards [eventually_window hb (hf.eventually (lt_mem_nhds hc))] with e he
    refine hac.trans_le ?_
    calc c = (e : ℝ≥0∞)⁻¹ * ∫⁻ _ in Set.Ico (b - e) b, c ∂lebesgueNNReal := by
          rw [setLIntegral_const, hvol e he.2.1, hcancel e c he.1]
      _ ≤ _ := by
          exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ico fun s hs ↦ (he.2.2 s hs).le)
  · obtain ⟨c, hc, hca⟩ := exists_between ha
    filter_upwards [eventually_window hb (hf.eventually (gt_mem_nhds hc))] with e he
    refine lt_of_le_of_lt ?_ hca
    calc _ ≤ (e : ℝ≥0∞)⁻¹ * ∫⁻ _ in Set.Ico (b - e) b, c ∂lebesgueNNReal := by
          exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ico fun s hs ↦ (he.2.2 s hs).le)
      _ = c := by rw [setLIntegral_const, hvol e he.2.1, hcancel e c he.1]

/-- For a finite time `g`, the window `{s | s + T < g ≤ s + T + e}` is `[g - T - e, g - T)`. -/
private lemma window_eq (T e g : ℝ≥0) :
    {s : ℝ≥0 | ((s + T : ℝ≥0) : WithTop ℝ≥0) < (g : WithTop ℝ≥0) ∧ (g : WithTop ℝ≥0) ≤ ((s + T + e : ℝ≥0) : WithTop ℝ≥0)} =
      Set.Ico (g - T - e) (g - T) := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, WithTop.coe_lt_coe, WithTop.coe_le_coe]
  rw [lt_tsub_iff_right, tsub_le_iff_right, tsub_le_iff_right, and_comm, add_right_comm]

/-- Terminal averaging on path space: for a bounded jointly measurable field `F`, almost surely
continuous in time at `γ - T` on `{T < γ < ⊤}`, where `γ` is the last exit time from `K` before the
exit from `D`, the integral of `F s` over the event `{s + T < γ ≤ s + T + e}`, integrated in `s` and
divided by `e`, converges as `e → 0` to the integral of `F (γ - T)` over `{T < γ < ⊤}`. -/
theorem limit {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {D K : Set E}
    (hD : IsOpen D) (hK : IsClosed K) (P : Measure (ContinuousPath E)) [IsFiniteMeasure P] (T : ℝ≥0)
    (F : ℝ≥0 → ContinuousPath E → ℝ≥0∞) (hm : Measurable (Function.uncurry F)) {M : ℝ≥0}
    (hb : ∀ s ω, F s ω ≤ M)
    (hc : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < lastExitTime D K ω → lastExitTime D K ω < ⊤ →
      ContinuousAt (fun s ↦ F s ω) ((lastExitTime D K ω).untopD 0 - T)) :
    Tendsto (fun e : ℝ≥0 ↦ (e : ℝ≥0∞)⁻¹ * ∫⁻ s, ∫⁻ ω in {ω | (↑(s + T) : WithTop ℝ≥0) < lastExitTime D K ω ∧
        lastExitTime D K ω ≤ ↑(s + T + e)}, F s ω ∂P ∂lebesgueNNReal) (𝓝[>] 0)
      (𝓝 (∫⁻ ω in {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤},
        F ((lastExitTime D K ω).untopD 0 - T) ω ∂P)) := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hlast : Measurable (lastExitTime D K) := RandomEvaluation.last hD hK
  -- the joint window and the joint integrand
  let S : ℝ≥0 → Set (ℝ≥0 × ContinuousPath E) := fun e ↦
    {p | ((p.1 + T : ℝ≥0) : WithTop ℝ≥0) < lastExitTime D K p.2 ∧
      lastExitTime D K p.2 ≤ ((p.1 + T + e : ℝ≥0) : WithTop ℝ≥0)}
  have hS : ∀ e, MeasurableSet (S e) := fun e ↦
    (measurableSet_lt (measurable_fst.add_const T).withTop_coe (hlast.comp measurable_snd)).inter
      (measurableSet_le (hlast.comp measurable_snd) ((measurable_fst.add_const T).add_const e).withTop_coe)
  let G : ℝ≥0 → ℝ≥0 → ContinuousPath E → ℝ≥0∞ := fun e s ω ↦ (S e).indicator (Function.uncurry F) (s, ω)
  have hG : ∀ e, Measurable (Function.uncurry (G e)) := fun e ↦ hm.indicator (hS e)
  have hJ : ∀ e, Measurable fun ω ↦ ∫⁻ s, G e s ω ∂lebesgueNNReal := fun e ↦
    Measurable.lintegral_prod_left' (hG e)
  have hswap : ∀ e : ℝ≥0, (e : ℝ≥0∞)⁻¹ * ∫⁻ s, ∫⁻ ω in {ω | (↑(s + T) : WithTop ℝ≥0) < lastExitTime D K ω ∧
        lastExitTime D K ω ≤ ↑(s + T + e)}, F s ω ∂P ∂lebesgueNNReal =
      ∫⁻ ω, (e : ℝ≥0∞)⁻¹ * ∫⁻ s, G e s ω ∂lebesgueNNReal ∂P := fun e ↦ by
    rw [lintegral_const_mul _ (hJ e), ← lintegral_lintegral_swap (hG e).aemeasurable]
    congr 1
    refine lintegral_congr fun s ↦ ?_
    exact (lintegral_indicator (measurable_prodMk_left (hS e)) (F s)).symm
  -- the inner integral at a path with a finite last exit time, and with an infinite one
  have hfin : ∀ (e : ℝ≥0) (ω : ContinuousPath E) (g : ℝ≥0), lastExitTime D K ω = g →
      ∫⁻ s, G e s ω ∂lebesgueNNReal = ∫⁻ s in Set.Ico (g - T - e) (g - T), F s ω ∂lebesgueNNReal := by
    intro e ω g hg
    rw [← lintegral_indicator measurableSet_Ico, ← window_eq T e g, ← hg]
    rfl
  have htop : ∀ (e : ℝ≥0) (ω : ContinuousPath E), lastExitTime D K ω = ⊤ →
      ∫⁻ s, G e s ω ∂lebesgueNNReal = 0 := by
    intro e ω hω
    refine (lintegral_congr fun s ↦ ?_).trans lintegral_zero
    refine Set.indicator_of_notMem (fun h ↦ ?_) _
    have h2 : lastExitTime D K ω ≤ ((s + T + e : ℝ≥0) : WithTop ℝ≥0) := h.2
    rw [hω] at h2
    exact WithTop.coe_ne_top (top_le_iff.1 h2)
  have hA : MeasurableSet {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤} :=
    (measurableSet_lt measurable_const hlast).inter (measurableSet_lt hlast measurable_const)
  simp_rw [hswap]
  rw [← lintegral_indicator hA]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ (M : ℝ≥0∞))
    (Eventually.of_forall fun e ↦ (hJ e).const_mul _) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    refine Eventually.of_forall fun ω ↦ ?_
    have he0 : (e : ℝ≥0∞) ≠ 0 := by simpa using (Set.mem_Ioi.1 he).ne'
    induction hω : lastExitTime D K ω with
    | top => simp [htop e ω hω]
    | coe g =>
      rw [hfin e ω g hω]
      calc _ ≤ (e : ℝ≥0∞)⁻¹ * ∫⁻ _ in Set.Ico (g - T - e) (g - T), (M : ℝ≥0∞) ∂lebesgueNNReal := by
            exact mul_le_mul' le_rfl (lintegral_mono fun s ↦ hb s ω)
        _ ≤ (e : ℝ≥0∞)⁻¹ * (M * e) := by
            rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico, ← ENNReal.coe_sub]
            gcongr
            exact tsub_tsub_le
        _ = M := by
            rw [mul_comm (M : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel he0 ENNReal.coe_ne_top, one_mul]
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top P _)
  · filter_upwards [hc] with ω hω
    induction hg : lastExitTime D K ω with
    | top =>
      rw [Set.indicator_of_notMem (by simp [hg])]
      simp [htop _ ω hg]
    | coe g =>
      simp_rw [hfin _ ω g hg]
      by_cases hT : T < g
      · have hmem : ω ∈ {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤} := by
          change (T : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤
          rw [hg]
          exact ⟨WithTop.coe_lt_coe.2 hT, WithTop.coe_lt_top g⟩
        have hcont := hω hmem.1 hmem.2
        rw [Set.indicator_of_mem hmem]
        simp only [hg, WithTop.untopD_coe] at hcont ⊢
        exact tendsto_average (tsub_pos_of_lt hT) hcont
      · have hmem : ω ∉ {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤} := fun h ↦ by
          have h1 : (T : WithTop ℝ≥0) < lastExitTime D K ω := h.1
          rw [hg] at h1
          exact hT (WithTop.coe_lt_coe.1 h1)
        rw [Set.indicator_of_notMem hmem, tsub_eq_zero_of_le (not_lt.1 hT)]
        simp

end Kallenberg.Internal.PotentialTheory.WindowLimit
