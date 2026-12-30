/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Supplements
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Auxiliary results ([kallenberg2021], 5.12, 5.13)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.Series`. -/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology symmDiff

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The indicator of a measured set, viewed as an element of `L¹`. -/
noncomputable def MeasuredSets.indicatorLp [IsFiniteMeasure μ] (s : MeasuredSets μ) : Lp ℝ 1 μ :=
  indicatorConstLp 1 s.2 (measure_ne_top μ _) 1

@[simp] theorem MeasuredSets.coeFn_indicatorLp [IsFiniteMeasure μ] (s : MeasuredSets μ) :
    ⇑s.indicatorLp =ᵐ[μ] (s : Set Ω).indicator (fun _ ↦ (1 : ℝ)) :=
  indicatorConstLp_coeFn

/-- The `L¹` distance between indicators is the measure distance between the sets. -/
theorem MeasuredSets.dist_indicatorLp [IsFiniteMeasure μ] (s t : MeasuredSets μ) :
    dist s.indicatorLp t.indicatorLp = dist s t := by
  rw [dist_eq_norm, Lp.norm_def]
  have hmem : MemLp (((s : Set Ω) ∆ t).indicator (fun _ ↦ (1 : ℝ))) 1 μ :=
    memLp_indicator_const 1 (s.2.symmDiff t.2).nullMeasurableSet 1 (Or.inr (measure_ne_top μ _))
  have hsub : ∀ᵐ ω ∂μ, ‖(s.indicatorLp - t.indicatorLp : Lp ℝ 1 μ) ω‖ =
      ‖((s : Set Ω) ∆ t).indicator (fun _ ↦ (1 : ℝ)) ω‖ := by
    filter_upwards [Lp.coeFn_sub s.indicatorLp t.indicatorLp, s.coeFn_indicatorLp,
      t.coeFn_indicatorLp] with ω hsub hs ht
    rw [hsub, Pi.sub_apply, hs, ht]
    by_cases hωs : ω ∈ (s : Set Ω) <;> by_cases hωt : ω ∈ (t : Set Ω) <;>
      simp [Set.mem_symmDiff, hωs, hωt]
  rw [eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hmem.aestronglyMeasurable hsub,
    hmem.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, Real.rpow_one, inv_one]
  rw [ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ norm_nonneg _)]
  have habs : (fun ω ↦ ‖((s : Set Ω) ∆ t).indicator (fun _ ↦ (1 : ℝ)) ω‖) =
      ((s : Set Ω) ∆ t).indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases hω : ω ∈ (s : Set Ω) ∆ t <;> simp [hω]
  rw [habs]
  calc
    (∫ ω, ((s : Set Ω) ∆ t).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) =
        μ.real ((s : Set Ω) ∆ t) • (1 : ℝ) :=
      integral_indicator_const (1 : ℝ) (s.2.symmDiff t.2)
    _ = dist s t := by simp [MeasuredSets.dist_def]

/-- The measure algebra of a finite measure, with its symmetric-difference metric, is complete. -/
theorem MeasuredSets.completeSpace [IsFiniteMeasure μ] : CompleteSpace (MeasuredSets μ) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  let I : MeasuredSets μ → Lp ℝ 1 μ := fun s ↦ s.indicatorLp
  have hC : CauchySeq (fun n ↦ I (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    simpa only [I, MeasuredSets.dist_indicatorLp] using hN n hn m hm
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
  obtain ⟨φ, hφ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  have hcoe : ∀ n, (I (u n) : Ω → ℝ) =ᵐ[μ]
      (u n : Set Ω).indicator (fun _ ↦ (1 : ℝ)) := fun n ↦ MeasuredSets.coeFn_indicatorLp (u n)
  have h01z : ∀ᵐ ω ∂μ, z ω = 0 ∨ z ω = 1 := by
    filter_upwards [hae, ae_all_iff.mpr hcoe] with ω hlim hc
    have hlim' : Tendsto (fun n ↦ (u (φ n) : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω)
        atTop (𝓝 (z ω)) := by
      apply hlim.congr'
      exact Filter.Eventually.of_forall fun n ↦ hc (φ n)
    have hsub1 : Tendsto
        (fun n ↦ (u (φ n) : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω - 1) atTop
        (𝓝 (z ω - 1)) := hlim'.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))
    have hprod := hlim'.mul hsub1
    have hprod0 : Tendsto
        (fun n ↦ (u (φ n) : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω *
          ((u (φ n) : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω - 1)) atTop (𝓝 0) := by
      convert (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)) using 1
      funext n
      by_cases hω : ω ∈ (u (φ n) : Set Ω) <;> simp [hω]
    have hzprod : z ω * (z ω - 1) = 0 := tendsto_nhds_unique hprod hprod0
    rcases mul_eq_zero.mp hzprod with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  let w : Ω → ℝ := (Lp.aestronglyMeasurable z).mk z
  let B : MeasuredSets μ := ⟨{ω | w ω = 1},
    measurableSet_eq_fun (Lp.aestronglyMeasurable z).stronglyMeasurable_mk.measurable measurable_const⟩
  have hw : (z : Ω → ℝ) =ᵐ[μ] w := (Lp.aestronglyMeasurable z).ae_eq_mk
  have h01w : ∀ᵐ ω ∂μ, w ω = 0 ∨ w ω = 1 := by
    filter_upwards [hw, h01z] with ω hω h01
    rwa [← hω]
  have hwB : w =ᵐ[μ] (B : Set Ω).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [h01w] with ω hω
    rcases hω with h | h
    · have hn : ω ∉ (B : Set Ω) := by
        intro hm
        have hm' : w ω = 1 := hm
        rw [h] at hm'
        norm_num at hm'
      simp [h, Set.indicator_of_notMem hn]
    · have hm : ω ∈ (B : Set Ω) := h
      simp [h, Set.indicator_of_mem hm]
  have hIz : I B = z := by
    apply Lp.ext
    exact (MeasuredSets.coeFn_indicatorLp B).trans (hw.trans hwB).symm
  refine ⟨B, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  have hz' := tendsto_iff_dist_tendsto_zero.1 hz
  rw [← hIz] at hz'
  simpa only [I, MeasuredSets.dist_indicatorLp] using hz'

end MeasureTheory

namespace Kallenberg.Internal.LimitTheorems

/-- Under convergence in probability, `Lᵖ` convergence to a measurable limit is equivalent to
integrability of the limit together with convergence of the extended `Lᵖ` norms. -/
theorem tendsto_eLpNorm_sub_iff_norm_convergence_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} {η : Ω → ℝ} {q : ℝ≥0∞} (hq : 0 < q) (hq_top : q ≠ ∞)
    (hξ : ∀ n, Measurable (ξ n)) (_hη : Measurable η)
    (hLp : ∀ n, MemLp (ξ n) q P) (hprob : TendstoInMeasure P ξ atTop η) :
    Tendsto (fun n ↦ eLpNorm (ξ n - η) q P) atTop (𝓝 0) ↔
      MemLp η q P ∧ Tendsto (fun n ↦ eLpNorm (ξ n) q P) atTop (𝓝 (eLpNorm η q P)) := by
  constructor
  · intro hdiff
    have hev : ∀ᶠ n in atTop, eLpNorm (ξ n - η) q P ≤ 1 :=
      ((tendsto_order.1 hdiff).2 1 zero_lt_one).mono fun n hn ↦ hn.le
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    let C : ℝ≥0∞ := ENNReal.LpAddConst q * (1 + 1)
    have hC : C < ∞ := ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top q) (by simp)
    have hbound : ∀ᶠ n in atTop, eLpNorm (ξ n - ξ N) q P ≤ C := by
      refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      calc
        eLpNorm (ξ n - ξ N) q P = eLpNorm ((ξ n - η) - (ξ N - η)) q P := by
          congr 1
          funext ω
          simp
        _ ≤ ENNReal.LpAddConst q * (eLpNorm (ξ n - η) q P + eLpNorm (ξ N - η) q P) :=
          eLpNorm_sub_le' q
        _ ≤ C := by
          dsimp [C]
          gcongr
          exacts [hN n hn, hN N le_rfl]
    have hprobN : TendstoInMeasure P (fun n ↦ ξ n - ξ N) atTop (η - ξ N) := by
      rw [tendstoInMeasure_iff_norm] at hprob ⊢
      simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using hprob
    have hsub : MemLp (η - ξ N) q P := by
      exact (eLpNorm_le_of_tendstoInMeasure hbound hprobN
        (fun n ↦ ((hξ n).sub (hξ N)).aestronglyMeasurable)).trans_lt hC
    have hηLp : MemLp η q P := by
      have h := hsub.add (hLp N)
      convert h using 1
      funext ω
      simp
    refine ⟨hηLp, tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
    obtain ⟨ms, hms, hae⟩ := (hprob.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have h := (MeasureTheory.tendsto_eLpNorm_sub_iff_tendsto_eLpNorm hq hq_top hηLp
      (fun n ↦ hLp (ns (ms n))) hae).1
    simpa only [Function.comp_apply] using h (hdiff.comp (hns.comp hms.tendsto_atTop))
  · rintro ⟨hηLp, hnorm⟩
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ms, hms, hae⟩ := (hprob.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have h := (MeasureTheory.tendsto_eLpNorm_sub_iff_tendsto_eLpNorm hq hq_top hηLp
      (fun n ↦ hLp (ns (ms n))) hae).2
    simpa only [Function.comp_apply] using h (hnorm.comp (hns.comp hms.tendsto_atTop))

/-- A convergent sequence of finite extended nonnegative reals has a finite uniform upper bound. -/
theorem exists_nnreal_bound_of_tendsto {a : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (ha : ∀ n, a n < ∞) (hb : b < ∞) (h : Tendsto a atTop (𝓝 b)) :
    ∃ C : ℝ≥0, ∀ n, a n ≤ C := by
  have hev : ∀ᶠ n in atTop, a n < b + 1 :=
    (tendsto_order.1 h).2 (b + 1) (ENNReal.lt_add_right hb.ne one_ne_zero)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let A : ℝ≥0∞ := (∑ n ∈ Finset.range N, a n) + (b + 1)
  have hA : A < ∞ := by
    apply ENNReal.add_lt_top.2
    exact ⟨ENNReal.sum_lt_top.2 fun n _ ↦ ha n, ENNReal.add_lt_top.2 ⟨hb, by simp⟩⟩
  refine ⟨A.toNNReal, fun n ↦ ?_⟩
  suffices a n ≤ A from this.trans_eq (ENNReal.coe_toNNReal hA.ne).symm
  by_cases hn : n < N
  · calc
      a n ≤ ∑ i ∈ Finset.range N, a i :=
        Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_range.2 hn)
      _ ≤ A := le_add_right le_rfl
  · exact (hN n (le_of_not_gt hn)).le.trans (le_add_left le_rfl)

/-- Convergence in probability is preserved by taking absolute values raised to a fixed positive
real power. -/
theorem tendstoInMeasure_abs_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} {η : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hξ : ∀ n, Measurable (ξ n)) (hprob : TendstoInMeasure P ξ atTop η) :
    TendstoInMeasure P (fun n ω ↦ |ξ n ω| ^ p) atTop (fun ω ↦ |η ω| ^ p) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ by
    simpa only [Real.norm_eq_abs] using ((hξ n).norm.pow_const p).aestronglyMeasurable)]
  intro ns hns
  obtain ⟨ms, hms, hae⟩ := (hprob.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [hae] with ω hω
  simpa only [Function.comp_apply, Real.norm_eq_abs] using hω.norm.rpow_const (Or.inr hp.le)

/-- The `L¹` norm of an absolute real power is the corresponding power of the original `Lᵖ`
norm. -/
theorem eLpNorm_abs_rpow_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : AEStronglyMeasurable f P) :
    eLpNorm (fun ω ↦ |f ω| ^ p) 1 P = eLpNorm f (ENNReal.ofReal p) P ^ p := by
  simpa only [Real.norm_eq_abs, one_mul] using eLpNorm_norm_rpow f (p := 1) hf hp

/-- For real random variables converging in probability, `Lᵖ` convergence is equivalent to uniform
integrability of their absolute `p`-th powers. -/
theorem tendsto_eLpNorm_sub_iff_uniformIntegrable_abs_rpow_aux
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} {η : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hξ : ∀ n, Measurable (ξ n)) (hη : Measurable η)
    (hLp : ∀ n, MemLp (ξ n) (ENNReal.ofReal p) P)
    (hprob : TendstoInMeasure P ξ atTop η) :
    Tendsto (fun n ↦ eLpNorm (ξ n - η) (ENNReal.ofReal p) P) atTop (𝓝 0) ↔
      UniformIntegrable (fun n ω ↦ |ξ n ω| ^ p) 1 P := by
  have hpq : 0 < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp
  have hprobU := tendstoInMeasure_abs_rpow hp hξ hprob
  have hLpU (n : ℕ) : MemLp (fun ω ↦ |ξ n ω| ^ p) 1 P := by
    simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
      (hLp n).norm_rpow hpq.ne' ENNReal.ofReal_ne_top
  have hUnorm (n : ℕ) :
      eLpNorm (fun ω ↦ |ξ n ω| ^ p) 1 P = eLpNorm (ξ n) (ENNReal.ofReal p) P ^ p :=
    eLpNorm_abs_rpow_one hp (hξ n).aestronglyMeasurable
  have hVnorm :
      eLpNorm (fun ω ↦ |η ω| ^ p) 1 P = eLpNorm η (ENNReal.ofReal p) P ^ p :=
    eLpNorm_abs_rpow_one hp hη.aestronglyMeasurable
  constructor
  · intro hdiff
    have h := (tendsto_eLpNorm_sub_iff_norm_convergence_of_tendstoInMeasure hpq
      ENNReal.ofReal_ne_top hξ hη hLp hprob).1 hdiff
    obtain ⟨hηLp, hnorm⟩ := h
    have hv : MemLp (fun ω ↦ |η ω| ^ p) 1 P := by
      simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
        hηLp.norm_rpow hpq.ne' ENNReal.ofReal_ne_top
    have hnormU : Tendsto (fun n ↦ eLpNorm (fun ω ↦ |ξ n ω| ^ p) 1 P) atTop
        (𝓝 (eLpNorm (fun ω ↦ |η ω| ^ p) 1 P)) := by
      simp_rw [hUnorm, hVnorm]
      exact (tendsto_rpow_iff_tendsto hp).2 hnorm
    have hdiffU : Tendsto
        (fun n ↦ eLpNorm ((fun ω ↦ |ξ n ω| ^ p) - (fun ω ↦ |η ω| ^ p)) 1 P)
        atTop (𝓝 0) :=
      (tendsto_eLpNorm_sub_iff_norm_convergence_of_tendstoInMeasure zero_lt_one
        ENNReal.one_ne_top (fun n ↦ by fun_prop) (by fun_prop) hLpU hprobU).2 ⟨hv, hnormU⟩
    have hunif : UnifIntegrable (fun n ω ↦ |ξ n ω| ^ p) 1 P :=
      ((tendstoInMeasure_iff_tendsto_Lp_finite le_rfl ENNReal.one_ne_top hLpU hv).2
        hdiffU).2
    obtain ⟨C, hC⟩ := exists_nnreal_bound_of_tendsto
      (fun n ↦ (hLpU n).eLpNorm_lt_top) hv.eLpNorm_lt_top hnormU
    exact ⟨hunif, ⟨C, hC⟩⟩
  · intro hUI
    have hv : MemLp (fun ω ↦ |η ω| ^ p) 1 P := hUI.memLp_of_tendstoInMeasure hprobU
    have hdiffU : Tendsto
        (fun n ↦ eLpNorm ((fun ω ↦ |ξ n ω| ^ p) - (fun ω ↦ |η ω| ^ p)) 1 P)
        atTop (𝓝 0) :=
      (tendstoInMeasure_iff_tendsto_Lp_finite le_rfl ENNReal.one_ne_top hLpU hv).1
        ⟨hprobU, hUI.unifIntegrable⟩
    have hnormU := (tendsto_eLpNorm_sub_iff_norm_convergence_of_tendstoInMeasure zero_lt_one
      ENNReal.one_ne_top (fun n ↦ by fun_prop) (by fun_prop) hLpU hprobU).1 hdiffU |>.2
    have hηLp : MemLp η (ENNReal.ofReal p) P := by
      apply (memLp_norm_rpow_iff (p := ENNReal.ofReal p) (q := ENNReal.ofReal p)
        hη.aestronglyMeasurable hpq.ne' ENNReal.ofReal_ne_top).1
      simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs,
        ENNReal.div_self hpq.ne' ENNReal.ofReal_ne_top] using hv
    refine (tendsto_eLpNorm_sub_iff_norm_convergence_of_tendstoInMeasure hpq
      ENNReal.ofReal_ne_top hξ hη hLp hprob).2 ⟨hηLp, ?_⟩
    have hnorm : Tendsto (fun n ↦ eLpNorm (ξ n) (ENNReal.ofReal p) P ^ p) atTop
        (𝓝 (eLpNorm η (ENNReal.ofReal p) P ^ p)) := by
      simpa only [hUnorm, hVnorm] using hnormU
    exact (tendsto_rpow_iff_tendsto hp).1 hnorm

/-- A bounded sequence in a Hilbert space has a subsequence whose inner products converge against
vector. -/
theorem exists_strictMono_tendsto_inner_of_bounded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (x : ℕ → E) {C : ℝ} (hC : ∀ n, ‖x n‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : E,
      ∀ z : E, Tendsto (fun n ↦ inner ℝ (x (φ n)) z) atTop (𝓝 (inner ℝ y z)) := by
  let K : Submodule ℝ E := (Submodule.span ℝ (Set.range x)).topologicalClosure
  let _ : CompleteSpace K := IsClosed.completeSpace_coe (hs := isClosed_closure)
  let _ : TopologicalSpace.SeparableSpace K := by
    apply IsSeparable.separableSpace
    exact (Set.countable_range x).isSeparable.span.closure
  let xs : ℕ → K := fun n ↦ ⟨x n, subset_closure (Submodule.subset_span (Set.mem_range_self n))⟩
  let u : ℕ → WeakDual ℝ K := fun n ↦
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ K (xs n))
  have hu (n : ℕ) : u n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ K) C := by
    change (InnerProductSpace.toDual ℝ K (xs n)) ∈ Metric.closedBall 0 C
    rw [Metric.mem_closedBall, dist_zero_right, (InnerProductSpace.toDual ℝ K).norm_map]
    change ‖x n‖ ≤ C
    exact hC n
  obtain ⟨a, -, φ, hφ, ha⟩ :=
    (WeakDual.isSeqCompact_closedBall (E := K) ℝ 0 C) hu
  let yK : K := (InnerProductSpace.toDual ℝ K).symm a.toStrongDual
  refine ⟨φ, hφ, (yK : E), fun z ↦ ?_⟩
  let zK : K := K.orthogonalProjectionOnto z
  have he := (WeakDual.eval_continuous zK).continuousAt.tendsto.comp ha
  have he' : Tendsto (fun n ↦ inner ℝ (xs (φ n)) zK) atTop (𝓝 (inner ℝ yK zK)) := by
    simpa only [Function.comp_def, u, StrongDual.toWeakDual_apply,
      InnerProductSpace.toDual_apply_apply, yK, InnerProductSpace.toDual_symm_apply,
      WeakDual.toStrongDual_apply] using he
  simpa only [xs, zK, yK, K.inner_orthogonalProjectionOnto_eq_of_mem_left] using he' 

/-- Diagonal extraction for properties that are preserved by subsequences and eventual equality. -/
theorem exists_strictMono_diagonal_subsequence
    (Q : ℕ → (ℕ → ℕ) → Prop)
    (hcomp : ∀ k χ ψ, Tendsto ψ atTop atTop → Q k χ → Q k (χ ∘ ψ))
    (hevent : ∀ k χ ψ, χ =ᶠ[atTop] ψ → Q k χ → Q k ψ)
    (hextract : ∀ k χ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Q k (χ ∘ φ)) :
    ∃ δ : ℕ → ℕ, StrictMono δ ∧ ∀ k, Q k δ := by
  choose φ hφ hQ using hextract
  let χ : ℕ → (ℕ → ℕ) := Nat.rec id fun k χk ↦ χk ∘ φ k χk
  have hχsucc (k : ℕ) : χ (k + 1) = χ k ∘ φ k (χ k) := rfl
  have hχ (k : ℕ) : StrictMono (χ k) := by
    induction k with
    | zero => exact strictMono_id
    | succ k ih => exact ih.comp (hφ k (χ k))
  have hstage (k : ℕ) : Q k (χ (k + 1)) := hQ k (χ k)
  have hdecomp (k d : ℕ) : ∃ θ : ℕ → ℕ, StrictMono θ ∧ χ (k + d) = χ k ∘ θ := by
    induction d with
    | zero => exact ⟨id, strictMono_id, by simp⟩
    | succ d ih =>
      obtain ⟨θ, hθ, heq⟩ := ih
      refine ⟨θ ∘ φ (k + d) (χ (k + d)), hθ.comp (hφ _ _), ?_⟩
      rw [Nat.add_succ, hχsucc, heq, Function.comp_assoc]
  let δ : ℕ → ℕ := fun n ↦ χ (n + 1) n
  have hδ : StrictMono δ := by
    apply strictMono_nat_of_lt_succ
    intro n
    calc
      δ n = χ (n + 1) n := rfl
      _ < χ (n + 1) (n + 1) := hχ (n + 1) (Nat.lt_succ_self n)
      _ ≤ χ (n + 1) (φ (n + 1) (χ (n + 1)) (n + 1)) :=
        (hχ (n + 1)).monotone (hφ _ _).le_apply
      _ = δ (n + 1) := by
        change χ (n + 1) (φ (n + 1) (χ (n + 1)) (n + 1)) = χ (n + 2) (n + 1)
        exact (congrFun (hχsucc (n + 1)) (n + 1)).symm
  refine ⟨δ, hδ, fun k ↦ ?_⟩
  let D (n : ℕ) := Classical.choose (hdecomp (k + 1) (n - k))
  let ρ : ℕ → ℕ := fun n ↦ if k ≤ n then D n n else 0
  have hρcomp (n : ℕ) (hn : k ≤ n) : χ (n + 1) = χ (k + 1) ∘ D n := by
    have heq := (Classical.choose_spec (hdecomp (k + 1) (n - k))).2
    have harith : k + 1 + (n - k) = n + 1 := by omega
    simpa only [D, harith] using heq
  have hρmono (n : ℕ) : StrictMono (D n) :=
    (Classical.choose_spec (hdecomp (k + 1) (n - k))).1
  have hρval (n : ℕ) (hn : k ≤ n) : D n n = ρ n := by simp [ρ, hn]
  have hρ : Tendsto ρ atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨max k b, fun n hn ↦ ?_⟩
    have hkn : k ≤ n := (le_max_left k b).trans hn
    exact ((le_max_right k b).trans hn).trans (hρval n hkn ▸ (hρmono n).le_apply)
  have hfinal : Q k (χ (k + 1) ∘ ρ) := hcomp k _ _ hρ (hstage k)
  apply hevent k (χ (k + 1) ∘ ρ) δ _ hfinal
  refine eventually_atTop.2 ⟨k, fun n hn ↦ ?_⟩
  change χ (k + 1) (ρ n) = χ (n + 1) n
  rw [← hρval n hn]
  exact (congrFun (hρcomp n hn) n).symm

/-- Truncate a real function to the set where its absolute value is at most `k`. -/
noncomputable def truncation (k : ℕ) {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) : Ω → ℝ :=
  {ω | |f ω| ≤ (k : ℝ)}.indicator f

@[local fun_prop] theorem measurable_truncation {Ω : Type*} [MeasurableSpace Ω]
    (k : ℕ) {f : Ω → ℝ} (hf : Measurable f) : Measurable (truncation k f) := by
  exact hf.indicator (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const)

/-- Truncations of measurable real functions are bounded in `L²` on probability spaces. -/
theorem memLp_truncation_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (k : ℕ) {f : Ω → ℝ} (hf : Measurable f) :
    MemLp (truncation k f) 2 P := by
  apply MemLp.of_bound (measurable_truncation k hf).aestronglyMeasurable (k : ℝ)
  filter_upwards with ω
  simp only [truncation, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with h
  · simpa only [Real.norm_eq_abs] using h
  · simp

/-- The norm of an `L²` truncation is bounded by its cutoff. -/
theorem norm_toLp_truncation_two_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (k : ℕ) {f : Ω → ℝ} (hf : Measurable f) :
    ‖(memLp_truncation_two (P := P) k hf).toLp (truncation k f)‖ ≤ (k : ℝ) := by
  have hm := measurable_truncation k hf
  have hb : eLpNorm (truncation k f) 2 P ≤ ENNReal.ofReal (k : ℝ) := by
    have hb0 := eLpNorm_le_of_ae_bound (μ := P) (p := 2) hm.aestronglyMeasurable
      (show ∀ᵐ ω ∂P, ‖truncation k f ω‖ ≤ (k : ℝ) by
        filter_upwards with ω
        simp only [truncation, Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs with h
        · simpa only [Real.norm_eq_abs] using h
        · simp)
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using hb0
  rw [Lp.norm_toLp]
  have h := (ENNReal.toReal_le_toReal (memLp_truncation_two (P := P) k hf).eLpNorm_ne_top
    ENNReal.ofReal_ne_top).2 hb
  simpa only [ENNReal.toReal_ofReal (Nat.cast_nonneg k)] using h

/-- Inner products against `toLp` representatives reduce to pointwise integrals. -/
theorem inner_toLp_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) (y : Lp ℝ 2 P) :
    inner ℝ (hf.toLp f) y = ∫ ω, f ω * y ω ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf] with ω hω
  simp only [hω, RCLike.inner_apply, starRingEnd_apply, star_id_of_comm, mul_comm]

/-- Inner products with `toLp` on the right reduce to pointwise integrals. -/
theorem inner_toLp_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} (hg : MemLp g 2 P) (y : Lp ℝ 2 P) :
    inner ℝ y (hg.toLp g) = ∫ ω, y ω * g ω ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hg] with ω hω
  simp only [hω, RCLike.inner_apply, starRingEnd_apply, star_id_of_comm, mul_comm]

/-- A measurable sequence has a diagonal subsequence along which every bounded truncation has a
weak `L²` limit. -/
theorem exists_diagonal_truncated_weak_l2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℕ → Lp ℝ 2 P,
      ∀ k (g : Ω → ℝ), MemLp g ∞ P →
        Tendsto (fun n ↦ ∫ ω, truncation k (ξ (φ n)) ω * g ω ∂P) atTop
          (𝓝 (∫ ω, y k ω * g ω ∂P)) := by
  let Q : ℕ → (ℕ → ℕ) → Prop := fun k χ ↦ ∃ y : Lp ℝ 2 P,
    ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun n ↦ ∫ ω, truncation k (ξ (χ n)) ω * g ω ∂P) atTop
        (𝓝 (∫ ω, y ω * g ω ∂P))
  have hcomp : ∀ k χ ψ, Tendsto ψ atTop atTop → Q k χ → Q k (χ ∘ ψ) := by
    rintro k χ ψ hψ ⟨y, hy⟩
    exact ⟨y, fun g hg ↦ by simpa only [Function.comp_def] using (hy g hg).comp hψ⟩
  have hevent : ∀ k χ ψ, χ =ᶠ[atTop] ψ → Q k χ → Q k ψ := by
    rintro k χ ψ hχ ⟨y, hy⟩
    refine ⟨y, fun g hg ↦ (hy g hg).congr' ?_⟩
    filter_upwards [hχ] with n hn
    simp only [hn]
  have hextract : ∀ k χ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Q k (χ ∘ φ) := by
    intro k χ
    obtain ⟨φ, hφ, y, hy⟩ := exists_strictMono_tendsto_inner_of_bounded
      (fun n ↦ (memLp_truncation_two (P := P) k (hξ (χ n))).toLp (truncation k (ξ (χ n))))
      (C := (k : ℝ)) (fun n ↦ norm_toLp_truncation_two_le (P := P) k (hξ (χ n)))
    refine ⟨φ, hφ, y, fun g hg ↦ ?_⟩
    have hg2 : MemLp g 2 P := hg.mono_exponent (by simp)
    have hlim := hy (hg2.toLp g)
    simp only [inner_toLp_right] at hlim
    apply hlim.congr'
    exact Eventually.of_forall fun n ↦ by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp
        (memLp_truncation_two (P := P) k (hξ (χ (φ n))))] with ω hω
      simp only [hω, Function.comp_apply]
  obtain ⟨φ, hφ, hQ⟩ := exists_strictMono_diagonal_subsequence Q hcomp hevent hextract
  choose y hy using hQ
  exact ⟨φ, hφ, y, hy⟩

/-- The real-valued `L¹` norm is the integral of the absolute value. -/
theorem toReal_eLpNorm_one_eq_integral_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 1 P) :
    (eLpNorm f 1 P).toReal = ∫ ω, |f ω| ∂P := by
  rw [hf.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, Real.rpow_one, inv_one]
  rw [ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ norm_nonneg (f ω))]
  simp only [Real.norm_eq_abs]

/-- The difference of two set integrals is controlled by the integral over the symmetric difference.
-/
theorem abs_setIntegral_sub_setIntegral_le_symmDiff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ) {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    |(∫ ω in s, f ω ∂μ) - (∫ ω in t, f ω ∂μ)| ≤ ∫ ω in s ∆ t, |f ω| ∂μ := by
  rw [← integral_indicator hs, ← integral_indicator ht,
    ← integral_sub (hf.indicator hs) (hf.indicator ht)]
  calc
    |∫ ω, s.indicator f ω - t.indicator f ω ∂μ| ≤
        ∫ ω, |s.indicator f ω - t.indicator f ω| ∂μ := abs_integral_le_integral_abs
    _ = ∫ ω, (s ∆ t).indicator (fun ω ↦ |f ω|) ω ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      by_cases hωs : ω ∈ s <;> by_cases hωt : ω ∈ t <;>
        simp [Set.mem_symmDiff, hωs, hωt]
    _ = ∫ ω in s ∆ t, |f ω| ∂μ := integral_indicator (hs.symmDiff ht)

/-- Set integrals of a fixed integrable function are continuous on the measure algebra. -/
theorem continuous_setIntegral_measuredSets {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) :
    Continuous (fun s : MeasuredSets μ ↦ ∫ ω in (s : Set Ω), f ω ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro A
  let t : MeasuredSets μ → MeasuredSets μ := fun B ↦
    ⟨(B : Set Ω) ∆ A, B.2.symmDiff A.2⟩
  have ht : Isometry t := by
    intro B C
    rw [MeasuredSets.edist_def, MeasuredSets.edist_def]
    apply congrArg μ
    ext ω
    change ω ∈ (((B : Set Ω) ∆ A) ∆ ((C : Set Ω) ∆ A)) ↔ ω ∈ ((B : Set Ω) ∆ C)
    simp only [Set.mem_symmDiff, SetLike.mem_coe]
    tauto
  have hm : Tendsto (fun B : MeasuredSets μ ↦ μ ((B : Set Ω) ∆ A)) (𝓝 A) (𝓝 0) := by
    have hcont : Tendsto (fun B : MeasuredSets μ ↦ μ ((B : Set Ω) ∆ A)) (𝓝 A)
        (𝓝 (μ ((A : Set Ω) ∆ A))) :=
      (MeasuredSets.continuous_measure.comp ht.continuous).continuousAt
    simpa using hcont
  have hInt : Tendsto (fun B : MeasuredSets μ ↦ ∫ ω in (B : Set Ω) ∆ A, ‖f ω‖ ∂μ)
      (𝓝 A) (𝓝 0) := by
    apply hf.norm.tendsto_setIntegral_nhds_zero
    simpa only [Function.comp_def] using hm
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero (fun B ↦ dist_nonneg) _ hInt
  intro B
  change |(∫ ω in (B : Set Ω), f ω ∂μ) - (∫ ω in (A : Set Ω), f ω ∂μ)| ≤
    ∫ ω in (B : Set Ω) ∆ A, |f ω| ∂μ
  exact abs_setIntegral_sub_setIntegral_le_symmDiff hf B.2 A.2

/-- For a weakly `L¹`-convergent sequence, the integrals of the differences from the limit over
small sets are uniformly small along a tail. The proof applies the Baire category theorem in the
complete metric space of measurable sets equipped with the symmetric-difference metric. -/
theorem exists_tail_integral_abs_restrict_of_weak_l1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {y : Ω → ℝ}
    (hξ : ∀ n, Measurable (f n)) (hη : Measurable y)
    (hf : ∀ n, Integrable (f n) P) (hy : Integrable y P)
    (hweak : ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun n ↦ ∫ ω, f n ω * g ω ∂P) atTop (𝓝 (∫ ω, y ω * g ω ∂P)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ B : Set Ω, MeasurableSet B → P.real B < δ →
      (∫ ω in B, |f n ω - y ω| ∂P) ≤ ε := by
  let _ : CompleteSpace (MeasuredSets P) := MeasuredSets.completeSpace
  let _ : Nonempty (MeasuredSets P) := ⟨⟨∅, MeasurableSet.empty⟩⟩
  have hlim (A : MeasuredSets P) :
      Tendsto (fun n ↦ ∫ ω in (A : Set Ω), f n ω - y ω ∂P) atTop (𝓝 0) := by
    let g : Ω → ℝ := (A : Set Ω).indicator (fun _ ↦ 1)
    have hg : MemLp g ∞ P := memLp_indicator_const ∞ A.2.nullMeasurableSet 1
      (Or.inr (measure_ne_top P _))
    have hmul (h : Ω → ℝ) : (∫ ω, h ω * g ω ∂P) = ∫ ω in (A : Set Ω), h ω ∂P := by
      calc
        (∫ ω, h ω * g ω ∂P) = ∫ ω, (A : Set Ω).indicator h ω ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          by_cases hω : ω ∈ (A : Set Ω) <;> simp [g, hω]
        _ = ∫ ω in (A : Set Ω), h ω ∂P := integral_indicator A.2
    have heq (n : ℕ) : (∫ ω in (A : Set Ω), f n ω - y ω ∂P) =
        (∫ ω, f n ω * g ω ∂P) - ∫ ω, y ω * g ω ∂P := by
      rw [integral_sub (hf n).integrableOn hy.integrableOn, ← hmul, ← hmul]
    have hw := (hweak g hg).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ∫ ω, y ω * g ω ∂P) atTop
        (𝓝 (∫ ω, y ω * g ω ∂P)))
    have hseq : (fun n ↦ (∫ ω, f n ω * g ω ∂P) - ∫ ω, y ω * g ω ∂P) =
        (fun n ↦ ∫ ω in (A : Set Ω), f n ω - y ω ∂P) := funext fun n ↦ (heq n).symm
    rw [hseq, hmul y] at hw
    simpa only [sub_self] using hw
  let E : ℕ → Set (MeasuredSets P) := fun M ↦
    {A | ∀ n, M ≤ n → |∫ ω in (A : Set Ω), f n ω - y ω ∂P| ≤ ε / 4}
  have hclosed (M : ℕ) : IsClosed (E M) := by
    have hcont (n : ℕ) : Continuous (fun A : MeasuredSets P ↦
        |∫ ω in (A : Set Ω), f n ω - y ω ∂P|) :=
      continuous_abs.comp (continuous_setIntegral_measuredSets ((hf n).sub hy))
    rw [show E M = ⋂ n, ⋂ (_ : M ≤ n),
      {A : MeasuredSets P | |∫ ω in (A : Set Ω), f n ω - y ω ∂P| ≤ ε / 4}
      from by ext A; simp [E]]
    exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ isClosed_le (hcont n) continuous_const
  have hUnion : (⋃ M, E M) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro A
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hlim A) (ε / 4) (by positivity)
    apply Set.mem_iUnion.2
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa only [Real.dist_eq, sub_zero] using (hN n hn).le
  obtain ⟨M, A, hA⟩ := nonempty_interior_of_iUnion_of_closed hclosed hUnion
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior A hA
  have hSigned (n : ℕ) (hn : M ≤ n) (B : Set Ω) (hB : MeasurableSet B)
      (hsmall : P.real B < δ) :
      |∫ ω in B, f n ω - y ω ∂P| ≤ 2 * (ε / 4) := by
    let U : MeasuredSets P := ⟨(A : Set Ω) ∪ B, A.2.union hB⟩
    let V : MeasuredSets P := ⟨(A : Set Ω) \ B, A.2.diff hB⟩
    have hsetU : (U : Set Ω) ∆ A = B \ A := by
      ext ω
      change ω ∈ (((A : Set Ω) ∪ B) ∆ A) ↔ ω ∈ B \ A
      simp only [Set.mem_symmDiff, SetLike.mem_coe, Set.mem_union, Set.mem_sdiff]
      tauto
    have hsetV : (V : Set Ω) ∆ A = (A : Set Ω) ∩ B := by
      ext ω
      change ω ∈ (((A : Set Ω) \ B) ∆ A) ↔ ω ∈ (A : Set Ω) ∩ B
      simp only [Set.mem_symmDiff, SetLike.mem_coe, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    have hUd : dist U A < δ := by
      rw [MeasuredSets.dist_def, hsetU]
      exact (measureReal_mono sdiff_subset).trans_lt hsmall
    have hVd : dist V A < δ := by
      rw [MeasuredSets.dist_def, hsetV]
      exact (measureReal_mono inter_subset_right).trans_lt hsmall
    have hU := interior_subset (hball hUd) n hn
    have hV := interior_subset (hball hVd) n hn
    have hsub : (V : Set Ω) ⊆ U := by
      intro ω hω
      exact Or.inl hω.1
    have heq : (∫ ω in (U : Set Ω), f n ω - y ω ∂P) -
        (∫ ω in (V : Set Ω), f n ω - y ω ∂P) = ∫ ω in B, f n ω - y ω ∂P := by
      calc
        (∫ ω in (U : Set Ω), f n ω - y ω ∂P) - (∫ ω in (V : Set Ω), f n ω - y ω ∂P) =
            ∫ ω in (U : Set Ω) \ V, f n ω - y ω ∂P :=
          (setIntegral_sdiff V.2 ((hf n).sub hy).integrableOn hsub).symm
        _ = ∫ ω in B, f n ω - y ω ∂P := by
          have hUV : (U : Set Ω) \ V = B := by
            ext ω
            change ω ∈ ((((A : Set Ω) ∪ B) \ ((A : Set Ω) \ B))) ↔ ω ∈ B
            simp only [SetLike.mem_coe, Set.mem_union, Set.mem_sdiff]
            tauto
          rw [hUV]
    rw [← heq]
    have htriangle : |(∫ ω in (U : Set Ω), f n ω - y ω ∂P) -
        (∫ ω in (V : Set Ω), f n ω - y ω ∂P)| ≤
        |∫ ω in (U : Set Ω), f n ω - y ω ∂P| +
          |∫ ω in (V : Set Ω), f n ω - y ω ∂P| := by
      have h := abs_add_le (∫ ω in (U : Set Ω), f n ω - y ω ∂P)
        (-(∫ ω in (V : Set Ω), f n ω - y ω ∂P))
      simpa only [sub_eq_add_neg, abs_neg] using h
    exact htriangle.trans ((add_le_add hU hV).trans_eq (by ring))
  have hAbs (n : ℕ) (hn : M ≤ n) (B : Set Ω) (hB : MeasurableSet B)
      (hsmall : P.real B < δ) : (∫ ω in B, |f n ω - y ω| ∂P) ≤ 4 * (ε / 4) := by
    let Bp : Set Ω := B ∩ {ω | 0 ≤ f n ω - y ω}
    let Bm : Set Ω := B ∩ {ω | f n ω - y ω < 0}
    have hBp : MeasurableSet Bp := hB.inter
      (measurableSet_le measurable_const ((hξ n).sub hη))
    have hBm : MeasurableSet Bm := hB.inter
      (measurableSet_lt ((hξ n).sub hη) measurable_const)
    have hBps : P.real Bp < δ := (measureReal_mono inter_subset_left).trans_lt hsmall
    have hBms : P.real Bm < δ := (measureReal_mono inter_subset_left).trans_lt hsmall
    have hp := hSigned n hn Bp hBp hBps
    have hm := hSigned n hn Bm hBm hBms
    have hdisj : Disjoint Bp Bm := by
      rw [Set.disjoint_left]
      intro ω hωp hωm
      have hp' : 0 ≤ f n ω - y ω := hωp.2
      have hm' : f n ω - y ω < 0 := hωm.2
      exact (not_lt_of_ge hp') hm'
    have hunion : Bp ∪ Bm = B := by
      ext ω
      simp only [Bp, Bm, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hω
        rcases hω with hω | hω <;> exact hω.1
      · intro hBω
        by_cases hω : 0 ≤ f n ω - y ω
        · exact Or.inl ⟨hBω, hω⟩
        · exact Or.inr ⟨hBω, lt_of_not_ge hω⟩
    calc
      (∫ ω in B, |f n ω - y ω| ∂P) =
          (∫ ω in Bp, |f n ω - y ω| ∂P) + ∫ ω in Bm, |f n ω - y ω| ∂P := by
        rw [← hunion]
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using
          (setIntegral_union hdisj hBm ((hf n).sub hy).norm.integrableOn
            ((hf n).sub hy).norm.integrableOn :
              (∫ ω in Bp ∪ Bm, ‖(f n - y) ω‖ ∂P) =
                (∫ ω in Bp, ‖(f n - y) ω‖ ∂P) + ∫ ω in Bm, ‖(f n - y) ω‖ ∂P)
      _ = (∫ ω in Bp, f n ω - y ω ∂P) - ∫ ω in Bm, f n ω - y ω ∂P := by
        congr 1
        · apply integral_congr_ae
          filter_upwards [ae_restrict_mem hBp] with ω hω
          exact abs_of_nonneg hω.2
        · rw [← integral_neg]
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hBm] with ω hω
          exact abs_of_neg hω.2
      _ ≤ |∫ ω in Bp, f n ω - y ω ∂P| + |∫ ω in Bm, f n ω - y ω ∂P| :=
        add_le_add (le_abs_self _) (neg_le_abs _)
      _ ≤ 2 * (ε / 4) + 2 * (ε / 4) := add_le_add hp hm
      _ = 4 * (ε / 4) := by ring
  refine ⟨δ, hδ, M, fun n hn B hB hsmall ↦ ?_⟩
  exact (hAbs n hn B hB hsmall).trans_eq (by ring)

/-- A weak limit satisfies the same absolute-integral bound as the sequence, by testing against
its own sign. -/
theorem integral_abs_le_of_tendsto_mul_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {y : Ω → ℝ} {B : ℝ}
    (hf : ∀ n, Integrable (f n) P) (hy : AEStronglyMeasurable y P)
    (hweak : ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun n ↦ ∫ ω, f n ω * g ω ∂P) atTop (𝓝 (∫ ω, y ω * g ω ∂P)))
    (hB : ∀ n, (∫ ω, |f n ω| ∂P) ≤ B) : (∫ ω, |y ω| ∂P) ≤ B := by
  let s : Ω → ℝ := fun ω ↦ if 0 ≤ y ω then 1 else -1
  have hs_meas : AEStronglyMeasurable s P := by
    let z := hy.mk y
    let t : Ω → ℝ := fun ω ↦ if 0 ≤ z ω then 1 else -1
    have ht : AEMeasurable t P :=
      (Measurable.ite (measurableSet_le measurable_const hy.stronglyMeasurable_mk.measurable)
        measurable_const measurable_const).aemeasurable
    apply AEMeasurable.aestronglyMeasurable (ht.congr ?_)
    filter_upwards [hy.ae_eq_mk] with ω hω
    simp only [s, t, z, hω]
  have hs_bound : ∀ᵐ ω ∂P, ‖s ω‖ ≤ 1 := by
    filter_upwards with ω
    simp only [s]
    split_ifs <;> simp
  have hs : MemLp s ∞ P := memLp_top_of_bound hs_meas 1 hs_bound
  have hlim := hweak s hs
  have hyl : (∫ ω, y ω * s ω ∂P) = ∫ ω, |y ω| ∂P := by
    apply integral_congr_ae
    filter_upwards with ω
    simp only [s]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · have h' : y ω < 0 := lt_of_not_ge h
      simp [abs_of_neg h']
  rw [hyl] at hlim
  apply le_of_tendsto hlim
  refine Eventually.of_forall fun n ↦ ?_
  calc
    (∫ ω, f n ω * s ω ∂P) ≤ ∫ ω, |f n ω| ∂P := by
      apply integral_mono ((memLp_one_iff_integrable.2 (hf n)).integrable_mul hs) (hf n).norm
      intro ω
      simp only [Pi.mul_apply, s]
      split_ifs with h
      · simpa only [mul_one] using Real.le_norm_self (f n ω)
      · simpa only [mul_neg, mul_one, Real.norm_eq_abs] using neg_le_abs (f n ω)
    _ ≤ B := hB n

/-- Uniform integrability gives uniform absolute-integral bounds for the discarded tails of the
unit-cutoff truncations, at every sufficiently large cutoff. -/
theorem exists_truncation_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (hUI : UniformIntegrable ξ 1 P)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hεtop : ε ≠ ∞) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n, (∫ ω, |ξ n ω - truncation k (ξ n) ω| ∂P) ≤ ε.toReal := by
  obtain ⟨C, hC⟩ := hUI.spec one_ne_zero ENNReal.one_ne_top hε
  refine ⟨Nat.ceil C, fun k hk n ↦ ?_⟩
  have hCk : (C : ℝ) ≤ (k : ℝ) := (Nat.le_ceil C).trans (Nat.cast_le.2 hk)
  let A : Set Ω := {ω | C ≤ ‖ξ n ω‖₊}
  let B : Set Ω := {ω | (k : ℝ) < |ξ n ω|}
  have heq : ξ n - truncation k (ξ n) = B.indicator (ξ n) := by
    funext ω
    by_cases hle : |ξ n ω| ≤ (k : ℝ)
    · have hnB : ¬(k : ℝ) < |ξ n ω| := not_lt_of_ge hle
      simp [truncation, B, hle, hnB]
    · have hB : (k : ℝ) < |ξ n ω| := lt_of_not_ge hle
      simp [truncation, B, hle, hB]
  have hBmeas : MeasurableSet B := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hξ n))
  have hnorm : eLpNorm (ξ n - truncation k (ξ n)) 1 P ≤
      eLpNorm (A.indicator (ξ n)) 1 P := by
    rw [heq]
    apply eLpNorm_mono ((hξ n).indicator hBmeas).aestronglyMeasurable
    intro ω
    by_cases hB : (k : ℝ) < |ξ n ω|
    · have hA : (C : ℝ) ≤ |ξ n ω| := hCk.trans hB.le
      have hA' : C ≤ ‖ξ n ω‖₊ := by
        rw [← NNReal.coe_le_coe]
        simpa only [coe_nnnorm, Real.norm_eq_abs] using hA
      simp [A, B, hB, hA']
    · simp [B, hB]
  have htail : eLpNorm (ξ n - truncation k (ξ n)) 1 P ≤ ε :=
    hnorm.trans (hC n)
  have hT1 : MemLp (truncation k (ξ n)) 1 P :=
    (memLp_truncation_two (P := P) k (hξ n)).mono_exponent one_le_two
  calc
    (∫ ω, |ξ n ω - truncation k (ξ n) ω| ∂P) =
        (eLpNorm (ξ n - truncation k (ξ n)) 1 P).toReal := by
      symm
      simpa only [Pi.sub_apply] using
        toReal_eLpNorm_one_eq_integral_abs ((hUI.memLp n).sub hT1)
    _ ≤ ε.toReal := ENNReal.toReal_mono hεtop htail

/-- On a probability space, the essential-supremum norm is an almost-everywhere bound. -/
theorem ae_norm_le_toReal_eLpNorm_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : Ω → ℝ} (hg : MemLp g ∞ P) :
    ∀ᵐ ω ∂P, ‖g ω‖ ≤ (eLpNorm g ∞ P).toReal := by
  filter_upwards [enorm_ae_le_eLpNormEssSup g P] with ω hω
  have hω' : ‖g ω‖ₑ ≤ eLpNorm g ∞ P := by
    simpa only [eLpNorm_exponent_top hg.aestronglyMeasurable] using hω
  simpa only [toReal_enorm] using ENNReal.toReal_mono hg.eLpNorm_ne_top hω'

/-- Multiplication by an essentially bounded function is continuous with respect to the absolute
`L¹` integral. -/
theorem abs_integral_mul_le_toReal_eLpNorm_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f P)
    (hg : MemLp g ∞ P) :
    |∫ ω, f ω * g ω ∂P| ≤ (eLpNorm g ∞ P).toReal * ∫ ω, |f ω| ∂P := by
  have hprod : Integrable (fun ω ↦ f ω * g ω) P :=
    (memLp_one_iff_integrable.2 hf).integrable_mul hg
  have hbound : ∀ᵐ ω ∂P, ‖f ω * g ω‖ ≤ (eLpNorm g ∞ P).toReal * ‖f ω‖ := by
    filter_upwards [ae_norm_le_toReal_eLpNorm_top hg] with ω hω
    rw [norm_mul]
    calc
      ‖f ω‖ * ‖g ω‖ ≤ ‖f ω‖ * (eLpNorm g ∞ P).toReal :=
        mul_le_mul_of_nonneg_left hω (norm_nonneg _)
      _ = (eLpNorm g ∞ P).toReal * ‖f ω‖ := mul_comm _ _
  calc
    |∫ ω, f ω * g ω ∂P| ≤ ∫ ω, ‖f ω * g ω‖ ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (eLpNorm g ∞ P).toReal * ‖f ω‖ ∂P :=
      integral_mono_ae hprod.norm (hf.norm.const_mul _) hbound
    _ = (eLpNorm g ∞ P).toReal * ∫ ω, |f ω| ∂P := by
      rw [integral_const_mul]
      simp only [Real.norm_eq_abs]

/-- Weak limits of bounded truncations form a Cauchy sequence in `L¹`. -/
theorem cauchySeq_truncated_weak_limits {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (hUI : UniformIntegrable ξ 1 P)
    {φ : ℕ → ℕ} {y : ℕ → Lp ℝ 2 P}
    (hy : ∀ k (g : Ω → ℝ), MemLp g ∞ P →
      Tendsto (fun n ↦ ∫ ω, truncation k (ξ (φ n)) ω * g ω ∂P) atTop
        (𝓝 (∫ ω, y k ω * g ω ∂P))) :
    CauchySeq (fun k ↦ ((Lp.memLp (y k)).mono_exponent one_le_two).toLp (y k) :
      ℕ → Lp ℝ 1 P) := by
  have hT1 (k n : ℕ) : MemLp (truncation k (ξ (φ n))) 1 P :=
    (memLp_truncation_two (P := P) k (hξ (φ n))).mono_exponent one_le_two
  have hY1 (k : ℕ) : MemLp (fun ω ↦ y k ω) 1 P :=
    (Lp.memLp (y k)).mono_exponent one_le_two
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ : ℝ≥0∞ := ENNReal.ofReal (ε / 4)
  have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨K, hK⟩ := exists_truncation_tail_bound hξ hUI hδ ENNReal.ofReal_ne_top
  refine ⟨K, fun k hk l hl ↦ ?_⟩
  have htail (j : ℕ) (hj : K ≤ j) (n : ℕ) :
      (∫ ω, |truncation j (ξ (φ n)) ω - ξ (φ n) ω| ∂P) ≤ ε / 4 := by
    have h := hK j hj (φ n)
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ ε / 4)] at h
    convert h using 1
    apply integral_congr_ae
    filter_upwards with ω
    exact abs_sub_comm _ _
  have hprodT (j n : ℕ) (g : Ω → ℝ) (hg : MemLp g ∞ P) :
      Integrable (fun ω ↦ truncation j (ξ (φ n)) ω * g ω) P :=
    (hT1 j n).integrable_mul hg
  have hprodY (j : ℕ) (g : Ω → ℝ) (hg : MemLp g ∞ P) :
      Integrable (fun ω ↦ y j ω * g ω) P := (hY1 j).integrable_mul hg
  have hFint (n : ℕ) : Integrable
      (fun ω ↦ truncation k (ξ (φ n)) ω - truncation l (ξ (φ n)) ω) P :=
    memLp_one_iff_integrable.1 ((hT1 k n).sub (hT1 l n))
  have hFbound (n : ℕ) :
      (∫ ω, |truncation k (ξ (φ n)) ω - truncation l (ξ (φ n)) ω| ∂P) ≤ ε / 2 := by
    calc
      (∫ ω, |truncation k (ξ (φ n)) ω - truncation l (ξ (φ n)) ω| ∂P) ≤
          ∫ ω, (|truncation k (ξ (φ n)) ω - ξ (φ n) ω| +
            |truncation l (ξ (φ n)) ω - ξ (φ n) ω|) ∂P := by
        apply integral_mono_ae (hFint n).norm
          (((memLp_one_iff_integrable.1 ((hT1 k n).sub (hUI.memLp (φ n)))).norm).add
            (memLp_one_iff_integrable.1 ((hT1 l n).sub (hUI.memLp (φ n)))).norm)
        filter_upwards with ω
        simp only [Real.norm_eq_abs]
        calc
          |truncation k (ξ (φ n)) ω - truncation l (ξ (φ n)) ω| =
              |(truncation k (ξ (φ n)) ω - ξ (φ n) ω) -
                (truncation l (ξ (φ n)) ω - ξ (φ n) ω)| := by congr 1; ring
          _ ≤ |truncation k (ξ (φ n)) ω - ξ (φ n) ω| +
              |truncation l (ξ (φ n)) ω - ξ (φ n) ω| := by
            simpa only [Real.norm_eq_abs] using norm_sub_le
              (truncation k (ξ (φ n)) ω - ξ (φ n) ω)
              (truncation l (ξ (φ n)) ω - ξ (φ n) ω)
      _ = (∫ ω, |truncation k (ξ (φ n)) ω - ξ (φ n) ω| ∂P) +
          ∫ ω, |truncation l (ξ (φ n)) ω - ξ (φ n) ω| ∂P := by
        have hIk : Integrable
            (fun ω ↦ |truncation k (ξ (φ n)) ω - ξ (φ n) ω|) P := by
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using
            (memLp_one_iff_integrable.1 ((hT1 k n).sub (hUI.memLp (φ n)))).norm
        have hIl : Integrable
            (fun ω ↦ |truncation l (ξ (φ n)) ω - ξ (φ n) ω|) P := by
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using
            (memLp_one_iff_integrable.1 ((hT1 l n).sub (hUI.memLp (φ n)))).norm
        exact integral_add hIk hIl
      _ ≤ ε / 4 + ε / 4 := add_le_add (htail k hk n) (htail l hl n)
      _ = ε / 2 := by ring
  have hFweak (g : Ω → ℝ) (hg : MemLp g ∞ P) :
      Tendsto (fun n ↦ ∫ ω,
        (truncation k (ξ (φ n)) ω - truncation l (ξ (φ n)) ω) * g ω ∂P) atTop
        (𝓝 (∫ ω, (y k ω - y l ω) * g ω ∂P)) := by
    have hlim := (hy k g hg).sub (hy l g hg)
    have heq (n : ℕ) :
        (∫ ω, truncation k (ξ (φ n)) ω * g ω ∂P) -
          (∫ ω, truncation l (ξ (φ n)) ω * g ω ∂P) =
          ∫ ω, (truncation k (ξ (φ n)) ω - truncation l (ξ (φ n)) ω) * g ω ∂P := by
      rw [← integral_sub (hprodT k n g hg) (hprodT l n g hg)]
      apply integral_congr_ae
      filter_upwards with ω
      ring
    have heqY : (∫ ω, y k ω * g ω ∂P) - (∫ ω, y l ω * g ω ∂P) =
        ∫ ω, (y k ω - y l ω) * g ω ∂P := by
      rw [← integral_sub (hprodY k g hg) (hprodY l g hg)]
      apply integral_congr_ae
      filter_upwards with ω
      ring
    rw [← heqY]
    exact hlim.congr' (Eventually.of_forall heq)
  have hlimabs : (∫ ω, |y k ω - y l ω| ∂P) ≤ ε / 2 :=
    integral_abs_le_of_tendsto_mul_of_bound hFint
      ((Lp.aestronglyMeasurable (y k)).sub (Lp.aestronglyMeasurable (y l))) hFweak hFbound
  have hsub : ((fun k ↦ ((Lp.memLp (y k)).mono_exponent one_le_two).toLp (y k)) k -
      (fun k ↦ ((Lp.memLp (y k)).mono_exponent one_le_two).toLp (y k)) l : Lp ℝ 1 P) =ᵐ[P]
      (fun ω ↦ y k ω - y l ω) := by
    exact (Lp.coeFn_sub _ _).trans <|
      (MemLp.coeFn_toLp (hY1 k)).sub (MemLp.coeFn_toLp (hY1 l))
  have hnormeq :
      ‖((Lp.memLp (y k)).mono_exponent one_le_two).toLp (y k) -
        ((Lp.memLp (y l)).mono_exponent one_le_two).toLp (y l)‖ =
        ∫ ω, |y k ω - y l ω| ∂P := by
    rw [Lp.norm_def, eLpNorm_congr_ae hsub]
    calc
      (eLpNorm (fun ω ↦ y k ω - y l ω) 1 P).toReal =
          (eLpNorm ((fun ω ↦ y k ω) - (fun ω ↦ y l ω)) 1 P).toReal := by
        apply congrArg ENNReal.toReal
        apply eLpNorm_congr_ae
        filter_upwards with ω
        rfl
      _ = ∫ ω, |y k ω - y l ω| ∂P :=
        toReal_eLpNorm_one_eq_integral_abs ((hY1 k).sub (hY1 l))
  rw [dist_eq_norm, hnormeq]
  linarith

/-- The norm distance in `L¹` from a `toLp` representative to another `Lp` function is an absolute
integral. -/
theorem norm_toLp_sub_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 1 P) (Y : Lp ℝ 1 P) :
    ‖hf.toLp f - Y‖ = ∫ ω, |f ω - Y ω| ∂P := by
  have hsub : (hf.toLp f - Y : Lp ℝ 1 P) =ᵐ[P] (fun ω ↦ f ω - Y ω) := by
    exact (Lp.coeFn_sub _ _).trans <|
      (MemLp.coeFn_toLp hf).sub EventuallyEq.rfl
  rw [Lp.norm_def, eLpNorm_congr_ae hsub]
  calc
    (eLpNorm (fun ω ↦ f ω - Y ω) 1 P).toReal =
        (eLpNorm (f - (fun ω ↦ Y ω)) 1 P).toReal := by
      apply congrArg ENNReal.toReal
      apply eLpNorm_congr_ae
      filter_upwards with ω
      rfl
    _ = ∫ ω, |f ω - Y ω| ∂P :=
      toReal_eLpNorm_one_eq_integral_abs (hf.sub (Lp.memLp Y))

/-- Pairing an integrable function with an `L∞` function, as a continuous linear functional. -/
noncomputable def integralMulTopCLM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f P) : Lp ℝ ∞ P →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ ω, f ω * g ω ∂P
      map_add' := by
        intro g h
        calc
          (∫ ω, f ω * (g + h) ω ∂P) =
              ∫ ω, (f ω * g ω + f ω * h ω) ∂P := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_add g h] with ω hω
            rw [hω, Pi.add_apply]
            ring
          _ = (∫ ω, f ω * g ω ∂P) + ∫ ω, f ω * h ω ∂P :=
            integral_add ((memLp_one_iff_integrable.2 hf).integrable_mul (Lp.memLp g))
              ((memLp_one_iff_integrable.2 hf).integrable_mul (Lp.memLp h))
      map_smul' := by
        intro c g
        calc
          (∫ ω, f ω * (c • g) ω ∂P) = ∫ ω, c * (f ω * g ω) ∂P := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_smul c g] with ω hω
            rw [hω]
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
          _ = c * ∫ ω, f ω * g ω ∂P := integral_const_mul _ _
          _ = c • ∫ ω, f ω * g ω ∂P := rfl }
    (∫ ω, |f ω| ∂P) (by
      intro g
      rw [Real.norm_eq_abs, Lp.norm_def, mul_comm]
      exact abs_integral_mul_le_toReal_eLpNorm_top hf (Lp.memLp g))

@[simp] theorem integralMulTopCLM_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f P) (g : Lp ℝ ∞ P) :
    integralMulTopCLM hf g = ∫ ω, f ω * g ω ∂P := rfl

/-- A weakly `L¹`-convergent sequence is uniformly bounded in `L¹`, by the uniform boundedness
principle applied to its pairing functionals on `L∞`. -/
theorem exists_eLpNorm_one_bound_of_weak_l1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (f n)) (hf : ∀ n, Integrable (f n) P) {y : Ω → ℝ}
    (hweak : ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun n ↦ ∫ ω, f n ω * g ω ∂P) atTop (𝓝 (∫ ω, y ω * g ω ∂P))) :
    ∃ C : ℝ≥0, ∀ n, eLpNorm (f n) 1 P ≤ C := by
  let T : ℕ → Lp ℝ ∞ P →L[ℝ] ℝ := fun n ↦ integralMulTopCLM (hf n)
  have hpoint (g : Lp ℝ ∞ P) : ∃ C, ∀ n, ‖T n g‖ ≤ C := by
    have ht := hweak g (Lp.memLp g)
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
    exact ⟨C, fun n ↦ hC _ ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := T) hpoint
  let D : ℝ := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  refine ⟨⟨D, hD⟩, fun n ↦ ?_⟩
  let s : Ω → ℝ := fun ω ↦ if 0 ≤ f n ω then 1 else -1
  have hsm : Measurable s := Measurable.ite
    (measurableSet_le measurable_const (hξ n)) measurable_const measurable_const
  have hsb : ∀ᵐ ω ∂P, ‖s ω‖ ≤ 1 := by
    filter_upwards with ω
    simp only [s]
    split_ifs <;> simp
  have hs : MemLp s ∞ P := memLp_top_of_bound hsm.aestronglyMeasurable 1 hsb
  let g : Lp ℝ ∞ P := hs.toLp s
  have hge : eLpNorm s ∞ P ≤ 1 := by
    simpa using (eLpNorm_le_of_ae_bound (p := ∞) hsm.aestronglyMeasurable hsb)
  have hgnorm : ‖g‖ ≤ 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hs)]
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal hs.eLpNorm_ne_top ENNReal.one_ne_top).2 hge
  have hTg : T n g = ∫ ω, |f n ω| ∂P := by
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hs] with ω hω
    rw [hω]
    by_cases hpos : 0 ≤ f n ω
    · simp [s, hpos, abs_of_nonneg hpos]
    · have hneg : f n ω < 0 := lt_of_not_ge hpos
      simp [s, hpos, abs_of_neg hneg]
  have hbound : |∫ ω, |f n ω| ∂P| ≤ D := by
    calc
      |∫ ω, |f n ω| ∂P| = ‖T n g‖ := by rw [hTg, Real.norm_eq_abs]
      _ ≤ ‖T n‖ * ‖g‖ := (T n).le_opNorm g
      _ ≤ C * 1 := mul_le_mul (hC n) hgnorm (norm_nonneg _)
        ((norm_nonneg _).trans (hC n))
      _ = C := mul_one _
      _ ≤ D := le_max_left _ _
  have hbound' : (∫ ω, |f n ω| ∂P) ≤ D := by
    rw [abs_of_nonneg (integral_nonneg fun ω ↦ abs_nonneg _)] at hbound
    exact hbound
  apply (ENNReal.toReal_le_toReal (memLp_one_iff_integrable.2 (hf n)).eLpNorm_ne_top
    ENNReal.coe_ne_top).1
  rw [toReal_eLpNorm_one_eq_integral_abs (memLp_one_iff_integrable.2 (hf n))]
  change (∫ ω, |f n ω| ∂P) ≤ D
  exact hbound'

/-- A finite family of integrable functions has uniformly small absolute integrals over sets of
small real measure. -/
theorem exists_real_small_set_bound_of_finite {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} [Finite ι] {f : ι → Ω → ℝ}
    (hf : ∀ i, Integrable (f i) P) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ i B, MeasurableSet B → P.real B < δ → (∫ ω in B, |f i ω| ∂P) < ε := by
  have hUI : UniformIntegrable f 1 P := uniformIntegrable_finite (by simp) (by simp)
    (fun i ↦ memLp_one_iff_integrable.2 (hf i))
  obtain ⟨δ, hδ, hbound⟩ := unifIntegrable_iff.1 hUI.unifIntegrable
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by linarith))
  let δ' : ℝ≥0∞ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'top : δ' ≠ ∞ := by
    apply lt_top_iff_ne_top.1
    exact (min_le_right _ _).trans_lt ENNReal.one_lt_top
  have hδ'real : 0 < δ'.toReal := ENNReal.toReal_pos hδ'.ne' hδ'top
  refine ⟨δ'.toReal / 2, by positivity, fun i B hB hsmall ↦ ?_⟩
  have hreal : P.real B < δ'.toReal := by
    change (P B).toReal < δ'.toReal
    exact hsmall.trans (by linarith)
  have hPB' : P B ≤ δ' := ((ENNReal.toReal_lt_toReal (measure_ne_top P B) hδ'top).1 hreal).le
  have hPB : P B ≤ δ := hPB'.trans (min_le_left _ _)
  have hb := hbound i B hPB
  have hb' := (ENNReal.toReal_le_toReal
    (memLp_one_iff_integrable.2 ((hf i).restrict (s := B))).eLpNorm_ne_top
    ENNReal.ofReal_ne_top).2 hb
  rw [toReal_eLpNorm_one_eq_integral_abs (memLp_one_iff_integrable.2 ((hf i).restrict (s := B))),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ ε / 2)] at hb'
  linarith

/-- A real small-set estimate on absolute integrals implies `UnifIntegrable` at exponent one. -/
theorem unifIntegrable_of_real_small_set_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ι : Type*} {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) P)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ i B, MeasurableSet B → P.real B < δ →
      (∫ ω in B, |f i ω| ∂P) < ε) :
    UnifIntegrable f 1 P := by
  apply unifIntegrable_iff'.2
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨1, one_pos, fun i B _ _ ↦ by simp [htop]⟩
  have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨δ, hδ, hbound⟩ := h ε.toReal hεreal
  refine ⟨ENNReal.ofReal (δ / 2), ENNReal.ofReal_pos.mpr (by linarith), fun i B hB hPB ↦ ?_⟩
  have hreal : P.real B ≤ δ / 2 := by
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hPB
    simpa only [Measure.real, ENNReal.toReal_ofReal (by linarith : 0 ≤ δ / 2)] using hb
  have hb := hbound i B hB (hreal.trans_lt (by linarith))
  apply ((ENNReal.toReal_lt_toReal
    (memLp_one_iff_integrable.2 ((hf i).restrict (s := B))).eLpNorm_ne_top htop).1 ?_).le
  rw [toReal_eLpNorm_one_eq_integral_abs (memLp_one_iff_integrable.2 ((hf i).restrict (s := B)))]
  exact hb

/-- Weak `L¹` convergence gives a real small-set bound, uniformly over the whole sequence. -/
theorem exists_real_small_set_bound_of_weak_l1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {y : Ω → ℝ}
    (hξ : ∀ n, Measurable (f n)) (hη : Measurable y)
    (hf : ∀ n, Integrable (f n) P) (hy : Integrable y P)
    (hweak : ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun n ↦ ∫ ω, f n ω * g ω ∂P) atTop (𝓝 (∫ ω, y ω * g ω ∂P)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ n B, MeasurableSet B → P.real B < δ → (∫ ω in B, |f n ω| ∂P) < ε := by
  obtain ⟨δ₀, hδ₀, M, hM⟩ := exists_tail_integral_abs_restrict_of_weak_l1
    hξ hη hf hy hweak (show 0 < ε / 3 by positivity)
  obtain ⟨δ₁, hδ₁, hfin⟩ := exists_real_small_set_bound_of_finite
    (ι := Fin M) (f := fun i ↦ f i) (fun i ↦ hf i) (show 0 < ε / 3 by positivity)
  obtain ⟨δ₂, hδ₂, hy'⟩ := exists_real_small_set_bound_of_finite
    (ι := Unit) (f := fun _ ↦ y) (fun _ ↦ hy) (show 0 < ε / 3 by positivity)
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun n B hB hsmall ↦ ?_⟩
  have hs₀ : P.real B < δ₀ := hsmall.trans_le (min_le_left _ _)
  have hs₁ : P.real B < δ₁ := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs₂ : P.real B < δ₂ := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hn : n < M
  · exact (hfin ⟨n, hn⟩ B hB hs₁).trans (by linarith)
  · have hn' : M ≤ n := le_of_not_gt hn
    have ht := hM n hn' B hB hs₀
    have hyB := hy' () B hB hs₂
    calc
      (∫ ω in B, |f n ω| ∂P) ≤ ∫ ω in B, (|f n ω - y ω| + |y ω|) ∂P := by
        apply integral_mono (hf n).norm.integrableOn
          (((hf n).sub hy).norm.add hy.norm).integrableOn
        intro ω
        simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs]
        calc
          |f n ω| = |(f n ω - y ω) + y ω| := by congr 1; ring
          _ ≤ |f n ω - y ω| + |y ω| := abs_add_le _ _
      _ = (∫ ω in B, |f n ω - y ω| ∂P) + ∫ ω in B, |y ω| ∂P :=
        integral_add ((hf n).sub hy).norm.integrableOn hy.norm.integrableOn
      _ < ε / 3 + ε / 3 := by linarith
      _ < ε := by linarith

/-- A weakly `L¹`-convergent sequence is uniformly integrable. -/
theorem uniformIntegrable_of_weak_l1_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {y : Ω → ℝ}
    (hξ : ∀ n, Measurable (f n)) (hη : Measurable y)
    (hf : ∀ n, Integrable (f n) P) (hy : Integrable y P)
    (hweak : ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun n ↦ ∫ ω, f n ω * g ω ∂P) atTop (𝓝 (∫ ω, y ω * g ω ∂P))) :
    UniformIntegrable f 1 P := by
  refine ⟨unifIntegrable_of_real_small_set_bound hf ?_, exists_eLpNorm_one_bound_of_weak_l1 hξ hf hweak⟩
  intro ε hε
  exact exists_real_small_set_bound_of_weak_l1 hξ hη hf hy hweak hε

/-- A simultaneous diagonal-choice lemma for properties indexed by both the step and the chosen
natural number. -/
theorem exists_strictMono_indexed_property {R : ℕ → ℕ → Prop}
    (h : ∀ N m, ∃ k > m, R N k) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, R n (ψ n) := by
  let next : ℕ → ℕ → ℕ := fun N m ↦ Classical.choose (h N m)
  let ψ : ℕ → ℕ := fun n ↦ Nat.rec (next 0 0) (fun N m ↦ next (N + 1) m) n
  have hspec (n : ℕ) : R n (ψ n) := by
    cases n with
    | zero => exact (Classical.choose_spec (h 0 0)).2
    | succ n => exact (Classical.choose_spec (h (n + 1) (ψ n))).2
  refine ⟨ψ, strictMono_nat_of_lt_succ fun n ↦ ?_, hspec⟩
  exact (Classical.choose_spec (h (n + 1) (ψ n))).1

/-- If every strictly increasing subsequence has a uniformly integrable further subsequence, the
original sequence is uniformly integrable. -/
theorem uniformIntegrable_of_subsequences_uniformIntegrable_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf : ∀ n, Integrable (f n) P)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ UniformIntegrable (fun n ↦ f (ψ (φ n))) 1 P) :
    UniformIntegrable f 1 P := by
  have hbound : ∃ C : ℝ≥0, ∀ n, eLpNorm (f n) 1 P ≤ C := by
    by_contra! hb
    have hstep : ∀ N : ℕ, ∀ m : ℕ, ∃ k > m, (N : ℝ≥0∞) < eLpNorm (f k) 1 P := by
      intro N m
      let A : ℝ≥0∞ := (∑ i ∈ Finset.range (m + 1), eLpNorm (f i) 1 P) + (N : ℝ≥0∞)
      have hA : A < ∞ := by
        apply ENNReal.add_lt_top.2
        exact ⟨ENNReal.sum_lt_top.2 (fun i _ ↦ lt_top_iff_ne_top.2
          (memLp_one_iff_integrable.2 (hf i)).eLpNorm_ne_top), by simp⟩
      obtain ⟨k, hk⟩ := hb A.toNNReal
      rw [ENNReal.coe_toNNReal hA.ne] at hk
      have hkm : m < k := by
        by_contra! hkm
        have hkr : k ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hkm)
        have hs : eLpNorm (f k) 1 P ≤ ∑ i ∈ Finset.range (m + 1), eLpNorm (f i) 1 P :=
          Finset.single_le_sum (f := fun i ↦ eLpNorm (f i) 1 P) (fun _ _ ↦ zero_le) hkr
        exact (not_lt_of_ge (hs.trans (le_add_right le_rfl))) hk
      exact ⟨k, hkm, (le_add_left le_rfl).trans_lt hk⟩
    obtain ⟨ψ, hψ, hψspec⟩ := exists_strictMono_indexed_property hstep
    obtain ⟨φ, hφ, hUI⟩ := hsub ψ hψ
    obtain ⟨C, hC⟩ := hUI.2
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (show (C : ℝ≥0∞) ≠ ∞ from ENNReal.coe_ne_top)
    have hbig : (C : ℝ≥0∞) < φ N := hN.trans_le (by exact_mod_cast hφ.le_apply)
    have hsmall : (φ N : ℝ≥0∞) < C := (hψspec (φ N)).trans_le (hC N)
    exact lt_irrefl _ (hbig.trans hsmall)
  refine ⟨?_, hbound⟩
  by_contra! hunif
  rw [unifIntegrable_iff'] at hunif
  push Not at hunif
  obtain ⟨ε, hε, hbad⟩ := hunif
  have hstep : ∀ N : ℕ, ∀ m : ℕ, ∃ k > m, ∃ B : Set Ω, MeasurableSet B ∧
      P B ≤ (N : ℝ≥0∞)⁻¹ ∧ ε < eLpNorm (f k) 1 (P.restrict B) := by
    intro N m
    have hUI : UniformIntegrable (fun i : Fin (m + 1) ↦ f i) 1 P :=
      uniformIntegrable_finite (by simp) (by simp) (fun i ↦ memLp_one_iff_integrable.2 (hf i))
    obtain ⟨δ₀, hδ₀, hfin⟩ := unifIntegrable_iff'.1 hUI.unifIntegrable ε hε
    let δ : ℝ≥0∞ := min δ₀ (N : ℝ≥0∞)⁻¹
    have hδ : 0 < δ := lt_min hδ₀ (ENNReal.inv_pos.2 (by simp))
    obtain ⟨k, B, hB, hPB, hnorm⟩ := hbad δ hδ
    have hkm : m < k := by
      by_contra! hkm
      let i : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hkm⟩
      have hb := hfin i B hB (hPB.trans (min_le_left _ _))
      exact (not_lt_of_ge hb) hnorm
    exact ⟨k, hkm, B, hB, hPB.trans (min_le_right _ _), hnorm⟩
  obtain ⟨ψ, hψ, hψspec⟩ := exists_strictMono_indexed_property hstep
  obtain ⟨φ, hφ, hUI⟩ := hsub ψ hψ
  obtain ⟨δ, hδ, hbound'⟩ := unifIntegrable_iff'.1 hUI.unifIntegrable ε hε
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
  obtain ⟨B, hB, hPB, hnorm⟩ := hψspec (φ N)
  have hN' : (φ N : ℝ≥0∞)⁻¹ < δ :=
    (ENNReal.inv_le_inv.2 (by exact_mod_cast hφ.le_apply)).trans_lt hN
  have hb := hbound' N B hB (hPB.trans_lt hN').le
  exact (not_lt_of_ge hb) hnorm

/-- Subtracting the integral pairings leaves the same essential-supremum bound. -/
theorem abs_integral_sub_mul_le_toReal_eLpNorm_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f h g : Ω → ℝ} (hf : Integrable f P) (hh : Integrable h P)
    (hg : MemLp g ∞ P) :
    |(∫ ω, f ω * g ω ∂P) - (∫ ω, h ω * g ω ∂P)| ≤
      (eLpNorm g ∞ P).toReal * ∫ ω, |f ω - h ω| ∂P := by
  have heq : (∫ ω, f ω * g ω ∂P) - (∫ ω, h ω * g ω ∂P) =
      ∫ ω, (f ω - h ω) * g ω ∂P := by
    calc
      (∫ ω, f ω * g ω ∂P) - (∫ ω, h ω * g ω ∂P) =
          ∫ ω, ((f * g) - (h * g)) ω ∂P :=
        (integral_sub ((memLp_one_iff_integrable.2 hf).integrable_mul hg)
          ((memLp_one_iff_integrable.2 hh).integrable_mul hg)).symm
      _ = ∫ ω, (f ω - h ω) * g ω ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        simp only [Pi.sub_apply, Pi.mul_apply]
        ring
  rw [heq]
  exact abs_integral_mul_le_toReal_eLpNorm_top (hf.sub hh) hg

/-- Uniformly integrable real sequences have weakly `L¹`-convergent subsequences, with a measurable
integrable representative of the limit. -/
theorem exists_subsequence_weak_l1_of_uniformIntegrable_aux
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n))
    (hUI : UniformIntegrable ξ 1 P) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ η : Ω → ℝ, Measurable η ∧ Integrable η P ∧
      ∀ g : Ω → ℝ, MemLp g ∞ P →
        Tendsto (fun n ↦ ∫ ω, ξ (φ n) ω * g ω ∂P) atTop (𝓝 (∫ ω, η ω * g ω ∂P)) := by
  obtain ⟨φ, hφ, y, hy⟩ := exists_diagonal_truncated_weak_l2 (P := P) hξ
  have hY1 (k : ℕ) : MemLp (fun ω ↦ y k ω) 1 P :=
    (Lp.memLp (y k)).mono_exponent one_le_two
  let Y : ℕ → Lp ℝ 1 P := fun k ↦ (hY1 k).toLp (y k)
  have hC : CauchySeq Y := cauchySeq_truncated_weak_limits hξ hUI hy
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete hC
  let η := (Lp.aestronglyMeasurable Z).mk Z
  have hηm : Measurable η := (Lp.aestronglyMeasurable Z).stronglyMeasurable_mk.measurable
  have hηi : Integrable η P := by
    apply memLp_one_iff_integrable.1
    exact (memLp_congr_ae (Lp.aestronglyMeasurable Z).ae_eq_mk).1 (Lp.memLp Z)
  refine ⟨φ, hφ, η, hηm, hηi, fun g hg ↦ ?_⟩
  have hpair : (∫ ω, η ω * g ω ∂P) = ∫ ω, Z ω * g ω ∂P := by
    apply integral_congr_ae
    filter_upwards [(Lp.aestronglyMeasurable Z).ae_eq_mk] with ω hω
    simp only [η, hω]
  rw [hpair]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C := (eLpNorm g ∞ P).toReal
  let θ := ε / (3 * (C + 1))
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨K, hK⟩ := exists_truncation_tail_bound hξ hUI
    (show 0 < ENNReal.ofReal θ from ENNReal.ofReal_pos.mpr hθ) ENNReal.ofReal_ne_top
  have hK' (j : ℕ) (hj : K ≤ j) (n : ℕ) :
      (∫ ω, |ξ (φ n) ω - truncation j (ξ (φ n)) ω| ∂P) ≤ θ := by
    simpa only [ENNReal.toReal_ofReal hθ.le] using hK j hj (φ n)
  obtain ⟨KZ, hKZ⟩ := Metric.tendsto_atTop.1 hZ θ hθ
  let k := max K KZ
  have hkK : K ≤ k := le_max_left _ _
  have hkZ : KZ ≤ k := le_max_right _ _
  have hZk : dist (Y k) Z < θ := hKZ k hkZ
  have hZk' : (∫ ω, |y k ω - Z ω| ∂P) < θ := by
    have hform : ‖Y k - Z‖ = ∫ ω, |y k ω - Z ω| ∂P :=
      norm_toLp_sub_one (hY1 k) Z
    simpa only [dist_eq_norm, hform] using hZk
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hy k g hg) (ε / 3) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hξi (m : ℕ) : Integrable (ξ (φ m)) P :=
    memLp_one_iff_integrable.1 (hUI.memLp (φ m))
  have hTi (m : ℕ) : Integrable (truncation k (ξ (φ m))) P := by
    apply memLp_one_iff_integrable.1
    exact (memLp_truncation_two (P := P) k (hξ (φ m))).mono_exponent one_le_two
  have hYi : Integrable (fun ω ↦ y k ω) P := memLp_one_iff_integrable.1 (hY1 k)
  have hZi : Integrable (fun ω ↦ Z ω) P := memLp_one_iff_integrable.1 (Lp.memLp Z)
  let A := ∫ ω, ξ (φ n) ω * g ω ∂P
  let B := ∫ ω, truncation k (ξ (φ n)) ω * g ω ∂P
  let D := ∫ ω, y k ω * g ω ∂P
  let E := ∫ ω, Z ω * g ω ∂P
  have hAB : |A - B| ≤ C * θ := by
    have h := abs_integral_sub_mul_le_toReal_eLpNorm_top (hξi n) (hTi n) hg
    exact h.trans <| mul_le_mul_of_nonneg_left (hK' k hkK n) hC
  have hBD : |B - D| < ε / 3 := by
    have h := hN n hn
    simpa only [B, D, Real.dist_eq] using h
  have hDE : |D - E| ≤ C * θ := by
    have h := abs_integral_sub_mul_le_toReal_eLpNorm_top hYi hZi hg
    exact h.trans <| (mul_le_mul_of_nonneg_left hZk'.le hC)
  have hCθ : C * θ < ε / 3 := by
    calc
      C * θ < (C + 1) * θ :=
        mul_lt_mul_of_pos_right (lt_add_of_pos_right C zero_lt_one) hθ
      _ = ε / 3 := by dsimp [θ]; field_simp
  change |A - E| < ε
  calc
    |A - E| = |(A - B) + (B - D) + (D - E)| := by congr 1; dsimp [A, B, D, E]; ring
    _ ≤ |A - B| + |B - D| + |D - E| := by
      calc
        |(A - B) + (B - D) + (D - E)| ≤ |(A - B) + (B - D)| + |D - E| := abs_add_le _ _
        _ ≤ |A - B| + |B - D| + |D - E| := add_le_add_left (abs_add_le _ _) _
    _ ≤ C * θ + ε / 3 + C * θ :=
      add_le_add (add_le_add hAB hBD.le) hDE
    _ < ε := by linarith [hCθ]

end Kallenberg.Internal.LimitTheorems
