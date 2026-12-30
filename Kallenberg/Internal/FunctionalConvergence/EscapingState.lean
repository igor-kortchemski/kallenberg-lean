/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Internal.FunctionalConvergence.CanonicalPaths

import Kallenberg.Feller.Regularization
import Kallenberg.Feller.Dynkin
import Kallenberg.Internal.Feller.ZeroAtInfty
import Kallenberg.Internal.LimitTheorems.WeakConvergence
import Kallenberg.FunctionalConvergence.PathSpaceChecks
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # Auxiliary results: A moving exceptional state in continuous time

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.FellerProcessLimits`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty BoundedContinuousFunction

namespace Kallenberg.Internal.FunctionalConvergence.EscapingState

private noncomputable def rowMap (n : ℕ) (p : ℝ) (f : C₀(ℕ, ℝ)) : C₀(ℕ, ℝ) where
  toFun := fun k ↦ if k = n then p * f n + (1 - p) * f 0 else f k
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    have hf : Tendsto f (Filter.cocompact ℕ) (𝓝 0) := zero_at_infty f
    rw [Filter.cocompact_eq_cofinite ℕ] at hf ⊢
    refine Filter.Tendsto.congr' ?_ hf
    filter_upwards [Filter.eventually_cofinite_ne n] with k hk
    simp [hk]

private lemma rowMap_apply (n : ℕ) (p : ℝ) (f : C₀(ℕ, ℝ)) (k : ℕ) :
    rowMap n p f k = if k = n then p * f n + (1 - p) * f 0 else f k := rfl

/-- For `p ∈ [0, 1]`, the operator on `C₀(ℕ)` that moves mass from `n` to `0` with probability
`1 - p` and fixes every other state. -/
theorem exists_rowOperator (n : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ U : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ),
      (∀ f k, U f k = if k = n then p * f n + (1 - p) * f 0 else f k) ∧ ‖U‖ ≤ 1 := by
  let L : C₀(ℕ, ℝ) →ₗ[ℝ] C₀(ℕ, ℝ) :=
    { toFun := rowMap n p
      map_add' := fun f g ↦ by
        ext k
        by_cases hk : k = n
        · rw [hk]
          simp [rowMap_apply]
          ring
        · simp [rowMap_apply, hk]
      map_smul' := fun c f ↦ by
        ext k
        by_cases hk : k = n
        · rw [hk]
          simp [rowMap_apply]
          ring
        · simp [rowMap_apply, hk] }
  have hbound : ∀ f : C₀(ℕ, ℝ), ‖L f‖ ≤ 1 * ‖f‖ := by
    intro f
    have hf_bound : ∀ k : ℕ, |rowMap n p f k| ≤ ‖f‖ := by
      intro k
      by_cases hk : k = n
      · rw [hk]
        have hp0 : 0 ≤ p := hp.1
        have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
        have hcalc : |p * f n + (1 - p) * f 0| ≤ ‖f‖ := by
          have hfn : |f n| ≤ ‖f‖ := by
            simpa [Real.norm_eq_abs] using
              Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f n
          have hf0 : |f 0| ≤ ‖f‖ := by
            simpa [Real.norm_eq_abs] using
              Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f 0
          calc
            |p * f n + (1 - p) * f 0| ≤ |p * f n| + |(1 - p) * f 0| := abs_add_le _ _
            _ = p * |f n| + (1 - p) * |f 0| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hp1]
            _ ≤ p * ‖f‖ + (1 - p) * ‖f‖ := by
              gcongr
            _ = ‖f‖ := by ring
        simpa [rowMap_apply] using hcalc
      · simpa [rowMap_apply, hk, Real.norm_eq_abs] using
          Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f k
    have hnorm_le : ‖rowMap n p f‖ ≤ ‖f‖ := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun k ↦ by
        simpa [Real.norm_eq_abs] using hf_bound k
    show ‖rowMap n p f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact hnorm_le
  let U : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ) := L.mkContinuous 1 hbound
  refine ⟨U, ?_, ?_⟩
  · intro f k
    change rowMap n p f k = _
    rfl
  · simpa using L.mkContinuous_norm_le zero_le_one hbound

/-- If `W n → V` in distribution and `V` is almost surely valued in `ℕ ⊂ OnePoint ℕ`, then
`P (W n = n) → 0`. -/
theorem tendsto_measure_singleton_nat_atTop [MeasurableSpace (OnePoint ℕ)] [BorelSpace (OnePoint ℕ)]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {W : ∀ n, Ω n → OnePoint ℕ}
    {D : Type*} [MeasurableSpace D] {q : Measure D} [IsProbabilityMeasure q]
    {V : D → OnePoint ℕ} (h : TendstoInDistribution W atTop V P q)
    (hv : ∀ᵐ w ∂q, V w ∈ Set.range ((↑) : ℕ → OnePoint ℕ)) :
    Tendsto (fun n ↦ P n {w | W n w = (n : OnePoint ℕ)}) atTop (𝓝 0) := by
  classical
  let ν : ℕ → ProbabilityMeasure (OnePoint ℕ) :=
    fun n ↦ ⟨(P n).map (W n), inferInstance⟩
  let ν' : ProbabilityMeasure (OnePoint ℕ) := ⟨q.map V, inferInstance⟩
  have hlim : Tendsto ν atTop (𝓝 ν') := h.tendsto
  let F : ℕ → Set (OnePoint ℕ) :=
    fun m ↦ {x | ∀ k : ℕ, x = (k : OnePoint ℕ) → m ≤ k}
  have hcomp (m : ℕ) : (F m)ᶜ = ((↑) : ℕ → OnePoint ℕ) '' {k : ℕ | k < m} := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [F]
    | coe k =>
        constructor
        · intro h
          have hnot : ¬ m ≤ k := by
            intro hmk
            apply h
            intro j hjk
            have hkj : k = j := OnePoint.coe_eq_coe.mp hjk
            omega
          exact ⟨k, not_le.mp hnot, rfl⟩
        · rintro ⟨j, hj, hjk⟩ h
          have hjm : j < m := hj
          have hmj : m ≤ j := h j hjk.symm
          omega
  have hclosed (m : ℕ) : IsClosed (F m) := by
    rw [← isOpen_compl_iff, hcomp m]
    exact (OnePoint.isOpen_image_coe).2 (isOpen_discrete _)
  have hanti : Antitone F := by
    intro m m' hmm' x hx k hk
    exact hmm'.trans (hx k hk)
  have hInter : (⋂ m, F m) = {OnePoint.infty} := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [F]
    | coe k =>
        simp only [Set.mem_iInter, Set.mem_singleton_iff, OnePoint.coe_ne_infty, iff_false]
        intro h
        have hmk : k + 1 ≤ k := h (k + 1) k rfl
        omega
  have hmu_infty : (ν' : Measure (OnePoint ℕ)) {OnePoint.infty} = 0 := by
    change (q.map V) {OnePoint.infty} = 0
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit (measurableSet_singleton _)]
    refine measure_mono_null ?_ (ae_iff.mp hv)
    intro w hw
    have hw' : V w = OnePoint.infty := by simpa using hw
    simp [hw']
  have hμtend : Tendsto (fun m ↦ (ν' : Measure (OnePoint ℕ)) (F m)) atTop (𝓝 0) := by
    have hcont := tendsto_measure_iInter_atTop (μ := (ν' : Measure (OnePoint ℕ))) (s := F)
      (fun m ↦ (hclosed m).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have h0 : (ν' : Measure (OnePoint ℕ)) (⋂ m, F m) = 0 := by
      rw [hInter, hmu_infty]
    simpa [Function.comp_def, h0] using hcont
  let u : ℕ → ℝ≥0∞ := fun n ↦ (ν n : Measure (OnePoint ℕ)) {x | x = (n : OnePoint ℕ)}
  have hmap (n : ℕ) :
      (ν n : Measure (OnePoint ℕ)) {x | x = (n : OnePoint ℕ)} =
        P n {w | W n w = (n : OnePoint ℕ)} := by
    change (P n).map (W n) {x | x = (n : OnePoint ℕ)} = _
    exact Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) (measurableSet_singleton _)
  have hlimsup (m : ℕ) : atTop.limsup u ≤ (ν' : Measure (OnePoint ℕ)) (F m) := by
    have hP := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (hclosed m)
    have hcob : atTop.IsCoboundedUnder (· ≤ ·) u :=
      isCoboundedUnder_le_of_le atTop (fun n ↦ zero_le)
    have hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ (ν n : Measure (OnePoint ℕ)) (F m)) :=
      isBoundedUnder_of ⟨1, fun n ↦ prob_le_one⟩
    have h_ev : ∀ᶠ n in atTop, u n ≤ (ν n : Measure (OnePoint ℕ)) (F m) := by
      filter_upwards [eventually_ge_atTop m] with n hn
      apply measure_mono
      intro x hx
      rw [hx]
      dsimp [F]
      intro k hk
      have hkn : n = k := OnePoint.coe_eq_coe.mp hk
      exact hkn ▸ hn
    exact le_trans (limsup_le_limsup h_ev hcob hbdd) hP
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · exact Eventually.of_forall fun n ↦ ha.trans_le (zero_le : (0 : ℝ≥0∞) ≤ u n)
    · have hev := (tendsto_order.1 hμtend).2 b hb
      obtain ⟨m, hm⟩ := eventually_atTop.mp hev
      have hbd : atTop.IsBoundedUnder (· ≤ ·) u :=
        isBoundedUnder_of ⟨1, fun n ↦ prob_le_one⟩
      exact eventually_lt_of_limsup_lt (lt_of_le_of_lt (hlimsup m) (hm m le_rfl)) hbd
  simpa only [u, hmap] using hu_tend

end Kallenberg.Internal.FunctionalConvergence.EscapingState

universe v w

namespace Kallenberg.Internal.FunctionalConvergence

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

private lemma exp_neg_mem_Icc (t : ℝ≥0) : Real.exp (-(t : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  have h : -(t : ℝ) ≤ 0 := neg_nonpos.mpr t.coe_nonneg
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr h

private noncomputable def escapingOp (n : ℕ) (t : ℝ≥0) : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ) :=
  (EscapingState.exists_rowOperator n (Real.exp (-(t : ℝ))) (exp_neg_mem_Icc t)).choose

private lemma escapingOp_apply (n : ℕ) (t : ℝ≥0) (f : C₀(ℕ, ℝ)) (k : ℕ) :
    escapingOp n t f k =
      if k = n then Real.exp (-(t : ℝ)) * f n + (1 - Real.exp (-(t : ℝ))) * f 0 else f k :=
  (EscapingState.exists_rowOperator n (Real.exp (-(t : ℝ))) (exp_neg_mem_Icc t)).choose_spec.1 f k

private lemma escapingOp_apply_at (n : ℕ) (t : ℝ≥0) (f : C₀(ℕ, ℝ)) :
    escapingOp n t f n = Real.exp (-(t : ℝ)) * f n + (1 - Real.exp (-(t : ℝ))) * f 0 := by
  rw [escapingOp_apply]
  simp

private lemma escapingOp_apply_of_ne (n : ℕ) (t : ℝ≥0) (f : C₀(ℕ, ℝ)) {k : ℕ} (hk : k ≠ n) :
    escapingOp n t f k = f k := by
  rw [escapingOp_apply]
  simp [hk]

private lemma escapingOp_apply_zero (n : ℕ) (t : ℝ≥0) (f : C₀(ℕ, ℝ)) :
    escapingOp n t f 0 = f 0 := by
  rw [escapingOp_apply]
  by_cases h : (0 : ℕ) = n
  · have hn : n = 0 := h.symm
    rw [hn]
    simp
    ring
  · simp [h]

private lemma escapingOp_norm_le_one (n : ℕ) (t : ℝ≥0) : ‖escapingOp n t‖ ≤ 1 :=
  (EscapingState.exists_rowOperator n (Real.exp (-(t : ℝ))) (exp_neg_mem_Icc t)).choose_spec.2

private lemma isFellerSemigroup_escapingOp (n : ℕ) : IsFellerSemigroup (escapingOp n) := by
  refine { zero := ?_, add := ?_, nonneg := ?_, norm_le_one := ?_, tendsto_zero := ?_ }
  · ext f k
    change escapingOp n 0 f k = f k
    by_cases hk : k = n
    · rw [hk, escapingOp_apply_at]
      simp
    · rw [escapingOp_apply_of_ne n 0 f hk]
  · intro s t
    ext f k
    change escapingOp n (s + t) f k = escapingOp n s (escapingOp n t f) k
    by_cases hk : k = n
    · rw [hk]
      rw [escapingOp_apply_at n (s + t) f,
        escapingOp_apply_at n s (escapingOp n t f),
        escapingOp_apply_at n t f,
        escapingOp_apply_zero n t f]
      have hexp : Real.exp (-↑(s + t)) = Real.exp (-↑s) * Real.exp (-↑t) := by
        rw [NNReal.coe_add, neg_add, Real.exp_add]
      rw [hexp]
      ring
    · rw [escapingOp_apply_of_ne n (s + t) f hk,
        escapingOp_apply_of_ne n s (escapingOp n t f) hk,
        escapingOp_apply_of_ne n t f hk]
  · intro t f hf k
    by_cases hk : k = n
    · rw [hk, escapingOp_apply_at]
      have hp0 : 0 ≤ Real.exp (-(t : ℝ)) := (exp_neg_mem_Icc t).1
      have hp1 : 0 ≤ 1 - Real.exp (-(t : ℝ)) := sub_nonneg.mpr (exp_neg_mem_Icc t).2
      exact add_nonneg (mul_nonneg hp0 (hf n)) (mul_nonneg hp1 (hf 0))
    · rw [escapingOp_apply_of_ne n t f hk]
      exact hf k
  · intro t
    exact escapingOp_norm_le_one n t
  · intro f k
    by_cases hk : k = n
    · rw [hk]
      have h_exp : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ))) (𝓝 0) (𝓝 1) := by
        have hc : Continuous fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) :=
          Real.continuous_exp.comp (continuous_neg.comp continuous_subtype_val)
        simpa using hc.tendsto (0 : ℝ≥0)
      have hlim : Tendsto (fun t : ℝ≥0 ↦
          Real.exp (-(t : ℝ)) * f n + (1 - Real.exp (-(t : ℝ))) * f 0) (𝓝 0) (𝓝 (f n)) := by
        have h1 : Tendsto (fun _ : ℝ≥0 ↦ (1 : ℝ)) (𝓝 0) (𝓝 1) := tendsto_const_nhds
        have h := (h_exp.mul_const (f n)).add ((h1.sub h_exp).mul_const (f 0))
        simpa using h
      exact Filter.Tendsto.congr' (Eventually.of_forall fun t => (escapingOp_apply_at n t f).symm) hlim
    · have hfun : (fun t : ℝ≥0 ↦ escapingOp n t f k) = fun _ => f k := by
        funext t
        exact escapingOp_apply_of_ne n t f hk
      rw [hfun]
      exact tendsto_const_nhds

private lemma isFellerSemigroup_id :
    IsFellerSemigroup (fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) := by
  refine { zero := rfl, add := ?_, nonneg := ?_, norm_le_one := ?_, tendsto_zero := ?_ }
  · intro s t
    ext f
    simp
  · intro t f hf x
    simpa using hf x
  · intro t
    simpa using (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := C₀(ℕ, ℝ)))
  · intro f x
    simp

private noncomputable def zeroIndicator : C₀(ℕ, ℝ) where
  toFun := fun k ↦ if k = 0 then (1 : ℝ) else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    have hf : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) (Filter.cocompact ℕ) (𝓝 0) := tendsto_const_nhds
    rw [Filter.cocompact_eq_cofinite ℕ] at hf ⊢
    refine Filter.Tendsto.congr' ?_ hf
    filter_upwards [Filter.eventually_cofinite_ne 0] with k hk
    simp [hk]

private lemma zeroIndicator_apply (k : ℕ) :
    zeroIndicator k = if k = 0 then (1 : ℝ) else 0 := rfl

private noncomputable def constPath (x : OnePoint ℕ) : CadlagMap ℝ≥0 (OnePoint ℕ) :=
  ⟨fun _ ↦ x, IsCadlag.const⟩

private lemma continuous_constPath :
    Continuous (constPath : OnePoint ℕ → CadlagMap ℝ≥0 (OnePoint ℕ)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (OnePoint ℕ)
  change Tendsto constPath (𝓝 x) (𝓝 (constPath x))
  refine (Kallenberg.tendsto_cadlagMap_iff_exists_orderIso (T := ℝ≥0) (E := OnePoint ℕ)).mpr
    ⟨fun _ ↦ OrderIso.refl ℝ≥0, ?_, ?_⟩
  · intro u hu y
    exact ⟨Set.univ, univ_mem, Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu⟩
  · have hid : Tendsto (id : OnePoint ℕ → OnePoint ℕ) (𝓝 x) (𝓝 x) := tendsto_id
    have h := hid.tendstoUniformly_const (α := ℝ≥0)
    simpa [constPath] using h.tendstoLocallyUniformly

private lemma not_tendsto_escapingOp :
    ∀ t : ℝ≥0, 0 < t → ¬ Tendsto (fun n ↦ escapingOp n t zeroIndicator) atTop (𝓝 zeroIndicator) := by
  intro t ht hconv
  have hc_pos : 0 < 1 - Real.exp (-(t : ℝ)) := by
    have he : Real.exp (-(t : ℝ)) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by
        have : (0 : ℝ) < (t : ℝ) := ht
        linarith)
    linarith
  have hnorm : Tendsto (fun n ↦ ‖escapingOp n t zeroIndicator - zeroIndicator‖) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ escapingOp n t zeroIndicator - zeroIndicator) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ ↦ zeroIndicator) atTop (𝓝 zeroIndicator) :=
        tendsto_const_nhds
      simpa using hconv.sub hconst
    exact tendsto_zero_iff_norm_tendsto_zero.mp hsub
  have hev : ∀ᶠ n in atTop,
      1 - Real.exp (-(t : ℝ)) ≤ ‖escapingOp n t zeroIndicator - zeroIndicator‖ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hdiff : (escapingOp n t zeroIndicator - zeroIndicator) n = 1 - Real.exp (-(t : ℝ)) := by
      change escapingOp n t zeroIndicator n - zeroIndicator n = _
      rw [escapingOp_apply_at n t zeroIndicator]
      simp [zeroIndicator_apply, hn0]
    calc
      1 - Real.exp (-(t : ℝ)) = ‖(escapingOp n t zeroIndicator - zeroIndicator) n‖ := by
        rw [hdiff, Real.norm_eq_abs, abs_of_pos hc_pos]
      _ ≤ ‖escapingOp n t zeroIndicator - zeroIndicator‖ :=
        Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty
          (escapingOp n t zeroIndicator - zeroIndicator) n
  have hsmall : ∀ᶠ n in atTop,
      ‖escapingOp n t zeroIndicator - zeroIndicator‖ < (1 - Real.exp (-(t : ℝ))) / 2 :=
    (tendsto_order.1 hnorm).2 _ (half_pos hc_pos)
  obtain ⟨n, hn1, hn2⟩ := (hev.and hsmall).exists
  linarith

private lemma canonical_paths_tendsto [MeasurableSpace (OnePoint ℕ)] [BorelSpace (OnePoint ℕ)]
    {Qn : ℕ → Kernel (OnePoint ℕ) (FellerPath ℕ)}
    (hQn : ∀ n, IsFellerFamily (escapingOp n) (Qn n))
    {Q : Kernel (OnePoint ℕ) (FellerPath ℕ)}
    (hQ : IsFellerFamily (fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) Q)
    [∀ n, IsMarkovKernel (Qn n)] [IsMarkovKernel Q]
    (ν : ℕ → Measure (OnePoint ℕ)) (ν' : Measure (OnePoint ℕ))
    [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ν']
    (hνA : ∀ n, ∀ᵐ x ∂ν n, x ∈ Set.range ((↑) : ℕ → OnePoint ℕ))
    (hν'A : ∀ᵐ x ∂ν', x ∈ Set.range ((↑) : ℕ → OnePoint ℕ))
    (hνconv : TendstoInDistribution (fun _ x ↦ x) atTop (fun x ↦ x) ν ν') :
    TendstoInDistribution (fun _ (x : FellerPath ℕ) ↦
        (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint ℕ))) atTop
      (fun x : FellerPath ℕ ↦ ⟨x.1, x.2.isCadlag⟩)
      (fun n ↦ (ν n).bind (Qn n)) (ν'.bind Q) := by
  classical
  let toCad : FellerPath ℕ → CadlagMap ℝ≥0 (OnePoint ℕ) :=
    fun x ↦ ⟨x.1, x.2.isCadlag⟩
  have htoCad : Measurable toCad := CanonicalPaths.measurable_fellerPathToCadlag
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto (𝕜 := ℝ)
    (fun n ↦ htoCad.aemeasurable) htoCad.aemeasurable]
  intro g
  let A : ℕ → ℝ := fun n ↦ ∫ y, g (toCad y) ∂((ν n).bind (Qn n))
  let B : ℕ → ℝ := fun n ↦ ∫ x, g (constPath x) ∂ν n
  let C : ℝ := ∫ x, g (constPath x) ∂ν'
  let inner : ℕ → OnePoint ℕ → ℝ :=
    fun n x ↦ ∫ y, g (toCad y) ∂(Qn n x)
  let innerQ : OnePoint ℕ → ℝ := fun x ↦ ∫ y, g (toCad y) ∂(Q x)
  have hgbound : ∀ z : CadlagMap ℝ≥0 (OnePoint ℕ), |g z| ≤ ‖g‖ := fun z ↦ by
    simpa [Real.norm_eq_abs] using g.norm_coe_le_norm z
  have hgi (μ : Measure (FellerPath ℕ)) [IsProbabilityMeasure μ] :
      Integrable (fun y ↦ g (toCad y)) μ := by
    refine Integrable.of_bound ?_ ‖g‖ (ae_of_all _ fun y ↦ ?_)
    · exact ((g.continuous.measurable.comp htoCad).aestronglyMeasurable)
    · simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (toCad y)
  have hinner_bound (n : ℕ) (x : OnePoint ℕ) : |inner n x| ≤ ‖g‖ := by
    calc
      |inner n x| ≤ ∫ y, |g (toCad y)| ∂(Qn n x) := abs_integral_le_integral_abs
      _ ≤ ∫ y, ‖g‖ ∂(Qn n x) := by
        apply integral_mono_of_nonneg (ae_of_all _ fun y ↦ abs_nonneg _) (integrable_const ‖g‖)
        filter_upwards with y
        simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (toCad y)
      _ = ‖g‖ := by simp
  have hinnerQ_bound (x : OnePoint ℕ) : |innerQ x| ≤ ‖g‖ := by
    calc
      |innerQ x| ≤ ∫ y, |g (toCad y)| ∂(Q x) := abs_integral_le_integral_abs
      _ ≤ ∫ y, ‖g‖ ∂(Q x) := by
        apply integral_mono_of_nonneg (ae_of_all _ fun y ↦ abs_nonneg _) (integrable_const ‖g‖)
        filter_upwards with y
        simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (toCad y)
      _ = ‖g‖ := by simp
  have hinner_meas (n : ℕ) : Measurable (inner n) := by
    have hgmeas : StronglyMeasurable (fun y : FellerPath ℕ ↦ g (toCad y)) :=
      (g.continuous.measurable.comp htoCad).stronglyMeasurable
    simpa [inner] using (hgmeas.integral_kernel (κ := Qn n)).measurable
  have hinnerQ_meas : Measurable innerQ := by
    have hgmeas : StronglyMeasurable (fun y : FellerPath ℕ ↦ g (toCad y)) :=
      (g.continuous.measurable.comp htoCad).stronglyMeasurable
    simpa [innerQ] using (hgmeas.integral_kernel (κ := Q)).measurable
  have hQn_const (n k : ℕ) (hk : k ≠ n) :
      inner n (k : OnePoint ℕ) = g (constPath (k : OnePoint ℕ)) := by
    have hT : ∀ t (f : C₀(ℕ, ℝ)), escapingOp n t f k = f k := by
      intro t f
      exact escapingOp_apply_of_ne n t f hk
    have hAbs : IsAbsorbingState (Qn n (k : OnePoint ℕ)) (k : OnePoint ℕ) :=
      ((Kallenberg.isAbsorbingState_tfae (hQn n) k).out 3 1).1 hT
    have hae : ∀ᵐ y ∂(Qn n (k : OnePoint ℕ)),
        g (toCad y) = g (constPath (k : OnePoint ℕ)) := by
      filter_upwards [hAbs] with y hy
      have hy_eq : toCad y = constPath (k : OnePoint ℕ) := by
        apply CadlagMap.ext
        intro t
        exact hy t
      rw [hy_eq]
    change (∫ y, g (toCad y) ∂(Qn n (k : OnePoint ℕ))) = _
    rw [integral_congr_ae hae]
    simp
  have hQ_const (k : ℕ) :
      innerQ (k : OnePoint ℕ) = g (constPath (k : OnePoint ℕ)) := by
    have hT : ∀ t : ℝ≥0, ∀ f : C₀(ℕ, ℝ),
        ((fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) t) f k = f k := by
      intro t f
      rfl
    have hAbs : IsAbsorbingState (Q (k : OnePoint ℕ)) (k : OnePoint ℕ) :=
      ((Kallenberg.isAbsorbingState_tfae hQ k).out 3 1).1 hT
    have hae : ∀ᵐ y ∂(Q (k : OnePoint ℕ)),
        g (toCad y) = g (constPath (k : OnePoint ℕ)) := by
      filter_upwards [hAbs] with y hy
      have hy_eq : toCad y = constPath (k : OnePoint ℕ) := by
        apply CadlagMap.ext
        intro t
        exact hy t
      rw [hy_eq]
    change (∫ y, g (toCad y) ∂(Q (k : OnePoint ℕ))) = _
    rw [integral_congr_ae hae]
    simp
  have hpoint_exc (n : ℕ) :
      |inner n (n : OnePoint ℕ) - g (constPath (n : OnePoint ℕ))| ≤ 2 * ‖g‖ := by
    have hgconst : |g (constPath (n : OnePoint ℕ))| ≤ ‖g‖ := hgbound _
    calc
      |inner n (n : OnePoint ℕ) - g (constPath (n : OnePoint ℕ))| ≤
          |inner n (n : OnePoint ℕ)| + |g (constPath (n : OnePoint ℕ))| := by
            simpa [sub_eq_add_neg] using abs_add_le (inner n (n : OnePoint ℕ))
              (-(g (constPath (n : OnePoint ℕ))))
      _ ≤ ‖g‖ + ‖g‖ := add_le_add (hinner_bound n _) hgconst
      _ = 2 * ‖g‖ := by ring
  have hpoint (n : ℕ) (k : ℕ) :
      |inner n (k : OnePoint ℕ) - g (constPath (k : OnePoint ℕ))| ≤
        if k = n then 2 * ‖g‖ else 0 := by
    by_cases hk : k = n
    · simpa [hk] using hpoint_exc n
    · have heq := hQn_const n k hk
      simp [hk, heq]
  have hinner_int (n : ℕ) : Integrable (inner n) (ν n) :=
    Integrable.of_bound (hinner_meas n).aestronglyMeasurable ‖g‖ (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using hinner_bound n x)
  have hgconst_int (n : ℕ) : Integrable (fun x : OnePoint ℕ ↦ g (constPath x)) (ν n) := by
    refine Integrable.of_bound ?_ ‖g‖ (ae_of_all _ fun x ↦ ?_)
    · exact ((g.continuous.measurable.comp continuous_constPath.measurable).aestronglyMeasurable)
    · simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (constPath x)
  have hA_eq (n : ℕ) :
      A n = ∫ x, inner n x ∂ν n := by
    exact Kallenberg.Internal.LimitTheorems.integral_bind_kernel (ν n) (Qn n)
      (fun y ↦ g (toCad y)) (hgi ((ν n).bind (Qn n)))
  have hA_sub_B (n : ℕ) :
      A n - B n = ∫ x, (inner n x - g (constPath x)) ∂ν n := by
    rw [hA_eq n]
    exact (integral_sub (hinner_int n) (hgconst_int n)).symm
  have herr (n : ℕ) :
      |A n - B n| ≤ 2 * ‖g‖ * (ν n).real {x | x = (n : OnePoint ℕ)} := by
    rw [hA_sub_B n]
    have hpoint_ae : ∀ᵐ x ∂ν n,
        |inner n x - g (constPath x)| ≤
          ({x | x = (n : OnePoint ℕ)}.indicator (fun _ : OnePoint ℕ ↦ 2 * ‖g‖) x) := by
      filter_upwards [hνA n] with x hx
      rcases hx with ⟨k, rfl⟩
      have h := hpoint n k
      by_cases hk : k = n
      · simpa [hk, Set.indicator] using h
      · simpa [hk, Set.indicator] using h
    have hind_int : Integrable
        ({x | x = (n : OnePoint ℕ)}.indicator (fun _ : OnePoint ℕ ↦ 2 * ‖g‖)) (ν n) := by
      have hmeas : Measurable
          ({x | x = (n : OnePoint ℕ)}.indicator (fun _ : OnePoint ℕ ↦ 2 * ‖g‖)) :=
        measurable_const.indicator (measurableSet_singleton _)
      refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * ‖g‖) (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ {x | x = (n : OnePoint ℕ)}
      · rw [Set.indicator_of_mem hx]
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖g‖)]
      · rw [Set.indicator_of_notMem hx]
        simp
    calc
      |∫ x, (inner n x - g (constPath x)) ∂ν n| ≤
          ∫ x, |inner n x - g (constPath x)| ∂ν n := abs_integral_le_integral_abs
      _ ≤ ∫ x, ({x | x = (n : OnePoint ℕ)}.indicator (fun _ : OnePoint ℕ ↦ 2 * ‖g‖) x) ∂ν n :=
        integral_mono_of_nonneg (ae_of_all _ fun x ↦ abs_nonneg _) hind_int hpoint_ae
      _ = (ν n).real {x | x = (n : OnePoint ℕ)} • (2 * ‖g‖) :=
        integral_indicator_const _ (measurableSet_singleton _)
      _ = 2 * ‖g‖ * (ν n).real {x | x = (n : OnePoint ℕ)} := by
        rw [smul_eq_mul]
        ring
  have hA'_eq : (∫ y, g (toCad y) ∂(ν'.bind Q)) = C := by
    rw [Kallenberg.Internal.LimitTheorems.integral_bind_kernel (ν') Q
      (fun y ↦ g (toCad y)) (hgi (ν'.bind Q))]
    change (∫ x, innerQ x ∂ν') = ∫ x, g (constPath x) ∂ν'
    apply integral_congr_ae
    filter_upwards [hν'A] with x hx
    rcases hx with ⟨k, rfl⟩
    exact hQ_const k
  have hB_tend : Tendsto B atTop (𝓝 C) := by
    have hconv := (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto
      (𝕜 := ℝ) (X := fun _ (x : OnePoint ℕ) ↦ x) (Z := fun (x : OnePoint ℕ) ↦ x)
      (μ := ν) (μ' := ν') (fun _ ↦ measurable_id.aemeasurable)
      measurable_id.aemeasurable).1 hνconv
    let constMap : C(OnePoint ℕ, CadlagMap ℝ≥0 (OnePoint ℕ)) :=
      ⟨constPath, continuous_constPath⟩
    let hg : OnePoint ℕ →ᵇ ℝ := g.compContinuous constMap
    have h := hconv hg
    change Tendsto (fun n ↦ ∫ x, g (constPath x) ∂ν n) atTop
      (𝓝 (∫ x, g (constPath x) ∂ν'))
    simpa [hg, constMap] using h
  have hrare_enn :
      Tendsto (fun n ↦ (ν n : Measure (OnePoint ℕ)) {x | x = (n : OnePoint ℕ)}) atTop (𝓝 0) := by
    exact EscapingState.tendsto_measure_singleton_nat_atTop (Ω := fun _ ↦ OnePoint ℕ) (m := fun _ ↦ inferInstance)
      (P := fun n ↦ (ν n : Measure (OnePoint ℕ))) (W := fun _ x ↦ x)
      (D := OnePoint ℕ) (q := (ν' : Measure (OnePoint ℕ))) (V := fun x ↦ x)
      hνconv hν'A
  have hrare_real :
      Tendsto (fun n ↦ (ν n).real {x | x = (n : OnePoint ℕ)}) atTop (𝓝 0) := by
    have hf : ∀ n, ((ν n : Measure (OnePoint ℕ)) {x | x = (n : OnePoint ℕ)}) ≠ ∞ :=
      fun n ↦ measure_ne_top _ _
    have h := (ENNReal.tendsto_toReal_iff hf ENNReal.zero_ne_top).2 hrare_enn
    simpa [Measure.real_def] using h
  have hA_tend : Tendsto A atTop (𝓝 C) := by
    have h_e_tend : Tendsto
        (fun n ↦ 2 * ‖g‖ * (ν n).real {x | x = (n : OnePoint ℕ)}) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds.mul hrare_real :
        Tendsto (fun n ↦ 2 * ‖g‖ * (ν n).real {x | x = (n : OnePoint ℕ)}) atTop
          (𝓝 (2 * ‖g‖ * 0)))
      simpa using h
    have hconstC : Tendsto (fun _ : ℕ ↦ C) atTop (𝓝 C) := tendsto_const_nhds
    have hB_sub : Tendsto (fun n ↦ |B n - C|) atTop (𝓝 0) := by
      have h := (hB_tend.sub hconstC).abs
      simpa using h
    have h_rhs : Tendsto
        (fun n ↦ 2 * ‖g‖ * (ν n).real {x | x = (n : OnePoint ℕ)} + |B n - C|)
        atTop (𝓝 0) := by
      simpa using h_e_tend.add hB_sub
    have h_abs_le : ∀ n, |A n - C| ≤
        2 * ‖g‖ * (ν n).real {x | x = (n : OnePoint ℕ)} + |B n - C| := by
      intro n
      have htri : |A n - C| ≤ |A n - B n| + |B n - C| := by
        have h := abs_add_le (A n - B n) (B n - C)
        have heq : (A n - B n) + (B n - C) = A n - C := by ring
        rwa [heq] at h
      exact htri.trans (add_le_add (herr n) le_rfl)
    have hsq : Tendsto (fun n ↦ |A n - C|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
        (fun n ↦ abs_nonneg _) h_abs_le
    have hsub : Tendsto (fun n ↦ A n - C) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      exact hsq
    have h := hsub.add hconstC
    simpa using h
  change Tendsto A atTop (𝓝 (∫ y, g (toCad y) ∂(ν'.bind Q)))
  rw [hA'_eq]
  exact hA_tend

/-- A counterexample for the reading of [kallenberg2021], Theorem 17.25, in which path convergence
tested on initial laws in `S` implies semigroup convergence in norm. On `S = ℕ`, let the `n`-th
process wait at `n` for an exponential time of rate `1` and then jump to `0`, with every other state
absorbing. The limiting process is constant in time. When the initial laws converge in `ℕ`, the
probability of starting at `n` tends to `0` and the paths converge in distribution for the Skorohod
topology. For `f = 1_{0}` and `n ≥ 1`, `‖Tn n t f - f‖ = 1 - e^{-t}`, so norm convergence fails for
every `t > 0`. -/
theorem exists_fellerPathsTendstoFrom_range_and_not_tendsto [MeasurableSpace (OnePoint ℕ)] [BorelSpace (OnePoint ℕ)] :
    ∃ Tn : ℕ → ℝ≥0 → C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ),
      (∀ n t f k, Tn n t f k = if k = n then Real.exp (-t) * f n + (1 - Real.exp (-t)) * f 0 else f k) ∧
        (∀ n, IsFellerSemigroup (Tn n)) ∧ IsFellerSemigroup (fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) ∧
          FellerPathsTendstoFrom.{0, v, w} (Set.range ((↑) : ℕ → OnePoint ℕ)) Tn (fun _ ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) ∧
            ∃ f : C₀(ℕ, ℝ), ∀ t, 0 < t → ¬ Tendsto (fun n ↦ Tn n t f) atTop (𝓝 f) := by
  classical
  choose Qn hQn using fun n ↦
    (Kallenberg.existsUnique_isFellerFamily (isFellerSemigroup_escapingOp n)).exists
  obtain ⟨Q, hQ⟩ :=
    (Kallenberg.existsUnique_isFellerFamily isFellerSemigroup_id).exists
  have hQn_markov : ∀ n, IsMarkovKernel (Qn n) := fun n ↦
    (Kallenberg.isMarkovKernel_of_isFellerFamily (hQn n)).1
  have hQ_markov : IsMarkovKernel Q :=
    (Kallenberg.isMarkovKernel_of_isFellerFamily hQ).1
  have hFeller : FellerPathsTendstoFrom.{0, v, w}
      (Set.range ((↑) : ℕ → OnePoint ℕ)) escapingOp
      (fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) := by
    refine (Kallenberg.Internal.FunctionalConvergence.fellerPathsTendstoFrom_iff_canonical
      (Qn := Qn) (Q := Q) hQn hQ (OnePoint.isOpen_range_coe.measurableSet)).2 ?_
    intro ν ν' hνprob hν'prob hνA hν'A hνconv
    exact canonical_paths_tendsto hQn hQ ν ν' hνA hν'A hνconv
  refine ⟨escapingOp, ?_, ?_, ?_, hFeller, zeroIndicator, not_tendsto_escapingOp⟩
  · intro n t f k
    exact escapingOp_apply n t f k
  · intro n
    exact isFellerSemigroup_escapingOp n
  · exact isFellerSemigroup_id

end Kallenberg.Internal.FunctionalConvergence
