/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.IntegralInProbability
public import Kallenberg.Internal.PointProcesses.PoissonMoments
public import Kallenberg.Internal.PointProcesses.SymmetrizedIntegralBounds
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.ProbabilityIntegralChecks
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # SymmetrizedIntegral

Convergence in probability of symmetrized elementary integrals and the corresponding existence
criterion. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Complex

namespace Kallenberg.Internal.PointProcesses

private lemma cauchySeq_symmetrized_toLp {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω}
    {ξ ξ' : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] {f : S → ℝ}
    (hξ : IsPoissonProcess ξ μ P) (hξ' : IsPoissonProcess ξ' μ P)
    {v : ℕ → S → ℝ} (hv : ∀ n, IsElementaryAbsLE f (v n))
    (hD : Tendsto (fun p : ℕ × ℕ => ∫ s, (v p.1 s - v p.2 s) ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ L : ℕ → Lp ℝ 2 P, CauchySeq L ∧
      ∀ n, (L n : Ω → ℝ) =ᵐ[P] elementaryIntegral ξ ξ' (v n) := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hξ'b := ae_isBoundedlyFinite_of_isPoissonProcess hξ'
  let L : ℕ → Lp ℝ 2 P := fun n => (integral_sq_symmetrized_elementary_le hξ hξ' (hv n)).1.toLp _
  have hL (n : ℕ) : (L n : Ω → ℝ) =ᵐ[P] elementaryIntegral ξ ξ' (v n) :=
    (integral_sq_symmetrized_elementary_le hξ hξ' (hv n)).1.coeFn_toLp
  refine ⟨L, ?_, hL⟩
  apply cauchySeq_iff_tendsto_dist_atTop_0.2
  have hdist (p : ℕ × ℕ) : dist (L p.1) (L p.2) ^ 2 ≤
      4 * ∫ s, (v p.1 s - v p.2 s) ^ 2 ∂μ := by
    have hcoe : ((L p.1 : Ω → ℝ) - (L p.2 : Ω → ℝ)) =ᵐ[P]
        elementaryIntegral ξ ξ' (v p.1) - elementaryIntegral ξ ξ' (v p.2) := (hL p.1).sub (hL p.2)
    have hsub := elementaryIntegral_sub hξ.measurable hξ'.measurable hξb hξ'b (hv p.1) (hv p.2)
    have heq : eLpNorm ((L p.1 : Ω → ℝ) - (L p.2 : Ω → ℝ)) 2 P =
        eLpNorm (elementaryIntegral ξ ξ' (v p.1 - v p.2)) 2 P := by
      apply eLpNorm_congr_ae
      exact hcoe.trans (hsub.mono fun ω hω => hω.symm)
    have hb := eLpNorm_symmetrized_elementary_sq_le hξ hξ' (isElementaryAbsLE_sub (hv p.1) (hv p.2))
    rw [← heq] at hb
    rw [Lp.dist_def, ← ENNReal.toReal_pow]
    have hr := (ENNReal.toReal_le_toReal (hb.trans_lt ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).2 hb
    have h0 : 0 ≤ 4 * ∫ s, (v p.1 s - v p.2 s) ^ 2 ∂μ := by positivity
    simp only [Pi.sub_apply] at hr
    rw [ENNReal.toReal_ofReal h0] at hr
    exact hr
  have hsq : Tendsto (fun p : ℕ × ℕ => dist (L p.1) (L p.2) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun p => sq_nonneg _) hdist (by simpa using hD.const_mul 4)
  have ht := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using ht

/-- If `g` is an elementary bound for `F` and `|F| ≤ |G|` pointwise, then `g` is an elementary bound
for `G`. -/
lemma IsElementaryAbsLE.mono {S : Type*} [MeasurableSpace S] [Bornology S]
    {F G g : S → ℝ} (hg : IsElementaryAbsLE F g) (hFG : ∀ s, |F s| ≤ |G s|) :
    IsElementaryAbsLE G g :=
  ⟨hg.measurable, hg.exists_abs_le, hg.isBounded_support,
    fun s => (hg.abs_le_abs s).trans (hFG s)⟩

/-- Indicators of an elementary bound remain an elementary bound for the indicator of `f`. -/
lemma isElementaryAbsLE_indicator {S : Type*} [MeasurableSpace S] [Bornology S]
    {f g : S → ℝ} {B : Set S} (hB : MeasurableSet B) (hg : IsElementaryAbsLE f g) :
    IsElementaryAbsLE (B.indicator f) (B.indicator g) := by
  obtain ⟨C, hC⟩ := hg.exists_abs_le
  refine ⟨hg.measurable.indicator hB, ⟨C, fun s => ?_⟩, ?_, ?_⟩
  · by_cases hs : s ∈ B
    · simpa [Set.indicator_of_mem hs] using hC s
    · simp only [Set.indicator_of_notMem hs, abs_zero]
      exact (abs_nonneg (g s)).trans (hC s)
  · apply hg.isBounded_support.subset
    intro s hs
    simp only [Function.mem_support] at hs ⊢
    intro hgs
    apply hs
    simp [hgs]
  · intro s
    by_cases hs : s ∈ B
    · simpa [Set.indicator_of_mem hs] using hg.abs_le_abs s
    · simp [Set.indicator_of_notMem hs]

/-- An elementary approximation of `f` restricts to an elementary approximation of the indicator of
`f`. -/
lemma isElementaryApprox_indicator {S : Type*} [MeasurableSpace S] [Bornology S]
    {f : S → ℝ} {u : ℕ → S → ℝ} {B : Set S} (hB : MeasurableSet B)
    (hu : IsElementaryApprox f u) :
    IsElementaryApprox (B.indicator f) (fun n => B.indicator (u n)) := by
  refine ⟨fun n => isElementaryAbsLE_indicator hB (hu.isElementaryAbsLE n), fun s => ?_⟩
  by_cases hs : s ∈ B
  · simpa [Set.indicator_of_mem hs] using hu.tendsto s
  · simp [Set.indicator_of_notMem hs]

/-- The sum of two sequences converging in measure converges in measure to the sum of their limits.
-/
lemma tendstoInMeasure_add_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : ℕ → Ω → ℝ} {U V : Ω → ℝ}
    (hu : TendstoInMeasure P u atTop U) (hv : TendstoInMeasure P v atTop V) :
    TendstoInMeasure P (fun n ω => u n ω + v n ω) atTop (fun ω => U ω + V ω) := by
  rw [tendstoInMeasure_iff_norm] at hu hv ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hu' := hu (ε / 2) hε2
  have hv' := hv (ε / 2) hε2
  have hbound (n : ℕ) : P {ω | ε ≤ ‖(u n ω + v n ω) - (U ω + V ω)‖} ≤
      P {ω | ε / 2 ≤ ‖u n ω - U ω‖} + P {ω | ε / 2 ≤ ‖v n ω - V ω‖} := by
    have hsub : {ω | ε ≤ ‖(u n ω + v n ω) - (U ω + V ω)‖} ⊆
        {ω | ε / 2 ≤ ‖u n ω - U ω‖} ∪ {ω | ε / 2 ≤ ‖v n ω - V ω‖} := by
      intro ω hω
      by_cases h₁ : ω ∈ {ω | ε / 2 ≤ ‖u n ω - U ω‖}
      · exact Or.inl h₁
      · apply Or.inr
        by_contra h₂
        have h₁' : ‖u n ω - U ω‖ < ε / 2 := lt_of_not_ge h₁
        have h₂' : ‖v n ω - V ω‖ < ε / 2 := lt_of_not_ge h₂
        have htri : ‖(u n ω + v n ω) - (U ω + V ω)‖ ≤
            ‖u n ω - U ω‖ + ‖v n ω - V ω‖ := by
          rw [show (u n ω + v n ω) - (U ω + V ω) = (u n ω - U ω) + (v n ω - V ω) by abel]
          exact norm_add_le _ _
        change ε ≤ ‖(u n ω + v n ω) - (U ω + V ω)‖ at hω
        linarith
    exact (measure_mono hsub).trans (measure_union_le _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hu'.add hv') (Filter.Eventually.of_forall fun n => bot_le)
    (Filter.Eventually.of_forall hbound)

private lemma existsIntegralInProbability_symmetrized_of_lintegral_min_sq {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {P : Measure Ω} {ξ ξ' : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    {f : S → ℝ} (hξ : IsPoissonProcess ξ μ P) (hξ' : IsPoissonProcess ξ' μ P)
    (hf : Measurable f) (hmin : ∫⁻ s, ENNReal.ofReal (min (f s ^ 2) 1) ∂μ < ∞) :
    ExistsIntegralInProbability ξ ξ' f P := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hξ'b := ae_isBoundedlyFinite_of_isPoissonProcess hξ'
  rw [existsIntegralInProbability_iff_forall_exists hξ.measurable hξ'.measurable hξb hξ'b hf]
  intro u hu
  let B : Set S := {s | |f s| ≤ 1}
  let f₀ : S → ℝ := B.indicator f
  let f₁ : S → ℝ := Bᶜ.indicator f
  let v : ℕ → S → ℝ := fun n => B.indicator (u n)
  let w : ℕ → S → ℝ := fun n => Bᶜ.indicator (u n)
  have hB : MeasurableSet B := by
    exact measurableSet_le (by simpa only [Real.norm_eq_abs] using hf.norm) measurable_const
  have hv (n : ℕ) : IsElementaryAbsLE f₀ (v n) := isElementaryAbsLE_indicator hB (hu.isElementaryAbsLE n)
  have hw (n : ℕ) : IsElementaryAbsLE f₁ (w n) := isElementaryAbsLE_indicator hB.compl (hu.isElementaryAbsLE n)
  have hvA : IsElementaryApprox f₀ v := isElementaryApprox_indicator hB hu
  have hwA : IsElementaryApprox f₁ w := isElementaryApprox_indicator hB.compl hu
  have hf₀ : Measurable f₀ := hf.indicator hB
  have hf₁ : Measurable f₁ := hf.indicator hB.compl
  have hf₀sq : Integrable (fun s => f₀ s ^ 2) μ := by
    apply integrable_of_lintegral_toNNReal_abs_lt_top (hf₀.pow_const 2)
    have hle : (∫⁻ s, (Real.toNNReal |f₀ s ^ 2| : ℝ≥0∞) ∂μ) ≤
        ∫⁻ s, ENNReal.ofReal (min (f s ^ 2) 1) ∂μ := by
      apply lintegral_mono
      intro s
      change (Real.toNNReal |f₀ s ^ 2| : ℝ≥0∞) ≤ ENNReal.ofReal (min (f s ^ 2) 1)
      rw [abs_of_nonneg (sq_nonneg (f₀ s))]
      apply ENNReal.ofReal_le_ofReal
      by_cases hs : s ∈ B
      · have hs' : |f s| ≤ 1 := hs
        have hsq : f s ^ 2 ≤ 1 := by
          have h := (sq_le_sq₀ (abs_nonneg (f s)) zero_le_one).2 hs'
          rw [sq_abs] at h
          simpa using h
        simp [f₀, Set.indicator_of_mem hs, min_eq_left hsq]
      · have hs' : f₀ s = 0 := by simp [f₀, Set.indicator_of_notMem hs]
        simp [hs', le_min (sq_nonneg _) zero_le_one]
    exact hle.trans_lt hmin
  have hEpoint (s : S) : Tendsto (fun n => (v n s - f₀ s) ^ 2) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => f₀ s) atTop (𝓝 (f₀ s)) := tendsto_const_nhds
    have h0 : Tendsto (fun n => v n s - f₀ s) atTop (𝓝 0) := by
      simpa only [sub_self] using (hvA.tendsto s).sub hc
    simpa only [pow_two, zero_mul] using h0.mul h0
  have hEbound (n : ℕ) (s : S) : (v n s - f₀ s) ^ 2 ≤ 4 * f₀ s ^ 2 := by
    have habs : |v n s - f₀ s| ≤ |f₀ s| + |f₀ s| :=
      (abs_sub _ _).trans (add_le_add ((hv n).abs_le_abs s) le_rfl)
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity : (0 : ℝ) ≤ |f₀ s| + |f₀ s|)).2 habs
    calc
      _ = |v n s - f₀ s| ^ 2 := (sq_abs _).symm
      _ ≤ (|f₀ s| + |f₀ s|) ^ 2 := hsq
      _ = 4 * f₀ s ^ 2 := by ring_nf; rw [sq_abs]
  have hE : Tendsto (fun n => ∫ s, (v n s - f₀ s) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun s => 4 * f₀ s ^ 2)
      (fun n => (((hv n).measurable.sub hf₀).pow_const 2).aestronglyMeasurable)
      (hf₀sq.const_mul 4) (fun n => Filter.Eventually.of_forall fun s => by
        change |(v n s - f₀ s) ^ 2| ≤ 4 * f₀ s ^ 2
        rw [abs_of_nonneg (sq_nonneg (v n s - f₀ s))]
        exact hEbound n s)
      (Filter.Eventually.of_forall hEpoint)
    simpa using h
  have hInt (n : ℕ) : Integrable (fun s => (v n s - f₀ s) ^ 2) μ := by
    apply integrable_of_lintegral_toNNReal_abs_lt_top (f := fun s => (v n s - f₀ s) ^ 2)
      (((hv n).measurable.sub hf₀).pow_const 2)
    have hle : (∫⁻ s, (Real.toNNReal |(v n s - f₀ s) ^ 2| : ℝ≥0∞) ∂μ) ≤
        ∫⁻ s, ENNReal.ofReal (4 * f₀ s ^ 2) ∂μ := by
      apply lintegral_mono
      intro s
      change (Real.toNNReal |(v n s - f₀ s) ^ 2| : ℝ≥0∞) ≤ ENNReal.ofReal (4 * f₀ s ^ 2)
      rw [abs_of_nonneg (sq_nonneg (v n s - f₀ s))]
      exact ENNReal.ofReal_le_ofReal (hEbound n s)
    exact hle.trans_lt (by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf₀sq.const_mul 4)
        (Filter.Eventually.of_forall fun s => by positivity)]
      exact ENNReal.ofReal_lt_top)
  have hD : Tendsto (fun p : ℕ × ℕ => ∫ s, (v p.1 s - v p.2 s) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hpoint (p : ℕ × ℕ) (s : S) : (v p.1 s - v p.2 s) ^ 2 ≤
        2 * (v p.1 s - f₀ s) ^ 2 + 2 * (v p.2 s - f₀ s) ^ 2 := by
      nlinarith [sq_nonneg (v p.1 s + v p.2 s - 2 * f₀ s)]
    have hdiff (p : ℕ × ℕ) : Integrable (fun s => (v p.1 s - v p.2 s) ^ 2) μ := by
      have hmem₁ : MemLp (fun s => v p.1 s - f₀ s) 2 μ :=
        (memLp_two_iff_integrable_sq (((hv p.1).measurable.sub hf₀).aestronglyMeasurable)).2 (hInt p.1)
      have hmem₂ : MemLp (fun s => v p.2 s - f₀ s) 2 μ :=
        (memLp_two_iff_integrable_sq (((hv p.2).measurable.sub hf₀).aestronglyMeasurable)).2 (hInt p.2)
      have h := (hmem₁.sub hmem₂).integrable_sq
      convert h using 1
      funext s
      change (v p.1 s - v p.2 s) ^ 2 = ((v p.1 s - f₀ s) - (v p.2 s - f₀ s)) ^ 2
      congr 1
      ring
    have hbound (p : ℕ × ℕ) : (∫ s, (v p.1 s - v p.2 s) ^ 2 ∂μ) ≤
        2 * (∫ s, (v p.1 s - f₀ s) ^ 2 ∂μ) + 2 * ∫ s, (v p.2 s - f₀ s) ^ 2 ∂μ := by
      calc
        _ ≤ ∫ s, (2 * (v p.1 s - f₀ s) ^ 2 + 2 * (v p.2 s - f₀ s) ^ 2) ∂μ :=
          integral_mono (hdiff p) (((hInt p.1).const_mul 2).add ((hInt p.2).const_mul 2)) (hpoint p)
        _ = _ := by
          rw [integral_add ((hInt p.1).const_mul 2) ((hInt p.2).const_mul 2),
            integral_const_mul, integral_const_mul]
    apply squeeze_zero (fun p => integral_nonneg fun s => sq_nonneg _) hbound
    rw [← prod_atTop_atTop_eq]
    have h₁ : Tendsto (fun p : ℕ × ℕ => ∫ s, (v p.1 s - f₀ s) ^ 2 ∂μ)
        (atTop ×ˢ atTop) (𝓝 0) := hE.comp tendsto_fst
    have h₂ : Tendsto (fun p : ℕ × ℕ => ∫ s, (v p.2 s - f₀ s) ^ 2 ∂μ)
        (atTop ×ˢ atTop) (𝓝 0) := hE.comp tendsto_snd
    simpa using (h₁.const_mul 2).add (h₂.const_mul 2)
  obtain ⟨L, hLc, hL⟩ := cauchySeq_symmetrized_toLp hξ hξ' hv hD
  obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete hLc
  have hWnorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hW
  have hsmall₀ : TendstoInMeasure P (fun n => (L n : Ω → ℝ)) atTop (W : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hWnorm
  have hsmall : TendstoInMeasure P (fun n => elementaryIntegral ξ ξ' (v n)) atTop (W : Ω → ℝ) :=
    hsmall₀.congr_left hL
  have hmin₁ : (∫⁻ s, ENNReal.ofReal (min |f₁ s| 1) ∂μ) < ∞ := by
    apply lt_of_le_of_lt _ hmin
    apply lintegral_mono
    intro s
    apply ENNReal.ofReal_le_ofReal
    by_cases hs : s ∈ B
    · have hsc : s ∉ Bᶜ := by simpa using hs
      simp [f₁, Set.indicator_of_notMem hsc, sq_nonneg]
    · have hs' : 1 < |f s| := lt_of_not_ge hs
      have hsq : 1 ≤ f s ^ 2 := by
        have h := (sq_le_sq₀ zero_le_one (abs_nonneg (f s))).2 hs'.le
        rw [sq_abs] at h
        simpa using h
      have hsc : s ∈ Bᶜ := hs
      simp [f₁, Set.indicator_of_mem hsc, min_eq_right hs'.le, min_eq_right hsq]
  have hintξ : ∀ᵐ ω ∂P, Integrable f₁ (ξ ω) :=
    (ae_integrable_iff_lintegral_min_abs_lt_top hξ hf₁).2 hmin₁
  have hintξ' : ∀ᵐ ω ∂P, Integrable f₁ (ξ' ω) :=
    (ae_integrable_iff_lintegral_min_abs_lt_top hξ' hf₁).2 hmin₁
  let Y : Ω → ℝ := fun ω => (∫ s, f₁ s ∂ξ ω) - ∫ s, f₁ s ∂ξ' ω
  have hYlim : ∀ᵐ ω ∂P, Tendsto (fun n => elementaryIntegral ξ ξ' (w n) ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hintξ, hintξ'] with ω hω hω'
    exact (tendsto_integral_of_isElementaryApprox_of_integrable hω hwA).sub
      (tendsto_integral_of_isElementaryApprox_of_integrable hω' hwA)
  have hwm (n : ℕ) : AEMeasurable (elementaryIntegral ξ ξ' (w n)) P :=
    (aemeasurable_elementaryIntegral hξ.measurable hξ'.measurable hξb hξ'b (hw n)).1
  have hlarge : TendstoInMeasure P (fun n => elementaryIntegral ξ ξ' (w n)) atTop Y :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hwm n).aestronglyMeasurable) hYlim
  have hadd := tendstoInMeasure_add_real hsmall hlarge
  have huv (n : ℕ) : v n + w n = u n := by
    funext s
    by_cases hs : s ∈ B
    · have hsc : s ∉ Bᶜ := by simpa using hs
      simp [v, w, Set.indicator_of_mem hs, Set.indicator_of_notMem hsc]
    · have hsc : s ∈ Bᶜ := hs
      simp [v, w, Set.indicator_of_notMem hs, Set.indicator_of_mem hsc]
  have hvF (n : ℕ) : IsElementaryAbsLE f (v n) := by
    apply IsElementaryAbsLE.mono (hv n)
    intro s
    by_cases hs : s ∈ B
    · simp [f₀, Set.indicator_of_mem hs]
    · simp [f₀, Set.indicator_of_notMem hs]
  have hwF (n : ℕ) : IsElementaryAbsLE f (w n) := by
    apply IsElementaryAbsLE.mono (hw n)
    intro s
    by_cases hs : s ∈ B
    · have hsc : s ∉ Bᶜ := by simpa using hs
      simp [f₁, Set.indicator_of_notMem hsc]
    · have hsc : s ∈ Bᶜ := hs
      simp [f₁, Set.indicator_of_mem hsc]
  refine ⟨(W : Ω → ℝ) + Y, ?_⟩
  apply hadd.congr_left
  intro n
  have he := elementaryIntegral_add hξ.measurable hξ'.measurable hξb hξ'b (hvF n) (hwF n)
  filter_upwards [he] with ω hω
  calc
    _ = elementaryIntegral ξ ξ' (v n + w n) ω := hω.symm
    _ = _ := by rw [huv]

/-- [kallenberg2021], Proposition 15.20 (ii): existence of a symmetrized Poisson integral is
equivalent to finiteness of the truncated second moment and to tightness of the elementary integral
laws. -/
theorem existsIntegralInProbability_symmetrized_iff {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω}
    {ξ ξ' : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] {f : S → ℝ}
    (hξ : IsPoissonProcess ξ μ P) (hξ' : IsPoissonProcess ξ' μ P)
    (hind : IndepFun ξ ξ' P) (hf : Measurable f) :
    (ExistsIntegralInProbability ξ ξ' f P ↔ ∫⁻ s, ENNReal.ofReal (min (f s ^ 2) 1) ∂μ < ∞) ∧
      (ExistsIntegralInProbability ξ ξ' f P ↔ IsTightMeasureSet (elementaryIntegralLaws ξ ξ' f P)) := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hξ'b := ae_isBoundedlyFinite_of_isPoissonProcess hξ'
  have hex_tight : ExistsIntegralInProbability ξ ξ' f P →
      IsTightMeasureSet (elementaryIntegralLaws ξ ξ' f P) := by
    rintro ⟨Z, hZ⟩
    exact isTightMeasureSet_of_hasIntegralInProbability hξ.measurable hξ'.measurable hξb hξ'b hZ
  refine ⟨?_, hex_tight, ?_⟩
  · constructor
    · intro hex
      exact lintegral_min_sq_lt_top_of_isTightMeasureSet_symmetrized hξ hξ' hind hf (hex_tight hex)
    · exact existsIntegralInProbability_symmetrized_of_lintegral_min_sq hξ hξ' hf
  · intro ht
    exact existsIntegralInProbability_symmetrized_of_lintegral_min_sq hξ hξ' hf
      (lintegral_min_sq_lt_top_of_isTightMeasureSet_symmetrized hξ hξ' hind hf ht)

end Kallenberg.Internal.PointProcesses
