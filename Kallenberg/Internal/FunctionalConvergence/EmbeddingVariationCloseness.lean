/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Internal.FunctionalConvergence.EmbeddingClocks
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Auxiliary results: The embedding times, the quadratic and the predictable variation are close

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.TimeScales`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- The part on `S ∈ 𝓖` of the deviation from the conditional expectation given `𝓖` has conditional
expectation zero. -/
private lemma condExp_indicator_sub_condExp {Ω : Type*} {m 𝓖 : MeasurableSpace Ω}
    {P : @Measure Ω m} [IsProbabilityMeasure P] {Y : Ω → ℝ} {S : Set Ω}
    (h𝓖 : 𝓖 ≤ m) (hY : Integrable Y P) (hS : MeasurableSet[𝓖] S) :
    P[S.indicator (fun ω ↦ Y ω - P[Y | 𝓖] ω) | 𝓖] =ᵐ[P] 0 := by
  have hcenter : P[(fun ω ↦ Y ω - P[Y | 𝓖] ω) | 𝓖] =ᵐ[P] 0 := by
    have haa : P[P[Y | 𝓖] | 𝓖] = P[Y | 𝓖] :=
      condExp_of_stronglyMeasurable h𝓖 stronglyMeasurable_condExp integrable_condExp
    filter_upwards [condExp_sub (f := Y) (g := P[Y | 𝓖]) hY integrable_condExp 𝓖] with ω hω
    change P[Y - P[Y | 𝓖] | 𝓖] ω = 0
    rw [hω]
    change P[Y | 𝓖] ω - P[P[Y | 𝓖] | 𝓖] ω = 0
    rw [congrFun haa ω, sub_self]
  filter_upwards [condExp_indicator (hY.sub integrable_condExp) hS, hcenter] with ω hω hωc
  change P[S.indicator (Y - P[Y | 𝓖]) | 𝓖] ω = 0
  rw [hω]
  change S.indicator (P[(fun ω ↦ Y ω - P[Y | 𝓖] ω) | 𝓖]) ω = 0
  simp [Set.indicator, hωc]

private lemma enorm_le_one_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : ‖x‖ₑ ≤ 1 := by
  rw [Real.enorm_eq_ofReal_abs]
  simpa using ENNReal.ofReal_le_ofReal h

private lemma lintegral_enorm_pow_le_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : ∀ᵐ ω ∂P, |f ω| ≤ 1) (n : ℕ) : ∫⁻ ω, ‖f ω‖ₑ ^ n ∂P ≤ 1 := by
  calc
    ∫⁻ ω, ‖f ω‖ₑ ^ n ∂P ≤ ∫⁻ _, 1 ∂P :=
      lintegral_mono_ae (hf.mono fun ω hω ↦ by simpa using pow_le_pow_left₀ zero_le (enorm_le_one_of_abs_le_one hω) n)
    _ = 1 := by simp

private lemma lintegral_enorm_sq_eq_ofReal_integral_sq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable (fun ω ↦ f ω ^ 2) P) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all P fun ω ↦ sq_nonneg (f ω))]
  apply lintegral_congr
  intro ω
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg (f ω)), sq_abs]

private lemma integral_sq_indicator_sub_condExp_le {Ω : Type*} {m 𝓖 : MeasurableSpace Ω}
    {P : @Measure Ω m} [IsProbabilityMeasure P] {Y : Ω → ℝ} {S : Set Ω}
    (h𝓖 : 𝓖 ≤ m) (hY : MemLp Y 2 P) (hS : MeasurableSet[𝓖] S) :
    ∫ ω, (S.indicator (fun ω ↦ Y ω - P[Y | 𝓖] ω) ω) ^ 2 ∂P ≤
      ∫ ω in S, Y ω ^ 2 ∂P := by
  let a : Ω → ℝ := P[Y | 𝓖]
  have ha : MemLp a 2 P := hY.condExp (by norm_num)
  have hYi : Integrable Y P := hY.integrable (by norm_num)
  have hai : Integrable a P := ha.integrable (by norm_num)
  have hYa : Integrable (Y * a) P := hY.integrable_mul ha
  have hYsq : Integrable (fun ω ↦ Y ω ^ 2) P := hY.integrable_sq
  have hasq : Integrable (fun ω ↦ a ω ^ 2) P := ha.integrable_sq
  have hcross : ∫ ω in S, Y ω * a ω ∂P = ∫ ω in S, a ω * a ω ∂P := by
    calc
      ∫ ω in S, Y ω * a ω ∂P = ∫ ω in S, P[Y * a | 𝓖] ω ∂P := by
        simpa only [Pi.mul_apply] using (setIntegral_condExp (m₀ := m) h𝓖 hYa hS).symm
      _ = ∫ ω in S, a ω * a ω ∂P := by
        apply setIntegral_congr_ae (mX := m) (μ := P) (h𝓖 S hS)
        filter_upwards [condExp_mul_of_stronglyMeasurable_right
          (f := Y) (g := a) stronglyMeasurable_condExp hYa hYi] with ω hω hωS
        exact hω
  have hdecomp : ∫ ω in S, (Y ω - a ω) ^ 2 ∂P =
      (∫ ω in S, Y ω ^ 2 ∂P) - 2 * (∫ ω in S, Y ω * a ω ∂P) +
        ∫ ω in S, a ω ^ 2 ∂P := by
    calc
      ∫ ω in S, (Y ω - a ω) ^ 2 ∂P =
          ∫ ω in S, (Y ω ^ 2 - 2 * (Y ω * a ω) + a ω ^ 2) ∂P := by
            apply setIntegral_congr_ae (mX := m) (μ := P) (h𝓖 S hS)
            filter_upwards [] with ω hω
            ring
      _ = (∫ ω in S, (Y ω ^ 2 - 2 * (Y ω * a ω)) ∂P) +
          ∫ ω in S, a ω ^ 2 ∂P := by
        have h₁ := integral_add (μ := P.restrict S)
          (hYsq.sub (hYa.const_mul 2)).integrableOn hasq.integrableOn
        simpa only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] using h₁
      _ = (∫ ω in S, Y ω ^ 2 ∂P - 2 * (∫ ω in S, Y ω * a ω ∂P)) +
          ∫ ω in S, a ω ^ 2 ∂P := by
        have h₂ := integral_sub (μ := P.restrict S) hYsq.integrableOn (hYa.const_mul 2).integrableOn
        have h₃ := integral_const_mul (μ := P.restrict S) 2 (Y * a)
        have h₂' : ∫ ω in S, Y ω ^ 2 - 2 * (Y ω * a ω) ∂P =
            (∫ ω in S, Y ω ^ 2 ∂P) - ∫ ω in S, 2 * (Y ω * a ω) ∂P := by
          simpa only [Pi.sub_apply, Pi.mul_apply] using h₂
        have h₃' : ∫ ω in S, 2 * (Y ω * a ω) ∂P = 2 * ∫ ω in S, Y ω * a ω ∂P := by
          simpa only [Pi.mul_apply] using h₃
        rw [h₂', h₃']
  have hind : ∫ ω, (S.indicator (fun ω ↦ Y ω - a ω) ω) ^ 2 ∂P =
      ∫ ω in S, (Y ω - a ω) ^ 2 ∂P := by
    calc
      _ = ∫ ω, S.indicator (fun ω ↦ (Y ω - a ω) ^ 2) ω ∂P := by
        apply integral_congr_ae
        filter_upwards [] with ω
        by_cases hω : ω ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hω]
      _ = _ := integral_indicator (mX := m) (h𝓖 S hS)
  change ∫ ω, (S.indicator (fun ω ↦ Y ω - a ω) ω) ^ 2 ∂P ≤ _
  rw [hind]
  rw [hdecomp, hcross]
  have ha0 : 0 ≤ ∫ ω in S, a ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have haa : ∫ ω in S, a ω * a ω ∂P = ∫ ω in S, a ω ^ 2 ∂P := by
    apply setIntegral_congr_ae (mX := m) (μ := P) (h𝓖 S hS)
    filter_upwards [] with ω hω
    ring
  rw [haa]
  linarith

private lemma lintegral_sq_indicator_sub_condExp_le {Ω : Type*} {m 𝓖 : MeasurableSpace Ω}
    {P : @Measure Ω m} [IsProbabilityMeasure P] {Y : Ω → ℝ} {S : Set Ω}
    (h𝓖 : 𝓖 ≤ m) (hY : MemLp Y 2 P) (hS : MeasurableSet[𝓖] S) :
    ∫⁻ ω, ‖S.indicator (fun ω ↦ Y ω - P[Y | 𝓖] ω) ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω in S, ‖Y ω‖ₑ ^ 2 ∂P := by
  have ha : MemLp (P[Y | 𝓖]) 2 P := hY.condExp (by norm_num)
  have hZ : MemLp (S.indicator (fun ω ↦ Y ω - P[Y | 𝓖] ω)) 2 P :=
    (hY.sub ha).indicator (h𝓖 S hS).nullMeasurableSet
  rw [lintegral_enorm_sq_eq_ofReal_integral_sq hZ.integrable_sq,
    lintegral_enorm_sq_eq_ofReal_integral_sq hY.integrable_sq.integrableOn]
  exact ENNReal.ofReal_le_ofReal (integral_sq_indicator_sub_condExp_le h𝓖 hY hS)

private lemma integral_sq_sum_indicator_sub_condExp {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : Filtration ℕ m}
    {Y : ℕ → Ω → ℝ} {S : ℕ → Set Ω}
    (hY : ∀ k, StronglyMeasurable[𝓖 (k + 1)] (Y k)) (hY2 : ∀ k, MemLp (Y k) 2 P)
    (hS : ∀ k, MeasurableSet[𝓖 k] (S k)) (K : ℕ) :
    let Z : ℕ → Ω → ℝ := fun j ↦ (S j).indicator (fun ω ↦ Y j ω - P[Y j | 𝓖 j] ω)
    let L : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, Z j ω
    ∫ ω, L K ω ^ 2 ∂P = ∑ j ∈ Finset.range K, ∫ ω, Z j ω ^ 2 ∂P := by
  classical
  dsimp only
  let Z : ℕ → Ω → ℝ := fun j ↦ (S j).indicator (fun ω ↦ Y j ω - P[Y j | 𝓖 j] ω)
  let L : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, Z j ω
  change ∫ ω, L K ω ^ 2 ∂P = ∑ j ∈ Finset.range K, ∫ ω, Z j ω ^ 2 ∂P
  have ha (j : ℕ) : MemLp (P[Y j | 𝓖 j]) 2 P := (hY2 j).condExp (by norm_num)
  have hZ2 (j : ℕ) : MemLp (Z j) 2 P :=
    ((hY2 j).sub (ha j)).indicator (𝓖.le j (S j) (hS j)).nullMeasurableSet
  have hL2 (k : ℕ) : MemLp (L k) 2 P := by
    exact memLp_finsetSum (Finset.range k) fun j hj ↦ hZ2 j
  have hZadapt (j : ℕ) : StronglyMeasurable[𝓖 (j + 1)] (Z j) := by
    apply StronglyMeasurable.indicator _ ((𝓖.mono j.le_succ) (S j) (hS j))
    exact (hY j).sub (stronglyMeasurable_condExp.mono (𝓖.mono j.le_succ))
  have hLadapt (k : ℕ) : StronglyMeasurable[𝓖 k] (L k) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro j hj
    exact (hZadapt j).mono (𝓖.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
  have hZzero (j : ℕ) : P[Z j | 𝓖 j] =ᵐ[P] 0 :=
    condExp_indicator_sub_condExp (𝓖.le j) ((hY2 j).integrable (by norm_num)) (hS j)
  have hcross (j : ℕ) : ∫ ω, L j ω * Z j ω ∂P = 0 := by
    have hprod : Integrable (L j * Z j) P := (hL2 j).integrable_mul (hZ2 j)
    have hcond : P[L j * Z j | 𝓖 j] =ᵐ[P] 0 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hLadapt j) hprod
        ((hZ2 j).integrable (by norm_num)), hZzero j] with ω hω hωz
      rw [hω]
      change L j ω * P[Z j | 𝓖 j] ω = 0
      rw [hωz]
      simp
    calc
      ∫ ω, L j ω * Z j ω ∂P = ∫ ω, P[L j * Z j | 𝓖 j] ω ∂P :=
        (integral_condExp (𝓖.le j)).symm
      _ = 0 := by rw [integral_congr_ae hcond]; simp
  induction K with
  | zero => simp [L]
  | succ K ih =>
      have hsq : ∫ ω, L (K + 1) ω ^ 2 ∂P =
          (∫ ω, L K ω ^ 2 ∂P) + (∫ ω, Z K ω ^ 2 ∂P) +
            2 * ∫ ω, L K ω * Z K ω ∂P := by
        calc
          ∫ ω, L (K + 1) ω ^ 2 ∂P =
              ∫ ω, (L K ω ^ 2 + Z K ω ^ 2 + 2 * (L K ω * Z K ω)) ∂P := by
            apply integral_congr_ae
            filter_upwards [] with ω
            simp only [L, Finset.sum_range_succ]
            ring
          _ = _ := by
            have h₁ := integral_add (μ := P)
              ((hL2 K).integrable_sq.add (hZ2 K).integrable_sq)
              (((hL2 K).integrable_mul (hZ2 K)).const_mul 2)
            have h₂ := integral_add (μ := P) (hL2 K).integrable_sq (hZ2 K).integrable_sq
            have h₃ := integral_const_mul (μ := P) 2 (L K * Z K)
            have h₁' : ∫ ω, L K ω ^ 2 + Z K ω ^ 2 + 2 * (L K ω * Z K ω) ∂P =
                (∫ ω, L K ω ^ 2 + Z K ω ^ 2 ∂P) + ∫ ω, 2 * (L K ω * Z K ω) ∂P := by
              simpa only [Pi.add_apply, Pi.mul_apply] using h₁
            have h₂' : ∫ ω, L K ω ^ 2 + Z K ω ^ 2 ∂P =
                (∫ ω, L K ω ^ 2 ∂P) + ∫ ω, Z K ω ^ 2 ∂P := by
              simpa only [Pi.add_apply] using h₂
            have h₃' : ∫ ω, 2 * (L K ω * Z K ω) ∂P = 2 * ∫ ω, L K ω * Z K ω ∂P := by
              simpa only [Pi.mul_apply] using h₃
            rw [h₁', h₂', h₃']
      rw [hsq, hcross, mul_zero, add_zero, ih, Finset.sum_range_succ]

private lemma lintegral_sq_iSup_enorm_le_four {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : Filtration ℕ m} {L : ℕ → Ω → ℝ}
    (hL : Martingale L 𝓖 P) (K : ℕ) :
    ∫⁻ ω, (⨆ k, ⨆ (_ : k ≤ K), ‖L k ω‖ₑ) ^ 2 ∂P ≤ 4 * ∫⁻ ω, ‖L K ω‖ₑ ^ 2 ∂P := by
  have hdoob := Kallenberg.eLpNorm_iSup_enorm_le hL
    (p := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num) K
  have hdoob' : eLpNorm (fun ω ↦ ⨆ k, ⨆ (_ : k ≤ K), ‖L k ω‖ₑ) 2 P ≤
      2 * eLpNorm (L K) 2 P := by simpa using hdoob
  have hmeas (k : ℕ) : Measurable (L k) :=
    (hL.stronglyMeasurable k).measurable.mono (𝓖.le k) le_rfl
  have hmeas_sup : AEStronglyMeasurable (fun ω ↦ ⨆ k, ⨆ (_ : k ≤ K), ‖L k ω‖ₑ) P := by
    refine Measurable.aestronglyMeasurable ?_
    exact Measurable.iSup fun k ↦ Measurable.iSup_Prop _ (hmeas k).enorm
  have hsq := ENNReal.rpow_le_rpow hdoob' (by norm_num : (0 : ℝ) ≤ 2)
  have hLHS : eLpNorm (fun ω ↦ ⨆ k, ⨆ (_ : k ≤ K), ‖L k ω‖ₑ) 2 P ^ (2 : ℝ) =
      ∫⁻ ω, (⨆ k, ⨆ (_ : k ≤ K), ‖L k ω‖ₑ) ^ 2 ∂P := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := P)
      (f := fun ω ↦ ⨆ k, ⨆ (_ : k ≤ K), ‖L k ω‖ₑ) (p := 2) (by norm_num) hmeas_sup
    simpa [enorm_eq_self] using h
  have hRHS : (2 * eLpNorm (L K) 2 P) ^ (2 : ℝ) = 4 * ∫⁻ ω, ‖L K ω‖ₑ ^ 2 ∂P := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := L K) (p := 2) (by norm_num)
      (hmeas K).aestronglyMeasurable
    have h' : eLpNorm (L K) 2 P ^ (2 : ℝ) = ∫⁻ ω, ‖L K ω‖ₑ ^ 2 ∂P := by
      simpa [ENNReal.rpow_natCast] using h
    rw [h']
    norm_num
  calc
    ∫⁻ ω, (⨆ k, ⨆ (_ : k ≤ K), ‖L k ω‖ₑ) ^ 2 ∂P =
        eLpNorm (fun ω ↦ ⨆ k, ⨆ (_ : k ≤ K), ‖L k ω‖ₑ) 2 P ^ (2 : ℝ) := hLHS.symm
    _ ≤ (2 * eLpNorm (L K) 2 P) ^ (2 : ℝ) := hsq
    _ = 4 * ∫⁻ ω, ‖L K ω‖ₑ ^ 2 ∂P := hRHS

/-- For square-integrable increments `Y k`, the stopped compensated partial sums satisfy Doob's
maximal bound with right-hand side four times the sum of the second moments on the stopping events.
-/
theorem lintegral_iSup_sq_compensated_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : Filtration ℕ m}
    {Y : ℕ → Ω → ℝ} {S : ℕ → Set Ω}
    (hY : ∀ k, StronglyMeasurable[𝓖 (k + 1)] (Y k)) (hY2 : ∀ k, MemLp (Y k) 2 P)
    (hS : ∀ k, MeasurableSet[𝓖 k] (S k)) :
    ∫⁻ ω, (⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j),
      ‖∑ j ∈ Finset.range k, (Y j ω - P[Y j | 𝓖 j] ω)‖ₑ) ^ 2 ∂P ≤
        4 * ∑' k, ∫⁻ ω in S k, ‖Y k ω‖ₑ ^ 2 ∂P := by
  classical
  let Z : ℕ → Ω → ℝ := fun j ↦ (S j).indicator (fun ω ↦ Y j ω - P[Y j | 𝓖 j] ω)
  let L : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, Z j ω
  let U : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, (Y j ω - P[Y j | 𝓖 j] ω)
  let V : ℕ → Ω → ℝ≥0∞ := fun K ω ↦ (⨆ k, ⨆ (_ : k ≤ K),
    ⨆ (_ : ∀ j < k, ω ∈ S j), ‖U k ω‖ₑ) ^ 2
  let W : ℕ → Ω → ℝ≥0∞ := fun K ω ↦ (⨆ k, ⨆ (_ : k ≤ K), ‖L k ω‖ₑ) ^ 2
  have ha (j : ℕ) : MemLp (P[Y j | 𝓖 j]) 2 P := (hY2 j).condExp (by norm_num)
  have hZ2 (j : ℕ) : MemLp (Z j) 2 P :=
    ((hY2 j).sub (ha j)).indicator (𝓖.le j (S j) (hS j)).nullMeasurableSet
  have hL2 (k : ℕ) : MemLp (L k) 2 P :=
    memLp_finsetSum (Finset.range k) fun j hj ↦ hZ2 j
  have hYmeas (k : ℕ) : Measurable (Y k) :=
    (hY k).measurable.mono (𝓖.le (k + 1)) le_rfl
  have hameas (k : ℕ) : Measurable (P[Y k | 𝓖 k]) :=
    stronglyMeasurable_condExp.measurable.mono (𝓖.le k) le_rfl
  have hUmeas (k : ℕ) : Measurable (U k) := by
    apply Finset.measurable_sum
    intro j hj
    exact (hYmeas j).sub (hameas j)
  have hVmeas (K : ℕ) : Measurable (V K) := by
    have h := measurable_iSup_of_forall_lt_mem (V := fun k ω ↦ ⨆ (_ : k ≤ K), ‖U k ω‖ₑ)
      (fun k ↦ Measurable.iSup_Prop _ (hUmeas k).enorm) fun k ↦ 𝓖.le k _ (hS k)
    have e : V K = fun ω ↦ (⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), ⨆ (_ : k ≤ K), ‖U k ω‖ₑ) ^ 2 :=
      funext fun ω ↦ congrArg (· ^ 2) (iSup_congr fun k ↦ iSup_comm)
    rw [e]
    exact h.pow_const 2
  have hVW (K : ℕ) (ω : Ω) : V K ω ≤ W K ω := by
    have hbase : (⨆ k, ⨆ (_ : k ≤ K), ⨆ (_ : ∀ j < k, ω ∈ S j), ‖U k ω‖ₑ) ≤
        ⨆ k, ⨆ (_ : k ≤ K), ‖L k ω‖ₑ := by
      refine iSup_le fun k ↦ iSup_le fun hk ↦ iSup_le fun hω ↦ ?_
      have hUL : U k ω = L k ω := by
        apply Finset.sum_congr rfl
        intro j hj
        change Y j ω - P[Y j | 𝓖 j] ω = (S j).indicator (fun ω ↦ Y j ω - P[Y j | 𝓖 j] ω) ω
        exact (Set.indicator_of_mem (hω j (Finset.mem_range.mp hj))
          (fun ω ↦ Y j ω - P[Y j | 𝓖 j] ω)).symm
      rw [hUL]
      exact le_iSup_of_le k (le_iSup_of_le hk le_rfl)
    exact pow_le_pow_left₀ zero_le hbase 2
  have hZadapt (j : ℕ) : StronglyMeasurable[𝓖 (j + 1)] (Z j) := by
    apply StronglyMeasurable.indicator _ ((𝓖.mono j.le_succ) (S j) (hS j))
    exact (hY j).sub (stronglyMeasurable_condExp.mono (𝓖.mono j.le_succ))
  have hLadapt (k : ℕ) : StronglyMeasurable[𝓖 k] (L k) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro j hj
    exact (hZadapt j).mono (𝓖.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
  have hZzero (j : ℕ) : P[Z j | 𝓖 j] =ᵐ[P] 0 :=
    condExp_indicator_sub_condExp (𝓖.le j) ((hY2 j).integrable (by norm_num)) (hS j)
  have hLmart : Martingale L 𝓖 P := by
    apply martingale_of_condExp_sub_eq_zero_nat hLadapt (fun k ↦ (hL2 k).integrable (by norm_num))
    intro j
    have hdiff : L (j + 1) - L j = Z j := by
      funext ω
      simp [L, Finset.sum_range_succ]
    rw [hdiff]
    exact hZzero j
  have hLsum (K : ℕ) : ∫⁻ ω, ‖L K ω‖ₑ ^ 2 ∂P =
      ∑ j ∈ Finset.range K, ∫⁻ ω, ‖Z j ω‖ₑ ^ 2 ∂P := by
    have hreal : ∫ ω, L K ω ^ 2 ∂P = ∑ j ∈ Finset.range K, ∫ ω, Z j ω ^ 2 ∂P :=
      integral_sq_sum_indicator_sub_condExp hY hY2 hS K
    rw [lintegral_enorm_sq_eq_ofReal_integral_sq (hL2 K).integrable_sq, hreal,
      ENNReal.ofReal_sum_of_nonneg (fun j hj ↦ integral_nonneg fun ω ↦ sq_nonneg (Z j ω))]
    apply Finset.sum_congr rfl
    intro j hj
    exact (lintegral_enorm_sq_eq_ofReal_integral_sq (hZ2 j).integrable_sq).symm
  have hfinite (K : ℕ) : ∫⁻ ω, V K ω ∂P ≤
      4 * ∑ j ∈ Finset.range (K + 1), ∫⁻ ω in S j, ‖Y j ω‖ₑ ^ 2 ∂P := by
    calc
      ∫⁻ ω, V K ω ∂P ≤ ∫⁻ ω, W K ω ∂P := lintegral_mono fun ω ↦ hVW K ω
      _ ≤ 4 * ∫⁻ ω, ‖L K ω‖ₑ ^ 2 ∂P := lintegral_sq_iSup_enorm_le_four hLmart K
      _ = 4 * ∑ j ∈ Finset.range K, ∫⁻ ω, ‖Z j ω‖ₑ ^ 2 ∂P := by rw [hLsum]
      _ ≤ 4 * ∑ j ∈ Finset.range K, ∫⁻ ω in S j, ‖Y j ω‖ₑ ^ 2 ∂P := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j hj ↦ lintegral_sq_indicator_sub_condExp_le (𝓖.le j) (hY2 j) (hS j))
          (by norm_num)
      _ ≤ 4 * ∑ j ∈ Finset.range (K + 1), ∫⁻ ω in S j, ‖Y j ω‖ₑ ^ 2 ∂P := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (Nat.le_succ K))
            (fun j hj hjn ↦ zero_le)) (by norm_num)
  have hVmono : Monotone V := by
    intro K N hKN ω
    apply pow_le_pow_left₀ zero_le _ 2
    refine iSup_le fun k ↦ iSup_le fun hk ↦ ?_
    exact le_iSup_of_le k (le_iSup_of_le (hk.trans hKN) le_rfl)
  have hsupV (ω : Ω) : (⨆ K, V K ω) =
      (⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), ‖U k ω‖ₑ) ^ 2 := by
    let A : ℕ → ℝ≥0∞ := fun K ↦ ⨆ k, ⨆ (_ : k ≤ K),
      ⨆ (_ : ∀ j < k, ω ∈ S j), ‖U k ω‖ₑ
    have hA : (⨆ K, A K) = ⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), ‖U k ω‖ₑ := by
      apply le_antisymm
      · exact iSup_le fun K ↦ iSup_le fun k ↦ iSup_le fun hk ↦
          iSup_le fun hω ↦ le_iSup_of_le k (le_iSup_of_le hω le_rfl)
      · refine iSup_le fun k ↦ iSup_le fun hω ↦ ?_
        exact le_iSup_of_le k (le_iSup_of_le k (le_iSup_of_le le_rfl (le_iSup_of_le hω le_rfl)))
    have hpow : (⨆ K, A K) ^ 2 = ⨆ K, A K ^ 2 := by
      have h := (ENNReal.orderIsoRpow (2 : ℝ) (by norm_num)).map_iSup A
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      simpa only [ENNReal.orderIsoRpow_apply, h2, ENNReal.rpow_natCast] using h
    change (⨆ K, A K ^ 2) = _
    rw [← hpow, hA]
  change ∫⁻ ω, (⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), ‖U k ω‖ₑ) ^ 2 ∂P ≤ _
  calc
    ∫⁻ ω, (⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), ‖U k ω‖ₑ) ^ 2 ∂P =
        ∫⁻ ω, ⨆ K, V K ω ∂P := lintegral_congr fun ω ↦ (hsupV ω).symm
    _ = ⨆ K, ∫⁻ ω, V K ω ∂P := lintegral_iSup hVmeas hVmono
    _ ≤ 4 * ∑' k, ∫⁻ ω in S k, ‖Y k ω‖ₑ ^ 2 ∂P := by
      refine iSup_le fun K ↦ (hfinite K).trans ?_
      exact mul_le_mul_of_nonneg_left (ENNReal.sum_le_tsum (Finset.range (K + 1))) (by norm_num)

private lemma sum_range_indicator_quadraticVariation_le {Ω : Type*} {M : ℕ → Ω → ℝ}
    (t : ℝ≥0∞) (ω : Ω) (hJ : (⨆ k, ‖M (k + 1) ω - M k ω‖ₑ) ≤ 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, {ω | discreteQuadraticVariation M k ω ≤ t}.indicator
      (fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 2) ω ≤ t + 1 := by
  classical
  let D : ℕ → ℝ≥0∞ := fun k ↦ ‖M (k + 1) ω - M k ω‖ₑ
  let Q : ℕ → ℝ≥0∞ := fun k ↦ discreteQuadraticVariation M k ω
  let S : ℕ → Set Ω := fun k ↦ {ω | discreteQuadraticVariation M k ω ≤ t}
  have hQmono (x : Ω) : Monotone (fun k ↦ discreteQuadraticVariation M k x) :=
    monotone_pathQuadraticVariation fun j ↦ M j x
  have hSanti : Antitone S := by
    intro k l hkl x hx
    exact (hQmono x hkl).trans hx
  change ∑ k ∈ Finset.range N, (S k).indicator (fun ω ↦ D k ^ 2) ω ≤ t + 1
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      by_cases hω : ω ∈ S N
      · have hprev : ∑ k ∈ Finset.range N, (S k).indicator (fun ω ↦ D k ^ 2) ω = Q N := by
          apply Finset.sum_congr rfl
          intro k hk
          exact Set.indicator_of_mem (hSanti (Nat.le_of_lt (Finset.mem_range.mp hk)) hω) _
        rw [hprev, Set.indicator_of_mem hω]
        have hD : D N ^ 2 ≤ 1 := by
          calc
            D N ^ 2 ≤ (⨆ k, ‖M (k + 1) ω - M k ω‖ₑ) ^ 2 :=
              pow_le_pow_left₀ zero_le (le_iSup (fun k ↦ ‖M (k + 1) ω - M k ω‖ₑ) N) 2
            _ ≤ 1 ^ 2 := pow_le_pow_left₀ zero_le hJ 2
            _ = 1 := one_pow 2
        exact add_le_add hω hD
      · rw [Set.indicator_of_notMem hω, add_zero]
        exact ih

private lemma tsum_indicator_fourth_le_mul {Ω : Type*} {M : ℕ → Ω → ℝ}
    (t : ℝ≥0∞) (ω : Ω) (hJ : (⨆ k, ‖M (k + 1) ω - M k ω‖ₑ) ≤ 1) :
    ∑' k, {ω | discreteQuadraticVariation M k ω ≤ t}.indicator
      (fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 4) ω ≤
        (⨆ k, ‖M (k + 1) ω - M k ω‖ₑ) ^ 2 * (t + 1) := by
  let J : ℝ≥0∞ := ⨆ k, ‖M (k + 1) ω - M k ω‖ₑ
  have hterm (k : ℕ) : {ω | discreteQuadraticVariation M k ω ≤ t}.indicator
      (fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 4) ω ≤
        J ^ 2 * {ω | discreteQuadraticVariation M k ω ≤ t}.indicator
          (fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 2) ω := by
    by_cases hω : discreteQuadraticVariation M k ω ≤ t
    · rw [Set.indicator_of_mem (s := {ω | discreteQuadraticVariation M k ω ≤ t}) hω,
        Set.indicator_of_mem (s := {ω | discreteQuadraticVariation M k ω ≤ t}) hω]
      have hD : ‖M (k + 1) ω - M k ω‖ₑ ^ 2 ≤ J ^ 2 :=
        pow_le_pow_left₀ zero_le (le_iSup (fun k ↦ ‖M (k + 1) ω - M k ω‖ₑ) k) 2
      calc
        ‖M (k + 1) ω - M k ω‖ₑ ^ 4 =
            ‖M (k + 1) ω - M k ω‖ₑ ^ 2 * ‖M (k + 1) ω - M k ω‖ₑ ^ 2 := by ring
        _ ≤ J ^ 2 * ‖M (k + 1) ω - M k ω‖ₑ ^ 2 := mul_le_mul_of_nonneg_right hD zero_le
    · rw [Set.indicator_of_notMem (s := {ω | discreteQuadraticVariation M k ω ≤ t}) hω,
        Set.indicator_of_notMem (s := {ω | discreteQuadraticVariation M k ω ≤ t}) hω, mul_zero]
  calc
    _ ≤ ∑' k, J ^ 2 * {ω | discreteQuadraticVariation M k ω ≤ t}.indicator
      (fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 2) ω := ENNReal.tsum_le_tsum hterm
    _ = J ^ 2 * ∑' k, {ω | discreteQuadraticVariation M k ω ≤ t}.indicator
      (fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 2) ω := ENNReal.tsum_mul_left
    _ ≤ J ^ 2 * (t + 1) := mul_le_mul_of_nonneg_left (ENNReal.tsum_le_of_sum_range_le
      (sum_range_indicator_quadraticVariation_le t ω hJ)) zero_le

private lemma tsum_setLIntegral_fourth_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {M : ℕ → Ω → ℝ} (hM : ∀ k, Measurable (M k))
    (hJ : ∀ᵐ ω ∂P, (⨆ k, ‖M (k + 1) ω - M k ω‖ₑ) ≤ 1) (t : ℝ≥0∞) :
    ∑' k, ∫⁻ ω in {ω | discreteQuadraticVariation M k ω ≤ t},
      ‖M (k + 1) ω - M k ω‖ₑ ^ 4 ∂P ≤
        (t + 1) * ∫⁻ ω, (⨆ k, ‖M (k + 1) ω - M k ω‖ₑ) ^ 2 ∂P := by
  have hD (k : ℕ) : Measurable (fun ω ↦ M (k + 1) ω - M k ω) := (hM (k + 1)).sub (hM k)
  have hQ := measurable_discreteQuadraticVariation hM
  have hS (k : ℕ) : MeasurableSet {ω | discreteQuadraticVariation M k ω ≤ t} :=
    measurableSet_le (hQ k) measurable_const
  have hJm : Measurable (fun ω ↦ ⨆ k, ‖M (k + 1) ω - M k ω‖ₑ) :=
    Measurable.iSup fun k ↦ (hD k).enorm
  calc
    ∑' k, ∫⁻ ω in {ω | discreteQuadraticVariation M k ω ≤ t},
        ‖M (k + 1) ω - M k ω‖ₑ ^ 4 ∂P =
      ∑' k, ∫⁻ ω, {ω | discreteQuadraticVariation M k ω ≤ t}.indicator
        (fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 4) ω ∂P := by
          apply tsum_congr
          intro k
          rw [lintegral_indicator (hS k)]
    _ = ∫⁻ ω, ∑' k, {ω | discreteQuadraticVariation M k ω ≤ t}.indicator
        (fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 4) ω ∂P := by
          rw [lintegral_tsum]
          exact fun k ↦ (((hD k).enorm.pow_const 4).indicator (hS k)).aemeasurable
    _ ≤ ∫⁻ ω, (⨆ k, ‖M (k + 1) ω - M k ω‖ₑ) ^ 2 * (t + 1) ∂P := by
          apply lintegral_mono_ae
          filter_upwards [hJ] with ω hω
          exact tsum_indicator_fourth_le_mul t ω hω
    _ = (∫⁻ ω, (⨆ k, ‖M (k + 1) ω - M k ω‖ₑ) ^ 2 ∂P) * (t + 1) :=
      lintegral_mul_const _ (hJm.pow_const 2)
    _ = (t + 1) * ∫⁻ ω, (⨆ k, ‖M (k + 1) ω - M k ω‖ₑ) ^ 2 ∂P := mul_comm _ _

private lemma martingale_natural_of_martingale {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℕ m} {M : ℕ → Ω → ℝ} (hM : Martingale M 𝓕 P) :
    let hMm : ∀ k, StronglyMeasurable (M k) := fun k ↦ (hM.stronglyMeasurable k).mono (𝓕.le k)
    Martingale M (Filtration.natural M hMm) P := by
  let hMm : ∀ k, StronglyMeasurable (M k) := fun k ↦ (hM.stronglyMeasurable k).mono (𝓕.le k)
  let 𝒩 : Filtration ℕ m := Filtration.natural M hMm
  have hNF (i : ℕ) : 𝒩 i ≤ 𝓕 i := by
    refine iSup₂_le fun j hj ↦ ?_
    exact ((hM.stronglyMeasurable j).measurable.mono (𝓕.mono hj) le_rfl).comap_le
  change Martingale M 𝒩 P
  refine ⟨Filtration.stronglyAdapted_natural hMm, fun i j hij ↦ ?_⟩
  calc
    P[M j | 𝒩 i] =ᵐ[P] P[P[M j | 𝓕 i] | 𝒩 i] := (condExp_condExp_of_le (hNF i) (𝓕.le i)).symm
    _ =ᵐ[P] P[M i | 𝒩 i] := condExp_congr_ae (hM.2 i j hij)
    _ =ᵐ[P] M i := by
      rw [condExp_of_stronglyMeasurable (𝒩.le i)
        (Filtration.stronglyAdapted_natural hMm i) (hM.integrable i)]

private lemma ae_toReal_discretePredictableVariation {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℕ m} {M : ℕ → Ω → ℝ}
    (hM : ∀ k, Measurable (M k))
    (hjump : ∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω - M k ω| ≤ 1) :
    ∀ᵐ ω ∂P, ∀ k, (discretePredictableVariation 𝓕 P M k ω).toReal =
      ∑ j ∈ Finset.range k, P[fun ω ↦ (M (j + 1) ω - M j ω) ^ 2 | 𝓕 j] ω := by
  have hD (j : ℕ) : Measurable (fun ω ↦ M (j + 1) ω - M j ω) := (hM (j + 1)).sub (hM j)
  have hfin (j : ℕ) : ∫⁻ ω, ‖M (j + 1) ω - M j ω‖ₑ ^ 2 ∂P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_enorm_pow_le_one (hjump j) 2)
  have hto : ∀ᵐ ω ∂P, ∀ j, (P⁻[fun ω ↦ ‖M (j + 1) ω - M j ω‖ₑ ^ 2 | 𝓕 j] ω).toReal =
      P[fun ω ↦ (M (j + 1) ω - M j ω) ^ 2 | 𝓕 j] ω := by
    rw [ae_all_iff]
    intro j
    have heq : (fun ω ↦ (‖M (j + 1) ω - M j ω‖ₑ ^ 2).toReal) =
        fun ω ↦ (M (j + 1) ω - M j ω) ^ 2 := by
      funext ω
      simp [toReal_enorm, Real.norm_eq_abs, sq_abs]
    have h := toReal_condLExp (𝓕 j) ((hD j).enorm.pow_const 2).aemeasurable (hfin j)
    rw [heq] at h
    exact h
  have htop : ∀ᵐ ω ∂P, ∀ j, P⁻[fun ω ↦ ‖M (j + 1) ω - M j ω‖ₑ ^ 2 | 𝓕 j] ω ≠ ∞ :=
    ae_all_iff.2 fun j ↦ condLExp_ne_top (hfin j)
  filter_upwards [hto, htop] with ω hω hωtop
  intro k
  rw [discretePredictableVariation, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    exact hω j
  · intro j hj
    exact hωtop j

private lemma lintegral_iSup_sq_toReal_quadratic_sub_predictable_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℕ m} {M : ℕ → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (hjump : ∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω - M k ω| ≤ 1) (t : ℝ≥0∞) :
    ∫⁻ ω, (⨆ k, ⨆ (_ : ∀ j < k, discreteQuadraticVariation M j ω ≤ t),
      ‖(discreteQuadraticVariation M k ω).toReal -
        (discretePredictableVariation 𝓕 P M k ω).toReal‖ₑ) ^ 2 ∂P ≤
      4 * ∑' k, ∫⁻ ω in {ω | discreteQuadraticVariation M k ω ≤ t},
        ‖M (k + 1) ω - M k ω‖ₑ ^ 4 ∂P := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ (M (k + 1) ω - M k ω) ^ 2
  let S : ℕ → Set Ω := fun k ↦ {ω | discreteQuadraticVariation M k ω ≤ t}
  have hMm (k : ℕ) : Measurable (M k) := (hM.stronglyMeasurable k).measurable.mono (𝓕.le k) le_rfl
  have hD (k : ℕ) : StronglyMeasurable[𝓕 (k + 1)] (fun ω ↦ M (k + 1) ω - M k ω) :=
    (hM.stronglyMeasurable (k + 1)).sub ((hM.stronglyMeasurable k).mono (𝓕.mono k.le_succ))
  have hY (k : ℕ) : StronglyMeasurable[𝓕 (k + 1)] (Y k) := (hD k).pow 2
  have hY2 (k : ℕ) : MemLp (Y k) 2 P := by
    apply MemLp.of_bound ((hY k).measurable.mono (𝓕.le (k + 1)) le_rfl).aestronglyMeasurable 1
    filter_upwards [hjump k] with ω hω
    calc
      ‖Y k ω‖ = |M (k + 1) ω - M k ω| ^ 2 := by simp [Y, Real.norm_eq_abs, sq_abs]
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hω 2
      _ = 1 := one_pow 2
  have hS (k : ℕ) : MeasurableSet[𝓕 k] (S k) :=
    measurableSet_le (adapted_discreteQuadraticVariation hM.stronglyAdapted.adapted k) measurable_const
  have h := lintegral_iSup_sq_compensated_le (𝓖 := 𝓕) (Y := Y) (S := S) hY hY2 hS
  have hA := ae_toReal_discretePredictableVariation (𝓕 := 𝓕) hMm hjump
  calc
    ∫⁻ ω, (⨆ k, ⨆ (_ : ∀ j < k, discreteQuadraticVariation M j ω ≤ t),
        ‖(discreteQuadraticVariation M k ω).toReal -
          (discretePredictableVariation 𝓕 P M k ω).toReal‖ₑ) ^ 2 ∂P =
      ∫⁻ ω, (⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j),
        ‖∑ j ∈ Finset.range k, (Y j ω - P[Y j | 𝓕 j] ω)‖ₑ) ^ 2 ∂P := by
          apply lintegral_congr_ae
          filter_upwards [hA] with ω hω
          simp only [S, Y, toReal_discreteQuadraticVariation, hω, Finset.sum_sub_distrib, Set.mem_ofPred_eq]
    _ ≤ 4 * ∑' k, ∫⁻ ω in S k, ‖Y k ω‖ₑ ^ 2 ∂P := h
    _ = 4 * ∑' k, ∫⁻ ω in {ω | discreteQuadraticVariation M k ω ≤ t},
        ‖M (k + 1) ω - M k ω‖ₑ ^ 4 ∂P := by
          apply congrArg (fun x : ℝ≥0∞ ↦ 4 * x)
          apply tsum_congr
          intro k
          apply lintegral_congr
          intro ω
          simp only [Y, enorm_pow]
          ring

private lemma setLIntegral_sq_le_four_of_condLExp_sq_le {Ω : Type*} {m G H : MeasurableSpace Ω}
    {P : @Measure Ω m} [IsProbabilityMeasure P] {X Z : Ω → ℝ≥0∞} {S : Set Ω}
    (hN : G ≤ m) (hP : H ≤ m)
    (hcond : P⁻[X ^ 2 | H] ≤ᵐ[P] fun ω ↦ 4 * P⁻[Z ^ 4 | G] ω)
    (hSN : MeasurableSet[G] S) (hSP : MeasurableSet[H] S) :
    ∫⁻ ω in S, X ω ^ 2 ∂P ≤ 4 * ∫⁻ ω in S, Z ω ^ 4 ∂P := by
  calc
    ∫⁻ ω in S, X ω ^ 2 ∂P = ∫⁻ ω in S, P⁻[X ^ 2 | H] ω ∂P :=
      (setLIntegral_condLExp hP P _ hSP).symm
    _ ≤ ∫⁻ ω in S, 4 * P⁻[Z ^ 4 | G] ω ∂P := by
      apply setLIntegral_mono_ae
      · exact (measurable_const.mul (measurable_condLExp' G P _)).aemeasurable
      · exact hcond.mono fun ω hω hωS ↦ hω
    _ = 4 * ∫⁻ ω in S, P⁻[Z ^ 4 | G] ω ∂P :=
      lintegral_const_mul _ (measurable_condLExp' G P _)
    _ = 4 * ∫⁻ ω in S, Z ω ^ 4 ∂P := by
      rw [setLIntegral_condLExp hN P _ hSN]
      rfl

private lemma lintegral_iSup_sq_embedding_sub_naturalPredictable_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓑 : Filtration ℝ≥0 m}
    {M : ℕ → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hB : IsSkorohodEmbedding 𝓑 P M B τ)
    (hjump : ∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω - M k ω| ≤ 1) (t : ℝ≥0∞) :
    let hMm : ∀ k, StronglyMeasurable (M k) := fun k ↦ (hB.measurable k).stronglyMeasurable
    let natF : Filtration ℕ m := Filtration.natural M hMm
    ∫⁻ ω, (⨆ k, ⨆ (_ : ∀ j < k, discreteQuadraticVariation M j ω ≤ t),
      ‖(τ k ω : ℝ) - (discretePredictableVariation natF P M k ω).toReal‖ₑ) ^ 2 ∂P ≤
      16 * ∑' k, ∫⁻ ω in {ω | discreteQuadraticVariation M k ω ≤ t},
        ‖M (k + 1) ω - M k ω‖ₑ ^ 4 ∂P := by
  classical
  let hMm : ∀ k, StronglyMeasurable (M k) := fun k ↦ (hB.measurable k).stronglyMeasurable
  let natF : Filtration ℕ m := Filtration.natural M hMm
  have hτm (k : ℕ) : Measurable (τ k) := (hB.isStoppingTime k).measurable'.untopD 0
  let X : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ((τ (k + 1) ω - τ k ω : ℝ≥0) : ℝ≥0∞)
  let Y : ℕ → Ω → ℝ := fun k ω ↦ (τ (k + 1) ω : ℝ) - (τ k ω : ℝ)
  let Z : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ‖M (k + 1) ω - M k ω‖ₑ
  let S : ℕ → Set Ω := fun k ↦ {ω | discreteQuadraticVariation M k ω ≤ t}
  have hPairSm : ∀ k, StronglyMeasurable (fun ω ↦ (M k ω, τ k ω)) := fun k ↦
    ((hB.measurable k).prodMk (hτm k)).stronglyMeasurable
  let pairF : Filtration ℕ m := Filtration.natural (fun k ω ↦ (M k ω, τ k ω)) hPairSm
  have hYX (k : ℕ) (ω : Ω) : ‖Y k ω‖ₑ = X k ω := by
    have hnonneg : 0 ≤ Y k ω := by
      exact sub_nonneg.mpr (by exact_mod_cast hB.monotone ω k.le_succ)
    rw [Real.enorm_eq_ofReal hnonneg]
    change ENNReal.ofReal ((τ (k + 1) ω : ℝ) - (τ k ω : ℝ)) = _
    rw [← NNReal.coe_sub (hB.monotone ω k.le_succ), ENNReal.ofReal_coe_nnreal]
  have hrealX (k : ℕ) : (fun ω ↦ (X k ω).toReal) = Y k := by
    funext ω
    change (((τ (k + 1) ω - τ k ω : ℝ≥0) : ℝ≥0∞).toReal) = _
    rw [ENNReal.coe_toReal, NNReal.coe_sub (hB.monotone ω k.le_succ)]
  have hτP (j k : ℕ) (hjk : j ≤ k) : StronglyMeasurable[pairF k] (τ j) :=
    (Filtration.stronglyAdapted_natural hPairSm j).snd.mono (pairF.mono hjk)
  have hY (k : ℕ) : StronglyMeasurable[pairF (k + 1)] (Y k) :=
    (((hτP (k + 1) (k + 1) le_rfl).measurable.coe_nnreal_real).sub
      ((hτP k (k + 1) k.le_succ).measurable.coe_nnreal_real)).stronglyMeasurable
  have hSP (k : ℕ) : MeasurableSet[pairF k] (S k) :=
    measurableSet_le (adapted_discreteQuadraticVariation (𝓕 := pairF)
      (fun j ↦ (Filtration.stronglyAdapted_natural hPairSm j).fst.measurable) k) measurable_const
  have hSN (k : ℕ) : MeasurableSet[natF k] (S k) :=
    measurableSet_le (adapted_discreteQuadraticVariation (𝓕 := natF)
      (fun j ↦ (Filtration.stronglyAdapted_natural hMm j).measurable) k) measurable_const
  have hglobal (k : ℕ) : ∫⁻ ω, X k ω ^ 2 ∂P ≤ 4 * ∫⁻ ω, Z k ω ^ 4 ∂P := by
    have h := setLIntegral_sq_le_four_of_condLExp_sq_le (P := P)
      (G := natF k) (H := pairF k) (X := X k) (Z := Z k) (S := Set.univ)
      (natF.le k) (pairF.le k) (hB.condLExp_sq_le k) MeasurableSet.univ MeasurableSet.univ
    simpa only [Measure.restrict_univ] using h
  have hZfour (k : ℕ) : ∫⁻ ω, Z k ω ^ 4 ∂P ≤ 1 := lintegral_enorm_pow_le_one (hjump k) 4
  have hY2 (k : ℕ) : MemLp (Y k) 2 P := by
    rw [memLp_iff]
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (μ := P) (f := Y k) (p := 2)
      (by norm_num) (by norm_num)
      ((hY k).measurable.mono (pairF.le (k + 1)) le_rfl).aestronglyMeasurable).2
    have hle : ∫⁻ ω, ‖Y k ω‖ₑ ^ 2 ∂P ≤ 4 := by
      calc
        ∫⁻ ω, ‖Y k ω‖ₑ ^ 2 ∂P = ∫⁻ ω, X k ω ^ 2 ∂P := lintegral_congr fun ω ↦ by rw [hYX]
        _ ≤ 4 * ∫⁻ ω, Z k ω ^ 4 ∂P := hglobal k
        _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left (hZfour k) (by norm_num)
        _ = 4 := mul_one 4
    have hlt : ∫⁻ ω, ‖Y k ω‖ₑ ^ 2 ∂P < ∞ := hle.trans_lt (by norm_num : (4 : ℝ≥0∞) < ∞)
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    simpa only [ENNReal.toReal_ofNat, h2, ENNReal.rpow_natCast] using hlt
  have hfinX (k : ℕ) : ∫⁻ ω, X k ω ∂P ≠ ∞ := by
    have hi : Integrable (Y k) P := (hY2 k).integrable (by norm_num)
    have heq : ∫⁻ ω, X k ω ∂P = ∫⁻ ω, ‖Y k ω‖ₑ ∂P := lintegral_congr fun ω ↦ (hYX k ω).symm
    rw [heq]
    exact hi.2.ne
  have hZtwo (k : ℕ) : ∫⁻ ω, Z k ω ^ 2 ∂P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_enorm_pow_le_one (hjump k) 2)
  have hcondExp (k : ℕ) : P[Y k | pairF k] =ᵐ[P]
      P[fun ω ↦ (M (k + 1) ω - M k ω) ^ 2 | natF k] := by
    have hXm : Measurable (X k) := ((hτm (k + 1)).sub (hτm k)).coe_nnreal_ennreal
    have ht1 := (toReal_condLExp (pairF k) hXm.aemeasurable (hfinX k)).symm
    rw [hrealX] at ht1
    have hZm : AEMeasurable (Z k ^ 2) P := ((hB.measurable (k + 1)).sub (hB.measurable k)).enorm.pow_const 2 |>.aemeasurable
    have ht2 := toReal_condLExp (natF k) hZm (hZtwo k)
    have hrealZ : (fun ω ↦ ((Z k ^ 2) ω).toReal) = fun ω ↦ (M (k + 1) ω - M k ω) ^ 2 := by
      funext ω
      simp [Z, toReal_enorm, Real.norm_eq_abs, sq_abs]
    rw [hrealZ] at ht2
    filter_upwards [ht1, hB.condLExp_eq k, ht2] with ω hω1 hω2 hω3
    change P⁻[X k | pairF k] ω = P⁻[Z k ^ 2 | natF k] ω at hω2
    rw [hω1, hω2, hω3]
  have h := lintegral_iSup_sq_compensated_le (𝓖 := pairF) (Y := Y) (S := S) hY hY2 hSP
  have hA := ae_toReal_discretePredictableVariation (𝓕 := natF)
    (fun k ↦ (hB.measurable k)) hjump
  have hsumY (k : ℕ) (ω : Ω) : ∑ j ∈ Finset.range k, Y j ω = (τ k ω : ℝ) := by
    simpa only [Y, hB.zero ω, NNReal.coe_zero, sub_zero] using
      (Finset.sum_range_sub (fun j ↦ (τ j ω : ℝ)) k)
  calc
    ∫⁻ ω, (⨆ k, ⨆ (_ : ∀ j < k, discreteQuadraticVariation M j ω ≤ t),
        ‖(τ k ω : ℝ) - (discretePredictableVariation natF P M k ω).toReal‖ₑ) ^ 2 ∂P =
      ∫⁻ ω, (⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j),
        ‖∑ j ∈ Finset.range k, (Y j ω - P[Y j | pairF j] ω)‖ₑ) ^ 2 ∂P := by
          apply lintegral_congr_ae
          filter_upwards [hA, ae_all_iff.2 hcondExp] with ω hωA hωC
          simp only [S, hωA, hωC, Finset.sum_sub_distrib, hsumY, Set.mem_ofPred_eq]
    _ ≤ 4 * ∑' k, ∫⁻ ω in S k, ‖Y k ω‖ₑ ^ 2 ∂P := h
    _ = 4 * ∑' k, ∫⁻ ω in S k, X k ω ^ 2 ∂P := by
      apply congrArg (fun x : ℝ≥0∞ ↦ 4 * x)
      apply tsum_congr
      intro k
      exact lintegral_congr fun ω ↦ by rw [hYX]
    _ ≤ 4 * ∑' k, 4 * ∫⁻ ω in S k, Z k ω ^ 4 ∂P := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply ENNReal.tsum_le_tsum
      intro k
      exact setLIntegral_sq_le_four_of_condLExp_sq_le (natF.le k) (pairF.le k)
        (hB.condLExp_sq_le k) (hSN k) (hSP k)
    _ = 16 * ∑' k, ∫⁻ ω in {ω | discreteQuadraticVariation M k ω ≤ t},
        ‖M (k + 1) ω - M k ω‖ₑ ^ 4 ∂P := by
      rw [ENNReal.tsum_mul_left]
      simp only [S, Z]
      ring

private lemma edist_eq_enorm_toReal_sub_of_ne_top {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    edist x y = ‖x.toReal - y.toReal‖ₑ := by
  rcases le_total x y with h | h
  · rw [ENNReal.edist_eq_max, tsub_eq_zero_of_le h, zero_max]
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonpos (sub_nonpos.mpr (ENNReal.toReal_mono hy h)),
      neg_sub, ← ENNReal.toReal_sub_of_le h hy, ENNReal.ofReal_toReal (ENNReal.sub_ne_top hy)]
  · rw [ENNReal.edist_eq_max, tsub_eq_zero_of_le h, max_zero]
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hx h)),
      ← ENNReal.toReal_sub_of_le h hx, ENNReal.ofReal_toReal (ENNReal.sub_ne_top hx)]

private lemma add_sq_le_two_mul_sq (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow x y (p := 2) (by norm_num)
  norm_num at h
  rwa [mul_add] at h

private lemma lintegral_iSup_sq_max_clock_errors_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℕ m} {𝓑 : Filtration ℝ≥0 m}
    {M : ℕ → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hM : Martingale M 𝓕 P) (hB : IsSkorohodEmbedding 𝓑 P M B τ)
    (hjump : ∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω - M k ω| ≤ 1) (t : ℝ≥0∞) :
    ∫⁻ ω, (⨆ k, ⨆ (_ : ∀ j < k, discreteQuadraticVariation M j ω ≤ t),
      max ‖(τ k ω : ℝ) - (discreteQuadraticVariation M k ω).toReal‖ₑ
        ‖(discreteQuadraticVariation M k ω).toReal -
          (discretePredictableVariation 𝓕 P M k ω).toReal‖ₑ) ^ 2 ∂P ≤
      88 * ∑' k, ∫⁻ ω in {ω | discreteQuadraticVariation M k ω ≤ t},
        ‖M (k + 1) ω - M k ω‖ₑ ^ 4 ∂P := by
  classical
  let hMm : ∀ k, StronglyMeasurable (M k) := fun k ↦ (hB.measurable k).stronglyMeasurable
  let natF : Filtration ℕ m := Filtration.natural M hMm
  let S : ℕ → Set Ω := fun k ↦ {ω | discreteQuadraticVariation M k ω ≤ t}
  let U₁ : ℕ → Ω → ℝ := fun k ω ↦ (τ k ω : ℝ) - (discretePredictableVariation natF P M k ω).toReal
  let U₂ : ℕ → Ω → ℝ := fun k ω ↦ (discreteQuadraticVariation M k ω).toReal -
    (discretePredictableVariation natF P M k ω).toReal
  let U₃ : ℕ → Ω → ℝ := fun k ω ↦ (discreteQuadraticVariation M k ω).toReal -
    (discretePredictableVariation 𝓕 P M k ω).toReal
  let U₀ : ℕ → Ω → ℝ := fun k ω ↦ (τ k ω : ℝ) - (discreteQuadraticVariation M k ω).toReal
  let E₁ : Ω → ℝ≥0∞ := fun ω ↦ (⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), ‖U₁ k ω‖ₑ) ^ 2
  let E₂ : Ω → ℝ≥0∞ := fun ω ↦ (⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), ‖U₂ k ω‖ₑ) ^ 2
  let E₃ : Ω → ℝ≥0∞ := fun ω ↦ (⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), ‖U₃ k ω‖ₑ) ^ 2
  let R : ℝ≥0∞ := ∑' k, ∫⁻ ω in S k, ‖M (k + 1) ω - M k ω‖ₑ ^ 4 ∂P
  have hNatM : Martingale M natF P := martingale_natural_of_martingale hM
  have hI₁ := lintegral_iSup_sq_embedding_sub_naturalPredictable_le hB hjump t
  have hI₂ := lintegral_iSup_sq_toReal_quadratic_sub_predictable_le hNatM hjump t
  have hI₃ := lintegral_iSup_sq_toReal_quadratic_sub_predictable_le hM hjump t
  change ∫⁻ ω, E₁ ω ∂P ≤ 16 * R at hI₁
  change ∫⁻ ω, E₂ ω ∂P ≤ 4 * R at hI₂
  change ∫⁻ ω, E₃ ω ∂P ≤ 4 * R at hI₃
  have hQ := measurable_discreteQuadraticVariation hB.measurable
  have hS (k : ℕ) : MeasurableSet (S k) := measurableSet_le (hQ k) measurable_const
  have hCN := measurable_discretePredictableVariation natF P M
  have hCF := measurable_discretePredictableVariation 𝓕 P M
  have hτm (k : ℕ) : Measurable (τ k) := (hB.isStoppingTime k).measurable'.untopD 0
  have hU₁ (k : ℕ) : Measurable (U₁ k) := (hτm k).coe_nnreal_real.sub (hCN k).ennreal_toReal
  have hU₂ (k : ℕ) : Measurable (U₂ k) := (hQ k).ennreal_toReal.sub (hCN k).ennreal_toReal
  have hU₃ (k : ℕ) : Measurable (U₃ k) := (hQ k).ennreal_toReal.sub (hCF k).ennreal_toReal
  have hE₁ : Measurable E₁ := (measurable_iSup_of_forall_lt_mem (fun k ↦ (hU₁ k).enorm) hS).pow_const 2
  have hE₂ : Measurable E₂ := (measurable_iSup_of_forall_lt_mem (fun k ↦ (hU₂ k).enorm) hS).pow_const 2
  have hE₃ : Measurable E₃ := (measurable_iSup_of_forall_lt_mem (fun k ↦ (hU₃ k).enorm) hS).pow_const 2
  have hpoint (ω : Ω) : (⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), max ‖U₀ k ω‖ₑ ‖U₃ k ω‖ₑ) ^ 2 ≤
      4 * E₁ ω + 4 * E₂ ω + 2 * E₃ ω := by
    let e₁ : ℝ≥0∞ := ⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), ‖U₁ k ω‖ₑ
    let e₂ : ℝ≥0∞ := ⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), ‖U₂ k ω‖ₑ
    let e₃ : ℝ≥0∞ := ⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), ‖U₃ k ω‖ₑ
    have hbase : (⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), max ‖U₀ k ω‖ₑ ‖U₃ k ω‖ₑ) ≤
        e₁ + e₂ + e₃ := by
      refine iSup_le fun k ↦ iSup_le fun hω ↦ max_le ?_ ?_
      · have h₁ : ‖U₁ k ω‖ₑ ≤ e₁ := le_iSup_of_le k (le_iSup_of_le hω le_rfl)
        have h₂ : ‖U₂ k ω‖ₑ ≤ e₂ := le_iSup_of_le k (le_iSup_of_le hω le_rfl)
        have heq : U₀ k ω = U₁ k ω - U₂ k ω := by
          dsimp [U₀, U₁, U₂]
          ring
        rw [heq]
        exact (enorm_sub_le.trans (add_le_add h₁ h₂)).trans (le_add_right le_rfl)
      · have h₃ : ‖U₃ k ω‖ₑ ≤ e₃ := le_iSup_of_le k (le_iSup_of_le hω le_rfl)
        exact h₃.trans (le_add_left le_rfl)
    calc
      (⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), max ‖U₀ k ω‖ₑ ‖U₃ k ω‖ₑ) ^ 2 ≤
          (e₁ + e₂ + e₃) ^ 2 := pow_le_pow_left₀ zero_le hbase 2
      _ = ((e₁ + e₂) + e₃) ^ 2 := by rw [add_assoc]
      _ ≤ 2 * (e₁ + e₂) ^ 2 + 2 * e₃ ^ 2 := add_sq_le_two_mul_sq _ _
      _ ≤ 2 * (2 * e₁ ^ 2 + 2 * e₂ ^ 2) + 2 * e₃ ^ 2 := by
        apply add_le_add _ le_rfl
        exact mul_le_mul_of_nonneg_left (add_sq_le_two_mul_sq _ _) (by norm_num)
      _ = 4 * E₁ ω + 4 * E₂ ω + 2 * E₃ ω := by ring
  calc
    ∫⁻ ω, (⨆ k, ⨆ (_ : ∀ j < k, discreteQuadraticVariation M j ω ≤ t),
        max ‖(τ k ω : ℝ) - (discreteQuadraticVariation M k ω).toReal‖ₑ
          ‖(discreteQuadraticVariation M k ω).toReal -
            (discretePredictableVariation 𝓕 P M k ω).toReal‖ₑ) ^ 2 ∂P ≤
        ∫⁻ ω, (4 * E₁ ω + 4 * E₂ ω + 2 * E₃ ω) ∂P := by
          apply lintegral_mono
          intro ω
          change (⨆ k, ⨆ (_ : ∀ j < k, ω ∈ S j), max ‖U₀ k ω‖ₑ ‖U₃ k ω‖ₑ) ^ 2 ≤ _
          exact hpoint ω
    _ = 4 * ∫⁻ ω, E₁ ω ∂P + 4 * ∫⁻ ω, E₂ ω ∂P + 2 * ∫⁻ ω, E₃ ω ∂P := by
      have h₁ := lintegral_add_left (μ := P) ((hE₁.const_mul 4).add (hE₂.const_mul 4))
        (fun ω ↦ 2 * E₃ ω)
      have h₂ := lintegral_add_left (μ := P) (hE₁.const_mul 4) (fun ω ↦ 4 * E₂ ω)
      have h₃ := lintegral_const_mul (μ := P) 4 hE₁
      have h₄ := lintegral_const_mul (μ := P) 4 hE₂
      have h₅ := lintegral_const_mul (μ := P) 2 hE₃
      simp only [Pi.add_apply] at h₁ h₂ h₃ h₄ h₅
      rw [h₁, h₂, h₃, h₄, h₅]
    _ ≤ 4 * (16 * R) + 4 * (4 * R) + 2 * (4 * R) := by
      apply add_le_add (add_le_add _ _) _
      · exact mul_le_mul_of_nonneg_left hI₁ (by norm_num)
      · exact mul_le_mul_of_nonneg_left hI₂ (by norm_num)
      · exact mul_le_mul_of_nonneg_left hI₃ (by norm_num)
    _ = 88 * R := by ring

private lemma ae_discretePredictableVariation_ne_top {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℕ m} {M : ℕ → Ω → ℝ}
    (hjump : ∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω - M k ω| ≤ 1) :
    ∀ᵐ ω ∂P, ∀ k, discretePredictableVariation 𝓕 P M k ω ≠ ∞ := by
  have hfin (j : ℕ) : ∫⁻ ω, ‖M (j + 1) ω - M j ω‖ₑ ^ 2 ∂P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_enorm_pow_le_one (hjump j) 2)
  have htop : ∀ᵐ ω ∂P, ∀ j, P⁻[fun ω ↦ ‖M (j + 1) ω - M j ω‖ₑ ^ 2 | 𝓕 j] ω ≠ ∞ :=
    ae_all_iff.2 fun j ↦ condLExp_ne_top (hfin j)
  filter_upwards [htop] with ω hω
  intro k
  exact ENNReal.sum_ne_top.2 fun j hj ↦ hω j

private lemma clock_errors_ae_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℕ m} {M : ℕ → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hjump : ∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω - M k ω| ≤ 1) (t : ℝ≥0∞) :
    (fun ω ↦ ⨆ (k : ℕ), ⨆ (_ : (k : WithTop ℕ) ≤
        hittingAfter (discreteQuadraticVariation M) (Set.Ioi t) 0 ω),
      max (edist (τ k ω : ℝ≥0∞) (discreteQuadraticVariation M k ω))
        (edist (discreteQuadraticVariation M k ω) (discretePredictableVariation 𝓕 P M k ω))) =ᵐ[P]
    (fun ω ↦ ⨆ (k : ℕ), ⨆ (_ : ∀ j < k, discreteQuadraticVariation M j ω ≤ t),
      max ‖(τ k ω : ℝ) - (discreteQuadraticVariation M k ω).toReal‖ₑ
        ‖(discreteQuadraticVariation M k ω).toReal -
          (discretePredictableVariation 𝓕 P M k ω).toReal‖ₑ) := by
  have hQtop := discreteQuadraticVariation_ne_top M
  filter_upwards [ae_discretePredictableVariation_ne_top (𝓕 := 𝓕) hjump] with ω hω
  simp only [forall_lt_le_iff_coe_le_hittingAfter (discreteQuadraticVariation M) t]
  apply iSup_congr
  intro k
  apply iSup_congr
  intro hk
  rw [edist_eq_enorm_toReal_sub_of_ne_top (by simp) (hQtop k ω),
    edist_eq_enorm_toReal_sub_of_ne_top (hQtop k ω) (hω k), ENNReal.coe_toReal]

private lemma lintegral_iSup_sq_clock_errors_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℕ m} {𝓑 : Filtration ℝ≥0 m}
    {M : ℕ → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0}
    (hM : Martingale M 𝓕 P) (hB : IsSkorohodEmbedding 𝓑 P M B τ)
    (hjump : ∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω - M k ω| ≤ 1) (t : ℝ≥0∞) :
    ∫⁻ ω, (⨆ (k : ℕ), ⨆ (_ : (k : WithTop ℕ) ≤
        hittingAfter (discreteQuadraticVariation M) (Set.Ioi t) 0 ω),
      max (edist (τ k ω : ℝ≥0∞) (discreteQuadraticVariation M k ω))
        (edist (discreteQuadraticVariation M k ω) (discretePredictableVariation 𝓕 P M k ω))) ^ 2 ∂P ≤
      88 * ((t + 1) * ∫⁻ ω, (⨆ (k : ℕ), ‖M (k + 1) ω - M k ω‖ₑ) ^ 2 ∂P) := by
  have hJ : ∀ᵐ ω ∂P, (⨆ (k : ℕ), ‖M (k + 1) ω - M k ω‖ₑ) ≤ 1 := by
    filter_upwards [ae_all_iff.2 hjump] with ω hω
    exact iSup_le fun k ↦ enorm_le_one_of_abs_le_one (hω k)
  have hR := tsum_setLIntegral_fourth_le (P := P) (fun k ↦ hB.measurable k) hJ t
  have hmain := lintegral_iSup_sq_max_clock_errors_le hM hB hjump t
  calc
    ∫⁻ ω, (⨆ (k : ℕ), ⨆ (_ : (k : WithTop ℕ) ≤
          hittingAfter (discreteQuadraticVariation M) (Set.Ioi t) 0 ω),
        max (edist (τ k ω : ℝ≥0∞) (discreteQuadraticVariation M k ω))
          (edist (discreteQuadraticVariation M k ω) (discretePredictableVariation 𝓕 P M k ω))) ^ 2 ∂P =
      ∫⁻ ω, (⨆ (k : ℕ), ⨆ (_ : ∀ j < k, discreteQuadraticVariation M j ω ≤ t),
        max ‖(τ k ω : ℝ) - (discreteQuadraticVariation M k ω).toReal‖ₑ
          ‖(discreteQuadraticVariation M k ω).toReal -
            (discretePredictableVariation 𝓕 P M k ω).toReal‖ₑ) ^ 2 ∂P :=
        lintegral_congr_ae ((clock_errors_ae_eq (𝓕 := 𝓕) hjump t).mono
          (fun ω hω ↦ congrArg (fun x : ℝ≥0∞ ↦ x ^ 2) hω))
    _ ≤ 88 * ∑' k, ∫⁻ ω in {ω | discreteQuadraticVariation M k ω ≤ t},
        ‖M (k + 1) ω - M k ω‖ₑ ^ 4 ∂P := hmain
    _ ≤ 88 * ((t + 1) * ∫⁻ ω, (⨆ (k : ℕ), ‖M (k + 1) ω - M k ω‖ₑ) ^ 2 ∂P) :=
      mul_le_mul_of_nonneg_left hR (by norm_num)

private lemma lintegral_jump_sq_le_add_measure {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ → Ω → ℝ}
    (hM : ∀ k, Measurable (M k))
    (hjump : ∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω - M k ω| ≤ 1) (η : ℝ≥0∞) :
    ∫⁻ ω, (⨆ k, ‖M (k + 1) ω - M k ω‖ₑ) ^ 2 ∂P ≤
      η ^ 2 + P {ω | η ≤ ⨆ k, ‖M (k + 1) ω - M k ω‖ₑ} := by
  let J : Ω → ℝ≥0∞ := fun ω ↦ ⨆ k, ‖M (k + 1) ω - M k ω‖ₑ
  have hJm : Measurable J := Measurable.iSup fun k ↦ ((hM (k + 1)).sub (hM k)).enorm
  have hJ : ∀ᵐ ω ∂P, J ω ≤ 1 := by
    filter_upwards [ae_all_iff.2 hjump] with ω hω
    exact iSup_le fun k ↦ enorm_le_one_of_abs_le_one (hω k)
  have hpoint : ∀ᵐ ω ∂P, J ω ^ 2 ≤ η ^ 2 + {ω | η ≤ J ω}.indicator (fun _ ↦ 1) ω := by
    filter_upwards [hJ] with ω hω
    by_cases hηJ : η ≤ J ω
    · rw [Set.indicator_of_mem (s := {ω | η ≤ J ω}) hηJ]
      have hJ2 : J ω ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ zero_le hω 2
      exact hJ2.trans (le_add_left le_rfl)
    · rw [Set.indicator_of_notMem (s := {ω | η ≤ J ω}) hηJ, add_zero]
      exact pow_le_pow_left₀ zero_le (le_of_not_ge hηJ) 2
  change ∫⁻ ω, J ω ^ 2 ∂P ≤ _
  calc
    ∫⁻ ω, J ω ^ 2 ∂P ≤ ∫⁻ ω, (η ^ 2 + {ω | η ≤ J ω}.indicator (fun _ ↦ 1) ω) ∂P :=
      lintegral_mono_ae hpoint
    _ = (∫⁻ _, η ^ 2 ∂P) + ∫⁻ ω, {ω | η ≤ J ω}.indicator (fun _ ↦ 1) ω ∂P :=
      lintegral_add_left measurable_const _
    _ = η ^ 2 + P {ω | η ≤ J ω} := by
      rw [lintegral_const, lintegral_indicator (measurableSet_le measurable_const hJm)]
      simp

private lemma tendsto_lintegral_iSup_enorm_sq {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} {M : ∀ n, ℕ → Ω n → ℝ}
    (hP : ∀ n, IsProbabilityMeasure (P n)) (hM : ∀ n k, Measurable (M n k))
    (hjump : ∀ n k, ∀ᵐ ω ∂P n, |M n (k + 1) ω - M n k ω| ≤ 1)
    (hsmall : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto
      (fun n ↦ P n {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ ω, (⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ) ^ 2 ∂P n) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  let η : ℝ≥0∞ := min 1 (δ / 2)
  have hhalf : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  have hη : 0 < η := lt_min zero_lt_one hhalf
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηsq : η ^ 2 ≤ δ / 2 := by
    calc
      η ^ 2 = η * η := pow_two η
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hη1 zero_le
      _ = η := mul_one η
      _ ≤ δ / 2 := min_le_right _ _
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp (hsmall η hη) (δ / 2) hhalf
  refine ⟨N, fun n hn ↦ ?_⟩
  let _ := hP n
  calc
    ∫⁻ ω, (⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ) ^ 2 ∂P n ≤
        η ^ 2 + P n {ω | η ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ} :=
      lintegral_jump_sq_le_add_measure (fun k ↦ hM n k) (fun k ↦ hjump n k) η
    _ ≤ δ / 2 + δ / 2 := add_le_add hηsq (hN n hn)
    _ = δ := ENNReal.add_halves δ

/-- [kallenberg2021], Lemma 22.18: the embedding, quadratic and predictable clocks are close in
probability when the largest martingale jump tends to zero in probability. -/
theorem tendsto_measure_iSup_edist_discreteQuadraticVariation_of_isSkorohodEmbedding {Ω : ℕ → Type*}
    {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    {𝓕 : ∀ n, Filtration ℕ (m n)} {M : ∀ n, ℕ → Ω n → ℝ} {𝓑 : ∀ n, Filtration ℝ≥0 (m n)}
    {B : ∀ n, ℝ≥0 → Ω n → ℝ} {τ : ∀ n, ℕ → Ω n → ℝ≥0} (hM : ∀ n, Martingale (M n) (𝓕 n) (P n))
    (hjump : ∀ n k, ∀ᵐ ω ∂P n, |M n (k + 1) ω - M n k ω| ≤ 1)
    (hsmall : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}) atTop (𝓝 0))
    (hB : ∀ n, IsSkorohodEmbedding (𝓑 n) (P n) (M n) (B n) (τ n)) (t : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ε ≤
      ⨆ (k : ℕ) (_ : (k : WithTop ℕ) ≤ hittingAfter (discreteQuadraticVariation (M n)) (Set.Ioi (t : ℝ≥0∞)) 0 ω),
        max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M n) k ω))
          (edist (discreteQuadraticVariation (M n) k ω) (discretePredictableVariation (𝓕 n) (P n) (M n) k ω))}) atTop (𝓝 0) := by
  have hP (n : ℕ) : IsProbabilityMeasure (P n) :=
    (hB n).isFiltrationBrownianReal.isBrownianReal.toIsPreBrownianReal.hasLaw_eval 0 |>.isProbabilityMeasure
  have hEnergy := tendsto_lintegral_iSup_enorm_sq hP (fun n k ↦ (hB n).measurable k) hjump hsmall
  suffices hfinite : ∀ {ε : ℝ≥0∞}, 0 < ε → ε ≠ ∞ → Tendsto (fun n ↦ P n {ω | ε ≤
      ⨆ (k : ℕ) (_ : (k : WithTop ℕ) ≤ hittingAfter (discreteQuadraticVariation (M n)) (Set.Ioi (t : ℝ≥0∞)) 0 ω),
        max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M n) k ω))
          (edist (discreteQuadraticVariation (M n) k ω) (discretePredictableVariation (𝓕 n) (P n) (M n) k ω))}) atTop (𝓝 0) by
    by_cases htop : ε = ∞
    · subst ε
      have h1 := hfinite zero_lt_one ENNReal.one_ne_top
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
        (Eventually.of_forall fun n ↦ zero_le) (Eventually.of_forall fun n ↦ measure_mono ?_)
      intro ω hω
      change ∞ ≤ _ at hω
      exact le_trans le_top hω
    · exact hfinite hε htop
  intro ε hε hεtop
  let F : ∀ n, Ω n → ℝ≥0∞ := fun n ω ↦
    ⨆ (k : ℕ) (_ : (k : WithTop ℕ) ≤ hittingAfter (discreteQuadraticVariation (M n)) (Set.Ioi (t : ℝ≥0∞)) 0 ω),
      max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M n) k ω))
        (edist (discreteQuadraticVariation (M n) k ω) (discretePredictableVariation (𝓕 n) (P n) (M n) k ω))
  let G : ∀ n, Ω n → ℝ≥0∞ := fun n ω ↦
    ⨆ (k : ℕ) (_ : ∀ j < k, discreteQuadraticVariation (M n) j ω ≤ (t : ℝ≥0∞)),
      max ‖(τ n k ω : ℝ) - (discreteQuadraticVariation (M n) k ω).toReal‖ₑ
        ‖(discreteQuadraticVariation (M n) k ω).toReal -
          (discretePredictableVariation (𝓕 n) (P n) (M n) k ω).toReal‖ₑ
  have hτm (n k : ℕ) : Measurable (τ n k) := ((hB n).isStoppingTime k).measurable'.untopD 0
  have hQ (n : ℕ) := measurable_discreteQuadraticVariation (hB n).measurable
  have hA (n : ℕ) := measurable_discretePredictableVariation (𝓕 n) (P n) (M n)
  have hV (n k : ℕ) : Measurable (fun ω ↦
      max ‖(τ n k ω : ℝ) - (discreteQuadraticVariation (M n) k ω).toReal‖ₑ
        ‖(discreteQuadraticVariation (M n) k ω).toReal -
          (discretePredictableVariation (𝓕 n) (P n) (M n) k ω).toReal‖ₑ) := by
    exact (((hτm n k).coe_nnreal_real.sub (hQ n k).ennreal_toReal).enorm).max
      ((hQ n k).ennreal_toReal.sub (hA n k).ennreal_toReal).enorm
  have hS (n k : ℕ) : MeasurableSet {ω | discreteQuadraticVariation (M n) k ω ≤ (t : ℝ≥0∞)} :=
    measurableSet_le (hQ n k) measurable_const
  have hG (n : ℕ) : Measurable (G n) := measurable_iSup_of_forall_lt_mem (hV n) (hS n)
  have hFG (n : ℕ) : F n =ᵐ[P n] G n := clock_errors_ae_eq (hjump n) (t : ℝ≥0∞)
  have hF2 (n : ℕ) : AEMeasurable (fun ω ↦ F n ω ^ 2) (P n) := by
    apply (hG n).pow_const 2 |>.aemeasurable.congr
    exact (hFG n).mono fun ω hω ↦ congrArg (fun x : ℝ≥0∞ ↦ x ^ 2) hω.symm
  have hbound (n : ℕ) : P n {ω | ε ≤ F n ω} ≤
      (88 * (((t : ℝ≥0∞) + 1) * ∫⁻ ω, (⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ) ^ 2 ∂P n)) / ε ^ 2 := by
    let _ := hP n
    have hset : {ω | ε ≤ F n ω} = {ω | ε ^ 2 ≤ F n ω ^ 2} := by
      ext ω
      change ε ≤ F n ω ↔ ε ^ 2 ≤ F n ω ^ 2
      have hs : ε ^ (2 : ℝ) ≤ F n ω ^ (2 : ℝ) ↔ ε ≤ F n ω :=
        ENNReal.rpow_le_rpow_iff (by norm_num)
      have hs' : ε ^ 2 ≤ F n ω ^ 2 ↔ ε ≤ F n ω := by
        norm_num [ENNReal.rpow_natCast] at hs
        exact hs
      exact hs'.symm
    have hmarkov := meas_ge_le_lintegral_div (hF2 n) (pow_ne_zero 2 hε.ne') (ENNReal.pow_ne_top hεtop)
    rw [← hset] at hmarkov
    exact hmarkov.trans (ENNReal.div_le_div_right
      (lintegral_iSup_sq_clock_errors_le (hM n) (hB n) (hjump n) (t : ℝ≥0∞)) _)
  have hUpper : Tendsto (fun n ↦
      (88 * (((t : ℝ≥0∞) + 1) * ∫⁻ ω, (⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ) ^ 2 ∂P n)) / ε ^ 2)
      atTop (𝓝 0) := by
    have hmul := ENNReal.Tendsto.const_mul hEnergy (a := 88 * ((t : ℝ≥0∞) + 1))
      (Or.inr (by finiteness))
    have hdiv := ENNReal.Tendsto.div_const hmul (b := ε ^ 2) (Or.inr (pow_ne_zero 2 hε.ne'))
    simpa only [mul_assoc, mul_zero, ENNReal.zero_div] using hdiv
  change Tendsto (fun n ↦ P n {ω | ε ≤ F n ω}) atTop (𝓝 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun n ↦ zero_le) (Eventually.of_forall hbound)

end Kallenberg.Internal.FunctionalConvergence
