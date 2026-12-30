/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.AdjointTests
public import Kallenberg.Internal.MalliavinCalculus.ClosedChain
public import Kallenberg.Internal.MalliavinCalculus.GaussianStein
import all Kallenberg.Internal.MalliavinCalculus.ProductStein -- for the private helper `cutoff_eventually`
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Auxiliary results: Pulling a factor through divergence

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

namespace ScalarFactor

/-- The inner product of two square-integrable random elements is integrable. -/
private lemma integrable_inner_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Ω → E} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ inner ℝ (f ω) (g ω)) P := by
  have h := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  refine h.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hfω hgω
  rw [hfω, hgω]

/-- Duality for a bounded test pair in the derivative graph. -/
private lemma bounded_test_identity {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ξ γ : Ω → ℝ} {U Y : Ω → H} {T : Ω → ℝ} {W : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hY : HasDivergence ζ P Y γ)
    (hT : HasMalliavinDerivative ζ P 2 T W)
    {C : ℝ} (hTb : ∀ ω, |T ω| ≤ C) (hWb : ∀ ω, ‖W ω‖ ≤ C) :
    ∫ ω, inner ℝ (W ω) (ξ ω • Y ω) ∂P =
      ∫ ω, T ω * (ξ ω * γ ω - inner ℝ (U ω) (Y ω)) ∂P := by
  classical
  obtain ⟨c, B, hB, hc⟩ := GaussianStein.cutoff
  obtain ⟨N, hN⟩ := exists_nat_ge C
  let X : ℕ → Ω → ℝ := fun m ω ↦ c m (ξ ω) * T ω
  let Z : ℕ → Ω → H := fun m ω ↦
    (deriv (c m) (ξ ω) * T ω) • U ω + c m (ξ ω) • W ω
  have hXZseq (m : ℕ) : HasMalliavinDerivative ζ P 2 (X m) (Z m) := by
    let fm : (Fin 2 → ℝ) → ℝ := fun z ↦ c m (z 0) * c N (z 1)
    have hprod_m := GaussianStein.product (hc m).1 (hc N).1 (hc m).2.1 (hc N).2.1
    have hchain := hasMalliavinDerivative_chain_rule hζ hζm (p := 2) (by norm_num) (by norm_num)
      (n := 2) (ξ := ![ξ, T]) (U := ![U, W]) (f := fm) hprod_m.1 hprod_m.2.1
      (fun i ↦ by
        fin_cases i
        · simpa using hξ
        · simpa using hT)
    have hval : X m = (fun ω ↦ fm (fun i ↦ ![ξ, T] i ω)) := by
      funext ω
      have hTle : |T ω| ≤ (N : ℝ) + 1 := by linarith [hTb ω, hN]
      have hcut := (hc N).2.2.2 (T ω) hTle
      dsimp only [X, fm]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hcut.1]
    have hder : Z m = (fun ω ↦ ∑ i, partialDeriv i fm (fun j ↦ ![ξ, T] j ω) • ![U, W] i ω) := by
      funext ω
      have hTle : |T ω| ≤ (N : ℝ) + 1 := by linarith [hTb ω, hN]
      have hcut := (hc N).2.2.2 (T ω) hTle
      have hpart := hprod_m.2.2 (fun i ↦ ![ξ, T] i ω)
      have hz0 : (fun i : Fin 2 ↦ ![ξ, T] i ω) 0 = ξ ω := rfl
      have hz1 : (fun i : Fin 2 ↦ ![ξ, T] i ω) 1 = T ω := rfl
      dsimp only [Z]
      rw [Fin.sum_univ_two, hpart.1, hpart.2]
      simp only [hz0, hz1, hcut.1, hcut.2, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hval, hder]
    exact hchain
  have hbX : MemLp (fun ω ↦ C * |ξ ω|) 2 P := by
    simpa only [Real.norm_eq_abs] using (hξ.1.1.norm.const_mul C)
  have hXlim : Tendsto (fun m ↦ eLpNorm (X m - fun ω ↦ ξ ω * T ω) 2 P) atTop (𝓝 0) := by
    refine GraphLimits.dominated (p := 2) (by norm_num) (by norm_num)
      (X := X) (x := fun ω ↦ ξ ω * T ω) (B := fun ω ↦ C * |ξ ω|)
      (fun m ↦ (hXZseq m).1.1.aestronglyMeasurable) hbX ?_ ?_
    · intro m
      filter_upwards with ω
      have h1 : |c m (ξ ω)| ≤ |ξ ω| := ((hc m).2.2.1 (ξ ω)).1
      have h2 : |T ω| ≤ C := hTb ω
      dsimp only [X]
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_comm _ _)
    · filter_upwards with ω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutoff_eventually (fun n x hx => (hc n).2.2.2 x hx) (ξ ω)] with m hm
      show ξ ω * T ω = X m ω
      simp only [X, hm.1]
  have hbZ : MemLp (fun ω ↦ (B * C) * ‖U ω‖ + C * |ξ ω|) 2 P := by
    have h1 : MemLp (fun ω ↦ (B * C) * ‖U ω‖) 2 P :=
      hξ.2.1.1.norm.const_mul (B * C)
    have h2 : MemLp (fun ω ↦ C * |ξ ω|) 2 P := hbX
    exact h1.add h2
  have hZlim : Tendsto (fun m ↦ eLpNorm (Z m - fun ω ↦ T ω • U ω + ξ ω • W ω) 2 P) atTop (𝓝 0) := by
    refine GraphLimits.dominated (p := 2) (by norm_num) (by norm_num)
      (X := Z) (x := fun ω ↦ T ω • U ω + ξ ω • W ω)
      (B := fun ω ↦ (B * C) * ‖U ω‖ + C * |ξ ω|)
      (fun m ↦ (hXZseq m).2.1.1.aestronglyMeasurable) hbZ ?_ ?_
    · intro m
      filter_upwards with ω
      have hderiv : |deriv (c m) (ξ ω)| ≤ B := ((hc m).2.2.1 (ξ ω)).2
      have hcabs : |c m (ξ ω)| ≤ |ξ ω| := ((hc m).2.2.1 (ξ ω)).1
      have hTle : |T ω| ≤ C := hTb ω
      have hWle : ‖W ω‖ ≤ C := hWb ω
      have hBnonneg : 0 ≤ B := by linarith [hB]
      have hmul : |deriv (c m) (ξ ω)| * |T ω| ≤ B * C :=
        mul_le_mul hderiv hTle (abs_nonneg _) hBnonneg
      have hterm1 : (|deriv (c m) (ξ ω)| * |T ω|) * ‖U ω‖ ≤ (B * C) * ‖U ω‖ :=
        mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
      have hterm2 : |c m (ξ ω)| * ‖W ω‖ ≤ |ξ ω| * C :=
        mul_le_mul hcabs hWle (norm_nonneg _) (abs_nonneg _)
      calc
        ‖Z m ω‖ = ‖(deriv (c m) (ξ ω) * T ω) • U ω + c m (ξ ω) • W ω‖ := rfl
        _ ≤ ‖(deriv (c m) (ξ ω) * T ω) • U ω‖ + ‖c m (ξ ω) • W ω‖ := norm_add_le _ _
        _ = (|deriv (c m) (ξ ω)| * |T ω|) * ‖U ω‖ + |c m (ξ ω)| * ‖W ω‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_mul]
        _ ≤ (B * C) * ‖U ω‖ + |ξ ω| * C := add_le_add hterm1 hterm2
        _ = (B * C) * ‖U ω‖ + C * |ξ ω| := by rw [mul_comm (|ξ ω|) C]
    · filter_upwards with ω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutoff_eventually (fun n x hx => (hc n).2.2.2 x hx) (ξ ω)] with m hm
      show T ω • U ω + ξ ω • W ω = Z m ω
      simp only [Z, hm.1, hm.2, one_mul]
  have hXZmain : HasMalliavinDerivative ζ P 2 (fun ω ↦ ξ ω * T ω)
      (fun ω ↦ T ω • U ω + ξ ω • W ω) :=
    SmoothCore.closed hζm (by norm_num) (by norm_num) X Z _ _ hXZseq hXlim hZlim
  have hdual := hY.2.2 (fun ω ↦ ξ ω * T ω) (fun ω ↦ T ω • U ω + ξ ω • W ω) hXZmain
  have hTU_mem : MemLp (fun ω ↦ T ω • U ω) 2 P := by
    have hTtop : MemLp T ∞ P := memLp_top_of_bound hT.1.1.aestronglyMeasurable C
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hTb ω)
    exact MemLp.smul hTtop hξ.2.1.1
  have hξW_mem : MemLp (fun ω ↦ ξ ω • W ω) 2 P := by
    have hWtop : MemLp W ∞ P := memLp_top_of_bound hT.2.1.1.aestronglyMeasurable C
      (Eventually.of_forall fun ω => hWb ω)
    exact MemLp.smul hξ.1.1 hWtop
  have hTU_int : Integrable (fun ω ↦ inner ℝ (T ω • U ω) (Y ω)) P :=
    integrable_inner_of_memLp hTU_mem hY.1.1
  have hξW_int : Integrable (fun ω ↦ inner ℝ (ξ ω • W ω) (Y ω)) P :=
    integrable_inner_of_memLp hξW_mem hY.1.1
  have hsplit : ∫ ω, inner ℝ (T ω • U ω + ξ ω • W ω) (Y ω) ∂P =
      (∫ ω, inner ℝ (T ω • U ω) (Y ω) ∂P) +
        ∫ ω, inner ℝ (ξ ω • W ω) (Y ω) ∂P := by
    rw [← integral_add hTU_int hξW_int]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by
      change inner ℝ (T ω • U ω + ξ ω • W ω) (Y ω) =
        inner ℝ (T ω • U ω) (Y ω) + inner ℝ (ξ ω • W ω) (Y ω)
      rw [inner_add_left]
  have hsum : (∫ ω, inner ℝ (T ω • U ω) (Y ω) ∂P) +
      (∫ ω, inner ℝ (ξ ω • W ω) (Y ω) ∂P) =
      ∫ ω, ξ ω * T ω * γ ω ∂P :=
    hsplit.symm.trans hdual
  have hB_eq : ∫ ω, inner ℝ (ξ ω • W ω) (Y ω) ∂P =
      (∫ ω, ξ ω * T ω * γ ω ∂P) - ∫ ω, inner ℝ (T ω • U ω) (Y ω) ∂P := by
    linarith [hsum]
  have hinner_smul : ∫ ω, inner ℝ (ξ ω • W ω) (Y ω) ∂P =
      ∫ ω, inner ℝ (W ω) (ξ ω • Y ω) ∂P := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by
      change inner ℝ (ξ ω • W ω) (Y ω) = inner ℝ (W ω) (ξ ω • Y ω)
      rw [real_inner_smul_left, real_inner_smul_right]
  let f1 : Ω → ℝ := fun ω ↦ T ω * (ξ ω * γ ω)
  let f2 : Ω → ℝ := fun ω ↦ T ω * inner ℝ (U ω) (Y ω)
  have hξγ_int : Integrable (fun ω ↦ ξ ω * γ ω) P :=
    hξ.1.1.integrable_mul hY.2.1.1
  have h1_int : Integrable f1 P := by
    have hT_smul : Integrable (fun ω ↦ T ω • (ξ ω * γ ω)) P :=
      hξγ_int.bdd_smul (f := fun ω ↦ ξ ω * γ ω) C hT.1.1.aestronglyMeasurable
        (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hTb ω)
    simpa only [f1, smul_eq_mul] using hT_smul
  have h_inner_int : Integrable (fun ω ↦ inner ℝ (U ω) (Y ω)) P :=
    integrable_inner_of_memLp hξ.2.1.1 hY.1.1
  have h2_int : Integrable f2 P := by
    have hT_smul : Integrable (fun ω ↦ T ω • inner ℝ (U ω) (Y ω)) P :=
      h_inner_int.bdd_smul (f := fun ω ↦ inner ℝ (U ω) (Y ω)) C hT.1.1.aestronglyMeasurable
        (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hTb ω)
    simpa only [f2, smul_eq_mul] using hT_smul
  have hD_eq_f1 : (∫ ω, ξ ω * T ω * γ ω ∂P) = ∫ ω, f1 ω ∂P := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by
      change ξ ω * T ω * γ ω = T ω * (ξ ω * γ ω)
      ring
  have hA_eq_f2 : (∫ ω, inner ℝ (T ω • U ω) (Y ω) ∂P) = ∫ ω, f2 ω ∂P := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by
      change inner ℝ (T ω • U ω) (Y ω) = T ω * inner ℝ (U ω) (Y ω)
      rw [real_inner_smul_left]
  have hsub : (∫ ω, f1 ω ∂P) - (∫ ω, f2 ω ∂P) =
      ∫ ω, T ω * (ξ ω * γ ω - inner ℝ (U ω) (Y ω)) ∂P := by
    rw [← integral_sub h1_int h2_int]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by
      change T ω * (ξ ω * γ ω) - T ω * inner ℝ (U ω) (Y ω) =
        T ω * (ξ ω * γ ω - inner ℝ (U ω) (Y ω))
      ring
  calc
    ∫ ω, inner ℝ (W ω) (ξ ω • Y ω) ∂P
        = ∫ ω, inner ℝ (ξ ω • W ω) (Y ω) ∂P := hinner_smul.symm
    _ = (∫ ω, ξ ω * T ω * γ ω ∂P) - ∫ ω, inner ℝ (T ω • U ω) (Y ω) ∂P := hB_eq
    _ = (∫ ω, f1 ω ∂P) - (∫ ω, f2 ω ∂P) := by rw [hD_eq_f1, hA_eq_f2]
    _ = ∫ ω, T ω * (ξ ω * γ ω - inner ℝ (U ω) (Y ω)) ∂P := hsub

end ScalarFactor

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], Lemma 21.18: a scalar factor may be pulled out of divergence when both the
product input and the proposed output are in `L²`. -/
theorem hasDivergence_smul {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {ξ γ : Ω → ℝ} {U Y : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hY : HasDivergence ζ P Y γ)
    (hprod : MemGaussianLp ζ (fun ω ↦ ξ ω • Y ω) 2 P)
    (hout : MemGaussianLp ζ (fun ω ↦ ξ ω * γ ω - inner ℝ (U ω) (Y ω)) 2 P) :
    HasDivergence ζ P (fun ω ↦ ξ ω • Y ω)
      (fun ω ↦ ξ ω * γ ω - inner ℝ (U ω) (Y ω)) := by
  classical
  refine AdjointTests.ofSmooth hζ hζm hprod hout ?_
  intro η V hηV
  obtain ⟨c, B, hB, hc⟩ := GaussianStein.cutoff
  have hη : HasMalliavinDerivative ζ P 2 η V :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (p := 2) (by norm_num) hηV
  obtain ⟨CV, hCV⟩ := SmoothMoments.gradBound hηV
  let CV₀ : ℝ := max CV 0
  have hCV₀ : 0 ≤ CV₀ := le_max_right _ _
  have hVb : ∀ ω, ‖V ω‖ ≤ CV₀ := fun ω => (hCV ω).trans (le_max_left _ _)
  let T : ℕ → Ω → ℝ := fun k ω ↦ c k (η ω)
  let W : ℕ → Ω → H := fun k ω ↦ deriv (c k) (η ω) • V ω
  have hbound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (∀ ω, |T k ω| ≤ C) ∧ (∀ ω, ‖W k ω‖ ≤ C) := by
    obtain ⟨Ck, hCk⟩ := (hc k).2.1.exists_bound_of_continuous (hc k).1.continuous
    let Ck₀ : ℝ := max Ck 0
    let C : ℝ := max Ck₀ (B * CV₀)
    have hBpos : 0 ≤ B := by linarith [hB]
    refine ⟨C, ?_, ?_, ?_⟩
    · exact le_trans (le_max_right Ck 0) (le_max_left Ck₀ (B * CV₀))
    · intro ω
      calc
        |T k ω| = ‖c k (η ω)‖ := by simp only [T, Real.norm_eq_abs]
        _ ≤ Ck := hCk (η ω)
        _ ≤ Ck₀ := le_max_left Ck 0
        _ ≤ C := le_max_left Ck₀ (B * CV₀)
    · intro ω
      have hderiv : |deriv (c k) (η ω)| ≤ B := ((hc k).2.2.1 (η ω)).2
      calc
        ‖W k ω‖ = |deriv (c k) (η ω)| * ‖V ω‖ := by
          simp only [W, norm_smul, Real.norm_eq_abs]
        _ ≤ B * CV₀ := mul_le_mul hderiv (hVb ω) (norm_nonneg _) hBpos
        _ ≤ C := le_max_right Ck₀ (B * CV₀)
  have hTkWk (k : ℕ) : HasMalliavinDerivative ζ P 2 (T k) (W k) := by
    have hderiv_bound : ∃ C : ℝ, ∀ x, |deriv (c k) x| ≤ C :=
      ⟨B, fun x => ((hc k).2.2.1 x).2⟩
    have h := ClosedChain.unary hζ hζm (p := 2) (by norm_num) (by norm_num)
      (X := η) (U := V) (g := c k) (hc k).1 hderiv_bound hη
    simpa only [T, W, Function.comp_def] using h
  have hid (k : ℕ) :
      ∫ ω, inner ℝ (W k ω) (ξ ω • Y ω) ∂P =
        ∫ ω, T k ω * (ξ ω * γ ω - inner ℝ (U ω) (Y ω)) ∂P := by
    obtain ⟨C, _, hTk, hWk⟩ := hbound k
    exact ScalarFactor.bounded_test_identity hζ hζm hξ hY (hTkWk k) hTk hWk
  let d : Ω → ℝ := fun ω ↦ ξ ω * γ ω - inner ℝ (U ω) (Y ω)
  have hW_lim : Tendsto (fun k ↦ eLpNorm (W k - V) 2 P) atTop (𝓝 0) := by
    refine GraphLimits.dominated (p := 2) (by norm_num) (by norm_num)
      (X := W) (x := V) (B := fun ω ↦ (B + 1) * ‖V ω‖)
      (fun k ↦ (hTkWk k).2.1.1.aestronglyMeasurable)
      (hη.2.1.1.norm.const_mul (B + 1)) ?_ ?_
    · intro k
      filter_upwards with ω
      have hderiv : |deriv (c k) (η ω)| ≤ B := ((hc k).2.2.1 (η ω)).2
      calc
        ‖W k ω‖ = |deriv (c k) (η ω)| * ‖V ω‖ := by
          simp only [W, norm_smul, Real.norm_eq_abs]
        _ ≤ B * ‖V ω‖ := mul_le_mul_of_nonneg_right hderiv (norm_nonneg _)
        _ ≤ (B + 1) * ‖V ω‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · filter_upwards with ω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutoff_eventually (fun (n : ℕ) x hx => (hc n).2.2.2 x hx) (η ω)] with k hk
      show V ω = W k ω
      simp only [W, hk.2, one_smul]
  have hLHS : Tendsto (fun k ↦ ∫ ω, inner ℝ (W k ω) (ξ ω • Y ω) ∂P) atTop
      (𝓝 (∫ ω, inner ℝ (V ω) (ξ ω • Y ω) ∂P)) :=
    AdjointTests.pairLimit (E := H)
      (fun k ↦ (hTkWk k).2.1.1) hη.2.1.1 hprod.1 hW_lim
  have hT_lim : Tendsto (fun k ↦ eLpNorm (T k - η) 2 P) atTop (𝓝 0) := by
    refine GraphLimits.dominated (p := 2) (by norm_num) (by norm_num)
      (X := T) (x := η) (B := fun ω ↦ 2 * ‖η ω‖)
      (fun k ↦ (hTkWk k).1.1.aestronglyMeasurable)
      (hη.1.1.norm.const_mul 2) ?_ ?_
    · intro k
      filter_upwards with ω
      have hcab : |c k (η ω)| ≤ |η ω| := ((hc k).2.2.1 (η ω)).1
      calc
        ‖T k ω‖ = |c k (η ω)| := by simp only [T, Real.norm_eq_abs]
        _ ≤ |η ω| := hcab
        _ = ‖η ω‖ := (Real.norm_eq_abs (η ω)).symm
        _ ≤ 2 * ‖η ω‖ := by linarith [norm_nonneg (η ω)]
    · filter_upwards with ω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutoff_eventually (fun (n : ℕ) x hx => (hc n).2.2.2 x hx) (η ω)] with k hk
      show η ω = T k ω
      simp only [T, hk.1]
  have hRHS : Tendsto (fun k ↦ ∫ ω, T k ω * d ω ∂P) atTop
      (𝓝 (∫ ω, η ω * d ω ∂P)) := by
    have h := AdjointTests.pairLimit (E := ℝ)
      (fun k ↦ (hTkWk k).1.1) hη.1.1 hout.1 hT_lim
    simpa only [Real.inner_apply] using h
  have hseq : (fun k ↦ ∫ ω, inner ℝ (W k ω) (ξ ω • Y ω) ∂P) =
      (fun k ↦ ∫ ω, T k ω * d ω ∂P) := by
    funext k
    exact hid k
  rw [hseq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

end

end Kallenberg.Internal.MalliavinCalculus
