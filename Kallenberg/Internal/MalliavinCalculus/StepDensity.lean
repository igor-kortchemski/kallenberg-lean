/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.StochasticCalculus.SamplingTruncation
import all Kallenberg.Internal.StochasticCalculus.SamplingTruncation -- private truncation and sampling lemmas
public import Kallenberg.Internal.StochasticCalculus.ExponentialSmoothing
public import Kallenberg.Internal.StochasticCalculus.ParameterizedStochasticIntegrals
public import Kallenberg.Internal.StochasticCalculus.TimeChangeChecks
import all Kallenberg.Internal.StochasticCalculus.ParameterizedStochasticIntegrals -- private exponential-smoothing helper
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Mathlib.Probability.Process.Adapted

/-! # Auxiliary results: Bounded deterministic grids in global L²

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.BrownianIntegration`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.MalliavinCalculus

open Kallenberg.Internal.StochasticCalculus

namespace StepDensity

local instance stepDensitySigmaFiniteLebesgueNNReal : SigmaFinite lebesgueNNReal :=
  Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

section Basic

variable {Ω : Type u} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The continuous cutoff supported on `[0, n + 1]`, equal to `1` on `[0, n]`. -/
private noncomputable def stepCutoff (n : ℕ) (t : ℝ≥0) : ℝ :=
  max 0 (min 1 ((n : ℝ) + 1 - (t : ℝ)))

private lemma continuous_stepCutoff (n : ℕ) : Continuous (stepCutoff n) := by
  unfold stepCutoff
  fun_prop

private lemma stepCutoff_nonneg (n : ℕ) (t : ℝ≥0) : 0 ≤ stepCutoff n t :=
  le_max_left _ _

private lemma stepCutoff_le_one (n : ℕ) (t : ℝ≥0) : stepCutoff n t ≤ 1 := by
  unfold stepCutoff
  exact max_le zero_le_one ((min_le_left _ _).trans (by norm_num))

private lemma abs_stepCutoff_le_one (n : ℕ) (t : ℝ≥0) : |stepCutoff n t| ≤ 1 :=
  abs_le.2 ⟨by linarith [stepCutoff_nonneg n t], stepCutoff_le_one n t⟩

private lemma stepCutoff_eq_zero {n : ℕ} {t : ℝ≥0} (ht : (n : ℝ) + 1 ≤ (t : ℝ)) :
    stepCutoff n t = 0 := by
  unfold stepCutoff
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

private lemma tendsto_stepCutoff (t : ℝ≥0) :
    Tendsto (fun n : ℕ => stepCutoff n t) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hge : (t : ℝ) ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  unfold stepCutoff
  have hmin : min 1 ((n : ℝ) + 1 - (t : ℝ)) = 1 := by
    apply min_eq_left
    linarith
  rw [hmin, max_eq_right (by norm_num)]

/-- The process `X` clipped at height `n`. -/
private noncomputable def stepTruncated (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  truncateProcess X (n : ℝ) t ω

/-- The process `X` clipped at height `n` and multiplied by the cutoff. -/
private noncomputable def stepClipped (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  stepCutoff n t * stepTruncated X n t ω

/-- The exponential smoothing of the process `X` clipped at height `n`. -/
private noncomputable def stepSmoothed (X : ℝ≥0 → Ω → ℝ) (n j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  expSmoothing (fun s : ℝ≥0 => (s : ℝ)) ((j : ℝ) + 1)
    (fun s => stepTruncated X n s ω) t

/-- The exponential smoothing of the clipped process, multiplied by the cutoff. -/
private noncomputable def stepSmoothedClipped (X : ℝ≥0 → Ω → ℝ) (n j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  stepCutoff n t * stepSmoothed X n j t ω

private lemma isStronglyProgressive_stepTruncated {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X) (n : ℕ) :
    IsStronglyProgressive 𝓕 (stepTruncated X n) :=
  isStronglyProgressive_truncateProcess hp (n : ℝ)

private lemma abs_stepTruncated_le (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    |stepTruncated X n t ω| ≤ (n : ℝ) :=
  abs_truncateProcess_le X (Nat.cast_nonneg n) t ω

private lemma abs_stepTruncated_le_abs (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    |stepTruncated X n t ω| ≤ |X t ω| :=
  abs_truncateProcess_le_abs X (n : ℝ) t ω

private lemma measurable_uncurry_stepTruncated {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X) (n : ℕ) :
    Measurable (Function.uncurry (stepTruncated X n)) :=
  IsStronglyProgressive.measurable_uncurry (isStronglyProgressive_stepTruncated hp n)

private lemma integrableOn_stepTruncated {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    IntegrableOn (fun s => stepTruncated X n s ω) (Set.Ioc 0 t)
      (pathMeasure (fun s : ℝ≥0 => (s : ℝ))) := by
  rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal]
  have htop : lebesgueNNReal (Set.Ioc 0 t) < ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_lt_top
  refine IntegrableOn.of_bound (f := fun s : ℝ≥0 => stepTruncated X n s ω) htop ?_ (n : ℝ) ?_
  · exact (measurable_uncurry_stepTruncated hp n).comp
      (measurable_id.prodMk measurable_const) |>.aestronglyMeasurable
  · filter_upwards with s
    simpa [Real.norm_eq_abs] using abs_stepTruncated_le X n s ω

private lemma continuous_stepSmoothed {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X) (n j : ℕ) (ω : Ω) :
    Continuous fun t => stepSmoothed X n j t ω :=
  continuous_expSmoothing NNReal.coe_mono NNReal.continuous_coe _ (integrableOn_stepTruncated hp n ω)

private lemma abs_stepSmoothed_le {X : ℝ≥0 → Ω → ℝ}
    (n j : ℕ) (t : ℝ≥0) (ω : Ω) :
    |stepSmoothed X n j t ω| ≤ (n : ℝ) := by
  apply abs_expSmoothing_le NNReal.coe_mono NNReal.continuous_coe
    (show (0 : ℝ) < (j : ℝ) + 1 by positivity) (Nat.cast_nonneg n)
  intro s _
  exact abs_stepTruncated_le X n s ω

private lemma adapted_stepSmoothed {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X) (n j : ℕ) :
    Adapted 𝓕 (stepSmoothed X n j) := by
  intro t
  let V : Unit → ℝ≥0 → Ω → ℝ := fun _ s ω => stepTruncated X n s ω
  have hV : IsParamProgressive 𝓕 V :=
    (isParamProgressive_spec (S := Unit)).2 _ (isStronglyProgressive_stepTruncated hp n)
  have hC : ∀ s t ω, |V s t ω| ≤ (n : ℝ) := fun _ t ω => abs_stepTruncated_le X n t ω
  have hB : Adapted 𝓕 (fun s (_ : Ω) => (s : ℝ)) := fun _ => measurable_const
  have hm := measurable_expSmoothing_param (Ω := Ω) (S := Unit) (𝓕 := 𝓕)
    (B := fun s _ => (s : ℝ)) hB (fun _ => NNReal.coe_mono) (fun _ => NNReal.continuous_coe)
    (V := V) hV hC ((j : ℝ) + 1) t
  have hcomp : @Measurable Ω (Unit × Ω) (𝓕 t)
      ((inferInstance : MeasurableSpace Unit).prod (𝓕 t)) (fun ω : Ω => ((), ω)) :=
    Measurable.prodMk measurable_const measurable_id
  have hcompMeas : Measurable[𝓕 t] (fun ω : Ω =>
      expSmoothing (fun r : ℝ≥0 => (r : ℝ)) ((j : ℝ) + 1)
        (fun r => stepTruncated X n r ω) t) := hm.comp hcomp
  dsimp only [stepSmoothed]
  exact hcompMeas

private lemma continuous_stepSmoothedClipped {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X) (n j : ℕ) (ω : Ω) :
    Continuous fun t => stepSmoothedClipped X n j t ω :=
  (continuous_stepCutoff n).mul (continuous_stepSmoothed hp n j ω)

private lemma adapted_stepSmoothedClipped {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X) (n j : ℕ) :
    Adapted 𝓕 (stepSmoothedClipped X n j) := by
  intro t
  exact measurable_const.mul (adapted_stepSmoothed hp n j t)

private lemma abs_stepSmoothedClipped_le {X : ℝ≥0 → Ω → ℝ}
    (n j : ℕ) (t : ℝ≥0) (ω : Ω) :
    |stepSmoothedClipped X n j t ω| ≤ (n : ℝ) := by
  rw [stepSmoothedClipped, abs_mul]
  have h1 := abs_stepCutoff_le_one n t
  have h2 := abs_stepSmoothed_le (X := X) n j t ω
  have h3 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hc : 0 ≤ |stepCutoff n t| := abs_nonneg _
  have hs : 0 ≤ |stepSmoothed X n j t ω| := abs_nonneg _
  nlinarith

private lemma measurable_uncurry_stepSmoothedClipped {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X) (n j : ℕ) :
    Measurable (Function.uncurry (stepSmoothedClipped X n j)) := by
  have hUad := adapted_stepSmoothed hp n j
  have hUprog : IsStronglyProgressive 𝓕 (stepSmoothed X n j) :=
    hUad.stronglyAdapted.isStronglyProgressive_of_continuous (continuous_stepSmoothed hp n j)
  have hUmeas := IsStronglyProgressive.measurable_uncurry hUprog
  have hcut : Measurable fun p : ℝ≥0 × Ω => stepCutoff n p.1 :=
    (continuous_stepCutoff n).measurable.comp measurable_fst
  have hmeas : Measurable fun p : ℝ≥0 × Ω => stepCutoff n p.1 * stepSmoothed X n j p.1 p.2 :=
    hcut.mul hUmeas
  change Measurable fun p : ℝ≥0 × Ω => stepCutoff n p.1 * stepSmoothed X n j p.1 p.2
  exact hmeas

private lemma tendsto_eLpNorm_two_of_lintegral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ}
    (hmeas : ∀ n, AEMeasurable (f n) μ)
    (h : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n => (∫⁻ x, ‖f n x‖ₑ ^ 2 ∂μ) ^ ((1 : ℝ) / 2))
      atTop (𝓝 0) := by
    simpa using h.ennrpow_const ((1 : ℝ) / 2)
  refine hpow.congr' (Eventually.of_forall fun n => ?_)
  have heq : eLpNorm (f n) 2 μ = (∫⁻ x, ‖f n x‖ₑ ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by simp)
      (hmeas n).aestronglyMeasurable]
    simp
  exact heq.symm

private lemma tendsto_lintegral_prod_of_sections
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {F : ℕ → ℝ≥0 → Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hmeas : ∀ k, Measurable fun p : ℝ≥0 × Ω => F k p.1 p.2)
    (hbound : ∀ k t ω, F k t ω ≤ C)
    (hzero : ∀ k t ω, t ∉ Set.Ioc 0 T → F k t ω = 0)
    (hC : C ≠ ∞) (hT : lebesgueNNReal (Set.Ioc 0 T) ≠ ∞)
    (hlim : ∀ ω, Tendsto (fun k => ∫⁻ t in Set.Ioc 0 T, F k t ω ∂lebesgueNNReal)
      atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ p : ℝ≥0 × Ω, F k p.1 p.2 ∂(lebesgueNNReal.prod P)) atTop (𝓝 0) := by
  let G : ℕ → Ω → ℝ≥0∞ := fun k ω => ∫⁻ t : ℝ≥0, F k t ω ∂lebesgueNNReal
  have hGmeas (k : ℕ) : Measurable (G k) :=
    Measurable.lintegral_prod_left' (μ := lebesgueNNReal) (hmeas k)
  have hGeq (k : ℕ) (ω : Ω) :
      G k ω = ∫⁻ t in Set.Ioc 0 T, F k t ω ∂lebesgueNNReal := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Set.Ioc 0 T
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, hzero k t ω ht]
  have hGlim (ω : Ω) : Tendsto (fun k => G k ω) atTop (𝓝 0) :=
    (hlim ω).congr' (Eventually.of_forall fun k => (hGeq k ω).symm)
  have hGbound (k : ℕ) (ω : Ω) : G k ω ≤ C * lebesgueNNReal (Set.Ioc 0 T) := by
    rw [hGeq k ω]
    calc
      ∫⁻ t in Set.Ioc 0 T, F k t ω ∂lebesgueNNReal
          ≤ ∫⁻ _ in Set.Ioc 0 T, C ∂lebesgueNNReal :=
            setLIntegral_mono' measurableSet_Ioc fun t _ => hbound k t ω
      _ = C * lebesgueNNReal (Set.Ioc 0 T) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
  have hsup : C * lebesgueNNReal (Set.Ioc 0 T) ≠ ∞ := ENNReal.mul_ne_top hC hT
  have hDCT := tendsto_lintegral_of_dominated_convergence
    (μ := P) (F := G) (f := fun _ => 0)
    (fun _ => C * lebesgueNNReal (Set.Ioc 0 T))
    hGmeas
    (fun k => Eventually.of_forall fun ω => hGbound k ω)
    (by rw [lintegral_const, measure_univ, mul_one]; exact hsup)
    (Eventually.of_forall fun ω => hGlim ω)
  have hDCT0 : Tendsto (fun k => ∫⁻ ω, G k ω ∂P) atTop (𝓝 0) := by
    simpa using hDCT
  have hTon (k : ℕ) :
      ∫⁻ p : ℝ≥0 × Ω, F k p.1 p.2 ∂(lebesgueNNReal.prod P) = ∫⁻ ω, G k ω ∂P := by
    rw [MeasureTheory.lintegral_prod_symm' (μ := lebesgueNNReal) (ν := P)
      (f := fun p : ℝ≥0 × Ω => F k p.1 p.2) (hmeas k)]
  refine hDCT0.congr' (Eventually.of_forall fun k => ?_)
  exact (hTon k).symm

private lemma measurable_uncurry_stepClipped {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X) (n : ℕ) :
    Measurable (Function.uncurry (stepClipped X n)) := by
  have hcut : Measurable fun p : ℝ≥0 × Ω => stepCutoff n p.1 :=
    (continuous_stepCutoff n).measurable.comp measurable_fst
  have htr := measurable_uncurry_stepTruncated hp n
  change Measurable fun p : ℝ≥0 × Ω => stepCutoff n p.1 * stepTruncated X n p.1 p.2
  exact hcut.mul htr

private lemma tendsto_lintegral_stepClipped_sub
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hx : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod P))
    (hp : IsStronglyProgressive 𝓕 X) :
    Tendsto (fun n => ∫⁻ p : ℝ≥0 × Ω,
      ‖Function.uncurry (stepClipped X n - X) p‖ₑ ^ 2 ∂(lebesgueNNReal.prod P))
      atTop (𝓝 0) := by
  let μ := lebesgueNNReal.prod P
  have hXmeas : Measurable (Function.uncurry X) := IsStronglyProgressive.measurable_uncurry hp
  have hFmeas (n : ℕ) : Measurable fun p : ℝ≥0 × Ω =>
      ‖Function.uncurry (stepClipped X n - X) p‖ₑ ^ 2 := by
    have hsub : Measurable fun p : ℝ≥0 × Ω => stepClipped X n p.1 p.2 - X p.1 p.2 :=
      (measurable_uncurry_stepClipped hp n).sub hXmeas
    exact hsub.enorm.pow_const 2
  have hdom (n : ℕ) (p : ℝ≥0 × Ω) :
      ‖Function.uncurry (stepClipped X n - X) p‖ₑ ^ 2 ≤
        (4 : ℝ≥0∞) * ‖Function.uncurry X p‖ₑ ^ 2 := by
    rcases p with ⟨t, ω⟩
    change ‖stepClipped X n t ω - X t ω‖ₑ ^ 2 ≤ (4 : ℝ≥0∞) * ‖X t ω‖ₑ ^ 2
    have hclip : ‖stepClipped X n t ω‖ₑ ≤ ‖X t ω‖ₑ := by
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
      apply ENNReal.ofReal_le_ofReal
      calc
        |stepClipped X n t ω| = |stepCutoff n t| * |stepTruncated X n t ω| := abs_mul _ _
        _ ≤ 1 * |X t ω| :=
          mul_le_mul (abs_stepCutoff_le_one n t) (abs_stepTruncated_le_abs X n t ω)
            (abs_nonneg _) zero_le_one
        _ = |X t ω| := one_mul _
    have htri : ‖stepClipped X n t ω - X t ω‖ₑ ≤ 2 * ‖X t ω‖ₑ := by
      calc
        ‖stepClipped X n t ω - X t ω‖ₑ ≤ ‖stepClipped X n t ω‖ₑ + ‖X t ω‖ₑ := enorm_sub_le
        _ ≤ ‖X t ω‖ₑ + ‖X t ω‖ₑ := add_le_add_left hclip _
        _ = 2 * ‖X t ω‖ₑ := (two_mul _).symm
    calc
      ‖stepClipped X n t ω - X t ω‖ₑ ^ 2 ≤ (2 * ‖X t ω‖ₑ) ^ 2 :=
        pow_le_pow_left₀ (by simp) htri 2
      _ = (4 : ℝ≥0∞) * ‖X t ω‖ₑ ^ 2 := by
        rw [mul_pow]
        norm_num
  have hfinX : ∫⁻ p : ℝ≥0 × Ω, ‖Function.uncurry X p‖ₑ ^ 2 ∂μ < ∞ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (μ := μ)
      (p := (2 : ℝ≥0∞)) (f := Function.uncurry X) (by norm_num) (by simp) hx
    simpa [μ, ENNReal.rpow_natCast] using h
  have hfinBound : ∫⁻ p : ℝ≥0 × Ω, (4 : ℝ≥0∞) * ‖Function.uncurry X p‖ₑ ^ 2 ∂μ ≠ ∞ := by
    rw [lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp)]
    exact ENNReal.mul_ne_top (by simp) hfinX.ne
  have hpoint (p : ℝ≥0 × Ω) :
      Tendsto (fun n => ‖Function.uncurry (stepClipped X n - X) p‖ₑ ^ 2) atTop (𝓝 0) := by
    rcases p with ⟨t, ω⟩
    have hY : Tendsto (fun n : ℕ => stepClipped X n t ω) atTop (𝓝 (X t ω)) := by
      have h := (tendsto_stepCutoff t).mul (tendsto_truncateProcess X t ω)
      simpa [stepClipped, stepTruncated] using h
    have hdiff : Tendsto (fun n : ℕ => stepClipped X n t ω - X t ω) atTop (𝓝 0) := by
      simpa using hY.sub (tendsto_const_nhds (x := X t ω))
    have h := ENNReal.Tendsto.pow (n := 2) hdiff.enorm
    simpa using h
  have hlim := tendsto_lintegral_of_dominated_convergence
    (μ := μ) (F := fun n p => ‖Function.uncurry (stepClipped X n - X) p‖ₑ ^ 2)
    (f := fun _ => 0) (fun p => (4 : ℝ≥0∞) * ‖Function.uncurry X p‖ₑ ^ 2)
    hFmeas (fun n => Eventually.of_forall fun p => hdom n p) hfinBound
    (Eventually.of_forall fun p => hpoint p)
  simpa using hlim

private lemma tendsto_eLpNorm_stepClipped_sub
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hx : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod P))
    (hp : IsStronglyProgressive 𝓕 X) :
    Tendsto (fun n => eLpNorm (Function.uncurry (stepClipped X n - X)) 2
      (lebesgueNNReal.prod P)) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEMeasurable (Function.uncurry (stepClipped X n - X))
      (lebesgueNNReal.prod P) := by
    have hXmeas : Measurable (Function.uncurry X) := IsStronglyProgressive.measurable_uncurry hp
    have hsub : Measurable fun p : ℝ≥0 × Ω => stepClipped X n p.1 p.2 - X p.1 p.2 :=
      (measurable_uncurry_stepClipped hp n).sub hXmeas
    exact hsub.aemeasurable
  exact tendsto_eLpNorm_two_of_lintegral_sq hmeas (tendsto_lintegral_stepClipped_sub hx hp)

private lemma tendsto_lintegral_smoothed_sq {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X) (n : ℕ) (ω : Ω) :
    Tendsto (fun j => ∫⁻ t in Set.Ioc 0 (((n + 1 : ℕ) : ℝ≥0)),
      ‖stepSmoothed X n j t ω - stepTruncated X n t ω‖ₑ ^ 2 ∂lebesgueNNReal) atTop (𝓝 0) := by
  let T : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)
  have hb : StrictMono (fun s : ℝ≥0 => (s : ℝ)) := fun _ _ h => NNReal.coe_lt_coe.2 h
  have hL1 := tendsto_lintegral_expSmoothing_sub (b := fun s : ℝ≥0 => (s : ℝ))
    hb NNReal.continuous_coe (f := fun s => stepTruncated X n s ω)
    (T := T) (integrableOn_stepTruncated hp n ω T)
  have hL1' : Tendsto (fun j : ℕ => ∫⁻ t in Set.Ioc 0 T,
      ‖stepSmoothed X n j t ω - stepTruncated X n t ω‖ₑ ∂lebesgueNNReal) atTop (𝓝 0) := by
    simpa [stepSmoothed, stepTruncated, T,
      Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal] using hL1
  have hconst : ENNReal.ofReal (2 * (n : ℝ)) ≠ ∞ := ENNReal.ofReal_ne_top
  have hbound_sq (j : ℕ) (t : ℝ≥0) :
      ‖stepSmoothed X n j t ω - stepTruncated X n t ω‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 * (n : ℝ)) *
          ‖stepSmoothed X n j t ω - stepTruncated X n t ω‖ₑ := by
    have hU := abs_stepSmoothed_le (X := X) n j t ω
    have hT := abs_stepTruncated_le X n t ω
    have hdiff_abs : |stepSmoothed X n j t ω - stepTruncated X n t ω| ≤ 2 * (n : ℝ) := by
      calc
        |stepSmoothed X n j t ω - stepTruncated X n t ω|
            ≤ |stepSmoothed X n j t ω| + |stepTruncated X n t ω| := abs_sub _ _
        _ ≤ (n : ℝ) + (n : ℝ) := add_le_add hU hT
        _ = 2 * (n : ℝ) := by ring
    have hdiff_enorm : ‖stepSmoothed X n j t ω - stepTruncated X n t ω‖ₑ ≤
        ENNReal.ofReal (2 * (n : ℝ)) := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hdiff_abs
    calc
      ‖stepSmoothed X n j t ω - stepTruncated X n t ω‖ₑ ^ 2
          = ‖stepSmoothed X n j t ω - stepTruncated X n t ω‖ₑ *
              ‖stepSmoothed X n j t ω - stepTruncated X n t ω‖ₑ := sq _
      _ ≤ ENNReal.ofReal (2 * (n : ℝ)) *
            ‖stepSmoothed X n j t ω - stepTruncated X n t ω‖ₑ :=
          mul_le_mul_of_nonneg_right hdiff_enorm zero_le
  have hlimMul : Tendsto (fun j : ℕ => ENNReal.ofReal (2 * (n : ℝ)) *
      ∫⁻ t in Set.Ioc 0 T,
        ‖stepSmoothed X n j t ω - stepTruncated X n t ω‖ₑ ∂lebesgueNNReal) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * (n : ℝ))) hL1' (Or.inr hconst)
    simpa using h
  have hsq_le (j : ℕ) :
      ∫⁻ t in Set.Ioc 0 T,
          ‖stepSmoothed X n j t ω - stepTruncated X n t ω‖ₑ ^ 2 ∂lebesgueNNReal ≤
        ENNReal.ofReal (2 * (n : ℝ)) *
          ∫⁻ t in Set.Ioc 0 T,
            ‖stepSmoothed X n j t ω - stepTruncated X n t ω‖ₑ ∂lebesgueNNReal := by
    rw [← lintegral_const_mul' (ENNReal.ofReal (2 * (n : ℝ))) _ hconst]
    refine setLIntegral_mono' measurableSet_Ioc fun t _ => hbound_sq j t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimMul
    (Eventually.of_forall fun j => zero_le) (Eventually.of_forall fun j => hsq_le j)

private lemma tendsto_lintegral_smoothed_sub {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X) (n : ℕ) :
    Tendsto (fun j => ∫⁻ p : ℝ≥0 × Ω,
      ‖Function.uncurry (stepSmoothedClipped X n j - stepClipped X n) p‖ₑ ^ 2
        ∂(lebesgueNNReal.prod P)) atTop (𝓝 0) := by
  let T : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)
  let F : ℕ → ℝ≥0 → Ω → ℝ≥0∞ := fun j t ω =>
    (Set.Ioc 0 T).indicator
      (fun s => ‖stepSmoothedClipped X n j s ω - stepClipped X n s ω‖ₑ ^ 2) t
  let G : ℕ → ℝ≥0 × Ω → ℝ≥0∞ := fun j p =>
    ‖stepSmoothedClipped X n j p.1 p.2 - stepClipped X n p.1 p.2‖ₑ ^ 2
  have hFmeas (j : ℕ) : Measurable fun p : ℝ≥0 × Ω => F j p.1 p.2 := by
    have hU := measurable_uncurry_stepSmoothedClipped hp n j
    have hY := measurable_uncurry_stepClipped hp n
    have hsub : Measurable fun p : ℝ≥0 × Ω =>
        stepSmoothedClipped X n j p.1 p.2 - stepClipped X n p.1 p.2 := hU.sub hY
    have hG : Measurable (G j) := by
      change Measurable fun p : ℝ≥0 × Ω =>
        ‖stepSmoothedClipped X n j p.1 p.2 - stepClipped X n p.1 p.2‖ₑ ^ 2
      exact hsub.enorm.pow_const 2
    have hset : MeasurableSet (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)) :=
      measurableSet_Ioc.prod MeasurableSet.univ
    have hind : Measurable fun p : ℝ≥0 × Ω =>
        (Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω)).indicator (G j) p :=
      hG.indicator hset
    convert hind using 1
    funext p
    by_cases hp : p.1 ∈ Set.Ioc 0 T
    · have hmem : p ∈ Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω) := ⟨hp, trivial⟩
      simp [F, G, hp, hmem]
    · have hmem : p ∉ Set.Ioc (0 : ℝ≥0) T ×ˢ (Set.univ : Set Ω) := fun h => hp h.1
      simp [F, G, hp, hmem]
  have hFzero (j : ℕ) (t : ℝ≥0) (ω : Ω) (ht : t ∉ Set.Ioc 0 T) : F j t ω = 0 := by
    simp [F, ht]
  have hFbound (j : ℕ) (t : ℝ≥0) (ω : Ω) :
      F j t ω ≤ ENNReal.ofReal (2 * (n : ℝ)) ^ 2 := by
    by_cases ht : t ∈ Set.Ioc 0 T
    · have hU := abs_stepSmoothed_le (X := X) n j t ω
      have hT := abs_stepTruncated_le X n t ω
      have hdiff_abs : |stepSmoothedClipped X n j t ω - stepClipped X n t ω| ≤
          2 * (n : ℝ) := by
        have hclip : |stepSmoothedClipped X n j t ω - stepClipped X n t ω| ≤
            |stepSmoothed X n j t ω - stepTruncated X n t ω| := by
          rw [stepSmoothedClipped, stepClipped, ← mul_sub, abs_mul]
          calc
            |stepCutoff n t| * |stepSmoothed X n j t ω - stepTruncated X n t ω|
                ≤ 1 * |stepSmoothed X n j t ω - stepTruncated X n t ω| :=
                  mul_le_mul_of_nonneg_right (abs_stepCutoff_le_one n t) (abs_nonneg _)
            _ = |stepSmoothed X n j t ω - stepTruncated X n t ω| := one_mul _
        calc
          |stepSmoothedClipped X n j t ω - stepClipped X n t ω|
              ≤ |stepSmoothed X n j t ω - stepTruncated X n t ω| := hclip
          _ ≤ |stepSmoothed X n j t ω| + |stepTruncated X n t ω| := abs_sub _ _
          _ ≤ (n : ℝ) + (n : ℝ) := add_le_add hU hT
          _ = 2 * (n : ℝ) := by ring
      have henorm : ‖stepSmoothedClipped X n j t ω - stepClipped X n t ω‖ₑ ≤
          ENNReal.ofReal (2 * (n : ℝ)) := by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal hdiff_abs
      have hpow : ‖stepSmoothedClipped X n j t ω - stepClipped X n t ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (2 * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by simp) henorm 2
      simpa [F, ht] using hpow
    · simp [F, ht]
  have hsec (ω : Ω) :
      Tendsto (fun j : ℕ => ∫⁻ t in Set.Ioc 0 T, F j t ω ∂lebesgueNNReal) atTop (𝓝 0) := by
    have hF_eq (j : ℕ) :
        ∫⁻ t in Set.Ioc 0 T, F j t ω ∂lebesgueNNReal =
          ∫⁻ t in Set.Ioc 0 T,
            ‖stepSmoothedClipped X n j t ω - stepClipped X n t ω‖ₑ ^ 2 ∂lebesgueNNReal := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      simp [F, ht]
    have hclip_le (j : ℕ) :
        ∫⁻ t in Set.Ioc 0 T,
            ‖stepSmoothedClipped X n j t ω - stepClipped X n t ω‖ₑ ^ 2 ∂lebesgueNNReal ≤
          ∫⁻ t in Set.Ioc 0 T,
            ‖stepSmoothed X n j t ω - stepTruncated X n t ω‖ₑ ^ 2 ∂lebesgueNNReal := by
      refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
      have hclip : |stepSmoothedClipped X n j t ω - stepClipped X n t ω| ≤
          |stepSmoothed X n j t ω - stepTruncated X n t ω| := by
        rw [stepSmoothedClipped, stepClipped, ← mul_sub, abs_mul]
        calc
          |stepCutoff n t| * |stepSmoothed X n j t ω - stepTruncated X n t ω|
              ≤ 1 * |stepSmoothed X n j t ω - stepTruncated X n t ω| :=
                mul_le_mul_of_nonneg_right (abs_stepCutoff_le_one n t) (abs_nonneg _)
          _ = |stepSmoothed X n j t ω - stepTruncated X n t ω| := one_mul _
      have henorm : ‖stepSmoothedClipped X n j t ω - stepClipped X n t ω‖ₑ ≤
          ‖stepSmoothed X n j t ω - stepTruncated X n t ω‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal hclip
      exact pow_le_pow_left₀ (by simp) henorm 2
    simp_rw [hF_eq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_lintegral_smoothed_sq hp n ω)
      (Eventually.of_forall fun j => zero_le) (Eventually.of_forall fun j => hclip_le j)
  have hTfin : lebesgueNNReal (Set.Ioc 0 T) ≠ ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hCfin : ENNReal.ofReal (2 * (n : ℝ)) ^ 2 ≠ ∞ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hFprod := tendsto_lintegral_prod_of_sections (P := P) (T := T) (F := F)
    (C := ENNReal.ofReal (2 * (n : ℝ)) ^ 2) hFmeas hFbound hFzero hCfin hTfin hsec
  have hnull : (lebesgueNNReal.prod P) {p : ℝ≥0 × Ω | p.1 = 0} = 0 := by
    have hset : {p : ℝ≥0 × Ω | p.1 = 0} = ({0} : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) := by
      ext p
      simp
    rw [hset, Measure.prod_prod, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton, zero_mul]
  have hae (j : ℕ) :
      (fun p : ℝ≥0 × Ω => F j p.1 p.2) =ᵐ[lebesgueNNReal.prod P]
        (fun p : ℝ≥0 × Ω =>
          ‖stepSmoothedClipped X n j p.1 p.2 - stepClipped X n p.1 p.2‖ₑ ^ 2) := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp0
    have ht0 : p.1 ≠ 0 := hp0
    by_cases hle : p.1 ≤ T
    · have hmem : p.1 ∈ Set.Ioc 0 T := ⟨pos_iff_ne_zero.mpr ht0, hle⟩
      simp [F, hmem]
    · have hnot : p.1 ∉ Set.Ioc 0 T := fun h => hle h.2
      have hgt : T < p.1 := lt_of_not_ge hle
      have hcut : stepCutoff n p.1 = 0 := by
        apply stepCutoff_eq_zero
        have hgt' : ((n + 1 : ℕ) : ℝ) < (p.1 : ℝ) := by exact_mod_cast hgt
        simpa [T, Nat.cast_add, Nat.cast_one] using hgt'.le
      simp [F, hnot, stepSmoothedClipped, stepClipped, hcut]
  have hprod_eq (j : ℕ) :
      ∫⁻ p : ℝ≥0 × Ω, F j p.1 p.2 ∂(lebesgueNNReal.prod P) =
        ∫⁻ p : ℝ≥0 × Ω, G j p ∂(lebesgueNNReal.prod P) := by
    exact lintegral_congr_ae (hae j)
  refine hFprod.congr' (Eventually.of_forall fun j => ?_)
  exact hprod_eq j

private lemma tendsto_eLpNorm_smoothed_sub {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X) (n : ℕ) :
    Tendsto (fun j => eLpNorm
      (Function.uncurry (stepSmoothedClipped X n j - stepClipped X n)) 2
        (lebesgueNNReal.prod P)) atTop (𝓝 0) := by
  have hmeas (j : ℕ) : AEMeasurable
      (Function.uncurry (stepSmoothedClipped X n j - stepClipped X n))
        (lebesgueNNReal.prod P) := by
    have hsub : Measurable fun p : ℝ≥0 × Ω =>
        stepSmoothedClipped X n j p.1 p.2 - stepClipped X n p.1 p.2 :=
      (measurable_uncurry_stepSmoothedClipped hp n j).sub (measurable_uncurry_stepClipped hp n)
    exact hsub.aemeasurable
  exact tendsto_eLpNorm_two_of_lintegral_sq hmeas (tendsto_lintegral_smoothed_sub hp n)

private lemma dyadicSampledStep_toProcess_eq_zero_of_gt {W : ℝ≥0 → Ω → ℝ}
    (hW : Adapted 𝓕 W) {n k : ℕ} {t : ℝ≥0} (ht : ((n + 2 : ℕ) : ℝ≥0) < t) (ω : Ω)
    (hWzero : ∀ s : ℝ≥0, (n : ℝ) + 1 ≤ (s : ℝ) → W s ω = 0) :
    (dyadicSampledStep W hW k).toProcess t ω = 0 := by
  classical
  rw [StepProcess.toProcess]
  simp only [dyadicSampledStep]
  apply Finset.sum_eq_zero
  intro j _
  simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases hmem : (dyadicGridTime k (j : ℕ) : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧
      (t : WithTop ℝ≥0) ≤ (dyadicGridTime k ((j : ℕ) + 1) : WithTop ℝ≥0)
  · have hmemSet : ω ∈ {x : Ω | (dyadicGridTime k (j : ℕ) : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧
        (t : WithTop ℝ≥0) ≤ (dyadicGridTime k ((j : ℕ) + 1) : WithTop ℝ≥0)} := hmem
    rw [Set.indicator_of_mem hmemSet]
    have hleft : dyadicGridTime k (j : ℕ) < t := WithTop.coe_lt_coe.mp hmem.1
    have hright : t ≤ dyadicGridTime k ((j : ℕ) + 1) := WithTop.coe_le_coe.mp hmem.2
    have hstep : dyadicGridTime k ((j : ℕ) + 1) =
        dyadicGridTime k (j : ℕ) + (2 : ℝ≥0)⁻¹ ^ k := by
      simp [dyadicGridTime, add_div, one_div, inv_pow]
    have hδle : (2 : ℝ≥0)⁻¹ ^ k ≤ 1 :=
      pow_le_one₀ (by positivity) (by norm_num)
    have hgrid : (n : ℝ) + 1 ≤ (dyadicGridTime k (j : ℕ) : ℝ) := by
      have hrightR : (t : ℝ) ≤ (dyadicGridTime k ((j : ℕ) + 1) : ℝ) := by exact_mod_cast hright
      have hstepR : (dyadicGridTime k ((j : ℕ) + 1) : ℝ) =
          (dyadicGridTime k (j : ℕ) : ℝ) + (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ) := by
        exact_mod_cast hstep
      have hδR : (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hδle
      have htR : (n : ℝ) + 2 < (t : ℝ) := by exact_mod_cast ht
      linarith
    exact hWzero _ hgrid
  · have hmemSet : ω ∉ {x : Ω | (dyadicGridTime k (j : ℕ) : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧
        (t : WithTop ℝ≥0) ≤ (dyadicGridTime k ((j : ℕ) + 1) : WithTop ℝ≥0)} := hmem
    exact Set.indicator_of_notMem hmemSet _

private lemma tendsto_lintegral_sampled_smoothed
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X) (n j : ℕ) :
    Tendsto (fun k => ∫⁻ p : ℝ≥0 × Ω,
      ‖Function.uncurry
        ((dyadicSampledStep (stepSmoothedClipped X n j)
            (adapted_stepSmoothedClipped hp n j) k).toProcess -
          stepSmoothedClipped X n j) p‖ₑ ^ 2 ∂(lebesgueNNReal.prod P))
      atTop (𝓝 0) := by
  let V : ℝ≥0 → Ω → ℝ := stepSmoothedClipped X n j
  let hVad : Adapted 𝓕 V := adapted_stepSmoothedClipped hp n j
  let T : ℝ≥0 := ((n + 2 : ℕ) : ℝ≥0)
  let S : ℕ → ℝ≥0 → Ω → ℝ≥0∞ := fun k t ω =>
    ‖(dyadicSampledStep V hVad k).toProcess t ω - V t ω‖ₑ ^ 2
  have hVprog : IsStronglyProgressive 𝓕 V :=
    hVad.stronglyAdapted.isStronglyProgressive_of_continuous
      (continuous_stepSmoothedClipped hp n j)
  have hVmeas : Measurable (Function.uncurry V) := IsStronglyProgressive.measurable_uncurry hVprog
  have hSmeas (k : ℕ) : Measurable fun p : ℝ≥0 × Ω => S k p.1 p.2 := by
    have hsample_prog : IsStronglyProgressive 𝓕
        (dyadicSampledStep V hVad k).toProcess :=
      (stepProcess_isStronglyPredictable_and_zero _).1.isStronglyProgressive
    have hsample_meas : Measurable (Function.uncurry
        (dyadicSampledStep V hVad k).toProcess) :=
      IsStronglyProgressive.measurable_uncurry hsample_prog
    have hsub : Measurable fun p : ℝ≥0 × Ω =>
        (dyadicSampledStep V hVad k).toProcess p.1 p.2 - V p.1 p.2 :=
      hsample_meas.sub hVmeas
    change Measurable fun p : ℝ≥0 × Ω =>
      ‖(dyadicSampledStep V hVad k).toProcess p.1 p.2 - V p.1 p.2‖ₑ ^ 2
    exact hsub.enorm.pow_const 2
  have hVbound : ∀ t ω, |V t ω| ≤ (n : ℝ) := fun t ω => abs_stepSmoothedClipped_le (X := X) n j t ω
  have hSbound (k : ℕ) (t : ℝ≥0) (ω : Ω) :
      S k t ω ≤ ENNReal.ofReal (2 * (n : ℝ)) ^ 2 := by
    have hsample := abs_sampledStep_toProcess_le hVad hVbound k t ω
    have hv := hVbound t ω
    have hdiff_abs : |(dyadicSampledStep V hVad k).toProcess t ω - V t ω| ≤
        2 * (n : ℝ) := by
      calc
        |(dyadicSampledStep V hVad k).toProcess t ω - V t ω|
            ≤ |(dyadicSampledStep V hVad k).toProcess t ω| + |V t ω| := abs_sub _ _
        _ ≤ (n : ℝ) + (n : ℝ) := add_le_add hsample hv
        _ = 2 * (n : ℝ) := by ring
    have henorm : ‖(dyadicSampledStep V hVad k).toProcess t ω - V t ω‖ₑ ≤
        ENNReal.ofReal (2 * (n : ℝ)) := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hdiff_abs
    exact pow_le_pow_left₀ (by simp) henorm 2
  have hSzero (k : ℕ) (t : ℝ≥0) (ω : Ω) (ht : t ∉ Set.Ioc 0 T) : S k t ω = 0 := by
    have hsample0 : (dyadicSampledStep V hVad k).toProcess 0 ω = 0 :=
      (stepProcess_isStronglyPredictable_and_zero _).2 ω
    have hV0 : V 0 ω = 0 := by
      simp [V, stepSmoothedClipped, stepSmoothed, expSmoothing]
    rcases lt_or_eq_of_le (zero_le : (0 : ℝ≥0) ≤ t) with htpos | rfl
    · have hgt : T < t := by
        by_contra hle
        exact ht ⟨htpos, le_of_not_gt hle⟩
      have hcut : stepCutoff n t = 0 := by
        apply stepCutoff_eq_zero
        have hgt' : ((n + 2 : ℕ) : ℝ) < (t : ℝ) := by exact_mod_cast hgt
        norm_num [Nat.cast_add] at hgt'
        linarith
      have hVt : V t ω = 0 := by simp [V, stepSmoothedClipped, hcut]
      have hsamplet : (dyadicSampledStep V hVad k).toProcess t ω = 0 := by
        refine dyadicSampledStep_toProcess_eq_zero_of_gt hVad hgt ω ?_
        intro s hs
        have hcuts : stepCutoff n s = 0 := stepCutoff_eq_zero hs
        simp [V, stepSmoothedClipped, hcuts]
      simp [S, hsamplet, hVt]
    · simp [S, hsample0, hV0]
  have hSsec (ω : Ω) : Tendsto (fun k : ℕ =>
      ∫⁻ t in Set.Ioc 0 T, S k t ω ∂lebesgueNNReal) atTop (𝓝 0) := by
    have hμ : lebesgueNNReal (Set.Ioc 0 T) < ∞ := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact ENNReal.coe_lt_top
    exact tendsto_lintegral_sampledStep_sub_sq hVad
      (continuous_stepSmoothedClipped hp n j) hVbound hμ ω
  have hTfin : lebesgueNNReal (Set.Ioc 0 T) ≠ ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hCfin : ENNReal.ofReal (2 * (n : ℝ)) ^ 2 ≠ ∞ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have h := tendsto_lintegral_prod_of_sections (P := P) (T := T) (F := S)
    (C := ENNReal.ofReal (2 * (n : ℝ)) ^ 2) hSmeas hSbound hSzero hCfin hTfin hSsec
  simpa [S, V, hVad, Function.uncurry] using h

private lemma tendsto_eLpNorm_sampled_smoothed
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hp : IsStronglyProgressive 𝓕 X) (n j : ℕ) :
    Tendsto (fun k => eLpNorm
      (Function.uncurry
        ((dyadicSampledStep (stepSmoothedClipped X n j)
            (adapted_stepSmoothedClipped hp n j) k).toProcess -
          stepSmoothedClipped X n j)) 2 (lebesgueNNReal.prod P)) atTop (𝓝 0) := by
  let V : ℝ≥0 → Ω → ℝ := stepSmoothedClipped X n j
  let hVad : Adapted 𝓕 V := adapted_stepSmoothedClipped hp n j
  have hmeas (k : ℕ) : AEMeasurable
      (Function.uncurry
        ((dyadicSampledStep V hVad k).toProcess - V)) (lebesgueNNReal.prod P) := by
    have hsample_prog : IsStronglyProgressive 𝓕
        (dyadicSampledStep V hVad k).toProcess :=
      (stepProcess_isStronglyPredictable_and_zero _).1.isStronglyProgressive
    have hsample_meas : Measurable (Function.uncurry
        (dyadicSampledStep V hVad k).toProcess) :=
      IsStronglyProgressive.measurable_uncurry hsample_prog
    have hVprog : IsStronglyProgressive 𝓕 V :=
      hVad.stronglyAdapted.isStronglyProgressive_of_continuous
        (continuous_stepSmoothedClipped hp n j)
    have hVmeas : Measurable (Function.uncurry V) :=
      IsStronglyProgressive.measurable_uncurry hVprog
    have hsub : Measurable fun p : ℝ≥0 × Ω =>
        (dyadicSampledStep V hVad k).toProcess p.1 p.2 - V p.1 p.2 :=
      hsample_meas.sub hVmeas
    exact hsub.aemeasurable
  exact tendsto_eLpNorm_two_of_lintegral_sq hmeas
    (tendsto_lintegral_sampled_smoothed hp n j)

end Basic

section Main

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}

/-- For a strongly progressive square-integrable process, there are adapted bounded processes `Z n`
and dyadic grid sizes `k n` such that the dyadic samplings of `Z n` converge to `X` in `L²` for
the product of Lebesgue measure on `ℝ≥0` and `P`. -/
theorem steps (hx : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod P))
    (hp : IsStronglyProgressive 𝓕 X) :
    ∃ (k : ℕ → ℕ) (Z : ℕ → ℝ≥0 → Ω → ℝ) (ha : ∀ n, Adapted 𝓕 (Z n)),
      (∀ n, ∃ C : ℝ, ∀ t w, |Z n t w| ≤ C) ∧
      Tendsto (fun n ↦ eLpNorm
        (Function.uncurry ((dyadicSampledStep (Z n) (ha n) (k n)).toProcess - X)) 2
          (lebesgueNNReal.prod P)) atTop (𝓝 0) := by
  classical
  let inv : ℕ → ℝ≥0∞ := fun n => (((n + 1 : ℕ) : ℝ≥0∞))⁻¹
  have hinv_pos (n : ℕ) : 0 < inv n := by
    dsimp [inv]
    exact ENNReal.inv_pos.2 (by simp)
  have hex_j (n : ℕ) : ∃ j : ℕ, eLpNorm
      (Function.uncurry (stepSmoothedClipped X n j - stepClipped X n)) 2
        (lebesgueNNReal.prod P) < inv n := by
    have h := (tendsto_eLpNorm_smoothed_sub (P := P) hp n).eventually
      (Iio_mem_nhds (hinv_pos n))
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    exact ⟨N, hN N le_rfl⟩
  choose jsel hjsel using hex_j
  have hex_k (n : ℕ) : ∃ k : ℕ, eLpNorm
      (Function.uncurry
        ((dyadicSampledStep (stepSmoothedClipped X n (jsel n))
            (adapted_stepSmoothedClipped hp n (jsel n)) k).toProcess -
          stepSmoothedClipped X n (jsel n))) 2 (lebesgueNNReal.prod P) < inv n := by
    have h := (tendsto_eLpNorm_sampled_smoothed (P := P) hp n (jsel n)).eventually
      (Iio_mem_nhds (hinv_pos n))
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    exact ⟨N, hN N le_rfl⟩
  choose ksel hksel using hex_k
  let Z : ℕ → ℝ≥0 → Ω → ℝ := fun n => stepSmoothedClipped X n (jsel n)
  let ha : ∀ n, Adapted 𝓕 (Z n) := fun n => adapted_stepSmoothedClipped hp n (jsel n)
  refine ⟨ksel, Z, ha, ?_, ?_⟩
  · intro n
    exact ⟨(n : ℝ), fun t w => abs_stepSmoothedClipped_le (X := X) n (jsel n) t w⟩
  · have hbound (n : ℕ) :
        eLpNorm (Function.uncurry
            ((dyadicSampledStep (Z n) (ha n) (ksel n)).toProcess - X)) 2
              (lebesgueNNReal.prod P) ≤
          inv n + inv n +
            eLpNorm (Function.uncurry (stepClipped X n - X)) 2
              (lebesgueNNReal.prod P) := by
      let A : ℝ≥0 × Ω → ℝ := Function.uncurry
        ((dyadicSampledStep (Z n) (ha n) (ksel n)).toProcess - Z n)
      let B : ℝ≥0 × Ω → ℝ := Function.uncurry (Z n - stepClipped X n)
      let C : ℝ≥0 × Ω → ℝ := Function.uncurry (stepClipped X n - X)
      have hsplit : Function.uncurry
          ((dyadicSampledStep (Z n) (ha n) (ksel n)).toProcess - X) = A + B + C := by
        funext p
        rcases p with ⟨t, ω⟩
        simp [A, B, C, Function.uncurry]
      have htri1 := eLpNorm_add_le (μ := lebesgueNNReal.prod P) (p := (2 : ℝ≥0∞))
        (f := A + B) (g := C) (by norm_num)
      have htri2 := eLpNorm_add_le (μ := lebesgueNNReal.prod P) (p := (2 : ℝ≥0∞))
        (f := A) (g := B) (by norm_num)
      have hA : eLpNorm A 2 (lebesgueNNReal.prod P) < inv n := by
        simpa [A, Z, ha] using hksel n
      have hB : eLpNorm B 2 (lebesgueNNReal.prod P) < inv n := by
        simpa [B, Z] using hjsel n
      calc
        eLpNorm (Function.uncurry
            ((dyadicSampledStep (Z n) (ha n) (ksel n)).toProcess - X)) 2
              (lebesgueNNReal.prod P)
            = eLpNorm (A + B + C) 2 (lebesgueNNReal.prod P) := by rw [hsplit]
        _ ≤ eLpNorm (A + B) 2 (lebesgueNNReal.prod P) +
              eLpNorm C 2 (lebesgueNNReal.prod P) := htri1
        _ ≤ (eLpNorm A 2 (lebesgueNNReal.prod P) +
              eLpNorm B 2 (lebesgueNNReal.prod P)) +
              eLpNorm C 2 (lebesgueNNReal.prod P) := by
            exact add_le_add htri2 le_rfl
        _ ≤ (inv n + inv n) + eLpNorm C 2 (lebesgueNNReal.prod P) := by
            exact add_le_add (add_le_add (le_of_lt hA) (le_of_lt hB)) le_rfl
        _ = inv n + inv n + eLpNorm (Function.uncurry (stepClipped X n - X)) 2
              (lebesgueNNReal.prod P) := rfl
    have hinv : Tendsto inv atTop (𝓝 0) := by
      dsimp [inv]
      exact ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have hupper : Tendsto (fun n => inv n + inv n +
        eLpNorm (Function.uncurry (stepClipped X n - X)) 2
          (lebesgueNNReal.prod P)) atTop (𝓝 0) := by
      have h := (hinv.add hinv).add (tendsto_eLpNorm_stepClipped_sub (P := P) hx hp)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun n => zero_le) (Eventually.of_forall fun n => hbound n)

end Main

end StepDensity

end Kallenberg.Internal.MalliavinCalculus
