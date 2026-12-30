/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.BrownianBridgeDecomposition
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Brownian-bridge singular weights and reflection

Weighted singular integrals for the Brownian-bridge counterexample and the reflection estimates for
its centered indicators. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.BrownianCalculus

/-! ### The logarithmically weighted singular function -/

section SingularWeight

/-- The function `(1 - r)^(-1/2) / (1 - log (1 - r))` on `(0, 1)`, extended by `0`. Its square has
finite integral on `(0, 1)`, while its product with `(1 - r)^(-1/2)` has infinite integral. -/
noncomputable def bridgeWeight (r : ℝ) : ℝ :=
  if r ∈ Set.Ioo (0 : ℝ) 1 then
    (Real.sqrt (1 - r))⁻¹ * (1 - Real.log (1 - r))⁻¹
  else 0

/-- The function `(1 - r)⁻¹ (1 - log (1 - r))⁻²`, the square of `bridgeWeight` on `(0, 1)`. -/
noncomputable def bridgeSq (r : ℝ) : ℝ :=
  (1 - r)⁻¹ * ((1 - Real.log (1 - r)) ^ 2)⁻¹

/-- The function `(1 - r)⁻¹ (1 - log (1 - r))⁻¹`, the product of `bridgeWeight` with
`(1 - r)^(-1/2)`. -/
noncomputable def bridgeDiv (r : ℝ) : ℝ :=
  (1 - r)⁻¹ * (1 - Real.log (1 - r))⁻¹
private lemma measurable_bridgeWeight : Measurable bridgeWeight := by
  unfold bridgeWeight
  refine Measurable.ite (measurableSet_Ioo) ?_ measurable_const
  fun_prop
/-- Under the stated hypotheses, proves `0 ≤ bridgeWeight r`. -/
lemma bridgeWeight_nonneg (r : ℝ) : 0 ≤ bridgeWeight r := by
  unfold bridgeWeight
  split_ifs with hr
  · have h1 : 0 < 1 - r := by linarith [hr.2]
    have h2 : 0 < 1 - Real.log (1 - r) := by
      have hl : Real.log (1 - r) ≤ 0 := Real.log_nonpos h1.le (by linarith [hr.1])
      linarith
    positivity
  · exact le_rfl
private lemma bridgeWeight_pos_of_mem {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : 0 < bridgeWeight r := by
  have h1 : 0 < 1 - r := by linarith [hr.2]
  have h2 : 0 < 1 - Real.log (1 - r) := by
    have hl : Real.log (1 - r) ≤ 0 := Real.log_nonpos h1.le (by linarith [hr.1])
    linarith
  simp only [bridgeWeight, hr, ↓reduceIte]
  positivity
private lemma bridgeWeight_sq_of_mem {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    bridgeWeight r ^ 2 = bridgeSq r := by
  have h1 : 0 < 1 - r := by linarith [hr.2]
  simp only [bridgeWeight, hr, ↓reduceIte, bridgeSq]
  rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt h1.le]
/-- Under the stated hypotheses, proves `bridgeWeight r * (Real.sqrt (1 - r))⁻¹ = bridgeDiv r`. -/
lemma bridgeWeight_mul_inv_sqrt_of_mem {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    bridgeWeight r * (Real.sqrt (1 - r))⁻¹ = bridgeDiv r := by
  have h1 : 0 < 1 - r := by linarith [hr.2]
  have hsqrt : (Real.sqrt (1 - r))⁻¹ * (Real.sqrt (1 - r))⁻¹ = (1 - r)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h1.le]
  simp only [bridgeWeight, hr, ↓reduceIte, bridgeDiv]
  calc
    (Real.sqrt (1 - r))⁻¹ * (1 - Real.log (1 - r))⁻¹ * (Real.sqrt (1 - r))⁻¹
        = ((Real.sqrt (1 - r))⁻¹ * (Real.sqrt (1 - r))⁻¹) * (1 - Real.log (1 - r))⁻¹ := by
          ring
    _ = (1 - r)⁻¹ * (1 - Real.log (1 - r))⁻¹ := by rw [hsqrt]
private lemma hasDerivAt_bridgeSqPrimitive {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ -(1 - Real.log (1 - x))⁻¹) (bridgeSq r) r := by
  have h1 : 0 < 1 - r := by linarith [hr.2]
  have hq0 : 0 < 1 - Real.log (1 - r) := by
    have hl : Real.log (1 - r) ≤ 0 := Real.log_nonpos h1.le (by linarith [hr.1])
    linarith
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r :=
    (hasDerivAt_id r).const_sub (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - r)⁻¹) r := by
    have h := (Real.hasDerivAt_log h1.ne').comp r hlin
    simpa [Function.comp_def] using h
  have hq : HasDerivAt (fun x : ℝ ↦ 1 - Real.log (1 - x)) ((1 - r)⁻¹) r := by
    have h := hlog.const_sub (1 : ℝ)
    simpa using h
  have hinv : HasDerivAt (fun x : ℝ ↦ (1 - Real.log (1 - x))⁻¹)
      (-((1 - Real.log (1 - r)) ^ 2)⁻¹ * (1 - r)⁻¹) r := by
    have h := hq.inv hq0.ne'
    convert h using 1
    ring
  have hneg := hinv.neg
  convert hneg using 1
  rw [bridgeSq]
  ring
private lemma hasDerivAt_bridgeDivPrimitive {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 - Real.log (1 - x))) (bridgeDiv r) r := by
  have h1 : 0 < 1 - r := by linarith [hr.2]
  have hq0 : 0 < 1 - Real.log (1 - r) := by
    have hl : Real.log (1 - r) ≤ 0 := Real.log_nonpos h1.le (by linarith [hr.1])
    linarith
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r :=
    (hasDerivAt_id r).const_sub (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - r)⁻¹) r := by
    have h := (Real.hasDerivAt_log h1.ne').comp r hlin
    simpa [Function.comp_def] using h
  have hq : HasDerivAt (fun x : ℝ ↦ 1 - Real.log (1 - x)) ((1 - r)⁻¹) r := by
    have h := hlog.const_sub (1 : ℝ)
    simpa using h
  have h := (Real.hasDerivAt_log hq0.ne').comp r hq
  simpa [bridgeDiv, Function.comp_def, mul_comm] using h

end SingularWeight

/-! ### Integrability and divergence of the weight integrals -/

section WeightIntegrals

/-- A sequence of cutoffs tending to `1` from below. -/
noncomputable def seqCutoff (n : ℕ) : ℝ := 1 - 1 / (n + 1 : ℝ)
private lemma seqCutoff_nonneg (n : ℕ) : 0 ≤ seqCutoff n := by
  unfold seqCutoff
  have h : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [sub_nonneg]
  exact (div_le_one hpos).2 h
private lemma seqCutoff_lt_one (n : ℕ) : seqCutoff n < 1 := by
  unfold seqCutoff
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have : 0 < 1 / (n + 1 : ℝ) := one_div_pos.2 hpos
  linarith
private lemma seqCutoff_mono : Monotone seqCutoff := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by
    rw [one_div, one_div]
    exact inv_anti₀ h1 (by norm_num)
  have hfun : seqCutoff (n + 1) = 1 - 1 / ((n : ℝ) + 2) ∧ seqCutoff n = 1 - 1 / ((n : ℝ) + 1) := by
    constructor <;> (unfold seqCutoff; push_cast; ring)
  rw [hfun.1, hfun.2]
  linarith

private lemma tendsto_seqCutoff : Tendsto seqCutoff atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hfun : (fun n : ℕ => seqCutoff n) = fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) := by
    funext n
    unfold seqCutoff
    ring
  change Tendsto (fun n : ℕ => seqCutoff n) atTop (𝓝 1)
  rw [hfun]
  simpa using tendsto_const_nhds.sub h
private lemma iUnion_Ioc_seqCutoff :
    (⋃ n : ℕ, Set.Ioc (0 : ℝ) (seqCutoff n)) = Set.Ioo (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
  constructor
  · rintro ⟨n, hx0, hx1⟩
    exact ⟨hx0, lt_of_le_of_lt hx1 (seqCutoff_lt_one n)⟩
  · rintro ⟨hx0, hx1⟩
    have hpos : 0 < 1 - x := sub_pos.2 hx1
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - x))
    refine ⟨n, hx0, ?_⟩
    unfold seqCutoff
    have hcast : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h1 : 1 / (1 - x) < (n : ℝ) + 1 := lt_trans hn (by linarith)
    have h2 : 1 / (n + 1 : ℝ) < 1 - x := by
      rw [div_lt_iff₀ hcast]
      have := (div_lt_iff₀ hpos).1 h1
      linarith
    linarith
private lemma iUnion_Ioc_half_seqCutoff :
    (⋃ n : ℕ, Set.Ioc ((1 / 2 : ℝ)) (seqCutoff n)) = Set.Ioo (1 / 2 : ℝ) 1 := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
  constructor
  · rintro ⟨n, hx0, hx1⟩
    exact ⟨hx0, lt_of_le_of_lt hx1 (seqCutoff_lt_one n)⟩
  · rintro ⟨hx0, hx1⟩
    have hpos : 0 < 1 - x := sub_pos.2 hx1
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - x))
    refine ⟨n, hx0, ?_⟩
    unfold seqCutoff
    have hcast : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h1 : 1 / (1 - x) < (n : ℝ) + 1 := lt_trans hn (by linarith)
    have h2 : 1 / (n + 1 : ℝ) < 1 - x := by
      rw [div_lt_iff₀ hcast]
      have := (div_lt_iff₀ hpos).1 h1
      linarith
    linarith

/-- The primitive `r ↦ -(1 - log (1 - r))⁻¹`. -/
noncomputable def bridgeSqPrimitive (r : ℝ) : ℝ :=
  -(1 - Real.log (1 - r))⁻¹

/-- The primitive `r ↦ log (1 - log (1 - r))`. -/
noncomputable def bridgeDivPrimitive (r : ℝ) : ℝ :=
  Real.log (1 - Real.log (1 - r))
private lemma one_sub_log_pos_of_mem_Icc {b x : ℝ} (hb : b < 1) (hx : x ∈ Set.Icc (0 : ℝ) b) :
    0 < 1 - Real.log (1 - x) := by
  have h1 : 0 < 1 - x := by linarith [hx.2, hb]
  have hl : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1.le (by linarith [hx.1])
  linarith
private lemma continuousOn_bridgeSqPrimitive {b : ℝ} (hb : b < 1) :
    ContinuousOn bridgeSqPrimitive (Set.Icc (0 : ℝ) b) := by
  unfold bridgeSqPrimitive
  refine ContinuousOn.neg ?_
  refine ContinuousOn.inv₀ ?_ ?_
  · refine ContinuousOn.sub continuousOn_const ?_
    refine ContinuousOn.log ?_ ?_
    · fun_prop
    · intro x hx
      linarith [hx.2, hb]
  · intro x hx
    exact (one_sub_log_pos_of_mem_Icc hb hx).ne'
private lemma continuousOn_bridgeSq {b : ℝ} (hb : b < 1) :
    ContinuousOn bridgeSq (Set.Icc (0 : ℝ) b) := by
  unfold bridgeSq
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.inv₀ (by fun_prop) ?_
    intro x hx
    linarith [hx.2, hb, hx.1]
  · refine ContinuousOn.inv₀ ?_ ?_
    · refine ContinuousOn.pow ?_ 2
      refine ContinuousOn.sub continuousOn_const ?_
      refine ContinuousOn.log ?_ ?_
      · fun_prop
      · intro x hx
        linarith [hx.2, hb]
    · intro x hx
      exact pow_ne_zero 2 (one_sub_log_pos_of_mem_Icc hb hx).ne'
private lemma intervalIntegrable_bridgeSq {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1) :
    IntervalIntegrable bridgeSq volume 0 b := by
  have hcont : ContinuousOn bridgeSq (Set.uIcc (0 : ℝ) b) := by
    rw [Set.uIcc_of_le hb0]
    exact continuousOn_bridgeSq hb
  exact hcont.intervalIntegrable
private lemma intervalIntegral_bridgeSq {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1) :
    ∫ x in (0 : ℝ)..b, bridgeSq x = 1 - (1 - Real.log (1 - b))⁻¹ := by
  have hcont : ContinuousOn bridgeSqPrimitive (Set.Icc (0 : ℝ) b) :=
    continuousOn_bridgeSqPrimitive hb
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt bridgeSqPrimitive (bridgeSq x) x := by
    intro x hx
    exact hasDerivAt_bridgeSqPrimitive ⟨hx.1, lt_trans hx.2 hb⟩
  have hint : IntervalIntegrable bridgeSq volume 0 b := intervalIntegrable_bridgeSq hb0 hb
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb0 hcont hderiv hint
  rw [h]
  simp only [bridgeSqPrimitive, Real.log_one, sub_zero]
  ring
private lemma integral_bridgeSq_le_one {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1) :
    ∫ x in (0 : ℝ)..b, bridgeSq x ≤ 1 := by
  rw [intervalIntegral_bridgeSq hb0 hb]
  have h1 : 0 < 1 - b := by linarith
  have hlog : Real.log (1 - b) ≤ 0 := Real.log_nonpos h1.le (by linarith)
  have hq : 1 ≤ 1 - Real.log (1 - b) := by linarith
  have hqpos : 0 < 1 - Real.log (1 - b) := by linarith
  have hinv : (1 - Real.log (1 - b))⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hqpos]
    exact hq
  have hinv_nonneg : 0 ≤ (1 - Real.log (1 - b))⁻¹ := inv_nonneg.2 hqpos.le
  linarith

end WeightIntegrals

section WeightLIntegrals
private lemma lintegral_ofReal_bridgeWeight_sq_Ioo_lt_top :
    ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (bridgeWeight x ^ 2) ∂volume < ∞ := by
  have hcongr : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (bridgeWeight x ^ 2) = ENNReal.ofReal (bridgeSq x) := by
    intro x hx
    rw [bridgeWeight_sq_of_mem hx]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
  have hd : Directed (· ⊆ ·) (fun n : ℕ => Set.Ioc (0 : ℝ) (seqCutoff n)) := by
    intro m n
    refine ⟨max m n, ?_, ?_⟩
    · exact Set.Ioc_subset_Ioc_right (seqCutoff_mono (le_max_left m n))
    · exact Set.Ioc_subset_Ioc_right (seqCutoff_mono (le_max_right m n))
  rw [← iUnion_Ioc_seqCutoff]
  rw [setLIntegral_iUnion_of_directed (fun x : ℝ => ENNReal.ofReal (bridgeSq x)) hd]
  refine iSup_lt_iff.2 ⟨ENNReal.ofReal 1, ENNReal.ofReal_lt_top, fun n => ?_⟩
  have hb0 : 0 ≤ seqCutoff n := seqCutoff_nonneg n
  have hb1 : seqCutoff n < 1 := seqCutoff_lt_one n
  have hint : IntegrableOn bridgeSq (Set.Ioc (0 : ℝ) (seqCutoff n)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb0).mp (intervalIntegrable_bridgeSq hb0 hb1)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (seqCutoff n))] bridgeSq := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_lt hx.2 hb1⟩
    have h1 : 0 < 1 - x := by linarith [hx'.2]
    have h2 : 0 < 1 - Real.log (1 - x) := by
      have hl : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1.le (by linarith [hx'.1])
      linarith
    unfold bridgeSq
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.ofReal_le_ofReal (by
    rw [← intervalIntegral.integral_of_le hb0]
    exact integral_bridgeSq_le_one hb0 hb1)
private lemma lintegral_ofReal_bridgeWeight_sq_Ioc_lt_top :
    ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (bridgeWeight x ^ 2) ∂volume < ∞ := by
  have hae : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Ioc (0 : ℝ) 1 := Ioo_ae_eq_Ioc
  have hmeas : volume.restrict (Set.Ioc (0 : ℝ) 1) = volume.restrict (Set.Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set hae.symm
  rw [show (∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (bridgeWeight x ^ 2) ∂volume) =
    ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (bridgeWeight x ^ 2) ∂volume from by
      rw [← hmeas]]
  exact lintegral_ofReal_bridgeWeight_sq_Ioo_lt_top

private lemma lintegral_ofReal_bridgeWeight_sq_lebesgueNNReal_lt_top :
    ∫⁻ r in Set.Ioc (0 : ℝ≥0) 1, ENNReal.ofReal (bridgeWeight (r : ℝ) ^ 2) ∂lebesgueNNReal < ∞ := by
  rw [lintegral_Ioc_lebesgueNNReal_eq (F := fun x : ℝ => ENNReal.ofReal (bridgeWeight x ^ 2))]
  exact lintegral_ofReal_bridgeWeight_sq_Ioc_lt_top

end WeightLIntegrals

section WeightDivergence
private lemma continuousOn_bridgeDivPrimitive {b : ℝ} (hb : b < 1) :
    ContinuousOn bridgeDivPrimitive (Set.Icc ((1 / 2 : ℝ)) b) := by
  unfold bridgeDivPrimitive
  refine ContinuousOn.log ?_ ?_
  · refine ContinuousOn.sub continuousOn_const ?_
    refine ContinuousOn.log ?_ ?_
    · fun_prop
    · intro x hx
      linarith [hx.2, hb]
  · intro x hx
    have h1 : 0 < 1 - x := by linarith [hx.2, hb]
    have hl : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1.le (by linarith [hx.1])
    linarith
private lemma continuousOn_bridgeDiv {b : ℝ} (hb : b < 1) :
    ContinuousOn bridgeDiv (Set.Icc ((1 / 2 : ℝ)) b) := by
  unfold bridgeDiv
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.inv₀ (by fun_prop) ?_
    intro x hx
    linarith [hx.2, hb]
  · refine ContinuousOn.inv₀ ?_ ?_
    · refine ContinuousOn.sub continuousOn_const ?_
      refine ContinuousOn.log ?_ ?_
      · fun_prop
      · intro x hx
        linarith [hx.2, hb]
    · intro x hx
      have h1 : 0 < 1 - x := by linarith [hx.2, hb]
      have hl : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1.le (by linarith [hx.1])
      linarith
private lemma intervalIntegrable_bridgeDiv {b : ℝ} (hb0 : (1 / 2 : ℝ) ≤ b) (hb : b < 1) :
    IntervalIntegrable bridgeDiv volume (1 / 2) b := by
  have hcont : ContinuousOn bridgeDiv (Set.uIcc ((1 / 2 : ℝ)) b) := by
    rw [Set.uIcc_of_le hb0]
    exact continuousOn_bridgeDiv hb
  exact hcont.intervalIntegrable
private lemma intervalIntegral_bridgeDiv {b : ℝ} (hb0 : (1 / 2 : ℝ) ≤ b) (hb : b < 1) :
    ∫ x in ((1 / 2 : ℝ))..b, bridgeDiv x = bridgeDivPrimitive b - bridgeDivPrimitive (1 / 2) := by
  have hcont : ContinuousOn bridgeDivPrimitive (Set.Icc ((1 / 2 : ℝ)) b) :=
    continuousOn_bridgeDivPrimitive hb
  have hderiv : ∀ x ∈ Set.Ioo ((1 / 2 : ℝ)) b, HasDerivAt bridgeDivPrimitive (bridgeDiv x) x := by
    intro x hx
    exact hasDerivAt_bridgeDivPrimitive ⟨by linarith [hx.1], lt_trans hx.2 hb⟩
  have hint : IntervalIntegrable bridgeDiv volume (1 / 2) b :=
    intervalIntegrable_bridgeDiv hb0 hb
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb0 hcont hderiv hint
private lemma bridgeDivPrimitive_seqCutoff (n : ℕ) :
    bridgeDivPrimitive (seqCutoff n) = Real.log (1 + Real.log ((n : ℝ) + 1)) := by
  unfold bridgeDivPrimitive seqCutoff
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 - (1 - 1 / ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by ring
  rw [h1, Real.log_div one_ne_zero hpos.ne']
  simp [Real.log_one]
private lemma tendsto_bridgeDivPrimitive_seqCutoff :
    Tendsto (fun n : ℕ => bridgeDivPrimitive (seqCutoff n)) atTop atTop := by
  simp_rw [bridgeDivPrimitive_seqCutoff]
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp h1
  have h3 : Tendsto (fun n : ℕ => (1 : ℝ) + Real.log ((n : ℝ) + 1)) atTop atTop := by
    simpa [add_comm] using h2.atTop_add tendsto_const_nhds
  exact Real.tendsto_log_atTop.comp h3
private lemma lintegral_ofReal_bridgeDiv_Ioo_half_eq_top :
    ∫⁻ x in Set.Ioo ((1 / 2 : ℝ)) 1, ENNReal.ofReal (bridgeDiv x) ∂volume = ∞ := by
  let term : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ x in Set.Ioc ((1 / 2 : ℝ)) (seqCutoff n), ENNReal.ofReal (bridgeDiv x) ∂volume
  have hd : Directed (· ⊆ ·) (fun n : ℕ => Set.Ioc ((1 / 2 : ℝ)) (seqCutoff n)) := by
    intro m n
    refine ⟨max m n, ?_, ?_⟩
    · exact Set.Ioc_subset_Ioc_right (seqCutoff_mono (le_max_left m n))
    · exact Set.Ioc_subset_Ioc_right (seqCutoff_mono (le_max_right m n))
  rw [← iUnion_Ioc_half_seqCutoff]
  rw [setLIntegral_iUnion_of_directed (fun x : ℝ => ENNReal.ofReal (bridgeDiv x)) hd]
  change (⨆ n : ℕ, term n) = ∞
  have hterm (n : ℕ) (hn : 2 ≤ n) :
      term n = ENNReal.ofReal (bridgeDivPrimitive (seqCutoff n) - bridgeDivPrimitive (1 / 2)) := by
    have hb0 : (1 / 2 : ℝ) ≤ seqCutoff n := by
      unfold seqCutoff
      have hcast : (n : ℝ) + 1 ≥ 3 := by exact_mod_cast (show n + 1 ≥ 3 by omega)
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / 3 := by
        rw [one_div, one_div]
        exact inv_anti₀ (by norm_num) hcast
      linarith
    have hb1 : seqCutoff n < 1 := seqCutoff_lt_one n
    have hint : IntegrableOn bridgeDiv (Set.Ioc ((1 / 2 : ℝ)) (seqCutoff n)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb0).mp (intervalIntegrable_bridgeDiv hb0 hb1)
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc ((1 / 2 : ℝ)) (seqCutoff n))] bridgeDiv := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
      unfold bridgeDiv
      have h1 : 0 < 1 - x := by linarith [hx.2, hb1]
      have h2 : 0 < 1 - Real.log (1 - x) := by
        have hl : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1.le (by linarith [hx.1])
        linarith
      positivity
    change (∫⁻ x in Set.Ioc ((1 / 2 : ℝ)) (seqCutoff n), ENNReal.ofReal (bridgeDiv x) ∂volume) =
      ENNReal.ofReal (bridgeDivPrimitive (seqCutoff n) - bridgeDivPrimitive (1 / 2))
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    rw [← intervalIntegral.integral_of_le hb0]
    rw [intervalIntegral_bridgeDiv hb0 hb1]
  have hT : Tendsto (fun n : ℕ => ENNReal.ofReal (bridgeDivPrimitive (seqCutoff n) - bridgeDivPrimitive (1 / 2)))
      atTop (𝓝 ∞) := by
    refine ENNReal.tendsto_ofReal_nhds_top.2 ?_
    have hc : Tendsto (fun _ : ℕ => -bridgeDivPrimitive (1 / 2)) atTop (𝓝 (-bridgeDivPrimitive (1 / 2))) :=
      tendsto_const_nhds
    have h := tendsto_bridgeDivPrimitive_seqCutoff.atTop_add hc
    simpa [sub_eq_add_neg] using h
  by_contra hne
  have hlt : (⨆ n : ℕ, term n) < ∞ := lt_top_iff_ne_top.mpr hne
  have hev : ∀ᶠ n : ℕ in atTop, (⨆ n : ℕ, term n) <
      ENNReal.ofReal (bridgeDivPrimitive (seqCutoff n) - bridgeDivPrimitive (1 / 2)) :=
    hT.eventually (Ioi_mem_nhds hlt)
  have hev2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  obtain ⟨n, hn9, hn2⟩ := (hev.and hev2).exists
  have htn : term n = ENNReal.ofReal (bridgeDivPrimitive (seqCutoff n) - bridgeDivPrimitive (1 / 2)) :=
    hterm n hn2
  rw [← htn] at hn9
  exact not_le_of_gt hn9 (le_iSup term n)

end WeightDivergence

section WeightPositivity
private lemma bridgeWeight_ge_one_third_of_mem {x : ℝ} (hx : x ∈ Set.Ioo ((1 / 2 : ℝ)) (3 / 4)) :
    (1 / 3 : ℝ) ≤ bridgeWeight x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : x < 1 := by linarith [hx.2]
  have hu0 : 0 < 1 - x := by linarith [hx.2]
  have hu1 : 1 - x < 1 := by linarith [hx.1]
  have hqpos : 0 < 1 - Real.log (1 - x) := by
    have hl : Real.log (1 - x) ≤ 0 := Real.log_nonpos hu0.le (by linarith)
    linarith
  have hlog_gt : -2 < Real.log (1 - x) := by
    have h14 : (1 / 4 : ℝ) < 1 - x := by linarith [hx.2]
    have hlt : Real.log (1 / 4 : ℝ) < Real.log (1 - x) :=
      Real.log_lt_log (by norm_num) h14
    have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      have h4 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
        rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have hpow : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [h4, hpow]
      ring
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      exact Real.exp_one_gt_two
    linarith
  have hq_lt : 1 - Real.log (1 - x) < 3 := by linarith
  have hinv : (1 / 3 : ℝ) < (1 - Real.log (1 - x))⁻¹ := by
    have h := one_div_lt_one_div_of_lt hqpos hq_lt
    simpa [one_div] using h
  have hsqrt_le : Real.sqrt (1 - x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hx.1])
  have hsqrt_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.2 hu0
  have hinv_sqrt : 1 ≤ (Real.sqrt (1 - x))⁻¹ := (one_le_inv₀ hsqrt_pos).2 hsqrt_le
  have hqinv_nonneg : 0 ≤ (1 - Real.log (1 - x))⁻¹ := inv_nonneg.mpr hqpos.le
  have hsqu_nonneg : 0 ≤ (Real.sqrt (1 - x))⁻¹ := inv_nonneg.mpr hsqrt_pos.le
  simp only [bridgeWeight, show x ∈ Set.Ioo (0 : ℝ) 1 from ⟨hx0, hx1⟩, ↓reduceIte]
  calc
    (1 / 3 : ℝ) = 1 * (1 / 3) := by ring
    _ ≤ (Real.sqrt (1 - x))⁻¹ * (1 - Real.log (1 - x))⁻¹ :=
      mul_le_mul hinv_sqrt hinv.le (by norm_num) hsqu_nonneg

private lemma lintegral_ofReal_bridgeWeight_sq_Ioo_half_pos :
    0 < ∫⁻ x in Set.Ioo ((1 / 2 : ℝ)) 1, ENNReal.ofReal (bridgeWeight x ^ 2) ∂volume := by
  have hsub : Set.Ioo ((1 / 2 : ℝ)) (3 / 4) ⊆ Set.Ioo ((1 / 2 : ℝ)) 1 :=
    Set.Ioo_subset_Ioo_right (by norm_num)
  have hpoint : ∀ x ∈ Set.Ioo ((1 / 2 : ℝ)) (3 / 4),
      ENNReal.ofReal (1 / 9 : ℝ) ≤ ENNReal.ofReal (bridgeWeight x ^ 2) := by
    intro x hx
    have hw : (1 / 3 : ℝ) ≤ bridgeWeight x := bridgeWeight_ge_one_third_of_mem hx
    have hw0 : 0 ≤ bridgeWeight x := le_trans (by norm_num) hw
    have hsq : (1 / 9 : ℝ) ≤ bridgeWeight x ^ 2 := by nlinarith
    exact ENNReal.ofReal_le_ofReal hsq
  have hlow : ENNReal.ofReal (1 / 36 : ℝ) ≤
      ∫⁻ x in Set.Ioo ((1 / 2 : ℝ)) 1, ENNReal.ofReal (bridgeWeight x ^ 2) ∂volume := by
    calc
      ENNReal.ofReal (1 / 36 : ℝ) = ENNReal.ofReal (1 / 9 : ℝ) * ENNReal.ofReal (1 / 4 : ℝ) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      _ = ENNReal.ofReal (1 / 9 : ℝ) * volume (Set.Ioo ((1 / 2 : ℝ)) (3 / 4)) := by
        rw [Real.volume_Ioo]
        norm_num
      _ = ∫⁻ x in Set.Ioo ((1 / 2 : ℝ)) (3 / 4), ENNReal.ofReal (1 / 9 : ℝ) ∂volume := by
        rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Set.Ioo ((1 / 2 : ℝ)) (3 / 4), ENNReal.ofReal (bridgeWeight x ^ 2) ∂volume :=
        setLIntegral_mono' measurableSet_Ioo hpoint
      _ ≤ ∫⁻ x in Set.Ioo ((1 / 2 : ℝ)) 1, ENNReal.ofReal (bridgeWeight x ^ 2) ∂volume :=
        lintegral_mono_set hsub
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hlow

private lemma lintegral_ofReal_bridgeWeight_sq_Ioc_half_pos :
    0 < ∫⁻ r in Set.Ioc ((1 / 2 : ℝ≥0)) 1, ENNReal.ofReal (bridgeWeight (r : ℝ) ^ 2) ∂lebesgueNNReal := by
  rw [lintegral_Ioc_lebesgueNNReal_eq (F := fun x : ℝ => ENNReal.ofReal (bridgeWeight x ^ 2))]
  change 0 < ∫⁻ x, ENNReal.ofReal (bridgeWeight x ^ 2) ∂(volume.restrict (Set.Ioc ((1 / 2 : ℝ)) 1))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact lintegral_ofReal_bridgeWeight_sq_Ioo_half_pos
/-- Under the stated hypotheses, proves
`∫⁻ r in Set.Ioc ((1 / 2 : ℝ≥0)) 1, ENNReal.ofReal (bridgeDiv (r : ℝ)) ∂lebesgueNNReal = ∞`. -/
lemma lintegral_ofReal_bridgeDiv_Ioc_half_eq_top :
    ∫⁻ r in Set.Ioc ((1 / 2 : ℝ≥0)) 1, ENNReal.ofReal (bridgeDiv (r : ℝ)) ∂lebesgueNNReal = ∞ := by
  rw [lintegral_Ioc_lebesgueNNReal_eq (F := fun x : ℝ => ENNReal.ofReal (bridgeDiv x))]
  change (∫⁻ x, ENNReal.ofReal (bridgeDiv x) ∂(volume.restrict (Set.Ioc ((1 / 2 : ℝ)) 1))) = ∞
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact lintegral_ofReal_bridgeDiv_Ioo_half_eq_top

end WeightPositivity

section BridgeWeightIntegrable
private lemma integrableOn_bridgeWeight_sq_Ioc :
    IntegrableOn (fun x : ℝ => bridgeWeight x ^ 2) (Set.Ioc (0 : ℝ) 1) volume := by
  refine ⟨(measurable_bridgeWeight.pow_const 2).aestronglyMeasurable, ?_⟩
  change ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖bridgeWeight x ^ 2‖ₑ ∂volume < ∞
  have hcongr : ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖bridgeWeight x ^ 2‖ₑ ∂volume =
      ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (bridgeWeight x ^ 2) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hcongr]
  exact lintegral_ofReal_bridgeWeight_sq_Ioc_lt_top
private lemma integrableOn_bridgeWeight_Ioc :
    IntegrableOn bridgeWeight (Set.Ioc (0 : ℝ) 1) volume := by
  have hdom : IntegrableOn (fun x : ℝ => bridgeWeight x ^ 2 + 1) (Set.Ioc (0 : ℝ) 1) volume :=
    (integrableOn_bridgeWeight_sq_Ioc).add
      (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioc]; simp))
  refine hdom.mono_enorm measurable_bridgeWeight.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
  have hw : 0 ≤ bridgeWeight x := bridgeWeight_nonneg x
  have hle : bridgeWeight x ≤ bridgeWeight x ^ 2 + 1 := by nlinarith [sq_nonneg (bridgeWeight x - 1)]
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (by rw [abs_of_nonneg hw, abs_of_nonneg (by positivity)]; exact hle)
private lemma integrableOn_bridgeWeight_sq_Ioc_half :
    IntegrableOn (fun x : ℝ => bridgeWeight x ^ 2) (Set.Ioc ((1 / 2 : ℝ)) 1) volume :=
  integrableOn_bridgeWeight_sq_Ioc.mono_set (Set.Ioc_subset_Ioc_left (by norm_num))

private lemma integrableOn_bridgeWeight_Ioc_half :
    IntegrableOn bridgeWeight (Set.Ioc ((1 / 2 : ℝ)) 1) volume :=
  integrableOn_bridgeWeight_Ioc.mono_set (Set.Ioc_subset_Ioc_left (by norm_num))
private lemma integral_bridgeWeight_sq_Ioo_half_pos :
    0 < ∫ x in Set.Ioo ((1 / 2 : ℝ)) 1, bridgeWeight x ^ 2 ∂volume := by
  have hsub : Set.Ioo ((1 / 2 : ℝ)) (3 / 4) ⊆ Set.Ioo ((1 / 2 : ℝ)) 1 :=
    Set.Ioo_subset_Ioo_right (by norm_num)
  have hint : IntegrableOn (fun x : ℝ => bridgeWeight x ^ 2) (Set.Ioo ((1 / 2 : ℝ)) 1) volume := by
    refine (integrableOn_bridgeWeight_sq_Ioc_half).congr_set_ae ?_
    exact (Ioo_ae_eq_Ioc : Set.Ioo ((1 / 2 : ℝ)) 1 =ᵐ[volume] Set.Ioc ((1 / 2 : ℝ)) 1)
  have hpt : ∀ x ∈ Set.Ioo ((1 / 2 : ℝ)) (3 / 4), (1 / 9 : ℝ) ≤ bridgeWeight x ^ 2 := by
    intro x hx
    have hw : (1 / 3 : ℝ) ≤ bridgeWeight x := bridgeWeight_ge_one_third_of_mem hx
    have hw0 : 0 ≤ bridgeWeight x := le_trans (by norm_num) hw
    nlinarith
  have hstep : (1 / 36 : ℝ) ≤ ∫ x in Set.Ioo ((1 / 2 : ℝ)) 1, bridgeWeight x ^ 2 ∂volume := by
    calc
      (1 / 36 : ℝ) = (1 / 9 : ℝ) * volume.real (Set.Ioo ((1 / 2 : ℝ)) (3 / 4)) := by
        rw [Real.volume_real_Ioo_of_le (by norm_num)]
        norm_num
      _ = ∫ x in Set.Ioo ((1 / 2 : ℝ)) (3 / 4), (1 / 9 : ℝ) ∂volume := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Set.Ioo ((1 / 2 : ℝ)) (3 / 4), bridgeWeight x ^ 2 ∂volume :=
        setIntegral_mono_on (f := fun _ : ℝ => (1 / 9 : ℝ)) (g := fun x : ℝ => bridgeWeight x ^ 2)
          (integrableOn_const (by rw [Real.volume_Ioo]; simp)) (hint.mono_set hsub)
          measurableSet_Ioo hpt
      _ ≤ ∫ x in Set.Ioo ((1 / 2 : ℝ)) 1, bridgeWeight x ^ 2 ∂volume :=
        setIntegral_mono_set hint (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun x hx => hsub hx)
  linarith

end BridgeWeightIntegrable

/-! ### The mean-zero unit vector in `L²(0, 1]` -/

section SymWeight

/-- `bridgeWeight` cut off to `(1/2, 1]`. -/
noncomputable def halfWeight (r : ℝ) : ℝ :=
  (Set.Ioc (1 / 2 : ℝ) 1).indicator bridgeWeight r

/-- The antisymmetric mean-zero function `r ↦ halfWeight r - halfWeight (1 - r)`. -/
noncomputable def symWeight (r : ℝ) : ℝ :=
  halfWeight r - halfWeight (1 - r)
private lemma measurable_halfWeight : Measurable halfWeight :=
  measurable_bridgeWeight.indicator measurableSet_Ioc
private lemma halfWeight_nonneg (r : ℝ) : 0 ≤ halfWeight r := by
  unfold halfWeight
  by_cases h : r ∈ Set.Ioc ((1 / 2 : ℝ)) 1
  · rw [Set.indicator_of_mem h]
    exact bridgeWeight_nonneg r
  · rw [Set.indicator_of_notMem h]
private lemma halfWeight_le_bridgeWeight (r : ℝ) : halfWeight r ≤ bridgeWeight r := by
  unfold halfWeight
  by_cases h : r ∈ Set.Ioc ((1 / 2 : ℝ)) 1
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    exact bridgeWeight_nonneg r
private lemma integrableOn_halfWeight_Ioc :
    IntegrableOn halfWeight (Set.Ioc (0 : ℝ) 1) volume := by
  refine (integrableOn_bridgeWeight_Ioc).mono_enorm measurable_halfWeight.aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal
    (by rw [abs_of_nonneg (halfWeight_nonneg x), abs_of_nonneg (bridgeWeight_nonneg x)];
        exact halfWeight_le_bridgeWeight x)
private lemma halfWeight_sq_eq_indicator (x : ℝ) :
    halfWeight x ^ 2 = (Set.Ioc ((1 / 2 : ℝ)) 1).indicator (fun y => bridgeWeight y ^ 2) x := by
  unfold halfWeight
  by_cases h : x ∈ Set.Ioc ((1 / 2 : ℝ)) 1
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, sq, mul_zero]
private lemma integrableOn_halfWeight_sq_Ioc :
    IntegrableOn (fun x : ℝ => halfWeight x ^ 2) (Set.Ioc (0 : ℝ) 1) volume := by
  refine (integrableOn_bridgeWeight_sq_Ioc).mono_enorm
    (measurable_halfWeight.pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have hle : halfWeight x ≤ bridgeWeight x := halfWeight_le_bridgeWeight x
  have h0 : 0 ≤ halfWeight x := halfWeight_nonneg x
  have hb0 : 0 ≤ bridgeWeight x := bridgeWeight_nonneg x
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)
private lemma intervalIntegrable_halfWeight :
    IntervalIntegrable halfWeight volume (0 : ℝ) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr integrableOn_halfWeight_Ioc
private lemma intervalIntegrable_halfWeight_sub :
    IntervalIntegrable (fun x : ℝ => halfWeight (1 - x)) volume (0 : ℝ) 1 := by
  have h := intervalIntegrable_halfWeight.comp_sub_left (1 : ℝ)
  simpa using h.symm
private lemma intervalIntegrable_halfWeight_sq :
    IntervalIntegrable (fun x : ℝ => halfWeight x ^ 2) volume (0 : ℝ) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr integrableOn_halfWeight_sq_Ioc
private lemma intervalIntegrable_halfWeight_sq_sub :
    IntervalIntegrable (fun x : ℝ => halfWeight (1 - x) ^ 2) volume (0 : ℝ) 1 := by
  have h := intervalIntegrable_halfWeight_sq.comp_sub_left (1 : ℝ)
  simpa using h.symm
private lemma halfWeight_mul_sub_eq_zero (x : ℝ) : halfWeight x * halfWeight (1 - x) = 0 := by
  by_cases hx : x ≤ 1 / 2
  · have hx' : x ∉ Set.Ioc ((1 / 2 : ℝ)) 1 := fun h => not_lt_of_ge hx h.1
    have hzero : halfWeight x = 0 := by
      unfold halfWeight
      exact Set.indicator_of_notMem (f := bridgeWeight) hx'
    rw [hzero, zero_mul]
  · have hx' : 1 - x ∉ Set.Ioc ((1 / 2 : ℝ)) 1 := fun h => by
      have := not_le.mp hx
      linarith [h.1]
    have hzero : halfWeight (1 - x) = 0 := by
      unfold halfWeight
      exact Set.indicator_of_notMem (f := bridgeWeight) hx'
    rw [hzero, mul_zero]
private lemma symWeight_sq (x : ℝ) :
    symWeight x ^ 2 = halfWeight x ^ 2 + halfWeight (1 - x) ^ 2 := by
  unfold symWeight
  have h0 := halfWeight_mul_sub_eq_zero x
  nlinarith
private lemma integral_halfWeight_sub_eq :
    ∫ x in (0 : ℝ)..1, halfWeight (1 - x) = ∫ x in (0 : ℝ)..1, halfWeight x := by
  rw [intervalIntegral.integral_comp_sub_left halfWeight (1 : ℝ)]
  norm_num
private lemma integral_halfWeight_sq_sub_eq :
    ∫ x in (0 : ℝ)..1, halfWeight (1 - x) ^ 2 = ∫ x in (0 : ℝ)..1, halfWeight x ^ 2 := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => halfWeight x ^ 2) (1 : ℝ)]
  norm_num
private lemma integral_symWeight_eq_zero :
    ∫ x in (0 : ℝ)..1, symWeight x = 0 := by
  unfold symWeight
  rw [intervalIntegral.integral_sub intervalIntegrable_halfWeight intervalIntegrable_halfWeight_sub,
    integral_halfWeight_sub_eq]
  ring
private lemma integral_symWeight_sq_eq :
    ∫ x in (0 : ℝ)..1, symWeight x ^ 2 = 2 * ∫ x in (0 : ℝ)..1, halfWeight x ^ 2 := by
  simp_rw [symWeight_sq]
  rw [intervalIntegral.integral_add intervalIntegrable_halfWeight_sq intervalIntegrable_halfWeight_sq_sub,
    integral_halfWeight_sq_sub_eq]
  ring
private lemma integral_halfWeight_sq_pos :
    0 < ∫ x in (0 : ℝ)..1, halfWeight x ^ 2 := by
  have h1 : (∫ x in (0 : ℝ)..1, halfWeight x ^ 2) =
      ∫ x in Set.Ioc (0 : ℝ) 1, halfWeight x ^ 2 ∂volume :=
    intervalIntegral.integral_of_le zero_le_one
  rw [h1]
  have h2 : (∫ x in Set.Ioc (0 : ℝ) 1, halfWeight x ^ 2 ∂volume) =
      ∫ x in Set.Ioc ((1 / 2 : ℝ)) 1, bridgeWeight x ^ 2 ∂volume := by
    have hcongr : ∀ x ∈ Set.Ioc (0 : ℝ) 1, halfWeight x ^ 2 =
        (Set.Ioc ((1 / 2 : ℝ)) 1).indicator (fun y => bridgeWeight y ^ 2) x :=
      fun x _ => halfWeight_sq_eq_indicator x
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Set.Ioc ((1 / 2 : ℝ)) 1 ⊆ Set.Ioc (0 : ℝ) 1 :=
      Set.Ioc_subset_Ioc_left (by norm_num)
    have hint_eq : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc ((1 / 2 : ℝ)) 1 = Set.Ioc ((1 / 2 : ℝ)) 1 :=
      Set.inter_eq_right.mpr hsub
    rw [hint_eq]
  rw [h2]
  rw [(setIntegral_congr_set (Ioo_ae_eq_Ioc : Set.Ioo ((1 / 2 : ℝ)) 1 =ᵐ[volume] Set.Ioc ((1 / 2 : ℝ)) 1)).symm]
  exact integral_bridgeWeight_sq_Ioo_half_pos
private lemma integral_symWeight_sq_pos :
    0 < ∫ x in (0 : ℝ)..1, symWeight x ^ 2 := by
  rw [integral_symWeight_sq_eq]
  have h := integral_halfWeight_sq_pos
  linarith

end SymWeight

section NormalizedVector
private lemma measurable_symWeight : Measurable symWeight := by
  unfold symWeight
  exact measurable_halfWeight.sub (measurable_halfWeight.comp (measurable_const.sub measurable_id))
private lemma integrableOn_halfWeight_sub_Ioc :
    IntegrableOn (fun x : ℝ => halfWeight (1 - x)) (Set.Ioc (0 : ℝ) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegrable_halfWeight_sub
private lemma integrableOn_symWeight_Ioc :
    IntegrableOn symWeight (Set.Ioc (0 : ℝ) 1) volume :=
  integrableOn_halfWeight_Ioc.sub integrableOn_halfWeight_sub_Ioc
private lemma integrableOn_halfWeight_sq_sub_Ioc :
    IntegrableOn (fun x : ℝ => halfWeight (1 - x) ^ 2) (Set.Ioc (0 : ℝ) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegrable_halfWeight_sq_sub
private lemma integrableOn_symWeight_sq_Ioc :
    IntegrableOn (fun x : ℝ => symWeight x ^ 2) (Set.Ioc (0 : ℝ) 1) volume := by
  have hfun : (fun x : ℝ => symWeight x ^ 2) =
      fun x => halfWeight x ^ 2 + halfWeight (1 - x) ^ 2 := by
    funext x; exact symWeight_sq x
  rw [hfun]
  exact integrableOn_halfWeight_sq_Ioc.add integrableOn_halfWeight_sq_sub_Ioc
private lemma integrableOn_lebesgueNNReal_of_integrableOn_volume {F : ℝ → ℝ}
    (hmeas : Measurable F)
    (hint : IntegrableOn F (Set.Ioc (0 : ℝ) 1) volume) :
    IntegrableOn (fun r : ℝ≥0 => F (r : ℝ)) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
  refine ⟨(hmeas.comp NNReal.continuous_coe.measurable).aestronglyMeasurable, ?_⟩
  change ∫⁻ r in Set.Ioc (0 : ℝ≥0) 1, ‖F (r : ℝ)‖ₑ ∂lebesgueNNReal < ∞
  rw [lintegral_Ioc_lebesgueNNReal_eq (F := fun x : ℝ => ‖F x‖ₑ)]
  exact hint.2

/-- The `L²` norm of `symWeight` on `(0, 1)`. -/
noncomputable def bridgeNorm : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..1, symWeight x ^ 2)

/-- `symWeight` viewed on `ℝ≥0`. -/
noncomputable def symWeightNNReal (r : ℝ≥0) : ℝ := symWeight (r : ℝ)

/-- The normalized mean-zero unit vector `f = symWeight / ‖symWeight‖₂`. -/
noncomputable def normalizedSymWeightNNReal (r : ℝ≥0) : ℝ := symWeightNNReal r / bridgeNorm
/-- Under the stated hypotheses, proves `0 < bridgeNorm`. -/
lemma bridgeNorm_pos : 0 < bridgeNorm := by
  unfold bridgeNorm
  exact Real.sqrt_pos.2 integral_symWeight_sq_pos
private lemma bridgeNorm_sq : bridgeNorm ^ 2 = ∫ x in (0 : ℝ)..1, symWeight x ^ 2 := by
  unfold bridgeNorm
  exact Real.sq_sqrt integral_symWeight_sq_pos.le
private lemma measurable_gNN : Measurable symWeightNNReal :=
  measurable_symWeight.comp NNReal.continuous_coe.measurable

private lemma measurable_fNN : Measurable normalizedSymWeightNNReal :=
  measurable_gNN.div measurable_const
private lemma integrableOn_gNN_Ioc :
    IntegrableOn symWeightNNReal (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
  integrableOn_lebesgueNNReal_of_integrableOn_volume measurable_symWeight integrableOn_symWeight_Ioc
private lemma integrableOn_gNN_sq_Ioc :
    IntegrableOn (fun r : ℝ≥0 => symWeightNNReal r ^ 2) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
  integrableOn_lebesgueNNReal_of_integrableOn_volume (measurable_symWeight.pow_const 2)
    integrableOn_symWeight_sq_Ioc
private lemma integral_gNN_eq_zero :
    ∫ r in Set.Ioc (0 : ℝ≥0) 1, symWeightNNReal r ∂lebesgueNNReal = 0 := by
  change (∫ r in Set.Ioc (0 : ℝ≥0) 1, symWeight (r : ℝ) ∂lebesgueNNReal) = 0
  rw [integral_Ioc_lebesgueNNReal_eq (F := symWeight) (a := 0) (b := 1) zero_le_one]
  exact integral_symWeight_eq_zero
private lemma integral_gNN_sq_eq :
    ∫ r in Set.Ioc (0 : ℝ≥0) 1, symWeightNNReal r ^ 2 ∂lebesgueNNReal = bridgeNorm ^ 2 := by
  change (∫ r in Set.Ioc (0 : ℝ≥0) 1, symWeight (r : ℝ) ^ 2 ∂lebesgueNNReal) = bridgeNorm ^ 2
  rw [integral_Ioc_lebesgueNNReal_eq (F := fun x : ℝ => symWeight x ^ 2) (a := 0) (b := 1)
    zero_le_one]
  exact bridgeNorm_sq.symm
/-- Under the stated hypotheses, proves
`∫ r in Set.Ioc (0 : ℝ≥0) 1, normalizedSymWeightNNReal r ∂lebesgueNNReal = 0`. -/
lemma integral_fNN_eq_zero :
    ∫ r in Set.Ioc (0 : ℝ≥0) 1, normalizedSymWeightNNReal r ∂lebesgueNNReal = 0 := by
  have hfun : ∀ r : ℝ≥0, normalizedSymWeightNNReal r = bridgeNorm⁻¹ * symWeightNNReal r := by
    intro r
    unfold normalizedSymWeightNNReal
    ring
  simp_rw [hfun]
  rw [integral_const_mul]
  rw [integral_gNN_eq_zero]
  ring
/-- Under the stated hypotheses, proves
`∫ r in Set.Ioc (0 : ℝ≥0) 1, normalizedSymWeightNNReal r ^ 2 ∂lebesgueNNReal = 1`. -/
lemma integral_fNN_sq_eq_one :
    ∫ r in Set.Ioc (0 : ℝ≥0) 1, normalizedSymWeightNNReal r ^ 2 ∂lebesgueNNReal = 1 := by
  have hfun : ∀ r : ℝ≥0, normalizedSymWeightNNReal r ^ 2 = (bridgeNorm ^ 2)⁻¹ * symWeightNNReal r ^ 2 := by
    intro r
    unfold normalizedSymWeightNNReal
    field_simp [bridgeNorm_pos.ne']
  simp_rw [hfun]
  rw [integral_const_mul]
  rw [integral_gNN_sq_eq]
  field_simp [bridgeNorm_pos.ne']
/-- Under the stated hypotheses, proves
`normalizedSymWeightNNReal r = bridgeWeight (r : ℝ) / bridgeNorm`. -/
lemma fNN_eq_of_mem_half {r : ℝ≥0} (hr : (r : ℝ) ∈ Set.Ioo ((1 / 2 : ℝ)) 1) :
    normalizedSymWeightNNReal r = bridgeWeight (r : ℝ) / bridgeNorm := by
  unfold normalizedSymWeightNNReal symWeightNNReal symWeight halfWeight
  have h1 : (r : ℝ) ∈ Set.Ioc ((1 / 2 : ℝ)) 1 := ⟨hr.1, hr.2.le⟩
  have h2 : 1 - (r : ℝ) ∉ Set.Ioc ((1 / 2 : ℝ)) 1 := by
    intro h
    linarith [h.1, hr.1]
  rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero]
/-- Under the stated hypotheses, proves `0 < normalizedSymWeightNNReal r`. -/
lemma fNN_pos_of_mem_half {r : ℝ≥0} (hr : (r : ℝ) ∈ Set.Ioo ((1 / 2 : ℝ)) 1) :
    0 < normalizedSymWeightNNReal r := by
  rw [fNN_eq_of_mem_half hr]
  exact div_pos (bridgeWeight_pos_of_mem ⟨by linarith [hr.1], hr.2⟩) bridgeNorm_pos

end NormalizedVector

/-! ### The centered indicator processes and their inner products -/

section CenteredIndicator
private lemma lebesgueNNReal_Ioc_eq (a b : ℝ≥0) :
    lebesgueNNReal (Set.Ioc a b) = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := by
  rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ENNReal.ofReal_sub _ a.coe_nonneg]
  simp
/-- Under the stated hypotheses, proves `lebesgueNNReal (Set.Ioc (0 : ℝ≥0) 1) = 1`. -/
lemma lebesgueNNReal_Ioc_unit_eq_one :
    lebesgueNNReal (Set.Ioc (0 : ℝ≥0) 1) = 1 := by
  rw [lebesgueNNReal_Ioc_eq]
  norm_num
/-- Under the stated hypotheses, proves `IntegrableOn f (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal`. -/
lemma integrableOn_unitIoc_of_bound {f : ℝ≥0 → ℝ} (hm : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r, |f r| ≤ C) :
    IntegrableOn f (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
  have : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) :=
    isFiniteMeasure_restrict.2 (by rw [lebesgueNNReal_Ioc_unit_eq_one]; exact ENNReal.one_ne_top)
  have hCint : Integrable (fun _ : ℝ≥0 => C) (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) :=
    integrable_const C
  have hnorm : ‖C‖ = C := by rw [Real.norm_eq_abs, abs_of_nonneg hC]
  refine hCint.mono' hm.aestronglyMeasurable ?_
  refine ae_of_all _ fun r => ?_
  simpa [hnorm] using h r

/-- The indicator of `(0, t]` for `t ∈ [0, 1]`. -/
noncomputable def indIoc (t : I) (r : ℝ≥0) : ℝ :=
  (Set.Ioc (0 : ℝ≥0) (unitInterval.toNNReal t)).indicator (fun _ => (1 : ℝ)) r

/-- The centered indicator `1_{(0, t]} - t`. -/
noncomputable def centeredIndicatorProcess (t : I) (r : ℝ≥0) : ℝ :=
  indIoc t r - (t : ℝ)
private lemma measurable_indIoc (t : I) : Measurable (indIoc t) :=
  measurable_const.indicator measurableSet_Ioc
/-- Under the stated hypotheses, proves `Measurable (centeredIndicatorProcess t)`. -/
lemma measurable_eProc (t : I) : Measurable (centeredIndicatorProcess t) :=
  (measurable_indIoc t).sub measurable_const
private lemma abs_indIoc_le_one (t : I) (r : ℝ≥0) : |indIoc t r| ≤ 1 := by
  unfold indIoc
  by_cases h : r ∈ Set.Ioc (0 : ℝ≥0) (unitInterval.toNNReal t)
  · rw [Set.indicator_of_mem h]
    norm_num
  · rw [Set.indicator_of_notMem h]
    norm_num
/-- Under the stated hypotheses, proves `|centeredIndicatorProcess t r| ≤ 1`. -/
lemma abs_eProc_le_one (t : I) (r : ℝ≥0) : |centeredIndicatorProcess t r| ≤ 1 := by
  unfold centeredIndicatorProcess
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  have hi : indIoc t r = 0 ∨ indIoc t r = 1 := by
    unfold indIoc
    by_cases h : r ∈ Set.Ioc (0 : ℝ≥0) (unitInterval.toNNReal t)
    · rw [Set.indicator_of_mem h]; right; rfl
    · rw [Set.indicator_of_notMem h]; left; rfl
  rcases hi with hi | hi <;> rw [hi] <;> rw [abs_le] <;> constructor <;> linarith
private lemma integrableOn_indIoc_Ioc (t : I) :
    IntegrableOn (indIoc t) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
  integrableOn_unitIoc_of_bound (measurable_indIoc t) zero_le_one (abs_indIoc_le_one t)
/-- Under the stated hypotheses, proves
`IntegrableOn (centeredIndicatorProcess t) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal`. -/
lemma integrableOn_eProc_Ioc (t : I) :
    IntegrableOn (centeredIndicatorProcess t) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
  integrableOn_unitIoc_of_bound (measurable_eProc t) zero_le_one (abs_eProc_le_one t)
private lemma integral_indicator_Ioc_zero (u : ℝ≥0) (hu : u ≤ 1) :
    (∫ r in Set.Ioc (0 : ℝ≥0) 1, (Set.Ioc (0 : ℝ≥0) u).indicator (fun _ => (1 : ℝ)) r
        ∂lebesgueNNReal) = (u : ℝ) := by
  rw [setIntegral_indicator measurableSet_Ioc]
  have hinter : Set.Ioc (0 : ℝ≥0) 1 ∩ Set.Ioc (0 : ℝ≥0) u = Set.Ioc (0 : ℝ≥0) u := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_Ioc]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.1, le_trans h.2 hu⟩, h⟩⟩
  rw [hinter, setIntegral_one_eq_measureReal, measureReal_def, lebesgueNNReal_Ioc_eq]
  simp
private lemma integral_indIoc_Ioc (t : I) :
    ∫ r in Set.Ioc (0 : ℝ≥0) 1, indIoc t r ∂lebesgueNNReal = (t : ℝ) := by
  have ht : unitInterval.toNNReal t ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    simpa using t.2.2
  have h := integral_indicator_Ioc_zero (unitInterval.toNNReal t) ht
  simpa [indIoc] using h
/-- Under the stated hypotheses, proves
`∫ r in Set.Ioc (0 : ℝ≥0) 1, centeredIndicatorProcess t r ∂lebesgueNNReal = 0`. -/
lemma integral_eProc_Ioc (t : I) :
    ∫ r in Set.Ioc (0 : ℝ≥0) 1, centeredIndicatorProcess t r ∂lebesgueNNReal = 0 := by
  unfold centeredIndicatorProcess
  rw [integral_sub (integrableOn_indIoc_Ioc t) (integrableOn_const (C := (t : ℝ)) (by
    rw [lebesgueNNReal_Ioc_unit_eq_one]; exact ENNReal.one_ne_top))]
  rw [integral_indIoc_Ioc t, setIntegral_const, smul_eq_mul, measureReal_def,
    lebesgueNNReal_Ioc_unit_eq_one]
  simp
private lemma indIoc_mul_eq_indicator (s t : I) :
    (fun r : ℝ≥0 => indIoc s r * indIoc t r) =
      (Set.Ioc (0 : ℝ≥0) (min (unitInterval.toNNReal s) (unitInterval.toNNReal t))).indicator
        (fun _ => (1 : ℝ)) := by
  funext r
  unfold indIoc
  by_cases hs : r ∈ Set.Ioc (0 : ℝ≥0) (unitInterval.toNNReal s)
  · by_cases ht : r ∈ Set.Ioc (0 : ℝ≥0) (unitInterval.toNNReal t)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem ht, Set.indicator_of_mem]
      · norm_num
      · exact ⟨hs.1, le_min hs.2 ht.2⟩
    · rw [Set.indicator_of_mem hs, Set.indicator_of_notMem ht, mul_zero,
        Set.indicator_of_notMem]
      intro h
      exact ht ⟨hs.1, le_trans h.2 (min_le_right _ _)⟩
  · rw [Set.indicator_of_notMem hs, zero_mul, Set.indicator_of_notMem]
    intro h
    exact hs ⟨h.1, le_trans h.2 (min_le_left _ _)⟩
private lemma integral_indIoc_mul_Ioc (s t : I) :
    (∫ r in Set.Ioc (0 : ℝ≥0) 1, indIoc s r * indIoc t r ∂lebesgueNNReal) =
      min (s : ℝ) t := by
  have hu : min (unitInterval.toNNReal s) (unitInterval.toNNReal t) ≤ 1 := by
    have hs : unitInterval.toNNReal s ≤ 1 := by
      rw [← NNReal.coe_le_coe]; simpa using s.2.2
    exact le_trans (min_le_left _ _) hs
  have h := integral_indicator_Ioc_zero (min (unitInterval.toNNReal s) (unitInterval.toNNReal t)) hu
  rw [indIoc_mul_eq_indicator s t]
  rw [h]
  simp [NNReal.coe_min]
/-- Under the stated hypotheses, proves
`(∫ r in Set.Ioc (0 : ℝ≥0) 1, centeredIndicatorProcess s r * centeredIndicatorProcess t r ∂lebesgueNNReal) = min (s : ℝ) t - (s : ℝ) * t`.
-/
lemma integral_eProc_mul_Ioc (s t : I) :
    (∫ r in Set.Ioc (0 : ℝ≥0) 1, centeredIndicatorProcess s r * centeredIndicatorProcess t r ∂lebesgueNNReal) =
      min (s : ℝ) t - (s : ℝ) * t := by
  set A : ℝ≥0 → ℝ := fun r => indIoc s r * indIoc t r
  set B : ℝ≥0 → ℝ := fun r => (t : ℝ) * indIoc s r
  set C : ℝ≥0 → ℝ := fun r => (s : ℝ) * indIoc t r
  set D : ℝ≥0 → ℝ := fun _ => (s : ℝ) * (t : ℝ)
  have hint_st : IntegrableOn A (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
    refine integrableOn_unitIoc_of_bound (C := 1) ((measurable_indIoc s).mul (measurable_indIoc t))
      zero_le_one fun r => ?_
    simp only [A]
    rw [abs_mul]
    have hs := abs_indIoc_le_one s r
    have ht := abs_indIoc_le_one t r
    have hs0 := abs_nonneg (indIoc s r)
    have ht0 := abs_nonneg (indIoc t r)
    nlinarith
  have hint1 : IntegrableOn B (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
    (integrableOn_indIoc_Ioc s).const_mul (t : ℝ)
  have hint2 : IntegrableOn C (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
    (integrableOn_indIoc_Ioc t).const_mul (s : ℝ)
  have hintc : IntegrableOn D (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
    integrableOn_const (C := (s : ℝ) * (t : ℝ)) (by
      rw [lebesgueNNReal_Ioc_unit_eq_one]; exact ENNReal.one_ne_top)
  have hf : (fun r => centeredIndicatorProcess s r * centeredIndicatorProcess t r) = fun r => ((A r - B r) - C r) + D r := by
    funext r
    simp only [A, B, C, D, centeredIndicatorProcess]
    ring
  rw [hf]
  change (∫ r in Set.Ioc (0 : ℝ≥0) 1, ((A r - B r) - C r) + D r ∂lebesgueNNReal) =
    min (s : ℝ) t - (s : ℝ) * t
  rw [integral_add (f := fun r => (A r - B r) - C r) (g := D) ((hint_st.sub hint1).sub hint2) hintc]
  rw [integral_sub (f := fun r => A r - B r) (g := C) (hint_st.sub hint1) hint2]
  rw [integral_sub (f := A) (g := B) hint_st hint1]
  simp only [A, B, C, D]
  rw [integral_const_mul, integral_const_mul, integral_const_mul]
  rw [integral_indIoc_mul_Ioc s t, integral_indIoc_Ioc s, integral_indIoc_Ioc t]
  rw [setIntegral_const, smul_eq_mul, measureReal_def, lebesgueNNReal_Ioc_unit_eq_one]
  simp
  ring

end CenteredIndicator

section Reflection
/-- Under the stated hypotheses, proves
`IntegrableOn (fun r => f r * g r) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal`. -/
lemma integrableOn_mul_of_sq {f g : ℝ≥0 → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : IntegrableOn (fun r => f r ^ 2) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal)
    (hg2 : IntegrableOn (fun r => g r ^ 2) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal) :
    IntegrableOn (fun r => f r * g r) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
  have hdom : IntegrableOn (fun r => (f r ^ 2 + g r ^ 2) / 2) (Set.Ioc (0 : ℝ≥0) 1)
      lebesgueNNReal :=
    (hf2.add hg2).div_const 2
  refine hdom.mono' (hf.mul hg).aestronglyMeasurable ?_
  refine ae_of_all _ fun r => ?_
  have hbound : |f r * g r| ≤ (f r ^ 2 + g r ^ 2) / 2 := by
    rw [abs_mul]
    have h1 : 0 ≤ (|f r| - |g r|) ^ 2 := sq_nonneg _
    have h2 : |f r| ^ 2 = f r ^ 2 := sq_abs _
    have h3 : |g r| ^ 2 = g r ^ 2 := sq_abs _
    nlinarith
  rw [Real.norm_eq_abs]
  exact hbound
/-- Under the stated hypotheses, proves
`IntegrableOn (fun r : ℝ≥0 => normalizedSymWeightNNReal r ^ 2) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal`.
-/
lemma integrableOn_fNN_sq :
    IntegrableOn (fun r : ℝ≥0 => normalizedSymWeightNNReal r ^ 2) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
  have hfun : (fun r : ℝ≥0 => normalizedSymWeightNNReal r ^ 2) = fun r => (bridgeNorm ^ 2)⁻¹ * symWeightNNReal r ^ 2 := by
    funext r
    unfold normalizedSymWeightNNReal
    field_simp [bridgeNorm_pos.ne']
  rw [hfun]
  exact integrableOn_gNN_sq_Ioc.const_mul _
/-- Under the stated hypotheses, proves
`IntegrableOn normalizedSymWeightNNReal (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal`. -/
lemma integrableOn_fNN :
    IntegrableOn normalizedSymWeightNNReal (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
  have hfun : normalizedSymWeightNNReal = fun r : ℝ≥0 => bridgeNorm⁻¹ * symWeightNNReal r := by
    funext r; unfold normalizedSymWeightNNReal; ring
  rw [hfun]
  exact integrableOn_gNN_Ioc.const_mul _
/-- The midpoint `1 / 2` of the unit interval. -/
noncomputable def halfPoint : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The unit vector `e = 2 e_{1/2}` of `L²(0, 1]`. -/
noncomputable def eUnit (r : ℝ≥0) : ℝ := 2 * centeredIndicatorProcess halfPoint r
private lemma measurable_eUnit : Measurable eUnit :=
  measurable_const.mul (measurable_eProc halfPoint)
private lemma abs_eUnit_eq_one (r : ℝ≥0) : |eUnit r| = 1 := by
  have hhalf : unitInterval.toNNReal halfPoint = 1 / 2 := by
    apply NNReal.coe_injective
    simp [halfPoint, unitInterval.coe_toNNReal]
  unfold eUnit centeredIndicatorProcess indIoc
  rw [hhalf]
  by_cases h : r ∈ Set.Ioc (0 : ℝ≥0) (1 / 2)
  · rw [Set.indicator_of_mem h]
    norm_num [halfPoint]
  · rw [Set.indicator_of_notMem h]
    norm_num [halfPoint]
private lemma eUnit_sq_eq_one (r : ℝ≥0) : eUnit r ^ 2 = 1 := by
  have h := abs_eUnit_eq_one r
  nlinarith [sq_abs (eUnit r)]
/-- Under the stated hypotheses, proves
`IntegrableOn (fun r : ℝ≥0 => eUnit r ^ 2) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal`. -/
lemma integrableOn_eUnit_sq :
    IntegrableOn (fun r : ℝ≥0 => eUnit r ^ 2) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
  have hfun : (fun r : ℝ≥0 => eUnit r ^ 2) = fun _ => (1 : ℝ) := by
    funext r; exact eUnit_sq_eq_one r
  rw [hfun]
  exact integrableOn_const (C := (1 : ℝ)) (by rw [lebesgueNNReal_Ioc_unit_eq_one]; exact ENNReal.one_ne_top)
/-- Under the stated hypotheses, proves `IntegrableOn eUnit (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal`.
-/
lemma integrableOn_eUnit :
    IntegrableOn eUnit (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
  integrableOn_unitIoc_of_bound measurable_eUnit zero_le_one (fun r => (abs_eUnit_eq_one r).le)
/-- Under the stated hypotheses, proves `∫ r in Set.Ioc (0 : ℝ≥0) 1, eUnit r ∂lebesgueNNReal = 0`.
-/
lemma integral_eUnit_eq_zero :
    ∫ r in Set.Ioc (0 : ℝ≥0) 1, eUnit r ∂lebesgueNNReal = 0 := by
  unfold eUnit
  rw [integral_const_mul, integral_eProc_Ioc halfPoint]
  ring
/-- Under the stated hypotheses, proves
`∫ r in Set.Ioc (0 : ℝ≥0) 1, eUnit r ^ 2 ∂lebesgueNNReal = 1`. -/
lemma integral_eUnit_sq_eq_one :
    ∫ r in Set.Ioc (0 : ℝ≥0) 1, eUnit r ^ 2 ∂lebesgueNNReal = 1 := by
  have hfun : (fun r : ℝ≥0 => eUnit r ^ 2) = fun _ => (1 : ℝ) := by
    funext r; exact eUnit_sq_eq_one r
  rw [hfun]
  rw [setIntegral_const, smul_eq_mul, measureReal_def, lebesgueNNReal_Ioc_unit_eq_one]
  norm_num
/-- Under the stated hypotheses, proves
`IntegrableOn (fun r : ℝ≥0 => eUnit r * normalizedSymWeightNNReal r) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal`.
-/
lemma integrableOn_eUnit_mul_fNN :
    IntegrableOn (fun r : ℝ≥0 => eUnit r * normalizedSymWeightNNReal r) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
  integrableOn_mul_of_sq measurable_eUnit measurable_fNN integrableOn_eUnit_sq integrableOn_fNN_sq
/-- Under the stated hypotheses, proves
`IntegrableOn (fun r : ℝ≥0 => (eUnit r - normalizedSymWeightNNReal r) ^ 2) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal`.
-/
lemma integrableOn_eUnit_sub_fNN_sq :
    IntegrableOn (fun r : ℝ≥0 => (eUnit r - normalizedSymWeightNNReal r) ^ 2) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
  have hfun : (fun r : ℝ≥0 => (eUnit r - normalizedSymWeightNNReal r) ^ 2) =
      fun r => eUnit r ^ 2 - 2 * (eUnit r * normalizedSymWeightNNReal r) + normalizedSymWeightNNReal r ^ 2 := by
    funext r; ring
  rw [hfun]
  exact (integrableOn_eUnit_sq.sub (integrableOn_eUnit_mul_fNN.const_mul 2)).add integrableOn_fNN_sq
private lemma fNN_one : normalizedSymWeightNNReal (1 : ℝ≥0) = 0 := by
  change (halfWeight (1 : ℝ) - halfWeight (1 - 1)) / bridgeNorm = 0
  have h1 : (1 : ℝ) ∈ Set.Ioc ((1 / 2 : ℝ)) 1 := by norm_num
  have h2 : (1 : ℝ) - 1 ∉ Set.Ioc ((1 / 2 : ℝ)) 1 := by simp
  have hw : bridgeWeight 1 = 0 := by
    unfold bridgeWeight
    have h3 : (1 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := by norm_num
    simp [h3]
  simp only [halfWeight, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, hw, sub_zero,
    zero_div]
private lemma eUnit_eq_neg_one_of_mem {r : ℝ≥0} (hr : r ∈ Set.Ioc ((1 / 2 : ℝ≥0)) 1) :
    eUnit r = -1 := by
  unfold eUnit centeredIndicatorProcess indIoc
  have hhalf : unitInterval.toNNReal halfPoint = 1 / 2 := by
    apply NNReal.coe_injective
    simp [halfPoint, unitInterval.coe_toNNReal]
  have hnot : r ∉ Set.Ioc (0 : ℝ≥0) (unitInterval.toNNReal halfPoint) := by
    rw [hhalf, Set.mem_Ioc]
    exact fun h => not_le_of_gt hr.1 h.2
  rw [Set.indicator_of_notMem hnot]
  norm_num [halfPoint]
private lemma fNN_nonneg_of_mem_Ioc_half {r : ℝ≥0} (hr : r ∈ Set.Ioc ((1 / 2 : ℝ≥0)) 1) :
    0 ≤ normalizedSymWeightNNReal r := by
  rcases eq_or_lt_of_le hr.2 with h1 | h1
  · rw [h1, fNN_one]
  · have hr' : (r : ℝ) ∈ Set.Ioo ((1 / 2 : ℝ)) 1 := by
      constructor
      · exact_mod_cast hr.1
      · exact_mod_cast h1
    exact (fNN_pos_of_mem_half hr').le

/-- The squared norm of `e - f`, the denominator of the reflection vector. -/
noncomputable def reflDenom : ℝ :=
  ∫ r in Set.Ioc (0 : ℝ≥0) 1, (eUnit r - normalizedSymWeightNNReal r) ^ 2 ∂lebesgueNNReal
private lemma reflDenom_ge_half : (1 / 2 : ℝ) ≤ reflDenom := by
  unfold reflDenom
  have hsub : Set.Ioc ((1 / 2 : ℝ≥0)) 1 ⊆ Set.Ioc (0 : ℝ≥0) 1 :=
    Set.Ioc_subset_Ioc_left (by norm_num)
  have hconst : IntegrableOn (fun _ : ℝ≥0 => (1 : ℝ)) (Set.Ioc ((1 / 2 : ℝ≥0)) 1)
      lebesgueNNReal :=
    integrableOn_const (C := (1 : ℝ)) (by rw [lebesgueNNReal_Ioc_eq]; norm_num)
  have hmono1 : (∫ r in Set.Ioc ((1 / 2 : ℝ≥0)) 1, (1 : ℝ) ∂lebesgueNNReal) ≤
      ∫ r in Set.Ioc ((1 / 2 : ℝ≥0)) 1, (eUnit r - normalizedSymWeightNNReal r) ^ 2 ∂lebesgueNNReal := by
    refine setIntegral_mono_on (f := fun _ : ℝ≥0 => (1 : ℝ))
      (g := fun r : ℝ≥0 => (eUnit r - normalizedSymWeightNNReal r) ^ 2) hconst
      (integrableOn_eUnit_sub_fNN_sq.mono_set hsub) measurableSet_Ioc ?_
    intro r hr
    have he := eUnit_eq_neg_one_of_mem hr
    have hf := fNN_nonneg_of_mem_Ioc_half hr
    rw [he]
    nlinarith
  have hmono2 : (∫ r in Set.Ioc ((1 / 2 : ℝ≥0)) 1, (eUnit r - normalizedSymWeightNNReal r) ^ 2 ∂lebesgueNNReal) ≤
      ∫ r in Set.Ioc (0 : ℝ≥0) 1, (eUnit r - normalizedSymWeightNNReal r) ^ 2 ∂lebesgueNNReal :=
    setIntegral_mono_set integrableOn_eUnit_sub_fNN_sq
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun r hr => hsub hr)
  calc
    (1 / 2 : ℝ) = ∫ r in Set.Ioc ((1 / 2 : ℝ≥0)) 1, (1 : ℝ) ∂lebesgueNNReal := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, lebesgueNNReal_Ioc_eq]
      norm_num
    _ ≤ ∫ r in Set.Ioc ((1 / 2 : ℝ≥0)) 1, (eUnit r - normalizedSymWeightNNReal r) ^ 2 ∂lebesgueNNReal := hmono1
    _ ≤ ∫ r in Set.Ioc (0 : ℝ≥0) 1, (eUnit r - normalizedSymWeightNNReal r) ^ 2 ∂lebesgueNNReal := hmono2
/-- Under the stated hypotheses, proves `0 < reflDenom`. -/
lemma reflDenom_pos : 0 < reflDenom := by
  linarith [reflDenom_ge_half]

/-- The reflection direction `(e - f) / ‖e - f‖₂`. -/
noncomputable def reflVec (r : ℝ≥0) : ℝ :=
  (eUnit r - normalizedSymWeightNNReal r) / Real.sqrt reflDenom
/-- Under the stated hypotheses, proves `0 < Real.sqrt reflDenom`. -/
lemma sqrt_reflDenom_pos : 0 < Real.sqrt reflDenom :=
  Real.sqrt_pos.2 reflDenom_pos
/-- Under the stated hypotheses, proves `Measurable reflVec`. -/
lemma measurable_reflVec : Measurable reflVec :=
  (measurable_eUnit.sub measurable_fNN).div measurable_const

end Reflection

end Kallenberg.Internal.BrownianCalculus
