/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.BrownianBridgeApproximation
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Brownian.BridgeTransformations
public import Kallenberg.Brownian.GaussianProcesses
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Auxiliary results: existence of a Brownian bridge for the filtration of a Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- The time `s / (1 + s)` in `ℝ≥0`. -/
private noncomputable def bridgeTime (s : ℝ≥0) : ℝ≥0 :=
  unitInterval.toNNReal (unitInterval.divOneAdd s)

private lemma bridgeTime_coe (s : ℝ≥0) :
    ((bridgeTime s : ℝ≥0) : ℝ) = (s : ℝ) / (1 + (s : ℝ)) := by
  simp only [bridgeTime, unitInterval.coe_toNNReal]
  rfl

private lemma bridgeTime_lt_one (s : ℝ≥0) : bridgeTime s < 1 := by
  rw [← NNReal.coe_lt_coe, bridgeTime_coe, NNReal.coe_one]
  rw [div_lt_one (by positivity)]
  linarith [s.coe_nonneg]

private lemma bridgeTime_coe_lt_one (s : ℝ≥0) : ((bridgeTime s : ℝ≥0) : ℝ) < 1 :=
  NNReal.coe_lt_coe.mpr (bridgeTime_lt_one s)

private lemma bridgeTime_mono {s t : ℝ≥0} (hst : s ≤ t) : bridgeTime s ≤ bridgeTime t := by
  rw [← NNReal.coe_le_coe, bridgeTime_coe, bridgeTime_coe]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  nlinarith [s.coe_nonneg, t.coe_nonneg]

/-- Right-endpoint Riemann sums of `q ↦ B q / (1 - q)²` with `lebesgueNNReal`. -/
private noncomputable def bridgeRiemann (B : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ((r : ℝ) / ((n : ℝ) + 1)) *
    ∑ i ∈ Finset.range (n + 1),
      B (((i : ℝ) + 1) * ((r : ℝ) / ((n : ℝ) + 1))).toNNReal ω /
        (1 - ((i : ℝ) + 1) * ((r : ℝ) / ((n : ℝ) + 1))) ^ 2

/-- An approximation of `bridgeC B s` by a right-endpoint Riemann sum. -/
private noncomputable def bridgeCApprox (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  B (bridgeTime s) ω / (1 - (bridgeTime s : ℝ)) - bridgeRiemann B (bridgeTime s) n ω

private lemma tendsto_bridgeRiemann {B : ℝ≥0 → Ω → ℝ} {r : ℝ≥0} (hr : (r : ℝ) < 1)
    {ω : Ω} (hcont : Continuous fun s : ℝ≥0 ↦ B s ω) :
    Tendsto (fun n ↦ bridgeRiemann B r n ω) atTop
      (𝓝 (∫ s in Set.Ioc 0 r, B s ω / (1 - (s : ℝ)) ^ 2 ∂lebesgueNNReal)) := by
  have hfcont : ContinuousOn (fun x : ℝ ↦ B x.toNNReal ω / (1 - x) ^ 2) (Set.Icc 0 (r : ℝ)) := by
    refine ContinuousOn.div ((hcont.comp continuous_real_toNNReal).continuousOn) ?_ ?_
    · fun_prop
    · intro x hx
      have hx1 : x < 1 := lt_of_le_of_lt hx.2 hr
      have : 0 < 1 - x := by linarith
      positivity
  have hriem := tendsto_riemannSum_Ioc (a := 0) (b := (r : ℝ)) r.coe_nonneg hfcont
  have hEq : (fun s : ℝ≥0 ↦ B s ω / (1 - (s : ℝ)) ^ 2) =
      fun s : ℝ≥0 ↦ B ((s : ℝ).toNNReal) ω / (1 - (s : ℝ)) ^ 2 := by
    funext s; simp
  rw [hEq, integral_lebesgueNNReal_Ioc_eq_integral_Ioc
    (f := fun x : ℝ ↦ B x.toNNReal ω / (1 - x) ^ 2) r]
  have hfun : (fun n : ℕ ↦ bridgeRiemann B r n ω) =
      fun n : ℕ ↦ (((r : ℝ) - 0) / ((n : ℝ) + 1)) *
        ∑ i ∈ Finset.range (n + 1),
          (fun x : ℝ ↦ B x.toNNReal ω / (1 - x) ^ 2)
            (0 + ((i : ℝ) + 1) * (((r : ℝ) - 0) / ((n : ℝ) + 1))) := by
    funext n
    simp only [bridgeRiemann, sub_zero, zero_add]
  rw [hfun]
  simpa using hriem

private lemma tendsto_bridgeCApprox {B : ℝ≥0 → Ω → ℝ} (s : ℝ≥0) {ω : Ω}
    (hcont : Continuous fun r : ℝ≥0 ↦ B r ω) :
    Tendsto (fun n ↦ bridgeCApprox B s n ω) atTop (𝓝 (bridgeC B s ω)) := by
  have h := tendsto_bridgeRiemann (B := B) (r := bridgeTime s) (bridgeTime_coe_lt_one s) hcont
  simp only [bridgeCApprox, bridgeC, bridgeG]
  exact tendsto_const_nhds.sub h

/-- Coefficient of `B (bridgeCApproxTime s n p)` in `c * bridgeCApprox B s n`. -/
private noncomputable def bridgeCApproxCoeff (s : ℝ≥0) (n : ℕ) (c : ℝ) (p : Fin (n + 2)) : ℝ :=
  if p = 0 then c / (1 - (bridgeTime s : ℝ))
  else - c * ((bridgeTime s : ℝ) / ((n : ℝ) + 1)) /
    (1 - ((p : ℕ) : ℝ) * ((bridgeTime s : ℝ) / ((n : ℝ) + 1))) ^ 2

/-- Time of `B` at which `bridgeCApprox` is evaluated for the index `p`. -/
private noncomputable def bridgeCApproxTime (s : ℝ≥0) (n : ℕ) (p : Fin (n + 2)) : ℝ≥0 :=
  if p = 0 then bridgeTime s
  else (((p : ℕ) : ℝ) * ((bridgeTime s : ℝ) / ((n : ℝ) + 1))).toNNReal

omit [IsProbabilityMeasure P] in
private lemma bridgeCApproxTime_coe_le_one (s : ℝ≥0) (n : ℕ) (p : Fin (n + 2)) :
    ((bridgeCApproxTime s n p : ℝ≥0) : ℝ) ≤ 1 := by
  unfold bridgeCApproxTime
  split_ifs with hp
  · exact (bridgeTime_coe_lt_one s).le
  · have hp0 : (p : ℕ) ≠ 0 := by
      intro h
      apply hp
      exact Fin.ext h
    have hp_le : ((p : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      have hlt : (p : ℕ) < n + 2 := p.isLt
      have : (p : ℕ) ≤ n + 1 := Nat.le_of_lt_succ hlt
      exact_mod_cast this
    have hh_nonneg : 0 ≤ ((p : ℕ) : ℝ) * ((bridgeTime s : ℝ) / ((n : ℝ) + 1)) := by positivity
    rw [Real.coe_toNNReal _ hh_nonneg]
    have h1 : ((p : ℕ) : ℝ) * ((bridgeTime s : ℝ) / ((n : ℝ) + 1)) ≤
        ((n : ℝ) + 1) * ((bridgeTime s : ℝ) / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hp_le (by positivity)
    have h2 : ((n : ℝ) + 1) * ((bridgeTime s : ℝ) / ((n : ℝ) + 1)) = (bridgeTime s : ℝ) := by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [h2] at h1
    exact h1.trans (bridgeTime_coe_lt_one s).le

private lemma bridgeCApprox_eq_sum (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) (c : ℝ) (ω : Ω) :
    c * bridgeCApprox B s n ω =
      ∑ p : Fin (n + 2), bridgeCApproxCoeff s n c p * B (bridgeCApproxTime s n p) ω := by
  rw [Fin.sum_univ_succ]
  have h0 : bridgeCApproxCoeff s n c 0 * B (bridgeCApproxTime s n 0) ω =
      c * (B (bridgeTime s) ω / (1 - (bridgeTime s : ℝ))) := by
    simp only [bridgeCApproxCoeff, bridgeCApproxTime, Fin.val_zero]
    rw [ite_true, ite_true]
    ring
  rw [h0]
  have htail : (∑ i : Fin (n + 1),
        bridgeCApproxCoeff s n c i.succ * B (bridgeCApproxTime s n i.succ) ω) =
      - c * bridgeRiemann B (bridgeTime s) n ω := by
    have hconv : (∑ i : Fin (n + 1),
          bridgeCApproxCoeff s n c i.succ * B (bridgeCApproxTime s n i.succ) ω) =
        ∑ k ∈ Finset.range (n + 1),
          - c * ((bridgeTime s : ℝ) / ((n : ℝ) + 1)) /
            (1 - ((k : ℝ) + 1) * ((bridgeTime s : ℝ) / ((n : ℝ) + 1))) ^ 2 *
            B ((((k : ℝ) + 1) * ((bridgeTime s : ℝ) / ((n : ℝ) + 1))).toNNReal) ω := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [bridgeCApproxCoeff, bridgeCApproxTime, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      rw [ite_eq_right (Fin.succ_ne_zero i), ite_eq_right (Fin.succ_ne_zero i)]
    rw [hconv, bridgeRiemann, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [htail]
  simp only [bridgeCApprox]
  ring

private lemma sum_abs_bridgeCApproxCoeff_le (s : ℝ≥0) (n : ℕ) (c : ℝ) :
    ∑ p : Fin (n + 2), |bridgeCApproxCoeff s n c p| ≤
      |c| * (1 / (1 - (bridgeTime s : ℝ)) +
        (bridgeTime s : ℝ) / (1 - (bridgeTime s : ℝ)) ^ 2) := by
  have hr := bridgeTime_coe_lt_one s
  have hrpos : 0 < 1 - (bridgeTime s : ℝ) := by linarith
  have hh_nonneg : 0 ≤ (bridgeTime s : ℝ) / ((n : ℝ) + 1) := by positivity
  let d : Fin (n + 1) → ℝ := fun i ↦
    1 - (((i : ℕ) : ℝ) + 1) * ((bridgeTime s : ℝ) / ((n : ℝ) + 1))
  have hx_le : ∀ i : Fin (n + 1),
      (((i : ℕ) : ℝ) + 1) * ((bridgeTime s : ℝ) / ((n : ℝ) + 1)) ≤ (bridgeTime s : ℝ) := by
    intro i
    have hi : (((i : ℕ) : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have h : (i : ℕ) + 1 ≤ n + 1 := Nat.succ_le_of_lt i.isLt
      exact_mod_cast h
    calc (((i : ℕ) : ℝ) + 1) * ((bridgeTime s : ℝ) / ((n : ℝ) + 1))
        ≤ ((n : ℝ) + 1) * ((bridgeTime s : ℝ) / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hi (by positivity)
      _ = (bridgeTime s : ℝ) := by
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp
  have hdpos : ∀ i, 0 < d i := by
    intro i
    dsimp [d]
    linarith [hx_le i]
  have hdle : ∀ i, 1 - (bridgeTime s : ℝ) ≤ d i := by
    intro i
    dsimp [d]
    linarith [hx_le i]
  rw [Fin.sum_univ_succ]
  have h0 : |bridgeCApproxCoeff s n c 0| = |c| / (1 - (bridgeTime s : ℝ)) := by
    simp only [bridgeCApproxCoeff, Fin.val_zero]
    rw [ite_true, abs_div, abs_of_pos hrpos]
  rw [h0]
  have hterm (i : Fin (n + 1)) :
      |bridgeCApproxCoeff s n c i.succ| =
        |c| * ((bridgeTime s : ℝ) / ((n : ℝ) + 1)) / (d i) ^ 2 := by
    simp only [bridgeCApproxCoeff, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rw [ite_eq_right (Fin.succ_ne_zero i), abs_div, abs_mul, abs_neg,
      abs_of_nonneg hh_nonneg, abs_of_pos (sq_pos_of_pos (hdpos i))]
  simp_rw [hterm]
  have hsum_bound : ∑ i : Fin (n + 1), ((d i) ^ 2)⁻¹ ≤
      ((n : ℝ) + 1) * ((1 - (bridgeTime s : ℝ)) ^ 2)⁻¹ := by
    calc ∑ i : Fin (n + 1), ((d i) ^ 2)⁻¹
        ≤ ∑ _i : Fin (n + 1), ((1 - (bridgeTime s : ℝ)) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hle : 1 - (bridgeTime s : ℝ) ≤ d i := hdle i
          have hsq : (1 - (bridgeTime s : ℝ)) ^ 2 ≤ (d i) ^ 2 := by
            nlinarith [hrpos, hle]
          exact inv_anti₀ (pow_pos hrpos 2) hsq
      _ = ((n : ℝ) + 1) * ((1 - (bridgeTime s : ℝ)) ^ 2)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [nsmul_eq_mul]
  have hsum_mul :
      ∑ i : Fin (n + 1), |c| * ((bridgeTime s : ℝ) / ((n : ℝ) + 1)) / (d i) ^ 2 =
        |c| * ((bridgeTime s : ℝ) / ((n : ℝ) + 1)) *
          ∑ i : Fin (n + 1), ((d i) ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv]
  rw [hsum_mul]
  calc |c| / (1 - (bridgeTime s : ℝ)) +
        |c| * ((bridgeTime s : ℝ) / ((n : ℝ) + 1)) *
          ∑ i : Fin (n + 1), ((d i) ^ 2)⁻¹
      ≤ |c| / (1 - (bridgeTime s : ℝ)) +
        |c| * ((bridgeTime s : ℝ) / ((n : ℝ) + 1)) *
          (((n : ℝ) + 1) * ((1 - (bridgeTime s : ℝ)) ^ 2)⁻¹) := by
        gcongr
    _ = |c| * (1 / (1 - (bridgeTime s : ℝ)) +
        (bridgeTime s : ℝ) / (1 - (bridgeTime s : ℝ)) ^ 2) := by
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        have h1r : 1 - (bridgeTime s : ℝ) ≠ 0 := by linarith
        field_simp

private lemma hasGaussianLaw_linearCombination {B : ℝ≥0 → Ω → ℝ} (hB : IsGaussianProcess B P)
    {ι : Type*} [Fintype ι] (u : ι → ℝ≥0) (a : ι → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ i, a i * B (u i) ω) P := by
  classical
  let e := Fintype.equivFin ι
  have h := Kallenberg.isGaussianProcess_iff_linearCombination.mp hB (Fintype.card ι)
    (fun k ↦ u (e.symm k)) (fun k ↦ a (e.symm k))
  have heq : (fun ω ↦ ∑ k : Fin (Fintype.card ι),
        a (e.symm k) * B (u (e.symm k)) ω) =
      fun ω ↦ ∑ i : ι, a i * B (u i) ω := by
    funext ω
    exact Equiv.sum_comp e.symm (fun i ↦ a i * B (u i) ω)
  rwa [heq] at h

private lemma integral_linearCombination {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {ι : Type*} [Fintype ι] (u : ι → ℝ≥0) (a : ι → ℝ) :
    ∫ ω, ∑ i, a i * B (u i) ω ∂P = 0 := by
  classical
  have hint (i : ι) : Integrable (fun ω ↦ a i * B (u i) ω) P :=
    ((hB.isGaussianProcess.hasGaussianLaw_eval (u i)).memLp_two.const_mul (a i)).integrable one_le_two
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, hB.integral_eval, mul_zero]

private lemma variance_linearCombination_le {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {ι : Type*} [Fintype ι] (u : ι → ℝ≥0) (a : ι → ℝ) (hu : ∀ i, (u i : ℝ) ≤ 1) :
    Var[fun ω ↦ ∑ i, a i * B (u i) ω; P] ≤ (∑ i, |a i|) ^ 2 := by
  classical
  have hmemp (i : ι) : MemLp (fun ω ↦ a i * B (u i) ω) 2 P :=
    (hB.isGaussianProcess.hasGaussianLaw_eval (u i)).memLp_two.const_mul (a i)
  have hcov (i j : ι) : cov[fun ω ↦ a i * B (u i) ω, fun ω ↦ a j * B (u j) ω; P] =
      a i * a j * (min (u i) (u j) : ℝ) := by
    rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval, NNReal.coe_min]
    ring
  rw [variance_fun_sum hmemp]
  simp_rw [hcov]
  calc ∑ i, ∑ j, a i * a j * (min (u i) (u j) : ℝ)
      ≤ ∑ i, ∑ j, |a i| * |a j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hmin0 : (0 : ℝ) ≤ (min (u i) (u j) : ℝ) := by
          exact_mod_cast le_min (u i).coe_nonneg (u j).coe_nonneg
        have hmin1 : (min (u i) (u j) : ℝ) ≤ 1 := by
          have h1 : min (u i) (u j) ≤ u i := min_le_left _ _
          exact (NNReal.coe_le_coe.mpr h1).trans (hu i)
        calc a i * a j * (min (u i) (u j) : ℝ)
            ≤ |a i * a j| * (min (u i) (u j) : ℝ) := by
              exact mul_le_mul_of_nonneg_right (le_abs_self _) hmin0
          _ ≤ |a i * a j| * 1 := by
              exact mul_le_mul_of_nonneg_left hmin1 (abs_nonneg _)
          _ = |a i| * |a j| := by rw [abs_mul, mul_one]
    _ = (∑ i, |a i|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]

private lemma isGaussianProcess_bridgeC {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsGaussianProcess (bridgeC B) P := by
  rw [Kallenberg.isGaussianProcess_iff_linearCombination]
  intro m t c
  let Y : Ω → ℝ := fun ω ↦ ∑ j : Fin m, c j * bridgeC B (t j) ω
  let X : ℕ → Ω → ℝ := fun n ω ↦ ∑ j : Fin m, c j * bridgeCApprox B (t j) n ω
  have hXeq (n : ℕ) (ω : Ω) :
      X n ω = ∑ q : Fin m × Fin (n + 2),
        bridgeCApproxCoeff (t q.1) n (c q.1) q.2 *
          B (bridgeCApproxTime (t q.1) n q.2) ω := by
    dsimp [X]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact bridgeCApprox_eq_sum B (t j) n (c j) ω
  have hXfun (n : ℕ) : X n = fun ω ↦ ∑ q : Fin m × Fin (n + 2),
      bridgeCApproxCoeff (t q.1) n (c q.1) q.2 *
        B (bridgeCApproxTime (t q.1) n q.2) ω := funext (hXeq n)
  have hXg : ∀ n, HasGaussianLaw (X n) P := by
    intro n
    rw [hXfun n]
    exact hasGaussianLaw_linearCombination hB.toIsPreBrownianReal.isGaussianProcess _ _
  have hXm : ∀ n, ∫ ω, X n ω ∂P = 0 := by
    intro n
    rw [hXfun n]
    exact integral_linearCombination hB.toIsPreBrownianReal _ _
  have hXlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hB.cont] with ω hcont
    have hterm (j : Fin m) : Tendsto (fun n ↦ c j * bridgeCApprox B (t j) n ω) atTop
        (𝓝 (c j * bridgeC B (t j) ω)) :=
      (tendsto_bridgeCApprox (t j) hcont).const_mul (c j)
    exact tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
  let S : ℝ := ∑ j : Fin m, |c j| * (1 / (1 - (bridgeTime (t j) : ℝ)) +
      (bridgeTime (t j) : ℝ) / (1 - (bridgeTime (t j) : ℝ)) ^ 2)
  have hbound : ∃ C, ∀ n, Var[X n; P] ≤ C := by
    refine ⟨S ^ 2, fun n ↦ ?_⟩
    have hvar := variance_linearCombination_le hB.toIsPreBrownianReal
      (u := fun q : Fin m × Fin (n + 2) ↦ bridgeCApproxTime (t q.1) n q.2)
      (a := fun q : Fin m × Fin (n + 2) ↦ bridgeCApproxCoeff (t q.1) n (c q.1) q.2)
      (fun q ↦ bridgeCApproxTime_coe_le_one (t q.1) n q.2)
    rw [← hXfun n] at hvar
    refine hvar.trans ?_
    have hsum_le : ∑ q : Fin m × Fin (n + 2),
        |bridgeCApproxCoeff (t q.1) n (c q.1) q.2| ≤ S := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun j _ ↦ sum_abs_bridgeCApproxCoeff_le (t j) n (c j)
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun q _ ↦ abs_nonneg _) hsum_le 2
  obtain ⟨hYg, -, -⟩ :=
    hasGaussianLaw_of_tendsto_ae_of_bounded_variance hXg hXm hXlim hbound
  exact hYg

/-- `bridgeG` with a real parameter, using Lebesgue measure on `ℝ`. -/
private noncomputable def bridgeGReal (B : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  B x.toNNReal ω / (1 - x) -
    ∫ q in Set.Ioc (0 : ℝ) x, B q.toNNReal ω / (1 - q) ^ 2 ∂volume

private lemma bridgeG_eq_bridgeGReal (B : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (ω : Ω) :
    bridgeG B r ω = bridgeGReal B r ω := by
  have hfun : (fun q : ℝ≥0 ↦ B q ω / (1 - (q : ℝ)) ^ 2) =
      fun q : ℝ≥0 ↦ B ((q : ℝ).toNNReal) ω / (1 - (q : ℝ)) ^ 2 := by
    funext q; simp
  simp only [bridgeG, bridgeGReal]
  rw [hfun, integral_lebesgueNNReal_Ioc_eq_integral_Ioc
    (f := fun x : ℝ ↦ B x.toNNReal ω / (1 - x) ^ 2) r]
  simp

private lemma integral_bridgeC {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (s : ℝ≥0) :
    ∫ ω, bridgeC B s ω ∂P = 0 := by
  let X : ℕ → Ω → ℝ := fun n ω ↦ bridgeCApprox B s n ω
  have hXeq (n : ℕ) (ω : Ω) :
      X n ω = ∑ p : Fin (n + 2),
        bridgeCApproxCoeff s n 1 p * B (bridgeCApproxTime s n p) ω := by
    simpa only [X, one_mul] using bridgeCApprox_eq_sum B s n 1 ω
  have hXfun (n : ℕ) : X n = fun ω ↦ ∑ p : Fin (n + 2),
      bridgeCApproxCoeff s n 1 p * B (bridgeCApproxTime s n p) ω := funext (hXeq n)
  have hXg : ∀ n, HasGaussianLaw (X n) P := by
    intro n
    rw [hXfun n]
    exact hasGaussianLaw_linearCombination hB.toIsPreBrownianReal.isGaussianProcess _ _
  have hXm : ∀ n, ∫ ω, X n ω ∂P = 0 := by
    intro n
    rw [hXfun n]
    exact integral_linearCombination hB.toIsPreBrownianReal _ _
  have hXlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (bridgeC B s ω)) :=
    hB.cont.mono fun ω hcont ↦ tendsto_bridgeCApprox s hcont
  have hbound : ∃ C, ∀ n, Var[X n; P] ≤ C := by
    let S : ℝ := 1 / (1 - (bridgeTime s : ℝ)) +
      (bridgeTime s : ℝ) / (1 - (bridgeTime s : ℝ)) ^ 2
    refine ⟨S ^ 2, fun n ↦ ?_⟩
    have hvar := variance_linearCombination_le hB.toIsPreBrownianReal
      (u := fun p : Fin (n + 2) ↦ bridgeCApproxTime s n p)
      (a := fun p : Fin (n + 2) ↦ bridgeCApproxCoeff s n 1 p)
      (fun p ↦ bridgeCApproxTime_coe_le_one s n p)
    rw [← hXfun n] at hvar
    refine hvar.trans ?_
    have hle : ∑ p : Fin (n + 2), |bridgeCApproxCoeff s n 1 p| ≤ S := by
      simpa only [S, abs_one, one_mul] using sum_abs_bridgeCApproxCoeff_le s n 1
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun p _ ↦ abs_nonneg _) hle 2
  exact (hasGaussianLaw_of_tendsto_ae_of_bounded_variance hXg hXm hXlim hbound).2.1

/-! ### Covariance of the transformed process, by Fubini -/

private lemma continuousOn_div_one_sub_sq {f : ℝ → ℝ} {r : ℝ} (hr : r < 1)
    (hf : ContinuousOn f (Set.Icc 0 r)) :
    ContinuousOn (fun q : ℝ ↦ f q / (1 - q) ^ 2) (Set.Icc 0 r) := by
  refine hf.div (by fun_prop) fun q hq ↦ ?_
  have : 0 < 1 - q := by linarith [hq.2]
  positivity

/-- The integral of `q / (1 - q)²` on `(0, r]`. -/
private lemma integral_id_div_one_sub_sq {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∫ q in Set.Ioc 0 r, q / (1 - q) ^ 2 = r / (1 - r) + Real.log (1 - r) := by
  rw [← intervalIntegral.integral_of_le h0]
  have hderiv : ∀ x ∈ Set.uIcc 0 r,
      HasDerivAt (fun y : ℝ ↦ (1 - y)⁻¹ + Real.log (1 - y)) (x / (1 - x) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le h0] at hx
    have hne : 1 - x ≠ 0 := by linarith [hx.2]
    have h : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    convert (h.inv hne).add (h.log hne) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · have hne : 1 - r ≠ 0 := by linarith
    simp only [sub_zero, inv_one, Real.log_one, add_zero]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h0]
    exact continuousOn_div_one_sub_sq h1 continuousOn_id

/-- The integral of `-log (1 - q) / (1 - q)²` on `(0, r]`. -/
private lemma integral_neg_log_div_one_sub_sq {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∫ q in Set.Ioc 0 r, -Real.log (1 - q) / (1 - q) ^ 2 =
      -Real.log (1 - r) / (1 - r) - r / (1 - r) := by
  rw [← intervalIntegral.integral_of_le h0]
  have hderiv : ∀ x ∈ Set.uIcc 0 r,
      HasDerivAt (fun y : ℝ ↦ -Real.log (1 - y) * (1 - y)⁻¹ - (1 - y)⁻¹)
        (-Real.log (1 - x) / (1 - x) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le h0] at hx
    have hne : 1 - x ≠ 0 := by linarith [hx.2]
    have h : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    convert ((h.log hne).neg.mul (h.inv hne)).sub (h.inv hne) using 1
    simp only [Pi.neg_apply, Pi.inv_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · have hne : 1 - r ≠ 0 := by linarith
    simp only [sub_zero, inv_one, Real.log_one]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h0]
    refine continuousOn_div_one_sub_sq h1 (ContinuousOn.neg (ContinuousOn.log (by fun_prop) ?_))
    intro x hx
    linarith [hx.2]

/-- Fubini for the transformed process: its scalar product with a square integrable variable `Z` is
the transform of the function `q ↦ E (B_q Z)`. -/
private lemma integral_bridgeGReal_mul {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) {r : ℝ} (h1 : r < 1) :
    ∫ ω, bridgeGReal B r ω * Z ω ∂P = (∫ ω, B r.toNNReal ω * Z ω ∂P) / (1 - r) -
      ∫ q in Set.Ioc 0 r, (∫ ω, B q.toNNReal ω * Z ω ∂P) / (1 - q) ^ 2 := by
  have hL2 (t : ℝ≥0) : MemLp (B t) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hsq (t : ℝ≥0) : ∫ ω, B t ω ^ 2 ∂P = t := by
    have h := hB.covariance_eval t t
    rw [covariance_eq_sub (hL2 t) (hL2 t), hB.integral_eval, min_self] at h
    simpa [pow_two] using h
  have hBZ (t : ℝ≥0) : Integrable (fun ω ↦ B t ω * Z ω) P := (hL2 t).integrable_mul hZ
  let F : Ω → ℝ → ℝ := fun ω q ↦ B q.toNNReal ω * Z ω / (1 - q) ^ 2
  have hjoint : Measurable (fun p : Ω × ℝ ↦ B p.2.toNNReal p.1) := by
    have h : Measurable (fun p : ℝ × Ω ↦ B p.1.toNNReal p.2) :=
      measurable_uncurry_of_continuous_of_measurable (u := fun (q : ℝ) ω ↦ B q.toNNReal ω)
        (fun ω ↦ (hBc ω).comp continuous_real_toNNReal) fun q ↦ hBm _
    exact h.comp measurable_swap
  have hFm : AEStronglyMeasurable (Function.uncurry F) (P.prod (volume.restrict (Set.Ioc 0 r))) := by
    refine AEMeasurable.aestronglyMeasurable ?_
    exact (hjoint.aemeasurable.mul hZ.aemeasurable.comp_fst).div
      (Measurable.aemeasurable (by fun_prop))
  have hFi : Integrable (Function.uncurry F) (P.prod (volume.restrict (Set.Ioc 0 r))) := by
    rw [integrable_prod_iff' hFm]
    refine ⟨Eventually.of_forall fun q ↦ ?_, ?_⟩
    · change Integrable (fun ω ↦ B q.toNNReal ω * Z ω / (1 - q) ^ 2) P
      exact (hBZ _).div_const _
    have hdom : IntegrableOn (fun q : ℝ ↦ (1 + ∫ ω, Z ω ^ 2 ∂P) / (1 - q) ^ 2) (Set.Ioc 0 r) :=
      ((continuousOn_div_one_sub_sq h1 continuousOn_const).integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    refine Integrable.mono' hdom hFm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    have hpos : 0 < (1 - q) ^ 2 := pow_pos (by linarith [hq.2]) 2
    rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg _)]
    have hle : ∫ ω, ‖B q.toNNReal ω * Z ω‖ ∂P ≤ 1 + ∫ ω, Z ω ^ 2 ∂P := by
      calc ∫ ω, ‖B q.toNNReal ω * Z ω‖ ∂P ≤ ∫ ω, (B q.toNNReal ω ^ 2 + Z ω ^ 2) ∂P := by
            refine integral_mono (hBZ _).norm ((hL2 _).integrable_sq.add hZ.integrable_sq) fun ω ↦ ?_
            simp only [Real.norm_eq_abs, abs_mul]
            nlinarith [sq_nonneg (|B q.toNNReal ω| - |Z ω|), sq_abs (B q.toNNReal ω), sq_abs (Z ω),
              sq_nonneg (B q.toNNReal ω), sq_nonneg (Z ω)]
        _ = q + ∫ ω, Z ω ^ 2 ∂P := by
            rw [integral_add (hL2 _).integrable_sq hZ.integrable_sq, hsq,
              Real.coe_toNNReal _ hq.1.le]
        _ ≤ _ := by linarith [hq.2]
    have heq : ∫ ω, ‖Function.uncurry F (ω, q)‖ ∂P =
        (∫ ω, ‖B q.toNNReal ω * Z ω‖ ∂P) / (1 - q) ^ 2 := by
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [Function.uncurry, F, norm_div, Real.norm_of_nonneg hpos.le]
    calc _ = (∫ ω, ‖B q.toNNReal ω * Z ω‖ ∂P) / (1 - q) ^ 2 := heq
      _ ≤ _ := by gcongr
  have hswap := integral_integral_swap hFi
  have hpt (ω : Ω) : bridgeGReal B r ω * Z ω =
      B r.toNNReal ω * Z ω / (1 - r) - ∫ q in Set.Ioc 0 r, F ω q := by
    have h : ∫ q in Set.Ioc 0 r, F ω q =
        (∫ q in Set.Ioc 0 r, B q.toNNReal ω / (1 - q) ^ 2) * Z ω := by
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      simp only [F]
      ring
    rw [h, bridgeGReal]
    ring
  have hFi' : Integrable (fun ω ↦ ∫ q in Set.Ioc 0 r, F ω q) P := hFi.integral_prod_left
  simp_rw [hpt]
  rw [integral_sub ((hBZ _).div_const _) hFi', integral_div, hswap]
  simp only [F, integral_div]

/-- `E (Y_s B_q) = -log (1 - q)` for `q ≤ s < 1`, where `Y` is the transformed process. -/
private lemma integral_bridgeGReal_mul_eval {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) {q s : ℝ}
    (hq : 0 ≤ q) (hqs : q ≤ s) (hs : s < 1) :
    ∫ ω, bridgeGReal B s ω * B q.toNNReal ω ∂P = -Real.log (1 - q) := by
  have hL2 (t : ℝ≥0) : MemLp (B t) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hcov (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      ∫ ω, B a.toNNReal ω * B b.toNNReal ω ∂P = min a b := by
    have h := hB.covariance_eval a.toNNReal b.toNNReal
    rw [covariance_eq_sub (hL2 _) (hL2 _), hB.integral_eval, zero_mul, sub_zero, NNReal.coe_min,
      Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb] at h
    exact h
  rw [integral_bridgeGReal_mul hB hBm hBc (hL2 _) hs, hcov s q (hq.trans hqs) hq, min_eq_right hqs]
  have h1 : ∫ p in Set.Ioc 0 s, (∫ ω, B p.toNNReal ω * B q.toNNReal ω ∂P) / (1 - p) ^ 2 =
      ∫ p in Set.Ioc 0 s, min p q / (1 - p) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioc fun p hp ↦ by simp only [hcov p q hp.1.le hq]
  have h2 : ∫ p in Set.Ioc 0 q, min p q / (1 - p) ^ 2 = q / (1 - q) + Real.log (1 - q) := by
    rw [← integral_id_div_one_sub_sq hq (hqs.trans_lt hs)]
    exact setIntegral_congr_fun measurableSet_Ioc fun p hp ↦ by simp only [min_eq_left hp.2]
  have h3 : ∫ p in Set.Ioc q s, min p q / (1 - p) ^ 2 = q * ((1 - s)⁻¹ - (1 - q)⁻¹) := by
    rw [← integral_inv_one_sub_sq hqs hs, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun p hp ↦ by
      simp only [min_eq_right hp.1.le, div_eq_mul_inv]
  rw [h1, integral_Ioc_add_Ioc (continuousOn_div_one_sub_sq hs (by fun_prop)) hq hqs, h2, h3]
  ring

/-- `E (Y_r Y_s) = r / (1 - r)` for `r ≤ s < 1`, where `Y` is the transformed process. -/
private lemma integral_bridgeGReal_mul_self {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) (hY : MemLp (bridgeGReal B s) 2 P) :
    ∫ ω, bridgeGReal B r ω * bridgeGReal B s ω ∂P = r / (1 - r) := by
  have hk (q : ℝ) (hq : 0 ≤ q) (hqr : q ≤ r) :
      ∫ ω, B q.toNNReal ω * bridgeGReal B s ω ∂P = -Real.log (1 - q) := by
    rw [← integral_bridgeGReal_mul_eval hB hBm hBc hq (hqr.trans hrs) hs]
    simp only [mul_comm]
  have h1 : r < 1 := hrs.trans_lt hs
  rw [integral_bridgeGReal_mul hB hBm hBc hY h1, hk r hr le_rfl,
    setIntegral_congr_fun measurableSet_Ioc
      (g := fun q ↦ -Real.log (1 - q) / (1 - q) ^ 2) fun q hq ↦ by simp only [hk q hq.1.le hq.2],
    integral_neg_log_div_one_sub_sq hr h1]
  ring

private lemma bridgeC_eq_bridgeGReal (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) :
    bridgeC B s = bridgeGReal B ((s : ℝ) / (1 + s)) := by
  funext ω
  rw [← bridgeTime_coe]
  exact bridgeG_eq_bridgeGReal B (bridgeTime s) ω

/-- The transformed process has continuous paths. -/
private lemma continuous_bridgeC {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hBc : Continuous fun t ↦ B t ω) :
    Continuous fun s ↦ bridgeC B s ω := by
  rw [continuous_iff_continuousAt]
  intro s₀
  have hb : ((bridgeTime (s₀ + 1) : ℝ≥0) : ℝ) < 1 := bridgeTime_coe_lt_one _
  set b : ℝ := (bridgeTime (s₀ + 1) : ℝ) with hbdef
  have hc : ContinuousOn (fun x : ℝ ↦ B x.toNNReal ω) (Set.Icc 0 b) :=
    (hBc.comp continuous_real_toNNReal).continuousOn
  have hG : ContinuousOn (fun x : ℝ ↦ bridgeGReal B x ω) (Set.Icc 0 b) := by
    unfold bridgeGReal
    refine (hc.div (by fun_prop) fun x hx ↦ by linarith [hx.2]).sub ?_
    exact intervalIntegral.continuousOn_primitive
      ((continuousOn_div_one_sub_sq hb hc).integrableOn_compact isCompact_Icc)
  have htime : Continuous fun s : ℝ≥0 ↦ (s : ℝ) / (1 + s) :=
    NNReal.continuous_coe.div (by fun_prop) fun s ↦ by positivity
  have hmaps : Set.MapsTo (fun s : ℝ≥0 ↦ (s : ℝ) / (1 + s)) (Set.Iic (s₀ + 1)) (Set.Icc 0 b) := by
    intro s hs
    refine ⟨by positivity, ?_⟩
    change (s : ℝ) / (1 + s) ≤ b
    rw [← bridgeTime_coe]
    exact NNReal.coe_le_coe.2 (bridgeTime_mono hs)
  have h := (hG.comp htime.continuousOn hmaps).continuousAt
    (Iic_mem_nhds (lt_add_of_pos_right s₀ one_pos))
  simp only [bridgeC_eq_bridgeGReal]
  exact h

/-- The transformed process is a Brownian motion. -/
private lemma isBrownianReal_bridgeC {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) :
    IsBrownianReal (bridgeC B) P where
  toIsPreBrownianReal := by
    have hg := isGaussianProcess_bridgeC hB
    refine hg.isPreBrownianReal_of_covariance (integral_bridgeC hB) fun s t hst ↦ ?_
    have hL2 (t : ℝ≥0) : MemLp (bridgeC B t) 2 P := (hg.hasGaussianLaw_eval t).memLp_two
    rw [covariance_eq_sub (hL2 s) (hL2 t), integral_bridgeC hB, zero_mul, sub_zero]
    have ht := hL2 t
    have hle : (s : ℝ) / (1 + s) ≤ (t : ℝ) / (1 + t) := by
      rw [← bridgeTime_coe, ← bridgeTime_coe]
      exact NNReal.coe_le_coe.2 (bridgeTime_mono hst)
    have hlt : (t : ℝ) / (1 + t) < 1 := by
      rw [← bridgeTime_coe]
      exact bridgeTime_coe_lt_one t
    rw [bridgeC_eq_bridgeGReal] at ht
    have h := integral_bridgeGReal_mul_self hB.toIsPreBrownianReal hBm hBc
      (by positivity) hle hlt ht
    simp only [Pi.mul_apply, bridgeC_eq_bridgeGReal]
    rw [h]
    have hs : (1 + (s : ℝ)) ≠ 0 := by positivity
    field_simp
    ring
  cont := Eventually.of_forall fun ω ↦ continuous_bridgeC (hBc ω)

/-! ### The future of the candidate bridge -/

/-- The future of `W` after the time `t < 1`, centered and rescaled to a Brownian motion. -/
private noncomputable def bridgeShifted (W : ℝ≥0 → Ω → ℝ) (t r : ℝ≥0) (ω : Ω) : ℝ :=
  (√((1 - t : ℝ≥0) : ℝ))⁻¹ * (W (t + (1 - t) * r) ω - W t ω)

private lemma bridgeCandidate_eq_real (W : ℝ≥0 → Ω → ℝ) {a : ℝ≥0} (ha : (a : ℝ) < 1) (ω : Ω) :
    bridgeCandidate W ∅ a ω = W (a : ℝ).toNNReal ω -
      (1 - (a : ℝ)) * ∫ s in Set.Ioc (0 : ℝ) a, W s.toNNReal ω / (1 - s) ^ 2 := by
  rw [← integral_lebesgueNNReal_Ioc_eq_integral_Ioc
    (f := fun s : ℝ ↦ W s.toNNReal ω / (1 - s) ^ 2) a]
  simp [bridgeCandidate, ha]

/-- The centered and rescaled future of the candidate is the bridge transform of the centered and
rescaled future of `W`. -/
private lemma bridgeFuture_bridgeCandidate {W : ℝ≥0 → Ω → ℝ} (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    {t : ℝ≥0} (ht : t < 1) :
    bridgeFuture (bridgeCandidate W ∅) t = bridgeTransform (bridgeShifted W t) := by
  funext u ω
  have ht' : (t : ℝ) < 1 := by exact_mod_cast ht
  by_cases h : u = 0 ∨ u = 1
  · rcases h with rfl | rfl
    · simp [bridgeFuture, bridgeTransform]
    · have h1 : t + (1 - t) * unitInterval.toNNReal 1 = 1 := by
        rw [unitInterval.toNNReal_one, mul_one, add_tsub_cancel_of_le ht.le]
      simp only [bridgeFuture, h1]
      simp [bridgeTransform, bridgeCandidate]
  have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h' ↦ h (Or.inr (Subtype.ext h'))
  have hcoe (v : ℝ≥0) : ((t + (1 - t) * v : ℝ≥0) : ℝ) = t + (1 - (t : ℝ)) * v := by
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub ht.le, NNReal.coe_one]
  have hr := hcoe (unitInterval.toNNReal u)
  rw [unitInterval.coe_toNNReal] at hr
  have hr1 : ((t + (1 - t) * unitInterval.toNNReal u : ℝ≥0) : ℝ) < 1 := by
    rw [hr]; nlinarith
  have hsh (v : ℝ≥0) : bridgeShifted W t v ω =
      (W (t + (1 - (t : ℝ)) * v).toNNReal ω - W (t : ℝ).toNNReal ω) / √(1 - (t : ℝ)) := by
    rw [← hcoe, Real.toNNReal_coe, Real.toNNReal_coe, bridgeShifted, NNReal.coe_sub ht.le,
      NNReal.coe_one, div_eq_inv_mul]
  have hp := path_identity (w := fun x ↦ W x.toNNReal ω)
    ((hWc ω).comp continuous_real_toNNReal) t.coe_nonneg ht' u.2.1 hu1 hr
  rw [bridgeFuture, bridgeCandidate_eq_real W hr1, bridgeCandidate_eq_real W ht', hp]
  simp only [bridgeTransform, h, ↓reduceIte]
  simp_rw [hsh]
  rw [integral_lebesgueNNReal_Ioc_eq_integral_Ioc (f := fun v : ℝ ↦
    (W (t + (1 - (t : ℝ)) * v).toNNReal ω - W (t : ℝ).toNNReal ω) / √(1 - (t : ℝ)) / (1 - v) ^ 2),
    unitInterval.coe_toNNReal, hr]

/-- The bridge transform is measurable for every σ-field that makes the process measurable. -/
private lemma measurable_bridgeTransform {m' : MeasurableSpace Ω} {V : ℝ≥0 → Ω → ℝ}
    (hVm : ∀ r, Measurable[m'] (V r)) (hVc : ∀ ω, Continuous fun r ↦ V r ω) (u : I) :
    Measurable[m'] (bridgeTransform V u) := by
  by_cases h : u = 0 ∨ u = 1
  · have h0 : bridgeTransform V u = fun _ ↦ 0 := by funext ω; simp [bridgeTransform, h]
    rw [h0]
    exact measurable_const
  · have hu1 : ((unitInterval.toNNReal u : ℝ≥0) : ℝ) < 1 := by
      rw [unitInterval.coe_toNNReal]
      exact lt_of_le_of_ne u.2.2 fun h' ↦ h (Or.inr (Subtype.ext h'))
    have hJ := measurable_integral_bridge (m' := m') (W := V) (N := ∅) MeasurableSet.empty
      (fun r _ ↦ hVm r) (fun ω _ ↦ hVc ω) hu1
    simp only [Set.mem_empty_iff_false, ↓reduceIte] at hJ
    have h0 : bridgeTransform V u = fun ω ↦ V (unitInterval.toNNReal u) ω - (1 - (u : ℝ)) *
        ∫ s in Set.Ioc 0 (unitInterval.toNNReal u), V s ω / (1 - (s : ℝ)) ^ 2 ∂lebesgueNNReal := by
      funext ω; simp [bridgeTransform, h]
    rw [h0]
    exact (hVm _).sub (hJ.const_mul _)

/-- The σ-field of a path is contained in every σ-field that makes all its values measurable. -/
private lemma comap_path_le {m' : MeasurableSpace Ω} {Y : I → Ω → ℝ}
    (hY : ∀ u, Measurable[m'] (Y u)) :
    MeasurableSpace.comap (fun ω u ↦ Y u ω) inferInstance ≤ m' :=
  (measurable_pi_iff.2 hY).comap_le

omit [IsProbabilityMeasure P] in
/-- For a complete filtration, an `𝓕`-Brownian motion set to `0` on a null set is still an
`𝓕`-Brownian motion. -/
private lemma isFiltrationBrownianReal_ite (h𝓕 : 𝓕.IsCompleteFor P) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFiltrationBrownianReal 𝓕 P W) {N : Set Ω} (hN0 : P N = 0) :
    IsFiltrationBrownianReal 𝓕 P fun t ω ↦ if ω ∈ N then 0 else W t ω := by
  have hN : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  refine ⟨⟨hW.isBrownianReal.toIsPreBrownianReal.congr fun t ↦ ?_, ?_⟩, ⟨fun t ↦ ?_, fun s ↦ ?_⟩⟩
  · filter_upwards [hN] with ω hω
    simp [hω]
  · filter_upwards [hN, hW.isBrownianReal.cont] with ω hω hc
    simpa [hω] using hc
  · exact Measurable.ite (h𝓕.measurableSet_of_null t N hN0) measurable_const
      (hW.hasIndepFutureIncrements.adapted t)
  · rw [Indep_iff]
    rintro _ A ⟨S, hS, rfl⟩ hA
    have h := (Indep_iff _ _ _).1 (hW.hasIndepFutureIncrements.indep s) _ A ⟨S, hS, rfl⟩ hA
    have hae : (fun ω (t : ℝ≥0) ↦ (if ω ∈ N then 0 else W (s + t) ω) -
        if ω ∈ N then 0 else W s ω) ⁻¹' S =ᵐ[P] (fun ω (t : ℝ≥0) ↦ W (s + t) ω - W s ω) ⁻¹' S := by
      filter_upwards [hN] with ω hω
      apply propext
      change _ ∈ S ↔ _ ∈ S
      simp only [hω, ↓reduceIte]
    rw [measure_congr (hae.inter (ae_eq_refl A)), measure_congr hae]
    exact h

/-- [kallenberg2021], before Theorem 19.9: if `W` is an `𝓕`-Brownian motion, then
`X_t = W_t - (1 - t) ∫_0^t W_s / (1 - s)² ds` for `t < 1`, and `0` for `t ≥ 1`, defines an
`𝓕`-Brownian bridge. -/
theorem exists_isFiltrationBrownianBridge (h𝓕 : 𝓕.IsCompleteFor P)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFiltrationBrownianReal 𝓕 P W) :
    ∃ X : ℝ≥0 → Ω → ℝ, IsFiltrationBrownianBridge 𝓕 P X ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < 1 →
      X t ω = W t ω - (1 - (t : ℝ)) *
        ∫ s in Set.Ioc 0 t, W s ω / (1 - (s : ℝ)) ^ 2 ∂lebesgueNNReal := by
  obtain ⟨N, -, hN0, hgood⟩ := exists_good_null_set hW.isBrownianReal
  have hW' := isFiltrationBrownianReal_ite h𝓕 hW hN0
  set W' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else W t ω with hW'def
  have hc (ω : Ω) : Continuous fun t ↦ W' t ω := by
    by_cases hω : ω ∈ N
    · simpa [hW'def, hω] using continuous_const
    · simpa [hW'def, hω] using (hgood ω hω).1
  have h0 (ω : Ω) : W' 0 ω = 0 := by
    by_cases hω : ω ∈ N
    · simp [hW'def, hω]
    · simpa [hW'def, hω] using (hgood ω hω).2
  have hm (t : ℝ≥0) : Measurable (W' t) :=
    (hW'.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl
  have hVc (t : ℝ≥0) (ω : Ω) : Continuous fun r ↦ bridgeShifted W' t r ω :=
    (((hc ω).comp (by fun_prop : Continuous fun r : ℝ≥0 ↦ t + (1 - t) * r)).sub
      continuous_const).const_mul _
  refine ⟨bridgeCandidate W' ∅, ⟨?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩, ?_⟩
  · exact adapted_bridgeCandidate h𝓕 hW' ∅ measure_empty fun ω _ ↦ ⟨hc ω, h0 ω⟩
  · exact Eventually.of_forall fun ω ↦ by simp [bridgeCandidate, h0 ω]
  · have hne : (1 - t : ℝ≥0) ≠ 0 := (tsub_pos_of_lt ht).ne'
    have hV : IsBrownianReal (bridgeShifted W' t) P := (hW'.isBrownianReal.shift t).smul hne
    have hVm (r : ℝ≥0) : Measurable (bridgeShifted W' t r) :=
      ((hm _).sub (hm _)).const_mul _
    rw [bridgeFuture_bridgeCandidate hc ht, bridgeTransform_eq_bridgeBridge]
    exact (Kallenberg.isBrownianBridgeReal_of_isBrownianReal
      (isBrownianReal_bridgeC hV hVm (hVc t))).1
  · refine indep_of_indep_of_le_left (hW'.hasIndepFutureIncrements.indep t) ?_
    rw [bridgeFuture_bridgeCandidate hc ht]
    refine comap_path_le fun u ↦ ?_
    refine measurable_bridgeTransform (fun r ↦ ?_) (hVc t) u
    have hincr : Measurable[MeasurableSpace.comap (fun ω (r : ℝ≥0) ↦ W' (t + r) ω - W' t ω)
        inferInstance] (fun ω ↦ W' (t + (1 - t) * r) ω - W' t ω) := fun S hS ↦
      ⟨(fun g : ℝ≥0 → ℝ ↦ g ((1 - t) * r)) ⁻¹' S, measurable_pi_apply _ hS, rfl⟩
    exact hincr.const_mul _
  · refine Eventually.of_forall fun ω t ht ↦ ?_
    have ht' : ¬ (t : ℝ) < 1 := not_lt.2 (by exact_mod_cast ht)
    simp [bridgeCandidate, ht']
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω t ht
    have ht' : (t : ℝ) < 1 := by exact_mod_cast ht
    simp [bridgeCandidate, ht', hW'def, hω]

end Kallenberg.Internal.BrownianCalculus
