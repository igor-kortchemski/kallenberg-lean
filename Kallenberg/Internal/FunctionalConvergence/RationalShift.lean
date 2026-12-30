/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Markov.ChainDefinitions
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Order.Compact
import Kallenberg.Feller.Operators

/-! # Auxiliary results: A discontinuous idempotent transition

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.MarkovChainLimits`. -/
@[expose] public section

open scoped Classical

namespace Kallenberg.Internal.FunctionalConvergence

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

private noncomputable def shiftStep (n : ℕ) : ℝ := √2 / (n + 1)

private noncomputable def shiftMap (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.range ((↑) : ℚ → ℝ) then x + shiftStep n else x

private lemma measurable_shiftMap (n : ℕ) : Measurable (shiftMap n) := by
  unfold shiftMap
  exact Measurable.ite (Set.countable_range _).measurableSet (measurable_id.add_const _) measurable_id

private lemma shiftStep_pos (n : ℕ) : 0 < shiftStep n := by
  unfold shiftStep
  positivity

private lemma shiftMap_shiftMap (n : ℕ) (x : ℝ) : shiftMap n (shiftMap n x) = shiftMap n x := by
  unfold shiftMap shiftStep
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · have hx' : x + √2 / (n + 1) ∉ Set.range ((↑) : ℚ → ℝ) := by
      rcases hx with ⟨q, rfl⟩
      have hdiv : Irrational (√2 / (n + 1)) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          irrational_sqrt_two.div_natCast (m := n + 1) (Nat.succ_ne_zero n)
      exact hdiv.ratCast_add q
    simp [hx, hx']
  · simp [hx]

private noncomputable def rationalShiftKernel (n : ℕ) : Kernel ℝ ℝ :=
  Kernel.deterministic (shiftMap n) (measurable_shiftMap n)

private lemma rationalShiftKernel_apply (n : ℕ) (x : ℝ) :
    rationalShiftKernel n x =
      Measure.dirac (if x ∈ Set.range ((↑) : ℚ → ℝ) then x + √2 / (n + 1) else x) := by
  rw [rationalShiftKernel, Kernel.deterministic_apply]
  rfl

private lemma rationalShiftKernel_comp_self (n : ℕ) :
    rationalShiftKernel n ∘ₖ rationalShiftKernel n = rationalShiftKernel n := by
  rw [rationalShiftKernel, Kernel.deterministic_comp_deterministic]
  exact Kernel.deterministic_congr (funext (shiftMap_shiftMap n))

private lemma rationalShiftKernel_pow_eq_self (n k : ℕ) :
    rationalShiftKernel n ^ (k + 1) = rationalShiftKernel n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih]
      exact rationalShiftKernel_comp_self n

private lemma rationalShiftKernel_transitionOp_apply (n : ℕ) (f : C₀(ℝ, ℝ)) (x : ℝ) :
    (rationalShiftKernel n).transitionOp (f : ℝ → ℝ) x = f (shiftMap n x) := by
  rw [Kernel.transitionOp, rationalShiftKernel_apply]
  exact integral_dirac _ _

private lemma eventually_shiftStep_abs_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, |shiftStep n| < δ := by
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt (√2 / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hbound : √2 / δ < (n : ℝ) + 1 := by
    have : (n : ℝ) < (n : ℝ) + 1 := by norm_num
    linarith
  have hpos : 0 < shiftStep n := shiftStep_pos n
  rw [abs_of_pos hpos]
  unfold shiftStep
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have h := (div_lt_iff₀ hδ).mp hbound
  simpa [mul_comm] using h

private lemma transitionOp_pow_tendstoUniformly
    (t : ℝ≥0) (f : C₀(ℝ, ℝ)) :
    TendstoUniformly (fun n : ℕ =>
      (rationalShiftKernel n ^ ⌊t / (1 / (n + 1) ^ 2 : ℝ≥0)⌋₊).transitionOp f) f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous f) ε hε
  filter_upwards [eventually_shiftStep_abs_lt hδ] with n hn x
  by_cases hm : ⌊t / (1 / (n + 1) ^ 2 : ℝ≥0)⌋₊ = 0
  · rw [hm]
    change dist (f x) ((Kernel.id : Kernel ℝ ℝ).transitionOp (f : ℝ → ℝ) x) < ε
    rw [congrFun (Kallenberg.Internal.Feller.transitionOp_id (f := (f : ℝ → ℝ)) f.continuous.measurable) x]
    simpa using hε
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [hk, rationalShiftKernel_pow_eq_self n k, rationalShiftKernel_transitionOp_apply]
    apply hδf
    unfold shiftMap
    split_ifs with hx
    · simpa [Real.dist_eq, abs_sub_comm] using hn
    · simpa using hδ

private lemma eventually_abs_shift_sub_le
    (g : ℕ → C₀(ℝ, ℝ))
    (hscale : TendstoUniformly
      (fun (n : ℕ) x => ((1 / (n + 1) ^ 2 : ℝ))⁻¹ *
        ((rationalShiftKernel n).transitionOp (g n) x - g n x))
      (fun _ => 0) atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |g n (x + shiftStep n) - g n x| ≤ 1 / (n + 1) ^ 2 := by
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      dist (0 : ℝ) (((1 / (n + 1) ^ 2 : ℝ))⁻¹ *
        ((rationalShiftKernel n).transitionOp (g n) y - g n y)) < 1 :=
    (Metric.tendstoUniformly_iff.mp hscale) 1 zero_lt_one
  filter_upwards [h1] with n hn
  have hcpos : 0 < (1 / (n + 1) ^ 2 : ℝ) := by positivity
  have hstrict_all : ∀ y : ℝ,
      |g n (shiftMap n y) - g n y| < 1 / (n + 1) ^ 2 := by
    intro y
    have hy := hn y
    rw [rationalShiftKernel_transitionOp_apply] at hy
    rw [Real.dist_eq, zero_sub, abs_neg, abs_mul, abs_inv, abs_of_pos hcpos] at hy
    exact (inv_mul_lt_one₀ hcpos).mp hy
  intro x
  let A : Set ℝ := {z | |g n (z + shiftStep n) - g n z| ≤ 1 / (n + 1) ^ 2}
  have hcont1 : Continuous fun z : ℝ => g n (z + shiftStep n) :=
    (g n).continuous.comp (continuous_id.add_const _)
  have hcont : Continuous fun z : ℝ => |g n (z + shiftStep n) - g n z| :=
    (hcont1.sub (g n).continuous).abs
  have hclosed : IsClosed A := isClosed_le hcont continuous_const
  have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ A := by
    rintro z ⟨q, rfl⟩
    have hq : (q : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨q, rfl⟩
    have h := hstrict_all (q : ℝ)
    change |g n ((q : ℝ) + shiftStep n) - g n (q : ℝ)| ≤ 1 / (n + 1) ^ 2
    simpa [shiftMap, hq] using h.le
  have hdense : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have hclosure : Set.univ ⊆ A := by
    have hc : closure (Set.range ((↑) : ℚ → ℝ)) ⊆ closure A := closure_mono hsub
    rw [hdense.closure_eq, hclosed.closure_eq] at hc
    exact hc
  exact hclosure trivial

private lemma telescope_bound (h : ℝ → ℝ) (δ c : ℝ)
    (hstep : ∀ z : ℝ, |h (z + δ) - h z| ≤ c) :
    ∀ (k : ℕ) (x : ℝ), |h (x + (k : ℝ) * δ) - h x| ≤ (k : ℝ) * c := by
  intro k
  induction k with
  | zero =>
      intro x
      simp
  | succ k ih =>
      intro x
      have hz := ih (x + δ)
      have hx := hstep x
      have hdecomp : x + ((Nat.succ k : ℕ) : ℝ) * δ = (x + δ) + (k : ℝ) * δ := by
        push_cast
        ring
      rw [hdecomp]
      calc
        |h ((x + δ) + (k : ℝ) * δ) - h x|
            ≤ |h ((x + δ) + (k : ℝ) * δ) - h (x + δ)| + |h (x + δ) - h x| :=
              abs_sub_le _ _ _
        _ ≤ (k : ℝ) * c + c := add_le_add hz hx
        _ = ((Nat.succ k : ℕ) : ℝ) * c := by
          push_cast
          ring

private lemma floor_step_bounds {x y δ : ℝ} (hxy : x ≤ y) (hδ : 0 < δ) :
    ((⌊(y - x) / δ⌋₊ : ℕ) : ℝ) * δ ≤ y - x ∧
      0 ≤ y - (x + ((⌊(y - x) / δ⌋₊ : ℕ) : ℝ) * δ) ∧
        y - (x + ((⌊(y - x) / δ⌋₊ : ℕ) : ℝ) * δ) < δ := by
  have hnonneg : 0 ≤ (y - x) / δ := div_nonneg (sub_nonneg.mpr hxy) hδ.le
  have hk1 : ((⌊(y - x) / δ⌋₊ : ℕ) : ℝ) ≤ (y - x) / δ := Nat.floor_le hnonneg
  have hk2 : (y - x) / δ < ((⌊(y - x) / δ⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmul1 : ((⌊(y - x) / δ⌋₊ : ℕ) : ℝ) * δ ≤ y - x := by
    calc
      ((⌊(y - x) / δ⌋₊ : ℕ) : ℝ) * δ ≤ ((y - x) / δ) * δ :=
        mul_le_mul_of_nonneg_right hk1 hδ.le
      _ = y - x := div_mul_cancel₀ (y - x) hδ.ne'
  have hmul2 : y - x < (((⌊(y - x) / δ⌋₊ : ℕ) : ℝ) + 1) * δ := by
    calc
      y - x = ((y - x) / δ) * δ := (div_mul_cancel₀ (y - x) hδ.ne').symm
      _ < (((⌊(y - x) / δ⌋₊ : ℕ) : ℝ) + 1) * δ := mul_lt_mul_of_pos_right hk2 hδ
  refine ⟨hmul1, ?_, ?_⟩ <;> linarith

private lemma floor_mul_inv_sq_le {x y : ℝ} (hxy : x ≤ y) (n : ℕ) :
    (⌊(y - x) / shiftStep n⌋₊ : ℝ) * (1 / (n + 1) ^ 2) ≤
      (y - x) / (√2 * ((n : ℝ) + 1)) := by
  have hδpos : 0 < shiftStep n := shiftStep_pos n
  have hnonneg : 0 ≤ (y - x) / shiftStep n := div_nonneg (sub_nonneg.mpr hxy) hδpos.le
  have hk_le : (⌊(y - x) / shiftStep n⌋₊ : ℝ) ≤ (y - x) / shiftStep n :=
    Nat.floor_le hnonneg
  have hcpos : 0 < (1 / (n + 1) ^ 2 : ℝ) := by positivity
  calc
    (⌊(y - x) / shiftStep n⌋₊ : ℝ) * (1 / (n + 1) ^ 2)
        ≤ ((y - x) / shiftStep n) * (1 / (n + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hk_le hcpos.le
    _ = (y - x) / (√2 * ((n : ℝ) + 1)) := by
      unfold shiftStep
      have hnpos : 0 < (n : ℝ) + 1 := by positivity
      have hsqrtpos : 0 < √2 := by positivity
      field_simp [hnpos.ne', hsqrtpos.ne']

private lemma shiftStep_tendsto_zero : Tendsto shiftStep atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul √2
  convert h using 1
  · ext n
    simp [shiftStep, div_eq_mul_inv]
  · simp

private lemma div_sqrt_two_tendsto_zero (a : ℝ) :
    Tendsto (fun n : ℕ => a / (√2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (a / √2)
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, mul_zero] using h

private lemma constant_of_scaled_tendsto
    (f : C₀(ℝ, ℝ)) (g : ℕ → C₀(ℝ, ℝ))
    (hg : Tendsto g atTop (𝓝 f))
    (hscale : TendstoUniformly
      (fun (n : ℕ) x => ((1 / (n + 1) ^ 2 : ℝ))⁻¹ *
        ((rationalShiftKernel n).transitionOp (g n) x - g n x))
      (fun _ => 0) atTop) :
    ∀ x y : ℝ, f x = f y := by
  have hgu : TendstoUniformly (fun n : ℕ => (g n : ℝ → ℝ)) (f : ℝ → ℝ) atTop :=
    ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp hg
  have hstep_event := eventually_abs_shift_sub_le g hscale
  have hpoint : ∀ y : ℝ, Tendsto (fun n : ℕ => g n y) atTop (𝓝 (f y)) := fun y =>
    hgu.tendsto_comp f.continuous.continuousAt tendsto_const_nhds
  have hle : ∀ x y : ℝ, x ≤ y → f x = f y := by
    intro x y hxy
    let z : ℕ → ℝ := fun n => x + (⌊(y - x) / shiftStep n⌋₊ : ℝ) * shiftStep n
    have hres_nonneg : ∀ n : ℕ, 0 ≤ y - z n := fun n =>
      (floor_step_bounds hxy (shiftStep_pos n)).2.1
    have hres_lt : ∀ n : ℕ, y - z n < shiftStep n := fun n =>
      (floor_step_bounds hxy (shiftStep_pos n)).2.2
    have hres_tendsto : Tendsto (fun n : ℕ => y - z n) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (f := fun n : ℕ => y - z n) (g := fun _ : ℕ => (0 : ℝ))
        (h := shiftStep) tendsto_const_nhds shiftStep_tendsto_zero
        hres_nonneg (fun n => (hres_lt n).le)
    have hz_tendsto : Tendsto z atTop (𝓝 y) := by
      have h := (tendsto_const_nhds (x := y)).sub hres_tendsto
      simpa using h
    have hfz : Tendsto (fun n : ℕ => f (z n)) atTop (𝓝 (f y)) :=
      (f.continuous.tendsto y).comp hz_tendsto
    have hfgz : Tendsto (fun n : ℕ => g n (z n)) atTop (𝓝 (f y)) :=
      hgu.tendsto_comp f.continuous.continuousAt hz_tendsto
    have hA : Tendsto (fun n : ℕ => |g n y - f y|) atTop (𝓝 0) := by
      have h := (hpoint y).sub (tendsto_const_nhds (x := f y))
      simpa using h.abs
    have hB : Tendsto (fun n : ℕ => |f y - f (z n)|) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := f y)).sub hfz
      simpa using h.abs
    have hC : Tendsto (fun n : ℕ => |f (z n) - g n (z n)|) atTop (𝓝 0) := by
      have h := hfz.sub hfgz
      simpa using h.abs
    have hU4 : Tendsto (fun n : ℕ => (y - x) / (√2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
      div_sqrt_two_tendsto_zero (y - x)
    let U : ℕ → ℝ := fun n =>
      |g n y - f y| + |f y - f (z n)| + |f (z n) - g n (z n)| +
        (y - x) / (√2 * ((n : ℝ) + 1))
    have hU : Tendsto U atTop (𝓝 0) := by
      have hsum := ((hA.add hB).add hC).add hU4
      simpa [U] using hsum
    have hevent_le : ∀ᶠ n : ℕ in atTop, |g n y - g n x| ≤ U n := by
      filter_upwards [hstep_event] with n hn
      have htel := telescope_bound (g n : ℝ → ℝ) (shiftStep n) (1 / (n + 1) ^ 2)
        hn (⌊(y - x) / shiftStep n⌋₊) x
      have hfl := floor_mul_inv_sq_le hxy n
      have htel' : |g n (z n) - g n x| ≤ (y - x) / (√2 * ((n : ℝ) + 1)) := by
        dsimp only [z]
        exact htel.trans hfl
      have h1 := abs_sub_le (g n y) (f y) (g n x)
      have h2 := abs_sub_le (f y) (f (z n)) (g n x)
      have h3 := abs_sub_le (f (z n)) (g n (z n)) (g n x)
      dsimp only [U]
      linarith
    have hlim_abs_zero : Tendsto (fun n : ℕ => |g n y - g n x|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (f := fun n : ℕ => |g n y - g n x|) (g := fun _ : ℕ => (0 : ℝ))
        (h := U) tendsto_const_nhds hU
        (Eventually.of_forall fun n => abs_nonneg _) hevent_le
    have hlim_abs_limit : Tendsto (fun n : ℕ => |g n y - g n x|) atTop (𝓝 |f y - f x|) :=
      ((hpoint y).sub (hpoint x)).abs
    have hzero := tendsto_nhds_unique hlim_abs_zero hlim_abs_limit
    have hdiff : f y - f x = 0 := abs_eq_zero.mp hzero.symm
    exact (sub_eq_zero.mp hdiff).symm
  intro x y
  rcases le_total x y with hxy | hyx
  · exact hle x y hxy
  · exact (hle y x hyx).symm

private lemma zero_of_constant (f : C₀(ℝ, ℝ)) (hconst : ∀ x y : ℝ, f x = f y) : f = 0 := by
  have hzero : Tendsto (fun x : ℝ => f x) atTop (𝓝 0) :=
    (zero_at_infty f).mono_left atTop_le_cocompact
  have hconst_tendsto : Tendsto (fun x : ℝ => f x) atTop (𝓝 (f 0)) := by
    have hfun : (fun x : ℝ => f x) = fun _ : ℝ => f 0 := by
      ext x
      exact hconst x 0
    rw [hfun]
    exact tendsto_const_nhds
  have hf0 : f 0 = 0 := tendsto_nhds_unique hconst_tendsto hzero
  ext x
  change f x = 0
  rw [hconst x 0, hf0]

open scoped Classical in
/-- A counterexample for the reading of [kallenberg2021], Theorem 17.28, in which (ii) implies (i)
with approximants in `C₀(ℝ)` without preservation of `C₀(ℝ)` by the transition operators. Take
`h n = 1 / (n + 1)²` and let the `n`-th kernel send a rational `x` to `x + √2 / (n + 1)` and fix
each irrational `x`. The sampled transition operators converge uniformly on each `f ∈ C₀(ℝ)` to the
identity at every `t ≥ 0`, but no nonzero `f ∈ C₀(ℝ)` admits approximants in `C₀(ℝ)` converging to
`f` with scaled generator differences converging uniformly to `0`. -/
theorem exists_tendsto_markovChain_and_not_approximated :
    ∃ κ : ℕ → Kernel ℝ ℝ, (∀ n x, κ n x = Measure.dirac (if x ∈ Set.range ((↑) : ℚ → ℝ) then x + √2 / (n + 1) else x)) ∧
      (∀ (t : ℝ≥0) (f : C₀(ℝ, ℝ)), TendstoUniformly (fun n : ℕ ↦ (κ n ^ ⌊t / (1 / (n + 1) ^ 2 : ℝ≥0)⌋₊).transitionOp f) f atTop) ∧
        ∀ f : C₀(ℝ, ℝ), f ≠ 0 → ¬ ∃ g : ℕ → C₀(ℝ, ℝ), Tendsto g atTop (𝓝 f) ∧
          TendstoUniformly (fun (n : ℕ) x ↦ ((1 / (n + 1) ^ 2 : ℝ))⁻¹ * ((κ n).transitionOp (g n) x - g n x)) (fun _ ↦ 0) atTop := by
  classical
  refine ⟨rationalShiftKernel, ?_, ?_, ?_⟩
  · intro n x
    exact rationalShiftKernel_apply n x
  · intro t f
    exact transitionOp_pow_tendstoUniformly t f
  · intro f hf h
    rcases h with ⟨g, hg, hscale⟩
    have hconst := constant_of_scaled_tendsto f g hg hscale
    have hfzero : f = 0 := zero_of_constant f hconst
    exact hf hfzero

end Kallenberg.Internal.FunctionalConvergence
