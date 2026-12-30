/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
public import Kallenberg.Internal.Exchangeability.UniformJumpConvergence
public import Kallenberg.VagueConvergence.VagueTopology
import Kallenberg.Brownian.PathProperties
import Kallenberg.Internal.Supplements.BrownianBridge
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Probability.Moments.Variance

/-! # Auxiliary results

The path of a process of formula (11) of Chapter 27 determines its coefficients.

The increments of a path `x` over the dyadic intervals of length `2⁻ⁿ` give the finite measure
`dyadicMeasure x n = ∑ Δ² δ_Δ`. For a process with the representation of formula (11), these
measures converge almost surely to `ν = σ² δ_0 + ∑ β_j² δ_{β_j}`. For finitely many jumps this is
true for every path of a continuous function with the quadratic variation of a Brownian bridge; the
other jumps are small in the mean square, uniformly in `n`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Dyadic increments -/

section Dyadic

/-- The increment of the path `x` over the dyadic interval `(j / 2ⁿ, (j + 1) / 2ⁿ]`. -/
noncomputable def dyadicIncrement (x : I → ℝ) (n j : ℕ) : ℝ := x (dyadicTime n (j + 1)) - x (dyadicTime n j)

private lemma sum_dyadicIncrement (x : I → ℝ) (n : ℕ) : ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement x n j = x 1 - x 0 := by
  simp only [dyadicIncrement]
  rw [Finset.sum_range_sub fun j ↦ x (dyadicTime n j), dyadicTime_zero, dyadicTime_two_pow]

private lemma coe_dyadicTime_succ_sub {n j : ℕ} (h : j ∈ Finset.range (2 ^ n)) :
    (dyadicTime n (j + 1) : ℝ) - dyadicTime n j = (2 ^ n)⁻¹ := by
  have h' := Finset.mem_range.1 h
  rw [coe_dyadicTime_of_le h', coe_dyadicTime_of_le h'.le]
  push_cast
  ring

private lemma tendsto_two_pow_inv : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop

/-- The path with one jump, of size `1`, at the time `r`. -/
private noncomputable def unitJump (r t : I) : ℝ := (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) r

private lemma unitJump_of_le {r t : I} (h : r ≤ t) : unitJump r t = 1 := Set.indicator_of_mem (Set.mem_Iic.2 h) _

private lemma unitJump_of_lt {r t : I} (h : t < r) : unitJump r t = 0 := Set.indicator_of_notMem (by simpa using h) _

/-- Every time `r > 0` is in exactly one of the dyadic intervals. -/
private lemma exists_cell (n : ℕ) {r : I} (hr : 0 < r) :
    ∃ κ ∈ Finset.range (2 ^ n), dyadicTime n κ < r ∧ r ≤ dyadicTime n (κ + 1) ∧
      ∀ j, dyadicIncrement (unitJump r) n j = if j = κ then 1 else 0 := by
  classical
  have hr0 : (0 : ℝ) < r := hr
  have hex : ∃ j, r ≤ dyadicTime n j := ⟨2 ^ n, by rw [dyadicTime_two_pow]; exact unitInterval.le_one'⟩
  have hne : Nat.find hex ≠ 0 := fun h0 ↦ by
    have h1 := Nat.find_spec hex
    rw [h0, dyadicTime_zero] at h1
    exact absurd hr (not_lt.2 h1)
  obtain ⟨κ, hκ⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have h1 : r ≤ dyadicTime n (κ + 1) := by rw [← Nat.succ_eq_add_one, ← hκ]; exact Nat.find_spec hex
  have h2 : dyadicTime n κ < r := not_le.1 (Nat.find_min hex (by omega))
  have h3 : Nat.find hex ≤ 2 ^ n := Nat.find_min' hex (by rw [dyadicTime_two_pow]; exact unitInterval.le_one')
  refine ⟨κ, Finset.mem_range.2 (by omega), h2, h1, fun j ↦ ?_⟩
  unfold dyadicIncrement
  rcases lt_trichotomy j κ with h | h | h
  · rw [ite_eq_right h.ne, unitJump_of_lt ((dyadicTime_mono n h).trans_lt h2), unitJump_of_lt ((dyadicTime_mono n h.le).trans_lt h2),
      sub_zero]
  · subst h
    rw [ite_eq_left rfl, unitJump_of_le h1, unitJump_of_lt h2, sub_zero]
  · rw [ite_eq_right h.ne', unitJump_of_le (h1.trans (dyadicTime_mono n h)),
      unitJump_of_le (h1.trans (dyadicTime_mono n (Nat.succ_le_succ h.le))), sub_self]

private lemma dyadicIncrement_add (x y : I → ℝ) (n j : ℕ) :
    dyadicIncrement (fun t ↦ x t + y t) n j = dyadicIncrement x n j + dyadicIncrement y n j := by
  simp only [dyadicIncrement]; ring

private lemma dyadicIncrement_sub (x y : I → ℝ) (n j : ℕ) :
    dyadicIncrement (fun t ↦ x t - y t) n j = dyadicIncrement x n j - dyadicIncrement y n j := by
  simp only [dyadicIncrement]; ring

private lemma dyadicIncrement_const_mul (c : ℝ) (x : I → ℝ) (n j : ℕ) :
    dyadicIncrement (fun t ↦ c * x t) n j = c * dyadicIncrement x n j := by
  simp only [dyadicIncrement]; ring

private lemma dyadicIncrement_coe {n j : ℕ} (h : j ∈ Finset.range (2 ^ n)) :
    dyadicIncrement (fun t ↦ (t : ℝ)) n j = (2 ^ n)⁻¹ := coe_dyadicTime_succ_sub h

private lemma tendsto_dyadicIncrement {x : ℕ → I → ℝ} {y : I → ℝ} (h : ∀ t, Tendsto (fun M ↦ x M t) atTop (𝓝 (y t))) (n j : ℕ) :
    Tendsto (fun M ↦ dyadicIncrement (x M) n j) atTop (𝓝 (dyadicIncrement y n j)) := (h _).sub (h _)

end Dyadic

/-! ### Paths with finitely many jumps -/

section FiniteJumps

private lemma eventually_forall_abs_dyadicIncrement_lt {Z : I → ℝ} (hZ : Continuous Z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j ∈ Finset.range (2 ^ n), |dyadicIncrement Z n j| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hZ) ε hε
  filter_upwards [tendsto_two_pow_inv.eventually (gt_mem_nhds hδ)] with n hn j hj
  rw [dyadicIncrement, ← Real.dist_eq]
  refine h ?_
  rw [Subtype.dist_eq, Real.dist_eq, coe_dyadicTime_succ_sub hj, abs_of_pos (by positivity)]
  exact hn

/-- The quadratic variation of a continuous path is concentrated on small increments. -/
private lemma tendsto_sum_sq_mul_of_continuous {Z : I → ℝ} (hZ : Continuous Z) {S : ℝ}
    (hQ : Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement Z n j ^ 2) atTop (𝓝 S)) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement Z n j ^ 2 * f (dyadicIncrement Z n j)) atTop (𝓝 (S * f 0)) := by
  have h1 : Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement Z n j ^ 2 * f (dyadicIncrement Z n j) -
      (∑ j ∈ Finset.range (2 ^ n), dyadicIncrement Z n j ^ 2) * f 0) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hS : 0 ≤ S := ge_of_tendsto hQ (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hη : 0 < ε / (S + 1) := by positivity
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hf.continuousAt (ε / (S + 1)) hη
    filter_upwards [eventually_forall_abs_dyadicIncrement_lt hZ hδ, hQ.eventually (gt_mem_nhds (lt_add_one S))] with n h2 h3
    rw [Real.dist_eq, sub_zero, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range (2 ^ n), (dyadicIncrement Z n j ^ 2 * f (dyadicIncrement Z n j) - dyadicIncrement Z n j ^ 2 * f 0)|
        ≤ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement Z n j ^ 2 * (ε / (S + 1)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have h4 := h (x := dyadicIncrement Z n j) (by rw [Real.dist_eq, sub_zero]; exact h2 j hj)
          rw [Real.dist_eq] at h4
          exact h4.le
      _ = (∑ j ∈ Finset.range (2 ^ n), dyadicIncrement Z n j ^ 2) * (ε / (S + 1)) := by rw [Finset.sum_mul]
      _ < (S + 1) * (ε / (S + 1)) := mul_lt_mul_of_pos_right h3 hη
      _ = ε := by field_simp
  simpa using h1.add (hQ.mul_const (f 0))

/-- One more jump, at a time of continuity, adds one term to the limit. -/
private lemma tendsto_sum_add_jump {Y : I → ℝ} {r : I} (hr : 0 < r) (hY : ContinuousAt Y r) {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : g 0 = 0) {A : ℝ} (h : Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), g (dyadicIncrement Y n j)) atTop (𝓝 A)) (b : ℝ) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), g (dyadicIncrement (fun t ↦ Y t + b * unitJump r t) n j)) atTop (𝓝 (A + g b)) := by
  choose κ hκ h1 h2 h3 using fun n ↦ exists_cell n hr
  have hd (n : ℕ) : (dyadicTime n (κ n + 1) : ℝ) - dyadicTime n (κ n) = (2 ^ n)⁻¹ := coe_dyadicTime_succ_sub (hκ n)
  have hl : Tendsto (fun n ↦ dyadicTime n (κ n)) atTop (𝓝 r) := by
    rw [tendsto_subtype_rng]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ (r : ℝ) - (2 ^ n)⁻¹) (h := fun _ ↦ (r : ℝ)) ?_ tendsto_const_nhds
      (fun n ↦ ?_) fun n ↦ (h1 n).le
    · simpa using tendsto_two_pow_inv.const_sub (r : ℝ)
    · have h4 : (r : ℝ) ≤ dyadicTime n (κ n + 1) := h2 n
      have h5 := hd n
      simp only
      linarith
  have hu : Tendsto (fun n ↦ dyadicTime n (κ n + 1)) atTop (𝓝 r) := by
    rw [tendsto_subtype_rng]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ (r : ℝ)) (h := fun n : ℕ ↦ (r : ℝ) + (2 ^ n)⁻¹) tendsto_const_nhds ?_
      (fun n ↦ h2 n) fun n ↦ ?_
    · simpa using tendsto_two_pow_inv.const_add (r : ℝ)
    · have h4 : (dyadicTime n (κ n) : ℝ) < r := h1 n
      have h5 := hd n
      simp only
      linarith
  have hz : Tendsto (fun n ↦ dyadicIncrement Y n (κ n)) atTop (𝓝 0) := by
    simpa [dyadicIncrement] using (hY.tendsto.comp hu).sub (hY.tendsto.comp hl)
  have hz1 : Tendsto (fun n ↦ g (dyadicIncrement Y n (κ n) + b) - g (dyadicIncrement Y n (κ n))) atTop (𝓝 (g b)) := by
    have h4 := ((hg.tendsto _).comp (hz.add_const b)).sub ((hg.tendsto _).comp hz)
    simpa [hg0] using h4
  refine (h.add hz1).congr fun n ↦ ?_
  have h5 (j : ℕ) : g (dyadicIncrement (fun t ↦ Y t + b * unitJump r t) n j) = g (dyadicIncrement Y n j) +
      if j = κ n then g (dyadicIncrement Y n (κ n) + b) - g (dyadicIncrement Y n (κ n)) else 0 := by
    rw [dyadicIncrement_add, dyadicIncrement_const_mul, h3 n j]
    split_ifs with h6
    · subst h6; rw [mul_one]; ring
    · simp
  simp only [h5]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ (κ n), ite_eq_left (hκ n)]

private lemma continuousAt_unitJump {r t : I} (h : r ≠ t) : ContinuousAt (unitJump r) t := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [Ioi_mem_nhds h] with s hs
    rw [unitJump_of_le h.le, unitJump_of_le (le_of_lt hs)]
  · filter_upwards [Iio_mem_nhds h] with s hs
    rw [unitJump_of_lt h, unitJump_of_lt hs]

private lemma centeredJumpSum_eq (b : ℕ → ℝ) (r : ℕ → I) (m : ℕ) (t : I) :
    centeredJumpSum b r m t = ∑ i ∈ Finset.range m, b i * unitJump (r i) t - (∑ i ∈ Finset.range m, b i) * t := by
  simp only [centeredJumpSum, unitJump, smul_eq_mul]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A drift does not change the quadratic variation. -/
private lemma tendsto_sum_sq_affine {B : I → ℝ}
    (hQ : Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement B n j ^ 2) atTop (𝓝 1)) (c s : ℝ) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement (fun t : I ↦ c * (t : ℝ) + s * B t) n j ^ 2) atTop
      (𝓝 (s ^ 2)) := by
  have h1 : Tendsto (fun n : ℕ ↦ (c ^ 2 + 2 * c * s * (B 1 - B 0)) * ((2 : ℝ) ^ n)⁻¹ +
      s ^ 2 * ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement B n j ^ 2) atTop (𝓝 (s ^ 2)) := by
    simpa using (tendsto_two_pow_inv.const_mul (c ^ 2 + 2 * c * s * (B 1 - B 0))).add (hQ.const_mul (s ^ 2))
  refine h1.congr fun n ↦ ?_
  have h2 : ∀ j ∈ Finset.range (2 ^ n), dyadicIncrement (fun t : I ↦ c * (t : ℝ) + s * B t) n j ^ 2 =
      (c * (2 ^ n)⁻¹) ^ 2 + 2 * c * s * (2 ^ n)⁻¹ * dyadicIncrement B n j + s ^ 2 * dyadicIncrement B n j ^ 2 := by
    intro j hj
    rw [dyadicIncrement_add, dyadicIncrement_const_mul, dyadicIncrement_const_mul, dyadicIncrement_coe hj]
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_dyadicIncrement, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- For finitely many jumps, the sums over the dyadic increments converge for every path of a
continuous function `B` with quadratic variation `1`. -/
private lemma tendsto_sum_finite {B : I → ℝ} (hB : Continuous B)
    (hQ : Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement B n j ^ 2) atTop (𝓝 1)) {r : ℕ → I}
    (hr : Function.Injective r) (hr0 : ∀ i, 0 < r i) {f : ℝ → ℝ} (hf : Continuous f) (a s : ℝ) (b : ℕ → ℝ) (m : ℕ) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement (fun t ↦ a * t + s * B t + centeredJumpSum b r m t) n j ^ 2 *
      f (dyadicIncrement (fun t ↦ a * t + s * B t + centeredJumpSum b r m t) n j)) atTop
        (𝓝 (s ^ 2 * f 0 + ∑ i ∈ Finset.range m, b i ^ 2 * f (b i))) := by
  set c : ℝ := a - ∑ i ∈ Finset.range m, b i with hc
  have hZ : Continuous fun t : I ↦ c * (t : ℝ) + s * B t := by fun_prop
  have hZQ := tendsto_sum_sq_affine hQ c s
  have key (k : ℕ) : Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), (fun x ↦ x ^ 2 * f x)
      (dyadicIncrement (fun t : I ↦ c * (t : ℝ) + s * B t + ∑ i ∈ Finset.range k, b i * unitJump (r i) t) n j)) atTop
        (𝓝 (s ^ 2 * f 0 + ∑ i ∈ Finset.range k, b i ^ 2 * f (b i))) := by
    induction k with
    | zero => simpa using tendsto_sum_sq_mul_of_continuous hZ hZQ hf
    | succ k ih =>
      have hcont : ContinuousAt (fun t : I ↦ c * (t : ℝ) + s * B t + ∑ i ∈ Finset.range k, b i * unitJump (r i) t) (r k) := by
        refine hZ.continuousAt.add (tendsto_finsetSum _ fun i hi ↦ ?_)
        exact (continuousAt_unitJump fun h ↦ (Finset.mem_range.1 hi).ne (hr h)).const_mul _
      have h1 := tendsto_sum_add_jump (hr0 k) hcont (g := fun x ↦ x ^ 2 * f x) (by fun_prop) (by simp) ih (b k)
      simp only [Finset.sum_range_succ, ← add_assoc]
      exact h1
  have hfun : (fun t : I ↦ a * (t : ℝ) + s * B t + centeredJumpSum b r m t) =
      fun t : I ↦ c * (t : ℝ) + s * B t + ∑ i ∈ Finset.range m, b i * unitJump (r i) t := by
    funext t
    rw [centeredJumpSum_eq, hc]
    ring
  rw [hfun]
  exact key m

end FiniteJumps

/-! ### All the jumps -/

section AllJumps

private lemma abs_sum_sq_mul_sub_le {ι : Type*} (S : Finset ι) (u v : ι → ℝ) {f : ℝ → ℝ} {C η δ K : ℝ} (hδ : 0 < δ) (hC : ∀ x, |f x| ≤ C)
    (hf : ∀ x y, |x - y| ≤ δ → |f x - f y| ≤ η) (huv : ∑ j ∈ S, (u j - v j) ^ 2 ≤ δ ^ 2) (hv : ∑ j ∈ S, v j ^ 2 ≤ K) :
    |∑ j ∈ S, u j ^ 2 * f (u j) - ∑ j ∈ S, v j ^ 2 * f (v j)| ≤ C * (δ ^ 2 + δ + δ * K) + η * K := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hf 0 0 (by simpa using hδ.le))
  have h1 : ∀ j ∈ S, |u j ^ 2 * f (u j) - v j ^ 2 * f (v j)| ≤
      C * ((u j - v j) ^ 2 + δ⁻¹ * (u j - v j) ^ 2 + δ * v j ^ 2) + η * v j ^ 2 := by
    intro j hj
    have h2 : |u j - v j| ≤ δ := abs_le_of_sq_le_sq
      ((Finset.single_le_sum (f := fun j ↦ (u j - v j) ^ 2) (fun _ _ ↦ sq_nonneg _) hj).trans huv) hδ.le
    have h3 : |u j ^ 2 - v j ^ 2| ≤ (u j - v j) ^ 2 + δ⁻¹ * (u j - v j) ^ 2 + δ * v j ^ 2 := by
      have h4 : 2 * (u j - v j) * v j ≤ δ⁻¹ * (u j - v j) ^ 2 + δ * v j ^ 2 := by
        have h5 : 0 ≤ δ⁻¹ * ((u j - v j) - δ * v j) ^ 2 := by positivity
        have h6 : δ⁻¹ * ((u j - v j) - δ * v j) ^ 2 = δ⁻¹ * (u j - v j) ^ 2 + δ * v j ^ 2 - 2 * (u j - v j) * v j := by
          field_simp; ring
        linarith
      have h4' : -(2 * (u j - v j) * v j) ≤ δ⁻¹ * (u j - v j) ^ 2 + δ * v j ^ 2 := by
        have h5 : 0 ≤ δ⁻¹ * ((u j - v j) + δ * v j) ^ 2 := by positivity
        have h6 : δ⁻¹ * ((u j - v j) + δ * v j) ^ 2 = δ⁻¹ * (u j - v j) ^ 2 + δ * v j ^ 2 + 2 * (u j - v j) * v j := by
          field_simp; ring
        linarith
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (u j - v j)]
    have h7 : u j ^ 2 * f (u j) - v j ^ 2 * f (v j) = (u j ^ 2 - v j ^ 2) * f (u j) + v j ^ 2 * (f (u j) - f (v j)) := by ring
    rw [h7]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm C]
      exact mul_le_mul h3 (hC _) (abs_nonneg _) ((abs_nonneg _).trans h3)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm η]
      exact mul_le_mul_of_nonneg_left (hf _ _ h2) (sq_nonneg _)
  rw [← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h1)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have h8 : δ⁻¹ * ∑ j ∈ S, (u j - v j) ^ 2 ≤ δ := by
    calc δ⁻¹ * ∑ j ∈ S, (u j - v j) ^ 2 ≤ δ⁻¹ * δ ^ 2 := by gcongr
      _ = δ := by field_simp
  gcongr

/-- The set of the sequences `b` of jumps and `r` of times for which the jumps of large index have
small dyadic square sums, uniformly in the order `n` of the dyadic intervals. -/
private def smallTailSet : Set ((ℕ → ℝ) × (ℕ → I)) :=
  {p | ∀ k m₀ : ℕ, ∃ m ≥ m₀, ∀ n M₀ : ℕ, ∃ M ≥ M₀, ∑ j ∈ Finset.range (2 ^ n),
    dyadicIncrement (fun t ↦ centeredJumpSum p.1 p.2 M t - centeredJumpSum p.1 p.2 m t) n j ^ 2 ≤ 1 / ((k : ℝ) + 1)}

/-- The convergence of the sums over the dyadic increments, for one path. -/
private lemma tendsto_sum_of_mem_smallTailSet {B x : I → ℝ} (hB : Continuous B)
    (hQ : Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement B n j ^ 2) atTop (𝓝 1)) {r : ℕ → I}
    (hr : Function.Injective r) (hr0 : ∀ i, 0 < r i) {a s : ℝ} {b : ℕ → ℝ} (hb : Summable fun i ↦ b i ^ 2) (hbr : (b, r) ∈ smallTailSet)
    (hx : ∀ t, Tendsto (fun M ↦ a * t + s * B t + centeredJumpSum b r M t) atTop (𝓝 (x t))) {f : ℝ → ℝ} (hf : UniformContinuous f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement x n j ^ 2 * f (dyadicIncrement x n j)) atTop
      (𝓝 (s ^ 2 * f 0 + ∑' i, b i ^ 2 * f (b i))) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set L : ℝ := s ^ 2 + ∑' i, b i ^ 2 with hL
  have hL0 : 0 ≤ L := add_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hbf : Summable fun i ↦ b i ^ 2 * f (b i) := by
    refine Summable.of_norm_bounded (hb.mul_right C) fun i ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hC _) (sq_nonneg _)
  rw [Metric.tendsto_atTop']
  intro ε hε
  -- the constants
  have hη : 0 < ε / (6 * (L + 1)) := by positivity
  obtain ⟨δ₁, hδ₁, hfδ⟩ := Metric.uniformContinuous_iff.1 hf _ hη
  set δ : ℝ := min (δ₁ / 2) (min 1 (ε / (6 * (C + 1) * (L + 3)))) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ ε / (6 * (C + 1) * (L + 3)) := (min_le_right _ _).trans (min_le_right _ _)
  have hfδ' : ∀ y z, |y - z| ≤ δ → |f y - f z| ≤ ε / (6 * (L + 1)) := fun y z h ↦ by
    have h1 := hfδ (a := y) (b := z) (by rw [Real.dist_eq]; exact h.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁)))
    rw [Real.dist_eq] at h1
    exact h1.le
  have herr : C * (δ ^ 2 + δ + δ * (L + 1)) + ε / (6 * (L + 1)) * (L + 1) ≤ ε / 3 := by
    have h1 : ε / (6 * (L + 1)) * (L + 1) = ε / 6 := by field_simp
    have h2 : C * (δ ^ 2 + δ + δ * (L + 1)) ≤ (C + 1) * (δ * (L + 3)) := by
      have h3 : δ ^ 2 + δ + δ * (L + 1) ≤ δ * (L + 3) := by nlinarith
      exact mul_le_mul (by linarith) h3 (by positivity) (by positivity)
    have h4 : (C + 1) * (δ * (L + 3)) ≤ ε / 6 := by
      calc (C + 1) * (δ * (L + 3)) ≤ (C + 1) * (ε / (6 * (C + 1) * (L + 3)) * (L + 3)) := by gcongr
        _ = ε / 6 := by field_simp
    linarith
  -- the number of jumps
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < δ ^ 2 by positivity)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hbf.hasSum.tendsto_sum_nat (ε / 3) (by positivity))
  obtain ⟨m, hm, hmt⟩ := hbr k m₀
  set y : I → ℝ := fun t ↦ a * t + s * B t + centeredJumpSum b r m t with hy
  have hxy (n : ℕ) : ∑ j ∈ Finset.range (2 ^ n), (dyadicIncrement x n j - dyadicIncrement y n j) ^ 2 ≤ δ ^ 2 := by
    refine le_trans ?_ hk.le
    have h1 : Tendsto (fun M ↦ ∑ j ∈ Finset.range (2 ^ n),
        dyadicIncrement (fun t ↦ centeredJumpSum b r M t - centeredJumpSum b r m t) n j ^ 2) atTop
          (𝓝 (∑ j ∈ Finset.range (2 ^ n), (dyadicIncrement x n j - dyadicIncrement y n j) ^ 2)) := by
      refine tendsto_finsetSum _ fun j _ ↦ Tendsto.pow ?_ 2
      rw [← dyadicIncrement_sub]
      refine tendsto_dyadicIncrement (fun t ↦ ?_) n j
      refine ((hx t).sub_const (y t)).congr fun M ↦ ?_
      simp only [hy]
      ring
    exact le_of_tendsto_of_frequently h1 (frequently_atTop.2 fun M₀ ↦ hmt n M₀)
  -- the finite sum of jumps
  have h1 := tendsto_sum_finite hB hQ hr hr0 hf.continuous a s b m
  have h2 := tendsto_sum_finite hB hQ hr hr0 (f := fun _ ↦ 1) continuous_const a s b m
  simp only [mul_one] at h2
  have h3 : s ^ 2 + ∑ i ∈ Finset.range m, b i ^ 2 < L + 1 := by
    have h4 := hb.sum_le_tsum (Finset.range m) fun i _ ↦ sq_nonneg (b i)
    linarith
  have hev : ∀ᶠ n in atTop, dist (∑ j ∈ Finset.range (2 ^ n), dyadicIncrement x n j ^ 2 * f (dyadicIncrement x n j))
      (s ^ 2 * f 0 + ∑' i, b i ^ 2 * f (b i)) < ε := by
    filter_upwards [Metric.tendsto_nhds.1 h1 (ε / 3) (by positivity), h2.eventually (gt_mem_nhds h3)] with n h5 h6
    have h7 := abs_sum_sq_mul_sub_le (Finset.range (2 ^ n)) (dyadicIncrement x n) (dyadicIncrement y n) hδ hC hfδ' (hxy n) h6.le
    have h8 := hm₀ m hm
    rw [Real.dist_eq, abs_lt] at h5 h8 ⊢
    have h9 := abs_le.1 (h7.trans herr)
    constructor <;> linarith [h9.1, h9.2, h5.1, h5.2, h8.1, h8.2]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact ⟨N, fun n hn ↦ hN n hn.le⟩

end AllJumps

/-! ### The quadratic variation of a Brownian bridge along the dyadic times -/

section Bridge

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

private lemma ae_tendsto_zero_of_lintegral_sq_le {f : ℕ → Ω → ℝ} (hf : ∀ n, AEMeasurable (f n) P) {C : ℝ}
    (h : ∀ n, ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (C * (2 ^ n)⁻¹)) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 0) := by
  have hm (n : ℕ) : AEMeasurable (fun ω ↦ ‖f n ω‖ₑ ^ 2) P := (hf n).enorm.pow_const 2
  have hs : Summable fun n : ℕ ↦ C * ((2 : ℝ) ^ n)⁻¹ := by
    simpa only [one_div, inv_pow] using summable_geometric_two.mul_left C
  have h1 : ∫⁻ ω, ∑' n, ‖f n ω‖ₑ ^ 2 ∂P ≠ ∞ := by
    rw [lintegral_tsum hm]
    exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum h)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) h1] with ω hω
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h3 : Tendsto (fun n ↦ f n ω ^ 2) atTop (𝓝 0) := by
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    rw [ENNReal.toReal_zero] at h4
    refine h4.congr fun n ↦ ?_
    simp
  have h5 := h3.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h5
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h5

private lemma integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x, (x ^ 2) ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) ^ 2 * ∫ x, (x ^ 2) ^ 2 ∂(gaussianReal 0 1) := by
  have h1 : (gaussianReal 0 1).map (√(v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  rw [← h1, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [mul_pow, Real.sq_sqrt v.coe_nonneg]

private lemma ae_tendsto_sum_sq_brownian [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement (fun t ↦ W (unitInterval.toNNReal t) ω) n j ^ 2)
      atTop (𝓝 1) := by
  set K : ℝ := ∫ x, (x ^ 2) ^ 2 ∂(gaussianReal 0 1) with hK
  let D (n j : ℕ) (ω : Ω) : ℝ := dyadicIncrement (fun t ↦ W (unitInterval.toNNReal t) ω) n j
  have hlaw (n : ℕ) {j : ℕ} (hj : j ∈ Finset.range (2 ^ n)) : HasLaw (D n j) (gaussianReal 0 (2 ^ n)⁻¹) P := by
    have h1 := hW.hasLaw_sub (unitInterval.toNNReal (dyadicTime n (j + 1))) (unitInterval.toNNReal (dyadicTime n j))
    have h2 : nndist (unitInterval.toNNReal (dyadicTime n (j + 1))).1 (unitInterval.toNNReal (dyadicTime n j)).1 = (2 ^ n)⁻¹ := by
      refine NNReal.eq ?_
      rw [coe_nndist, Real.dist_eq]
      change |(dyadicTime n (j + 1) : ℝ) - dyadicTime n j| = _
      rw [coe_dyadicTime_succ_sub hj, abs_of_pos (by positivity)]
      simp
    rw [h2] at h1
    exact h1
  have hind (n : ℕ) : iIndepFun (D n) P :=
    hW.hasIndepIncrements.nat (t := fun j ↦ unitInterval.toNNReal (dyadicTime n j)) fun i j h ↦ dyadicTime_mono n h
  have hL4 (n : ℕ) {j : ℕ} (hj : j ∈ Finset.range (2 ^ n)) : MemLp (fun ω ↦ D n j ω ^ 2) 2 P := by
    have h1 : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 (2 ^ n)⁻¹) := by
      have h2 := (memLp_id_gaussianReal' (μ := 0) (v := (2 ^ n)⁻¹) 4 (by norm_num))
      have h3 := h2.norm_rpow_div (2 : ℝ≥0∞)
      have h4 : (4 : ℝ≥0∞) / 2 = 2 := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]; exact ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
      rw [h4] at h3
      refine h3.congr_norm (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
      simp
    exact (hlaw n hj).memLp_comp h1
  have hmean (n : ℕ) {j : ℕ} (hj : j ∈ Finset.range (2 ^ n)) : ∫ ω, D n j ω ^ 2 ∂P = (2 ^ n)⁻¹ := by
    have h1 := (hlaw n hj).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    have h2 := variance_id_gaussianReal (μ := 0) (v := (2 ^ n)⁻¹)
    rw [variance_eq_integral (by fun_prop)] at h2
    simp only [id, integral_id_gaussianReal, sub_zero] at h2
    simp only [Function.comp_def] at h1
    rw [h1, h2]
    simp
  have hvar (n : ℕ) {j : ℕ} (hj : j ∈ Finset.range (2 ^ n)) : Var[fun ω ↦ D n j ω ^ 2; P] ≤ ((2 : ℝ) ^ n)⁻¹ ^ 2 * K := by
    refine (variance_le_expectation_sq (hL4 n hj).aestronglyMeasurable).trans (le_of_eq ?_)
    have h1 := (hlaw n hj).integral_comp (f := fun x : ℝ ↦ (x ^ 2) ^ 2) (by fun_prop)
    simp only [Function.comp_def] at h1
    simp only [Pi.pow_apply]
    rw [h1, integral_pow_four_gaussianReal]
    simp [hK]
  have hQ2 (n : ℕ) : MemLp (∑ j ∈ Finset.range (2 ^ n), fun ω ↦ D n j ω ^ 2) 2 P := memLp_finsetSum' _ fun j hj ↦ hL4 n hj
  have hQm (n : ℕ) : ∫ ω, (∑ j ∈ Finset.range (2 ^ n), fun ω ↦ D n j ω ^ 2) ω ∂P = 1 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun j hj ↦ (hL4 n hj).integrable (by norm_num), Finset.sum_congr rfl fun j hj ↦ hmean n hj]
    simp
  have h1 := ae_tendsto_zero_of_lintegral_sq_le (P := P) (f := fun n ω ↦ (∑ j ∈ Finset.range (2 ^ n), fun ω ↦ D n j ω ^ 2) ω - 1)
    (C := K) (fun n ↦ (hQ2 n).aemeasurable.sub_const 1) fun n ↦ by
      have h2 := (hQ2 n).ofReal_variance_eq
      rw [evariance, hQm n] at h2
      rw [← h2]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [IndepFun.variance_sum (fun j hj ↦ hL4 n hj) fun i _ j _ hij ↦
        ((hind n).indepFun hij).comp (φ := fun x ↦ x ^ 2) (ψ := fun x ↦ x ^ 2) (by fun_prop) (by fun_prop)]
      refine (Finset.sum_le_sum fun j hj ↦ hvar n hj).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      field_simp
  filter_upwards [h1] with ω hω
  simpa [D] using hω.add_const 1

private lemma measurable_dyadicIncrement (n j : ℕ) : Measurable fun x : I → ℝ ↦ dyadicIncrement x n j :=
  (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- A Brownian bridge has almost surely the quadratic variation `1` along the dyadic times: the sums
of the squares of the increments over the intervals of length `2⁻ⁿ` tend to `1`. -/
theorem ae_tendsto_sum_sq_dyadicIncrement_bridge {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement (fun t ↦ B t ω) n j ^ 2) atTop (𝓝 1) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Ω', m', P', W, hP', -, -, -, hi, hl, hh⟩ := exists_brownianMotion
  have hW : IsBrownianReal W P' := by
    refine ⟨hi.isPreBrownianReal_of_hasLaw hl, ?_⟩
    filter_upwards [hh] with ω hω
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    obtain ⟨K, hK⟩ := hω (1 / 8) (by norm_num) (by rw [← NNReal.coe_lt_coe]; norm_num) (Metric.ball t 1) Metric.isBounded_ball
    exact (hK.continuousOn (by norm_num)).continuousAt (Metric.ball_mem_nhds t one_pos)
  have hid := ((Internal.Supplements.isBrownianBridgeReal_iff_identDistrib (P := P) (X := B) hW).1 hB).2
  have hS : MeasurableSet {x : I → ℝ | Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement x n j ^ 2) atTop (𝓝 1)} :=
    measurableSet_tendsto _ fun n ↦ Finset.measurable_sum _ fun j _ ↦ (measurable_dyadicIncrement n j).pow_const 2
  refine hid.symm.ae_snd hS ?_
  filter_upwards [ae_tendsto_sum_sq_brownian hW.toIsPreBrownianReal] with ω hω
  have h1 := tendsto_sum_sq_affine hω (-W 1 ω) 1
  rw [one_pow] at h1
  have h2 : (fun t : I ↦ W (unitInterval.toNNReal t) ω - t * W 1 ω) =
      fun t : I ↦ -W 1 ω * (t : ℝ) + 1 * W (unitInterval.toNNReal t) ω := by
    funext t; ring
  rw [h2]
  exact h1

end Bridge

/-! ### The second moment of the dyadic square sums of the jump series -/

section Moment

/-- Bounded measurable functions. -/
private def IsBddMeas {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C

namespace IsBddMeas

variable {X : Type*} [MeasurableSpace X] {f g : X → ℝ}

private lemma const (c : ℝ) : IsBddMeas fun _ : X ↦ c := ⟨measurable_const, |c|, fun _ ↦ le_rfl⟩

private lemma add (hf : IsBddMeas f) (hg : IsBddMeas g) : IsBddMeas fun x ↦ f x + g x := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.add hg.1, C + D, fun x ↦ (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

private lemma mul (hf : IsBddMeas f) (hg : IsBddMeas g) : IsBddMeas fun x ↦ f x * g x := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.mul hg.1, C * D, fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))⟩

private lemma sub (hf : IsBddMeas f) (hg : IsBddMeas g) : IsBddMeas fun x ↦ f x - g x := by
  have h := hf.add ((const (-1)).mul hg)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

private lemma pow_two (hf : IsBddMeas f) : IsBddMeas fun x ↦ f x ^ 2 := by
  simpa only [sq] using hf.mul hf

private lemma sum {ι : Type*} (s : Finset ι) {F : ι → X → ℝ} (h : ∀ i, IsBddMeas (F i)) : IsBddMeas fun x ↦ ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X := X) 0
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

private lemma integrable (hf : IsBddMeas f) {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → X}
    (hY : Measurable Y) : Integrable (fun ω ↦ f (Y ω)) P := by
  obtain ⟨C, hC⟩ := hf.2
  exact Integrable.of_bound (hf.1.comp hY).aestronglyMeasurable C (Eventually.of_forall fun ω ↦ hC _)

end IsBddMeas

private lemma isBddMeas_unitJump (i : ℕ) (t : I) : IsBddMeas fun r : ℕ → I ↦ unitJump (r i) t := by
  refine ⟨(measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i), 1, fun r ↦ ?_⟩
  beta_reduce
  rcases le_or_gt (r i) t with h | h
  · rw [unitJump_of_le h, abs_one]
  · rw [unitJump_of_lt h, abs_zero]; exact zero_le_one

private noncomputable def jumpIncr (b : ℕ → ℝ) (n M j : ℕ) (r : ℕ → I) : ℝ := dyadicIncrement (centeredJumpSum b r M) n j

private lemma isBddMeas_jumpIncr (b : ℕ → ℝ) (n M j : ℕ) : IsBddMeas (jumpIncr b n M j) := by
  have h (t : I) : IsBddMeas fun r : ℕ → I ↦ centeredJumpSum b r M t := by
    simp only [centeredJumpSum_eq]
    exact (IsBddMeas.sum _ fun i ↦ (IsBddMeas.const _).mul (isBddMeas_unitJump i t)).sub (IsBddMeas.const _)
  exact (h _).sub (h _)

private lemma jumpIncr_congr (b : ℕ → ℝ) (n M j : ℕ) {r r' : ℕ → I} (h : ∀ i < M, r i = r' i) :
    jumpIncr b n M j r = jumpIncr b n M j r' := by
  have h1 : centeredJumpSum b r M = centeredJumpSum b r' M := by
    funext t
    exact Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.1 hi)]
  rw [jumpIncr, h1, jumpIncr]

private lemma jumpIncr_succ (b : ℕ → ℝ) {n : ℕ} (M : ℕ) {j : ℕ} (hj : j ∈ Finset.range (2 ^ n)) (r : ℕ → I) :
    jumpIncr b n (M + 1) j r = jumpIncr b n M j r + b M * (dyadicIncrement (unitJump (r M)) n j - (2 ^ n)⁻¹) := by
  have h1 : centeredJumpSum b r (M + 1) = fun t ↦ centeredJumpSum b r M t + b M * (unitJump (r M) t - t) := by
    funext t
    simp only [centeredJumpSum_eq, Finset.sum_range_succ]
    ring
  rw [jumpIncr, h1, dyadicIncrement_add, dyadicIncrement_const_mul, dyadicIncrement_sub, dyadicIncrement_coe hj, jumpIncr]

private lemma sum_jumpIncr (b : ℕ → ℝ) (n M : ℕ) {r : ℕ → I} (hr : ∀ i, 0 < r i) :
    ∑ j ∈ Finset.range (2 ^ n), jumpIncr b n M j r = 0 := by
  simp only [jumpIncr]
  rw [sum_dyadicIncrement, centeredJumpSum_eq, centeredJumpSum_eq]
  simp only [unitJump_of_le (unitInterval.le_one' : r _ ≤ 1), unitJump_of_lt (hr _)]
  simp

/-- The centered dyadic square sum of the first `M` terms of the jump series. -/
private noncomputable def squareErr (b : ℕ → ℝ) (n M : ℕ) (r : ℕ → I) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), jumpIncr b n M j r ^ 2 - (1 - (2 ^ n)⁻¹) * ∑ i ∈ Finset.range M, b i ^ 2

private lemma isBddMeas_squareErr (b : ℕ → ℝ) (n M : ℕ) : IsBddMeas (squareErr b n M) :=
  (IsBddMeas.sum _ fun j ↦ (isBddMeas_jumpIncr b n M j).pow_two).sub (IsBddMeas.const _)

private lemma squareErr_congr (b : ℕ → ℝ) (n M : ℕ) {r r' : ℕ → I} (h : ∀ i < M, r i = r' i) :
    squareErr b n M r = squareErr b n M r' := by
  simp only [squareErr, jumpIncr_congr b n M _ h]

private lemma sum_mul_cell {n κ : ℕ} (hκ : κ ∈ Finset.range (2 ^ n)) {x : I → ℝ}
    (h : ∀ j, dyadicIncrement x n j = if j = κ then 1 else 0) (u : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2 ^ n), u j * dyadicIncrement x n j = u κ := by
  simp only [h, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' _ κ, ite_eq_left hκ]

private lemma squareErr_succ (b : ℕ → ℝ) (n M : ℕ) {r : ℕ → I} (hr : ∀ i, 0 < r i) :
    squareErr b n (M + 1) r = squareErr b n M r +
      2 * b M * ∑ j ∈ Finset.range (2 ^ n), jumpIncr b n M j r * dyadicIncrement (unitJump (r M)) n j := by
  obtain ⟨κ, hκ, -, -, h⟩ := exists_cell n (hr M)
  have h1 : ∀ j ∈ Finset.range (2 ^ n), jumpIncr b n (M + 1) j r ^ 2 = jumpIncr b n M j r ^ 2 +
      2 * b M * (jumpIncr b n M j r * dyadicIncrement (unitJump (r M)) n j) - 2 * b M * (2 ^ n)⁻¹ * jumpIncr b n M j r +
        (b M ^ 2 * (1 - 2 * (2 ^ n)⁻¹) * (1 * dyadicIncrement (unitJump (r M)) n j) + b M ^ 2 * ((2 ^ n)⁻¹) ^ 2) := by
    intro j hj
    have h2 : dyadicIncrement (unitJump (r M)) n j ^ 2 = dyadicIncrement (unitJump (r M)) n j := by
      rw [h j]; split_ifs <;> norm_num
    rw [jumpIncr_succ b M hj]
    linear_combination b M ^ 2 * h2
  rw [squareErr, squareErr, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_jumpIncr b n M hr, sum_mul_cell hκ h fun _ ↦ 1,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_succ]
  push_cast
  field_simp
  ring

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {τ : ℕ → Ω → I}

private lemma ae_forall_time_pos (hτ : IsUniformFamily τ P) : ∀ᵐ ω ∂P, ∀ j, 0 < τ j ω := by
  filter_upwards [ae_forall_ne_of_isUniformFamily hτ 0] with ω hω j
  exact lt_of_le_of_ne unitInterval.nonneg' (hω j).symm

variable [IsProbabilityMeasure P]

private lemma integral_cell (hτ : IsUniformFamily τ P) (M : ℕ) {n j : ℕ} (hj : j ∈ Finset.range (2 ^ n)) :
    ∫ ω, dyadicIncrement (unitJump (τ M ω)) n j ∂P = (2 ^ n)⁻¹ := by
  have h1 (t : I) : ∫ ω, unitJump (τ M ω) t ∂P = t := by
    have h2 := (hτ.hasLaw M).integral_comp (f := fun u : I ↦ unitJump u t)
      (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
    simp only [Function.comp_def] at h2
    rw [h2]
    exact integral_indicator_Iic_unitInterval t
  have h3 (t : I) : Integrable (fun ω ↦ unitJump (τ M ω) t) P :=
    (isBddMeas_unitJump M t).integrable (Y := fun ω i ↦ τ i ω) (measurable_pi_iff.2 hτ.measurable)
  simp only [dyadicIncrement]
  rw [integral_sub (h3 _) (h3 _), h1, h1, coe_dyadicTime_succ_sub hj]

/-- Functions of the first `M` times are independent of the cell of the next one. -/
private lemma integral_sum_mul_cell (hτ : IsUniformFamily τ P) (n M : ℕ) {G : ℕ → (ℕ → I) → ℝ} (hG : ∀ j, IsBddMeas (G j))
    (hGc : ∀ j r r', (∀ i < M, r i = r' i) → G j r = G j r') :
    ∫ ω, ∑ j ∈ Finset.range (2 ^ n), G j (fun i ↦ τ i ω) * dyadicIncrement (unitJump (τ M ω)) n j ∂P =
      (2 ^ n)⁻¹ * ∫ ω, ∑ j ∈ Finset.range (2 ^ n), G j (fun i ↦ τ i ω) ∂P := by
  classical
  have hτm : Measurable fun ω i ↦ τ i ω := measurable_pi_iff.2 hτ.measurable
  have hcell (j : ℕ) : IsBddMeas fun r : ℕ → I ↦ dyadicIncrement (unitJump (r M)) n j :=
    (isBddMeas_unitJump M _).sub (isBddMeas_unitJump M _)
  rw [integral_finsetSum _ fun j _ ↦ ((hG j).mul (hcell j)).integrable hτm,
    integral_finsetSum _ fun j _ ↦ (hG j).integrable hτm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  let e : (Finset.range M → I) → ℕ → I := fun y i ↦ if h : i ∈ Finset.range M then y ⟨i, h⟩ else 0
  have he : Measurable e := measurable_pi_iff.2 fun i ↦ by
    by_cases h : i ∈ Finset.range M
    · simp only [e, dite_eq_left h]; exact measurable_pi_apply _
    · simp only [e, dite_eq_right h]; exact measurable_const
  have hGe (ω : Ω) : G j (fun i ↦ τ i ω) = G j (e fun i ↦ τ i ω) :=
    hGc j _ _ fun i hi ↦ by simp [e, hi]
  have hind : IndepFun (fun ω (i : Finset.range M) ↦ τ i ω) (fun ω (i : ({M} : Finset ℕ)) ↦ τ i ω) P :=
    hτ.iIndepFun.indepFun_finset _ _ (by simp) hτ.measurable
  have hψ : Measurable fun y : ({M} : Finset ℕ) → I ↦ dyadicIncrement (unitJump (y ⟨M, Finset.mem_singleton_self M⟩)) n j := by
    have h1 (t : I) : Measurable fun y : ({M} : Finset ℕ) → I ↦ unitJump (y ⟨M, Finset.mem_singleton_self M⟩) t :=
      (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply _)
    exact (h1 _).sub (h1 _)
  have hind2 := hind.comp (φ := fun y ↦ G j (e y)) ((hG j).1.comp he) hψ
  have h2 := hind2.integral_fun_mul_eq_mul_integral
    (((hG j).1.comp he).comp (measurable_pi_iff.2 fun i ↦ hτ.measurable _)).aestronglyMeasurable
    ((hcell j).1.comp hτm).aestronglyMeasurable
  simp only [Function.comp_def] at h2
  simp only [hGe]
  rw [h2, integral_cell hτ M hj, mul_comm]

/-- The square sum of the jump series over the dyadic increments has the variance `O(2⁻ⁿ)`,
uniformly in the number of terms. -/
private lemma integral_squareErr (hτ : IsUniformFamily τ P) (b : ℕ → ℝ) (n M : ℕ) :
    ∫ ω, squareErr b n M (fun i ↦ τ i ω) ∂P = 0 ∧
      ∫ ω, squareErr b n M (fun i ↦ τ i ω) ^ 2 ∂P ≤ 2 * (2 ^ n)⁻¹ * (∑ i ∈ Finset.range M, b i ^ 2) ^ 2 := by
  have hτm : Measurable fun ω i ↦ τ i ω := measurable_pi_iff.2 hτ.measurable
  induction M with
  | zero => simp [squareErr, jumpIncr, dyadicIncrement, centeredJumpSum]
  | succ M ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set p : ℝ := ∑ i ∈ Finset.range M, b i ^ 2 with hp
    have hp0 : 0 ≤ p := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    set h : ℝ := (2 ^ n)⁻¹ with hh
    have hh0 : 0 < h := by positivity
    let T : (ℕ → I) → ℝ := fun r ↦ ∑ j ∈ Finset.range (2 ^ n), jumpIncr b n M j r * dyadicIncrement (unitJump (r M)) n j
    have hpos := ae_forall_time_pos hτ
    have hTb : IsBddMeas T := IsBddMeas.sum _ fun j ↦
      (isBddMeas_jumpIncr b n M j).mul ((isBddMeas_unitJump M _).sub (isBddMeas_unitJump M _))
    have hWb := isBddMeas_squareErr b n M
    have hT1 : ∫ ω, T (fun i ↦ τ i ω) ∂P = 0 := by
      have h1 := integral_sum_mul_cell hτ n M (isBddMeas_jumpIncr b n M) fun j r r' ↦ jumpIncr_congr b n M j
      refine h1.trans ?_
      rw [integral_eq_zero_of_ae (hpos.mono fun ω hω ↦ sum_jumpIncr b n M hω), mul_zero]
    have hWT : ∫ ω, squareErr b n M (fun i ↦ τ i ω) * T (fun i ↦ τ i ω) ∂P = 0 := by
      have h1 := integral_sum_mul_cell hτ n M (G := fun j r ↦ squareErr b n M r * jumpIncr b n M j r)
        (fun j ↦ hWb.mul (isBddMeas_jumpIncr b n M j)) fun j r r' hr ↦ by
          simp only [jumpIncr_congr b n M j hr, squareErr_congr b n M hr]
      simp only [T, Finset.mul_sum, ← mul_assoc]
      refine h1.trans ?_
      rw [integral_eq_zero_of_ae (hpos.mono fun ω hω ↦ ?_), mul_zero]
      simp only [← Finset.mul_sum, sum_jumpIncr b n M hω, mul_zero, Pi.zero_apply]
    have hT2 : ∫ ω, T (fun i ↦ τ i ω) ^ 2 ∂P ≤ h * p := by
      have h1 := integral_sum_mul_cell hτ n M (G := fun j r ↦ jumpIncr b n M j r ^ 2)
        (fun j ↦ (isBddMeas_jumpIncr b n M j).pow_two) fun j r r' hr ↦ by simp only [jumpIncr_congr b n M j hr]
      have h2 : ∫ ω, T (fun i ↦ τ i ω) ^ 2 ∂P =
          ∫ ω, ∑ j ∈ Finset.range (2 ^ n), jumpIncr b n M j (fun i ↦ τ i ω) ^ 2 * dyadicIncrement (unitJump (τ M ω)) n j ∂P := by
        refine integral_congr_ae (hpos.mono fun ω hω ↦ ?_)
        obtain ⟨κ, hκ, -, -, hc⟩ := exists_cell n (hω M)
        simp only [T]
        rw [sum_mul_cell hκ hc, sum_mul_cell hκ hc]
      have h3 : ∫ ω, ∑ j ∈ Finset.range (2 ^ n), jumpIncr b n M j (fun i ↦ τ i ω) ^ 2 ∂P = (1 - h) * p := by
        have h4 : ∀ ω, ∑ j ∈ Finset.range (2 ^ n), jumpIncr b n M j (fun i ↦ τ i ω) ^ 2 =
            squareErr b n M (fun i ↦ τ i ω) + (1 - h) * p := fun ω ↦ by rw [squareErr]; ring
        simp only [h4]
        rw [integral_add (hWb.integrable hτm) (integrable_const _), ih1, zero_add, integral_const, probReal_univ, one_smul]
      rw [h2, h1, h3]
      have h5 : 0 ≤ h * h * p := by positivity
      nlinarith
    have hstep : ∀ᵐ ω ∂P, squareErr b n (M + 1) (fun i ↦ τ i ω) =
        squareErr b n M (fun i ↦ τ i ω) + 2 * b M * T (fun i ↦ τ i ω) := hpos.mono fun ω hω ↦ squareErr_succ b n M hω
    constructor
    · rw [integral_congr_ae hstep, integral_add (hWb.integrable hτm) (((IsBddMeas.const _).mul hTb).integrable hτm), ih1,
        integral_const_mul, hT1, mul_zero, add_zero]
    · have h1 : ∀ᵐ ω ∂P, squareErr b n (M + 1) (fun i ↦ τ i ω) ^ 2 = squareErr b n M (fun i ↦ τ i ω) ^ 2 +
          (4 * b M * (squareErr b n M (fun i ↦ τ i ω) * T (fun i ↦ τ i ω)) + 4 * b M ^ 2 * T (fun i ↦ τ i ω) ^ 2) :=
        hstep.mono fun ω hω ↦ by simp only [hω]; ring
      rw [integral_congr_ae h1, integral_add (hWb.pow_two.integrable hτm)
        ((((IsBddMeas.const _).mul (hWb.mul hTb)).add ((IsBddMeas.const _).mul hTb.pow_two)).integrable hτm),
        integral_add (((IsBddMeas.const _).mul (hWb.mul hTb)).integrable hτm) (((IsBddMeas.const _).mul hTb.pow_two).integrable hτm),
        integral_const_mul, integral_const_mul, hWT, mul_zero, zero_add, Finset.sum_range_succ]
      have h2 : 4 * b M ^ 2 * ∫ ω, T (fun i ↦ τ i ω) ^ 2 ∂P ≤ 4 * b M ^ 2 * (h * p) := by gcongr
      have h3 : 0 ≤ h * (b M ^ 2) ^ 2 := by positivity
      nlinarith

end Moment

/-! ### The jumps of large index are uniformly small -/

section Tail

private lemma centeredJumpSum_indicator_Ici (b : ℕ → ℝ) (r : ℕ → I) {k M : ℕ} (hkM : k ≤ M) (t : I) :
    centeredJumpSum ((Set.Ici k).indicator b) r M t = centeredJumpSum b r M t - centeredJumpSum b r k t := by
  simp only [centeredJumpSum]
  rw [← Finset.sum_range_add_sum_Ico _ hkM, ← Finset.sum_range_add_sum_Ico (fun j ↦ _ • b j) hkM, add_sub_cancel_left,
    Finset.sum_eq_zero fun j hj ↦ ?_, zero_add]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Set.indicator_of_mem (Set.mem_Ici.2 (Finset.mem_Ico.1 hj).1)]
  · rw [show (Set.Ici k).indicator b j = 0 from Set.indicator_of_notMem (by simpa using hj) _, smul_zero]

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {τ : ℕ → Ω → I}

private lemma ae_mem_smallTailSet [IsProbabilityMeasure P] (hτ : IsUniformFamily τ P) {b : ℕ → ℝ} (hb : Summable fun i ↦ b i ^ 2) :
    ∀ᵐ ω ∂P, (b, fun j ↦ τ j ω) ∈ smallTailSet := by
  have hτm : Measurable fun ω i ↦ τ i ω := measurable_pi_iff.2 hτ.measurable
  let c (k : ℕ) : ℕ → ℝ := (Set.Ici k).indicator b
  let ρ (k : ℕ) : ℝ := ∑' i, c k i ^ 2
  have hcb (k i : ℕ) : c k i ^ 2 ≤ b i ^ 2 := by
    by_cases h : i ∈ Set.Ici k
    · simp only [c, Set.indicator_of_mem h, le_refl]
    · simp only [c, Set.indicator_of_notMem h]
      rw [zero_pow two_ne_zero]
      exact sq_nonneg _
  have hcs (k : ℕ) : Summable fun i ↦ c k i ^ 2 := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (hcb k) hb
  have hρ0 (k : ℕ) : 0 ≤ ρ k := tsum_nonneg fun _ ↦ sq_nonneg _
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have h1 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun k i ↦ c k i ^ 2) (g := fun _ ↦ (0 : ℝ)) hb (fun i ↦ ?_)
      (Eventually.of_forall fun k i ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hcb k i)
    · simpa using h1
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop i] with k hk
      simp only [c]
      rw [Set.indicator_of_notMem (by simpa using hk)]
      norm_num
  let E (k n M : ℕ) (ω : Ω) : ℝ≥0∞ := ‖squareErr (c k) n M (fun i ↦ τ i ω)‖ₑ ^ 2
  have hEm (k n M : ℕ) : Measurable (E k n M) := ((isBddMeas_squareErr (c k) n M).1.comp hτm).enorm.pow_const 2
  have hE (k n M : ℕ) : ∫⁻ ω, E k n M ω ∂P ≤ ENNReal.ofReal (2 * ρ k ^ 2 * (2 ^ n)⁻¹) := by
    have h1 : ∫⁻ ω, E k n M ω ∂P = ENNReal.ofReal (∫ ω, squareErr (c k) n M (fun i ↦ τ i ω) ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal ((isBddMeas_squareErr (c k) n M).pow_two.integrable hτm)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      simp only [E]
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [h1]
    refine ENNReal.ofReal_le_ofReal ((integral_squareErr hτ (c k) n M).2.trans ?_)
    have h2 : ∑ i ∈ Finset.range M, c k i ^ 2 ≤ ρ k := (hcs k).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∑ i ∈ Finset.range M, c k i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc 2 * ((2 : ℝ) ^ n)⁻¹ * (∑ i ∈ Finset.range M, c k i ^ 2) ^ 2 ≤ 2 * (2 ^ n)⁻¹ * ρ k ^ 2 := by gcongr
      _ = 2 * ρ k ^ 2 * (2 ^ n)⁻¹ := by ring
  let G (k : ℕ) (ω : Ω) : ℝ≥0∞ := ∑' n, liminf (fun M ↦ E k n M ω) atTop
  have hLm (k n : ℕ) : Measurable fun ω ↦ liminf (fun M ↦ E k n M ω) atTop := Measurable.liminf fun M ↦ hEm k n M
  have hGm (k : ℕ) : Measurable (G k) := Measurable.tsum fun n ↦ hLm k n
  have hG (k : ℕ) : ∫⁻ ω, G k ω ∂P ≤ ENNReal.ofReal (4 * ρ k ^ 2) := by
    have hs : Summable fun n : ℕ ↦ 2 * ρ k ^ 2 * ((2 : ℝ) ^ n)⁻¹ := by
      simpa only [one_div, inv_pow] using summable_geometric_two.mul_left (2 * ρ k ^ 2)
    have hs2 : ∑' n : ℕ, 2 * ρ k ^ 2 * ((2 : ℝ) ^ n)⁻¹ = 4 * ρ k ^ 2 := by
      have h1 := tsum_geometric_two
      simp only [one_div, inv_pow] at h1
      rw [tsum_mul_left, h1]
      ring
    rw [lintegral_tsum fun n ↦ (hLm k n).aemeasurable, ← hs2, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs]
    refine ENNReal.tsum_le_tsum fun n ↦ (lintegral_liminf_le (hEm k n)).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall fun M ↦ hE k n M)
  have hinf : ∀ᵐ ω ∂P, ∀ k₀, ⨅ k, G (k + k₀) ω = 0 := by
    refine ae_all_iff.2 fun k₀ ↦ ?_
    have h0 : ∫⁻ ω, ⨅ k, G (k + k₀) ω ∂P = 0 := by
      refine le_antisymm (ge_of_tendsto (x := atTop) (f := fun k ↦ ENNReal.ofReal (4 * ρ (k + k₀) ^ 2)) ?_
        (Eventually.of_forall fun k ↦ (lintegral_mono fun ω ↦ iInf_le _ k).trans (hG _))) zero_le
      have h1 := (((hρ.comp (tendsto_add_atTop_nat k₀)).pow 2).const_mul 4)
      simpa using ENNReal.tendsto_ofReal h1
    exact (lintegral_eq_zero_iff (Measurable.iInf fun k ↦ hGm _)).1 h0
  filter_upwards [hinf] with ω hω l k₀
  set δ : ℝ := 1 / ((l : ℝ) + 1) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (hρ.eventually (gt_mem_nhds (half_pos hδ)))
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((δ / 2) ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
  rw [← hω (max k₀ k₁), iInf_lt_iff] at hpos
  obtain ⟨k, hk⟩ := hpos
  set K := k + max k₀ k₁ with hK
  have hK0 : k₀ ≤ K := (le_max_left _ _).trans (Nat.le_add_left _ _)
  have hK1 : k₁ ≤ K := (le_max_right _ _).trans (Nat.le_add_left _ _)
  refine ⟨K, hK0, fun n M₀ ↦ ?_⟩
  have h1 : liminf (fun M ↦ E K n M ω) atTop < ENNReal.ofReal ((δ / 2) ^ 2) := (ENNReal.le_tsum n).trans_lt hk
  obtain ⟨M, hM, hlt⟩ := frequently_atTop.1 (frequently_lt_of_liminf_lt (by isBoundedDefault) h1) (max M₀ K)
  refine ⟨M, (le_max_left _ _).trans hM, ?_⟩
  have h2 : |squareErr (c K) n M fun i ↦ τ i ω| < δ / 2 := by
    simp only [E] at hlt
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt
  have h3 : ∑ i ∈ Finset.range M, c K i ^ 2 ≤ ρ K := (hcs K).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∑ i ∈ Finset.range M, c K i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h5 : (fun t ↦ centeredJumpSum b (fun j ↦ τ j ω) M t - centeredJumpSum b (fun j ↦ τ j ω) K t) =
      centeredJumpSum (c K) (fun j ↦ τ j ω) M := by
    funext t
    exact (centeredJumpSum_indicator_Ici b _ ((le_max_right _ _).trans hM) t).symm
  simp only [h5]
  have h6 : ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement (centeredJumpSum (c K) (fun j ↦ τ j ω) M) n j ^ 2 =
      squareErr (c K) n M (fun i ↦ τ i ω) + (1 - (2 ^ n)⁻¹) * ∑ i ∈ Finset.range M, c K i ^ 2 := by
    simp only [squareErr, jumpIncr]; ring
  have h7 : (0 : ℝ) ≤ (2 ^ n)⁻¹ * ∑ i ∈ Finset.range M, c K i ^ 2 := by positivity
  have h8 := hk₁ K hK1
  have h9 := (abs_lt.1 h2).2
  rw [h6]
  nlinarith

private lemma measurableSet_smallTailSet : MeasurableSet smallTailSet := by
  have h : smallTailSet = ⋂ k : ℕ, ⋂ m₀ : ℕ, ⋃ m, ⋃ (_ : m ≥ m₀), ⋂ n : ℕ, ⋂ M₀ : ℕ, ⋃ M, ⋃ (_ : M ≥ M₀),
      {p : (ℕ → ℝ) × (ℕ → I) | ∑ j ∈ Finset.range (2 ^ n),
        dyadicIncrement (fun t ↦ centeredJumpSum p.1 p.2 M t - centeredJumpSum p.1 p.2 m t) n j ^ 2 ≤ 1 / ((k : ℝ) + 1)} := by
    ext p
    simp only [smallTailSet, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [h]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun m₀ ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun M₀ ↦ MeasurableSet.iUnion fun M ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_le (Finset.measurable_sum _ fun j _ ↦ Measurable.pow_const ?_ 2) measurable_const
  have h1 (t : I) : Measurable fun p : (ℕ → ℝ) × (ℕ → I) ↦ centeredJumpSum p.1 p.2 M t - centeredJumpSum p.1 p.2 m t :=
    (measurable_centeredJumpSum M t).sub (measurable_centeredJumpSum m t)
  exact (h1 _).sub (h1 _)

variable {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ} {X : I → Ω → ℝ}

private lemma ae_mem_smallTailSet_of_system (h : IsBridgeJumpSystem α σ β B τ P) :
    ∀ᵐ ω ∂P, ((fun j ↦ β j ω), fun j ↦ τ j ω) ∈ smallTailSet := by
  have : IsProbabilityMeasure P := (h.isUniformFamily.hasLaw 0).isProbabilityMeasure
  have hβm : Measurable fun ω j ↦ β j ω := measurable_pi_iff.2 h.measurable_jump
  have hτm : Measurable fun ω j ↦ τ j ω := measurable_pi_iff.2 h.isUniformFamily.measurable
  have hind : IndepFun (fun ω j ↦ β j ω) (fun ω j ↦ τ j ω) P :=
    h.indepFun_coefficients.comp (φ := fun c : ℝ × ℝ × (ℕ → ℝ) ↦ c.2.2) (ψ := fun q : (I → ℝ) × (ℕ → I) ↦ q.2)
      measurable_snd.snd measurable_snd
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hβm.aemeasurable hτm.aemeasurable).1 hind
  refine (ae_map_iff (μ := P) (hβm.prodMk hτm).aemeasurable (p := (· ∈ smallTailSet)) measurableSet_smallTailSet).1 ?_
  rw [h1, Measure.ae_prod_iff_ae_ae (p := (· ∈ smallTailSet)) measurableSet_smallTailSet]
  have hsmeas : MeasurableSet {b : ℕ → ℝ | Summable fun j ↦ b j ^ 2} :=
    measurableSet_setOf_summable (fun j ↦ (measurable_pi_apply j).pow_const 2) fun _ _ ↦ sq_nonneg _
  refine ((ae_map_iff hβm.aemeasurable hsmeas).2 h.ae_summable).mono fun b hb ↦ ?_
  exact (ae_map_iff hτm.aemeasurable (measurable_prodMk_left measurableSet_smallTailSet)).2 (ae_mem_smallTailSet h.isUniformFamily hb)

end Tail

/-! ### The jumps of a represented process -/

section Jumps

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {τ : ℕ → Ω → I} {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ}
  {X : I → Ω → ℝ}

private lemma continuousAt_of_tendstoUniformly {F : ℕ → I → ℝ} {f : I → ℝ} (h : TendstoUniformly F f atTop) {t : I}
    (hF : ∀ᶠ n in atTop, ContinuousAt (F n) t) : ContinuousAt f t := by
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu ↦ ⟨Set.univ, univ_mem, ?_⟩
  obtain ⟨n, hn, hc⟩ := ((h u hu).and hF).exists
  exact ⟨F n, hc, fun s _ ↦ hn s⟩

/-- Used for [kallenberg2021], after Theorem 27.10: the jumps of a process `X` with the
representation of formula (11). Almost surely, the times `τ_j` are distinct and in `(0, 1)`, the
path has at the time `τ_j` the left limit `X (τ_j) - β_j`, that is, the jump `β_j`, and the path is
continuous at every time that is none of the `τ_j`. -/
theorem ae_jumps_of_isBridgeJumpRepresentation (h : IsBridgeJumpRepresentation X α σ β B τ P) :
    ∀ᵐ ω ∂P, (Function.Injective fun j ↦ τ j ω) ∧ (∀ j, 0 < τ j ω ∧ τ j ω < 1) ∧
      (∀ j, Tendsto (fun t ↦ X t ω) (𝓝[<] τ j ω) (𝓝 (X (τ j ω) ω - β j ω))) ∧
        ∀ t, (∀ j, τ j ω ≠ t) → ContinuousAt (fun s ↦ X s ω) t := by
  filter_upwards [ae_injective_of_isUniformFamily h.isUniformFamily, ae_forall_time_pos h.isUniformFamily, ae_forall_ne_of_isUniformFamily h.isUniformFamily 1,
    h.isBrownianBridgeReal.cont, h.ae_tendstoUniformly] with ω hinj h0 h1 hB hX
  have hcont (c : ℝ) : Continuous fun t : I ↦ c * (t : ℝ) + σ ω * B t ω := by fun_prop
  have heq (n : ℕ) (t : I) : α ω * t + σ ω * B t ω + centeredJumpSum (fun j ↦ β j ω) (fun j ↦ τ j ω) n t =
      (α ω - ∑ i ∈ Finset.range n, β i ω) * t + σ ω * B t ω + ∑ i ∈ Finset.range n, β i ω * unitJump (τ i ω) t := by
    rw [centeredJumpSum_eq]; ring
  refine ⟨hinj, fun j ↦ ⟨h0 j, lt_of_le_of_ne unitInterval.le_one' (h1 j)⟩, fun j ↦ ?_, fun t ht ↦ ?_⟩
  · have h2 : TendstoUniformly (fun n (t : I) ↦ α ω * t + σ ω * B t ω + centeredJumpSum (fun j ↦ β j ω) (fun j ↦ τ j ω) n t -
        β j ω * unitJump (τ j ω) t) (fun t ↦ X t ω - β j ω * unitJump (τ j ω) t) atTop := by
      rw [Metric.tendstoUniformly_iff] at hX ⊢
      intro ε hε
      filter_upwards [hX ε hε] with n hn t
      rw [dist_sub_right]
      exact hn t
    have h3 : ContinuousAt (fun t ↦ X t ω - β j ω * unitJump (τ j ω) t) (τ j ω) := by
      refine continuousAt_of_tendstoUniformly h2 ?_
      filter_upwards [eventually_gt_atTop j] with n hn
      have h4 : (fun t : I ↦ α ω * t + σ ω * B t ω + centeredJumpSum (fun j ↦ β j ω) (fun j ↦ τ j ω) n t -
          β j ω * unitJump (τ j ω) t) = fun t : I ↦ (α ω - ∑ i ∈ Finset.range n, β i ω) * t + σ ω * B t ω +
            ∑ i ∈ (Finset.range n).erase j, β i ω * unitJump (τ i ω) t := by
        funext t
        rw [heq, ← Finset.add_sum_erase _ (fun i ↦ β i ω * unitJump (τ i ω) t) (Finset.mem_range.2 hn)]
        ring
      rw [h4]
      refine (hcont _).continuousAt.add (tendsto_finsetSum _ fun i hi ↦ ?_)
      exact (continuousAt_unitJump fun h ↦ (Finset.mem_erase.1 hi).1 (hinj h)).const_mul _
    have h5 := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (τ j ω)))
    rw [unitJump_of_le le_rfl, mul_one] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [unitJump_of_lt ht, mul_zero, sub_zero]
  · refine continuousAt_of_tendstoUniformly hX (Eventually.of_forall fun n ↦ ?_)
    rw [show (fun t : I ↦ α ω * t + σ ω * B t ω + centeredJumpSum (fun j ↦ β j ω) (fun j ↦ τ j ω) n t) = _ from funext (heq n)]
    exact (hcont _).continuousAt.add (tendsto_finsetSum _ fun i _ ↦ (continuousAt_unitJump (ht i)).const_mul _)

/-- Step for [kallenberg2021], after Theorem 27.10: let `X` have the representation of formula (11).
Almost surely, for every bounded, uniformly continuous function `f`, the sums `∑ Δ² f(Δ)` over the
dyadic increments `Δ` of the path tend to `σ² f(0) + ∑ β_j² f(β_j)`. -/
theorem ae_tendsto_sum_sq_mul_dyadicIncrement (h : IsBridgeJumpRepresentation X α σ β B τ P) :
    ∀ᵐ ω ∂P, ∀ f : ℝ → ℝ, UniformContinuous f → (∃ C, ∀ y, |f y| ≤ C) →
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement (fun t ↦ X t ω) n j ^ 2 * f (dyadicIncrement (fun t ↦ X t ω) n j)) atTop
        (𝓝 (σ ω ^ 2 * f 0 + ∑' j, β j ω ^ 2 * f (β j ω))) := by
  filter_upwards [ae_injective_of_isUniformFamily h.isUniformFamily, ae_forall_time_pos h.isUniformFamily, h.isBrownianBridgeReal.cont,
    ae_tendsto_sum_sq_dyadicIncrement_bridge h.isBrownianBridgeReal, h.ae_summable, ae_mem_smallTailSet_of_system h.toIsBridgeJumpSystem,
    h.ae_tendstoUniformly] with ω h1 h2 h3 h4 h5 h6 h7 f hf ⟨C, hC⟩
  exact tendsto_sum_of_mem_smallTailSet h3 h4 h1 h2 h5 h6 (fun t ↦ h7.tendsto_at t) hf hC

/-- Step for [kallenberg2021], after Theorem 27.10: let `X` have the representation of formula (11).
The sums of the squares of the dyadic increments of the path tend almost surely to `σ² + ∑ β_j²`. -/
theorem ae_tendsto_sum_sq_dyadicIncrement (h : IsBridgeJumpRepresentation X α σ β B τ P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ j ∈ Finset.range (2 ^ n), dyadicIncrement (fun t ↦ X t ω) n j ^ 2) atTop
      (𝓝 (σ ω ^ 2 + ∑' j, β j ω ^ 2)) := by
  filter_upwards [ae_tendsto_sum_sq_mul_dyadicIncrement h] with ω hω
  simpa using hω (fun _ ↦ 1) uniformContinuous_const ⟨1, fun _ ↦ by simp⟩

end Jumps

/-! ### The measures of the squared increments, and the coefficients as a function of the path -/

section Coefficients

/-- The measure `∑ Δ² δ_Δ` of the increments `Δ` of the path `x` over the dyadic intervals of length
`2⁻ⁿ`. -/
noncomputable def dyadicMeasure (x : I → ℝ) (n : ℕ) : Measure ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), ENNReal.ofReal (dyadicIncrement x n j ^ 2) • Measure.dirac (dyadicIncrement x n j)

/-- The measure `dyadicMeasure x n` is finite. -/
theorem isFiniteMeasure_dyadicMeasure (x : I → ℝ) (n : ℕ) : IsFiniteMeasure (dyadicMeasure x n) := by
  refine ⟨?_⟩
  rw [dyadicMeasure, Measure.finsetSum_apply]
  refine ENNReal.sum_lt_top.2 fun j _ ↦ ?_
  simp

attribute [local instance] isFiniteMeasure_dyadicMeasure

/-- The measure `dyadicMeasure x n` depends measurably on the path `x`, for the product σ-field. -/
theorem measurable_dyadicMeasure (n : ℕ) : Measurable fun x : I → ℝ ↦ dyadicMeasure x n := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [dyadicMeasure, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  exact Finset.measurable_sum _ fun j _ ↦ ((measurable_dyadicIncrement n j).pow_const 2).ennreal_ofReal.mul
    ((measurable_const.indicator hs).comp (measurable_dyadicIncrement n j))

/-- The measure `σ² δ_0 + ∑ β_j² δ_{β_j}` depends measurably on `σ` and on the sequence `β`. -/
theorem measurable_bridgeJumpMeasure : Measurable fun p : ℝ × (ℕ → ℝ) ↦ bridgeJumpMeasure p.1 p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [bridgeJumpMeasure, Measure.add_apply, Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  have h (j : ℕ) : Measurable fun p : ℝ × (ℕ → ℝ) ↦ p.2 j := (measurable_pi_apply j).comp measurable_snd
  exact ((measurable_fst.pow_const 2).ennreal_ofReal.mul_const _).add (Measurable.tsum fun j ↦
    ((h j).pow_const 2).ennreal_ofReal.mul ((measurable_const.indicator hs).comp (h j)))

/-- The measure `σ² δ_0 + ∑ β_j² δ_{β_j}` is finite if `∑ β_j² < ∞`. -/
theorem isFiniteMeasure_bridgeJumpMeasure (s : ℝ) {b : ℕ → ℝ} (hb : Summable fun j ↦ b j ^ 2) :
    IsFiniteMeasure (bridgeJumpMeasure s b) := by
  refine ⟨?_⟩
  simp only [bridgeJumpMeasure, Measure.add_apply, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul, measure_univ,
    mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hb.tsum_ofReal_lt_top⟩

private lemma lintegral_dyadicMeasure (x : I → ℝ) (n : ℕ) {f : ℝ → ℝ≥0} :
    ∫⁻ y, f y ∂(dyadicMeasure x n) =
      ENNReal.ofReal (∑ j ∈ Finset.range (2 ^ n), dyadicIncrement x n j ^ 2 * f (dyadicIncrement x n j)) := by
  rw [dyadicMeasure, lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_coe_nnreal]

private lemma lintegral_bridgeJumpMeasure (s : ℝ) {b : ℕ → ℝ} {f : ℝ → ℝ≥0} (hbf : Summable fun j ↦ b j ^ 2 * (f (b j) : ℝ)) :
    ∫⁻ y, f y ∂(bridgeJumpMeasure s b) = ENNReal.ofReal (s ^ 2 * f 0 + ∑' j, b j ^ 2 * (f (b j) : ℝ)) := by
  have h0 (j : ℕ) : 0 ≤ b j ^ 2 * (f (b j) : ℝ) := by positivity
  rw [bridgeJumpMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, lintegral_sum_measure,
    ENNReal.ofReal_add (by positivity) (tsum_nonneg h0), ENNReal.ofReal_tsum_of_nonneg h0 hbf, smul_eq_mul,
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_coe_nnreal]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- The measure `dyadicMeasure x n`, as a point of the space of the measures that are finite on
bounded sets, with the vague topology. -/
noncomputable def dyadicVagueMeasure (x : I → ℝ) (n : ℕ) : BoundedlyFiniteMeasure ℝ := ⟨dyadicMeasure x n, inferInstance⟩

private lemma measurable_dyadicVagueMeasure (n : ℕ) : Measurable fun x : I → ℝ ↦ dyadicVagueMeasure x n :=
  (measurable_dyadicMeasure n).subtype_mk

open Classical in
/-- The vague limit of the measures `dyadicMeasure x n` as `n → ∞`, if it exists, and `0` otherwise.
-/
noncomputable def dyadicLimitMeasure (x : I → ℝ) : BoundedlyFiniteMeasure ℝ :=
  if h : ∃ ν, Tendsto (dyadicVagueMeasure x) atTop (𝓝 ν) then h.choose else (0 : Measure ℝ).boundedlyFiniteVersion

/-- Used for [kallenberg2021], after Theorem 27.10: the pair `(α, ν)` as a function of the path `x`:
the value `x 1` and the vague limit of the measures `∑ Δ² δ_Δ` of the dyadic increments. It is the
function of `exists_measurable_prodMk_bridgeJumpMeasure_eq`; it does not depend on a universe. -/
noncomputable def pathCoefficients (x : I → ℝ) : ℝ × Measure ℝ := (x 1, (dyadicLimitMeasure x : Measure ℝ))

/-- The function `pathCoefficients` is measurable for the product σ-field on the space of the paths.
-/
theorem measurable_pathCoefficients : Measurable pathCoefficients := by
  classical
  have : PolishSpace (BoundedlyFiniteMeasure ℝ) := polishSpace_boundedlyFiniteMeasure
  have : BorelSpace (BoundedlyFiniteMeasure ℝ) := borelSpace_boundedlyFiniteMeasure
  have hE : MeasurableSet {x : I → ℝ | ∃ ν, Tendsto (dyadicVagueMeasure x) atTop (𝓝 ν)} :=
    measurableSet_exists_tendsto fun n ↦ measurable_dyadicVagueMeasure n
  have hlim : Measurable dyadicLimitMeasure := by
    refine measurable_of_tendsto_metrizable (f := fun n (x : I → ℝ) ↦
      if ∃ ν, Tendsto (dyadicVagueMeasure x) atTop (𝓝 ν) then dyadicVagueMeasure x n else (0 : Measure ℝ).boundedlyFiniteVersion)
      (fun n ↦ Measurable.ite hE (measurable_dyadicVagueMeasure n) measurable_const) (tendsto_pi_nhds.2 fun x ↦ ?_)
    by_cases h : ∃ ν, Tendsto (dyadicVagueMeasure x) atTop (𝓝 ν)
    · simp only [dyadicLimitMeasure, ite_eq_left h, dite_eq_left h]
      exact h.choose_spec
    · simp only [dyadicLimitMeasure, ite_eq_right h, dite_eq_right h]
      exact tendsto_const_nhds
  exact (measurable_pi_apply 1).prodMk (measurable_subtype_coe.comp hlim)

private lemma dyadicLimitMeasure_eq {x : I → ℝ} {ν : BoundedlyFiniteMeasure ℝ} (h : Tendsto (dyadicVagueMeasure x) atTop (𝓝 ν)) :
    dyadicLimitMeasure x = ν := by
  have : PolishSpace (BoundedlyFiniteMeasure ℝ) := polishSpace_boundedlyFiniteMeasure
  have hex : ∃ ν, Tendsto (dyadicVagueMeasure x) atTop (𝓝 ν) := ⟨ν, h⟩
  rw [dyadicLimitMeasure, dite_eq_left hex]
  exact tendsto_nhds_unique hex.choose_spec h

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {τ : ℕ → Ω → I} {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ}
  {X : I → Ω → ℝ}

/-- For measurable coefficients, the random measure `σ² δ_0 + ∑ β_j² δ_{β_j}` is measurable. -/
theorem measurable_bridgeJumpMeasure_comp (hσ : Measurable σ) (hβ : ∀ j, Measurable (β j)) :
    Measurable fun ω ↦ bridgeJumpMeasure (σ ω) fun j ↦ β j ω := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [bridgeJumpMeasure, Measure.add_apply, Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  exact ((hσ.pow_const 2).ennreal_ofReal.mul_const _).add (Measurable.tsum fun j ↦
    ((hβ j).pow_const 2).ennreal_ofReal.mul ((measurable_const.indicator hs).comp (hβ j)))

/-- Step for [kallenberg2021], after Theorem 27.10: a process with the representation of formula
(11) has almost surely the value `α` at the time `1`. -/
theorem ae_eval_one_eq_of_isBridgeJumpRepresentation (h : IsBridgeJumpRepresentation X α σ β B τ P) : ∀ᵐ ω ∂P, X 1 ω = α ω := by
  filter_upwards [h.ae_tendstoUniformly, ae_apply_one_of_isBrownianBridgeReal h.isBrownianBridgeReal] with ω hω h1
  refine tendsto_nhds_unique (hω.tendsto_at 1) (tendsto_const_nhds.congr fun n ↦ ?_)
  rw [centeredJumpSum_eq, h1]
  simp only [unitJump_of_le (unitInterval.le_one' : τ _ ω ≤ 1)]
  simp

/-- Step for [kallenberg2021], after Theorem 27.10: let `X` have the representation of formula (11).
The measures `∑ Δ² δ_Δ` of the dyadic increments of the path converge almost surely to
`ν = σ² δ_0 + ∑ β_j² δ_{β_j}`, for the vague topology. -/
theorem ae_tendsto_dyadicVagueMeasure (h : IsBridgeJumpRepresentation X α σ β B τ P) :
    ∀ᵐ ω ∂P, Tendsto (dyadicVagueMeasure fun t ↦ X t ω) atTop (𝓝 (bridgeJumpMeasure (σ ω) fun j ↦ β j ω).boundedlyFiniteVersion) := by
  filter_upwards [ae_tendsto_sum_sq_mul_dyadicIncrement h, h.ae_summable] with ω hω hs
  have hfin := isFiniteMeasure_bridgeJumpMeasure (σ ω) hs
  refine tendsto_boundedlyFiniteMeasure_iff.2 fun f hf ↦ ?_
  obtain ⟨C, hC⟩ := hf.exists_le
  have hC' : ∀ y, |(f y : ℝ)| ≤ C := fun y ↦ by rw [abs_of_nonneg (f y).coe_nonneg]; exact_mod_cast hC y
  have hsupp : HasCompactSupport fun y ↦ (f y : ℝ) := by
    refine HasCompactSupport.comp_left (g := ((↑) : ℝ≥0 → ℝ)) ?_ NNReal.coe_zero
    exact hf.isBounded_support.isCompact_closure
  have huc : UniformContinuous fun y ↦ (f y : ℝ) :=
    hsupp.uniformContinuous_of_continuous (NNReal.continuous_coe.comp hf.continuous)
  have hbf : Summable fun j ↦ β j ω ^ 2 * (f (β j ω) : ℝ) := by
    refine Summable.of_norm_bounded (hs.mul_right (C : ℝ)) fun j ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hC' _) (sq_nonneg _)
  rw [measurable_boundedlyFiniteVersion_and_coe_eq.2 _ inferInstance, lintegral_bridgeJumpMeasure _ hbf]
  refine (ENNReal.tendsto_ofReal (hω _ huc ⟨C, hC'⟩)).congr fun n ↦ ?_
  exact (lintegral_dyadicMeasure _ n).symm

/-- Step for [kallenberg2021], after Theorem 27.10: for every process `X` with the representation of
formula (11), on a space in any universe, the function `pathCoefficients` of the path is almost
surely the pair `(α, ν)`, where `ν = σ² δ_0 + ∑ β_j² δ_{β_j}`. -/
theorem ae_prodMk_bridgeJumpMeasure_eq_pathCoefficients (h : IsBridgeJumpRepresentation X α σ β B τ P) :
    ∀ᵐ ω ∂P, (α ω, bridgeJumpMeasure (σ ω) fun j ↦ β j ω) = pathCoefficients fun t ↦ X t ω := by
  filter_upwards [ae_tendsto_dyadicVagueMeasure h, ae_eval_one_eq_of_isBridgeJumpRepresentation h, h.ae_summable] with ω h1 h2 h3
  have hfin := isFiniteMeasure_bridgeJumpMeasure (σ ω) h3
  rw [pathCoefficients, dyadicLimitMeasure_eq h1, h2, measurable_boundedlyFiniteVersion_and_coe_eq.2 _ inferInstance]

end Coefficients

universe u

/-- [kallenberg2021], after Theorem 27.10: the process `X` of formula (11) determines almost surely
the pair `(α, ν)`, where `ν = σ² δ_0 + ∑_j β_j² δ_{β_j}`. One measurable function `F` of the path
gives the pair for all the representations. -/
theorem exists_measurable_prodMk_bridgeJumpMeasure_eq :
    ∃ F : (I → ℝ) → ℝ × Measure ℝ, Measurable F ∧
      ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : I → Ω → ℝ) (α σ : Ω → ℝ) (β : ℕ → Ω → ℝ) (B : I → Ω → ℝ)
        (τ : ℕ → Ω → I), IsBridgeJumpRepresentation X α σ β B τ P →
          ∀ᵐ ω ∂P, (α ω, bridgeJumpMeasure (σ ω) fun j ↦ β j ω) = F fun t ↦ X t ω :=
  ⟨pathCoefficients, measurable_pathCoefficients, fun _ _ _ _ _ _ _ _ _ h ↦ ae_prodMk_bridgeJumpMeasure_eq_pathCoefficients h⟩

end Kallenberg.Internal.Exchangeability
