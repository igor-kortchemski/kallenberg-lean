/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Topology.MetricSpace.Holder

/-! # Auxiliary results: the Kolmogorov–Loève–Chentsov theorem (4.23)

Lemmas for the proofs of the statements of [kallenberg2021], Theorem 4.23.

The proof works on the dyadic grids `2⁻ⁿ ℤ^d` of `Fin d → ℝ` (sup metric).

* Deterministic chaining (`DyadicChainBound`): if neighbouring grid points of mesh `2⁻ⁿ` in the cube
  `[-R, R]^d` have images at distance at most `θ ^ n` for all `n ≥ N`, then the images of the lower
  dyadic approximations `⌊2ⁿ t⌋ / 2ⁿ` of every `t` of the cube form a Cauchy sequence, and their
  limits form a Hölder function of order `q` on the cube when `θ = 2 ^ (-q)`.
* Probabilistic estimate: Markov's inequality and the moment bound bound the probability that the
  chaining condition fails at level `n` by a geometric sequence (`measure_badEvent_le`); by
  Borel–Cantelli the condition holds almost surely from some level on
  (`ae_exists_dyadicChainBound`), and the dyadic approximations converge in probability
  (`tendstoInMeasure_dyadicApprox`).
* `exists_version_locally_holder_of_moment` assembles the theorem. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Process

/-! ### Real-number identities -/

/-- `2 ^ (-x)` is smaller than `1` for `x > 0`. -/
theorem two_rpow_neg_lt_one {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ (-x) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.2 hx)

/-- `(2 ^ (-x)) ^ n = (2 ^ n)⁻¹ ^ x`. -/
theorem two_rpow_neg_pow (x : ℝ) (n : ℕ) : ((2 : ℝ) ^ (-x)) ^ n = ((2 : ℝ) ^ n)⁻¹ ^ x := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-x)) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) n,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- The exponent bookkeeping of the grid estimate:
`(2ⁿ)^d (2⁻ⁿ)^(d + b) / (2^(-q n))^a = (2^(q a - b))ⁿ`. -/
theorem two_pow_pow_mul_rpow_div_eq (n d : ℕ) (q a b : ℝ) :
    ((2 : ℝ) ^ n) ^ d * (((2 : ℝ) ^ n)⁻¹ ^ ((d : ℝ) + b) / (((2 : ℝ) ^ (-q)) ^ n) ^ a) =
      ((2 : ℝ) ^ (q * a - b)) ^ n := by
  have hx : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  have e : ((2 : ℝ) ^ n) ^ d = ((2 : ℝ) ^ n)⁻¹ ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg hx.le, Real.rpow_natCast, inv_pow, inv_inv]
  rw [two_rpow_neg_pow, ← Real.rpow_mul hx.le, show q * a - b = -(b - q * a) by ring,
    two_rpow_neg_pow, e, ← Real.rpow_sub hx, ← Real.rpow_add hx]
  congr 1
  ring

/-- A real distance bound gives a Hölder condition. -/
theorem holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-! ### Floors -/

/-- Floors of reals at distance at most `1` differ by at most `1`. -/
theorem abs_floor_sub_floor_le {x y : ℝ} (h : |x - y| ≤ 1) : |⌊x⌋ - ⌊y⌋| ≤ 1 := by
  rw [abs_le] at h ⊢
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  have a1 : (⌊x⌋ : ℝ) < ⌊y⌋ + 2 := by linarith
  have a2 : (⌊y⌋ : ℝ) < ⌊x⌋ + 2 := by linarith
  have b1 : ⌊x⌋ < ⌊y⌋ + 2 := by exact_mod_cast a1
  have b2 : ⌊y⌋ < ⌊x⌋ + 2 := by exact_mod_cast a2
  constructor <;> omega

/-- `⌊2 x⌋` differs from `2 ⌊x⌋` by at most `1`. -/
theorem abs_floor_two_mul_sub_le (x : ℝ) : |⌊2 * x⌋ - 2 * ⌊x⌋| ≤ 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le (2 * x)
  have h4 := Int.lt_floor_add_one (2 * x)
  have a1 : (2 * ⌊x⌋ : ℝ) < ⌊2 * x⌋ + 1 := by linarith
  have a2 : (⌊2 * x⌋ : ℝ) < 2 * ⌊x⌋ + 2 := by linarith
  have b1 : 2 * ⌊x⌋ < ⌊2 * x⌋ + 1 := by exact_mod_cast a1
  have b2 : ⌊2 * x⌋ < 2 * ⌊x⌋ + 2 := by exact_mod_cast a2
  rw [abs_le]
  constructor <;> omega

/-- If `|x| ≤ R` then `|⌊2ⁿ x⌋| ≤ R 2ⁿ`. -/
theorem abs_floor_two_pow_mul_le {n R : ℕ} {x : ℝ} (hx : |x| ≤ R) :
    |⌊2 ^ n * x⌋| ≤ (R : ℤ) * 2 ^ n := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [abs_le]
  constructor
  · rw [Int.le_floor]
    push_cast
    nlinarith
  · have h3 := Int.floor_le (2 ^ n * x)
    have h4 : (⌊2 ^ n * x⌋ : ℝ) ≤ (R : ℝ) * 2 ^ n := by nlinarith
    exact_mod_cast h4

/-! ### Dyadic grids -/

variable {d : ℕ}

/-- The point `k / 2 ^ n` of the dyadic grid of mesh `2⁻ⁿ` in `Fin d → ℝ`. -/
noncomputable def dyadicPoint (n : ℕ) (k : Fin d → ℤ) : Fin d → ℝ := fun i ↦ (k i : ℝ) / 2 ^ n

/-- The lower dyadic approximation of mesh `2⁻ⁿ` of `t`: coordinatewise `⌊2ⁿ t⌋ / 2ⁿ`. -/
noncomputable def dyadicApprox (n : ℕ) (t : Fin d → ℝ) : Fin d → ℝ :=
  dyadicPoint n fun i ↦ ⌊2 ^ n * t i⌋

/-- The integer box `{k | ∀ i, |k i| ≤ M}` as a finset. -/
def intBox (d : ℕ) (M : ℤ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-M) M

theorem mem_intBox {M : ℤ} {k : Fin d → ℤ} : k ∈ intBox d M ↔ ∀ i, |k i| ≤ M := by
  simp only [intBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem card_intBox {M : ℤ} (hM : 0 ≤ M) : ((intBox d M).card : ℝ) = (2 * (M : ℝ) + 1) ^ d := by
  rw [intBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow]
  congr 1
  have h := Int.card_Icc_of_le (a := -M) (b := M) (by omega)
  have h' := congrArg (fun z : ℤ ↦ (z : ℝ)) h
  push_cast at h'
  linarith

/-- The dyadic approximation of mesh `2⁻ⁿ` is within `2⁻ⁿ` (sup metric). -/
theorem dist_dyadicApprox_le (n : ℕ) (t : Fin d → ℝ) : dist (dyadicApprox n t) t ≤ (2 ^ n)⁻¹ := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
  have h1 := Int.floor_le (2 ^ n * t i)
  have h2 := Int.lt_floor_add_one (2 ^ n * t i)
  have key : |(⌊2 ^ n * t i⌋ : ℝ) - 2 ^ n * t i| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have e : dyadicApprox n t i - t i = ((⌊2 ^ n * t i⌋ : ℝ) - 2 ^ n * t i) / 2 ^ n := by
    rw [sub_div, mul_div_cancel_left₀ _ hpos.ne']; rfl
  rw [Real.dist_eq, e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']
  exact key

/-- Neighbouring points of the grid of mesh `2⁻ⁿ` are within `2⁻ⁿ` (sup metric). -/
theorem dist_dyadicPoint_le {n : ℕ} {k l : Fin d → ℤ} (h : ∀ i, |l i - k i| ≤ 1) :
    dist (dyadicPoint n k) (dyadicPoint n l) ≤ (2 ^ n)⁻¹ := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
  have hi : |((l i : ℝ) - k i)| ≤ 1 := by exact_mod_cast h i
  rw [Real.dist_eq, abs_sub_comm]
  simp only [dyadicPoint]
  rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']
  exact hi

/-- A bounded set of `Fin d → ℝ` lies in a cube `[-R, R]^d` with `R` a natural number. -/
theorem exists_subset_cube {B : Set (Fin d → ℝ)} (hB : Bornology.IsBounded B) :
    ∃ R : ℕ, B ⊆ {t | ∀ i, |t i| ≤ R} := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hB
  refine ⟨⌈C⌉₊, fun x hx ↦ ?_⟩
  rw [Set.mem_ofPred_eq]
  intro i
  calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖x‖ := norm_le_pi_norm x i
    _ ≤ C := hC x hx
    _ ≤ ⌈C⌉₊ := Nat.le_ceil C

/-- The cube `[-R, R]^d` has diameter at most `2 R`. -/
theorem edist_le_of_mem_cube (R : ℕ) :
    ∀ x ∈ {t : Fin d → ℝ | ∀ i, |t i| ≤ R}, ∀ y ∈ {t : Fin d → ℝ | ∀ i, |t i| ≤ R},
      edist x y ≤ ((2 * R : ℝ≥0) : ℝ≥0∞) := by
  intro x hx y hy
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ((dist_pi_le_iff (by positivity)).2 fun i ↦ ?_)
  rw [Real.dist_eq]
  push_cast
  have h1 := abs_le.1 (hx i)
  have h2 := abs_le.1 (hy i)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Deterministic chaining -/

/-- The dyadic chaining condition at the levels `n ≥ N` on the cube `[-R, R]^d`: neighbouring
points of the grid of mesh `2⁻ⁿ` (the first one in the cube) have images at distance at most
`θ ^ n`. -/
def DyadicChainBound {S : Type*} [PseudoMetricSpace S] (f : (Fin d → ℝ) → S) (R N : ℕ)
    (θ : ℝ) : Prop :=
  ∀ n ≥ N, ∀ k l : Fin d → ℤ, (∀ i, |k i| ≤ (R : ℤ) * 2 ^ n) → (∀ i, |l i - k i| ≤ 1) →
    dist (f (dyadicPoint n k)) (f (dyadicPoint n l)) ≤ θ ^ n

section Chaining

variable {S : Type*} [PseudoMetricSpace S] {f : (Fin d → ℝ) → S} {R N : ℕ} {θ : ℝ}

/-- Consecutive dyadic approximations of a point of the cube are neighbours. -/
theorem DyadicChainBound.dist_succ_le (H : DyadicChainBound f R N θ) {t : Fin d → ℝ}
    (ht : ∀ i, |t i| ≤ R) {n : ℕ} (hn : N ≤ n + 1) :
    dist (f (dyadicApprox n t)) (f (dyadicApprox (n + 1) t)) ≤ θ ^ (n + 1) := by
  have e1 : dyadicApprox n t = dyadicPoint (n + 1) (fun i ↦ 2 * ⌊2 ^ n * t i⌋) := by
    funext i
    simp only [dyadicApprox, dyadicPoint]
    push_cast
    ring
  rw [e1]
  refine H (n + 1) hn _ (fun i ↦ ⌊2 ^ (n + 1) * t i⌋) (fun i ↦ ?_) (fun i ↦ ?_)
  · show |2 * ⌊2 ^ n * t i⌋| ≤ (R : ℤ) * 2 ^ (n + 1)
    rw [abs_mul, abs_two, pow_succ]
    have := abs_floor_two_pow_mul_le (n := n) (ht i)
    nlinarith
  · have e : (2 : ℝ) ^ (n + 1) * t i = 2 * (2 ^ n * t i) := by ring
    show |⌊2 ^ (n + 1) * t i⌋ - 2 * ⌊2 ^ n * t i⌋| ≤ 1
    rw [e]
    exact abs_floor_two_mul_sub_le _

/-- The geometric bound on consecutive dyadic approximations, shifted to start at level `n`. -/
theorem DyadicChainBound.dist_shift_le (H : DyadicChainBound f R N θ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {t : Fin d → ℝ} (ht : ∀ i, |t i| ≤ R) {n : ℕ} (hn : N ≤ n) (j : ℕ) :
    dist (f (dyadicApprox (j + n) t)) (f (dyadicApprox (j + 1 + n) t)) ≤ θ ^ n * θ ^ j := by
  rw [show j + 1 + n = j + n + 1 by omega]
  refine (H.dist_succ_le ht (by omega)).trans ?_
  rw [← pow_add, add_comm n j]
  exact pow_le_pow_of_le_one hθ0 hθ1 (Nat.le_succ _)

/-- Under the chaining condition, the images of the dyadic approximations converge. -/
theorem DyadicChainBound.exists_tendsto [CompleteSpace S] (H : DyadicChainBound f R N θ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {t : Fin d → ℝ} (ht : ∀ i, |t i| ≤ R) :
    ∃ y, Tendsto (fun n ↦ f (dyadicApprox n t)) atTop (𝓝 y) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f := fun j ↦ f (dyadicApprox (j + N) t)) θ (θ ^ N) hθ1
      (H.dist_shift_le hθ0 hθ1.le ht le_rfl))
  exact ⟨y, (tendsto_add_atTop_iff_nat (f := fun m ↦ f (dyadicApprox m t)) N).1 hy⟩

/-- The rate of convergence of the images of the dyadic approximations. -/
theorem DyadicChainBound.dist_le_of_tendsto (H : DyadicChainBound f R N θ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {t : Fin d → ℝ} (ht : ∀ i, |t i| ≤ R) {y : S}
    (hy : Tendsto (fun n ↦ f (dyadicApprox n t)) atTop (𝓝 y)) {n : ℕ} (hn : N ≤ n) :
    dist (f (dyadicApprox n t)) y ≤ θ ^ n / (1 - θ) := by
  have hlim : Tendsto (fun j ↦ f (dyadicApprox (j + n) t)) atTop (𝓝 y) :=
    (tendsto_add_atTop_iff_nat (f := fun m ↦ f (dyadicApprox m t)) n).2 hy
  have := dist_le_of_le_geometric_of_tendsto θ (θ ^ n) hθ1 (H.dist_shift_le hθ0 hθ1.le ht hn)
    hlim 0
  simpa using this

/-- The limits at two points of the cube at distance at most `2⁻ᵐ`, `m ≥ N`, are within
`(1 + 2 / (1 - θ)) θ ^ m`. -/
theorem DyadicChainBound.dist_le_mul_pow {g : (Fin d → ℝ) → S} (H : DyadicChainBound f R N θ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hg : ∀ t : Fin d → ℝ, (∀ i, |t i| ≤ (R : ℝ)) →
      Tendsto (fun n ↦ f (dyadicApprox n t)) atTop (𝓝 (g t)))
    {s t : Fin d → ℝ} (hs : ∀ i, |s i| ≤ R) (ht : ∀ i, |t i| ≤ R) {m : ℕ} (hm : N ≤ m)
    (hst : dist s t ≤ (2 ^ m)⁻¹) :
    dist (g s) (g t) ≤ (1 + 2 / (1 - θ)) * θ ^ m := by
  have h1 := H.dist_le_of_tendsto hθ0 hθ1 hs (hg s hs) hm
  have h2 := H.dist_le_of_tendsto hθ0 hθ1 ht (hg t ht) hm
  have h3 : dist (f (dyadicApprox m s)) (f (dyadicApprox m t)) ≤ θ ^ m := by
    refine H m hm _ _ (fun i ↦ abs_floor_two_pow_mul_le (hs i)) (fun i ↦ ?_)
    apply abs_floor_sub_floor_le
    have hpos : (0 : ℝ) < 2 ^ m := by positivity
    have hi := (dist_pi_le_iff (by positivity)).1 hst i
    rw [Real.dist_eq] at hi
    rw [← mul_sub, abs_mul, abs_of_pos hpos, abs_sub_comm]
    calc 2 ^ m * |s i - t i| ≤ 2 ^ m * (2 ^ m)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  rw [dist_comm] at h1
  calc dist (g s) (g t) ≤ dist (g s) (f (dyadicApprox m s)) +
        dist (f (dyadicApprox m s)) (f (dyadicApprox m t)) + dist (f (dyadicApprox m t)) (g t) :=
        dist_triangle4 _ _ _ _
    _ ≤ θ ^ m / (1 - θ) + θ ^ m + θ ^ m / (1 - θ) := add_le_add (add_le_add h1 h3) h2
    _ = (1 + 2 / (1 - θ)) * θ ^ m := by ring

/-- **Chaining.** Under the chaining condition with `θ = 2 ^ (-q)`, the limits of the images of
the dyadic approximations form a Hölder function of order `q` on the cube. -/
theorem DyadicChainBound.exists_holderOnWith {g : (Fin d → ℝ) → S} {q : ℝ≥0}
    (H : DyadicChainBound f R N ((2 : ℝ) ^ (-(q : ℝ)))) (hq : (0 : ℝ) < q)
    (hg : ∀ t : Fin d → ℝ, (∀ i, |t i| ≤ (R : ℝ)) →
      Tendsto (fun n ↦ f (dyadicApprox n t)) atTop (𝓝 (g t))) :
    ∃ K : ℝ≥0, HolderOnWith K q g {t | ∀ i, |t i| ≤ R} := by
  have hθ0' : 0 < (2 : ℝ) ^ (-(q : ℝ)) := by positivity
  have hθ1' : (2 : ℝ) ^ (-(q : ℝ)) < 1 := two_rpow_neg_lt_one hq
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (2 : ℝ) ^ (-(q : ℝ)) := ⟨_, rfl⟩
  rw [← hθ] at H hθ0' hθ1'
  have h1θ : 0 < 1 - θ := by linarith
  have hθN : 0 ≤ θ ^ N / (1 - θ) := div_nonneg (pow_nonneg hθ0'.le N) h1θ.le
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ k ∈ intBox d ((R : ℤ) * 2 ^ N),
      ∑ l ∈ intBox d ((R : ℤ) * 2 ^ N), dist (f (dyadicPoint N k)) (f (dyadicPoint N l)) :=
    ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  -- a uniform bound on the cube
  have hbdd : ∀ s t : Fin d → ℝ, (∀ i, |s i| ≤ (R : ℝ)) → (∀ i, |t i| ≤ (R : ℝ)) →
      dist (g s) (g t) ≤ M + 2 * (θ ^ N / (1 - θ)) := by
    intro s t hs ht
    have h1 := H.dist_le_of_tendsto hθ0'.le hθ1' hs (hg s hs) le_rfl
    have h2 := H.dist_le_of_tendsto hθ0'.le hθ1' ht (hg t ht) le_rfl
    have hk : (fun i ↦ ⌊2 ^ N * s i⌋) ∈ intBox d ((R : ℤ) * 2 ^ N) :=
      mem_intBox.2 fun i ↦ abs_floor_two_pow_mul_le (hs i)
    have hl : (fun i ↦ ⌊2 ^ N * t i⌋) ∈ intBox d ((R : ℤ) * 2 ^ N) :=
      mem_intBox.2 fun i ↦ abs_floor_two_pow_mul_le (ht i)
    have h3 : dist (f (dyadicApprox N s)) (f (dyadicApprox N t)) ≤ M := by
      rw [hM]
      calc dist (f (dyadicApprox N s)) (f (dyadicApprox N t))
          ≤ ∑ l ∈ intBox d ((R : ℤ) * 2 ^ N),
              dist (f (dyadicPoint N fun i ↦ ⌊2 ^ N * s i⌋)) (f (dyadicPoint N l)) :=
            Finset.single_le_sum
              (f := fun l ↦ dist (f (dyadicPoint N fun i ↦ ⌊2 ^ N * s i⌋)) (f (dyadicPoint N l)))
              (fun _ _ ↦ dist_nonneg) hl
        _ ≤ ∑ k ∈ intBox d ((R : ℤ) * 2 ^ N), ∑ l ∈ intBox d ((R : ℤ) * 2 ^ N),
              dist (f (dyadicPoint N k)) (f (dyadicPoint N l)) :=
            Finset.single_le_sum (f := fun k ↦ ∑ l ∈ intBox d ((R : ℤ) * 2 ^ N),
                dist (f (dyadicPoint N k)) (f (dyadicPoint N l)))
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) hk
    rw [dist_comm] at h1
    calc dist (g s) (g t) ≤ dist (g s) (f (dyadicApprox N s)) +
          dist (f (dyadicApprox N s)) (f (dyadicApprox N t)) +
            dist (f (dyadicApprox N t)) (g t) := dist_triangle4 _ _ _ _
      _ ≤ θ ^ N / (1 - θ) + M + θ ^ N / (1 - θ) := add_le_add (add_le_add h1 h3) h2
      _ = M + 2 * (θ ^ N / (1 - θ)) := by ring
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = M + 2 * (θ ^ N / (1 - θ)) := ⟨_, rfl⟩
  have hM'0 : 0 ≤ M' := by rw [hM']; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1 + 2 / (1 - θ) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    have := div_nonneg zero_le_two h1θ.le
    linarith
  have hq2 : (0 : ℝ) ≤ 2 ^ (q : ℝ) := by positivity
  have hq3 : (0 : ℝ) ≤ ((2 : ℝ) ^ N) ^ (q : ℝ) := by positivity
  have hK0 : 0 ≤ A * 2 ^ (q : ℝ) + M' * ((2 : ℝ) ^ N) ^ (q : ℝ) :=
    add_nonneg (mul_nonneg hA0 hq2) (mul_nonneg hM'0 hq3)
  have key : ∀ s ∈ {t : Fin d → ℝ | ∀ i, |t i| ≤ R}, ∀ t ∈ {t : Fin d → ℝ | ∀ i, |t i| ≤ R},
      dist (g s) (g t) ≤ (A * 2 ^ (q : ℝ) + M' * ((2 : ℝ) ^ N) ^ (q : ℝ)) *
        dist s t ^ (q : ℝ) := by
    intro s hs t ht
    have hdq : (0 : ℝ) ≤ dist s t ^ (q : ℝ) := by positivity
    rcases (dist_nonneg : 0 ≤ dist s t).eq_or_lt with h0 | hpos
    · obtain rfl : s = t := dist_eq_zero.1 h0.symm
      calc dist (g s) (g s) = 0 := dist_self _
        _ ≤ _ := mul_nonneg hK0 hdq
    · by_cases hsmall : dist s t ≤ (2 ^ N)⁻¹
      · have hx1 : 1 ≤ (dist s t)⁻¹ := by
          rw [one_le_inv₀ hpos]
          exact hsmall.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
        obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hx1 (by norm_num : (1 : ℝ) < 2)
        have hNm : N ≤ m := by
          have h2N : (2 : ℝ) ^ N ≤ (dist s t)⁻¹ := (le_inv_comm₀ hpos (by positivity)).1 hsmall
          have h2N' : (2 : ℝ) ^ N < 2 ^ (m + 1) := h2N.trans_lt hm2
          have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2N'
          omega
        have hm1' : dist s t ≤ (2 ^ m)⁻¹ := (le_inv_comm₀ hpos (by positivity)).2 hm1
        have hm2' : ((2 : ℝ) ^ (m + 1))⁻¹ < dist s t := (inv_lt_comm₀ hpos (by positivity)).1 hm2
        have hb := H.dist_le_mul_pow hθ0'.le hθ1' hg hs ht hNm hm1'
        have hθm : θ ^ m ≤ 2 ^ (q : ℝ) * dist s t ^ (q : ℝ) := by
          rw [hθ, two_rpow_neg_pow, ← Real.mul_rpow (by norm_num) hpos.le]
          refine Real.rpow_le_rpow (by positivity) ?_ q.coe_nonneg
          have e : ((2 : ℝ) ^ m)⁻¹ = 2 * ((2 : ℝ) ^ (m + 1))⁻¹ := by ring
          rw [e]
          linarith
        calc dist (g s) (g t) ≤ (1 + 2 / (1 - θ)) * θ ^ m := hb
          _ = A * θ ^ m := by rw [hA]
          _ ≤ A * (2 ^ (q : ℝ) * dist s t ^ (q : ℝ)) := mul_le_mul_of_nonneg_left hθm hA0
          _ ≤ (A * 2 ^ (q : ℝ) + M' * ((2 : ℝ) ^ N) ^ (q : ℝ)) * dist s t ^ (q : ℝ) := by
            rw [add_mul, ← mul_assoc]
            exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hM'0 hq3) hdq)
      · rw [not_le] at hsmall
        have h1 : 1 ≤ (2 : ℝ) ^ N * dist s t := by
          have := mul_lt_mul_of_pos_left hsmall (by positivity : (0 : ℝ) < 2 ^ N)
          rw [mul_inv_cancel₀ (by positivity)] at this
          exact this.le
        have h2 : 1 ≤ ((2 : ℝ) ^ N) ^ (q : ℝ) * dist s t ^ (q : ℝ) := by
          rw [← Real.mul_rpow (by positivity) hpos.le]
          exact Real.one_le_rpow h1 q.coe_nonneg
        calc dist (g s) (g t) ≤ M + 2 * (θ ^ N / (1 - θ)) := hbdd s t hs ht
          _ = M' := hM'.symm
          _ ≤ M' * (((2 : ℝ) ^ N) ^ (q : ℝ) * dist s t ^ (q : ℝ)) :=
            le_mul_of_one_le_right hM'0 h2
          _ ≤ (A * 2 ^ (q : ℝ) + M' * ((2 : ℝ) ^ N) ^ (q : ℝ)) * dist s t ^ (q : ℝ) := by
            rw [add_mul, ← mul_assoc]
            exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hA0 hq2) hdq)
  exact ⟨⟨_, hK0⟩, holderOnWith_of_dist_le key⟩

end Chaining

/-! ### Probabilistic estimates -/

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Markov's inequality for the distance of two coordinates of a process under a moment bound
`E ρ(X s, X t) ^ a ≤ C ρ(s, t) ^ β`. -/
theorem measure_le_dist_le {T S : Type*} [PseudoMetricSpace T] [PseudoMetricSpace S]
    {X : T → Ω → S} (hdist : ∀ s t, Measurable fun ω ↦ dist (X s ω) (X t ω)) {a β : ℝ}
    (ha : 0 < a) (hβ : 0 ≤ β) {C : ℝ≥0}
    (hmom : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ a ∂P ≤ C * edist s t ^ β) (s t : T) {ε : ℝ}
    (hε : 0 < ε) :
    P {ω | ε ≤ dist (X s ω) (X t ω)} ≤ ENNReal.ofReal (C * dist s t ^ β / ε ^ a) := by
  have hεa : 0 < ε ^ a := Real.rpow_pos_of_pos hε a
  have hsub : {ω | ε ≤ dist (X s ω) (X t ω)} ⊆
      {ω | ENNReal.ofReal (ε ^ a) ≤ edist (X s ω) (X t ω) ^ a} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg ha.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hε.le hω ha.le)
  have hmeas : AEMeasurable (fun ω ↦ edist (X s ω) (X t ω) ^ a) P := by
    simp_rw [edist_dist]
    exact ((hdist s t).ennreal_ofReal.pow_const a).aemeasurable
  calc P {ω | ε ≤ dist (X s ω) (X t ω)}
      ≤ P {ω | ENNReal.ofReal (ε ^ a) ≤ edist (X s ω) (X t ω) ^ a} := measure_mono hsub
    _ ≤ (∫⁻ ω, edist (X s ω) (X t ω) ^ a ∂P) / ENNReal.ofReal (ε ^ a) :=
        meas_ge_le_lintegral_div hmeas (ENNReal.ofReal_pos.2 hεa).ne' ENNReal.ofReal_ne_top
    _ ≤ (C * edist s t ^ β) / ENNReal.ofReal (ε ^ a) := ENNReal.div_le_div_right (hmom s t) _
    _ = ENNReal.ofReal (C * dist s t ^ β / ε ^ a) := by
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβ, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_div_of_pos hεa]

/-- The event that the dyadic chaining condition fails at level `n` on the cube `[-R, R]^d`. -/
def badEvent {S : Type*} [PseudoMetricSpace S] (X : (Fin d → ℝ) → Ω → S) (R n : ℕ) (θ : ℝ) :
    Set Ω :=
  ⋃ k ∈ intBox d ((R : ℤ) * 2 ^ n), ⋃ e ∈ intBox d 1,
    {ω | θ ^ n < dist (X (dyadicPoint n k) ω) (X (dyadicPoint n (k + e)) ω)}

/-- The grid estimate: the probability of the bad event at level `n` is bounded by a constant times
`(2 ^ (q a - b)) ^ n`, which decays geometrically when `q a < b`. -/
theorem measure_badEvent_le {S : Type*} [PseudoMetricSpace S] {X : (Fin d → ℝ) → Ω → S}
    (hdist : ∀ s t, Measurable fun ω ↦ dist (X s ω) (X t ω)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {C : ℝ≥0} (hmom : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ a ∂P ≤ C * edist s t ^ ((d : ℝ) + b))
    (R n : ℕ) (q : ℝ) :
    P (badEvent X R n ((2 : ℝ) ^ (-q))) ≤
      ENNReal.ofReal (C * (3 * (2 * R + 1)) ^ d * ((2 : ℝ) ^ (q * a - b)) ^ n) := by
  have hβ : (0 : ℝ) ≤ (d : ℝ) + b := add_nonneg (Nat.cast_nonneg d) hb.le
  have hθn : 0 < ((2 : ℝ) ^ (-q)) ^ n := by positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = C * ((2 : ℝ) ^ n)⁻¹ ^ ((d : ℝ) + b) / (((2 : ℝ) ^ (-q)) ^ n) ^ a := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hpair : ∀ k e : Fin d → ℤ, e ∈ intBox d 1 →
      P {ω | ((2 : ℝ) ^ (-q)) ^ n < dist (X (dyadicPoint n k) ω) (X (dyadicPoint n (k + e)) ω)}
        ≤ ENNReal.ofReal B := by
    intro k e he
    have hsub : {ω | ((2 : ℝ) ^ (-q)) ^ n <
        dist (X (dyadicPoint n k) ω) (X (dyadicPoint n (k + e)) ω)} ⊆
        {ω | ((2 : ℝ) ^ (-q)) ^ n ≤
          dist (X (dyadicPoint n k) ω) (X (dyadicPoint n (k + e)) ω)} :=
      Set.ofPred_subset_ofPred.2 fun _ hω ↦ le_of_lt hω
    refine (measure_mono hsub).trans ?_
    refine (measure_le_dist_le hdist ha hβ hmom _ _ hθn).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hB]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg ?_ hβ) C.coe_nonneg) (by positivity)
    refine dist_dyadicPoint_le fun i ↦ ?_
    have := mem_intBox.1 he i
    simpa using this
  calc P (badEvent X R n ((2 : ℝ) ^ (-q)))
      ≤ ∑ k ∈ intBox d ((R : ℤ) * 2 ^ n), P (⋃ e ∈ intBox d 1, {ω | ((2 : ℝ) ^ (-q)) ^ n <
          dist (X (dyadicPoint n k) ω) (X (dyadicPoint n (k + e)) ω)}) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ intBox d ((R : ℤ) * 2 ^ n), ∑ e ∈ intBox d 1, P {ω | ((2 : ℝ) ^ (-q)) ^ n <
          dist (X (dyadicPoint n k) ω) (X (dyadicPoint n (k + e)) ω)} :=
        Finset.sum_le_sum fun k _ ↦ measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ intBox d ((R : ℤ) * 2 ^ n), ∑ e ∈ intBox d 1, ENNReal.ofReal B :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun e he ↦ hpair k e he
    _ = ENNReal.ofReal (((intBox d ((R : ℤ) * 2 ^ n)).card : ℝ) *
          (((intBox d 1).card : ℝ) * B)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [card_intBox (M := (R : ℤ) * 2 ^ n) (by positivity), card_intBox (M := 1) (by norm_num)]
        have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
        have e1 : (2 * ((1 : ℤ) : ℝ) + 1) = 3 := by norm_num
        have e2 : (2 * (((R : ℤ) * 2 ^ n : ℤ) : ℝ) + 1) ≤ (2 * R + 1) * 2 ^ n := by
          push_cast
          nlinarith
        calc (2 * (((R : ℤ) * 2 ^ n : ℤ) : ℝ) + 1) ^ d * ((2 * ((1 : ℤ) : ℝ) + 1) ^ d * B)
            ≤ ((2 * R + 1) * 2 ^ n) ^ d * (3 ^ d * B) := by
              rw [e1]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e2 d)
                (mul_nonneg (by positivity) hB0)
          _ = C * (3 * (2 * R + 1)) ^ d * (((2 : ℝ) ^ n) ^ d * (((2 : ℝ) ^ n)⁻¹ ^ ((d : ℝ) + b) /
                (((2 : ℝ) ^ (-q)) ^ n) ^ a)) := by
              rw [hB]
              simp only [mul_pow]
              ring
          _ = C * (3 * (2 * R + 1)) ^ d * ((2 : ℝ) ^ (q * a - b)) ^ n := by
              rw [two_pow_pow_mul_rpow_div_eq]

/-- **Borel–Cantelli step.** If `q a < b`, almost surely the dyadic chaining condition with
`θ = 2 ^ (-q)` holds on the cube `[-R, R]^d` from some level on. -/
theorem ae_exists_dyadicChainBound {S : Type*} [PseudoMetricSpace S] {X : (Fin d → ℝ) → Ω → S}
    (hdist : ∀ s t, Measurable fun ω ↦ dist (X s ω) (X t ω)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {C : ℝ≥0} (hmom : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ a ∂P ≤ C * edist s t ^ ((d : ℝ) + b))
    {q : ℝ} (hqa : q * a < b) (R : ℕ) :
    ∀ᵐ ω ∂P, ∃ N, DyadicChainBound (fun t ↦ X t ω) R N ((2 : ℝ) ^ (-q)) := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (q * a - b) := by positivity
  have hr1 : (2 : ℝ) ^ (q * a - b) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum : ∑' n, P (badEvent X R n ((2 : ℝ) ^ (-q))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_
      (ENNReal.tsum_le_tsum fun n ↦ measure_badEvent_le hdist ha hb hmom R n q)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine ⟨N, fun n hn k l hk hl ↦ ?_⟩
  have h := hN n hn
  simp only [badEvent, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at h
  have hl' : l = k + (l - k) := by abel
  rw [hl']
  exact h k (mem_intBox.2 hk) (l - k) (mem_intBox.2 hl)

/-- The dyadic approximations converge in probability: `X (⌊2ⁿ t⌋ / 2ⁿ) → X t`. -/
theorem tendstoInMeasure_dyadicApprox {S : Type*} [PseudoMetricSpace S]
    {X : (Fin d → ℝ) → Ω → S} (hdist : ∀ s t, Measurable fun ω ↦ dist (X s ω) (X t ω)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {C : ℝ≥0}
    (hmom : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ a ∂P ≤ C * edist s t ^ ((d : ℝ) + b))
    (t : Fin d → ℝ) :
    TendstoInMeasure P (fun n ↦ X (dyadicApprox n t)) atTop (X t) := by
  have hβ : (0 : ℝ) ≤ (d : ℝ) + b := add_nonneg (Nat.cast_nonneg d) hb.le
  refine tendstoInMeasure_of_ne_top fun ε hε hεtop ↦ ?_
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  have hρ0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((d : ℝ) + b)) := by positivity
  have hρ1 : (2 : ℝ) ^ (-((d : ℝ) + b)) < 1 :=
    two_rpow_neg_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) hb)
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (C * ((2 : ℝ) ^ (-((d : ℝ) + b))) ^ n / ε.toReal ^ a)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (C : ℝ) * ((2 : ℝ) ^ (-((d : ℝ) + b))) ^ n / ε.toReal ^ a)
        atTop (𝓝 ((C : ℝ) * 0 / ε.toReal ^ a)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul _).div_const _
    rw [mul_zero, zero_div] at h1
    have h2 := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at h2
  have hle : ∀ n : ℕ, P {ω | ε ≤ edist (X (dyadicApprox n t) ω) (X t ω)} ≤
      ENNReal.ofReal (C * ((2 : ℝ) ^ (-((d : ℝ) + b))) ^ n / ε.toReal ^ a) := by
    intro n
    have hset : {ω | ε ≤ edist (X (dyadicApprox n t) ω) (X t ω)} =
        {ω | ε.toReal ≤ dist (X (dyadicApprox n t) ω) (X t ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, edist_dist]
      exact ENNReal.le_ofReal_iff_toReal_le hεtop dist_nonneg
    rw [hset]
    refine (measure_le_dist_le hdist ha hβ hmom _ _ hε').trans (ENNReal.ofReal_le_ofReal ?_)
    rw [two_rpow_neg_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (dist_dyadicApprox_le n t) hβ) C.coe_nonneg) (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hle

end Probability

/-! ### The theorem -/

/-- [kallenberg2021], Theorem 4.23 (Kolmogorov, Loève, Chentsov): a process on `Fin d → ℝ` with
values in a complete metric space satisfying `E ρ(X s, X t) ^ a ≤ C |s - t| ^ (d + b)` has a version
all of whose paths are Hölder of every order `p ∈ (0, b / a)` on every bounded set. -/
theorem exists_version_locally_holder_of_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {S : Type*} [MetricSpace S]
    [CompleteSpace S] [MeasurableSpace S] [BorelSpace S] {X : (Fin d → ℝ) → Ω → S}
    (hX : ∀ t, Measurable (X t)) (hdist : ∀ s t, Measurable fun ω ↦ dist (X s ω) (X t ω))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C : ℝ≥0)
    (hmom : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ a ∂P ≤ C * edist s t ^ ((d : ℝ) + b)) :
    ∃ Y : (Fin d → ℝ) → Ω → S, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t) ∧
      ∀ ω, ∀ p : ℝ≥0, 0 < p → (p : ℝ) < b / a → ∀ B : Set (Fin d → ℝ), Bornology.IsBounded B →
        ∃ K : ℝ≥0, HolderOnWith K p (fun t ↦ Y t ω) B := by
  classical
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have : Nonempty S := ⟨X 0 ω₀⟩
  -- the good event: the chaining condition for every rational order and every cube
  have hgood' : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) * a < b → ∀ R : ℕ,
      ∃ N, DyadicChainBound (fun t ↦ X t ω) R N ((2 : ℝ) ^ (-(q : ℝ))) := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) * a < b
    · filter_upwards [ae_all_iff.2 fun R ↦ ae_exists_dyadicChainBound hdist ha hb hmom hq.2 R]
        with ω hω _ _ using hω
    · exact Eventually.of_forall fun ω h1 h2 ↦ absurd ⟨h1, h2⟩ hq
  obtain ⟨good, hgood_def⟩ : ∃ good : Set Ω, good = {ω | ∀ q : ℚ, 0 < (q : ℝ) →
      (q : ℝ) * a < b → ∀ R : ℕ, ∃ N, DyadicChainBound (fun t ↦ X t ω) R N
        ((2 : ℝ) ^ (-(q : ℝ)))} := ⟨_, rfl⟩
  have hmem : ∀ ω ∈ good, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) * a < b → ∀ R : ℕ,
      ∃ N, DyadicChainBound (fun t ↦ X t ω) R N ((2 : ℝ) ^ (-(q : ℝ))) := by
    intro ω hω
    rw [hgood_def] at hω
    exact hω
  have hgood : good ∈ ae P := by rw [hgood_def]; exact hgood'
  -- a measurable good event of full measure
  obtain ⟨G, hG_def⟩ : ∃ G : Set Ω, G = (toMeasurable P goodᶜ)ᶜ := ⟨_, rfl⟩
  have hGm : MeasurableSet G := by
    rw [hG_def]
    exact (measurableSet_toMeasurable P _).compl
  have hGgood : G ⊆ good := by
    intro ω hω
    by_contra h
    rw [hG_def] at hω
    exact hω (subset_toMeasurable P _ h)
  have hGae : G ∈ ae P := by
    rw [hG_def, compl_mem_ae_iff, measure_toMeasurable]
    exact mem_ae_iff.1 hgood
  -- on the good event, the images of the dyadic approximations converge
  obtain ⟨q₀, hq₀0, hq₀1⟩ := exists_rat_btwn (div_pos hb ha)
  have hconv : ∀ ω ∈ G, ∀ t, ∃ y, Tendsto (fun n ↦ X (dyadicApprox n t) ω) atTop (𝓝 y) := by
    intro ω hω t
    obtain ⟨R, hR⟩ := exists_subset_cube (Bornology.isBounded_singleton (x := t))
    obtain ⟨N, hN⟩ := hmem ω (hGgood hω) q₀ hq₀0 ((lt_div_iff₀ ha).1 hq₀1) R
    exact hN.exists_tendsto (by positivity) (two_rpow_neg_lt_one hq₀0)
      (hR (Set.mem_singleton t))
  obtain ⟨Y, hY_def⟩ : ∃ Y : (Fin d → ℝ) → Ω → S, Y = fun t ω ↦
      if ω ∈ G then limUnder atTop (fun n ↦ X (dyadicApprox n t) ω) else X 0 ω₀ := ⟨_, rfl⟩
  have hYlim : ∀ ω ∈ G, ∀ t, Tendsto (fun n ↦ X (dyadicApprox n t) ω) atTop (𝓝 (Y t ω)) := by
    intro ω hω t
    rw [hY_def]
    simp only [hω, ↓reduceIte]
    exact tendsto_nhds_limUnder (hconv ω hω t)
  have hYc : ∀ ω ∉ G, ∀ t, Y t ω = X 0 ω₀ := by
    intro ω hω t
    rw [hY_def]
    simp only [hω, ↓reduceIte]
  refine ⟨Y, fun t ↦ ?_, fun t ↦ ?_, fun ω p hp hpb B hB ↦ ?_⟩
  · -- measurability: a pointwise limit of measurable maps
    refine measurable_of_tendsto_metrizable
      (f := fun n ω ↦ if ω ∈ G then X (dyadicApprox n t) ω else X 0 ω₀)
      (fun n ↦ Measurable.ite hGm (hX _) measurable_const) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ G
    · simp only [hω, ↓reduceIte]
      exact hYlim ω hω t
    · simp only [hω, ↓reduceIte, hYc ω hω t]
      exact tendsto_const_nhds
  · -- version: convergence in probability and almost sure convergence along a subsequence
    obtain ⟨ns, hns, hae⟩ :=
      (tendstoInMeasure_dyadicApprox hdist ha hb hmom t).exists_seq_tendsto_ae
    filter_upwards [hae, hGae] with ω h1 h2
    exact tendsto_nhds_unique ((hYlim ω h2 t).comp hns.tendsto_atTop) h1
  · -- Hölder paths
    by_cases hω : ω ∈ G
    · obtain ⟨R, hR⟩ := exists_subset_cube hB
      obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
      have hq0 : (0 : ℝ) < q := lt_trans (NNReal.coe_pos.2 hp) hpq
      obtain ⟨N, hN⟩ := hmem ω (hGgood hω) q hq0 ((lt_div_iff₀ ha).1 hqb) R
      obtain ⟨qn, hqn⟩ : ∃ qn : ℝ≥0, (qn : ℝ) = q :=
        ⟨Real.toNNReal q, Real.coe_toNNReal _ hq0.le⟩
      rw [← hqn] at hN hpq hq0
      obtain ⟨K, hK⟩ := DyadicChainBound.exists_holderOnWith (q := qn)
        (g := fun t ↦ Y t ω) hN hq0 (fun t _ ↦ hYlim ω hω t)
      exact ⟨_, (hK.of_le (edist_le_of_mem_cube R) (NNReal.coe_le_coe.1 hpq.le)).mono hR⟩
    · refine ⟨0, fun s _ t _ ↦ ?_⟩
      simp only [hYc ω hω, edist_self, zero_le]

end Kallenberg.Internal.Process
