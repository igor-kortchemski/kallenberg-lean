/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.ContinuousPathTightnessCriterion
public import Kallenberg.Internal.FunctionalConvergence.DistributionTightnessChecks
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Auxiliary results: tightness in C(ℝ^d,S) by a moment condition on increments

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.ContinuousLimitTheorems`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

section Chaining
variable {d : ℕ}

/-- The closed cube `[-N, N]^d` in `ℝ^d`. -/
private def euclideanClosedCube (N : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, |x j| ≤ (N : ℝ)}

private lemma exists_subset_euclideanClosedCube {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ∃ N : ℕ, K ⊆ euclideanClosedCube (d := d) N := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))).1 hK.isBounded
  obtain ⟨N, hN⟩ := exists_nat_ge r
  refine ⟨N, fun x hx j => ?_⟩
  have hxr : dist x 0 ≤ r := by
    simpa [Metric.mem_closedBall] using hr hx
  have hnorm : ‖x‖ ≤ r := by simpa [dist_zero_right] using hxr
  have hj : |x j| ≤ ‖x‖ := by
    have h := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ) x j
    simpa [Real.norm_eq_abs] using h
  exact hj.trans (hnorm.trans hN)

/-- The dyadic grid point with coordinates `k j / 2^m`. -/
private noncomputable def dyadicPoint (m : ℕ) (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => (k j : ℝ) / (2 : ℝ) ^ m)

private lemma dyadicPoint_apply (m : ℕ) (k : Fin d → ℤ) (j : Fin d) :
    dyadicPoint (d := d) m k j = (k j : ℝ) / (2 : ℝ) ^ m := rfl

/-- The integer indices in `[-N 2^m, N 2^m]^d` of the points of the dyadic grid in the cube
`[-N, N]^d`. -/
private noncomputable def dyadicIndexSet (N m : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-((N * 2 ^ m : ℕ) : ℤ)) ((N * 2 ^ m : ℕ) : ℤ)

/-- The point of the dyadic grid of scale `2^{-m}` just below `s`, coordinate by coordinate. -/
private noncomputable def dyadicRoundDown (m : ℕ) (s : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  dyadicPoint (d := d) m (fun j => ⌊(2 : ℝ) ^ m * s j⌋)

private lemma dyadicRoundDown_apply (m : ℕ) (s : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    dyadicRoundDown m s j = (⌊(2 : ℝ) ^ m * s j⌋ : ℝ) / (2 : ℝ) ^ m := rfl

private lemma dyadicRoundDown_sub_coord_le (m : ℕ) (s : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |dyadicRoundDown m s j - s j| ≤ ((2 : ℝ) ^ m)⁻¹ := by
  have hB : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1 : (⌊(2 : ℝ) ^ m * s j⌋ : ℝ) ≤ (2 : ℝ) ^ m * s j := Int.floor_le _
  have h2 : (2 : ℝ) ^ m * s j < (⌊(2 : ℝ) ^ m * s j⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [dyadicRoundDown_apply]
  rw [abs_le]
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

private lemma floor_mul_mem_indexSet {N m : ℕ} {x : ℝ} (hx : |x| ≤ (N : ℝ)) :
    (fun _ : Fin d => (⌊(2 : ℝ) ^ m * x⌋ : ℤ)) ∈ dyadicIndexSet (d := d) N m := by
  rw [dyadicIndexSet, Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  have hB : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hxb : |(2 : ℝ) ^ m * x| ≤ (N : ℝ) * (2 : ℝ) ^ m := by
    rw [abs_mul, abs_of_pos hB, mul_comm]
    exact mul_le_mul_of_nonneg_right hx hB.le
  have hcast : (N : ℝ) * (2 : ℝ) ^ m = ((N * 2 ^ m : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at hxb
  have hle := abs_le.mp hxb
  constructor
  · refine Int.le_floor.mpr ?_
    rw [Int.cast_neg, Int.cast_natCast]
    exact hle.1
  · have hup : (2 : ℝ) ^ m * x ≤ ((N * 2 ^ m : ℕ) : ℝ) := hle.2
    have hfloor : (⌊(2 : ℝ) ^ m * x⌋ : ℝ) ≤ ((N * 2 ^ m : ℕ) : ℝ) :=
      (Int.floor_le _).trans hup
    exact_mod_cast hfloor

private lemma roundDown_mem_indexSet {N m : ℕ} {s : EuclideanSpace ℝ (Fin d)}
    (hs : s ∈ euclideanClosedCube (d := d) N) :
    (fun j => (⌊(2 : ℝ) ^ m * s j⌋ : ℤ)) ∈ dyadicIndexSet (d := d) N m := by
  rw [dyadicIndexSet, Fintype.mem_piFinset]
  intro j
  have h := floor_mul_mem_indexSet (d := d) (N := N) (m := m) (x := s j) (hs j)
  rw [dyadicIndexSet, Fintype.mem_piFinset] at h
  exact h j

/-- The pairs of indices of points of the dyadic grid in `[-N, N]^d` whose coordinates differ by at
most `1`, that is, whose points have coordinates that differ by at most `1 / 2^m`. -/
private noncomputable def dyadicPairIndexSet (N m : ℕ) : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
  (dyadicIndexSet (d := d) N m ×ˢ dyadicIndexSet (d := d) N m).filter
    (fun p => ∀ j, |p.1 j - p.2 j| ≤ (1 : ℤ))

/-- The largest distance between the values of `x` at neighbouring points of the dyadic grid in the
cube `[-N, N]^d` at scale `2^{-m}`. -/
private noncomputable def dyadicIncrement {S : Type*} [PseudoEMetricSpace S]
    (N m : ℕ) (x : EuclideanSpace ℝ (Fin d) → S) : ℝ≥0∞ :=
  (dyadicPairIndexSet (d := d) N m).sup
    (fun p => edist (x (dyadicPoint (d := d) m p.1)) (x (dyadicPoint (d := d) m p.2)))

private lemma dyadicPairIndexSet_nonempty (N m : ℕ) : (dyadicPairIndexSet (d := d) N m).Nonempty := by
  refine ⟨(fun _ : Fin d => (0 : ℤ), fun _ : Fin d => (0 : ℤ)), ?_⟩
  rw [dyadicPairIndexSet, Finset.mem_filter]
  constructor
  · rw [Finset.mem_product]
    have h0 : (fun _ : Fin d => (0 : ℤ)) ∈ dyadicIndexSet (d := d) N m := by
      rw [dyadicIndexSet, Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      simp
    exact ⟨h0, h0⟩
  · intro j
    simp

private lemma floor_sub_floor_abs_le_one {a b : ℝ} (h : |a - b| ≤ 1) :
    |⌊a⌋ - ⌊b⌋| ≤ (1 : ℤ) := by
  have h1 : a ≤ b + 1 := by
    have := (abs_le.mp h).2; linarith
  have h2 : b ≤ a + 1 := by
    have := (abs_le.mp h).1; linarith
  have hlow : ⌊a⌋ ≤ ⌊b⌋ + 1 := by
    have := Int.floor_mono h1
    rwa [Int.floor_add_one] at this
  have hup : ⌊b⌋ ≤ ⌊a⌋ + 1 := by
    have := Int.floor_mono h2
    rwa [Int.floor_add_one] at this
  rw [abs_le]
  constructor <;> omega

private lemma floor_sub_floor_index_le {n : ℕ} {s t : EuclideanSpace ℝ (Fin d)} {j : Fin d}
    (h : |s j - t j| ≤ ((2 : ℝ) ^ n)⁻¹) :
    |⌊(2 : ℝ) ^ n * s j⌋ - ⌊(2 : ℝ) ^ n * t j⌋| ≤ (1 : ℤ) := by
  have hB : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul : |(2 : ℝ) ^ n * (s j - t j)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hB]
    calc (2 : ℝ) ^ n * |s j - t j| ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ := by
          gcongr
      _ = 1 := by field_simp
  have hmul' : |(2 : ℝ) ^ n * s j - (2 : ℝ) ^ n * t j| ≤ 1 := by
    simpa [mul_sub] using hmul
  exact floor_sub_floor_abs_le_one hmul'

private lemma floor_two_mul_sub_floor_abs_le_one (x : ℝ) (m : ℕ) :
    |2 * ⌊(2 : ℝ) ^ m * x⌋ - ⌊(2 : ℝ) ^ (m + 1) * x⌋| ≤ (1 : ℤ) := by
  let a : ℝ := (2 : ℝ) ^ m * x
  change |2 * ⌊a⌋ - ⌊(2 : ℝ) ^ (m + 1) * x⌋| ≤ (1 : ℤ)
  have ha : (2 : ℝ) ^ (m + 1) * x = 2 * a := by
    simp only [a, pow_succ]; ring
  rw [ha]
  have hlowR : ((2 * ⌊a⌋ : ℤ) : ℝ) ≤ 2 * a := by
    have := Int.floor_le a
    push_cast
    nlinarith
  have hlow : 2 * ⌊a⌋ ≤ ⌊2 * a⌋ := by
    refine Int.le_floor.mpr ?_
    simpa using hlowR
  have hupR : (⌊2 * a⌋ : ℝ) < ((2 * ⌊a⌋ + 2 : ℤ) : ℝ) := by
    have h1 : (⌊2 * a⌋ : ℝ) ≤ 2 * a := Int.floor_le (2 * a)
    have h2 : a < (⌊a⌋ : ℝ) + 1 := Int.lt_floor_add_one a
    push_cast
    linarith
  have hup : ⌊2 * a⌋ < 2 * ⌊a⌋ + 2 := by
    exact_mod_cast hupR
  have hup' : ⌊2 * a⌋ ≤ 2 * ⌊a⌋ + 1 := by omega
  rw [abs_le]
  constructor <;> omega

private lemma dyadicPoint_succ_mul (m : ℕ) (k : Fin d → ℤ) :
    dyadicPoint (d := d) (m + 1) (fun j => 2 * k j) = dyadicPoint (d := d) m k := by
  ext j
  rw [dyadicPoint_apply, dyadicPoint_apply]
  simp only [Int.cast_mul, Int.cast_ofNat, pow_succ]
  field_simp

private lemma two_mul_mem_indexSet {N m : ℕ} {k : Fin d → ℤ} (hk : k ∈ dyadicIndexSet (d := d) N m) :
    (fun j => 2 * k j) ∈ dyadicIndexSet (d := d) N (m + 1) := by
  rw [dyadicIndexSet, Fintype.mem_piFinset] at hk ⊢
  intro j
  have hj := hk j
  rw [Finset.mem_Icc] at hj ⊢
  have hcast : ((N * 2 ^ (m + 1) : ℕ) : ℤ) = 2 * ((N * 2 ^ m : ℕ) : ℤ) := by
    rw [pow_succ]; push_cast; ring
  rw [hcast]
  constructor <;> omega

private lemma dyadicRoundDown_step_edist_le {S : Type*} [PseudoEMetricSpace S] {N m : ℕ}
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ euclideanClosedCube (d := d) N)
    (x : C(EuclideanSpace ℝ (Fin d), S)) :
    edist (x (dyadicRoundDown m s)) (x (dyadicRoundDown (m + 1) s))
      ≤ dyadicIncrement (d := d) N (m + 1) x := by
  let k : Fin d → ℤ := fun j => ⌊(2 : ℝ) ^ m * s j⌋
  let l : Fin d → ℤ := fun j => ⌊(2 : ℝ) ^ (m + 1) * s j⌋
  have hk : k ∈ dyadicIndexSet (d := d) N m := roundDown_mem_indexSet hs
  have hl : l ∈ dyadicIndexSet (d := d) N (m + 1) := roundDown_mem_indexSet hs
  have hk2 : (fun j => 2 * k j) ∈ dyadicIndexSet (d := d) N (m + 1) := two_mul_mem_indexSet hk
  have hpair : ((fun j => 2 * k j), l) ∈ dyadicPairIndexSet (d := d) N (m + 1) := by
    rw [dyadicPairIndexSet, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_product]; exact ⟨hk2, hl⟩
    · intro j
      exact floor_two_mul_sub_floor_abs_le_one (s j) m
  have hx1 : dyadicPoint (d := d) (m + 1) (fun j => 2 * k j) = dyadicRoundDown m s := by
    simp only [dyadicRoundDown, k]
    exact dyadicPoint_succ_mul m k
  have hx2 : dyadicPoint (d := d) (m + 1) l = dyadicRoundDown (m + 1) s := rfl
  rw [← hx1, ← hx2]
  exact Finset.le_sup (f := fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
    edist (x (dyadicPoint (d := d) (m + 1) p.1)) (x (dyadicPoint (d := d) (m + 1) p.2))) hpair

private lemma dyadicRoundDown_neighbour_edist_le {S : Type*} [PseudoEMetricSpace S] {N n : ℕ}
    {s t : EuclideanSpace ℝ (Fin d)} (hs : s ∈ euclideanClosedCube (d := d) N)
    (ht : t ∈ euclideanClosedCube (d := d) N)
    (hcoord : ∀ j, |s j - t j| ≤ ((2 : ℝ) ^ n)⁻¹)
    (x : C(EuclideanSpace ℝ (Fin d), S)) :
    edist (x (dyadicRoundDown n s)) (x (dyadicRoundDown n t))
      ≤ dyadicIncrement (d := d) N n x := by
  let k : Fin d → ℤ := fun j => ⌊(2 : ℝ) ^ n * s j⌋
  let l : Fin d → ℤ := fun j => ⌊(2 : ℝ) ^ n * t j⌋
  have hk : k ∈ dyadicIndexSet (d := d) N n := roundDown_mem_indexSet hs
  have hl : l ∈ dyadicIndexSet (d := d) N n := roundDown_mem_indexSet ht
  have hpair : (k, l) ∈ dyadicPairIndexSet (d := d) N n := by
    rw [dyadicPairIndexSet, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_product]; exact ⟨hk, hl⟩
    · intro j
      exact floor_sub_floor_index_le (hcoord j)
  have hx1 : dyadicPoint (d := d) n k = dyadicRoundDown n s := rfl
  have hx2 : dyadicPoint (d := d) n l = dyadicRoundDown n t := rfl
  rw [← hx1, ← hx2]
  exact Finset.le_sup (f := fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
    edist (x (dyadicPoint (d := d) n p.1)) (x (dyadicPoint (d := d) n p.2))) hpair

private lemma dyadicRoundDown_tendsto (s : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun m : ℕ => dyadicRoundDown (d := d) m s) atTop (𝓝 s) := by
  have hcoord : ∀ j : Fin d, Tendsto (fun m : ℕ => dyadicRoundDown m s j) atTop (𝓝 (s j)) := by
    intro j
    have hbound : ∀ m : ℕ, |dyadicRoundDown m s j - s j| ≤ ((2 : ℝ) ^ m)⁻¹ :=
      fun m => dyadicRoundDown_sub_coord_le m s j
    have hlim : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simpa [inv_pow, one_div] using h
    have hsqueeze := squeeze_zero (fun m : ℕ => abs_nonneg (dyadicRoundDown m s j - s j)) hbound hlim
    have hdist : Tendsto (fun m : ℕ => dist (s j) (dyadicRoundDown m s j)) atTop (𝓝 0) := by
      simpa [Real.dist_eq, abs_sub_comm] using hsqueeze
    exact tendsto_const_nhds.congr_dist hdist
  have hpi : Tendsto (fun m : ℕ => fun j : Fin d => dyadicRoundDown m s j) atTop
      (𝓝 fun j : Fin d => s j) := tendsto_pi_nhds.mpr hcoord
  have hsymm := (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto (fun j : Fin d => s j) |>.comp hpi
  have hfun : (fun m : ℕ => dyadicRoundDown (d := d) m s) =
      (⇑(EuclideanSpace.equiv (Fin d) ℝ).symm ∘ fun m : ℕ => fun j : Fin d => dyadicRoundDown m s j) := by
    funext m
    ext j
    simp [EuclideanSpace.equiv]
  rw [hfun]
  exact hsymm

/-- Step for [kallenberg2021], Theorem 23.7: deterministic dyadic chaining on the cube `[-N, N]^d`;
the modulus of continuity at scale `2^{-n}` is bounded by three times the sum of the dyadic
increments at scales `n, n + 1, ...`. -/
private theorem modulusOfContinuityOn_cube_le_tsum {S : Type*} [PseudoEMetricSpace S]
    {d : ℕ} (x : C(EuclideanSpace ℝ (Fin d), S)) (N n : ℕ) :
    modulusOfContinuityOn (euclideanClosedCube (d := d) N)
      (x : EuclideanSpace ℝ (Fin d) → S) ((1 / 2 : ℝ) ^ n) ≤
      3 * ∑' k : ℕ, dyadicIncrement (d := d) N (n + k) x := by
  unfold modulusOfContinuityOn
  refine iSup_le fun s => iSup_le fun hs => iSup_le fun t => iSup_le fun ht =>
    iSup_le fun hst => ?_
  have hst' : dist s t ≤ ((2 : ℝ) ^ n)⁻¹ := by
    rw [one_div, inv_pow] at hst
    exact hst
  have hcoord : ∀ j : Fin d, |s j - t j| ≤ ((2 : ℝ) ^ n)⁻¹ := fun j => by
    have h1 : ‖(s - t) j‖ ≤ ‖s - t‖ :=
      PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ) (s - t) j
    rw [← dist_eq_norm] at h1
    have h2 : |s j - t j| = ‖(s - t) j‖ := by
      simp [Real.norm_eq_abs, PiLp.sub_apply]
    rw [h2]
    exact h1.trans hst'
  let M : ℕ → ℝ≥0∞ := fun m => dyadicIncrement (d := d) N m x
  let D : ℝ≥0∞ := ∑' k : ℕ, M (n + k)
  have hround_tendsto (u : EuclideanSpace ℝ (Fin d)) :
      Tendsto (fun k : ℕ => dyadicRoundDown (d := d) (n + k) u) atTop (𝓝 u) := by
    have h := (tendsto_add_atTop_iff_nat n).2 (dyadicRoundDown_tendsto (d := d) u)
    simpa [Nat.add_comm] using h
  have htail_le : (∑' k : ℕ, M (n + k + 1)) ≤ D := by
    have h := ENNReal.tsum_comp_le_tsum_of_injective (f := Nat.succ) Nat.succ_injective
      (g := fun m => M (n + m))
    have h' : (fun x : ℕ => (fun m => M (n + m)) (Nat.succ x)) = fun k : ℕ => M (n + k + 1) := by
      funext k
      rw [Nat.add_assoc]
    rw [h'] at h
    exact h
  have hMn_le : M n ≤ D := by
    have h := ENNReal.le_tsum (f := fun k : ℕ => M (n + k)) 0
    simpa using h
  have hleft : edist (x s) (x (dyadicRoundDown n s)) ≤ ∑' k : ℕ, M (n + k + 1) := by
    have hf : ∀ k : ℕ, edist (x (dyadicRoundDown (n + k) s))
        (x (dyadicRoundDown (n + (k + 1)) s)) ≤ M (n + k + 1) := fun k => by
      have h := dyadicRoundDown_step_edist_le (x := x) (N := N) (m := n + k) hs
      simpa [M, Nat.add_assoc] using h
    have ha : Tendsto (fun k : ℕ => x (dyadicRoundDown (n + k) s)) atTop (𝓝 (x s)) :=
      x.continuous.tendsto s |>.comp (hround_tendsto s)
    have h := edist_le_tsum_of_edist_le_of_tendsto
      (f := fun k : ℕ => x (dyadicRoundDown (n + k) s))
      (d := fun k : ℕ => M (n + k + 1)) hf ha 0
    rw [edist_comm]
    simpa using h
  have hright : edist (x (dyadicRoundDown n t)) (x t) ≤ ∑' k : ℕ, M (n + k + 1) := by
    have hf : ∀ k : ℕ, edist (x (dyadicRoundDown (n + k) t))
        (x (dyadicRoundDown (n + (k + 1)) t)) ≤ M (n + k + 1) := fun k => by
      have h := dyadicRoundDown_step_edist_le (x := x) (N := N) (m := n + k) ht
      simpa [M, Nat.add_assoc] using h
    have ha : Tendsto (fun k : ℕ => x (dyadicRoundDown (n + k) t)) atTop (𝓝 (x t)) :=
      x.continuous.tendsto t |>.comp (hround_tendsto t)
    have h := edist_le_tsum_of_edist_le_of_tendsto
      (f := fun k : ℕ => x (dyadicRoundDown (n + k) t))
      (d := fun k : ℕ => M (n + k + 1)) hf ha 0
    simpa using h
  have hmid : edist (x (dyadicRoundDown n s)) (x (dyadicRoundDown n t)) ≤ M n := by
    have h := dyadicRoundDown_neighbour_edist_le (x := x) (N := N) (n := n) hs ht hcoord
    simpa [M] using h
  calc
    edist (x s) (x t)
        ≤ edist (x s) (x (dyadicRoundDown n s)) +
            edist (x (dyadicRoundDown n s)) (x (dyadicRoundDown n t)) +
            edist (x (dyadicRoundDown n t)) (x t) := edist_triangle4 _ _ _ _
    _ ≤ D + D + D := add_le_add (add_le_add (hleft.trans htail_le) (hmid.trans hMn_le))
          (hright.trans htail_le)
    _ = 3 * D := by ring

private lemma card_dyadicIndexSet (N m : ℕ) :
    (dyadicIndexSet (d := d) N m).card = (2 * (N * 2 ^ m) + 1) ^ d := by
  rw [dyadicIndexSet, Fintype.card_piFinset_const]
  congr 1
  rw [Int.card_Icc]
  have h : ((N * 2 ^ m : ℕ) : ℤ) + 1 - (-((N * 2 ^ m : ℕ) : ℤ)) =
      ((2 * (N * 2 ^ m) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]

private lemma card_dyadicIndexSet_le (N m : ℕ) :
    (dyadicIndexSet (d := d) N m).card ≤ (2 * N + 1) ^ d * (2 ^ m) ^ d := by
  rw [card_dyadicIndexSet]
  have hle : 2 * (N * 2 ^ m) + 1 ≤ (2 * N + 1) * 2 ^ m := by
    have h2 : 1 ≤ (2 : ℕ) ^ m := Nat.one_le_pow m 2 (by norm_num)
    nlinarith
  calc (2 * (N * 2 ^ m) + 1) ^ d ≤ ((2 * N + 1) * 2 ^ m) ^ d := by
        exact Nat.pow_le_pow_left hle d
    _ = (2 * N + 1) ^ d * (2 ^ m) ^ d := by rw [Nat.mul_pow]

private lemma card_dyadicPairIndexSet_le (N m : ℕ) :
    (dyadicPairIndexSet (d := d) N m).card ≤ (3 * (2 * N + 1)) ^ d * (2 ^ d) ^ m := by
  let T : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
    dyadicIndexSet (d := d) N m ×ˢ
      Fintype.piFinset (fun _ : Fin d => Finset.Icc (-1 : ℤ) 1)
  have hmap : Set.MapsTo (fun p : (Fin d → ℤ) × (Fin d → ℤ) => (p.1, fun j => p.2 j - p.1 j))
      (dyadicPairIndexSet (d := d) N m : Set _) T := by
    intro p hp
    change p ∈ dyadicPairIndexSet (d := d) N m at hp
    rw [dyadicPairIndexSet, Finset.mem_filter] at hp
    have hprod : p.1 ∈ dyadicIndexSet (d := d) N m ∧ p.2 ∈ dyadicIndexSet (d := d) N m := by
      simpa [Finset.mem_product] using hp.1
    rw [Finset.mem_coe, Finset.mem_product]
    refine ⟨hprod.1, ?_⟩
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hj := hp.2 j
    rw [abs_sub_comm] at hj
    rw [abs_le] at hj
    dsimp only
    omega
  have hinj : (dyadicPairIndexSet (d := d) N m : Set _).InjOn
      (fun p : (Fin d → ℤ) × (Fin d → ℤ) => (p.1, fun j => p.2 j - p.1 j)) := by
    intro p hp q hq hpq
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    simp only [Prod.mk.injEq] at hpq
    rcases hpq with ⟨h1, h2⟩
    ext j
    · exact congrFun h1 j
    · have h2j : p2 j - p1 j = q2 j - q1 j := by simpa using congrFun h2 j
      have h1j : p1 j = q1 j := by simpa using congrFun h1 j
      change p2 j = q2 j
      omega
  have hcard := Finset.card_le_card_of_injOn
    (fun p : (Fin d → ℤ) × (Fin d → ℤ) => (p.1, fun j => p.2 j - p.1 j)) hmap hinj
  have hTcard : T.card = (dyadicIndexSet (d := d) N m).card * 3 ^ d := by
    rw [Finset.card_product]
    congr 1
    rw [Fintype.card_piFinset_const]
    norm_num
  refine hcard.trans ?_
  rw [hTcard]
  have hidx := card_dyadicIndexSet_le (d := d) N m
  have h3 : (dyadicIndexSet (d := d) N m).card * 3 ^ d ≤
      (2 * N + 1) ^ d * (2 ^ m) ^ d * 3 ^ d := by
    exact Nat.mul_le_mul_right _ hidx
  refine h3.trans ?_
  have hfinal : (2 * N + 1) ^ d * (2 ^ m) ^ d * 3 ^ d =
      (3 * (2 * N + 1)) ^ d * (2 ^ d) ^ m := by
    rw [show (2 * N + 1) ^ d * (2 ^ m) ^ d * 3 ^ d =
        (2 * N + 1) ^ d * 3 ^ d * (2 ^ m) ^ d by ring]
    rw [show (2 * N + 1) ^ d * 3 ^ d = (3 * (2 * N + 1)) ^ d by
      rw [mul_comm 3, Nat.mul_pow]]
    congr 1
    rw [← pow_mul 2 m d, ← pow_mul 2 d m, Nat.mul_comm m d]
  exact hfinal.le

private lemma coord_diff_dyadicPoint_le {N m : ℕ} {p : (Fin d → ℤ) × (Fin d → ℤ)}
    (hp : p ∈ dyadicPairIndexSet (d := d) N m) (j : Fin d) :
    |dyadicPoint (d := d) m p.1 j - dyadicPoint m p.2 j| ≤ ((2 : ℝ) ^ m)⁻¹ := by
  have hB : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [dyadicPairIndexSet, Finset.mem_filter] at hp
  rw [dyadicPoint_apply, dyadicPoint_apply, ← sub_div, abs_div, abs_of_pos hB, div_le_iff₀ hB]
  have h := hp.2 j
  have habs : |((p.1 j - p.2 j : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
  have hsub : ((p.1 j : ℝ) - (p.2 j : ℝ)) = ((p.1 j - p.2 j : ℤ) : ℝ) := by push_cast; ring
  rw [hsub]
  calc |((p.1 j - p.2 j : ℤ) : ℝ)| ≤ 1 := habs
    _ = ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m := by field_simp

private lemma dist_dyadicPoint_le {N m : ℕ} {p : (Fin d → ℤ) × (Fin d → ℤ)}
    (hp : p ∈ dyadicPairIndexSet (d := d) N m) :
    dist (dyadicPoint (d := d) m p.1) (dyadicPoint m p.2) ≤
      ((d : ℝ) + 1) * ((2 : ℝ) ^ m)⁻¹ := by
  have hB : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have ha : 0 ≤ ((2 : ℝ) ^ m)⁻¹ := inv_nonneg.2 hB.le
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ j : Fin d, dist (dyadicPoint (d := d) m p.1 j) (dyadicPoint m p.2 j) ^ 2 ≤
      (d : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2 := by
    calc ∑ j : Fin d, dist (dyadicPoint m p.1 j) (dyadicPoint m p.2 j) ^ 2
        ≤ ∑ _j : Fin d, (((2 : ℝ) ^ m)⁻¹) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Real.dist_eq]
          have h := coord_diff_dyadicPoint_le (d := d) hp j
          have hnonneg : 0 ≤ (((2 : ℝ) ^ m)⁻¹) := ha
          nlinarith [abs_nonneg (dyadicPoint m p.1 j - dyadicPoint m p.2 j)]
      _ = (d : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2 := by simp
  calc Real.sqrt (∑ j : Fin d, dist (dyadicPoint m p.1 j) (dyadicPoint m p.2 j) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2) := Real.sqrt_le_sqrt hsum
    _ ≤ ((d : ℝ) + 1) * ((2 : ℝ) ^ m)⁻¹ := by
        rw [Real.sqrt_le_iff]
        constructor
        · positivity
        · have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          have h1 : (d : ℝ) * (((2 : ℝ) ^ m)⁻¹) ^ 2 ≤
              ((d : ℝ) + 1) ^ 2 * (((2 : ℝ) ^ m)⁻¹) ^ 2 := by
            gcongr
            nlinarith
          simpa [mul_pow] using h1

section Measurability

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

private lemma measurable_dyadicIncrement (N m : ℕ) :
    Measurable fun x : C(EuclideanSpace ℝ (Fin d), S) => dyadicIncrement (d := d) N m x := by
  have hne := dyadicPairIndexSet_nonempty (d := d) N m
  have hmeas : ∀ p ∈ dyadicPairIndexSet (d := d) N m,
      Measurable (fun x : C(EuclideanSpace ℝ (Fin d), S) =>
        edist (x (dyadicPoint (d := d) m p.1)) (x (dyadicPoint m p.2))) := by
    intro p hp
    exact (ContinuousMap.measurable_eval (dyadicPoint (d := d) m p.1)).edist
      (ContinuousMap.measurable_eval (dyadicPoint m p.2))
  have hsup := Finset.measurable_sup' hne hmeas
  have hfun : (fun x : C(EuclideanSpace ℝ (Fin d), S) =>
      (dyadicPairIndexSet (d := d) N m).sup
        (fun p => edist (x (dyadicPoint (d := d) m p.1)) (x (dyadicPoint m p.2)))) =
      fun x : C(EuclideanSpace ℝ (Fin d), S) =>
        (dyadicPairIndexSet (d := d) N m).sup' hne
          (fun p => edist (x (dyadicPoint (d := d) m p.1)) (x (dyadicPoint m p.2))) := by
    funext x
    exact (Finset.sup'_eq_sup hne
      (fun p => edist (x (dyadicPoint (d := d) m p.1)) (x (dyadicPoint m p.2)))).symm
  have hpoint : (fun x : C(EuclideanSpace ℝ (Fin d), S) =>
        (dyadicPairIndexSet (d := d) N m).sup' hne
          (fun p => edist (x (dyadicPoint (d := d) m p.1)) (x (dyadicPoint m p.2)))) =
      (dyadicPairIndexSet (d := d) N m).sup' hne
        (fun p (x : C(EuclideanSpace ℝ (Fin d), S)) =>
          edist (x (dyadicPoint (d := d) m p.1)) (x (dyadicPoint m p.2))) := by
    funext x
    exact (Finset.apply_sup'_eq_sup'_comp hne
      (f := fun p (y : C(EuclideanSpace ℝ (Fin d), S)) =>
        edist (y (dyadicPoint (d := d) m p.1)) (y (dyadicPoint m p.2)))
      (g := fun f => f x) (fun _ _ => rfl)).symm
  change Measurable (fun x : C(EuclideanSpace ℝ (Fin d), S) =>
      (dyadicPairIndexSet (d := d) N m).sup
        (fun p => edist (x (dyadicPoint (d := d) m p.1)) (x (dyadicPoint m p.2))))
  rw [hfun, hpoint]
  exact hsup
end Measurability

private lemma dyadicIncrement_rpow_le_sum {S : Type*} [PseudoEMetricSpace S] (a : ℝ)
    (N m : ℕ) (x : EuclideanSpace ℝ (Fin d) → S) :
    dyadicIncrement (d := d) N m x ^ a ≤
      ∑ p ∈ dyadicPairIndexSet (d := d) N m,
        edist (x (dyadicPoint (d := d) m p.1)) (x (dyadicPoint m p.2)) ^ a := by
  have hne := dyadicPairIndexSet_nonempty (d := d) N m
  obtain ⟨p0, hp0, hsup⟩ := Finset.exists_mem_eq_sup (dyadicPairIndexSet (d := d) N m) hne
    (fun p => edist (x (dyadicPoint (d := d) m p.1)) (x (dyadicPoint m p.2)))
  have hM : dyadicIncrement (d := d) N m x =
      edist (x (dyadicPoint (d := d) m p0.1)) (x (dyadicPoint m p0.2)) := hsup
  rw [hM]
  exact Finset.single_le_sum (f := fun p =>
      edist (x (dyadicPoint (d := d) m p.1)) (x (dyadicPoint m p.2)) ^ a)
    (fun p hp => zero_le) hp0

private lemma edist_dyadicPoint_rpow_le {d : ℕ} {b : ℝ} (hb : 0 < b) {N n : ℕ}
    {p : (Fin d → ℤ) × (Fin d → ℤ)} (hp : p ∈ dyadicPairIndexSet (d := d) N n) :
    edist (dyadicPoint (d := d) n p.1) (dyadicPoint n p.2) ^ ((d : ℝ) + b) ≤
      ENNReal.ofReal ((d : ℝ) + 1) ^ ((d : ℝ) + b) *
        ((2 : ℝ≥0∞) ^ (-((d : ℝ) + b))) ^ n := by
  have hB : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hpExp : 0 ≤ (d : ℝ) + b := by linarith
  have hdist := dist_dyadicPoint_le (d := d) hp
  have hdist_nn : 0 ≤ dist (dyadicPoint (d := d) n p.1) (dyadicPoint n p.2) := dist_nonneg
  have h1 : edist (dyadicPoint (d := d) n p.1) (dyadicPoint n p.2) ^ ((d : ℝ) + b) ≤
      ENNReal.ofReal ((((d : ℝ) + 1) * ((2 : ℝ) ^ n)⁻¹) ^ ((d : ℝ) + b)) := by
    calc edist (dyadicPoint (d := d) n p.1) (dyadicPoint n p.2) ^ ((d : ℝ) + b)
        = ENNReal.ofReal (dist (dyadicPoint (d := d) n p.1) (dyadicPoint n p.2)) ^ ((d : ℝ) + b) := by
          rw [edist_dist]
      _ = ENNReal.ofReal (dist (dyadicPoint (d := d) n p.1) (dyadicPoint n p.2) ^ ((d : ℝ) + b)) :=
          ENNReal.ofReal_rpow_of_nonneg hdist_nn hpExp
      _ ≤ ENNReal.ofReal ((((d : ℝ) + 1) * ((2 : ℝ) ^ n)⁻¹) ^ ((d : ℝ) + b)) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hdist_nn hdist hpExp)
  refine h1.trans ?_
  have hreal : ((((d : ℝ) + 1) * ((2 : ℝ) ^ n)⁻¹) ^ ((d : ℝ) + b)) =
      ((d : ℝ) + 1) ^ ((d : ℝ) + b) * (((2 : ℝ) ^ ((d : ℝ) + b))⁻¹) ^ n := by
    rw [Real.mul_rpow hd1.le (inv_nonneg.mpr hB.le)]
    congr 1
    have hBinv : ((2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ (-(n : ℝ)) := by
      rw [Real.rpow_neg (by norm_num)]
      congr 1
      exact (Real.rpow_natCast (2 : ℝ) n).symm
    rw [hBinv, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (-(n : ℝ)) * ((d : ℝ) + b) = (-((d : ℝ) + b)) * (n : ℝ) by ring]
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hreal]
  rw [ENNReal.ofReal_mul (show 0 ≤ ((d : ℝ) + 1) ^ ((d : ℝ) + b) by positivity)]
  have hA : ENNReal.ofReal (((d : ℝ) + 1) ^ ((d : ℝ) + b)) =
      ENNReal.ofReal ((d : ℝ) + 1) ^ ((d : ℝ) + b) :=
    (ENNReal.ofReal_rpow_of_nonneg hd1.le hpExp).symm
  have hB0 : 0 ≤ ((2 : ℝ) ^ ((d : ℝ) + b))⁻¹ := by positivity
  have hB1 : ENNReal.ofReal ((((2 : ℝ) ^ ((d : ℝ) + b))⁻¹) ^ n) =
      (ENNReal.ofReal (((2 : ℝ) ^ ((d : ℝ) + b))⁻¹)) ^ n :=
    ENNReal.ofReal_pow hB0 n
  have hB2 : ENNReal.ofReal (((2 : ℝ) ^ ((d : ℝ) + b))⁻¹) =
      (2 : ℝ≥0∞) ^ (-((d : ℝ) + b)) := by
    have hbase : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
    rw [hbase, ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    exact (Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) ((d : ℝ) + b)).symm
  rw [hA, hB1, hB2]

end Chaining

section MomentBound

variable {ι : Type*} {Ω : ι → Type*} {S : Type*} {d : ℕ}
  {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
  [MetricSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S]
  {X : ∀ i, Ω i → C(EuclideanSpace ℝ (Fin d), S)} {a b : ℝ} {C : ℝ≥0}

private lemma lintegral_dyadicIncrement_rpow_le
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hb : 0 < b)
    (hmom : ∀ i s t, ∫⁻ ω, edist (X i ω s) (X i ω t) ^ a ∂P i ≤
      C * edist s t ^ ((d : ℝ) + b)) (N n : ℕ) (i : ι) :
    ∫⁻ ω, dyadicIncrement (d := d) N n (X i ω) ^ a ∂P i ≤
      (C : ℝ≥0∞) * (ENNReal.ofReal ((d : ℝ) + 1)) ^ ((d : ℝ) + b) *
        (((3 * (2 * N + 1)) ^ d : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ (-b)) ^ n := by
  classical
  let distFactor : ℝ≥0∞ := (ENNReal.ofReal ((d : ℝ) + 1)) ^ ((d : ℝ) + b)
  let rate : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-((d : ℝ) + b))
  let cardFactor : ℝ≥0∞ := (((3 * (2 * N + 1)) ^ d : ℕ) : ℝ≥0∞)
  let K0 : ℝ≥0∞ := (C : ℝ≥0∞) * distFactor * cardFactor
  let momentRatio : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-b)
  have hmeas : ∀ p ∈ dyadicPairIndexSet (d := d) N n,
      AEMeasurable (fun ω : Ω i =>
        edist (X i ω (dyadicPoint (d := d) n p.1)) (X i ω (dyadicPoint n p.2)) ^ a) (P i) := by
    intro p hp
    have h1 := (ContinuousMap.measurable_eval (dyadicPoint (d := d) n p.1)).comp_aemeasurable (hX i)
    have h2 := (ContinuousMap.measurable_eval (dyadicPoint (d := d) n p.2)).comp_aemeasurable (hX i)
    exact (ENNReal.continuous_rpow_const (y := a)).measurable.comp_aemeasurable (h1.edist h2)
  have hpair : ∀ p ∈ dyadicPairIndexSet (d := d) N n,
      ∫⁻ ω, edist (X i ω (dyadicPoint (d := d) n p.1)) (X i ω (dyadicPoint n p.2)) ^ a ∂P i
        ≤ (C : ℝ≥0∞) * (distFactor * rate ^ n) := by
    intro p hp
    calc ∫⁻ ω, edist (X i ω (dyadicPoint (d := d) n p.1)) (X i ω (dyadicPoint n p.2)) ^ a ∂P i
        ≤ (C : ℝ≥0∞) * edist (dyadicPoint (d := d) n p.1) (dyadicPoint n p.2) ^ ((d : ℝ) + b) :=
          hmom i _ _
      _ ≤ (C : ℝ≥0∞) * (distFactor * rate ^ n) := by
          gcongr
          exact edist_dyadicPoint_rpow_le hb hp
  have hcardE : ((dyadicPairIndexSet (d := d) N n).card : ℝ≥0∞) ≤
      cardFactor * (((2 : ℝ≥0∞) ^ d) ^ n) := by
    have h := card_dyadicPairIndexSet_le (d := d) N n
    calc ((dyadicPairIndexSet (d := d) N n).card : ℝ≥0∞)
        ≤ (((3 * (2 * N + 1)) ^ d * (2 ^ d) ^ n : ℕ) : ℝ≥0∞) := by exact_mod_cast h
      _ = cardFactor * (((2 : ℝ≥0∞) ^ d) ^ n) := by
          simp [cardFactor]
  have hrate : rate = (2 : ℝ≥0∞) ^ (-((d : ℝ) + b)) := rfl
  have hmr : momentRatio = (2 : ℝ≥0∞) ^ (-b) := rfl
  have hbase : ((2 : ℝ≥0∞) ^ d) * rate = momentRatio := by
    calc ((2 : ℝ≥0∞) ^ d) * rate
        = (2 : ℝ≥0∞) ^ (d : ℝ) * (2 : ℝ≥0∞) ^ (-((d : ℝ) + b)) := by
          rw [hrate, ← ENNReal.rpow_natCast (2 : ℝ≥0∞) d]
      _ = (2 : ℝ≥0∞) ^ ((d : ℝ) + (-((d : ℝ) + b))) :=
          (ENNReal.rpow_add (x := (2 : ℝ≥0∞)) (y := (d : ℝ))
            (z := -((d : ℝ) + b)) (by norm_num) (by norm_num)).symm
      _ = momentRatio := by rw [hmr]; congr 1; ring
  calc ∫⁻ ω, dyadicIncrement (d := d) N n (X i ω) ^ a ∂P i
      ≤ ∫⁻ ω, ∑ p ∈ dyadicPairIndexSet (d := d) N n,
          edist (X i ω (dyadicPoint (d := d) n p.1)) (X i ω (dyadicPoint n p.2)) ^ a ∂P i :=
        lintegral_mono fun ω => dyadicIncrement_rpow_le_sum a N n (X i ω)
    _ = ∑ p ∈ dyadicPairIndexSet (d := d) N n,
          ∫⁻ ω, edist (X i ω (dyadicPoint (d := d) n p.1)) (X i ω (dyadicPoint n p.2)) ^ a ∂P i :=
        lintegral_finsetSum' _ hmeas
    _ ≤ ∑ p ∈ dyadicPairIndexSet (d := d) N n, (C : ℝ≥0∞) * (distFactor * rate ^ n) :=
        Finset.sum_le_sum hpair
    _ = ((dyadicPairIndexSet (d := d) N n).card : ℝ≥0∞) *
          ((C : ℝ≥0∞) * (distFactor * rate ^ n)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (cardFactor * (((2 : ℝ≥0∞) ^ d) ^ n)) *
          ((C : ℝ≥0∞) * (distFactor * rate ^ n)) := by gcongr
    _ = K0 * (((2 : ℝ≥0∞) ^ d * rate) ^ n) := by
        rw [mul_pow]
        simp only [K0]
        ring
    _ = K0 * momentRatio ^ n := by rw [hbase]
    _ = (C : ℝ≥0∞) * (ENNReal.ofReal ((d : ℝ) + 1)) ^ ((d : ℝ) + b) *
        (((3 * (2 * N + 1)) ^ d : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ (-b)) ^ n := by
        simp only [K0, distFactor, cardFactor, momentRatio]

private lemma measure_dyadicIncrement_gt_le
    (hX : ∀ i, AEMeasurable (X i) (P i)) (ha : 0 < a) (hb : 0 < b)
    (hmom : ∀ i s t, ∫⁻ ω, edist (X i ω s) (X i ω t) ^ a ∂P i ≤
      C * edist s t ^ ((d : ℝ) + b)) (N n : ℕ) (i : ι) :
    P i {ω | ((2 : ℝ≥0∞) ^ (-(b / (2 * a)))) ^ n < dyadicIncrement (d := d) N n (X i ω)}
      ≤ (C : ℝ≥0∞) * (ENNReal.ofReal ((d : ℝ) + 1)) ^ ((d : ℝ) + b) *
          (((3 * (2 * N + 1)) ^ d : ℕ) : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ (-(b / 2))) ^ n := by
  classical
  let θ : ℝ := b / (2 * a)
  let q : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-θ)
  let momentRatio : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-b)
  let markovRatio : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-(b / 2))
  let distFactor : ℝ≥0∞ := (ENNReal.ofReal ((d : ℝ) + 1)) ^ ((d : ℝ) + b)
  let cardFactor : ℝ≥0∞ := (((3 * (2 * N + 1)) ^ d : ℕ) : ℝ≥0∞)
  let K0 : ℝ≥0∞ := (C : ℝ≥0∞) * distFactor * cardFactor
  have hθpos : 0 < θ := by
    have : 0 < b / (2 * a) := by positivity
    exact this
  have hqpos : 0 < q := by
    dsimp only [q]
    exact ENNReal.rpow_pos (by norm_num : (0 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hq_ne_top : q ≠ ⊤ := by
    dsimp only [q]
    exact ENNReal.rpow_ne_top_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hqpow_pos : 0 < q ^ n := ENNReal.pow_pos hqpos n
  have hqpow_ne_top : q ^ n ≠ ⊤ := ENNReal.pow_ne_top hq_ne_top
  have hεpos : (q ^ n) ^ a ≠ 0 := by
    exact (ENNReal.rpow_pos hqpow_pos hqpow_ne_top).ne'
  have hεtop : (q ^ n) ^ a ≠ ⊤ := by
    exact ENNReal.rpow_ne_top_of_ne_zero hqpow_pos.ne' hqpow_ne_top
  have hmeas : AEMeasurable (fun ω : Ω i => dyadicIncrement (d := d) N n (X i ω) ^ a) (P i) := by
    have hM : AEMeasurable (fun ω : Ω i => dyadicIncrement (d := d) N n (X i ω)) (P i) :=
      (measurable_dyadicIncrement (d := d) (S := S) N n).comp_aemeasurable (hX i)
    exact (ENNReal.continuous_rpow_const (y := a)).measurable.comp_aemeasurable hM
  have hmarkov : (q ^ n) ^ a *
      P i {ω | (q ^ n) ^ a ≤ dyadicIncrement (d := d) N n (X i ω) ^ a} ≤
      K0 * momentRatio ^ n := by
    calc (q ^ n) ^ a *
        P i {ω | (q ^ n) ^ a ≤ dyadicIncrement (d := d) N n (X i ω) ^ a}
        ≤ ∫⁻ ω, dyadicIncrement (d := d) N n (X i ω) ^ a ∂P i :=
          mul_meas_ge_le_lintegral₀ hmeas ((q ^ n) ^ a)
      _ ≤ K0 * momentRatio ^ n := by
          have h := lintegral_dyadicIncrement_rpow_le hX hb hmom N n i
          simpa only [K0, distFactor, cardFactor, momentRatio] using h
  have hsubset : {ω : Ω i | q ^ n < dyadicIncrement (d := d) N n (X i ω)} ⊆
      {ω : Ω i | (q ^ n) ^ a ≤ dyadicIncrement (d := d) N n (X i ω) ^ a} := by
    intro ω hω
    exact (ENNReal.rpow_lt_rpow hω ha).le
  have hqa : q ^ a = markovRatio := by
    dsimp only [q, markovRatio, θ]
    calc ((2 : ℝ≥0∞) ^ (-(b / (2 * a)))) ^ a
        = (2 : ℝ≥0∞) ^ (-(b / (2 * a)) * a) := by
          rw [← ENNReal.rpow_mul]
      _ = (2 : ℝ≥0∞) ^ (-(b / 2)) := by
          congr 1
          field_simp
  have hqn_a : (q ^ n) ^ a = markovRatio ^ n := by
    calc (q ^ n) ^ a
        = (q ^ (n : ℝ)) ^ a := by rw [ENNReal.rpow_natCast]
      _ = q ^ ((n : ℝ) * a) := by rw [← ENNReal.rpow_mul]
      _ = (q ^ a) ^ (n : ℝ) := by rw [mul_comm (n : ℝ) a, ENNReal.rpow_mul]
      _ = markovRatio ^ (n : ℝ) := by rw [hqa]
      _ = markovRatio ^ n := by rw [ENNReal.rpow_natCast]
  have hmoment_decomp : momentRatio = markovRatio * markovRatio := by
    dsimp only [momentRatio, markovRatio]
    calc (2 : ℝ≥0∞) ^ (-b)
        = (2 : ℝ≥0∞) ^ (-(b / 2) + -(b / 2)) := by congr 1; ring
      _ = (2 : ℝ≥0∞) ^ (-(b / 2)) * (2 : ℝ≥0∞) ^ (-(b / 2)) := by
          rw [ENNReal.rpow_add (x := (2 : ℝ≥0∞)) (y := -(b / 2)) (z := -(b / 2))
            (by norm_num) (by norm_num)]
  have hmoment_pow : momentRatio ^ n = markovRatio ^ n * (q ^ n) ^ a := by
    rw [hmoment_decomp, mul_pow, hqn_a]
  have hcancel : P i {ω : Ω i | q ^ n < dyadicIncrement (d := d) N n (X i ω)} ≤
      K0 * markovRatio ^ n := by
    refine (ENNReal.mul_le_mul_iff_right hεpos hεtop).mp ?_
    calc (q ^ n) ^ a * P i {ω : Ω i | q ^ n < dyadicIncrement (d := d) N n (X i ω)}
        ≤ (q ^ n) ^ a * P i {ω : Ω i | (q ^ n) ^ a ≤
            dyadicIncrement (d := d) N n (X i ω) ^ a} := by
          gcongr
      _ ≤ K0 * momentRatio ^ n := hmarkov
      _ = (q ^ n) ^ a * (K0 * markovRatio ^ n) := by
          rw [hmoment_pow]
          ring
  dsimp only [q, markovRatio, K0, distFactor, cardFactor] at hcancel ⊢
  exact hcancel

/-- Step for [kallenberg2021], Theorem 23.7: tail estimate for the modulus of continuity on the cube
`[-N, N]^d` under the increment moment condition, uniformly in the index `i`. -/
private theorem measure_modulus_cube_gt_le
    (hX : ∀ i, AEMeasurable (X i) (P i)) (ha : 0 < a) (hb : 0 < b)
    (hmom : ∀ i s t, ∫⁻ ω, edist (X i ω s) (X i ω t) ^ a ∂P i ≤
      C * edist s t ^ ((d : ℝ) + b)) (N : ℕ) :
    ∃ K : ℝ≥0, ∀ (i : ι) (n : ℕ),
      P i {ω | 3 * (1 - ((2 : ℝ≥0∞) ^ (-(b / (2 * a)))))⁻¹ *
          ((2 : ℝ≥0∞) ^ (-(b / (2 * a)))) ^ n <
        modulusOfContinuityOn (euclideanClosedCube (d := d) N) (X i ω) ((1 / 2 : ℝ) ^ n)}
      ≤ (K : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (-(b / 2))) ^ n := by
  classical
  let θ : ℝ := b / (2 * a)
  let q : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-θ)
  let markovRatio : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-(b / 2))
  let distFactor : ℝ≥0∞ := (ENNReal.ofReal ((d : ℝ) + 1)) ^ ((d : ℝ) + b)
  let cardFactor : ℝ≥0∞ := (((3 * (2 * N + 1)) ^ d : ℕ) : ℝ≥0∞)
  let K0 : ℝ≥0∞ := (C : ℝ≥0∞) * distFactor * cardFactor
  have hθpos : 0 < θ := by
    have : 0 < b / (2 * a) := by positivity
    exact this
  have hqpos : 0 < q := by
    dsimp only [q]
    exact ENNReal.rpow_pos (by norm_num : (0 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hqlt : q < 1 := by
    dsimp only [q]
    exact ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ≥0∞) < 2)
      (neg_neg_of_pos hθpos)
  have hmrpos : 0 < markovRatio := by
    dsimp only [markovRatio]
    exact ENNReal.rpow_pos (by norm_num : (0 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hmrlt : markovRatio < 1 := by
    dsimp only [markovRatio]
    have hbhalf : 0 < b / 2 := by positivity
    exact ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ≥0∞) < 2)
      (neg_neg_of_pos hbhalf)
  have hgeompos : 0 < 1 - markovRatio := tsub_pos_of_lt hmrlt
  have hK0_ne_top : K0 ≠ ⊤ := by
    dsimp only [K0, distFactor, cardFactor]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
    · exact ENNReal.coe_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg
        (by have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith) ENNReal.ofReal_ne_top
    · exact ENNReal.coe_ne_top
  have hKfull_ne_top : K0 * (1 - markovRatio)⁻¹ ≠ ⊤ := by
    refine ENNReal.mul_ne_top hK0_ne_top ?_
    exact ENNReal.inv_ne_top.mpr hgeompos.ne'
  refine ⟨(K0 * (1 - markovRatio)⁻¹).toNNReal, fun i n => ?_⟩
  have hqsum : (∑' k : ℕ, q ^ (n + k)) = q ^ n * (1 - q)⁻¹ := by
    calc (∑' k : ℕ, q ^ (n + k))
        = ∑' k : ℕ, q ^ n * q ^ k := by
          congr 1 with k
          rw [pow_add]
      _ = q ^ n * ∑' k : ℕ, q ^ k := by rw [ENNReal.tsum_mul_left]
      _ = q ^ n * (1 - q)⁻¹ := by rw [ENNReal.tsum_geometric]
  have hmsub : {ω : Ω i | 3 * (1 - q)⁻¹ * q ^ n <
        modulusOfContinuityOn (euclideanClosedCube (d := d) N) (X i ω) ((1 / 2 : ℝ) ^ n)}
      ⊆ ⋃ k : ℕ, {ω : Ω i | q ^ (n + k) < dyadicIncrement (d := d) N (n + k) (X i ω)} := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_iUnion] at hnot
    simp only [not_exists, Set.mem_ofPred_eq, not_lt] at hnot
    have hMle : modulusOfContinuityOn (euclideanClosedCube (d := d) N) (X i ω) ((1 / 2 : ℝ) ^ n) ≤
        3 * (1 - q)⁻¹ * q ^ n := by
      calc modulusOfContinuityOn (euclideanClosedCube (d := d) N) (X i ω) ((1 / 2 : ℝ) ^ n)
          ≤ 3 * ∑' k : ℕ, dyadicIncrement (d := d) N (n + k) (X i ω) :=
            modulusOfContinuityOn_cube_le_tsum (X i ω) N n
        _ ≤ 3 * ∑' k : ℕ, q ^ (n + k) := by
            have h := ENNReal.tsum_le_tsum (f := fun k : ℕ =>
              dyadicIncrement (d := d) N (n + k) (X i ω))
              (g := fun k : ℕ => q ^ (n + k)) fun k => hnot k
            exact mul_le_mul_right h 3
        _ = 3 * (1 - q)⁻¹ * q ^ n := by
            rw [hqsum]
            ring
    exact hω.not_ge hMle
  have hmsum : (∑' k : ℕ, markovRatio ^ (n + k)) = markovRatio ^ n * (1 - markovRatio)⁻¹ := by
    calc (∑' k : ℕ, markovRatio ^ (n + k))
        = ∑' k : ℕ, markovRatio ^ n * markovRatio ^ k := by
          congr 1 with k
          rw [pow_add]
      _ = markovRatio ^ n * ∑' k : ℕ, markovRatio ^ k := by rw [ENNReal.tsum_mul_left]
      _ = markovRatio ^ n * (1 - markovRatio)⁻¹ := by rw [ENNReal.tsum_geometric]
  have htsum : (∑' k : ℕ, K0 * markovRatio ^ (n + k)) =
      K0 * markovRatio ^ n * (1 - markovRatio)⁻¹ := by
    rw [ENNReal.tsum_mul_left, hmsum]
    ring
  have hbound : P i {ω : Ω i | 3 * (1 - q)⁻¹ * q ^ n <
        modulusOfContinuityOn (euclideanClosedCube (d := d) N) (X i ω) ((1 / 2 : ℝ) ^ n)}
      ≤ K0 * markovRatio ^ n * (1 - markovRatio)⁻¹ := by
    calc P i {ω : Ω i | 3 * (1 - q)⁻¹ * q ^ n <
          modulusOfContinuityOn (euclideanClosedCube (d := d) N) (X i ω) ((1 / 2 : ℝ) ^ n)}
        ≤ P i (⋃ k : ℕ, {ω : Ω i | q ^ (n + k) <
            dyadicIncrement (d := d) N (n + k) (X i ω)}) := measure_mono hmsub
      _ ≤ ∑' k : ℕ, P i {ω : Ω i | q ^ (n + k) <
            dyadicIncrement (d := d) N (n + k) (X i ω)} := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, K0 * markovRatio ^ (n + k) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          have h := measure_dyadicIncrement_gt_le (X := X) (P := P) hX ha hb hmom N (n + k) i
          simpa only [K0, distFactor, cardFactor, markovRatio, θ, q] using h
      _ = K0 * markovRatio ^ n * (1 - markovRatio)⁻¹ := htsum
  have hcoetop : (((K0 * (1 - markovRatio)⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞) =
      K0 * (1 - markovRatio)⁻¹ := ENNReal.coe_toNNReal hKfull_ne_top
  dsimp only [q, markovRatio] at hbound ⊢
  rw [hcoetop]
  calc P i {ω : Ω i | 3 * (1 - (2 : ℝ≥0∞) ^ (-(b / (2 * a))))⁻¹ *
        ((2 : ℝ≥0∞) ^ (-(b / (2 * a)))) ^ n <
      modulusOfContinuityOn (euclideanClosedCube (d := d) N) (X i ω) ((1 / 2 : ℝ) ^ n)}
      ≤ K0 * ((2 : ℝ≥0∞) ^ (-(b / 2))) ^ n * (1 - (2 : ℝ≥0∞) ^ (-(b / 2)))⁻¹ := by
        exact hbound
    _ = K0 * (1 - (2 : ℝ≥0∞) ^ (-(b / 2)))⁻¹ * ((2 : ℝ≥0∞) ^ (-(b / 2))) ^ n := by
        ring

end MomentBound

section Targets

variable {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {d : ℕ}
  {X : ∀ i, Ω i → C(EuclideanSpace ℝ (Fin d), S)} {a b : ℝ} {C : ℝ≥0}

/-- [kallenberg2021], Theorem 23.7: under the increment moment condition, tightness of the time
marginals on a dense set implies tightness in `C(ℝ^d, S)`. -/
theorem isTightMeasureSet_continuousMap_of_lintegral_edist_rpow_le [CompleteSpace S] [SecondCountableTopology S]
    (hX : ∀ i, AEMeasurable (X i) (P i)) (ha : 0 < a) (hb : 0 < b)
    (hmom : ∀ i s t, ∫⁻ ω, edist (X i ω s) (X i ω t) ^ a ∂P i ≤ C * edist s t ^ ((d : ℝ) + b))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Dense A)
    (htight : ∀ t ∈ A, IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ X i ω t)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) := by
  classical
  rw [isTightMeasureSet_continuousMap_iff hA hX]
  refine ⟨htight, ?_⟩
  intro K hK
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨N, hKN⟩ := exists_subset_euclideanClosedCube (d := d) hK
  obtain ⟨Kc, hKc⟩ := measure_modulus_cube_gt_le (X := X) (P := P) hX ha hb hmom N
  let θ : ℝ := b / (2 * a)
  let q : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-θ)
  let rho : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-(b / 2))
  have hθpos : 0 < θ := by
    have : 0 < b / (2 * a) := by positivity
    exact this
  have hqlt : q < 1 := by
    dsimp only [q]
    exact ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ≥0∞) < 2)
      (neg_neg_of_pos hθpos)
  have hrholt : rho < 1 := by
    dsimp only [rho]
    have hbhalf : 0 < b / 2 := by positivity
    exact ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ≥0∞) < 2)
      (neg_neg_of_pos hbhalf)
  have hqfin : 3 * (1 - q)⁻¹ ≠ ⊤ := by
    have h1 : (1 - q) ≠ 0 := tsub_pos_of_lt hqlt |>.ne'
    have hne : (3 * (1 - q)⁻¹) ≠ ⊤ := by
      refine ENNReal.mul_ne_top (by norm_num) ?_
      exact ENNReal.inv_ne_top.mpr h1
    exact hne
  have hqtend : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hqlt
  have h1tend : Tendsto (fun n : ℕ => 3 * (1 - q)⁻¹ * q ^ n) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hqtend (a := 3 * (1 - q)⁻¹) (Or.inr hqfin)
    simpa using this
  have hrtend : Tendsto (fun n : ℕ => (Kc : ℝ≥0∞) * rho ^ n) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hrholt
    have := ENNReal.Tendsto.const_mul h (a := (Kc : ℝ≥0∞)) (Or.inr ENNReal.coe_ne_top)
    simpa using this
  have hev1 : ∀ᶠ n : ℕ in atTop, 3 * (1 - q)⁻¹ * q ^ n ≤ ε / 2 :=
    ENNReal.tendsto_nhds_zero.mp h1tend (ε / 2) (ENNReal.half_pos hε.ne')
  have hev2 : ∀ᶠ n : ℕ in atTop, (Kc : ℝ≥0∞) * rho ^ n ≤ ε / 2 :=
    ENNReal.tendsto_nhds_zero.mp hrtend (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity)] with h hh
  refine iSup_le fun i => ?_
  let w : Ω i → ℝ≥0∞ := fun ω =>
    modulusOfContinuityOn (euclideanClosedCube (d := d) N) (X i ω) ((1 / 2 : ℝ) ^ n)
  let bnd : ℝ≥0∞ := 3 * (1 - q)⁻¹ * q ^ n
  let B : Set (Ω i) := {ω | bnd < w ω}
  have hprob : P i B ≤ (Kc : ℝ≥0∞) * rho ^ n := by
    simpa only [B, w, bnd, q, rho, θ] using hKc i n
  have hpointgb : ∀ ω, min (w ω) 1 ≤ bnd + B.indicator (fun _ : Ω i => (1 : ℝ≥0∞)) ω := by
    intro ω
    by_cases hω : ω ∈ B
    · have hind : B.indicator (fun _ : Ω i => (1 : ℝ≥0∞)) ω = 1 := Set.indicator_of_mem hω _
      rw [hind]
      calc min (w ω) 1 ≤ 1 := min_le_right _ _
        _ ≤ bnd + 1 := le_add_left le_rfl
    · have hωb : w ω ≤ bnd := not_lt.mp hω
      have hind : B.indicator (fun _ : Ω i => (1 : ℝ≥0∞)) ω = 0 := Set.indicator_of_notMem hω _
      rw [hind, add_zero]
      exact (min_le_left _ _).trans hωb
  have hint : ∫⁻ ω, min (w ω) 1 ∂P i ≤ bnd + P i B := by
    calc ∫⁻ ω, min (w ω) 1 ∂P i
        ≤ ∫⁻ ω, bnd + B.indicator (fun _ : Ω i => (1 : ℝ≥0∞)) ω ∂P i := lintegral_mono hpointgb
      _ = ∫⁻ ω, bnd ∂P i +
            ∫⁻ ω, B.indicator (fun _ : Ω i => (1 : ℝ≥0∞)) ω ∂P i :=
          lintegral_add_left measurable_const _
      _ = bnd * P i Set.univ +
            ∫⁻ ω, B.indicator (fun _ : Ω i => (1 : ℝ≥0∞)) ω ∂P i := by
          rw [lintegral_const]
      _ = bnd + ∫⁻ ω, B.indicator (fun _ : Ω i => (1 : ℝ≥0∞)) ω ∂P i := by
          rw [measure_univ, mul_one]
      _ ≤ bnd + P i B := by
          gcongr
          exact lintegral_indicator_one_le B
  have hmono : ∀ ω, min (modulusOfContinuityOn K (X i ω) h) 1 ≤ min (w ω) 1 := by
    intro ω
    exact min_le_min (modulusOfContinuityOn_mono hKN hh.2.le) le_rfl
  calc ∫⁻ ω, min (modulusOfContinuityOn K (X i ω) h) 1 ∂P i
      ≤ ∫⁻ ω, min (w ω) 1 ∂P i := lintegral_mono hmono
    _ ≤ bnd + P i B := hint
    _ ≤ ε / 2 + ε / 2 := add_le_add hn1 (hprob.trans hn2)
    _ = ε := ENNReal.add_halves ε

private lemma eval_isTightMeasureSet_of_zero [ProperSpace S]
    (hX : ∀ i, AEMeasurable (X i) (P i)) (ha : 0 < a) (hb : 0 < b)
    (hmom : ∀ i s t, ∫⁻ ω, edist (X i ω s) (X i ω t) ^ a ∂P i ≤ C * edist s t ^ ((d : ℝ) + b))
    (htight0 : IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ X i ω (0 : EuclideanSpace ℝ (Fin d))))
    (t : EuclideanSpace ℝ (Fin d)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ X i ω t) := by
  classical
  have hmeas0 : ∀ i, AEMeasurable (fun ω ↦ X i ω (0 : EuclideanSpace ℝ (Fin d))) (P i) :=
    fun i => (ContinuousMap.measurable_eval (0 : EuclideanSpace ℝ (Fin d))).comp_aemeasurable (hX i)
  have hmeas_t : ∀ i, AEMeasurable (fun ω ↦ X i ω t) (P i) :=
    fun i => (ContinuousMap.measurable_eval t).comp_aemeasurable (hX i)
  by_cases hι : Nonempty ι
  · obtain ⟨i0⟩ := hι
    obtain ⟨ω0⟩ := nonempty_of_isProbabilityMeasure (P i0)
    let o : S := X i0 ω0 (0 : EuclideanSpace ℝ (Fin d))
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hεtop : ε = ⊤
    · exact ⟨∅, isCompact_empty, by simp [hεtop]⟩
    have hε2pos : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    have hε2ne0 : ε / 2 ≠ 0 := hε2pos.ne'
    have hε2top : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hεtop (by norm_num)
    have hinf0 := (isTightMeasureSet_range_map_iff (P := P)
      (ξ := fun i ω => X i ω (0 : EuclideanSpace ℝ (Fin d))) hmeas0).mp htight0
    have hlt : (⨅ (K : Set S) (_ : IsCompact K),
        ⨆ i, P i {ω | X i ω (0 : EuclideanSpace ℝ (Fin d)) ∉ K}) < ε / 2 := by
      rw [hinf0]
      exact hε2pos
    rw [iInf_lt_iff] at hlt
    obtain ⟨L, hLlt⟩ := hlt
    rw [iInf_lt_iff] at hLlt
    obtain ⟨hLcomp, hLle⟩ := hLlt
    have hLle' : ∀ i, P i {ω | X i ω (0 : EuclideanSpace ℝ (Fin d)) ∉ L} ≤ ε / 2 := fun i =>
      (le_iSup (fun i => P i {ω | X i ω (0 : EuclideanSpace ℝ (Fin d)) ∉ L}) i).trans hLle.le
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall o).1 hLcomp.isBounded
    let M : ℝ≥0∞ := (C : ℝ≥0∞) *
      edist (0 : EuclideanSpace ℝ (Fin d)) t ^ ((d : ℝ) + b)
    have hpExp : 0 ≤ (d : ℝ) + b := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
    have hed_ne_top : edist (0 : EuclideanSpace ℝ (Fin d)) t ≠ ⊤ := by
      rw [edist_dist]
      exact ENNReal.ofReal_ne_top
    have hM_ne_top : M ≠ ⊤ := by
      dsimp only [M]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hpExp hed_ne_top)
    have hc_ne_top : M / (ε / 2) ≠ ⊤ := ENNReal.div_ne_top hM_ne_top hε2ne0
    obtain ⟨R0, hR0⟩ := eventually_atTop.mp
      ((tendsto_rpow_atTop ha).eventually (eventually_ge_atTop (M / (ε / 2)).toReal))
    let R : ℝ := max R0 (max r 1)
    have hRr : r ≤ R := le_trans (le_max_left r 1) (le_max_right R0 _)
    have hR1 : 1 ≤ R := le_trans (le_max_right r 1) (le_max_right R0 _)
    have hDge : M / (ε / 2) ≤ (ENNReal.ofReal R) ^ a := by
      have hR0le : (M / (ε / 2)).toReal ≤ R ^ a := hR0 R (le_max_left _ _)
      calc M / (ε / 2) = ENNReal.ofReal (M / (ε / 2)).toReal :=
            (ENNReal.ofReal_toReal hc_ne_top).symm
        _ ≤ ENNReal.ofReal (R ^ a) := ENNReal.ofReal_le_ofReal hR0le
        _ = (ENNReal.ofReal R) ^ a :=
            (ENNReal.ofReal_rpow_of_nonneg (by linarith [hR1]) ha.le).symm
    refine ⟨Metric.closedBall o (2 * R), isCompact_closedBall o (2 * R), ?_⟩
    rintro μ ⟨i, rfl⟩
    have hsub : (fun ω => X i ω t) ⁻¹' (Metric.closedBall o (2 * R))ᶜ ⊆
        {ω | ENNReal.ofReal R < edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) o} ∪
          {ω | ENNReal.ofReal R < edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) (X i ω t)} := by
      intro ω hω
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have h1 : edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) o ≤ ENNReal.ofReal R :=
        not_lt.mp hnot.1
      have h2 : edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) (X i ω t) ≤ ENNReal.ofReal R :=
        not_lt.mp hnot.2
      have h3 : edist (X i ω t) o ≤ ENNReal.ofReal (2 * R) := by
        calc edist (X i ω t) o
            ≤ edist (X i ω t) (X i ω (0 : EuclideanSpace ℝ (Fin d))) +
                edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) o := edist_triangle _ _ _
          _ = edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) (X i ω t) +
                edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) o := by rw [edist_comm]
          _ ≤ ENNReal.ofReal R + ENNReal.ofReal R := add_le_add h2 h1
          _ = ENNReal.ofReal (2 * R) := by
              rw [← ENNReal.ofReal_add (by linarith [hR1]) (by linarith [hR1])]
              ring_nf
      have hdist : dist (X i ω t) o ≤ 2 * R := by
        rw [edist_dist] at h3
        exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hR1])).mp h3
      exact hω (Metric.mem_closedBall.mpr hdist)
    have hfirst : P i {ω | ENNReal.ofReal R <
        edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) o} ≤ ε / 2 := by
      refine (measure_mono ?_).trans (hLle' i)
      intro ω hω
      by_contra hnot
      have hmemL : X i ω (0 : EuclideanSpace ℝ (Fin d)) ∈ L := not_not.mp hnot
      have hdistL : dist (X i ω (0 : EuclideanSpace ℝ (Fin d))) o ≤ r :=
        Metric.mem_closedBall.mp (hr hmemL)
      have hdistR : dist (X i ω (0 : EuclideanSpace ℝ (Fin d))) o ≤ R := hdistL.trans hRr
      have hle : edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) o ≤ ENNReal.ofReal R := by
        rw [edist_dist]
        exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hR1])).mpr hdistR
      exact hω.not_ge hle
    have hsecond : P i {ω | ENNReal.ofReal R <
        edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) (X i ω t)} ≤ ε / 2 := by
      let D : ℝ≥0∞ := (ENNReal.ofReal R) ^ a
      have hofRpos : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.mpr (by linarith [hR1])
      have hofRtop : ENNReal.ofReal R ≠ ⊤ := ENNReal.ofReal_ne_top
      have hDpos : 0 < D := ENNReal.rpow_pos hofRpos hofRtop
      have hDne0 : D ≠ 0 := hDpos.ne'
      have hDtop : D ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hofRpos.ne' hofRtop
      have hmeas_f : AEMeasurable (fun ω : Ω i =>
          edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) (X i ω t) ^ a) (P i) := by
        exact (ENNReal.continuous_rpow_const (y := a)).measurable.comp_aemeasurable
          ((hmeas0 i).edist (hmeas_t i))
      have hsubset : {ω : Ω i | ENNReal.ofReal R <
            edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) (X i ω t)} ⊆
          {ω : Ω i | D ≤ edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) (X i ω t) ^ a} := by
        intro ω hω
        exact (ENNReal.rpow_le_rpow hω.le ha.le)
      have hboundD : D * P i {ω : Ω i | ENNReal.ofReal R <
            edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) (X i ω t)} ≤ M := by
        calc D * P i {ω : Ω i | ENNReal.ofReal R <
              edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) (X i ω t)}
            ≤ D * P i {ω : Ω i | D ≤
                edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) (X i ω t) ^ a} :=
              mul_le_mul_right (measure_mono hsubset) D
          _ ≤ ∫⁻ ω, edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) (X i ω t) ^ a ∂P i :=
              mul_meas_ge_le_lintegral₀ hmeas_f D
          _ ≤ M := by simpa only [M] using hmom i 0 t
      have hle_div : P i {ω : Ω i | ENNReal.ofReal R <
            edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) (X i ω t)} ≤ M / D := by
        refine (ENNReal.le_div_iff_mul_le (Or.inl hDne0) (Or.inl hDtop)).mpr ?_
        simpa [mul_comm] using hboundD
      have hMle : M ≤ (ε / 2) * D := by
        calc M = (M / (ε / 2)) * (ε / 2) := by
              rw [ENNReal.div_mul_cancel hε2ne0 hε2top]
          _ ≤ D * (ε / 2) := by gcongr
          _ = (ε / 2) * D := by rw [mul_comm]
      have hMD : M / D ≤ ε / 2 :=
        (ENNReal.div_le_iff hDne0 hDtop).mpr hMle
      exact hle_div.trans hMD
    calc (P i).map (fun ω => X i ω t) (Metric.closedBall o (2 * R))ᶜ
        = P i ((fun ω => X i ω t) ⁻¹' (Metric.closedBall o (2 * R))ᶜ) := by
            rw [Measure.map_apply_of_aemeasurable (hmeas_t i)
              (Metric.isClosed_closedBall.measurableSet.compl)]
      _ ≤ P i ({ω | ENNReal.ofReal R < edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) o} ∪
            {ω | ENNReal.ofReal R <
              edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) (X i ω t)}) := measure_mono hsub
      _ ≤ P i {ω | ENNReal.ofReal R < edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) o} +
            P i {ω | ENNReal.ofReal R <
              edist (X i ω (0 : EuclideanSpace ℝ (Fin d))) (X i ω t)} := measure_union_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hfirst hsecond
      _ = ε := ENNReal.add_halves ε
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    exact ⟨∅, isCompact_empty, by simp⟩

/-- [kallenberg2021], Theorem 23.7, when the closed balls of `S` are compact: tightness of the
time-zero marginals and the increment moment condition imply tightness in `C(ℝ^d, S)`. -/
theorem isTightMeasureSet_continuousMap_of_lintegral_edist_rpow_le_of_properSpace [ProperSpace S]
    (hX : ∀ i, AEMeasurable (X i) (P i)) (ha : 0 < a) (hb : 0 < b)
    (hmom : ∀ i s t, ∫⁻ ω, edist (X i ω s) (X i ω t) ^ a ∂P i ≤ C * edist s t ^ ((d : ℝ) + b))
    (htight : IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ X i ω 0)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) := by
  refine isTightMeasureSet_continuousMap_of_lintegral_edist_rpow_le (A := Set.univ)
    (hA := dense_univ) hX ha hb hmom ?_
  intro t ht
  exact eval_isTightMeasureSet_of_zero hX ha hb hmom htight t

end Targets

end Kallenberg.Internal.FunctionalConvergence
