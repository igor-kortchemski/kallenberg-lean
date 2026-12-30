/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.ExchangeableLimits
public import Kallenberg.Internal.Exchangeability.PairTightness
-- `import all` for the private `isExchangeableProcessDirectedBy_congr`
import all Kallenberg.Internal.Exchangeability.PairTightness
public import Kallenberg.Internal.Exchangeability.BridgePaths
public import Kallenberg.Internal.Exchangeability.AtomTruncation
public import Kallenberg.Internal.Exchangeability.UniformJumpConvergence
-- `import all` for the private `tendsto_indicator_Iic_nhdsGT`, `tendsto_indicator_Iic_nhdsLT`
import all Kallenberg.Internal.Exchangeability.UniformJumpConvergence
public import Kallenberg.Internal.Exchangeability.ScalarBridgeRepresentation
public import Kallenberg.Internal.Exchangeability.SparreAndersenIdentity
-- `import all` for the private `aemeasurable_fin_family_of_isExchangeable`
import all Kallenberg.Internal.Exchangeability.SparreAndersenIdentity
public import Kallenberg.Internal.Exchangeability.GridPaths
-- `import all` for the private `measurableSet_sort_eq`
import all Kallenberg.Internal.Exchangeability.GridPaths
public import Kallenberg.Internal.Exchangeability.PairRecovery
public import Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks
public import Kallenberg.FunctionalConvergence.SkorohodSpace
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Sample at independent uniform times

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.SamplingLimits`.

The entries of an exchangeable row are the jumps of two processes on an extension of the probability
space: at independent uniform times, and, in the order of these times, at the points of the grid.
The first process is directed by the pair of the row, and the second one has the law of the partial
sums of the row. An increasing bijection of `[0, 1]` matches the jumps, except the last one, which
is at time `1` on the grid. So the two paths are close, in probability, when the entries of the row
are uniformly small in probability. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability.UniformRows

/-! ### Alignment of the jumps -/

section Alignment

/-- Jumps `x j` at the times `v 0 < ⋯ < v k` close to the grid: a time change close to the identity
moves all the jumps but the last one to the grid. -/
private lemma exists_orderIso_grid {k : ℕ} (x : Fin (k + 1) → ℝ) {v : Fin (k + 1) → I} (hv : StrictMono v) (h0 : 0 < v 0)
    (h1 : v (Fin.last k) < 1) {ε : ℝ} (hε : 0 ≤ ε) (hd : ∀ j, |(v j : ℝ) - ((j.val : ℝ) + 1) / (k + 1 : ℕ)| ≤ ε) :
    ∃ φ : I ≃o I, ∀ t, dist (φ t) t ≤ ε + 1 / (k + 1 : ℕ) ∧
      |gridPartialSum x (φ t) - ∑ j, x j * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (v j)| ≤ |x (Fin.last k)| := by
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  let a : Fin (k + 1 + 1) → I := Fin.cons 0 (Fin.snoc (α := fun _ ↦ I) (fun i : Fin k ↦ v i.castSucc) 1)
  have ha0 : a 0 = 0 := rfl
  have hal : a (Fin.last k).succ = 1 := by simp only [a, Fin.cons_succ, Fin.snoc_last]
  have hac (i : Fin k) : a i.castSucc.succ = v i.castSucc := by simp only [a, Fin.cons_succ, Fin.snoc_castSucc]
  have hlt (i : Fin (k + 1)) : a i.castSucc < v i := by
    induction i using Fin.cases with
    | zero => exact h0
    | succ i =>
      rw [← Fin.succ_castSucc, hac]
      exact hv i.castSucc_lt_succ
  have hle (i : Fin (k + 1)) : v i ≤ a i.succ := by
    induction i using Fin.lastCases with
    | last => rw [hal]; exact h1.le
    | cast i => rw [hac]
  have ha : StrictMono a := Fin.strictMono_iff_lt_succ.2 fun i ↦ (hlt i).trans_le (hle i)
  have had (i : Fin (k + 1 + 1)) : |(a i : ℝ) - (i.val : ℝ) / (k + 1 : ℕ)| ≤ ε := by
    induction i using Fin.cases with
    | zero => simpa [ha0] using hε
    | succ i =>
      induction i using Fin.lastCases with
      | last =>
        rw [hal, Fin.val_succ, Fin.val_last, div_self hk.ne', Set.Icc.coe_one, sub_self, abs_zero]
        exact hε
      | cast i =>
        rw [hac, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        exact hd i.castSucc
  obtain ⟨φ, hφ, hφd⟩ := GridPaths.align a ha ha0 (by rw [← Fin.succ_last]; exact hal) had
  refine ⟨φ, fun t ↦ ⟨hφd t, ?_⟩⟩
  have hterm (j : Fin k) : (if ((j.castSucc : ℕ) : ℝ) + 1 ≤ (k + 1 : ℕ) * (φ t : ℝ) then x j.castSucc else 0) =
      x j.castSucc * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (v j.castSucc) := by
    have h2 : (φ (v j.castSucc) : ℝ) = (((j.castSucc : ℕ) : ℝ) + 1) / (k + 1 : ℕ) := by
      rw [← hac, hφ, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hiff : v j.castSucc ∈ Set.Iic t ↔ ((j.castSucc : ℕ) : ℝ) + 1 ≤ (k + 1 : ℕ) * (φ t : ℝ) := by
      rw [Set.mem_Iic, ← φ.le_iff_le, ← Subtype.coe_le_coe, h2, div_le_iff₀' hk]
    by_cases h : ((j.castSucc : ℕ) : ℝ) + 1 ≤ (k + 1 : ℕ) * (φ t : ℝ)
    · rw [ite_eq_left h, Set.indicator_of_mem (hiff.2 h), mul_one]
    · rw [ite_eq_right h, Set.indicator_of_notMem (fun h' ↦ h (hiff.1 h')), mul_zero]
  rw [gridPartialSum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_congr rfl fun j _ ↦ hterm j, add_sub_add_left_eq_sub]
  by_cases h : v (Fin.last k) ∈ Set.Iic t
  · rw [Set.indicator_of_mem h, mul_one]
    split_ifs <;> simp
  · rw [Set.indicator_of_notMem h, mul_zero, sub_zero]
    split_ifs <;> simp

end Alignment

/-! ### The two paths -/

section Paths

variable {m : ℕ}

/-- The numbers `x j`, continued by zeros. -/
private def pad (x : Fin m → ℝ) (j : ℕ) : ℝ := if h : j < m then x ⟨j, h⟩ else 0

private lemma measurable_pad : Measurable (pad : (Fin m → ℝ) → ℕ → ℝ) := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  by_cases h : j < m
  · simp only [pad, h, dite_true]
    exact measurable_pi_apply _
  · simp only [pad, h, dite_false]
    exact measurable_const

private lemma summable_sq_pad (x : Fin m → ℝ) : Summable fun j ↦ pad x j ^ 2 := by
  refine summable_of_ne_finset_zero (s := Finset.range m) fun j hj ↦ ?_
  have h : ¬ j < m := fun h ↦ hj (Finset.mem_range.2 h)
  simp [pad, h]

/-- The path with the jumps `x j` at the times `r j`, for `j < m`. -/
private noncomputable def jumpPath (x : Fin m → ℝ) (r : ℕ → I) : CadlagMap I ℝ where
  toFun t := ∑ j : Fin m, x j * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (r j)
  isCadlag_toFun := ⟨fun t ↦ tendsto_finsetSum _ fun j _ ↦ (tendsto_indicator_Iic_nhdsGT (r j) t).const_mul (x j),
    fun t ↦ ⟨_, tendsto_finsetSum _ fun j _ ↦ (tendsto_indicator_Iic_nhdsLT (r j) t).const_mul (x j)⟩⟩

private lemma jumpPath_apply (x : Fin m → ℝ) (r : ℕ → I) (t : I) :
    jumpPath x r t = ∑ j : Fin m, x j * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (r j) := rfl

/-- The partial sums of the centered jump series of finitely many jumps are constant from the number
of the jumps on. -/
private lemma sum_mul_add_centeredJumpSum_pad (x : Fin m → ℝ) (r : ℕ → I) {n : ℕ} (hn : m ≤ n) (t : I) :
    (∑ j, x j) * t + centeredJumpSum (pad x) r n t = jumpPath x r t := by
  have h1 : centeredJumpSum (pad x) r n t = ∑ j : Fin m, ((Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (r j) - t) * x j := by
    rw [centeredJumpSum, ← Finset.sum_subset (Finset.range_mono hn) fun j _ hj ↦ ?_, Finset.sum_range]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [pad]
    · have h : ¬ j < m := fun h ↦ hj (Finset.mem_range.2 h)
      simp [pad, h]
  rw [h1, jumpPath_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The numbers `x j` in the order of the times `r j`. -/
private noncomputable def sortedRow(x : Fin m → ℝ) (r : ℕ → I) (j : Fin m) : ℝ := x (Tuple.sort (fun i : Fin m ↦ r i) j)

private lemma measurable_sortedRow : Measurable fun p : (Fin m → ℝ) × (ℕ → I) ↦ sortedRow p.1 p.2 := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  have h : (fun p : (Fin m → ℝ) × (ℕ → I) ↦ sortedRow p.1 p.2 j) = fun p ↦ ∑ π : Equiv.Perm (Fin m),
      (Prod.snd ⁻¹' {r : ℕ → I | π = Tuple.sort fun i : Fin m ↦ r i}).indicator (fun p : (Fin m → ℝ) × (ℕ → I) ↦ p.1 (π j)) p := by
    funext p
    rw [Finset.sum_eq_single (Tuple.sort fun i : Fin m ↦ p.2 i)]
    · rw [Set.indicator_of_mem (by simp)]
      rfl
    · exact fun π _ hπ ↦ Set.indicator_of_notMem (s := Prod.snd ⁻¹' {r : ℕ → I | π = Tuple.sort fun i : Fin m ↦ r i}) hπ _
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [h]
  refine Finset.measurable_fun_sum _ fun π _ ↦ Measurable.indicator (by fun_prop) (measurable_snd ?_)
  exact measurableSet_sort_eq (τ := fun i (r : ℕ → I) ↦ r i) (fun i ↦ measurable_pi_apply i) π

/-- Jumps at distinct times in `(0, 1)` whose order statistics are close to the grid: the path of
the jumps and the partial sums of the sorted jumps differ, up to a time change close to the
identity, by at most the last jump. -/
private lemma exists_orderIso_sortedRow (hm : 0 < m) (x : Fin m → ℝ) {r : ℕ → I} (hr : Function.Injective r) (h0 : ∀ j, r j ≠ 0)
    (h1 : ∀ j, r j ≠ 1) {ε η : ℝ} (hε : 0 ≤ ε)
    (hd : ∀ j : Fin m, |(r (Tuple.sort (fun i : Fin m ↦ r i) j) : ℝ) - ((j.val : ℝ) + 1) / m| ≤ ε)
    (hη : |sortedRow x r ⟨m - 1, Nat.sub_lt hm one_pos⟩| ≤ η) :
    ∃ φ : I ≃o I, ∀ t, dist (φ t) t ≤ ε + 1 / m ∧ |gridPartialSum (sortedRow x r) (φ t) - jumpPath x r t| ≤ η := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  set s := Tuple.sort fun i : Fin (k + 1) ↦ r i with hs
  have hv : StrictMono fun j ↦ r (s j) := (Tuple.monotone_sort fun i : Fin (k + 1) ↦ r i).strictMono_of_injective
    (hr.comp (Fin.val_injective.comp s.injective))
  obtain ⟨φ, hφ⟩ := exists_orderIso_grid (sortedRow x r) hv (unitInterval.pos_iff_ne_zero.2 (h0 _))
    (unitInterval.lt_one_iff_ne_one.2 (h1 _)) hε hd
  refine ⟨φ, fun t ↦ ⟨(hφ t).1, ?_⟩⟩
  have h2 : jumpPath x r t = ∑ j, sortedRow x r j * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (r (s j)) := by
    rw [jumpPath_apply, ← Equiv.sum_comp s]
    rfl
  rw [h2]
  exact (hφ t).2.trans hη

end Paths

/-! ### One row -/

section Row

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} {mS : MeasurableSpace S} {P : Measure Ω} {R : Measure S} {m : ℕ}

/-- An exchangeable row, sorted by independent random times, has the same law. -/
private lemma map_sortedRow [IsProbabilityMeasure P] [IsProbabilityMeasure R] {x : Ω → Fin m → ℝ} (hx : Measurable x)
    (hex : ∀ π : Equiv.Perm (Fin m), P.map (fun ω j ↦ x ω (π j)) = P.map x) {τ : S → ℕ → I} (hτ : Measurable τ) :
    (P.prod R).map (fun p ↦ sortedRow (x p.1) (τ p.2)) = P.map x := by
  have hg : Measurable fun p : Ω × S ↦ sortedRow (x p.1) (τ p.2) :=
    measurable_sortedRow.comp ((hx.comp measurable_fst).prodMk (hτ.comp measurable_snd))
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hg hA, Measure.prod_apply_symm (hg hA)]
  have h (s : S) : P ((fun ω ↦ (ω, s)) ⁻¹' ((fun p : Ω × S ↦ sortedRow (x p.1) (τ p.2)) ⁻¹' A)) = P.map x A := by
    have hπ : Measurable fun ω j ↦ x ω (Tuple.sort (fun i : Fin m ↦ τ s i) j) :=
      measurable_pi_iff.2 fun j ↦ (measurable_pi_apply _).comp hx
    rw [← hex (Tuple.sort fun i : Fin m ↦ τ s i), Measure.map_apply hπ hA]
    rfl
  simp only [h, lintegral_const, measure_univ, mul_one]

/-- The jumps of a row at independent uniform times form a process directed by the pair of the row.
-/
private lemma directedBy_jumpPath {Ω : Type u} {S : Type} {mΩ : MeasurableSpace Ω} {mS : MeasurableSpace S} {P : Measure Ω} {R : Measure S}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {x : Ω → Fin m → ℝ} (hx : Measurable x) {B : S → C(I, ℝ)} {τ : S → ℕ → I}
    (hBm : Measurable B) (hτm : Measurable τ) (hB : IsBrownianBridgeReal (fun t s ↦ B s t) R) (hτ : IsUniformFamily (fun j s ↦ τ s j) R)
    (hi : IndepFun (fun s t ↦ B s t) (fun s j ↦ τ s j) R) :
    IsExchangeableProcessDirectedBy (fun t (p : Ω × S) ↦ jumpPath (x p.1) (τ p.2) t) (fun p ↦ ∑ j, x p.1 j)
      (fun p ↦ squareWeightedAtoms (x p.1)) (P.prod R) := by
  have hsys := isBridgeJumpSystem_prod (P := P) (P₁ := R) (α := fun ω ↦ ∑ j, x ω j) (σ := fun _ ↦ 0) (β := fun j ω ↦ pad (x ω) j)
    (Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).comp hx) measurable_const
    (fun j ↦ (measurable_pi_apply j).comp (measurable_pad.comp hx)) (ae_of_all _ fun ω ↦ summable_sq_pad (x ω)) hBm hτm hB hτ hi
  have hrep : IsBridgeJumpRepresentation (fun t (p : Ω × S) ↦ jumpPath (x p.1) (τ p.2) t) (fun p ↦ ∑ j, x p.1 j) (fun _ ↦ 0)
      (fun j p ↦ pad (x p.1) j) (fun t p ↦ B p.2 t) (fun j p ↦ τ p.2 j) (P.prod R) := by
    refine ⟨hsys, ae_of_all _ fun p U hU ↦ ?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn t
    have h := sum_mul_add_centeredJumpSum_pad (x p.1) (τ p.2) hn t
    rw [zero_mul, add_zero]
    exact h ▸ refl_mem_uniformity hU
  have h := isExchangeableProcessDirectedBy_of_isBridgeJumpRepresentation hrep
  have hν : (fun p : Ω × S ↦ bridgeJumpMeasure 0 fun j ↦ pad (x p.1) j) = fun p ↦ squareWeightedAtoms (x p.1) :=
    funext fun p ↦ (squareWeightedAtoms_eq_bridgeJumpMeasure_and_measure_univ (x p.1)).1.symm
  rwa [hν] at h

/-- The two paths of a row are far from each other only if an order statistic of the times is far
from the grid, or if the last jump is large. -/
private lemma measure_not_exists_orderIso_le [IsProbabilityMeasure P] [IsProbabilityMeasure R] {x : Ω → Fin m → ℝ} (hx : Measurable x)
    (hex : ∀ π : Equiv.Perm (Fin m), P.map (fun ω j ↦ x ω (π j)) = P.map x) {τ : S → ℕ → I} (hτm : Measurable τ)
    (hτ : IsUniformFamily (fun j s ↦ τ s j) R) {F : (Fin m → ℝ) → CadlagMap I ℝ} (hF : ∀ y t, F y t = gridPartialSum y t) (hm : 0 < m) {δ : ℝ}
    (hδ : 0 < δ) (hmδ : 1 / (m : ℝ) ≤ δ / 2) :
    P.prod R {p | ¬ ∃ φ : I ≃o I, ∀ t, dist (φ t) t ≤ δ ∧ |F (sortedRow (x p.1) (τ p.2)) (φ t) - jumpPath (x p.1) (τ p.2) t| ≤ δ} ≤
      R {s | ∃ j : Fin m, δ / 2 < |(τ s (Tuple.sort (fun i : Fin m ↦ τ s i) j) : ℝ) - ((j.val : ℝ) + 1) / m|} +
        ⨆ j : Fin m, P {ω | δ < |x ω j|} := by
  set A : Set S := {s | ∃ j : Fin m, δ / 2 < |(τ s (Tuple.sort (fun i : Fin m ↦ τ s i) j) : ℝ) - ((j.val : ℝ) + 1) / m|}
  let l : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
  have hA : P.prod R (Set.univ ×ˢ A) = R A := by rw [Measure.prod_prod, measure_univ, one_mul]
  have hC : MeasurableSet {y : Fin m → ℝ | δ < |y l|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply l))
  have hg : Measurable fun p : Ω × S ↦ sortedRow (x p.1) (τ p.2) :=
    measurable_sortedRow.comp ((hx.comp measurable_fst).prodMk (hτm.comp measurable_snd))
  have hlast : P.prod R {p | δ < |sortedRow (x p.1) (τ p.2) l|} ≤ ⨆ j : Fin m, P {ω | δ < |x ω j|} := by
    have h := congrArg (fun μ ↦ μ {y : Fin m → ℝ | δ < |y l|}) (map_sortedRow (P := P) (R := R) hx hex hτm)
    simp only [Measure.map_apply hg hC, Measure.map_apply hx hC] at h
    exact h.trans_le (le_iSup (fun j : Fin m ↦ P {ω | δ < |x ω j|}) l)
  rw [← hA]
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add_right hlast _))
  have hsnd {q : S → Prop} (h : ∀ᵐ s ∂R, q s) : ∀ᵐ p ∂P.prod R, q p.2 := measurePreserving_snd.quasiMeasurePreserving.ae h
  filter_upwards [hsnd (ae_injective_of_isUniformFamily hτ), hsnd (ae_forall_ne_of_isUniformFamily hτ 0),
    hsnd (ae_forall_ne_of_isUniformFamily hτ 1)] with p hinj h0 h1 hp
  by_contra hn
  simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, true_and, not_or] at hn
  obtain ⟨hn1, hn2⟩ := hn
  have hn1' : ∀ j : Fin m, |(τ p.2 (Tuple.sort (fun i : Fin m ↦ τ p.2 i) j) : ℝ) - ((j.val : ℝ) + 1) / m| ≤ δ / 2 :=
    fun j ↦ not_lt.1 fun h ↦ hn1 ⟨j, h⟩
  obtain ⟨φ, hφ⟩ := exists_orderIso_sortedRow hm (x p.1) hinj h0 h1 (half_pos hδ).le hn1' (not_lt.1 hn2)
  refine hp ⟨φ, fun t ↦ ⟨(hφ t).1.trans (by linarith), ?_⟩⟩
  rw [hF]
  exact (hφ t).2

end Row

/-! ### The coupling -/

/-- Let `X n` be the process of the partial sums on the grid of an exchangeable row `ξ n j`,
`j < m n`, where `m n → ∞` and where the entries are uniformly small in probability. On some
extensions of the probability spaces there are processes `G n` with the law of `X n`, and processes
`Y n` that are exchangeable and directed by the pairs `(∑_j ξ_{nj}, ∑_j ξ_{nj}² δ_{ξ_{nj}})`, such
that `G n` and `Y n` are close in probability, up to a time change close to the identity. -/
theorem couple {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → CadlagMap I ℝ} {m : ℕ → ℕ} {ξ : ∀ n, Fin (m n) → Ω n → ℝ} (hξ : ∀ n, IsExchangeable (ξ n) (P n))
    (hm : Tendsto m atTop atTop) (hX : ∀ n, ∀ᵐ ω ∂P n, ∀ t, X n ω t = gridPartialSum (fun j ↦ ξ n j ω) t)
    (hs : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ⨆ j : Fin (m n), P n {w | ε < |ξ n j w|}) atTop (𝓝 0)) :
    ∃ (Λ : ℕ → Type u) (_ : ∀ n, MeasurableSpace (Λ n)) (Q : ∀ n, Measure (Λ n)) (_ : ∀ n, IsProbabilityMeasure (Q n)) (π : ∀ n, Λ n → Ω n)
      (G Y : ∀ n, Λ n → CadlagMap I ℝ), (∀ n, MeasurePreserving (π n) (Q n) (P n)) ∧ (∀ n, IdentDistrib (G n) (X n) (Q n) (P n)) ∧
        (∀ n, IsExchangeableProcessDirectedBy (fun t w ↦ Y n w t) (fun w ↦ ∑ j, ξ n j (π n w))
          (fun w ↦ squareWeightedAtoms fun j ↦ ξ n j (π n w)) (Q n)) ∧
        ∀ δ : ℝ, 0 < δ →
          Tendsto (fun n ↦ Q n {w | ¬ ∃ φ : I ≃o I, ∀ t, dist (φ t) t ≤ δ ∧ |G n w (φ t) - Y n w t| ≤ δ}) atTop (𝓝 0) := by
  obtain ⟨S, mS, R, B, τ, hR, hBm, hτm, hB, hτ, hi⟩ := exists_isBrownianBridgeReal_isUniformFamily_indepFun
  have hξm (n : ℕ) : AEMeasurable (fun ω j ↦ ξ n j ω) (P n) := aemeasurable_fin_family_of_isExchangeable (hξ n)
  let x (n : ℕ) : Ω n → Fin (m n) → ℝ := (hξm n).mk
  have hx (n : ℕ) : Measurable (x n) := (hξm n).measurable_mk
  have hxξ (n : ℕ) : (fun ω j ↦ ξ n j ω) =ᵐ[P n] x n := (hξm n).ae_eq_mk
  have hex (n : ℕ) (π : Equiv.Perm (Fin (m n))) : (P n).map (fun ω j ↦ x n ω (π j)) = (P n).map (x n) := by
    have h1 : (fun ω j ↦ ξ n (π j) ω) =ᵐ[P n] fun ω j ↦ x n ω (π j) := by
      filter_upwards [hxξ n] with ω hω
      exact funext fun j ↦ congrFun hω (π j)
    rw [← Measure.map_congr h1, ← Measure.map_congr (hxξ n)]
    exact (hξ n _ ⟨π, rfl⟩ _ ⟨Equiv.refl _, rfl⟩).map_eq
  choose F hFm hF using fun n ↦ (exists_measurable_cadlagMap_eq_gridPartialSum (m n)).1
  refine ⟨fun n ↦ Ω n × S, fun n ↦ inferInstance, fun n ↦ (P n).prod R, fun n ↦ inferInstance, fun n ↦ Prod.fst,
    fun n p ↦ F n (sortedRow (x n p.1) (τ p.2)), fun n p ↦ jumpPath (x n p.1) (τ p.2), fun n ↦ measurePreserving_fst, fun n ↦ ?_, fun n ↦ ?_,
    fun δ hδ ↦ ?_⟩
  · have hg : Measurable fun p : Ω n × S ↦ sortedRow (x n p.1) (τ p.2) :=
      measurable_sortedRow.comp (((hx n).comp measurable_fst).prodMk (hτm.comp measurable_snd))
    have h1 : IdentDistrib (fun p : Ω n × S ↦ sortedRow (x n p.1) (τ p.2)) (x n) ((P n).prod R) (P n) :=
      ⟨hg.aemeasurable, (hx n).aemeasurable, map_sortedRow (hx n) (hex n) hτm⟩
    have h2 : F n ∘ x n =ᵐ[P n] X n := by
      filter_upwards [hX n, hxξ n] with ω h3 h4
      refine CadlagMap.ext fun t ↦ ?_
      rw [h3 t, h4]
      exact hF n _ t
    exact (h1.comp (hFm n)).trans (IdentDistrib.of_ae_eq ((hFm n).comp (hx n)).aemeasurable h2)
  · have h1 : ∀ᵐ p ∂(P n).prod R, (fun j ↦ ξ n j p.1) = x n p.1 := measurePreserving_fst.quasiMeasurePreserving.ae (hxξ n)
    refine PairTightness.isExchangeableProcessDirectedBy_congr
      (directedBy_jumpPath (hx n) hBm hτm hB hτ hi) (fun _ ↦ EventuallyEq.rfl) ?_ ?_
    · filter_upwards [h1] with p hp
      rw [← hp]
    · filter_upwards [h1] with p hp
      rw [← hp]
  · have h1 := ((GridPaths.ranks hτ (δ / 2) (half_pos hδ)).comp hm).add (hs δ hδ)
    rw [add_zero] at h1
    have h2 : Tendsto (fun n ↦ 1 / (m n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat.comp hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hm.eventually_gt_atTop 0, h2.eventually_le_const (half_pos hδ)] with n hn hnδ
    have h3 (j : Fin (m n)) : P n {ω | δ < |x n ω j|} = P n {ω | δ < |ξ n j ω|} := by
      refine measure_congr ?_
      filter_upwards [hxξ n] with ω hω
      exact congrArg (fun y : Fin (m n) → ℝ ↦ δ < |y j|) hω.symm
    have h4 := measure_not_exists_orderIso_le (hx n) (hex n) hτm hτ (hF n) hn hδ hnδ
    simp only [h3] at h4
    exact h4

end Kallenberg.Internal.Exchangeability.UniformRows
