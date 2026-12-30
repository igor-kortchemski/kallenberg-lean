/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Kallenberg.Internal.Process.DistributionFunctions
public import Kallenberg.Internal.Process.Digits
public import Kallenberg.Internal.Process.HewittSavage
public import Kallenberg.Internal.Process.Regularity

/-! # Distribution functions, permutation invariance and regular versions

[kallenberg2021], 4.3, 4.15, 4.17, 4.20, 4.23 to 4.26.

Defines the permutation-invariant σ-field on sequences and the increment of a function over a box.

Conventions: the indices `1, 2, …` of the book become `0, 1, …`. The book's `ℝ^d` is `Fin d → ℝ`
(product order, product topology, sup metric). The book's box `(x, y]` is
`Set.univ.pi fun k ↦ Set.Ioc (x k) (y k)`, not `Set.Ioc x y` for the product order, and the book's
`x < y` is `∀ k, x k < y k`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

/-! ## The permutation-invariant σ-field (for 4.15, 4.17) -/

section PermInvariants

namespace MeasurableSpace

variable (S : Type*) [MeasurableSpace S]

/-- [kallenberg2021], before Theorem 4.15. The permutation-invariant σ-field on `ℕ → S`: the sets
`B` measurable for the product σ-field with `{s | s ∘ π ∈ B} = B` for every permutation `π` of `ℕ`
moving only finitely many points. -/
@[instance_reducible]
def permInvariants : MeasurableSpace (ℕ → S) where
  MeasurableSet' B := MeasurableSet B ∧
    ∀ π : Equiv.Perm ℕ, {n | π n ≠ n}.Finite → (fun s : ℕ → S ↦ s ∘ π) ⁻¹' B = B
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ ↦ Set.preimage_empty⟩
  measurableSet_compl B hB := ⟨hB.1.compl, fun π hπ ↦ by rw [Set.preimage_compl, hB.2 π hπ]⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion fun i ↦ (hf i).1, fun π hπ ↦ by
    rw [Set.preimage_iUnion]
    exact Set.iUnion_congr fun i ↦ (hf i).2 π hπ⟩

variable {S} in
/-- [kallenberg2021], before Theorem 4.15: membership in the permutation-invariant σ-field,
unfolded. -/
theorem measurableSet_permInvariants {B : Set (ℕ → S)} :
    MeasurableSet[permInvariants S] B ↔ MeasurableSet B ∧
      ∀ π : Equiv.Perm ℕ, {n | π n ≠ n}.Finite → (fun s : ℕ → S ↦ s ∘ π) ⁻¹' B = B :=
  Iff.rfl

/-- [kallenberg2021], before Theorem 4.15: the permutation-invariant σ-field is contained in the
product σ-field. -/
theorem permInvariants_le : permInvariants S ≤ MeasurableSpace.pi := fun _ hB ↦ hB.1

end MeasurableSpace

end PermInvariants

/-! ## Theorem 4.15 (Hewitt–Savage 0–1 law) -/

section Theorem_4_15

/-- [kallenberg2021], Theorem 4.15 (Hewitt–Savage). For an i.i.d. sequence `ξ` of random
elements of `S` (`iIndepFun` and every law equal to that of `ξ 0`), every set of the pull-back of
the permutation-invariant σ-field by `ω ↦ (ξ n ω)ₙ` has probability `0` or `1`. -/
theorem Kallenberg.hewitt_savage_zero_one {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → S} (hξ : ∀ n, Measurable (ξ n))
    (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) (A : Set Ω)
    (hA : MeasurableSet[(MeasurableSpace.permInvariants S).comap fun ω n ↦ ξ n ω] A) :
    P A = 0 ∨ P A = 1 := by
  obtain ⟨B, ⟨hBm, hBinv⟩, rfl⟩ := hA
  exact Kallenberg.Internal.Process.measure_preimage_zero_or_one_of_perm_invariant hξ hind hid
    hBm hBinv

end Theorem_4_15

/-! ## Corollary 4.17 (random walk) -/

section Corollary_4_17

/-- [kallenberg2021], Corollary 4.17 (i). For i.i.d. non-degenerate real `ξ` and
`S_n = ξ_1 + ⋯ + ξ_n` (here `∑ k < n + 1, ξ k`), the event `{S_n ∈ B i.o.}` has probability
`0` or `1` for every Borel set `B`. The non-degeneracy is the book's standing hypothesis; this
part does not need it. -/
theorem Kallenberg.randomWalk_measure_limsup_mem_zero_or_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n))
    (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    -- the book's standing hypothesis (non-degenerate), not needed for part (i)
    (_hnd : ∀ n, ¬ ∃ c : ℝ, ξ n =ᵐ[P] fun _ ↦ c) (B : Set ℝ) (hB : MeasurableSet B) :
    P (limsup (fun n ↦ {ω | (∑ k ∈ Finset.range (n + 1), ξ k ω) ∈ B}) atTop) = 0 ∨
      P (limsup (fun n ↦ {ω | (∑ k ∈ Finset.range (n + 1), ξ k ω) ∈ B}) atTop) = 1 := by
  exact Kallenberg.Internal.Process.measure_limsup_sum_mem_zero_or_one hξ hind hid hB

/-- [kallenberg2021], Corollary 4.17 (ii). For i.i.d. non-degenerate real `ξ`, the limsup of the
partial sums (in `EReal`) is a.s. `⊤`, or it is a.s. `⊥`. -/
theorem Kallenberg.randomWalk_limsup_eq_top_or_bot {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n))
    (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    (hnd : ∀ n, ¬ ∃ c : ℝ, ξ n =ᵐ[P] fun _ ↦ c) :
    (∀ᵐ ω ∂P, limsup (fun n ↦ ((∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal)) atTop = ⊤) ∨
      ∀ᵐ ω ∂P, limsup (fun n ↦ ((∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal)) atTop = ⊥ := by
  exact Kallenberg.Internal.Process.limsup_sum_range_eq_top_or_bot hξ hind hid (hnd 0)

/-- [kallenberg2021], Corollary 4.17 (iii). If moreover each `ξ n` is symmetric (`ξ n` and
`-ξ n` have the same law), then the limsups of `S_n` and of `-S_n` (in `EReal`) are a.s. `⊤`. -/
theorem Kallenberg.randomWalk_limsup_eq_top_of_symmetric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n))
    (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    (hnd : ∀ n, ¬ ∃ c : ℝ, ξ n =ᵐ[P] fun _ ↦ c)
    (hsymm : ∀ n, IdentDistrib (ξ n) (fun ω ↦ -ξ n ω) P P) :
    (∀ᵐ ω ∂P, limsup (fun n ↦ ((∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal)) atTop = ⊤) ∧
      ∀ᵐ ω ∂P,
        limsup (fun n ↦ ((-∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal)) atTop = ⊤ := by
  exact Kallenberg.Internal.Process.limsup_sum_range_eq_top_of_symmetric hξ hind hid (hnd 0)
    hsymm

end Corollary_4_17

/-! ## The box increment on `Fin d → ℝ` (for 4.3, 4.25, 4.26) -/

section BoxIncrement

namespace MeasureTheory

/-- [kallenberg2021], before Theorem 4.25. The increment `F(x, y]` of `F` over the box with corners
`x, y`: the sum over the sets `s` of coordinates taken at the lower corner `x` (the others at `y`)
of `(-1) ^ #s * F (vertex)`. Counting the coordinates at the lower corner makes the increment of a
distribution function the mass of the box in every dimension; indexing by coordinate choices makes
it vanish on degenerate boxes. -/
noncomputable def boxIncrement {d : ℕ} (F : (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∑ s : Finset (Fin d), (-1) ^ s.card * F fun k ↦ if k ∈ s then x k else y k

/-- [kallenberg2021], before Theorem 4.25, sanity check: in dimension `1` the box increment is
`F y - F x`. -/
theorem boxIncrement_one (F : (Fin 1 → ℝ) → ℝ) (x y : Fin 1 → ℝ) :
    boxIncrement F x y = F y - F x := by
  have huniv : (Finset.univ : Finset (Fin 1)) = insert 0 ∅ := by decide
  have hx : (fun k : Fin 1 ↦ if k ∈ (insert 0 ∅ : Finset (Fin 1)) then x k else y k) = x := by
    funext k
    simp [Subsingleton.elim k 0]
  have hy : (fun k : Fin 1 ↦ if k ∈ (∅ : Finset (Fin 1)) then x k else y k) = y := by
    funext k
    simp
  rw [boxIncrement, ← Finset.powerset_univ, huniv,
    Finset.sum_powerset_insert (Finset.notMem_empty 0), Finset.powerset_empty,
    Finset.sum_singleton, Finset.sum_singleton, hx, hy, Finset.card_empty,
    Finset.card_insert_of_notMem (Finset.notMem_empty 0), Finset.card_empty]
  ring

/-- [kallenberg2021], before Theorem 4.25: the box increment vanishes on a degenerate box
(`x k = y k` for some coordinate `k`). -/
theorem boxIncrement_eq_zero_of_eq {d : ℕ} (F : (Fin d → ℝ) → ℝ) {x y : Fin d → ℝ} {k : Fin d}
    (hk : x k = y k) : boxIncrement F x y = 0 := by
  have huniv : (Finset.univ : Finset (Fin d)) = insert k (Finset.univ.erase k) :=
    (Finset.insert_erase (Finset.mem_univ k)).symm
  rw [boxIncrement, ← Finset.powerset_univ, huniv,
    Finset.sum_powerset_insert (Finset.notMem_erase k _), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have hkt : k ∉ t := fun h ↦ Finset.notMem_erase k _ (Finset.mem_powerset.1 ht h)
  have hv : (fun i ↦ if i ∈ insert k t then x i else y i) =
      (fun i ↦ if i ∈ t then x i else y i) := by
    funext i
    by_cases hi : i = k
    · subst hi
      simp [hkt, hk]
    · simp [Finset.mem_insert, hi]
  rw [hv, Finset.card_insert_of_notMem hkt, pow_succ]
  ring

/-- [kallenberg2021], before Theorem 4.25, the measure of a distribution function: a
right-continuous `F` with non-negative increments over the boxes with `x < y` (all coordinates) has
exactly one measure `μ` with `μ (x, y] = F(x, y]` for all `x ≤ y`. Right-continuity is continuity
within `Set.Ici x` at `x`. -/
theorem existsUnique_measure_boxIncrement {d : ℕ} (F : (Fin d → ℝ) → ℝ)
    (hF : ∀ x, ContinuousWithinAt F (Set.Ici x) x)
    (hinc : ∀ x y : Fin d → ℝ, (∀ k, x k < y k) → 0 ≤ boxIncrement F x y) :
    ∃! μ : Measure (Fin d → ℝ), ∀ x y : Fin d → ℝ, x ≤ y →
      μ (Set.univ.pi fun k ↦ Set.Ioc (x k) (y k)) = ENNReal.ofReal (boxIncrement F x y) := by
  exact Kallenberg.Internal.Process.existsUnique_measure_boxIncr F hF hinc

end MeasureTheory

end BoxIncrement

/-! ## Lemma 4.3 (distribution functions determine the law) -/

section Lemma_4_3

/-- [kallenberg2021], Lemma 4.3. Two random vectors in `Fin d → ℝ` (possibly on different
probability spaces) have the same law iff their distribution functions
`x ↦ P (⋂ k, {ξ k ≤ x k})` agree. -/
theorem Kallenberg.identDistrib_iff_distribution_function_eq {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {d : ℕ} {ξ : Ω → Fin d → ℝ} {η : Ω' → Fin d → ℝ}
    (hξ : Measurable ξ) (hη : Measurable η) :
    IdentDistrib ξ η P P' ↔
      (fun x : Fin d → ℝ ↦ P.real (⋂ k, {ω | ξ ω k ≤ x k})) =
        fun x ↦ P'.real (⋂ k, {ω | η ω k ≤ x k}) := by
  exact Kallenberg.Internal.Process.identDistrib_iff_measureReal_iInter_le_eq hξ hη

end Lemma_4_3

/-! ## Lemma 4.20 (Bernoulli sequence) -/

section Lemma_4_20

/-- [kallenberg2021], Lemma 4.20, (Mathlib's `Real.digits x 2`, indexed from `0`, terminating on
dyadic rationals, all `0` at `x = 1`). A random variable `ξ` in `[0, 1]` is uniform iff its binary
digits are independent with `P {digit = 1} = 1/2 = P {digit = 0}`. -/
theorem Kallenberg.uniform_iff_bernoulli_digits {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → I} (hξ : Measurable ξ) :
    HasLaw ξ volume P ↔
      iIndepFun (fun n ω ↦ Real.digits (ξ ω : ℝ) 2 n) P ∧
        ∀ n, P {ω | Real.digits (ξ ω : ℝ) 2 n = 1} = 1 / 2 ∧
          P {ω | Real.digits (ξ ω : ℝ) 2 n = 0} = 1 / 2 := by
  exact Kallenberg.Internal.Process.hasLaw_volume_iff_digits_two hξ

/-- [kallenberg2021], Lemma 4.20, the null set: a sequence of independent fair bits is eventually
constant with probability `0`. No uniformity of any variable is assumed. -/
theorem ProbabilityTheory.measure_setOf_eventuallyConst_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ → Ω → Fin 2} (hη : ∀ n, Measurable (η n))
    (hind : iIndepFun η P)
    (hfair : ∀ n, P {ω | η n ω = 1} = 1 / 2 ∧ P {ω | η n ω = 0} = 1 / 2) :
    P {ω | EventuallyConst (fun n ↦ η n ω) atTop} = 0 := by
  have _ := hη
  refine measure_setOf_eventuallyConst_eq_zero_of_le hind (q := 2⁻¹) ENNReal.one_half_lt_one
    fun n c ↦ ?_
  fin_cases c
  · exact ((hfair n).2.trans (one_div 2)).le
  · exact ((hfair n).1.trans (one_div 2)).le

/-- [kallenberg2021], Lemma 4.20, comparison of digits: if `r` is the book's binary expansion of `x`
(`Real.ofDigits r = x`, infinitely many `1`s when `x > 0`) and `r` or `Real.digits x 2` is not
eventually constant, then `r = Real.digits x 2`. -/
theorem Real.eq_digits_two_of_not_eventuallyConst {x : ℝ} {r : ℕ → Fin 2}
    (hr : Real.ofDigits r = x) (hr1 : 0 < x → {n | r n = 1}.Infinite)
    (hnc : ¬ EventuallyConst r atTop ∨ ¬ EventuallyConst (Real.digits x 2) atTop) :
    r = Real.digits x 2 := by
  subst hr
  exact (Real.digits_two_ofDigits_eq_of_not_eventuallyConst hnc).symm

end Lemma_4_20

/-! ## Theorem 4.23 (Kolmogorov–Loève–Chentsov) -/

section Theorem_4_23

/-- [kallenberg2021], Theorem 4.23 (Kolmogorov, Loève, Chentsov). Let `X` be a process indexed by
`Fin d → ℝ`, whose coordinates are measurable maps to a complete metric space, with
`E ρ(X s, X t) ^ a ≤ C |s - t| ^ (d + b)` (`a, b > 0`, `C` finite; the sup norm replaces the
Euclidean one, which only changes `C`). The measurability of `ω ↦ dist (X s ω) (X t ω)`, implicit in
the book, is an explicit hypothesis. Then one version `Y` (measurable coordinates, `Y t = X t` a.s.
for every `t`) has every path Hölder of every order `p ∈ (0, b/a)` on every bounded set, with a
finite constant depending on the path, `p` and the set. -/
theorem Kallenberg.exists_version_locally_holder {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {S : Type*} [MetricSpace S]
    [CompleteSpace S] [MeasurableSpace S] [BorelSpace S] {X : (Fin d → ℝ) → Ω → S}
    (hX : ∀ t, Measurable (X t)) (hdist : ∀ s t, Measurable fun ω ↦ dist (X s ω) (X t ω))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C : ℝ≥0)
    (hmom : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ a ∂P ≤ C * edist s t ^ ((d : ℝ) + b)) :
    ∃ Y : (Fin d → ℝ) → Ω → S, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t) ∧
      ∀ ω, ∀ p : ℝ≥0, 0 < p → (p : ℝ) < b / a → ∀ B : Set (Fin d → ℝ), Bornology.IsBounded B →
        ∃ K : ℝ≥0, HolderOnWith K p (fun t ↦ Y t ω) B := by
  exact Kallenberg.Internal.Process.exists_version_locally_holder_of_moment hX hdist ha hb C hmom

end Theorem_4_23

/-! ## Lemma 4.24 (transfer of regularity) -/

section Lemma_4_24

/-- [kallenberg2021], Lemma 4.24,. Let `X`, `Y` be processes on `T` with values in a separable
metric space `S` (possibly on different probability spaces), equal in law as random elements of
`T → S`, the paths of `Y` lying in `U`, where `U` with the trace of the product σ-field is a
standard Borel space. Then `X` has a version `X'` with all paths in `U`. -/
theorem Kallenberg.exists_version_paths_mem {Ω Ω' T S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] [MetricSpace S] [TopologicalSpace.SeparableSpace S]
    [MeasurableSpace S] [BorelSpace S] {X : T → Ω → S} {Y : T → Ω' → S}
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hXY : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P')
    (U : Set (T → S)) [StandardBorelSpace U] (hYU : ∀ ω, (fun t ↦ Y t ω) ∈ U) :
    ∃ X' : T → Ω → S, (∀ t, Measurable (X' t)) ∧ (∀ ω, (fun t ↦ X' t ω) ∈ U) ∧
      ∀ t, X' t =ᵐ[P] X t := by
  have _ := hY
  classical
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P'
  let : Nonempty U := ⟨⟨fun t ↦ Y t ω₀, hYU ω₀⟩⟩
  obtain ⟨r, hr, hret⟩ := exists_measurable_retraction U
  refine ⟨fun t ω ↦ (r (fun s ↦ X s ω)).val t, ?_, ?_, ?_⟩
  · intro t
    exact (measurable_pi_apply t).comp
      (measurable_subtype_coe.comp (hr.comp (Measurable.of_eval hX)))
  · intro ω
    exact (r (fun t ↦ X t ω)).property
  · intro t
    apply hXY.symm.ae_snd
      (measurableSet_eq_fun
        ((measurable_pi_apply t).comp (measurable_subtype_coe.comp hr))
        (measurable_pi_apply t))
    exact Filter.Eventually.of_forall fun ω ↦
      congrArg (fun u : U ↦ u.val t) (hret ⟨fun s ↦ Y s ω, hYU ω⟩)

end Lemma_4_24

/-! ## Theorem 4.25 (distribution functions), and a counterexample for the other sign -/

section Theorem_4_25

open MeasureTheory

/-- [kallenberg2021], Theorem 4.25, where the sign in the increment counts the coordinates at the
lower corner. For `F : (Fin d → ℝ) → [0, 1]`: `F` is the distribution function `x ↦ μ {y ≤ x}` of a
probability measure iff `F` is right-continuous, proper (`F → 1` when all coordinates tend to `+∞`,
`F → 0` when one coordinate tends to `-∞`) and has non-negative increments over the boxes with
`x < y` in every coordinate. -/
theorem Kallenberg.distribution_function_iff {d : ℕ} (F : (Fin d → ℝ) → ℝ)
    (hF : ∀ x, F x ∈ Set.Icc 0 1) :
    (∃ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ ∧ ∀ x, F x = μ.real (Set.Iic x)) ↔
      (∀ x, ContinuousWithinAt F (Set.Ici x) x) ∧
        (Tendsto F atTop (𝓝 1) ∧
          ∀ k, Tendsto F (comap (fun x : Fin d → ℝ ↦ x k) atBot) (𝓝 0)) ∧
        ∀ x y : Fin d → ℝ, (∀ k, x k < y k) → 0 ≤ boxIncrement F x y := by
  exact Kallenberg.Internal.Process.distribution_function_iff F hF

/-- [kallenberg2021], Theorem 4.25, counterexample to the literal reading, in dimension `1`: when
the sign counts the coordinates at the upper corner, the increment is `(-1) ^ d` times
`boxIncrement`, and the equivalence fails for the distribution function of the Dirac mass at `0`. -/
theorem Kallenberg.not_forall_distribution_function_iff_boxIncrement_nonpos_fin_one :
    ¬ ∀ F : (Fin 1 → ℝ) → ℝ, (∀ x, F x ∈ Set.Icc 0 1) →
      ((∃ μ : Measure (Fin 1 → ℝ), IsProbabilityMeasure μ ∧ ∀ x, F x = μ.real (Set.Iic x)) ↔
        (∀ x, ContinuousWithinAt F (Set.Ici x) x) ∧
          (Tendsto F atTop (𝓝 1) ∧
            ∀ k, Tendsto F (comap (fun x : Fin 1 → ℝ ↦ x k) atBot) (𝓝 0)) ∧
          ∀ x y : Fin 1 → ℝ, (∀ k, x k < y k) → 0 ≤ (-1) ^ 1 * boxIncrement F x y) := by
  intro h
  have hF := (h (fun x ↦ (Measure.dirac (0 : Fin 1 → ℝ)).real (Set.Iic x))
    fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩).1 ⟨Measure.dirac 0, inferInstance,
      fun _ ↦ rfl⟩
  have hneg := hF.2.2 (fun _ ↦ -1) 0 fun _ ↦ by norm_num
  have h1 : (Measure.dirac (0 : Fin 1 → ℝ)).real (Set.Iic 0) = 1 := by
    rw [measureReal_def, Measure.dirac_apply_of_mem (Set.mem_Iic.2 le_rfl)]
    simp
  have h0 : (Measure.dirac (0 : Fin 1 → ℝ)).real (Set.Iic fun _ ↦ -1) = 0 := by
    rw [measureReal_def, Measure.dirac_apply, Set.indicator_of_notMem]
    · simp
    · intro hmem
      have := Set.mem_Iic.1 hmem 0
      norm_num at this
  simp only [boxIncrement_one, h1, h0] at hneg
  norm_num at hneg

end Theorem_4_25

/-! ## Corollary 4.26 (unbounded measures), with the sign counting the upper corner -/

section Corollary_4_26

open MeasureTheory

/-- [kallenberg2021], Corollary 4.26, literal reading, which holds: the sign counts the coordinates
at the upper corner, so the increment is `(-1) ^ d * boxIncrement F x y`. A right-continuous `F` for
which these increments are non-negative over the boxes with `x < y` has a measure `μ` with
`μ (x, y] = F(x, y]` for all `x ≤ y`. -/
theorem Kallenberg.exists_measure_of_nonneg_increments {d : ℕ} (F : (Fin d → ℝ) → ℝ)
    (hF : ∀ x, ContinuousWithinAt F (Set.Ici x) x)
    (hinc : ∀ x y : Fin d → ℝ, (∀ k, x k < y k) → 0 ≤ (-1) ^ d * boxIncrement F x y) :
    ∃ μ : Measure (Fin d → ℝ), ∀ x y : Fin d → ℝ, x ≤ y →
      μ (Set.univ.pi fun k ↦ Set.Ioc (x k) (y k)) =
        ENNReal.ofReal ((-1) ^ d * boxIncrement F x y) := by
  exact Kallenberg.Internal.Process.exists_measure_of_nonneg_const_mul_boxIncr ((-1) ^ d) F hF
    hinc

end Corollary_4_26
