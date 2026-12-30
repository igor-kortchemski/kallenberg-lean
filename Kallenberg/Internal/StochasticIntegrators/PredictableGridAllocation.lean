/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.PredictableEqualLaws
public import Kallenberg.Internal.StochasticIntegrators.UnitIntervalExtension
public import Kallenberg.Exchangeability.PredictableSampling
public import Mathlib.Order.SuccPred.IntervalSucc

/-! # Stochastic integrators and predictable transformations helpers: predictable allocation of the cells of a grid

Lemmas for the proofs of the statements of `Kallenberg.StochasticIntegrators.PredictableInvariance`.

* `IsFiltrationExchangeableUpTo`: `𝓕`-exchangeable processes on `ℝ≥0`, up to a time `T`. This covers
  the processes on `ℝ≥0` and those on `[0, 1]`.
* `gridTime`, `gridFiltration`, `gridIncrement`: the regular grid of order `N` on `[0, T]`; its
  increments are an `𝓕`-exchangeable finite sequence.
* `fillPerm`: the permutation made from preferred places, and `identDistrib_fillPerm_symm`: a
  predictable allocation of the cells keeps the law.
* `measure_ncard_mem_and_lt_norm_sum_le`: a predictable selection of few cells has a small sum.
* `initialTail`: the tail function `P {∃ s ≤ δ, ε < ‖X s - X 0‖}`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.StochasticIntegrators

/-! ### Exchangeable processes up to a time -/

section UpTo

variable {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Used for [kallenberg2021], Theorem 27.16: a process on `ℝ≥0` that is `𝓕`-exchangeable up to the
time `T`: the conditions of `IsFiltrationExchangeableProcess`, where the symmetry of the increments
is asked only for the intervals contained in `[0, T]`. -/
structure IsFiltrationExchangeableUpTo (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → E) (T : ℝ≥0) (P : Measure Ω) : Prop where
  adapted : Adapted 𝓕 X
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  isContinuousInProbability : IsContinuousInProbability X P
  isExchangeableGiven : ∀ (r : ℝ≥0) (n : ℕ) (s t : Fin n → ℝ≥0) (h : ℝ), IsDisjointEqualLength s t h → (∀ i, r ≤ s i) → (∀ i, t i ≤ T) →
    IsExchangeableGiven (𝓕 r) (fun i ω ↦ X (t i) ω - X (s i) ω) P

variable {P : Measure Ω}

/-- Every variable of an exchangeable process up to `T` is measurable. -/
theorem IsFiltrationExchangeableUpTo.measurable {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E} {T : ℝ≥0}
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P) (t : ℝ≥0) : Measurable (X t) :=
  (hX.adapted t).mono (𝓕.le t) le_rfl

/-- An exchangeable process up to `T` is exchangeable up to every earlier time. -/
theorem IsFiltrationExchangeableUpTo.mono {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E} {S T : ℝ≥0} (hST : S ≤ T)
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P) : IsFiltrationExchangeableUpTo 𝓕 X S P where
  adapted := hX.adapted
  zero := hX.zero
  isContinuousInProbability := hX.isContinuousInProbability
  isExchangeableGiven r n s t h hst hr ht := hX.isExchangeableGiven r n s t h hst hr fun i ↦ (ht i).trans hST

/-- An `𝓕`-exchangeable process on `ℝ≥0` is exchangeable up to every time. -/
theorem isFiltrationExchangeableUpTo_of_isFiltrationExchangeableProcess {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E}
    (hX : IsFiltrationExchangeableProcess 𝓕 X P) (T : ℝ≥0) : IsFiltrationExchangeableUpTo 𝓕 X T P where
  adapted := hX.adapted
  zero := hX.zero
  isContinuousInProbability := hX.isContinuousInProbability
  isExchangeableGiven r n s t h hst hr _ := hX.isExchangeableGiven r n s t h hst hr

/-- An `𝓕`-exchangeable process on `[0, 1]`, extended to `ℝ≥0` and constant from the time `1` on, is
exchangeable up to the time `1` for the extended filtration. -/
theorem isFiltrationExchangeableUpTo_extendUnitInterval {𝓕 : Filtration I m} {X : I → Ω → E}
    (hX : IsFiltrationExchangeableProcess 𝓕 X P) :
    IsFiltrationExchangeableUpTo 𝓕.extendUnitInterval (fun t ↦ X (unitInterval.capOne t)) 1 P where
  adapted t := hX.adapted (unitInterval.capOne t)
  zero := by
    simpa only [capOne_zero] using hX.zero
  isContinuousInProbability := isContinuousInProbability_comp_capOne hX.isContinuousInProbability
  isExchangeableGiven r n s t h hst hr ht :=
    hX.isExchangeableGiven (unitInterval.capOne r) n _ _ h (isDisjointEqualLength_capOne hst ht) fun i ↦ unitInterval.monotone_capOne (hr i)

end UpTo

/-! ### The regular grid -/

section Grid

/-- The point `j T / N` of the regular grid of order `N` on `[0, T]`. -/
noncomputable def gridTime (T : ℝ≥0) (N j : ℕ) : ℝ≥0 := j * T / N

/-- The first point of the grid is `0`. -/
@[local simp]
theorem gridTime_zero (T : ℝ≥0) (N : ℕ) : gridTime T N 0 = 0 := by simp [gridTime]

/-- The last point of the grid is `T`. -/
theorem gridTime_self (T : ℝ≥0) {N : ℕ} (hN : N ≠ 0) : gridTime T N N = T := by
  have : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [gridTime, mul_div_assoc, mul_div_cancel₀ _ this]

/-- The points of the grid are nondecreasing. -/
theorem monotone_gridTime (T : ℝ≥0) (N : ℕ) : Monotone (gridTime T N) := fun i j hij ↦ by
  unfold gridTime
  gcongr

/-- The points of the grid with a number at most `N` are in `[0, T]`. -/
theorem gridTime_le (T : ℝ≥0) {N j : ℕ} (hj : j ≤ N) : gridTime T N j ≤ T := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [gridTime]
  · exact (monotone_gridTime T N hj).trans (gridTime_self T hN).le

/-- The cells of the grid have the length `T / N`. -/
theorem gridTime_succ (T : ℝ≥0) (N j : ℕ) : gridTime T N (j + 1) = gridTime T N j + T / N := by
  simp only [gridTime]
  push_cast
  ring

variable {Ω E : Type*} {m : MeasurableSpace Ω}

/-- The filtration `𝓕` at the times of the grid of order `N` on `[0, T]`, constant from the number
`N` on. -/
noncomputable def gridFiltration (𝓕 : Filtration ℝ≥0 m) (T : ℝ≥0) (N : ℕ) : Filtration ℕ m :=
  𝓕.reindex (fun k ↦ gridTime T N (min k N)) fun _ _ h ↦ monotone_gridTime T N (min_le_min_right N h)

/-- The σ-field of `gridFiltration` at a number `j ≤ N` is `𝓕` at the time `j T / N`. -/
theorem gridFiltration_apply (𝓕 : Filtration ℝ≥0 m) (T : ℝ≥0) {N j : ℕ} (hj : j ≤ N) : gridFiltration 𝓕 T N j = 𝓕 (gridTime T N j) := by
  change 𝓕 (gridTime T N (min j N)) = _
  rw [min_eq_left hj]

/-- The increment of `X` over the cell number `j` of the grid of order `N` on `[0, T]`. -/
noncomputable def gridIncrement [Sub E] (X : ℝ≥0 → Ω → E) (T : ℝ≥0) (N : ℕ) (j : Fin N) (ω : Ω) : E :=
  X (gridTime T N (j + 1)) ω - X (gridTime T N j) ω

/-- The sum of the increments over the first `i` cells. -/
theorem sum_gridIncrement [AddCommGroup E] (X : ℝ≥0 → Ω → E) (T : ℝ≥0) {N i : ℕ} (hi : i ≤ N) (ω : Ω) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < i), gridIncrement X T N j ω = X (gridTime T N i) ω - X 0 ω := by
  have h1 := Finset.sum_range_sub (fun k ↦ X (gridTime T N k) ω) i
  rw [gridTime_zero] at h1
  rw [← h1]
  refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_) (fun a _ b _ h ↦ Fin.ext h) (fun b hb ↦ ?_) fun j _ ↦ rfl
  · exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  · exact ⟨⟨b, (Finset.mem_range.1 hb).trans_le hi⟩, by simpa using hb, rfl⟩

/-- The sum of the increments over the cells `i, …, k - 1`. -/
theorem sum_gridIncrement_Ico [AddCommGroup E] (X : ℝ≥0 → Ω → E) (T : ℝ≥0) {N i k : ℕ} (hik : i ≤ k) (hk : k ≤ N) (ω : Ω) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i ≤ (j : ℕ) ∧ (j : ℕ) < k), gridIncrement X T N j ω =
      X (gridTime T N k) ω - X (gridTime T N i) ω := by
  have h1 := Finset.sum_Ico_sub (fun l ↦ X (gridTime T N l) ω) hik
  rw [← h1]
  refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_) (fun a _ b _ h ↦ Fin.ext h) (fun b hb ↦ ?_) fun j _ ↦ rfl
  · exact Finset.mem_Ico.2 (Finset.mem_filter.1 hj).2
  · exact ⟨⟨b, (Finset.mem_Ico.1 hb).2.trans_le hk⟩, by simpa using hb, rfl⟩

variable [NormedAddCommGroup E] [MeasurableSpace E] {P : Measure Ω}

/-- The increments of an `𝓕`-exchangeable process over the cells of the grid are an exchangeable
finite sequence for `gridFiltration`. -/
theorem isFiltrationExchangeableFin_gridIncrement [MeasurableSub₂ E] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E} {T : ℝ≥0}
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P) (N : ℕ) :
    IsFiltrationExchangeableFin (gridFiltration 𝓕 T N) (gridIncrement X T N) P where
  measurable k := by
    rw [gridFiltration_apply 𝓕 T (Nat.succ_le_of_lt k.2)]
    exact (hX.adapted _).sub ((hX.adapted _).mono (𝓕.mono (monotone_gridTime T N (Nat.le_succ _))) le_rfl)
  isExchangeableGiven n A hA := by
    let e := (Fintype.equivFin {i : Fin N // n ≤ (i : ℕ)}).symm
    suffices h : IsExchangeable (fun k ↦ gridIncrement X T N (e k : Fin N)) (P.restrict A) by
      simpa only [Equiv.apply_symm_apply] using isExchangeable_comp_of_injective h e.symm.injective
    refine hX.isExchangeableGiven (gridTime T N (min n N)) _ (fun k ↦ gridTime T N ((e k : Fin N) : ℕ))
      (fun k ↦ gridTime T N (((e k : Fin N) : ℕ) + 1)) ((T / N : ℝ≥0) : ℝ) ⟨fun k ↦ ?_, fun k ↦ ?_, fun k l hkl ↦ ?_⟩ (fun k ↦ ?_)
      (fun k ↦ ?_) A hA
    · exact monotone_gridTime T N (Nat.le_succ _)
    · rw [gridTime_succ, NNReal.dist_eq, NNReal.coe_add, sub_add_cancel_left, abs_neg, NNReal.abs_eq]
    · refine (monotone_gridTime T N).pairwise_disjoint_on_Ioc_succ fun h ↦ hkl ?_
      exact e.injective (Subtype.ext (Fin.ext h))
    · exact monotone_gridTime T N ((min_le_left _ _).trans (e k).2)
    · exact gridTime_le T (Nat.succ_le_of_lt (e k : Fin N).2)

end Grid

/-! ### The permutation made from preferred places -/

section Fill

variable {N : ℕ}

/-- The place of the cell `j`, when the cells are placed in the order `0, 1, …`: the preferred place
`p j` if it is free, else the smallest free place. See `fillPerm`. -/
def fillPlace (p : Fin N → Fin N) (j : Fin N) : Fin N :=
  if p j ∈ Finset.univ.image fun i : {i : Fin N // i < j} ↦ fillPlace p i.1 then
    if h : (Finset.univ.image fun i : {i : Fin N // i < j} ↦ fillPlace p i.1)ᶜ.Nonempty then Finset.min' _ h else p j
  else p j
termination_by j
decreasing_by all_goals exact i.2

private lemma mem_usedPlaces {p : Fin N → Fin N} {j k : Fin N} :
    (k ∈ Finset.univ.image fun i : {i : Fin N // i < j} ↦ fillPlace p i.1) ↔ ∃ i < j, fillPlace p i = k := by
  simp

/-- The place of the cell `j` was free. -/
theorem fillPlace_ne_of_lt (p : Fin N → Fin N) {i j : Fin N} (hij : i < j) : fillPlace p i ≠ fillPlace p j := by
  intro h
  have hne : (Finset.univ.image fun i : {i : Fin N // i < j} ↦ fillPlace p i.1)ᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, Nat.sub_pos_iff_lt]
    refine Finset.card_image_le.trans_lt ?_
    rw [Finset.card_univ, Fintype.card_subtype, Finset.filter_gt_eq_Iio, Fin.card_Iio]
    exact j.2
  rw [fillPlace.eq_1 p j] at h
  split_ifs at h with h1
  · exact Finset.mem_compl.1 (Finset.min'_mem _ hne) (mem_usedPlaces.2 ⟨i, hij, h⟩)
  · exact h1 (mem_usedPlaces.2 ⟨i, hij, h⟩)

/-- Two cells have two places. -/
theorem injective_fillPlace (p : Fin N → Fin N) : Function.Injective (fillPlace p) := fun i j h ↦ by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (fillPlace_ne_of_lt p hij)
  · exact hij
  · exact absurd h.symm (fillPlace_ne_of_lt p hij)

/-- The permutation of `Fin N` made from the preferred places `p`: for `j = 0, 1, …`, the image of
`j` is `p j` if this place is free, else the smallest free place. -/
noncomputable def fillPerm (p : Fin N → Fin N) : Equiv.Perm (Fin N) :=
  Equiv.ofBijective (fillPlace p) (Finite.injective_iff_bijective.1 (injective_fillPlace p))

/-- The cell `j` has its preferred place if this place was free. -/
theorem fillPerm_apply_of_forall_ne {p : Fin N → Fin N} {j : Fin N} (h : ∀ i < j, fillPerm p i ≠ p j) : fillPerm p j = p j := by
  change fillPlace p j = p j
  rw [fillPlace.eq_1, ite_eq_right]
  intro h2
  obtain ⟨i, hi, h1⟩ := mem_usedPlaces.1 h2
  exact h i hi h1

/-- The place of the cell `j` depends only on the preferred places of the cells `i ≤ j`. -/
theorem fillPerm_congr {p q : Fin N → Fin N} {j : Fin N} (h : ∀ i ≤ j, p i = q i) : fillPerm p j = fillPerm q j := by
  change fillPlace p j = fillPlace q j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have h1 : (fun i : {i : Fin N // i < j} ↦ fillPlace p i.1) = fun i ↦ fillPlace q i.1 :=
      funext fun i ↦ ih i.1 i.2 fun l hl ↦ h l (hl.trans i.2.le)
    rw [fillPlace.eq_1 p j, fillPlace.eq_1 q j]
    simp only [h1, h j le_rfl]

/-- The first cells have their preferred places as long as these are distinct. -/
theorem fillPerm_apply_of_injOn {p : Fin N → Fin N} {j : Fin N} (h : Set.InjOn p (Set.Iic j)) : fillPerm p j = p j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    refine fillPerm_apply_of_forall_ne fun i hi h1 ↦ hi.ne ?_
    rw [ih i hi (h.mono (Set.Iic_subset_Iic.2 hi.le))] at h1
    exact h (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 le_rfl) h1

/-- If the preferred places are distinct, all the cells have them. -/
theorem fillPerm_apply_of_injective {p : Fin N → Fin N} (h : Function.Injective p) (j : Fin N) : fillPerm p j = p j :=
  fillPerm_apply_of_injOn h.injOn

end Fill

/-! ### Predictable allocations -/

section Allocation

variable {Ω S : Type*} {m : MeasurableSpace Ω} {N : ℕ} {𝓖 : Filtration ℕ m}

/-- If the preferred place of every cell `j` is known at the time `j`, then so is its place. -/
theorem measurable_fillPerm_apply {p : Fin N → Ω → Fin N} (hp : ∀ j : Fin N, Measurable[𝓖 j] (p j)) (j : Fin N) :
    Measurable[𝓖 j] fun ω ↦ fillPerm (fun i ↦ p i ω) j := by
  let g (q : {i : Fin N // i ≤ j} → Fin N) : Fin N := fillPerm (fun i ↦ if h : i ≤ j then q ⟨i, h⟩ else j) j
  have h1 : (fun ω ↦ fillPerm (fun i ↦ p i ω) j) = g ∘ fun ω (i : {i : Fin N // i ≤ j}) ↦ p i ω := by
    funext ω
    refine fillPerm_congr fun i hi ↦ ?_
    simp [hi]
  rw [h1]
  exact @Measurable.comp _ _ _ (𝓖 j) _ _ _ _ (measurable_of_countable g)
    ((@measurable_pi_iff _ _ _ (𝓖 j) _ _).2 fun i ↦ (hp i).mono (𝓖.mono i.2) le_rfl)

/-- The cell put at the place `k` by a predictable allocation is an optional time. -/
theorem isStoppingTime_fillPerm_symm {p : Fin N → Ω → Fin N} (hp : ∀ j : Fin N, Measurable[𝓖 j] (p j)) (k : Fin N) :
    IsStoppingTime 𝓖 fun ω ↦ ((((fillPerm fun i ↦ p i ω).symm k : Fin N) : ℕ) : WithTop ℕ) := fun n ↦ by
  have h1 : {ω | ((((fillPerm fun i ↦ p i ω).symm k : Fin N) : ℕ) : WithTop ℕ) ≤ n} =
      ⋃ (j : Fin N) (_ : (j : ℕ) ≤ n), (fun ω ↦ fillPerm (fun i ↦ p i ω) j) ⁻¹' {k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop, Nat.cast_le]
    constructor
    · exact fun h ↦ ⟨_, h, Equiv.apply_symm_apply _ _⟩
    · rintro ⟨j, hj, rfl⟩
      rwa [Equiv.symm_apply_apply]
  change MeasurableSet[𝓖 n] {ω | ((((fillPerm fun i ↦ p i ω).symm k : Fin N) : ℕ) : WithTop ℕ) ≤ n}
  rw [h1]
  exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun hj ↦
    𝓖.mono hj _ (measurable_fillPerm_apply hp j (measurableSet_singleton k))

variable [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Step for [kallenberg2021], Theorem 27.16, by the predictable sampling of Theorem 27.7: the terms
of a finite `𝓖`-exchangeable sequence are put at the places `fillPerm (p · ω)`, where the preferred
place of the term `j` is known at the time `j`. The law does not change. -/
theorem identDistrib_fillPerm_symm {ξ : Fin N → Ω → S} (hξ : IsFiltrationExchangeableFin 𝓖 ξ P) {p : Fin N → Ω → Fin N}
    (hp : ∀ j : Fin N, Measurable[𝓖 j] (p j)) :
    IdentDistrib (fun ω k ↦ ξ ((fillPerm fun i ↦ p i ω).symm k) ω) (fun ω k ↦ ξ k ω) P P := by
  obtain ⟨hn, h⟩ := identDistrib_comp_isStoppingTime_of_isFiltrationExchangeableFin hξ
    (τ := fun k ω ↦ (fillPerm fun i ↦ p i ω).symm k) (isStoppingTime_fillPerm_symm hp) (ae_of_all _ fun ω ↦ Equiv.injective _)
  exact h

/-- Step for [kallenberg2021], Theorem 27.16, for the increments of an `𝓕`-exchangeable process over
the cells of a grid: a predictable allocation of the cells does not change the law. -/
theorem identDistrib_gridIncrement_fillPerm_symm {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSub₂ E]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E} {T : ℝ≥0} (hX : IsFiltrationExchangeableUpTo 𝓕 X T P) {p : Fin N → Ω → Fin N}
    (hp : ∀ j : Fin N, Measurable[𝓕 (gridTime T N j)] (p j)) :
    IdentDistrib (fun ω k ↦ gridIncrement X T N ((fillPerm fun i ↦ p i ω).symm k) ω) (fun ω k ↦ gridIncrement X T N k ω) P P :=
  identDistrib_fillPerm_symm (isFiltrationExchangeableFin_gridIncrement hX N) fun j ↦ by
    rw [gridFiltration_apply 𝓕 T j.2.le]
    exact hp j

end Allocation

/-! ### Predictable selections -/

section Selection

variable {N : ℕ}

open Classical in
/-- The number of the cells before the cell `j` with the property `a`. -/
noncomputable def countBefore (a : Fin N → Prop) (j : Fin N) : ℕ := (Finset.univ.filter fun i ↦ i < j ∧ a i).card

/-- There are `j` cells before the cell `j`. -/
theorem countBefore_le (a : Fin N → Prop) (j : Fin N) : countBefore a j ≤ j := by
  classical
  rw [← Fin.card_Iio j]
  exact Finset.card_le_card fun i hi ↦ Finset.mem_Iio.2 (Finset.mem_filter.1 hi).2.1

/-- The number `countBefore a` increases after a cell with the property `a`. -/
theorem countBefore_lt_of_lt {a : Fin N → Prop} {i j : Fin N} (hij : i < j) (hi : a i) : countBefore a i < countBefore a j := by
  classical
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun l hl ↦ ?_).2 ⟨i, by simp [hij, hi], by simp⟩)
  have h1 := (Finset.mem_filter.1 hl).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.1.trans hij, h1.2⟩

/-- Before a cell with the property `a`, there are fewer such cells than in total. -/
theorem countBefore_lt_ncard {a : Fin N → Prop} {j : Fin N} (hj : a j) : countBefore a j < {i | a i}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun l hl ↦ ?_).2 ⟨j, by simp [hj], by simp⟩)
  simpa using (Finset.mem_filter.1 hl).2.2

/-- The number `countBefore a j` depends only on the property `a` for the cells `i < j`. -/
theorem countBefore_congr {a b : Fin N → Prop} {j : Fin N} (h : ∀ i < j, (a i ↔ b i)) : countBefore a j = countBefore b j := by
  classical
  unfold countBefore
  congr 1
  exact Finset.filter_congr fun i _ ↦ and_congr_right fun hi ↦ h i hi

open Classical in
/-- The preferred place of the cell `j`, when the cells with the property `a` are put first: a
selected cell goes to the number of the selected cells before it, any other cell to `N - 1` minus
the number of the other cells before it. -/
noncomputable def selectPlace (a : Fin N → Prop) (j : Fin N) : Fin N :=
  if a j then ⟨countBefore a j, (countBefore_le a j).trans_lt j.2⟩
  else ⟨N - 1 - countBefore (fun i ↦ ¬ a i) j, by have := j.2; omega⟩

/-- The preferred place of a selected cell. -/
theorem val_selectPlace_of_pos {a : Fin N → Prop} {j : Fin N} (hj : a j) : (selectPlace a j : ℕ) = countBefore a j := by
  rw [selectPlace, ite_eq_left hj]

/-- The preferred place of a cell that is not selected. -/
theorem val_selectPlace_of_neg {a : Fin N → Prop} {j : Fin N} (hj : ¬ a j) :
    (selectPlace a j : ℕ) = N - 1 - countBefore (fun i ↦ ¬ a i) j := by
  rw [selectPlace, ite_eq_right hj]

/-- The preferred place `selectPlace a j` depends only on the selection among the cells `i ≤ j`. -/
theorem selectPlace_congr {a b : Fin N → Prop} {j : Fin N} (h : ∀ i ≤ j, (a i ↔ b i)) : selectPlace a j = selectPlace b j := by
  refine Fin.ext ?_
  by_cases hj : a j
  · rw [val_selectPlace_of_pos hj, val_selectPlace_of_pos ((h j le_rfl).1 hj), countBefore_congr fun i hi ↦ h i hi.le]
  · rw [val_selectPlace_of_neg hj, val_selectPlace_of_neg fun h1 ↦ hj ((h j le_rfl).2 h1),
      countBefore_congr fun i hi ↦ not_congr (h i hi.le)]

/-- If `L` cells are selected, they are sent to the places `0, …, L - 1`, and the other cells to the
other places. -/
theorem selectPlace_lt_ncard_iff (a : Fin N → Prop) (j : Fin N) : (selectPlace a j : ℕ) < {i | a i}.ncard ↔ a j := by
  by_cases hj : a j
  · simpa only [hj, iff_true, val_selectPlace_of_pos hj] using countBefore_lt_ncard hj
  · have h1 := countBefore_lt_ncard (a := fun i ↦ ¬ a i) hj
    have h2 := Set.ncard_add_ncard_compl {i | a i}
    rw [Set.compl_ofPred, Nat.card_fin] at h2
    simp only [hj, iff_false, val_selectPlace_of_neg hj]
    omega

/-- Two cells have two preferred places. -/
theorem injective_selectPlace (a : Fin N → Prop) : Function.Injective (selectPlace a) := by
  have key : ∀ i j : Fin N, i < j → selectPlace a i ≠ selectPlace a j := by
    intro i j hij h
    have h0 : a i ↔ a j := by rw [← selectPlace_lt_ncard_iff a i, ← selectPlace_lt_ncard_iff a j, h]
    have h1 := congrArg Fin.val h
    by_cases hi : a i
    · rw [val_selectPlace_of_pos hi, val_selectPlace_of_pos (h0.1 hi)] at h1
      exact (countBefore_lt_of_lt hij hi).ne h1
    · have hj := fun h2 ↦ hi (h0.2 h2)
      rw [val_selectPlace_of_neg hi, val_selectPlace_of_neg hj] at h1
      have h2 := countBefore_lt_of_lt (a := fun i ↦ ¬ a i) hij hi
      have h3 := countBefore_le (fun i ↦ ¬ a i) j
      have h4 := j.2
      omega
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (key i j hij)
  · exact hij
  · exact absurd h.symm (key j i hij)

/-- The sum over the selected cells is the sum over the first places. -/
theorem sum_fillPerm_selectPlace_symm {E : Type*} [AddCommMonoid E] (a : Fin N → Prop) [DecidablePred a] (x : Fin N → E) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < {i | a i}.ncard), x ((fillPerm (selectPlace a)).symm k) =
      ∑ j, if a j then x j else 0 := by
  rw [Finset.sum_filter, ← Equiv.sum_comp (fillPerm (selectPlace a))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Equiv.symm_apply_apply, fillPerm_apply_of_injective (injective_selectPlace a)]
  simp only [selectPlace_lt_ncard_iff]

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- If the selection of the cell `j` is known at the time `j`, then so is its preferred place. -/
theorem measurable_selectPlace {𝓖 : Filtration ℕ m} {a : Fin N → Set Ω} (ha : ∀ j : Fin N, MeasurableSet[𝓖 j] (a j)) (j : Fin N) :
    Measurable[𝓖 j] fun ω ↦ selectPlace (fun i ↦ ω ∈ a i) j := by
  let g (q : {i : Fin N // i ≤ j} → Prop) : Fin N := selectPlace (fun i ↦ ∃ h : i ≤ j, q ⟨i, h⟩) j
  have h1 : (fun ω ↦ selectPlace (fun i ↦ ω ∈ a i) j) = g ∘ fun ω (i : {i : Fin N // i ≤ j}) ↦ ω ∈ a i := by
    funext ω
    change selectPlace (fun i ↦ ω ∈ a i) j = selectPlace (fun i ↦ ∃ _ : i ≤ j, ω ∈ a i) j
    refine selectPlace_congr fun i hi ↦ ?_
    simp [hi]
  rw [h1]
  exact @Measurable.comp _ _ _ (𝓖 j) _ _ _ _ (measurable_of_countable g)
    ((@measurable_pi_iff _ _ _ (𝓖 j) _ _).2 fun i ↦ (@measurableSet_setOfPred _ (𝓖 j) _).1 (𝓖.mono i.2 _ (ha i)))

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Step for [kallenberg2021], Theorem 27.16, for predictable selections: the terms `D j` of a
finite `𝓖`-exchangeable sequence are selected on the events `a j`, known at the time `j`. If the
number of the selected terms is in `K`, then their sum is, in law, one of the partial sums with a
number of terms in `K`. -/
theorem measure_ncard_mem_and_lt_norm_sum_le {𝓖 : Filtration ℕ m} {D : Fin N → Ω → E} (hD : IsFiltrationExchangeableFin 𝓖 D P)
    {a : Fin N → Set Ω} (ha : ∀ j : Fin N, MeasurableSet[𝓖 j] (a j)) (K : Set ℕ) (ε : ℝ) :
    P {ω | {j | ω ∈ a j}.ncard ∈ K ∧ ε < ‖∑ j, (a j).indicator (D j) ω‖} ≤
      P {ω | ∃ i ≤ N, i ∈ K ∧ ε < ‖∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < i), D j ω‖} := by
  classical
  let B : Set (Fin N → E) := {x | ∃ i ≤ N, i ∈ K ∧ ε < ‖∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < i), x j‖}
  have hB : MeasurableSet B := by
    have h1 : B = ⋃ (i : ℕ) (_ : i ≤ N) (_ : i ∈ K), {x | ε < ‖∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < i), x j‖} := by
      ext x
      simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [h1]
    refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_lt measurable_const ?_
    exact (Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j).norm
  have h2 := (identDistrib_fillPerm_symm hD (measurable_selectPlace ha)).measure_mem_eq hB
  refine le_trans (measure_mono ?_) h2.le
  rintro ω ⟨h3, h4⟩
  refine ⟨{j | ω ∈ a j}.ncard, ?_, h3, ?_⟩
  · exact (Set.ncard_le_card _).trans_eq (Nat.card_fin N)
  · rw [sum_fillPerm_selectPlace_symm (fun j ↦ ω ∈ a j) fun j ↦ D j ω]
    simpa only [Set.indicator_apply] using h4

variable {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E} {T : ℝ≥0}

/-- A predictable selection of cells of the grid, with a number of cells in `K`: the sum of the
increments is, in law, an increment `X (t_i) - X 0` with `i ∈ K`. -/
theorem measure_ncard_mem_and_lt_norm_sum_gridIncrement_le (hX : IsFiltrationExchangeableUpTo 𝓕 X T P) {a : Fin N → Set Ω}
    (ha : ∀ j : Fin N, MeasurableSet[𝓕 (gridTime T N j)] (a j)) (K : Set ℕ) (ε : ℝ) :
    P {ω | {j | ω ∈ a j}.ncard ∈ K ∧ ε < ‖∑ j, (a j).indicator (gridIncrement X T N j) ω‖} ≤
      P {ω | ∃ i ≤ N, i ∈ K ∧ ε < ‖X (gridTime T N i) ω - X 0 ω‖} := by
  refine (measure_ncard_mem_and_lt_norm_sum_le (isFiltrationExchangeableFin_gridIncrement hX N) (fun j ↦ ?_) K ε).trans (measure_mono ?_)
  · rw [gridFiltration_apply 𝓕 T j.2.le]
    exact ha j
  · rintro ω ⟨i, hi, hiK, h⟩
    exact ⟨i, hi, hiK, by rwa [sum_gridIncrement X T hi] at h⟩

end Selection

/-! ### The tail function at the origin -/

section Tail

variable {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E] {P : Measure Ω} {X : ℝ≥0 → Ω → E}

/-- The probability that `X` moves by more than `ε` from its initial value up to the time `δ`:
`P {∃ s ≤ δ, ε < ‖X s - X 0‖}`. -/
noncomputable def initialTail (X : ℝ≥0 → Ω → E) (P : Measure Ω) (δ : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  P {ω | ∃ s ≤ δ, ε < ‖X s ω - X 0 ω‖}

/-- The tail function is nondecreasing in the time and nonincreasing in the level. -/
theorem initialTail_mono (X : ℝ≥0 → Ω → E) (P : Measure Ω) {δ δ' : ℝ≥0} {ε ε' : ℝ} (hδ : δ ≤ δ') (hε : ε' ≤ ε) :
    initialTail X P δ ε ≤ initialTail X P δ' ε' :=
  measure_mono fun _ ⟨s, hs, h⟩ ↦ ⟨s, hs.trans hδ, hε.trans_lt h⟩

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- For a process with regular paths, the event in `initialTail` is measurable up to a null set. -/
theorem nullMeasurableSet_initialTail (hXm : ∀ t, Measurable (X t)) (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (δ : ℝ≥0) (ε : ℝ) :
    NullMeasurableSet {ω | ∃ s ≤ δ, ε < ‖X s ω - X 0 ω‖} P := by
  have h1 (t : ℝ≥0) : MeasurableSet {ω | ε < ‖X t ω - X 0 ω‖} := measurableSet_lt measurable_const ((hXm t).sub (hXm 0)).norm
  have h2 : MeasurableSet ({ω | ε < ‖X δ ω - X 0 ω‖} ∪
      ⋃ (n : ℕ) (_ : TopologicalSpace.denseSeq ℝ≥0 n ≤ δ), {ω | ε < ‖X (TopologicalSpace.denseSeq ℝ≥0 n) ω - X 0 ω‖}) :=
    (h1 δ).union (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ h1 _)
  refine h2.nullMeasurableSet.congr ?_
  filter_upwards [hXc] with ω hω
  refine propext ⟨?_, ?_⟩
  · rintro (h | h)
    · exact ⟨δ, le_rfl, h⟩
    · obtain ⟨n, h⟩ := Set.mem_iUnion.1 h
      obtain ⟨hn, h⟩ := Set.mem_iUnion.1 h
      exact ⟨_, hn, h⟩
  · rintro ⟨s, hs, h⟩
    rcases hs.eq_or_lt with rfl | hs
    · exact Or.inl h
    · right
      have h3 : ∀ᶠ u in 𝓝[>] s, ε < ‖X u ω - X 0 ω‖ :=
        ((hω.isRightContinuous s).tendsto.sub_const (X 0 ω)).norm.eventually (lt_mem_nhds h)
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h3.and (Ioo_mem_nhdsGT hs))
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between hu
      obtain ⟨h4, h5⟩ := hsub hn
      exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨h5.2.le, h4⟩⟩

/-- For a process with regular paths, the tail function tends to `0` with the time. -/
theorem tendsto_initialTail_nhds_zero [IsFiniteMeasure P] (hXm : ∀ t, Measurable (X t)) (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun δ ↦ initialTail X P δ ε) (𝓝 0) (𝓝 0) := by
  let s (n : ℕ) : Set Ω := {ω | ∃ s ≤ (1 / ((n : ℝ≥0) + 1)), ε < ‖X s ω - X 0 ω‖}
  have h1 : Tendsto (P ∘ s) atTop (𝓝 (P (⋂ n, s n))) := by
    refine tendsto_measure_iInter_atTop (fun n ↦ nullMeasurableSet_initialTail hXm hXc _ ε) (fun i j hij ω ⟨r, hr, h⟩ ↦ ⟨r, hr.trans ?_, h⟩)
      ⟨0, measure_ne_top _ _⟩
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h2 : P (⋂ n, s n) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hXc] with ω hω hmem
    have h3 : Tendsto (fun u ↦ ‖X u ω - X 0 ω‖) (𝓝[>] 0) (𝓝 ‖X 0 ω - X 0 ω‖) :=
      ((hω.isRightContinuous 0).tendsto.sub_const (X 0 ω)).norm
    rw [sub_self, norm_zero] at h3
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h3.eventually (gt_mem_nhds hε))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ≥0) < u from hu)
    obtain ⟨r, hr, h⟩ := Set.mem_iInter.1 hmem n
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [sub_self, norm_zero] at h
      exact h.not_gt hε
    · exact lt_asymm h (hsub ⟨pos_iff_ne_zero.2 hr0, hr.trans_lt hn⟩)
  rw [h2] at h1
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 h1 η hη).exists
  filter_upwards [Iio_mem_nhds (show (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) by positivity)] with δ hδ
  exact (initialTail_mono X P (le_of_lt hδ) le_rfl).trans hn

/-- For a process with regular paths, the tail function tends to `0` as the level tends to infinity.
-/
theorem tendsto_initialTail_atTop [IsFiniteMeasure P] (hXm : ∀ t, Measurable (X t)) (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (δ : ℝ≥0) :
    Tendsto (fun ε ↦ initialTail X P δ ε) atTop (𝓝 0) := by
  let s (n : ℕ) : Set Ω := {ω | ∃ s ≤ δ, (n : ℝ) < ‖X s ω - X 0 ω‖}
  have h1 : Tendsto (P ∘ s) atTop (𝓝 (P (⋂ n, s n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ nullMeasurableSet_initialTail hXm hXc δ n)
      (fun i j hij ω ⟨r, hr, h⟩ ↦ ⟨r, hr, (Nat.cast_le.2 hij).trans_lt h⟩) ⟨0, measure_ne_top _ _⟩
  have h2 : P (⋂ n, s n) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hXc] with ω hω hmem
    obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hω (isCompact_Icc (a := 0) (b := δ))).exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_ge (C + C)
    obtain ⟨r, hr, h⟩ := Set.mem_iInter.1 hmem n
    have h3 := hC _ ⟨r, ⟨zero_le, hr⟩, rfl⟩
    have h4 := hC _ ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
    exact absurd (h.trans_le ((norm_sub_le _ _).trans (add_le_add h3 h4))) (not_lt.2 hn)
  rw [h2] at h1
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 h1 η hη).exists
  filter_upwards [eventually_ge_atTop (n : ℝ)] with ε hε
  exact (initialTail_mono X P le_rfl hε).trans hn

variable [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {T : ℝ≥0} {N : ℕ}

/-- A predictable selection of cells of the grid with the total length at most `δ` has a small sum
of increments: the bound is the tail function of `X` at the time `δ`. The total length of `L` cells
is `gridTime T N L = L T / N`. -/
theorem measure_gridTime_ncard_le_and_lt_norm_sum_le_initialTail (hX : IsFiltrationExchangeableUpTo 𝓕 X T P) {a : Fin N → Set Ω}
    (ha : ∀ j : Fin N, MeasurableSet[𝓕 (gridTime T N j)] (a j)) (δ : ℝ≥0) (ε : ℝ) :
    P {ω | gridTime T N {j | ω ∈ a j}.ncard ≤ δ ∧ ε < ‖∑ j, (a j).indicator (gridIncrement X T N j) ω‖} ≤ initialTail X P δ ε :=
  (measure_ncard_mem_and_lt_norm_sum_gridIncrement_le hX ha {i | gridTime T N i ≤ δ} ε).trans
    (measure_mono fun _ ⟨i, _, hi, h⟩ ↦ ⟨gridTime T N i, hi, h⟩)

/-- The sum of the increments over any predictable selection of cells of the grid is bounded by the
tail function of `X` at the time `T`. -/
theorem measure_lt_norm_sum_le_initialTail (hX : IsFiltrationExchangeableUpTo 𝓕 X T P) {a : Fin N → Set Ω}
    (ha : ∀ j : Fin N, MeasurableSet[𝓕 (gridTime T N j)] (a j)) (ε : ℝ) :
    P {ω | ε < ‖∑ j, (a j).indicator (gridIncrement X T N j) ω‖} ≤ initialTail X P T ε := by
  have h1 (ω : Ω) : gridTime T N {j | ω ∈ a j}.ncard ≤ T :=
    gridTime_le T ((Set.ncard_le_card _).trans_eq (Nat.card_fin N))
  simpa only [h1, true_and] using measure_gridTime_ncard_le_and_lt_norm_sum_le_initialTail hX ha T ε

end Tail

end Kallenberg.Internal.StochasticIntegrators
