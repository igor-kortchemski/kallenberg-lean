/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions

/-! # Auxiliary results: Iterated differences and the hitting function of a random set

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.AlternatingFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

/-! ### Iterated differences and permutations -/

/-- [kallenberg2021], before Corollary 34.16: the iterated differences do not depend on the order of
the sets. -/
theorem unionDifference_perm {S : Type*} (h : Set S → ℝ) {l l' : List (Set S)} (hl : l.Perm l') (U : Set S) :
    unionDifference h l U = unionDifference h l' U := by
  induction hl generalizing U with
  | nil => rfl
  | cons V _ ih =>
      simp only [unionDifference]
      rw [ih (U ∪ V), ih U]
  | swap V W l =>
      simp only [unionDifference]
      rw [Set.union_right_comm U V W]
      ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ U).trans (ih₂ U)

/-! ### The indicator of the sets contained in a fixed set -/

/-- For a set `A`, the real-valued set function `U ↦ 1` if `U ⊆ A` and `0` otherwise. -/
noncomputable def subsetIndicator {S : Type*} (A : Set S) : Set S → ℝ :=
  fun U ↦ if U ⊆ A then 1 else 0

/-- For `e_A(U) = 1` if `U ⊆ A` and `0` otherwise, `(-1)^{|l|} Δ_l e_A(U)` is `1` if `U ⊆ A` and no
member of `l` is contained in `A`, and `0` otherwise. -/
theorem neg_one_pow_mul_unionDifference_subsetIndicator {S : Type*} (A : Set S) (l : List (Set S))
    (U : Set S) :
    (-1) ^ l.length * unionDifference (subsetIndicator A) l U =
      if U ⊆ A ∧ ∀ V ∈ l, ¬ V ⊆ A then 1 else 0 := by
  induction l generalizing U with
  | nil => simp [unionDifference, subsetIndicator]
  | cons V l ih =>
      simp only [List.length_cons]
      rw [pow_succ]
      change (-1 : ℝ) ^ l.length * -1 *
          (unionDifference (subsetIndicator A) l (U ∪ V) - unionDifference (subsetIndicator A) l U) =
        if U ⊆ A ∧ ∀ X ∈ V :: l, ¬ X ⊆ A then 1 else 0
      have h1 := ih (U ∪ V)
      have h2 := ih U
      calc
        (-1 : ℝ) ^ l.length * -1 *
            (unionDifference (subsetIndicator A) l (U ∪ V) - unionDifference (subsetIndicator A) l U)
            = -((-1 : ℝ) ^ l.length * unionDifference (subsetIndicator A) l (U ∪ V))
                + (-1 : ℝ) ^ l.length * unionDifference (subsetIndicator A) l U := by ring
        _ = -(if (U ∪ V) ⊆ A ∧ ∀ X ∈ l, ¬ X ⊆ A then 1 else 0)
              + (if U ⊆ A ∧ ∀ X ∈ l, ¬ X ⊆ A then 1 else 0) := by rw [h1, h2]
        _ = (if U ⊆ A ∧ ∀ X ∈ V :: l, ¬ X ⊆ A then 1 else 0) := by
              by_cases hUA : U ⊆ A <;> by_cases hVA : V ⊆ A <;>
                by_cases hrest : ∀ X ∈ l, ¬ X ⊆ A <;>
                simp_all [Set.union_subset_iff]

/-! ### Linearity and locality of iterated differences -/

/-- The iterated differences are additive in the set function. -/
theorem unionDifference_add {S : Type*} (h₁ h₂ : Set S → ℝ) (l : List (Set S)) (U : Set S) :
    unionDifference (fun W ↦ h₁ W + h₂ W) l U =
      unionDifference h₁ l U + unionDifference h₂ l U := by
  induction l generalizing U with
  | nil => rfl
  | cons V l ih =>
      change unionDifference (fun W ↦ h₁ W + h₂ W) l (U ∪ V) -
          unionDifference (fun W ↦ h₁ W + h₂ W) l U =
        (unionDifference h₁ l (U ∪ V) - unionDifference h₁ l U) +
          (unionDifference h₂ l (U ∪ V) - unionDifference h₂ l U)
      rw [ih (U ∪ V), ih U]
      ring

/-- The iterated differences commute with multiplication by a constant. -/
theorem unionDifference_const_mul {S : Type*} (c : ℝ) (h : Set S → ℝ) (l : List (Set S)) (U : Set S) :
    unionDifference (fun W ↦ c * h W) l U = c * unionDifference h l U := by
  induction l generalizing U with
  | nil => rfl
  | cons V l ih =>
      change unionDifference (fun W ↦ c * h W) l (U ∪ V) -
          unionDifference (fun W ↦ c * h W) l U =
        c * (unionDifference h l (U ∪ V) - unionDifference h l U)
      rw [ih (U ∪ V), ih U]
      ring

/-- The iterated difference of a constant set function vanishes as soon as the list of sets is
nonempty. -/
theorem unionDifference_const_of_ne_nil {S : Type*} (c : ℝ) :
    ∀ (l : List (Set S)), l ≠ [] → ∀ U : Set S, unionDifference (fun _ ↦ c) l U = 0
  | [], hl, _ => absurd rfl hl
  | [V], _, U => by simp [unionDifference]
  | V :: W :: l, _, U => by
      have h1 := unionDifference_const_of_ne_nil c (W :: l) (by simp) (U ∪ V)
      have h2 := unionDifference_const_of_ne_nil c (W :: l) (by simp) U
      change unionDifference (fun _ ↦ c) (W :: l) (U ∪ V) -
          unionDifference (fun _ ↦ c) (W :: l) U = 0
      rw [h1, h2]
      ring

/-- The iterated differences commute with finite sums of set functions. -/
theorem unionDifference_sum {S : Type*} {ι : Type*} (s : Finset ι) (h : ι → Set S → ℝ)
    (l : List (Set S)) (U : Set S) :
    unionDifference (fun W ↦ ∑ i ∈ s, h i W) l U =
      ∑ i ∈ s, unionDifference (h i) l U := by
  classical
  induction s using Finset.induction_on generalizing l U with
  | empty =>
      have hzero : (fun W : Set S ↦ ∑ i ∈ (∅ : Finset ι), h i W) = fun _ ↦ (0 : ℝ) := by
        ext W
        simp
      by_cases hl : l = []
      · subst l
        simp [unionDifference]
      · rw [hzero, unionDifference_const_of_ne_nil 0 l hl U]
        simp
  | insert a s ha ih =>
      have hfun : (fun W : Set S ↦ ∑ i ∈ insert a s, h i W) =
          fun W ↦ h a W + ∑ i ∈ s, h i W := by
        ext W
        rw [Finset.sum_insert ha]
      rw [hfun, unionDifference_add, ih l U, Finset.sum_insert ha]

/-- The iterated differences commute with finite linear combinations of set functions. -/
theorem unionDifference_sum_mul {S : Type*} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (h : ι → Set S → ℝ) (l : List (Set S)) (U : Set S) :
    unionDifference (fun W ↦ ∑ i ∈ s, c i * h i W) l U =
      ∑ i ∈ s, c i * unionDifference (h i) l U := by
  rw [unionDifference_sum s (fun i W ↦ c i * h i W) l U]
  exact Finset.sum_congr rfl fun i _ ↦ unionDifference_const_mul (c i) (h i) l U

/-- If two set functions agree on a class of sets closed under binary unions, then their iterated
differences agree at every set of the class, with the list taken from the class. -/
theorem unionDifference_congr_of_eq_on_unionClosed {S : Type*} {h h' : Set S → ℝ} {𝒰 : Set (Set S)}
    (hunion : ∀ V ∈ 𝒰, ∀ W ∈ 𝒰, V ∪ W ∈ 𝒰) (heq : ∀ W ∈ 𝒰, h W = h' W) :
    ∀ (l : List (Set S)), (∀ V ∈ l, V ∈ 𝒰) → ∀ U ∈ 𝒰,
      unionDifference h l U = unionDifference h' l U
  | [], _, U, hU => heq U hU
  | V :: l, hl, U, hU => by
      have hV : V ∈ 𝒰 := hl V (by simp)
      have hl' : ∀ W ∈ l, W ∈ 𝒰 := fun W hW => hl W (by simp [hW])
      have h1 := unionDifference_congr_of_eq_on_unionClosed hunion heq l hl' (U ∪ V) (hunion U hU V hV)
      have h2 := unionDifference_congr_of_eq_on_unionClosed hunion heq l hl' U hU
      change unionDifference h l (U ∪ V) - unionDifference h l U =
        unionDifference h' l (U ∪ V) - unionDifference h' l U
      rw [h1, h2]

/-! ### Hitting indicators and integration -/

/-- The event that the random set `φ` hits a fixed set `W`. -/
private def hittingSet {S Ω : Type*} (φ : Ω → Set S) (W : Set S) : Set Ω :=
  {ω | (φ ω ∩ W).Nonempty}

/-- The indicator of the event that `φ` hits `W`, as a real-valued function. -/
private noncomputable def hittingIndicator {S Ω : Type*} (φ : Ω → Set S) (W : Set S) : Ω → ℝ :=
  (hittingSet φ W).indicator (1 : Ω → ℝ)

/-- The event that `φ` misses `U` and hits every member of a list `l`. -/
private def missingAndHittingEvent {S Ω : Type*} (φ : Ω → Set S) (l : List (Set S)) (U : Set S) :
    Set Ω :=
  {ω | φ ω ∩ U = ∅ ∧ ∀ V ∈ l, (φ ω ∩ V).Nonempty}

/-- The event of hitting `U ∪ V` is the union of the events of hitting `U` and of hitting `V`. -/
private lemma measurableSet_hitting_union {S Ω : Type*} {m : MeasurableSpace Ω} {φ : Ω → Set S} {U V : Set S}
    (hU : MeasurableSet (hittingSet φ U)) (hV : MeasurableSet (hittingSet φ V)) :
    MeasurableSet (hittingSet φ (U ∪ V)) := by
  have hset : hittingSet φ (U ∪ V) = hittingSet φ U ∪ hittingSet φ V := by
    ext ω
    simp [hittingSet, Set.inter_union_distrib_left, Set.union_nonempty]
  rw [hset]
  exact hU.union hV

/-- The event of hitting every member of a list is measurable. -/
private lemma measurableSet_forall_hitting {S Ω : Type*} {m : MeasurableSpace Ω} {φ : Ω → Set S} :
    ∀ (l : List (Set S)), (∀ V ∈ l, MeasurableSet (hittingSet φ V)) →
      MeasurableSet {ω | ∀ V ∈ l, (φ ω ∩ V).Nonempty}
  | [], _ => by simp
  | V :: l, hl => by
      have hV : MeasurableSet (hittingSet φ V) := hl V (by simp)
      have hl' : ∀ W ∈ l, MeasurableSet (hittingSet φ W) := fun W hW => hl W (by simp [hW])
      have hset : {ω | ∀ W ∈ V :: l, (φ ω ∩ W).Nonempty} =
          hittingSet φ V ∩ {ω | ∀ W ∈ l, (φ ω ∩ W).Nonempty} := by
        ext ω
        simp [hittingSet]
      rw [hset]
      exact hV.inter (measurableSet_forall_hitting l hl')

/-- The event `missingAndHittingEvent φ l U` is measurable whenever all its hitting events are. -/
private lemma measurableSet_missingAndHittingEvent {S Ω : Type*} {m : MeasurableSpace Ω} {φ : Ω → Set S}
    (l : List (Set S)) (U : Set S) (hU : MeasurableSet (hittingSet φ U))
    (hl : ∀ V ∈ l, MeasurableSet (hittingSet φ V)) :
    MeasurableSet (missingAndHittingEvent φ l U) := by
  have hmiss : MeasurableSet {ω | φ ω ∩ U = ∅} := by
    have hset : {ω | φ ω ∩ U = ∅} = (hittingSet φ U)ᶜ := by
      ext ω
      simp [hittingSet, Set.nonempty_iff_ne_empty]
    rw [hset]
    exact hU.compl
  have hhit : MeasurableSet {ω | ∀ V ∈ l, (φ ω ∩ V).Nonempty} :=
    measurableSet_forall_hitting l hl
  have hset : missingAndHittingEvent φ l U =
      {ω | φ ω ∩ U = ∅} ∩ {ω | ∀ V ∈ l, (φ ω ∩ V).Nonempty} := by
    ext ω
    simp [missingAndHittingEvent]
  rw [hset]
  exact hmiss.inter hhit

/-- Pointwise form of the alternating difference identity for a hitting indicator: for a fixed
`ω` and a nonempty list `l`, the signed iterated difference of the hitting indicators is the
indicator of missing `U` and hitting every member of `l`. -/
private lemma neg_one_pow_mul_unionDifference_hittingIndicator_apply {S Ω : Type*} {φ : Ω → Set S}
    {l : List (Set S)} (hl : l ≠ []) (U : Set S) (ω : Ω) :
    (-1) ^ (l.length + 1) * unionDifference (fun W ↦ hittingIndicator φ W ω) l U =
      (missingAndHittingEvent φ l U).indicator (1 : Ω → ℝ) ω := by
  set A : Set S := (φ ω)ᶜ
  have hfun : (fun W : Set S ↦ hittingIndicator φ W ω) = fun W ↦ 1 - subsetIndicator A W := by
    funext W
    have hiff : W ⊆ A ↔ ¬ (φ ω ∩ W).Nonempty := by
      simp [A, Set.subset_compl_iff_disjoint_right, Set.disjoint_iff_inter_eq_empty,
        Set.nonempty_iff_ne_empty, Set.inter_comm]
    by_cases h : (φ ω ∩ W).Nonempty
    · have hnot : ¬ W ⊆ A := fun hp => (hiff.mp hp) h
      simp [hittingIndicator, hittingSet, subsetIndicator, h, hnot]
    · have hp : W ⊆ A := hiff.mpr h
      simp [hittingIndicator, hittingSet, subsetIndicator, h, hp]
  rw [hfun]
  have hsplit : unionDifference (fun W ↦ 1 - subsetIndicator A W) l U =
      unionDifference (fun _ : Set S ↦ (1 : ℝ)) l U +
        unionDifference (fun W ↦ (-1) * subsetIndicator A W) l U := by
    rw [← unionDifference_add]
    congr 1
    ext W
    ring
  rw [hsplit, unionDifference_const_of_ne_nil 1 l hl, zero_add, unionDifference_const_mul]
  have hpow : (-1 : ℝ) ^ (l.length + 1) * (-1) = (-1 : ℝ) ^ l.length := by
    rw [pow_succ, mul_assoc, show (-1 : ℝ) * -1 = 1 by norm_num, mul_one]
  calc
    (-1 : ℝ) ^ (l.length + 1) * ((-1) * unionDifference (subsetIndicator A) l U)
        = ((-1 : ℝ) ^ (l.length + 1) * (-1)) * unionDifference (subsetIndicator A) l U := by ring
    _ = (-1 : ℝ) ^ l.length * unionDifference (subsetIndicator A) l U := by rw [hpow]
    _ = (if U ⊆ A ∧ ∀ V ∈ l, ¬ V ⊆ A then 1 else 0) :=
          neg_one_pow_mul_unionDifference_subsetIndicator A l U
    _ = (missingAndHittingEvent φ l U).indicator (1 : Ω → ℝ) ω := by
          have hiff : (U ⊆ A ∧ ∀ V ∈ l, ¬ V ⊆ A) ↔
              (φ ω ∩ U = ∅ ∧ ∀ V ∈ l, (φ ω ∩ V).Nonempty) := by
            simp [A, Set.subset_compl_iff_disjoint_right, Set.disjoint_iff_inter_eq_empty,
              Set.nonempty_iff_ne_empty, Set.inter_comm]
          rw [if_congr hiff rfl rfl, Set.indicator_apply]
          by_cases h : φ ω ∩ U = ∅ ∧ ∀ V ∈ l, (φ ω ∩ V).Nonempty
          · have hmem : ω ∈ missingAndHittingEvent φ l U := h
            rw [ite_eq_left h, ite_eq_left hmem]
            rfl
          · have hmem : ¬ (ω ∈ missingAndHittingEvent φ l U) := fun hc => h hc
            rw [ite_eq_right h, ite_eq_right hmem]

/-- The iterated differences of hitting indicators are integrable, and their integral is the
iterated difference of the integrals. Measurability of hitting events is carried along the
induction, since the event of hitting a union is the union of the events of hitting the pieces. -/
private lemma integral_unionDifference_hittingIndicator {S Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → Set S} :
    ∀ (l : List (Set S)) (U : Set S),
      MeasurableSet (hittingSet φ U) →
      (∀ V ∈ l, MeasurableSet (hittingSet φ V)) →
      Integrable (fun ω ↦ unionDifference (fun W ↦ hittingIndicator φ W ω) l U) P ∧
      ∫ ω, unionDifference (fun W ↦ hittingIndicator φ W ω) l U ∂P =
        unionDifference (fun W ↦ P.real (hittingSet φ W)) l U
  | [], U, hU, _ => by
      have hfun : (fun ω ↦ unionDifference (fun W ↦ hittingIndicator φ W ω) [] U) =
          hittingIndicator φ U := rfl
      refine ⟨?_, ?_⟩
      · rw [hfun]
        exact (integrable_const (1 : ℝ)).indicator hU
      · rw [hfun]
        change ∫ ω, (hittingSet φ U).indicator (1 : Ω → ℝ) ω ∂P = P.real (hittingSet φ U)
        exact integral_indicator_one hU
  | V :: l, U, hU, hl => by
      have hV : MeasurableSet (hittingSet φ V) := hl V (by simp)
      have hl' : ∀ W ∈ l, MeasurableSet (hittingSet φ W) := fun W hW => hl W (by simp [hW])
      have hUV : MeasurableSet (hittingSet φ (U ∪ V)) := measurableSet_hitting_union hU hV
      obtain ⟨hInt1, hEq1⟩ :=
        integral_unionDifference_hittingIndicator (P := P) l (U ∪ V) hUV hl'
      obtain ⟨hInt2, hEq2⟩ :=
        integral_unionDifference_hittingIndicator (P := P) l U hU hl'
      refine ⟨?_, ?_⟩
      · change Integrable (fun ω ↦ unionDifference (fun W ↦ hittingIndicator φ W ω) l (U ∪ V) -
          unionDifference (fun W ↦ hittingIndicator φ W ω) l U) P
        exact hInt1.sub hInt2
      · change ∫ ω, (unionDifference (fun W ↦ hittingIndicator φ W ω) l (U ∪ V) -
          unionDifference (fun W ↦ hittingIndicator φ W ω) l U) ∂P =
          unionDifference (fun W ↦ P.real (hittingSet φ W)) l (U ∪ V) -
            unionDifference (fun W ↦ P.real (hittingSet φ W)) l U
        rw [integral_sub hInt1 hInt2, hEq1, hEq2]

/-! ### The hitting function of a random set -/

/-- Check of `IsAlternatingOn`: for a random set `φ` and its hitting function
`h(U) = P {φ ∩ U ≠ ∅}`, the number `(-1)^{n+1} Δ_{U₁, …, U_n} h (U)`, `n ≥ 1`, is the probability
that `φ` misses `U` and hits each of `U₁, …, U_n`. In particular `h` is alternating. -/
theorem neg_one_pow_mul_unionDifference_eq_and_isAlternatingOn {S : Type*} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → Set S} {𝒰 : Set (Set S)}
    (hφ : ∀ U ∈ 𝒰, MeasurableSet {ω | (φ ω ∩ U).Nonempty}) :
    (∀ l : List (Set S), l ≠ [] → (∀ V ∈ l, V ∈ 𝒰) → ∀ U ∈ 𝒰,
      (-1) ^ (l.length + 1) * unionDifference (fun U ↦ P.real {ω | (φ ω ∩ U).Nonempty}) l U =
        P.real {ω | φ ω ∩ U = ∅ ∧ ∀ V ∈ l, (φ ω ∩ V).Nonempty}) ∧
      IsAlternatingOn (fun U ↦ P.real {ω | (φ ω ∩ U).Nonempty}) 𝒰 := by
  have hmain : ∀ (l : List (Set S)), l ≠ [] → (∀ V ∈ l, V ∈ 𝒰) → ∀ U ∈ 𝒰,
      (-1) ^ (l.length + 1) * unionDifference (fun W ↦ P.real (hittingSet φ W)) l U =
        P.real (missingAndHittingEvent φ l U) := by
    intro l hl hmem U hU
    have hUmeas : MeasurableSet (hittingSet φ U) := hφ U hU
    have hlmeas : ∀ V ∈ l, MeasurableSet (hittingSet φ V) := fun V hV => hφ V (hmem V hV)
    have hint : ∫ ω, unionDifference (fun W ↦ hittingIndicator φ W ω) l U ∂P =
        unionDifference (fun W ↦ P.real (hittingSet φ W)) l U :=
      (integral_unionDifference_hittingIndicator (P := P) l U hUmeas hlmeas).2
    have hpt : ∀ ω, (-1) ^ (l.length + 1) * unionDifference (fun W ↦ hittingIndicator φ W ω) l U =
        (missingAndHittingEvent φ l U).indicator (1 : Ω → ℝ) ω :=
      fun ω => neg_one_pow_mul_unionDifference_hittingIndicator_apply hl U ω
    have hmeasEvent : MeasurableSet (missingAndHittingEvent φ l U) :=
      measurableSet_missingAndHittingEvent l U hUmeas hlmeas
    calc
      (-1) ^ (l.length + 1) * unionDifference (fun W ↦ P.real (hittingSet φ W)) l U
          = (-1) ^ (l.length + 1) * ∫ ω, unionDifference (fun W ↦ hittingIndicator φ W ω) l U ∂P := by
              rw [hint]
      _ = ∫ ω, (-1) ^ (l.length + 1) * unionDifference (fun W ↦ hittingIndicator φ W ω) l U ∂P := by
              rw [integral_const_mul]
      _ = ∫ ω, (missingAndHittingEvent φ l U).indicator (1 : Ω → ℝ) ω ∂P := by
              exact integral_congr_ae (ae_of_all _ hpt)
      _ = P.real (missingAndHittingEvent φ l U) := integral_indicator_one hmeasEvent
  refine ⟨?_, ?_⟩
  · intro l hl hmem U hU
    have h := hmain l hl hmem U hU
    simpa only [hittingSet, missingAndHittingEvent] using h
  · intro l hl hmem U hU
    have h := hmain l hl hmem U hU
    simp only [hittingSet, missingAndHittingEvent] at h
    rw [h]
    exact measureReal_nonneg

end Kallenberg.Internal.PotentialTheory
