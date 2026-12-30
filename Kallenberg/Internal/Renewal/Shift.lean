/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.Renewal.InitialLaws
public import Kallenberg.Internal.Renewal.FutureMeasures
public import Kallenberg.RandomWalk.RecurrenceCriteria

/-! # Auxiliary results ([kallenberg2021], 12.19 to 12.22)

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RenewalBasic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Function ENNReal NNReal Topology

namespace Kallenberg.Internal.Renewal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}

/-- `[kallenberg2021], Theorem 12.19`: a translate of a walk is a walk, with the translated initial
law. -/
theorem isRandomWalkFrom_sub_const (hX : IsRandomWalkFrom X μ ν P) (t : ℝ) :
    IsRandomWalkFrom (fun n ω ↦ X n ω - t) μ (ν.map fun x ↦ x - t) P := by
  obtain ⟨hX0, ξ, hξi, hξlaw, hind, hsum⟩ :=
    (isRandomWalkFrom_iff_exists_iid_sum (P := P) (X := X)).1 hX
  refine (isRandomWalkFrom_iff_exists_iid_sum (P := P)
    (X := fun n ω ↦ X n ω - t) (μ := μ) (ν := ν.map fun x ↦ x - t)).2 ?_
  have h0 : HasLaw (fun ω ↦ X 0 ω - t) (ν.map fun x ↦ x - t) P :=
    (hasLaw_map (measurable_id.sub_const t).aemeasurable).comp hX0
  refine ⟨h0, ξ, hξi, hξlaw, ?_, ?_⟩
  · exact hind.comp (measurable_id.sub_const t) measurable_id
  · filter_upwards [hsum] with ω hω n
    rw [hω n]
    ring

/-- `[kallenberg2021], Theorem 12.19`: a walk whose step law has a positive mean, possibly infinite,
or a renewal process, reaches `[t, ∞)`. -/
theorem ae_exists_le_of_nonneg_step (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ) (t : ℝ) : ∀ᵐ ω ∂P, ∃ n, t ≤ X n ω := by
  -- The centered walk `Y n = X n - X 0` is a random walk with step law `μ`.
  let Y : ℕ → Ω → ℝ := fun n ω ↦ X n ω - X 0 ω
  have hY : IsRandomWalk Y P := hX.isRandomWalk_sub
  have hstep : HasLaw (Y 1) μ P := hX.hasLaw_step
  -- The positive part of the mean is positive, the negative part vanishes.
  have hneg : ∫⁻ ω, ENNReal.ofReal (-Y 1 ω) ∂P = 0 := by
    have h1 : ∫⁻ ω, ENNReal.ofReal (-Y 1 ω) ∂P = ∫⁻ x, ENNReal.ofReal (-x) ∂μ :=
      hstep.lintegral_comp (f := fun x : ℝ => ENNReal.ofReal (-x))
        (measurable_id.neg).ennreal_ofReal.aemeasurable
    rw [h1]
    refine (lintegral_eq_zero_iff' (measurable_id.neg).ennreal_ofReal.aemeasurable).2 ?_
    filter_upwards [compl_mem_ae_iff.2 hμ] with x hx
    have hx0 : 0 ≤ x := not_lt.1 (by simpa using hx)
    have hx' : -x ≤ 0 := neg_nonpos.mpr hx0
    simp [ENNReal.ofReal_of_nonpos hx']
  have hpos' : ∫⁻ ω, ENNReal.ofReal (Y 1 ω) ∂P = ∫⁻ x, ENNReal.ofReal x ∂μ :=
    hstep.lintegral_comp measurable_id.ennreal_ofReal.aemeasurable
  have hmean : ∫⁻ ω, ENNReal.ofReal (-Y 1 ω) ∂P < ∫⁻ ω, ENNReal.ofReal (Y 1 ω) ∂P := by
    rw [hneg, hpos']
    exact hpos
  have htop := (ae_tendsto_atTop_and_isTransientWalk_of_mean_pos hY hmean).1
  filter_upwards [htop] with ω hω
  obtain ⟨n, hn⟩ := tendsto_atTop_atTop.1 hω (t - X 0 ω)
  refine ⟨n, ?_⟩
  have h1 : t - X 0 ω ≤ Y n ω := hn n le_rfl
  have h2 : Y n ω + X 0 ω = X n ω := by simp [Y]
  linarith

/-! ### First entrance for a walk with an initial law -/

section FirstEntrance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option linter.unusedSectionVars false in
/-- The first entrance time into a measurable set is measurable. -/
private lemma measurable_sInf_firstHit {α : Type*} [MeasurableSpace α]
    {A : Set E} (hA : MeasurableSet A) {f : ℕ → α → E} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ sInf {k | f k ω ∈ A}) := by
  refine measurable_to_countable' fun n ↦ ?_
  change MeasurableSet {ω | sInf {k | f k ω ∈ A} = n}
  cases n with
  | zero =>
    have hset : {ω | sInf {k | f k ω ∈ A} = 0} =
        (f 0 ⁻¹' A) ∪ (⋂ k, (f k ⁻¹' A)ᶜ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Nat.sInf_eq_zero, Set.mem_union, Set.mem_preimage,
        Set.mem_iInter, Set.mem_compl_iff, Set.eq_empty_iff_forall_notMem]
    rw [hset]
    exact (hf 0 hA).union (MeasurableSet.iInter fun k ↦ (hf k hA).compl)
  | succ m =>
    have hset : {ω | sInf {k | f k ω ∈ A} = m + 1} =
        (f (m + 1) ⁻¹' A) ∩ (⋂ k ∈ Finset.range (m + 1), (f k ⁻¹' A)ᶜ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
        Finset.mem_range, Set.mem_compl_iff]
      constructor
      · intro h
        have hne : {k | f k ω ∈ A}.Nonempty := Nat.nonempty_of_sInf_eq_succ h
        refine ⟨?_, fun k hk hmem ↦ ?_⟩
        · have := Nat.sInf_mem hne
          rwa [h] at this
        · have hklt : k < sInf {j | f j ω ∈ A} := by omega
          exact Nat.notMem_of_lt_sInf hklt hmem
      · rintro ⟨hmem, hnone⟩
        have hne : {k | f k ω ∈ A}.Nonempty := ⟨m + 1, hmem⟩
        have hmem_sInf := Nat.sInf_mem hne
        have hle : sInf {k | f k ω ∈ A} ≤ m + 1 := Nat.sInf_le hmem
        have hge : m + 1 ≤ sInf {k | f k ω ∈ A} := by
          by_contra hle'
          have hlt : sInf {k | f k ω ∈ A} < m + 1 := Nat.lt_of_not_ge hle'
          exact hnone _ hlt hmem_sInf
        omega
    rw [hset]
    refine MeasurableSet.inter (hf (m + 1) hA) ?_
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk ↦ (hf k hA).compl

/-- The walk on the product of the initial value and the steps. -/
private def shiftZ (n : ℕ) (p : E × (ℕ → E)) : E := p.1 + nodePathWalk n p.2

private def shiftHitSet (A : Set E) : Set (E × (ℕ → E)) :=
  {p | ∃ k, shiftZ k p ∈ A}

private noncomputable def shiftT (A : Set E) (p : E × (ℕ → E)) : ℕ :=
  sInf {k | shiftZ k p ∈ A}

private def shiftTail (n : ℕ) (p : E × (ℕ → E)) : ℕ → E :=
  fun i ↦ p.2 (n + i)

set_option linter.unusedSectionVars false in
private lemma measurable_shiftZ (n : ℕ) : Measurable (shiftZ (E := E) n) :=
  measurable_fst.add (((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i :
    Measurable (nodePathWalk n : (ℕ → E) → E))).comp measurable_snd)

set_option linter.unusedSectionVars false in
private lemma measurable_shiftT {A : Set E} (hA : MeasurableSet A) :
    Measurable (shiftT (E := E) A) :=
  measurable_sInf_firstHit hA (f := fun n p ↦ shiftZ (E := E) n p) fun n ↦ measurable_shiftZ n

set_option linter.unusedSectionVars false in
private lemma measurableSet_shiftHit {A : Set E} (hA : MeasurableSet A) :
    MeasurableSet (shiftHitSet (E := E) A) := by
  have hset : shiftHitSet (E := E) A = ⋃ n, shiftZ (E := E) n ⁻¹' A := by
    ext p
    simp [shiftHitSet]
  rw [hset]
  exact MeasurableSet.iUnion fun n ↦ (measurable_shiftZ n) hA

set_option linter.unusedSectionVars false in
private lemma measurable_shiftTail (n : ℕ) : Measurable (shiftTail (E := E) n) :=
  measurable_pi_iff.2 fun i ↦ (measurable_pi_apply (n + i)).comp measurable_snd

set_option linter.unusedSectionVars false in
private lemma measurable_shiftZ_section (a : E) {k n : ℕ} (h : k ≤ n) :
    Measurable[pastSteps E n] (fun w : ℕ → E ↦ shiftZ k (a, w)) :=
  measurable_const.add (measurable_sum_range_pastSteps h)

set_option linter.unusedSectionVars false in
private lemma measurable_shiftZ_eval {α : Type*} [MeasurableSpace α]
    {f : α → ℕ} (hf : Measurable f) {g : α → E × (ℕ → E)} (hg : Measurable g) :
    Measurable (fun ω ↦ shiftZ (f ω) (g ω)) := by
  have hjoint : Measurable (fun q : ℕ × (E × (ℕ → E)) ↦ shiftZ q.1 q.2) :=
    measurable_from_prod_countable_right fun n ↦ measurable_shiftZ n
  exact hjoint.comp (hf.prodMk hg)

set_option linter.unusedSectionVars false in
private lemma measurable_shiftTail_eval {α : Type*} [MeasurableSpace α]
    {f : α → ℕ} (hf : Measurable f) {g : α → E × (ℕ → E)} (hg : Measurable g) :
    Measurable (fun ω ↦ shiftTail (f ω) (g ω)) := by
  have hjoint : Measurable (fun q : ℕ × (E × (ℕ → E)) ↦ shiftTail q.1 q.2) :=
    measurable_from_prod_countable_right fun n ↦ measurable_shiftTail n
  exact hjoint.comp (hf.prodMk hg)

/-- The map sending an initial value and step sequence to the position at the first entrance and the
steps after it. -/
private noncomputable def shiftΦ (A : Set E) (p : E × (ℕ → E)) : E × (ℕ → E) :=
  (shiftZ (shiftT A p) p, shiftTail (shiftT A p) p)

set_option linter.unusedSectionVars false in
private lemma measurable_shiftΦ {A : Set E} (hA : MeasurableSet A) :
    Measurable (shiftΦ (E := E) A) :=
  (measurable_shiftZ_eval (measurable_shiftT hA) measurable_id).prodMk
    (measurable_shiftTail_eval (measurable_shiftT hA) measurable_id)

set_option linter.unusedSectionVars false in
/-- On each event `{T = n}`, the first entrance and the current point depend only on the past steps.
-/
private lemma measurableSet_shiftT_section {A B : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (a : E) (n : ℕ) :
    MeasurableSet[pastSteps E n]
      {w : ℕ → E | (a, w) ∈ shiftHitSet A ∧ shiftT A (a, w) = n ∧ shiftZ n (a, w) ∈ B} := by
  rcases n with _ | m
  · have hset : {w : ℕ → E | (a, w) ∈ shiftHitSet A ∧ shiftT A (a, w) = 0 ∧
        shiftZ 0 (a, w) ∈ B} = {w : ℕ → E | a ∈ A ∧ a ∈ B} := by
      ext w
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hhit, hT, hB0⟩
        have hne : {k | shiftZ k (a, w) ∈ A}.Nonempty := by
          obtain ⟨k, hk⟩ := hhit
          exact ⟨k, hk⟩
        have hT' : sInf {k | shiftZ k (a, w) ∈ A} = 0 := hT
        have h0 : 0 ∈ {k | shiftZ k (a, w) ∈ A} := by
          have := Nat.sInf_mem hne
          rwa [hT'] at this
        have hz0 : shiftZ 0 (a, w) = a := by simp [shiftZ, nodePathWalk]
        exact ⟨by simpa [hz0] using h0, by simpa [hz0] using hB0⟩
      · rintro ⟨haA, haB⟩
        have hz0 : shiftZ 0 (a, w) = a := by simp [shiftZ, nodePathWalk]
        refine ⟨⟨0, ?_⟩, ?_, ?_⟩
        · simpa [hz0] using haA
        · exact le_antisymm
            (Nat.sInf_le (show 0 ∈ {k | shiftZ k (a, w) ∈ A} by simpa [hz0] using haA))
            (Nat.zero_le _)
        · simpa [hz0] using haB
    rw [hset]
    by_cases h : a ∈ A ∧ a ∈ B
    · have huniv : {w : ℕ → E | a ∈ A ∧ a ∈ B} = Set.univ := by ext w; simp [h]
      rw [huniv]
      exact (MeasurableSet.univ : MeasurableSet[pastSteps E 0] (Set.univ : Set (ℕ → E)))
    · have hemp : {w : ℕ → E | a ∈ A ∧ a ∈ B} = ∅ := by ext w; simp [h]
      rw [hemp]
      exact @MeasurableSet.empty (ℕ → E) (pastSteps E 0)
  · have hset : {w : ℕ → E | (a, w) ∈ shiftHitSet A ∧ shiftT A (a, w) = m + 1 ∧
        shiftZ (m + 1) (a, w) ∈ B} =
        ((fun w : ℕ → E ↦ shiftZ (m + 1) (a, w)) ⁻¹' A) ∩
          (⋂ k ∈ Finset.range (m + 1), ((fun w : ℕ → E ↦ shiftZ k (a, w)) ⁻¹' A)ᶜ) ∩
          ((fun w : ℕ → E ↦ shiftZ (m + 1) (a, w)) ⁻¹' B) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
        Finset.mem_range, Set.mem_compl_iff]
      constructor
      · rintro ⟨hhit, hT, hBm⟩
        have hne : {k | shiftZ k (a, w) ∈ A}.Nonempty := by
          obtain ⟨k, hk⟩ := hhit
          exact ⟨k, hk⟩
        have hT' : sInf {k | shiftZ k (a, w) ∈ A} = m + 1 := hT
        have hsmem : shiftZ (m + 1) (a, w) ∈ A := by
          have := Nat.sInf_mem hne
          rwa [hT'] at this
        refine ⟨⟨hsmem, fun k hk hmem ↦ ?_⟩, hBm⟩
        have hklt : k < sInf {j | shiftZ j (a, w) ∈ A} := by omega
        exact Nat.notMem_of_lt_sInf hklt hmem
      · rintro ⟨⟨hsmem, hnone⟩, hBm⟩
        have hne : {k | shiftZ k (a, w) ∈ A}.Nonempty := ⟨m + 1, hsmem⟩
        have hmem := Nat.sInf_mem hne
        have hle : sInf {k | shiftZ k (a, w) ∈ A} ≤ m + 1 := Nat.sInf_le hsmem
        have hge : m + 1 ≤ sInf {k | shiftZ k (a, w) ∈ A} := by
          by_contra hle'
          have hlt : sInf {k | shiftZ k (a, w) ∈ A} < m + 1 := Nat.lt_of_not_ge hle'
          exact hnone _ hlt hmem
        exact ⟨⟨m + 1, hsmem⟩, le_antisymm hle hge, hBm⟩
    rw [hset]
    exact MeasurableSet.inter
      (MeasurableSet.inter ((measurable_shiftZ_section a le_rfl) hA)
        (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk ↦
          ((measurable_shiftZ_section a (by have := Finset.mem_range.1 hk; omega)) hA).compl))
      ((measurable_shiftZ_section a le_rfl) hB)

set_option linter.unusedSectionVars false in
/-- Strong Markov at the first entrance on the product space: the future steps remain i.i.d. and are
independent of the position at the first entrance. -/
private lemma firstEntrance_prod_measure {μ η : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure η] {A : Set E} (hA : MeasurableSet A)
    {B : Set E} (hB : MeasurableSet B) {C : Set (ℕ → E)} (hC : MeasurableSet C) :
    (η.prod (nodeStepLaw μ))
      {p | p ∈ shiftHitSet A ∧ shiftZ (shiftT A p) p ∈ B ∧
        shiftTail (shiftT A p) p ∈ C} =
      (η.prod (nodeStepLaw μ))
        {p | p ∈ shiftHitSet A ∧ shiftZ (shiftT A p) p ∈ B} * nodeStepLaw μ C := by
  let Q := η.prod (nodeStepLaw μ)
  let E_n : ℕ → Set (E × (ℕ → E)) := fun n ↦
    {p | p ∈ shiftHitSet A ∧ shiftT A p = n ∧ shiftZ n p ∈ B}
  let F_n : ℕ → Set (E × (ℕ → E)) := fun n ↦
    {p | p ∈ shiftHitSet A ∧ shiftT A p = n ∧ shiftZ n p ∈ B ∧ shiftTail n p ∈ C}
  have hT : Measurable (shiftT (E := E) A) := measurable_shiftT hA
  have hhit : MeasurableSet (shiftHitSet (E := E) A) := measurableSet_shiftHit hA
  have hEn : ∀ n, MeasurableSet (E_n n) := fun n ↦ by
    have hEq : E_n n = shiftHitSet A ∩ {p | shiftT A p = n} ∩ {p | shiftZ n p ∈ B} := by
      ext p
      simp only [E_n, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [hEq]
    exact (hhit.inter (hT (measurableSet_singleton n))).inter ((measurable_shiftZ n) hB)
  have hFn : ∀ n, MeasurableSet (F_n n) := fun n ↦ by
    have hEq : F_n n = E_n n ∩ {p | shiftTail n p ∈ C} := by
      ext p
      simp only [F_n, E_n, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [hEq]
    exact (hEn n).inter ((measurable_shiftTail n) hC)
  have hunion1 : {p : E × (ℕ → E) | p ∈ shiftHitSet A ∧ shiftZ (shiftT A p) p ∈ B} =
      ⋃ n, E_n n := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E_n]
    constructor
    · rintro ⟨hh, hBp⟩
      exact ⟨shiftT A p, hh, rfl, hBp⟩
    · rintro ⟨n, hh, hTp, hBp⟩
      exact ⟨hh, by rw [hTp]; exact hBp⟩
  have hunion2 : {p : E × (ℕ → E) | p ∈ shiftHitSet A ∧ shiftZ (shiftT A p) p ∈ B ∧
      shiftTail (shiftT A p) p ∈ C} = ⋃ n, F_n n := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, F_n]
    constructor
    · rintro ⟨hh, hBp, hCp⟩
      exact ⟨shiftT A p, hh, rfl, hBp, hCp⟩
    · rintro ⟨n, hh, hTp, hBp, hCp⟩
      have ht : shiftTail (shiftT A p) p = shiftTail n p := by
        funext i
        simp [shiftTail, hTp]
      refine ⟨hh, ?_, ?_⟩
      · rw [hTp]; exact hBp
      · rw [ht]; exact hCp
  have hdisj1 : Pairwise (Disjoint on E_n) := by
    intro n m hnm
    refine Set.disjoint_left.2 fun p hpn hpm ↦ hnm ?_
    exact hpn.2.1.symm.trans hpm.2.1
  have hdisj2 : Pairwise (Disjoint on F_n) := by
    intro n m hnm
    refine Set.disjoint_left.2 fun p hpn hpm ↦ hnm ?_
    exact hpn.2.1.symm.trans hpm.2.1
  have hsection : ∀ (n : ℕ) (a : E), Prod.mk a ⁻¹' F_n n =
      ({w : ℕ → E | (a, w) ∈ shiftHitSet A ∧ shiftT A (a, w) = n ∧ shiftZ n (a, w) ∈ B} :
        Set (ℕ → E)) ∩ {w : ℕ → E | (fun i ↦ w (n + i)) ∈ C} := by
    intro n a
    ext w
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, F_n]
    constructor
    · rintro ⟨hh, hT, hz, htail⟩
      exact ⟨⟨hh, hT, hz⟩, htail⟩
    · rintro ⟨⟨hh, hT, hz⟩, htail⟩
      exact ⟨hh, hT, hz, htail⟩
  have hQn (n : ℕ) : Q (F_n n) = Q (E_n n) * nodeStepLaw μ C := by
    have hSection_n : ∀ a : E, nodeStepLaw μ (Prod.mk a ⁻¹' F_n n) =
        nodeStepLaw μ ({w : ℕ → E | (a, w) ∈ shiftHitSet A ∧ shiftT A (a, w) = n ∧
          shiftZ n (a, w) ∈ B} : Set (ℕ → E)) * nodeStepLaw μ C := by
      intro a
      rw [hsection n a]
      have hSa := measurableSet_shiftT_section hA hB a n
      have hstep := infinitePi_inter_preimage_shift (μ := μ) (B := C) n hSa hC
      rw [hstep]
    calc Q (F_n n) = ∫⁻ a, nodeStepLaw μ (Prod.mk a ⁻¹' F_n n) ∂η :=
          Measure.prod_apply (hFn n)
      _ = ∫⁻ a, nodeStepLaw μ ({w : ℕ → E | (a, w) ∈ shiftHitSet A ∧ shiftT A (a, w) = n ∧
            shiftZ n (a, w) ∈ B} : Set (ℕ → E)) * nodeStepLaw μ C ∂η := by
          exact lintegral_congr hSection_n
      _ = (∫⁻ a, nodeStepLaw μ ({w : ℕ → E | (a, w) ∈ shiftHitSet A ∧ shiftT A (a, w) = n ∧
            shiftZ n (a, w) ∈ B} : Set (ℕ → E)) ∂η) * nodeStepLaw μ C := by
          refine lintegral_mul_const'' _ ?_
          exact (measurable_measure_prodMk_left (hEn n)).aemeasurable
      _ = Q (E_n n) * nodeStepLaw μ C := by
          congr 1
          exact (Measure.prod_apply (hEn n)).symm
  calc Q {p | p ∈ shiftHitSet A ∧ shiftZ (shiftT A p) p ∈ B ∧
        shiftTail (shiftT A p) p ∈ C}
      = Q (⋃ n, F_n n) := by rw [hunion2]
    _ = ∑' n, Q (F_n n) := measure_iUnion hdisj2 hFn
    _ = ∑' n, Q (E_n n) * nodeStepLaw μ C := tsum_congr hQn
    _ = (∑' n, Q (E_n n)) * nodeStepLaw μ C := ENNReal.tsum_mul_right
    _ = Q (⋃ n, E_n n) * nodeStepLaw μ C := by rw [measure_iUnion hdisj1 hEn]
    _ = Q {p | p ∈ shiftHitSet A ∧ shiftZ (shiftT A p) p ∈ B} * nodeStepLaw μ C := by
          rw [hunion1]

end FirstEntrance

set_option linter.style.haveILetI false in
/-- `[kallenberg2021], Theorem 12.19`: strong Markov property at the first entrance; the walk
restarted there is a walk with the same step law. -/
theorem isRandomWalkFrom_firstEntrance {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} {μ ν : Measure E} (hX : IsRandomWalkFrom X μ ν P) {A : Set E} (hA : MeasurableSet A)
    (hhit : ∀ᵐ ω ∂P, ∃ n, X n ω ∈ A) :
    IsRandomWalkFrom (fun n ω ↦ X (sInf {k | X k ω ∈ A} + n) ω) μ (P.map fun ω ↦ X (sInf {k | X k ω ∈ A}) ω) P := by
  haveI nodeIsProbabilityMeasure : IsProbabilityMeasure μ :=
    hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  obtain ⟨hX0, ξ, hξi, hξlaw, hind, hsum⟩ :=
    (isRandomWalkFrom_iff_exists_iid_sum (P := P) (X := X)).1 hX
  let X₀ : Ω → E := hX0.aemeasurable.mk (X 0)
  let ξₘ : ℕ → Ω → E := fun k ↦ (hξlaw k).aemeasurable.mk (ξ k)
  have hX₀_meas : Measurable X₀ := hX0.aemeasurable.measurable_mk
  have hξₘ_meas : ∀ k, Measurable (ξₘ k) := fun k ↦ (hξlaw k).aemeasurable.measurable_mk
  have hX₀_ae : X 0 =ᵐ[P] X₀ := hX0.aemeasurable.ae_eq_mk
  have hξₘ_ae : ∀ᵐ ω ∂P, ∀ k, ξ k ω = ξₘ k ω :=
    ae_all_iff.2 fun k ↦ (hξlaw k).aemeasurable.ae_eq_mk
  let ξseq : Ω → (ℕ → E) := fun ω k ↦ ξₘ k ω
  have hξseq_meas : Measurable ξseq := measurable_pi_iff.2 fun k ↦ hξₘ_meas k
  let Ψ : Ω → E × (ℕ → E) := fun ω ↦ (X₀ ω, ξseq ω)
  have hΨ_meas : Measurable Ψ := hX₀_meas.prodMk hξseq_meas
  let Z : ℕ → Ω → E := fun n ω ↦ shiftZ n (Ψ ω)
  have hZX : ∀ᵐ ω ∂P, ∀ n, Z n ω = X n ω := by
    filter_upwards [hsum, hX₀_ae, hξₘ_ae] with ω hsumω hX0ω hξω n
    rw [hsumω n]
    change X₀ ω + ∑ k ∈ Finset.range n, ξₘ k ω =
      X 0 ω + ∑ k ∈ Finset.range n, ξ k ω
    rw [hX0ω]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (hξω k).symm
  have hξpair_ae : (fun ω k ↦ ξ k ω) =ᵐ[P] ξseq := by
    filter_upwards [hξₘ_ae] with ω hω
    funext k
    exact hω k
  have hind_meas : IndepFun X₀ ξseq P :=
    hind.congr' (Eventually.of_forall fun _ ↦ hX₀_ae)
      (Eventually.of_forall fun _ ↦ hξpair_ae)
  have hξseq_law : HasLaw (fun ω k ↦ ξ k ω) (nodeStepLaw μ) P := by
    have h : HasLaw (fun ω k ↦ ξ k ω) (Measure.infinitePi fun _ : ℕ ↦ μ) P :=
      hξi.hasLaw_infinitePi hξlaw (aemeasurable_pi_iff.2 fun k ↦ (hξlaw k).aemeasurable)
    exact h
  have hξseq_map : P.map ξseq = nodeStepLaw μ := by
    have hEq : ξseq =ᵐ[P] (fun ω k ↦ ξ k ω) := hξpair_ae.symm
    rw [Measure.map_congr hEq, hξseq_law.map_eq]
  let Q : Measure (E × (ℕ → E)) := (P.map X₀).prod (nodeStepLaw μ)
  have hΨ_map : P.map Ψ = Q := by
    have h := hind_meas.map_prod_eq_prod_map_map hX₀_meas.aemeasurable
      hξseq_meas.aemeasurable
    rw [show (fun ω ↦ (X₀ ω, ξseq ω)) = Ψ from rfl] at h
    rw [h, hξseq_map]
  let κ : Ω → ℕ := fun ω ↦ sInf {k | X k ω ∈ A}
  let Xκ0 : Ω → E := fun ω ↦ X (κ ω) ω
  let tailκ : Ω → (ℕ → E) := fun ω k ↦ ξ (κ ω + k) ω
  let FX : Ω → E := fun ω ↦ shiftZ (shiftT A (Ψ ω)) (Ψ ω)
  let Ftail : Ω → (ℕ → E) := fun ω ↦ shiftTail (shiftT A (Ψ ω)) (Ψ ω)
  have hTΨ_meas : Measurable (fun ω ↦ shiftT A (Ψ ω)) := (measurable_shiftT hA).comp hΨ_meas
  have hFX_meas : Measurable FX := measurable_shiftZ_eval hTΨ_meas hΨ_meas
  have hFtail_meas : Measurable Ftail := measurable_shiftTail_eval hTΨ_meas hΨ_meas
  have hΦ_meas : Measurable (shiftΦ (E := E) A) := measurable_shiftΦ hA
  have hκΨ : ∀ᵐ ω ∂P, shiftT A (Ψ ω) = κ ω := by
    filter_upwards [hZX] with ω hω
    have hset : {k | shiftZ k (Ψ ω) ∈ A} = {k | X k ω ∈ A} := by
      ext k
      simp only [Set.mem_ofPred_eq]
      rw [show shiftZ k (Ψ ω) = Z k ω from rfl, hω k]
    simp only [shiftT, κ]
    rw [hset]
  have hXκ0_ae : Xκ0 =ᵐ[P] FX := by
    filter_upwards [hZX, hκΨ] with ω hω hκ
    change X (κ ω) ω = shiftZ (shiftT A (Ψ ω)) (Ψ ω)
    rw [hκ]
    exact (hω (κ ω)).symm
  have htailκ_ae : tailκ =ᵐ[P] Ftail := by
    filter_upwards [hκΨ, hξₘ_ae] with ω hκ hξω
    funext k
    change ξ (κ ω + k) ω = ξₘ (shiftT A (Ψ ω) + k) ω
    rw [hκ]
    exact hξω (κ ω + k)
  have hhitΨ : ∀ᵐ ω ∂P, Ψ ω ∈ shiftHitSet A := by
    filter_upwards [hZX, hhit] with ω hω hhitω
    obtain ⟨n, hn⟩ := hhitω
    refine ⟨n, ?_⟩
    rw [show shiftZ n (Ψ ω) = Z n ω from rfl, hω n]
    exact hn
  have hQhit : Q (shiftHitSet A) = 1 := by
    have h1 := Measure.map_apply (μ := P) hΨ_meas (measurableSet_shiftHit hA)
    rw [hΨ_map] at h1
    rw [h1]
    have hEq : Ψ ⁻¹' shiftHitSet A =ᵐ[P] Set.univ := by
      filter_upwards [hhitΨ] with ω hω
      simp [hω]
    rw [measure_congr hEq]
    exact measure_univ
  have hQhit_ae : ∀ᵐ p ∂Q, p ∈ shiftHitSet A :=
    (mem_ae_iff_prob_eq_one (measurableSet_shiftHit hA)).2 hQhit
  have hJoint_ae : (fun ω ↦ (Xκ0 ω, tailκ ω)) =ᵐ[P] (fun ω ↦ shiftΦ A (Ψ ω)) := by
    filter_upwards [hXκ0_ae, htailκ_ae] with ω hx ht
    exact Prod.ext hx ht
  have hTransfer (B : Set E) (hB : MeasurableSet B) (C : Set (ℕ → E)) (hC : MeasurableSet C) :
      P (Xκ0 ⁻¹' B ∩ tailκ ⁻¹' C) =
        Q {p | p ∈ shiftHitSet A ∧ shiftZ (shiftT A p) p ∈ B ∧
          shiftTail (shiftT A p) p ∈ C} := by
    have h1 : P (Xκ0 ⁻¹' B ∩ tailκ ⁻¹' C) =
        P ((fun ω ↦ (Xκ0 ω, tailκ ω)) ⁻¹' (B ×ˢ C)) := rfl
    rw [h1]
    have h2 : P ((fun ω ↦ (Xκ0 ω, tailκ ω)) ⁻¹' (B ×ˢ C)) =
        P ((fun ω ↦ shiftΦ A (Ψ ω)) ⁻¹' (B ×ˢ C)) := by
      refine measure_congr ?_
      filter_upwards [hJoint_ae] with ω hω
      simp [hω]
    rw [h2]
    have h3 : (fun ω ↦ shiftΦ A (Ψ ω)) ⁻¹' (B ×ˢ C) =
        Ψ ⁻¹' (shiftΦ A ⁻¹' (B ×ˢ C)) := rfl
    rw [h3]
    have hS_meas : MeasurableSet (shiftΦ (E := E) A ⁻¹' (B ×ˢ C)) :=
      hΦ_meas (hB.prod hC)
    rw [← Measure.map_apply hΨ_meas hS_meas, hΨ_map]
    have h4 : Q (shiftΦ A ⁻¹' (B ×ˢ C)) =
        Q {p | shiftZ (shiftT A p) p ∈ B ∧ shiftTail (shiftT A p) p ∈ C} := by
      congr 1
    rw [h4]
    have hEqHit : ({p : E × (ℕ → E) | shiftZ (shiftT A p) p ∈ B ∧
        shiftTail (shiftT A p) p ∈ C} : Set _) =ᵐ[Q]
        {p | p ∈ shiftHitSet A ∧ shiftZ (shiftT A p) p ∈ B ∧
          shiftTail (shiftT A p) p ∈ C} := by
      filter_upwards [hQhit_ae] with p hp
      simp [hp]
    exact measure_congr hEqHit
  have hXκ0_Q (B : Set E) (hB : MeasurableSet B) :
      P (Xκ0 ⁻¹' B) =
        Q {p | p ∈ shiftHitSet A ∧ shiftZ (shiftT A p) p ∈ B} := by
    have h := hTransfer B hB Set.univ MeasurableSet.univ
    have hL : P (Xκ0 ⁻¹' B ∩ tailκ ⁻¹' Set.univ) = P (Xκ0 ⁻¹' B) := by
      congr 1
      ext ω
      simp
    have hR : ({p : E × (ℕ → E) | p ∈ shiftHitSet A ∧ shiftZ (shiftT A p) p ∈ B ∧
        shiftTail (shiftT A p) p ∈ Set.univ} : Set _) =
        {p | p ∈ shiftHitSet A ∧ shiftZ (shiftT A p) p ∈ B} := by
      ext p
      simp
    rw [hL, hR] at h
    exact h
  have hTail_pre (C : Set (ℕ → E)) (hC : MeasurableSet C) :
      P (tailκ ⁻¹' C) = nodeStepLaw μ C := by
    have htrans := hTransfer Set.univ MeasurableSet.univ C hC
    have hL : P (Xκ0 ⁻¹' Set.univ ∩ tailκ ⁻¹' C) = P (tailκ ⁻¹' C) := by
      congr 1
      ext ω
      simp
    have hstep := firstEntrance_prod_measure (η := P.map X₀) (μ := μ) hA MeasurableSet.univ hC
    have hUniv : Q {p : E × (ℕ → E) | p ∈ shiftHitSet A ∧
        shiftZ (shiftT A p) p ∈ Set.univ} = 1 := by
      have hset : {p : E × (ℕ → E) | p ∈ shiftHitSet A ∧
          shiftZ (shiftT A p) p ∈ Set.univ} = shiftHitSet A := by
        ext p
        simp
      rw [hset, hQhit]
    calc P (tailκ ⁻¹' C) = P (Xκ0 ⁻¹' Set.univ ∩ tailκ ⁻¹' C) := hL.symm
      _ = Q {p | p ∈ shiftHitSet A ∧ shiftZ (shiftT A p) p ∈ Set.univ ∧
            shiftTail (shiftT A p) p ∈ C} := htrans
      _ = Q {p | p ∈ shiftHitSet A ∧ shiftZ (shiftT A p) p ∈ Set.univ} * nodeStepLaw μ C := hstep
      _ = 1 * nodeStepLaw μ C := by rw [hUniv]
      _ = nodeStepLaw μ C := one_mul _
  have hXκ0_aem : AEMeasurable Xκ0 P :=
    (aemeasurable_congr hXκ0_ae).2 hFX_meas.aemeasurable
  have htailκ_aem : AEMeasurable tailκ P :=
    (aemeasurable_congr htailκ_ae).2 hFtail_meas.aemeasurable
  have hTail_map : P.map tailκ = nodeStepLaw μ := by
    refine Measure.ext fun C hC ↦ ?_
    rw [Measure.map_apply_of_aemeasurable htailκ_aem hC]
    exact hTail_pre C hC
  have hcoord_law (k : ℕ) : P.map (fun ω ↦ tailκ ω k) = μ := by
    have hcomp : (fun ω ↦ tailκ ω k) = (fun x : ℕ → E ↦ x k) ∘ tailκ := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      (g := fun x : ℕ → E ↦ x k) (f := tailκ) (measurable_pi_apply k).aemeasurable htailκ_aem,
      hTail_map]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k).map_eq
  have htailcoord_aem (k : ℕ) : AEMeasurable (fun ω ↦ tailκ ω k) P := by
    have hmeas : Measurable (fun ω ↦ Ftail ω k) := (measurable_pi_apply k).comp hFtail_meas
    have hcoord_ae : (fun ω ↦ Ftail ω k) =ᵐ[P] (fun ω ↦ tailκ ω k) := by
      filter_upwards [htailκ_ae] with ω hω
      exact (congrFun hω k).symm
    exact hmeas.aemeasurable.congr hcoord_ae
  have hTail_iIndep : iIndepFun (fun k ω ↦ tailκ ω k) P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' htailcoord_aem]
    have h1 : P.map (fun ω k ↦ tailκ ω k) = nodeStepLaw μ := by
      change P.map tailκ = nodeStepLaw μ
      exact hTail_map
    rw [h1]
    simp_rw [hcoord_law]
  have hTail_coord_law (k : ℕ) : HasLaw (fun ω ↦ tailκ ω k) μ P :=
    ⟨htailcoord_aem k, hcoord_law k⟩
  have hIndep : IndepFun Xκ0 tailκ P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro B C hB hC
    rw [hTransfer B hB C hC]
    rw [firstEntrance_prod_measure (η := P.map X₀) (μ := μ) hA hB hC]
    rw [← hTail_pre C hC, hXκ0_Q B hB]
  have hPath : ∀ᵐ ω ∂P, ∀ n, X (κ ω + n) ω =
      X (κ ω) ω + ∑ k ∈ Finset.range n, ξ (κ ω + k) ω := by
    filter_upwards [hsum] with ω hω n
    rw [hω (κ ω + n), hω (κ ω), Finset.sum_range_add]
    abel
  refine (isRandomWalkFrom_iff_exists_iid_sum (P := P)
    (X := fun n ω ↦ X (κ ω + n) ω) (μ := μ)
    (ν := P.map fun ω ↦ X (κ ω) ω)).2 ?_
  refine ⟨?_, fun k ω ↦ ξ (κ ω + k) ω, ?_, ?_, ?_, ?_⟩
  · exact hasLaw_map hXκ0_aem
  · exact hTail_iIndep
  · exact hTail_coord_law
  · exact hIndep
  · exact hPath

/-- `[kallenberg2021], Theorem 12.19`: the walk seen from the first entrance in `[t, ∞)`, whose
initial law is the law of the overshoot. -/
theorem isRandomWalkFrom_overshoot (hX : IsRandomWalkFrom X μ ν P) {t : ℝ}
    (hhit : ∀ᵐ ω ∂P, ∃ n, t ≤ X n ω) :
    IsRandomWalkFrom (fun n ω ↦ X (sInf {k | t ≤ X k ω} + n) ω - t) μ
      (P.map fun ω ↦ overshoot (fun n ↦ X n ω) t) P := by
  have h1 := isRandomWalkFrom_firstEntrance hX measurableSet_Ici hhit
  have h1' : IsRandomWalkFrom (fun n ω ↦ X (sInf {k | t ≤ X k ω} + n) ω) μ
      (P.map fun ω ↦ X (sInf {k | t ≤ X k ω}) ω) P := by
    simpa only [Set.mem_Ici] using h1
  have h2 := isRandomWalkFrom_sub_const h1' t
  have hmap : (P.map fun ω ↦ X (sInf {k | t ≤ X k ω}) ω).map (fun x ↦ x - t) =
      P.map fun ω ↦ overshoot (fun n ↦ X n ω) t := by
    rw [AEMeasurable.map_map_of_aemeasurable (g := fun x : ℝ ↦ x - t)
      (f := fun ω ↦ X (sInf {k | t ≤ X k ω}) ω)
      (measurable_id.sub_const t).aemeasurable h1'.hasLaw_zero.aemeasurable]
    congr 1
  rwa [hmap] at h2

/-- `[kallenberg2021], Theorem 12.19`: seen from `t`, the occupation measure only counts the points
after the first entrance in `[t, ∞)`. -/
theorem futureFrom_occupationMeasure_eq {ω : Ω} {t : ℝ} (h : ∃ n, t ≤ X n ω) :
    (occupationMeasure X ω).futureFrom t =
      (occupationMeasure (fun n ω ↦ X (sInf {k | t ≤ X k ω} + n) ω - t) ω).futureFrom 0 := by
  let κ : ℕ := sInf {k | t ≤ X k ω}
  let Y : ℕ → Ω → ℝ := fun n ω ↦ X (κ + n) ω - t
  have hne : {k | t ≤ X k ω}.Nonempty := h
  have hκ : t ≤ X κ ω := Nat.sInf_mem hne
  refine Measure.ext fun B hB ↦ ?_
  change (occupationMeasure X ω).futureFrom t B = (occupationMeasure Y ω).futureFrom 0 B
  let S : Set ℝ := (fun x : ℝ≥0 ↦ (x : ℝ) + t) '' B
  let S' : Set ℝ := ((↑) : ℝ≥0 → ℝ) '' B
  have hS : MeasurableSet S := (measurableEmbedding_coe_nnreal_add_const t).measurableSet_image.2 hB
  have hS' : MeasurableSet S' :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurableSet_image.mpr hB
  have hL : (occupationMeasure X ω).futureFrom t B = occupationMeasure X ω S :=
    (futureFrom_apply (occupationMeasure X ω) t hB).1
  have hR0 : (fun x : ℝ≥0 ↦ (x : ℝ) + (0 : ℝ)) '' B = S' := by
    congr 1
    funext x
    simp
  have hR : (occupationMeasure Y ω).futureFrom 0 B = occupationMeasure Y ω S' := by
    rw [(futureFrom_apply (occupationMeasure Y ω) 0 hB).1, hR0]
  rw [hL, hR, occupationMeasure_apply_eq_tsum_indicator ω hS, occupationMeasure_apply_eq_tsum_indicator ω hS']
  let f : ℕ → ℝ≥0∞ := fun n ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X n ω)
  let g : ℕ → ℝ≥0∞ := fun n ↦ S'.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Y n ω)
  have hmemS (n : ℕ) : X (κ + n) ω ∈ S ↔ X (κ + n) ω - t ∈ S' := by
    constructor
    · rintro ⟨z, hzB, hzX⟩
      refine ⟨z, hzB, ?_⟩
      linarith
    · rintro ⟨z, hzB, hzX⟩
      refine ⟨z, hzB, ?_⟩
      linarith
  have htail (n : ℕ) : f (n + κ) = g n := by
    have hcomm : n + κ = κ + n := Nat.add_comm n κ
    simp only [f, g, Y, hcomm]
    by_cases hmem : X (κ + n) ω ∈ S
    · have hmem' : X (κ + n) ω - t ∈ S' := (hmemS n).1 hmem
      simp [Set.indicator, hmem, hmem']
    · have hmem' : X (κ + n) ω - t ∉ S' := fun hc ↦ hmem ((hmemS n).2 hc)
      simp [Set.indicator, hmem, hmem']
  have hzero : ∑ i ∈ Finset.range κ, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiκ : i < κ := Finset.mem_range.1 hi
    have hnotmem : i ∉ {k | t ≤ X k ω} :=
      Nat.notMem_of_lt_sInf (s := {k | t ≤ X k ω}) hiκ
    have hlt : X i ω < t := not_le.mp hnotmem
    have hnot : X i ω ∉ S := by
      rintro ⟨z, -, hz⟩
      have hzge : (0 : ℝ) ≤ (z : ℝ) := z.coe_nonneg
      linarith
    simp [f, Set.indicator, hnot]
  calc ∑' n, f n = (∑ i ∈ Finset.range κ, f i) + ∑' n, f (n + κ) :=
        (ENNReal.summable.sum_add_tsum_nat_add' (f := f) (k := κ)).symm
    _ = ∑' n, f (n + κ) := by rw [hzero, zero_add]
    _ = ∑' n, g n := tsum_congr htail
