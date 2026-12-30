/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BackwardEquation
public import Kallenberg.Internal.JumpProcess.Synthesis
public import Kallenberg.Internal.JumpProcess.EmbeddedChain
public import Kallenberg.Internal.JumpProcess.Explosion
public import Kallenberg.Markov.ProcessLaws
public import Kallenberg.Internal.Markov.MarkovProperty
import all Kallenberg.Internal.JumpProcess.Synthesis
import all Kallenberg.Internal.JumpProcess.EmbeddedChain

/-! # Auxiliary results: rates of a pure-jump process given by its embedded chain -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.PureJump

open Kallenberg.Internal.JumpProcess

section Canonical

variable {S : Type*} [MeasurableSpace S]

/-- The canonical pair `(y, g)` of a chain and its clocks is good when the holding sums diverge and
all clocks are positive. -/
private def clockCanonicalGood (α : Kernel S S) : Set ((ℕ → S) × (ℕ → ℝ)) :=
  {p | Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞) ∧ ∀ k : ℕ, 0 < p.2 k}

private lemma measurableSet_clockPositive :
    MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) | ∀ k : ℕ, 0 < p.2 k} := by
  have hpos' : MeasurableSet
      (⋂ n : ℕ, {p : (ℕ → S) × (ℕ → ℝ) | 0 < p.2 n}) :=
    MeasurableSet.iInter fun n ↦ by
      have hcoord : Measurable fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.2 n :=
        (measurable_pi_apply n).comp measurable_snd
      have hzero : Measurable fun _ : (ℕ → S) × (ℕ → ℝ) ↦ (0 : ℝ) := measurable_const
      exact measurableSet_lt hzero hcoord
  rwa [show {p : (ℕ → S) × (ℕ → ℝ) | ∀ k : ℕ, 0 < p.2 k} =
      ⋂ n : ℕ, {p : (ℕ → S) × (ℕ → ℝ) | 0 < p.2 n} by ext p; simp]

private lemma measurableSet_clockCanonicalGood (α : Kernel S S) :
    MeasurableSet (clockCanonicalGood (S := S) α) := by
  have hset : clockCanonicalGood (S := S) α =
      {p : (ℕ → S) × (ℕ → ℝ) |
        ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞} ∩
        {p | ∀ n : ℕ, 0 < p.2 n} := by
    ext p
    simp only [clockCanonicalGood, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact and_congr_left' (tendsto_holdingSum_iff_tsum α p.1 p.2)
  rw [hset]
  exact (measurableSet_tsum_div_eq_top α).inter measurableSet_clockPositive

/-- The event that the holding sums tend to infinity is measurable. -/
private lemma measurableSet_tendsto_holdingSum (α : Kernel S S) :
    MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) |
      Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞)} := by
  have hset : {p : (ℕ → S) × (ℕ → ℝ) | Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞)} =
      {p : (ℕ → S) × (ℕ → ℝ) |
        ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    exact tendsto_holdingSum_iff_tsum α p.1 p.2
  rw [hset]
  exact measurableSet_tsum_div_eq_top α

/-- `timeToENNReal` is injective on `WithTop ℝ≥0`. -/
private lemma timeToENNReal_injective : Function.Injective (timeToENNReal : WithTop ℝ≥0 → ℝ≥0∞) := by
  intro a b h
  cases a with
  | top =>
      cases b with
      | top => rfl
      | coe y =>
          change (∞ : ℝ≥0∞) = (y : ℝ≥0∞) at h
          exact absurd h ENNReal.top_ne_coe
  | coe x =>
      cases b with
      | top =>
          change (x : ℝ≥0∞) = (∞ : ℝ≥0∞) at h
          exact absurd h.symm ENNReal.top_ne_coe
      | coe y =>
          change (x : ℝ≥0∞) = (y : ℝ≥0∞) at h
          exact congrArg (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) (ENNReal.coe_inj.mp h)

/-- The first clock ring as a `WithTop ℝ≥0` time. When the first clock is positive, it is `⊤` if the
rate at the initial state vanishes. -/
private noncomputable def clockFirstRing (α : Kernel S S) {Ω : Type*} (Y : ℕ → Ω → S)
    (γ : ℕ → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  fun ω ↦
    if holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1 = ∞ then ⊤
    else ((holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1).toNNReal : WithTop ℝ≥0)

private lemma timeToENNReal_clockFirstRing (α : Kernel S S) {Ω : Type*} (Y : ℕ → Ω → S)
    (γ : ℕ → Ω → ℝ) (ω : Ω) :
    timeToENNReal (clockFirstRing α Y γ ω) =
      holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1 := by
  unfold clockFirstRing
  by_cases h : holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1 = ∞
  · rw [ite_eq_left h]
    change (∞ : ℝ≥0∞) = holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1
    exact h.symm
  · rw [ite_eq_right h]
    change ((holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1).toNNReal : ℝ≥0∞) =
      holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1
    exact ENNReal.coe_toNNReal h

private lemma clockFirstRing_le_coe_iff (α : Kernel S S) {Ω : Type*} (Y : ℕ → Ω → S)
    (γ : ℕ → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    clockFirstRing α Y γ ω ≤ (t : WithTop ℝ≥0) ↔
      holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1 ≤ (t : ℝ≥0∞) := by
  unfold clockFirstRing
  by_cases h : holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1 = ∞
  · rw [ite_eq_left h, h]
    refine iff_of_false (WithTop.not_top_le_coe t) (not_le.mpr ENNReal.coe_lt_top)
  · rw [ite_eq_right h]
    simp only [WithTop.coe_le_coe]
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal h]

private lemma clockFirstRing_eq_of_timeToENNReal_jumpTime (α : Kernel S S) {Ω : Type*}
    (Y : ℕ → Ω → S) (γ : ℕ → Ω → ℝ) (X : ℝ≥0 → Ω → S) (ω : Ω)
    (h : timeToENNReal (jumpTime (fun t ↦ X t ω) 1) =
      holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1) :
    clockFirstRing α Y γ ω = jumpTime (fun t ↦ X t ω) 1 := by
  apply timeToENNReal_injective
  rw [timeToENNReal_clockFirstRing, h]

/-- The basic events generating the canonical filtration: the clock path on `[0, s]` and the
indicator of the first clock ring before `s`. -/
private def clockOptionalBasicSets (α : Kernel S S) (s : ℝ≥0) :
    Set (Set ((ℕ → S) × (ℕ → ℝ))) :=
  {E | (∃ r : ℝ≥0, r ≤ s ∧ ∃ B : Set S, MeasurableSet B ∧
          E = (fun p : (ℕ → S) × (ℕ → ℝ) ↦ clockPath α p.1 p.2 r) ⁻¹' B) ∨
       (∃ r : ℝ≥0, r ≤ s ∧ E = {p | holdingSum α p.1 p.2 1 ≤ (r : ℝ≥0∞)})}

private lemma measurableSet_clockOptionalBasicSets (α : Kernel S S) (s : ℝ≥0)
    {E : Set ((ℕ → S) × (ℕ → ℝ))} (hE : E ∈ clockOptionalBasicSets α s) :
    MeasurableSet E := by
  rcases hE with ⟨r, _, B, hB, rfl⟩ | ⟨r, _, rfl⟩
  · exact hB.preimage (measurable_clockPath_coord_synth α r)
  · exact (measurable_holdingSum_synth α 1) measurableSet_Iic

/-- The canonical filtration making the first clock ring optional. -/
private noncomputable def clockOptionalFiltration (α : Kernel S S) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace ((ℕ → S) × (ℕ → ℝ))) where
  seq s := MeasurableSpace.generateFrom (clockOptionalBasicSets α s)
  mono' := by
    intro s t hst
    refine MeasurableSpace.generateFrom_mono ?_
    rintro E (⟨r, hr, B, hB, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact Or.inl ⟨r, hr.trans hst, B, hB, rfl⟩
    · exact Or.inr ⟨r, hr.trans hst, rfl⟩
  le' := by
    intro s
    refine MeasurableSpace.generateFrom_le ?_
    intro E hE
    exact measurableSet_clockOptionalBasicSets α s hE

private lemma clockOptionalFiltration_adapted (α : Kernel S S) :
    Adapted (clockOptionalFiltration α)
      (fun (t : ℝ≥0) (p : (ℕ → S) × (ℕ → ℝ)) ↦ clockPath α p.1 p.2 t) := by
  intro t B hB
  exact MeasurableSpace.measurableSet_generateFrom
    (Or.inl ⟨t, le_rfl, B, hB, rfl⟩)

/-- On each interval between jump times, every generator of the optional filtration is determined
by the finite prefix of the chain and of the clocks. -/
private lemma clockOptional_generateFrom_compatible
    (α : Kernel S S) (hfin : α.IsPointwiseFinite) (s : ℝ≥0) (n : ℕ) :
    ∀ A, MeasurableSet[clockOptionalFiltration α s] A →
      ∃ E : Set (Past S n), MeasurableSet E ∧
        A ∩ (clockCanonicalGood (S := S) α ∩ futureGoodSet α n s) =
          (pastOf n ⁻¹' E) ∩ (clockCanonicalGood (S := S) α ∩ futureGoodSet α n s) := by
  let D : Set ((ℕ → S) × (ℕ → ℝ)) :=
    clockCanonicalGood (S := S) α ∩ futureGoodSet α n s
  let C : Set (Set ((ℕ → S) × (ℕ → ℝ))) :=
    {A | ∃ E : Set (Past S n), MeasurableSet E ∧ A ∩ D = (pastOf n ⁻¹' E) ∩ D}
  have hC : ∀ A, MeasurableSet[clockOptionalFiltration α s] A → A ∈ C := by
    refine MeasurableSpace.generateFrom_induction
      (clockOptionalBasicSets α s) (fun A _ => A ∈ C) ?_ ?_ ?_ ?_
    · intro E hE _hEm
      rcases hE with ⟨r, hrs, B, hB, rfl⟩ | ⟨r, hrs, rfl⟩
      · refine ⟨(pastClock α n r) ⁻¹' B, hB.preimage (measurable_pastClock α n r), ?_⟩
        ext p
        simp only [D, Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨hpB, hpGood, hpFG⟩
          have hclock : clockPath α p.1 p.2 r = pastClock α n r (pastOf n p) :=
            clockPath_eq_pastClock α hfin p.1 p.2 hpGood.2 hpGood.1 n s r hpFG hrs
          exact ⟨by rw [← hclock]; exact hpB, hpGood, hpFG⟩
        · rintro ⟨hpB, hpGood, hpFG⟩
          have hclock : clockPath α p.1 p.2 r = pastClock α n r (pastOf n p) :=
            clockPath_eq_pastClock α hfin p.1 p.2 hpGood.2 hpGood.1 n s r hpFG hrs
          exact ⟨by rw [hclock]; exact hpB, hpGood, hpFG⟩
      · rcases n with _ | n
        · refine ⟨∅, MeasurableSet.empty, ?_⟩
          ext p
          constructor
          · rintro ⟨hpA, hpGood, hpFG⟩
            have hpos := hpGood.2 0
            obtain ⟨_h1, h2⟩ := (mem_futureGoodSet_iff α hfin p 0 s hpos).1 hpFG
            have hrle : (r : ℝ≥0∞) ≤ (s : ℝ≥0∞) := by exact_mod_cast hrs
            have hgt : (r : ℝ≥0∞) < holdingSum α p.1 p.2 1 := lt_of_le_of_lt hrle h2
            exact ((not_le.2 hgt) hpA).elim
          · simp only [D, Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false]
            tauto
        · let k : Fin (n + 2) := ⟨1, by omega⟩
          refine ⟨{pre : Past S (n + 1) | pastSumAt α (n + 1) pre k ≤ (r : ℝ≥0∞)},
            (measurable_pastSumAt α (n + 1) k) measurableSet_Iic, ?_⟩
          ext p
          have hsum : pastSumAt α (n + 1) (pastOf (n + 1) p) k = holdingSum α p.1 p.2 1 := by
            simpa [k] using pastSumAt_pastOf α (n + 1) p k
          simp only [D, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
          rw [hsum]
    · exact ⟨∅, MeasurableSet.empty, by simp⟩
    · rintro A _ ⟨E, hE, hEq⟩
      refine ⟨Eᶜ, hE.compl, ?_⟩
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
      constructor
      · rintro ⟨hpA, hpD⟩
        refine ⟨?_, hpD⟩
        intro hpE
        have hmem : p ∈ A ∩ D := by
          rw [hEq]
          exact ⟨hpE, hpD⟩
        exact hpA hmem.1
      · rintro ⟨hpE, hpD⟩
        refine ⟨?_, hpD⟩
        intro hpA
        have hmem : p ∈ A ∩ D := ⟨hpA, hpD⟩
        rw [hEq] at hmem
        exact hpE hmem.1
    · intro f _hfi hfib
      choose E hE hEq using hfib
      refine ⟨⋃ i, E i, MeasurableSet.iUnion hE, ?_⟩
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨i, hfi⟩, hpD⟩
        have hmem : p ∈ f i ∩ D := ⟨hfi, hpD⟩
        rw [hEq i] at hmem
        exact ⟨⟨i, hmem.1⟩, hpD⟩
      · rintro ⟨⟨i, hpE⟩, hpD⟩
        have hmem : p ∈ f i ∩ D := by
          rw [hEq i]
          exact ⟨hpE, hpD⟩
        exact ⟨⟨i, hmem.1⟩, hpD⟩
  intro A hA
  exact hC A hA

/-- The clock path has its clock-semigroup transition kernels for the canonical optional filtration.
-/
private lemma measure_restrict_eval_eq_clockOptional
    (α : Kernel S S) (hfin : α.IsPointwiseFinite) {ν : Measure S} [IsProbabilityMeasure ν]
    (s u : ℝ≥0)
    (hτ : ∀ᵐ p ∂chainClockLaw α ν, Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞))
    (hpos : ∀ᵐ p ∂chainClockLaw α ν, ∀ k : ℕ, 0 < p.2 k)
    {A : Set ((ℕ → S) × (ℕ → ℝ))}
    (hA : MeasurableSet[clockOptionalFiltration α s] A)
    (B : Set S) (hB : MeasurableSet B) :
    let Q := chainClockLaw α ν
    Q (A ∩ (fun p ↦ clockPath α p.1 p.2 (s + u)) ⁻¹' B) =
      ∫⁻ p in A, clockSemigroup α u (clockPath α p.1 p.2 s) B ∂Q := by
  intro Q
  let X : ℝ≥0 → (ℕ → S) × (ℕ → ℝ) → S := fun t p ↦ clockPath α p.1 p.2 t
  let Good : Set ((ℕ → S) × (ℕ → ℝ)) := clockCanonicalGood (S := S) α
  let G' : ℕ → Set ((ℕ → S) × (ℕ → ℝ)) := fun n ↦ Good ∩ futureGoodSet α n s
  let E : (n : ℕ) → Set (Past S n) := fun n ↦
    Classical.choose (clockOptional_generateFrom_compatible α hfin s n A hA)
  have hE_meas (n : ℕ) : MeasurableSet (E n) :=
    (Classical.choose_spec (clockOptional_generateFrom_compatible α hfin s n A hA)).1
  have hE_eq (n : ℕ) :
      A ∩ (Good ∩ futureGoodSet α n s) =
        (pastOf n ⁻¹' E n) ∩ (Good ∩ futureGoodSet α n s) :=
    (Classical.choose_spec (clockOptional_generateFrom_compatible α hfin s n A hA)).2
  have hA_meas : MeasurableSet A := (clockOptionalFiltration α).le s A hA
  have hGood_meas : MeasurableSet Good := measurableSet_clockCanonicalGood α
  have hgood_ae : ∀ᵐ p ∂Q, p ∈ Good := by
    filter_upwards [hτ, hpos] with p hpτ hpPos
    exact ⟨hpτ, hpPos⟩
  have hG'_meas (n : ℕ) : MeasurableSet (G' n) :=
    hGood_meas.inter (measurableSet_futureGoodSet α n s)
  have hG'_disj : Pairwise fun n m ↦ Disjoint (G' n) (G' m) := by
    have hlt : ∀ {n m : ℕ}, n < m → Disjoint (G' n) (G' m) := by
      intro n m hnm
      rw [Set.disjoint_left]
      intro p hpn hpm
      obtain ⟨_h1n, h2n⟩ :=
        (mem_futureGoodSet_iff α hfin p n s (hpn.1.2 n)).1 hpn.2
      obtain ⟨h1m, _⟩ :=
        (mem_futureGoodSet_iff α hfin p m s (hpm.1.2 m)).1 hpm.2
      have hmono := holdingSum_mono_synth α p.1 p.2 (show n + 1 ≤ m by omega)
      exact (not_lt_of_ge (le_trans hmono h1m)) h2n
    intro n m hnm
    rcases lt_or_gt_of_ne hnm with h | h
    · exact hlt h
    · exact (hlt h).symm
  have hG'_union : (⋃ n, G' n) = Good := by
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hp⟩
      exact hp.1
    · intro hp
      obtain ⟨n, h1, h2, _⟩ := exists_holdingSum_le_lt
        (holdingSum α p.1 p.2) s (by simp [holdingSum]) hp.1
      exact ⟨n, hp, (mem_futureGoodSet_iff α hfin p n s (hp.2 n)).2 ⟨h1, h2⟩⟩
  have hT_meas : MeasurableSet (A ∩ X (s + u) ⁻¹' B) :=
    hA_meas.inter (hB.preimage (measurable_clockPath_coord_synth α (s + u)))
  have hT_good : Q (A ∩ X (s + u) ⁻¹' B) =
      ∑' n, Q (G' n ∩ (A ∩ X (s + u) ⁻¹' B)) := by
    rw [← Measure.measure_inter_eq_of_ae (μ := Q) (t := Good)
      (s := A ∩ X (s + u) ⁻¹' B) hgood_ae]
    rw [show Good ∩ (A ∩ X (s + u) ⁻¹' B) =
        ⋃ n, (G' n ∩ (A ∩ X (s + u) ⁻¹' B)) by
      rw [← hG'_union, Set.iUnion_inter]]
    rw [measure_iUnion]
    · intro n m hnm
      exact (hG'_disj hnm).mono Set.inter_subset_left Set.inter_subset_left
    · intro n
      exact (hG'_meas n).inter hT_meas
  have hshiftA_eq (n : ℕ) (p : (ℕ → S) × (ℕ → ℝ)) :
      pastShiftA α n s (pastOf n p) =
        ((s : ℝ) - (holdingSum α p.1 p.2 n).toReal) *
          (α (p.1 n) Set.univ).toReal := by
    unfold pastShiftA pastOf lastY
    rw [pastHoldingSum_pastOf]
    rfl
  have hset_n (n : ℕ) :
      G' n ∩ (A ∩ X (s + u) ⁻¹' B) =
        G' n ∩ (pastOf n ⁻¹' E n) ∩
          (fun p ↦ (shiftPath n p.1,
            shiftResidual n (pastShiftA α n s (pastOf n p)) p.2)) ⁻¹'
            {q : (ℕ → S) × (ℕ → ℝ) | clockPath α q.1 q.2 u ∈ B} := by
    ext p
    constructor
    · rintro ⟨hpG, hpA, hpB⟩
      have hpApre : p ∈ pastOf n ⁻¹' E n := by
        have hmem : p ∈ A ∩ (Good ∩ futureGoodSet α n s) := ⟨hpA, hpG⟩
        rw [hE_eq n] at hmem
        exact hmem.1
      refine ⟨⟨hpG, hpApre⟩, ?_⟩
      change clockPath α (shiftPath n p.1)
        (shiftResidual n (pastShiftA α n s (pastOf n p)) p.2) u ∈ B
      change clockPath α p.1 p.2 (s + u) ∈ B at hpB
      have hshift := clockPath_add_eq_shift_of_good (α := α) hfin p.1 p.2 n s u
        hpG.1.2 hpG.1.1 hpG.2
      have hcongr : shiftResidual n (pastShiftA α n s (pastOf n p)) p.2 =
          shiftResidual n (((s : ℝ) - (holdingSum α p.1 p.2 n).toReal) *
            (α (p.1 n) Set.univ).toReal) p.2 := by rw [hshiftA_eq n p]
      rw [hcongr, ← hshift]
      exact hpB
    · rintro ⟨⟨hpG, hpApre⟩, hpB⟩
      have hpA : p ∈ A := by
        have hmem : p ∈ (pastOf n ⁻¹' E n) ∩ (Good ∩ futureGoodSet α n s) := ⟨hpApre, hpG⟩
        rw [← hE_eq n] at hmem
        exact hmem.1
      refine ⟨hpG, hpA, ?_⟩
      change clockPath α p.1 p.2 (s + u) ∈ B
      have hshift := clockPath_add_eq_shift_of_good (α := α) hfin p.1 p.2 n s u
        hpG.1.2 hpG.1.1 hpG.2
      have hcongr : shiftResidual n (pastShiftA α n s (pastOf n p)) p.2 =
          shiftResidual n (((s : ℝ) - (holdingSum α p.1 p.2 n).toReal) *
            (α (p.1 n) Set.univ).toReal) p.2 := by rw [hshiftA_eq n p]
      rw [hshift, ← hcongr]
      exact hpB
  have hterm (n : ℕ) :
      Q (G' n ∩ (A ∩ X (s + u) ⁻¹' B)) =
        ∫⁻ p in G' n ∩ (pastOf n ⁻¹' E n),
          clockSemigroup α u (p.1 n) B ∂Q := by
    rw [hset_n n]
    have hEpre_meas : MeasurableSet (pastOf n ⁻¹' E n) :=
      (hE_meas n).preimage (measurable_pastOf n)
    have hGrewrite : G' n ∩ (pastOf n ⁻¹' E n) ∩
        (fun p ↦ (shiftPath n p.1,
          shiftResidual n (pastShiftA α n s (pastOf n p)) p.2)) ⁻¹'
          {q : (ℕ → S) × (ℕ → ℝ) | clockPath α q.1 q.2 u ∈ B} =
        Good ∩ (futureGoodSet α n s ∩ (pastOf n ⁻¹' E n) ∩
          (fun p ↦ (shiftPath n p.1,
            shiftResidual n (pastShiftA α n s (pastOf n p)) p.2)) ⁻¹'
            {q : (ℕ → S) × (ℕ → ℝ) | clockPath α q.1 q.2 u ∈ B}) := by
      ext p
      simp only [G', Set.mem_inter_iff]
      tauto
    rw [hGrewrite, Measure.measure_inter_eq_of_ae (μ := Q) (t := Good) hgood_ae]
    have hbase := measure_futureGoodSet_shifted_eval_Q (α := α) (ν := ν)
      (E := E n) n s u (hE_meas n) B hB
    simp only at hbase
    rw [hbase]
    have hFG_meas : MeasurableSet (futureGoodSet α n s) :=
      measurableSet_futureGoodSet α n s
    have hG'eq : G' n ∩ (pastOf n ⁻¹' E n) =
        Good ∩ (futureGoodSet α n s ∩ (pastOf n ⁻¹' E n)) := by
      ext p
      simp only [G', Set.mem_inter_iff]
      tauto
    rw [hG'eq]
    exact (lintegral_inter_of_ae_mem hGood_meas (hFG_meas.inter hEpre_meas) hgood_ae _).symm
  have hintegrand (n : ℕ) :
      ∫⁻ p in G' n ∩ (pastOf n ⁻¹' E n),
          clockSemigroup α u (p.1 n) B ∂Q =
        ∫⁻ p in G' n ∩ (pastOf n ⁻¹' E n),
          clockSemigroup α u (clockPath α p.1 p.2 s) B ∂Q := by
    have hU_meas : MeasurableSet (G' n ∩ (pastOf n ⁻¹' E n)) :=
      (hG'_meas n).inter ((hE_meas n).preimage (measurable_pastOf n))
    rw [← lintegral_indicator hU_meas, ← lintegral_indicator hU_meas]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ G' n ∩ (pastOf n ⁻¹' E n)
    · have hmem := (mem_futureGoodSet_iff α hfin p n s (hp.1.1.2 n)).1 hp.1.2
      have hcp : clockPath α p.1 p.2 s = p.1 n :=
        clockPath_eq_of_le_lt α p.1 p.2 s hp.1.1.1 hmem.1 hmem.2
      simp [Set.indicator, hp, hcp]
    · simp [Set.indicator, hp]
  have hU_meas (n : ℕ) :
      MeasurableSet (G' n ∩ (pastOf n ⁻¹' E n)) :=
    (hG'_meas n).inter ((hE_meas n).preimage (measurable_pastOf n))
  have hU_disj : Pairwise fun n m ↦
      Disjoint (G' n ∩ (pastOf n ⁻¹' E n)) (G' m ∩ (pastOf m ⁻¹' E m)) := by
    intro n m hnm
    exact (hG'_disj hnm).mono Set.inter_subset_left Set.inter_subset_left
  have hU_union : (⋃ n, G' n ∩ (pastOf n ⁻¹' E n)) = A ∩ Good := by
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hpG, hpE⟩
      have hpA : p ∈ A := by
        have hmem : p ∈ (pastOf n ⁻¹' E n) ∩ (Good ∩ futureGoodSet α n s) :=
          ⟨hpE, hpG⟩
        rw [← hE_eq n] at hmem
        exact hmem.1
      exact ⟨hpA, hpG.1⟩
    · rintro ⟨hpA, hpG⟩
      obtain ⟨n, h1, h2, _⟩ := exists_holdingSum_le_lt
        (holdingSum α p.1 p.2) s (by simp [holdingSum]) hpG.1
      have hpFG : p ∈ futureGoodSet α n s :=
        (mem_futureGoodSet_iff α hfin p n s (hpG.2 n)).2 ⟨h1, h2⟩
      have hpApre : p ∈ pastOf n ⁻¹' E n := by
        have hmem : p ∈ A ∩ (Good ∩ futureGoodSet α n s) := ⟨hpA, hpG, hpFG⟩
        rw [hE_eq n] at hmem
        exact hmem.1
      exact ⟨n, ⟨hpG, hpFG⟩, hpApre⟩
  change Q (A ∩ X (s + u) ⁻¹' B) =
    ∫⁻ p in A, clockSemigroup α u (X s p) B ∂Q
  rw [hT_good]
  have hsum_eq : ∑' n, Q (G' n ∩ (A ∩ X (s + u) ⁻¹' B)) =
      ∑' n, ∫⁻ p in G' n ∩ (pastOf n ⁻¹' E n),
        clockSemigroup α u (p.1 n) B ∂Q :=
    tsum_congr hterm
  rw [hsum_eq]
  calc
    ∑' n, ∫⁻ p in G' n ∩ (pastOf n ⁻¹' E n),
        clockSemigroup α u (p.1 n) B ∂Q
        = ∑' n, ∫⁻ p in G' n ∩ (pastOf n ⁻¹' E n),
            clockSemigroup α u (X s p) B ∂Q :=
          tsum_congr fun n ↦ hintegrand n
    _ = ∫⁻ p in ⋃ n, G' n ∩ (pastOf n ⁻¹' E n),
          clockSemigroup α u (X s p) B ∂Q :=
          (lintegral_iUnion hU_meas hU_disj _).symm
    _ = ∫⁻ p in A ∩ Good, clockSemigroup α u (X s p) B ∂Q := by
          rw [hU_union]
    _ = ∫⁻ p in A, clockSemigroup α u (X s p) B ∂Q := by
          rw [Set.inter_comm]
          exact lintegral_inter_of_ae_mem hGood_meas hA_meas hgood_ae _

/-- The clock path has its clock-semigroup transition kernels for the canonical optional filtration.
-/
private lemma hasTransitionKernels_clockPath_clockOptionalFiltration
    (α : Kernel S S) (hfin : α.IsPointwiseFinite) {ν : Measure S} [IsProbabilityMeasure ν]
    (hτ : ∀ᵐ p ∂chainClockLaw α ν, Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞)) :
    HasTransitionKernels
      (fun (t : ℝ≥0) (p : (ℕ → S) × (ℕ → ℝ)) ↦ clockPath α p.1 p.2 t)
      (clockOptionalFiltration α)
      (fun s t ↦ clockSemigroup α (t - s)) (chainClockLaw α ν) := by
  let X : ℝ≥0 → (ℕ → S) × (ℕ → ℝ) → S := fun t p ↦ clockPath α p.1 p.2 t
  let hm : ∀ t, Measurable (X t) := fun t ↦ measurable_clockPath_coord_synth α t
  let Q : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α ν
  have hQprob : IsProbabilityMeasure Q := by
    dsimp only [Q]
    unfold chainClockLaw
    infer_instance
  have hpos : ∀ᵐ p ∂Q, ∀ k : ℕ, 0 < p.2 k := ae_chainClockLaw_clocks_pos α (ν := ν)
  have hadapted : Adapted (clockOptionalFiltration α) X := clockOptionalFiltration_adapted α
  refine ⟨hadapted, ?_, ?_⟩
  · intro s t _hst
    exact clockSemigroup_isMarkovKernel α (t - s)
  · intro s t hst B hB
    refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
      (P := Q) ((clockOptionalFiltration α).le s) (hadapted s) (hm t)
      (clockSemigroup α (t - s))).2 (fun A hA ↦ ?_) hB
    refine Measure.ext fun D hD ↦ ?_
    have hL : ((Q.restrict A).map (X t)) D = Q (A ∩ X t ⁻¹' D) := by
      rw [Measure.map_apply (hm t) hD, Measure.restrict_apply (hm t hD), Set.inter_comm]
    have hR : ((clockSemigroup α (t - s) ∘ₘ (Q.restrict A).map (X s)) D) =
        ∫⁻ p in A, clockSemigroup α (t - s) (X s p) D ∂Q := by
      rw [Measure.bind_apply hD (clockSemigroup α (t - s)).aemeasurable]
      rw [lintegral_map (measurable_clockSemigroup_coe α (t - s) hD) (hm s)]
    rw [hL, hR]
    have hEval := measure_restrict_eval_eq_clockOptional (α := α) hfin (ν := ν)
      (s := s) (u := t - s) hτ hpos hA D hD
    have hsu : s + (t - s) = t := add_tsub_cancel_of_le hst
    have hfun : X t = X (s + (t - s)) := by rw [hsu]
    rw [hfun]
    exact hEval

/-- If a realization from the initial state `x` is given by an embedded chain, then the clock
semigroup and the semigroup of the realization have the same laws from `x`. -/
private lemma clockSemigroup_apply_eq_of_isEmbeddedChain
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} {x : S}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → S} {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ}
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hae : ∀ᵐ ω ∂P, X 0 ω = x ∧ IsPureJumpPath (fun t ↦ X t ω))
    (hEmb : IsEmbeddedChain X α Y γ P) (t : ℝ≥0) :
    clockSemigroup α t x = μ t x := by
  let pairMap : Ω → (ℕ → S) × (ℕ → ℝ) :=
    fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω)
  have hpair_meas : Measurable pairMap :=
    (measurable_pi_iff.2 hEmb.isChainWithClocks.measurable_chain).prodMk
      (measurable_pi_iff.2 hEmb.isChainWithClocks.measurable_clock)
  have hγpos_coord (k : ℕ) : ∀ᵐ ω ∂P, 0 < γ k ω := by
    refine MeasureTheory.ae_of_ae_map (hEmb.isChainWithClocks.measurable_clock k).aemeasurable ?_
    rw [(hEmb.isChainWithClocks.hasLaw_clock k).map_eq]
    exact ae_pos_expMeasure_one
  have hγpos : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < γ k ω := ae_all_iff.2 hγpos_coord
  have hgood : ∀ᵐ ω ∂P,
      X 0 ω = x ∧ IsPureJumpPath (fun t ↦ X t ω) ∧
      (∀ (n : ℕ) (t : ℝ≥0), jumpTime (fun s ↦ X s ω) n ≤ (t : WithTop ℝ≥0) →
        (t : WithTop ℝ≥0) < jumpTime (fun s ↦ X s ω) (n + 1) → X t ω = Y n ω) ∧
      (∀ n : ℕ, timeToENNReal (jumpTime (fun s ↦ X s ω) n) =
        holdingSum α (fun k ↦ Y k ω) (fun k ↦ γ k ω) n) ∧
      (∀ k : ℕ, 0 < γ k ω) := by
    filter_upwards [hae, hEmb.eq_chain, hEmb.jumpTime_eq, hγpos] with ω h1 h2 h3 h4
    exact ⟨h1.1, h1.2, h2, h3, h4⟩
  have hY0_ae : (fun ω => Y 0 ω) =ᵐ[P] fun _ => x := by
    filter_upwards [hgood] with ω hω
    obtain ⟨hx0, hpure, heq, _hjump, _hpos⟩ := hω
    have hjump1 : (0 : WithTop ℝ≥0) < jumpTime (fun s ↦ X s ω) 1 := by
      rw [jumpTime_one]
      exact lt_nextJump hpure 0
    have hY0 := heq 0 0 (by simp [jumpTime_zero]) hjump1
    exact hY0.symm.trans hx0
  have hY0map : P.map (fun ω => Y 0 ω) = Measure.dirac x := by
    rw [Measure.map_congr hY0_ae, Measure.map_const]
    simp
  have hmapPair : P.map pairMap = chainClockLaw α (Measure.dirac x) := by
    have h := Kallenberg.Internal.JumpProcess.map_chain_clocks_eq hEmb.isChainWithClocks
    rwa [hY0map] at h
  have hXeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t := by
    filter_upwards [hgood] with ω hω
    obtain ⟨_hx0, hpure, heq, hjump, _hpos⟩ := hω
    exact clockPath_eq_of_embedded α hpure hjump heq
  have hmap_clock : P.map (X t) = clockSemigroup α t x := by
    have hXeq_t : (fun ω => X t ω) =ᵐ[P]
        fun ω => clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t := by
      filter_upwards [hXeq] with ω hω
      exact hω t
    calc
      P.map (X t) = P.map (fun ω => clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t) :=
        Measure.map_congr hXeq_t
      _ = P.map ((fun p : (ℕ → S) × (ℕ → ℝ) => clockPath α p.1 p.2 t) ∘ pairMap) := rfl
      _ = (P.map pairMap).map (fun p : (ℕ → S) × (ℕ → ℝ) =>
            clockPath α p.1 p.2 t) :=
          (Measure.map_map (measurable_clockPath_coord_synth α t) hpair_meas).symm
      _ = (chainClockLaw α (Measure.dirac x)).map (fun p : (ℕ → S) × (ℕ → ℝ) =>
            clockPath α p.1 p.2 t) := by rw [hmapPair]
      _ = clockSemigroup α t x := (clockSemigroup_apply α t x).symm
  have hX0map : P.map (X 0) = Measure.dirac x := by
    have h : (fun ω => X 0 ω) =ᵐ[P] fun _ => x := by
      filter_upwards [hgood] with ω hω
      exact hω.1
    rw [Measure.map_congr h, Measure.map_const]
    simp
  have hXt_meas : Measurable (X t) := fun B hB =>
    (𝓕.le t) (X t ⁻¹' B) (hX.adapted t hB)
  have hmarkov_t : IsMarkovKernel (μ t) := by
    have h := hX.isMarkovKernel (s := (0 : ℝ≥0)) (t := t)
      (show (0 : ℝ≥0) ≤ t from zero_le)
    simpa [tsub_zero] using h
  have : IsMarkovKernel (μ t) := hmarkov_t
  have hcond : ∀ ⦃B : Set S⦄, MeasurableSet B →
      P⟦X t ⁻¹' B | 𝓕 0⟧ =ᵐ[P] fun ω => (μ t (X 0 ω)).real B := by
    intro B hB
    have h := hX.condProb (s := (0 : ℝ≥0)) (t := t)
      (show (0 : ℝ≥0) ≤ t from zero_le) hB
    simpa [tsub_zero] using h
  have hmap_restrict := (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
    (P := P) (𝓖 := 𝓕 0) (ξ := X 0) (η := X t) (κ := μ t)
    (𝓕.le 0) (hX.adapted 0) hXt_meas).1 hcond
  have hmapX : P.map (X t) = μ t ∘ₘ (P.map (X 0)) := by
    have h := hmap_restrict Set.univ MeasurableSet.univ
    simpa using h
  have hmapX' : P.map (X t) = μ t x := by
    rw [hmapX, hX0map, Measure.dirac_bind (μ t).measurable]
  exact hmap_clock.symm.trans hmapX'

/-- If every state admits a pure-jump realization represented by an embedded chain, then the
canonical clock semigroup is the semigroup of the realizations. -/
private lemma clockSemigroup_eq_of_forall_isEmbeddedChain {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (h : ∀ x : S, ∃ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω)
      (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → S) (Y : ℕ → Ω → S) (γ : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P ∧
      (∀ᵐ ω ∂P, X 0 ω = x ∧ IsPureJumpPath fun t ↦ X t ω) ∧ IsEmbeddedChain X α Y γ P) :
    clockSemigroup α = μ := by
  funext t
  refine Kernel.ext fun x => Measure.ext fun B _hB => ?_
  obtain ⟨Ω, m, P, 𝓕, X, Y, γ, hP, hX, hae, hEmb⟩ := h x
  have : IsProbabilityMeasure P := hP
  have hEq := clockSemigroup_apply_eq_of_isEmbeddedChain
    (μ := μ) (α := α) (x := x) hX hae hEmb t
  rw [hEq]

/-- Pull back a filtration along a measurable map. -/
private noncomputable def comapFiltration {Ω C : Type*} [MeasurableSpace Ω]
    [MeasurableSpace C] (f : Ω → C) (hf : Measurable f)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace C)) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) where
  seq s := MeasurableSpace.comap f (F s)
  mono' := fun _ _ hst => MeasurableSpace.comap_mono (F.mono hst)
  le' := fun s => (MeasurableSpace.comap_mono (F.le s)).trans hf.comap_le

/-- The clock path on a realization has its clock-semigroup transition kernels for the pulled-back
optional filtration. -/
private lemma hasTransitionKernels_comap_clockOptional
    {S : Type*} [MeasurableSpace S] {α : Kernel S S} {μ : ℝ≥0 → Kernel S S}
    (hfin : α.IsPointwiseFinite) {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ} {ν : Measure S}
    [IsProbabilityMeasure ν]
    (hpair : Measurable fun ω ↦ ((fun n ↦ Y n ω), (fun n ↦ γ n ω)))
    (hPmap : P.map (fun ω ↦ ((fun n ↦ Y n ω), (fun n ↦ γ n ω))) =
      chainClockLaw α ν)
    (hτ : ∀ᵐ p ∂chainClockLaw α ν, Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞))
    (hclock : clockSemigroup α = μ) :
    HasTransitionKernels
      (fun (t : ℝ≥0) (ω : Ω) => clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t)
      (comapFiltration (fun ω ↦ ((fun n ↦ Y n ω), (fun n ↦ γ n ω))) hpair
        (clockOptionalFiltration α))
      (fun s t ↦ μ (t - s)) P := by
  let pairMap : Ω → (ℕ → S) × (ℕ → ℝ) := fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω)
  let Xcan : ℝ≥0 → (ℕ → S) × (ℕ → ℝ) → S := fun t p ↦ clockPath α p.1 p.2 t
  let Xopt : ℝ≥0 → Ω → S := fun t ω ↦ clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t
  let G : Filtration ℝ≥0 m := comapFiltration pairMap hpair (clockOptionalFiltration α)
  let Q : Measure ((ℕ → S) × (ℕ → ℝ)) := chainClockLaw α ν
  have hQprob : IsProbabilityMeasure Q := by
    dsimp only [Q]
    unfold chainClockLaw
    infer_instance
  have hφ : ∀ t, Measurable (Xcan t) := fun t ↦ measurable_clockPath_coord_synth α t
  have hQhk : HasTransitionKernels Xcan (clockOptionalFiltration α)
      (fun s t ↦ clockSemigroup α (t - s)) Q :=
    hasTransitionKernels_clockPath_clockOptionalFiltration (α := α) hfin (ν := ν) hτ
  have hXopt_adapted : Adapted G Xopt := by
    intro t B hB
    change MeasurableSet[MeasurableSpace.comap pairMap (clockOptionalFiltration α t)]
      (Xopt t ⁻¹' B)
    exact ⟨Xcan t ⁻¹' B, hQhk.adapted t hB, rfl⟩
  have hXopt_meas (t : ℝ≥0) : Measurable (Xopt t) := by
    have hcomp : Xopt t = Xcan t ∘ pairMap := rfl
    rw [hcomp]
    exact (hφ t).comp hpair
  refine ⟨hXopt_adapted, ?_, ?_⟩
  · intro s t hst
    rw [← congrFun hclock (t - s)]
    exact hQhk.isMarkovKernel hst
  · intro s t hst B hB
    have hmarkov : IsMarkovKernel (μ (t - s)) := by
      rw [← congrFun hclock (t - s)]
      exact hQhk.isMarkovKernel hst
    refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
      (P := P) (𝓖 := G s) (G.le s) (hXopt_adapted s) (hXopt_meas t)
      (μ (t - s))).2 (fun A hA ↦ ?_) hB
    rcases hA with ⟨A', hA', rfl⟩
    have hA'_meas : MeasurableSet A' := (clockOptionalFiltration α).le s A' hA'
    have hQcond := (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
      (P := Q) ((clockOptionalFiltration α).le s) (hQhk.adapted s) (hφ t)
      (clockSemigroup α (t - s))).1 (hQhk.condProb (s := s) (t := t) hst) A' hA'
    have hlhs : (P.restrict (pairMap ⁻¹' A')).map (Xopt t) =
        (Q.restrict A').map (Xcan t) := by
      calc
        (P.restrict (pairMap ⁻¹' A')).map (Xopt t)
            = (P.restrict (pairMap ⁻¹' A')).map (Xcan t ∘ pairMap) := rfl
        _ = ((P.restrict (pairMap ⁻¹' A')).map pairMap).map (Xcan t) :=
              (Measure.map_map (hφ t) hpair).symm
        _ = ((P.map pairMap).restrict A').map (Xcan t) := by
              rw [Measure.restrict_map hpair hA'_meas]
        _ = (Q.restrict A').map (Xcan t) := by rw [show P.map pairMap = Q from hPmap]
    have hrhs : (P.restrict (pairMap ⁻¹' A')).map (Xopt s) =
        (Q.restrict A').map (Xcan s) := by
      calc
        (P.restrict (pairMap ⁻¹' A')).map (Xopt s)
            = (P.restrict (pairMap ⁻¹' A')).map (Xcan s ∘ pairMap) := rfl
        _ = ((P.restrict (pairMap ⁻¹' A')).map pairMap).map (Xcan s) :=
              (Measure.map_map (hφ s) hpair).symm
        _ = ((P.map pairMap).restrict A').map (Xcan s) := by
              rw [Measure.restrict_map hpair hA'_meas]
        _ = (Q.restrict A').map (Xcan s) := by rw [show P.map pairMap = Q from hPmap]
    calc
      (P.restrict (pairMap ⁻¹' A')).map (Xopt t)
          = (Q.restrict A').map (Xcan t) := hlhs
      _ = clockSemigroup α (t - s) ∘ₘ (Q.restrict A').map (Xcan s) := hQcond
      _ = μ (t - s) ∘ₘ (Q.restrict A').map (Xcan s) := by
            rw [congrFun hclock (t - s)]
      _ = μ (t - s) ∘ₘ (P.restrict (pairMap ⁻¹' A')).map (Xopt s) := by
            rw [← hrhs]

/-- The rate formula for the first clock ring of an embedded-chain realization. -/
private lemma rate_eq_of_isEmbeddedChain
    {S : Type*} [MeasurableSpace S] {α : Kernel S S} (hfin : α.IsPointwiseFinite) {x : S}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ}
    (hae : ∀ᵐ ω ∂P, X 0 ω = x ∧ IsPureJumpPath fun t ↦ X t ω)
    (hEmb : IsEmbeddedChain X α Y γ P) (B : Set S) (hB : MeasurableSet B) :
    α x B = (∫⁻ ω, timeToENNReal (clockFirstRing α Y γ ω) ∂P)⁻¹ *
      P {ω | clockFirstRing α Y γ ω ≠ ⊤ ∧
        clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) ((clockFirstRing α Y γ ω).untopD 0) ∈ B} := by
  let c : ℝ≥0∞ := α x Set.univ
  have hγpos_coord (k : ℕ) : ∀ᵐ ω ∂P, 0 < γ k ω := by
    refine MeasureTheory.ae_of_ae_map (hEmb.isChainWithClocks.measurable_clock k).aemeasurable ?_
    rw [(hEmb.isChainWithClocks.hasLaw_clock k).map_eq]
    exact ae_pos_expMeasure_one
  have hγpos : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < γ k ω := ae_all_iff.2 hγpos_coord
  let Good : Set Ω :=
    {ω | X 0 ω = x ∧ IsPureJumpPath (fun t ↦ X t ω) ∧
      (∀ (n : ℕ) (t : ℝ≥0), jumpTime (fun s ↦ X s ω) n ≤ (t : WithTop ℝ≥0) →
        (t : WithTop ℝ≥0) < jumpTime (fun s ↦ X s ω) (n + 1) → X t ω = Y n ω) ∧
      (∀ n : ℕ, timeToENNReal (jumpTime (fun s ↦ X s ω) n) =
        holdingSum α (fun k ↦ Y k ω) (fun k ↦ γ k ω) n) ∧
      (∀ k : ℕ, 0 < γ k ω) ∧ Y 0 ω = x}
  have hgood_mem : ∀ᵐ ω ∂P, ω ∈ Good := by
    filter_upwards [hae, hEmb.eq_chain, hEmb.jumpTime_eq, hγpos] with ω h1 h2 h3 h4
    obtain ⟨hX0, hpure⟩ := h1
    have hjump1 : (0 : WithTop ℝ≥0) < jumpTime (fun s ↦ X s ω) 1 := by
      rw [jumpTime_one]
      exact lt_nextJump hpure 0
    have hY0 := h2 0 0 (by simp [jumpTime_zero]) hjump1
    exact ⟨hX0, hpure, h2, h3, h4, hY0.symm.trans hX0⟩
  have hgood_null : P Goodᶜ = 0 := ae_iff.1 hgood_mem
  have hlin_ae : (fun ω ↦ timeToENNReal (clockFirstRing α Y γ ω)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (γ 0 ω) / c := by
    filter_upwards [hgood_mem] with ω hω
    obtain ⟨_hX0, _hpure, _heq, _hjump, _hpos, hY0⟩ := hω
    rw [timeToENNReal_clockFirstRing]
    simp only [holdingSum, Finset.sum_range_one, hY0]
    rfl
  have hI : ∫⁻ ω, timeToENNReal (clockFirstRing α Y γ ω) ∂P = c⁻¹ := by
    have hmeas_div : Measurable fun z : ℝ ↦ ENNReal.ofReal z / c :=
      measurable_id.ennreal_ofReal.div measurable_const
    calc
      ∫⁻ ω, timeToENNReal (clockFirstRing α Y γ ω) ∂P
          = ∫⁻ ω, ENNReal.ofReal (γ 0 ω) / c ∂P := lintegral_congr_ae hlin_ae
      _ = ∫⁻ z : ℝ, ENNReal.ofReal z / c ∂(P.map (γ 0)) :=
            (lintegral_map hmeas_div (hEmb.isChainWithClocks.measurable_clock 0)).symm
      _ = ∫⁻ z : ℝ, ENNReal.ofReal z / c ∂(expMeasure (1 : ℝ)) := by
            rw [(hEmb.isChainWithClocks.hasLaw_clock 0).map_eq]
      _ = c⁻¹ := lintegral_expMeasure_one_div c
  by_cases hc0 : c = 0
  · have hαB0 : α x B = 0 := by
      have hc0' : α x Set.univ = 0 := hc0
      exact measure_mono_null (Set.subset_univ B) hc0'
    have hNzero : P {ω | clockFirstRing α Y γ ω ≠ ⊤ ∧
        clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) ((clockFirstRing α Y γ ω).untopD 0) ∈ B} = 0 := by
      refine le_antisymm ?_ zero_le
      calc
        P {ω | clockFirstRing α Y γ ω ≠ ⊤ ∧
            clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω)
              ((clockFirstRing α Y γ ω).untopD 0) ∈ B}
            ≤ P Goodᶜ := by
              refine measure_mono ?_
              intro ω hω hωGood
              obtain ⟨_hX0, _hpure, _heq, _hjump, hpos, hY0⟩ := hωGood
              have hH1 : holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1 = ∞ := by
                simp only [holdingSum, Finset.sum_range_one, hY0]
                have hc0' : α x Set.univ = 0 := hc0
                rw [hc0']
                exact ENNReal.div_zero (ENNReal.ofReal_pos.2 (hpos 0)).ne'
              have hτtop : clockFirstRing α Y γ ω = ⊤ := by
                unfold clockFirstRing
                rw [ite_eq_left hH1]
              exact hω.1 hτtop
        _ = 0 := hgood_null
    rw [hαB0, hI, hNzero, inv_inv, hc0]
    simp
  · have hcpos : 0 < c := lt_of_le_of_ne zero_le (Ne.symm hc0)
    have hctop : c ≠ ∞ := (hfin x).ne
    have hc0' : α x Set.univ ≠ 0 := hc0
    have hctop' : α x Set.univ ≠ ∞ := hctop
    have hset_ae : {ω | clockFirstRing α Y γ ω ≠ ⊤ ∧
          clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) ((clockFirstRing α Y γ ω).untopD 0) ∈ B}
          =ᵐ[P] {ω | Y 1 ω ∈ B} := by
      filter_upwards [hgood_mem] with ω hω
      obtain ⟨_hX0, hpure, heq, hjump, hpos, hY0⟩ := hω
      have hXeq : ∀ t : ℝ≥0, X t ω = clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t :=
        clockPath_eq_of_embedded α hpure hjump heq
      have hH1_eq : holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1 =
          ENNReal.ofReal (γ 0 ω) / c := by
        simp only [holdingSum, Finset.sum_range_one, hY0]
        rfl
      have hH1_ne_top : holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1 ≠ ∞ := by
        rw [hH1_eq]
        exact ENNReal.div_ne_top ENNReal.ofReal_ne_top hc0
      have hτ_ne_top : clockFirstRing α Y γ ω ≠ ⊤ := by
        unfold clockFirstRing
        rw [ite_eq_right hH1_ne_top]
        exact WithTop.coe_ne_top
      have hjt1_eq : jumpTime (fun t ↦ X t ω) 1 = clockFirstRing α Y γ ω :=
        (clockFirstRing_eq_of_timeToENNReal_jumpTime α Y γ X ω (hjump 1)).symm
      have hH1_lt_H2 : holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1 <
          holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω) 2 :=
        holdingSum_lt_succ_of_ne_top α hfin (fun n ↦ Y n ω) (fun n ↦ γ n ω) 1
          (hpos 1) hH1_ne_top
      have hjt1_lt_jt2 : jumpTime (fun t ↦ X t ω) 1 < jumpTime (fun t ↦ X t ω) 2 := by
        by_contra h
        have hle : jumpTime (fun t ↦ X t ω) 2 ≤ jumpTime (fun t ↦ X t ω) 1 :=
          le_of_not_gt h
        have hmono := timeToENNReal_mono hle
        rw [hjump 2, hjump 1] at hmono
        exact (not_lt_of_ge hmono) hH1_lt_H2
      apply propext
      constructor
      · rintro ⟨hτne, hmem⟩
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hτne
        have hjt1_coe : jumpTime (fun s ↦ X s ω) 1 = (t : WithTop ℝ≥0) := by
          rw [hjt1_eq, ht]
        have hle : jumpTime (fun s ↦ X s ω) 1 ≤ (t : WithTop ℝ≥0) := le_of_eq hjt1_coe
        have hlt : (t : WithTop ℝ≥0) < jumpTime (fun s ↦ X s ω) 2 := by
          rw [← hjt1_coe]
          exact hjt1_lt_jt2
        have hXt : X t ω = Y 1 ω := heq 1 t hle hlt
        have hun : (clockFirstRing α Y γ ω).untopD 0 = t := by
          rw [← ht, WithTop.untopD_coe]
        rw [hun, ← hXeq t, hXt] at hmem
        exact hmem
      · intro hY1B
        refine ⟨hτ_ne_top, ?_⟩
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hτ_ne_top
        have hjt1_coe : jumpTime (fun s ↦ X s ω) 1 = (t : WithTop ℝ≥0) := by
          rw [hjt1_eq, ht]
        have hle : jumpTime (fun s ↦ X s ω) 1 ≤ (t : WithTop ℝ≥0) := le_of_eq hjt1_coe
        have hlt : (t : WithTop ℝ≥0) < jumpTime (fun s ↦ X s ω) 2 := by
          rw [← hjt1_coe]
          exact hjt1_lt_jt2
        have hXt : X t ω = Y 1 ω := heq 1 t hle hlt
        have hun : (clockFirstRing α Y γ ω).untopD 0 = t := by
          rw [← ht, WithTop.untopD_coe]
        rw [hun, ← hXeq t, hXt]
        exact hY1B
    have hN : P {ω | clockFirstRing α Y γ ω ≠ ⊤ ∧
        clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) ((clockFirstRing α Y γ ω).untopD 0) ∈ B} =
        P {ω | Y 1 ω ∈ B} := measure_congr hset_ae
    have hY0map : P.map (fun ω ↦ Y 0 ω) = Measure.dirac x := by
      have h : (fun ω ↦ Y 0 ω) =ᵐ[P] fun _ ↦ x := by
        filter_upwards [hgood_mem] with ω hω
        exact hω.2.2.2.2.2
      rw [Measure.map_congr h, Measure.map_const]
      simp
    have hY1map : P.map (Y 1) = α.jumpKernel x := by
      have h := Kallenberg.map_eq_bind_initial (μ := fun n : ℕ ↦ α.jumpKernel ^ n)
        hEmb.isChainWithClocks.chain 1
      rw [hY0map] at h
      simp only [pow_one] at h
      exact h.trans (Measure.dirac_bind (α.jumpKernel).measurable x)
    have hP_Y1B : P {ω | Y 1 ω ∈ B} = α.jumpKernel x B := by
      rw [← hY1map]
      rw [Measure.map_apply (hEmb.isChainWithClocks.measurable_chain 1) hB]
      rfl
    have hjump_eq : α.jumpKernel x = c⁻¹ • α x := by
      simp [Kernel.jumpKernel, hc0', hctop', c]
    have hjumpB : α.jumpKernel x B = c⁻¹ * α x B := by
      rw [hjump_eq, Measure.smul_apply, smul_eq_mul]
    rw [hI, hN, hP_Y1B, hjumpB, inv_inv, ← mul_assoc,
      ENNReal.mul_inv_cancel hc0 hctop, one_mul]

end Canonical

/-- If, from every initial state, the transition semigroup has a pure-jump realization that is
represented, as in [kallenberg2021], Theorem 13.3, by a chain with the jump kernel of `α` and
independent exponential clocks, then `α` is its rate kernel with an optional first jump. The state
space is arbitrary: its points need not be separated. -/
theorem hasOptionalRateKernel_of_forall_isEmbeddedChain {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ)
    (hfin : α.IsPointwiseFinite)
    (h : ∀ x : S, ∃ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (X : ℝ≥0 → Ω → S) (Y : ℕ → Ω → S) (γ : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P ∧
      (∀ᵐ ω ∂P, X 0 ω = x ∧ IsPureJumpPath fun t ↦ X t ω) ∧ IsEmbeddedChain X α Y γ P) :
    HasOptionalRateKernel.{u, v} μ α := by
  refine ⟨hμ, fun x => ?_⟩
  obtain ⟨Ω, m, P, 𝓕, X, Y, γ, hP, _hX, hae, hEmb⟩ := h x
  have : IsProbabilityMeasure P := hP
  let pairMap : Ω → (ℕ → S) × (ℕ → ℝ) :=
    fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω)
  have hpair_meas : Measurable pairMap :=
    (measurable_pi_iff.2 hEmb.isChainWithClocks.measurable_chain).prodMk
      (measurable_pi_iff.2 hEmb.isChainWithClocks.measurable_clock)
  have hclock : clockSemigroup α = μ :=
    clockSemigroup_eq_of_forall_isEmbeddedChain h
  have hγpos_coord (k : ℕ) : ∀ᵐ ω ∂P, 0 < γ k ω := by
    refine MeasureTheory.ae_of_ae_map (hEmb.isChainWithClocks.measurable_clock k).aemeasurable ?_
    rw [(hEmb.isChainWithClocks.hasLaw_clock k).map_eq]
    exact ae_pos_expMeasure_one
  have hγpos : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < γ k ω := ae_all_iff.2 hγpos_coord
  have hY0_ae : (fun ω ↦ Y 0 ω) =ᵐ[P] fun _ ↦ x := by
    filter_upwards [hae, hEmb.eq_chain, hγpos] with ω h1 h2 _h3
    obtain ⟨hX0, hpure⟩ := h1
    have hjump1 : (0 : WithTop ℝ≥0) < jumpTime (fun s ↦ X s ω) 1 := by
      rw [jumpTime_one]
      exact lt_nextJump hpure 0
    have hY0 := h2 0 0 (by simp [jumpTime_zero]) hjump1
    exact hY0.symm.trans hX0
  have hY0map : P.map (fun ω ↦ Y 0 ω) = Measure.dirac x := by
    rw [Measure.map_congr hY0_ae, Measure.map_const]
    simp
  have hPmap : P.map pairMap = chainClockLaw α (Measure.dirac x) := by
    have hh := Kallenberg.Internal.JumpProcess.map_chain_clocks_eq hEmb.isChainWithClocks
    rwa [hY0map] at hh
  have hτ_P : ∀ᵐ ω ∂P,
      Tendsto (holdingSum α (fun n ↦ Y n ω) (fun n ↦ γ n ω)) atTop (𝓝 ∞) := by
    filter_upwards [hae, hEmb.jumpTime_eq] with ω h1 h2
    exact tendsto_holdingSum_of_isPureJumpPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) h1.2 h2
  have hτ_Q : ∀ᵐ p ∂chainClockLaw α (Measure.dirac x),
      Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞) := by
    rw [← hPmap]
    rw [ae_map_iff hpair_meas.aemeasurable (measurableSet_tendsto_holdingSum α)]
    simpa [pairMap] using hτ_P
  let G : Filtration ℝ≥0 m :=
    comapFiltration pairMap hpair_meas (clockOptionalFiltration α)
  let Xopt : ℝ≥0 → Ω → S :=
    fun t ω ↦ clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t
  let τ : Ω → WithTop ℝ≥0 := clockFirstRing α Y γ
  have htrans : HasTransitionKernels Xopt G (fun s t ↦ μ (t - s)) P :=
    hasTransitionKernels_comap_clockOptional hfin hpair_meas hPmap hτ_Q hclock
  have hgood_path : ∀ᵐ ω ∂P,
      X 0 ω = x ∧ IsPureJumpPath (fun t ↦ X t ω) ∧
      (∀ t : ℝ≥0, X t ω = clockPath α (fun n ↦ Y n ω) (fun n ↦ γ n ω) t) ∧
      (∀ n : ℕ, timeToENNReal (jumpTime (fun s ↦ X s ω) n) =
        holdingSum α (fun k ↦ Y k ω) (fun k ↦ γ k ω) n) := by
    filter_upwards [hae, hEmb.eq_chain, hEmb.jumpTime_eq] with ω h1 h2 h3
    exact ⟨h1.1, h1.2, clockPath_eq_of_embedded α h1.2 h3 h2, h3⟩
  have hae_opt : ∀ᵐ ω ∂P,
      Xopt 0 ω = x ∧ IsPureJumpPath (fun t ↦ Xopt t ω) ∧
        τ ω = jumpTime (fun t ↦ Xopt t ω) 1 := by
    filter_upwards [hgood_path] with ω hω
    obtain ⟨hX0, hpure, hXeq, hjump⟩ := hω
    have hpath_eq : (fun t ↦ Xopt t ω) = (fun t ↦ X t ω) := by
      funext t
      exact (hXeq t).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [show Xopt 0 ω = X 0 ω from congrFun hpath_eq 0]
      exact hX0
    · rw [hpath_eq]
      exact hpure
    · change clockFirstRing α Y γ ω = jumpTime (fun t ↦ Xopt t ω) 1
      rw [hpath_eq]
      exact clockFirstRing_eq_of_timeToENNReal_jumpTime α Y γ X ω (hjump 1)
  have hτ_stop : IsStoppingTime G τ := by
    intro t
    let A' : Set ((ℕ → S) × (ℕ → ℝ)) :=
      {p | holdingSum α p.1 p.2 1 ≤ (t : ℝ≥0∞)}
    have hA' : MeasurableSet[clockOptionalFiltration α t] A' :=
      MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨t, le_rfl, rfl⟩)
    have hpre : pairMap ⁻¹' A' =
        {ω | clockFirstRing α Y γ ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω
      exact (clockFirstRing_le_coe_iff α Y γ ω t).symm
    change MeasurableSet[MeasurableSpace.comap pairMap (clockOptionalFiltration α t)]
      {ω | clockFirstRing α Y γ ω ≤ (t : WithTop ℝ≥0)}
    rw [← hpre]
    exact ⟨A', hA', rfl⟩
  refine ⟨Ω, m, P, G, Xopt, τ, hP, htrans, hae_opt, hτ_stop, ?_⟩
  intro B hB
  simpa [τ, Xopt] using rate_eq_of_isEmbeddedChain hfin hae hEmb B hB

end Kallenberg.Internal.PureJump

