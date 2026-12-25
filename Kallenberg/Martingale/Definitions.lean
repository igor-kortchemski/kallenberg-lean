/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Martingale.BorelCantelli
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Topology.Order.Cadlag
public import Kallenberg.Measure.Definitions
public import Kallenberg.Conditioning.Definitions

/-! # Optional times, σ-fields, crossings and filtrations

[kallenberg2021], Chapter 9.

The σ-field at an optional time consists of events of the whole sample space, as in the book.
Mathlib's version keeps only events of the terminal σ-field; `Kallenberg.Martingale.OptionalTimes`
compares the two. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {Ω ι : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Lemma 9.1: the σ-field `𝓕_τ` of an optional time, made of events `A` of
the ambient σ-field with `A ∩ {τ ≤ t} ∈ 𝓕 t` for all `t`. Mathlib's `IsStoppingTime.measurableSpace`
asks moreover that `A` belong to `⨆ t, 𝓕 t`. -/
@[instance_reducible]
def IsStoppingTime.ambientSpace [Preorder ι] {𝓕 : Filtration ι m} {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) : MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet[m] A ∧ ∀ t : ι, MeasurableSet[𝓕 t] (A ∩ {ω | τ ω ≤ t})
  measurableSet_empty := by simp
  measurableSet_compl A hA := by
    refine ⟨hA.1.compl, fun t ↦ ?_⟩
    have h : Aᶜ ∩ {ω | τ ω ≤ t} = {ω | τ ω ≤ t} \ (A ∩ {ω | τ ω ≤ t}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
    rw [h]
    exact (hτ t).diff (hA.2 t)
  measurableSet_iUnion A hA := by
    refine ⟨MeasurableSet.iUnion fun n ↦ (hA n).1, fun t ↦ ?_⟩
    rw [Set.iUnion_inter]
    exact MeasurableSet.iUnion fun n ↦ (hA n).2 t

/-- [kallenberg2021], before Lemma 9.2: `τ` is weakly `𝓕`-optional if `{τ < t} ∈ 𝓕 t` for every
`t > 0`. -/
def IsWeaklyOptional (𝓕 : Filtration ℝ≥0 m) (τ : Ω → WithTop ℝ≥0) : Prop :=
  ∀ t : ℝ≥0, 0 < t → MeasurableSet[𝓕 t] {ω | τ ω < t}

/-- [kallenberg2021], before Lemma 9.2: if `τ` is weakly optional, then `τ + h` is optional for
every `h > 0`. -/
theorem IsWeaklyOptional.isStoppingTime_add {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsWeaklyOptional 𝓕 τ) {h : ℝ≥0} (hh : 0 < h) :
    IsStoppingTime 𝓕 fun ω ↦ τ ω + h := by
  intro t
  rcases lt_or_ge t h with hth | hth
  · convert @MeasurableSet.empty Ω (𝓕 t) using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (WithTop.coe_lt_coe.2 hth).trans_le le_add_self
  · obtain ⟨s, rfl⟩ := exists_add_of_le hth
    have key : {ω | τ ω + (h : WithTop ℝ≥0) ≤ ((h + s : ℝ≥0) : WithTop ℝ≥0)} =
        ⋂ n : ℕ, {ω | τ ω < ((s + h / (n + 1) : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      cases hω : τ ω with
      | top =>
        simp only [WithTop.top_add, top_le_iff, WithTop.coe_ne_top, false_iff, not_forall]
        exact ⟨0, not_top_lt⟩
      | coe r =>
        norm_cast
        constructor
        · intro hr n
          have h1 : r ≤ s := by
            rw [add_comm h s] at hr; exact le_of_add_le_add_right hr
          exact h1.trans_lt (lt_add_of_pos_right s (by positivity))
        · intro hr
          rw [add_comm h s]
          have hrs : r ≤ s := by
            by_contra! hsr
            obtain ⟨δ, rfl⟩ := exists_add_of_le hsr.le
            have hδ : 0 < δ := pos_of_lt_add_right hsr
            obtain ⟨n, hn⟩ := exists_nat_gt (h / δ)
            have h1 : δ < h / (n + 1) := by simpa using hr n
            rw [lt_div_iff₀ (by positivity)] at h1
            rw [div_lt_iff₀ hδ] at hn
            exact absurd (h1.trans hn) (not_lt.2 (by rw [mul_comm]; gcongr; simp))
          gcongr
    rw [key]
    refine MeasurableSet.iInter fun n ↦ 𝓕.mono ?_ _ (hτ _ (by positivity))
    rw [add_comm h s]
    gcongr
    exact div_le_self zero_le (by simp)

/-- [kallenberg2021], before Lemma 9.2: the σ-field `𝓕_{τ+} = ⋂_{h > 0} 𝓕_{τ + h}`. -/
@[instance_reducible]
def IsWeaklyOptional.rightSpace {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsWeaklyOptional 𝓕 τ) : MeasurableSpace Ω :=
  ⨅ (h : ℝ≥0) (hh : 0 < h), (hτ.isStoppingTime_add hh).ambientSpace

/-- [kallenberg2021], before Lemma 9.6: the hitting time `τ_B = inf {t > 0 ; X t ∈ B}`, equal to `⊤`
when the set is empty. -/
noncomputable def hittingPos {S : Type*} [ConditionallyCompleteLinearOrderBot ι] [Zero ι]
    (X : ι → Ω → S) (B : Set S) (ω : Ω) : WithTop ι :=
  sInf ((fun t : ι ↦ (t : WithTop ι)) '' {t | 0 < t ∧ X t ω ∈ B})

/-- [kallenberg2021], Theorem 9.7: the first entry time `inf {t ≥ 0 ; (t, ω) ∈ A}`, equal to `⊤`
when the set is empty. -/
noncomputable def debut (A : Set (ℝ≥0 × Ω)) (ω : Ω) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | (t, ω) ∈ A})

/-- [kallenberg2021], before Theorem 9.7: a filtration is complete if the ambient σ-field is
complete and each `𝓕 t` contains all null sets. -/
structure Filtration.IsCompleteFor [Preorder ι] (𝓕 : Filtration ι m) (P : Measure Ω) : Prop where
  isComplete : P.IsComplete
  measurableSet_of_null : ∀ t A, P A = 0 → MeasurableSet[𝓕 t] A

/-- [kallenberg2021], before Lemma 9.8: the completed filtration, on the completed space, generated
by `𝓕 t` and the null sets. -/
noncomputable def Filtration.completed [Preorder ι] (𝓕 : Filtration ι m) (P : Measure Ω) :
    Filtration ι (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) where
  seq t := P.completionWithin (𝓕 t) (𝓕.le t)
  mono' s t hst A hA := by
    obtain ⟨B, hB, h⟩ := hA
    exact ⟨B, 𝓕.mono hst _ hB, h⟩
  le' t A hA := by
    obtain ⟨B, hB, h⟩ := hA
    exact ⟨B, 𝓕.le t _ hB, h⟩

/-- [kallenberg2021], Lemma 9.8: the usual augmentation, the completion of `𝓕⁺`. -/
noncomputable def Filtration.augmentation (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) :=
  𝓕.rightCont.completed P

/-- [kallenberg2021], before Lemma 9.18: the count of `[a, b]`-crossings of `f` before or at `t`,
the supremum of the `n` for which there are times `s₁ < t₁ < s₂ < t₂ < ⋯ < sₙ < tₙ ≤ t` with
`f (s k) ≤ a` and `b ≤ f (t k)`. -/
noncomputable def upcrossingsUpTo [Preorder ι] (a b : ℝ) (f : ι → ℝ) (t : ι) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ u v : Fin n → ι, (∀ k, u k < v k) ∧ (∀ j k, j < k → v j < u k) ∧
    (∀ k, v k ≤ t) ∧ (∀ k, f (u k) ≤ a) ∧ ∀ k, b ≤ f (v k)), (n : ℕ∞)

/-- [kallenberg2021], before Theorem 9.28: `Y` is a version of `X` if `X t = Y t` almost surely for
each fixed `t`. -/
def IsVersion {S : Type*} (P : Measure Ω) (X Y : ι → Ω → S) : Prop :=
  ∀ t, X t =ᵐ[P] Y t

/-- [kallenberg2021], start of Chapter 9: an optional time is bounded if `τ ≤ u` almost surely for
some `u` in the index set. -/
def IsAEBoundedTime [Preorder ι] (P : Measure Ω) (τ : Ω → WithTop ι) : Prop :=
  ∃ u : ι, ∀ᵐ ω ∂P, τ ω ≤ u

/-- [kallenberg2021], Proposition 9.9 and Corollary 9.13: the time-changed filtration
`𝓖 s = 𝓕_{τ s}` of a family `τ` of optional times that is non-decreasing in `s` for every `ω`. -/
def Filtration.timeChange {κ : Type*} [Preorder ι] [Preorder κ] (𝓕 : Filtration ι m)
    (τ : κ → Ω → WithTop ι)
    (hτ : ∀ s, IsStoppingTime 𝓕 (τ s)) (hmono : ∀ ω, Monotone fun s ↦ τ s ω) : Filtration κ m where
  seq s := (hτ s).ambientSpace
  mono' s u hsu A hA := by
    refine ⟨hA.1, fun t ↦ ?_⟩
    have h : A ∩ {ω | τ u ω ≤ t} = A ∩ {ω | τ s ω ≤ t} ∩ {ω | τ u ω ≤ t} := by
      ext ω
      exact ⟨fun hω ↦ ⟨⟨hω.1, (hmono ω hsu).trans hω.2⟩, hω.2⟩, fun hω ↦ ⟨hω.1.1, hω.2⟩⟩
    rw [h]
    exact (hA.2 t).inter (hτ u t)
  le' _ _ hA := hA.1

/-- [kallenberg2021], Proposition 9.9: the value `X_τ`, in `[0, ∞]`, of a non-decreasing process at
a random time. Where `τ = ⊤` it is the limit `sup_t X t` of the path, finite or not. -/
noncomputable def valueOrSup (X : ℝ≥0 → Ω → ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  WithTop.recTopCoe (C := fun _ ↦ WithTop ℝ≥0) (⨆ t : ℝ≥0, (X t ω : WithTop ℝ≥0))
    (fun t ↦ (X t ω : WithTop ℝ≥0)) (τ ω)

/-- [kallenberg2021], Theorem 9.30: the variable `X_τ` for a time `τ` that may be infinite, with the
terminal variable `ξ` as value at infinity: `X (τ ω) ω` if `τ ω < ⊤`, and `ξ ω` if `τ ω = ⊤`.
Mathlib's `stoppedValue` has an arbitrary value at `⊤`. -/
def stoppedValueWithTop {Ω ι β : Type*} (X : ι → Ω → β) (ξ : Ω → β) (τ : Ω → WithTop ι) (ω : Ω) :
    β :=
  ((τ ω).map fun t ↦ X t ω).untopD (ξ ω)

end MeasureTheory

namespace Kallenberg

/-! ### 9.9: random time change -/

section TimeChange

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {X : ℝ≥0 → Ω → ℝ≥0}

/-- [kallenberg2021], Proposition 9.9 (i), first part: the times `τ_s = inf {t > 0 ; X t > s}` are
optional. -/
theorem isStoppingTime_hittingPos_Ioi (hX : Adapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) (s : ℝ≥0) :
    IsStoppingTime 𝓕 (hittingPos X (Set.Ioi s)) := by
  have hlt (t : ℝ≥0) : MeasurableSet[𝓕 t] {ω | hittingPos X (Set.Ioi s) ω < t} := by
    have h : {ω | hittingPos X (Set.Ioi s) ω < t} =
        ⋃ q : {q : ℚ // 0 < Real.toNNReal q ∧ Real.toNNReal q < t},
          {ω | s < X (Real.toNNReal q.1) ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨_, ⟨r, ⟨hr0, hr⟩, rfl⟩, hrt⟩ := sInf_lt_iff.1 h
        have hrt' : r < t := WithTop.coe_lt_coe.1 hrt
        have h1 : ∀ᶠ v in 𝓝[>] r, s < X v ω := (hrc ω r).eventually (lt_mem_nhds hr)
        obtain ⟨w, hw, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hrt').1 h1
        obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn r (min w t)).1 (lt_min hw hrt')
        exact ⟨⟨q, hr0.trans hq1, hq2.trans_le (min_le_right _ _)⟩,
          hsub ⟨hq1, hq2.trans_le (min_le_left _ _)⟩⟩
      · rintro ⟨⟨q, hq0, hqt⟩, hq⟩
        exact lt_of_le_of_lt (sInf_le ⟨_, ⟨hq0, hq⟩, rfl⟩) (WithTop.coe_lt_coe.2 hqt)
    rw [h]
    exact MeasurableSet.iUnion fun q ↦ 𝓕.mono q.2.2.le _ (hX _ measurableSet_Ioi)
  intro t
  rw [← Filtration.IsRightContinuous.eq (𝓕 := 𝓕), Filtration.rightCont_eq]
  simp only [MeasurableSpace.measurableSet_iInf]
  intro j hj
  have h : {ω | hittingPos X (Set.Ioi s) ω ≤ t} =
      ⋂ q : {q : ℚ // t < Real.toNNReal q ∧ Real.toNNReal q < j},
        {ω | hittingPos X (Set.Ioi s) ω < (Real.toNNReal q.1 : ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h q ↦ h.trans_lt (WithTop.coe_lt_coe.2 q.2.1), fun h ↦ ?_⟩
    by_contra hc
    rw [not_le] at hc
    obtain ⟨u, hu1, hu2⟩ : ∃ u : ℝ≥0, t < u ∧ (u : WithTop ℝ≥0) ≤ hittingPos X (Set.Ioi s) ω := by
      cases hτ : hittingPos X (Set.Ioi s) ω with
      | top => exact ⟨t + 1, lt_add_one t, le_top⟩
      | coe v => exact ⟨v, WithTop.coe_lt_coe.1 (hτ ▸ hc), le_rfl⟩
    obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn t (min u j)).1 (lt_min hu1 hj)
    exact absurd (h ⟨q, hq1, hq2.trans_le (min_le_right _ _)⟩)
      (not_lt.2 ((WithTop.coe_le_coe.2 (hq2.trans_le (min_le_left _ _)).le).trans hu2))
  rw [h]
  exact MeasurableSet.iInter fun q ↦ 𝓕.mono q.2.2.le _ (hlt _)

/-- [kallenberg2021], Proposition 9.9: the times `τ_s` are non-decreasing in `s`. -/
theorem monotone_hittingPos_Ioi (X : ℝ≥0 → Ω → ℝ≥0) (ω : Ω) :
    Monotone fun s : ℝ≥0 ↦ hittingPos X (Set.Ioi s) ω :=
  fun _ _ hsu ↦ sInf_le_sInf (Set.image_mono fun _ ht ↦ ⟨ht.1, lt_of_le_of_lt hsu ht.2⟩)

/-- [kallenberg2021], Proposition 9.9: the filtration `𝓖 s = 𝓕_{τ_s}`. -/
noncomputable def inverseFiltration (hX : Adapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) : Filtration ℝ≥0 m :=
  𝓕.timeChange (fun s ↦ hittingPos X (Set.Ioi s)) (isStoppingTime_hittingPos_Ioi hX hrc)
    (monotone_hittingPos_Ioi X)

end TimeChange

end Kallenberg

