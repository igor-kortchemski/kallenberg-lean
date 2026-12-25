/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Basic.Denumerable
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Kallenberg.Measure.Localized
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Kallenberg.Measure.Definitions
public import Kallenberg.Measure.Supplements
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Affine.Isometry

/-! # Auxiliary results for `Kallenberg.Measure.LocallyFinite` -/

set_option linter.style.longFile 2000

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory

namespace Kallenberg.Internal.Measure

/-- The initial segment `{k | k < c}` of `ℕ`, for `c : ℕ∞`, has extended cardinality `c`. -/
theorem encard_setOf_coe_lt (c : ℕ∞) : {k : ℕ | (k : ℕ∞) < c}.encard = c := by
  induction c using ENat.recTopCoe with
  | top =>
    simp only [ENat.natCast_lt_top, Set.ofPred_true, Set.encard_univ,
      ENat.card_eq_top_of_infinite]
  | coe n =>
    have : {k : ℕ | (k : ℕ∞) < n} = (Finset.range n : Set ℕ) := by
      ext k
      simp
    rw [this, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- A countable set is enumerated, without repetition, by an initial segment of `ℕ`; the
positions take the left value `Sum.inl ()` outside that segment. -/
theorem exists_enum_of_countable {X : Type*} {A : Set X} (hA : A.Countable) :
    ∃ (c : ℕ∞) (p : ℕ → Unit ⊕ X), (∀ k, (∃ s, p k = Sum.inr s) ↔ (k : ℕ∞) < c) ∧
      Set.InjOn p {k | (k : ℕ∞) < c} ∧ ∀ s, s ∈ A ↔ ∃ k, p k = Sum.inr s := by
  classical
  by_cases hfin : A.Finite
  · have : Finite A := hfin.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
    refine ⟨n, fun k ↦ if h : k < n then Sum.inr (e.symm ⟨k, h⟩).1
      else Sum.inl (), ?_, ?_, ?_⟩
    · intro k
      rw [Nat.cast_lt]
      by_cases h : k < n
      · simp only [h, dite_true, Sum.inr.injEq, exists_eq']
      · simp only [h, dite_false, reduceCtorEq, exists_false]
    · intro i hi j hj hij
      have hi' : i < n := by exact_mod_cast hi
      have hj' : j < n := by exact_mod_cast hj
      simp only [hi', hj', dite_true, Sum.inr.injEq] at hij
      have := e.symm.injective (Subtype.ext hij)
      exact congrArg Fin.val this
    · intro s
      constructor
      · intro hs
        refine ⟨e ⟨s, hs⟩, ?_⟩
        simp only [(e ⟨s, hs⟩).isLt, dite_true, Fin.eta, Equiv.symm_apply_apply]
      · rintro ⟨k, hk⟩
        by_cases h : k < n
        · simp only [h, dite_true, Sum.inr.injEq] at hk
          rw [← hk]
          exact (e.symm ⟨k, h⟩).2
        · simp only [h, dite_false, reduceCtorEq] at hk
  · have : Countable A := hA.to_subtype
    have : Infinite A := Set.infinite_coe_iff.mpr hfin
    obtain ⟨e⟩ : Nonempty (ℕ ≃ A) := nonempty_equiv_of_countable
    refine ⟨⊤, fun k ↦ Sum.inr (e k).1, ?_, ?_, ?_⟩
    · intro k
      simp
    · intro i _ j _ hij
      simp only [Sum.inr.injEq] at hij
      exact e.injective (Subtype.ext hij)
    · intro s
      constructor
      · intro hs
        exact ⟨e.symm ⟨s, hs⟩, by simp⟩
      · rintro ⟨k, hk⟩
        simp only [Sum.inr.injEq] at hk
        rw [← hk]
        exact (e k).2

/-- Two enumerations of the same set by initial segments of `ℕ` (as in
`exists_enum_of_countable`) have the same length and differ by a permutation of `ℕ`. -/
theorem exists_perm_of_enum {X : Type*} {c₁ c₂ : ℕ∞} {p₁ p₂ : ℕ → Unit ⊕ X}
    (hact₁ : ∀ k, (∃ s, p₁ k = Sum.inr s) ↔ (k : ℕ∞) < c₁)
    (hact₂ : ∀ k, (∃ s, p₂ k = Sum.inr s) ↔ (k : ℕ∞) < c₂)
    (hinj₁ : Set.InjOn p₁ {k | (k : ℕ∞) < c₁}) (hinj₂ : Set.InjOn p₂ {k | (k : ℕ∞) < c₂})
    (himg : ∀ s, (∃ k, p₁ k = Sum.inr s) ↔ ∃ k, p₂ k = Sum.inr s) :
    c₁ = c₂ ∧ ∃ e : ℕ ≃ ℕ, ∀ k, p₁ k = p₂ (e k) := by
  classical
  have himage : p₁ '' {k | (k : ℕ∞) < c₁} = p₂ '' {k | (k : ℕ∞) < c₂} := by
    ext x
    rcases x with u | s
    · constructor
      · rintro ⟨k, hk, hkx⟩
        obtain ⟨s, hs⟩ := (hact₁ k).2 hk
        rw [hs] at hkx
        cases hkx
      · rintro ⟨k, hk, hkx⟩
        obtain ⟨s, hs⟩ := (hact₂ k).2 hk
        rw [hs] at hkx
        cases hkx
    · constructor
      · rintro ⟨k, -, hk⟩
        obtain ⟨j, hj⟩ := (himg s).1 ⟨k, hk⟩
        exact ⟨j, (hact₂ j).1 ⟨s, hj⟩, hj⟩
      · rintro ⟨k, -, hk⟩
        obtain ⟨j, hj⟩ := (himg s).2 ⟨k, hk⟩
        exact ⟨j, (hact₁ j).1 ⟨s, hj⟩, hj⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : {k : ℕ | (k : ℕ∞) < c₁} ≃ {k : ℕ | (k : ℕ∞) < c₂},
      ∀ k, p₂ (σ k) = p₁ k := by
    let e₁ := hinj₁.bijOn_image.equiv p₁
    let e₂ := hinj₂.bijOn_image.equiv p₂
    let e₃ : p₁ '' {k | (k : ℕ∞) < c₁} ≃ p₂ '' {k | (k : ℕ∞) < c₂} :=
      Equiv.subtypeEquivRight (fun x ↦ by rw [himage])
    refine ⟨e₁.trans (e₃.trans e₂.symm), fun k ↦ ?_⟩
    exact congrArg Subtype.val (e₂.apply_symm_apply (e₃ (e₁ k)))
  have hc : c₁ = c₂ := by
    have := Set.encard_congr σ
    rwa [encard_setOf_coe_lt, encard_setOf_coe_lt] at this
  refine ⟨hc, ?_⟩
  subst hc
  refine ⟨Equiv.Perm.subtypeCongr σ (Equiv.refl _), fun k ↦ ?_⟩
  by_cases hk : k ∈ {k : ℕ | (k : ℕ∞) < c₁}
  · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hk]
    exact (hσ ⟨k, hk⟩).symm
  · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hk, Equiv.refl_apply]
    have h1 : ∀ s, p₁ k ≠ Sum.inr s := fun s hs ↦ hk ((hact₁ k).1 ⟨s, hs⟩)
    have h2 : ∀ s, p₂ k ≠ Sum.inr s := fun s hs ↦ hk ((hact₂ k).1 ⟨s, hs⟩)
    rcases hp₁ : p₁ k with ⟨⟩ | s
    · rcases hp₂ : p₂ k with ⟨⟩ | s
      · rfl
      · exact absurd hp₂ (h2 s)
    · exact absurd hp₁ (h1 s)

/-- Injectivity of an optional enumeration on its active segment, as injectivity on the points
it reaches. -/
theorem inr_inj_of_injOn {X : Type*} {c : ℕ∞} {p : ℕ → Unit ⊕ X}
    (hact : ∀ k, (∃ s, p k = Sum.inr s) ↔ (k : ℕ∞) < c)
    (hinj : Set.InjOn p {k | (k : ℕ∞) < c}) :
    ∀ i j x, p i = Sum.inr x → p j = Sum.inr x → i = j :=
  fun i j x hi hj ↦ hinj ((hact i).1 ⟨x, hi⟩) ((hact j).1 ⟨x, hj⟩) (hi.trans hj.symm)

variable {X : Type*} [MeasurableSpace X]

/-- A weighted sum of Dirac measures at optional points vanishes on a measurable set avoiding
all the points. -/
theorem sum_elim_dirac_apply_eq_zero (m : ℕ → ℝ≥0) (p : ℕ → Unit ⊕ X) {A : Set X}
    (hA : MeasurableSet A) (h : ∀ i x, p i = Sum.inr x → x ∉ A) :
    (Measure.sum fun k ↦ Sum.elim (fun _ : Unit ↦ (0 : Measure X))
      (fun s : X ↦ (m k : ℝ≥0∞) • Measure.dirac s) (p k)) A = 0 := by
  rw [Measure.sum_apply _ hA]
  refine ENNReal.tsum_eq_zero.mpr fun i ↦ ?_
  rcases hp : p i with u | x
  · simp
  · simp [Measure.dirac_apply' _ hA, h i x hp]

/-- A weighted sum of Dirac measures at injectively enumerated optional points gives to each
point its weight. -/
theorem sum_elim_dirac_apply_singleton [MeasurableSingletonClass X] (m : ℕ → ℝ≥0)
    (p : ℕ → Unit ⊕ X) (hinj : ∀ i j x, p i = Sum.inr x → p j = Sum.inr x → i = j)
    {k : ℕ} {s : X} (hk : p k = Sum.inr s) :
    (Measure.sum fun k ↦ Sum.elim (fun _ : Unit ↦ (0 : Measure X))
      (fun s : X ↦ (m k : ℝ≥0∞) • Measure.dirac s) (p k)) {s} = m k := by
  rw [Measure.sum_apply _ (measurableSet_singleton s), tsum_eq_single k]
  · simp [hk]
  · intro i hi
    rcases hp : p i with u | x
    · simp
    · have hxs : x ≠ s := by
        rintro rfl
        exact hi (hinj i k x hp hk)
      simp [hxs]

/-- If `μ = d + ∑ₖ mₖ δ_{pₖ}` with `d` diffuse and the points injectively enumerated, then
`μ` gives to each point its weight. -/
theorem apply_singleton_of_eq_inr [MeasurableSingletonClass X] {μ d : Measure X}
    {m : ℕ → ℝ≥0} {p : ℕ → Unit ⊕ X} (hd : ∀ s, d {s} = 0)
    (hμ : μ = d + Measure.sum fun k ↦ Sum.elim (fun _ : Unit ↦ (0 : Measure X))
      (fun s : X ↦ (m k : ℝ≥0∞) • Measure.dirac s) (p k))
    (hinj : ∀ i j x, p i = Sum.inr x → p j = Sum.inr x → i = j)
    {k : ℕ} {s : X} (hk : p k = Sum.inr s) : μ {s} = m k := by
  rw [hμ, Measure.add_apply, hd, zero_add, sum_elim_dirac_apply_singleton m p hinj hk]

/-- If `μ = d + ∑ₖ mₖ δ_{pₖ}` with `d` diffuse and positive weights, the atoms of `μ` are
exactly the enumerated points. -/
theorem apply_singleton_pos_iff [MeasurableSingletonClass X] {μ d : Measure X}
    {m : ℕ → ℝ≥0} {p : ℕ → Unit ⊕ X} (hd : ∀ s, d {s} = 0)
    (hμ : μ = d + Measure.sum fun k ↦ Sum.elim (fun _ : Unit ↦ (0 : Measure X))
      (fun s : X ↦ (m k : ℝ≥0∞) • Measure.dirac s) (p k))
    (hinj : ∀ i j x, p i = Sum.inr x → p j = Sum.inr x → i = j)
    (hpos : ∀ k s, p k = Sum.inr s → 0 < m k) (s : X) :
    0 < μ {s} ↔ ∃ k, p k = Sum.inr s := by
  constructor
  · intro h
    by_contra hne
    simp only [not_exists] at hne
    rw [hμ, Measure.add_apply, hd, zero_add, sum_elim_dirac_apply_eq_zero m p
      (measurableSet_singleton s)
      (fun i x hx hxs ↦ hne i (by rw [hx, Set.mem_singleton_iff.mp hxs]))] at h
    exact lt_irrefl _ h
  · rintro ⟨k, hk⟩
    rw [apply_singleton_of_eq_inr hd hμ hinj hk]
    exact ENNReal.coe_pos.mpr (hpos k s hk)

/-- A set of finite measure contains only finitely many points of mass at least one. -/
theorem finite_inter_of_one_le [MeasurableSingletonClass X] (μ : Measure X) {B A : Set X}
    (hB : μ B ≠ ∞) (hA : ∀ s ∈ A, 1 ≤ μ {s}) : (B ∩ A).Finite := by
  by_contra hinf
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hB
  obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have : (N : ℝ≥0∞) ≤ μ B := calc
    (N : ℝ≥0∞) = ∑ _x ∈ t, (1 : ℝ≥0∞) := by simp [htc]
    _ ≤ ∑ x ∈ t, μ {x} := Finset.sum_le_sum fun x hx ↦ hA x (ht (Finset.mem_coe.2 hx)).2
    _ = μ t := sum_measure_singleton
    _ ≤ μ B := measure_mono fun x hx ↦ (ht hx).1
  exact absurd hN (not_lt.mpr this)

/-- On a countably separated space, a measure with null singletons that is finite and
`ℕ`-valued on the measurable subsets of `B` vanishes on `B` (bisection along a separating
sequence; the nested sets keep mass at least one and shrink to a subsingleton). -/
theorem measure_eq_zero_of_natValued [MeasurableSpace.CountablySeparated X] (ν : Measure X)
    (hν : ∀ s, ν {s} = 0) {B : Set X} (hB : MeasurableSet B) (hfin : ν B ≠ ∞)
    (hnat : ∀ C, MeasurableSet C → C ⊆ B → ∃ n : ℕ, ν C = n) : ν B = 0 := by
  classical
  by_contra hne
  obtain ⟨T, hTm, hsep⟩ := exists_seq_separating X MeasurableSet.empty Set.univ
  have hone : ∀ C, MeasurableSet C → C ⊆ B → ν C ≠ 0 → 1 ≤ ν C := by
    intro C hC hCB h0
    obtain ⟨n, hn⟩ := hnat C hC hCB
    rw [hn] at h0 ⊢
    exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (by exact_mod_cast h0))
  let step : Set X → ℕ → Set X := fun D k ↦ if ν (D ∩ T k) ≠ 0 then D ∩ T k else D \ T k
  let Bs : ℕ → Set X := fun k ↦ Nat.rec B (fun k D ↦ step D k) k
  have hBs_succ : ∀ k, Bs (k + 1) = step (Bs k) k := fun k ↦ rfl
  have hprop : ∀ k, MeasurableSet (Bs k) ∧ Bs k ⊆ B ∧ ν (Bs k) ≠ 0 := by
    intro k
    induction k with
    | zero => exact ⟨hB, subset_rfl, hne⟩
    | succ k ih =>
      obtain ⟨hm, hsub, hpos⟩ := ih
      rw [hBs_succ]
      simp only [step]
      split_ifs with h
      · exact ⟨hm.inter (hTm k), Set.inter_subset_left.trans hsub, h⟩
      · refine ⟨hm.diff (hTm k), Set.sdiff_subset.trans hsub, ?_⟩
        intro h0
        have := measure_inter_add_sdiff (μ := ν) (Bs k) (hTm k)
        rw [not_not.mp h, h0, add_zero] at this
        exact hpos this.symm
  have hanti : Antitone Bs := antitone_nat_of_succ_le fun k ↦ by
    rw [hBs_succ]
    simp only [step]
    split_ifs
    · exact Set.inter_subset_left
    · exact Set.sdiff_subset
  have hmeas : ν (⋂ k, Bs k) = ⨅ k, ν (Bs k) :=
    hanti.measure_iInter (fun k ↦ (hprop k).1.nullMeasurableSet) ⟨0, hfin⟩
  have hge : 1 ≤ ν (⋂ k, Bs k) := by
    rw [hmeas]
    exact le_iInf fun k ↦ hone _ (hprop k).1 (hprop k).2.1 (hprop k).2.2
  have hsub : (⋂ k, Bs k).Subsingleton := by
    intro x hx y hy
    rw [Set.mem_iInter] at hx hy
    refine hsep x (Set.mem_univ _) y (Set.mem_univ _) fun k ↦ ?_
    have hx' := hx (k + 1)
    have hy' := hy (k + 1)
    rw [hBs_succ] at hx' hy'
    simp only [step] at hx' hy'
    split_ifs at hx' hy'
    · exact ⟨fun _ ↦ hy'.2, fun _ ↦ hx'.2⟩
    · exact ⟨fun h ↦ absurd h hx'.2, fun h ↦ absurd h hy'.2⟩
  have h0 : ν (⋂ k, Bs k) = 0 := by
    rcases hsub.eq_empty_or_singleton with h | ⟨x, h⟩
    · rw [h, measure_empty]
    · rw [h, hν]
  rw [h0] at hge
  exact absurd hge (by norm_num)

/-- A finite set whose points all have `ℕ`-valued mass has `ℕ`-valued mass. -/
theorem exists_nat_measure_finset [MeasurableSingletonClass X] (μ : Measure X) (F : Finset X)
    (h : ∀ x ∈ F, ∃ n : ℕ, μ {x} = n) : ∃ n : ℕ, μ (F : Set X) = n := by
  rw [← sum_measure_singleton]
  refine Finset.sum_induction (fun x ↦ μ {x}) (fun a : ℝ≥0∞ ↦ ∃ n : ℕ, a = (n : ℝ≥0∞)) ?_
    ⟨0, by simp⟩ h
  rintro a b ⟨m, rfl⟩ ⟨n, rfl⟩
  exact ⟨m + n, by push_cast; rfl⟩

/-- Two measures carried by a countable set and agreeing on its points are equal. -/
theorem measure_ext_of_countable [MeasurableSingletonClass X] {μ ν : Measure X} {A : Set X}
    (hA : A.Countable) (hμ : μ Aᶜ = 0) (hν : ν Aᶜ = 0) (h : ∀ s ∈ A, μ {s} = ν {s}) :
    μ = ν := by
  have key : ∀ ρ : Measure X, ρ Aᶜ = 0 → ∀ B, MeasurableSet B →
      ρ B = ∑' b : ↥(B ∩ A), ρ {(b : X)} := by
    intro ρ hρ B _
    have h1 : ρ B = ρ (B ∩ A) := by
      have h0 : ρ (B \ A) = 0 := measure_mono_null (fun x hx ↦ hx.2) hρ
      have := measure_inter_add_sdiff (μ := ρ) B hA.measurableSet
      rw [h0, add_zero] at this
      exact this.symm
    rw [h1]
    have := tsum_measure_preimage_singleton (μ := ρ)
      (hA.mono (Set.inter_subset_right : B ∩ A ⊆ A))
      (f := id) (fun y _ ↦ measurableSet_singleton y)
    simpa using this.symm
  ext B hB
  rw [key μ hμ B hB, key ν hν B hB]
  exact tsum_congr fun b ↦ h b b.2.2

/-- The counting measure of the atoms of `μ` in `B` is the integral of `1 / μ {x}` over them,
when these atoms form a countable set of finite masses. -/
theorem count_inter_eq_lintegral [MeasurableSingletonClass X] (μ : Measure X) {B : Set X}
    (hA : (B ∩ {x | μ {x} ≠ 0}).Countable) (hfin : ∀ x, μ {x} ≠ ∞) :
    Measure.count (B ∩ {x | μ {x} ≠ 0}) =
      ∫⁻ x, (B ∩ {x | μ {x} ≠ 0}).indicator (fun x ↦ (μ {x})⁻¹) x ∂μ := by
  have h1 : Measure.count (B ∩ {x | μ {x} ≠ 0}) =
      ∑' _x : ↥(B ∩ {x | μ {x} ≠ 0}), (1 : ℝ≥0∞) := by
    rw [← setLIntegral_one, lintegral_countable _ hA]
    simp
  rw [h1, lintegral_indicator hA.measurableSet, lintegral_countable _ hA]
  exact tsum_congr fun x ↦ (ENNReal.inv_mul_cancel x.2.2 (hfin x)).symm

/-- A measure that is finite on `B`, has no diffuse mass in `B` and only `ℕ`-valued atoms
there (up to a null set) takes an `ℕ` value on `B`. -/
theorem exists_nat_of_null [MeasurableSingletonClass X] (μ : Measure X) {B : Set X}
    (hfin : μ B ≠ ∞) (hdiff : μ (B ∩ {x | μ {x} ∈ ({0} : Set ℝ≥0∞)}) = 0)
    (hnat : μ (B ∩ {x | μ {x} ∈ (Set.range ((↑) : ℕ → ℝ≥0∞))ᶜ}) = 0) :
    ∃ n : ℕ, μ B = n := by
  have hatom : ∀ x ∈ B, μ {x} ≠ 0 → ∃ n : ℕ, μ {x} = n := by
    intro x hxB hx0
    by_contra hne
    have hmem : x ∈ B ∩ {x | μ {x} ∈ (Set.range ((↑) : ℕ → ℝ≥0∞))ᶜ} :=
      ⟨hxB, fun h ↦ hne ((Set.mem_range.1 h).imp fun n hn ↦ hn.symm)⟩
    exact hx0 (measure_mono_null (Set.singleton_subset_iff.mpr hmem) hnat)
  have hF : (B ∩ (B ∩ {x | μ {x} ≠ 0})).Finite := finite_inter_of_one_le μ hfin (fun x hx ↦ by
    obtain ⟨n, hn⟩ := hatom x hx.1 hx.2
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hx.2 (by simpa using hn)
    rw [hn]
    exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0))
  obtain ⟨F, hF'⟩ : ∃ F : Finset X, ∀ x, x ∈ F ↔ x ∈ B ∩ (B ∩ {x | μ {x} ≠ 0}) :=
    ⟨hF.toFinset, fun x ↦ hF.mem_toFinset⟩
  have hFB : (F : Set X) ⊆ B := fun x hx ↦ ((hF' x).1 (Finset.mem_coe.1 hx)).1
  have hsub : B \ (F : Set X) ⊆ B ∩ {x | μ {x} ∈ ({0} : Set ℝ≥0∞)} := fun x hx ↦
    ⟨hx.1, not_not.mp fun h ↦ hx.2 (Finset.mem_coe.2 ((hF' x).2 ⟨hx.1, hx.1, h⟩))⟩
  have h0 : μ (B \ F) = 0 := measure_mono_null hsub hdiff
  have := measure_inter_add_sdiff (μ := μ) B (Finset.finite_toSet F).measurableSet
  rw [h0, add_zero, Set.inter_eq_right.mpr hFB] at this
  rw [← this]
  exact exists_nat_measure_finset μ F fun x hx ↦ hatom x (hFB hx) ((hF' x).1 hx).2.2

/-- Two pairs of mutually singular finite measures with the same signed difference coincide
(uniqueness of the Jordan decomposition). -/
theorem jordan_unique_of_finite {μ₁ μ₂ ρ₁ ρ₂ : Measure X} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (hμ : μ₁ ⟂ₘ μ₂)
    (hρ : ρ₁ ⟂ₘ ρ₂)
    (h : ∀ A, MeasurableSet A → (μ₁ A).toReal - (μ₂ A).toReal = (ρ₁ A).toReal - (ρ₂ A).toReal) :
    μ₁ = ρ₁ ∧ μ₂ = ρ₂ := by
  have : ({ posPart := μ₁, negPart := μ₂, mutuallySingular := hμ } : JordanDecomposition X) =
      { posPart := ρ₁, negPart := ρ₂, mutuallySingular := hρ } := by
    apply JordanDecomposition.toSignedMeasure_injective
    ext A hA
    simp only [JordanDecomposition.toSignedMeasure, _root_.sub_apply,
      Measure.toSignedMeasure_apply_measurable hA]
    exact h A hA
  exact ⟨congrArg JordanDecomposition.posPart this, congrArg JordanDecomposition.negPart this⟩

/-- The Jordan parts of a signed measure, restricted to a measurable set `D`: two mutually
singular finite measures carried by `D` whose difference is the signed measure on `D`. -/
theorem exists_jordan_restrict (s : SignedMeasure X) {D : Set X} (hD : MeasurableSet D) :
    ∃ P N : Measure X, IsFiniteMeasure P ∧ IsFiniteMeasure N ∧ P ⟂ₘ N ∧ P Dᶜ = 0 ∧
      N Dᶜ = 0 ∧ ∀ A, MeasurableSet A → s (A ∩ D) = (P A).toReal - (N A).toReal := by
  refine ⟨s.toJordanDecomposition.posPart.restrict D, s.toJordanDecomposition.negPart.restrict D,
    inferInstance, inferInstance, s.toJordanDecomposition.mutuallySingular.mono
      Measure.restrict_le_self Measure.restrict_le_self, ?_, ?_, fun A hA ↦ ?_⟩
  · rw [Measure.restrict_apply hD.compl, Set.compl_inter_self, measure_empty]
  · rw [Measure.restrict_apply hD.compl, Set.compl_inter_self, measure_empty]
  · conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition s]
    rw [JordanDecomposition.toSignedMeasure, _root_.sub_apply,
      Measure.toSignedMeasure_apply_measurable (hA.inter hD),
      Measure.toSignedMeasure_apply_measurable (hA.inter hD), Measure.restrict_apply hA,
      Measure.restrict_apply hA]
    rfl

end Kallenberg.Internal.Measure

namespace Kallenberg.Internal.Measure

variable {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- The `n`-th shell of the chosen exhaustion is disjoint from the earlier exhaustion sets. -/
theorem disjointed_seq_inter_eq_empty {m n : ℕ} (hmn : m < n) :
    disjointed (LocalizedSpace.seq S) n ∩ LocalizedSpace.seq S m = ∅ := by
  refine Set.subset_empty_iff.mp fun x hx ↦ ?_
  have h := hx.1
  rw [disjointed_eq_inter_compl] at h
  exact (Set.mem_iInter₂.1 h.2 m hmn) hx.2

/-- Existence part of the Jordan decomposition of a locally finite signed measure on a
localized space ([kallenberg2021], Theorem 2.8): Jordan parts on the shells of the exhaustion,
summed. -/
theorem exists_jordan_pair (ν : BoundedlyFiniteSignedMeasure S) :
    ∃ μ₁ μ₂ : Measure S, μ₁.IsBoundedlyFinite ∧ μ₂.IsBoundedlyFinite ∧ μ₁ ⟂ₘ μ₂ ∧
      ∀ B, MeasurableSet B → Bornology.IsBounded B → ν B = (μ₁ B).toReal - (μ₂ B).toReal := by
  classical
  have hDm : ∀ n, MeasurableSet (disjointed (LocalizedSpace.seq S) n) :=
    MeasurableSet.disjointed LocalizedSpace.measurableSet_seq
  have hDb : ∀ n, Bornology.IsBounded (disjointed (LocalizedSpace.seq S) n) := fun n ↦
    (LocalizedSpace.isBounded_seq n).subset (disjointed_subset _ n)
  choose P N hPf hNf hPN hPc hNc hv using fun n ↦ exists_jordan_restrict
    (ν.restrictBounded _ (hDm n) (hDb n)) (hDm n)
  have hv' : ∀ n A, MeasurableSet A →
      ν (A ∩ disjointed (LocalizedSpace.seq S) n) = (P n A).toReal - (N n A).toReal := by
    intro n A hA
    rw [← hv n A hA, BoundedlyFiniteSignedMeasure.restrictBounded_apply _ _ _ (hA.inter (hDm n)),
      Set.inter_assoc, Set.inter_self]
  have hvan : ∀ m A, A ⊆ LocalizedSpace.seq S m → ∀ n, m < n → P n A = 0 ∧ N n A = 0 := by
    intro m A hA n hmn
    have hsub : A ⊆ (disjointed (LocalizedSpace.seq S) n)ᶜ := fun x hx hxD ↦ by
      have : x ∈ disjointed (LocalizedSpace.seq S) n ∩ LocalizedSpace.seq S m := ⟨hxD, hA hx⟩
      rw [disjointed_seq_inter_eq_empty hmn] at this
      exact this
    exact ⟨measure_mono_null hsub (hPc n), measure_mono_null hsub (hNc n)⟩
  have hnot : ∀ m n, n ∉ Finset.range (m + 1) → m < n := fun m n hn ↦ by
    simp only [Finset.mem_range, not_lt] at hn
    omega
  have hsumP : ∀ m A, MeasurableSet A → A ⊆ LocalizedSpace.seq S m →
      Measure.sum P A = ∑ n ∈ Finset.range (m + 1), P n A := fun m A hA hAm ↦ by
    rw [Measure.sum_apply _ hA]
    exact tsum_eq_sum fun n hn ↦ (hvan m A hAm n (hnot m n hn)).1
  have hsumN : ∀ m A, MeasurableSet A → A ⊆ LocalizedSpace.seq S m →
      Measure.sum N A = ∑ n ∈ Finset.range (m + 1), N n A := fun m A hA hAm ↦ by
    rw [Measure.sum_apply _ hA]
    exact tsum_eq_sum fun n hn ↦ (hvan m A hAm n (hnot m n hn)).2
  have hPfin : ∀ n A, P n A ≠ ∞ := fun n A ↦ by
    have :=hPf n
    exact measure_ne_top _ _
  have hNfin : ∀ n A, N n A ≠ ∞ := fun n A ↦ by
    have :=hNf n
    exact measure_ne_top _ _
  refine ⟨Measure.sum P, Measure.sum N, ?_, ?_, ?_, ?_⟩
  · rw [Measure.isBoundedlyFinite_iff_seq]
    intro m
    rw [hsumP m _ (LocalizedSpace.measurableSet_seq m) subset_rfl]
    exact lt_top_iff_ne_top.2 (ENNReal.sum_ne_top.2 fun n _ ↦ hPfin n _)
  · rw [Measure.isBoundedlyFinite_iff_seq]
    intro m
    rw [hsumN m _ (LocalizedSpace.measurableSet_seq m) subset_rfl]
    exact lt_top_iff_ne_top.2 (ENNReal.sum_ne_top.2 fun n _ ↦ hNfin n _)
  · refine Measure.MutuallySingular.sum_left.2 fun n ↦
      Measure.MutuallySingular.sum_right.2 fun k ↦ ?_
    by_cases hnk : n = k
    · subst hnk
      exact hPN n
    · refine ⟨(disjointed (LocalizedSpace.seq S) n)ᶜ, (hDm n).compl, hPc n, ?_⟩
      rw [compl_compl]
      exact measure_mono_null (fun x hx hxk ↦
        Set.disjoint_left.1 (disjoint_disjointed _ hnk) hx hxk) (hNc k)
  · intro B hB hb
    obtain ⟨m, hm⟩ := LocalizedSpace.exists_subset_seq hb
    have hU : ⋃ n, B ∩ disjointed (LocalizedSpace.seq S) n = B := by
      rw [← Set.inter_iUnion, iUnion_disjointed, LocalizedSpace.iUnion_seq, Set.inter_univ]
    have hsum := ν.hasSum_iUnion (fun n ↦ B ∩ disjointed (LocalizedSpace.seq S) n)
      (fun n ↦ hB.inter (hDm n))
      ((disjoint_disjointed _).mono fun i j h ↦ h.mono Set.inter_subset_right
        Set.inter_subset_right)
      (by rw [hU]; exact hb)
    rw [hU] at hsum
    have hfin : HasSum (fun n ↦ ν (B ∩ disjointed (LocalizedSpace.seq S) n))
        (∑ n ∈ Finset.range (m + 1), ν (B ∩ disjointed (LocalizedSpace.seq S) n)) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      have : B ∩ disjointed (LocalizedSpace.seq S) n = ∅ := Set.subset_empty_iff.mp
        fun x hx ↦ by
          have hx' : x ∈ disjointed (LocalizedSpace.seq S) n ∩ LocalizedSpace.seq S m :=
            ⟨hx.2, hm hx.1⟩
          rw [disjointed_seq_inter_eq_empty (hnot m n hn)] at hx'
          exact hx'
      rw [this, BoundedlyFiniteSignedMeasure.apply_empty]
    rw [hsum.unique hfin, hsumP m B hB hm, hsumN m B hB hm,
      ENNReal.toReal_sum (fun n _ ↦ hPfin n B), ENNReal.toReal_sum (fun n _ ↦ hNfin n B),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ hv' n B hB

/-- The point mass `μ {x}` is jointly measurable in the locally finite measure `μ` and the
point `x`, when the diagonal is measurable. -/
theorem measurable_apply_singleton [MeasurableEq S] :
    Measurable fun p : BoundedlyFiniteMeasure S × S ↦ p.1.1 {p.2} := by
  have :=BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := S)
  have ht : MeasurableSet {q : (BoundedlyFiniteMeasure S × S) × S | q.1.2 = q.2} :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd) measurableSet_diagonal
  have := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
    (κ := (BoundedlyFiniteMeasure.evalKernel (S := S)).comap Prod.fst measurable_fst) ht
  convert this using 1
  funext p
  change p.1.1 {p.2} = p.1.1 (Prod.mk p ⁻¹' {q | q.1.2 = q.2})
  congr 1
  ext y
  simp [eq_comm]

/-- The mass that a locally finite measure gives to the non-atoms of a measurable set depends
measurably on the measure. -/
theorem measurable_apply_inter_null [MeasurableEq S] {B : Set S} (hB : MeasurableSet B) :
    Measurable fun μ : BoundedlyFiniteMeasure S ↦ μ.1 (B ∩ {x | μ.1 {x} = 0}) := by
  have :=BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := S)
  have hE : MeasurableSet {p : BoundedlyFiniteMeasure S × S | p.2 ∈ B ∧ p.1.1 {p.2} = 0} :=
    (measurable_snd hB).inter (measurable_apply_singleton (measurableSet_singleton 0))
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
    (κ := BoundedlyFiniteMeasure.evalKernel (S := S)) hE

/-- The mass that a locally finite measure gives to the points of a measurable set whose own
mass lies in a measurable set `T` depends measurably on the measure. -/
theorem measurable_apply_inter_preimage [MeasurableEq S] {B : Set S} (hB : MeasurableSet B)
    {T : Set ℝ≥0∞} (hT : MeasurableSet T) :
    Measurable fun μ : BoundedlyFiniteMeasure S ↦ μ.1 (B ∩ {x | μ.1 {x} ∈ T}) := by
  have :=BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := S)
  have hE : MeasurableSet {p : BoundedlyFiniteMeasure S × S | p.2 ∈ B ∧ p.1.1 {p.2} ∈ T} :=
    (measurable_snd hB).inter (measurable_apply_singleton hT)
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
    (κ := BoundedlyFiniteMeasure.evalKernel (S := S)) hE

/-- The integral of `1 / μ {x}` over the atoms of `μ` in a measurable set (the counting measure
of these atoms) depends measurably on `μ`. -/
theorem measurable_lintegral_inv_atoms [MeasurableEq S] {B : Set S} (hB : MeasurableSet B) :
    Measurable fun μ : BoundedlyFiniteMeasure S ↦
      ∫⁻ x, (B ∩ {x | μ.1 {x} ≠ 0}).indicator (fun x ↦ (μ.1 {x})⁻¹) x ∂μ.1 := by
  have :=BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := S)
  have hE : MeasurableSet {p : BoundedlyFiniteMeasure S × S | p.2 ∈ B ∧ p.1.1 {p.2} ≠ 0} :=
    (measurable_snd hB).inter (measurable_apply_singleton (measurableSet_singleton 0)).compl
  have hf : Measurable (Function.uncurry fun (μ : BoundedlyFiniteMeasure S) (x : S) ↦
      (B ∩ {x | μ.1 {x} ≠ 0}).indicator (fun x ↦ (μ.1 {x})⁻¹) x) := by
    have : (Function.uncurry fun (μ : BoundedlyFiniteMeasure S) (x : S) ↦
        (B ∩ {x | μ.1 {x} ≠ 0}).indicator (fun x ↦ (μ.1 {x})⁻¹) x) =
        {p : BoundedlyFiniteMeasure S × S | p.2 ∈ B ∧ p.1.1 {p.2} ≠ 0}.indicator
          (fun p ↦ (p.1.1 {p.2})⁻¹) := by
      funext p
      rfl
    rw [this]
    exact (measurable_apply_singleton (S := S)).inv.indicator hE
  exact hf.lintegral_kernel_prod_right (κ := BoundedlyFiniteMeasure.evalKernel (S := S))

/-- Uniqueness part of the Jordan decomposition of a locally finite signed measure on a
localized space ([kallenberg2021], Theorem 2.8): compare the restrictions to each exhaustion
set. -/
theorem jordan_pair_unique (ν : BoundedlyFiniteSignedMeasure S) {μ₁ μ₂ ρ₁ ρ₂ : Measure S}
    (hμ₁ : μ₁.IsBoundedlyFinite) (hμ₂ : μ₂.IsBoundedlyFinite) (hρ₁ : ρ₁.IsBoundedlyFinite)
    (hρ₂ : ρ₂.IsBoundedlyFinite) (hμ : μ₁ ⟂ₘ μ₂) (hρ : ρ₁ ⟂ₘ ρ₂)
    (h₁ : ∀ B, MeasurableSet B → Bornology.IsBounded B → ν B = (μ₁ B).toReal - (μ₂ B).toReal)
    (h₂ : ∀ B, MeasurableSet B → Bornology.IsBounded B → ν B = (ρ₁ B).toReal - (ρ₂ B).toReal) :
    μ₁ = ρ₁ ∧ μ₂ = ρ₂ := by
  have key : ∀ n, μ₁.restrict (LocalizedSpace.seq S n) = ρ₁.restrict (LocalizedSpace.seq S n) ∧
      μ₂.restrict (LocalizedSpace.seq S n) = ρ₂.restrict (LocalizedSpace.seq S n) := by
    intro n
    have hb := LocalizedSpace.isBounded_seq (S := S) n
    have hm := LocalizedSpace.measurableSet_seq (S := S) n
    have :=isFiniteMeasure_restrict.mpr (hμ₁.measure_lt_top_of_isBounded hb).ne
    have :=isFiniteMeasure_restrict.mpr (hμ₂.measure_lt_top_of_isBounded hb).ne
    have :=isFiniteMeasure_restrict.mpr (hρ₁.measure_lt_top_of_isBounded hb).ne
    have :=isFiniteMeasure_restrict.mpr (hρ₂.measure_lt_top_of_isBounded hb).ne
    refine jordan_unique_of_finite (hμ.mono Measure.restrict_le_self Measure.restrict_le_self)
      (hρ.mono Measure.restrict_le_self Measure.restrict_le_self) fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA, Measure.restrict_apply hA,
      Measure.restrict_apply hA, ← h₁ _ (hA.inter hm) (hb.subset Set.inter_subset_right),
      ← h₂ _ (hA.inter hm) (hb.subset Set.inter_subset_right)]
  exact ⟨Measure.ext_of_iUnion_eq_univ LocalizedSpace.iUnion_seq fun n ↦ (key n).1,
    Measure.ext_of_iUnion_eq_univ LocalizedSpace.iUnion_seq fun n ↦ (key n).2⟩

end Kallenberg.Internal.Measure

namespace Kallenberg.Internal.Measure

open Set Filter Function Topology

section Theorem_2_23

/-- The values `B ↦ μ₁ B - μ₂ B` on bounded measurable sets, `0` elsewhere. -/
noncomputable def diffFun {S : Type*} [MeasurableSpace S] [Bornology S] (μ₁ μ₂ : Measure S)
    (B : Set S) : ℝ :=
  open Classical in
  if MeasurableSet B ∧ Bornology.IsBounded B then (μ₁ B).toReal - (μ₂ B).toReal else 0

/-- On a bounded measurable set, `diffFun μ₁ μ₂` is the difference of the real masses of `μ₁`
and `μ₂`. -/
theorem diffFun_of {S : Type*} [MeasurableSpace S] [Bornology S] (μ₁ μ₂ : Measure S)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    diffFun μ₁ μ₂ B = (μ₁ B).toReal - (μ₂ B).toReal := by
  unfold diffFun
  rw [ite_eq_left ⟨hB, hb⟩]

/-- The difference of two boundedly finite measures, as a locally finite signed measure. -/
noncomputable def signedOfDiff {S : Type*} [MeasurableSpace S] [Bornology S]
    (μ₁ μ₂ : Measure S) [μ₁.IsBoundedlyFinite] [μ₂.IsBoundedlyFinite] :
    BoundedlyFiniteSignedMeasure S where
  toFun := diffFun μ₁ μ₂
  apply_eq_zero_of_not B hB := by
    unfold diffFun
    rw [ite_eq_right hB]
  hasSum_iUnion f hf hd hb := by
    have hU : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
    have hfb : ∀ i, Bornology.IsBounded (f i) := fun i ↦ hb.subset (subset_iUnion f i)
    have key : ∀ μ : Measure S, μ.IsBoundedlyFinite →
        HasSum (fun i ↦ (μ (f i)).toReal) (μ (⋃ i, f i)).toReal := by
      intro μ hμ
      have hsum : ∑' i, μ (f i) ≠ ∞ := by
        rw [← measure_iUnion hd hf]
        exact (hμ.measure_lt_top_of_isBounded hb).ne
      have h := ENNReal.hasSum_toReal hsum
      rwa [← ENNReal.tsum_toReal_eq (fun i ↦ ne_top_of_le_ne_top hsum
        (ENNReal.le_tsum i)), ← measure_iUnion hd hf] at h
    rw [diffFun_of μ₁ μ₂ hU hb]
    simp only [diffFun_of μ₁ μ₂ (hf _) (hfb _)]
    exact (key μ₁ inferInstance).sub (key μ₂ inferInstance)

/-- The signed measure `signedOfDiff μ₁ μ₂` takes the value `μ₁ B - μ₂ B` (in real form) on
every bounded measurable set `B`. -/
theorem signedOfDiff_apply {S : Type*} [MeasurableSpace S] [Bornology S]
    (μ₁ μ₂ : Measure S) [μ₁.IsBoundedlyFinite] [μ₂.IsBoundedlyFinite]
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    signedOfDiff μ₁ μ₂ B = (μ₁ B).toReal - (μ₂ B).toReal :=
  diffFun_of μ₁ μ₂ hB hb

/-- A boundedly finite measure on `ℝ` is finite on every bounded interval. -/
theorem measure_Ioc_ne_top {μ : Measure ℝ} (hμ : μ.IsBoundedlyFinite) (a b : ℝ) :
    μ (Ioc a b) ≠ ∞ :=
  (hμ.measure_lt_top_of_isBounded (Metric.isBounded_Ioc a b)).ne

/-- Two pairs of boundedly finite measures on `ℝ` with the same differences on the intervals
`(s, t]` satisfy `μ₁ + ρ₂ = ρ₁ + μ₂`. -/
theorem add_eq_add_of_Ioc {μ₁ μ₂ ρ₁ ρ₂ : Measure ℝ} (h1 : μ₁.IsBoundedlyFinite)
    (h2 : μ₂.IsBoundedlyFinite) (h3 : ρ₁.IsBoundedlyFinite) (h4 : ρ₂.IsBoundedlyFinite)
    (h : ∀ s t : ℝ, s < t → (μ₁ (Ioc s t)).toReal - (μ₂ (Ioc s t)).toReal =
      (ρ₁ (Ioc s t)).toReal - (ρ₂ (Ioc s t)).toReal) :
    μ₁ + ρ₂ = ρ₁ + μ₂ := by
  refine Measure.ext_of_Ioc' _ _ (fun a b _ ↦ ?_) (fun a b hab ↦ ?_)
  · rw [Measure.add_apply]
    exact ENNReal.add_ne_top.2 ⟨measure_Ioc_ne_top h1 a b, measure_Ioc_ne_top h4 a b⟩
  · rw [Measure.add_apply, Measure.add_apply, ← ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.2 ⟨measure_Ioc_ne_top h1 a b, measure_Ioc_ne_top h4 a b⟩)
      (ENNReal.add_ne_top.2 ⟨measure_Ioc_ne_top h3 a b, measure_Ioc_ne_top h2 a b⟩),
      ENNReal.toReal_add (measure_Ioc_ne_top h1 a b) (measure_Ioc_ne_top h4 a b),
      ENNReal.toReal_add (measure_Ioc_ne_top h3 a b) (measure_Ioc_ne_top h2 a b)]
    linarith [h a b hab]

/-- Two locally finite signed measures on `ℝ` agreeing on the intervals `(s, t]` are equal. -/
theorem _root_.MeasureTheory.BoundedlyFiniteSignedMeasure.ext_Ioc {ν ν' : BoundedlyFiniteSignedMeasure ℝ}
    (h : ∀ s t : ℝ, s < t → ν (Ioc s t) = ν' (Ioc s t)) : ν = ν' := by
  obtain ⟨μ₁, μ₂, h1, h2, -, hv⟩ := exists_jordan_pair ν
  obtain ⟨ρ₁, ρ₂, h3, h4, -, hv'⟩ := exists_jordan_pair ν'
  have hadd := add_eq_add_of_Ioc h1 h2 h3 h4 fun s t hst ↦ by
    rw [← hv _ measurableSet_Ioc (Metric.isBounded_Ioc s t),
      ← hv' _ measurableSet_Ioc (Metric.isBounded_Ioc s t)]
    exact h s t hst
  apply BoundedlyFiniteSignedMeasure.ext
  funext B
  by_cases hB : MeasurableSet B ∧ Bornology.IsBounded B
  · have f1 := (h1.measure_lt_top_of_isBounded hB.2).ne
    have f2 := (h2.measure_lt_top_of_isBounded hB.2).ne
    have f3 := (h3.measure_lt_top_of_isBounded hB.2).ne
    have f4 := (h4.measure_lt_top_of_isBounded hB.2).ne
    have e : (μ₁ + ρ₂) B = (ρ₁ + μ₂) B := by rw [hadd]
    rw [Measure.add_apply, Measure.add_apply] at e
    have e' := congrArg ENNReal.toReal e
    rw [ENNReal.toReal_add f1 f4, ENNReal.toReal_add f3 f2] at e'
    rw [hv B hB.1 hB.2, hv' B hB.1 hB.2]
    linarith
  · rw [ν.apply_eq_zero_of_not B hB, ν'.apply_eq_zero_of_not B hB]

/-- The positive variation of `F` between two points is nonnegative when they are ordered. -/
theorem positiveVariationOnFromTo_nonneg (F : ℝ → ℝ) {s t : ℝ} (h : s ≤ t) :
    0 ≤ positiveVariationOnFromTo F s t := by
  unfold positiveVariationOnFromTo
  rw [ite_eq_left h]
  exact ENNReal.toReal_nonneg

/-- The negative variation of `F` between two points is nonnegative when they are ordered. -/
theorem negativeVariationOnFromTo_nonneg (F : ℝ → ℝ) {s t : ℝ} (h : s ≤ t) :
    0 ≤ negativeVariationOnFromTo F s t := by
  unfold negativeVariationOnFromTo
  rw [ite_eq_left h]
  exact ENNReal.toReal_nonneg

/-- Additivity of the positive variation based at zero. -/
theorem positiveVariationOnFromTo_sub {F : ℝ → ℝ} (hF : LocallyBoundedVariationOn F univ)
    (s t : ℝ) : positiveVariationOnFromTo F 0 t - positiveVariationOnFromTo F 0 s =
      positiveVariationOnFromTo F s t := by
  simp only [Kallenberg.positiveVariationOnFromTo_eq F hF]
  rw [← variationOnFromTo.add hF (mem_univ 0) (mem_univ s) (mem_univ t)]
  ring

/-- Additivity of the negative variation based at zero. -/
theorem negativeVariationOnFromTo_sub {F : ℝ → ℝ} (hF : LocallyBoundedVariationOn F univ)
    (s t : ℝ) : negativeVariationOnFromTo F 0 t - negativeVariationOnFromTo F 0 s =
      negativeVariationOnFromTo F s t := by
  simp only [Kallenberg.negativeVariationOnFromTo_eq F hF]
  rw [← variationOnFromTo.add hF (mem_univ 0) (mem_univ s) (mem_univ t)]
  ring

/-- For right-continuous `F` of locally bounded variation, the positive and negative variations
based at zero are Stieltjes functions, with `F = G - H + F 0` ([kallenberg2021], Theorems 2.21
and 2.22). -/
theorem exists_stieltjes_variation {F : ℝ → ℝ} (hF : LocallyBoundedVariationOn F univ)
    (hrc : IsRightContinuous F) :
    ∃ G H : StieltjesFunction ℝ, (∀ x, G x = positiveVariationOnFromTo F 0 x) ∧
      (∀ x, H x = negativeVariationOnFromTo F 0 x) ∧ ∀ x, F x = G x - H x + F 0 := by
  obtain ⟨hG, hH⟩ := Kallenberg.isRightContinuous_minimalJordanComponents hF hrc
  have eG : (fun x ↦ (variationOnFromTo F univ 0 x + F x - F 0) / 2) =
      fun x ↦ positiveVariationOnFromTo F 0 x := by
    funext x
    rw [Kallenberg.positiveVariationOnFromTo_eq F hF]
    ring
  have eH : (fun x ↦ (variationOnFromTo F univ 0 x - F x + F 0) / 2) =
      fun x ↦ negativeVariationOnFromTo F 0 x := by
    funext x
    rw [Kallenberg.negativeVariationOnFromTo_eq F hF]
    ring
  have hG' : IsRightContinuous (fun x ↦ positiveVariationOnFromTo F 0 x) := eG ▸ hG
  have hH' : IsRightContinuous (fun x ↦ negativeVariationOnFromTo F 0 x) := eH ▸ hH
  refine ⟨⟨fun x ↦ positiveVariationOnFromTo F 0 x, fun a b hab ↦ ?_,
      fun x ↦ continuousWithinAt_Ioi_iff_Ici.mp (hG' x)⟩,
    ⟨fun x ↦ negativeVariationOnFromTo F 0 x, fun a b hab ↦ ?_,
      fun x ↦ continuousWithinAt_Ioi_iff_Ici.mp (hH' x)⟩,
    fun x ↦ rfl, fun x ↦ rfl, fun x ↦ ?_⟩
  · have h1 := positiveVariationOnFromTo_sub hF a b
    have h2 := positiveVariationOnFromTo_nonneg F hab
    dsimp only
    linarith
  · have h1 := negativeVariationOnFromTo_sub hF a b
    have h2 := negativeVariationOnFromTo_nonneg F hab
    dsimp only
    linarith
  · show F x = positiveVariationOnFromTo F 0 x - negativeVariationOnFromTo F 0 x + F 0
    rw [Kallenberg.positiveVariationOnFromTo_eq F hF, Kallenberg.negativeVariationOnFromTo_eq F hF]
    ring

/-- A Stieltjes measure is boundedly finite. -/
theorem isBoundedlyFinite_stieltjes (G : StieltjesFunction ℝ) : G.measure.IsBoundedlyFinite :=
  ⟨fun _ hB ↦ hB.measure_lt_top⟩

/-- The real mass of `(s, t]` for the measure of a Stieltjes function `G` is the increment
`G t - G s`, for `s ≤ t`. -/
theorem stieltjes_toReal_Ioc (G : StieltjesFunction ℝ) {s t : ℝ} (h : s ≤ t) :
    (G.measure (Ioc s t)).toReal = G t - G s := by
  rw [G.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 (G.mono h))]

/-- If the increments of `F` on intervals are differences of the masses of `P` and `N`, the
positive variation of `F` on `[s, t]` is at most the mass of `P` on `(s, t]`. -/
theorem ePositiveVariationOn_le {F : ℝ → ℝ} {P N : Measure ℝ}
    (hP : ∀ s t : ℝ, P (Ioc s t) ≠ ∞)
    (h : ∀ s t : ℝ, s < t → F t - F s = (P (Ioc s t)).toReal - (N (Ioc s t)).toReal) (s t : ℝ) :
    ePositiveVariationOn F (univ ∩ Icc s t) ≤ P (Ioc s t) := by
  have hle : ∀ a b : ℝ, a ≤ b → ENNReal.ofReal (max (F b - F a) 0) ≤ P (Ioc a b) := by
    intro a b hab
    rcases hab.lt_or_eq with hab | rfl
    · rw [← ENNReal.ofReal_toReal (hP a b)]
      refine ENNReal.ofReal_le_ofReal (max_le ?_ ENNReal.toReal_nonneg)
      rw [h a b hab]
      linarith [(ENNReal.toReal_nonneg : 0 ≤ (N (Ioc a b)).toReal)]
    · simp
  have hsum : ∀ (u : ℕ → ℝ), Monotone u → ∀ n,
      ∑ i ∈ Finset.range n, P (Ioc (u i) (u (i + 1))) = P (Ioc (u 0) (u n)) := by
    intro u hu n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← measure_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc (hu (Nat.zero_le n)) (hu (Nat.le_succ n))]
  unfold ePositiveVariationOn
  refine iSup_le ?_
  rintro ⟨n, u, hu, hmem⟩
  dsimp only
  calc ∑ i ∈ Finset.range n, ENNReal.ofReal (max (F (u (i + 1)) - F (u i)) 0)
      ≤ ∑ i ∈ Finset.range n, P (Ioc (u i) (u (i + 1))) :=
        Finset.sum_le_sum fun i _ ↦ hle _ _ (hu (Nat.le_succ i))
    _ = P (Ioc (u 0) (u n)) := hsum u hu n
    _ ≤ P (Ioc s t) := measure_mono (Ioc_subset_Ioc (hmem 0).2.1 (hmem n).2.2)

/-- Real form of `ePositiveVariationOn_le`. -/
theorem positiveVariationOnFromTo_le {F : ℝ → ℝ} {P N : Measure ℝ}
    (hP : ∀ s t : ℝ, P (Ioc s t) ≠ ∞)
    (h : ∀ s t : ℝ, s < t → F t - F s = (P (Ioc s t)).toReal - (N (Ioc s t)).toReal)
    {s t : ℝ} (hst : s ≤ t) :
    positiveVariationOnFromTo F s t ≤ (P (Ioc s t)).toReal := by
  unfold positiveVariationOnFromTo
  rw [ite_eq_left hst]
  exact ENNReal.toReal_mono (hP s t) (ePositiveVariationOn_le hP h s t)

/-- The negative counterpart of `positiveVariationOnFromTo_le`. -/
theorem negativeVariationOnFromTo_le {F : ℝ → ℝ} {P N : Measure ℝ}
    (hN : ∀ s t : ℝ, N (Ioc s t) ≠ ∞)
    (h : ∀ s t : ℝ, s < t → F t - F s = (P (Ioc s t)).toReal - (N (Ioc s t)).toReal)
    {s t : ℝ} (hst : s ≤ t) :
    negativeVariationOnFromTo F s t ≤ (N (Ioc s t)).toReal := by
  have hneg : ∀ A, eNegativeVariationOn F A = ePositiveVariationOn (-F) A := by
    intro A
    simp only [eNegativeVariationOn, ePositiveVariationOn, Pi.neg_apply, neg_sub_neg, neg_sub]
  have e : negativeVariationOnFromTo F s t = positiveVariationOnFromTo (-F) s t := by
    simp only [negativeVariationOnFromTo, positiveVariationOnFromTo, hneg]
  rw [e]
  refine positiveVariationOnFromTo_le (N := P) hN (fun a b hab ↦ ?_) hst
  have := h a b hab
  simp only [Pi.neg_apply]
  linarith

/-- The Jordan pair of the signed measure of a right-continuous function of locally bounded
variation consists of the Stieltjes measures of its minimal variation parts based at zero
([kallenberg2021], Theorem 2.23 (ii)). -/
theorem jordan_eq_stieltjes {F : ℝ → ℝ} (hF : LocallyBoundedVariationOn F univ)
    (G H : StieltjesFunction ℝ) (hG : ∀ x, G x = positiveVariationOnFromTo F 0 x)
    (hH : ∀ x, H x = negativeVariationOnFromTo F 0 x) (hGH : ∀ x, F x = G x - H x + F 0)
    {P N : Measure ℝ} (hPb : P.IsBoundedlyFinite) (hNb : N.IsBoundedlyFinite) (hPN : P ⟂ₘ N)
    (h : ∀ s t : ℝ, s < t → F t - F s = (P (Ioc s t)).toReal - (N (Ioc s t)).toReal) :
    P = G.measure ∧ N = H.measure := by
  have hPf := measure_Ioc_ne_top hPb
  have hNf := measure_Ioc_ne_top hNb
  have hadd := add_eq_add_of_Ioc (isBoundedlyFinite_stieltjes G) (isBoundedlyFinite_stieltjes H)
    hPb hNb fun s t hst ↦ by
      rw [stieltjes_toReal_Ioc G hst.le, stieltjes_toReal_Ioc H hst.le, ← h s t hst, hGH t,
        hGH s]
      ring
  obtain ⟨A, hA, hPA, hNA⟩ := hPN
  have hPle : P ≤ G.measure := by
    have e := congrArg (fun μ : Measure ℝ ↦ μ.restrict Aᶜ) hadd
    simp only [Measure.restrict_add] at e
    rw [Measure.restrict_eq_zero.2 hNA, add_zero,
      Measure.restrict_eq_self_of_ae_mem (μ := P) (s := Aᶜ) (by rw [ae_iff]; simpa using hPA)] at e
    calc P ≤ P + H.measure.restrict Aᶜ := Measure.le_add_right le_rfl
      _ = G.measure.restrict Aᶜ := e.symm
      _ ≤ G.measure := Measure.restrict_le_self
  have hNle : N ≤ H.measure := by
    have e := congrArg (fun μ : Measure ℝ ↦ μ.restrict A) hadd
    simp only [Measure.restrict_add] at e
    rw [Measure.restrict_eq_zero.2 hPA, zero_add,
      Measure.restrict_eq_self_of_ae_mem (μ := N) (s := A) (by rw [ae_iff]; exact hNA)] at e
    calc N ≤ N + G.measure.restrict A := Measure.le_add_right le_rfl
      _ = G.measure.restrict A + N := add_comm _ _
      _ = H.measure.restrict A := e
      _ ≤ H.measure := Measure.restrict_le_self
  refine ⟨Measure.ext_of_Ioc' _ _ (fun a b _ ↦ hPf a b) (fun a b hab ↦ le_antisymm
      (hPle _) ?_), Measure.ext_of_Ioc' _ _ (fun a b _ ↦ hNf a b) (fun a b hab ↦ le_antisymm
      (hNle _) ?_)⟩
  · rw [G.measure_Ioc, hG, hG, positiveVariationOnFromTo_sub hF, ← ENNReal.ofReal_toReal (hPf a b)]
    exact ENNReal.ofReal_le_ofReal (positiveVariationOnFromTo_le hPf h hab.le)
  · rw [H.measure_Ioc, hH, hH, negativeVariationOnFromTo_sub hF, ← ENNReal.ofReal_toReal (hNf a b)]
    exact ENNReal.ofReal_le_ofReal (negativeVariationOnFromTo_le hNf h hab.le)

/-- [kallenberg2021], Theorem 2.23 (i): existence and uniqueness of the locally finite signed
measure with increments `F t - F s` on the intervals `(s, t]`. -/
theorem exists_unique_signed_Ioc {F : ℝ → ℝ} (hF : LocallyBoundedVariationOn F univ)
    (hrc : IsRightContinuous F) :
    ∃! ν : BoundedlyFiniteSignedMeasure ℝ, ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s := by
  obtain ⟨G, H, -, -, hGH⟩ := exists_stieltjes_variation hF hrc
  have :=isBoundedlyFinite_stieltjes G
  have :=isBoundedlyFinite_stieltjes H
  have hval : ∀ s t : ℝ, s < t → signedOfDiff G.measure H.measure (Ioc s t) = F t - F s := by
    intro s t hst
    rw [signedOfDiff_apply _ _ measurableSet_Ioc (Metric.isBounded_Ioc s t),
      stieltjes_toReal_Ioc G hst.le, stieltjes_toReal_Ioc H hst.le, hGH t, hGH s]
    ring
  refine ⟨signedOfDiff G.measure H.measure, hval, fun ν' hν' ↦ ?_⟩
  exact MeasureTheory.BoundedlyFiniteSignedMeasure.ext_Ioc fun s t hst ↦ by rw [hν' s t hst, hval s t hst]

/-- The Jordan pair `(P, N)` of the signed measure of `F` consists of the Stieltjes measures of
the positive and negative variations of `F` based at zero. -/
theorem exists_stieltjes_of_jordan {F : ℝ → ℝ} (hF : LocallyBoundedVariationOn F univ)
    (hrc : IsRightContinuous F) (ν : BoundedlyFiniteSignedMeasure ℝ)
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s)
    {P N : Measure ℝ} (hPb : P.IsBoundedlyFinite) (hNb : N.IsBoundedlyFinite) (hPN : P ⟂ₘ N)
    (hv : ∀ B, MeasurableSet B → Bornology.IsBounded B → ν B = (P B).toReal - (N B).toReal) :
    ∃ G H : StieltjesFunction ℝ, P = G.measure ∧ N = H.measure ∧
      (∀ x, G x = positiveVariationOnFromTo F 0 x) ∧
      (∀ x, H x = negativeVariationOnFromTo F 0 x) ∧ ∀ x, F x = G x - H x + F 0 := by
  obtain ⟨G, H, hG, hH, hGH⟩ := exists_stieltjes_variation hF hrc
  obtain ⟨e1, e2⟩ := jordan_eq_stieltjes hF G H hG hH hGH hPb hNb hPN fun s t hst ↦ by
    rw [← hν s t hst, hv _ measurableSet_Ioc (Metric.isBounded_Ioc s t)]
  exact ⟨G, H, e1, e2, hG, hH, hGH⟩

/-- [kallenberg2021], Theorem 2.23 (ii), for an arbitrary Jordan pair of the signed measure. -/
theorem jordan_Ioc_eq_variation {F : ℝ → ℝ} (hF : LocallyBoundedVariationOn F univ)
    (hrc : IsRightContinuous F) (ν : BoundedlyFiniteSignedMeasure ℝ)
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s)
    {P N : Measure ℝ} (hPb : P.IsBoundedlyFinite) (hNb : N.IsBoundedlyFinite) (hPN : P ⟂ₘ N)
    (hv : ∀ B, MeasurableSet B → Bornology.IsBounded B → ν B = (P B).toReal - (N B).toReal)
    {s t : ℝ} (hst : s < t) :
    (P (Ioc s t)).toReal =
      positiveVariationOnFromTo F 0 t - positiveVariationOnFromTo F 0 s ∧
    (N (Ioc s t)).toReal =
      negativeVariationOnFromTo F 0 t - negativeVariationOnFromTo F 0 s := by
  obtain ⟨G, H, rfl, rfl, hG, hH, -⟩ := exists_stieltjes_of_jordan hF hrc ν hν hPb hNb hPN hv
  rw [stieltjes_toReal_Ioc G hst.le, stieltjes_toReal_Ioc H hst.le, hG, hG, hH, hH]
  exact ⟨rfl, rfl⟩

/-- The oriented cumulative `t ↦ m (0, t]` (and `-m (t, 0]` for `t ≤ 0`) of an interval-additive
function has increments `m (s, t]`. -/
theorem oriented_sub {m : Set ℝ → ℝ}
    (hm : ∀ a b c : ℝ, a ≤ b → b ≤ c → m (Ioc a c) = m (Ioc a b) + m (Ioc b c))
    {J : ℝ → ℝ} (hJ : ∀ t, J t = if 0 < t then m (Ioc 0 t) else -m (Ioc t 0))
    {s t : ℝ} (hst : s < t) : J t - J s = m (Ioc s t) := by
  rw [hJ t, hJ s]
  by_cases hs : 0 < s
  · rw [ite_eq_left (hs.trans hst), ite_eq_left hs, hm 0 s t hs.le hst.le]
    ring
  · rw [ite_eq_right hs]
    rw [not_lt] at hs
    by_cases ht : 0 < t
    · rw [ite_eq_left ht, hm s 0 t hs ht.le]
      ring
    · rw [ite_eq_right ht]
      rw [not_lt] at ht
      rw [hm s t 0 hst.le ht]
      ring

/-- Interval additivity of a measure finite on intervals, in real form. -/
theorem toReal_Ioc_add {ρ : Measure ℝ} (hρ : ∀ a b : ℝ, ρ (Ioc a b) ≠ ∞) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (ρ (Ioc a c)).toReal = (ρ (Ioc a b)).toReal + (ρ (Ioc b c)).toReal := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, measure_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc, ENNReal.toReal_add (hρ a b) (hρ b c)]

/-- For an s-finite measure, the point masses in a measurable set `B` of finite measure sum to
the mass of the atoms in `B`. -/
theorem hasSum_toReal_singleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (ρ : Measure X) [SFinite ρ] {B : Set X} (hBm : MeasurableSet B) (hB : ρ B ≠ ∞) :
    HasSum (fun x : B ↦ (ρ {(x : X)}).toReal) (ρ.restrict {x | 0 < ρ {x}} B).toReal := by
  classical
  have hC : (B ∩ {x | 0 < ρ {x}}).Countable :=
    (Measure.countable_meas_pos_of_disjoint_iUnion (μ := ρ) (As := fun x : X ↦ ({x} : Set X))
      (fun x ↦ measurableSet_singleton x)
      (fun x y hxy ↦ disjoint_singleton.2 hxy)).mono inter_subset_right
  have hsum : ∑' x : B, ρ {(x : X)} = ρ.restrict {x | 0 < ρ {x}} B := by
    calc ∑' x : B, ρ {(x : X)} = ∑' x, B.indicator (fun x ↦ ρ {x}) x :=
          tsum_subtype B (fun x ↦ ρ {x})
      _ = ∑' x, (B ∩ {x | 0 < ρ {x}}).indicator (fun x ↦ ρ {x}) x := by
          refine tsum_congr fun x ↦ ?_
          by_cases hx : 0 < ρ {x}
          · have hm : (x ∈ B ∩ {x | 0 < ρ {x}}) ↔ x ∈ B :=
              ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
            by_cases hxB : x ∈ B
            · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem (hm.2 hxB)]
            · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem (fun h ↦ hxB (hm.1 h))]
          · have h0 : ρ {x} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hx)
            rw [Set.indicator_of_notMem (s := B ∩ {x | 0 < ρ {x}}) (fun h ↦ hx h.2)]
            by_cases hxB : x ∈ B
            · rw [Set.indicator_of_mem hxB]
              exact h0
            · rw [Set.indicator_of_notMem hxB]
      _ = ∑' x : ↥(B ∩ {x | 0 < ρ {x}}), ρ {(x : X)} :=
          (tsum_subtype (B ∩ {x | 0 < ρ {x}}) (fun x ↦ ρ {x})).symm
      _ = ρ (B ∩ {x | 0 < ρ {x}}) := by
          simpa using tsum_measure_preimage_singleton (μ := ρ) hC (f := id)
            (fun y _ ↦ measurableSet_singleton y)
      _ = ρ.restrict {x | 0 < ρ {x}} B := (Measure.restrict_apply hBm).symm
  have hne : ∑' x : B, ρ {(x : X)} ≠ ∞ := by
    rw [hsum, Measure.restrict_apply hBm]
    exact ne_top_of_le_ne_top hB (measure_mono inter_subset_left)
  have h := ENNReal.hasSum_toReal hne
  rwa [← ENNReal.tsum_toReal_eq (fun i ↦ ne_top_of_le_ne_top hne (ENNReal.le_tsum i)),
    hsum] at h

/-- [kallenberg2021], Theorem 2.23 (iii), for an arbitrary Jordan pair `(P, N)` of the signed
measure and an arbitrary function `J` given by the oriented jump sums of `F`. -/
theorem diffuse_atomic_Ioc {F : ℝ → ℝ} (hF : LocallyBoundedVariationOn F univ)
    (hrc : IsRightContinuous F) (ν : BoundedlyFiniteSignedMeasure ℝ)
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s)
    {P N : Measure ℝ} (hPb : P.IsBoundedlyFinite) (hNb : N.IsBoundedlyFinite) (hPN : P ⟂ₘ N)
    (hv : ∀ B, MeasurableSet B → Bornology.IsBounded B → ν B = (P B).toReal - (N B).toReal)
    (J : ℝ → ℝ) (hJ : ∀ t, J t = if 0 < t then ∑' s : Set.Ioc 0 t, (F s - leftLim F s)
      else -(∑' s : Set.Ioc t 0, (F s - leftLim F s)))
    {s t : ℝ} (hst : s < t) :
    ((P.restrict {x | 0 < P {x}}ᶜ (Ioc s t)).toReal -
        (N.restrict {x | 0 < N {x}}ᶜ (Ioc s t)).toReal = (F t - J t) - (F s - J s)) ∧
    ((P.restrict {x | 0 < P {x}} (Ioc s t)).toReal -
        (N.restrict {x | 0 < N {x}} (Ioc s t)).toReal = J t - J s) := by
  obtain ⟨G, H, rfl, rfl, -, -, hGH⟩ := exists_stieltjes_of_jordan hF hrc ν hν hPb hNb hPN hv
  set P := G.measure with hPdef
  set N := H.measure with hNdef
  have :=Measure.sigmaFinite_of_isBoundedlyFinite P
  have :=Measure.sigmaFinite_of_isBoundedlyFinite N
  have hPf := measure_Ioc_ne_top hPb
  have hNf := measure_Ioc_ne_top hNb
  have hjump : ∀ x, F x - leftLim F x = (P {x}).toReal - (N {x}).toReal := by
    intro x
    have hlim : Tendsto F (𝓝[<] x) (𝓝 (leftLim G x - leftLim H x + F 0)) :=
      (((G.mono.tendsto_leftLim x).sub (H.mono.tendsto_leftLim x)).add_const (F 0)).congr
        fun y ↦ (hGH y).symm
    rw [leftLim_eq_of_tendsto hlim, hPdef, hNdef, G.measure_singleton, H.measure_singleton,
      ENNReal.toReal_ofReal (sub_nonneg.2 (G.mono.leftLim_le le_rfl)),
      ENNReal.toReal_ofReal (sub_nonneg.2 (H.mono.leftLim_le le_rfl)), hGH x]
    ring
  set m : Set ℝ → ℝ := fun B ↦ (P.restrict {x | 0 < P {x}} B).toReal -
    (N.restrict {x | 0 < N {x}} B).toReal with hm
  have hPaf : ∀ a b : ℝ, P.restrict {x | 0 < P {x}} (Ioc a b) ≠ ∞ := fun a b ↦
    ne_top_of_le_ne_top (hPf a b) (Measure.restrict_le_self _)
  have hNaf : ∀ a b : ℝ, N.restrict {x | 0 < N {x}} (Ioc a b) ≠ ∞ := fun a b ↦
    ne_top_of_le_ne_top (hNf a b) (Measure.restrict_le_self _)
  have hmadd : ∀ a b c : ℝ, a ≤ b → b ≤ c → m (Ioc a c) = m (Ioc a b) + m (Ioc b c) := by
    intro a b c hab hbc
    simp only [hm, toReal_Ioc_add hPaf hab hbc, toReal_Ioc_add hNaf hab hbc]
    ring
  have hsumI : ∀ a b : ℝ, ∑' x : Set.Ioc a b, (F x - leftLim F x) = m (Ioc a b) := by
    intro a b
    have e : (fun x : Set.Ioc a b ↦ F x - leftLim F x) =
        fun x : Set.Ioc a b ↦ (P {(x : ℝ)}).toReal - (N {(x : ℝ)}).toReal :=
      funext fun x ↦ hjump x
    rw [e]
    exact ((hasSum_toReal_singleton P measurableSet_Ioc (hPf a b)).sub
      (hasSum_toReal_singleton N measurableSet_Ioc (hNf a b))).tsum_eq
  have hJ' : ∀ t, J t = if 0 < t then m (Ioc 0 t) else -m (Ioc t 0) := by
    intro t
    rw [hJ t, hsumI, hsumI]
  have hatom := oriented_sub hmadd hJ' hst
  refine ⟨?_, hatom.symm⟩
  have hAP : MeasurableSet {x | 0 < P {x}} :=
    (Measure.countable_meas_pos_of_disjoint_iUnion (μ := P) (As := fun x : ℝ ↦ ({x} : Set ℝ))
      (fun x ↦ measurableSet_singleton x) (fun x y hxy ↦ disjoint_singleton.2 hxy)).measurableSet
  have hAN : MeasurableSet {x | 0 < N {x}} :=
    (Measure.countable_meas_pos_of_disjoint_iUnion (μ := N) (As := fun x : ℝ ↦ ({x} : Set ℝ))
      (fun x ↦ measurableSet_singleton x) (fun x y hxy ↦ disjoint_singleton.2 hxy)).measurableSet
  have eP : P (Ioc s t) = P.restrict {x | 0 < P {x}} (Ioc s t) +
      P.restrict {x | 0 < P {x}}ᶜ (Ioc s t) := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := P) hAP]
    rfl
  have eN : N (Ioc s t) = N.restrict {x | 0 < N {x}} (Ioc s t) +
      N.restrict {x | 0 < N {x}}ᶜ (Ioc s t) := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := N) hAN]
    rfl
  have hPd : P.restrict {x | 0 < P {x}}ᶜ (Ioc s t) ≠ ∞ :=
    ne_top_of_le_ne_top (hPf s t) (Measure.restrict_le_self _)
  have hNd : N.restrict {x | 0 < N {x}}ᶜ (Ioc s t) ≠ ∞ :=
    ne_top_of_le_ne_top (hNf s t) (Measure.restrict_le_self _)
  have rP := congrArg ENNReal.toReal eP
  have rN := congrArg ENNReal.toReal eN
  rw [ENNReal.toReal_add (hPaf s t) hPd] at rP
  rw [ENNReal.toReal_add (hNaf s t) hNd] at rN
  have hF' : F t - F s = (P (Ioc s t)).toReal - (N (Ioc s t)).toReal := by
    rw [← hv _ measurableSet_Ioc (Metric.isBounded_Ioc s t), hν s t hst]
  simp only [hm] at hatom
  linarith

end Theorem_2_23

section Lemma_2_7

/-- Continuity of translation in mean for continuous compactly supported functions
(dominated convergence). -/
theorem tendsto_integral_norm_comp_add_sub_of_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {g : E → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun h : E ↦ ∫ x, ‖g (x + h) - g x‖ ∂μ) (𝓝 0) (𝓝 0) := by
  classical
  obtain ⟨C, hC⟩ := (hgc.isCompact_range hg).isBounded.exists_norm_le
  set K' := Metric.cthickening 1 (tsupport g) with hK'
  have hK'c : IsCompact K' := IsCompact.cthickening (r := 1) hgc
  have hK'm : MeasurableSet K' := Metric.isClosed_cthickening.measurableSet
  have hbound : Integrable (K'.indicator fun _ ↦ 2 * C) μ :=
    (integrableOn_const hK'c.measure_lt_top.ne).integrable_indicator hK'm
  have key := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 (0 : E))
    (F := fun h x ↦ ‖g (x + h) - g x‖) (f := fun _ ↦ (0 : ℝ)) (K'.indicator fun _ ↦ 2 * C)
    (Eventually.of_forall fun h ↦
      (by fun_prop : Continuous fun x ↦ ‖g (x + h) - g x‖).aestronglyMeasurable)
    ?_ hbound (ae_of_all _ fun x ↦ ?_)
  · simpa using key
  · filter_upwards [Metric.ball_mem_nhds (0 : E) one_pos] with h hh
    refine ae_of_all _ fun x ↦ ?_
    rw [norm_norm]
    by_cases hx : x ∈ K'
    · rw [Set.indicator_of_mem hx]
      calc ‖g (x + h) - g x‖ ≤ ‖g (x + h)‖ + ‖g x‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hC _ ⟨_, rfl⟩) (hC _ ⟨_, rfl⟩)
        _ = 2 * C := by ring
    · rw [Set.indicator_of_notMem hx]
      have h1 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hx' ↦
        hx (Metric.self_subset_cthickening _ hx')
      have h2 : g (x + h) = 0 := image_eq_zero_of_notMem_tsupport fun hx' ↦ hx
        (Metric.mem_cthickening_of_dist_le x (x + h) 1 _ hx' (by
          rw [dist_self_add_right]
          exact (mem_ball_zero_iff.1 hh).le))
      simp [h1, h2]
  · have hc : Continuous fun h : E ↦ ‖g (x + h) - g x‖ := by fun_prop
    simpa using hc.tendsto 0

/-- Continuity of translation in mean ([kallenberg2021], Lemma 2.7), for a translation-invariant
regular measure on a proper normed group: approximation by continuous compactly supported
functions. -/
theorem tendsto_integral_norm_comp_add_sub {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [ProperSpace E] {μ : Measure E} [μ.IsAddRightInvariant]
    [μ.Regular] {f : E → ℝ} (hfi : Integrable f μ) :
    Tendsto (fun h : E ↦ ∫ x, ‖f (x + h) - f x‖ ∂μ) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hgc, hfg, hg, hgi⟩ :=
    hfi.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 4 by positivity)
  filter_upwards [Metric.tendsto_nhds.1
    (tendsto_integral_norm_comp_add_sub_of_hasCompactSupport (μ := μ) hg hgc) (ε / 4)
    (by positivity)] with h hh
  rw [Real.dist_eq, sub_zero] at hh ⊢
  have hnn : 0 ≤ ∫ x, ‖f (x + h) - f x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hnn' : 0 ≤ ∫ x, ‖g (x + h) - g x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [abs_of_nonneg hnn]
  rw [abs_of_nonneg hnn'] at hh
  have i1 : Integrable (fun x ↦ ‖f (x + h) - g (x + h)‖) μ :=
    ((hfi.sub hgi).comp_add_right h).norm
  have i2 : Integrable (fun x ↦ ‖g (x + h) - g x‖) μ := ((hgi.comp_add_right h).sub hgi).norm
  have i3 : Integrable (fun x ↦ ‖g x - f x‖) μ := (hgi.sub hfi).norm
  have e1 : ∫ x, ‖f (x + h) - g (x + h)‖ ∂μ = ∫ x, ‖f x - g x‖ ∂μ :=
    integral_add_right_eq_self (fun x ↦ ‖f x - g x‖) h
  have e3 : ∫ x, ‖g x - f x‖ ∂μ = ∫ x, ‖f x - g x‖ ∂μ := by
    congr 1
    funext x
    exact norm_sub_rev _ _
  have hle : ∫ x, ‖f (x + h) - f x‖ ∂μ ≤
      ∫ x, (‖f (x + h) - g (x + h)‖ + (‖g (x + h) - g x‖ + ‖g x - f x‖)) ∂μ :=
    integral_mono ((hfi.comp_add_right h).sub hfi).norm (i1.add (i2.add i3)) fun x ↦ by
      calc ‖f (x + h) - f x‖ ≤ ‖f (x + h) - g (x + h)‖ + ‖g (x + h) - f x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by
            gcongr
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have a1 : ∫ x, (‖f (x + h) - g (x + h)‖ + (‖g (x + h) - g x‖ + ‖g x - f x‖)) ∂μ =
      ∫ x, ‖f (x + h) - g (x + h)‖ ∂μ + ∫ x, (‖g (x + h) - g x‖ + ‖g x - f x‖) ∂μ :=
    integral_add i1 (i2.add i3)
  have a2 : ∫ x, (‖g (x + h) - g x‖ + ‖g x - f x‖) ∂μ =
      ∫ x, ‖g (x + h) - g x‖ ∂μ + ∫ x, ‖g x - f x‖ ∂μ := integral_add i2 i3
  linarith

end Lemma_2_7

section Theorem_2_6

/-- An affine isometry of `EuclideanSpace ℝ (Fin d)` preserves `volume`: it is a linear isometry
followed by a translation. -/
theorem measurePreserving_affineIsometryEquiv {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving e volume volume := by
  have he : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      (· + e 0) ∘ e.linearIsometryEquiv := by
    funext x
    simpa using e.map_vadd 0 x
  rw [he]
  exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

/-- `volume ⊗ ν` is invariant under affine isometries of the first factor. -/
theorem map_prodMap_volume_prod {d : ℕ} {S : Type*} [MeasurableSpace S]
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (ν : Measure S) [SFinite ν] :
    Measure.map (Prod.map e id) ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod ν) =
      volume.prod ν :=
  ((measurePreserving_affineIsometryEquiv e).prod (MeasurePreserving.id ν)).map_eq

/-- The marginal `A ↦ μ (A ×ˢ B)` of a measure on a product. -/
noncomputable def fstMarginal {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    (μ : Measure (E × S)) (B : Set S) : Measure E :=
  (μ.restrict (univ ×ˢ B)).map Prod.fst

/-- The marginal `fstMarginal μ B` gives a measurable set `A` the mass `μ (A ×ˢ B)`. -/
theorem fstMarginal_apply {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    (μ : Measure (E × S)) (B : Set S) {A : Set E}
    (hA : MeasurableSet A) : fstMarginal μ B A = μ (A ×ˢ B) := by
  rw [fstMarginal, Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA)]
  congr 1
  ext p
  simp

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [ProperSpace E]
  {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

omit [LocalizedSpace S] in
/-- For a measure on `E × S` invariant under translations of the first factor and a bounded
measurable `B`, the marginal `A ↦ μ (A ×ˢ B)` is a multiple of the Haar measure `λ`. -/
theorem fstMarginal_eq_smul (l : Measure E) [l.IsAddHaarMeasure]
    (μ : Measure (E × S)) [μ.IsBoundedlyFinite]
    (hμ : ∀ h : E, Measure.map (fun p : E × S ↦ (p.1 + h, p.2)) μ = μ)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    ∃ c : ℝ≥0, fstMarginal μ B = c • l := by
  have hfin : IsFiniteMeasureOnCompacts (fstMarginal μ B) := ⟨fun K hK ↦ by
    rw [fstMarginal_apply μ B hK.isClosed.measurableSet]
    exact Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (hK.isBounded.prod hb)⟩
  have hinv : (fstMarginal μ B).IsAddLeftInvariant := ⟨fun h ↦ by
    ext A hA
    rw [Measure.map_apply (measurable_const_add h) hA, fstMarginal_apply μ B hA,
      fstMarginal_apply μ B (measurable_const_add h hA)]
    conv_rhs => rw [← hμ h]
    rw [Measure.map_apply (by fun_prop) (hA.prod hB)]
    congr 1
    ext p
    simp [add_comm]⟩
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul (fstMarginal μ B) l⟩

/-- [kallenberg2021], Theorem 2.6, (ii) ⇒ (i): a boundedly finite measure on `E × S` invariant
under translations of the first factor is `λ ⊗ ν` for a boundedly finite `ν`. -/
theorem exists_prod_of_translation_invariant (l : Measure E) [l.IsAddHaarMeasure]
    (μ : Measure (E × S)) [μ.IsBoundedlyFinite]
    (hμ : ∀ h : E, Measure.map (fun p : E × S ↦ (p.1 + h, p.2)) μ = μ) :
    ∃ ν : Measure S, ν.IsBoundedlyFinite ∧ μ = l.prod ν := by
  set A₀ : Set E := Metric.ball 0 1 with hA₀
  have hA₀m : MeasurableSet A₀ := measurableSet_ball
  have hA₀p : l A₀ ≠ 0 := (Metric.measure_ball_pos l 0 one_pos).ne'
  have hA₀f : l A₀ ≠ ∞ := measure_ball_lt_top.ne
  set ν : Measure S := (l A₀)⁻¹ • (μ.restrict (A₀ ×ˢ univ)).map Prod.snd with hνdef
  have hν : ∀ B, MeasurableSet B → ν B = (l A₀)⁻¹ * μ (A₀ ×ˢ B) := by
    intro B hB
    rw [hνdef, Measure.smul_apply, Measure.map_apply measurable_snd hB,
      Measure.restrict_apply (measurable_snd hB), smul_eq_mul]
    congr 2
    ext p
    simp [and_comm]
  have hνb : ν.IsBoundedlyFinite := by
    rw [Measure.isBoundedlyFinite_iff_measurable]
    intro B hB hb
    rw [hν B hB]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hA₀p))
      (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (Metric.isBounded_ball.prod hb))
  have hrect : ∀ A B, MeasurableSet A → MeasurableSet B → Bornology.IsBounded B →
      μ (A ×ˢ B) = l A * ν B := by
    intro A B hA hB hb
    obtain ⟨c, h⟩ := fstMarginal_eq_smul l μ hμ hB hb
    have e1 : μ (A ×ˢ B) = c * l A := by
      rw [← fstMarginal_apply μ B hA, h, Measure.coe_nnreal_smul_apply]
    have e2 : μ (A₀ ×ˢ B) = c * l A₀ := by
      rw [← fstMarginal_apply μ B hA₀m, h, Measure.coe_nnreal_smul_apply]
    rw [hν B hB, e2, e1, ← mul_assoc ((l A₀)⁻¹), mul_comm ((l A₀)⁻¹) (c : ℝ≥0∞), mul_assoc,
      ENNReal.inv_mul_cancel hA₀p hA₀f, mul_one, mul_comm]
  have hrect' : ∀ A B, MeasurableSet A → MeasurableSet B → μ (A ×ˢ B) = l A * ν B := by
    intro A B hA hB
    have hmono : Monotone fun n ↦ B ∩ LocalizedSpace.seq S n := fun m n hmn ↦
      Set.inter_subset_inter_right _ (LocalizedSpace.monotone_seq hmn)
    have hU : ⋃ n, B ∩ LocalizedSpace.seq S n = B := by
      rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
    have hU' : ⋃ n, A ×ˢ (B ∩ LocalizedSpace.seq S n) = A ×ˢ B := by
      rw [← Set.prod_iUnion, hU]
    rw [← hU', Monotone.measure_iUnion (fun m n hmn ↦ Set.prod_mono subset_rfl (hmono hmn))]
    conv_rhs => rw [← hU, Monotone.measure_iUnion hmono, ENNReal.mul_iSup]
    exact iSup_congr fun n ↦ hrect A _ hA (hB.inter (LocalizedSpace.measurableSet_seq n))
      ((LocalizedSpace.isBounded_seq n).subset Set.inter_subset_right)
  have := Measure.sigmaFinite_of_isBoundedlyFinite ν
  exact ⟨ν, hνb, (Measure.prod_eq fun s t hs ht ↦ hrect' s t hs ht).symm⟩

end Theorem_2_6

section Rank

/-- A set of finite measure contains finitely many points of mass larger than `ε > 0`. -/
theorem finite_inter_of_lt_mass {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) {B A : Set X} (hB : μ B ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hA : ∀ s ∈ A, ε < μ {s}) : (B ∩ A).Finite := by
  by_contra hinf
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hε hB
  obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have : (N : ℝ≥0∞) * ε ≤ μ B := calc
    (N : ℝ≥0∞) * ε = ∑ _x ∈ t, ε := by simp [htc]
    _ ≤ ∑ x ∈ t, μ {x} := Finset.sum_le_sum fun x hx ↦ (hA x (ht (Finset.mem_coe.2 hx)).2).le
    _ = μ t := sum_measure_singleton
    _ ≤ μ B := measure_mono fun x hx ↦ (ht hx).1
  exact absurd hN (not_lt.mpr this)

/-- The rank of `x`: the number of elements of `A` below `x` for the relation `lt`. -/
noncomputable def relRank {X : Type*} (A : Set X) (lt : X → X → Prop) (x : X) : ℕ :=
  {y | y ∈ A ∧ lt y x}.ncard

variable {X : Type*} {A : Set X} {lt : X → X → Prop}

/-- For a strict order with finite lower sets, the rank is strictly increasing: `x` below `y`
in `A` gives a smaller rank to `x`. -/
theorem relRank_lt_of_lt (hirr : ∀ x, ¬ lt x x) (htr : ∀ x y z, lt x y → lt y z → lt x z)
    (hfin : ∀ x ∈ A, {y | y ∈ A ∧ lt y x}.Finite) {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : lt x y) : relRank A lt x < relRank A lt y := by
  have h1 := Set.ncard_insert_of_notMem
    (show x ∉ {y | y ∈ A ∧ lt y x} from fun h ↦ hirr x h.2) (hfin x hx)
  have hsub : insert x {y | y ∈ A ∧ lt y x} ⊆ {z | z ∈ A ∧ lt z y} :=
    Set.insert_subset ⟨hx, hxy⟩ fun z hz ↦ ⟨hz.1, htr _ _ _ hz.2 hxy⟩
  have h2 := Set.ncard_le_ncard hsub (hfin y hy)
  unfold relRank
  omega

/-- For a strict total order with finite lower sets, the rank is injective. -/
theorem relRank_injOn (hirr : ∀ x, ¬ lt x x) (htr : ∀ x y z, lt x y → lt y z → lt x z)
    (htri : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → lt x y ∨ lt y x)
    (hfin : ∀ x ∈ A, {y | y ∈ A ∧ lt y x}.Finite) : Set.InjOn (relRank A lt) A := by
  intro x hx y hy hxy
  by_contra hne
  rcases htri x hx y hy hne with h | h
  · exact (relRank_lt_of_lt hirr htr hfin hx hy h).ne hxy
  · exact (relRank_lt_of_lt hirr htr hfin hy hx h).ne hxy.symm

/-- For a strict total order with finite lower sets, an element of positive rank `n + 1` is
preceded by an element of rank `n`. -/
theorem exists_relRank_eq_of_succ (hirr : ∀ x, ¬ lt x x)
    (htr : ∀ x y z, lt x y → lt y z → lt x z)
    (htri : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → lt x y ∨ lt y x)
    (hfin : ∀ x ∈ A, {y | y ∈ A ∧ lt y x}.Finite) {x : X} (hx : x ∈ A) {n : ℕ}
    (hn : relRank A lt x = n + 1) : ∃ z ∈ A, relRank A lt z = n := by
  set P := {y | y ∈ A ∧ lt y x} with hP
  have hPf : P.Finite := hfin x hx
  have hPn : P.ncard = n + 1 := hn
  have hPne : P.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨z, hzP, hzmax⟩ := Set.exists_max_image P (relRank A lt) hPf hPne
  refine ⟨z, hzP.1, ?_⟩
  have hpred : {y | y ∈ A ∧ lt y z} = P \ {z} := by
    ext y
    constructor
    · rintro ⟨hyA, hyz⟩
      refine ⟨⟨hyA, htr _ _ _ hyz hzP.2⟩, fun h ↦ ?_⟩
      rw [Set.mem_singleton_iff.1 h] at hyz
      exact hirr z hyz
    · rintro ⟨hyP, hyz⟩
      refine ⟨hyP.1, ?_⟩
      rcases htri y hyP.1 z hzP.1 hyz with h | h
      · exact h
      · exact absurd (hzmax y hyP) (not_le.2 (relRank_lt_of_lt hirr htr hfin hzP.1 hyP.1 h))
  have := Set.ncard_sdiff_singleton_add_one hzP hPf
  have e : relRank A lt z = (P \ {z}).ncard := by
    unfold relRank
    rw [hpred]
  omega

/-- For a strict total order with finite lower sets, if some element has rank `n`, then every
rank `j ≤ n` is attained. -/
theorem exists_relRank_eq_of_le (hirr : ∀ x, ¬ lt x x)
    (htr : ∀ x y z, lt x y → lt y z → lt x z)
    (htri : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → lt x y ∨ lt y x)
    (hfin : ∀ x ∈ A, {y | y ∈ A ∧ lt y x}.Finite) :
    ∀ n, ∀ x ∈ A, relRank A lt x = n → ∀ j ≤ n, ∃ y ∈ A, relRank A lt y = j := by
  intro n
  induction n with
  | zero => intro x hx hxn j hj; exact ⟨x, hx, by omega⟩
  | succ n ih =>
    intro x hx hxn j hj
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · obtain ⟨z, hz, hzn⟩ := exists_relRank_eq_of_succ hirr htr htri hfin hx hxn
      exact ih z hz hzn j (by omega)
    · exact ⟨x, hx, hxn⟩

/-- The ranks of a strict total order with finite lower sets fill the initial segment of `ℕ` of
length the cardinality of the set. -/
theorem exists_relRank_eq_iff (hirr : ∀ x, ¬ lt x x)
    (htr : ∀ x y z, lt x y → lt y z → lt x z)
    (htri : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → lt x y ∨ lt y x)
    (hfin : ∀ x ∈ A, {y | y ∈ A ∧ lt y x}.Finite) (k : ℕ) :
    (∃ x ∈ A, relRank A lt x = k) ↔ (k : ℕ∞) < A.encard := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hsub : insert x {y | y ∈ A ∧ lt y x} ⊆ A := Set.insert_subset hx fun y hy ↦ hy.1
    have h1 := Set.encard_insert_of_notMem
      (show x ∉ {y | y ∈ A ∧ lt y x} from fun h ↦ hirr x h.2)
    have h2 := (hfin x hx).cast_ncard_eq
    have h3 := Set.encard_le_encard hsub
    rw [h1, ← h2] at h3
    show (({y | y ∈ A ∧ lt y x}.ncard : ℕ) : ℕ∞) < A.encard
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) h3
  · intro hk
    by_contra hne
    have hlt : ∀ x ∈ A, relRank A lt x < k := fun x hx ↦ by
      by_contra hge
      obtain ⟨y, hy, hyk⟩ :=
        exists_relRank_eq_of_le hirr htr htri hfin (relRank A lt x) x hx rfl k (by omega)
      exact hne ⟨y, hy, hyk⟩
    have hinj := relRank_injOn hirr htr htri hfin
    have hle : A.encard ≤ k := by
      rw [← hinj.encard_image]
      calc ((relRank A lt) '' A).encard ≤ ((Finset.range k : Finset ℕ) : Set ℕ).encard :=
            Set.encard_le_encard (by
              rintro _ ⟨x, hx, rfl⟩
              simpa using hlt x hx)
        _ = k := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
    exact absurd hk (not_lt.2 hle)

/-- Two extended naturals with the same natural numbers below them are equal. -/
theorem enat_eq_of_forall_lt_iff {x y : ℕ∞} (h : ∀ k : ℕ, (k : ℕ∞) < x ↔ (k : ℕ∞) < y) :
    x = y := by
  induction x using ENat.recTopCoe with
  | top =>
    induction y using ENat.recTopCoe with
    | top => rfl
    | coe n => exact absurd ((h n).1 (ENat.natCast_lt_top n)) (lt_irrefl _)
  | coe m =>
    induction y using ENat.recTopCoe with
    | top => exact absurd ((h m).2 (ENat.natCast_lt_top m)) (lt_irrefl _)
    | coe n =>
      have h1 := h m
      have h2 := h n
      simp only [Nat.cast_lt, lt_self_iff_false, false_iff, iff_false, not_lt] at h1 h2
      exact_mod_cast le_antisymm h2 h1

end Rank

section Atoms

variable {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- The points of `seq n` of mass larger than `1 / (n + 1)`. -/
def atomCell (μ : Measure S) (n : ℕ) : Set S :=
  {x | x ∈ LocalizedSpace.seq S n ∧ ((n : ℝ≥0∞) + 1)⁻¹ < μ {x}}

/-- The sets `atomCell μ n` increase with `n`. -/
theorem atomCell_mono (μ : Measure S) {m n : ℕ} (hmn : m ≤ n) : atomCell μ m ⊆ atomCell μ n :=
  fun _ hx ↦ ⟨LocalizedSpace.monotone_seq hmn hx.1, lt_of_le_of_lt
    (ENNReal.inv_le_inv.2 (add_le_add (Nat.cast_le.2 hmn) le_rfl)) hx.2⟩

/-- Every atom of `μ` (a point of positive mass) lies in `atomCell μ n` for some `n`. -/
theorem exists_mem_atomCell (μ : Measure S) {x : S} (hx : 0 < μ {x}) :
    ∃ n, x ∈ atomCell μ n := by
  obtain ⟨m, hm⟩ : ∃ m, x ∈ LocalizedSpace.seq S m :=
    Set.mem_iUnion.1 (by rw [LocalizedSpace.iUnion_seq]; trivial)
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hx.ne'
  refine ⟨max m k, LocalizedSpace.monotone_seq (le_max_left m k) hm, lt_of_le_of_lt ?_ hk⟩
  exact ENNReal.inv_le_inv.2 (le_trans (Nat.cast_le.2 (le_max_right m k)) le_self_add)

/-- The level of an atom: the first `n` with the atom in `atomCell μ n` (`0` off the atoms). -/
noncomputable def atomLevel (μ : Measure S) (x : S) : ℕ :=
  sInf {n | ¬ 0 < μ {x} ∨ x ∈ atomCell μ n}

/-- For an atom `x` of `μ`, its level is at most `n` exactly when `x` lies in `atomCell μ n`. -/
theorem atomLevel_le_iff (μ : Measure S) {x : S} (hx : 0 < μ {x}) (n : ℕ) :
    atomLevel μ x ≤ n ↔ x ∈ atomCell μ n := by
  have hne : {n | ¬ 0 < μ {x} ∨ x ∈ atomCell μ n}.Nonempty :=
    (exists_mem_atomCell μ hx).imp fun n hn ↦ Or.inr hn
  constructor
  · intro h
    rcases Nat.sInf_mem hne with h' | h'
    · exact absurd hx h'
    · exact atomCell_mono μ h h'
  · intro h
    exact Nat.sInf_le (Or.inr h)

/-- The order on atoms: by level, then by the real code `φ`. -/
def AtomLt (φ : S → ℝ) (μ : Measure S) (y x : S) : Prop :=
  atomLevel μ y < atomLevel μ x ∨ (atomLevel μ y = atomLevel μ x ∧ φ y < φ x)

/-- The order `AtomLt` is irreflexive. -/
theorem atomLt_irrefl (φ : S → ℝ) (μ : Measure S) (x : S) : ¬ AtomLt φ μ x x := by
  rintro (h | h)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h.2

/-- The order `AtomLt` is transitive. -/
theorem atomLt_trans (φ : S → ℝ) (μ : Measure S) (x y z : S) (h1 : AtomLt φ μ x y)
    (h2 : AtomLt φ μ y z) : AtomLt φ μ x z := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

/-- For an injective code `φ`, any two distinct points are comparable for `AtomLt`. -/
theorem atomLt_total {φ : S → ℝ} (hφ : Function.Injective φ) (μ : Measure S) (x y : S)
    (hxy : x ≠ y) : AtomLt φ μ x y ∨ AtomLt φ μ y x := by
  rcases lt_trichotomy (atomLevel μ x) (atomLevel μ y) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne (fun e ↦ hxy (hφ e)) with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

/-- For a boundedly finite measure, each atom has only finitely many atoms below it for
`AtomLt`. -/
theorem atomLt_finite [MeasurableSingletonClass S] (φ : S → ℝ) (μ : Measure S)
    [μ.IsBoundedlyFinite] (x : S) :
    {y | y ∈ {y | 0 < μ {y}} ∧ AtomLt φ μ y x}.Finite := by
  set n := atomLevel μ x
  refine (finite_inter_of_lt_mass μ (B := LocalizedSpace.seq S n)
    (A := {y | ((n : ℝ≥0∞) + 1)⁻¹ < μ {y}})
    (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq n)).ne
    (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩))
    fun s hs ↦ hs).subset ?_
  rintro y ⟨hy, hyx⟩
  have hle : atomLevel μ y ≤ n := by
    rcases hyx with h | ⟨h, -⟩ <;> omega
  exact (atomLevel_le_iff μ hy n).1 hle

/-- The enumeration of the atoms of `μ` by their rank for `AtomLt`. -/
noncomputable def atomEnum (φ : S → ℝ) (μ : Measure S) (k : ℕ) : Unit ⊕ S :=
  open Classical in
  if h : ∃ x, x ∈ {x | 0 < μ {x}} ∧ relRank {x | 0 < μ {x}} (AtomLt φ μ) x = k then
    Sum.inr h.choose else Sum.inl ()

/-- The enumeration of the atoms is injective on an initial segment of length the number of
atoms, and reaches exactly the atoms; the `k`-th atom is the atom of rank `k`. -/
theorem atomEnum_spec [MeasurableSingletonClass S] {φ : S → ℝ} (hφ : Function.Injective φ)
    (μ : Measure S) [μ.IsBoundedlyFinite] :
    (∀ k, (∃ s, atomEnum φ μ k = Sum.inr s) ↔ (k : ℕ∞) < {x | 0 < μ {x}}.encard) ∧
    Set.InjOn (atomEnum φ μ) {k | (k : ℕ∞) < {x | 0 < μ {x}}.encard} ∧
    (∀ s, 0 < μ {s} ↔ ∃ k, atomEnum φ μ k = Sum.inr s) ∧
    (∀ k s, atomEnum φ μ k = Sum.inr s ↔
      (0 < μ {s} ∧ relRank {x | 0 < μ {x}} (AtomLt φ μ) s = k)) := by
  classical
  have hirr := atomLt_irrefl φ μ
  have htr := atomLt_trans φ μ
  have htri : ∀ x ∈ {x | 0 < μ {x}}, ∀ y ∈ {x | 0 < μ {x}}, x ≠ y →
      AtomLt φ μ x y ∨ AtomLt φ μ y x := fun x _ y _ ↦ atomLt_total hφ μ x y
  have hfin : ∀ x ∈ {x | 0 < μ {x}}, {y | y ∈ {x | 0 < μ {x}} ∧ AtomLt φ μ y x}.Finite :=
    fun x _ ↦ atomLt_finite φ μ x
  have hinj := relRank_injOn hirr htr htri hfin
  have key : ∀ k s, atomEnum φ μ k = Sum.inr s ↔
      (0 < μ {s} ∧ relRank {x | 0 < μ {x}} (AtomLt φ μ) s = k) := by
    intro k s
    unfold atomEnum
    split_ifs with h
    · rw [Sum.inr.injEq]
      constructor
      · rintro rfl
        exact h.choose_spec
      · rintro ⟨hs, hsk⟩
        exact hinj h.choose_spec.1 hs (h.choose_spec.2.trans hsk.symm)
    · simp only [false_iff]
      exact fun hs ↦ h ⟨s, hs⟩
  have hact : ∀ k, (∃ s, atomEnum φ μ k = Sum.inr s) ↔ (k : ℕ∞) < {x | 0 < μ {x}}.encard := by
    intro k
    rw [← exists_relRank_eq_iff hirr htr htri hfin k]
    simp only [key]
    rfl
  refine ⟨hact, ?_, fun s ↦ ?_, key⟩
  · intro i hi j hj hij
    obtain ⟨s, hs⟩ := (hact i).2 hi
    have hs' : atomEnum φ μ j = Sum.inr s := hij ▸ hs
    exact ((key i s).1 hs).2.symm.trans ((key j s).1 hs').2
  · constructor
    · intro hs
      exact ⟨_, (key _ s).2 ⟨hs, rfl⟩⟩
    · rintro ⟨k, hk⟩
      exact ((key k s).1 hk).1

variable [MeasurableEq S]

/-- The level of a point, as a function of the pair (locally finite measure, point), is
measurable. -/
theorem measurable_atomLevel :
    Measurable fun p : BoundedlyFiniteMeasure S × S ↦ atomLevel p.1.1 p.2 := by
  classical
  have hp : ∀ p : BoundedlyFiniteMeasure S × S, ∃ n, ¬ 0 < p.1.1 {p.2} ∨ p.2 ∈ atomCell p.1.1 n :=
    fun p ↦ by
      by_cases h : 0 < p.1.1 {p.2}
      · exact (exists_mem_atomCell p.1.1 h).imp fun n hn ↦ Or.inr hn
      · exact ⟨0, Or.inl h⟩
  have hm : ∀ n, MeasurableSet
      {p : BoundedlyFiniteMeasure S × S | ¬ 0 < p.1.1 {p.2} ∨ p.2 ∈ atomCell p.1.1 n} := fun n ↦
    (measurable_apply_singleton measurableSet_Ioi).compl.union
      ((measurable_snd (LocalizedSpace.measurableSet_seq n)).inter
        (measurable_apply_singleton measurableSet_Ioi))
  have e : (fun p : BoundedlyFiniteMeasure S × S ↦ atomLevel p.1.1 p.2) =
      fun p ↦ Nat.find (hp p) := by
    funext p
    exact le_antisymm (Nat.sInf_le (Nat.find_spec (hp p)))
      (Nat.find_min' (hp p) (Nat.sInf_mem (hp p)))
  rw [e]
  exact measurable_find hp hm

/-- For a measurable code `φ`, the set of triples `(μ, x, y)` with `y` below `x` for the order
`AtomLt φ μ` is measurable. -/
theorem measurableSet_atomLt {φ : S → ℝ} (hφ : Measurable φ) :
    MeasurableSet {q : (BoundedlyFiniteMeasure S × S) × S | AtomLt φ q.1.1.1 q.2 q.1.2} := by
  have hy : Measurable fun q : (BoundedlyFiniteMeasure S × S) × S ↦ atomLevel q.1.1.1 q.2 :=
    measurable_atomLevel.comp (measurable_fst.fst.prodMk measurable_snd)
  have hx : Measurable fun q : (BoundedlyFiniteMeasure S × S) × S ↦ atomLevel q.1.1.1 q.1.2 :=
    measurable_atomLevel.comp measurable_fst
  have hlt : MeasurableSet {q : (BoundedlyFiniteMeasure S × S) × S |
      atomLevel q.1.1.1 q.2 < atomLevel q.1.1.1 q.1.2} := by
    have : {q : (BoundedlyFiniteMeasure S × S) × S |
        atomLevel q.1.1.1 q.2 < atomLevel q.1.1.1 q.1.2} =
        ⋃ m : ℕ, (fun q : (BoundedlyFiniteMeasure S × S) × S ↦ atomLevel q.1.1.1 q.2) ⁻¹' {m} ∩
          (fun q : (BoundedlyFiniteMeasure S × S) × S ↦ atomLevel q.1.1.1 q.1.2) ⁻¹' Set.Ioi m := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_Ioi]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨m, h1, h2⟩ ↦ h1 ▸ h2⟩
    rw [this]
    exact MeasurableSet.iUnion fun m ↦
      (hy (measurableSet_singleton m)).inter (hx MeasurableSet.of_discrete)
  have heq : MeasurableSet {q : (BoundedlyFiniteMeasure S × S) × S |
      atomLevel q.1.1.1 q.2 = atomLevel q.1.1.1 q.1.2} := by
    have : {q : (BoundedlyFiniteMeasure S × S) × S |
        atomLevel q.1.1.1 q.2 = atomLevel q.1.1.1 q.1.2} =
        ⋃ m : ℕ, (fun q : (BoundedlyFiniteMeasure S × S) × S ↦ atomLevel q.1.1.1 q.2) ⁻¹' {m} ∩
          (fun q : (BoundedlyFiniteMeasure S × S) × S ↦ atomLevel q.1.1.1 q.1.2) ⁻¹' {m} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨_, rfl, h.symm⟩, fun ⟨m, h1, h2⟩ ↦ h1.trans h2.symm⟩
    rw [this]
    exact MeasurableSet.iUnion fun m ↦
      (hy (measurableSet_singleton m)).inter (hx (measurableSet_singleton m))
  have hφlt : MeasurableSet {q : (BoundedlyFiniteMeasure S × S) × S | φ q.2 < φ q.1.2} :=
    measurableSet_lt (hφ.comp measurable_snd) (hφ.comp measurable_fst.snd)
  exact hlt.union (heq.inter hφlt)

/-- The set of pairs `(μ, x)` with `x` an atom of `μ` of rank `k` is measurable. -/
theorem measurableSet_atomRank {φ : S → ℝ} (hφ : Measurable φ) (k : ℕ) :
    MeasurableSet {p : BoundedlyFiniteMeasure S × S | 0 < p.1.1 {p.2} ∧
      relRank {x | 0 < p.1.1 {x}} (AtomLt φ p.1.1) p.2 = k} := by
  have := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := S)
  have hE : MeasurableSet {q : (BoundedlyFiniteMeasure S × S) × S |
      AtomLt φ q.1.1.1 q.2 q.1.2 ∧ q.1.1.1 {q.2} ≠ 0} :=
    (measurableSet_atomLt hφ).inter
      (measurable_apply_singleton.comp (measurable_fst.fst.prodMk measurable_snd)
        (measurableSet_singleton 0)).compl
  have hf : Measurable (Function.uncurry fun (p : BoundedlyFiniteMeasure S × S) (y : S) ↦
      {y | AtomLt φ p.1.1 y p.2 ∧ p.1.1 {y} ≠ 0}.indicator (fun y ↦ (p.1.1 {y})⁻¹) y) := by
    have : (Function.uncurry fun (p : BoundedlyFiniteMeasure S × S) (y : S) ↦
        {y | AtomLt φ p.1.1 y p.2 ∧ p.1.1 {y} ≠ 0}.indicator (fun y ↦ (p.1.1 {y})⁻¹) y) =
        {q : (BoundedlyFiniteMeasure S × S) × S | AtomLt φ q.1.1.1 q.2 q.1.2 ∧
          q.1.1.1 {q.2} ≠ 0}.indicator (fun q ↦ (q.1.1.1 {q.2})⁻¹) := by
      funext q
      rfl
    rw [this]
    exact (measurable_apply_singleton.comp (measurable_fst.fst.prodMk measurable_snd)).inv.indicator
      hE
  have hR : Measurable fun p : BoundedlyFiniteMeasure S × S ↦
      ∫⁻ y, {y | AtomLt φ p.1.1 y p.2 ∧ p.1.1 {y} ≠ 0}.indicator (fun y ↦ (p.1.1 {y})⁻¹) y
        ∂p.1.1 :=
    hf.lintegral_kernel_prod_right
      (κ := (BoundedlyFiniteMeasure.evalKernel (S := S)).comap Prod.fst measurable_fst)
  have e : {p : BoundedlyFiniteMeasure S × S | 0 < p.1.1 {p.2} ∧
      relRank {x | 0 < p.1.1 {x}} (AtomLt φ p.1.1) p.2 = k} =
      {p : BoundedlyFiniteMeasure S × S | 0 < p.1.1 {p.2}} ∩
        (fun p : BoundedlyFiniteMeasure S × S ↦
          ∫⁻ y, {y | AtomLt φ p.1.1 y p.2 ∧ p.1.1 {y} ≠ 0}.indicator
            (fun y ↦ (p.1.1 {y})⁻¹) y ∂p.1.1) ⁻¹' {(k : ℝ≥0∞)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    refine and_congr_right fun _ ↦ ?_
    have := p.1.2
    have := Measure.sigmaFinite_of_isBoundedlyFinite p.1.1
    set B := {y | AtomLt φ p.1.1 y p.2}
    have hset : {y | y ∈ {x | 0 < p.1.1 {x}} ∧ AtomLt φ p.1.1 y p.2} =
        B ∩ {y | p.1.1 {y} ≠ 0} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, B, pos_iff_ne_zero]
      exact and_comm
    have hfinset : (B ∩ {y | p.1.1 {y} ≠ 0}).Finite := hset ▸ atomLt_finite φ p.1.1 p.2
    have hcnt := count_inter_eq_lintegral p.1.1 hfinset.countable (fun x ↦
      (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded Bornology.isBounded_singleton).ne)
    rw [Measure.count_apply_finite _ hfinset] at hcnt
    have hr : relRank {x | 0 < p.1.1 {x}} (AtomLt φ p.1.1) p.2 = hfinset.toFinset.card := by
      unfold relRank
      rw [hset, Set.ncard_eq_toFinset_card _ hfinset]
    rw [hr]
    change _ ↔ ∫⁻ y, (B ∩ {y | p.1.1 {y} ≠ 0}).indicator (fun y ↦ (p.1.1 {y})⁻¹) y ∂p.1.1 = k
    rw [← hcnt]
    exact_mod_cast Iff.rfl
  rw [e]
  exact (measurable_apply_singleton measurableSet_Ioi).inter (hR (measurableSet_singleton _))

/-- Existence of an atom satisfying a jointly measurable condition is a measurable event. -/
theorem measurableSet_exists_atom {P : Set (BoundedlyFiniteMeasure S × S)} (hP : MeasurableSet P) :
    MeasurableSet {μ : BoundedlyFiniteMeasure S | ∃ x, 0 < μ.1 {x} ∧ (μ, x) ∈ P} := by
  have := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := S)
  have hE : MeasurableSet {p : BoundedlyFiniteMeasure S × S | 0 < p.1.1 {p.2} ∧ p ∈ P} :=
    (measurable_apply_singleton measurableSet_Ioi).inter hP
  have hm : Measurable fun μ : BoundedlyFiniteMeasure S ↦
      μ.1 (Prod.mk μ ⁻¹' {p : BoundedlyFiniteMeasure S × S | 0 < p.1.1 {p.2} ∧ p ∈ P}) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
      (κ := BoundedlyFiniteMeasure.evalKernel (S := S)) hE
  have e : {μ : BoundedlyFiniteMeasure S | ∃ x, 0 < μ.1 {x} ∧ (μ, x) ∈ P} =
      (fun μ : BoundedlyFiniteMeasure S ↦
        μ.1 (Prod.mk μ ⁻¹' {p : BoundedlyFiniteMeasure S × S | 0 < p.1.1 {p.2} ∧ p ∈ P})) ⁻¹'
          {0}ᶜ := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, hxP⟩ h0
      have hmem : x ∈ Prod.mk μ ⁻¹' {p : BoundedlyFiniteMeasure S × S | 0 < p.1.1 {p.2} ∧ p ∈ P} :=
        ⟨hx, hxP⟩
      exact hx.ne' (measure_mono_null (Set.singleton_subset_iff.2 hmem) h0)
    · intro h
      by_contra hne
      simp only [not_exists, not_and] at hne
      apply h
      have : Prod.mk μ ⁻¹' {p : BoundedlyFiniteMeasure S × S | 0 < p.1.1 {p.2} ∧ p ∈ P} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h' ↦ hne x h'.1 h'.2
      rw [this, measure_empty]
  rw [e]
  exact hm (measurableSet_singleton 0).compl

variable [MeasurableSingletonClass S]

/-- For each `k`, the set of measures with more than `k` atoms is measurable. -/
theorem measurableSet_lt_card {φ : S → ℝ} (hφ : Measurable φ) (hφi : Function.Injective φ)
    (k : ℕ) : MeasurableSet {μ : BoundedlyFiniteMeasure S | (k : ℕ∞) < {x | 0 < μ.1 {x}}.encard} := by
  have e : {μ : BoundedlyFiniteMeasure S | (k : ℕ∞) < {x | 0 < μ.1 {x}}.encard} =
      {μ : BoundedlyFiniteMeasure S | ∃ x, 0 < μ.1 {x} ∧ (μ, x) ∈
        {p : BoundedlyFiniteMeasure S × S | 0 < p.1.1 {p.2} ∧
          relRank {x | 0 < p.1.1 {x}} (AtomLt φ p.1.1) p.2 = k}} := by
    ext μ
    have := μ.2
    simp only [Set.mem_ofPred_eq]
    rw [← exists_relRank_eq_iff (atomLt_irrefl φ μ.1) (atomLt_trans φ μ.1)
      (fun x _ y _ ↦ atomLt_total hφi μ.1 x y) (fun x _ ↦ atomLt_finite φ μ.1 x) k]
    constructor
    · rintro ⟨x, hx, hk⟩
      exact ⟨x, hx, hx, hk⟩
    · rintro ⟨x, hx, -, hk⟩
      exact ⟨x, hx, hk⟩
  rw [e]
  exact measurableSet_exists_atom (measurableSet_atomRank hφ k)

/-- The number of atoms depends measurably on the measure. -/
theorem measurable_encard_atoms {φ : S → ℝ} (hφ : Measurable φ) (hφi : Function.Injective φ) :
    Measurable fun μ : BoundedlyFiniteMeasure S ↦ {x | 0 < μ.1 {x}}.encard := by
  refine measurable_to_countable' fun e ↦ ?_
  have : (fun μ : BoundedlyFiniteMeasure S ↦ {x | 0 < μ.1 {x}}.encard) ⁻¹' {e} =
      ⋂ k : ℕ, {μ : BoundedlyFiniteMeasure S |
        (k : ℕ∞) < {x | 0 < μ.1 {x}}.encard ↔ (k : ℕ∞) < e} := by
    ext μ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h k ↦ by rw [h], enat_eq_of_forall_lt_iff⟩
  rw [this]
  refine MeasurableSet.iInter fun k ↦ ?_
  by_cases hc : (k : ℕ∞) < e
  · simp only [hc, iff_true]
    exact measurableSet_lt_card hφ hφi k
  · simp only [hc, iff_false]
    exact (measurableSet_lt_card hφ hφi k).compl

/-- The position of the `k`-th atom depends measurably on the measure. -/
theorem measurable_atomEnum {φ : S → ℝ} (hφ : Measurable φ) (hφi : Function.Injective φ)
    (k : ℕ) : Measurable fun μ : BoundedlyFiniteMeasure S ↦ atomEnum φ μ.1 k := by
  intro T hT
  obtain ⟨h1, h2⟩ := hT
  have e : (fun μ : BoundedlyFiniteMeasure S ↦ atomEnum φ μ.1 k) ⁻¹' T =
      ({μ : BoundedlyFiniteMeasure S | (k : ℕ∞) < {x | 0 < μ.1 {x}}.encard}ᶜ ∩
        {_μ | Sum.inl () ∈ T}) ∪
      {μ : BoundedlyFiniteMeasure S | ∃ x, 0 < μ.1 {x} ∧ (μ, x) ∈
        {p : BoundedlyFiniteMeasure S × S | 0 < p.1.1 {p.2} ∧
          relRank {x | 0 < p.1.1 {x}} (AtomLt φ p.1.1) p.2 = k} ∩
        (Prod.snd ⁻¹' (Sum.inr ⁻¹' T))} := by
    ext μ
    have := μ.2
    obtain ⟨hact, -, -, key⟩ := atomEnum_spec hφi μ.1
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
    rcases h : atomEnum φ μ.1 k with u | s
    · have hna : ¬ (k : ℕ∞) < {x | 0 < μ.1 {x}}.encard := fun hk ↦ by
        obtain ⟨s, hs⟩ := (hact k).2 hk
        rw [h] at hs
        cases hs
      constructor
      · intro hT'
        exact Or.inl ⟨hna, hT'⟩
      · rintro (⟨-, hT'⟩ | ⟨x, -, ⟨hx, hxk⟩, -⟩)
        · exact hT'
        · have := (key k x).2 ⟨hx, hxk⟩
          rw [h] at this
          cases this
    · have hs := (key k s).1 h
      have ha : (k : ℕ∞) < {x | 0 < μ.1 {x}}.encard := (hact k).1 ⟨s, h⟩
      constructor
      · intro hT'
        exact Or.inr ⟨s, hs.1, hs, hT'⟩
      · rintro (⟨hna, -⟩ | ⟨x, -, ⟨hx, hxk⟩, hxT⟩)
        · exact absurd ha hna
        · have := (key k x).2 ⟨hx, hxk⟩
          rw [h, Sum.inr.injEq] at this
          rw [this]
          exact hxT
  rw [e]
  exact ((measurableSet_lt_card hφ hφi k).compl.inter (MeasurableSet.const _)).union
    (measurableSet_exists_atom ((measurableSet_atomRank hφ k).inter (measurable_snd h2)))

/-- The mass of the `k`-th atom depends measurably on the measure. -/
theorem measurable_atomMass {φ : S → ℝ} (hφ : Measurable φ) (hφi : Function.Injective φ)
    (k : ℕ) : Measurable fun μ : BoundedlyFiniteMeasure S ↦
      Sum.elim (fun _ : Unit ↦ (0 : ℝ≥0)) (fun s ↦ (μ.1 {s}).toNNReal) (atomEnum φ μ.1 k) := by
  intro U hU
  have e : (fun μ : BoundedlyFiniteMeasure S ↦
      Sum.elim (fun _ : Unit ↦ (0 : ℝ≥0)) (fun s ↦ (μ.1 {s}).toNNReal) (atomEnum φ μ.1 k)) ⁻¹' U =
      ({μ : BoundedlyFiniteMeasure S | (k : ℕ∞) < {x | 0 < μ.1 {x}}.encard}ᶜ ∩
        {_μ | (0 : ℝ≥0) ∈ U}) ∪
      {μ : BoundedlyFiniteMeasure S | ∃ x, 0 < μ.1 {x} ∧ (μ, x) ∈
        {p : BoundedlyFiniteMeasure S × S | 0 < p.1.1 {p.2} ∧
          relRank {x | 0 < p.1.1 {x}} (AtomLt φ p.1.1) p.2 = k} ∩
        {p : BoundedlyFiniteMeasure S × S | (p.1.1 {p.2}).toNNReal ∈ U}} := by
    ext μ
    have := μ.2
    obtain ⟨hact, -, -, key⟩ := atomEnum_spec hφi μ.1
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
    rcases h : atomEnum φ μ.1 k with u | s
    · have hna : ¬ (k : ℕ∞) < {x | 0 < μ.1 {x}}.encard := fun hk ↦ by
        obtain ⟨s, hs⟩ := (hact k).2 hk
        rw [h] at hs
        cases hs
      simp only [Sum.elim_inl]
      constructor
      · intro hU'
        exact Or.inl ⟨hna, hU'⟩
      · rintro (⟨-, hU'⟩ | ⟨x, -, ⟨hx, hxk⟩, -⟩)
        · exact hU'
        · have := (key k x).2 ⟨hx, hxk⟩
          rw [h] at this
          cases this
    · have hs := (key k s).1 h
      have ha : (k : ℕ∞) < {x | 0 < μ.1 {x}}.encard := (hact k).1 ⟨s, h⟩
      simp only [Sum.elim_inr]
      constructor
      · intro hU'
        exact Or.inr ⟨s, hs.1, hs, hU'⟩
      · rintro (⟨hna, -⟩ | ⟨x, -, ⟨hx, hxk⟩, hxU⟩)
        · exact absurd ha hna
        · have := (key k x).2 ⟨hx, hxk⟩
          rw [h, Sum.inr.injEq] at this
          rw [this]
          exact hxU
  rw [e]
  exact ((measurableSet_lt_card hφ hφi k).compl.inter (MeasurableSet.const _)).union
    (measurableSet_exists_atom ((measurableSet_atomRank hφ k).inter
      (measurable_apply_singleton.ennreal_toNNReal hU)))

omit [MeasurableSingletonClass S] in
/-- Restriction of a locally finite measure to the complement of its atoms is measurable. -/
theorem measurable_restrict_nonatoms (f : BoundedlyFiniteMeasure S → BoundedlyFiniteMeasure S)
    (hf : ∀ μ, (f μ).1 = μ.1.restrict {s | 0 < μ.1 {s}}ᶜ) : Measurable f := by
  rw [BoundedlyFiniteMeasure.measurable_iff]
  intro B hB _
  have e : (fun μ ↦ (f μ).1 B) = fun μ : BoundedlyFiniteMeasure S ↦ μ.1 (B ∩ {x | μ.1 {x} = 0}) := by
    funext μ
    rw [hf, Measure.restrict_apply hB]
    congr 2
    ext x
    simp
  rw [e]
  exact measurable_apply_inter_null hB

end Atoms

end Kallenberg.Internal.Measure
