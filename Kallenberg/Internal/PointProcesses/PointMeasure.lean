/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto

/-! # Point measures, sums of Dirac masses, and maps on the space of measures

Lemmas on point measures of a localized space: they are the boundedly finite sums of Dirac masses,
and they form a measurable set of measures. Measurability of the restriction and of the
multiplication by a constant, as maps on the space of measures. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-! ### Maps on the space of measures -/

/-- The multiplication by a constant is a measurable map on the space of measures. -/
lemma measurable_smul_measure {S : Type*} [MeasurableSpace S] (c : ℝ≥0∞) :
    Measurable fun μ : Measure S ↦ c • μ := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  simp_rw [Measure.smul_apply, smul_eq_mul]
  exact measurable_const.mul (Measure.measurable_coe hB)

/-- Scalar multiplication of a fixed measure by a nonnegative real is measurable in the scalar. -/
lemma measurable_nnreal_smul_measure {S : Type*} [MeasurableSpace S] {μ : Measure S} :
    Measurable fun a : ℝ≥0 => (a : ℝ≥0∞) • μ := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hfun : (fun a : ℝ≥0 => ((a : ℝ≥0∞) • μ) B) = fun a : ℝ≥0 => (a : ℝ≥0∞) * μ B := by
    funext a
    rw [Measure.smul_apply, smul_eq_mul]
  rw [hfun]
  exact measurable_coe_nnreal_ennreal.mul measurable_const

/-! ### Sums of Dirac masses -/

/-- An indexed sum of numbers equal to `0` or `1` is a natural number when its total is finite. -/
lemma exists_natCast_eq_tsum_of_zero_or_one {ι : Type*} {a : ι → ℝ≥0∞} (h01 : ∀ i, a i = 0 ∨ a i = 1)
    (h : ∑' i, a i ≠ ∞) : ∃ n : ℕ, ∑' i, a i = n := by
  have ha : ∑' i, a i = ({i | a i = 1} : Set ι).encard := by
    rw [← ENNReal.tsum_set_one, tsum_subtype {i | a i = 1} fun _ ↦ (1 : ℝ≥0∞)]
    refine tsum_congr fun i ↦ ?_
    rcases h01 i with hi | hi <;> simp [Set.indicator, hi]
  have hfin : ({i | a i = 1} : Set ι).Finite := by
    rw [← Set.encard_lt_top_iff, ← ENat.toENNReal_lt_top, ← ha]
    exact h.lt_top
  refine ⟨({i | a i = 1} : Set ι).ncard, ?_⟩
  rw [ha]
  simpa using congrArg ENat.toENNReal hfin.cast_ncard_eq.symm

/-- The mass of a set under a countable sum of Dirac masses is the number of points in this set. -/
lemma sum_dirac_apply_eq_encard {S : Type*} [MeasurableSpace S] {ι : Type*} [Countable ι]
    (s : ι → S) {B : Set S} (hB : MeasurableSet B) :
    (Measure.sum fun i ↦ Measure.dirac (s i)) B = ({i | s i ∈ B} : Set ι).encard := by
  rw [Measure.sum_apply_of_countable (fun i ↦ Measure.dirac (s i)) B]
  have h : ∀ i, (Measure.dirac (s i)) B =
      ({i | s i ∈ B} : Set ι).indicator (fun _ ↦ (1 : ℝ≥0∞)) i := by
    intro i
    rw [Measure.dirac_apply' _ hB]
    by_cases hi : s i ∈ B <;> simp [hi]
  simp_rw [h]
  rw [← tsum_subtype]
  exact ENNReal.tsum_set_one _

/-- The mass of a set under a finite sum of Dirac masses is the number of points in this set. -/
lemma finset_sum_dirac_apply_eq_ncard {S : Type*} [MeasurableSpace S] {n : ℕ} (y : Fin n → S)
    {B : Set S} (hB : MeasurableSet B) :
    (∑ i, Measure.dirac (y i)) B = (Set.ncard {i | y i ∈ B} : ℝ≥0∞) := by
  rw [← Measure.sum_fintype, sum_dirac_apply_eq_encard y hB,
    ← (Set.toFinite {i | y i ∈ B}).cast_ncard_eq, ENat.toENNReal_coe]

/-- A countable sum of Dirac masses which is finite on bounded sets is a point measure. -/
lemma isPointMeasure_sum_dirac {S : Type*} [MeasurableSpace S] [Bornology S]
    {ι : Type*} [Countable ι] (s : ι → S)
    (hbf : (Measure.sum fun i ↦ Measure.dirac (s i)).IsBoundedlyFinite) :
    (Measure.sum fun i ↦ Measure.dirac (s i)).IsPointMeasure := by
  intro B hB hb
  have hfin : ({i | s i ∈ B} : Set ι).Finite := by
    rw [← Set.encard_lt_top_iff, ← ENat.toENNReal_lt_top, ← sum_dirac_apply_eq_encard s hB]
    exact hbf.measure_lt_top_of_isBounded hb
  refine ⟨({i | s i ∈ B} : Set ι).ncard, ?_⟩
  rw [sum_dirac_apply_eq_encard s hB]
  simpa using congrArg ENat.toENNReal hfin.cast_ncard_eq.symm

/-- The sum of the Dirac masses at a countable family of points depends measurably on the points. -/
lemma measurable_sum_dirac {T : Type*} [MeasurableSpace T] {ι : Type*} [Countable ι] :
    Measurable (fun t : ι → T ↦ Measure.sum fun i ↦ Measure.dirac (t i)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  simp_rw [Measure.sum_apply _ hB, Measure.dirac_apply' _ hB]
  exact Measurable.tsum fun i ↦ measurable_const.indicator ((measurable_pi_apply i) hB)

/-- A boundedly finite point measure on a localized Borel space is a countable sum of Dirac masses.
-/
lemma exists_sum_dirac_of_isPointMeasure {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {μ : Measure S} (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure) :
    ∃ (ι : Type) (_ : Countable ι) (s : ι → S),
      Measure.sum (fun i ↦ Measure.dirac (s i)) = μ := by
  classical
  let μ' : BoundedlyFiniteMeasure S := ⟨μ, hbf⟩
  obtain ⟨D, hD0, hDn⟩ := (Kallenberg.isPointMeasure_iff_atomicDecomposition μ').1 hpt
  let m : ℕ → ℕ := fun k ↦ if h : (k : ℕ∞) < D.card then (hDn k h).choose else 0
  have hm_eq : ∀ k : ℕ, (k : ℕ∞) < D.card → D.mass k = (m k : ℝ≥0) := by
    intro k hk
    change D.mass k = ((if h : (k : ℕ∞) < D.card then (hDn k h).choose else 0 : ℕ) : ℝ≥0)
    rw [dite_eq_left hk]
    exact (hDn k hk).choose_spec.2
  have hm_zero : ∀ k : ℕ, ¬ ((k : ℕ∞) < D.card) → m k = 0 := fun k hk ↦ dite_eq_right hk
  let ι := Σ k : ℕ, Fin (m k)
  have hpos : ∀ p : ι, ∃ s : S, D.position p.1 = Sum.inr s := by
    intro p
    refine (D.position_active p.1).2 ?_
    by_contra hk
    have hlt : (p.2 : ℕ) < m p.1 := p.2.2
    have h0 := hm_zero p.1 hk
    omega
  choose s hs_spec using hpos
  refine ⟨ι, inferInstance, s, ?_⟩
  have hsum_eq : Measure.sum (fun p : ι ↦ Measure.dirac (s p)) =
      Measure.sum (fun k : ℕ ↦ Measure.sum (fun j : Fin (m k) ↦ Measure.dirac (s ⟨k, j⟩))) := by
    ext B hB
    rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
    simp_rw [Measure.sum_apply _ hB]
    exact ENNReal.tsum_sigma (fun (k : ℕ) (j : Fin (m k)) ↦ (Measure.dirac (s ⟨k, j⟩)) B)
  rw [hsum_eq]
  have hrow : ∀ k : ℕ,
      Measure.sum (fun j : Fin (m k) ↦ Measure.dirac (s ⟨k, j⟩)) =
        Sum.elim (fun _ : Unit ↦ (0 : Measure S))
          (fun x : S ↦ (D.mass k : ℝ≥0∞) • Measure.dirac x) (D.position k) := by
    intro k
    by_cases hk : (k : ℕ∞) < D.card
    · obtain ⟨x, hx⟩ := (D.position_active k).2 hk
      have hval : ∀ j : Fin (m k), s ⟨k, j⟩ = x := fun j ↦
        (Sum.inr.inj (hx.symm.trans (hs_spec ⟨k, j⟩))).symm
      simp_rw [hval]
      rw [Measure.sum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hx, Sum.elim_inr,
        hm_eq k hk]
      ext B hB
      simp [Measure.smul_apply, nsmul_eq_mul]
    · have hfin : IsEmpty (Fin (m k)) := by rw [hm_zero k hk]; infer_instance
      have hinner : Measure.sum (fun j : Fin (m k) ↦ Measure.dirac (s ⟨k, j⟩)) = 0 := by
        rw [Measure.sum_fintype]
        simp
      rw [hinner]
      cases hDpos : D.position k with
      | inl u => simp [D.mass_zero k hk]
      | inr x => exact absurd ((D.position_active k).1 ⟨x, hDpos⟩) hk
  simp_rw [hrow]
  have hdecomp := D.decompose
  rw [hD0, zero_add] at hdecomp
  exact D.atomic_eq_sum.symm.trans hdecomp.symm

/-! ### Point measures -/

/-- A point measure on a localized space is finite on bounded sets. -/
lemma isBoundedlyFinite_of_isPointMeasure {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {μ : Measure S} (hμ : μ.IsPointMeasure) : μ.IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_seq]
  intro n
  obtain ⟨k, hk⟩ := hμ (LocalizedSpace.seq S n) (LocalizedSpace.measurableSet_seq n)
    (LocalizedSpace.isBounded_seq n)
  rw [hk]
  exact ENNReal.coe_lt_top

/-- The point measures on a localized Borel space form a measurable set of measures. -/
lemma measurableSet_isPointMeasure {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] :
    MeasurableSet {μ : Measure S | μ.IsPointMeasure} := by
  have hEq : {μ : Measure S | μ.IsPointMeasure} =
      BoundedlyFiniteMeasure.toMeasure '' {μ : BoundedlyFiniteMeasure S | μ.1.IsPointMeasure} := by
    ext μ
    constructor
    · intro hμ
      exact ⟨⟨μ, isBoundedlyFinite_of_isPointMeasure hμ⟩, hμ, rfl⟩
    · rintro ⟨ν, hν, rfl⟩
      exact hν
  rw [hEq]
  exact BoundedlyFiniteMeasure.measurableEmbedding_val.measurableSet_image'
    (Kallenberg.measurableSet_diffuse_point_simplePoint (S := S)).2.1

/-- The boundedly finite point measures on a localized Borel space form a measurable set of
measures. -/
lemma measurableSet_isBoundedlyFinite_and_isPointMeasure {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    MeasurableSet {m : Measure S | m.IsBoundedlyFinite ∧ m.IsPointMeasure} :=
  BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.inter measurableSet_isPointMeasure

/-- The simple point measures on a localized Borel space form a measurable set of measures. -/
lemma measurableSet_isSimplePointMeasure {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] : MeasurableSet {m : Measure S | m.IsSimplePointMeasure} := by
  rw [show {m : Measure S | m.IsSimplePointMeasure} =
      BoundedlyFiniteMeasure.toMeasure '' {μ : BoundedlyFiniteMeasure S | μ.1.IsSimplePointMeasure} by
    ext m
    exact ⟨fun hm ↦ ⟨⟨m, isBoundedlyFinite_of_isPointMeasure hm.1⟩, hm, rfl⟩,
      by rintro ⟨μ, hμ, rfl⟩; exact hμ⟩]
  exact BoundedlyFiniteMeasure.measurableEmbedding_val.measurableSet_image'
    (Kallenberg.measurableSet_diffuse_point_simplePoint (S := S)).2.2

/-- The boundedly finite measures without atoms on a localized Borel space form a measurable set of
measures. -/
lemma measurableSet_isBoundedlyFinite_and_nullSingletonClass {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    MeasurableSet {m : Measure S | m.IsBoundedlyFinite ∧ NullSingletonClass m} := by
  rw [show {m : Measure S | m.IsBoundedlyFinite ∧ NullSingletonClass m} =
      BoundedlyFiniteMeasure.toMeasure '' {μ : BoundedlyFiniteMeasure S | NullSingletonClass μ.1} by
    ext m
    exact ⟨fun hm ↦ ⟨⟨m, hm.1⟩, hm.2, rfl⟩, by rintro ⟨μ, hμ, rfl⟩; exact ⟨μ.2, hμ⟩⟩]
  exact BoundedlyFiniteMeasure.measurableEmbedding_val.measurableSet_image'
    (Kallenberg.measurableSet_diffuse_point_simplePoint (S := S)).1

/-- A point process is almost surely a boundedly finite point measure under its own law. -/
lemma ae_isBoundedlyFinite_and_isPointMeasure_map {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {η : Ω → Measure S} (hη : IsPointProcess η P) :
    ∀ᵐ a ∂(P.map η), a.IsBoundedlyFinite ∧ a.IsPointMeasure :=
  (ae_map_iff hη.measurable.aemeasurable measurableSet_isBoundedlyFinite_and_isPointMeasure).2
    (hη.ae_isBoundedlyFinite.and hη.ae_isPointMeasure)

/-! ### The space with one point -/

/-- The space with one point is a localized space. -/
lemma localizedSpace_unit : LocalizedSpace Unit :=
  ⟨fun _ ↦ Set.univ, monotone_const, fun _ ↦ MeasurableSet.univ,
    fun _ ↦ Set.finite_univ.isBounded, fun B _ ↦ ⟨0, Set.subset_univ B⟩⟩

end Kallenberg.Internal.PointProcesses
