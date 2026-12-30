/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.DefinitionsFactorialMeasure
import Kallenberg.Internal.Measure.LocallyFinite
import Kallenberg.Internal.PointProcesses.PointMeasure
import Mathlib.Data.Fintype.EquivFin

/-! # Auxiliary results: Enumerations of a point measure

Lemmas for the proofs of the statements of `Kallenberg.Measure.FactorialMeasures`. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Kallenberg.Internal.MeasuresAndKernels

variable {S : Type*} [MeasurableSpace S]

/-- Two Dirac masses on a finite product agree when their coordinate Dirac masses agree. -/
private theorem dirac_eq_dirac_pi_of_forall {S : Type*} [MeasurableSpace S] {n : ℕ}
    {a b : Fin n → S} (h : ∀ k, Measure.dirac (a k) = Measure.dirac (b k)) :
    Measure.dirac a = Measure.dirac b := by
  rw [MeasureTheory.dirac_eq_dirac_iff_forall_mem_iff_mem]
  intro E hE
  rw [MeasurableSpace.pi_eq_generateFrom_projections] at hE
  refine (MeasurableSpace.forall_generateFrom_mem_iff_mem_iff).2 ?_ E hE
  rintro B ⟨k, A, hA, rfl⟩
  exact MeasureTheory.dirac_eq_dirac_iff_forall_mem_iff_mem.1 (h k) A hA

namespace PointEnumerations

/-- Given a countable set `R` of points and a point `a`, there is a measurable set containing `a`
and avoiding every point of `R` whose Dirac mass differs from that of `a`. -/
theorem exists_measurableSet_separating_dirac {S : Type*} [MeasurableSpace S]
    {R : Set S} (hR : R.Countable) (a : S) :
    ∃ A : Set S, MeasurableSet A ∧ a ∈ A ∧
      ∀ b ∈ R, b ∈ A → Measure.dirac b = Measure.dirac a := by
  classical
  have : Countable R := hR
  have hEx : ∀ b : {b : R // Measure.dirac b.1 ≠ Measure.dirac a},
      ∃ A : Set S, MeasurableSet A ∧ a ∈ A ∧ b.1.1 ∉ A := by
    intro b
    obtain ⟨A, hA, hbA, haA⟩ :=
      MeasureTheory.dirac_ne_dirac_iff_exists_measurableSet.1 b.2
    exact ⟨Aᶜ, hA.compl, haA, by simpa using hbA⟩
  choose A hAmeas haA hnot using hEx
  refine ⟨⋂ b, A b, MeasurableSet.iInter fun b ↦ hAmeas b, Set.mem_iInter.2 fun b ↦ haA b, ?_⟩
  intro b hb hbA
  by_contra hne
  exact hnot ⟨⟨b, hb⟩, hne⟩ (Set.mem_iInter.1 hbA ⟨⟨b, hb⟩, hne⟩)

/-- For a countable family of points `σ`, each `σ i` is isolated by a measurable set from the
points `σ j` whose Dirac mass differs from that of `σ i`. -/
theorem exists_measurableSet_dirac_class {S : Type*} [MeasurableSpace S]
    {ι : Type*} [Countable ι] (σ : ι → S) (i : ι) :
    ∃ A : Set S, MeasurableSet A ∧ σ i ∈ A ∧
      ∀ j, σ j ∈ A → Measure.dirac (σ j) = Measure.dirac (σ i) := by
  obtain ⟨A, hA, hi, hsep⟩ := exists_measurableSet_separating_dirac
    (R := Set.range σ) (Set.countable_range σ) (σ i)
  exact ⟨A, hA, hi, fun j hj ↦ hsep (σ j) ⟨j, rfl⟩ hj⟩

/-- Two enumerations of the same countable sum of Dirac masses have the same number of indices
in each class of equal Dirac masses. -/
theorem encard_dirac_fiber_eq {S : Type*} [MeasurableSpace S]
    {ι κ : Type*} [Countable ι] [Countable κ] {σ : ι → S} {τ : κ → S}
    (h : Measure.sum (fun i ↦ Measure.dirac (σ i)) =
      Measure.sum (fun k ↦ Measure.dirac (τ k))) (i : ι) :
    {j : ι | Measure.dirac (σ j) = Measure.dirac (σ i)}.encard =
      {k : κ | Measure.dirac (τ k) = Measure.dirac (σ i)}.encard := by
  classical
  let ρ : ι ⊕ κ → S := Sum.elim σ τ
  obtain ⟨A, hA, hmem, hsep⟩ := exists_measurableSet_separating_dirac
    (R := Set.range ρ) (Set.countable_range ρ) (σ i)
  have hσA : {j : ι | Measure.dirac (σ j) = Measure.dirac (σ i)} = {j : ι | σ j ∈ A} := by
    ext j
    constructor
    · intro hj
      exact (MeasureTheory.dirac_eq_dirac_iff_forall_mem_iff_mem.1 hj A hA).mpr hmem
    · intro hj
      exact hsep (σ j) ⟨Sum.inl j, rfl⟩ hj
  have hτA : {k : κ | Measure.dirac (τ k) = Measure.dirac (σ i)} = {k : κ | τ k ∈ A} := by
    ext k
    constructor
    · intro hk
      exact (MeasureTheory.dirac_eq_dirac_iff_forall_mem_iff_mem.1 hk A hA).mpr hmem
    · intro hk
      exact hsep (τ k) ⟨Sum.inr k, rfl⟩ hk
  apply ENat.toENNReal_inj.mp
  calc
    (({j : ι | Measure.dirac (σ j) = Measure.dirac (σ i)}.encard : ℝ≥0∞))
        = (({j : ι | σ j ∈ A} : Set ι).encard : ℝ≥0∞) := by rw [hσA]
    _ = (Measure.sum fun i ↦ Measure.dirac (σ i)) A :=
      (Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard σ hA).symm
    _ = (Measure.sum fun k ↦ Measure.dirac (τ k)) A := by rw [h]
    _ = (({k : κ | τ k ∈ A} : Set κ).encard : ℝ≥0∞) := Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard τ hA
    _ = (({k : κ | Measure.dirac (τ k) = Measure.dirac (σ i)}.encard : ℝ≥0∞)) := by rw [hτA]

/-- Countable types of the same extended cardinality are equivalent. -/
private theorem nonempty_equiv_of_encard_eq {α β : Type*} [Countable α] [Countable β]
    (h : ENat.card α = ENat.card β) : Nonempty (α ≃ β) := by
  classical
  by_cases hα : Finite α
  · have hβ : Finite β := by
      rw [← ENat.card_lt_top] at hα ⊢
      exact h ▸ hα
    let _ : Fintype α := Fintype.ofFinite α
    let _ : Fintype β := Fintype.ofFinite β
    have hcard : Fintype.card α = Fintype.card β := by simpa using h
    exact ⟨Fintype.equivOfCardEq hcard⟩
  · have hα' : Infinite α := not_finite_iff_infinite.mp hα
    have hβ' : Infinite β := by
      rw [← ENat.card_eq_top] at hα' ⊢
      exact h.symm ▸ hα'
    have hmkα : Cardinal.mk α = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 α
    have hmkβ : Cardinal.mk β = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 β
    apply Cardinal.lift_mk_eq'.1
    rw [hmkα, hmkβ]
    simp

/-- If two countable sums of Dirac masses agree, every Dirac mass in the second enumeration
also occurs in the first. -/
private theorem dirac_mem_range_of_sum_dirac_eq {S : Type*} [MeasurableSpace S]
    {ι κ : Type*} [Countable ι] [Countable κ] {σ : ι → S} {τ : κ → S}
    (h : Measure.sum (fun i ↦ Measure.dirac (σ i)) =
      Measure.sum (fun k ↦ Measure.dirac (τ k))) (k : κ) :
    ∃ i : ι, Measure.dirac (τ k) = Measure.dirac (σ i) := by
  classical
  by_contra hnot
  simp only [not_exists] at hnot
  let ρ : ι ⊕ κ → S := Sum.elim σ τ
  obtain ⟨A, hA, hkA, hsep⟩ := exists_measurableSet_separating_dirac
    (R := Set.range ρ) (Set.countable_range ρ) (τ k)
  have hzero : ({i : ι | σ i ∈ A} : Set ι).encard = 0 := by
    rw [Set.encard_eq_zero]
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hiA
    have hσ : Measure.dirac (σ i) = Measure.dirac (τ k) := hsep (σ i) ⟨Sum.inl i, rfl⟩ hiA
    exact hnot i hσ.symm
  have hpos : 0 < ({j : κ | τ j ∈ A} : Set κ).encard := by
    apply Set.encard_pos.mpr
    exact ⟨k, hkA⟩
  have hEq := congrArg (fun ν : Measure S ↦ ν A) h
  rw [Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard σ hA, Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard τ hA] at hEq
  have hzero' : ({j : κ | τ j ∈ A} : Set κ).encard = 0 := by
    apply ENat.toENNReal_inj.mp
    rw [← hEq, hzero]
  exact (ne_of_gt hpos) hzero'

/-- Two enumerations of the same countable sum of Dirac masses differ by a bijection
preserving Dirac masses. -/
theorem exists_equiv_dirac_eq {S : Type*} [MeasurableSpace S]
    {ι κ : Type*} [Countable ι] [Countable κ] {σ : ι → S} {τ : κ → S}
    (h : Measure.sum (fun i ↦ Measure.dirac (σ i)) =
      Measure.sum (fun k ↦ Measure.dirac (τ k))) :
    ∃ e : ι ≃ κ, ∀ i, Measure.dirac (σ i) = Measure.dirac (τ (e i)) := by
  classical
  have hfiber : ∀ c : Measure S,
      Nonempty ({a : ι // Measure.dirac (σ a) = c} ≃ {b : κ // Measure.dirac (τ b) = c}) := by
    intro c
    by_cases hc : ∃ i : ι, Measure.dirac (σ i) = c
    · obtain ⟨i₀, rfl⟩ := hc
      exact nonempty_equiv_of_encard_eq (by
        change ({a : ι | Measure.dirac (σ a) = Measure.dirac (σ i₀)} : Set ι).encard =
          ({b : κ | Measure.dirac (τ b) = Measure.dirac (σ i₀)} : Set κ).encard
        exact encard_dirac_fiber_eq h i₀)
    · have hnot : ∀ i : ι, Measure.dirac (σ i) ≠ c := by simpa using hc
      have hnotτ : ∀ k : κ, Measure.dirac (τ k) ≠ c := by
        intro k hk
        rcases dirac_mem_range_of_sum_dirac_eq h k with ⟨i, hi⟩
        exact hnot i (hi.symm.trans hk)
      let _ : IsEmpty {a : ι // Measure.dirac (σ a) = c} := ⟨fun a ↦ hnot a.1 a.2⟩
      let _ : IsEmpty {b : κ // Measure.dirac (τ b) = c} := ⟨fun b ↦ hnotτ b.1 b.2⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  let e : ι ≃ κ := Equiv.ofFiberEquiv fun c ↦ Classical.choice (hfiber c)
  refine ⟨e, fun i ↦ ?_⟩
  exact ((Equiv.ofFiberEquiv_map (fun c ↦ Classical.choice (hfiber c)) i).symm)

/-- The ordered factorial measures of two enumerations of the same countable sum of Dirac masses
agree. -/
private theorem factorialOfAtoms_eq_of_sum_dirac_eq {S : Type*} [MeasurableSpace S]
    {ι κ : Type*} [Countable ι] [Countable κ] {σ : ι → S} {τ : κ → S}
    (h : Measure.sum (fun i ↦ Measure.dirac (σ i)) =
      Measure.sum (fun k ↦ Measure.dirac (τ k))) (n : ℕ) :
    Measure.factorialOfAtoms σ n = Measure.factorialOfAtoms τ n := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_dirac_eq h
  let E : {x : Fin n → ι // Function.Injective x} ≃
      {y : Fin n → κ // Function.Injective y} :=
    { toFun := fun x ↦ ⟨fun k ↦ e (x.1 k), fun a b hab ↦ x.2 (e.injective hab)⟩
      invFun := fun y ↦ ⟨fun k ↦ e.symm (y.1 k), fun a b hab ↦ y.2 (e.symm.injective hab)⟩
      left_inv := fun x ↦ by apply Subtype.ext; funext k; simp
      right_inv := fun y ↦ by apply Subtype.ext; funext k; simp }
  let f : {y : Fin n → κ // Function.Injective y} → Measure (Fin n → S) :=
    fun y ↦ Measure.dirac (fun k ↦ σ (e.symm (y.1 k)))
  have hcomp : f ∘ E = fun x : {x : Fin n → ι // Function.Injective x} ↦
      Measure.dirac (fun k ↦ σ (x.1 k)) := by
    funext x
    simp [f, E]
  calc
    Measure.factorialOfAtoms σ n
        = Measure.sum (f ∘ E) := by
          rw [hcomp]
          rfl
    _ = Measure.sum f := Measure.sum_comp_equiv E f
    _ = Measure.sum (fun y : {y : Fin n → κ // Function.Injective y} ↦
          Measure.dirac (fun k ↦ τ (y.1 k))) := by
          congr 1
          funext y
          exact dirac_eq_dirac_pi_of_forall fun k ↦ by
            simpa using he (e.symm (y.1 k))
    _ = Measure.factorialOfAtoms τ n := rfl

/-- If an enumeration `σ` is injective, the countable sum of Dirac masses at `σ` is σ-finite. -/
private theorem sigmaFinite_sum_dirac_of_injective {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {ι : Type*} [Countable ι] {σ : ι → S}
    (hσ : Function.Injective σ) :
    SigmaFinite (Measure.sum fun i ↦ Measure.dirac (σ i)) := by
  classical
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  have hrange : MeasurableSet (Set.range σ) := (Set.countable_range σ).measurableSet
  have hfin : ∀ m : ℕ, {i : ι | f i < m}.Finite := fun m ↦
    (Set.finite_lt_nat m).preimage (fun i _ j _ h ↦ hf h)
  refine ⟨⟨⟨fun m ↦ (Set.range σ)ᶜ ∪ σ '' {i : ι | f i < m}, fun _ ↦ trivial, ?_, ?_⟩⟩⟩
  · intro m
    have hzero : (Measure.sum fun i ↦ Measure.dirac (σ i)) (Set.range σ)ᶜ = 0 := by
      rw [Measure.sum_apply_of_countable, ENNReal.tsum_eq_zero]
      intro i
      rw [Measure.dirac_apply' _ hrange.compl]
      simp
    have hle : (Measure.sum fun i ↦ Measure.dirac (σ i)) (σ '' {i : ι | f i < m}) ≤ (m : ℝ≥0∞) := by
      rw [Measure.sum_apply_of_countable]
      have hterm : ∀ i : ι, Measure.dirac (σ i) (σ '' {j : ι | f j < m}) =
          if f i < m then (1 : ℝ≥0∞) else 0 := by
        intro i
        rw [Measure.dirac_apply' _ ((hfin m).image σ).measurableSet]
        have hmem : σ i ∈ σ '' {j : ι | f j < m} ↔ f i < m := by
          constructor
          · rintro ⟨j, hj, hji⟩
            have : j = i := hσ hji
            subst this
            exact hj
          · intro hi
            exact ⟨i, hi, rfl⟩
        by_cases hi : f i < m <;> simp [hmem, hi]
      simp_rw [hterm]
      have htsum : (∑' i : ι, if f i < m then (1 : ℝ≥0∞) else 0) =
          (({i : ι | f i < m} : Set ι).encard : ℝ≥0∞) := by
        calc
          (∑' i : ι, if f i < m then (1 : ℝ≥0∞) else 0)
              = ∑' i : ({i : ι | f i < m} : Set ι), (1 : ℝ≥0∞) := by
                rw [tsum_subtype ({i : ι | f i < m} : Set ι) (fun _ ↦ (1 : ℝ≥0∞))]
                congr 1
                funext i
                by_cases hi : f i < m <;> simp [hi]
          _ = (({i : ι | f i < m} : Set ι).encard : ℝ≥0∞) := ENNReal.tsum_set_one _
      rw [htsum]
      have h1 : ({i : ι | f i < m} : Set ι).encard ≤ (Set.Iio m).encard :=
        Set.encard_le_encard_of_injOn (f := f) (fun _ hi ↦ hi) (fun _ _ _ _ h ↦ hf h)
      have h2 : (Set.Iio m).encard = (m : ℕ∞) := by
        have := Set.encard_coe_eq_coe_finsetCard (Finset.range m)
        simpa [Set.Iio] using this
      rw [h2] at h1
      exact_mod_cast h1
    calc
      (Measure.sum fun i ↦ Measure.dirac (σ i))
          ((Set.range σ)ᶜ ∪ σ '' {i : ι | f i < m})
          ≤ (Measure.sum fun i ↦ Measure.dirac (σ i)) (Set.range σ)ᶜ +
              (Measure.sum fun i ↦ Measure.dirac (σ i)) (σ '' {i : ι | f i < m}) :=
            measure_union_le _ _
      _ ≤ 0 + (m : ℝ≥0∞) := add_le_add hzero.le hle
      _ < ∞ := by simp
  · apply Set.eq_univ_of_forall
    intro x
    rw [Set.mem_iUnion]
    by_cases hx : x ∈ Set.range σ
    · obtain ⟨i, rfl⟩ := hx
      exact ⟨f i + 1, Or.inr ⟨i, Nat.lt_succ_self _, rfl⟩⟩
    · exact ⟨0, Or.inl hx⟩

/-- A finite product of sums in `ℝ≥0∞` factors as the sum over the product index. -/
private theorem tsum_pi_prod_fin {ι : Type*} {n : ℕ} (F : Fin n → ι → ℝ≥0∞) :
    (∑' y : Fin n → ι, ∏ k, F k (y k)) = ∏ k, ∑' i, F k i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : ι × (Fin n → ι) ≃ (Fin (n + 1) → ι) :=
      Fin.consEquiv (fun _ : Fin (n + 1) ↦ ι)
    calc
      (∑' y : Fin (n + 1) → ι, ∏ k : Fin (n + 1), F k (y k))
          = ∑' p : ι × (Fin n → ι), ∏ k : Fin (n + 1), F k (e p k) := by
            rw [← e.tsum_eq]
      _ = ∑' p : ι × (Fin n → ι), F 0 p.1 * ∏ k : Fin n, F k.succ (p.2 k) := by
            congr 1
            funext p
            rw [Fin.prod_univ_succ]
            simp [e, Fin.consEquiv]
      _ = ∑' a : ι, ∑' z : Fin n → ι, F 0 a * ∏ k : Fin n, F k.succ (z k) := by
            rw [ENNReal.tsum_prod']
      _ = (∑' a : ι, F 0 a) * (∑' z : Fin n → ι, ∏ k : Fin n, F k.succ (z k)) := by
            simp_rw [ENNReal.tsum_mul_left]
            rw [ENNReal.tsum_mul_right]
      _ = (∑' a : ι, F 0 a) * ∏ k : Fin n, ∑' i, F k.succ i := by
            rw [ih (fun k : Fin n ↦ F k.succ)]
      _ = ∏ k : Fin (n + 1), ∑' i, F k i := by
            rw [Fin.prod_univ_succ]

/-- The finite product of a countable sum of Dirac masses is a sum of Dirac masses over all
index tuples. -/
private theorem pi_sum_dirac_of_injective {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {ι : Type*} [Countable ι] {σ : ι → S}
    (hσ : Function.Injective σ) (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ Measure.sum fun i ↦ Measure.dirac (σ i)) =
      Measure.sum fun y : Fin n → ι ↦ Measure.dirac (fun k ↦ σ (y k)) := by
  classical
  let μ : Measure S := Measure.sum fun i ↦ Measure.dirac (σ i)
  have : SigmaFinite μ := sigmaFinite_sum_dirac_of_injective hσ
  refine Measure.pi_eq fun s hs ↦ ?_
  have hpi : MeasurableSet (Set.pi Set.univ s) :=
    MeasurableSet.pi Set.countable_univ fun k _ ↦ hs k
  rw [Measure.sum_apply _ hpi]
  have hterm : ∀ y : Fin n → ι,
      Measure.dirac (fun k ↦ σ (y k)) (Set.pi Set.univ s) =
        ∏ k : Fin n, (if σ (y k) ∈ s k then (1 : ℝ≥0∞) else 0) := by
    intro y
    rw [Measure.dirac_apply' _ hpi]
    rw [Set.indicator_apply, Fintype.prod_boole]
    simp [Set.mem_pi]
  simp_rw [hterm]
  rw [tsum_pi_prod_fin (fun k i ↦ if σ i ∈ s k then (1 : ℝ≥0∞) else 0)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Measure.sum_apply_of_countable]
  refine tsum_congr fun i ↦ ?_
  rw [Measure.dirac_apply' _ (hs k)]
  by_cases h : σ i ∈ s k <;> simp [h]

/-- Summing over indices satisfying a predicate is summing over the corresponding subtype. -/
private theorem sum_ite_eq_sum_subtype {α ι : Type*} [MeasurableSpace α]
    (f : ι → Measure α) (p : ι → Prop) [DecidablePred p] :
    Measure.sum (fun i ↦ if p i then f i else 0) = Measure.sum fun i : {i // p i} ↦ f i.1 := by
  ext B hB
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  have h1 : ∀ i, (if p i then f i else 0) B = if p i then f i B else 0 := by
    intro i
    split_ifs <;> simp
  simp_rw [h1]
  change (∑' i : ι, if p i then f i B else 0) = ∑' i : ({i : ι | p i} : Set ι), f i.1 B
  rw [tsum_subtype ({i : ι | p i} : Set ι) (fun i ↦ f i B)]
  congr 1
  funext i
  by_cases hi : p i <;> simp [hi]

/-- Restricting the sum of Dirac masses over injective index tuples to the injective point
tuples gives the ordered factorial measure of an injective enumeration. -/
private theorem sum_dirac_restrict_injective {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {ι : Type*} [Countable ι] {σ : ι → S}
    (hσ : Function.Injective σ) (n : ℕ) :
    (Measure.sum fun y : Fin n → ι ↦ Measure.dirac (fun k ↦ σ (y k))).restrict
        {x : Fin n → S | Function.Injective x} =
      Measure.factorialOfAtoms σ n := by
  classical
  rw [Measure.restrict_sum_of_countable]
  simp_rw [restrict_dirac]
  have hpred : ∀ y : Fin n → ι,
      (fun k ↦ σ (y k)) ∈ {x : Fin n → S | Function.Injective x} ↔ Function.Injective y := by
    intro y
    simp only [Set.mem_ofPred_eq, Function.Injective]
    constructor
    · intro h a b hab
      exact h (by rw [hab])
    · intro h a b hab
      exact h (hσ hab)
  have hite : (fun y : Fin n → ι ↦
      if (fun k ↦ σ (y k)) ∈ {x : Fin n → S | Function.Injective x}
        then Measure.dirac (fun k ↦ σ (y k)) else 0) =
      (fun y : Fin n → ι ↦ if Function.Injective y
        then Measure.dirac (fun k ↦ σ (y k)) else 0) := by
    funext y
    by_cases hy : Function.Injective y
    · have hy' : (fun k ↦ σ (y k)) ∈ {x : Fin n → S | Function.Injective x} :=
        (hpred y).mpr hy
      simp [hy, hy']
    · have hy' : (fun k ↦ σ (y k)) ∉ {x : Fin n → S | Function.Injective x} :=
        fun h ↦ hy ((hpred y).mp h)
      simp [hy, hy']
  rw [hite, sum_ite_eq_sum_subtype]
  rfl

/-- For an injective enumeration, the ordered factorial measure is the product measure restricted
to injective point tuples. -/
private theorem factorialOfAtoms_eq_restrict_pi {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {ι : Type*} [Countable ι] {σ : ι → S}
    (hσ : Function.Injective σ) (n : ℕ) :
    Measure.factorialOfAtoms σ n =
      (Measure.pi fun _ : Fin n ↦ Measure.sum fun i ↦ Measure.dirac (σ i)).restrict
        {x : Fin n → S | Function.Injective x} := by
  rw [pi_sum_dirac_of_injective hσ n]
  exact (sum_dirac_restrict_injective hσ n).symm

end PointEnumerations

/-- For [kallenberg2021], Lemma 2.20 (i), let `σ` be a countable enumeration of the points of
`μ = ∑ i, δ_{σ i}`. The factorial measure `μ^(n)` is the sum of the Dirac masses at
`(σ (i 1), …, σ (i n))` over the `n`-tuples `i` of distinct indices. In particular, this sum depends
only on `μ` and `n`. It is not needed that the enumeration be finite. -/
theorem factorialMeasure_sum_dirac {ι : Type*} [Countable ι] (σ : ι → S) (n : ℕ) :
    (Measure.sum fun i ↦ Measure.dirac (σ i)).factorialMeasure n = Measure.factorialOfAtoms σ n := by
  classical
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let N : Set ℕ := Set.range f
  let e : ι ≃ N := Equiv.ofInjective f hf
  let σ' : N → S := fun j ↦ σ (e.symm j)
  have hsum : (Measure.sum fun i ↦ Measure.dirac (σ i)) =
      Measure.sum fun j : N ↦ Measure.dirac (σ' j) := by
    have := Measure.sum_comp_equiv e.symm (fun i : ι ↦ Measure.dirac (σ i))
    simpa [σ', e, Function.comp_def] using this.symm
  have hex : ∃ (N : Set ℕ) (τ : N → S),
      (Measure.sum fun i ↦ Measure.dirac (σ i)) = Measure.sum fun i ↦ Measure.dirac (τ i) :=
    ⟨N, σ', hsum⟩
  rw [Measure.factorialMeasure, dite_eq_left hex]
  exact PointEnumerations.factorialOfAtoms_eq_of_sum_dirac_eq hex.choose_spec.choose_spec.symm n

/-- [kallenberg2021], before Lemma 2.20, and check of `Measure.factorialMeasure`: if the points
`σ i` are distinct, then the factorial measure `μ^(n)` of `μ = ∑ i, δ_{σ i}` is the restriction of
the product measure `μ^n` to the set of the `n`-tuples with distinct components. There can be
countably many points, and `μ` need not be finite on the bounded sets of a given localization. The
restricting set need not be measurable, but it agrees almost everywhere, for the product measure,
with a measurable subset of the countable product of the ranges. -/
theorem factorialMeasure_sum_dirac_eq_restrict_pi [MeasurableSingletonClass S] {ι : Type*} [Countable ι] {σ : ι → S}
    (hσ : Function.Injective σ) (n : ℕ) :
    (Measure.sum fun i ↦ Measure.dirac (σ i)).factorialMeasure n =
      (Measure.pi fun _ : Fin n ↦ Measure.sum fun i ↦ Measure.dirac (σ i)).restrict {x | Function.Injective x} := by
  rw [factorialMeasure_sum_dirac σ n]
  exact PointEnumerations.factorialOfAtoms_eq_restrict_pi hσ n

/-- Check of `Measure.IsFinitePointMeasure`: in a Borel space, the finite sums of Dirac masses are
the measures whose values are nonnegative integers, that is, the bounded measures of the class `𝓝_S`
of [kallenberg2021], before Theorem 2.19. -/
theorem isFinitePointMeasure_iff_isFiniteIntegerValued [StandardBorelSpace S] (μ : Measure S) :
    μ.IsFinitePointMeasure ↔ μ.IsFiniteIntegerValued := by
  classical
  constructor
  · rintro ⟨k, σ, rfl⟩ A hA
    rw [Measure.finsetSum_apply]
    have hterm : ∀ i : Fin k, Measure.dirac (σ i) A = if σ i ∈ A then (1 : ℝ≥0∞) else 0 := by
      intro i
      rw [Measure.dirac_apply' _ hA]
      by_cases hi : σ i ∈ A <;> simp [hi]
    simp_rw [hterm]
    refine ⟨(Finset.univ.filter fun i : Fin k ↦ σ i ∈ A).card, ?_⟩
    rw [Finset.sum_boole]
  · intro hμ
    have hfin : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      obtain ⟨n, hn⟩ := hμ Set.univ MeasurableSet.univ
      simp [hn]
    let A0 : Set S := {s | 1 ≤ μ {s}}
    have hA0fin : A0.Finite := by
      have h := Kallenberg.Internal.Measure.finite_inter_of_one_le μ
        (B := Set.univ) (by simp)
        (fun s hs ↦ hs)
      change (Set.univ ∩ A0).Finite at h
      simpa using h
    let F : Finset S := hA0fin.toFinset
    have hFmem : ∀ s : S, s ∈ F ↔ 1 ≤ μ {s} := by
      intro s
      simp [F, A0]
    have hzero_notF : ∀ s : S, s ∉ F → μ {s} = 0 := by
      intro s hs
      obtain ⟨n, hn⟩ := hμ {s} (measurableSet_singleton s)
      have hnlt : n < 1 := by
        by_contra h
        have h1 : (1 : ℝ≥0∞) ≤ μ {s} := by
          rw [hn]
          exact_mod_cast Nat.le_of_not_lt h
        exact hs ((hFmem s).mpr h1)
      have hn0 : n = 0 := Nat.lt_one_iff.mp hnlt
      simp [hn, hn0]
    have hzero : μ (↑F : Set S)ᶜ = 0 := by
      let ν : Measure S := μ.restrict (↑F : Set S)ᶜ
      have hν : ν Set.univ = 0 := by
        refine Kallenberg.Internal.Measure.measure_eq_zero_of_natValued ν ?_ MeasurableSet.univ ?_ ?_
        · intro s
          rw [Measure.restrict_apply (measurableSet_singleton s)]
          by_cases hs : s ∈ F
          · have hdisj : ({s} : Set S) ∩ (↑F : Set S)ᶜ = ∅ := by
              ext x
              simp [hs]
            rw [hdisj, measure_empty]
          · have hsub : ({s} : Set S) ∩ (↑F : Set S)ᶜ = {s} := by
              ext x
              simp [hs]
            rw [hsub, hzero_notF s hs]
        · rw [Measure.restrict_apply_univ]
          exact measure_ne_top μ _
        · intro C hC _
          obtain ⟨n, hn⟩ := hμ (C ∩ (↑F : Set S)ᶜ) (hC.inter F.finite_toSet.measurableSet.compl)
          refine ⟨n, ?_⟩
          rw [Measure.restrict_apply hC]
          exact hn
      simpa [ν] using hν
    let ν0 : Measure S := ∑ x : F, (μ {x.1}) • Measure.dirac x.1
    have hν0_apply : ∀ s : S, ν0 {s} = if s ∈ F then μ {s} else 0 := by
      intro s
      rw [Measure.finsetSum_apply]
      have hterm : ∀ x : F, (μ {x.1} • Measure.dirac x.1) {s} =
          if x.1 = s then μ {s} else 0 := by
        intro x
        rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
        by_cases hxs : x.1 = s
        · subst hxs
          simp
        · have hnot : x.1 ∉ ({s} : Set S) := by simpa using hxs
          simp [hnot, hxs]
      simp_rw [hterm]
      by_cases hs : s ∈ F
      · rw [Finset.sum_eq_single ⟨s, hs⟩]
        · simp [hs]
        · intro x _ hne
          have hne' : x.1 ≠ s := fun h ↦ hne (Subtype.ext h)
          simp [hne']
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      · rw [ite_eq_right hs]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hne : x.1 ≠ s := fun h ↦ hs (h ▸ x.2)
        simp [hne]
    have hν0_compl : ν0 (↑F : Set S)ᶜ = 0 := by
      rw [Measure.finsetSum_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
      have hx : x.1 ∉ (↑F : Set S)ᶜ := by simp
      simp [hx]
    have hμν0 : μ = ν0 := by
      refine Kallenberg.Internal.Measure.measure_ext_of_countable
        (A := (↑F : Set S)) F.countable_toSet hzero hν0_compl ?_
      intro s hsF
      rw [hν0_apply s]
      have hs : s ∈ F := Finset.mem_coe.mp hsF
      simp [hs]
    choose n hn using fun x : F ↦ hμ {x.1} (measurableSet_singleton x.1)
    let T := Σ x : F, Fin (n x)
    let k := Fintype.card T
    let e : Fin k ≃ T := (Fintype.equivFin T).symm
    let σ : Fin k → S := fun i ↦ (e i).1.1
    refine ⟨k, σ, ?_⟩
    rw [hμν0]
    have hsum1 : (∑ i : Fin k, Measure.dirac (σ i)) = ∑ t : T, Measure.dirac t.1.1 := by
      simpa [σ] using Equiv.sum_comp e (fun t : T ↦ Measure.dirac t.1.1)
    rw [hsum1, Fintype.sum_sigma]
    have hsum2 : ∀ x : F, (∑ j : Fin (n x), Measure.dirac x.1) =
        (μ {x.1}) • Measure.dirac x.1 := by
      intro x
      rw [hn x, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ext A
      simp [Measure.smul_apply]
    dsimp only [ν0]
    simp_rw [hsum2]

end Kallenberg.Internal.MeasuresAndKernels
