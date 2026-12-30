/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.MarkedPartitionChecks
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.InfinitePi

/-! # Auxiliary results

Symmetric partitions with marks are given by symmetric families of real variables.

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.RandomPartitions`.

The classes of a random partition are labelled by independent uniform variables. For a fixed
partition, the law of the family of the labels depends only on the equivalence relation
(`map_infinitePi_comp_eq_of_ker_eq`). By Fubini, the family of the pairs (mark, label) is then
invariant under every map which preserves the law of the partition and of its marks. The pairs are
coded by real numbers. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe u v w

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

section Labels

variable {ι : Type*} {S : Type v} [MeasurableSpace S]

/-- For an i.i.d. family `x` and two families `a`, `b` of indices with the same coincidences
(`a i = a j` iff `b i = b j`), the families `x (a j)` and `x (b j)` have the same law. -/
theorem map_infinitePi_comp_eq_of_ker_eq {κ E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {a b : ι → κ}
    (hab : ∀ i j, a i = a j ↔ b i = b j) :
    (Measure.infinitePi fun _ : κ ↦ μ).map (fun x j ↦ x (a j)) = (Measure.infinitePi fun _ : κ ↦ μ).map fun x j ↦ x (b j) := by
  choose s hs using fun q : Set.range a ↦ q.2
  have hv : Function.Injective fun q : Set.range a ↦ b (s q) := by
    intro q q' h
    apply Subtype.ext
    rw [← hs q, ← hs q']
    exact (hab _ _).2 h
  have hsb : ∀ j, b (s ⟨a j, j, rfl⟩) = b j := fun j ↦ (hab _ _).1 (hs ⟨a j, j, rfl⟩)
  have hu := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : κ ↦ μ) (Subtype.val_injective (p := (· ∈ Set.range a)))
  have hv' := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : κ ↦ μ) hv
  have hg : Measurable fun (y : Set.range a → E) (j : ι) ↦ y ⟨a j, j, rfl⟩ := by fun_prop
  have h := congrArg (fun ν ↦ ν.map fun (y : Set.range a → E) (j : ι) ↦ y ⟨a j, j, rfl⟩) (hu.trans hv'.symm)
  simp only at h
  rw [Measure.map_map hg (by fun_prop), Measure.map_map hg (by fun_prop)] at h
  simpa only [Function.comp_def, hsb] using h

/-- The variables of an i.i.d. family with a law without atoms are almost surely pairwise different.
-/
theorem ae_injective_infinitePi {κ E : Type*} [Countable κ] [MeasurableSpace E] [MeasurableEq E] (μ : Measure E) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : ∀ᵐ x ∂(Measure.infinitePi fun _ : κ ↦ μ), Function.Injective x := by
  have h : ∀ᵐ x ∂(Measure.infinitePi fun _ : κ ↦ μ), ∀ i j, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    have hmap := Measure.infinitePi_map_eval_prod (P := fun _ : κ ↦ μ) hij
    have hdiag : ∀ᵐ q ∂(μ.prod μ), q.1 ≠ q.2 := by
      have hset : {q : E × E | ¬ q.1 ≠ q.2} = Set.diagonal E := by ext q; simp
      rw [ae_iff, hset, Measure.measure_prod_null measurableSet_diagonal]
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have : Prod.mk x ⁻¹' Set.diagonal E = {x} := by ext y; simp [eq_comm]
      simp [this]
    rw [← hmap] at hdiag
    filter_upwards [ae_of_ae_map (by fun_prop) hdiag] with x hx _ using hx
  filter_upwards [h] with x hx i j hij
  by_contra hne
  exact hx i j hne hij

/-- The least code `ε i` of an element `i` of the class of `j`, for the partition read in the array
`x`. -/
private noncomputable def classCode (ε : ι → ℕ) (x : ι × ι → Prop × S) (j : ι) : ℕ :=
  sInf {n | ∃ i, ε i = n ∧ (x (i, j)).1}

private lemma measurable_classCode [Countable ι] (ε : ι → ℕ) (j : ι) :
    Measurable fun x : ι × ι → Prop × S ↦ classCode ε x j := by
  refine measurable_sInf_setOf fun n ↦ ?_
  refine Measurable.exists fun i ↦ ?_
  exact measurable_const.and (measurable_fst.comp (measurable_pi_apply (i, j)))

omit [MeasurableSpace S] in
/-- Two elements have the same class code iff they are in the same class. -/
private lemma classCode_eq_iff {ε : ι → ℕ} (hε : Function.Injective ε) {x : ι × ι → Prop × S} (hx : Equivalence fun i j ↦ (x (i, j)).1)
    (i j : ι) : classCode ε x i = classCode ε x j ↔ (x (i, j)).1 := by
  have hmem : ∀ j, ∃ i, ε i = classCode ε x j ∧ (x (i, j)).1 := fun j ↦
    Nat.sInf_mem (s := {n | ∃ i, ε i = n ∧ (x (i, j)).1}) ⟨ε j, j, rfl, hx.refl j⟩
  constructor
  · intro h
    obtain ⟨k, hk, hki⟩ := hmem i
    obtain ⟨l, hl, hlj⟩ := hmem j
    obtain rfl : k = l := hε (by rw [hk, hl, h])
    exact hx.trans (hx.symm hki) hlj
  · intro h
    unfold classCode
    congr 1
    ext n
    exact exists_congr fun k ↦ and_congr_right fun _ ↦ ⟨fun hk ↦ hx.trans hk h, fun hk ↦ hx.trans hk (hx.symm h)⟩

/-- The pairs (mark, label): the label of `j` is the variable `θ n` of its class, where `n` is the
class code. -/
private noncomputable def markLabel (ε : ι → ℕ) (z : (ι × ι → Prop × S) × (ℕ → I)) (j : ι) : S × I :=
  ((z.1 (j, j)).2, z.2 (classCode ε z.1 j))

private lemma measurable_markLabel [Countable ι] (ε : ι → ℕ) : Measurable (markLabel (S := S) ε) := by
  refine measurable_pi_iff.2 fun j ↦ Measurable.prodMk ?_ ?_
  · exact measurable_snd.comp ((measurable_pi_apply (j, j)).comp measurable_fst)
  · have h : Measurable fun q : ℕ × (ℕ → I) ↦ q.2 q.1 :=
      measurable_from_prod_countable_right fun n ↦ measurable_pi_apply n
    exact h.comp (((measurable_classCode ε j).comp measurable_fst).prodMk measurable_snd)

private lemma measurable_array {Ω : Type u} {m : MeasurableSpace Ω} {r : Ω → Setoid ι} {κ : ι → Ω → S} (hr : IsMarkedPartition r κ) :
    Measurable fun (ω : Ω) (t : ι × ι) ↦ markedPartitionArray r κ t ω :=
  measurable_pi_iff.2 fun t ↦ (measurableSet_setOfPred.mp (hr.measurableSet_rel t.1 t.2)).prodMk (hr.measurable_mark t.1)

/-- The family of the pairs (mark, label), composed with `p`, has the law of the same family built
from the partition composed with `p`. -/
private lemma map_markLabel_comp [Countable ι] {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → ℕ} (hε : Function.Injective ε) {r : Ω → Setoid ι} {κ : ι → Ω → S} (hr : IsMarkedPartition r κ) (p : ι → ι) :
    (P.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))).map
        (fun z j ↦ markLabel ε (fun t ↦ markedPartitionArray r κ t z.1, z.2) (p j)) =
      (P.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))).map
        (fun z ↦ markLabel ε (fun t : ι × ι ↦ markedPartitionArray r κ (p t.1, p t.2) z.1, z.2)) := by
  have hA := measurable_array hr
  have hAp : Measurable fun (ω : Ω) (t : ι × ι) ↦ markedPartitionArray r κ (p t.1, p t.2) ω :=
    measurable_pi_iff.2 fun t ↦ (measurable_pi_apply (p t.1, p t.2)).comp hA
  have h1 : Measurable fun (z : Ω × (ℕ → I)) (j : ι) ↦ markLabel ε (fun t ↦ markedPartitionArray r κ t z.1, z.2) (p j) :=
    measurable_pi_iff.2 fun j ↦ (measurable_pi_apply (p j)).comp
      ((measurable_markLabel ε).comp ((hA.comp measurable_fst).prodMk measurable_snd))
  have h2 : Measurable fun z : Ω × (ℕ → I) ↦
      markLabel ε (fun t : ι × ι ↦ markedPartitionArray r κ (p t.1, p t.2) z.1, z.2) :=
    (measurable_markLabel ε).comp ((hAp.comp measurable_fst).prodMk measurable_snd)
  ext B hB
  rw [Measure.map_apply h1 hB, Measure.map_apply h2 hB, Measure.prod_apply (h1 hB), Measure.prod_apply (h2 hB)]
  refine lintegral_congr fun ω ↦ ?_
  have hx : Equivalence fun i j ↦ (markedPartitionArray r κ (i, j) ω).1 := (r ω).iseqv
  have hxp : Equivalence fun i j ↦ (markedPartitionArray r κ (p i, p j) ω).1 :=
    ⟨fun i ↦ hx.refl (p i), fun h ↦ hx.symm h, fun h h' ↦ hx.trans h h'⟩
  have hker : ∀ i j, classCode ε (fun t ↦ markedPartitionArray r κ t ω) (p i) = classCode ε (fun t ↦ markedPartitionArray r κ t ω) (p j) ↔
      classCode ε (fun t : ι × ι ↦ markedPartitionArray r κ (p t.1, p t.2) ω) i =
        classCode ε (fun t : ι × ι ↦ markedPartitionArray r κ (p t.1, p t.2) ω) j := fun i j ↦
    (classCode_eq_iff hε (x := fun t ↦ markedPartitionArray r κ t ω) hx _ _).trans
      (classCode_eq_iff hε (x := fun t : ι × ι ↦ markedPartitionArray r κ (p t.1, p t.2) ω) hxp _ _).symm
  have hlaw := map_infinitePi_comp_eq_of_ker_eq (volume : Measure I) hker
  have hg : Measurable fun (y : ι → I) (j : ι) ↦ (κ (p j) ω, y j) := by fun_prop
  have hC := congrArg (fun ν ↦ ν ((fun (y : ι → I) (j : ι) ↦ (κ (p j) ω, y j)) ⁻¹' B)) hlaw
  simp only at hC
  rw [Measure.map_apply (by fun_prop) (hg hB), Measure.map_apply (by fun_prop) (hg hB)] at hC
  exact hC

end Labels

section SymmetricPartitions

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S]

omit [IsProbabilityMeasure P] in
/-- The easy half: a partition given by a symmetric family of real variables, on an extension of the
space, is symmetric. -/
private lemma isSymmetricMarkedPartition_of_extension {ι : Type*} [Countable ι] {F : Set (ι → ι)} {r : Ω → Setoid ι} {κ : ι → Ω → S}
    (hr : IsMarkedPartition r κ) {Ω' : Type w} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {π : Ω' → Ω} {b : ℝ → S} {ξ : ι → Ω' → ℝ}
    (hπ : MeasurePreserving π P' P) (hb : Measurable b) (hinv : IsInvariantInLaw ξ (insert id F) P')
    (hae : ∀ᵐ ω ∂P', (∀ i j, (r (π ω)).r i j ↔ ξ i ω = ξ j ω) ∧ ∀ i, κ i (π ω) = b (ξ i ω)) :
    IsSymmetricMarkedPartition F r κ P := by
  have hA := measurable_array hr
  have hΨ : Measurable fun (x : ι → ℝ) (t : ι × ι) ↦ ((x t.1 = x t.2, b (x t.1)) : Prop × S) :=
    measurable_pi_iff.2 fun t ↦
      (measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_pi_apply t.1) (measurable_pi_apply t.2))).prodMk
        (hb.comp (measurable_pi_apply t.1))
  have hAp : ∀ p : ι → ι, Measurable fun (ω : Ω) (t : ι × ι) ↦ markedPartitionArray r κ (p t.1, p t.2) ω := fun p ↦
    measurable_pi_iff.2 fun t ↦ (measurable_pi_apply (p t.1, p t.2)).comp hA
  have hup : ∀ p : ι → ι, IdentDistrib (fun ω (t : ι × ι) ↦ markedPartitionArray r κ (p t.1, p t.2) (π ω))
      (fun ω (t : ι × ι) ↦ markedPartitionArray r κ (p t.1, p t.2) ω) P' P := fun p ↦
    ⟨((hAp p).comp hπ.measurable).aemeasurable, (hAp p).aemeasurable, by
      rw [← hπ.map_eq, Measure.map_map (hAp p) hπ.measurable]; rfl⟩
  have heq : ∀ p : ι → ι, (fun ω (t : ι × ι) ↦ markedPartitionArray r κ (p t.1, p t.2) (π ω)) =ᵐ[P']
      fun ω t ↦ (ξ (p t.1) ω = ξ (p t.2) ω, b (ξ (p t.1) ω)) := by
    intro p
    filter_upwards [hae] with ω hω
    funext t
    exact Prod.ext (propext (hω.1 _ _)) (hω.2 _)
  rintro f ⟨p, hp, rfl⟩ g ⟨q, hq, rfl⟩
  have hΨξ := (hinv p hp q hq).comp hΨ
  have hp' := IdentDistrib.of_ae_eq ((hAp p).comp hπ.measurable).aemeasurable (heq p)
  have hq' := IdentDistrib.of_ae_eq ((hAp q).comp hπ.measurable).aemeasurable (heq q)
  exact (hup p).symm.trans (hp'.trans (hΨξ.trans (hq'.symm.trans (hup q))))

/-- [kallenberg2021], Theorem 28.23 (Kingman, Kallenberg): a random partition with marks of a
countable set is `F`-symmetric iff, on an extension of the probability space, the classes are the
level sets of an `F`-symmetric family `ξ` of real random variables, the mark of `i` being a
measurable function of `ξ_i`. The book also assumes that the maps of `F` are injective; it is not
needed. -/
theorem isSymmetricMarkedPartition_iff_exists_extension [StandardBorelSpace S] [Nonempty S] {ι : Type*} [Countable ι] {F : Set (ι → ι)}
    {r : Ω → Setoid ι} {κ : ι → Ω → S} (hr : IsMarkedPartition r κ) :
    IsSymmetricMarkedPartition F r κ P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (b : ℝ → S) (ξ : ι → Ω' → ℝ),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable b ∧ (∀ i, Measurable (ξ i)) ∧
          IsInvariantInLaw ξ (insert id F) P' ∧
            ∀ᵐ ω ∂P', (∀ i j, (r (π ω)).r i j ↔ ξ i ω = ξ j ω) ∧ ∀ i, κ i (π ω) = b (ξ i ω) := by
  constructor
  swap
  · rintro ⟨Ω', m', P', π, b, ξ, _, hπ, _, hb, _, hinv, hae⟩
    exact isSymmetricMarkedPartition_of_extension hr hπ hb hinv hae
  intro hsym
  obtain ⟨ε, hε⟩ := exists_injective_nat ι
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real (S × I)
  obtain ⟨b, hb, hbe⟩ := he.exists_measurable_extend (measurable_fst (α := S) (β := I)) fun _ ↦ inferInstance
  have hbe' : ∀ q, b (e q) = q.1 := fun q ↦ congrFun hbe q
  have hA := measurable_array hr
  let Θ : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  let Y : Ω × (ℕ → I) → ι → S × I := fun z ↦ markLabel ε (fun t ↦ markedPartitionArray r κ t z.1, z.2)
  have hY : Measurable Y := (measurable_markLabel ε).comp ((hA.comp measurable_fst).prodMk measurable_snd)
  have hlaw : ∀ p ∈ insert id F, (P.prod Θ).map (fun z j ↦ Y z (p j)) = (P.prod Θ).map Y := by
    intro p hp
    have hAp : Measurable fun (ω : Ω) (t : ι × ι) ↦ markedPartitionArray r κ (p t.1, p t.2) ω :=
      measurable_pi_iff.2 fun t ↦ (measurable_pi_apply (p t.1, p t.2)).comp hA
    have hs := (hsym _ ⟨p, hp, rfl⟩ _ ⟨id, Or.inl rfl, rfl⟩).map_eq
    simp only [id] at hs
    have hj : ∀ {A : Ω → ι × ι → Prop × S}, Measurable A →
        (P.prod Θ).map (fun z ↦ markLabel ε (A z.1, z.2)) = ((P.map A).prod Θ).map (markLabel ε) := by
      intro A hA'
      have h := Measure.map_prod_map P Θ hA' measurable_id
      rw [Measure.map_id] at h
      rw [h, Measure.map_map (measurable_markLabel ε) (hA'.prodMap measurable_id)]
      rfl
    refine (map_markLabel_comp hε hr p).trans ?_
    rw [hj hAp, hs]
    exact (hj hA).symm
  have hYp : ∀ p : ι → ι, Measurable fun z j ↦ Y z (p j) := fun p ↦
    measurable_pi_iff.2 fun j ↦ (measurable_pi_apply (p j)).comp hY
  refine ⟨Ω × (ℕ → I), inferInstance, P.prod Θ, Prod.fst, b, fun i z ↦ e (Y z i), inferInstance, measurePreserving_fst,
    Prod.fst_surjective, hb, fun i ↦ he.measurable.comp ((measurable_pi_apply i).comp hY), ?_, ?_⟩
  · intro p hp q hq
    have h : IdentDistrib (fun z j ↦ Y z (p j)) (fun z j ↦ Y z (q j)) (P.prod Θ) (P.prod Θ) :=
      ⟨(hYp p).aemeasurable, (hYp q).aemeasurable, (hlaw p hp).trans (hlaw q hq).symm⟩
    exact h.comp (u := fun (y : ι → S × I) j ↦ e (y j))
      (measurable_pi_iff.2 fun j ↦ he.measurable.comp (measurable_pi_apply j))
  · have hinj : ∀ᵐ z ∂(P.prod Θ), Function.Injective z.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_injective_infinitePi (volume : Measure I))
    filter_upwards [hinj] with z hz
    refine ⟨fun i j ↦ ?_, fun i ↦ (hbe' (Y z i)).symm⟩
    have hx : Equivalence fun i j ↦ (markedPartitionArray r κ (i, j) z.1).1 := (r z.1).iseqv
    have hcode := classCode_eq_iff hε (x := fun t ↦ markedPartitionArray r κ t z.1) hx i j
    rw [he.injective.eq_iff]
    constructor
    · intro h
      exact Prod.ext (hr.mark_eq _ _ _ h) (congrArg z.2 (hcode.2 h))
    · intro h
      exact hcode.1 (hz (congrArg Prod.snd h))

end SymmetricPartitions

end Kallenberg.Internal.Exchangeability
