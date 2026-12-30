/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonIntegral
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonProcess
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.IndependentMarkedIncrements
public import Kallenberg.Internal.PointProcesses.MarkedSymmetryChecks
public import Kallenberg.Internal.PointProcesses.MarkingFiltrationChecks
public import Kallenberg.Internal.LimitTheorems.ThreeSeries
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
public import Kallenberg.Internal.PointProcesses.MarkedIntegralCriterion

/-! Construction and basic properties of the marked atomic measure associated with a boundedly
finite measure. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] localizedSpace_unit

/-! ### The marked atomic measure of a boundedly finite measure -/

/-- The element of `(0, ∞)` associated with a nonnegative real, with the junk value `1` at `0`. -/
noncomputable def jumpOfNNReal (m : ℝ≥0) : JumpSize :=
  ⟨if 0 < m then m else 1, by split_ifs with h; exact h; exact zero_lt_one⟩

private lemma jumpOfNNReal_toNNReal_of_pos {m : ℝ≥0} (h : 0 < m) :
    (jumpOfNNReal m).toNNReal = m := by
  change (if 0 < m then m else 1) = m
  exact ite_eq_left h

private lemma measurable_jumpOfNNReal : Measurable (jumpOfNNReal : ℝ≥0 → JumpSize) := by
  refine Measurable.subtype_mk (f := fun m : ℝ≥0 => if 0 < m then m else 1) ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const

private lemma measurable_measure_sum {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable ι] {f : ι → X → Measure Y} (hf : ∀ k, Measurable (f k)) :
    Measurable (fun x => Measure.sum fun k => f k x) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp_rw [Measure.sum_apply _ hB]
  exact Measurable.tsum fun k => (Measure.measurable_coe hB).comp (hf k)

/-- The marked atomic measure of a boundedly finite measure, constructed from an atomic
decomposition: every atom `s` of positive mass is sent to the pair `(s, μ {s})`. -/
noncomputable def atomicMarkMeasure {S : Type*} [MeasurableSpace S] [Bornology S]
    (D : ∀ μ : BoundedlyFiniteMeasure S, Kallenberg.AtomicDecomposition μ)
    (μ : BoundedlyFiniteMeasure S) : Measure (S × JumpSize) :=
  Measure.sum fun k =>
    Sum.elim (fun _ : Unit => (0 : Measure (S × JumpSize)))
      (fun s : S => Measure.dirac (s, jumpOfNNReal ((D μ).mass k))) ((D μ).position k)

private lemma measurable_atomicMarkMeasure {S : Type*} [MeasurableSpace S] [Bornology S]
    (D : ∀ μ : BoundedlyFiniteMeasure S, Kallenberg.AtomicDecomposition μ)
    (hDmass : Measurable (fun μ : BoundedlyFiniteMeasure S => (D μ).mass))
    (hDpos : Measurable (fun μ : BoundedlyFiniteMeasure S => (D μ).position)) :
    Measurable (atomicMarkMeasure D) := by
  classical
  let G : (Unit ⊕ S) × ℝ≥0 → Measure (S × JumpSize) := fun p =>
    Sum.elim (fun _ : Unit => (0 : Measure (S × JumpSize)))
      (fun s : S => Measure.dirac (s, jumpOfNNReal p.2)) p.1
  have hG : Measurable G := by
    have h1 : Measurable (fun q : (Unit × ℝ≥0) ⊕ (S × ℝ≥0) =>
        Sum.elim (fun _ : Unit × ℝ≥0 => (0 : Measure (S × JumpSize)))
          (fun q : S × ℝ≥0 => Measure.dirac (q.1, jumpOfNNReal q.2)) q) :=
      Measurable.sumElim measurable_const
        (Measure.measurable_dirac.comp
          (measurable_fst.prodMk (measurable_jumpOfNNReal.comp measurable_snd)))
    have h2 := h1.comp (MeasurableEquiv.sumProdDistrib Unit S ℝ≥0).measurable
    convert h2 using 1
    funext p
    rcases p with ⟨u | s, m⟩ <;> simp [G, MeasurableEquiv.sumProdDistrib, Sum.elim]
  refine measurable_measure_sum fun k => ?_
  have hpair : Measurable (fun μ : BoundedlyFiniteMeasure S =>
      ((D μ).position k, (D μ).mass k)) :=
    ((measurable_pi_apply k).comp hDpos).prodMk ((measurable_pi_apply k).comp hDmass)
  have hcomp := hG.comp hpair
  convert hcomp using 1
  funext μ
  simp [G]

private lemma atomDecomp_singleton_eq_mass {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Bornology S] {μ : BoundedlyFiniteMeasure S}
    (D : Kallenberg.AtomicDecomposition μ) {k : ℕ} {s : S} (hk : D.position k = Sum.inr s) :
    D.atomic.1 {s} = (D.mass k : ℝ≥0∞) := by
  rw [D.atomic_eq_sum, Measure.sum_apply _ (measurableSet_singleton s)]
  have hterm : ∀ j : ℕ,
      (Sum.elim (fun _ : Unit => (0 : Measure S))
        (fun x : S => (D.mass j : ℝ≥0∞) • Measure.dirac x) (D.position j)) {s} =
        if j = k then (D.mass j : ℝ≥0∞) else 0 := by
    intro j
    by_cases hj : j = k
    · subst hj
      simp [hk]
    · rw [ite_eq_right hj]
      rcases hp : D.position j with u | x
      · simp
      · have hxs : x ≠ s := by
          intro hxs
          apply hj
          have hja : (j : ℕ∞) < D.card := (D.position_active j).1 ⟨x, hp⟩
          have hka : (k : ℕ∞) < D.card := (D.position_active k).1 ⟨s, hk⟩
          have hjk : D.position j = D.position k := by rw [hp, hk, hxs]
          exact D.position_injOn hja hka hjk
        simp [hxs]
  simp_rw [hterm]
  rw [tsum_eq_single k (fun j hj => by simp [hj])]
  simp

private lemma atomDecomp_exists_position_of_mem_atoms {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Bornology S] {μ : BoundedlyFiniteMeasure S}
    (D : Kallenberg.AtomicDecomposition μ) {s : S} (hs : 0 < μ.1 {s}) :
    ∃ k : ℕ, (k : ℕ∞) < D.card ∧ D.position k = Sum.inr s := by
  have hμs : μ.1 {s} = D.atomic.1 {s} := by
    rw [D.decompose, Measure.add_apply, D.diffuse_null s, zero_add]
  have hpos : (0 : ℝ≥0∞) < D.atomic.1 {s} := hμs ▸ hs
  rw [D.atomic_eq_sum, Measure.sum_apply _ (measurableSet_singleton s)] at hpos
  by_contra h
  have h' : ∀ k : ℕ, (k : ℕ∞) < D.card → D.position k ≠ Sum.inr s :=
    fun k hk hpos => h ⟨k, hk, hpos⟩
  apply hpos.ne'
  rw [ENNReal.tsum_eq_zero]
  intro k
  rcases hp : D.position k with u | x
  · simp
  · have hxs : x ≠ s := by
      intro hxs
      have hkact : (k : ℕ∞) < D.card := (D.position_active k).1 ⟨x, hp⟩
      exact h' k hkact (by rw [hp, hxs])
    simp [hxs]

private lemma atomDecomp_markMeasure_eq_sum_dirac {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] {μ : BoundedlyFiniteMeasure S}
    (D : Kallenberg.AtomicDecomposition μ) :
    Measure.sum (fun k => Sum.elim (fun _ : Unit => (0 : Measure (S × JumpSize)))
      (fun s : S => Measure.dirac (s, jumpOfNNReal (D.mass k))) (D.position k)) =
    Measure.sum (fun s : {s : S // 0 < μ.1 {s}} =>
      Measure.dirac (s.1, jumpOfNNReal ((μ.1 {s.1}).toNNReal))) := by
  classical
  let active := {k : ℕ // (k : ℕ∞) < D.card}
  have hf_pos : ∀ k : active, 0 < μ.1 {Classical.choose ((D.position_active k.1).2 k.2)} := by
    intro k
    set s := Classical.choose ((D.position_active k.1).2 k.2)
    have hs : D.position k.1 = Sum.inr s :=
      Classical.choose_spec ((D.position_active k.1).2 k.2)
    have hμs : μ.1 {s} = (D.mass k.1 : ℝ≥0∞) := by
      rw [D.decompose, Measure.add_apply, D.diffuse_null s, zero_add,
        atomDecomp_singleton_eq_mass D hs]
    rw [hμs]
    exact ENNReal.coe_pos.mpr (D.mass_pos k.1 k.2)
  let f : active → {s : S // 0 < μ.1 {s}} := fun k =>
    ⟨Classical.choose ((D.position_active k.1).2 k.2), hf_pos k⟩
  have hf_spec : ∀ k : active, D.position k.1 = Sum.inr (f k).1 := fun k =>
    Classical.choose_spec ((D.position_active k.1).2 k.2)
  have hf_inj : Function.Injective f := by
    intro k1 k2 h
    apply Subtype.ext
    have hval : (f k1).1 = (f k2).1 := congrArg Subtype.val h
    have hpos : D.position k1.1 = D.position k2.1 := by
      rw [hf_spec k1, hf_spec k2, hval]
    exact D.position_injOn k1.2 k2.2 hpos
  have hf_surj : Function.Surjective f := by
    intro s
    obtain ⟨k, hk, hpos⟩ := atomDecomp_exists_position_of_mem_atoms D s.2
    refine ⟨⟨k, hk⟩, ?_⟩
    apply Subtype.ext
    have hspec := hf_spec ⟨k, hk⟩
    exact Sum.inr.inj (hspec.symm.trans hpos)
  let e : active ≃ {s : S // 0 < μ.1 {s}} := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he_apply : ∀ k : active, e k = f k := fun k => rfl
  let term : ℕ → Measure (S × JumpSize) := fun k =>
    Sum.elim (fun _ : Unit => (0 : Measure (S × JumpSize)))
      (fun s : S => Measure.dirac (s, jumpOfNNReal (D.mass k))) (D.position k)
  ext C hC
  rw [Measure.sum_apply _ hC, Measure.sum_apply _ hC]
  have hzero : ∀ k : ℕ, ¬ (k : ℕ∞) < D.card → term k = 0 := by
    intro k hk
    cases hp : D.position k with
    | inl u => simp [term, hp]
    | inr s =>
      exact absurd ((D.position_active k).1 ⟨s, hp⟩) hk
  have hL : (∑' k : ℕ, term k C) = ∑' k : active, term k.1 C := by
    have hind : (∑' k : ℕ, term k C) =
        ∑' k : ℕ, ({k : ℕ | (k : ℕ∞) < D.card}.indicator (fun k => term k C) k) := by
      apply tsum_congr
      intro k
      by_cases hk : (k : ℕ∞) < D.card
      · simp [Set.indicator, hk]
      · have hk' : ¬ (k : ℕ∞) < D.card := hk
        have hterm : term k C = 0 := by
          rw [hzero k hk']; simp
        simp [Set.indicator, hk, hterm]
    exact hind.trans (tsum_subtype {k : ℕ | (k : ℕ∞) < D.card} (fun k => term k C)).symm
  have hterm_active : ∀ k : active,
      term k.1 C = Measure.dirac ((f k).1, jumpOfNNReal ((μ.1 {(f k).1}).toNNReal)) C := by
    intro k
    set s := (f k).1
    have hpos : D.position k.1 = Sum.inr s := hf_spec k
    have hμs : μ.1 {s} = (D.mass k.1 : ℝ≥0∞) := by
      rw [D.decompose, Measure.add_apply, D.diffuse_null s, zero_add,
        atomDecomp_singleton_eq_mass D hpos]
    have hmass : (μ.1 {s}).toNNReal = D.mass k.1 := by
      rw [hμs, ENNReal.toNNReal_coe]
    simp [term, hpos, hmass]
  have hconv : (∑' k : active, term k.1 C) =
      ∑' s : {s : S // 0 < μ.1 {s}},
        Measure.dirac (s.1, jumpOfNNReal ((μ.1 {s.1}).toNNReal)) C := by
    rw [← Equiv.tsum_eq e (fun s : {s : S // 0 < μ.1 {s}} =>
      Measure.dirac (s.1, jumpOfNNReal ((μ.1 {s.1}).toNNReal)) C)]
    exact tsum_congr fun k => hterm_active k
  exact hL.trans hconv

/-- A boundedly finite measure on a standard Borel space has only countably many atoms. -/
lemma countably_atoms_of_boundedlyFinite {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] (μ : BoundedlyFiniteMeasure S) :
    ({s : S | 0 < μ.1 {s}} : Set S).Countable := by
  have : μ.1.IsBoundedlyFinite := μ.2
  have := Measure.sigmaFinite_of_isBoundedlyFinite μ.1
  exact Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ.1) (As := fun s : S => {s})
    (fun s => measurableSet_singleton s) (fun s t hst => Set.disjoint_singleton.mpr hst)

/-- Restricting a boundedly finite measure to a set yields a boundedly finite measure. -/
noncomputable def restrictBoundedlyFinite {S : Type*} [MeasurableSpace S] [Bornology S]
    (B : Set S) (μ : BoundedlyFiniteMeasure S) :
    BoundedlyFiniteMeasure S :=
  ⟨μ.1.restrict B, ⟨fun C hC =>
    lt_of_le_of_lt (Measure.restrict_apply_le B C)
      (μ.2.measure_lt_top_of_isBounded hC)⟩⟩

open Classical in
private lemma restrictBoundedlyFinite_apply_singleton {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Bornology S]
    (μ : BoundedlyFiniteMeasure S) (B : Set S) (s : S) :
    (restrictBoundedlyFinite B μ).1 {s} = if s ∈ B then μ.1 {s} else 0 := by
  classical
  change μ.1.restrict B {s} = if s ∈ B then μ.1 {s} else 0
  rw [Measure.restrict_apply (measurableSet_singleton s)]
  by_cases hs : s ∈ B
  · have h : ({s} : Set S) ∩ B = {s} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hs)
    simp [hs, h]
  · have h : ({s} : Set S) ∩ B = ∅ := Set.singleton_inter_eq_empty.mpr hs
    simp [hs, h]

private lemma measure_sum_equiv {ι κ X : Type*} [MeasurableSpace X] (e : ι ≃ κ)
    (f : κ → Measure X) :
    Measure.sum (fun i : ι => f (e i)) = Measure.sum f := by
  ext C hC
  rw [Measure.sum_apply _ hC, Measure.sum_apply _ hC]
  exact e.tsum_eq (fun k => f k C)

private lemma measure_sum_congr {ι X : Type*} [MeasurableSpace X] {f g : ι → Measure X}
    (h : ∀ i, f i = g i) : Measure.sum f = Measure.sum g := by
  ext C hC
  rw [Measure.sum_apply _ hC, Measure.sum_apply _ hC]
  exact tsum_congr fun i => congrArg (fun m : Measure X => m C) (h i)

open Classical in
private lemma dirac_marksOver_jump {S : Type*} [MeasurableSpace S] {B : Set S}
    (hB : MeasurableSet B) (s : S) (j : JumpSize) :
    (Measure.dirac (s, j)).marksOver B = if s ∈ B then Measure.dirac j else 0 := by
  classical
  ext C hC
  have hpre : Prod.snd ⁻¹' C = (Set.univ : Set S) ×ˢ C := by
    ext p
    simp
  have hcomm : (Set.univ : Set S) ×ˢ C ∩ (B ×ˢ Set.univ) =
      B ×ˢ Set.univ ∩ (Set.univ ×ˢ C) := Set.inter_comm _ _
  rw [Measure.marksOver, Measure.snd_apply hC, hpre,
    Measure.restrict_apply (MeasurableSet.univ.prod hC), hcomm]
  have hmeas : MeasurableSet ((B ×ˢ (Set.univ : Set JumpSize)) ∩
      (Set.univ ×ˢ C)) := (hB.prod MeasurableSet.univ).inter
        (MeasurableSet.univ.prod hC)
  by_cases hs : s ∈ B
  · rw [ite_eq_left hs, Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hC]
    by_cases hj : j ∈ C
    · have hmem : (s, j) ∈ (B ×ˢ (Set.univ : Set JumpSize)) ∩ (Set.univ ×ˢ C) :=
        ⟨⟨hs, trivial⟩, ⟨trivial, hj⟩⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hj, Pi.one_apply, Pi.one_apply]
    · have hmem : (s, j) ∉ (B ×ˢ (Set.univ : Set JumpSize)) ∩ (Set.univ ×ˢ C) := by
        rintro ⟨-, -, hj'⟩
        exact hj hj'
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hj]
  · rw [ite_eq_right hs, Measure.dirac_apply' _ hmeas]
    have hmem : (s, j) ∉ (B ×ˢ (Set.univ : Set JumpSize)) ∩ (Set.univ ×ˢ C) := by
      rintro ⟨⟨hB, -⟩, -⟩
      exact hs hB
    rw [Set.indicator_of_notMem hmem]
    rfl

private lemma atomicMarkMeasure_eq_canonical {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S]
    (D : ∀ μ : BoundedlyFiniteMeasure S, Kallenberg.AtomicDecomposition μ)
    (μ : BoundedlyFiniteMeasure S) :
    atomicMarkMeasure D μ = Measure.sum (fun s : {s : S // 0 < μ.1 {s}} =>
      Measure.dirac (s.1, jumpOfNNReal ((μ.1 {s.1}).toNNReal))) :=
  atomDecomp_markMeasure_eq_sum_dirac (D μ)

open Classical in
private lemma measure_sum_subtype {ι X : Type*} [MeasurableSpace X] (p : ι → Prop)
    (f : ι → Measure X) :
    Measure.sum (fun i => if p i then f i else 0) =
      Measure.sum (fun i : {i : ι // p i} => f i.1) := by
  classical
  ext C hC
  rw [Measure.sum_apply _ hC, Measure.sum_apply _ hC]
  have hterm : ∀ i : ι, (if p i then f i else 0) C =
      ({i : ι | p i}.indicator (fun i => f i C) i) := by
    intro i
    by_cases hi : p i <;> simp [Set.indicator, hi]
  simp_rw [hterm]
  exact (tsum_subtype {i : ι | p i} (fun i => f i C)).symm

private lemma pos_restrict_singleton_iff {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Bornology S]
    (μ : BoundedlyFiniteMeasure S) {B : Set S} {s : S} :
    0 < (restrictBoundedlyFinite B μ).1 {s} ↔ s ∈ B ∧ 0 < μ.1 {s} := by
  classical
  rw [restrictBoundedlyFinite_apply_singleton μ B s]
  by_cases hs : s ∈ B <;> simp [hs]

private lemma atomicMarkMeasure_marksOver_restrict {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    (D : ∀ μ : BoundedlyFiniteMeasure S, Kallenberg.AtomicDecomposition μ)
    {B : Set S} (hB : MeasurableSet B) (μ : BoundedlyFiniteMeasure S) :
    (atomicMarkMeasure D (restrictBoundedlyFinite B μ)).marksOver B =
      (atomicMarkMeasure D μ).marksOver B := by
  classical
  set ν := restrictBoundedlyFinite B μ
  have : Countable {s : S // 0 < ν.1 {s}} :=
    (countably_atoms_of_boundedlyFinite ν).to_subtype
  have : Countable {s : S // 0 < μ.1 {s}} :=
    (countably_atoms_of_boundedlyFinite μ).to_subtype
  rw [atomicMarkMeasure_eq_canonical D ν, atomicMarkMeasure_eq_canonical D μ]
  rw [marksOver_sum _ hB, marksOver_sum _ hB]
  have htermL : ∀ s : {s : S // 0 < ν.1 {s}},
      (Measure.dirac (s.1, jumpOfNNReal ((ν.1 {s.1}).toNNReal))).marksOver B =
        Measure.dirac (jumpOfNNReal ((ν.1 {s.1}).toNNReal)) := by
    intro s
    have hs : s.1 ∈ B := ((pos_restrict_singleton_iff μ).1 s.2).1
    rw [dirac_marksOver_jump hB, ite_eq_left hs]
  have htermR : ∀ s : {s : S // 0 < μ.1 {s}},
      (Measure.dirac (s.1, jumpOfNNReal ((μ.1 {s.1}).toNNReal))).marksOver B =
        if s.1 ∈ B then Measure.dirac (jumpOfNNReal ((μ.1 {s.1}).toNNReal)) else 0 := by
    intro s
    rw [dirac_marksOver_jump hB]
  simp_rw [htermL, htermR]
  let e : {s : S // 0 < ν.1 {s}} ≃ {s : {s : S // 0 < μ.1 {s}} // s.1 ∈ B} :=
    { toFun := fun s => ⟨⟨s.1, ((pos_restrict_singleton_iff μ).1 s.2).2⟩,
          ((pos_restrict_singleton_iff μ).1 s.2).1⟩
      invFun := fun t => ⟨t.1.1, (pos_restrict_singleton_iff μ).2 ⟨t.2, t.1.2⟩⟩
      left_inv := fun s => by apply Subtype.ext; rfl
      right_inv := fun t => by apply Subtype.ext; apply Subtype.ext; rfl }
  have hL : Measure.sum (fun s : {s : S // 0 < ν.1 {s}} =>
        Measure.dirac (jumpOfNNReal ((ν.1 {s.1}).toNNReal))) =
      Measure.sum (fun t : {s : {s : S // 0 < μ.1 {s}} // s.1 ∈ B} =>
        Measure.dirac (jumpOfNNReal ((μ.1 {t.1.1}).toNNReal))) := by
    rw [← measure_sum_equiv e]
    apply measure_sum_congr
    intro s
    have hsB : s.1 ∈ B := ((pos_restrict_singleton_iff μ).1 s.2).1
    have hν : ν.1 {s.1} = μ.1 {s.1} := by
      change (restrictBoundedlyFinite B μ).1 {s.1} = μ.1 {s.1}
      rw [restrictBoundedlyFinite_apply_singleton μ B s.1, ite_eq_left hsB]
    rw [hν]
    rfl
  have hR : Measure.sum (fun s : {s : S // 0 < μ.1 {s}} =>
        if s.1 ∈ B then Measure.dirac (jumpOfNNReal ((μ.1 {s.1}).toNNReal)) else 0) =
      Measure.sum (fun t : {s : {s : S // 0 < μ.1 {s}} // s.1 ∈ B} =>
        Measure.dirac (jumpOfNNReal ((μ.1 {t.1.1}).toNNReal))) := by
    exact measure_sum_subtype (fun s : {s : S // 0 < μ.1 {s}} => s.1 ∈ B)
      (fun s => Measure.dirac (jumpOfNNReal ((μ.1 {s.1}).toNNReal)))
  exact hL.trans hR.symm

/-- The marked integral of jump sizes of `atomicMarkMeasure D μ` over `B` equals the atomic part
`(D μ).atomic.1 B`. -/
lemma atomicMarkMeasure_lintegral_marksOver {S : Type*} [MeasurableSpace S] [Bornology S]
    (D : ∀ μ : BoundedlyFiniteMeasure S, Kallenberg.AtomicDecomposition μ)
    (μ : BoundedlyFiniteMeasure S) {B : Set S} (hB : MeasurableSet B) :
    ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(atomicMarkMeasure D μ).marksOver B =
      (D μ).atomic.1 B := by
  classical
  let term : ℕ → Measure (S × JumpSize) := fun k =>
    Sum.elim (fun _ : Unit => (0 : Measure (S × JumpSize)))
      (fun s : S => Measure.dirac (s, jumpOfNNReal ((D μ).mass k))) ((D μ).position k)
  have hAK : atomicMarkMeasure D μ = Measure.sum term := rfl
  rw [hAK, marksOver_sum _ hB, lintegral_sum_measure, (D μ).atomic_eq_sum,
    Measure.sum_apply _ hB]
  apply tsum_congr
  intro k
  rcases hp : (D μ).position k with u | s
  · simp only [term, hp, Sum.elim_inl]
    simp [Measure.marksOver, lintegral_zero_measure]
  · have hkact : (k : ℕ∞) < (D μ).card := ((D μ).position_active k).1 ⟨s, hp⟩
    have hmpos : 0 < (D μ).mass k := (D μ).mass_pos k hkact
    have hmarks : (term k).marksOver B =
        if s ∈ B then Measure.dirac (jumpOfNNReal ((D μ).mass k)) else 0 := by
      simp only [term, hp, Sum.elim_inr]
      exact dirac_marksOver_jump hB s (jumpOfNNReal ((D μ).mass k))
    rw [hmarks]
    by_cases hs : s ∈ B
    · rw [ite_eq_left hs, lintegral_dirac, jumpOfNNReal_toNNReal_of_pos hmpos]
      have hdirac : (Measure.dirac s : Measure S) B = 1 := by
        rw [Measure.dirac_apply' _ hB]
        exact Set.indicator_of_mem hs 1
      rw [Sum.elim_inr, Measure.smul_apply, hdirac, smul_eq_mul, mul_one]
    · rw [ite_eq_right hs, lintegral_zero_measure]
      have hdirac : (Measure.dirac s : Measure S) B = 0 := by
        rw [Measure.dirac_apply' _ hB]
        exact Set.indicator_of_notMem hs 1
      rw [Sum.elim_inr, Measure.smul_apply, hdirac, smul_eq_mul, mul_zero]

private lemma atomicMarkMeasure_isPointMeasure {S : Type*} [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S]
    (D : ∀ μ : BoundedlyFiniteMeasure S, Kallenberg.AtomicDecomposition μ)
    (μ : BoundedlyFiniteMeasure S) :
    (atomicMarkMeasure D μ).IsPointMeasure := by
  classical
  let term : ℕ → Measure (S × JumpSize) := fun k =>
    Sum.elim (fun _ : Unit => (0 : Measure (S × JumpSize)))
      (fun s : S => Measure.dirac (s, jumpOfNNReal ((D μ).mass k))) ((D μ).position k)
  intro C hC hCb
  let b : ℕ → ℝ≥0∞ := fun k => term k C
  obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hCb.image_fst
  let U := LocalizedSpace.seq S n
  have hUmeas : MeasurableSet U := LocalizedSpace.measurableSet_seq n
  have hUb : Bornology.IsBounded U := LocalizedSpace.isBounded_seq n
  obtain ⟨ε, hεpos, hε⟩ := JumpSize_isBounded_iff.mp hCb.image_snd
  let a : ℕ → ℝ≥0∞ := fun k =>
    Sum.elim (fun _ : Unit => (0 : ℝ≥0∞))
      (fun s : S => if s ∈ U then ((D μ).mass k : ℝ≥0∞) else 0) ((D μ).position k)
  have ha_eq : (∑' k, a k) = (D μ).atomic.1 U := by
    rw [(D μ).atomic_eq_sum, Measure.sum_apply _ hUmeas]
    apply tsum_congr
    intro k
    rcases hp : (D μ).position k with u | s
    · simp [a, hp]
    · by_cases hs : s ∈ U <;> simp [a, hp, hs, Measure.smul_apply, Measure.dirac_apply' _ hUmeas]
  have hle : (D μ).atomic.1 U ≤ μ.1 U := by
    rw [(D μ).decompose, Measure.add_apply, add_comm]
    exact le_self_add
  have hμU : μ.1 U < ∞ := μ.2.measure_lt_top_of_isBounded hUb
  have hsum_ne_top : (∑' k, a k) ≠ ∞ := by
    rw [ha_eq]
    exact ne_of_lt (lt_of_le_of_lt hle hμU)
  have hεne : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hεpos.ne'
  have hfin : {k : ℕ | (ε : ℝ≥0∞) ≤ a k}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top hsum_ne_top hεne
  have hterm_apply : ∀ (k : ℕ) (s : S), (D μ).position k = Sum.inr s →
      b k = if (s, jumpOfNNReal ((D μ).mass k)) ∈ C then 1 else 0 := by
    intro k s hp
    have hdirac : term k = Measure.dirac (s, jumpOfNNReal ((D μ).mass k)) := by
      simp [term, hp]
    have hval : b k = (Measure.dirac (s, jumpOfNNReal ((D μ).mass k))) C := by
      change (term k) C = _
      rw [hdirac]
    rw [hval, Measure.dirac_apply' _ hC]
    by_cases hmem : (s, jumpOfNNReal ((D μ).mass k)) ∈ C
    · rw [Set.indicator_of_mem hmem 1, ite_eq_left hmem, Pi.one_apply]
    · rw [Set.indicator_of_notMem hmem 1, ite_eq_right hmem]
  have hb01 : ∀ k, b k = 0 ∨ b k = 1 := by
    intro k
    rcases hp : (D μ).position k with u | s
    · left
      have h0 : term k = 0 := by simp [term, hp]
      change (term k) C = 0
      rw [h0]; rfl
    · rw [hterm_apply k s hp]
      by_cases hmem : (s, jumpOfNNReal ((D μ).mass k)) ∈ C
      · right; rw [ite_eq_left hmem]
      · left; rw [ite_eq_right hmem]
  have hcontrib : ∀ k, b k ≠ 0 → (ε : ℝ≥0∞) ≤ a k := by
    intro k hb
    rcases hp : (D μ).position k with u | s
    · exfalso
      have h0 : term k = 0 := by simp [term, hp]
      apply hb
      change (term k) C = 0
      rw [h0]; rfl
    · have hkact : (k : ℕ∞) < (D μ).card := ((D μ).position_active k).1 ⟨s, hp⟩
      have hmpos : 0 < (D μ).mass k := (D μ).mass_pos k hkact
      have hmem : (s, jumpOfNNReal ((D μ).mass k)) ∈ C := by
        by_contra hnot
        rw [hterm_apply k s hp, ite_eq_right hnot] at hb
        exact hb rfl
      have hsU : s ∈ U :=
        hn (show s ∈ Prod.fst '' C from ⟨(s, jumpOfNNReal ((D μ).mass k)), hmem, rfl⟩)
      have hjmem : jumpOfNNReal ((D μ).mass k) ∈ Prod.snd '' C :=
        ⟨(s, jumpOfNNReal ((D μ).mass k)), hmem, rfl⟩
      have hle_eps : ε ≤ (D μ).mass k := by
        have := hε _ hjmem
        rwa [jumpOfNNReal_toNNReal_of_pos hmpos] at this
      have ha_k : a k = if s ∈ U then ((D μ).mass k : ℝ≥0∞) else 0 := by
        simp [a, hp]
      rw [ha_k, ite_eq_left hsU]
      exact ENNReal.coe_le_coe.mpr hle_eps
  have hKfin : {k : ℕ | b k ≠ 0}.Finite :=
    hfin.subset fun k hk => hcontrib k hk
  have hval : atomicMarkMeasure D μ C = ∑' k, b k := by
    rw [show atomicMarkMeasure D μ = Measure.sum term from rfl, Measure.sum_apply _ hC]
  have hsum : (∑' k, b k) = (hKfin.toFinset.card : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := hKfin.toFinset) (fun k hk => by
      have hk' : ¬ b k ≠ 0 := by simpa [Set.Finite.mem_toFinset] using hk
      exact not_not.mp hk')]
    have h1 : ∀ k ∈ hKfin.toFinset, b k = 1 := by
      intro k hk
      have hk' : b k ≠ 0 := by simpa [Set.Finite.mem_toFinset] using hk
      rcases hb01 k with h0 | h1
      · exact absurd h0 hk'
      · exact h1
    calc ∑ k ∈ hKfin.toFinset, b k = ∑ k ∈ hKfin.toFinset, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl h1
      _ = (hKfin.toFinset.card : ℝ≥0∞) := by simp
  exact ⟨hKfin.toFinset.card, by rw [hval, hsum]⟩

private lemma atomicMarkMeasure_isBoundedlyFinite {S : Type*} [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S]
    (D : ∀ μ : BoundedlyFiniteMeasure S, Kallenberg.AtomicDecomposition μ)
    (μ : BoundedlyFiniteMeasure S) :
    (atomicMarkMeasure D μ).IsBoundedlyFinite := by
  refine ⟨fun C hCb => ?_⟩
  obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq (S := S × JumpSize) hCb
  obtain ⟨m, hm⟩ := atomicMarkMeasure_isPointMeasure D μ (LocalizedSpace.seq (S × JumpSize) n)
    (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n)
  exact lt_of_le_of_lt (measure_mono hn) (by rw [hm]; exact ENNReal.coe_lt_top)

open Classical in
private lemma atomicMarkMeasure_singleton_le_one {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S]
    (D : ∀ μ : BoundedlyFiniteMeasure S, Kallenberg.AtomicDecomposition μ)
    (μ : BoundedlyFiniteMeasure S) (s : S) :
    (atomicMarkMeasure D μ) ({s} ×ˢ Set.univ) ≤ 1 := by
  classical
  let term : ℕ → Measure (S × JumpSize) := fun k =>
    Sum.elim (fun _ : Unit => (0 : Measure (S × JumpSize)))
      (fun x : S => Measure.dirac (x, jumpOfNNReal ((D μ).mass k))) ((D μ).position k)
  have hmeas : MeasurableSet ({s} ×ˢ (Set.univ : Set JumpSize)) :=
    ((measurableSet_singleton s).prod MeasurableSet.univ)
  have hval : atomicMarkMeasure D μ ({s} ×ˢ Set.univ) =
      ∑' k, term k ({s} ×ˢ Set.univ) := by
    rw [show atomicMarkMeasure D μ = Measure.sum term from rfl, Measure.sum_apply _ hmeas]
  have hterm : ∀ k, term k ({s} ×ˢ Set.univ) =
      if (D μ).position k = Sum.inr s then (1 : ℝ≥0∞) else 0 := by
    intro k
    rcases hp : (D μ).position k with u | t
    · simp [term, hp]
    · by_cases hts : t = s
      · subst hts
        rw [ite_eq_left rfl]
        have hdirac : (Measure.dirac (t, jumpOfNNReal ((D μ).mass k))) ({t} ×ˢ Set.univ) = 1 := by
          rw [Measure.dirac_apply' _ hmeas]
          have hmem : (t, jumpOfNNReal ((D μ).mass k)) ∈ ({t} ×ˢ Set.univ : Set (S × JumpSize)) :=
            ⟨rfl, trivial⟩
          exact Set.indicator_of_mem hmem 1
        simp [term, hp, hdirac]
      · rw [ite_eq_right (by simp [hts])]
        have hnot : (t, jumpOfNNReal ((D μ).mass k)) ∉ ({s} ×ˢ Set.univ : Set (S × JumpSize)) := by
          simp [hts]
        have hdirac : (Measure.dirac (t, jumpOfNNReal ((D μ).mass k))) ({s} ×ˢ Set.univ) = 0 := by
          rw [Measure.dirac_apply' _ hmeas]
          exact Set.indicator_of_notMem hnot 1
        simp [term, hp, hdirac]
  rw [hval]
  by_cases hne : ∃ k0, (D μ).position k0 = Sum.inr s
  · obtain ⟨k0, hk0⟩ := hne
    have huniq : ∀ k, k ≠ k0 → (D μ).position k ≠ Sum.inr s := by
      intro k hk hpos
      have hact1 : (k : ℕ∞) < (D μ).card := ((D μ).position_active k).1 ⟨s, hpos⟩
      have hact2 : (k0 : ℕ∞) < (D μ).card := ((D μ).position_active k0).1 ⟨s, hk0⟩
      exact hk ((D μ).position_injOn hact1 hact2 (by rw [hpos, hk0]))
    rw [tsum_eq_single k0 (fun k hk => by rw [hterm]; exact ite_eq_right (huniq k hk))]
    rw [hterm, ite_eq_left hk0]
  · have hzero : ∀ k, term k ({s} ×ˢ Set.univ) = 0 := by
      intro k
      rw [hterm]
      split_ifs with hpos
      · exact absurd ⟨k, hpos⟩ hne
      · rfl
    simp [hzero]

/-- The atomic marked measure of a boundedly finite random measure is a marked point process. -/
lemma isMarkedPointProcess_atomicMarkMeasure {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {ξ' : Ω → BoundedlyFiniteMeasure S} (hξ' : Measurable ξ')
    (D : ∀ μ : BoundedlyFiniteMeasure S, Kallenberg.AtomicDecomposition μ)
    (hDmass : Measurable (fun μ : BoundedlyFiniteMeasure S => (D μ).mass))
    (hDpos : Measurable (fun μ : BoundedlyFiniteMeasure S => (D μ).position)) :
    IsMarkedPointProcess (fun ω => atomicMarkMeasure D (ξ' ω)) P where
  measurable := (measurable_atomicMarkMeasure D hDmass hDpos).comp hξ'
  ae_isBoundedlyFinite := Filter.Eventually.of_forall fun ω =>
    atomicMarkMeasure_isBoundedlyFinite D (ξ' ω)
  ae_isPointMeasure := Filter.Eventually.of_forall fun ω =>
    atomicMarkMeasure_isPointMeasure D (ξ' ω)
  ae_le_one := Filter.Eventually.of_forall fun ω s =>
    atomicMarkMeasure_singleton_le_one D (ξ' ω) s

/-- The atomic marked measure has independent marked masses when the underlying random measure has
independent masses. -/
lemma hasIndepMarkedMasses_atomicMarkMeasure {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} (hξ : IsRandomMeasure ξ P)
    (H : HasIndepMasses ξ P) (ξ' : Ω → BoundedlyFiniteMeasure S) (_hξ' : Measurable ξ')
    (hξeq : ∀ᵐ ω ∂P, ξ ω = (ξ' ω).1)
    (D : ∀ μ : BoundedlyFiniteMeasure S, Kallenberg.AtomicDecomposition μ)
    (hDmass : Measurable (fun μ : BoundedlyFiniteMeasure S => (D μ).mass))
    (hDpos : Measurable (fun μ : BoundedlyFiniteMeasure S => (D μ).position)) :
    HasIndepMarkedMasses (fun ω => atomicMarkMeasure D (ξ' ω)) P := by
  intro n B hB _ hdisj
  -- restrictions of ξ to the B_i are independent
  let f : S → S × Unit := fun s => (s, ())
  have hf_meas : Measurable f := measurable_id.prodMk measurable_const
  let ξU : Ω → Measure (S × Unit) := fun ω => (ξ ω).map f
  have hξU_meas : Measurable ξU := (Measure.measurable_map f hf_meas).comp hξ.measurable
  have hξU_bf : ∀ᵐ ω ∂P, (ξU ω).IsBoundedlyFinite := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    rw [Measure.isBoundedlyFinite_iff_seq]
    intro k
    rw [show ξU ω = (ξ ω).map f from rfl,
      Measure.map_apply hf_meas (LocalizedSpace.measurableSet_seq (S := S × Unit) k)]
    refine lt_of_le_of_lt (measure_mono ?_)
      (hω.measure_lt_top_of_isBounded ((LocalizedSpace.isBounded_seq (S := S × Unit) k).image_fst))
    intro s hs
    exact ⟨(s, ()), hs, rfl⟩
  have hξU : IsRandomMeasure ξU P := ⟨hξU_meas, hξU_bf⟩
  have hξU_ind : HasIndepMarkedMasses ξU P :=
    (hasIndepMarkedMasses_unit_iff hξ.measurable).mpr H
  have hξU_restrict : iIndepFun (fun i ω => (ξU ω).restrict (B i ×ˢ Set.univ)) P :=
    iIndepFun_restrict_of_hasIndepMarkedMasses hξU hξU_ind hB hdisj
  have hξ_restrict : iIndepFun (fun i ω => (ξ ω).restrict (B i)) P := by
    have hcomp := hξU_restrict.comp
      (fun _ (ρ : Measure (S × Unit)) => ρ.map Prod.fst)
      (fun _ => Measure.measurable_map Prod.fst measurable_fst)
    refine (iIndepFun_congr (f := fun i ω => ((ξU ω).restrict (B i ×ˢ Set.univ)).map Prod.fst)
      (g := fun i ω => (ξ ω).restrict (B i)) ?_).mp hcomp
    intro i
    filter_upwards with ω
    ext C hC
    rw [Measure.map_apply measurable_fst hC, Measure.restrict_apply (measurable_fst hC)]
    change ((ξ ω).map f) (Prod.fst ⁻¹' C ∩ (B i ×ˢ Set.univ)) = ((ξ ω).restrict (B i)) C
    rw [Measure.map_apply hf_meas ((measurable_fst hC).inter ((hB i).prod MeasurableSet.univ)),
      Measure.restrict_apply hC]
    congr 1
    ext s
    simp [f]
  have hξ'_restrict : iIndepFun (fun i ω => (ξ' ω : Measure S).restrict (B i)) P := by
    refine (iIndepFun_congr (f := fun i ω => (ξ ω).restrict (B i))
      (g := fun i ω => (ξ' ω : Measure S).restrict (B i)) ?_).mp hξ_restrict
    intro i
    filter_upwards [hξeq] with ω hω
    rw [hω]
    rfl
  have hR_ind : iIndepFun (fun i ω => restrictBoundedlyFinite (B i) (ξ' ω)) P := by
    have hcomp : iIndepFun (fun i ω => ((restrictBoundedlyFinite (B i) (ξ' ω)) : Measure S)) P := by
      refine (iIndepFun_congr (f := fun i ω => (ξ' ω : Measure S).restrict (B i))
        (g := fun i ω => ((restrictBoundedlyFinite (B i) (ξ' ω)) : Measure S)) ?_).mp hξ'_restrict
      intro i
      filter_upwards with ω
      rfl
    rw [iIndepFun_iff_iIndep] at hcomp ⊢
    convert hcomp using 2
    rw [show BoundedlyFiniteMeasure.instMeasurableSpace (S := S) =
      Measure.instMeasurableSpace.comap (fun μ : BoundedlyFiniteMeasure S => (μ : Measure S)) from rfl,
      MeasurableSpace.comap_comp]
    rfl
  have hηR := hR_ind.comp
    (fun i (ν : BoundedlyFiniteMeasure S) => (atomicMarkMeasure D ν).marksOver (B i))
    (fun i => (measurable_marksOver_of_measurableSet (hB i)).comp
      (measurable_atomicMarkMeasure D hDmass hDpos))
  refine (iIndepFun_congr
    (f := fun i ω => (atomicMarkMeasure D (restrictBoundedlyFinite (B i) (ξ' ω))).marksOver (B i))
    (g := fun i ω => (atomicMarkMeasure D (ξ' ω)).marksOver (B i)) ?_).mp hηR
  intro i
  filter_upwards with ω
  exact atomicMarkMeasure_marksOver_restrict D (hB i) (ξ' ω)

end Kallenberg.Internal.PointProcesses
