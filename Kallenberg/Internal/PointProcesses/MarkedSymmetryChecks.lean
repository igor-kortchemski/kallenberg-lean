/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Mathlib.Probability.Independence.Process.Basic

/-! # Auxiliary results: independent increments and symmetry

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.MarkedPoisson`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-! ### Single-mark independence and symmetry checks -/

private lemma measure_unit_eq_smul_dirac (ν : Measure Unit) :
    ν = ν Set.univ • Measure.dirac () := by
  have h := Measure.map_const ν ()
  have hid : (fun _ : Unit ↦ ()) = id := by
    funext x
    cases x
    rfl
  rw [hid, Measure.map_id] at h
  exact h

private lemma marksOver_map_prod_unit {S : Type*} [MeasurableSpace S]
    (μ : Measure S) {B : Set S} (hB : MeasurableSet B) :
    ((μ.map fun s ↦ (s, ())).marksOver B) = (μ B) • Measure.dirac () := by
  let ν : Measure Unit := (μ.map fun s ↦ (s, ())).marksOver B
  have hν : ν Set.univ = μ B := by
    dsimp [ν]
    calc
      ((μ.map fun s ↦ (s, ())).marksOver B) Set.univ
          = (μ.map fun s ↦ (s, ())).restrict (B ×ˢ Set.univ) Set.univ := by
              rw [Measure.marksOver, Measure.snd_univ]
      _ = (μ.map fun s ↦ (s, ())) (B ×ˢ Set.univ) := Measure.restrict_apply_univ _
      _ = μ ((fun s : S ↦ (s, ())) ⁻¹' (B ×ˢ Set.univ)) := by
              exact Measure.map_apply (f := fun s : S ↦ (s, ())) (by fun_prop)
                (hB.prod MeasurableSet.univ)
      _ = μ B := by
              congr 1
              ext s
              simp
  change ν = (μ B) • Measure.dirac ()
  rw [measure_unit_eq_smul_dirac ν, hν]

/-- Check of `HasIndepMasses` and `HasIndepMarkedMasses`: for a single mark, the two notions agree.
-/
theorem hasIndepMarkedMasses_unit_iff {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S] {ξ : Ω → Measure S}
    (_hξ : Measurable ξ) :
    HasIndepMarkedMasses (fun ω ↦ (ξ ω).map fun s ↦ (s, ())) P ↔ HasIndepMasses ξ P := by
  constructor
  · intro h n B hB _ hdisj
    let Y : Fin n → Ω → Measure Unit :=
      fun i ω ↦ ((ξ ω).map fun s ↦ (s, ())).marksOver (B i)
    have hY : iIndepFun Y P := h n B hB ‹_› hdisj
    have htot : iIndepFun (fun i ω ↦ Y i ω Set.univ) P :=
      hY.comp (fun _ => fun ν : Measure Unit ↦ ν Set.univ)
        (fun _ => Measure.measurable_coe MeasurableSet.univ)
    have heq : ∀ i, (fun ω ↦ Y i ω Set.univ) =ᵐ[P] (fun ω ↦ ξ ω (B i)) := by
      intro i
      refine Filter.EventuallyEq.of_eq ?_
      funext ω
      have h := congrArg (fun ν : Measure Unit ↦ ν Set.univ)
        (marksOver_map_prod_unit (ξ ω) (hB i))
      simpa [Y] using h
    exact (iIndepFun_congr heq).mp htot
  · intro h n B hB _ hdisj
    have hξ'ind : iIndepFun (fun i ω ↦ ξ ω (B i)) P := h n B hB ‹_› hdisj
    have hg : Measurable (fun a : ℝ≥0∞ ↦ a • Measure.dirac ()) :=
      measurable_id.smul_measure _
    have hcomp : iIndepFun (fun i ω ↦ (ξ ω (B i)) • Measure.dirac ()) P :=
      hξ'ind.comp (fun _ => fun a : ℝ≥0∞ ↦ a • Measure.dirac ()) (fun _ => hg)
    have heq : ∀ i, (fun ω ↦ (ξ ω (B i)) • Measure.dirac ()) =ᵐ[P]
        (fun ω ↦ ((ξ ω).map fun s ↦ (s, ())).marksOver (B i)) := by
      intro i
      refine Filter.EventuallyEq.of_eq ?_
      funext ω
      exact (marksOver_map_prod_unit (ξ ω) (hB i)).symm
    exact (iIndepFun_congr heq).mp hcomp

/-! ### Finite partitions by Boolean atoms -/

private abbrev BddMeasurable (T : Type*) [MeasurableSpace T] [Bornology T] :=
  {C : Set T // MeasurableSet C ∧ Bornology.IsBounded C}

private def partitionAtom {T : Type*} {Pidx : Type*} [Fintype Pidx]
    (U : Set T) (C : Pidx → Set T) (χ : Pidx → Bool) : Set T :=
  U ∩ ⋂ p ∈ (Finset.univ : Finset Pidx), if χ p then C p else (C p)ᶜ

private lemma mem_partitionAtom {T : Type*} {Pidx : Type*} [Fintype Pidx]
    {U : Set T} {C : Pidx → Set T} {χ : Pidx → Bool} {x : T} :
    x ∈ partitionAtom U C χ ↔
      x ∈ U ∧ ∀ p, (χ p = true → x ∈ C p) ∧ (χ p = false → x ∉ C p) := by
  simp only [partitionAtom, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨hU, hp⟩
    refine ⟨hU, fun p => ?_⟩
    have h := hp p
    constructor
    · intro hχ
      simpa [hχ] using h
    · intro hχ
      simpa [hχ] using h
  · rintro ⟨hU, hp⟩
    refine ⟨hU, fun p => ?_⟩
    cases h : χ p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hp p).2 h
    · simp only [↓reduceIte]
      exact (hp p).1 h

private lemma measurableSet_partitionAtom {T : Type*} [MeasurableSpace T] {Pidx : Type*}
    [Fintype Pidx] {U : Set T} {C : Pidx → Set T} (hU : MeasurableSet U)
    (hC : ∀ p, MeasurableSet (C p)) (χ : Pidx → Bool) :
    MeasurableSet (partitionAtom U C χ) := by
  refine MeasurableSet.inter hU ?_
  refine Finset.measurableSet_biInter (Finset.univ : Finset Pidx) ?_
  intro p _
  by_cases h : χ p = true
  · simpa [h] using hC p
  · have h' : χ p = false := Bool.eq_false_iff.mpr h
    simpa [h'] using (hC p).compl

private lemma partitionAtom_subset {T : Type*} {Pidx : Type*} [Fintype Pidx]
    {U : Set T} {C : Pidx → Set T} (χ : Pidx → Bool) :
    partitionAtom U C χ ⊆ U := Set.inter_subset_left

private lemma pairwise_disjoint_partitionAtom {T : Type*} {Pidx : Type*} [Fintype Pidx]
    {U : Set T} {C : Pidx → Set T} :
    Pairwise fun χ χ' => Disjoint (partitionAtom U C χ) (partitionAtom U C χ') := by
  intro χ χ' hne
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [mem_partitionAtom] at hx hx'
  have hex : ∃ p, χ p ≠ χ' p := by
    by_contra h
    apply hne
    funext p
    by_contra hp
    exact h ⟨p, hp⟩
  obtain ⟨p, hp⟩ := hex
  cases hχ : χ p
  · cases hχ' : χ' p
    · exact hp (hχ.trans hχ'.symm)
    · exact (hx.2 p).2 hχ ((hx'.2 p).1 hχ')
  · cases hχ' : χ' p
    · exact (hx'.2 p).2 hχ' ((hx.2 p).1 hχ)
    · exact hp (hχ.trans hχ'.symm)

private lemma biUnion_partitionAtom {T : Type*} {Pidx : Type*} [Fintype Pidx] [DecidableEq Pidx]
    {U : Set T} {C : Pidx → Set T} (hCsub : ∀ p, C p ⊆ U) (p : Pidx) :
    C p = ⋃ χ ∈ (Finset.univ.filter fun χ : Pidx → Bool => χ p = true),
      partitionAtom U C χ := by
  classical
  ext x
  constructor
  · intro hx
    let χ : Pidx → Bool := fun q => decide (x ∈ C q)
    refine Set.mem_iUnion₂.mpr ⟨χ, ?_, ?_⟩
    · simp [χ, hx]
    · rw [mem_partitionAtom]
      refine ⟨hCsub p hx, fun q => ?_⟩
      by_cases hq : x ∈ C q <;> simp [χ, hq]
  · intro hx
    obtain ⟨χ, hχ, hxatom⟩ := Set.mem_iUnion₂.mp hx
    have hχp : χ p = true := by simpa using hχ
    rw [mem_partitionAtom] at hxatom
    exact (hxatom.2 p).1 hχp

private lemma measure_prod_partitionAtom {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {Pidx : Type*} [Fintype Pidx] [DecidableEq Pidx] {B : Set S} (hB : MeasurableSet B)
    {U : Set T} {C : Pidx → Set T} (hU : MeasurableSet U)
    (hC : ∀ p, MeasurableSet (C p)) (hCsub : ∀ p, C p ⊆ U)
    (μ : Measure (S × T)) (p : Pidx) :
    μ (B ×ˢ C p) =
      ∑ χ : Pidx → Bool, if χ p then μ (B ×ˢ partitionAtom U C χ) else 0 := by
  classical
  let s : Finset (Pidx → Bool) :=
    Finset.univ.filter fun χ : Pidx → Bool => χ p = true
  have hprod_union : B ×ˢ C p = ⋃ χ ∈ s, B ×ˢ partitionAtom U C χ := by
    rw [biUnion_partitionAtom hCsub p]
    ext x
    simp only [Set.mem_prod, Set.mem_iUnion₂]
    constructor
    · rintro ⟨hxB, χ, hχ, hxA⟩
      exact ⟨χ, hχ, hxB, hxA⟩
    · rintro ⟨χ, hχ, hxB, hxA⟩
      exact ⟨hxB, χ, hχ, hxA⟩
  have hdisj : (s : Set (Pidx → Bool)).PairwiseDisjoint
      (fun χ => B ×ˢ partitionAtom U C χ) := by
    intro χ _ χ' _ hne
    exact Set.Disjoint.set_prod_right (pairwise_disjoint_partitionAtom hne) B B
  have hmeas : ∀ χ ∈ s, MeasurableSet (B ×ˢ partitionAtom U C χ) := by
    intro χ _
    exact hB.prod (measurableSet_partitionAtom hU hC χ)
  rw [hprod_union, measure_biUnion_finset hdisj hmeas]
  dsimp [s]
  rw [Finset.sum_filter]

/-- The value of `μ.marksOver B` on a measurable set `C` is `μ (B × C)`. Here `B` need not be
measurable. -/
lemma marksOver_apply_of_measurable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure (S × T)) {B : Set S} {C : Set T}
    (hC : MeasurableSet C) : μ.marksOver B C = μ (B ×ˢ C) := by
  rw [Measure.marksOver, Measure.snd_apply hC, Measure.restrict_apply (measurable_snd hC)]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
  tauto

/-! ### Grouping independent coordinates -/

/-- If a family `Z i k` is independent over the product index, then the grouped variables
`ω ↦ (g i (fun k ↦ Z i k ω))_i` are independent. -/
private lemma iIndepFun_grouped {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {I K β : Type*} [MeasurableSpace β]
    {γ : I → Type*} [∀ i, MeasurableSpace (γ i)]
    {Z : I → K → Ω → β}
    (hZ : iIndepFun (fun p : I × K ↦ Z p.1 p.2) P)
    (hZmeas : ∀ i k, Measurable (Z i k))
    (g : ∀ i, (K → β) → γ i) (hg : ∀ i, Measurable (g i)) :
    iIndepFun (fun i ω ↦ g i (fun k ↦ Z i k ω)) P := by
  have hjoint_meas : Measurable (fun ω (p : I × K) ↦ Z p.1 p.2 ω) :=
    measurable_pi_iff.2 fun p ↦ hZmeas p.1 p.2
  have hZlaw : P.map (fun ω (p : I × K) ↦ Z p.1 p.2 ω) =
      Measure.infinitePi (fun p : I × K ↦ P.map (fun ω ↦ Z p.1 p.2 ω)) :=
    hZ.map_fun_eq_infinitePi_map (fun p ↦ hZmeas p.1 p.2)
  have hcurry : P.map (fun ω i (k : K) ↦ Z i k ω) =
      Measure.infinitePi (fun i : I ↦ Measure.infinitePi (fun k : K ↦ P.map (fun ω ↦ Z i k ω))) := by
    have hmap := congrArg
      (fun ρ : Measure (I × K → β) ↦ ρ.map (MeasurableEquiv.curry I K β)) hZlaw
    rw [Measure.map_map (MeasurableEquiv.curry I K β).measurable hjoint_meas] at hmap
    have hcomp : ((MeasurableEquiv.curry I K β) ∘
        (fun ω (p : I × K) ↦ Z p.1 p.2 ω)) = fun ω i (k : K) ↦ Z i k ω := by
      funext ω i k
      rfl
    rw [hcomp] at hmap
    rw [Measure.infinitePi_map_curry (fun (i : I) (k : K) ↦ P.map (fun ω ↦ Z i k ω))] at hmap
    exact hmap
  have hcurry_meas : Measurable (fun ω (i : I) (k : K) ↦ Z i k ω) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun k ↦ hZmeas i k
  have hgmap_meas : Measurable (fun x : I → K → β ↦ fun i ↦ g i (x i)) :=
    measurable_pi_iff.2 fun i ↦ (hg i).comp (measurable_pi_apply i)
  have hmapg : P.map (fun ω i ↦ g i (fun k ↦ Z i k ω)) =
      Measure.infinitePi (fun i : I ↦
        (Measure.infinitePi (fun k : K ↦ P.map (fun ω ↦ Z i k ω))).map (g i)) := by
    have hmap := congrArg
      (fun ρ : Measure (I → K → β) ↦ ρ.map (fun x : I → K → β ↦ fun i ↦ g i (x i))) hcurry
    rw [Measure.map_map hgmap_meas hcurry_meas] at hmap
    have hcomp : ((fun x : I → K → β ↦ fun i ↦ g i (x i)) ∘
        (fun ω (i : I) (k : K) ↦ Z i k ω)) = fun ω i ↦ g i (fun k ↦ Z i k ω) := by
      funext ω i
      rfl
    rw [hcomp] at hmap
    rw [Measure.infinitePi_map_pi (μ := fun i : I ↦ Measure.infinitePi (fun k : K ↦ P.map (fun ω ↦ Z i k ω))) (fun i ↦ hg i)] at hmap
    exact hmap
  have hZi : ∀ i, P.map (fun ω ↦ g i (fun k ↦ Z i k ω)) =
      (Measure.infinitePi (fun k : K ↦ P.map (fun ω ↦ Z i k ω))).map (g i) := by
    intro i
    have hZind : iIndepFun (fun k ω ↦ Z i k ω) P := by
      refine hZ.precomp (g := fun k : K ↦ (i, k)) ?_
      intro k₁ k₂ h
      exact congrArg Prod.snd h
    have hZilaw : P.map (fun ω k ↦ Z i k ω) =
        Measure.infinitePi (fun k : K ↦ P.map (fun ω ↦ Z i k ω)) :=
      hZind.map_fun_eq_infinitePi_map (fun k ↦ hZmeas i k)
    rw [← hZilaw]
    rw [Measure.map_map (hg i) (measurable_pi_iff.2 fun k ↦ hZmeas i k)]
    rfl
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun i ω ↦ g i (fun k ↦ Z i k ω))
    (fun i ↦ (hg i).comp (measurable_pi_iff.2 fun k ↦ hZmeas i k))).2 ?_
  rw [hmapg]
  congr 1
  funext i
  exact (hZi i).symm

/-! ### Independent increments of Poisson processes imply independent marked masses -/

/-- Check of `HasIndepMarkedMasses`: a Poisson process on `S × T` has independent `S`-increments. It
need not be a marked point process. -/
theorem hasIndepMarkedMasses_of_isPoissonProcess {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [Bornology T] [LocalizedSpace T]
    {ξ : Ω → Measure (S × T)} {μ : Measure (S × T)} [μ.IsBoundedlyFinite]
    (hξ : IsPoissonProcess ξ μ P) : HasIndepMarkedMasses ξ P := by
  classical
  intro n B hBmeas hBbdd hdisj
  let η : Fin n → Ω → Measure T := fun i ω => (ξ ω).marksOver (B i)
  change iIndepFun η P
  have hproc : iIndepFun (fun (i : Fin n) ω (C : BddMeasurable T) ↦ η i ω C.1) P := by
    refine ProbabilityTheory.iIndepFun.iIndepFun_process ?_ ?_
    · intro i C
      have hfun : (fun ω : Ω ↦ η i ω C.1) = fun ω => ξ ω (B i ×ˢ C.1) := by
        funext ω
        exact marksOver_apply_of_measurable (ξ ω) C.2.1
      rw [hfun]
      exact (Measure.measurable_coe ((hBmeas i).prod C.2.1)).comp hξ.measurable
    · intro I J
      let Pidx := Σ i : I, J i
      let Cset : Pidx → Set T := fun p => (p.2 : BddMeasurable T).1
      have hCmeas : ∀ p : Pidx, MeasurableSet (Cset p) := fun p => (p.2 : BddMeasurable T).2.1
      have hCbdd : ∀ p : Pidx, Bornology.IsBounded (Cset p) := fun p => (p.2 : BddMeasurable T).2.2
      have hbUnion : Bornology.IsBounded (⋃ p : Pidx, Cset p) := by
        rw [Bornology.isBounded_iUnion]
        exact hCbdd
      obtain ⟨m, hmU⟩ := LocalizedSpace.exists_subset_seq hbUnion
      let U : Set T := LocalizedSpace.seq T m
      have hUmeas : MeasurableSet U := LocalizedSpace.measurableSet_seq m
      have hUbdd : Bornology.IsBounded U := LocalizedSpace.isBounded_seq m
      have hCsub : ∀ p : Pidx, Cset p ⊆ U := fun p =>
        (Set.subset_iUnion Cset p).trans hmU
      let atom : (Pidx → Bool) → Set T := fun χ => partitionAtom U Cset χ
      have hatom_meas : ∀ χ, MeasurableSet (atom χ) :=
        fun χ => measurableSet_partitionAtom hUmeas hCmeas χ
      have hZmeas : ∀ (i : I) (χ : Pidx → Bool),
          Measurable (fun ω : Ω => ξ ω (B i.1 ×ˢ atom χ)) := by
        intro i χ
        exact (Measure.measurable_coe ((hBmeas i.1).prod (hatom_meas χ))).comp hξ.measurable
      have hZbdd : ∀ (i : I) (χ : Pidx → Bool),
          Bornology.IsBounded (B i.1 ×ˢ atom χ) := by
        intro i χ
        exact (hBbdd i.1).prod (hUbdd.subset (partitionAtom_subset χ))
      have hZlt : ∀ (i : I) (χ : Pidx → Bool), μ (B i.1 ×ˢ atom χ) ≠ ∞ := by
        intro i χ
        exact (‹μ.IsBoundedlyFinite›.measure_lt_top_of_isBounded (hZbdd i χ)).ne
      have hZdisj : Pairwise (Function.onFun Disjoint
          (fun q : I × (Pidx → Bool) => B q.1.1 ×ˢ atom q.2)) := by
        intro q q' hne
        change Disjoint (B q.1.1 ×ˢ atom q.2) (B q'.1.1 ×ˢ atom q'.2)
        rw [Set.disjoint_prod]
        by_cases hi : q.1 = q'.1
        · right
          have hχ : q.2 ≠ q'.2 := fun h => hne (Prod.ext hi h)
          exact pairwise_disjoint_partitionAtom hχ
        · left
          have hfin : q.1.1 ≠ q'.1.1 := fun h => hi (Subtype.ext h)
          exact hdisj hfin
      let e : Fin (Fintype.card (I × (Pidx → Bool))) ≃ I × (Pidx → Bool) :=
        (Fintype.equivFin (I × (Pidx → Bool))).symm
      let D : Fin (Fintype.card (I × (Pidx → Bool))) → Set (S × T) :=
        fun j => B (e j).1.1 ×ˢ atom (e j).2
      have hDmeas : ∀ j, MeasurableSet (D j) := fun j =>
        (hBmeas (e j).1.1).prod (hatom_meas (e j).2)
      have hDlt : ∀ j, μ (D j) ≠ ∞ := fun j => hZlt (e j).1 (e j).2
      have hDdisj : Pairwise (Function.onFun Disjoint D) := by
        intro j j' hjj'
        exact hZdisj (e.injective.ne hjj')
      have hZind_fin : iIndepFun (fun j ω => ξ ω (D j)) P :=
        hξ.iIndepFun_apply _ D hDmeas hDlt hDdisj
      have hZind : iIndepFun (fun (q : I × (Pidx → Bool)) (ω : Ω) =>
          ξ ω (B q.1.1 ×ˢ atom q.2)) P := by
        have h := hZind_fin.precomp (g := e.symm) e.symm.injective
        simpa [D] using h
      let gfun : ∀ i : I, ((Pidx → Bool) → ℝ≥0∞) → ((j : J i) → ℝ≥0∞) :=
        fun i f j => ∑ χ : Pidx → Bool, if χ ⟨i, j⟩ then f χ else 0
      have hgfun : ∀ i : I, Measurable (gfun i) := by
        intro i
        rw [measurable_pi_iff]
        intro j
        dsimp [gfun]
        refine Finset.measurable_sum (Finset.univ : Finset (Pidx → Bool)) fun χ _ => ?_
        by_cases h : χ ⟨i, j⟩ = true
        · simp only [h, ite_true]
          exact measurable_pi_apply χ
        · have h' : χ ⟨i, j⟩ = false := Bool.eq_false_iff.mpr h
          simp only [h', Bool.false_eq_true, ite_false]
          exact measurable_const
      have hY : iIndepFun (fun i ω =>
          gfun i (fun χ => ξ ω (B i.1 ×ˢ atom χ))) P :=
        iIndepFun_grouped
          (Z := fun (i : I) (χ : Pidx → Bool) (ω : Ω) => ξ ω (B i.1 ×ˢ atom χ))
          hZind hZmeas gfun hgfun
      have hYeq : (fun (i : I) (ω : Ω) (j : J i) =>
          gfun i (fun χ => ξ ω (B i.1 ×ˢ atom χ)) j) =
          (fun (i : I) (ω : Ω) (j : J i) => η i.1 ω j.1.1) := by
        funext i ω j
        dsimp [gfun, atom, η]
        rw [marksOver_apply_of_measurable (ξ ω) (C := j.1.1) j.1.2.1]
        exact (measure_prod_partitionAtom (hB := hBmeas i.1) hUmeas hCmeas hCsub
          (ξ ω) ⟨i, j⟩).symm
      have hYfin : iIndepFun (fun (i : I) ω (j : J i) => η i.1 ω j.1.1) P := by
        rw [← hYeq]
        exact hY
      exact hYfin
  let BddT := BddMeasurable T
  let m₂ : Fin n → MeasurableSpace Ω :=
    fun i => (inferInstance : MeasurableSpace (BddT → ℝ≥0∞)).comap
      (fun ω (C : BddT) => η i ω C.1)
  have hproc_ind : iIndep m₂ P := by
    simpa [m₂] using hproc.iIndep
  have hle : ∀ i : Fin n,
      (inferInstance : MeasurableSpace (Measure T)).comap (η i) ≤ m₂ i := by
    intro i
    have hmeas_i : Measurable[m₂ i] (η i) := by
      rw [Measure.measurable_measure]
      intro C hC
      have hcoord : Measurable[m₂ i] (fun ω (D : BddT) => η i ω D.1) := by
        simpa [m₂] using comap_measurable (m := (inferInstance : MeasurableSpace (BddT → ℝ≥0∞)))
          (fun ω (D : BddT) => η i ω D.1)
      let D : ℕ → BddT := fun k =>
        ⟨C ∩ LocalizedSpace.seq T k,
          hC.inter (LocalizedSpace.measurableSet_seq k),
          (LocalizedSpace.isBounded_seq k).subset Set.inter_subset_right⟩
      have hUnion : (⋃ k, C ∩ LocalizedSpace.seq T k) = C := by
        rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
      have hmono : Monotone (fun k => C ∩ LocalizedSpace.seq T k) :=
        fun _ _ hmn => Set.inter_subset_inter_right C (LocalizedSpace.monotone_seq hmn)
      have heval : (fun ω : Ω => η i ω C) = fun ω => ⨆ k, η i ω (D k).1 := by
        funext ω
        calc
          η i ω C = η i ω (⋃ k, C ∩ LocalizedSpace.seq T k) := by rw [hUnion]
          _ = ⨆ k, η i ω (C ∩ LocalizedSpace.seq T k) := hmono.measure_iUnion
          _ = ⨆ k, η i ω (D k).1 := rfl
      rw [heval]
      exact Measurable.iSup fun k => (measurable_pi_apply (D k)).comp hcoord
    exact hmeas_i.comap_le
  have hfinal : iIndep (fun i : Fin n =>
      (inferInstance : MeasurableSpace (Measure T)).comap (η i)) P :=
    iIndep_of_iIndep_of_le hproc_ind hle
  exact (iIndepFun_iff_iIndep
    (fun _ : Fin n => (inferInstance : MeasurableSpace (Measure T))) η P).mpr hfinal

/-! ### Marked point process from a sum of Dirac measures -/

/-- Check of `IsMarkedPointProcess`: for fixed points `(s_i, t_i)`, it means that the `s_i` are
distinct. -/
theorem isMarkedPointProcess_sum_dirac_iff {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [MeasurableSpace T] [MeasurableSingletonClass S]
    [Bornology S] [Bornology T] {ι : Type*} [Countable ι] {s : ι → S} {t : ι → T}
    (hfin : (Measure.sum fun i ↦ Measure.dirac (s i, t i)).IsBoundedlyFinite) :
    IsMarkedPointProcess (fun _ : Ω ↦ Measure.sum fun i ↦ Measure.dirac (s i, t i)) P ↔
      Function.Injective s := by
  classical
  let μs : Measure (S × T) := Measure.sum fun i ↦ Measure.dirac (s i, t i)
  have hpt : μs.IsPointMeasure := isPointMeasure_sum_dirac _ hfin
  have hslice : ∀ s0 : S, μs ({s0} ×ˢ Set.univ) =
      ∑' k, (if s k = s0 then (1 : ℝ≥0∞) else 0) := by
    intro s0
    dsimp [μs]
    rw [Measure.sum_apply_of_countable]
    congr 1
    ext k
    have hmeas : MeasurableSet ({s0} ×ˢ (Set.univ : Set T)) :=
      (MeasurableSet.singleton s0).prod MeasurableSet.univ
    rw [Measure.dirac_apply' _ hmeas]
    by_cases hk : s k = s0 <;> simp [Set.indicator, hk, Set.mem_prod]
  constructor
  · intro h
    have hle : ∀ s0 : S, μs ({s0} ×ˢ Set.univ) ≤ 1 := by
      intro s0
      exact Filter.eventually_const.mp h.ae_le_one s0
    intro i j hij
    by_contra hne
    have hge : (2 : ℝ≥0∞) ≤ μs ({s i} ×ˢ Set.univ) := by
      rw [hslice (s i)]
      refine le_trans ?_ (ENNReal.sum_le_tsum ({i, j} : Finset ι)
        (f := fun k ↦ if s k = s i then (1 : ℝ≥0∞) else 0))
      rw [Finset.sum_pair hne]
      simp [hij.symm]
      norm_num
    have hle1 := hle (s i)
    have : (2 : ℝ≥0∞) ≤ 1 := hge.trans hle1
    norm_num at this
  · intro hs
    refine
      { measurable := measurable_const
        ae_isBoundedlyFinite := Filter.Eventually.of_forall fun _ ↦ hfin
        ae_isPointMeasure := Filter.Eventually.of_forall fun _ ↦ hpt
        ae_le_one := ?_ }
    rw [Filter.eventually_const]
    intro s0
    rw [hslice s0]
    by_cases hne : ∃ i, s i = s0
    · obtain ⟨i, hi⟩ := hne
      have huniq : ∀ k, s k = s0 ↔ k = i := by
        intro k
        constructor
        · intro hk
          exact hs (hk.trans hi.symm)
        · intro hk
          rw [hk, hi]
      rw [tsum_eq_single i (fun k hk ↦ by simp [huniq k, hk])]
      simp [hi]
    · have hzero : ∀ k, s k ≠ s0 := by simpa using hne
      simp [hzero]

/-! ### Symmetry under measure-preserving maps -/

/-- Check of `IsSymmetricUnder`: the fixed measures `c μ` are `μ`-symmetric, and a fixed point of
the line is not symmetric for Lebesgue measure. -/
theorem isSymmetricUnder_const_smul_and_not_dirac {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] :
    (∀ (μ : Measure S) (c : ℝ≥0), IsSymmetricUnder (fun _ : Ω ↦ c • μ) μ P) ∧
      ∀ x : ℝ, ¬ IsSymmetricUnder (fun _ : Ω ↦ Measure.dirac x) (volume : Measure ℝ) P := by
  constructor
  · intro μ c f hf
    have hmap : (c • μ).map f = c • μ := by
      rw [Measure.map_smul c hf.aemeasurable, hf.map_eq]
    have hfun : (fun _ : Ω ↦ (c • μ).map f) = fun _ : Ω ↦ c • μ := by
      funext _
      exact hmap
    rw [hfun]
    exact IdentDistrib.refl measurable_const.aemeasurable
  · intro x h
    let f : ℝ → ℝ := fun y ↦ y + 1
    have hf : MeasurePreserving f volume volume := measurePreserving_add_right volume (1 : ℝ)
    have hdist : IdentDistrib (fun _ : Ω ↦ (Measure.dirac x).map f)
        (fun _ : Ω ↦ Measure.dirac x) P P := by
      simpa using h f hf
    have hmapf : (Measure.dirac x).map f = Measure.dirac (x + 1) := by
      simp [f]
    let A : Set (Measure ℝ) := {ν | ν ({x + 1} : Set ℝ) = 1}
    have hA : MeasurableSet A := by
      have hmeas : Measurable (fun ν : Measure ℝ ↦ ν ({x + 1} : Set ℝ)) :=
        Measure.measurable_coe (MeasurableSet.singleton (x + 1))
      exact hmeas (measurableSet_singleton (1 : ℝ≥0∞))
    have hEq := hdist.measure_mem_eq hA
    have hmem1 : ∀ ω : Ω, (fun ω ↦ (Measure.dirac x).map f) ω ∈ A := by
      intro ω
      change (Measure.dirac x).map f ({x + 1} : Set ℝ) = 1
      rw [hmapf, Measure.dirac_apply' _ (MeasurableSet.singleton (x + 1))]
      simp
    have hmem0 : ∀ ω : Ω, (fun _ : Ω ↦ Measure.dirac x) ω ∉ A := by
      intro ω
      change ¬ (Measure.dirac x) ({x + 1} : Set ℝ) = 1
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton (x + 1))]
      simp [show x ≠ x + 1 by linarith]
    have hpre1 : (fun ω : Ω ↦ (Measure.dirac x).map f) ⁻¹' A = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact hmem1 ω
    have hpre0 : (fun _ : Ω ↦ Measure.dirac x) ⁻¹' A = (∅ : Set Ω) := by
      ext ω
      simp [hmem0 ω]
    rw [hpre1, hpre0, measure_univ, measure_empty] at hEq
    exact one_ne_zero hEq

end Kallenberg.Internal.PointProcesses
