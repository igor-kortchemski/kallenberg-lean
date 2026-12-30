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
public import Kallenberg.Internal.PointProcesses.MarkedMeasureSeries

/-! The Poisson-integral criterion for almost-sure finiteness of marked integrals. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] localizedSpace_unit

private lemma min_le_four_mul_min_of_le {a b : ℝ≥0∞} (h : a ≤ 4 * b) :
    min a 1 ≤ 4 * min b 1 := by
  by_cases hb : 1 ≤ b
  · calc min a 1 ≤ 1 := min_le_right _ _
      _ ≤ 4 * 1 := by norm_num
      _ = 4 * min b 1 := by rw [min_eq_right hb]
  · have hb1 : b ≤ 1 := le_of_not_ge hb
    have hb4 : 4 * b ≤ 4 := by
      calc 4 * b ≤ 4 * 1 := by gcongr
        _ = 4 := by norm_num
    have ha : a ≤ 4 := h.trans hb4
    have hmin : min a 1 ≤ a := min_le_left _ _
    calc min a 1 ≤ a := hmin
      _ ≤ 4 * b := h
      _ = 4 * min b 1 := by rw [min_eq_left hb1]

private lemma marksOver_isBoundedlyFinite_of_bounded {S T : Type*} [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [Bornology T] [LocalizedSpace T]
    {μ : Measure (S × T)} [μ.IsBoundedlyFinite] {B : Set S} (hBb : Bornology.IsBounded B) :
    (μ.marksOver B).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro C hC hCb
  rw [marksOver_apply_of_measurable μ hC]
  obtain ⟨m, hm⟩ := LocalizedSpace.exists_subset_seq hBb
  obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hCb
  have hprod : Bornology.IsBounded (LocalizedSpace.seq S m ×ˢ LocalizedSpace.seq T n) :=
    (LocalizedSpace.isBounded_seq m).prod (LocalizedSpace.isBounded_seq n)
  exact (measure_mono (Set.prod_mono hm hn)).trans_lt
    (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded hprod)

private lemma isPoissonProcess_marksOver {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [Bornology T] [LocalizedSpace T]
    {P : Measure Ω} {ξ : Ω → Measure (S × T)} {μ : Measure (S × T)}
    [μ.IsBoundedlyFinite] (hξ : IsPoissonProcess ξ μ P) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) :
    IsPoissonProcess (fun ω ↦ (ξ ω).marksOver B) (μ.marksOver B) P := by
  have : (μ.marksOver B).IsBoundedlyFinite :=
    marksOver_isBoundedlyFinite_of_bounded hBb
  have : SigmaFinite (μ.marksOver B) :=
    Measure.sigmaFinite_of_isBoundedlyFinite (μ.marksOver B)
  refine ⟨(measurable_marksOver_of_measurableSet hB).comp hξ.measurable, inferInstance, ?_, ?_⟩
  · intro C hC hνC
    have hμC : μ (B ×ˢ C) ≠ ∞ := by
      rw [← marksOver_apply_of_measurable μ hC]
      exact hνC
    have hlaw := hξ.hasLaw_apply (B ×ˢ C) (hB.prod hC) hμC
    have hνCeq : (μ.marksOver B) C = μ (B ×ˢ C) := marksOver_apply_of_measurable μ hC
    rw [hνCeq]
    refine hlaw.congr ?_
    filter_upwards with ω
    exact marksOver_apply_of_measurable (ξ ω) hC
  · intro n C hC hνC hdisj
    have hμCi : ∀ i, μ (B ×ˢ C i) ≠ ∞ := fun i => by
      rw [← marksOver_apply_of_measurable μ (hC i)]
      exact hνC i
    have hind := hξ.iIndepFun_apply n (fun i => B ×ˢ C i)
      (fun i => hB.prod (hC i)) hμCi
      (fun i j hij => Set.Disjoint.set_prod_right (hdisj hij) B B)
    refine (iIndepFun_congr (f := fun (i : Fin n) (ω : Ω) => ξ ω (B ×ˢ C i))
      (g := fun (i : Fin n) (ω : Ω) => ((ξ ω).marksOver B) (C i)) ?_).mp hind
    intro i
    filter_upwards with ω
    exact (marksOver_apply_of_measurable (ξ ω) (hC i)).symm

private lemma poisson_min_lintegral_comparison {Ω T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace T] {P : Measure Ω}
    {ξ : Ω → Measure T} {ν : Measure T} (hξ : IsPoissonProcess ξ ν P)
    {f : T → ℝ≥0∞} (hf : Measurable f) :
    let I := ∫⁻ x, min (f x) 1 ∂ν
    let E := ∫⁻ ω, min (∫⁻ x, f x ∂ξ ω) 1 ∂P
    min I 1 ≤ 8 * E ∧ E ≤ 4 * min I 1 := by
  intro I E
  let J := ∫⁻ x, ENNReal.oneSubExpNeg (f x) ∂ν
  let X : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, f x ∂ξ ω
  have hJ_le_I : J ≤ I := by
    apply lintegral_mono
    intro x
    exact oneSubExpNeg_le_min_self (f x)
  have hI_le_4J : I ≤ 4 * J := by
    calc I ≤ ∫⁻ x, 4 * ENNReal.oneSubExpNeg (f x) ∂ν := by
          apply lintegral_mono
          intro x
          exact min_le_four_mul_oneSubExpNeg (f x)
      _ = 4 * J := lintegral_const_mul' _ _ (by norm_num)
  have hE_exp : ∫⁻ ω, ENNReal.oneSubExpNeg (X ω) ∂P =
      ENNReal.oneSubExpNeg J := by
    simpa [X, J] using lintegral_oneSubExpNeg_poisson hξ hf
  have hE1_le_E : ∫⁻ ω, ENNReal.oneSubExpNeg (X ω) ∂P ≤ E := by
    apply lintegral_mono
    intro ω
    exact oneSubExpNeg_le_min_self (X ω)
  have hE_le_E1 : E ≤ 4 * ∫⁻ ω, ENNReal.oneSubExpNeg (X ω) ∂P := by
    calc E ≤ ∫⁻ ω, 4 * ENNReal.oneSubExpNeg (X ω) ∂P := by
          apply lintegral_mono
          intro ω
          exact min_le_four_mul_oneSubExpNeg (X ω)
      _ = 4 * ∫⁻ ω, ENNReal.oneSubExpNeg (X ω) ∂P :=
          lintegral_const_mul' _ _ (by norm_num)
  constructor
  · have hminJ : min I 1 ≤ 4 * min J 1 := min_le_four_mul_min_of_le hI_le_4J
    calc min I 1 ≤ 4 * min J 1 := hminJ
      _ ≤ 4 * (2 * ENNReal.oneSubExpNeg J) := by
          gcongr
          exact min_le_two_mul_oneSubExpNeg J
      _ = 8 * ENNReal.oneSubExpNeg J := by
          rw [← mul_assoc]; norm_num
      _ = 8 * ∫⁻ ω, ENNReal.oneSubExpNeg (X ω) ∂P := by rw [hE_exp]
      _ ≤ 8 * E := by gcongr
  · calc E ≤ 4 * ∫⁻ ω, ENNReal.oneSubExpNeg (X ω) ∂P := hE_le_E1
      _ = 4 * ENNReal.oneSubExpNeg J := by rw [hE_exp]
      _ ≤ 4 * min J 1 := by gcongr; exact oneSubExpNeg_le_min_self J
      _ ≤ 4 * min I 1 := by gcongr

private lemma measure_eq_restrict_none_add_sum_sites {S T : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace T] (μ : Measure (S × T)) {D : Set S}
    (hD : D.Countable) :
    μ = μ.restrict (Dᶜ ×ˢ Set.univ) +
      Measure.sum (fun s : D => μ.restrict ({s.1} ×ˢ Set.univ)) := by
  have : Countable D := hD.to_subtype
  let E : Option D → Set (S × T) := fun o =>
    o.elim (Dᶜ) (fun s => {s.1}) ×ˢ Set.univ
  have hEmeas : ∀ o, MeasurableSet (E o) := by
    intro o; cases o with
    | none => exact (hD.measurableSet.compl).prod MeasurableSet.univ
    | some s => exact (measurableSet_singleton s.1).prod MeasurableSet.univ
  have hEdisj : Pairwise (Function.onFun Disjoint E) := by
    intro a b hab
    cases a with
    | none => cases b with
      | none => exact absurd rfl hab
      | some t =>
          exact Set.disjoint_prod.2 (Or.inl <| Set.disjoint_left.mpr fun x hx hxt => by
            simp only [Option.elim_none, Option.elim_some] at hx hxt
            rw [Set.mem_compl_iff] at hx
            exact hx (hxt ▸ t.2))
    | some s => cases b with
      | none =>
          exact Set.disjoint_prod.2 (Or.inl <| Set.disjoint_left.mpr fun x hx hxs => by
            simp only [Option.elim_none, Option.elim_some] at hx hxs
            rw [Set.mem_compl_iff] at hxs
            exact hxs (hx ▸ s.2))
      | some t =>
          exact Set.disjoint_prod.2 (Or.inl <|
            Set.disjoint_singleton.2 fun h => hab (congrArg some (Subtype.ext h)))
  have hUnion : (⋃ o, E o) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, E, Set.mem_prod]
    by_cases hz : z.1 ∈ D
    · refine ⟨some ⟨z.1, hz⟩, ?_, trivial⟩
      simp
    · exact ⟨none, hz, trivial⟩
  have hpart := Measure.restrict_iUnion (μ := μ) (s := E) hEdisj hEmeas
  rw [hUnion, Measure.restrict_univ] at hpart
  calc
    μ = Measure.sum (fun o => μ.restrict (E o)) := hpart
    _ = μ.restrict (E none) + Measure.sum (fun s : D => μ.restrict (E (some s))) :=
      measure_sum_option_eq _
    _ = μ.restrict (Dᶜ ×ˢ Set.univ) +
        Measure.sum (fun s : D => μ.restrict ({s.1} ×ˢ Set.univ)) := rfl

private lemma iIndepFun_marksOver_nat_of_hasIndepMarkedMasses {Ω S T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S] [MeasurableSpace T]
    {P : Measure Ω} {ξ : Ω → Measure (S × T)}
    (h : HasIndepMarkedMasses ξ P) {B : ℕ → Set S}
    (hB : ∀ n, MeasurableSet (B n)) (hBb : ∀ n, Bornology.IsBounded (B n))
    (hd : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun n ω ↦ (ξ ω).marksOver (B n)) P := by
  rw [iIndepFun_iff_finset]
  intro s
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  have hcard := h (Fintype.card s) (fun i => B (e.symm i).1)
    (fun i => hB _) (fun i => hBb _)
    (fun i j hij => hd fun hbij => hij (e.symm.injective (Subtype.ext hbij)))
  have hpre : iIndepFun (fun (i : s) ω => (ξ ω).marksOver
      (B ((e.symm (e i) : s) : ℕ))) P := hcard.precomp (g := e) e.injective
  refine (iIndepFun_congr (f := fun (i : s) ω => (ξ ω).marksOver
      (B ((e.symm (e i) : s) : ℕ)))
    (g := fun (i : s) ω => (ξ ω).marksOver (B i.1)) ?_).mp hpre
  intro i
  filter_upwards with ω
  simp [e.symm_apply_apply]

private lemma tsum_lt_top_of_tsum_min_one {a : ℕ → ℝ≥0∞} (hfin : ∀ n, a n < ∞)
    (hmin : (∑' n, min (a n) 1) < ∞) : (∑' n, a n) < ∞ := by
  have hreal : Summable fun n => (min (a n) 1).toReal :=
    ENNReal.summable_toReal hmin.ne
  have hev := hreal.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have htail : ∀ n, N ≤ n → min (a n) 1 = a n := by
    intro n hn
    have hlt : (min (a n) 1).toReal < 1 := hN n hn
    by_cases hle : a n ≤ 1
    · exact min_eq_left hle
    · have hm : min (a n) 1 = 1 := min_eq_right (le_of_not_ge hle)
      rw [hm] at hlt; simp at hlt
  have hsplit := ENNReal.sum_add_tsum_compl (s := Finset.range N) (f := fun n => a n)
  rw [← hsplit]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun n _ => hfin n, ?_⟩
  have hcomp : (∑' n : {n : ℕ // n ∉ (Finset.range N : Set ℕ)}, a n.1) =
      ∑' n : {n : ℕ // n ∉ (Finset.range N : Set ℕ)}, min (a n.1) 1 := by
    apply tsum_congr; intro n
    refine (htail n.1 ?_).symm
    by_contra hltN
    exact n.2 (Finset.mem_range.mpr (Nat.lt_of_not_ge hltN))
  change (∑' n : {n : ℕ // n ∉ (Finset.range N : Set ℕ)}, a n.1) < ∞
  rw [hcomp]
  have hsub : (∑' n : {n : ℕ // n ∉ (Finset.range N : Set ℕ)}, min (a n.1) 1) =
      ∑' n, if n ∈ Finset.range N then 0 else min (a n) 1 := by
    let s : Set ℕ := (Finset.range N : Finset ℕ)
    change (∑' n : (sᶜ : Set ℕ), min (a n.1) 1) = _
    rw [tsum_subtype (sᶜ : Set ℕ) (fun n => min (a n) 1)]
    apply tsum_congr; intro n
    by_cases hn : n ∈ Finset.range N
    · have hn' : n ∈ s := by simpa [s] using hn
      simp [Set.indicator, hn, hn']
    · have hn' : n ∉ s := by simpa [s] using hn
      simp [Set.indicator, hn, hn']
  rw [hsub]
  exact lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => by
    by_cases hn : n ∈ Finset.range N <;> simp [hn]) hmin

private lemma marksOver_iUnion {S T ι : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [Countable ι] (μ : Measure (S × T)) {A : ι → Set S} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) :
    μ.marksOver (⋃ i, A i) = Measure.sum (fun i => μ.marksOver (A i)) := by
  ext C hC
  rw [marksOver_apply_of_measurable μ hC, Measure.sum_apply _ hC]
  have hset : (⋃ i, A i) ×ˢ C = ⋃ i, A i ×ˢ C := by
    ext x; simp [Set.mem_prod]
  rw [hset]
  rw [measure_iUnion (fun i j hij => Set.Disjoint.set_prod_left (hd hij) _ _)
    (fun i => (hA i).prod hC)]
  exact tsum_congr fun i => (marksOver_apply_of_measurable μ hC).symm

/-- [kallenberg2021], proof of Corollary 15.11: for an extended Poisson process `η` on `S × (0, ∞)`
and a measurable set `B`, the integral `∫ x η (B × dx)` is almost surely finite iff
`∫ (x ∧ 1) E η (B × dx) < ∞`. -/
theorem ae_lintegral_marksOver_lt_top_iff {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
    [LocalizedSpace S] {η : Ω → Measure (S × JumpSize)} (hη : IsExtendedPoissonProcess η P)
    {B : Set S} (hB : MeasurableSet B) :
    (∀ᵐ ω ∂P, ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(η ω).marksOver B < ∞) ↔
      ∫⁻ x, min (x.toNNReal : ℝ≥0∞) 1 ∂(P.bind η).marksOver B < ∞ := by
  classical
  let μ := P.bind η
  let D : Set S := μ.fixedSites
  have hDcount : D.Countable := countable_fixedSites hη.isMarkedPointProcess.toIsRandomMeasure
  have hDcmeas : MeasurableSet Dᶜ := hDcount.measurableSet.compl
  have : Countable D := hDcount.to_subtype
  let f : JumpSize → ℝ≥0∞ := fun x => (x.toNNReal : ℝ≥0∞)
  let g : JumpSize → ℝ≥0∞ := fun x => min (x.toNNReal : ℝ≥0∞) 1
  have hf : Measurable f := measurable_coe_nnreal_ennreal.comp JumpSize.measurable_toNNReal
  have hg : Measurable g := hf.min measurable_const
  have hfinf : ∀ x, f x ≠ ∞ := fun x => ENNReal.coe_ne_top
  -- complement process
  let ηc : Ω → Measure (S × JumpSize) := fun ω =>
    (η ω).restrict (Dᶜ ×ˢ Set.univ)
  let μc : Measure (S × JumpSize) := μ.restrict (Dᶜ ×ˢ Set.univ)
  have hηc_meas : Measurable ηc :=
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hDcmeas.prod MeasurableSet.univ)).comp
      hη.isMarkedPointProcess.measurable
  have hηc_proc : IsPoissonProcess ηc μc P := hη.isPoissonProcess_compl
  have hηc_ae_bf : ∀ᵐ ω ∂P, (ηc ω).IsBoundedlyFinite := by
    filter_upwards [hη.isMarkedPointProcess.toIsRandomMeasure.ae_isBoundedlyFinite] with ω hω
    rw [Measure.isBoundedlyFinite_iff_measurable]
    intro C hC hCb
    change ((η ω).restrict (Dᶜ ×ˢ Set.univ)) C < ∞
    rw [Measure.restrict_apply hC]
    exact hω.measure_lt_top_of_isBounded (hCb.subset Set.inter_subset_left)
  have hμc_bf : μc.IsBoundedlyFinite :=
    isBoundedlyFinite_of_isPoissonProcess_of_ae_isBoundedlyFinite hηc_proc hηc_ae_bf
  have : μc.IsBoundedlyFinite := hμc_bf
  -- bounded disjoint exhaustion of `B ∩ Dᶜ`
  let base : ℕ → Set S := disjointed (LocalizedSpace.seq S)
  have hbase_meas : ∀ n, MeasurableSet (base n) := fun n =>
    MeasurableSet.disjointed (LocalizedSpace.measurableSet_seq (S := S)) n
  have hbase_bdd : ∀ n, Bornology.IsBounded (base n) := fun n =>
    (LocalizedSpace.isBounded_seq n).subset (disjointed_subset _ n)
  have hbase_disj : Pairwise (Function.onFun Disjoint base) := disjoint_disjointed _
  have hbase_union : (⋃ n, base n) = Set.univ := by
    rw [iUnion_disjointed, LocalizedSpace.iUnion_seq]
  let Bp : ℕ → Set S := fun n => (B ∩ Dᶜ) ∩ base n
  have hBp_meas : ∀ n, MeasurableSet (Bp n) := fun n =>
    (hB.inter hDcmeas).inter (hbase_meas n)
  have hBp_bdd : ∀ n, Bornology.IsBounded (Bp n) := fun n =>
    (hbase_bdd n).subset Set.inter_subset_right
  have hBp_disj : Pairwise (Function.onFun Disjoint Bp) := fun m n hmn =>
    (hbase_disj hmn).mono (Set.inter_subset_right) (Set.inter_subset_right)
  have hBp_union : (⋃ n, Bp n) = B ∩ Dᶜ := by
    dsimp [Bp]
    rw [← Set.inter_iUnion, hbase_union, Set.inter_univ]
  -- complement Poisson variables
  let ζ : ℕ → Ω → Measure JumpSize := fun n ω => (ηc ω).marksOver (Bp n)
  let ν : ℕ → Measure JumpSize := fun n => μc.marksOver (Bp n)
  have hζ_proc : ∀ n, IsPoissonProcess (ζ n) (ν n) P := fun n =>
    isPoissonProcess_marksOver hηc_proc (hBp_meas n) (hBp_bdd n)
  have hηc_ind : HasIndepMarkedMasses ηc P :=
    hasIndepMarkedMasses_of_isPoissonProcess hηc_proc
  have hζ_ind : iIndepFun ζ P :=
    iIndepFun_marksOver_nat_of_hasIndepMarkedMasses hηc_ind hBp_meas hBp_bdd hBp_disj
  -- Poisson series criterion for the complement part
  have hcomp_crit : (∀ᵐ ω ∂P, (∑' n, ∫⁻ x, f x ∂ζ n ω) < ∞) ↔
      (∑' n, ∫⁻ x, g x ∂ν n) < ∞ := by
    let X : ℕ → Ω → ℝ≥0∞ := fun n ω => ∫⁻ x, f x ∂ζ n ω
    let I : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, g x ∂ν n
    let E : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, min (X n ω) 1 ∂P
    have hXm : ∀ n, Measurable (X n) := fun n =>
      (Measure.measurable_lintegral hf).comp (hζ_proc n).measurable
    have hXind : iIndepFun X P :=
      hζ_ind.comp (fun _ (ρ : Measure JumpSize) => ∫⁻ x, f x ∂ρ)
        (fun _ => Measure.measurable_lintegral hf)
    have hcomp_n : ∀ n, min (I n) 1 ≤ 8 * E n ∧ E n ≤ 4 * min (I n) 1 := fun n => by
      have h := poisson_min_lintegral_comparison (hζ_proc n) hf
      simpa [I, E, X, g] using h
    constructor
    · intro hsum
      have hXfin_each : ∀ n, ∀ᵐ ω ∂P, X n ω < ∞ := by
        intro n
        filter_upwards [hsum] with ω hω
        exact lt_of_le_of_lt (ENNReal.le_tsum (f := fun m => ∫⁻ x, f x ∂ζ m ω) n) hω
      have hIfin : ∀ n, I n < ∞ := fun n =>
        (ae_lintegral_lt_top_iff_of_isPoissonProcess (hζ_proc n) hf hfinf).mp
          (by
            filter_upwards [hXfin_each n] with ω hω
            exact hω)
      have hEsum : (∑' n, E n) < ∞ := by
        have hcrit := (ae_tsum_lt_top_iff_tsum_lintegral_min_lt_top hXm hXind
          (fun n => hXfin_each n))
        have hEeq : (∑' n, ∫⁻ ω, min (X n ω) 1 ∂P) = ∑' n, E n := rfl
        have h := hcrit.mp hsum
        rwa [hEeq] at h
      have hminI : (∑' n, min (I n) 1) < ∞ := by
        calc ∑' n, min (I n) 1 ≤ ∑' n, 8 * E n := ENNReal.tsum_le_tsum fun n => (hcomp_n n).1
          _ = 8 * ∑' n, E n := ENNReal.tsum_mul_left
          _ < ∞ := ENNReal.mul_lt_top (by norm_num) hEsum
      exact tsum_lt_top_of_tsum_min_one hIfin hminI
    · intro hIsum
      have hIfin : ∀ n, I n < ∞ := fun n =>
        lt_of_le_of_lt (ENNReal.le_tsum (f := fun m => ∫⁻ x, g x ∂ν m) n) hIsum
      have hXfin : ∀ n, ∀ᵐ ω ∂P, X n ω < ∞ := fun n =>
        (ae_lintegral_lt_top_iff_of_isPoissonProcess (hζ_proc n) hf hfinf).mpr (hIfin n)
      have hminI : (∑' n, min (I n) 1) < ∞ :=
        lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => min_le_left _ _) hIsum
      have hEsum : (∑' n, E n) < ∞ := by
        calc ∑' n, E n ≤ ∑' n, 4 * min (I n) 1 := ENNReal.tsum_le_tsum fun n => (hcomp_n n).2
          _ = 4 * ∑' n, min (I n) 1 := ENNReal.tsum_mul_left
          _ < ∞ := ENNReal.mul_lt_top (by norm_num) hminI
      have hcrit := ae_tsum_lt_top_iff_tsum_lintegral_min_lt_top hXm hXind hXfin
      exact hcrit.mpr (by simpa [E, X] using hEsum)
  -- fixed sites
  let Z : D → Ω → Measure JumpSize := fun s ω =>
    ((η ω).restrict ({s.1} ×ˢ Set.univ)).marksOver B
  let Xs : D → Ω → ℝ≥0∞ := fun s ω => ∫⁻ x, f x ∂Z s ω
  have hZ_meas : ∀ s : D, Measurable (Z s) := by
    intro s
    exact (measurable_marksOver_of_measurableSet hB).comp
      ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure ((measurableSet_singleton s.1).prod MeasurableSet.univ)).comp
        hη.isMarkedPointProcess.measurable)
  have hZ_ind : iIndepFun Z P := by
    let parts : Option D → Ω → Measure (S × JumpSize) := fun o ω =>
      (η ω).restrict (o.elim Dᶜ (fun s => {s.1}) ×ˢ Set.univ)
    have hparts : iIndepFun parts P := hη.iIndepFun_parts
    have hsome : iIndepFun (fun s : D => parts (some s)) P :=
      hparts.precomp (g := some) (by intro a b h; exact Option.some.inj h)
    exact hsome.comp (fun _ (ρ : Measure (S × JumpSize)) => ρ.marksOver B)
      (fun _ => measurable_marksOver_of_measurableSet hB)
  have hZ01 : ∀ᵐ ω ∂P, ∀ s : D, IsZeroOneMeasure (Z s ω) := by
    filter_upwards [hη.isMarkedPointProcess.ae_isPointMeasure,
      hη.isMarkedPointProcess.ae_le_one] with ω hpt hle
    intro s
    have hZeq : Z s ω = (η ω).marksOver (B ∩ {s.1}) := by
      dsimp [Z]
      rw [marksOver_restrict_prod_univ (η ω) (measurableSet_singleton s.1) hB]
    rw [hZeq]
    by_cases hs : s.1 ∈ B
    · have hset : B ∩ {s.1} = {s.1} := by
        ext x; simp [hs]
      rw [hset]
      exact isZeroOneMeasure_marksOver_singleton hpt (hle s.1)
    · have hset : B ∩ {s.1} = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
        constructor
        · rintro ⟨hxB, rfl⟩; exact absurd hxB hs
        · intro h; exact h.elim
      rw [hset]
      constructor
      intro A hA
      left
      rw [marksOver_apply_of_measurable (η ω) hA]
      simp
  have hsite_crit := independent_zeroOne_series_iff hZ_meas hZ_ind hZ01 hf hfinf
  have hbindZ : ∀ s : D, P.bind (Z s) =
      (μ.restrict ({s.1} ×ˢ Set.univ)).marksOver B := by
    intro s
    let A : Set (S × JumpSize) := {s.1} ×ˢ Set.univ
    change P.bind (fun ω => ((η ω).restrict A).marksOver B) =
      (μ.restrict A).marksOver B
    have hm : Measurable fun ω => (η ω).restrict A :=
      (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure ((measurableSet_singleton s.1).prod MeasurableSet.univ)).comp
        hη.isMarkedPointProcess.measurable
    rw [bind_marksOver_measurable hm hB]
    have hA : MeasurableSet A := (measurableSet_singleton s.1).prod MeasurableSet.univ
    rw [← restrict_bind_eq_bind_restrict hη.isMarkedPointProcess.measurable hA]
  -- rewrite the site criterion in terms of the intensity pieces
  have hsite_crit : (∀ᵐ ω ∂P, (∑' s : D, Xs s ω) < ∞) ↔
      (∑' s : D, ∫⁻ x, g x ∂((μ.restrict ({s.1} ×ˢ Set.univ)).marksOver B)) < ∞ := by
    have hfun : (fun s : D => ∫⁻ x, g x ∂(P.bind (Z s))) =
        fun s : D => ∫⁻ x, g x ∂((μ.restrict ({s.1} ×ˢ Set.univ)).marksOver B) := by
      funext s; rw [hbindZ s]
    rw [← hfun]
    exact hsite_crit
  -- pointwise and intensity decomposition
  have hη_decomp (ω : Ω) : η ω = ηc ω +
      Measure.sum (fun s : D => (η ω).restrict ({s.1} ×ˢ Set.univ)) := by
    have h := measure_eq_restrict_none_add_sum_sites (η ω) hDcount
    simpa [ηc, D] using h
  have hμ_decomp : μ = μc +
      Measure.sum (fun s : D => μ.restrict ({s.1} ×ˢ Set.univ)) := by
    have h := measure_eq_restrict_none_add_sum_sites μ hDcount
    simpa [μc, D] using h
  have hXsum_eq : ∀ ω, ∫⁻ x, f x ∂(η ω).marksOver B =
      (∑' n, ∫⁻ x, f x ∂ζ n ω) + ∑' s : D, Xs s ω := by
    intro ω
    have hmarks : (η ω).marksOver B = (ηc ω).marksOver B +
        Measure.sum (fun s : D => Z s ω) := by
      rw [hη_decomp ω, marksOver_add, marksOver_sum _ hB]
    have hηc_marks : (ηc ω).marksOver B = Measure.sum (fun n => ζ n ω) := by
      have hdiv := marksOver_iUnion (ηc ω) hBp_meas hBp_disj
      rw [hBp_union] at hdiv
      calc (ηc ω).marksOver B = (ηc ω).marksOver (B ∩ Dᶜ) :=
            marksOver_restrict_eq_inter (η ω) (hDcmeas) hB
        _ = Measure.sum (fun n => ζ n ω) := hdiv
    rw [hmarks, hηc_marks, lintegral_add_measure, lintegral_sum_measure, lintegral_sum_measure]
  have hGsum_eq : ∫⁻ x, g x ∂(μ.marksOver B) =
      (∑' n, ∫⁻ x, g x ∂ν n) +
        ∑' s : D, ∫⁻ x, g x ∂((μ.restrict ({s.1} ×ˢ Set.univ)).marksOver B) := by
    have hmarks : μ.marksOver B = μc.marksOver B +
        Measure.sum (fun s : D => (μ.restrict ({s.1} ×ˢ Set.univ)).marksOver B) := by
      have h := congrArg (fun ρ : Measure (S × JumpSize) => ρ.marksOver B) hμ_decomp
      rw [marksOver_add, marksOver_sum _ hB] at h
      exact h
    have hμc_marks : μc.marksOver B = Measure.sum (fun n => ν n) := by
      have hdiv := marksOver_iUnion μc hBp_meas hBp_disj
      rw [hBp_union] at hdiv
      calc μc.marksOver B = μc.marksOver (B ∩ Dᶜ) :=
            marksOver_restrict_eq_inter μ hDcmeas hB
        _ = Measure.sum (fun n => ν n) := hdiv
    rw [hmarks, hμc_marks, lintegral_add_measure, lintegral_sum_measure, lintegral_sum_measure]
  -- combine
  rw [hGsum_eq]
  have hright_iff : ((∑' n, ∫⁻ x, g x ∂ν n) +
        ∑' s : D, ∫⁻ x, g x ∂((μ.restrict ({s.1} ×ˢ Set.univ)).marksOver B)) < ∞ ↔
      (∑' n, ∫⁻ x, g x ∂ν n) < ∞ ∧
        (∑' s : D, ∫⁻ x, g x ∂((μ.restrict ({s.1} ×ˢ Set.univ)).marksOver B)) < ∞ :=
    ENNReal.add_lt_top
  have hleft_iff : (∀ᵐ ω ∂P, ∫⁻ x, f x ∂(η ω).marksOver B < ∞) ↔
      (∀ᵐ ω ∂P, (∑' n, ∫⁻ x, f x ∂ζ n ω) < ∞) ∧
        (∀ᵐ ω ∂P, (∑' s : D, Xs s ω) < ∞) := by
    rw [← Filter.eventually_and]
    apply eventually_congr
    filter_upwards with ω
    rw [hXsum_eq ω]
    exact ENNReal.add_lt_top
  rw [hleft_iff, hright_iff, hcomp_crit, hsite_crit]

end Kallenberg.Internal.PointProcesses
