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
public import Kallenberg.Internal.PointProcesses.AtomicMarkMeasure

/-! Refining measurable partitions into cells along a generating sequence and the decay of maximal
cell masses. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] localizedSpace_unit

open Classical in
/-- The cell `partCell B n ε` of `B` where the first `n` generating coordinates equal `ε`. -/
noncomputable def partCell {S : Type*} [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] (B : Set S) (n : ℕ)
    (ε : Fin n → Bool) : Set S :=
  B ∩ {s : S | ∀ i : Fin n, MeasurableSpace.mapNatBool S s i = ε i}

/-- Each cell `partCell B n ε` is measurable. -/
lemma measurableSet_partCell {S : Type*} [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    {B : Set S} (hB : MeasurableSet B) (n : ℕ) (ε : Fin n → Bool) :
    MeasurableSet (partCell B n ε) := by
  classical
  refine hB.inter ?_
  have hset : {s : S | ∀ i : Fin n, MeasurableSpace.mapNatBool S s i = ε i} =
      ⋂ i : Fin n, (fun s : S => MeasurableSpace.mapNatBool S s (i : ℕ)) ⁻¹' {ε i} := by
    ext s
    simp [Set.mem_iInter]
  rw [hset]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_singleton (ε i)).preimage
      ((measurable_pi_apply (i : ℕ)).comp (MeasurableSpace.measurable_mapNatBool S))

/-- The cells at level `n` cover `B`. -/
lemma partCell_union {S : Type*} [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] (B : Set S) (n : ℕ) :
    (⋃ ε : Fin n → Bool, partCell B n ε) = B := by
  ext s
  constructor
  · intro h
    rcases Set.mem_iUnion.mp h with ⟨ε, hs⟩
    exact hs.1
  · intro hsB
    refine Set.mem_iUnion.mpr ⟨fun i => MeasurableSpace.mapNatBool S s (i : ℕ), hsB, ?_⟩
    intro i
    rfl

/-- Distinct level-`n` cells are disjoint. -/
lemma partCell_disjoint {S : Type*} [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] (B : Set S) (n : ℕ)
    {ε ε' : Fin n → Bool} (h : ε ≠ ε') :
    Disjoint (partCell B n ε) (partCell B n ε') := by
  rw [Set.disjoint_left]
  intro s hs hs'
  apply h
  funext i
  exact (hs.2 i).symm.trans (hs'.2 i)

/-- Level-`n` cells refine level-`m` cells when `m ≤ n`. -/
lemma partCell_refine_le {S : Type*} [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] (B : Set S) {m n : ℕ}
    (hmn : m ≤ n) (εn : Fin n → Bool) :
    partCell B n εn ⊆ partCell B m (fun i : Fin m => εn (Fin.castLE hmn i)) := by
  rintro s ⟨hsB, hs⟩
  refine ⟨hsB, fun i => ?_⟩
  have := hs (Fin.castLE hmn i)
  simpa using this

/-- For a measure with no atoms on singletons, the maximal cell mass over level-`n` partitions tends
to `0`. -/
lemma tendsto_iSup_partCell {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {μ : Measure S} [NullSingletonClass μ] {B : Set S} (hB : MeasurableSet B)
    (hfin : μ B ≠ ∞) :
    Tendsto (fun n => ⨆ ε : Fin n → Bool, μ (partCell B n ε)) atTop (𝓝 0) := by
  classical
  let M : ℕ → ℝ≥0∞ := fun n => ⨆ ε : Fin n → Bool, μ (partCell B n ε)
  have hanti : Antitone M := by
    intro m n hmn
    refine iSup_le fun εn => ?_
    have hsub := partCell_refine_le B hmn εn
    exact le_trans (measure_mono hsub)
      (le_iSup (fun ε : Fin m → Bool => μ (partCell B m ε)) (fun i : Fin m => εn (Fin.castLE hmn i)))
  have hleB : ∀ n, M n ≤ μ B := fun n =>
    iSup_le fun ε => measure_mono Set.inter_subset_left
  have hL0 : (⨅ n, M n) = 0 := by
    by_contra hLne
    have hLfin : (⨅ n, M n) ≠ ∞ := by
      have hle : (⨅ n, M n) ≤ μ B := le_trans (iInf_le M 0) (hleB 0)
      exact ne_top_of_le_ne_top hfin hle
    let ε : ℝ≥0∞ := (⨅ n, M n) / 2
    have hεpos : 0 < ε := by
      rw [ENNReal.div_pos_iff]
      exact ⟨hLne, by norm_num⟩
    have hεne : ε ≠ 0 := hεpos.ne'
    have hεlt : ε < ⨅ n, M n := ENNReal.half_lt_self hLne hLfin
    have hMbig : ∀ n, ∃ εn : Fin n → Bool, ε < μ (partCell B n εn) := by
      intro n
      exact lt_iSup_iff.mp (lt_of_lt_of_le hεlt (iInf_le M n))
    let big : ℕ → Set S := fun n =>
      ⋃ εn : Fin n → Bool, if ε < μ (partCell B n εn) then partCell B n εn else ∅
    have hbig_meas : ∀ n, MeasurableSet (big n) := fun n =>
      MeasurableSet.iUnion fun εn => by
        split_ifs
        · exact measurableSet_partCell hB n εn
        · exact MeasurableSet.empty
    have hbig_sub : ∀ n, big n ⊆ B := fun n =>
      Set.iUnion_subset fun εn => by
        split_ifs
        · exact Set.inter_subset_left
        · exact Set.empty_subset _
    have hbig_pos : ∀ n, ε ≤ μ (big n) := by
      intro n
      obtain ⟨εn, hεn⟩ := hMbig n
      refine le_trans hεn.le (measure_mono ?_)
      intro s hs
      refine Set.mem_iUnion.mpr ⟨εn, ?_⟩
      simp only [hεn, ite_true]
      exact hs
    have hbig_anti : Antitone big := by
      intro m n hmn
      refine Set.iUnion_subset fun εn => ?_
      by_cases hbig : ε < μ (partCell B n εn)
      · let εm : Fin m → Bool := fun i => εn (Fin.castLE hmn i)
        have hsub : partCell B n εn ⊆ partCell B m εm := partCell_refine_le B hmn εn
        have hlt : ε < μ (partCell B m εm) := lt_of_lt_of_le hbig (measure_mono hsub)
        simp only [hbig, ite_true]
        intro s hs
        refine Set.mem_iUnion.mpr ⟨εm, ?_⟩
        simp only [hlt, ite_true]
        exact hsub hs
      · simp [hbig]
    let Pset : Set S := ⋂ n, big n
    have hfin0 : μ (big 0) < ∞ :=
      lt_of_le_of_lt (measure_mono (hbig_sub 0)) (lt_top_iff_ne_top.mpr hfin)
    have hcont := hbig_anti.measure_iInter (fun n => (hbig_meas n).nullMeasurableSet) ⟨0, ne_of_lt hfin0⟩
    have hPpos : 0 < μ Pset := by
      have hPge : ε ≤ μ Pset := by
        rw [hcont]
        exact le_iInf fun n => hbig_pos n
      exact lt_of_lt_of_le hεpos hPge
    have hPfin : Pset.Finite := by
      by_contra hPinf
      have hInf : Pset.Infinite := hPinf
      obtain ⟨K, hK⟩ := ENNReal.exists_nat_mul_gt hεne hfin
      obtain ⟨t, htP, htcard⟩ := Set.Infinite.exists_subset_card_eq hInf (K + 1)
      have hsep : ∀ x y : S, x ≠ y → ∃ n, MeasurableSpace.mapNatBool S x n ≠
          MeasurableSpace.mapNatBool S y n := by
        intro x y hxy
        have hne : MeasurableSpace.mapNatBool S x ≠ MeasurableSpace.mapNatBool S y :=
          fun h => hxy (MeasurableSpace.injective_mapNatBool S h)
        by_contra h
        apply hne
        funext n
        by_contra hn
        exact h ⟨n, hn⟩
      let sepL : {x // x ∈ t} → {x // x ∈ t} → ℕ := fun x y =>
        if h : x ≠ y then Classical.choose (hsep x.1 y.1 (fun h' => h (Subtype.ext h'))) else 0
      let N : ℕ := (Finset.univ : Finset ({x // x ∈ t} × {x // x ∈ t})).sup
        (fun p => sepL p.1 p.2) + 1
      -- cells for each x in t at level N
      let C : {x // x ∈ t} → Set S := fun x =>
        partCell B N (fun i : Fin N => MeasurableSpace.mapNatBool S x.1 i)
      have hCmeas : ∀ x, MeasurableSet (C x) := fun x => measurableSet_partCell hB N _
      have hCbig : ∀ x, ε < μ (C x) := by
        intro x
        have hxP : x.1 ∈ Pset := htP x.2
        have hxbig : x.1 ∈ big N := Set.mem_iInter.mp hxP N
        simp only [big] at hxbig
        obtain ⟨εn, hxεn⟩ := Set.mem_iUnion.mp hxbig
        by_cases hlt : ε < μ (partCell B N εn)
        · simp only [hlt, ite_true] at hxεn
          have hpat : (fun i : Fin N => MeasurableSpace.mapNatBool S x.1 i) = εn := by
            funext i
            exact hxεn.2 i
          simpa [C, hpat] using hlt
        · simp [hlt] at hxεn
      have hCdisj : Pairwise (Function.onFun Disjoint C) := by
        intro x y hxy
        apply partCell_disjoint B N
        intro hpat
        let n0 := sepL x y
        have hle_sup : n0 ≤ (Finset.univ : Finset ({x // x ∈ t} × {x // x ∈ t})).sup
            (fun p => sepL p.1 p.2) :=
          Finset.le_sup (f := fun p : {x // x ∈ t} × {x // x ∈ t} => sepL p.1 p.2)
            (Finset.mem_univ (x, y))
        have hN0 : n0 < N := by
          dsimp [N]
          omega
        have hdiff : MeasurableSpace.mapNatBool S x.1 n0 ≠
            MeasurableSpace.mapNatBool S y.1 n0 := by
          have hxne : x ≠ y := hxy
          have hsel : sepL x y =
              Classical.choose (hsep x.1 y.1 (fun h' => hxne (Subtype.ext h'))) := by
            dsimp [sepL]
            exact dite_eq_left hxne
          rw [show n0 = sepL x y from rfl, hsel]
          exact Classical.choose_spec (hsep x.1 y.1 (fun h' => hxne (Subtype.ext h')))
        have hcoord := congrFun hpat ⟨n0, hN0⟩
        exact hdiff (by simpa using hcoord)
      have hsum_ge : (t.card : ℝ≥0∞) * ε ≤ μ B := by
        have hUnion_le : μ (⋃ x : {x // x ∈ t}, C x) ≤ μ B := by
          apply measure_mono
          intro s hs
          rcases Set.mem_iUnion.mp hs with ⟨x, hs⟩
          exact (Set.inter_subset_left : C x ⊆ B) hs
        have hsum_eq : μ (⋃ x : {x // x ∈ t}, C x) = ∑' x : {x // x ∈ t}, μ (C x) :=
          measure_iUnion (fun x y hxy => hCdisj hxy) (fun x => hCmeas x)
        have hsum_le : (t.card : ℝ≥0∞) * ε ≤ μ (⋃ x : {x // x ∈ t}, C x) := by
          rw [hsum_eq]
          have hcard : (t.card : ℝ≥0∞) * ε = ∑ _x : {x // x ∈ t}, ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe]
            rw [nsmul_eq_mul]
          calc (t.card : ℝ≥0∞) * ε = ∑ _x : {x // x ∈ t}, ε := hcard
            _ ≤ ∑ x : {x // x ∈ t}, μ (C x) := by
                apply Fintype.sum_mono
                intro x
                exact (hCbig x).le
            _ = ∑' x : {x // x ∈ t}, μ (C x) := by
                rw [tsum_fintype]
        exact hsum_le.trans hUnion_le
      have hKlt : μ B < (K : ℝ≥0∞) * ε := hK
      have heq : ((K + 1 : ℕ) : ℝ≥0∞) * ε = (K : ℝ≥0∞) * ε + ε := by
        rw [Nat.cast_add, add_mul]
        simp
      rw [htcard, heq] at hsum_ge
      have hlt : (K : ℝ≥0∞) * ε + ε < (K : ℝ≥0∞) * ε := lt_of_le_of_lt hsum_ge hKlt
      exact (lt_irrefl ((K : ℝ≥0∞) * ε)) (lt_of_le_of_lt le_self_add hlt)
    have hPzero : μ Pset = 0 := hPfin.measure_zero μ
    exact hPpos.ne' hPzero
  have htend := tendsto_atTop_iInf hanti
  simpa [hL0] using htend

end Kallenberg.Internal.PointProcesses
