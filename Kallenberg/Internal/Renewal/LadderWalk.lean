/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Internal.Renewal.InitialLaws
public import Kallenberg.Internal.Renewal.LadderHeights
public import Kallenberg.RandomWalk.Recurrence
public import Kallenberg.RandomWalk.LadderTimes
public import Kallenberg.RandomWalk.Fluctuations

/-! # Ladder times and the strict ascending ladder heights of a random walk

Measurability of the first ladder time and of the value there, and the process of strict ascending
ladder heights of a walk: it is a random walk whose step law is the ladder height law, and it has
the same overshoots as the walk. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Function ENNReal NNReal Topology

namespace Kallenberg.Internal.Renewal

/-- The value of a process at its `n`-th strict ascending ladder time. -/
noncomputable def strictAscHeight {Ω : Type*} (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if strictAscTime S n ω < ⊤ then S (strictAscTime S n ω).toNat ω else 0

/-- The `n`-th strict ascending ladder height of a measurable process is measurable. -/
lemma measurable_strictAscHeight {Ω : Type*} {m : MeasurableSpace Ω}
    {S : ℕ → Ω → ℝ} (hSm : ∀ n, Measurable (S n)) (n : ℕ) :
    Measurable (strictAscHeight S n) := by
  classical
  let 𝓕 : Filtration ℕ m := Filtration.const ℕ m le_rfl
  have hτ : IsStoppingTime 𝓕 (strictAscTime S n) :=
    Kallenberg.isStoppingTime_ladderTime (𝓕 := 𝓕) (Y := S)
      (show Adapted 𝓕 S from hSm) measurableSet_lt' n
  intro B hB
  have hpre : (strictAscHeight S n) ⁻¹' B =
      {ω | (0 : ℝ) ∈ B ∧ strictAscTime S n ω = ⊤} ∪
        ⋃ k : ℕ, ((strictAscTime S n) ⁻¹' {(k : ℕ∞)}) ∩ (S k ⁻¹' B) := by
    ext ω
    simp only [strictAscHeight, Set.mem_preimage, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases htop : strictAscTime S n ω = ⊤
      · left
        refine ⟨?_, htop⟩
        simpa [strictAscHeight, htop] using h
      · right
        have hlt : strictAscTime S n ω < ⊤ := lt_top_iff_ne_top.mpr htop
        have hcast : ((strictAscTime S n ω).toNat : ℕ∞) = strictAscTime S n ω :=
          ENat.natCast_toNat htop
        refine ⟨(strictAscTime S n ω).toNat, hcast.symm, ?_⟩
        simpa [strictAscHeight, hlt] using h
    · rintro (⟨hz, htop⟩ | ⟨k, hk, hmem⟩)
      · simpa [strictAscHeight, htop] using hz
      · have hlt : strictAscTime S n ω < ⊤ := by rw [hk]; exact ENat.natCast_lt_top k
        have hk' : (strictAscTime S n ω).toNat = k := by rw [hk]; simp
        simpa [strictAscHeight, hlt, hk'] using hmem
  rw [hpre]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun k ↦ ?_)
  · have htop_meas : MeasurableSet {ω | strictAscTime S n ω = ⊤} := by
      have hfin : MeasurableSet {ω | strictAscTime S n ω ≠ ⊤} := by
        have hcomp : {ω | strictAscTime S n ω ≠ ⊤} =
            ⋃ k : ℕ, {ω | strictAscTime S n ω = (k : ℕ∞)} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq]
          constructor
          · intro hne
            obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
            exact ⟨k, hk.symm⟩
          · rintro ⟨k, hk⟩
            simp [hk]
        rw [hcomp]
        exact MeasurableSet.iUnion fun k ↦ hτ.measurableSet_eq k
      convert hfin.compl using 1
      ext ω
      simp
    by_cases hz : (0 : ℝ) ∈ B
    · simp [hz, htop_meas]
    · simp [hz]
  · exact (hτ.measurableSet_eq k).inter (hSm k hB)

/-- The ladder height at a finite ladder time equals the walk at that time. -/
lemma strictAscHeight_eq_of_strictAscTime_eq {Ω : Type*} {S : ℕ → Ω → ℝ} {i j : ℕ} {ω : Ω}
    (h : strictAscTime S i ω = (j : ℕ∞)) :
    strictAscHeight S i ω = S j ω := by
  have hlt : strictAscTime S i ω < ⊤ := by rw [h]; exact ENat.natCast_lt_top j
  simp [strictAscHeight, h]

/-- The event that a strict ascending ladder time is finite is measurable for a measurable process.
-/
lemma measurableSet_strictAscTime_lt_top {Ω : Type*} {m : MeasurableSpace Ω}
    {S : ℕ → Ω → ℝ} (hSm : ∀ n, Measurable (S n)) (n : ℕ) :
    MeasurableSet {ω | strictAscTime S n ω < ⊤} := by
  let 𝓕 : Filtration ℕ m := Filtration.const ℕ m le_rfl
  have hτ : IsStoppingTime 𝓕 (strictAscTime S n) :=
    Kallenberg.isStoppingTime_ladderTime (𝓕 := 𝓕) (Y := S)
      (show Adapted 𝓕 S from hSm) measurableSet_lt' n
  have hcomp : {ω | strictAscTime S n ω < ⊤} =
      ⋃ k : ℕ, {ω | strictAscTime S n ω = (k : ENat)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h.ne
      exact ⟨k, hk.symm⟩
    · rintro ⟨k, hk⟩
      rw [hk]
      exact ENat.natCast_lt_top k
  rw [hcomp]
  exact MeasurableSet.iUnion fun k ↦ hτ.measurableSet_eq k

/-- At a finite strict ascending ladder time, `stoppedValue` agrees with `strictAscHeight`. -/
lemma stoppedValue_strictAscTime_eq_strictAscHeight {Ω : Type*} {S : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (h : strictAscTime S n ω < ⊤) :
    stoppedValue S (strictAscTime S n) ω = strictAscHeight S n ω := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h.ne
  have hstop : stoppedValue S (strictAscTime S n) ω = S k ω := by
    simp only [stoppedValue]
    rw [← hk]
    simp
  have htoNat : strictAscTime S n ω = (k : ENat) := hk.symm
  have hto : (strictAscTime S n ω).toNat = k := by rw [htoNat]; simp
  simp [strictAscHeight, h, hto, hstop]

/-- The ladder height law is the law of the first ladder height of any measurable walk starting at
`0`. -/
lemma ladderHeightLaw_eq_map_strictAscHeight {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {μ : Measure ℝ} (hSm : ∀ n, Measurable (S n))
    (hS0 : ∀ ω, S 0 ω = 0)
    (hS : IsRandomWalkFrom S μ (Measure.dirac 0) P) [IsProbabilityMeasure μ.ladderHeightLaw] :
    μ.ladderHeightLaw = P.map (strictAscHeight S 1) ∧
      P {ω | strictAscTime S 1 ω < ⊤} = 1 := by
  let A : Set Ω := {ω | strictAscTime S 1 ω < ⊤}
  let g : Ω → ℝ := stoppedValue S (strictAscTime S 1)
  let H1 : Ω → ℝ := strictAscHeight S 1
  have hAmeas : MeasurableSet A := measurableSet_strictAscTime_lt_top hSm 1
  have hH1meas : Measurable H1 := measurable_strictAscHeight hSm 1
  have hEq : g =ᵐ[P.restrict A] H1 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hAmeas]
    filter_upwards with ω hω
    exact stoppedValue_strictAscTime_eq_strictAscHeight hω
  have hsub : (fun n ω => S n ω - S 0 ω) = S := by
    funext n ω
    rw [hS0 ω, sub_zero]
  have hLH0 := ladderHeightLaw_eq hS
  rw [hsub] at hLH0
  have hLH : μ.ladderHeightLaw = (P.restrict A).map H1 := by
    rw [hLH0]
    exact Measure.map_congr hEq
  have htot : μ.ladderHeightLaw Set.univ = P A := by
    rw [hLH, Measure.map_apply_of_aemeasurable hH1meas.aemeasurable MeasurableSet.univ]
    simp
  have hAprob : P A = 1 := by
    rw [← htot]
    simp
  have hcompl : P Aᶜ = 0 := by
    rw [measure_compl hAmeas (measure_ne_top P A), hAprob, measure_univ, tsub_self]
  have hcompl' : P {ω | strictAscTime S 1 ω = ⊤} = 0 := by
    have hset : Aᶜ = {ω | strictAscTime S 1 ω = ⊤} := by
      ext ω
      simp [A, not_lt]
    rwa [hset] at hcompl
  have haeA : ∀ᵐ ω ∂P, ω ∈ A := by
    rw [ae_iff]
    have hset : {a : Ω | a ∉ A} = {ω | strictAscTime S 1 ω = ⊤} := by
      ext ω
      simp [A, not_lt]
    rw [hset]
    exact hcompl' 
  have hRestr : P.restrict A = P := Measure.restrict_eq_self_of_ae_mem haeA
  refine ⟨?_, hAprob⟩
  rw [hLH, hRestr]

/-- The increments of the ladder height process are measurable in the optional σ-field at any later
ladder time. -/
lemma measurableSet_strictAscHeight_step_ambient {Ω : Type*} {m : MeasurableSpace Ω}
    {S : ℕ → Ω → ℝ} (hSm : ∀ n, Measurable (S n)) {𝓕 : Filtration ℕ m}
    (hSadapt : Adapted 𝓕 S) {i n : ℕ} (hin : i + 1 ≤ n) {B : Set ℝ} (hB : MeasurableSet B) :
    let hτn : IsStoppingTime 𝓕 (strictAscTime S n) :=
      Kallenberg.isStoppingTime_ladderTime (𝓕 := 𝓕) (Y := S) hSadapt measurableSet_lt' n
    MeasurableSet[hτn.ambientSpace]
      {ω | strictAscHeight S (i + 1) ω - strictAscHeight S i ω ∈ B} := by
  classical
  intro hτn
  have hτi : IsStoppingTime 𝓕 (strictAscTime S i) :=
    Kallenberg.isStoppingTime_ladderTime (𝓕 := 𝓕) (Y := S) hSadapt measurableSet_lt' i
  have hτi1 : IsStoppingTime 𝓕 (strictAscTime S (i + 1)) :=
    Kallenberg.isStoppingTime_ladderTime (𝓕 := 𝓕) (Y := S) hSadapt measurableSet_lt' (i + 1)
  let A : Set Ω :=
    {ω | strictAscHeight S (i + 1) ω - strictAscHeight S i ω ∈ B}
  have hAmeas : MeasurableSet A :=
    ((measurable_strictAscHeight hSm (i + 1)).sub
      (measurable_strictAscHeight hSm i)) hB
  refine ⟨hAmeas, fun t ↦ ?_⟩
  change MeasurableSet[𝓕 t] (A ∩ {ω | strictAscTime S n ω ≤ t})
  have hsplit : A ∩ {ω | strictAscTime S n ω ≤ t} =
      ⋃ k ∈ Finset.range (t + 1), ({ω | strictAscTime S n ω = (k : ENat)} ∩ A) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hA, hle⟩
      have hne : strictAscTime S n ω ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
      refine ⟨(strictAscTime S n ω).toNat, ?_, ?_, hA⟩
      · have := ENat.toNat_le_of_le_natCast hle
        omega
      · exact (ENat.natCast_toNat hne).symm
    · rintro ⟨k, hk, hkeq, hA⟩
      refine ⟨hA, ?_⟩
      rw [hkeq]
      exact ENat.natCast_le_natCast.2 (by omega : k ≤ t)
  rw [hsplit]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun k hk ↦ ?_
  have hkt : k ≤ t := by have := Finset.mem_range.1 hk; omega
  have hpiece : ({ω | strictAscTime S n ω = (k : ENat)} ∩ A) =
      ⋃ j ∈ Finset.range (k + 1), ⋃ l ∈ Finset.range (k + 1),
        ({ω | strictAscTime S n ω = (k : ENat)} ∩
          {ω | strictAscTime S i ω = (j : ENat)} ∩
          {ω | strictAscTime S (i + 1) ω = (l : ENat)} ∩
          {ω | S l ω - S j ω ∈ B}) := by
    ext ω
    simp only [A, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, and_assoc]
    constructor
    · rintro ⟨hkn, hdiff⟩
      have hi_lt : i < n := by omega
      obtain ⟨j, hji, hjk⟩ :=
        Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_lt_of_lt (· < ·) (fun l ↦ S l ω) hi_lt hkn
      obtain ⟨l, hl1, hlk⟩ : ∃ l : ℕ, strictAscTime S (i + 1) ω = (l : ENat) ∧ l ≤ k := by
        by_cases hEq : i + 1 = n
        · exact ⟨k, by simpa [hEq] using hkn, le_rfl⟩
        · have hlt : i + 1 < n := by omega
          obtain ⟨l, hl, hlk⟩ :=
            Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_lt_of_lt (· < ·) (fun l ↦ S l ω) hlt hkn
          exact ⟨l, hl, le_of_lt hlk⟩
      have hdiff' : S l ω - S j ω ∈ B := by
        rw [← strictAscHeight_eq_of_strictAscTime_eq hl1, ← strictAscHeight_eq_of_strictAscTime_eq hji]
        exact hdiff
      refine ⟨j, by omega, l, by omega, hkn, hji, hl1, hdiff'⟩
    · rintro ⟨j, hj, l, hl, hkn, hji, hl1, hdiff⟩
      refine ⟨hkn, ?_⟩
      rw [strictAscHeight_eq_of_strictAscTime_eq hl1, strictAscHeight_eq_of_strictAscTime_eq hji]
      exact hdiff
  rw [hpiece]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun j hj ↦
    MeasurableSet.biUnion (Finset.countable_toSet _) fun l hl ↦ ?_
  have hjk : j ≤ k := by have := Finset.mem_range.1 hj; omega
  have hlk : l ≤ k := by have := Finset.mem_range.1 hl; omega
  have hkn : MeasurableSet[𝓕 t] {ω | strictAscTime S n ω = (k : ENat)} :=
    𝓕.mono hkt _ (hτn.measurableSet_eq k)
  have hji' : MeasurableSet[𝓕 t] {ω | strictAscTime S i ω = (j : ENat)} :=
    𝓕.mono (hjk.trans hkt) _ (hτi.measurableSet_eq j)
  have hl1' : MeasurableSet[𝓕 t] {ω | strictAscTime S (i + 1) ω = (l : ENat)} :=
    𝓕.mono (hlk.trans hkt) _ (hτi1.measurableSet_eq l)
  have hSj : Measurable[𝓕 t] (S j) :=
    (hSadapt j).mono (𝓕.mono (hjk.trans hkt)) le_rfl
  have hSl : Measurable[𝓕 t] (S l) :=
    (hSadapt l).mono (𝓕.mono (hlk.trans hkt)) le_rfl
  have hdiffm : MeasurableSet[𝓕 t] {ω | S l ω - S j ω ∈ B} :=
    (hSl.sub hSj) hB
  exact ((hkn.inter hji').inter hl1').inter hdiffm

/-- All strict ascending ladder times of a measurable walk with positive step law are almost surely
finite. -/
lemma measure_strictAscTime_lt_top_eq_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {μ : Measure ℝ} (hSm : ∀ n, Measurable (S n))
    (hS0 : ∀ ω, S 0 ω = 0)
    (hS : IsRandomWalkFrom S μ (Measure.dirac 0) P) [IsProbabilityMeasure μ.ladderHeightLaw] :
    ∀ n : ℕ, P {ω | strictAscTime S n ω < ⊤} = 1 := by
  have hlaw1 : HasLaw (S 1) μ P := by
    refine hS.hasLaw_step.congr ?_
    filter_upwards with ω
    simp [hS0 ω]
  have hfrom : IsRandomWalkFrom S (P.map (S 1)) (Measure.dirac 0) P := by
    simpa [hlaw1.map_eq] using hS
  have hSrw : IsRandomWalk S P :=
    (isRandomWalk_iff_isRandomWalkFrom_dirac (X := S) (P := P)).2 hfrom
  let 𝓕 : Filtration ℕ m := Filtration.induced S hSm
  have hF : IsRandomWalkFor S 𝓕 P := Kallenberg.isRandomWalkFor_induced hSm hSrw
  have hτn : ∀ n, IsStoppingTime 𝓕 (strictAscTime S n) := fun n ↦
    Kallenberg.isStoppingTime_ladderTime (𝓕 := 𝓕) (Y := S) hF.adapted measurableSet_lt' n
  have hfin1 : P {ω | strictAscTime S 1 ω < ⊤} = 1 :=
    (ladderHeightLaw_eq_map_strictAscHeight hSm hS0 hS).2
  intro n
  induction n with
  | zero =>
    have hset : {ω : Ω | strictAscTime S 0 ω < ⊤} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h0 : strictAscTime S 0 ω = (0 : ENat) := rfl
      rw [h0]
      exact ENat.natCast_lt_top 0
    rw [hset, measure_univ]
  | succ n ih =>
    have hstep := Kallenberg.measure_inter_ladder_step_mem hF (r := (· < ·))
      measurableSet_lt' (fun a b c ↦ add_lt_add_iff_right c) n (T := strictAscTime S)
      (fun _ _ ↦ rfl) (hτn n) (G := Set.univ) MeasurableSet.univ
      (A := Set.univ) MeasurableSet.univ
    simp only [Set.univ_inter, Set.mem_univ, and_true] at hstep
    rw [hstep, ih, hfin1, one_mul]

/-- The increments of the ladder height process have independent product laws. -/
lemma measure_iInter_strictAscHeight_step {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {μ : Measure ℝ} (hSm : ∀ n, Measurable (S n))
    (hS0 : ∀ ω, S 0 ω = 0)
    (hS : IsRandomWalkFrom S μ (Measure.dirac 0) P) [IsProbabilityMeasure μ.ladderHeightLaw]
    (n : ℕ) (B : ℕ → Set ℝ) (hB : ∀ i, MeasurableSet (B i)) :
    P (⋂ i ∈ Finset.range n,
        {ω | strictAscHeight S (i + 1) ω - strictAscHeight S i ω ∈ B i}) =
      ∏ i ∈ Finset.range n, μ.ladderHeightLaw (B i) := by
  classical
  have hlaw1 : HasLaw (S 1) μ P := by
    refine hS.hasLaw_step.congr ?_
    filter_upwards with ω
    simp [hS0 ω]
  have hfrom : IsRandomWalkFrom S (P.map (S 1)) (Measure.dirac 0) P := by
    simpa [hlaw1.map_eq] using hS
  have hSrw : IsRandomWalk S P :=
    (isRandomWalk_iff_isRandomWalkFrom_dirac (X := S) (P := P)).2 hfrom
  let 𝓕 : Filtration ℕ m := Filtration.induced S hSm
  have hF : IsRandomWalkFor S 𝓕 P := Kallenberg.isRandomWalkFor_induced hSm hSrw
  have hτn : ∀ n, IsStoppingTime 𝓕 (strictAscTime S n) := fun n ↦
    Kallenberg.isStoppingTime_ladderTime (𝓕 := 𝓕) (Y := S) hF.adapted measurableSet_lt' n
  have hfin (k : ℕ) : P {ω | strictAscTime S k ω < ⊤} = 1 :=
    measure_strictAscTime_lt_top_eq_one hSm hS0 hS k
  have hfinAll : ∀ᵐ ω ∂P, ∀ k, strictAscTime S k ω < ⊤ := by
    refine ae_all_iff.mpr fun k ↦ ?_
    exact (mem_ae_iff_prob_eq_one (measurableSet_strictAscTime_lt_top hSm k)).2 (hfin k)
  have hH0 : ∀ ω, strictAscHeight S 0 ω = 0 := by
    intro ω
    have h0 : strictAscTime S 0 ω = (0 : ENat) := rfl
    have hlt : strictAscTime S 0 ω < ⊤ := by rw [h0]; exact ENat.natCast_lt_top 0
    simp [strictAscHeight, h0, hS0 ω]
  have hHmeas : ∀ i, Measurable (strictAscHeight S i) :=
    fun i ↦ measurable_strictAscHeight hSm i
  have hH1map : μ.ladderHeightLaw = P.map (strictAscHeight S 1) :=
    (ladderHeightLaw_eq_map_strictAscHeight hSm hS0 hS).1
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let D : ℕ → Ω → ℝ := fun i ω ↦
      strictAscHeight S (i + 1) ω - strictAscHeight S i ω
    let G : Set Ω := ⋂ i ∈ Finset.range n, {ω | D i ω ∈ B i}
    have hGamb : MeasurableSet[(hτn n).ambientSpace] G := by
      refine MeasurableSet.biInter (Finset.countable_toSet _) fun i hi ↦ ?_
      have hin : i + 1 ≤ n := by
        have := Finset.mem_range.1 hi
        omega
      exact measurableSet_strictAscHeight_step_ambient hSm hF.adapted hin (hB i)
    have hstep := Kallenberg.measure_inter_ladder_step_mem hF (r := (· < ·))
      measurableSet_lt' (fun a b c ↦ add_lt_add_iff_right c) n (T := strictAscTime S)
      (fun _ _ ↦ rfl) (hτn n) hGamb
      (A := (Set.univ : Set ℕ) ×ˢ B n) (MeasurableSet.univ.prod (hB n))
    let A1 : Set Ω := G ∩ {ω | strictAscTime S (n + 1) ω < ⊤ ∧
      ((strictAscTime S (n + 1) ω).toNat - (strictAscTime S n ω).toNat,
        S (strictAscTime S (n + 1) ω).toNat ω - S (strictAscTime S n ω).toNat ω) ∈
          (Set.univ : Set ℕ) ×ˢ B n}
    let A2 : Set Ω := {ω | strictAscTime S 1 ω < ⊤ ∧
      ((strictAscTime S 1 ω).toNat, S (strictAscTime S 1 ω).toNat ω) ∈
        (Set.univ : Set ℕ) ×ˢ B n}
    have hstep' : P A1 = P (G ∩ {ω | strictAscTime S n ω < ⊤}) * P A2 := hstep
    have hL : P A1 = P (G ∩ {ω | D n ω ∈ B n}) := by
      refine measure_congr ?_
      filter_upwards [hfinAll] with ω hfin_ω
      apply propext
      simp only [A1, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and]
      constructor
      · rintro ⟨hG, hlt, hmem⟩
        refine ⟨hG, ?_⟩
        have hHn : strictAscHeight S n ω = S (strictAscTime S n ω).toNat ω := by
          simp [strictAscHeight, hfin_ω n]
        have hHn1 : strictAscHeight S (n + 1) ω =
            S (strictAscTime S (n + 1) ω).toNat ω := by
          simp [strictAscHeight, hfin_ω (n + 1)]
        simp only [D]
        rw [hHn1, hHn]
        exact hmem
      · rintro ⟨hG, hmem⟩
        refine ⟨hG, hfin_ω (n + 1), ?_⟩
        have hHn : strictAscHeight S n ω = S (strictAscTime S n ω).toNat ω := by
          simp [strictAscHeight, hfin_ω n]
        have hHn1 : strictAscHeight S (n + 1) ω =
            S (strictAscTime S (n + 1) ω).toNat ω := by
          simp [strictAscHeight, hfin_ω (n + 1)]
        simp only [D] at hmem
        rwa [hHn1, hHn] at hmem
    have hR1 : P (G ∩ {ω | strictAscTime S n ω < ⊤}) = P G := by
      refine measure_congr ?_
      filter_upwards [hfinAll] with ω hfin_ω
      apply propext
      simp [hfin_ω n]
    have hR2 : P A2 = μ.ladderHeightLaw (B n) := by
      have hA2eq : A2 =ᵐ[P] {ω | strictAscHeight S 1 ω ∈ B n} := by
        filter_upwards [hfinAll] with ω hfin
        apply propext
        simp only [A2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and]
        have hfin1 := hfin 1
        have hH1 : strictAscHeight S 1 ω = S (strictAscTime S 1 ω).toNat ω := by
          simp [strictAscHeight, hfin1]
        rw [hH1]
        simp [hfin1]
      calc P A2 = P {ω | strictAscHeight S 1 ω ∈ B n} := measure_congr hA2eq
        _ = (P.map (strictAscHeight S 1)) (B n) :=
          (Measure.map_apply_of_aemeasurable (hHmeas 1).aemeasurable (hB n)).symm
        _ = μ.ladderHeightLaw (B n) := by rw [← hH1map]
    have hcomb : P (G ∩ {ω | D n ω ∈ B n}) = P G * μ.ladderHeightLaw (B n) := by
      rw [← hL, hstep', hR1, hR2]
    have hfinSet : (⋂ i ∈ Finset.range (n + 1),
        {ω | strictAscHeight S (i + 1) ω - strictAscHeight S i ω ∈ B i}) =
        G ∩ {ω | D n ω ∈ B n} := by
      ext ω
      rw [Set.mem_iInter₂]
      simp only [Finset.mem_range]
      have hGmem : ω ∈ G ↔ ∀ i, i < n →
          strictAscHeight S (i + 1) ω - strictAscHeight S i ω ∈ B i := by
        change ω ∈ (⋂ i ∈ Finset.range n,
          {ω | strictAscHeight S (i + 1) ω - strictAscHeight S i ω ∈ B i}) ↔ _
        rw [Set.mem_iInter₂]
        simp [Finset.mem_range]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hGmem]
      constructor
      · intro h
        refine ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩
      · rintro ⟨hG, hn⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hG i hlt
        · exact hn
    rw [hfinSet]
    change P (G ∩ {ω | D n ω ∈ B n}) = _
    have hG_eq : G = ⋂ i ∈ Finset.range n,
        {ω | strictAscHeight S (i + 1) ω - strictAscHeight S i ω ∈ B i} := rfl
    rw [hcomb, hG_eq, ih, Finset.prod_range_succ]

/-- The increments of the ladder height process have law `μ.ladderHeightLaw`. -/
lemma hasLaw_strictAscHeight_step {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {μ : Measure ℝ} (hSm : ∀ n, Measurable (S n))
    (hS0 : ∀ ω, S 0 ω = 0)
    (hS : IsRandomWalkFrom S μ (Measure.dirac 0) P) [IsProbabilityMeasure μ.ladderHeightLaw]
    (k : ℕ) :
    HasLaw (fun ω ↦ strictAscHeight S (k + 1) ω - strictAscHeight S k ω)
      μ.ladderHeightLaw P := by
  classical
  let D : ℕ → Ω → ℝ := fun i ω ↦
    strictAscHeight S (i + 1) ω - strictAscHeight S i ω
  have hDmeas : ∀ i, Measurable (D i) := fun i ↦
    (measurable_strictAscHeight hSm (i + 1)).sub (measurable_strictAscHeight hSm i)
  refine ⟨(hDmeas k).aemeasurable, ?_⟩
  refine Measure.ext fun A hA ↦ ?_
  let B : ℕ → Set ℝ := fun i ↦ if i = k then A else Set.univ
  have hB : ∀ i, MeasurableSet (B i) := fun i ↦ by
    by_cases hi : i = k <;> simp [B, hi, hA]
  have h := measure_iInter_strictAscHeight_step hSm hS0 hS (k + 1) B hB
  have hleft : P (⋂ i ∈ Finset.range (k + 1), {ω | D i ω ∈ B i}) =
      P {ω | D k ω ∈ A} := by
    congr 1
    ext ω
    simp only [Set.mem_iInter₂, Set.mem_ofPred_eq, Finset.mem_range, B]
    constructor
    · intro hmem
      simpa using hmem k (Nat.lt_succ_self k)
    · intro hmem i hi
      by_cases hik : i = k
      · subst hik
        simpa using hmem
      · simp [hik]
  have hright : (∏ i ∈ Finset.range (k + 1), μ.ladderHeightLaw (B i)) =
      μ.ladderHeightLaw A := by
    rw [Finset.prod_eq_single k]
    · simp [B]
    · intro i _ hik
      simp [B, hik, measure_univ]
    · intro hnk
      exact (hnk (Finset.self_mem_range_succ k)).elim
  rw [Measure.map_apply_of_aemeasurable (hDmeas k).aemeasurable hA]
  change P {ω | D k ω ∈ A} = μ.ladderHeightLaw A
  rw [← hleft, h, hright]

/-- The increments of the ladder height process are independent. -/
lemma iIndepFun_strictAscHeight_step {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {μ : Measure ℝ} (hSm : ∀ n, Measurable (S n))
    (hS0 : ∀ ω, S 0 ω = 0)
    (hS : IsRandomWalkFrom S μ (Measure.dirac 0) P) [IsProbabilityMeasure μ.ladderHeightLaw] :
    iIndepFun (fun k ω ↦ strictAscHeight S (k + 1) ω - strictAscHeight S k ω) P := by
  classical
  let D : ℕ → Ω → ℝ := fun i ω ↦
    strictAscHeight S (i + 1) ω - strictAscHeight S i ω
  have hDmeas : ∀ i, Measurable (D i) := fun i ↦
    (measurable_strictAscHeight hSm (i + 1)).sub (measurable_strictAscHeight hSm i)
  have hDlaw : ∀ i, HasLaw (D i) μ.ladderHeightLaw P :=
    hasLaw_strictAscHeight_step hSm hS0 hS
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hsets
  by_cases hT : T.Nonempty
  · let N : ℕ := T.sup id + 1
    let B : ℕ → Set ℝ := fun i ↦ if hi : i ∈ T then sets i else Set.univ
    have hB : ∀ i, MeasurableSet (B i) := fun i ↦ by
      by_cases hi : i ∈ T
      · simp [B, hi, hsets i hi]
      · simp [B, hi]
    have h := measure_iInter_strictAscHeight_step hSm hS0 hS N B hB
    have hmem_lt : ∀ i ∈ T, i < N := by
      intro i hi
      have hle : i ≤ T.sup id := Finset.le_sup (f := id) hi
      dsimp [N]
      omega
    have hleft : P (⋂ i ∈ Finset.range N, {ω | D i ω ∈ B i}) =
        P (⋂ i ∈ T, D i ⁻¹' sets i) := by
      congr 1
      ext ω
      simp only [Set.mem_iInter₂, Set.mem_preimage, Set.mem_ofPred_eq, B]
      constructor
      · intro hmem i hiT
        simpa [hiT] using hmem i (Finset.mem_range.mpr (hmem_lt i hiT))
      · intro hmem i hiN
        by_cases hiT : i ∈ T
        · simpa [hiT] using hmem i hiT
        · simp [hiT]
    have hright : (∏ i ∈ Finset.range N, μ.ladderHeightLaw (B i)) =
        ∏ i ∈ T, μ.ladderHeightLaw (sets i) := by
      calc
        (∏ i ∈ Finset.range N, μ.ladderHeightLaw (B i)) =
            ∏ i ∈ T, μ.ladderHeightLaw (B i) :=
          (Finset.prod_subset (s₁ := T) (s₂ := Finset.range N)
            (fun i hiT ↦ Finset.mem_range.mpr (hmem_lt i hiT))
            (fun i _ hiT ↦ by simp [B, hiT, measure_univ])).symm
        _ = ∏ i ∈ T, μ.ladderHeightLaw (sets i) :=
          Finset.prod_congr rfl fun i hiT ↦ by simp [B, hiT]
    rw [← hleft, h, hright]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hmap : P.map (D i) = μ.ladderHeightLaw := (hDlaw i).map_eq
    rw [← hmap]
    exact Measure.map_apply_of_aemeasurable (hDmeas i).aemeasurable (hsets i hi)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hT]
    simp

/-- The strict ascending ladder heights of a measurable walk starting at `0` form a random walk
based on `μ.ladderHeightLaw` and started at `0`. -/
theorem isRandomWalkFrom_strictAscHeight {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {μ : Measure ℝ} (hSm : ∀ n, Measurable (S n))
    (hS0 : ∀ ω, S 0 ω = 0)
    (hS : IsRandomWalkFrom S μ (Measure.dirac 0) P) [IsProbabilityMeasure μ.ladderHeightLaw] :
    IsRandomWalkFrom (strictAscHeight S) μ.ladderHeightLaw (Measure.dirac 0) P := by
  classical
  let H : ℕ → Ω → ℝ := strictAscHeight S
  let D : ℕ → Ω → ℝ := fun k ω ↦ strictAscHeight S (k + 1) ω - strictAscHeight S k ω
  have hH0 : ∀ ω, H 0 ω = 0 := by
    intro ω
    have h0 : strictAscTime S 0 ω = (0 : ENat) := rfl
    have hlt : strictAscTime S 0 ω < ⊤ := by rw [h0]; exact ENat.natCast_lt_top 0
    simp [H, strictAscHeight, strictAscHeight, h0, hS0 ω]
  have hlaw0 : HasLaw (H 0) (Measure.dirac 0) P :=
    hasLaw_dirac_of_ae_eq (Eventually.of_forall hH0)
  have hDi : iIndepFun D P := iIndepFun_strictAscHeight_step hSm hS0 hS
  have hDlaw : ∀ k, HasLaw (D k) μ.ladderHeightLaw P := hasLaw_strictAscHeight_step hSm hS0 hS
  have hind0 : IndepFun (H 0) (fun ω k ↦ D k ω) P := by
    have hconst : (fun ω ↦ H 0 ω) =ᵐ[P] fun _ ↦ (0 : ℝ) := Eventually.of_forall hH0
    exact (indepFun_const_left (0 : ℝ) (fun ω k ↦ D k ω)).congr hconst.symm (EventuallyEq.refl _ _)
  have hsum : ∀ᵐ ω ∂P, ∀ n, H n ω = H 0 ω + ∑ k ∈ Finset.range n, D k ω := by
    filter_upwards with ω n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep : H (n + 1) ω = H n ω + D n ω := by
        simp only [H, strictAscHeight, D]
        ring
      rw [hstep, ih]
      ring
  exact (isRandomWalkFrom_iff_exists_iid_sum (X := H) (μ := μ.ladderHeightLaw)
    (ν := Measure.dirac 0) (P := P)).2 ⟨hlaw0, D, hDi, hDlaw, hind0, hsum⟩

/-- Starting a walk with an independent initial value and replacing it by the walk of its strict
ascending ladder heights gives a walk with step law `μ.ladderHeightLaw`. -/
theorem isRandomWalkFrom_add_strictAscHeight {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hZm : ∀ n, Measurable (Z n)) (hZ : IsRandomWalkFrom Z μ ν P)
    [IsProbabilityMeasure μ.ladderHeightLaw] :
    IsRandomWalkFrom
      (fun n ω ↦ Z 0 ω + strictAscHeight (fun k ω ↦ Z k ω - Z 0 ω) n ω)
      μ.ladderHeightLaw ν P := by
  classical
  let S : ℕ → Ω → ℝ := fun n ω ↦ Z n ω - Z 0 ω
  have hSm : ∀ n, Measurable (S n) := fun n ↦ (hZm n).sub (hZm 0)
  have hS0 : ∀ ω, S 0 ω = 0 := by intro ω; simp [S]
  obtain ⟨hZ0, ξ, hξi, hξlaw, hindZ, hZsum⟩ :=
    (isRandomWalkFrom_iff_exists_iid_sum (X := Z) (P := P) (μ := μ) (ν := ν)).1 hZ
  have hSsum : ∀ᵐ ω ∂P, ∀ n, S n ω = S 0 ω + ∑ k ∈ Finset.range n, ξ k ω := by
    filter_upwards [hZsum] with ω hω n
    have h := hω n
    simp only [S, h]
    ring
  have hSfrom : IsRandomWalkFrom S μ (Measure.dirac 0) P := by
    refine (isRandomWalkFrom_iff_exists_iid_sum (X := S) (P := P) (μ := μ)
      (ν := Measure.dirac 0)).2 ⟨?_, ξ, hξi, hξlaw, ?_, hSsum⟩
    · exact hasLaw_dirac_of_ae_eq (Eventually.of_forall hS0)
    · refine (indepFun_const_left (μ := P) (β' := ℕ → ℝ) (0 : ℝ)
        (fun ω n ↦ ξ n ω)).congr ?_ (EventuallyEq.refl _ _)
      exact Eventually.of_forall fun ω => by simp [hS0 ω]
  have hH : IsRandomWalkFrom (strictAscHeight S) μ.ladderHeightLaw (Measure.dirac 0) P :=
    isRandomWalkFrom_strictAscHeight hSm hS0 hSfrom
  let H : ℕ → Ω → ℝ := strictAscHeight S
  let Y : ℕ → Ω → ℝ := fun n ω ↦ Z 0 ω + H n ω
  have hH0 : ∀ ω, H 0 ω = 0 := by
    intro ω
    have h0 : strictAscTime S 0 ω = (0 : ENat) := rfl
    have hlt : strictAscTime S 0 ω < ⊤ := by rw [h0]; exact ENat.natCast_lt_top 0
    simp [H, strictAscHeight, strictAscHeight, h0, hS0 ω]
  obtain ⟨_, D, hDi, hDlaw, _, hHsum⟩ :=
    (isRandomWalkFrom_iff_exists_iid_sum (X := H) (P := P)
      (μ := μ.ladderHeightLaw) (ν := Measure.dirac 0)).1 hH
  let F : (ℕ → ℝ) → (ℕ → ℝ) := fun p n =>
    strictAscHeight (fun k (p' : ℕ → ℝ) ↦ p' k) n p
  have hFmeas : Measurable F := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    exact measurable_strictAscHeight (S := fun k (p' : ℕ → ℝ) ↦ p' k)
      (fun k ↦ measurable_pi_apply k) n
  have hHpath : (fun ω n ↦ H n ω) = F ∘ (fun ω n ↦ S n ω) := by
    funext ω n
    rfl
  have hindH : IndepFun (Z 0) (fun ω n ↦ H n ω) P := by
    have hSind : IndepFun (Z 0) (fun ω n ↦ S n ω) P := by
      simpa [S] using hZ.indepFun
    have hcomp := hSind.comp measurable_id hFmeas
    simpa [hHpath] using hcomp
  let G : (ℕ → ℝ) → (ℕ → ℝ) := fun p k ↦ p (k + 1) - p k
  have hGmeas : Measurable G := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    exact (measurable_pi_apply (k + 1)).sub (measurable_pi_apply k)
  have hindD : IndepFun (fun ω ↦ Z 0 ω) (fun ω k ↦ D k ω) P := by
    have hcomp := hindH.comp measurable_id hGmeas
    refine hcomp.congr (EventuallyEq.refl _ _) ?_
    filter_upwards [hHsum] with ω hω
    funext n
    have h1 := hω (n + 1)
    have h0 := hω n
    simp only [Function.comp_apply, G, H] at h1 h0 ⊢
    rw [h0, h1, Finset.sum_range_succ]
    ring
  have hY0 : (fun ω ↦ Y 0 ω) =ᵐ[P] fun ω ↦ Z 0 ω := by
    filter_upwards with ω
    simp [Y, hH0 ω]
  have hYsum : ∀ᵐ ω ∂P, ∀ n, Y n ω = Y 0 ω + ∑ k ∈ Finset.range n, D k ω := by
    filter_upwards [hHsum] with ω hω n
    simp only [Y]
    rw [hω n, hH0 ω]
    ring
  exact (isRandomWalkFrom_iff_exists_iid_sum (X := Y) (P := P) (μ := μ.ladderHeightLaw)
    (ν := ν)).2 ⟨hZ.hasLaw_zero.congr hY0, D, hDi, hDlaw,
      hindD.congr hY0.symm (EventuallyEq.refl _ _), hYsum⟩

/-- For a walk started at `0` whose upper ladder heights are `H`, and any initial value `α`, the
overshoots of `α + S` and `α + H` above `t ≥ 0` agree almost surely. -/
lemma ae_overshoot_add_eq_overshoot_add_strictAscHeight {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {μ : Measure ℝ} (hSm : ∀ n, Measurable (S n))
    (hS0 : ∀ ω, S 0 ω = 0)
    (hS : IsRandomWalkFrom S μ (Measure.dirac 0) P) [IsProbabilityMeasure μ.ladderHeightLaw]
    (hStend : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop atTop) (α : Ω → ℝ) :
    let H : ℕ → Ω → ℝ := strictAscHeight S
    let Z : ℕ → Ω → ℝ := fun n ω => α ω + S n ω
    let Y : ℕ → Ω → ℝ := fun n ω => α ω + H n ω
    ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      overshoot (fun n => Z n ω) (t : ℝ) = overshoot (fun n => Y n ω) (t : ℝ) := by
  classical
  intro H Z Y t
  have hfin : ∀ k, P {ω | strictAscTime S k ω < ⊤} = 1 :=
    measure_strictAscTime_lt_top_eq_one hSm hS0 hS
  have hfinAll : ∀ᵐ ω ∂P, ∀ k, strictAscTime S k ω < ⊤ := by
    refine ae_all_iff.mpr fun k ↦ ?_
    exact (mem_ae_iff_prob_eq_one (measurableSet_strictAscTime_lt_top hSm k)).2 (hfin k)
  have hH0 : ∀ ω, H 0 ω = 0 := by
    intro ω
    have h0 : strictAscTime S 0 ω = (0 : ENat) := rfl
    have hlt : strictAscTime S 0 ω < ⊤ := by rw [h0]; exact ENat.natCast_lt_top 0
    simp [H, strictAscHeight, strictAscHeight, h0, hS0 ω]
  filter_upwards [hfinAll, hStend] with ω hfinω hStω
  by_cases htα : (t : ℝ) ≤ α ω
  · have hZ0 : Z 0 ω = α ω := by simp [Z, hS0 ω]
    have hY0 : Y 0 ω = α ω := by simp [Y, hH0 ω]
    have hκZ : sInf {n : ℕ | (t : ℝ) ≤ Z n ω} = 0 := by
      have hmem : 0 ∈ {n : ℕ | (t : ℝ) ≤ Z n ω} := by simpa [hZ0] using htα
      exact le_antisymm (Nat.sInf_le hmem) (Nat.zero_le _)
    have hκY : sInf {n : ℕ | (t : ℝ) ≤ Y n ω} = 0 := by
      have hmem : 0 ∈ {n : ℕ | (t : ℝ) ≤ Y n ω} := by simpa [hY0] using htα
      exact le_antisymm (Nat.sInf_le hmem) (Nat.zero_le _)
    simp [overshoot, hκZ, hκY, hZ0, hY0]
  · have hαt : α ω < (t : ℝ) := lt_of_not_ge htα
    let b : ℝ := (t : ℝ) - α ω
    have hbpos : 0 < b := by dsimp [b]; linarith
    have hex : ∃ n : ℕ, b ≤ S n ω := by
      obtain ⟨n, hn⟩ := (hStω.eventually_ge_atTop b).exists
      exact ⟨n, hn⟩
    let m : ℕ := sInf {n : ℕ | b ≤ S n ω}
    have hmemS : b ≤ S m ω := Nat.sInf_mem hex
    have hSlt : ∀ j < m, S j ω < b := by
      intro j hj
      have hnot : j ∉ {n : ℕ | b ≤ S n ω} := Nat.notMem_of_lt_sInf hj
      exact not_le.mp hnot
    have hSmpos : 0 < m := by
      by_contra hm
      have hm0 : m = 0 := by omega
      rw [hm0] at hmemS
      have : S 0 ω = 0 := hS0 ω
      linarith
    have hSltSm : ∀ j < m, S j ω < S m ω := fun j hj =>
      lt_of_lt_of_le (hSlt j hj) hmemS
    obtain ⟨r, hr⟩ := ((Kallenberg.exists_ladderTime_eq_iff (fun n => S n ω) m).1).2 hSltSm
    have hHr : H r ω = S m ω := strictAscHeight_eq_of_strictAscTime_eq hr
    have hYr_ge : (t : ℝ) ≤ Y r ω := by
      simp only [Y, hHr]
      have : α ω + b = (t : ℝ) := by dsimp [b]; ring
      linarith
    have hYj_lt : ∀ j < r, ¬ (t : ℝ) ≤ Y j ω := by
      intro j hj hge
      obtain ⟨k, hτjk, hkm⟩ :=
        Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_lt_of_lt (· < ·) (fun n => S n ω) hj hr
      have hHj : H j ω = S k ω := strictAscHeight_eq_of_strictAscTime_eq hτjk
      have hSk : S k ω < b := hSlt k hkm
      simp only [Y, hHj] at hge
      linarith
    have hZhit : {n : ℕ | (t : ℝ) ≤ Z n ω} = {n : ℕ | b ≤ S n ω} := by
      ext n
      simp only [Set.mem_ofPred_eq, Z]
      constructor <;> intro h <;> dsimp [b] at * <;> linarith
    have hκZ : sInf {n : ℕ | (t : ℝ) ≤ Z n ω} = m := by
      rw [hZhit]
    have hκY : sInf {n : ℕ | (t : ℝ) ≤ Y n ω} = r := by
      have hmem : r ∈ {n : ℕ | (t : ℝ) ≤ Y n ω} := hYr_ge
      have hle : sInf {n : ℕ | (t : ℝ) ≤ Y n ω} ≤ r := Nat.sInf_le hmem
      have hmemInf : sInf {n : ℕ | (t : ℝ) ≤ Y n ω} ∈ {n : ℕ | (t : ℝ) ≤ Y n ω} :=
        Nat.sInf_mem ⟨r, hmem⟩
      have hnlt : ¬ sInf {n : ℕ | (t : ℝ) ≤ Y n ω} < r := fun hlt ↦
        hYj_lt _ hlt hmemInf
      omega
    have hZval : Z (sInf {n : ℕ | (t : ℝ) ≤ Z n ω}) ω =
        Y (sInf {n : ℕ | (t : ℝ) ≤ Y n ω}) ω := by
      rw [hκZ, hκY]
      simp only [Z, Y, hHr]
    simp only [overshoot, hZval]

end Kallenberg.Internal.Renewal
