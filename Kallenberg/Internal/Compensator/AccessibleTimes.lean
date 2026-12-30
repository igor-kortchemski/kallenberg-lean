/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Internal.Compensator.StrictPast
public import Kallenberg.Martingale.OptionalTimes
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Data.Nat.Pairing

/-! # Auxiliary results ([kallenberg2021], 10.4)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.PredictableTimes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Compensator

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The event on which `τ` is finite and lies in the union of the graphs of the sequence `ρ`. -/
private def nodeCovered (τ : Ω → WithTop ℝ≥0) (ρ : ℕ → Ω → WithTop ℝ≥0) : Set Ω :=
  ⋃ n, {ω | ρ n ω = τ ω ∧ τ ω < ⊤}

/-- A probability measure of any set is at most one. -/
private lemma node_measure_le_one [IsProbabilityMeasure P] (s : Set Ω) : P s ≤ 1 := by
  calc P s ≤ P Set.univ := measure_mono (Set.subset_univ s)
    _ = 1 := measure_univ

/-- A probability measure of any set is finite. -/
private lemma node_measure_ne_top [IsProbabilityMeasure P] (s : Set Ω) : P s ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (node_measure_le_one s)

/-- For an optional time, the event that it is finite belongs to its σ-field. -/
private lemma node_measurableSet_lt_top {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[hτ.ambientSpace] {ω | τ ω < ⊤} := by
  have hset : {ω | τ ω < ⊤} = ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    constructor
    · intro h
      cases hτω : τ ω with
      | top => simp [hτω] at h
      | coe r =>
        obtain ⟨n, hn⟩ := exists_nat_ge r
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        change τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
        rw [hτω]
        exact WithTop.coe_le_coe.mpr hn
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
      exact lt_of_le_of_lt hn (WithTop.coe_lt_top (n : ℝ≥0))
  refine ⟨?_, fun t => ?_⟩
  · rw [hset]
    exact MeasurableSet.iUnion fun n => 𝓕.le (n : ℝ≥0) _ (hτ (n : ℝ≥0))
  · have hinter : {ω | τ ω < ⊤} ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
        {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h
        exact ⟨lt_of_le_of_lt h (WithTop.coe_lt_top t), h⟩
    rw [hinter]
    exact hτ t

/-- For optional times `σ` and `τ`, the event `{σ = τ}` belongs to `𝓕_τ`. -/
private lemma node_measurableSet_time_eq {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[hτ.ambientSpace] {ω | σ ω = τ ω} := by
  have h1 : MeasurableSet[hτ.ambientSpace] {ω | σ ω ≤ τ ω} :=
    (Kallenberg.measurableSet_ambientSpace_inter_le hσ hτ).2.1
  have h2 : MeasurableSet[hτ.ambientSpace] {ω | τ ω ≤ σ ω} :=
    (Kallenberg.measurableSet_ambientSpace_inter_le hτ hσ).1
  convert h1.inter h2 using 1
  ext ω
  constructor
  · intro h
    exact ⟨le_of_eq h, le_of_eq h.symm⟩
  · rintro ⟨h₁, h₂⟩
    exact le_antisymm h₁ h₂

/-- For optional times `σ` and `τ`, the event `{σ = τ < ∞}` belongs to `𝓕_τ`. -/
private lemma node_measurableSet_time_eq_finite {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[hτ.ambientSpace] {ω | σ ω = τ ω ∧ τ ω < ⊤} := by
  convert (node_measurableSet_time_eq hσ hτ).inter (node_measurableSet_lt_top hτ) using 1
  ext ω
  simp

/-- The union of the finite graphs of optional times over `{τ < ∞}` belongs to `𝓕_τ`. -/
private lemma node_measurableSet_covered {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : ∀ n, IsStoppingTime 𝓕 (ρ n)) :
    MeasurableSet[hτ.ambientSpace] (nodeCovered τ ρ) := by
  unfold nodeCovered
  exact MeasurableSet.iUnion fun n => node_measurableSet_time_eq_finite (hρ n) hτ

/-- Restricting an optional time to an event of its own σ-field gives an optional time. -/
private lemma node_isStoppingTime_restrictTime {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.ambientSpace] A) :
    IsStoppingTime 𝓕 (restrictTime τ A) := by
  intro t
  have hset : {ω | restrictTime τ A ω ≤ (t : WithTop ℝ≥0)} =
      A ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    by_cases hω : ω ∈ A
    · simp [restrictTime, hω]
    · have htop : ¬ ((⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)) :=
        not_le.mpr (WithTop.coe_lt_top t)
      simp [restrictTime, hω]
      exact htop
  rw [hset]
  exact hA.2 t

/-- The constant zero time is predictable. -/
private lemma node_isPredictableTime_const_zero (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) :
    IsPredictableTime 𝓕 P (fun _ => (0 : WithTop ℝ≥0)) := by
  refine ⟨fun _ _ => 0, ?_⟩
  exact { isStoppingTime := fun _ => isStoppingTime_const 𝓕 (0 : ℝ≥0)
          mono := Filter.Eventually.of_forall (fun _ => monotone_const)
          tendsto := Filter.Eventually.of_forall (fun _ => tendsto_const_nhds)
          lt := by simp }

/-- If `C ⊆ A` and `τ_C` is finite at `ω`, then `τ_C` and `τ_A` agree at `ω`. -/
private lemma node_restrictTime_subset {τ : Ω → WithTop ℝ≥0} {C A : Set Ω} (hCA : C ⊆ A) (ω : Ω)
    (hfin : restrictTime τ C ω < ⊤) :
    restrictTime τ C ω = restrictTime τ A ω := by
  have hωC : ω ∈ C := by
    by_contra h
    have htop : restrictTime τ C ω = ⊤ := by simp [restrictTime, h]
    rw [htop] at hfin
    exact lt_irrefl ⊤ hfin
  have hωA : ω ∈ A := hCA hωC
  simp [restrictTime, hωC, hωA]

/-- Restricting an optional time to a smaller event shrinks its finite graph. -/
private lemma node_time_eq_finite_restrict_mono {τ σ : Ω → WithTop ℝ≥0} {C A : Set Ω}
    (hCA : C ⊆ A) :
    {ω | σ ω = restrictTime τ C ω ∧ restrictTime τ C ω < ⊤} ⊆
      {ω | σ ω = restrictTime τ A ω ∧ restrictTime τ A ω < ⊤} := by
  intro ω hω
  have hEq := node_restrictTime_subset hCA ω hω.2
  change σ ω = restrictTime τ A ω ∧ restrictTime τ A ω < ⊤
  rw [← hEq]
  exact hω

/-- A restriction of an accessible time to a smaller event is accessible. -/
private lemma node_isAccessibleTime_restrictTime_of_subset {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {C A : Set Ω} (hC : MeasurableSet[hτ.ambientSpace] C)
    (hCA : C ⊆ A) (hA : IsAccessibleTime 𝓕 P (restrictTime τ A)) :
    IsAccessibleTime 𝓕 P (restrictTime τ C) := by
  refine ⟨node_isStoppingTime_restrictTime hτ hC, ?_⟩
  intro σ hσ
  exact measure_mono_null (node_time_eq_finite_restrict_mono hCA) (hA.measure_eq_zero σ hσ)

/-- A restriction of a totally inaccessible time to a smaller event is totally inaccessible. -/
private lemma node_isTotallyInaccessibleTime_restrictTime_of_subset {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {C A : Set Ω} (hC : MeasurableSet[hτ.ambientSpace] C)
    (hCA : C ⊆ A) (hA : IsTotallyInaccessibleTime 𝓕 P (restrictTime τ A)) :
    IsTotallyInaccessibleTime 𝓕 P (restrictTime τ C) := by
  refine ⟨node_isStoppingTime_restrictTime hτ hC, ?_⟩
  intro σ hσ
  exact measure_mono_null (node_time_eq_finite_restrict_mono hCA) (hA.measure_eq_zero σ hσ)

/-- A sequence of times obtained by adjoining `σ` to the front of `ρ`. -/
private def nodeCons (σ : Ω → WithTop ℝ≥0) (ρ : ℕ → Ω → WithTop ℝ≥0) :
    ℕ → Ω → WithTop ℝ≥0
  | 0 => σ
  | n + 1 => ρ n

/-- There is a maximal union of finite graphs of predictable times covering `τ`: for every
predictable `σ`, the part of `{σ = τ < ∞}` outside the union is null. -/
private lemma node_exists_maximal_cover [IsProbabilityMeasure P] {τ : Ω → WithTop ℝ≥0}
    (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsStoppingTime 𝓕 τ) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0,
      (∀ n, IsPredictableTime 𝓕 P (ρ n)) ∧
      ∀ σ : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 P σ →
        P ({ω | σ ω = τ ω ∧ τ ω < ⊤} \ nodeCovered τ ρ) = 0 := by
  classical
  let I := {s : ℕ → Ω → WithTop ℝ≥0 // ∀ n, IsPredictableTime 𝓕 P (s n)}
  let q : I → ℝ := fun s => (P (nodeCovered τ s.1)).toReal
  have hq_le_one : ∀ s : I, q s ≤ 1 := by
    intro s
    have h1 : P (nodeCovered τ s.1) ≤ (1 : ℝ≥0∞) := node_measure_le_one _
    have hne : P (nodeCovered τ s.1) ≠ ⊤ := node_measure_ne_top _
    have h := (ENNReal.toReal_le_toReal hne (by simp)).mpr h1
    simpa [q] using h
  have hrange_bdd : BddAbove (Set.range q) := ⟨1, by rintro _ ⟨s, rfl⟩; exact hq_le_one s⟩
  let defaultSeq : I :=
    ⟨fun _ => fun _ => (0 : WithTop ℝ≥0), fun _ => node_isPredictableTime_const_zero 𝓕 P⟩
  have hrange_nonempty : (Set.range q).Nonempty := ⟨q defaultSeq, defaultSeq, rfl⟩
  obtain ⟨u, -, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup hrange_nonempty hrange_bdd
  choose sk hsk using hu_mem
  have hq_tend : Tendsto (fun k => q (sk k)) atTop (𝓝 (sSup (Set.range q))) := by
    simpa only [hsk] using hu_tend
  let ρ : ℕ → Ω → WithTop ℝ≥0 :=
    fun m => (sk (Nat.unpair m).1).1 (Nat.unpair m).2
  have hρpred : ∀ m, IsPredictableTime 𝓕 P (ρ m) :=
    fun m => (sk (Nat.unpair m).1).2 (Nat.unpair m).2
  let ρI : I := ⟨ρ, hρpred⟩
  have hsub : ∀ k, nodeCovered τ (sk k).1 ⊆ nodeCovered τ ρ := by
    intro k ω hω
    rcases Set.mem_iUnion.mp hω with ⟨j, hj⟩
    refine Set.mem_iUnion.mpr ⟨Nat.pair k j, ?_⟩
    have hpair : Nat.unpair (Nat.pair k j) = (k, j) := Nat.unpair_pair k j
    simpa [ρ, hpair] using hj
  have hq_le_qρ : ∀ k, q (sk k) ≤ q ρI := by
    intro k
    have hmono : P (nodeCovered τ (sk k).1) ≤ P (nodeCovered τ ρ) := measure_mono (hsub k)
    exact (ENNReal.toReal_le_toReal (node_measure_ne_top _) (node_measure_ne_top _)).mpr hmono
  have hqρ_eq : q ρI = sSup (Set.range q) := by
    refine le_antisymm ?_ ?_
    · exact le_csSup hrange_bdd ⟨ρI, rfl⟩
    · exact le_of_tendsto' hq_tend hq_le_qρ
  refine ⟨ρ, hρpred, ?_⟩
  intro σ hσpred
  let Eσ : Set Ω := {ω | σ ω = τ ω ∧ τ ω < ⊤}
  let consI : I := ⟨nodeCons σ ρ, by
    intro n
    cases n with
    | zero => exact hσpred
    | succ n => exact hρpred n⟩
  have hσopt : IsStoppingTime 𝓕 σ := isStoppingTime_of_isPredictableTime h𝓕 hσpred
  have hρopt : ∀ n, IsStoppingTime 𝓕 (ρ n) :=
    fun n => isStoppingTime_of_isPredictableTime h𝓕 (hρpred n)
  have hAmeas : MeasurableSet[m] (nodeCovered τ ρ) :=
    (node_measurableSet_covered hτ hρopt).1
  have hEmeas : MeasurableSet[m] Eσ :=
    (node_measurableSet_time_eq_finite hσopt hτ).1
  have hsub_cons : nodeCovered τ ρ ∪ Eσ ⊆ nodeCovered τ (nodeCons σ ρ) := by
    intro ω hω
    rcases hω with hω | hω
    · rcases Set.mem_iUnion.mp hω with ⟨n, hn⟩
      exact Set.mem_iUnion.mpr ⟨n + 1, hn⟩
    · exact Set.mem_iUnion.mpr ⟨0, hω⟩
  have hq_cons_le : q consI ≤ q ρI := by
    rw [hqρ_eq]
    exact le_csSup hrange_bdd ⟨consI, rfl⟩
  have hmeas_cons_le : P (nodeCovered τ (nodeCons σ ρ)) ≤ P (nodeCovered τ ρ) := by
    have hto : (P (nodeCovered τ (nodeCons σ ρ))).toReal ≤ (P (nodeCovered τ ρ)).toReal := by
      simpa [q, consI, ρI] using hq_cons_le
    exact (ENNReal.toReal_le_toReal (node_measure_ne_top _) (node_measure_ne_top _)).mp hto
  have hle_union : P (nodeCovered τ ρ ∪ Eσ) ≤ P (nodeCovered τ ρ) :=
    (measure_mono hsub_cons).trans hmeas_cons_le
  have hge_union : P (nodeCovered τ ρ) ≤ P (nodeCovered τ ρ ∪ Eσ) :=
    measure_mono Set.subset_union_left
  have heq_union : P (nodeCovered τ ρ ∪ Eσ) = P (nodeCovered τ ρ) :=
    le_antisymm hle_union hge_union
  have hunion_eq : nodeCovered τ ρ ∪ (Eσ \ nodeCovered τ ρ) = nodeCovered τ ρ ∪ Eσ := by
    ext ω
    constructor
    · rintro (h | ⟨hE, _⟩)
      · exact Or.inl h
      · exact Or.inr hE
    · rintro (hA | hE)
      · exact Or.inl hA
      · by_cases hA : ω ∈ nodeCovered τ ρ
        · exact Or.inl hA
        · exact Or.inr ⟨hE, hA⟩
  have hdisj : Disjoint (nodeCovered τ ρ) (Eσ \ nodeCovered τ ρ) := by
    rw [Set.disjoint_left]
    intro ω hω hω'
    exact hω'.2 hω
  have hdecomp : P (nodeCovered τ ρ) + P (Eσ \ nodeCovered τ ρ) = P (nodeCovered τ ρ) := by
    have h := measure_union (μ := P) hdisj (hEmeas.diff hAmeas)
    rw [hunion_eq, heq_union] at h
    exact h.symm
  have hzero : P (nodeCovered τ ρ) + P (Eσ \ nodeCovered τ ρ) = P (nodeCovered τ ρ) + 0 := by
    simpa using hdecomp
  exact WithTop.add_left_cancel (node_measure_ne_top _) hzero

/-- The maximal cover of `node_exists_maximal_cover` yields an accessible/totally inaccessible
decomposition of `τ`. -/
private lemma node_exists_access_cover [IsProbabilityMeasure P] {τ : Ω → WithTop ℝ≥0}
    (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsStoppingTime 𝓕 τ) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0,
      (∀ n, IsPredictableTime 𝓕 P (ρ n)) ∧
      (∀ σ : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 P σ →
        P ({ω | σ ω = τ ω ∧ τ ω < ⊤} \ nodeCovered τ ρ) = 0) ∧
      MeasurableSet[hτ.ambientSpace] (nodeCovered τ ρ) ∧
      nodeCovered τ ρ ⊆ {ω | τ ω < ⊤} ∧
      IsAccessibleTime 𝓕 P (restrictTime τ (nodeCovered τ ρ)) ∧
      IsTotallyInaccessibleTime 𝓕 P (restrictTime τ (nodeCovered τ ρ)ᶜ) := by
  obtain ⟨ρ, hρpred, hρmax⟩ := node_exists_maximal_cover h𝓕 hτ
  let A : Set Ω := nodeCovered τ ρ
  have hρopt : ∀ n, IsStoppingTime 𝓕 (ρ n) :=
    fun n => isStoppingTime_of_isPredictableTime h𝓕 (hρpred n)
  have hAamb : MeasurableSet[hτ.ambientSpace] A := node_measurableSet_covered hτ hρopt
  have hAτ : A ⊆ {ω | τ ω < ⊤} := by
    intro ω hω
    have hω' : ω ∈ ⋃ n, {ω | ρ n ω = τ ω ∧ τ ω < ⊤} := by
      simpa [A, nodeCovered] using hω
    rcases Set.mem_iUnion.mp hω' with ⟨n, hn⟩
    exact hn.2
  have hAacc : IsAccessibleTime 𝓕 P (restrictTime τ A) := by
    refine ⟨node_isStoppingTime_restrictTime hτ hAamb, ?_⟩
    intro σ hσ
    have hsub : {ω | σ ω = restrictTime τ A ω ∧ restrictTime τ A ω < ⊤} ⊆
        ⋃ n, {ω | ρ n ω = σ ω ∧ σ ω < ⊤} := by
      intro ω hω
      have hfin : restrictTime τ A ω < ⊤ := hω.2
      have hωA : ω ∈ A := by
        by_contra h
        have htop : restrictTime τ A ω = ⊤ := by simp [restrictTime, h]
        rw [htop] at hfin
        exact lt_irrefl ⊤ hfin
      have hτω : restrictTime τ A ω = τ ω := by simp [restrictTime, hωA]
      have hωUnion : ω ∈ ⋃ n, {ω | ρ n ω = τ ω ∧ τ ω < ⊤} := by
        simpa [A, nodeCovered] using hωA
      rcases Set.mem_iUnion.mp hωUnion with ⟨n, hn⟩
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      have hσeq : σ ω = τ ω := by rw [hω.1, hτω]
      refine ⟨?_, ?_⟩
      · rw [hn.1, hσeq]
      · simpa [hσeq] using hn.2
    exact measure_mono_null hsub
      (measure_iUnion_null (fun n => hσ.measure_eq_zero (ρ n) (hρpred n)))
  have hAti : IsTotallyInaccessibleTime 𝓕 P (restrictTime τ Aᶜ) := by
    refine ⟨node_isStoppingTime_restrictTime hτ hAamb.compl, ?_⟩
    intro σ hσpred
    have hset : {ω | σ ω = restrictTime τ Aᶜ ω ∧ restrictTime τ Aᶜ ω < ⊤} =
        {ω | σ ω = τ ω ∧ τ ω < ⊤} \ A := by
      ext ω
      by_cases hω : ω ∈ A
      · have hnot : ω ∉ Aᶜ := by simpa using hω
        simp [restrictTime, hnot, hω]
      · have hmem : ω ∈ Aᶜ := by simpa using hω
        simp [restrictTime, hmem, hω]
    rw [hset]
    exact hρmax σ hσpred
  exact ⟨ρ, hρpred, hρmax, hAamb, hAτ, hAacc, hAti⟩

end Helpers

/-! ### 10.4: decomposition of optional times -/

section Decomposition

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}

/-- [kallenberg2021], Proposition 10.4 (i), existence: an optional time `τ` is accessible on some
event `A` of `𝓕_τ` contained in `{τ < ∞}`, and totally inaccessible off `A`. -/
theorem exists_isAccessibleTime_restrictTime (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsStoppingTime 𝓕 τ) :
    ∃ A : Set Ω, MeasurableSet[hτ.ambientSpace] A ∧ A ⊆ {ω | τ ω < ⊤} ∧
      IsAccessibleTime 𝓕 P (restrictTime τ A) ∧ IsTotallyInaccessibleTime 𝓕 P (restrictTime τ Aᶜ) := by
  obtain ⟨ρ, -, -, hAamb, hAτ, hAacc, hAti⟩ := node_exists_access_cover h𝓕 hτ
  exact ⟨nodeCovered τ ρ, hAamb, hAτ, hAacc, hAti⟩

/-- [kallenberg2021], Proposition 10.4 (i), uniqueness: the event `A` is almost surely unique. -/
theorem ae_eq_of_isAccessibleTime_restrictTime (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsStoppingTime 𝓕 τ) {A B : Set Ω}
    (hA : MeasurableSet[hτ.ambientSpace] A) (hAτ : A ⊆ {ω | τ ω < ⊤})
    (hA₁ : IsAccessibleTime 𝓕 P (restrictTime τ A)) (hA₂ : IsTotallyInaccessibleTime 𝓕 P (restrictTime τ Aᶜ))
    (hB : MeasurableSet[hτ.ambientSpace] B) (hBτ : B ⊆ {ω | τ ω < ⊤})
    (hB₁ : IsAccessibleTime 𝓕 P (restrictTime τ B)) (hB₂ : IsTotallyInaccessibleTime 𝓕 P (restrictTime τ Bᶜ)) :
    A =ᵐ[P] B := by
  have _ : P Set.univ = 1 := measure_univ
  have _ := h𝓕.isComplete
  let C : Set Ω := A \ B
  have hCamb : MeasurableSet[hτ.ambientSpace] C := hA.diff hB
  have hCA : C ⊆ A := Set.sdiff_subset
  have hCBc : C ⊆ Bᶜ := by
    intro ω hω
    exact hω.2
  have hCacc : IsAccessibleTime 𝓕 P (restrictTime τ C) :=
    node_isAccessibleTime_restrictTime_of_subset hτ hCamb hCA hA₁
  have hCti : IsTotallyInaccessibleTime 𝓕 P (restrictTime τ C) :=
    node_isTotallyInaccessibleTime_restrictTime_of_subset hτ hCamb hCBc hB₂
  have hCnull_all : P {ω | restrictTime τ C ω < ⊤} = 0 := by
    have h := hCacc.measure_eq_zero (restrictTime τ C) hCti
    simpa using h
  have hC_eq : {ω | restrictTime τ C ω < ⊤} = C := by
    ext ω
    by_cases hω : ω ∈ C
    · have hτfin : τ ω < ⊤ := hAτ (hCA hω)
      simp [restrictTime, hω, hτfin]
    · simp [restrictTime, hω]
  have hCnull : P C = 0 := by
    have h := hCnull_all
    rw [hC_eq] at h
    exact h
  let D : Set Ω := B \ A
  have hDamb : MeasurableSet[hτ.ambientSpace] D := hB.diff hA
  have hDB : D ⊆ B := Set.sdiff_subset
  have hDAc : D ⊆ Aᶜ := by
    intro ω hω
    exact hω.2
  have hDacc : IsAccessibleTime 𝓕 P (restrictTime τ D) :=
    node_isAccessibleTime_restrictTime_of_subset hτ hDamb hDB hB₁
  have hDti : IsTotallyInaccessibleTime 𝓕 P (restrictTime τ D) :=
    node_isTotallyInaccessibleTime_restrictTime_of_subset hτ hDamb hDAc hA₂
  have hDnull_all : P {ω | restrictTime τ D ω < ⊤} = 0 := by
    have h := hDacc.measure_eq_zero (restrictTime τ D) hDti
    simpa using h
  have hD_eq : {ω | restrictTime τ D ω < ⊤} = D := by
    ext ω
    by_cases hω : ω ∈ D
    · have hτfin : τ ω < ⊤ := hBτ (hDB hω)
      simp [restrictTime, hω, hτfin]
    · simp [restrictTime, hω]
  have hDnull : P D = 0 := by
    have h := hDnull_all
    rw [hD_eq] at h
    exact h
  rw [MeasureTheory.ae_eq_set]
  exact ⟨hCnull, hDnull⟩

/-- [kallenberg2021], Proposition 10.4 (ii): for every event `A` as in (i), the graph of `τ_A` is
almost surely contained in the union of the graphs of countably many predictable times. -/
theorem exists_isPredictableTime_timeGraph_subset (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω}
    (hA : MeasurableSet[hτ.ambientSpace] A) (hAτ : A ⊆ {ω | τ ω < ⊤})
    (hA₁ : IsAccessibleTime 𝓕 P (restrictTime τ A)) (hA₂ : IsTotallyInaccessibleTime 𝓕 P (restrictTime τ Aᶜ)) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsPredictableTime 𝓕 P (σ n)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t, ω) ∈ timeGraph (restrictTime τ A) → (t, ω) ∈ ⋃ n, timeGraph (σ n) := by
  obtain ⟨ρ, hρpred, -, hBamb, hBτ, hBacc, hBti⟩ := node_exists_access_cover h𝓕 hτ
  let B : Set Ω := nodeCovered τ ρ
  have hAB : A =ᵐ[P] B :=
    ae_eq_of_isAccessibleTime_restrictTime h𝓕 hτ hA hAτ hA₁ hA₂ hBamb hBτ hBacc hBti
  have hcover : ∀ ω, ∀ t : ℝ≥0, (t, ω) ∈ timeGraph (restrictTime τ B) →
      (t, ω) ∈ ⋃ n, timeGraph (ρ n) := by
    intro ω t ht
    have ht' : restrictTime τ B ω = ((t : ℝ≥0) : WithTop ℝ≥0) := by
      simpa [timeGraph] using ht
    have hfin : restrictTime τ B ω < ⊤ := by
      rw [ht']
      exact WithTop.coe_lt_top t
    have hωB : ω ∈ B := by
      by_contra h
      have htop : restrictTime τ B ω = ⊤ := by simp [restrictTime, h]
      rw [htop] at hfin
      exact lt_irrefl ⊤ hfin
    have hτeq : τ ω = ((t : ℝ≥0) : WithTop ℝ≥0) := by
      have hτB : restrictTime τ B ω = τ ω := by simp [restrictTime, hωB]
      rw [← hτB]
      exact ht'
    have hωUnion : ω ∈ ⋃ n, {ω | ρ n ω = τ ω ∧ τ ω < ⊤} := by
      simpa [B, nodeCovered] using hωB
    rcases Set.mem_iUnion.mp hωUnion with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hρeq : ρ n ω = ((t : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hn.1, hτeq]
    simpa [timeGraph] using hρeq
  refine ⟨ρ, hρpred, ?_⟩
  filter_upwards [hAB.mem_iff] with ω hω t ht
  have hRestr : restrictTime τ A ω = restrictTime τ B ω := by
    by_cases hAω : ω ∈ A
    · have hBω : ω ∈ B := hω.mp hAω
      simp [restrictTime, hAω, hBω]
    · have hBω : ω ∉ B := fun hBmem => hAω (hω.mpr hBmem)
      simp [restrictTime, hAω, hBω]
  have htB : (t, ω) ∈ timeGraph (restrictTime τ B) := by
    have hEqA : restrictTime τ A ω = ((t : ℝ≥0) : WithTop ℝ≥0) := by
      simpa [timeGraph] using ht
    have hEqB : restrictTime τ B ω = ((t : ℝ≥0) : WithTop ℝ≥0) := by
      rw [← hRestr]
      exact hEqA
    simpa [timeGraph] using hEqB
  exact hcover ω t htB

end Decomposition

end Kallenberg.Internal.Compensator
