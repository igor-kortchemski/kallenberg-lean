/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.LocalDensityChecks

/-! # Auxiliary results: the density process stays away from zero for the new measure

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.ChangeOfMeasure`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section DensityPositivity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m}

/-- For a finite set of times, the event that `Z` takes a value at most `ε` has `Q`-measure at
most `ε`. -/
private lemma measure_exists_le_finset_le [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsLocalDensity 𝓕 P Q Z) (F : Finset ℝ≥0) {ε : ℝ} :
    Q {ω | ∃ r ∈ F, Z r ω ≤ ε} ≤ ENNReal.ofReal ε := by
  classical
  let B : ℝ≥0 → Set Ω := fun r => {ω | Z r ω ≤ ε} ∩
    ⋂ q ∈ F.filter (fun q => q < r), {ω | ε < Z q ω}
  have hB𝓕 : ∀ r ∈ F, MeasurableSet[𝓕 r] (B r) := by
    intro r _
    have h1 : MeasurableSet[𝓕 r] {ω | Z r ω ≤ ε} :=
      (hZ.stronglyAdapted r).measurableSet_le stronglyMeasurable_const
    have h2 : MeasurableSet[𝓕 r] (⋂ q ∈ F.filter (fun q => q < r), {ω | ε < Z q ω}) := by
      refine Finset.measurableSet_biInter (F.filter fun q => q < r) ?_
      intro q hq
      have hqr : q < r := (Finset.mem_filter.mp hq).2
      have hZq : StronglyMeasurable[𝓕 r] (Z q) :=
        hZ.stronglyAdapted.stronglyMeasurable_le (le_of_lt hqr)
      exact stronglyMeasurable_const.measurableSet_lt hZq
    exact h1.inter h2
  have hBamb : ∀ r ∈ F, MeasurableSet (B r) := by
    intro r _
    have hmeas : ∀ q : ℝ≥0, StronglyMeasurable[m] (Z q) :=
      fun q => hZ.stronglyAdapted.stronglyMeasurable (i := q)
    have h1 : MeasurableSet {ω | Z r ω ≤ ε} :=
      (hmeas r).measurableSet_le stronglyMeasurable_const
    have h2 : MeasurableSet (⋂ q ∈ F.filter (fun q => q < r), {ω | ε < Z q ω}) := by
      refine Finset.measurableSet_biInter (F.filter fun q => q < r) ?_
      intro q _
      exact stronglyMeasurable_const.measurableSet_lt (hmeas q)
    exact h1.inter h2
  have hcover : {ω | ∃ r ∈ F, Z r ω ≤ ε} = ⋃ r ∈ F, B r := by
    ext ω
    constructor
    · rintro ⟨r, hrF, hle⟩
      let s := F.filter (fun q => Z q ω ≤ ε)
      have hsne : s.Nonempty := ⟨r, by simp [s, hrF, hle]⟩
      let m := s.min' hsne
      have hm_mem : m ∈ s := Finset.min'_mem s hsne
      have hm_F : m ∈ F := (Finset.mem_filter.mp hm_mem).1
      have hm_le : Z m ω ≤ ε := (Finset.mem_filter.mp hm_mem).2
      refine Set.mem_iUnion₂.mpr ⟨m, hm_F, ?_⟩
      refine ⟨hm_le, ?_⟩
      simp only [Set.mem_iInter, Finset.mem_filter, Set.mem_ofPred_eq]
      intro q hq
      have hqF : q ∈ F := hq.1
      have hqlt : q < m := hq.2
      by_contra hnot
      have hq_mem : q ∈ s := by simp [s, hqF, not_lt.mp hnot]
      have hm_le_q : m ≤ q := Finset.min'_le s q hq_mem
      exact not_lt_of_ge hm_le_q hqlt
    · intro hω
      rcases Set.mem_iUnion₂.mp hω with ⟨r, hrF, hωr⟩
      exact ⟨r, hrF, hωr.1⟩
  have hdisj : (F : Set ℝ≥0).PairwiseDisjoint B := by
    intro r hr s hs hrs
    refine Set.disjoint_left.mpr ?_
    intro ω hωr hωs
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · have hεZ : ε < Z r ω := by
        have hmem : r ∈ F.filter (fun q => q < s) :=
          Finset.mem_filter.mpr ⟨hr, hlt⟩
        have := Set.mem_iInter₂.mp hωs.2 r hmem
        exact this
      exact not_lt_of_ge hωr.1 hεZ
    · have hεZ : ε < Z s ω := by
        have hmem : s ∈ F.filter (fun q => q < r) :=
          Finset.mem_filter.mpr ⟨hs, hgt⟩
        have := Set.mem_iInter₂.mp hωr.2 s hmem
        exact this
      exact not_lt_of_ge hωs.1 hεZ
  have hbound : ∀ r ∈ F, Q (B r) ≤ ENNReal.ofReal ε * P (B r) := by
    intro r hr
    rw [hZ.measure_eq r (B r) (hB𝓕 r hr)]
    calc
      ∫⁻ ω in B r, ENNReal.ofReal (Z r ω) ∂P
          ≤ ∫⁻ _ in B r, ENNReal.ofReal ε ∂P := by
            refine setLIntegral_mono' (hBamb r hr) ?_
            intro ω hω
            exact ENNReal.ofReal_le_ofReal hω.1
      _ = ENNReal.ofReal ε * P (B r) := setLIntegral_const _ _
  calc
    Q {ω | ∃ r ∈ F, Z r ω ≤ ε} = Q (⋃ r ∈ F, B r) := by rw [hcover]
    _ = ∑ r ∈ F, Q (B r) := measure_biUnion_finset hdisj hBamb
    _ ≤ ∑ r ∈ F, ENNReal.ofReal ε * P (B r) := Finset.sum_le_sum hbound
    _ = ENNReal.ofReal ε * ∑ r ∈ F, P (B r) := (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal ε * P (⋃ r ∈ F, B r) := by
          rw [measure_biUnion_finset hdisj hBamb]
    _ ≤ ENNReal.ofReal ε * 1 := by
          gcongr
          calc P (⋃ r ∈ F, B r) ≤ P Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
    _ = ENNReal.ofReal ε := by simp

/-- The countable set of times used to reach the uncountable interval `[0, T]`. -/
private def rationalTimesUpTo (T : ℝ≥0) : Set ℝ≥0 :=
  (fun q : ℚ => Real.toNNReal (q : ℝ)) '' {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (T : ℝ)} ∪ {T}

private lemma countable_rationalTimesUpTo (T : ℝ≥0) : (rationalTimesUpTo T).Countable := by
  refine Set.Countable.union ?_ (Set.countable_singleton T)
  exact (Set.to_countable _).image _

/-- For a countable set of times, the event that `Z` takes a value strictly below `ε` has
`Q`-measure at most `ε`. -/
private lemma measure_exists_lt_rationalTimesUpTo_le [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsLocalDensity 𝓕 P Q Z) (T : ℝ≥0) {ε : ℝ} :
    Q {ω | ∃ r ∈ rationalTimesUpTo T, Z r ω < ε} ≤ ENNReal.ofReal ε := by
  classical
  have : Countable (rationalTimesUpTo T) := (countable_rationalTimesUpTo T).to_subtype
  let G : Finset (rationalTimesUpTo T) → Set Ω := fun F =>
    {ω | ∃ r ∈ F.image Subtype.val, Z r ω ≤ ε}
  have hdir : Directed (· ⊆ ·) G := by
    intro F₁ F₂
    refine ⟨F₁ ∪ F₂, ?_, ?_⟩
    · intro ω hω
      rcases hω with ⟨r, hr, hle⟩
      rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
      refine ⟨a.1, ?_, hle⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_union_left _ ha, rfl⟩
    · intro ω hω
      rcases hω with ⟨r, hr, hle⟩
      rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
      refine ⟨a.1, ?_, hle⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_union_right _ ha, rfl⟩
  have hunion : (⋃ F : Finset (rationalTimesUpTo T), G F) =
      {ω | ∃ r ∈ rationalTimesUpTo T, Z r ω ≤ ε} := by
    ext ω
    simp only [Set.mem_iUnion, G, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨F, hF⟩
      rcases hF with ⟨r, hr, hle⟩
      rcases Finset.mem_image.mp hr with ⟨a, _, rfl⟩
      exact ⟨a.1, a.2, hle⟩
    · rintro ⟨r, hr, hle⟩
      let a : rationalTimesUpTo T := ⟨r, hr⟩
      refine ⟨({a} : Finset (rationalTimesUpTo T)), ?_⟩
      exact ⟨r, Finset.mem_image.mpr ⟨a, Finset.mem_singleton_self a, rfl⟩, hle⟩
  calc
    Q {ω | ∃ r ∈ rationalTimesUpTo T, Z r ω < ε}
        ≤ Q {ω | ∃ r ∈ rationalTimesUpTo T, Z r ω ≤ ε} := by
          refine measure_mono ?_
          rintro ω ⟨r, hr, hlt⟩
          exact ⟨r, hr, le_of_lt hlt⟩
    _ = Q (⋃ F : Finset (rationalTimesUpTo T), G F) := by rw [hunion]
    _ = ⨆ F : Finset (rationalTimesUpTo T), Q (G F) := Directed.measure_iUnion hdir
    _ ≤ ENNReal.ofReal ε := by
          refine iSup_le fun F => ?_
          exact measure_exists_le_finset_le hZ (F.image Subtype.val)

/-- A right-continuous path that takes a value below `ε` at some time `s ≤ T` takes such a value
at a time in `rationalTimesUpTo T`. -/
private lemma exists_mem_rationalTimesUpTo_lt {f : ℝ≥0 → ℝ} (hrc : IsRightContinuous f)
    (T : ℝ≥0) {ε : ℝ} {s : ℝ≥0} (hs : s ≤ T) (hlt : f s < ε) :
    ∃ r ∈ rationalTimesUpTo T, f r < ε := by
  rcases eq_or_lt_of_le hs with hEq | hltT
  · refine ⟨T, Set.mem_union_right _ (Set.mem_singleton T), ?_⟩
    rwa [← hEq]
  · have hTs : (s : ℝ) < (T : ℝ) := by exact_mod_cast hltT
    have hcont : Tendsto f (𝓝[>] s) (𝓝 (f s)) := hrc s
    have hev : ∀ᶠ r in 𝓝[>] s, f r < ε :=
      hcont.eventually (Iio_mem_nhds hlt)
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
    rcases hev with ⟨δ, hδpos, hδsub⟩
    let δ' : ℝ := min δ ((T : ℝ) - (s : ℝ))
    have hδ'pos : 0 < δ' := lt_min hδpos (sub_pos.mpr hTs)
    obtain ⟨q, hq_low, hq_high⟩ := exists_rat_btwn (show (s : ℝ) < (s : ℝ) + δ' by linarith)
    have hq_nonneg : 0 ≤ (q : ℝ) :=
      le_of_lt (lt_of_le_of_lt s.coe_nonneg hq_low)
    have hq_leT : (q : ℝ) ≤ (T : ℝ) := by
      have : δ' ≤ (T : ℝ) - (s : ℝ) := min_le_right _ _
      linarith
    let r : ℝ≥0 := Real.toNNReal (q : ℝ)
    have hr_coe : (r : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq_nonneg
    refine ⟨r, ?_, ?_⟩
    · refine Set.mem_union_left _ ?_
      exact ⟨q, ⟨hq_nonneg, hq_leT⟩, rfl⟩
    · have hgt : s < r := by
        rw [← NNReal.coe_lt_coe]
        rw [hr_coe]
        exact hq_low
      have hdist : dist r s < δ := by
        rw [NNReal.dist_eq]
        have hsr : (s : ℝ) ≤ (r : ℝ) := by
          rw [hr_coe]
          exact le_of_lt hq_low
        have hnonneg : 0 ≤ (r : ℝ) - (s : ℝ) := sub_nonneg.mpr hsr
        rw [abs_of_nonneg hnonneg, hr_coe]
        have h1 : (q : ℝ) - (s : ℝ) < δ' := by linarith
        exact lt_of_lt_of_le h1 (min_le_left _ _)
      exact hδsub ⟨by rw [Metric.mem_ball]; exact hdist, hgt⟩

/-- For `Q`-almost every path that is right-continuous, the event that some time `s ≤ T` has
`Z s < ε` has `Q`-measure at most `ε`. -/
private lemma measure_exists_lt_le_of_ae_isRightContinuous [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalDensity 𝓕 P Q Z)
    (hrc : ∀ᵐ ω ∂Q, IsRightContinuous fun t ↦ Z t ω)
    (T : ℝ≥0) {ε : ℝ} :
    Q {ω | ∃ s ∈ Set.Iic T, Z s ω < ε} ≤ ENNReal.ofReal ε := by
  classical
  let N : Set Ω := {ω | ¬ IsRightContinuous fun t ↦ Z t ω}
  have hN : Q N = 0 := by
    simpa [N] using (ae_iff.mp hrc)
  have hsub : {ω | ∃ s ∈ Set.Iic T, Z s ω < ε} ⊆
      {ω | ∃ r ∈ rationalTimesUpTo T, Z r ω < ε} ∪ N := by
    intro ω hω
    by_cases hNω : ω ∈ N
    · exact Or.inr hNω
    · left
      have hrcω : IsRightContinuous fun t ↦ Z t ω := by
        simpa [N] using hNω
      rcases hω with ⟨s, hs, hlt⟩
      exact exists_mem_rationalTimesUpTo_lt hrcω T hs hlt
  calc
    Q {ω | ∃ s ∈ Set.Iic T, Z s ω < ε}
        ≤ Q ({ω | ∃ r ∈ rationalTimesUpTo T, Z r ω < ε} ∪ N) := measure_mono hsub
    _ ≤ Q {ω | ∃ r ∈ rationalTimesUpTo T, Z r ω < ε} + Q N := measure_union_le _ _
    _ = Q {ω | ∃ r ∈ rationalTimesUpTo T, Z r ω < ε} := by rw [hN, add_zero]
    _ ≤ ENNReal.ofReal ε := measure_exists_lt_rationalTimesUpTo_le hZ T

/-- For `Q`-almost every right-continuous path, there is a uniform positive lower bound on `[0, T]`
for every natural `T`. -/
private lemma ae_exists_pos_forall_le_nat [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalDensity 𝓕 P Q Z)
    (hrc : ∀ᵐ ω ∂Q, IsRightContinuous fun t ↦ Z t ω) :
    ∀ᵐ ω ∂Q, ∀ T : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ≥0, s ≤ (T : ℝ≥0) → δ ≤ Z s ω := by
  classical
  let E : ℕ → ℕ → Set Ω := fun T n =>
    {ω | ∃ s ∈ Set.Iic (T : ℝ≥0), Z s ω < (1 / (n + 1 : ℝ))}
  have hE : ∀ T n : ℕ, Q (E T n) ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := fun T n =>
    measure_exists_lt_le_of_ae_isRightContinuous hZ hrc (T : ℝ≥0)
  let BT : ℕ → Set Ω := fun T => ⋂ n : ℕ, E T n
  have hBT : ∀ T : ℕ, Q (BT T) = 0 := by
    intro T
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add ?_
    intro η hη _
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (by exact_mod_cast hη : (0 : ℝ) < (η : ℝ))
    calc
      Q (BT T) ≤ Q (E T n) := measure_mono (Set.iInter_subset _ n)
      _ ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := hE T n
      _ ≤ (η : ℝ≥0∞) := by
            simpa using ENNReal.ofReal_le_ofReal hn.le
      _ = 0 + (η : ℝ≥0∞) := by simp
  let B : Set Ω := ⋃ T : ℕ, BT T
  have hB : Q B = 0 := measure_iUnion_null hBT
  have hcompl : ∀ᵐ ω ∂Q, ω ∉ B := by
    rw [ae_iff]
    convert hB using 2
    ext ω
    simp
  filter_upwards [hcompl] with ω hωB T
  have hnot : ∃ n : ℕ, ω ∉ E T n := by
    by_contra hcon
    have hcon' : ∀ n : ℕ, ω ∈ E T n := by
      intro n
      by_contra hn
      exact hcon ⟨n, hn⟩
    exact hωB (Set.mem_iUnion.mpr ⟨T, Set.mem_iInter.mpr hcon'⟩)
  obtain ⟨n, hn⟩ := hnot
  simp only [E, Set.mem_ofPred_eq] at hn
  refine ⟨1 / (n + 1 : ℝ), by positivity, ?_⟩
  intro s hs
  exact le_of_not_gt fun hlt => hn ⟨s, hs, hlt⟩

/-- For `Q`-almost every right-continuous path, there is a uniform positive lower bound on
`[0, T]` for every real `T`. -/
private lemma ae_exists_pos_forall_le [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalDensity 𝓕 P Q Z)
    (hrc : ∀ᵐ ω ∂Q, IsRightContinuous fun t ↦ Z t ω) :
    ∀ᵐ ω ∂Q, ∀ T : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ≥0, s ≤ T → δ ≤ Z s ω := by
  filter_upwards [ae_exists_pos_forall_le_nat hZ hrc] with ω hω T
  obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
  have hTN : T ≤ (N : ℝ≥0) := by exact_mod_cast hN
  obtain ⟨δ, hδpos, hδle⟩ := hω N
  exact ⟨δ, hδpos, fun s hs => hδle s (le_trans hs hTN)⟩

/-- For `Q`-almost every right-continuous path, every lower level set of the running infimum
is strictly positive. -/
private lemma ae_forall_iInf_pos [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalDensity 𝓕 P Q Z)
    (hrc : ∀ᵐ ω ∂Q, IsRightContinuous fun t ↦ Z t ω) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < ⨅ s : Set.Iic t, Z s ω := by
  filter_upwards [ae_exists_pos_forall_le hZ hrc] with ω hω t
  obtain ⟨δ, hδpos, hδle⟩ := hω t
  have hle : δ ≤ ⨅ s : Set.Iic t, Z s ω := by
    refine le_ciInf ?_
    intro s
    exact hδle s s.2
  exact lt_of_lt_of_le hδpos hle

end DensityPositivity

section DensityPositivityMain

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Lemma 19.18 (vi): if `𝓕` is complete for `P` and the paths of `Z` are
right-continuous almost surely for `P`, then for `Q`-almost every `ω` and every `T : ℝ≥0`, there
is `δ > 0` such that `δ ≤ Z s ω` for all `s ≤ T`. -/
theorem ae_exists_pos_forall_le_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P)
    (hZ : IsLocalDensity 𝓕 P Q Z) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) :
    ∀ᵐ ω ∂Q, ∀ T : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ≥0, s ≤ T → δ ≤ Z s ω := by
  have hN : P {ω | ¬ IsRightContinuous fun t ↦ Z t ω} = 0 := ae_iff.mp hrc
  have hNmeas : MeasurableSet[𝓕 0] {ω | ¬ IsRightContinuous fun t ↦ Z t ω} :=
    h𝓕.measurableSet_of_null 0 _ hN
  have hNQ : Q {ω | ¬ IsRightContinuous fun t ↦ Z t ω} = 0 :=
    hZ.absolutelyContinuous_on hNmeas hN
  exact ae_exists_pos_forall_le hZ (ae_iff.mpr hNQ)

/-- [kallenberg2021], Lemma 19.18 (vi), with no condition on the filtration: the paths of `Z`
are right-continuous for every `ω`. -/
theorem ae_exists_pos_forall_le_of_isLocalDensity_of_isRightContinuous
    (hZ : IsLocalDensity 𝓕 P Q Z) (hrc : ∀ ω, IsRightContinuous fun t ↦ Z t ω) :
    ∀ᵐ ω ∂Q, ∀ T : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ≥0, s ≤ T → δ ≤ Z s ω :=
  ae_exists_pos_forall_le hZ (Filter.Eventually.of_forall hrc)

/-- [kallenberg2021], Lemma 19.18 (vi), for a filtration complete for `P`: if the paths of `Z` are
right-continuous, almost surely for `P`, then almost surely for `Q`, `inf_{s ≤ t} Z_s > 0` for all
`t` together. -/
theorem ae_forall_iInf_pos_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P)
    (hZ : IsLocalDensity 𝓕 P Q Z) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < ⨅ s : Set.Iic t, Z s ω := by
  have hN : P {ω | ¬ IsRightContinuous fun t ↦ Z t ω} = 0 := ae_iff.mp hrc
  have hNmeas : MeasurableSet[𝓕 0] {ω | ¬ IsRightContinuous fun t ↦ Z t ω} :=
    h𝓕.measurableSet_of_null 0 _ hN
  have hNQ : Q {ω | ¬ IsRightContinuous fun t ↦ Z t ω} = 0 :=
    hZ.absolutelyContinuous_on hNmeas hN
  exact ae_forall_iInf_pos hZ (ae_iff.mpr hNQ)

/-- [kallenberg2021], Lemma 19.18 (vi), with no condition on the filtration: the paths of `Z` are
right-continuous for every `ω`. -/
theorem ae_forall_iInf_pos_of_isLocalDensity_of_isRightContinuous
    (hZ : IsLocalDensity 𝓕 P Q Z) (hrc : ∀ ω, IsRightContinuous fun t ↦ Z t ω) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < ⨅ s : Set.Iic t, Z s ω :=
  ae_forall_iInf_pos hZ (Filter.Eventually.of_forall hrc)

end DensityPositivityMain

end Kallenberg.Internal.BrownianCalculus
