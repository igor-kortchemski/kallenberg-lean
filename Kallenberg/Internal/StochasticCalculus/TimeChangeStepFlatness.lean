/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.TimeChangeCrossing

/-! # Time changes of elementary step processes and flatness

Time changes of elementary step processes and flatness of path variation and covariation on
time-change intervals.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0

namespace Kallenberg.Internal.StochasticCalculus

/-! ### Time change of elementary step processes -/

section ElementaryStepTimeChange

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {τ : ℝ≥0 → Ω → ℝ≥0}

omit [𝓕.IsRightContinuous] in
/-- At the crossing time of a level, a stopped process is obtained by stopping its time-changed
process at the crossing time. -/
private lemma stoppedProcess_const_timeChange {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hτ : IsFiniteTimeChange 𝓕 τ)
    (hXflat : ∀ s u, (∀ r < s, τ r ω ≤ u) → u ≤ τ s ω → X u ω = X (τ s ω) ω)
    (s : ℝ≥0) (c : WithTop ℝ≥0) :
    stoppedProcess X (fun _ ↦ c) (τ s ω) ω =
      stoppedProcess (fun s ω ↦ X (τ s ω) ω) (timeChangeCrossing τ c) s ω := by
  simp only [stoppedProcess]
  set u1 : ℝ≥0 := (min (τ s ω : WithTop ℝ≥0) c).untopA
  set u2 : ℝ≥0 := (min (s : WithTop ℝ≥0) (timeChangeCrossing τ c ω)).untopA
  by_cases hs : (s : WithTop ℝ≥0) < timeChangeCrossing τ c ω
  · have hu2 : u2 = s := by
      dsimp only [u2]
      rw [min_eq_left hs.le]
      rfl
    have hle : (τ s ω : WithTop ℝ≥0) ≤ c := le_of_lt_timeChangeCrossing hs
    have hu1 : u1 = τ s ω := by
      dsimp only [u1]
      rw [min_eq_left hle]
      rfl
    rw [hu1, hu2]
  · push Not at hs
    have hc_ne : c ≠ ⊤ := by
      intro htop
      rw [htop, timeChangeCrossing_top] at hs
      exact WithTop.not_top_le_coe s hs
    obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ≥0, (c0 : WithTop ℝ≥0) = c :=
      ⟨c.untopA, by rw [WithTop.untopA_eq_untop hc_ne, WithTop.coe_untop]⟩
    have hne : timeChangeCrossing τ c ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hs
    let r : ℝ≥0 := (timeChangeCrossing τ c ω).untopA
    have hrcoe : (r : WithTop ℝ≥0) = timeChangeCrossing τ c ω := by
      dsimp only [r]
      rw [WithTop.untopA_eq_untop hne]
      exact WithTop.coe_untop _ hne
    have hr_le_s : r ≤ s := WithTop.coe_le_coe.1 (hrcoe ▸ hs)
    have hge_cast : c ≤ (τ r ω : WithTop ℝ≥0) := le_timeChange_at_crossing hτ hne
    have hge_r : c0 ≤ τ r ω := by
      rw [← hc0] at hge_cast
      exact WithTop.coe_le_coe.1 hge_cast
    have hbelow : ∀ q < r, τ q ω ≤ c0 := by
      intro q hq
      have hqσ : (q : WithTop ℝ≥0) < timeChangeCrossing τ c ω := by
        rw [← hrcoe]
        exact WithTop.coe_lt_coe.2 hq
      have h := le_of_lt_timeChangeCrossing hqσ
      rw [← hc0] at h
      exact WithTop.coe_le_coe.1 h
    have hXflat_r : X c0 ω = X (τ r ω) ω := hXflat r c0 hbelow hge_r
    have hu2 : u2 = r := by
      dsimp only [u2]
      have hmin : min (s : WithTop ℝ≥0) (timeChangeCrossing τ c ω) = timeChangeCrossing τ c ω :=
        min_eq_right hs
      rw [hmin, ← hrcoe]
      rfl
    have hu1 : u1 = c0 := by
      dsimp only [u1]
      have hle_min : (c0 : WithTop ℝ≥0) ≤ (τ s ω : WithTop ℝ≥0) :=
        WithTop.coe_le_coe.2 (hge_r.trans (hτ.mono ω hr_le_s))
      rw [← hc0, min_eq_right hle_min]
      rfl
    rw [hu1, hu2]
    exact hXflat_r

/-- Replacing the deterministic time of a step by its crossing time preserves measurability of the
coefficients for the time-changed filtration. -/
lemma ambientSpace_timeChange_le
    (hτ : IsFiniteTimeChange 𝓕 τ) {W : StepProcess 𝓕} (hW : W.IsElementary)
    (j : Fin (W.length + 1)) :
    (W.isStoppingTime j).ambientSpace ≤
      (isStoppingTime_timeChangeCrossing hτ (hW.exists_time_eq j).choose).ambientSpace := by
  let c : WithTop ℝ≥0 := (hW.exists_time_eq j).choose
  have hc : ∀ ω, W.time j ω = c := (hW.exists_time_eq j).choose_spec
  have hτσ : IsStoppingTime hτ.filtration (timeChangeCrossing τ c) :=
    isStoppingTime_timeChangeCrossing hτ c
  intro A hA
  have hA1 : MeasurableSet[m] A := hA.1
  refine ⟨hA1, fun s ↦ ?_⟩
  change MeasurableSet[hτ.filtration s] (A ∩ {ω | timeChangeCrossing τ c ω ≤ (s : WithTop ℝ≥0)})
  rw [mem_filtration_iff hτ]
  refine ⟨?_, fun t ↦ ?_⟩
  · exact hA1.inter (((mem_filtration_iff hτ).1 (hτσ s)).1)
  · by_cases hc_top : c = ⊤
    · rw [hc_top]
      have hempty : {ω | timeChangeCrossing τ (⊤ : WithTop ℝ≥0) ω ≤ (s : WithTop ℝ≥0)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [timeChangeCrossing_top]
        exact WithTop.not_top_le_coe s
      rw [hempty, Set.inter_empty, Set.empty_inter]
      exact @MeasurableSet.empty Ω (𝓕 t)
    · obtain ⟨c₀, hc0⟩ : ∃ c₀ : ℝ≥0, (c₀ : WithTop ℝ≥0) = c :=
        ⟨c.untopA, by rw [WithTop.untopA_eq_untop hc_top, WithTop.coe_untop]⟩
      rw [← hc0]
      by_cases hct : c₀ ≤ t
      · have hA_mem : MeasurableSet[𝓕 t] A := by
          have h := hA.2 t
          have huniv : {ω | W.time j ω ≤ (t : WithTop ℝ≥0)} = Set.univ := by
            ext ω
            change W.time j ω ≤ (t : WithTop ℝ≥0) ↔ True
            rw [iff_true, hc ω, ← hc0]
            exact WithTop.coe_le_coe.2 hct
          rw [huniv] at h
          simpa using h
        have hmem : MeasurableSet[𝓕 t]
            ({ω | timeChangeCrossing τ (c₀ : WithTop ℝ≥0) ω ≤ (s : WithTop ℝ≥0)} ∩
              {ω | τ s ω ≤ t}) := by
          have hσs : MeasurableSet[hτ.filtration s]
              {ω | timeChangeCrossing τ (c₀ : WithTop ℝ≥0) ω ≤ (s : WithTop ℝ≥0)} := by
            rw [hc0]
            exact hτσ s
          exact ((mem_filtration_iff hτ).1 hσs).2 t
        rw [Set.inter_assoc]
        exact hA_mem.inter hmem
      · have hempty : ({ω | timeChangeCrossing τ (c₀ : WithTop ℝ≥0) ω ≤ (s : WithTop ℝ≥0)} ∩
            {ω | τ s ω ≤ t}) = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hσs, hτs⟩
          have hge : (c₀ : WithTop ℝ≥0) ≤ (τ s ω : WithTop ℝ≥0) :=
            timeChangeCrossing_le_imp_le hτ hσs
          exact hct ((WithTop.coe_le_coe.1 hge).trans hτs)
        rw [Set.inter_assoc, hempty, Set.inter_empty]
        exact @MeasurableSet.empty Ω (𝓕 t)

/-- The elementary step process obtained from an elementary process `W` for `𝓕` by changing time:
its jump times are the crossing times of its deterministic jump times. -/
noncomputable def timeChangeStepProcess
    (hτ : IsFiniteTimeChange 𝓕 τ) (W : StepProcess 𝓕) (hW : W.IsElementary) :
    StepProcess hτ.filtration :=
  let c : Fin (W.length + 1) → WithTop ℝ≥0 := fun k ↦ (hW.exists_time_eq k).choose
  have hc : ∀ k ω, W.time k ω = c k := fun k ω ↦ (hW.exists_time_eq k).choose_spec ω
  { length := W.length
    time := fun k ↦ timeChangeCrossing τ (c k)
    coeff := W.coeff
    isStoppingTime := fun k ↦ isStoppingTime_timeChangeCrossing hτ (c k)
    mono := fun ω k k' hkk' ↦ timeChangeCrossing_mono (by
      have h := W.mono ω hkk'
      simpa only [hc k ω, hc k' ω] using h) ω
    measurable_coeff := fun k ↦
      (W.measurable_coeff k).mono (ambientSpace_timeChange_le hτ hW k.castSucc) le_rfl }

/-- The elementary integral of an elementary step process commutes with a finite time change. -/
lemma stepProcess_integral_comp_timeChange {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hτ : IsFiniteTimeChange 𝓕 τ)
    (hXflat : ∀ s u, (∀ r < s, τ r ω ≤ u) → u ≤ τ s ω → X u ω = X (τ s ω) ω)
    (W : StepProcess 𝓕) (hW : W.IsElementary) (s : ℝ≥0) :
    W.integral X (τ s ω) ω =
      (timeChangeStepProcess hτ W hW).integral (fun s ω ↦ X (τ s ω) ω) s ω := by
  simp only [StepProcess.integral]
  dsimp only [timeChangeStepProcess]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc1 : W.time k.succ = fun _ ↦ (hW.exists_time_eq k.succ).choose :=
    funext (hW.exists_time_eq k.succ).choose_spec
  have hc2 : W.time k.castSucc = fun _ ↦ (hW.exists_time_eq k.castSucc).choose :=
    funext (hW.exists_time_eq k.castSucc).choose_spec
  conv_lhs => rw [hc1, hc2]
  rw [stoppedProcess_const_timeChange (X := X) (ω := ω) hτ hXflat s (hW.exists_time_eq k.succ).choose,
    stoppedProcess_const_timeChange (X := X) (ω := ω) hτ hXflat s (hW.exists_time_eq k.castSucc).choose]

/-- Away from the finitely many crossing times of its jump times, the time-changed elementary step
process has the same value as the original process composed with the time change. -/
private lemma stepProcess_toProcess_comp_timeChange_of_ne {ω : Ω}
    (hτ : IsFiniteTimeChange 𝓕 τ) (W : StepProcess 𝓕) (hW : W.IsElementary)
    (s : ℝ≥0) (hs : ∀ j : Fin (W.length + 1),
      (s : WithTop ℝ≥0) ≠ timeChangeCrossing τ (hW.exists_time_eq j).choose ω) :
    W.toProcess (τ s ω) ω = (timeChangeStepProcess hτ W hW).toProcess s ω := by
  simp only [StepProcess.toProcess]
  dsimp only [timeChangeStepProcess]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : ∀ j, W.time j ω = (hW.exists_time_eq j).choose := fun j ↦ (hW.exists_time_eq j).choose_spec ω
  have hcond : (W.time k.castSucc ω < (τ s ω : WithTop ℝ≥0) ∧
      (τ s ω : WithTop ℝ≥0) ≤ W.time k.succ ω) ↔
      (timeChangeCrossing τ (hW.exists_time_eq k.castSucc).choose ω < (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) ≤ timeChangeCrossing τ (hW.exists_time_eq k.succ).choose ω) := by
    rw [hc k.castSucc, hc k.succ]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(lt_timeChangeCrossing_iff_of_ne (hmono := hτ.mono) (s := s) (hs k.castSucc)).1 h1,
        ((le_timeChange_iff_lt_timeChangeCrossing_of_ne (hmono := hτ.mono) (s := s) (hs k.succ)).1 h2).le⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(lt_timeChangeCrossing_iff_of_ne (hmono := hτ.mono) (s := s) (hs k.castSucc)).2 h1,
        (le_timeChange_iff_lt_timeChangeCrossing_of_ne (hmono := hτ.mono) (s := s) (hs k.succ)).2
          (lt_of_le_of_ne h2 (hs k.succ))⟩
  have hmem : ω ∈ {ω₁ : Ω | W.time k.castSucc ω₁ < (τ s ω : WithTop ℝ≥0) ∧
      (τ s ω : WithTop ℝ≥0) ≤ W.time k.succ ω₁} ↔
      ω ∈ {ω₁ : Ω | timeChangeCrossing τ (hW.exists_time_eq k.castSucc).choose ω₁ < (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) ≤ timeChangeCrossing τ (hW.exists_time_eq k.succ).choose ω₁} := by
    simpa only [Set.mem_ofPred_eq] using hcond
  by_cases h : ω ∈ {ω₁ : Ω | W.time k.castSucc ω₁ < (τ s ω : WithTop ℝ≥0) ∧
      (τ s ω : WithTop ℝ≥0) ≤ W.time k.succ ω₁}
  · rw [Set.indicator_of_mem h (W.coeff k), Set.indicator_of_mem (hmem.mp h) (W.coeff k)]
  · rw [Set.indicator_of_notMem h (W.coeff k),
      Set.indicator_of_notMem (fun h' ↦ h (hmem.mpr h')) (W.coeff k)]

/-- The finite set of crossing times (in `ℝ≥0`) of the deterministic jump times of an elementary
step process. -/
noncomputable def crossingFinset (τ : ℝ≥0 → Ω → ℝ≥0) (W : StepProcess 𝓕)
    (hW : W.IsElementary) (ω : Ω) : Finset ℝ≥0 :=
  Finset.univ.image fun j : Fin (W.length + 1) ↦
    (timeChangeCrossing τ (hW.exists_time_eq j).choose ω).untopA

/-- Away from the crossing times of the jump times of an elementary step process, the time-changed
step process agrees with the original process composed with the time change. -/
lemma stepProcess_toProcess_comp_timeChange_of_not_mem (hτ : IsFiniteTimeChange 𝓕 τ)
    (W : StepProcess 𝓕) (hW : W.IsElementary) (ω : Ω) {s : ℝ≥0}
    (hs : s ∉ crossingFinset τ W hW ω) :
    W.toProcess (τ s ω) ω = (timeChangeStepProcess hτ W hW).toProcess s ω := by
  apply stepProcess_toProcess_comp_timeChange_of_ne hτ W hW s
  intro j
  have hnot : s ≠ (timeChangeCrossing τ (hW.exists_time_eq j).choose ω).untopA := by
    intro heq
    exact hs (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
  intro hcon
  apply hnot
  have h3 := congrArg (fun x : WithTop ℝ≥0 ↦ x.untopA) hcon
  rwa [show ((s : WithTop ℝ≥0).untopA) = s from rfl] at h3

end ElementaryStepTimeChange

/-! ### Flatness of path variation and covariation on time-change intervals -/

section Flatness

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {τ : ℝ≥0 → Ω → ℝ≥0}

/-- Flatness on the intervals of a time change is preserved under indistinguishability. -/
private lemma isTimeChangeFlat_congr {Z Z' : ℝ≥0 → Ω → ℝ} (hZZ' : Indistinguishable P Z Z')
    (hZ : IsTimeChangeFlat P τ Z) : IsTimeChangeFlat P τ Z' := by
  filter_upwards [hZ, hZZ'] with ω hω hZZω s u h1 h2
  rw [← hZZω u, ← hZZω (τ s ω)]
  exact hω s u h1 h2

/-- If a path is constant on `[u, hi]`, its total variation at times `u` and `hi` is the same. -/
lemma pathVariation_eq_of_const_on_Icc {x : ℝ≥0 → ℝ} {u hi : ℝ≥0} (huh : u ≤ hi)
    (hconst : ∀ v ∈ Set.Icc u hi, x v = x hi) :
    pathVariation x u = pathVariation x hi := by
  have hadd := eVariationOn.Icc_add_Icc x (s := Set.univ) (a := 0) (b := u) (c := hi)
    zero_le huh (Set.mem_univ u)
  simp only [Set.univ_inter] at hadd
  have hzero : eVariationOn x (Set.Icc u hi) = 0 := by
    refine eVariationOn.constant_on ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hconst a ha).trans (hconst b hb).symm
  unfold pathVariation
  rw [← hadd, hzero, add_zero]

/-- If a process is flat on the intervals of a time change, so is its path variation. -/
private lemma isTimeChangeFlat_pathVariation {A : ℝ≥0 → Ω → ℝ} (hA : IsTimeChangeFlat P τ A) :
    IsTimeChangeFlat P τ (fun t ω ↦ pathVariation (fun s ↦ A s ω) t) := by
  filter_upwards [hA] with ω hω s u hleft hu
  refine pathVariation_eq_of_const_on_Icc hu fun v hv ↦ ?_
  exact hω s v (fun r hr ↦ (hleft r hr).trans hv.1) hv.2

/-- On `Set.Iic t0 × Ω`, the exit set `{t | c ≤ t ∧ X t ≠ X c}` of a continuous strongly adapted
process `X` is measurable. -/
private lemma measurableSet_timeChangeExit {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hXcont : ∀ ω, Continuous fun t ↦ X t ω) (c t0 : ℝ≥0) :
    MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t0)]
      {p : Set.Iic t0 × Ω | c ≤ (p.1 : ℝ≥0) ∧ X p.1 p.2 ≠ X c p.2} := by
  have hXprog : IsProgressive 𝓕 X := (hX.isStronglyProgressive_of_continuous hXcont).isProgressive
  have hX1 : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t0)]
      (fun p : Set.Iic t0 × Ω ↦ X p.1 p.2) := hXprog t0
  by_cases hct : c ≤ t0
  · have hXc : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t0)]
        (fun p : Set.Iic t0 × Ω ↦ X c p.2) :=
      ((hX c).measurable.mono (𝓕.mono hct) le_rfl).comp measurable_snd
    have hA1 : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t0)]
        {p : Set.Iic t0 × Ω | c ≤ (p.1 : ℝ≥0)} :=
      measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
    have hA2 : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t0)]
        {p : Set.Iic t0 × Ω | X p.1 p.2 ≠ X c p.2} :=
      (measurableSet_eq_fun hX1 hXc).compl
    exact hA1.inter hA2
  · have hctlt : t0 < c := not_le.1 hct
    have hSempty : {p : Set.Iic t0 × Ω | c ≤ (p.1 : ℝ≥0) ∧ X p.1 p.2 ≠ X c p.2} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact (not_le.mpr (lt_of_le_of_lt p.1.2 hctlt)) h.1
    rw [hSempty]
    exact @MeasurableSet.empty _ (Subtype.instMeasurableSpace.prod (𝓕 t0))

/-- The indicator of the exit set `{t | c ≤ t ∧ X t ≠ X c}` of a continuous strongly adapted process
is progressive. -/
private lemma isProgressive_debut_indicator {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hXcont : ∀ ω, Continuous fun t ↦ X t ω) (c : ℝ≥0) :
    IsProgressive 𝓕 fun t ω ↦
      ({p : ℝ≥0 × Ω | c ≤ p.1 ∧ X p.1 p.2 ≠ X c p.2}.indicator (fun _ ↦ (1 : ℝ)) (t, ω)) := by
  intro t0
  have hS := measurableSet_timeChangeExit hX hXcont c t0
  have hmeas : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t0)]
      (fun p : Set.Iic t0 × Ω ↦
        if c ≤ (p.1 : ℝ≥0) ∧ X p.1 p.2 ≠ X c p.2 then (1 : ℝ) else 0) :=
    Measurable.ite hS measurable_const measurable_const
  convert hmeas using 1
  ext p
  by_cases hp : c ≤ (p.1 : ℝ≥0) ∧ X p.1 p.2 ≠ X c p.2 <;> simp [Set.indicator, hp]

/-- At a fixed level `c`, the covariation of a continuous local martingale is almost surely constant
between `c` and the first exit time of the martingale from `M c`. -/
private lemma ae_covariation_flat_at_crossing [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hQ : IsCovariation 𝓕 P M M Q)
    (hMcont : ∀ ω, Continuous fun t ↦ M t ω) (c : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, c ≤ t →
      (t : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | c ≤ p.1 ∧ M p.1 p.2 ≠ M c p.2} ω →
        Q t ω = Q c ω := by
  let S : Set (ℝ≥0 × Ω) := {p | c ≤ p.1 ∧ M p.1 p.2 ≠ M c p.2}
  let T : Ω → WithTop ℝ≥0 := debut S
  have hprog : IsProgressive 𝓕 fun t ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (t, ω) :=
    isProgressive_debut_indicator hM.stronglyAdapted hMcont c
  have hT : IsStoppingTime 𝓕 T := isStoppingTime_debut h𝓕 hprog
  have hcT : ∀ ω, (c : WithTop ℝ≥0) ≤ T ω := by
    intro ω
    refine le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    exact WithTop.coe_le_coe.2 ht.1
  have hMc : ∀ ω, ∀ t : ℝ≥0, c ≤ t → (t : WithTop ℝ≥0) ≤ T ω → M t ω = M c ω := by
    intro ω t hct htT
    by_cases hlt : (t : WithTop ℝ≥0) < T ω
    · by_contra hne
      have hmem : (t, ω) ∈ S := ⟨hct, hne⟩
      have hle : T ω ≤ (t : WithTop ℝ≥0) := by
        change sInf _ ≤ _
        exact sInf_le (Set.mem_image_of_mem _ hmem)
      exact not_lt_of_ge hle hlt
    · have htTeq : (t : WithTop ℝ≥0) = T ω := le_antisymm htT (le_of_not_gt hlt)
      by_contra hne
      have hmem : (t, ω) ∈ S := ⟨hct, hne⟩
      -- `{u | M u ω ≠ M c ω}` is a neighborhood of `t`, and `c < t`.
      have hopen : IsOpen {u : ℝ≥0 | M u ω ≠ M c ω} :=
        isOpen_ne.preimage (hMcont ω)
      have hct_lt : c < t := lt_of_le_of_ne hct (fun h ↦ hne (by rw [h]))
      have hne_nhds : {u : ℝ≥0 | M u ω ≠ M c ω} ∈ 𝓝 t := hopen.mem_nhds hne
      -- Since `T` is an infimum attained at an open set, we get a smaller element of `S`.
      have hT_nmem : ∀ ω, T ω ≠ ⊤ → (T ω).untopA ∉ {t : ℝ≥0 | (t, ω) ∈ S} := by
        intro ω' hTne hmem'
        let a : ℝ≥0 := (T ω').untopA
        have hTcoe : (a : WithTop ℝ≥0) = T ω' := by
          dsimp only [a]
          rw [WithTop.untopA_eq_untop hTne]
          exact WithTop.coe_untop _ hTne
        have hca : c < a := lt_of_le_of_ne hmem'.1 (fun h ↦ hmem'.2 (by rw [h]))
        have hU : Set.Ioi c ∩ {u : ℝ≥0 | M u ω' ≠ M c ω'} ∈ 𝓝 a :=
          Filter.inter_mem (Ioi_mem_nhds hca)
            ((isOpen_ne.preimage (hMcont ω')).mem_nhds hmem'.2)
        have hU_lt : Set.Ioi c ∩ {u : ℝ≥0 | M u ω' ≠ M c ω'} ∈ 𝓝[<] a :=
          mem_inf_of_left hU
        have hneBot : (𝓝[<] a).NeBot :=
          nhdsLT_neBot_of_exists_lt ⟨0, lt_of_le_of_lt zero_le hca⟩
        obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU_lt
        have hV_lt : V ∩ Set.Iio a ∈ 𝓝[<] a :=
          Filter.inter_mem (mem_inf_of_left hV) self_mem_nhdsWithin
        have hVne : (V ∩ Set.Iio a).Nonempty :=
          @Filter.nonempty_of_mem _ (𝓝[<] a) hneBot _ hV_lt
        obtain ⟨u, huV, hua⟩ := hVne
        have huU : u ∈ Set.Ioi c ∩ {u : ℝ≥0 | M u ω' ≠ M c ω'} := hVsub ⟨huV, hua⟩
        have huS : (u, ω') ∈ S := ⟨le_of_lt huU.1, huU.2⟩
        have hle : T ω' ≤ (u : WithTop ℝ≥0) := by
          change sInf _ ≤ _
          exact sInf_le (Set.mem_image_of_mem _ huS)
        have hlt2 : (u : WithTop ℝ≥0) < T ω' := by
          rw [← hTcoe]
          exact WithTop.coe_lt_coe.2 hua
        exact not_lt_of_ge hle hlt2
      have hTne : T ω ≠ ⊤ := by
        rw [← htTeq]
        exact WithTop.coe_ne_top
      have hun : (t : ℝ≥0) = (T ω).untopA := by
        apply WithTop.coe_injective
        rw [htTeq, WithTop.untopA_eq_untop hTne, WithTop.coe_untop]
      exact hT_nmem ω hTne (by rw [← hun]; exact ⟨hct, hne⟩)
  have hMcongr : Indistinguishable P (stoppedProcess M T) (stoppedProcess M (fun _ ↦ (c : WithTop ℝ≥0))) := by
    filter_upwards with ω t
    simp only [stoppedProcess]
    by_cases htc : t ≤ c
    · have hle1 : min (t : WithTop ℝ≥0) (T ω) = (t : WithTop ℝ≥0) :=
        min_eq_left ((WithTop.coe_le_coe.2 htc).trans (hcT ω))
      have hle2 : min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0) = (t : WithTop ℝ≥0) :=
        min_eq_left (WithTop.coe_le_coe.2 htc)
      rw [hle1, hle2]
    · push Not at htc
      have htc' : c < t := htc
      have hle2 : min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0) = (c : WithTop ℝ≥0) :=
        min_eq_right (WithTop.coe_le_coe.2 htc'.le)
      rw [hle2]
      by_cases htT : (t : WithTop ℝ≥0) ≤ T ω
      · have hle1 : min (t : WithTop ℝ≥0) (T ω) = (t : WithTop ℝ≥0) := min_eq_left htT
        rw [hle1]
        exact hMc ω t htc'.le htT
      · push Not at htT
        have hTne : T ω ≠ ⊤ := ne_top_of_lt htT
        have hle1 : min (t : WithTop ℝ≥0) (T ω) = T ω := min_eq_right htT.le
        rw [hle1]
        let r : ℝ≥0 := (T ω).untopA
        have hrT : (r : WithTop ℝ≥0) = T ω := by
          dsimp only [r]
          rw [WithTop.untopA_eq_untop hTne]
          exact WithTop.coe_untop _ hTne
        have hcr : c ≤ r := by
          rw [← WithTop.coe_le_coe, hrT]
          exact hcT ω
        have hrT' : (r : WithTop ℝ≥0) ≤ T ω := hrT.le
        have := hMc ω r hcr hrT'
        change M (T ω).untopA ω = M c ω
        exact this
  have hQ_T := (isCovariation_stoppedProcess h𝓕 hM hM hQ hT).2
  have hQ_c := (isCovariation_stoppedProcess h𝓕 hM hM hQ (isStoppingTime_const 𝓕 c)).2
  have hMcont_ae : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω := ae_of_all P hMcont
  have hMrc_ae : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω :=
    hMcont_ae.mono fun ω h ↦ h.isRightContinuous
  have hMT_clm : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M T) :=
    ⟨isLocalMartingale_stoppedProcess h𝓕 hM.toIsLocalMartingale hMrc_ae hT,
      hMcont_ae.mono fun ω h ↦ continuous_stoppedProcess h T⟩
  have hQ_c' : IsCovariation 𝓕 P (stoppedProcess M T) (stoppedProcess M T) (stoppedProcess Q (fun _ ↦ (c : WithTop ℝ≥0))) :=
    IsCovariation.congr h𝓕 hQ_c hMcongr.symm hMcongr.symm (Indistinguishable.refl P _)
  have hQind : Indistinguishable P (stoppedProcess Q T) (stoppedProcess Q (fun _ ↦ (c : WithTop ℝ≥0))) :=
    isCovariation_unique h𝓕 hMT_clm hMT_clm hQ_T hQ_c'
  filter_upwards [hQind] with ω hω t hct htT
  have h1 : stoppedProcess Q T t ω = Q t ω := by
    simp only [stoppedProcess]
    rw [min_eq_left htT]
    rfl
  have h2 : stoppedProcess Q (fun _ ↦ (c : WithTop ℝ≥0)) t ω = Q c ω := by
    simp only [stoppedProcess]
    rw [min_eq_right (WithTop.coe_le_coe.2 hct)]
    rfl
  rw [← h1, ← h2]
  exact hω t

/-- If a continuous function is constant on `[c, T_c]` for every rational `c` (where `T_c` is the
first exit time from its value at `c`), then it is constant on every interval on which `M` is
constant. -/
private lemma const_of_debut_flat_Q {M Q : ℝ≥0 → ℝ} {ω : Ω}
    (hQcont : Continuous Q)
    (hflat : ∀ q : ℚ, ∀ t : ℝ≥0, Real.toNNReal q ≤ t →
      (t : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | Real.toNNReal q ≤ p.1 ∧ M p.1 ≠ M (Real.toNNReal q)} ω →
        Q t = Q (Real.toNNReal q))
    {lo hi : ℝ≥0} (hMconst : ∀ u ∈ Set.Icc lo hi, M u = M hi) :
    ∀ u ∈ Set.Icc lo hi, Q u = Q hi := by
  have hmid : ∀ v : ℝ≥0, lo < v → v ≤ hi → Q v = Q hi := by
    intro v hlv hvhi
    obtain ⟨q, -, hqv_lo, hqv_v⟩ := (NNReal.lt_iff_exists_rat_btwn lo v).1 hlv
    let c : ℝ≥0 := Real.toNNReal q
    have hc_lo : lo < c := hqv_lo
    have hc_v : c < v := hqv_v
    have hc_hi : c < hi := lt_of_lt_of_le hc_v hvhi
    have hT : (hi : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | c ≤ p.1 ∧ M p.1 ≠ M c} ω := by
      refine le_sInf ?_
      rintro _ ⟨t, ht, rfl⟩
      by_contra hlt
      have ht_lt_hi : t < hi := WithTop.coe_lt_coe.1 (not_le.1 hlt)
      have h_t : t ∈ Set.Icc lo hi := ⟨le_trans (le_of_lt hc_lo) ht.1, le_of_lt ht_lt_hi⟩
      have h_c : c ∈ Set.Icc lo hi := ⟨le_of_lt hc_lo, le_of_lt hc_hi⟩
      exact ht.2 ((hMconst t h_t).trans (hMconst c h_c).symm)
    have hQv := hflat q v (le_of_lt hc_v) (le_trans (WithTop.coe_le_coe.2 hvhi) hT)
    have hQhi := hflat q hi (le_of_lt hc_hi) hT
    exact hQv.trans hQhi.symm
  intro u hu
  by_cases huh : u = hi
  · subst huh
    exact rfl
  · have hlt : u < hi := lt_of_le_of_ne hu.2 huh
    by_cases hlu : lo < u
    · exact hmid u hlu hu.2
    · have hulo : u = lo := le_antisymm (le_of_not_gt hlu) hu.1
      rw [hulo]
      have hlo_lt_hi : lo < hi := by
        rw [← hulo]
        exact hlt
      have h_event : ∀ᶠ v in 𝓝[>] lo, v ∈ Set.Ioc lo hi := by
        have hIoo : Set.Ioo lo hi ∈ 𝓝[>] lo := by
          have h1 : Set.Iio hi ∈ 𝓝 lo := Iio_mem_nhds hlo_lt_hi
          have h2 : Set.Ioi lo ∈ 𝓝[>] lo := self_mem_nhdsWithin
          have h3 : Set.Iio hi ∈ 𝓝[>] lo := mem_inf_of_left h1
          exact Filter.inter_mem h2 h3
        refine Filter.mem_of_superset hIoo ?_
        rintro v ⟨hv1, hv2⟩
        exact ⟨hv1, le_of_lt hv2⟩
      have hQ1 : Tendsto Q (𝓝[>] lo) (𝓝 (Q lo)) :=
        (hQcont.tendsto lo).mono_left nhdsWithin_le_nhds
      have hQ2 : Tendsto Q (𝓝[>] lo) (𝓝 (Q hi)) :=
        Filter.Tendsto.congr' (h_event.mono fun v hv => (hmid v hv.1 hv.2).symm) tendsto_const_nhds
      exact tendsto_nhds_unique hQ1 hQ2

set_option linter.style.haveILetI false in
/-- [kallenberg2021], proof of Theorem 18.24 (ii): the self-covariation of a continuous local
martingale that is flat on the intervals of `τ` is flat on those intervals. -/
lemma isTimeChangeFlat_covariation_self [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsFiniteTimeChange 𝓕 τ) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hMflat : IsTimeChangeFlat P τ M) :
    IsTimeChangeFlat P τ (covariation 𝓕 P M M) := by
  let Q : ℝ≥0 → Ω → ℝ := covariation 𝓕 P M M
  have hQ : IsCovariation 𝓕 P M M Q := (isCovariation_covariation h𝓕 hM hM).1
  obtain ⟨M', hM'ad, hM'cont, hMM'⟩ :=
    exists_continuous_indistinguishable h𝓕 hM.stronglyAdapted hM.continuous
  have hM'local : IsContinuousLocalMartingale 𝓕 P M' :=
    IsContinuousLocalMartingale.congr h𝓕 hM hMM'
  have hQ' : IsCovariation 𝓕 P M' M' Q :=
    IsCovariation.congr h𝓕 hQ hMM' hMM' (Indistinguishable.refl P Q)
  have hM'flat : IsTimeChangeFlat P τ M' := isTimeChangeFlat_congr hMM' hMflat
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ t : ℝ≥0, Real.toNNReal q ≤ t →
      (t : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | Real.toNNReal q ≤ p.1 ∧ M' p.1 p.2 ≠ M' (Real.toNNReal q) p.2} ω →
        Q t ω = Q (Real.toNNReal q) ω := by
    rw [ae_all_iff]
    intro q
    exact ae_covariation_flat_at_crossing h𝓕 hM'local hQ' hM'cont (Real.toNNReal q)
  filter_upwards [hM'flat, hrat, hQ.continuous] with ω hω hratω hQcont
  intro s u hleft hu
  let lo : ℝ≥0 := sSup ((fun r : ℝ≥0 ↦ τ r ω) '' Set.Iio s)
  let hi : ℝ≥0 := τ s ω
  have hlo_le_u : lo ≤ u := by
    by_cases hs : s = 0
    · subst hs
      have hlo_zero : lo = 0 := by
        dsimp only [lo]
        have hIio : Set.Iio (0 : ℝ≥0) = ∅ := by ext r; simp
        rw [hIio, Set.image_empty]
        simp
      rw [hlo_zero]
      exact zero_le
    · have hpos : 0 < s := pos_iff_ne_zero.mpr hs
      refine csSup_le ⟨τ 0 ω, ⟨0, hpos, rfl⟩⟩ (by rintro _ ⟨r, hr, rfl⟩; exact hleft r hr)
  have hu_le_hi : u ≤ hi := hu
  have hMconst : ∀ v ∈ Set.Icc lo hi, M' v ω = M' hi ω := by
    intro v hv
    refine hω s v (fun r hr ↦ ?_) hv.2
    by_cases hs : s = 0
    · subst hs
      exact absurd hr (not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ r))
    · have hpos : 0 < s := pos_iff_ne_zero.mpr hs
      have hbdd : BddAbove ((fun r : ℝ≥0 ↦ τ r ω) '' Set.Iio s) :=
        ⟨τ s ω, by rintro _ ⟨q, hq, rfl⟩; exact (hτ.mono ω hq.le)⟩
      have hle : (fun r : ℝ≥0 ↦ τ r ω) r ≤ lo := le_csSup hbdd ⟨r, hr, rfl⟩
      exact hle.trans hv.1
  exact const_of_debut_flat_Q hQcont (fun q t h1 h2 ↦ hratω q t h1 h2) hMconst u
    ⟨hlo_le_u, hu_le_hi⟩

/-- The variation measure of `A ∘ τ` is dominated by the time-changed variation measure of `A`, when
`A` is flat on the intervals of `τ`. -/
lemma pathMeasure_pathVariation_le_comp_timeChange {τ : ℝ≥0 → ℝ≥0} {A : ℝ≥0 → ℝ}
    (hτmono : Monotone τ) (hτrc : IsRightContinuous τ) (hAcont : Continuous A)
    (hAvar : LocallyBoundedVariationOn A Set.univ)
    (hAflat : ∀ s u, (∀ r < s, τ r ≤ u) → u ≤ τ s → A u = A (τ s)) :
    pathMeasure (pathVariation fun r ↦ A (τ r)) ≤ pathMeasure (fun s ↦ pathVariation A (τ s)) := by
  let V : ℝ≥0 → ℝ := pathVariation fun r ↦ A (τ r)
  let G : ℝ≥0 → ℝ := fun s ↦ pathVariation A (τ s)
  have hAcomp_cont : Continuous fun r ↦ A (τ r) := continuous_comp_of_flat hτmono hτrc hAcont hAflat
  have hAcomp_var : LocallyBoundedVariationOn (fun r ↦ A (τ r)) Set.univ := by
    intro s t _ _
    have hmaps : Set.MapsTo τ (Set.Icc s t) (Set.Icc 0 (τ t)) :=
      fun r hr ↦ ⟨zero_le, hτmono hr.2⟩
    have hcomp := eVariationOn.comp_le_of_monotoneOn A τ (hτmono.monotoneOn _) hmaps
    have hbdd : eVariationOn A (Set.Icc 0 (τ t)) ≠ ∞ := by
      have h := hAvar 0 (τ t) (Set.mem_univ _) (Set.mem_univ _)
      simpa only [BoundedVariationOn, Set.univ_inter] using h
    have hcomp' : eVariationOn (fun r ↦ A (τ r)) (Set.Icc s t) ≤
        eVariationOn A (Set.Icc 0 (τ t)) := by
      simpa only [Function.comp_def] using hcomp
    rw [BoundedVariationOn, Set.univ_inter]
    exact ne_top_of_le_ne_top hbdd hcomp' 
  have hVmono : Monotone V := monotone_pathVariation hAcomp_var
  have hVcont : Continuous V := continuous_pathVariation hAcomp_var hAcomp_cont
  have hAvarcont : Continuous (pathVariation A) := continuous_pathVariation hAvar hAcont
  have hGrc : IsRightContinuous G := hτrc.continuous_comp hAvarcont
  have hinc : ∀ s t, s ≤ t → |V t - V s| ≤ G t - G s := by
    intro s t hst
    have hVs : V t - V s = (eVariationOn (fun r ↦ A (τ r)) (Set.Icc s t)).toReal :=
      pathVariation_sub_eq hAcomp_var hst
    have hGs : G t - G s = (eVariationOn A (Set.Icc (τ s) (τ t))).toReal :=
      pathVariation_sub_eq hAvar (hτmono hst)
    have hnonneg : 0 ≤ V t - V s := sub_nonneg.mpr (hVmono hst)
    rw [abs_of_nonneg hnonneg, hVs, hGs]
    refine ENNReal.toReal_mono ?_ ?_
    · have h := hAvar (τ s) (τ t) (Set.mem_univ _) (Set.mem_univ _)
      simpa only [BoundedVariationOn, Set.univ_inter] using h
    · have hmaps : Set.MapsTo τ (Set.Icc s t) (Set.Icc (τ s) (τ t)) :=
        fun r hr ↦ ⟨hτmono hr.1, hτmono hr.2⟩
      exact eVariationOn.comp_le_of_monotoneOn A τ (hτmono.monotoneOn _) hmaps
  have hle_meas : pathVariationMeasure V ≤ pathMeasure G :=
    pathVariationMeasure_le_of_abs_sub_le hVcont.isRightContinuous hGrc hinc
  have hVvar : LocallyBoundedVariationOn V Set.univ :=
    locallyBoundedVariationOn_of_abs_sub_le hinc
  have hpath_eq : pathVariationMeasure V = pathMeasure V :=
    ((pathIntegral_spec hVvar hVcont.isRightContinuous).2.2.2 hVmono).1
  rw [hpath_eq] at hle_meas
  exact hle_meas

/-- Changing an integrand on a finite set of points does not change its integral with respect to an
atomless measure. -/
lemma lintegral_congr_of_eq_off_finset {μ : Measure ℝ≥0}
    (hμ : ∀ t : ℝ≥0, μ {t} = 0) {f g : ℝ≥0 → ℝ≥0∞} (F : Finset ℝ≥0)
    (hfg : ∀ t, t ∉ F → f t = g t) :
    ∫⁻ t, f t ∂μ = ∫⁻ t, g t ∂μ := by
  have hnull : ∀ G : Finset ℝ≥0, μ (G : Set ℝ≥0) = 0 := by
    intro G
    induction G using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hcoe : ((insert a s : Finset ℝ≥0) : Set ℝ≥0) = {a} ∪ (s : Set ℝ≥0) := by simp
      rw [hcoe]
      exact measure_union_null (hμ a) ih
  refine lintegral_congr_ae ?_
  change ∀ᵐ t ∂μ, f t = g t
  rw [ae_iff]
  refine measure_mono_null ?_ (hnull F)
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  by_contra hnot
  exact ht (hfg t hnot)

end Flatness

end Kallenberg.Internal.StochasticCalculus
