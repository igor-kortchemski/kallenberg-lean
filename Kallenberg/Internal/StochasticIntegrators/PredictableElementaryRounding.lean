/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.PredictableGridAllocation
public import Kallenberg.Internal.StochasticIntegrators.SemimartingaleCriterion

/-! # Rounding the times of an elementary integral to a regular grid

The times of an elementary step process, stopped at `t`, are rounded up to the grid of order `N` on
`[0, T]`. The resulting integral `roundedIntegral` is a sum over the cells of the grid, by
`roundedIntegral_eq_grid_sum`, with coefficients known at the left end points of the cells, and it
tends to the elementary integral as `N → ∞`, by `tendsto_roundedIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
  {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0} {N : ℕ}

/-- For `0 < T`, the number of the first point of the grid of order `N` on `[0, T]` which is at
least `s`, or `N` if there is none. For `T = 0` the value is `0`, by the convention on division by
zero. -/
noncomputable def ceilGridIndex (T : ℝ≥0) (N : ℕ) (s : ℝ≥0) : ℕ :=
  min N ⌈s * (N : ℝ≥0) / T⌉₊

private lemma ceilGridIndex_le (T : ℝ≥0) (N : ℕ) (s : ℝ≥0) :
    ceilGridIndex T N s ≤ N := Nat.min_le_left _ _

private lemma le_gridTime_iff_mul_div_le {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {s : ℝ≥0} {j : ℕ} :
    s * (N : ℝ≥0) / T ≤ (j : ℝ≥0) ↔ s ≤ gridTime T N j := by
  have hTne : T ≠ 0 := ne_of_gt hT
  have hNne : (N : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  simp only [gridTime]
  constructor
  · intro h
    calc
      s = (s * (N : ℝ≥0) / T) * T / N := by field_simp
      _ ≤ (j : ℝ≥0) * T / N := by gcongr
  · intro h
    calc
      s * (N : ℝ≥0) / T ≤ ((j : ℝ≥0) * T / N) * (N : ℝ≥0) / T := by gcongr
      _ = (j : ℝ≥0) := by field_simp

private lemma ceilGridIndex_le_iff_of_le {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {s : ℝ≥0} {j : ℕ} (hj : j < N) :
    ceilGridIndex T N s ≤ j ↔ s ≤ gridTime T N j := by
  have hiff := le_gridTime_iff_mul_div_le hT hN (s := s) (j := j)
  constructor
  · intro h
    have h1 : ⌈s * (N : ℝ≥0) / T⌉₊ ≤ j := by
      have hm : min N ⌈s * (N : ℝ≥0) / T⌉₊ ≤ j := h
      by_cases hle : ⌈s * (N : ℝ≥0) / T⌉₊ ≤ N
      · rwa [min_eq_right hle] at hm
      · rw [min_eq_left (le_of_not_ge hle)] at hm
        omega
    exact hiff.1 (Nat.ceil_le.1 h1)
  · intro h
    have h1 : ⌈s * (N : ℝ≥0) / T⌉₊ ≤ j := Nat.ceil_le.2 (hiff.2 h)
    exact min_le_iff.2 (Or.inr h1)

private lemma lt_ceilGridIndex_iff_of_le {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {s : ℝ≥0} {j : ℕ} (hj : j < N) :
    j < ceilGridIndex T N s ↔ gridTime T N j < s := by
  have h := ceilGridIndex_le_iff_of_le hT hN (s := s) hj
  simpa only [not_le] using (not_iff_not.2 h)

private lemma ceilGridIndex_mono (T : ℝ≥0) (N : ℕ) : Monotone (ceilGridIndex T N) := by
  intro a b hab
  simp only [ceilGridIndex]
  have hab' : a * (N : ℝ≥0) / T ≤ b * (N : ℝ≥0) / T := by gcongr
  exact min_le_min le_rfl (Nat.ceil_mono hab')

private lemma le_gridTime_ceilGridIndex {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {s : ℝ≥0} (hs : s ≤ T) :
    s ≤ gridTime T N (ceilGridIndex T N s) := by
  by_cases hlt : ceilGridIndex T N s < N
  · exact (ceilGridIndex_le_iff_of_le hT hN (s := s) hlt).1 le_rfl
  · have heq : ceilGridIndex T N s = N := le_antisymm (ceilGridIndex_le T N s) (Nat.le_of_not_gt hlt)
    rw [heq, gridTime_self T (Nat.ne_of_gt hN)]
    exact hs

private lemma gridTime_ceilGridIndex_le_add {T : ℝ≥0} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (s : ℝ≥0) :
    gridTime T N (ceilGridIndex T N s) ≤ s + T / N := by
  have hNpos : (0 : ℝ≥0) < (N : ℝ≥0) := by exact_mod_cast hN
  have hm : ((ceilGridIndex T N s : ℕ) : ℝ≥0) ≤ (⌈s * (N : ℝ≥0) / T⌉₊ : ℝ≥0) := by
    simp only [ceilGridIndex]
    exact_mod_cast Nat.min_le_right N _
  have hceil : (⌈s * (N : ℝ≥0) / T⌉₊ : ℝ≥0) < s * (N : ℝ≥0) / T + 1 := by
    have hceil_nat := Nat.ceil_lt_add_one (show (0 : ℝ≥0) ≤ s * (N : ℝ≥0) / T by positivity)
    exact_mod_cast hceil_nat
  calc
    gridTime T N (ceilGridIndex T N s) = ((ceilGridIndex T N s : ℕ) : ℝ≥0) * T / N := rfl
    _ ≤ (⌈s * (N : ℝ≥0) / T⌉₊ : ℝ≥0) * T / N := by gcongr
    _ ≤ (s * (N : ℝ≥0) / T + 1) * T / N := by gcongr
    _ = s + T / N := by field_simp

private lemma sum_gridIncrement_coord_Ico {Ω : Type*} {d : ℕ}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (T : ℝ≥0) {N i k : ℕ}
    (hik : i ≤ k) (hk : k ≤ N) (idx : Fin d) (ω : Ω) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i ≤ (j : ℕ) ∧ (j : ℕ) < k),
      (gridIncrement X T N j ω) idx =
    X (gridTime T N k) ω idx - X (gridTime T N i) ω idx := by
  have hvec := sum_gridIncrement_Ico X T hik hk ω
  have hcoord : (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i ≤ (j : ℕ) ∧ (j : ℕ) < k),
      gridIncrement X T N j ω) idx =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i ≤ (j : ℕ) ∧ (j : ℕ) < k),
        (gridIncrement X T N j ω) idx := by
    have h := map_sum (EuclideanSpace.projₗ (𝕜 := ℝ) idx)
      (fun j : Fin N ↦ gridIncrement X T N j ω)
      (Finset.univ.filter fun j : Fin N ↦ i ≤ (j : ℕ) ∧ (j : ℕ) < k)
    simp only [EuclideanSpace.projₗ, PiLp.projₗ_apply] at h
    exact h
  rw [← hcoord, hvec]
  rfl

private lemma measurable_coeff_of_le_const {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {V : StepProcess 𝓕} (k : Fin V.length)
    {s : ℝ≥0} (has : ∀ ω, V.time k.castSucc ω ≤ (s : WithTop ℝ≥0)) :
    Measurable[𝓕 s] (V.coeff k) := by
  intro A hA
  have h : MeasurableSet[(V.isStoppingTime k.castSucc).ambientSpace] (V.coeff k ⁻¹' A) :=
    V.measurable_coeff k hA
  have h' := h.2 s
  have hset : {ω | V.time k.castSucc ω ≤ (s : WithTop ℝ≥0)} = Set.univ :=
    Set.eq_univ_of_forall has
  rwa [hset, Set.inter_univ] at h'

private lemma coe_untopA_min {x : WithTop ℝ≥0} {t : ℝ≥0} :
    (((min (t : WithTop ℝ≥0) x).untopA : ℝ≥0) : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) x := by
  have hy : min (t : WithTop ℝ≥0) x ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _)
  rw [WithTop.untopA_eq_untop hy, WithTop.coe_untop _ hy]

private lemma untopA_min_le_left {x : WithTop ℝ≥0} {t : ℝ≥0} :
    (min (t : WithTop ℝ≥0) x).untopA ≤ t := by
  have hy : min (t : WithTop ℝ≥0) x ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _)
  exact (WithTop.untopA_le_iff hy).2 (min_le_left _ _)

/-- The minimum of a finite time `t` and a possibly infinite time `a`, as a finite time. -/
noncomputable def cappedTime (t : ℝ≥0) (a : WithTop ℝ≥0) : ℝ≥0 :=
  (min (t : WithTop ℝ≥0) a).untopA

/-- The value of `cappedTime t a` in the times with infinity is `t ∧ a`. -/
theorem cappedTime_coe (t : ℝ≥0) (a : WithTop ℝ≥0) :
    ((cappedTime t a : ℝ≥0) : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) a :=
  coe_untopA_min

private lemma cappedTime_le (t : ℝ≥0) (a : WithTop ℝ≥0) :
    cappedTime t a ≤ t := untopA_min_le_left

private lemma cappedTime_mono (t : ℝ≥0) : Monotone (cappedTime t) := by
  intro a b hab
  exact WithTop.coe_le_coe.1 (by
    rw [cappedTime_coe, cappedTime_coe]
    exact min_le_min le_rfl hab)

/-- The value of the `k`-th time of an elementary step process, which is not random. -/
noncomputable def elementaryTime (V : StepProcess 𝓕) (hV : V.IsElementary)
    (k : Fin (V.length + 1)) : WithTop ℝ≥0 :=
  Classical.choose (hV.exists_time_eq k)

private lemma elementaryTime_spec (V : StepProcess 𝓕) (hV : V.IsElementary)
    (k : Fin (V.length + 1)) (ω : Ω) : V.time k ω = elementaryTime V hV k :=
  Classical.choose_spec (hV.exists_time_eq k) ω

/-- The coefficient on the `j`-th cell of the grid of an elementary process stopped at `t`, whose
times are rounded up to the grid. -/
noncomputable def roundedCoeff (V : StepProcess 𝓕) (hV : V.IsElementary) (T : ℝ≥0) (t : ℝ≥0) (N : ℕ)
    (j : Fin N) (ω : Ω) : ℝ :=
  ∑ k : Fin V.length,
    if cappedTime t (elementaryTime V hV k.castSucc) ≤ gridTime T N j ∧
        gridTime T N j < cappedTime t (elementaryTime V hV k.succ) then
      V.coeff k ω
    else 0

private lemma elementaryIntegral_eq_sum_cappedTime
    {V : StepProcess 𝓕} (hV : V.IsElementary) (t : ℝ≥0) (i : Fin d) (ω : Ω) :
    (V.integral (fun s ω ↦ X s ω i) t ω) =
      ∑ k : Fin V.length, V.coeff k ω *
        (X (cappedTime t (elementaryTime V hV k.succ)) ω i -
          X (cappedTime t (elementaryTime V hV k.castSucc)) ω i) := by
  simp only [StepProcess.integral]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : stoppedProcess (fun s ω ↦ X s ω i) (V.time k.succ) t ω =
      X (cappedTime t (elementaryTime V hV k.succ)) ω i := by
    unfold stoppedProcess
    rw [elementaryTime_spec V hV k.succ ω]
    rfl
  have h2 : stoppedProcess (fun s ω ↦ X s ω i) (V.time k.castSucc) t ω =
      X (cappedTime t (elementaryTime V hV k.castSucc)) ω i := by
    unfold stoppedProcess
    rw [elementaryTime_spec V hV k.castSucc ω]
    rfl
  rw [h1, h2]

private lemma cappedTime_of_lt
    {a : WithTop ℝ≥0} {t : ℝ≥0} (h : cappedTime t a < t) :
    a < (t : WithTop ℝ≥0) ∧ cappedTime t a = a.untopA ∧
      ((cappedTime t a : ℝ≥0) : WithTop ℝ≥0) = a := by
  have hcoe := cappedTime_coe t a
  have hlt : min (t : WithTop ℝ≥0) a < (t : WithTop ℝ≥0) := by
    rwa [← hcoe, WithTop.coe_lt_coe]
  have hat : a < (t : WithTop ℝ≥0) := by
    by_contra hnot
    have hle : (t : WithTop ℝ≥0) ≤ a := le_of_not_gt hnot
    have hmin : min (t : WithTop ℝ≥0) a = t := min_eq_left hle
    rw [hmin] at hlt
    exact lt_irrefl _ hlt
  have hmin : min (t : WithTop ℝ≥0) a = a := min_eq_right (le_of_lt hat)
  have hcoe_a : ((cappedTime t a : ℝ≥0) : WithTop ℝ≥0) = a := by rw [hcoe, hmin]
  have hs : cappedTime t a = a.untopA := by
    simp only [cappedTime, hmin]
  exact ⟨hat, hs, hcoe_a⟩

/-- The rounded coefficient of a cell is known at the left end point of the cell. -/
theorem measurable_roundedCoeff {V : StepProcess 𝓕} (hV : V.IsElementary)
    {t : ℝ≥0} (j : Fin N) :
    Measurable[𝓕 (gridTime T N j)] (roundedCoeff V hV T t N j) := by
  classical
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  by_cases hcond : cappedTime t (elementaryTime V hV k.castSucc) ≤ gridTime T N j ∧
      gridTime T N j < cappedTime t (elementaryTime V hV k.succ)
  · have hle_succ : cappedTime t (elementaryTime V hV k.succ) ≤ t :=
      cappedTime_le t _
    have hsc_lt_t : cappedTime t (elementaryTime V hV k.castSucc) < t :=
      lt_of_le_of_lt hcond.1 (lt_of_lt_of_le hcond.2 hle_succ)
    obtain ⟨_, _, hcoe_a⟩ := cappedTime_of_lt hsc_lt_t
    have htime : ∀ ω, V.time k.castSucc ω ≤ ((gridTime T N j : ℝ≥0) : WithTop ℝ≥0) := by
      intro ω
      rw [elementaryTime_spec V hV k.castSucc ω, ← hcoe_a]
      exact WithTop.coe_le_coe.2 hcond.1
    have hm := measurable_coeff_of_le_const (V := V) (k := k) htime
    simpa [hcond] using hm
  · simp [hcond]

/-- The rounded coefficients are bounded by any bound of the elementary process. -/
theorem abs_roundedCoeff_le {V : StepProcess 𝓕} (hV : V.IsElementary) {t : ℝ≥0}
    {c : ℝ} (hbound : ∀ (s : ℝ≥0) (ω : Ω), |V.toProcess s ω| ≤ c) :
    ∀ (j : Fin N) (ω : Ω), |roundedCoeff V hV T t N j ω| ≤ c := by
  intro j ω
  have hc : 0 ≤ c := (abs_nonneg _).trans (hbound 0 ω)
  have hmono : ∀ {a b : Fin (V.length + 1)}, a ≤ b →
      cappedTime t (elementaryTime V hV a) ≤ cappedTime t (elementaryTime V hV b) := by
    intro a b hab
    refine cappedTime_mono t ?_
    have hω := V.mono ω hab
    simpa [elementaryTime_spec V hV] using hω
  by_cases hex : ∃ k : Fin V.length,
      cappedTime t (elementaryTime V hV k.castSucc) ≤ gridTime T N j ∧
        gridTime T N j < cappedTime t (elementaryTime V hV k.succ)
  · obtain ⟨k, hk⟩ := hex
    have huniq : ∀ l : Fin V.length,
        cappedTime t (elementaryTime V hV l.castSucc) ≤ gridTime T N j ∧
          gridTime T N j < cappedTime t (elementaryTime V hV l.succ) → l = k := by
      intro l hl
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlk | hkl
      · have hle : l.succ ≤ k.castSucc := Fin.le_def.2 (by simp; omega)
        have h1 := hmono hle
        exact absurd (lt_of_lt_of_le hl.2 h1) (not_lt_of_ge hk.1)
      · have hle : k.succ ≤ l.castSucc := Fin.le_def.2 (by simp; omega)
        have h1 := hmono hle
        exact absurd (lt_of_lt_of_le hk.2 h1) (not_lt_of_ge hl.1)
    have hval : roundedCoeff V hV T t N j ω = V.coeff k ω := by
      simp only [roundedCoeff]
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro l _ hlk
        have hnot : ¬ (cappedTime t (elementaryTime V hV l.castSucc) ≤ gridTime T N j ∧
            gridTime T N j < cappedTime t (elementaryTime V hV l.succ)) := by
          intro hl
          exact hlk (huniq l hl)
        simp [hnot]
      · simp
    rw [hval]
    have hlt : cappedTime t (elementaryTime V hV k.castSucc) < t :=
      lt_of_le_of_lt hk.1 (lt_of_lt_of_le hk.2 (cappedTime_le t _))
    have htime := (cappedTime_of_lt hlt).1
    have hvt_lt : V.time k.castSucc ω < V.time k.succ ω := by
      have hcoe_a : ((cappedTime t (elementaryTime V hV k.castSucc) : ℝ≥0) : WithTop ℝ≥0) =
          elementaryTime V hV k.castSucc :=
        (cappedTime_of_lt hlt).2.2
      have h1 : V.time k.castSucc ω ≤ (gridTime T N j : WithTop ℝ≥0) := by
        rw [elementaryTime_spec V hV k.castSucc ω, ← hcoe_a]
        exact WithTop.coe_le_coe.2 hk.1
      have h2 : (gridTime T N j : WithTop ℝ≥0) <
          (cappedTime t (elementaryTime V hV k.succ) : WithTop ℝ≥0) :=
        WithTop.coe_lt_coe.2 hk.2
      have h3 : (cappedTime t (elementaryTime V hV k.succ) : WithTop ℝ≥0) ≤
          V.time k.succ ω := by
        rw [cappedTime_coe, elementaryTime_spec V hV k.succ ω]
        exact min_le_right _ _
      exact lt_of_le_of_lt h1 (h2.trans_le h3)
    obtain ⟨u, hu⟩ := Kallenberg.Internal.Semimartingales.exists_toProcess_eq_coeff V k hvt_lt
    rw [← hu]
    exact hbound u ω
  · have hzero : roundedCoeff V hV T t N j ω = 0 := by
      simp only [roundedCoeff]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : ¬ (cappedTime t (elementaryTime V hV k.castSucc) ≤ gridTime T N j ∧
          gridTime T N j < cappedTime t (elementaryTime V hV k.succ)) := by
        intro h
        exact hex ⟨k, h⟩
      simp [hnot]
    rw [hzero, abs_zero]
    exact hc

/-- The elementary integral up to `t` of the coordinate `i` of `X`, where the times are rounded up
to the grid. -/
noncomputable def roundedIntegral (V : StepProcess 𝓕) (hV : V.IsElementary)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (T : ℝ≥0) (t : ℝ≥0) (N : ℕ) (i : Fin d) (ω : Ω) : ℝ :=
  ∑ k : Fin V.length, V.coeff k ω *
    (X (gridTime T N (ceilGridIndex T N
        (cappedTime t (elementaryTime V hV k.succ)))) ω i -
     X (gridTime T N (ceilGridIndex T N
        (cappedTime t (elementaryTime V hV k.castSucc)))) ω i)

/-- The rounded integral is a sum over the cells of the grid. -/
theorem roundedIntegral_eq_grid_sum {V : StepProcess 𝓕} (hV : V.IsElementary)
    {t : ℝ≥0} (hT : 0 < T) (hN : 0 < N) (i : Fin d) (ω : Ω) :
    roundedIntegral V hV X T t N i ω =
      ∑ j : Fin N, roundedCoeff V hV T t N j ω * ((gridIncrement X T N j ω) i) := by
  classical
  let s : Fin (V.length + 1) → ℝ≥0 := fun k ↦ cappedTime t (elementaryTime V hV k)
  let m : Fin (V.length + 1) → ℕ := fun k ↦ ceilGridIndex T N (s k)
  have helem_mono : Monotone (fun k : Fin (V.length + 1) ↦ elementaryTime V hV k) := by
    intro a b hab
    have hω := V.mono ω hab
    simpa [elementaryTime_spec V hV] using hω
  have hs_mono : Monotone s := (cappedTime_mono t).comp helem_mono
  have hm_mono : Monotone m := (ceilGridIndex_mono T N).comp hs_mono
  have hset_eq : ∀ k : Fin V.length,
      Finset.univ.filter (fun j : Fin N ↦ m k.castSucc ≤ (j : ℕ) ∧ (j : ℕ) < m k.succ) =
        Finset.univ.filter (fun j : Fin N ↦ s k.castSucc ≤ gridTime T N j ∧
          gridTime T N j < s k.succ) := by
    intro k
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦
        ⟨(ceilGridIndex_le_iff_of_le hT hN j.2).1 h1, (lt_ceilGridIndex_iff_of_le hT hN j.2).1 h2⟩,
      fun ⟨h1, h2⟩ ↦
        ⟨(ceilGridIndex_le_iff_of_le hT hN j.2).2 h1, (lt_ceilGridIndex_iff_of_le hT hN j.2).2 h2⟩⟩
  have htele : ∀ k : Fin V.length,
      X (gridTime T N (m k.succ)) ω i - X (gridTime T N (m k.castSucc)) ω i =
        ∑ j : Fin N, (if s k.castSucc ≤ gridTime T N j ∧ gridTime T N j < s k.succ then
          (gridIncrement X T N j ω) i else 0) := by
    intro k
    have h1 := sum_gridIncrement_coord_Ico X T (hm_mono k.castSucc_le_succ)
      (ceilGridIndex_le T N (s k.succ)) i ω
    rw [← h1]
    rw [hset_eq k, Finset.sum_filter]
  unfold roundedIntegral
  change (∑ k : Fin V.length, V.coeff k ω *
    (X (gridTime T N (m k.succ)) ω i - X (gridTime T N (m k.castSucc)) ω i)) = _
  calc
    (∑ k : Fin V.length, V.coeff k ω *
        (X (gridTime T N (m k.succ)) ω i - X (gridTime T N (m k.castSucc)) ω i))
        = ∑ k : Fin V.length, ∑ j : Fin N,
            (if s k.castSucc ≤ gridTime T N j ∧ gridTime T N j < s k.succ then
              V.coeff k ω * (gridIncrement X T N j ω) i else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [htele k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hcond : s k.castSucc ≤ gridTime T N j ∧ gridTime T N j < s k.succ
          · simp [hcond]
          · simp [hcond]
    _ = ∑ j : Fin N, ∑ k : Fin V.length,
            (if s k.castSucc ≤ gridTime T N j ∧ gridTime T N j < s k.succ then
              V.coeff k ω * (gridIncrement X T N j ω) i else 0) := Finset.sum_comm
    _ = ∑ j : Fin N, roundedCoeff V hV T t N j ω * ((gridIncrement X T N j ω) i) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [roundedCoeff, s]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hcond : cappedTime t (elementaryTime V hV k.castSucc) ≤ gridTime T N j ∧
              gridTime T N j < cappedTime t (elementaryTime V hV k.succ)
          · simp [hcond]
          · simp [hcond]

private lemma tendsto_comp_of_rightContinuous {E : Type*} [TopologicalSpace E]
    {f : ℝ≥0 → E} {u : ℕ → ℝ≥0} {s : ℝ≥0}
    (hf : ContinuousWithinAt f (Set.Ioi s) s)
    (hu : Tendsto u atTop (𝓝 s)) (hge : ∀ᶠ N in atTop, s ≤ u N) :
    Tendsto (fun N ↦ f (u N)) atTop (𝓝 (f s)) := by
  refine tendsto_nhds.2 fun U hUopen hfs => ?_
  have hU : U ∈ 𝓝 (f s) := hUopen.mem_nhds hfs
  have hV : f ⁻¹' U ∈ 𝓝[>] s := hf hU
  obtain ⟨W, hW, hWsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
  filter_upwards [hu hW, hge] with N hNW hNu
  change f (u N) ∈ U
  by_cases heq : u N = s
  · rw [heq]
    exact hfs
  · have hlt : s < u N := by
      by_contra h
      exact heq (le_antisymm (le_of_not_gt h) hNu)
    exact hWsub ⟨hNW, hlt⟩

private lemma tendsto_gridTime_ceilGridIndex {T : ℝ≥0} (hT : 0 < T) {s : ℝ≥0} (hs : s ≤ T) :
    Tendsto (fun N : ℕ ↦ gridTime T N (ceilGridIndex T N s)) atTop (𝓝 s) := by
  have hTdiv : Tendsto (fun N : ℕ ↦ T / (N : ℝ≥0)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat T
  have hconst : Tendsto (fun _ : ℕ ↦ (s : ℝ≥0)) atTop (𝓝 s) := tendsto_const_nhds
  have hupper : Tendsto (fun N : ℕ ↦ (s : ℝ≥0) + T / (N : ℝ≥0)) atTop (𝓝 s) := by
    simpa using hconst.add hTdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : 0 < N := hN
    exact le_gridTime_ceilGridIndex hT hN0 hs
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : 0 < N := hN
    exact gridTime_ceilGridIndex_le_add hT hN0 s

/-- For a path with right-continuous coordinate `i`, the rounded integrals tend to the elementary
integral as the grid gets finer. -/
theorem tendsto_roundedIntegral {V : StepProcess 𝓕} (hV : V.IsElementary)
    {t : ℝ≥0} (hT : 0 < T) (ht : t ≤ T) (i : Fin d) {ω : Ω}
    (hx : ∀ s : ℝ≥0, ContinuousWithinAt (fun r : ℝ≥0 ↦ X r ω i) (Set.Ioi s) s) :
    Tendsto (fun N : ℕ ↦ roundedIntegral V hV X T t N i ω) atTop
      (𝓝 ((V.integral (fun s ω ↦ X s ω i) t ω))) := by
  classical
  let s : Fin (V.length + 1) → ℝ≥0 := fun k ↦ cappedTime t (elementaryTime V hV k)
  have hs_le_T : ∀ k : Fin (V.length + 1), s k ≤ T := fun k ↦
    (cappedTime_le t _).trans ht
  let g : ℕ → Fin (V.length + 1) → ℝ≥0 :=
    fun N k ↦ gridTime T N (ceilGridIndex T N (s k))
  have hg_tendsto (k : Fin (V.length + 1)) : Tendsto (fun N ↦ g N k) atTop (𝓝 (s k)) :=
    tendsto_gridTime_ceilGridIndex hT (hs_le_T k)
  have hg_ge : ∀ k : Fin (V.length + 1), ∀ᶠ N in atTop, s k ≤ g N k := by
    intro k
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact le_gridTime_ceilGridIndex hT hN (hs_le_T k)
  have hx_tendsto : ∀ k : Fin (V.length + 1),
      Tendsto (fun N ↦ X (g N k) ω i) atTop (𝓝 (X (s k) ω i)) := by
    intro k
    exact tendsto_comp_of_rightContinuous (hx (s k)) (hg_tendsto k) (hg_ge k)
  have hsum_tendsto : Tendsto (fun N : ℕ ↦ ∑ k : Fin V.length,
      V.coeff k ω * (X (g N k.succ) ω i - X (g N k.castSucc) ω i)) atTop
      (𝓝 (∑ k : Fin V.length,
        V.coeff k ω * (X (s k.succ) ω i - X (s k.castSucc) ω i))) := by
    refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
    exact tendsto_const_nhds.mul ((hx_tendsto k.succ).sub (hx_tendsto k.castSucc))
  have hfun : (fun N : ℕ ↦ roundedIntegral V hV X T t N i ω) =
      fun N : ℕ ↦ ∑ k : Fin V.length,
        V.coeff k ω * (X (g N k.succ) ω i - X (g N k.castSucc) ω i) := by
    funext N
    rfl
  rw [hfun]
  have heq := elementaryIntegral_eq_sum_cappedTime (X := X) hV t i ω
  rw [heq]
  simpa [s, g] using hsum_tendsto

private lemma measurable_coeff_global (V : StepProcess 𝓕) (k : Fin V.length) :
    Measurable (V.coeff k) :=
  (V.measurable_coeff k).mono (fun _ hA ↦ hA.1) le_rfl

private lemma measurable_coord (hX : IsFiltrationExchangeableUpTo 𝓕 X T P) (i : Fin d)
    (s : ℝ≥0) : Measurable (fun ω ↦ X s ω i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hX.measurable s)

/-- The rounded integrals of an exchangeable process are measurable. -/
theorem measurable_roundedIntegral (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    {V : StepProcess 𝓕} (hV : V.IsElementary) (t : ℝ≥0) (i : Fin d) (N : ℕ) :
    Measurable (roundedIntegral V hV X T t N i) := by
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact (measurable_coeff_global V k).mul
    ((measurable_coord hX i _).sub (measurable_coord hX i _))

/-- The elementary integrals of a coordinate of an exchangeable process are measurable. -/
theorem measurable_elementaryIntegral_coord (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    {V : StepProcess 𝓕} (hV : V.IsElementary) (t : ℝ≥0) (i : Fin d) :
    Measurable (fun ω ↦ V.integral (fun s ω ↦ X s ω i) t ω) := by
  have hEq : (fun ω ↦ V.integral (fun s ω ↦ X s ω i) t ω) =
      fun ω ↦ ∑ k : Fin V.length,
        V.coeff k ω *
          (X (cappedTime t (elementaryTime V hV k.succ)) ω i -
            X (cappedTime t (elementaryTime V hV k.castSucc)) ω i) := by
    funext ω
    exact elementaryIntegral_eq_sum_cappedTime (X := X) hV t i ω
  rw [hEq]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact (measurable_coeff_global V k).mul
    ((measurable_coord hX i _).sub (measurable_coord hX i _))

end Kallenberg.Internal.StochasticIntegrators
