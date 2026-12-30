/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.PredictableGridSet

/-! # Approximation of a predictable set by sets on dyadic grids

`exists_gridSet_approx`: for an exchangeable semi-martingale with càdlàg paths, a predictable set is
close to sets on fine dyadic grids, in duration and in terminal integral. The sets with this
property contain the rectangles which generate the predictable σ-field, and they are stable under
complements and countable disjoint unions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

open Kallenberg.Internal.Semimartingales Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-! ### Dyadic grids -/

/-- The dyadic cell length `T / 2^n` tends to `0`. -/
private lemma tendsto_nnreal_div_two_pow (T : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ T / (2 ^ n : ℝ≥0)) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  have h : Tendsto (fun n : ℕ ↦ (T : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine h.congr fun n ↦ ?_
  simp [NNReal.coe_div, NNReal.coe_pow]

/-- The dyadic cell length `T / 2^n`, with the denominator written as a natural number cast, tends
to `0`. -/
private lemma tendsto_nnreal_div_two_pow_natCast (T : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ T / ((2 ^ n : ℕ) : ℝ≥0)) atTop (𝓝 0) := by
  refine (tendsto_nnreal_div_two_pow T).congr fun n ↦ ?_
  have h : (((2 ^ n : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ n) := by push_cast; rfl
  rw [h]

/-- There is a grid point at or after `s` when `s ≤ T` and `N ≠ 0`. -/
private lemma exists_gridTime_ge (T s : ℝ≥0) {N : ℕ} (hN : N ≠ 0) (hs : s ≤ T) :
    ∃ j : ℕ, j ≤ N ∧ s ≤ gridTime T N j :=
  ⟨N, le_rfl, by rwa [gridTime_self T hN]⟩

/-- The first grid point at or after `s` is within one cell of `s`. -/
private lemma find_gridTime_spec (T s : ℝ≥0) {N : ℕ}
    (hex : ∃ j : ℕ, j ≤ N ∧ s ≤ gridTime T N j) :
    Nat.find hex ≤ N ∧ s ≤ gridTime T N (Nat.find hex) ∧
      gridTime T N (Nat.find hex) ≤ s + T / N := by
  classical
  have hspec : Nat.find hex ≤ N ∧ s ≤ gridTime T N (Nat.find hex) := Nat.find_spec hex
  have hmN : Nat.find hex ≤ N := hspec.1
  have hsm : s ≤ gridTime T N (Nat.find hex) := hspec.2
  refine ⟨hmN, hsm, ?_⟩
  rcases eq_or_ne (Nat.find hex) 0 with hm0 | hm0
  · rw [hm0, gridTime_zero]
    exact zero_le
  · have hprev : ¬ ((Nat.find hex - 1) ≤ N ∧ s ≤ gridTime T N (Nat.find hex - 1)) :=
      Nat.find_min hex (Nat.sub_one_lt hm0)
    have hlt : gridTime T N (Nat.find hex - 1) < s := by
      exact not_le.mp fun hle ↦ hprev ⟨(Nat.sub_le _ _).trans hmN, hle⟩
    have hsucc : gridTime T N (Nat.find hex) = gridTime T N (Nat.find hex - 1) + T / N := by
      rw [← gridTime_succ]
      congr 1
      omega
    rw [hsucc]
    exact (add_lt_add_of_lt_of_le hlt le_rfl).le

/-- The grid points with `s ≤ t_j` are exactly those with `m ≤ j`, where `m` is the first such
index. -/
private lemma find_gridTime_iff (T s : ℝ≥0) {N : ℕ}
    (hex : ∃ j : ℕ, j ≤ N ∧ s ≤ gridTime T N j) {j : ℕ} (hj : j ≤ N) :
    s ≤ gridTime T N j ↔ Nat.find hex ≤ j := by
  constructor
  · intro h
    exact Nat.find_le ⟨hj, h⟩
  · intro h
    exact (Nat.find_spec hex).2.trans (monotone_gridTime T N h)

/-! ### Approximable sets -/

/-- The generators of the predictable σ-field are stable under intersection. -/
private lemma isPiSystem_predictable_generators (𝓕 : Filtration ℝ≥0 m) :
    IsPiSystem ({B | ∃ A : Set Ω, MeasurableSet[𝓕 0] A ∧ B = Set.univ ×ˢ A} ∪
      {B | ∃ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A ∧ B = Set.Ioi t ×ˢ A}) := by
  rintro B (⟨A, hA, rfl⟩ | ⟨s, A, hA, rfl⟩) C (⟨A', hA', rfl⟩ | ⟨s', A', hA', rfl⟩) -
  · exact .inl ⟨A ∩ A', hA.inter hA', by rw [Set.prod_inter_prod, Set.univ_inter]⟩
  · exact .inr ⟨s', A ∩ A', (𝓕.mono zero_le _ hA).inter hA', by rw [Set.prod_inter_prod, Set.univ_inter]⟩
  · exact .inr ⟨s, A ∩ A', hA.inter (𝓕.mono zero_le _ hA'), by rw [Set.prod_inter_prod, Set.inter_univ]⟩
  · exact .inr ⟨s ⊔ s', A ∩ A', (𝓕.mono le_sup_left _ hA).inter (𝓕.mono le_sup_right _ hA'), by
      rw [Set.prod_inter_prod, Set.Ioi_inter_Ioi]⟩

/-- The complements in `U` of two subsets of `U` have the same symmetric difference as the two sets.
-/
private lemma symmDiff_sdiff_sdiff_of_subset {α : Type*} {U A G : Set α} (hA : A ⊆ U) (hG : G ⊆ U) :
    symmDiff (U \ A) (U \ G) = symmDiff A G := by
  ext x
  by_cases hx : x ∈ U
  · by_cases hxA : x ∈ A <;> by_cases hxG : x ∈ G <;>
      simp [symmDiff, Set.mem_sdiff, hx, hxA, hxG]
  · have hAu : x ∉ A := fun h ↦ hx (hA h)
    have hGu : x ∉ G := fun h ↦ hx (hG h)
    simp [symmDiff, Set.mem_sdiff, hx, hAu, hGu]

/-- A predictable set `A` is approximable by sets on dyadic grids, in duration and terminal
integral, for every version of its predictable set integral. -/
private def IsGridApproximable (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (T : ℝ≥0) (A : Set (ℝ≥0 × Ω)) : Prop :=
  ∀ J, IsSetIntegral 𝓕 P X A J → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ a : Fin (2 ^ n) → Set Ω,
      (∀ j : Fin (2 ^ n), MeasurableSet[𝓕 (gridTime T (2 ^ n) (j : ℕ))] (a j)) ∧
      P {ω | ENNReal.ofReal ε < setDuration T (symmDiff A (gridSet T (2 ^ n) a)) ω} ≤
        ENNReal.ofReal ε ∧
      P {ω | ε < ‖J T ω - gridIntegral X T (2 ^ n) a T ω‖} ≤ ENNReal.ofReal ε

/-- Closure of grid approximability under an approximation by another approximable set. -/
private lemma isGridApproximable_of_approx {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0}
    {A : Set (ℝ≥0 × Ω)}
    (hclose : ∀ J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsSetIntegral 𝓕 P X A J →
      ∀ ε : ℝ, 0 < ε → ∃ B : Set (ℝ≥0 × Ω),
      IsGridApproximable 𝓕 P X T B ∧ ∃ K, IsSetIntegral 𝓕 P X B K ∧
        P {ω | ENNReal.ofReal ε < setDuration T (symmDiff A B) ω} ≤ ENNReal.ofReal ε ∧
        P {ω | ε < ‖J T ω - K T ω‖} ≤ ENNReal.ofReal ε) :
    IsGridApproximable 𝓕 P X T A := by
  intro J hJ ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨B, hB, K, hK, hdb, hib⟩ := hclose J hJ (ε / 2) hε2
  obtain ⟨n₀, hn₀⟩ := hB K hK (ε / 2) hε2
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨a, ha, hdg, hig⟩ := hn₀ n hn
  refine ⟨a, ha, ?_, ?_⟩
  · have hεeq : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    have hsub : {ω | ENNReal.ofReal ε <
          setDuration T (symmDiff A (gridSet T (2 ^ n) a)) ω} ⊆
        {ω | ENNReal.ofReal (ε / 2) < setDuration T (symmDiff A B) ω} ∪
        {ω | ENNReal.ofReal (ε / 2) <
          setDuration T (symmDiff B (gridSet T (2 ^ n) a)) ω} := by
      intro ω hω
      by_contra h
      simp only [Set.mem_union, not_or] at h
      have h1 : setDuration T (symmDiff A B) ω ≤ ENNReal.ofReal (ε / 2) :=
        le_of_not_gt h.1
      have h2 : setDuration T (symmDiff B (gridSet T (2 ^ n) a)) ω ≤
          ENNReal.ofReal (ε / 2) := le_of_not_gt h.2
      have hle := (setDuration_symmDiff_le T A B (gridSet T (2 ^ n) a) ω).trans
        (add_le_add h1 h2)
      rw [hεeq] at hle
      exact not_lt_of_ge hle hω
    calc
      P {ω | ENNReal.ofReal ε < setDuration T (symmDiff A (gridSet T (2 ^ n) a)) ω}
          ≤ P ({ω | ENNReal.ofReal (ε / 2) < setDuration T (symmDiff A B) ω} ∪
              {ω | ENNReal.ofReal (ε / 2) <
                setDuration T (symmDiff B (gridSet T (2 ^ n) a)) ω}) :=
            measure_mono hsub
      _ ≤ P {ω | ENNReal.ofReal (ε / 2) < setDuration T (symmDiff A B) ω} +
            P {ω | ENNReal.ofReal (ε / 2) <
              setDuration T (symmDiff B (gridSet T (2 ^ n) a)) ω} :=
            measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hdb hdg
      _ = ENNReal.ofReal ε := hεeq
  · have hεeq : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      ring_nf
    have hsub : {ω | ε < ‖J T ω - gridIntegral X T (2 ^ n) a T ω‖} ⊆
        {ω | ε / 2 < ‖J T ω - K T ω‖} ∪
        {ω | ε / 2 < ‖K T ω - gridIntegral X T (2 ^ n) a T ω‖} := by
      intro ω hω
      by_contra h
      simp only [Set.mem_union, not_or] at h
      have h1 : ‖J T ω - K T ω‖ ≤ ε / 2 := le_of_not_gt h.1
      have h2 : ‖K T ω - gridIntegral X T (2 ^ n) a T ω‖ ≤ ε / 2 :=
        le_of_not_gt h.2
      have htri : ‖J T ω - gridIntegral X T (2 ^ n) a T ω‖ ≤
          ‖J T ω - K T ω‖ + ‖K T ω - gridIntegral X T (2 ^ n) a T ω‖ := by
        calc
          ‖J T ω - gridIntegral X T (2 ^ n) a T ω‖
              = ‖(J T ω - K T ω) + (K T ω - gridIntegral X T (2 ^ n) a T ω)‖ := by
                congr 1
                abel
          _ ≤ _ := norm_add_le _ _
      have hle : ‖J T ω - gridIntegral X T (2 ^ n) a T ω‖ ≤ ε := by linarith
      exact not_lt_of_ge hle hω
    calc
      P {ω | ε < ‖J T ω - gridIntegral X T (2 ^ n) a T ω‖}
          ≤ P ({ω | ε / 2 < ‖J T ω - K T ω‖} ∪
              {ω | ε / 2 < ‖K T ω - gridIntegral X T (2 ^ n) a T ω‖}) :=
            measure_mono hsub
      _ ≤ P {ω | ε / 2 < ‖J T ω - K T ω‖} +
            P {ω | ε / 2 < ‖K T ω - gridIntegral X T (2 ^ n) a T ω‖} :=
            measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hib hig
      _ = ENNReal.ofReal ε := hεeq

/-- The empty set is grid approximable. -/
private lemma isGridApproximable_empty {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (T : ℝ≥0)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i) :
    IsGridApproximable 𝓕 P X T ∅ := by
  intro J hJ ε hε
  have hJ0 : Indistinguishable P J (fun _ _ ↦ 0) :=
    IsSetIntegral.indistinguishable h𝓕 hXsemi hJ (isSetIntegral_empty h𝓕 hXsemi)
  have hnull : P {ω | J T ω ≠ 0} = 0 := by
    rw [← ae_iff]
    exact hJ0.mono fun ω h ↦ h T
  refine ⟨0, fun n _ ↦ ⟨fun _ ↦ ∅,
    fun j ↦ @MeasurableSet.empty Ω (𝓕 (gridTime T (2 ^ n) (j : ℕ))), ?_, ?_⟩⟩
  · have hgrid0 : gridSet T (2 ^ n) (fun _ : Fin (2 ^ n) ↦ (∅ : Set Ω)) = ∅ := by
      simp [gridSet]
    have hdur0 : setDuration T (symmDiff ∅
        (gridSet T (2 ^ n) (fun _ : Fin (2 ^ n) ↦ (∅ : Set Ω)))) = 0 := by
      funext ω
      simp [symmDiff, hgrid0, setDuration]
    have hempty : {ω | ENNReal.ofReal ε < setDuration T (symmDiff ∅
        (gridSet T (2 ^ n) (fun _ : Fin (2 ^ n) ↦ (∅ : Set Ω)))) ω} = ∅ := by
      ext ω
      simp [hdur0]
    rw [hempty, measure_empty]
    exact zero_le
  · have hgrid0 : gridIntegral X T (2 ^ n) (fun _ : Fin (2 ^ n) ↦ (∅ : Set Ω)) T = 0 := by
      funext ω
      simp [gridIntegral_self]
    simp only [hgrid0, Pi.zero_apply, sub_zero]
    have hzero : P {ω | ε < ‖J T ω‖} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) hnull
      intro hzero
      have hlt : ε < (0 : ℝ) := by simpa [hzero] using hω
      exact (not_lt_of_ge hε.le) hlt
    rw [hzero]
    exact zero_le

/-- A rectangle `(s, T] × F` with `F ∈ 𝓕 s` is grid approximable. -/
private lemma isGridApproximable_Ioc_prod {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0} {s : ℝ≥0}
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
    IsGridApproximable 𝓕 P X T (Set.Ioc s T ×ˢ F) := by
  classical
  by_cases hsT : s ≤ T
  · intro J hJ ε hε
    have hex : ∀ n : ℕ, ∃ j : ℕ, j ≤ 2 ^ n ∧ s ≤ gridTime T (2 ^ n) j :=
      fun n ↦ exists_gridTime_ge T s (pow_ne_zero n two_ne_zero) hsT
    let m : ℕ → ℕ := fun n ↦ Nat.find (hex n)
    let a : ∀ n : ℕ, Fin (2 ^ n) → Set Ω := fun n j ↦
      if s ≤ gridTime T (2 ^ n) (j : ℕ) then F else ∅
    have hdiv := tendsto_nnreal_div_two_pow_natCast T
    have hdiv_small : ∀ᶠ n : ℕ in atTop, T / ((2 ^ n : ℕ) : ℝ≥0) < Real.toNNReal (ε / 2) :=
      hdiv.eventually (Iio_mem_nhds (Real.toNNReal_pos.mpr (show 0 < ε / 2 by positivity)))
    obtain ⟨n_div, hn_div⟩ := eventually_atTop.1 hdiv_small
    have hmt_tendsto : Tendsto (fun n ↦ gridTime T (2 ^ n) (m n)) atTop (𝓝 s) := by
      have hlim : Tendsto (fun n : ℕ ↦ s + T / ((2 ^ n : ℕ) : ℝ≥0)) atTop (𝓝 s) := by
        simpa using tendsto_const_nhds.add (tendsto_nnreal_div_two_pow_natCast T)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun n ↦ by
          simpa only [m] using (find_gridTime_spec T s (hex n)).2.1)
        (fun n ↦ by
          simpa only [m] using (find_gridTime_spec T s (hex n)).2.2)
    have hcont : TendstoInMeasure P (fun n ω ↦ X (gridTime T (2 ^ n) (m n)) ω) atTop (X s) :=
      (hX.isContinuousInProbability s).comp hmt_tendsto
    have hprob_norm := (tendstoInMeasure_iff_norm (μ := P)
      (f := fun n ω ↦ X (gridTime T (2 ^ n) (m n)) ω) (l := atTop) (g := X s)).1 hcont
    have hprob_ev : ∀ᶠ n : ℕ in atTop,
        P {ω | ε ≤ ‖X (gridTime T (2 ^ n) (m n)) ω - X s ω‖} < ENNReal.ofReal ε :=
      (hprob_norm ε hε).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
    obtain ⟨n_prob, hn_prob⟩ := eventually_atTop.1 hprob_ev
    refine ⟨max n_div n_prob, fun n hn ↦ ?_⟩
    have hnd := le_trans (le_max_left _ _) hn
    have hnp := le_trans (le_max_right _ _) hn
    have hN : (2 ^ n : ℕ) ≠ 0 := pow_ne_zero n two_ne_zero
    have hmN : m n ≤ 2 ^ n := by
      simpa only [m] using (find_gridTime_spec T s (hex n)).1
    have hsm : s ≤ gridTime T (2 ^ n) (m n) := by
      simpa only [m] using (find_gridTime_spec T s (hex n)).2.1
    have hmt : gridTime T (2 ^ n) (m n) ≤ s + T / ((2 ^ n : ℕ) : ℝ≥0) := by
      simpa only [m] using (find_gridTime_spec T s (hex n)).2.2
    have hiff : ∀ j : Fin (2 ^ n), s ≤ gridTime T (2 ^ n) (j : ℕ) ↔ m n ≤ (j : ℕ) :=
      fun j ↦ find_gridTime_iff T s (hex n) (j := (j : ℕ)) (le_of_lt j.2)
    have ha_meas : ∀ j : Fin (2 ^ n),
        MeasurableSet[𝓕 (gridTime T (2 ^ n) (j : ℕ))] (a n j) := by
      intro j
      by_cases h : s ≤ gridTime T (2 ^ n) (j : ℕ)
      · simp only [a, h, ite_true]
        exact 𝓕.mono h F hF
      · simp only [a, h, ite_false]
        exact @MeasurableSet.empty Ω (𝓕 (gridTime T (2 ^ n) (j : ℕ)))
    have hG_eq : gridSet T (2 ^ n) (a n) =
        Set.Ioc (gridTime T (2 ^ n) (m n)) T ×ˢ F :=
      gridSet_ge_eq T hN F hmN hiff
    have hGA : gridSet T (2 ^ n) (a n) ⊆ Set.Ioc s T ×ˢ F := by
      intro x hx
      rw [hG_eq] at hx
      exact ⟨⟨hsm.trans_lt hx.1.1, hx.1.2⟩, hx.2⟩
    have hdur_le : ∀ ω, setDuration T
        (symmDiff (Set.Ioc s T ×ˢ F) (gridSet T (2 ^ n) (a n))) ω ≤
        ((T / ((2 ^ n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
      intro ω
      rw [symmDiff_of_ge hGA]
      have hsub : (Set.Ioc s T ×ˢ F) \ (gridSet T (2 ^ n) (a n)) ⊆
          Set.Ioc s (gridTime T (2 ^ n) (m n)) ×ˢ Set.univ := by
        intro ⟨u, ξ⟩ hx
        rw [hG_eq] at hx
        obtain ⟨⟨huA, hξF⟩, hxG⟩ := hx
        have hu_le : u ≤ gridTime T (2 ^ n) (m n) := by
          by_contra h
          exact hxG ⟨⟨lt_of_not_ge h, huA.2⟩, hξF⟩
        exact ⟨⟨huA.1, hu_le⟩, trivial⟩
      refine (setDuration_le_Ioc hsub T ω).trans ?_
      have htsub : gridTime T (2 ^ n) (m n) - s ≤ T / ((2 ^ n : ℕ) : ℝ≥0) := by
        rw [tsub_le_iff_right]
        rwa [add_comm] at hmt
      exact ENNReal.coe_le_coe.2 htsub
    have hdiv_le : ((T / ((2 ^ n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal ε := by
      have h1 : ((T / ((2 ^ n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ ε / 2 := by
        have hle : T / ((2 ^ n : ℕ) : ℝ≥0) ≤ Real.toNNReal (ε / 2) := le_of_lt (hn_div n hnd)
        exact (NNReal.coe_le_coe.2 hle).trans_eq (Real.coe_toNNReal _ (by positivity))
      calc
        ((T / ((2 ^ n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞)
            = ENNReal.ofReal ((T / ((2 ^ n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) :=
              (ENNReal.coe_nnreal_eq _)
        _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal h1
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
    have hdur_ev : {ω | ENNReal.ofReal ε <
        setDuration T (symmDiff (Set.Ioc s T ×ˢ F) (gridSet T (2 ^ n) (a n))) ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (hdur_le ω).trans hdiv_le
    refine ⟨a n, ha_meas, ?_, ?_⟩
    · rw [hdur_ev, measure_empty]
      exact zero_le
    · have hJuniq : Indistinguishable P J
          (fun t ω ↦ (F.indicator (1 : Ω → ℝ) ω) • (X (min t T) ω - X (min t s) ω)) :=
        IsSetIntegral.indistinguishable h𝓕 hXsemi hJ (isSetIntegral_Ioc_prod h𝓕 hXsemi hsT hF)
      have hnorm_le : ∀ ω, ‖(F.indicator (1 : Ω → ℝ) ω) •
          (X (gridTime T (2 ^ n) (m n)) ω - X s ω)‖ ≤
          ‖X (gridTime T (2 ^ n) (m n)) ω - X s ω‖ := by
        intro ω
        by_cases hω : ω ∈ F
        · rw [Set.indicator_of_mem hω, Pi.one_apply, one_smul]
        · rw [Set.indicator_of_notMem hω, zero_smul, norm_zero]
          exact norm_nonneg _
      have hae : ∀ᵐ ω ∂P,
          J T ω - gridIntegral X T (2 ^ n) (a n) T ω =
            (F.indicator (1 : Ω → ℝ) ω) • (X (gridTime T (2 ^ n) (m n)) ω - X s ω) := by
        filter_upwards [hJuniq] with ω hω
        have h1 := hω T
        simp only [min_self, min_eq_right hsT] at h1
        have hgrid := gridIntegral_ge (X := X) hN F hmN hiff ω
        rw [h1, hgrid, ← smul_sub]
        congr 1
        abel
      have hnull : P {ω | ¬ (J T ω - gridIntegral X T (2 ^ n) (a n) T ω =
          (F.indicator (1 : Ω → ℝ) ω) • (X (gridTime T (2 ^ n) (m n)) ω - X s ω))} = 0 := by
        rwa [← ae_iff]
      have hsubset : {ω | ε < ‖J T ω - gridIntegral X T (2 ^ n) (a n) T ω‖} ⊆
          {ω | ε ≤ ‖X (gridTime T (2 ^ n) (m n)) ω - X s ω‖} ∪
          {ω | ¬ (J T ω - gridIntegral X T (2 ^ n) (a n) T ω =
            (F.indicator (1 : Ω → ℝ) ω) • (X (gridTime T (2 ^ n) (m n)) ω - X s ω))} := by
        intro ω hω
        by_cases heq : J T ω - gridIntegral X T (2 ^ n) (a n) T ω =
            (F.indicator (1 : Ω → ℝ) ω) • (X (gridTime T (2 ^ n) (m n)) ω - X s ω)
        · left
          simp only [Set.mem_ofPred_eq] at hω ⊢
          rw [heq] at hω
          exact (le_of_lt hω).trans (hnorm_le ω)
        · exact Or.inr heq
      calc
        P {ω | ε < ‖J T ω - gridIntegral X T (2 ^ n) (a n) T ω‖}
            ≤ P ({ω | ε ≤ ‖X (gridTime T (2 ^ n) (m n)) ω - X s ω‖} ∪
                {ω | ¬ (J T ω - gridIntegral X T (2 ^ n) (a n) T ω =
                  (F.indicator (1 : Ω → ℝ) ω) •
                    (X (gridTime T (2 ^ n) (m n)) ω - X s ω))}) :=
              measure_mono hsubset
        _ ≤ P {ω | ε ≤ ‖X (gridTime T (2 ^ n) (m n)) ω - X s ω‖} +
              P {ω | ¬ (J T ω - gridIntegral X T (2 ^ n) (a n) T ω =
                (F.indicator (1 : Ω → ℝ) ω) •
                  (X (gridTime T (2 ^ n) (m n)) ω - X s ω))} := measure_union_le _ _
        _ = P {ω | ε ≤ ‖X (gridTime T (2 ^ n) (m n)) ω - X s ω‖} := by
              rw [hnull, add_zero]
        _ ≤ ENNReal.ofReal ε := le_of_lt (hn_prob n hnp)
  · rw [show Set.Ioc s T ×ˢ F = ∅ by
      have hTs : T < s := lt_of_not_ge hsT
      ext ⟨u, ξ⟩
      change ((s < u ∧ u ≤ T) ∧ ξ ∈ F) ↔ False
      constructor
      · rintro ⟨⟨hsu, huT⟩, -⟩
        exact (not_lt_of_ge hTs.le) (lt_of_lt_of_le hsu huT)
      · intro h
        exact h.elim]
    exact isGridApproximable_empty h𝓕 T hXsemi

/-- The complement in `(0, T] × Ω` of a grid approximable set is grid approximable. -/
private lemma isGridApproximable_compl {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0} {A : Set (ℝ≥0 × Ω)}
    (hA : A ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (hAmeas : MeasurableSet[𝓕.predictable] A)
    (hAP : IsGridApproximable 𝓕 P X T A)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i) :
    IsGridApproximable 𝓕 P X T (Set.Ioc 0 T ×ˢ Set.univ \ A) := by
  let Full : Set (ℝ≥0 × Ω) := Set.Ioc 0 T ×ˢ Set.univ
  have hFullMeas : MeasurableSet[𝓕.predictable] Full :=
    measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
  have hcompMeas : MeasurableSet[𝓕.predictable] (Full \ A) := hFullMeas.diff hAmeas
  let Jfull : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ X (min t T) ω - X 0 ω
  have hJfull : IsSetIntegral 𝓕 P X Full Jfull := isSetIntegral_Ioc_univ h𝓕 hXsemi T
  intro J hJ ε hε
  let KA : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ Jfull t ω - J t ω
  have hKA : IsSetIntegral 𝓕 P X A KA := by
    have hdiff := IsSetIntegral.diff h𝓕 hFullMeas hcompMeas hJfull hJ (fun x hx ↦ hx.1)
    rw [show Full \ (Full \ A) = A by
      ext x
      constructor
      · intro hx
        by_contra hAx
        exact hx.2 ⟨hx.1, hAx⟩
      · intro hx
        exact ⟨hA hx, fun h ↦ h.2 hx⟩] at hdiff
    exact hdiff
  obtain ⟨n₀, hn₀⟩ := hAP KA hKA ε hε
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨a, ha, hdA, hiA⟩ := hn₀ n hn
  let b : Fin (2 ^ n) → Set Ω := fun j ↦ Set.univ \ a j
  have hN : (2 ^ n : ℕ) ≠ 0 := pow_ne_zero n two_ne_zero
  have hb_meas : ∀ j : Fin (2 ^ n),
      MeasurableSet[𝓕 (gridTime T (2 ^ n) (j : ℕ))] (b j) := by
    intro j
    have hbj : b j = (a j)ᶜ := by ext ω; simp [b]
    rw [hbj]
    exact (ha j).compl
  have hbdiff : gridSet T (2 ^ n) b = Full \ gridSet T (2 ^ n) a := by
    dsimp only [Full]
    rw [← gridSet_diff T (2 ^ n) (fun _ : Fin (2 ^ n) ↦ (Set.univ : Set Ω)) a,
      gridSet_univ T hN]
  have hdur_eq : symmDiff (Full \ A) (gridSet T (2 ^ n) b) =
      symmDiff A (gridSet T (2 ^ n) a) := by
    rw [hbdiff]
    exact symmDiff_sdiff_sdiff_of_subset hA (gridSet_subset_Ioc T a)
  have hnorm_eq (ω : Ω) : ‖J T ω - gridIntegral X T (2 ^ n) b T ω‖ =
      ‖KA T ω - gridIntegral X T (2 ^ n) a T ω‖ := by
    have hgrid_b : gridIntegral X T (2 ^ n) b T ω =
        gridIntegral X T (2 ^ n) (fun _ : Fin (2 ^ n) ↦ (Set.univ : Set Ω)) T ω -
          gridIntegral X T (2 ^ n) a T ω := by
      simpa only [b, Set.univ_inter] using gridIntegral_self_sdiff (X := X) T (2 ^ n) (fun _ ↦ Set.univ) a ω
    have hfull : gridIntegral X T (2 ^ n) (fun _ : Fin (2 ^ n) ↦ (Set.univ : Set Ω)) T ω =
        X T ω - X 0 ω := gridIntegral_univ_self (X := X) hN ω
    have hKA_T : KA T ω = (X T ω - X 0 ω) - J T ω := by simp [KA, Jfull]
    rw [hgrid_b, hfull, hKA_T]
    have hneg : (X T ω - X 0 ω - J T ω) - gridIntegral X T (2 ^ n) a T ω =
        -(J T ω - ((X T ω - X 0 ω) - gridIntegral X T (2 ^ n) a T ω)) := by
      module
    rw [hneg, norm_neg]
  refine ⟨b, hb_meas, ?_, ?_⟩
  · have hset : {ω | ENNReal.ofReal ε < setDuration T (symmDiff (Full \ A)
        (gridSet T (2 ^ n) b)) ω} =
        {ω | ENNReal.ofReal ε < setDuration T (symmDiff A (gridSet T (2 ^ n) a)) ω} := by
      ext ω
      rw [hdur_eq]
    rw [hset]
    exact hdA
  · have hset : {ω | ε < ‖J T ω - gridIntegral X T (2 ^ n) b T ω‖} =
        {ω | ε < ‖KA T ω - gridIntegral X T (2 ^ n) a T ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [hnorm_eq ω]
    rw [hset]
    exact hiA

/-- Five copies of `ofReal (ε / 5)` sum to at most `ofReal ε`. -/
private lemma add_five_ofReal_div_five_le (ε : ℝ) :
    ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5) +
      ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5) ≤ ENNReal.ofReal ε := by
  have h5 : (5 : ℝ≥0∞) * ENNReal.ofReal (ε / 5) = ENNReal.ofReal ε := by
    rw [show (5 : ℝ≥0∞) = ENNReal.ofReal (5 : ℝ) by norm_num]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
    congr 1
    field_simp
  have hsum : ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5) +
      ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5) =
      (5 : ℝ≥0∞) * ENNReal.ofReal (ε / 5) := by ring
  rw [hsum, h5]

/-- The union of two disjoint grid approximable subsets of `(0, T] × Ω` is grid approximable. -/
private lemma isGridApproximable_union {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0}
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {A B : Set (ℝ≥0 × Ω)}
    (hAmeas : MeasurableSet[𝓕.predictable] A) (hBmeas : MeasurableSet[𝓕.predictable] B)
    (hAB : Disjoint A B)
    (hAP : IsGridApproximable 𝓕 P X T A) (hBP : IsGridApproximable 𝓕 P X T B) :
    IsGridApproximable 𝓕 P X T (A ∪ B) := by
  classical
  intro J hJ ε hε
  have hTailLim := tendsto_initialTail_nhds_zero (X := X) (P := P) hX.measurable hXc
    (show 0 < ε / 3 by positivity)
  have hTailSmall : ∀ᶠ δ' : ℝ≥0 in 𝓝 0,
      initialTail X P δ' (ε / 3) < ENNReal.ofReal (ε / 5) :=
    hTailLim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < ε / 5 by positivity)))
  obtain ⟨ρ, hρpos, hρ⟩ := Metric.eventually_nhds_iff.1 hTailSmall
  let ρnn : ℝ≥0 := Real.toNNReal (ρ / 2)
  have hρnn_pos : 0 < ρnn := Real.toNNReal_pos.mpr (by linarith)
  have hTailρ : initialTail X P ρnn (ε / 3) < ENNReal.ofReal (ε / 5) := by
    refine hρ (y := ρnn) ?_
    have hlt : (ρnn : ℝ) < ρ := by
      have h : (ρnn : ℝ) = ρ / 2 := Real.coe_toNNReal _ (by linarith)
      linarith
    have hdist : dist ρnn (0 : ℝ≥0) = (ρnn : ℝ) := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    rwa [hdist]
  let δ : ℝ≥0 := min (ρnn / 4) (Real.toNNReal (ε / 4))
  have hδpos : 0 < δ := by
    refine lt_min ?_ ?_
    · positivity
    · exact Real.toNNReal_pos.mpr (by positivity)
  have h2δ_le_ρ : 2 * δ ≤ ρnn := by
    have h1 : δ ≤ ρnn / 4 := min_le_left _ _
    have hδle : (δ : ℝ) ≤ (ρnn : ℝ) / 4 := by
      have := NNReal.coe_le_coe.2 h1
      push_cast at this
      exact this
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (ρnn : ℝ) from hρnn_pos.le]
  have hTailBound : initialTail X P (2 * δ) (ε / 3) ≤ ENNReal.ofReal (ε / 5) :=
    (initialTail_mono X P h2δ_le_ρ le_rfl).trans (le_of_lt hTailρ)
  have h2δ_ε : ((2 * δ : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal ε := by
    have hδ_le : (δ : ℝ) ≤ ε / 4 := by
      have h1 : δ ≤ Real.toNNReal (ε / 4) := min_le_right _ _
      have h2 : ((δ : ℝ≥0) : ℝ) ≤ ((Real.toNNReal (ε / 4) : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 h1
      rwa [Real.coe_toNNReal _ (by positivity)] at h2
    rw [ENNReal.coe_nnreal_eq]
    apply ENNReal.ofReal_le_ofReal
    have hcast : ((2 * δ : ℝ≥0) : ℝ) = 2 * (δ : ℝ) := by push_cast; ring
    rw [hcast]
    linarith
  let η : ℝ := min (δ : ℝ) (ε / 5)
  have hηpos : 0 < η := lt_min (by exact_mod_cast hδpos) (by positivity)
  have hηδ : η ≤ (δ : ℝ) := min_le_left _ _
  have hηε5 : η ≤ ε / 5 := min_le_right _ _
  obtain ⟨J1, hJ1⟩ := exists_isSetIntegral h𝓕 hXsemi hAmeas
  obtain ⟨J2, hJ2⟩ := exists_isSetIntegral h𝓕 hXsemi hBmeas
  obtain ⟨nA, hnA⟩ := hAP J1 hJ1 η hηpos
  obtain ⟨nB, hnB⟩ := hBP J2 hJ2 η hηpos
  refine ⟨max nA nB, fun n hn ↦ ?_⟩
  have hnA' := le_trans (le_max_left _ _) hn
  have hnB' := le_trans (le_max_right _ _) hn
  have hN : (2 ^ n : ℕ) ≠ 0 := pow_ne_zero n two_ne_zero
  obtain ⟨a, ha, hdA, hiA⟩ := hnA n hnA'
  obtain ⟨b, hb, hdB, hiB⟩ := hnB n hnB'
  have hGrepr : gridSet T (2 ^ n) (fun j ↦ a j ∪ b j) =
      gridSet T (2 ^ n) a ∪ gridSet T (2 ^ n) b := (gridSet_union T (2 ^ n) a b).symm
  have hJ12 : IsSetIntegral 𝓕 P X (A ∪ B) (fun t ω ↦ J1 t ω + J2 t ω) :=
    IsSetIntegral.union_disjoint h𝓕 hAmeas hBmeas hJ1 hJ2 hAB
  have hind := IsSetIntegral.indistinguishable h𝓕 hXsemi hJ hJ12
  have haeJ : ∀ᵐ ω ∂P, J T ω = J1 T ω + J2 T ω := hind.mono fun ω h ↦ h T
  have hnullJ : P {ω | J T ω ≠ J1 T ω + J2 T ω} = 0 := by rwa [← ae_iff]
  let D1 : Set Ω := {ω | (δ : ℝ≥0∞) < setDuration T (symmDiff A (gridSet T (2 ^ n) a)) ω}
  let D2 : Set Ω := {ω | (δ : ℝ≥0∞) < setDuration T (symmDiff B (gridSet T (2 ^ n) b)) ω}
  have hD1 : P D1 ≤ ENNReal.ofReal (ε / 5) := by
    have hsub : D1 ⊆ {ω | ENNReal.ofReal η <
        setDuration T (symmDiff A (gridSet T (2 ^ n) a)) ω} := by
      intro ω hω
      simp only [D1, Set.mem_ofPred_eq] at hω
      have hle : ENNReal.ofReal η ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hηδ
      exact lt_of_le_of_lt (by simpa using hle) hω
    exact (measure_mono hsub).trans ((hdA).trans (ENNReal.ofReal_le_ofReal hηε5))
  have hD2 : P D2 ≤ ENNReal.ofReal (ε / 5) := by
    have hsub : D2 ⊆ {ω | ENNReal.ofReal η <
        setDuration T (symmDiff B (gridSet T (2 ^ n) b)) ω} := by
      intro ω hω
      simp only [D2, Set.mem_ofPred_eq] at hω
      have hle : ENNReal.ofReal η ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hηδ
      exact lt_of_le_of_lt (by simpa using hle) hω
    exact (measure_mono hsub).trans ((hdB).trans (ENNReal.ofReal_le_ofReal hηε5))
  have hdur : P {ω | ENNReal.ofReal ε < setDuration T
      (symmDiff (A ∪ B) (gridSet T (2 ^ n) (fun j ↦ a j ∪ b j))) ω} ≤ ENNReal.ofReal ε := by
    have hsub : {ω | ENNReal.ofReal ε < setDuration T
        (symmDiff (A ∪ B) (gridSet T (2 ^ n) (fun j ↦ a j ∪ b j))) ω} ⊆ D1 ∪ D2 := by
      intro ω hω
      by_contra h
      simp only [Set.mem_union, not_or] at h
      have hD1' : ¬ ((δ : ℝ≥0∞) <
          setDuration T (symmDiff A (gridSet T (2 ^ n) a)) ω) := by
        simpa only [D1, Set.mem_ofPred_eq] using h.1
      have hD2' : ¬ ((δ : ℝ≥0∞) <
          setDuration T (symmDiff B (gridSet T (2 ^ n) b)) ω) := by
        simpa only [D2, Set.mem_ofPred_eq] using h.2
      have h1 : setDuration T (symmDiff A (gridSet T (2 ^ n) a)) ω ≤ (δ : ℝ≥0∞) := le_of_not_gt hD1'
      have h2 : setDuration T (symmDiff B (gridSet T (2 ^ n) b)) ω ≤ (δ : ℝ≥0∞) := le_of_not_gt hD2'
      have hmono := setDuration_mono (T := T) (Set.union_symmDiff_union_subset (s := A) (t := B)
        (u := gridSet T (2 ^ n) a) (v := gridSet T (2 ^ n) b)) ω
      have hsum := (hmono.trans (setDuration_union_le T
        (symmDiff A (gridSet T (2 ^ n) a))
        (symmDiff B (gridSet T (2 ^ n) b)) ω)).trans (add_le_add h1 h2)
      have hsum' : setDuration T (symmDiff (A ∪ B) (gridSet T (2 ^ n) (fun j ↦ a j ∪ b j))) ω ≤
          ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
        rw [hGrepr]
        refine hsum.trans ?_
        rw [← ENNReal.coe_add]
        exact ENNReal.coe_le_coe.2 (le_of_eq (two_mul δ).symm)
      exact not_lt_of_ge (hsum'.trans h2δ_ε) hω
    calc
      P {ω | ENNReal.ofReal ε < setDuration T
          (symmDiff (A ∪ B) (gridSet T (2 ^ n) (fun j ↦ a j ∪ b j))) ω}
          ≤ P (D1 ∪ D2) := measure_mono hsub
      _ ≤ P D1 + P D2 := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5) := add_le_add hD1 hD2
      _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  have hint : P {ω | ε < ‖J T ω - gridIntegral X T (2 ^ n) (fun j ↦ a j ∪ b j) T ω‖} ≤
      ENNReal.ofReal ε := by
    let E1 : Set Ω := {ω | ε / 3 < ‖J1 T ω - gridIntegral X T (2 ^ n) a T ω‖}
    let E2 : Set Ω := {ω | ε / 3 < ‖J2 T ω - gridIntegral X T (2 ^ n) b T ω‖}
    let Hset : Set Ω := {ω | setDuration T
        (gridSet T (2 ^ n) (fun j ↦ a j ∩ b j)) ω ≤ ((2 * δ : ℝ≥0) : ℝ≥0∞) ∧
      ε / 3 < ‖gridIntegral X T (2 ^ n) (fun j ↦ a j ∩ b j) T ω‖}
    have hE1 : P E1 ≤ ENNReal.ofReal (ε / 5) := by
      have hsub : E1 ⊆ {ω | η < ‖J1 T ω - gridIntegral X T (2 ^ n) a T ω‖} := by
        intro ω hω
        simp only [E1, Set.mem_ofPred_eq] at hω
        exact lt_of_le_of_lt (by linarith) hω
      exact (measure_mono hsub).trans ((hiA).trans (ENNReal.ofReal_le_ofReal hηε5))
    have hE2 : P E2 ≤ ENNReal.ofReal (ε / 5) := by
      have hsub : E2 ⊆ {ω | η < ‖J2 T ω - gridIntegral X T (2 ^ n) b T ω‖} := by
        intro ω hω
        simp only [E2, Set.mem_ofPred_eq] at hω
        exact lt_of_le_of_lt (by linarith) hω
      exact (measure_mono hsub).trans ((hiB).trans (ENNReal.ofReal_le_ofReal hηε5))
    have hH : P Hset ≤ ENNReal.ofReal (ε / 5) := by
      have hmeas : ∀ j : Fin (2 ^ n),
          MeasurableSet[𝓕 (gridTime T (2 ^ n) (j : ℕ))] (a j ∩ b j) :=
        fun j ↦ (ha j).inter (hb j)
      have := measure_setDuration_le_and_lt_norm_gridIntegral_le_initialTail (E := EuclideanSpace ℝ (Fin d))
        (P := P) hX hmeas (2 * δ) (ε / 3)
      exact this.trans hTailBound
    have hdecomp (ω : Ω) :
        (J1 T ω + J2 T ω) - gridIntegral X T (2 ^ n) (fun j ↦ a j ∪ b j) T ω =
          (J1 T ω - gridIntegral X T (2 ^ n) a T ω) +
            (J2 T ω - gridIntegral X T (2 ^ n) b T ω) +
              gridIntegral X T (2 ^ n) (fun j ↦ a j ∩ b j) T ω := by
      rw [gridIntegral_self_union_inter (X := X) T (2 ^ n) a b ω]
      module
    have hE3sub : {ω | ε / 3 < ‖gridIntegral X T (2 ^ n) (fun j ↦ a j ∩ b j) T ω‖} ⊆
        D1 ∪ D2 ∪ Hset := by
      intro ω hω
      by_cases hD : ω ∈ D1 ∪ D2
      · exact Or.inl hD
      · right
        simp only [Set.mem_union, not_or] at hD
        have hD1' : ¬ ((δ : ℝ≥0∞) <
            setDuration T (symmDiff A (gridSet T (2 ^ n) a)) ω) := by
          simpa only [D1, Set.mem_ofPred_eq] using hD.1
        have hD2' : ¬ ((δ : ℝ≥0∞) <
            setDuration T (symmDiff B (gridSet T (2 ^ n) b)) ω) := by
          simpa only [D2, Set.mem_ofPred_eq] using hD.2
        have h1 : setDuration T (symmDiff A (gridSet T (2 ^ n) a)) ω ≤ (δ : ℝ≥0∞) := le_of_not_gt hD1'
        have h2 : setDuration T (symmDiff B (gridSet T (2 ^ n) b)) ω ≤ (δ : ℝ≥0∞) := le_of_not_gt hD2'
        have hGinter : gridSet T (2 ^ n) (fun j ↦ a j ∩ b j) =
            gridSet T (2 ^ n) a ∩ gridSet T (2 ^ n) b :=
          (gridSet_inter T (2 ^ n) a b).symm
        have hdurInt : setDuration T (gridSet T (2 ^ n) (fun j ↦ a j ∩ b j)) ω ≤
            ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
          rw [hGinter]
          have hmono := setDuration_mono (T := T) (inter_subset_symmDiff_of_disjoint
            (A := A) (B := B) (G := gridSet T (2 ^ n) a)
            (K := gridSet T (2 ^ n) b) hAB) ω
          have hsum := (hmono.trans (setDuration_union_le T
            (symmDiff A (gridSet T (2 ^ n) a))
            (symmDiff B (gridSet T (2 ^ n) b)) ω)).trans (add_le_add h1 h2)
          refine hsum.trans ?_
          rw [← ENNReal.coe_add]
          exact ENNReal.coe_le_coe.2 (le_of_eq (two_mul δ).symm)
        exact show ω ∈ Hset from ⟨hdurInt, hω⟩
    have hsubMain : {ω | ε < ‖J T ω - gridIntegral X T (2 ^ n) (fun j ↦ a j ∪ b j) T ω‖} ⊆
        E1 ∪ E2 ∪ Hset ∪ D1 ∪ D2 ∪ {ω | J T ω ≠ J1 T ω + J2 T ω} := by
      intro ω hω
      by_cases hneq : J T ω = J1 T ω + J2 T ω
      · have h12 : ε < ‖(J1 T ω + J2 T ω) -
            gridIntegral X T (2 ^ n) (fun j ↦ a j ∪ b j) T ω‖ := by
          simpa [hneq] using hω
        have hthree : ¬ (‖J1 T ω - gridIntegral X T (2 ^ n) a T ω‖ ≤ ε / 3 ∧
            ‖J2 T ω - gridIntegral X T (2 ^ n) b T ω‖ ≤ ε / 3 ∧
            ‖gridIntegral X T (2 ^ n) (fun j ↦ a j ∩ b j) T ω‖ ≤ ε / 3) := by
          rintro ⟨h1, h2, h3⟩
          have hsum : ‖(J1 T ω + J2 T ω) -
              gridIntegral X T (2 ^ n) (fun j ↦ a j ∪ b j) T ω‖ ≤
              ‖J1 T ω - gridIntegral X T (2 ^ n) a T ω‖ +
              ‖J2 T ω - gridIntegral X T (2 ^ n) b T ω‖ +
              ‖gridIntegral X T (2 ^ n) (fun j ↦ a j ∩ b j) T ω‖ := by
            rw [hdecomp ω]
            calc
              ‖(J1 T ω - gridIntegral X T (2 ^ n) a T ω) +
                    (J2 T ω - gridIntegral X T (2 ^ n) b T ω) +
                    gridIntegral X T (2 ^ n) (fun j ↦ a j ∩ b j) T ω‖
                  ≤ ‖(J1 T ω - gridIntegral X T (2 ^ n) a T ω) +
                      (J2 T ω - gridIntegral X T (2 ^ n) b T ω)‖ +
                      ‖gridIntegral X T (2 ^ n) (fun j ↦ a j ∩ b j) T ω‖ :=
                    norm_add_le _ _
              _ ≤ _ := by
                gcongr
                exact norm_add_le _ _
          linarith
        by_cases h1 : ε / 3 < ‖J1 T ω - gridIntegral X T (2 ^ n) a T ω‖
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
        · by_cases h2 : ε / 3 < ‖J2 T ω - gridIntegral X T (2 ^ n) b T ω‖
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
          · have h3 : ε / 3 < ‖gridIntegral X T (2 ^ n) (fun j ↦ a j ∩ b j) T ω‖ := by
              by_contra h3
              exact hthree ⟨le_of_not_gt h1, le_of_not_gt h2, le_of_not_gt h3⟩
            have hmem := hE3sub h3
            rcases hmem with hD | hH
            · rcases hD with hD1 | hD2
              · exact Or.inl (Or.inl (Or.inr hD1))
              · exact Or.inl (Or.inr hD2)
            · exact Or.inl (Or.inl (Or.inl (Or.inr hH)))
      · exact Or.inr hneq
    let Nset : Set Ω := {ω | J T ω ≠ J1 T ω + J2 T ω}
    have hNset : P Nset = 0 := hnullJ
    calc
      P {ω | ε < ‖J T ω - gridIntegral X T (2 ^ n) (fun j ↦ a j ∪ b j) T ω‖}
          ≤ P (E1 ∪ E2 ∪ Hset ∪ D1 ∪ D2 ∪ Nset) := measure_mono hsubMain
      _ ≤ P (E1 ∪ E2 ∪ Hset ∪ D1 ∪ D2) + P Nset := measure_union_le _ _
      _ = P (E1 ∪ E2 ∪ Hset ∪ D1 ∪ D2) := by rw [hNset, add_zero]
      _ ≤ P (E1 ∪ E2 ∪ Hset ∪ D1) + P D2 := measure_union_le _ _
      _ ≤ P (E1 ∪ E2 ∪ Hset) + P D1 + P D2 := by
        gcongr
        exact measure_union_le _ _
      _ ≤ P (E1 ∪ E2) + P Hset + P D1 + P D2 := by
        gcongr
        exact measure_union_le _ _
      _ ≤ P E1 + P E2 + P Hset + P D1 + P D2 := by
        gcongr
        exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5) +
            ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5) := by
        gcongr
      _ ≤ ENNReal.ofReal ε := add_five_ofReal_div_five_le ε
  refine ⟨fun j ↦ a j ∪ b j, fun j ↦ (ha j).union (hb j), ?_, hint⟩
  · simpa only [hGrepr] using hdur

/-- The Euclidean norm is bounded by the sum of the absolute values of the coordinates. -/
private lemma euclidean_norm_le_sum_abs {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, |v i| := by
  classical
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, |v i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin d, |v i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterms : ∑ i : Fin d, (v i) ^ 2 ≤
        ∑ i : Fin d, |v i| * (∑ j : Fin d, |v j|) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hvi : (v i) ^ 2 = |v i| * |v i| := by
        rw [← sq_abs, sq]
      rw [hvi]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i))
        (abs_nonneg (v i))
    calc
      ∑ i : Fin d, (v i) ^ 2 ≤ ∑ i : Fin d, |v i| * (∑ j : Fin d, |v j|) := hterms
      _ = (∑ i : Fin d, |v i|) * (∑ j : Fin d, |v j|) := by rw [Finset.sum_mul]
      _ = (∑ i : Fin d, |v i|) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg v) hsum_nonneg).1 hsq

/-- The indicators of the finite initial unions tend pointwise to the indicator of the union. -/
private lemma tendsto_indicator_iUnion_range {α : Type*} (A : ℕ → Set α) (x : α) :
    Tendsto (fun k : ℕ ↦ (⋃ i ∈ Set.Iio k, A i).indicator (fun _ : α ↦ (1 : ℝ)) x) atTop
      (𝓝 ((⋃ i, A i).indicator (fun _ : α ↦ (1 : ℝ)) x)) := by
  have hmono : Monotone fun k : ℕ ↦ ⋃ i ∈ Set.Iio k, A i := fun k l hkl ↦
    Set.biUnion_subset_biUnion_left (Set.Iio_subset_Iio hkl)
  have hU : ⋃ k : ℕ, ⋃ i ∈ Set.Iio k, A i = ⋃ i, A i := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop]
    exact ⟨fun ⟨_, i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨i + 1, i, i.lt_succ_self, h⟩⟩
  rw [← hU]
  exact (hmono.tendsto_indicator _ _ x).mono_right (pure_le_nhds _)

/-- For a decreasing sequence of predictable sets with empty intersection, the durations tend to `0`
pointwise. -/
private lemma tendsto_setDuration_of_antitone {𝓕 : Filtration ℝ≥0 m} {T : ℝ≥0}
    {A : ℕ → Set (ℝ≥0 × Ω)} (hmeas : ∀ k, MeasurableSet[𝓕.predictable] (A k))
    (hanti : Antitone A) (hinter : ⋂ k, A k = ∅) (ω : Ω) :
    Tendsto (fun k ↦ setDuration T (A k) ω) atTop (𝓝 0) := by
  let S : ℕ → Set ℝ≥0 := fun k ↦ {s : ℝ≥0 | s ≤ T ∧ (s, ω) ∈ A k}
  have hSmeas : ∀ k, MeasurableSet (S k) := by
    intro k
    have hprod : MeasurableSet (A k) := predictable_le_prod 𝓕 (A k) (hmeas k)
    have hslice : MeasurableSet {s : ℝ≥0 | (s, ω) ∈ A k} :=
      hprod.preimage (measurable_prodMk_right (y := ω))
    exact measurableSet_Iic.inter hslice
  have hSanti : Antitone S := fun i j hij s hs ↦ ⟨hs.1, hanti hij hs.2⟩
  have hSinter : (⋂ k, S k) = ∅ := by
    ext s
    simp only [S, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    constructor
    · intro hs
      have hmem : (s, ω) ∈ (⋂ k, A k) := Set.mem_iInter.2 fun k ↦ (hs k).2
      rw [hinter] at hmem
      exact hmem
    · intro h
      exact h.elim
  have hSfinite : ∃ k, lebesgueNNReal (S k) ≠ ⊤ := by
    refine ⟨0, ?_⟩
    have hle : lebesgueNNReal (S 0) ≤ lebesgueNNReal (Set.Iic T) :=
      measure_mono fun s hs ↦ hs.1
    rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic] at hle
    exact ne_top_of_le_ne_top (ENNReal.coe_ne_top) hle
  have hlim := tendsto_measure_iInter_atTop (μ := lebesgueNNReal) (s := S)
    (fun k ↦ (hSmeas k).nullMeasurableSet) hSanti hSfinite
  have hzero : lebesgueNNReal (⋂ k, S k) = 0 := by rw [hSinter, measure_empty]
  rw [hzero] at hlim
  simpa only [S, setDuration, Function.comp_def] using hlim

/-- For a decreasing sequence of predictable sets with empty intersection, the probabilities of
large durations tend to `0`. -/
private lemma tendsto_measure_lt_setDuration_of_antitone {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℝ≥0} {A : ℕ → Set (ℝ≥0 × Ω)}
    (hmeas : ∀ k, MeasurableSet[𝓕.predictable] (A k))
    (hanti : Antitone A) (hinter : ⋂ k, A k = ∅) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ENNReal.ofReal ε < setDuration T (A k) ω}) atTop (𝓝 0) := by
  let E : ℕ → Set Ω := fun k ↦ {ω | ENNReal.ofReal ε < setDuration T (A k) ω}
  have hEmeas : ∀ k, NullMeasurableSet (E k) P := fun k ↦
    (measurableSet_lt measurable_const (measurable_setDuration (hmeas k))).nullMeasurableSet
  have hEanti : Antitone E := fun i j hij ω hω ↦
    lt_of_lt_of_le hω (setDuration_mono (hanti hij) ω)
  have hEinter : (⋂ k, E k) = ∅ := by
    ext ω
    simp only [E, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    constructor
    · intro h
      have hlim := tendsto_setDuration_of_antitone (𝓕 := 𝓕) (T := T) hmeas hanti hinter ω
      have hge : ENNReal.ofReal ε ≤ 0 :=
        ge_of_tendsto hlim (Eventually.of_forall fun k ↦ le_of_lt (h k))
      exact (not_lt_of_ge hge) (ENNReal.ofReal_pos.mpr hε)
    · intro h
      exact h.elim
  have hlim := tendsto_measure_iInter_atTop (μ := P) (s := E) hEmeas hEanti
    ⟨0, measure_ne_top P _⟩
  have hzero : P (⋂ k, E k) = 0 := by rw [hEinter, measure_empty]
  rw [hzero] at hlim
  simpa only [E, Function.comp_def] using hlim

/-- A countable disjoint union of grid approximable subsets of `(0, T] × Ω` is grid approximable. -/
private lemma isGridApproximable_iUnion {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0}
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {f : ℕ → Set (ℝ≥0 × Ω)}
    (hdisj : Pairwise fun i j ↦ Disjoint (f i) (f j))
    (hmeas : ∀ i, MeasurableSet[𝓕.predictable] (f i))
    (hAP : ∀ i, IsGridApproximable 𝓕 P X T (f i ∩ Set.Ioc 0 T ×ˢ Set.univ)) :
    IsGridApproximable 𝓕 P X T ((⋃ i, f i) ∩ Set.Ioc 0 T ×ˢ Set.univ) := by
  classical
  let Full : Set (ℝ≥0 × Ω) := Set.Ioc 0 T ×ˢ Set.univ
  let A0 : Set (ℝ≥0 × Ω) := (⋃ i, f i) ∩ Full
  let Ai : ℕ → Set (ℝ≥0 × Ω) := fun i ↦ f i ∩ Full
  let B : ℕ → Set (ℝ≥0 × Ω) := fun k ↦ ⋃ i ∈ Set.Iio k, Ai i
  have hFullMeas : MeasurableSet[𝓕.predictable] Full :=
    measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
  have hA0eq : A0 = (⋃ i, f i) ∩ Set.Ioc 0 T ×ˢ Set.univ := by
    simp [A0, Full]
  have hAiUnion : A0 = ⋃ i, Ai i := by
    ext x
    simp only [A0, Ai, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi⟩, hfull⟩
      exact ⟨i, hi, hfull⟩
    · rintro ⟨i, hi, hfull⟩
      exact ⟨⟨i, hi⟩, hfull⟩
  have hA0meas : MeasurableSet[𝓕.predictable] A0 :=
    (MeasurableSet.iUnion hmeas).inter hFullMeas
  have hAimeas : ∀ i, MeasurableSet[𝓕.predictable] (Ai i) :=
    fun i ↦ (hmeas i).inter hFullMeas
  have hB_succ (k : ℕ) : B (k + 1) = B k ∪ Ai k := by
    ext x
    simp only [B, Set.mem_iUnion, Set.mem_Iio, exists_prop, Set.mem_union, Nat.lt_succ_iff]
    constructor
    · rintro ⟨i, hi, hx⟩
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, hx⟩
      · exact Or.inr hx
    · rintro (⟨i, hi, hx⟩ | hx)
      · exact ⟨i, hi.le, hx⟩
      · exact ⟨k, le_rfl, hx⟩
  have hBmeas : ∀ k, MeasurableSet[𝓕.predictable] (B k) := by
    intro k
    induction k with
    | zero =>
      have h0 : B 0 = ∅ := by ext x; simp [B]
      rw [h0]
      exact @MeasurableSet.empty (ℝ≥0 × Ω) 𝓕.predictable
    | succ k ih =>
      rw [hB_succ k]
      exact ih.union (hAimeas k)
  have hBmono : Monotone B := by
    intro i j hij x hx
    simp only [B, Set.mem_iUnion, Set.mem_Iio, exists_prop] at hx ⊢
    obtain ⟨l, hl, hxl⟩ := hx
    exact ⟨l, hl.trans_le hij, hxl⟩
  have hBfull : ∀ k, B k ⊆ Full := by
    intro k
    induction k with
    | zero => intro x hx; simp [B] at hx
    | succ k ih =>
      rw [hB_succ k]
      exact Set.union_subset ih (fun x hx ↦ hx.2)
  have hAifull : ∀ i, Ai i ⊆ Full := fun i x hx ↦ hx.2
  have hB_disj : ∀ k, Disjoint (B k) (Ai k) := by
    intro k
    rw [Set.disjoint_left]
    intro x hxB hxk
    simp only [B, Set.mem_iUnion, Set.mem_Iio, exists_prop] at hxB
    obtain ⟨i, hik, hxfi, -⟩ := hxB
    have hne : i ≠ k := Nat.ne_of_lt hik
    exact Set.disjoint_left.1 (hdisj hne) hxfi hxk.1
  have hBAP : ∀ k, IsGridApproximable 𝓕 P X T (B k) := by
    intro k
    induction k with
    | zero =>
      have h0 : B 0 = ∅ := by ext x; simp [B]
      rw [h0]
      exact isGridApproximable_empty h𝓕 T hXsemi
    | succ k ih =>
      rw [hB_succ k]
      exact isGridApproximable_union h𝓕 hX hXc hXsemi
        (hBmeas k) (hAimeas k) (hB_disj k) ih (hAP k)
  have hBsubsetA : ∀ k, B k ⊆ A0 := by
    intro k x hx
    simp only [B, Set.mem_iUnion, Set.mem_Iio, exists_prop] at hx
    obtain ⟨i, -, hfi, hfull⟩ := hx
    exact ⟨Set.mem_iUnion.2 ⟨i, hfi⟩, hfull⟩
  have hUnionB : (⋃ k, B k) = A0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      simp only [B, Set.mem_iUnion, Set.mem_Iio, exists_prop] at hk
      obtain ⟨i, -, hfi, hfull⟩ := hk
      exact show x ∈ A0 from ⟨Set.mem_iUnion.2 ⟨i, hfi⟩, hfull⟩
    · intro hx
      change x ∈ (⋃ i, f i) ∩ Full at hx
      rcases hx with ⟨hxA, hfull⟩
      obtain ⟨i, hfi⟩ := Set.mem_iUnion.1 hxA
      have hmemB : x ∈ B (i + 1) := by
        simp only [B, Set.mem_iUnion, Set.mem_Iio, exists_prop]
        exact ⟨i, Nat.lt_succ_self i, hfi, hfull⟩
      exact Set.mem_iUnion.2 ⟨i + 1, hmemB⟩
  choose K hK using fun k ↦ exists_isSetIntegral h𝓕 hXsemi (hBmeas k)
  rw [← hA0eq]
  refine isGridApproximable_of_approx (A := A0) ?_
  intro J hJ δ hδ
  have hCmeas : ∀ k, MeasurableSet[𝓕.predictable] (A0 \ B k) :=
    fun k ↦ hA0meas.diff (hBmeas k)
  have hCanti : Antitone fun k ↦ A0 \ B k :=
    fun i j hij x hx ↦ ⟨hx.1, fun hxj ↦ hx.2 (hBmono hij hxj)⟩
  have hCinter : (⋂ k, A0 \ B k) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false]
    constructor
    · intro h
      have hxA : x ∈ (⋃ k, B k) := by rw [hUnionB]; exact (h 0).1
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.1 hxA
      exact (h k).2 hxk
    · intro h
      exact h.elim
  have hdur_lim := tendsto_measure_lt_setDuration_of_antitone (P := P) (T := T)
    hCmeas hCanti hCinter hδ
  have hdur_ev : ∀ᶠ k : ℕ in atTop,
      P {ω | ENNReal.ofReal δ < setDuration T (A0 \ B k) ω} < ENNReal.ofReal δ :=
    hdur_lim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  obtain ⟨k_dur, hk_dur⟩ := eventually_atTop.1 hdur_ev
  have hrun (i : Fin d) : TendstoInMeasure P
      (fun k ω ↦ runningSup (fun s ω ↦ K k s ω i - J s ω i) T ω) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_runningSup_sub_predictableIntegral_of_ae_bounded h𝓕
      (X := fun t ω ↦ X t ω i)
      (U := fun s ω ↦ A0.indicator (fun _ ↦ (1 : ℝ)) (s, ω))
      (Z := fun t ω ↦ J t ω i)
      (W := fun k s ω ↦ (B k).indicator (fun _ ↦ (1 : ℝ)) (s, ω))
      (Y := fun k t ω ↦ K k t ω i)
      (fun k ↦ hK k i) (hJ i) ?_ ?_
    · filter_upwards with ω
      refine ⟨1, fun k s _ _ ↦ ?_⟩
      by_cases hmem : (s, ω) ∈ B k
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
    · filter_upwards with ω s _ _
      have h := tendsto_indicator_iUnion_range Ai (s, ω)
      simpa only [B, Ai, hAiUnion] using h
  let θ : ℝ := δ / ((d : ℝ) + 1)
  have hθpos : 0 < θ := by
    simp only [θ]
    positivity
  have hprob_i (i : Fin d) : ∀ᶠ k : ℕ in atTop,
      P {ω | ENNReal.ofReal θ ≤ runningSup (fun s ω ↦ K k s ω i - J s ω i) T ω} <
        ENNReal.ofReal θ := by
    have hTi := (Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_iff
      (fun k ω ↦ runningSup (fun s ω ↦ K k s ω i - J s ω i) T ω)).1 (hrun i)
      (ENNReal.ofReal θ) (ENNReal.ofReal_pos.mpr hθpos)
    exact hTi.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hθpos))
  have hprob_all : ∀ᶠ k : ℕ in atTop, ∀ i : Fin d,
      P {ω | ENNReal.ofReal θ ≤ runningSup (fun s ω ↦ K k s ω i - J s ω i) T ω} <
        ENNReal.ofReal θ := by
    rw [Filter.eventually_all]
    exact hprob_i
  obtain ⟨k_int, hk_int⟩ := eventually_atTop.1 hprob_all
  let k := max k_dur k_int
  have hkd := hk_dur k (le_max_left _ _)
  have hki := hk_int k (le_max_right _ _)
  refine ⟨B k, hBAP k, K k, hK k, ?_, ?_⟩
  · have hkeq : symmDiff A0 (B k) = A0 \ B k := symmDiff_of_ge (hBsubsetA k)
    have hset : {ω | ENNReal.ofReal δ < setDuration T (symmDiff A0 (B k)) ω} =
        {ω | ENNReal.ofReal δ < setDuration T (A0 \ B k) ω} := by
      ext ω
      rw [hkeq]
    rw [hset]
    exact le_of_lt hkd
  · have hsub : {ω | δ < ‖J T ω - K k T ω‖} ⊆
        ⋃ i : Fin d, {ω | ENNReal.ofReal θ ≤
          runningSup (fun s ω ↦ K k s ω i - J s ω i) T ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      rw [norm_sub_rev] at hω
      have hnorm := euclidean_norm_le_sum_abs (K k T ω - J T ω)
      have hex : ∃ i : Fin d, θ < |(K k T ω - J T ω) i| := by
        by_contra hno
        have hno' : ∀ i : Fin d, |(K k T ω - J T ω) i| ≤ θ :=
          fun i ↦ le_of_not_gt fun hi ↦ hno ⟨i, hi⟩
        have hsum_le : ∑ i : Fin d, |(K k T ω - J T ω) i| ≤ (d : ℝ) * θ := by
          calc
            ∑ i : Fin d, |(K k T ω - J T ω) i| ≤ ∑ _ : Fin d, θ :=
              Finset.sum_le_sum fun i _ ↦ hno' i
            _ = (d : ℝ) * θ := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hdθ_lt : (d : ℝ) * θ < δ := by
          simp only [θ]
          have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
          rw [← mul_div_assoc, div_lt_iff₀ hd1]
          nlinarith [hδ]
        linarith
      obtain ⟨i, hi⟩ := hex
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      simp only [Set.mem_ofPred_eq]
      have h1 : ENNReal.ofReal θ < ‖(K k T ω - J T ω) i‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hθpos.le).2 hi
      have h2 : ‖(K k T ω - J T ω) i‖ₑ ≤
          runningSup (fun s ω ↦ K k s ω i - J s ω i) T ω := by
        simp only [runningSup]
        exact le_iSup₂ (f := fun s (_ : s ≤ T) ↦ ‖K k s ω i - J s ω i‖ₑ) T le_rfl
      exact h1.le.trans h2
    have hsum_bound : ∑ i : Fin d,
        P {ω | ENNReal.ofReal θ ≤ runningSup (fun s ω ↦ K k s ω i - J s ω i) T ω} ≤
        ENNReal.ofReal δ := by
      calc
        ∑ i : Fin d, P {ω | ENNReal.ofReal θ ≤
            runningSup (fun s ω ↦ K k s ω i - J s ω i) T ω}
            ≤ ∑ _ : Fin d, ENNReal.ofReal θ := Finset.sum_le_sum fun i _ ↦ (hki i).le
        _ = (d : ℝ≥0∞) * ENNReal.ofReal θ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal δ := by
          simp only [θ]
          rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
          rw [← mul_div_assoc, div_le_iff₀ hd1]
          nlinarith [hδ]
    calc
      P {ω | δ < ‖J T ω - K k T ω‖}
          ≤ P (⋃ i : Fin d, {ω | ENNReal.ofReal θ ≤
              runningSup (fun s ω ↦ K k s ω i - J s ω i) T ω}) := measure_mono hsub
      _ ≤ ∑' i : Fin d, P {ω | ENNReal.ofReal θ ≤
              runningSup (fun s ω ↦ K k s ω i - J s ω i) T ω} := measure_iUnion_le _
      _ = ∑ i : Fin d, P {ω | ENNReal.ofReal θ ≤
              runningSup (fun s ω ↦ K k s ω i - J s ω i) T ω} := tsum_fintype _
      _ ≤ ENNReal.ofReal δ := hsum_bound

/-- Grid approximability of a set restricted to `(0, T] × Ω` implies grid approximability of the
set. -/
private lemma isGridApproximable_of_restrictIoc {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0}
    {A : Set (ℝ≥0 × Ω)} (hAmeas : MeasurableSet[𝓕.predictable] A)
    (hAP : IsGridApproximable 𝓕 P X T (A ∩ (Set.Ioc 0 T ×ˢ Set.univ))) :
    IsGridApproximable 𝓕 P X T A := by
  classical
  intro J hJ ε hε
  have hJstop : IsSetIntegral 𝓕 P X (A ∩ (Set.Ioc 0 T ×ˢ Set.univ))
      (stoppedProcess J (fun _ ↦ (T : WithTop ℝ≥0))) :=
    IsSetIntegral.restrictIoc h𝓕 hAmeas hJ
  obtain ⟨n₀, hn₀⟩ := hAP (stoppedProcess J (fun _ ↦ (T : WithTop ℝ≥0))) hJstop ε hε
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨a, ha, hd, hi⟩ := hn₀ n hn
  have hN : (2 ^ n : ℕ) ≠ 0 := pow_ne_zero n two_ne_zero
  have hGsub : gridSet T (2 ^ n) a ⊆ Set.Ioc 0 T ×ˢ Set.univ :=
    gridSet_subset_Ioc T a
  have hsymm_dur : setDuration T (symmDiff A (gridSet T (2 ^ n) a)) =
      setDuration T (symmDiff (A ∩ (Set.Ioc 0 T ×ˢ Set.univ)) (gridSet T (2 ^ n) a)) := by
    funext ω
    have h1 : (symmDiff A (gridSet T (2 ^ n) a)) ∩ (Set.Ioc 0 T ×ˢ Set.univ) =
        symmDiff (A ∩ (Set.Ioc 0 T ×ˢ Set.univ)) (gridSet T (2 ^ n) a) := by
      ext x
      by_cases hx : x ∈ Set.Ioc 0 T ×ˢ Set.univ
      · by_cases hA : x ∈ A <;> by_cases hG : x ∈ gridSet T (2 ^ n) a <;>
          simp [symmDiff, hx, hA, hG]
      · have hxG : x ∉ gridSet T (2 ^ n) a := fun h ↦ hx (hGsub h)
        have hxAF : x ∉ A ∩ (Set.Ioc 0 T ×ˢ Set.univ) := fun h ↦ hx h.2
        simp [symmDiff, hx, hxG, hxAF]
    have hrest := setDuration_restrictIoc T (symmDiff A (gridSet T (2 ^ n) a)) ω
    rw [h1] at hrest
    exact hrest.symm
  refine ⟨a, ha, ?_, ?_⟩
  · rw [hsymm_dur]
    exact hd
  · have hstopT : ∀ ω, stoppedProcess J (fun _ ↦ (T : WithTop ℝ≥0)) T ω = J T ω := by
      intro ω
      exact stoppedProcess_eq_of_le (u := J) (τ := fun _ ↦ (T : WithTop ℝ≥0)) (i := T)
        (ω := ω) le_rfl
    have hset : {ω | ε < ‖stoppedProcess J (fun _ ↦ (T : WithTop ℝ≥0)) T ω -
        gridIntegral X T (2 ^ n) a T ω‖} =
        {ω | ε < ‖J T ω - gridIntegral X T (2 ^ n) a T ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [hstopT ω]
    rw [← hset]
    exact hi

/-- Every predictable set is grid approximable. -/
private lemma isGridApproximable_of_predictable {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0}
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet[𝓕.predictable] A) :
    IsGridApproximable 𝓕 P X T A := by
  classical
  let Full : Set (ℝ≥0 × Ω) := Set.Ioc 0 T ×ˢ Set.univ
  have hFullMeas : MeasurableSet[𝓕.predictable] Full :=
    measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
  let Gen : Set (Set (ℝ≥0 × Ω)) :=
    {B | ∃ A : Set Ω, MeasurableSet[𝓕 0] A ∧ B = Set.univ ×ˢ A} ∪
      {B | ∃ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A ∧ B = Set.Ioi t ×ˢ A}
  have hgen : 𝓕.predictable = MeasurableSpace.generateFrom Gen :=
    predictable_eq_generateFrom_prod 𝓕
  have hpi : IsPiSystem Gen := isPiSystem_predictable_generators 𝓕
  have hC : IsGridApproximable 𝓕 P X T (A ∩ Full) := by
    refine @MeasurableSpace.induction_on_inter (ℝ≥0 × Ω) 𝓕.predictable
      (fun B _ ↦ IsGridApproximable 𝓕 P X T (B ∩ Full)) Gen hgen hpi ?_ ?_ ?_ ?_ A hA
    · show IsGridApproximable 𝓕 P X T (∅ ∩ Full)
      rw [Set.empty_inter]
      exact isGridApproximable_empty h𝓕 T hXsemi
    · intro t ht
      rcases ht with ⟨F, hF, rfl⟩ | ⟨s, F, hF, rfl⟩
      · have heq : (Set.univ ×ˢ F) ∩ Full = Set.Ioc 0 T ×ˢ F := by
          ext ⟨u, ω⟩
          simp only [Full, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, true_and,
            Set.mem_Ioc]
          tauto
        rw [heq]
        exact isGridApproximable_Ioc_prod h𝓕 hX hXsemi hF
      · have heq : (Set.Ioi s ×ˢ F) ∩ Full = Set.Ioc s T ×ˢ F := by
          ext ⟨u, ω⟩
          simp only [Full, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioc,
            Set.mem_univ, and_true]
          constructor
          · rintro ⟨⟨hsu, hω⟩, -, huT⟩
            exact ⟨⟨hsu, huT⟩, hω⟩
          · rintro ⟨⟨hsu, huT⟩, hω⟩
            have h0u : (0 : ℝ≥0) < u := (show (0 : ℝ≥0) ≤ s from zero_le).trans_lt hsu
            exact ⟨⟨hsu, hω⟩, h0u, huT⟩
        rw [heq]
        exact isGridApproximable_Ioc_prod h𝓕 hX hXsemi hF
    · intro t htm hCt
      have hEq : tᶜ ∩ Full = Full \ (t ∩ Full) := by
        ext x
        constructor
        · intro hx
          exact ⟨hx.2, fun h ↦ hx.1 h.1⟩
        · intro hx
          exact ⟨fun h ↦ hx.2 ⟨h, hx.1⟩, hx.1⟩
      rw [hEq]
      exact isGridApproximable_compl h𝓕 (fun x hx ↦ hx.2) (htm.inter hFullMeas) hCt hXsemi
    · intro f hdisj hfm ih
      exact isGridApproximable_iUnion h𝓕 hX hXc hXsemi hdisj hfm ih
  exact isGridApproximable_of_restrictIoc h𝓕 hA hC

/-- Step for [kallenberg2021], Theorem 27.16, approximation of a predictable set by sets on a grid:
for every positive `ε` and all large dyadic orders `2^n`, a predictable set `A` has a grid set `G`
of order `2^n` such that `P(|A ∆ G| > ε) ≤ ε` and `P(‖J_T - J^G_T‖ > ε) ≤ ε`, for every version `J`
of the integral over `A`. -/
theorem exists_gridSet_approx {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0}
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet[𝓕.predictable] A)
    (J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hJ : IsSetIntegral 𝓕 P X A J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ a : Fin (2 ^ n) → Set Ω,
      (∀ j : Fin (2 ^ n), MeasurableSet[𝓕 (gridTime T (2 ^ n) (j : ℕ))] (a j)) ∧
      P {ω | ENNReal.ofReal ε < setDuration T (symmDiff A (gridSet T (2 ^ n) a)) ω} ≤
        ENNReal.ofReal ε ∧
      P {ω | ε < ‖J T ω - gridIntegral X T (2 ^ n) a T ω‖} ≤ ENNReal.ofReal ε :=
  isGridApproximable_of_predictable h𝓕 hX hXc hXsemi hA J hJ ε hε

end Kallenberg.Internal.StochasticIntegrators
