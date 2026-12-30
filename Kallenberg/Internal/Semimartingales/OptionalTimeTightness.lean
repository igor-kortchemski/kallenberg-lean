/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum

/-! # Tightness at optional times, and an integrable multiple

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.Tightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

section Tightness

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

open Classical in
/-- The first time in a nonempty finite set at which a process exceeds a level, defaulting to
the largest time in the set. -/
private noncomputable def finiteFirstHit {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (n : ℝ)
    (F : Finset ℝ≥0) (hF : F.Nonempty) (ω : Ω) : ℝ≥0 :=
  if h : (F.filter fun t ↦ n < ‖X t ω‖).Nonempty then
    (F.filter fun t ↦ n < ‖X t ω‖).min' h
  else F.max' hF

/-- The finite first-exit time takes a value in the given time set. -/
private lemma finiteFirstHit_mem {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {n : ℝ}
    {F : Finset ℝ≥0} {hF : F.Nonempty} {ω : Ω} :
    finiteFirstHit X n F hF ω ∈ F := by
  classical
  unfold finiteFirstHit
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact Finset.max'_mem _ hF

/-- The first exit is no later than any time in the set where the level is exceeded. -/
private lemma finiteFirstHit_le_of_mem {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {n : ℝ}
    {F : Finset ℝ≥0} {hF : F.Nonempty} {ω : Ω} {t : ℝ≥0}
    (ht : t ∈ F) (hnt : n < ‖X t ω‖) : finiteFirstHit X n F hF ω ≤ t := by
  classical
  unfold finiteFirstHit
  split_ifs with h
  · exact Finset.min'_le _ t (Finset.mem_filter.mpr ⟨ht, hnt⟩)
  · exact (h (Finset.filter_nonempty_iff.mpr ⟨t, ht, hnt⟩)).elim

/-- If the level is exceeded somewhere in the set, it is exceeded at the first-exit time. -/
private lemma finiteFirstHit_hit_of_exists {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {n : ℝ}
    {F : Finset ℝ≥0} {hF : F.Nonempty} {ω : Ω}
    (h : ∃ t ∈ F, n < ‖X t ω‖) : n < ‖X (finiteFirstHit X n F hF ω) ω‖ := by
  classical
  have hne : (F.filter fun t ↦ n < ‖X t ω‖).Nonempty := Finset.filter_nonempty_iff.mpr h
  simp only [finiteFirstHit, hne]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- With no crossing in the finite set, the first-exit convention returns its largest time. -/
private lemma finiteFirstHit_eq_max_of_not_exists {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {n : ℝ}
    {F : Finset ℝ≥0} {hF : F.Nonempty} {ω : Ω}
    (h : ¬ ∃ t ∈ F, n < ‖X t ω‖) : finiteFirstHit X n F hF ω = F.max' hF := by
  classical
  have hne : ¬ (F.filter fun t ↦ n < ‖X t ω‖).Nonempty := by
    simpa only [Finset.filter_nonempty_iff] using h
  unfold finiteFirstHit
  split_ifs
  rfl

/-- Characterization of the sublevel event of the finite first-exit time. -/
private lemma finiteFirstHit_le_iff {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {n : ℝ}
    {F : Finset ℝ≥0} {hF : F.Nonempty} {ω : Ω} {t : ℝ≥0} :
    (finiteFirstHit X n F hF ω : WithTop ℝ≥0) ≤ t ↔
      (∃ s ∈ F, s ≤ t ∧ n < ‖X s ω‖) ∨
        (F.max' hF ≤ t ∧ ¬ ∃ s ∈ F, n < ‖X s ω‖) := by
  classical
  constructor
  · intro hle
    by_cases hex : ∃ s ∈ F, n < ‖X s ω‖
    · left
      exact ⟨finiteFirstHit X n F hF ω, finiteFirstHit_mem, by exact_mod_cast hle,
        finiteFirstHit_hit_of_exists hex⟩
    · right
      refine ⟨?_, hex⟩
      rw [← finiteFirstHit_eq_max_of_not_exists hex]
      exact_mod_cast hle
  · rintro (⟨s, hs, hst, hns⟩ | ⟨hmax, hnone⟩)
    · have hle := (finiteFirstHit_le_of_mem (hF := hF) hs hns).trans hst
      exact_mod_cast hle
    · rw [finiteFirstHit_eq_max_of_not_exists hnone]
      exact_mod_cast hmax

/-- A finite first-exit time of an adapted process is a stopping time. -/
private lemma isStoppingTime_finiteFirstHit {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) {n : ℝ}
    {F : Finset ℝ≥0} {hF : F.Nonempty} :
    IsStoppingTime 𝓕 (fun ω ↦ (finiteFirstHit X n F hF ω : WithTop ℝ≥0)) := by
  classical
  intro t
  have hhit (s : ℝ≥0) (hst : s ≤ t) : MeasurableSet[𝓕 t] {ω | n < ‖X s ω‖} := by
    have hs_norm : Measurable[𝓕 s] (fun ω ↦ ‖X s ω‖) := @Measurable.norm ℝ Ω _ _ _ (𝓕 s) _ (hX s)
    have hs_meas : MeasurableSet[𝓕 s] {ω | n < ‖X s ω‖} := hs_norm measurableSet_Ioi
    exact 𝓕.mono hst _ hs_meas
  have hUnion : MeasurableSet[𝓕 t]
      (⋃ s ∈ F.filter (· ≤ t), {ω | n < ‖X s ω‖}) := by
    exact Finset.measurableSet_biUnion _ fun s hs ↦ hhit s (Finset.mem_filter.mp hs).2
  have hNone (hmax : F.max' hF ≤ t) :
      MeasurableSet[𝓕 t] {ω | ¬ ∃ s ∈ F, n < ‖X s ω‖} := by
    have hset : {ω | ¬ ∃ s ∈ F, n < ‖X s ω‖} = ⋂ s ∈ F, {ω | n < ‖X s ω‖}ᶜ := by
      ext ω
      simp
    rw [hset]
    exact Finset.measurableSet_biInter _ fun s hs ↦
      (hhit s ((Finset.le_max' F s hs).trans hmax)).compl
  by_cases hmax : F.max' hF ≤ t
  · have hset : {ω | (finiteFirstHit X n F hF ω : WithTop ℝ≥0) ≤ t} =
        (⋃ s ∈ F.filter (· ≤ t), {ω | n < ‖X s ω‖}) ∪
          {ω | ¬ ∃ s ∈ F, n < ‖X s ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_filter]
      rw [finiteFirstHit_le_iff]
      constructor
      · rintro (⟨s, hs, hst, hns⟩ | ⟨_, hnone⟩)
        · exact Or.inl ⟨s, ⟨hs, hst⟩, hns⟩
        · exact Or.inr hnone
      · rintro (⟨s, ⟨hs, hst⟩, hns⟩ | hnone)
        · exact Or.inl ⟨s, hs, hst, hns⟩
        · exact Or.inr ⟨hmax, hnone⟩
    rw [hset]
    exact hUnion.union (hNone hmax)
  · have hset : {ω | (finiteFirstHit X n F hF ω : WithTop ℝ≥0) ≤ t} =
        ⋃ s ∈ F.filter (· ≤ t), {ω | n < ‖X s ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
      rw [finiteFirstHit_le_iff]
      constructor
      · rintro (⟨s, hs, hst, hns⟩ | ⟨hmax', _⟩)
        · exact ⟨s, ⟨hs, hst⟩, hns⟩
        · exact (hmax hmax').elim
      · rintro ⟨s, ⟨hs, hst⟩, hns⟩
        exact Or.inl ⟨s, hs, hst, hns⟩
    rw [hset]
    exact hUnion

/-- Evaluation of an adapted process at a finite first-exit time is measurable. -/
private lemma measurable_finiteFirstHit {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) {n : ℝ}
    {F : Finset ℝ≥0} {hF : F.Nonempty}
    (hτ : IsStoppingTime 𝓕 (fun ω ↦ (finiteFirstHit X n F hF ω : WithTop ℝ≥0))) :
    Measurable fun ω ↦ X (finiteFirstHit X n F hF ω) ω := by
  classical
  have heq : (fun ω ↦ X (finiteFirstHit X n F hF ω) ω) = fun ω ↦
      ∑ s ∈ F, if finiteFirstHit X n F hF ω = s then X s ω else 0 := by
    funext ω
    symm
    calc
      (∑ s ∈ F, if finiteFirstHit X n F hF ω = s then X s ω else 0) =
          if finiteFirstHit X n F hF ω = finiteFirstHit X n F hF ω then
            X (finiteFirstHit X n F hF ω) ω else 0 := by
        apply Finset.sum_eq_single_of_mem _ finiteFirstHit_mem
        intro b hb hba
        simp [Ne.symm hba]
      _ = X (finiteFirstHit X n F hF ω) ω := by simp
  rw [heq]
  apply Finset.measurable_sum
  intro s hs
  have hset : MeasurableSet {ω | finiteFirstHit X n F hF ω = s} := by
    have heq : {ω | finiteFirstHit X n F hF ω = s} =
        {ω | (finiteFirstHit X n F hF ω : WithTop ℝ≥0) = (s : WithTop ℝ≥0)} := by
      ext ω
      norm_cast
    rw [heq]
    exact 𝓕.le s _ (hτ.measurableSet_eq s)
  exact Measurable.ite hset ((hX s).mono (𝓕.le s) le_rfl) measurable_const

/-- Tightness of the optional-time laws bounds the crossing probability at a finite first exit. -/
private lemma measure_finiteFirstHit_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) {n : ℝ} {F : Finset ℝ≥0} {hF : F.Nonempty} :
    P {ω | n < ‖X (finiteFirstHit X n F hF ω) ω‖} ≤
      ⨆ μ ∈ {μ : Measure ℝ | ∃ τ : Ω → ℝ≥0,
        IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
          (Set.range τ).Finite ∧ μ = P.map fun ω ↦ X (τ ω) ω}, μ {x | n < ‖x‖} := by
  classical
  let τ : Ω → ℝ≥0 := finiteFirstHit X n F hF
  have hτ : IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℝ≥0)) :=
    isStoppingTime_finiteFirstHit hX
  have hrange : (Set.range τ).Finite := by
    apply F.finite_toSet.subset
    rintro t ⟨ω, rfl⟩
    exact finiteFirstHit_mem
  have hmeas : Measurable fun ω ↦ X (τ ω) ω := measurable_finiteFirstHit hX hτ
  have hμ : P.map (fun ω ↦ X (τ ω) ω) ∈ {μ : Measure ℝ | ∃ τ : Ω → ℝ≥0,
      IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
        (Set.range τ).Finite ∧ μ = P.map fun ω ↦ X (τ ω) ω} := ⟨τ, hτ, hrange, rfl⟩
  have hmap : P.map (fun ω ↦ X (τ ω) ω) {x | n < ‖x‖} = P {ω | n < ‖X (τ ω) ω‖} := by
    rw [Measure.map_apply hmeas (measurableSet_lt measurable_const measurable_norm)]
    rfl
  rw [← hmap]
  exact le_iSup_of_le (P.map fun ω ↦ X (τ ω) ω) (le_iSup_of_le hμ le_rfl)

/-- The optional-time tightness bound passes to a crossing somewhere among all rational times. -/
private lemma measure_rat_exceed_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) {n : ℝ} :
    P {ω | ∃ q : ℚ≥0, n < ‖X (q : ℝ≥0) ω‖} ≤
      ⨆ μ ∈ {μ : Measure ℝ | ∃ τ : Ω → ℝ≥0,
        IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
          (Set.range τ).Finite ∧ μ = P.map fun ω ↦ X (τ ω) ω}, μ {x | n < ‖x‖} := by
  classical
  let q : ℕ → ℚ≥0 := fun n ↦ (Encodable.decode (α := ℚ≥0) n).getD 0
  have hq_surj : Function.Surjective q := by
    intro r
    refine ⟨Encodable.encode r, ?_⟩
    simp [q]
  let F : ℕ → Finset ℝ≥0 := fun N ↦ (Finset.range (N + 1)).image fun k ↦ (q k : ℝ≥0)
  let A : ℕ → Set Ω := fun N ↦ {ω | ∃ s ∈ F N, n < ‖X s ω‖}
  have hF (N : ℕ) : (F N).Nonempty := by
    apply Finset.image_nonempty.mpr
    exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  have hFmono : Monotone F := by
    intro N M hNM
    exact Finset.image_mono _ (Finset.range_mono (Nat.add_le_add_right hNM 1))
  have hAmono : Monotone A := by
    intro N M hNM ω hω
    rcases hω with ⟨s, hs, hns⟩
    exact ⟨s, hFmono hNM hs, hns⟩
  have hbound (N : ℕ) : P (A N) ≤
      ⨆ μ ∈ {μ : Measure ℝ | ∃ τ : Ω → ℝ≥0,
        IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
          (Set.range τ).Finite ∧ μ = P.map fun ω ↦ X (τ ω) ω}, μ {x | n < ‖x‖} := by
    have hevent : A N = {ω | n < ‖X (finiteFirstHit X n (F N) (hF N) ω) ω‖} := by
      ext ω
      constructor
      · intro h
        exact finiteFirstHit_hit_of_exists h
      · intro h
        exact ⟨finiteFirstHit X n (F N) (hF N) ω, finiteFirstHit_mem, h⟩
    rw [hevent]
    exact measure_finiteFirstHit_le hX
  have hUnion : (⋃ N, A N) = {ω | ∃ q : ℚ≥0, n < ‖X (q : ℝ≥0) ω‖} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨N, s, hs, hns⟩
      rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
      exact ⟨q k, hns⟩
    · rintro ⟨r, hr⟩
      obtain ⟨k, rfl⟩ := hq_surj r
      refine ⟨k, (q k : ℝ≥0), ?_, hr⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hAmono
  rw [hUnion] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall hbound)

/-- [kallenberg2021], Lemma 20.24: if the laws at all finite-valued optional times are tight, an
adapted process with almost surely right-continuous paths has almost surely finite total supremum.
-/
theorem ae_totalSup_lt_top_of_isTightMeasureSet {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (htight : IsTightMeasureSet {μ : Measure ℝ | ∃ τ : Ω → ℝ≥0,
      IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
        (Set.range τ).Finite ∧ μ = P.map fun ω ↦ X (τ ω) ω}) :
    ∀ᵐ ω ∂P, totalSup X ω < ∞ := by
  let S : Set (Measure ℝ) := {μ : Measure ℝ | ∃ τ : Ω → ℝ≥0,
    IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
      (Set.range τ).Finite ∧ μ = P.map fun ω ↦ X (τ ω) ω}
  change IsTightMeasureSet S at htight
  have hS := tendsto_measure_norm_gt_of_isTightMeasureSet htight
  have hbound (r : ℝ) : P {ω | ∃ q : ℚ≥0, r < ‖X (q : ℝ≥0) ω‖} ≤
      ⨆ μ ∈ S, μ {x | r < ‖x‖} := by
    exact measure_rat_exceed_le hX
  have hPB : Tendsto (fun r : ℝ ↦ P {ω | ∃ q : ℚ≥0, r < ‖X (q : ℝ≥0) ω‖})
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS
      (fun _ ↦ zero_le) hbound
  let G : Ω → ℝ≥0∞ := fun ω ↦ ⨆ q : ℚ≥0, ‖X (q : ℝ≥0) ω‖ₑ
  have hA (r : ℝ) : P {ω | G ω = ∞} ≤ P {ω | ∃ q : ℚ≥0, r < ‖X (q : ℝ≥0) ω‖} := by
    apply measure_mono
    intro ω hω
    change (⨆ q : ℚ≥0, ‖X (q : ℝ≥0) ω‖ₑ) = ∞ at hω
    obtain ⟨q, hq⟩ := iSup_eq_top.mp hω (ENNReal.ofReal r) ENNReal.ofReal_lt_top
    refine ⟨q, ?_⟩
    rw [Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs, ENNReal.ofReal_lt_ofReal_iff'] at hq
    exact hq.1
  have hG_zero : P {ω | G ω = ∞} = 0 :=
    le_zero_iff.mp (ge_of_tendsto hPB (Eventually.of_forall hA))
  have hG_ae : ∀ᵐ ω ∂P, G ω < ∞ := by
    rw [ae_iff]
    simpa only [not_lt, top_le_iff] using hG_zero
  filter_upwards [hrc, hG_ae] with ω hω hG
  rw [Kallenberg.Internal.StochasticCalculus.totalSup_eq_iSup_rat X ω hω]
  exact hG

/-- [kallenberg2021], Lemma 20.25: every measurable real random variable has a strictly positive,
bounded measurable multiple which is integrable. -/
theorem exists_bounded_pos_integrable_mul {ξ : Ω → ℝ} (hξ : Measurable ξ) :
    ∃ ρ : Ω → ℝ, Measurable ρ ∧ (∀ ω, 0 < ρ ω) ∧ (∃ C : ℝ, ∀ ω, ρ ω ≤ C) ∧
      Integrable (fun ω ↦ ρ ω * ξ ω) P := by
  let ρ : Ω → ℝ := fun ω ↦ (max |ξ ω| 1)⁻¹
  have hξabs : Measurable (fun ω ↦ |ξ ω|) := by
    simpa only [Real.norm_eq_abs] using hξ.norm
  have hρ : Measurable ρ := (hξabs.max measurable_const).inv
  have hρ_pos (ω : Ω) : 0 < ρ ω :=
    inv_pos.mpr (zero_lt_one.trans_le (le_max_right |ξ ω| 1))
  have hρ_le (ω : Ω) : ρ ω ≤ 1 := by
    exact inv_le_one_of_one_le₀ (le_max_right |ξ ω| 1)
  refine ⟨ρ, hρ, hρ_pos, ⟨1, hρ_le⟩, ?_⟩
  refine Integrable.mono' (integrable_const (1 : ℝ)) (hρ.mul hξ).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hρ_pos ω)]
  calc
    ρ ω * |ξ ω| ≤ ρ ω * max |ξ ω| 1 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (hρ_pos ω).le
    _ = 1 := by
      dsimp [ρ]
      exact inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le (le_max_right |ξ ω| 1)))

end Tightness

end Kallenberg.Internal.Semimartingales
