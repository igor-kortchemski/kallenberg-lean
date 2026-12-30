/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.JumpSets
public import Kallenberg.Internal.LevyProcesses.JumpIntegralChecks
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExponential
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.InfinitelyDivisible.Orthant

/-! # Integrals over sets of jumps

Integrability of the jumps over bounded sets, and the elementary formulas for `compensatedJumpSum`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- For a fixed compensator, `compensatedJumpSum` is a measurable function of the measure. -/
lemma measurable_compensatedJumpSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure (ℝ≥0 × JumpVector E)} (A : Set (ℝ≥0 × JumpVector E))
    (hA : MeasurableSet A) (t : ℝ≥0) :
    Measurable fun ρ : Measure (ℝ≥0 × JumpVector E) ↦ compensatedJumpSum ρ μ A t := by
  have hsmall : MeasurableSet (A ∩ smallJumps E t) := hA.inter (measurableSet_smallJumps E t)
  have hlarge : MeasurableSet (largeJumps E t) := measurableSet_largeJumps E t
  exact ((Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure (measurable_jump_val (E := E)) hsmall).sub_const _).add
    (Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure (measurable_jump_val (E := E)) hlarge)

/-- A function with norm at most `1` on a measurable set of finite measure is integrable on it. -/
lemma integrableOn_of_norm_le_one {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (hμs : μ s < ∞) {f : α → E}
    (hf : AEStronglyMeasurable f (μ.restrict s)) (h : ∀ x ∈ s, ‖f x‖ ≤ 1) :
    IntegrableOn f s μ := by
  have : IsFiniteMeasure (μ.restrict s) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ]; simpa using hμs⟩
  refine Integrable.of_bound hf 1 ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  exact h x hx

/-- An integral over `A` for the restriction of a measure to `B` is an integral over `A ∩ B`. -/
lemma setIntegral_restrict_measure {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {μ : Measure α} {A B : Set α} (hA : MeasurableSet A) (f : α → G) :
    ∫ x in A, f x ∂(μ.restrict B) = ∫ x in A ∩ B, f x ∂μ := by
  rw [Measure.restrict_restrict hA]

/-- Integrals over varying sets contained in a set where the function is integrable converge, if the
membership of each point is eventually that of the limit set. -/
lemma tendsto_setIntegral_of_eventually_mem {ι α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} [l.IsCountablyGenerated]
    {ρ : Measure α} {f : α → F} {S : ι → Set α} {S₀ T : Set α}
    (hS : ∀ i, MeasurableSet (S i)) (hS₀ : MeasurableSet S₀) (hT : MeasurableSet T)
    (hf : IntegrableOn f T ρ) (hsub : ∀ᶠ i in l, S i ⊆ T) (hsub₀ : S₀ ⊆ T)
    (h : ∀ p ∈ T, ∀ᶠ i in l, (p ∈ S i ↔ p ∈ S₀)) :
    Tendsto (fun i ↦ ∫ p in S i, f p ∂ρ) l (𝓝 (∫ p in S₀, f p ∂ρ)) := by
  classical
  have h1 : ∀ A, MeasurableSet A → A ⊆ T → ∫ p in A, f p ∂ρ = ∫ p in T, A.indicator f p ∂ρ :=
    fun A hA hAT => by rw [setIntegral_indicator hA, Set.inter_eq_right.2 hAT]
  rw [h1 S₀ hS₀ hsub₀]
  refine Tendsto.congr' (f₁ := fun i ↦ ∫ p in T, (S i).indicator f p ∂ρ) ?_ ?_
  · filter_upwards [hsub] with i hi using (h1 _ (hS i) hi).symm
  refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖f p‖)
    (.of_forall fun i ↦ hf.aestronglyMeasurable.indicator (hS i))
    (.of_forall fun i ↦ .of_forall fun p ↦ norm_indicator_le_norm_self _ _) hf.norm ?_
  filter_upwards [ae_restrict_mem hT] with p hp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h p hp] with i hi
  simp only [Set.indicator_apply, hi]

/-- The left limit at `t` of the integral over the points up to a given time is the integral over
the points before `t`. -/
lemma tendsto_setIntegral_Ioc_left {T F : Type*} [MeasurableSpace T] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Measure (ℝ≥0 × T)} {f : ℝ≥0 × T → F} {A : Set (ℝ≥0 × T)} (hA : MeasurableSet A) {t : ℝ≥0}
    (hf : IntegrableOn f (A ∩ {p | p.1 ∈ Set.Ioc 0 t}) ρ) :
    Tendsto (fun s : ℝ≥0 ↦ ∫ p in A ∩ {p | p.1 ∈ Set.Ioc 0 s}, f p ∂ρ) (𝓝[<] t)
      (𝓝 (∫ p in A ∩ {p | p.1 ∈ Set.Ioo 0 t}, f p ∂ρ)) := by
  refine tendsto_setIntegral_of_eventually_mem (fun s ↦ hA.inter (measurable_fst measurableSet_Ioc))
    (hA.inter (measurable_fst measurableSet_Ioo)) (hA.inter (measurable_fst measurableSet_Ioc)) hf ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.trans (le_of_lt hs)⟩
  · exact fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.le⟩
  · intro p hp
    by_cases h : p.1 < t
    · filter_upwards [Ioo_mem_nhdsLT h] with s hs
      exact ⟨fun h1 ↦ ⟨h1.1, h1.2.1, h⟩, fun h1 ↦ ⟨h1.1, h1.2.1, hs.1.le⟩⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨fun h1 ↦ absurd (h1.2.2.trans_lt hs) h, fun h1 ↦ absurd h1.2.2 h⟩

/-- The integral over the points up to time `t` is right-continuous with left limits in `t`. -/
lemma isCadlag_setIntegral {T F : Type*} [MeasurableSpace T] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Measure (ℝ≥0 × T)} {f : ℝ≥0 × T → F} {A : Set (ℝ≥0 × T)} (hA : MeasurableSet A)
    (hf : ∀ t, IntegrableOn f (A ∩ {p | p.1 ∈ Set.Ioc 0 t}) ρ) :
    IsCadlag fun t ↦ ∫ p in A ∩ {p | p.1 ∈ Set.Ioc 0 t}, f p ∂ρ := by
  have hm : ∀ t : ℝ≥0, MeasurableSet (A ∩ {p : ℝ≥0 × T | p.1 ∈ Set.Ioc 0 t}) := fun t ↦
    hA.inter (measurable_fst measurableSet_Ioc)
  constructor
  · intro t
    refine tendsto_setIntegral_of_eventually_mem hm (hm t) (hm (t + 1)) (hf (t + 1)) ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (show t < t + 1 by simp)] with s hs p hp
      exact ⟨hp.1, hp.2.1, hp.2.2.trans hs.2.le⟩
    · exact fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans (by simp)⟩
    · intro p hp
      by_cases h : p.1 ≤ t
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact ⟨fun h1 ↦ ⟨h1.1, h1.2.1, h⟩, fun h1 ↦ ⟨h1.1, h1.2.1, h.trans (le_of_lt hs)⟩⟩
      · filter_upwards [Ioo_mem_nhdsGT (not_le.1 h)] with s hs
        exact ⟨fun h1 ↦ absurd h1.2.2 (not_le.2 hs.2), fun h1 ↦ absurd h1.2.2 h⟩
  · exact fun t ↦ ⟨_, tendsto_setIntegral_Ioc_left hA (hf t)⟩

/-- The jump at a positive time `s` of the integral over the points up to a given time is the
integral over the points at time `s`. -/
lemma pathJump_setIntegral_Ioc {T F : Type*} [MeasurableSpace T] [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    {ρ : Measure (ℝ≥0 × T)} {A : Set (ℝ≥0 × T)} (hA : MeasurableSet A)
    {f : ℝ≥0 × T → F}
    (hInt : ∀ t : ℝ≥0, IntegrableOn f (A ∩ {p | p.1 ∈ Set.Ioc 0 t}) ρ)
    {s : ℝ≥0} (hs : 0 < s) :
    pathJump (fun t : ℝ≥0 => ∫ p in A ∩ {p | p.1 ∈ Set.Ioc 0 t}, f p ∂ρ) s =
      ∫ p in A ∩ {p | p.1 = s}, f p ∂ρ := by
  let G : ℝ≥0 → F := fun t => ∫ p in A ∩ {p | p.1 ∈ Set.Ioc 0 t}, f p ∂ρ
  have hleft_lim := tendsto_setIntegral_Ioc_left hA (hInt s)
  have hleft : Function.leftLim G s = ∫ p in A ∩ {p | p.1 ∈ Set.Ioo 0 s}, f p ∂ρ :=
    leftLim_eq_of_tendsto (h := nhdsLT_neBot_of_exists_lt (a := s) ⟨0, hs⟩) hleft_lim
  have hIoc : A ∩ {p | p.1 ∈ Set.Ioc 0 s} =
      (A ∩ {p | p.1 ∈ Set.Ioo 0 s}) ∪ (A ∩ {p | p.1 = s}) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨hA, h0, hle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hA, h0, hlt⟩
      · exact Or.inr ⟨hA, heq⟩
    · rintro (⟨hA, h0, hlt⟩ | ⟨hA, heq⟩)
      · exact ⟨hA, h0, hlt.le⟩
      · refine ⟨hA, ?_, ?_⟩
        · rw [heq]; exact hs
        · rw [heq]
  have hEqMeas : MeasurableSet (A ∩ {p : ℝ≥0 × T | p.1 = s}) :=
    hA.inter ((measurableSet_singleton s).preimage measurable_fst)
  have hdisj : Disjoint (A ∩ {p | p.1 ∈ Set.Ioo 0 s}) (A ∩ {p | p.1 = s}) := by
    rw [Set.disjoint_left]
    rintro p ⟨_, _, hlt⟩ ⟨_, heq⟩
    exact (hlt.ne heq)
  have hintIoo : IntegrableOn f (A ∩ {p | p.1 ∈ Set.Ioo 0 s}) ρ :=
    (hInt s).mono_set (by intro p hp; exact ⟨hp.1, hp.2.1, hp.2.2.le⟩)
  have hintEq : IntegrableOn f (A ∩ {p | p.1 = s}) ρ := by
    refine (hInt s).mono_set ?_
    intro p hp
    exact ⟨hp.1, ⟨hp.2 ▸ hs, hp.2.le⟩⟩
  have hS_eq : G s = (∫ p in A ∩ {p | p.1 ∈ Set.Ioo 0 s}, f p ∂ρ) +
      ∫ p in A ∩ {p | p.1 = s}, f p ∂ρ := by
    change ∫ p in A ∩ {p | p.1 ∈ Set.Ioc 0 s}, f p ∂ρ = _
    rw [hIoc, setIntegral_union hdisj hEqMeas hintIoo hintEq]
  change pathJump G s = _
  rw [pathJump, hleft, hS_eq, add_sub_cancel_left]

/-- For the product of Lebesgue measure and `κ`, the integral over `(s, t] × B` of a function of the
second variable is `t - s` times its integral over `B`. -/
lemma setIntegral_Ioc_prod_lebesgueNNReal {T F : Type*} [MeasurableSpace T] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {κ : Measure T} [SFinite κ] (s t : ℝ≥0) (B : Set T) (f : T → F) :
    ∫ p in Set.Ioc s t ×ˢ B, f p.2 ∂(lebesgueNNReal.prod κ) = ((t - s : ℝ≥0) : ℝ) • ∫ x in B, f x ∂κ := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  rw [← Measure.prod_restrict (Set.Ioc s t) B, integral_fun_snd, measureReal_def, Measure.restrict_apply_univ,
    Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  rfl

/-- A random measure vanishes almost surely on a null set of its intensity. -/
lemma ae_measure_eq_zero_of_bind_eq_zero {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} {η : Ω → Measure S} (hη : Measurable η)
    {B : Set S} (hB : MeasurableSet B) (h : P.bind η B = 0) : ∀ᵐ ω ∂P, η ω B = 0 := by
  have hmeas : Measurable fun ω => η ω B := (Measure.measurable_coe hB).comp hη
  rw [Measure.bind_apply hB hη.aemeasurable, lintegral_eq_zero_iff hmeas] at h
  exact h

/-- For a boundedly finite point measure, the integral of a finite measurable function over a
measurable set of finite mass is finite. -/
lemma lintegral_lt_top_of_isPointMeasure {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {μ : Measure S}
    (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure) {A : Set S} (hA : MeasurableSet A)
    (hmass : μ A < ∞) {f : S → ℝ≥0∞} (hf : Measurable f) (hfin : ∀ x, f x < ∞) :
    ∫⁻ x in A, f x ∂μ < ∞ := by
  classical
  obtain ⟨ι, hι, s, hs⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpt
  rw [← hs, ← lintegral_indicator hA, lintegral_sum_measure]
  simp_rw [lintegral_dirac' _ (hf.indicator hA)]
  let I : Set ι := {i | s i ∈ A}
  have hI_fin : I.Finite := by
    rw [← Set.encard_lt_top_iff, ← ENat.toENNReal_lt_top]
    have h1 : (Measure.sum fun i ↦ Measure.dirac (s i)) A = ({i | s i ∈ A} : Set ι).encard :=
      Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard s hA
    rw [← h1, hs]
    exact hmass.lt_top
  have hzero : ∀ i ∉ hI_fin.toFinset, A.indicator f (s i) = 0 := by
    intro i hi
    have hni : s i ∉ A := by
      simpa [I, Set.Finite.mem_toFinset] using hi
    exact Set.indicator_of_notMem hni f
  rw [tsum_eq_sum hzero]
  refine ENNReal.sum_lt_top.mpr fun i hi ↦ ?_
  have hmem : s i ∈ A := by simpa [I, Set.Finite.mem_toFinset] using hi
  rw [Set.indicator_of_mem hmem]
  exact hfin (s i)

/-- The jumps are integrable over a bounded measurable set with respect to a point measure. -/
lemma integrableOn_jump_of_isPointMeasure {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    {ρ : Measure (ℝ≥0 × JumpVector E)} (hpt : ρ.IsPointMeasure)
    {B : Set (ℝ≥0 × JumpVector E)} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val) B ρ := by
  have hbf := Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hpt
  have hf : Measurable fun p : ℝ≥0 × JumpVector E ↦ p.2.val := measurable_jump_val
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  exact lintegral_lt_top_of_isPointMeasure hbf hpt hB
    (hbf.measure_lt_top_of_isBounded hBb) (continuous_enorm.measurable.comp hf)
    (fun _ ↦ enorm_lt_top)

section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
  {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

/-- Almost surely, the norms of the large jumps up to time `t` have a finite sum. -/
lemma ae_lintegral_largeJumps_lt_top (hη : IsExtendedPoissonProcess η P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∫⁻ p in largeJumps (EuclideanSpace ℝ (Fin d)) t, ‖p.2.val‖ₑ ∂η ω < ∞ := by
  have hg : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ ‖p.2.val‖ₑ :=
    measurable_enorm.comp (JumpVector.measurable_val.comp measurable_snd)
  filter_upwards [hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure.ae_isBoundedlyFinite,
    hη.isMarkedPointProcess.ae_isPointMeasure] with ω hbfω hptω
  have hmeas : MeasurableSet (largeJumps (EuclideanSpace ℝ (Fin d)) t) :=
    measurableSet_largeJumps _ t
  have hfin : η ω (largeJumps (EuclideanSpace ℝ (Fin d)) t) < ∞ :=
    hbfω.measure_lt_top_of_isBounded (isBounded_largeJumps _ t)
  exact lintegral_lt_top_of_isPointMeasure hbfω hptω hmeas hfin hg fun _ ↦ by simp

end

section SecondMoments

variable {d : ℕ} {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

/-- If `|x|² ∧ 1` has a finite integral over the jumps up to time `t`, the second moment of the
jumps in a set of jumps of size at most `1` up to time `t` is finite. -/
lemma setLIntegral_enorm_sq_lt_top {t : ℝ≥0}
    (h2 : ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ < ∞)
    {A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hA : ∀ p ∈ A, p.1 ∈ Set.Ioc 0 t ∧ ‖p.2.val‖ ≤ 1) :
    ∫⁻ p in A, ‖p.2.val‖ₑ ^ 2 ∂μ < ∞ := by
  let B : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := {p | p.1 ∈ Set.Ioc 0 t ∧ ‖p.2.val‖ ≤ 1}
  have hB : MeasurableSet B := measurableSet_smallJumps _ t
  have hcongr : ∫⁻ p in B, ‖p.2.val‖ₑ ^ 2 ∂μ = ∫⁻ p in B, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ := by
    refine setLIntegral_congr_fun hB fun p hp ↦ ?_
    have hle : ‖p.2.val‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr hp.2
    have hsq : ‖p.2.val‖ₑ ^ 2 ≤ 1 := by simpa using pow_le_pow_left' hle 2
    exact (min_eq_left hsq).symm
  refine (lintegral_mono_set (t := B) hA).trans_lt ?_
  rw [hcongr]
  have hsub : B ⊆ Set.Ioc 0 t ×ˢ Set.univ := fun p hp ↦ ⟨hp.1, trivial⟩
  exact (lintegral_mono_set hsub).trans_lt h2

/-- If `|x|² ∧ 1` has a finite integral over the jumps up to time `t`, the squared size of the jumps
is integrable over every set of jumps of size at most `1` up to time `t`. -/
lemma integrableOn_norm_sq_of_norm_le_one {t : ℝ≥0}
    (h2 : ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ < ∞)
    {A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hA : ∀ p ∈ A, p.1 ∈ Set.Ioc 0 t ∧ ‖p.2.val‖ ≤ 1) :
    IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ ‖p.2.val‖ ^ 2) A μ := by
  refine ⟨(measurable_jump_val.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) (setLIntegral_enorm_sq_lt_top h2 hA)
  simp

/-- The second moment of the jumps of size at most `R` up to a fixed time tends to `0` as `R → 0`.
-/
lemma tendsto_setIntegral_norm_sq_of_norm_le {t : ℝ≥0}
    (h2 : ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ < ∞) :
    Tendsto (fun R : ℝ ↦ ∫ p in {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
      p.1 ∈ Set.Ioc 0 t ∧ ‖p.2.val‖ ≤ R}, ‖p.2.val‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hm : ∀ R : ℝ, MeasurableSet {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
      p.1 ∈ Set.Ioc 0 t ∧ ‖p.2.val‖ ≤ R} := fun R ↦
    (measurable_fst measurableSet_Ioc).inter (measurableSet_le measurable_jump_val.norm measurable_const)
  have h := tendsto_setIntegral_of_eventually_mem (l := 𝓝[>] (0 : ℝ)) (S₀ := ∅) hm MeasurableSet.empty (hm 1)
    (integrableOn_norm_sq_of_norm_le_one h2 fun _ hp ↦ hp) ?_ (Set.empty_subset _) ?_
  · simpa using h
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with R hR p hp
    exact ⟨hp.1, hp.2.trans hR.2.le⟩
  · intro p _
    filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 p.2.2)] with R hR
    exact ⟨fun h ↦ absurd h.2 (not_le.2 hR.2), fun h ↦ absurd h (Set.notMem_empty p)⟩

end SecondMoments

/-- The intensity of a Lévy measure is finite on bounded sets. -/
lemma isBoundedlyFinite_levyIntensity {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) : (levyIntensity ν).IsBoundedlyFinite :=
  (isJumpIntensity_levyIntensity hν).2.1

/-- The pullback of a Lévy measure to the nonzero vectors is finite on bounded sets. -/
lemma isBoundedlyFinite_comap_jumpVector_val {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) : (ν.comap JumpVector.val).IsBoundedlyFinite := by
  refine ⟨fun B hB ↦ ?_⟩
  obtain ⟨r, hr0, hr⟩ := (JumpVector_isBounded_iff B).1 hB
  have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | r ≤ ‖x‖} :=
    measurableSet_le measurable_const measurable_norm
  refine (measure_mono (t := JumpVector.val ⁻¹' {x | r ≤ ‖x‖}) fun x hx ↦ hr x hx).trans_lt ?_
  rw [Measure.comap_apply _ jumpVector_val_injective (fun _ h ↦ measurableSet_image_jumpVector_val h) ν
    (JumpVector.measurable_val hs)]
  exact (measure_mono (Set.image_preimage_subset _ _)).trans_lt
    (Kallenberg.Internal.InfinitelyDivisible.node_measure_ge_lt_top_of_isLevyMeasure hν hr0)

/-- The jumps are integrable over the shell `jumpShell E r t` with respect to a boundedly finite
measure. -/
lemma integrableOn_jumpShell_of_isBoundedlyFinite {d : ℕ}
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hμ : μ.IsBoundedlyFinite) {r : ℝ} (hr : 0 < r)
    (t : ℝ≥0) : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (jumpShell (EuclideanSpace ℝ (Fin d)) r t) μ :=
  integrableOn_of_norm_le_one (measurableSet_jumpShell _ r t)
    (hμ.measure_lt_top_of_isBounded (isBounded_jumpShell _ hr t)) measurable_jump_val.aestronglyMeasurable
    fun _ hp ↦ hp.2.2

/-- The jumps are integrable over the shell `jumpShell E r t` with respect to the intensity of a
Lévy measure. -/
lemma integrableOn_jumpShell_levyIntensity {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) {r : ℝ} (hr : 0 < r) (t : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (jumpShell (EuclideanSpace ℝ (Fin d)) r t) (levyIntensity ν) :=
  integrableOn_jumpShell_of_isBoundedlyFinite (isBoundedlyFinite_levyIntensity hν) hr t

/-- The intensity of a σ-finite measure does not charge a fixed time. -/
lemma levyIntensity_singleton_prod_of_sigmaFinite {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (ν : Measure E) [SigmaFinite ν] (s : ℝ≥0) :
    levyIntensity ν ({s} ×ˢ Set.univ) = 0 := by
  have h2 := sigmaFinite_comap_jumpVector_val ν
  rw [levyIntensity, Measure.prod_prod, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton, zero_mul]

/-- The intensity of a Lévy measure does not charge a fixed time. -/
lemma levyIntensity_singleton_prod {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) (s : ℝ≥0) : levyIntensity ν ({s} ×ˢ Set.univ) = 0 := by
  have : SigmaFinite ν := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_isLevyMeasure hν
  exact levyIntensity_singleton_prod_of_sigmaFinite ν s

/-- Decomposition of the elementary compensated jump sum into the integral of the jumps above `r`
and the deterministic compensation over `{r < |x| ≤ 1}`. -/
lemma compensatedJumpSum_eq_integral_sub_shell {d : ℕ}
    (ρ μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    {r : ℝ} (hr1 : r ≤ 1) (t : ℝ≥0)
    (hintρ : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (jumpsAbove (EuclideanSpace ℝ (Fin d)) r ∩ {p | p.1 ∈ Set.Ioc 0 t}) ρ) :
    compensatedJumpSum ρ μ (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t =
      (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin d)) r ∩ {p | p.1 ∈ Set.Ioc 0 t}, p.2.val ∂ρ) -
        ∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) r t, p.2.val ∂μ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hShell : jumpsAbove E r ∩ smallJumps E t = jumpShell E r t :=
    jumpsAbove_inter_smallJumps E r t
  have hUnion : jumpsAbove E r ∩ {p : ℝ≥0 × JumpVector E | p.1 ∈ Set.Ioc 0 t} =
      (jumpsAbove E r ∩ smallJumps E t) ∪ largeJumps E t := by
    ext p
    simp only [jumpsAbove, smallJumps, largeJumps, Set.mem_inter_iff, Set.mem_union,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hbig, hs⟩
      by_cases h1 : ‖p.2.val‖ ≤ 1
      · exact Or.inl ⟨hbig, hs, h1⟩
      · exact Or.inr ⟨hs, lt_of_not_ge h1⟩
    · rintro (⟨hbig, hs, h1⟩ | ⟨hs, h1⟩)
      · exact ⟨hbig, hs⟩
      · exact ⟨lt_of_le_of_lt hr1 h1, hs⟩
  have hdisj : Disjoint (jumpsAbove E r ∩ smallJumps E t) (largeJumps E t) := by
    rw [Set.disjoint_left]
    rintro p ⟨-, -, hle⟩ ⟨-, hlt⟩
    linarith
  have hmeasS : MeasurableSet (jumpsAbove E r ∩ smallJumps E t) :=
    (measurableSet_jumpsAbove E r).inter (measurableSet_smallJumps E t)
  have hmeasL : MeasurableSet (largeJumps E t) := measurableSet_largeJumps E t
  have hintS : IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val)
      (jumpsAbove E r ∩ smallJumps E t) ρ :=
    hintρ.mono_set (by rw [hUnion]; exact Set.subset_union_left)
  have hintL : IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val)
      (largeJumps E t) ρ :=
    hintρ.mono_set (by rw [hUnion]; exact Set.subset_union_right)
  have hsum : (∫ p in jumpsAbove E r ∩ {p | p.1 ∈ Set.Ioc 0 t}, p.2.val ∂ρ) =
      (∫ p in jumpsAbove E r ∩ smallJumps E t, p.2.val ∂ρ) +
        ∫ p in largeJumps E t, p.2.val ∂ρ := by
    rw [hUnion, setIntegral_union hdisj hmeasL hintS hintL]
  unfold compensatedJumpSum
  rw [hShell, hsum, hShell]
  abel

section

variable {d : ℕ} {ρ μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {r : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The jumps above `r > 0` up to time `t` are integrable for a point measure. -/
lemma integrableOn_jumpsAbove_inter_Ioc (hρ : ρ.IsPointMeasure) (hr : 0 < r) (t : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × JumpVector 𝔼 ↦ p.2.val) (jumpsAbove 𝔼 r ∩ {p | p.1 ∈ Set.Ioc 0 t}) ρ :=
  integrableOn_jump_of_isPointMeasure hρ
    ((measurableSet_jumpsAbove _ r).inter (measurable_fst measurableSet_Ioc)) (isBounded_jumpsAbove_inter_Ioc hr t)

/-- As a function of time, the compensated sum of the jumps above `r` is the integral over these
jumps minus the compensator of the jumps with `r < |x| ≤ 1`. -/
lemma compensatedJumpSum_eq_setIntegral_sub (hρ : ρ.IsPointMeasure) (hr : 0 < r) (hr1 : r ≤ 1) :
    (fun t ↦ compensatedJumpSum ρ μ (jumpsAbove 𝔼 r) t) = fun t ↦
      (∫ p in jumpsAbove 𝔼 r ∩ {p | p.1 ∈ Set.Ioc 0 t}, p.2.val ∂ρ) -
        ∫ p in {p : ℝ≥0 × JumpVector 𝔼 | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} ∩ {p | p.1 ∈ Set.Ioc 0 t},
          p.2.val ∂μ := by
  funext t
  rw [compensatedJumpSum_eq_integral_sub_shell ρ μ hr1 t (integrableOn_jumpsAbove_inter_Ioc hρ hr t),
    show jumpShell 𝔼 r t = {p : ℝ≥0 × JumpVector 𝔼 | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} ∩
      {p | p.1 ∈ Set.Ioc 0 t} from Set.ext fun _ ↦ and_comm]

private lemma measurableSet_band : MeasurableSet {p : ℝ≥0 × JumpVector 𝔼 | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} :=
  (measurableSet_jumpsAbove _ r).inter (measurableSet_le measurable_jump_val.norm measurable_const)

private lemma integrableOn_band (hμ : μ.IsBoundedlyFinite) (hr : 0 < r) (t : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × JumpVector 𝔼 ↦ p.2.val)
      ({p : ℝ≥0 × JumpVector 𝔼 | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} ∩ {p | p.1 ∈ Set.Ioc 0 t}) μ :=
  (integrableOn_jumpShell_of_isBoundedlyFinite hμ hr t).mono_set fun _ hp ↦ ⟨hp.2, hp.1⟩

/-- For a point measure and a boundedly finite compensator, the compensated sums of the jumps above
`r` are right-continuous with left limits. -/
lemma isCadlag_compensatedJumpSum_jumpsAbove (hρ : ρ.IsPointMeasure) (hμ : μ.IsBoundedlyFinite) (hr : 0 < r)
    (hr1 : r ≤ 1) : IsCadlag (fun t ↦ compensatedJumpSum ρ μ (jumpsAbove 𝔼 r) t) := by
  rw [compensatedJumpSum_eq_setIntegral_sub hρ hr hr1]
  exact (isCadlag_setIntegral (measurableSet_jumpsAbove _ r) (integrableOn_jumpsAbove_inter_Ioc hρ hr)).sub
    (isCadlag_setIntegral measurableSet_band (integrableOn_band hμ hr))

/-- If the compensator does not charge the time `s > 0`, the jump at `s` of the compensated sum of
the jumps above `r` is the integral over the points at time `s` above `r`. -/
lemma pathJump_compensatedJumpSum_jumpsAbove (hρ : ρ.IsPointMeasure) (hμ : μ.IsBoundedlyFinite) (hr : 0 < r)
    (hr1 : r ≤ 1) {s : ℝ≥0} (hμs : μ ({s} ×ˢ Set.univ) = 0) (hs : 0 < s) :
    pathJump (fun t ↦ compensatedJumpSum ρ μ (jumpsAbove 𝔼 r) t) s =
      ∫ p in jumpsAbove 𝔼 r ∩ {p | p.1 = s}, p.2.val ∂ρ := by
  have h1 := integrableOn_jumpsAbove_inter_Ioc hρ hr
  have h2 := integrableOn_band hμ hr
  rw [compensatedJumpSum_eq_setIntegral_sub hρ hr hr1,
    pathJump_sub_of_isCadlag (isCadlag_setIntegral (measurableSet_jumpsAbove _ r) h1)
      (isCadlag_setIntegral measurableSet_band h2),
    pathJump_setIntegral_Ioc (measurableSet_jumpsAbove _ r) h1 hs, pathJump_setIntegral_Ioc measurableSet_band h2 hs,
    sub_eq_self]
  exact setIntegral_measure_zero _ (measure_mono_null (t := {s} ×ˢ Set.univ) (fun p hp ↦ ⟨hp.2, trivial⟩) hμs)

end

/-- The compensated sum of the jumps above `r` is the integral over the shell and the large jumps,
minus the compensator of the shell. -/
lemma compensatedJumpSum_eq_integral_union (E : Type*) [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedSpace ℝ E]
    (ρ μ : Measure (ℝ≥0 × JumpVector E)) (r : ℝ) (t : ℝ≥0)
    (hint : IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val)
      (jumpShell E r t ∪ largeJumps E t) ρ) :
    compensatedJumpSum ρ μ (jumpsAbove E r) t =
      (∫ p in jumpShell E r t ∪ largeJumps E t, p.2.val ∂ρ) -
        ∫ p in jumpShell E r t, p.2.val ∂μ := by
  have hEq := jumpsAbove_inter_smallJumps E r t
  have hdisj : Disjoint (jumpShell E r t) (largeJumps E t) := by
    rw [Set.disjoint_left]
    intro p hp hq
    have hp2 : ‖p.2.val‖ ≤ 1 := hp.2.2
    have hq2 : 1 < ‖p.2.val‖ := hq.2
    linarith
  have hmL : MeasurableSet (largeJumps E t) := measurableSet_largeJumps E t
  have hS : IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val) (jumpShell E r t) ρ :=
    hint.mono_set Set.subset_union_left
  have hL : IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val) (largeJumps E t) ρ :=
    hint.mono_set Set.subset_union_right
  have hunion : ∫ p in jumpShell E r t ∪ largeJumps E t, p.2.val ∂ρ =
      ∫ p in jumpShell E r t, p.2.val ∂ρ + ∫ p in largeJumps E t, p.2.val ∂ρ :=
    setIntegral_union hdisj hmL hS hL
  unfold compensatedJumpSum
  rw [hEq, hunion]
  abel

/-- Almost surely, the compensated sum of the jumps of a Poisson process above `r` is the integral
over the shell and the large jumps, minus the compensator of the shell. -/
lemma ae_compensatedJumpSum_eq_integral_union {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ}
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η μ P) (hμ : μ.IsBoundedlyFinite) {r : ℝ} (hr : 0 < r) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, compensatedJumpSum (η ω) μ (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t =
      (∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) r t ∪ largeJumps (EuclideanSpace ℝ (Fin d)) t,
          p.2.val ∂η ω) -
        ∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) r t, p.2.val ∂μ := by
  let _ : IsProbabilityMeasure P := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hη
  let E := EuclideanSpace ℝ (Fin d)
  let A := jumpShell E r t ∪ largeJumps E t
  have hAmeas : MeasurableSet A := (measurableSet_jumpShell E r t).union (measurableSet_largeJumps E t)
  have hμA : μ A ≠ ∞ := by
    have hlt := hμ.measure_lt_top_of_isBounded (isBounded_jumpShell_union_largeJumps E hr t)
    exact hlt.ne
  have hf : Measurable fun p : ℝ≥0 × JumpVector E ↦ p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  have hInt := (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson (k := d) hη hAmeas hμA hf
    (0 : EuclideanSpace ℝ (Fin d))).2.1
  filter_upwards [hInt] with ω hω
  exact compensatedJumpSum_eq_integral_union E (η ω) μ r t hω

section

variable {d : ℕ}

/-- Two paths with the same jump point measure have the same jumps at every positive time. -/
lemma pathJump_eq_of_jumpPointMeasure_eq
    {x y : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : IsCadlag x) (hy : IsCadlag y)
    (h : jumpPointMeasure x = jumpPointMeasure y) {s : ℝ≥0} (hs : 0 < s) :
    pathJump x s = pathJump y s := by
  classical
  have hpre : ∀ (z : ℝ≥0 → EuclideanSpace ℝ (Fin d)), IsCadlag z →
      ∀ v : JumpVector (EuclideanSpace ℝ (Fin d)),
      jumpPointMeasure z {(s, v)} ≠ 0 ↔ pathJump z s = v.val := by
    intro z hz v
    rw [jumpPointMeasure_singleton hz (s, v)]
    by_cases hv : pathJump z s = v.val
    · simp [hs, hv]
    · simp [hv]
  by_cases hxv : pathJump x s = 0
  · by_contra hyne
    have hyn : pathJump y s ≠ 0 := by
      intro hzero
      exact hyne (by rw [hxv, hzero])
    let v : JumpVector (EuclideanSpace ℝ (Fin d)) := ⟨pathJump y s, hyn⟩
    have h1 : jumpPointMeasure y {(s, v)} ≠ 0 := (hpre y hy v).2 rfl
    rw [← h] at h1
    have h3 : pathJump x s = v.val := (hpre x hx v).1 h1
    have h3' : pathJump x s = pathJump y s := by simpa [v, JumpVector.val] using h3
    exact hyn (h3'.symm.trans hxv)
  · let v : JumpVector (EuclideanSpace ℝ (Fin d)) := ⟨pathJump x s, hxv⟩
    have h1 : jumpPointMeasure x {(s, v)} ≠ 0 := (hpre x hx v).2 rfl
    have h2 : jumpPointMeasure y {(s, v)} ≠ 0 := by rwa [h] at h1
    have h3 : pathJump y s = v.val := (hpre y hy v).1 h2
    have h3' : pathJump y s = pathJump x s := by simpa [v, JumpVector.val] using h3
    exact h3'.symm

end

end Kallenberg.Internal.LevyProcesses
