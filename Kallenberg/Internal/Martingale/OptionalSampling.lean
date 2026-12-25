/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Conditioning.ConditionalExpectation
public import Kallenberg.Internal.Martingale.OptionalTimes
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Auxiliary results ([kallenberg2021], 9.12–9.15)

Lemmas for the proofs of the statements of `Kallenberg.Martingale.OptionalSampling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Martingale

/-! ### Optional times with countably many values -/

section CountableRange

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι]
  {𝓕 : Filtration ι m} {σ τ : Ω → WithTop ι}

private theorem countable_range_comp {α β : Type*} {f : Ω → α} (hf : (Set.range f).Countable)
    (g : α → β) : (Set.range fun ω ↦ g (f ω)).Countable := by
  rw [show (fun ω ↦ g (f ω)) = g ∘ f from rfl, Set.range_comp]
  exact hf.image g

omit [LinearOrder ι] in
private theorem encard_range_le_two {f : Ω → ι} {s t : ι} (h : ∀ ω, f ω = s ∨ f ω = t) :
    (Set.range f).encard ≤ 2 := by
  have h1 : Set.range f ⊆ {s, t} := by
    rintro _ ⟨ω, rfl⟩
    exact h ω
  refine (Set.encard_le_encard h1).trans ((Set.encard_insert_le _ _).trans ?_)
  rw [Set.encard_singleton, one_add_one_eq_two]

private theorem ambientSpace_le (hτ : IsStoppingTime 𝓕 τ) : hτ.ambientSpace ≤ m :=
  fun _ hA ↦ hA.1

private theorem le_ambientSpace (hτ : IsStoppingTime 𝓕 τ) {s : ι}
    (hs : ∀ ω, (s : WithTop ι) ≤ τ ω) : 𝓕 s ≤ hτ.ambientSpace := by
  obtain ⟨h, he⟩ := ambientSpace_const 𝓕 s
  exact he.symm.le.trans (ambientSpace_mono h hτ hs)

private theorem measurableSet_eq_inter_iff (hτ : IsStoppingTime 𝓕 τ) (i : ι) (B : Set Ω) :
    MeasurableSet[hτ.ambientSpace] ({ω | τ ω = i} ∩ B) ↔
      MeasurableSet[𝓕 i] ({ω | τ ω = i} ∩ B) := by
  constructor
  · intro h
    have h' := h.2 i
    have he : {ω | τ ω = i} ∩ B ∩ {ω | τ ω ≤ i} = {ω | τ ω = i} ∩ B :=
      Set.inter_eq_left.2 fun ω hω ↦ le_of_eq hω.1
    rwa [he] at h'
  · intro h
    refine ⟨𝓕.le i _ h, fun t ↦ ?_⟩
    by_cases hit : i ≤ t
    · have he : {ω | τ ω = i} ∩ B ∩ {ω | τ ω ≤ t} = {ω | τ ω = i} ∩ B :=
        Set.inter_eq_left.2 fun ω hω ↦ (le_of_eq hω.1).trans (WithTop.coe_le_coe.2 hit)
      rw [he]
      exact 𝓕.mono hit _ h
    · convert @MeasurableSet.empty Ω (𝓕 t) using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨h1, -⟩ h2
      rw [h1] at h2
      exact hit (WithTop.coe_le_coe.1 h2)

private theorem measurableSet_eq_top (hτ : IsStoppingTime 𝓕 τ) (hc : (Set.range τ).Countable) :
    MeasurableSet[m] {ω | τ ω = ⊤} := by
  have h : {ω | τ ω = ⊤} = (⋃ x ∈ Set.range τ, {ω | τ ω = x ∧ x ≠ ⊤})ᶜ := by
    ext ω
    constructor
    · intro h h'
      simp only [Set.mem_iUnion] at h'
      obtain ⟨x, -, h1, h2⟩ := h'
      exact h2 (h1.symm.trans h)
    · intro h
      by_contra h'
      exact h (Set.mem_biUnion ⟨ω, rfl⟩ ⟨rfl, h'⟩)
  rw [h]
  refine (MeasurableSet.biUnion hc fun x _ ↦ ?_).compl
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe i => simpa using 𝓕.le i _ (hτ.measurableSet_eq_of_countable_range hc i)

private theorem measurableSet_eq (hτ : IsStoppingTime 𝓕 τ) (hc : (Set.range τ).Countable)
    (x : WithTop ι) : MeasurableSet[m] {ω | τ ω = x} := by
  induction x using WithTop.recTopCoe with
  | top => exact measurableSet_eq_top hτ hc
  | coe i => exact 𝓕.le i _ (hτ.measurableSet_eq_of_countable_range hc i)

omit [LinearOrder ι] in
private theorem ae_of_forall_eq (hc : (Set.range τ).Countable) {p : Ω → Prop}
    (h : ∀ x ∈ Set.range τ, ∀ᵐ ω ∂P, τ ω = x → p ω) : ∀ᵐ ω ∂P, p ω := by
  filter_upwards [(ae_ball_iff hc).2 h] with ω hω
  exact hω (τ ω) ⟨ω, rfl⟩ rfl

/-- An adapted process evaluated at an optional time `τ` with countably many values is
`𝓕_τ`-measurable. -/
theorem measurable_stoppedValue_of_countable_range [Nonempty ι] {M : ι → Ω → ℝ}
    (hM : StronglyAdapted 𝓕 M) (hτ : IsStoppingTime 𝓕 τ) (hc : (Set.range τ).Countable) :
    Measurable[hτ.ambientSpace] (stoppedValue M τ) := by
  intro B hB
  refine ⟨?_, fun t ↦ ?_⟩
  · have h : stoppedValue M τ ⁻¹' B =
        ⋃ x ∈ Set.range τ, ({ω | τ ω = x} ∩ M x.untopA ⁻¹' B) := by
      ext ω
      refine ⟨fun h ↦ Set.mem_biUnion ⟨ω, rfl⟩ ⟨rfl, h⟩, fun h ↦ ?_⟩
      simp only [Set.mem_iUnion] at h
      obtain ⟨x, -, h1, h2⟩ := h
      obtain rfl : τ ω = x := h1
      exact h2
    rw [h]
    exact MeasurableSet.biUnion hc fun x _ ↦
      (measurableSet_eq hτ hc x).inter (𝓕.le _ _ ((hM x.untopA).measurable hB))
  · have h : stoppedValue M τ ⁻¹' B ∩ {ω | τ ω ≤ t} =
        ⋃ x ∈ Set.range τ, ({ω | τ ω = x ∧ x ≤ t} ∩ M x.untopA ⁻¹' B) := by
      ext ω
      refine ⟨fun h ↦ Set.mem_biUnion ⟨ω, rfl⟩ ⟨⟨rfl, h.2⟩, h.1⟩, fun h ↦ ?_⟩
      simp only [Set.mem_iUnion] at h
      obtain ⟨x, -, ⟨h1, h3⟩, h2⟩ := h
      obtain rfl : τ ω = x := h1
      exact ⟨h2, h3⟩
    rw [h]
    refine MeasurableSet.biUnion hc fun x _ ↦ ?_
    by_cases hx : x ≤ t
    · lift x to ι using ne_top_of_le_ne_top WithTop.coe_ne_top hx
      have hx' : x ≤ t := WithTop.coe_le_coe.1 hx
      simp only [hx, and_true]
      exact 𝓕.mono hx' _ ((hτ.measurableSet_eq_of_countable_range hc x).inter
        ((hM x).measurable hB))
    · simp [hx]

/-- An adapted process stopped at an optional time with countably many values is adapted. -/
theorem stronglyAdapted_stoppedProcess_of_countable_range [Nonempty ι] {M : ι → Ω → ℝ}
    (hM : StronglyAdapted 𝓕 M) (hτ : IsStoppingTime 𝓕 τ) (hc : (Set.range τ).Countable) :
    StronglyAdapted 𝓕 (stoppedProcess M τ) := by
  intro t
  have hρ : IsStoppingTime 𝓕 (fun ω ↦ min (t : WithTop ι) (τ ω)) :=
    (isStoppingTime_const 𝓕 t).min hτ
  have h := measurable_stoppedValue_of_countable_range hM hρ (countable_range_comp hc _)
  refine Measurable.stronglyMeasurable fun B hB ↦ ?_
  have h' := (h hB).2 t
  have he : stoppedValue M (fun ω ↦ min (t : WithTop ι) (τ ω)) ⁻¹' B ∩
      {ω | min (t : WithTop ι) (τ ω) ≤ t} = stoppedProcess M τ t ⁻¹' B :=
    Set.inter_eq_left.2 fun ω _ ↦ (min_le_left _ _ : min (t : WithTop ι) (τ ω) ≤ t)
  exact he ▸ h'

variable [IsProbabilityMeasure P]

private theorem condExp_ambientSpace_eq_on (hτ : IsStoppingTime 𝓕 τ)
    (hc : (Set.range τ).Countable) (i : ι) {Y Y' : Ω → ℝ} (hY : Integrable Y P)
    (hY' : Integrable Y' P) (h : ∀ᵐ ω ∂P, τ ω = i → Y ω = Y' ω) :
    ∀ᵐ ω ∂P, τ ω = i → (P[Y | hτ.ambientSpace]) ω = (P[Y' | 𝓕 i]) ω := by
  have hA := hτ.measurableSet_eq_of_countable_range hc i
  refine ae_imp_of_ae_restrict (Internal.Conditioning.condExp_ae_eq_restrict_of_eq_on (ambientSpace_le hτ)
    (𝓕.le i) hY hY' ?_ hA (measurableSet_eq_inter_iff hτ i)
    ((ae_restrict_iff' (𝓕.le i _ hA)).2 h))
  have h' := (measurableSet_eq_inter_iff hτ i Set.univ).2 (by rwa [Set.inter_univ])
  rwa [Set.inter_univ] at h'

private theorem condExp_ambientSpace_eq_on_top (hτ : IsStoppingTime 𝓕 τ)
    (hc : (Set.range τ).Countable) {Y : Ω → ℝ} (hY : Integrable Y P) :
    ∀ᵐ ω ∂P, τ ω = ⊤ → (P[Y | hτ.ambientSpace]) ω = Y ω := by
  have hA := measurableSet_eq_top hτ hc
  have key (B : Set Ω) (hB : MeasurableSet[m] ({ω | τ ω = ⊤} ∩ B)) :
      MeasurableSet[hτ.ambientSpace] ({ω | τ ω = ⊤} ∩ B) := by
    refine ⟨hB, fun t ↦ ?_⟩
    convert @MeasurableSet.empty Ω (𝓕 t) using 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨h1, -⟩ h2
    rw [h1] at h2
    simp at h2
  have h1 := ae_imp_of_ae_restrict (Internal.Conditioning.condExp_ae_eq_restrict_of_eq_on (P := P)
    (ambientSpace_le hτ) (le_refl m) hY hY (by simpa using key Set.univ (by simpa using hA)) hA
    (fun B ↦ ⟨fun h ↦ h.1, key B⟩) (ae_eq_refl _))
  filter_upwards [h1, condExp_of_aestronglyMeasurable' (le_refl m) hY.aestronglyMeasurable hY]
    with ω h2 h3 h4
  rw [h2 h4, h3]

private theorem condExp_mul_tower {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) {s : ι}
    (hs : ∀ ω, (s : WithTop ι) ≤ ρ ω) {Z g : Ω → ℝ} (hZ : Measurable[hρ.ambientSpace] Z) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, |Z ω| ≤ C) (hg : Integrable g P) :
    Integrable (Z * g) P ∧ P[Z * g | 𝓕 s] =ᵐ[P] P[Z * P[g | hρ.ambientSpace] | 𝓕 s] := by
  have hint : Integrable (Z * g) P :=
    hg.bdd_mul (hZ.mono (ambientSpace_le hρ) le_rfl).aestronglyMeasurable hC
  exact ⟨hint, (condExp_condExp_of_le (le_ambientSpace hρ hs) (ambientSpace_le hρ)).symm.trans
    (condExp_congr_ae (condExp_mul_of_stronglyMeasurable_left hZ.stronglyMeasurable hint hg))⟩

/-! ### 9.12: optional sampling for times with countably many values -/

/-- The value of a martingale at an optional time `τ ≤ u` with countably many values is
`E(M_u | 𝓕_τ)`. -/
theorem stoppedValue_ae_eq_condExp_const [Nonempty ι] {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) (hc : (Set.range τ).Countable) {u : ι}
    (hu : ∀ᵐ ω ∂P, τ ω ≤ u) : stoppedValue M τ =ᵐ[P] P[M u | hτ.ambientSpace] := by
  refine ae_of_forall_eq (p := fun ω ↦ stoppedValue M τ ω = (P[M u | hτ.ambientSpace]) ω) hc
    fun x _ ↦ ?_
  induction x using WithTop.recTopCoe with
  | top =>
    filter_upwards [hu] with ω h1 h2
    rw [h2] at h1
    simp at h1
  | coe i =>
    by_cases hiu : i ≤ u
    · filter_upwards [condExp_ambientSpace_eq_on hτ hc i (hM.integrable u) (hM.integrable u)
        (.of_forall fun _ _ ↦ rfl), hM.condExp_ae_eq hiu] with ω h1 h2 h3
      rw [h1 h3, h2, stoppedValue, h3]
      rfl
    · filter_upwards [hu] with ω h1 h2
      rw [h2] at h1
      exact absurd (WithTop.coe_le_coe.1 h1) hiu

private theorem condExp_stoppedValue_const [Nonempty ι] {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) (hc : (Set.range τ).Countable) {u : ι}
    (hu : ∀ᵐ ω ∂P, τ ω ≤ u) (s : ι) :
    P[stoppedValue M τ | 𝓕 s] =ᵐ[P] stoppedProcess M τ s := by
  have hρ : IsStoppingTime 𝓕 (fun ω ↦ max (s : WithTop ι) (τ ω)) :=
    (isStoppingTime_const 𝓕 s).max hτ
  have hmin : IsStoppingTime 𝓕 (fun ω ↦ min (s : WithTop ι) (τ ω)) :=
    (isStoppingTime_const 𝓕 s).min hτ
  have h1 := stoppedValue_ae_eq_condExp_const hM hρ (countable_range_comp hc _) (u := max s u) (by
    filter_upwards [hu] with ω h
    rw [WithTop.coe_max]
    exact max_le_max le_rfl h)
  have h2 := stoppedValue_ae_eq_condExp_const hM hmin (countable_range_comp hc _) (u := s)
    (.of_forall fun ω ↦ min_le_left _ _)
  have i1 : Integrable (stoppedValue M fun ω ↦ max (s : WithTop ι) (τ ω)) P :=
    integrable_condExp.congr h1.symm
  have i2 : Integrable (stoppedProcess M τ s) P := integrable_condExp.congr h2.symm
  have h3 : P[stoppedValue M (fun ω ↦ max (s : WithTop ι) (τ ω)) | 𝓕 s] =ᵐ[P] M s :=
    (condExp_congr_ae h1).trans ((condExp_condExp_of_le
      (le_ambientSpace hρ fun ω ↦ le_max_left _ _) (ambientSpace_le hρ)).trans
      (hM.condExp_ae_eq (le_max_left s u)))
  have h4 : stoppedValue M τ = (stoppedProcess M τ s - M s) +
      stoppedValue M fun ω ↦ max (s : WithTop ι) (τ ω) := by
    ext ω
    rcases le_total (s : WithTop ι) (τ ω) with h | h
    · simp [stoppedValue, stoppedProcess, h]
    · simp [stoppedValue, stoppedProcess, h]
  have h5 : P[stoppedProcess M τ s - M s | 𝓕 s] = stoppedProcess M τ s - M s :=
    condExp_of_stronglyMeasurable (𝓕.le s)
      ((stronglyAdapted_stoppedProcess_of_countable_range hM.1 hτ hc s).sub (hM.1 s))
      (i2.sub (hM.integrable s))
  rw [h4]
  refine (condExp_add (i2.sub (hM.integrable s)) i1 _).trans ?_
  rw [h5]
  filter_upwards [h3] with ω h
  simp [h]

/-- [kallenberg2021], Theorem 9.12, for an arbitrary index set and optional times with countably
many values. -/
theorem stoppedValue_min_ae_eq_condExp_of_countable_range [Nonempty ι] {M : ι → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    (hcσ : (Set.range σ).Countable) (hcτ : (Set.range τ).Countable)
    (hbdd : IsAEBoundedTime P τ) :
    Integrable (stoppedValue M τ) P ∧
      stoppedValue M (fun ω ↦ min (σ ω) (τ ω)) =ᵐ[P] P[stoppedValue M τ | hσ.ambientSpace] := by
  obtain ⟨u, hu⟩ := hbdd
  have hint : Integrable (stoppedValue M τ) P :=
    integrable_condExp.congr (stoppedValue_ae_eq_condExp_const hM hτ hcτ hu).symm
  refine ⟨hint, ae_of_forall_eq (p := fun ω ↦ stoppedValue M (fun ω ↦ min (σ ω) (τ ω)) ω =
    (P[stoppedValue M τ | hσ.ambientSpace]) ω) hcσ fun x _ ↦ ?_⟩
  induction x using WithTop.recTopCoe with
  | top =>
    filter_upwards [condExp_ambientSpace_eq_on_top hσ hcσ hint] with ω h1 h2
    rw [h1 h2]
    simp [stoppedValue, h2]
  | coe i =>
    filter_upwards [condExp_ambientSpace_eq_on hσ hcσ i hint hint (.of_forall fun _ _ ↦ rfl),
      condExp_stoppedValue_const hM hτ hcτ hu i] with ω h1 h2 h3
    rw [h1 h3, h2]
    simp [stoppedValue, stoppedProcess, h3]

private theorem integral_stoppedValue_eq [Nonempty ι] {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) (hc : (Set.range τ).Countable) {u : ι}
    (hu : ∀ᵐ ω ∂P, τ ω ≤ u) :
    Integrable (stoppedValue M τ) P ∧ ∫ ω, stoppedValue M τ ω ∂P = ∫ ω, M u ω ∂P := by
  have h := stoppedValue_ae_eq_condExp_const hM hτ hc hu
  exact ⟨integrable_condExp.congr h.symm,
    (integral_congr_ae h).trans (integral_condExp (ambientSpace_le hτ))⟩

/-! ### The increments of `η (X t - X (t ∧ τ))` -/

omit [IsProbabilityMeasure P] in
private theorem increment_eq [Nonempty ι] (X : ι → Ω → ℝ) (τ : Ω → WithTop ι) (η : Ω → ℝ) {s t : ι}
    (hst : s ≤ t) (ω : Ω) :
    η ω * (X t ω - stoppedProcess X τ t ω) - η ω * (X s ω - stoppedProcess X τ s ω) =
      {ω | τ ω < t}.indicator η ω *
        (X t ω - stoppedValue X (fun ω ↦ min (max (s : WithTop ι) (τ ω)) t) ω) := by
  have hst' : (s : WithTop ι) ≤ t := WithTop.coe_le_coe.2 hst
  by_cases h : τ ω < t
  · rw [Set.indicator_of_mem (by exact h), stoppedProcess_eq_of_ge h.le]
    rcases le_total (τ ω) s with h1 | h1
    · rw [stoppedProcess_eq_of_ge h1]
      have h2 : (s : WithTop ι).untopA = s := rfl
      simp only [stoppedValue, max_eq_left h1, min_eq_left hst', h2]
      ring
    · rw [stoppedProcess_eq_of_le h1]
      simp only [stoppedValue, max_eq_right h1, min_eq_left h.le]
      ring
  · rw [Set.indicator_of_notMem (by exact h), stoppedProcess_eq_of_le (not_lt.1 h),
      stoppedProcess_eq_of_le (hst'.trans (not_lt.1 h))]
    ring

omit [IsProbabilityMeasure P] in
private theorem measurable_indicator_of_inter {mΩ' m₀ : MeasurableSpace Ω} {E : Set Ω} {η : Ω → ℝ}
    (hη : Measurable[m₀] η) (h : ∀ A, MeasurableSet[m₀] A → MeasurableSet[mΩ'] (A ∩ E)) :
    Measurable[mΩ'] (E.indicator η) := by
  have hE : MeasurableSet[mΩ'] E := by simpa using h Set.univ (@MeasurableSet.univ _ m₀)
  intro B hB
  rw [Set.indicator_preimage]
  exact (h _ (hη hB)).union (MeasurableSet.diff
    ((measurable_const : Measurable[mΩ'] fun _ : Ω ↦ (0 : ℝ)) hB) hE)

omit [IsProbabilityMeasure P] in
private theorem measurable_indicator_lt (hτ : IsStoppingTime 𝓕 τ) (hc : (Set.range τ).Countable)
    {η : Ω → ℝ} (hη : Measurable[hτ.ambientSpace] η) {s t : ι}
    (hρ : IsStoppingTime 𝓕 (fun ω ↦ min (max (s : WithTop ι) (τ ω)) t)) :
    Measurable[hρ.ambientSpace] ({ω | τ ω < t}.indicator η) := by
  refine measurable_indicator_of_inter hη fun A hA ↦ ?_
  have hE := hτ.measurableSet_lt_of_countable_range hc t
  refine ⟨hA.1.inter (𝓕.le t _ hE), fun r ↦ ?_⟩
  by_cases htr : t ≤ r
  · have h : A ∩ {ω | τ ω < t} ∩ {ω | min (max (s : WithTop ι) (τ ω)) t ≤ r} =
        A ∩ {ω | τ ω ≤ t} ∩ {ω | τ ω < t} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨⟨h.1.1, h.1.2.le⟩, h.1.2⟩,
        fun h ↦ ⟨⟨h.1.1, h.2⟩, (min_le_right _ _).trans (WithTop.coe_le_coe.2 htr)⟩⟩
    rw [h]
    exact 𝓕.mono htr _ ((hA.2 t).inter hE)
  · have htr' : ¬ (t : WithTop ι) ≤ r := fun h ↦ htr (WithTop.coe_le_coe.1 h)
    by_cases hsr : s ≤ r
    · have hsr' : (s : WithTop ι) ≤ r := WithTop.coe_le_coe.2 hsr
      have h : A ∩ {ω | τ ω < t} ∩ {ω | min (max (s : WithTop ι) (τ ω)) t ≤ r} =
          A ∩ {ω | τ ω ≤ r} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, min_le_iff, max_le_iff, htr', or_false,
          hsr', true_and]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_lt (not_le.1 htr')⟩, h.2⟩⟩
      rw [h]
      exact hA.2 r
    · have hsr' : ¬ (s : WithTop ι) ≤ r := fun h ↦ hsr (WithTop.coe_le_coe.1 h)
      have h : A ∩ {ω | τ ω < t} ∩ {ω | min (max (s : WithTop ι) (τ ω)) t ≤ r} = ∅ := by
        ext ω
        simp [htr', hsr']
      rw [h]
      exact @MeasurableSet.empty _ (𝓕 r)

omit [IsProbabilityMeasure P] in
private theorem ae_abs_indicator_le {η : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |η ω| ≤ C) (E : Set Ω) :
    ∀ᵐ ω ∂P, |E.indicator η ω| ≤ C := by
  filter_upwards [hC] with ω h
  exact (norm_indicator_le_norm_self η ω).trans h

omit [IsProbabilityMeasure P] in
private theorem stronglyAdapted_mul_sub_stoppedProcess [Nonempty ι] {M : ι → Ω → ℝ}
    (hM : StronglyAdapted 𝓕 M) (hτ : IsStoppingTime 𝓕 τ) (hc : (Set.range τ).Countable)
    {η : Ω → ℝ} (hη : Measurable[hτ.ambientSpace] η) :
    StronglyAdapted 𝓕 (fun t ω ↦ η ω * (M t ω - stoppedProcess M τ t ω)) := by
  intro t
  have h : (fun ω ↦ η ω * (M t ω - stoppedProcess M τ t ω)) =
      {ω | τ ω ≤ t}.indicator η * (M t - stoppedProcess M τ t) := by
    ext ω
    by_cases h : τ ω ≤ t
    · simp [h]
    · simp [h, stoppedProcess_eq_of_le (not_le.1 h).le]
  change StronglyMeasurable[𝓕 t] (fun ω ↦ η ω * (M t ω - stoppedProcess M τ t ω))
  rw [h]
  exact (measurable_indicator_of_inter hη fun A hA ↦ hA.2 t).stronglyMeasurable.mul
    ((hM t).sub (stronglyAdapted_stoppedProcess_of_countable_range hM hτ hc t))

end CountableRange

/-! ### 9.12 to 9.15 -/

section Sampling

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] {𝓕 : Filtration ι m}

/-- [kallenberg2021], Theorem 9.12 (Doob): for a martingale indexed by a countable set and optional
times `σ`, `τ` with `τ` bounded almost surely, `M_τ` is integrable and `M_{σ ∧ τ} = E(M_τ | 𝓕_σ)`
a.s. -/
theorem stoppedValue_min_ae_eq_condExp [Countable ι] [Nonempty ι] {M : ι → Ω → ℝ}
    (hM : Martingale M 𝓕 P) {σ τ : Ω → WithTop ι} (hσ : IsStoppingTime 𝓕 σ)
    (hτ : IsStoppingTime 𝓕 τ) (hbdd : IsAEBoundedTime P τ) :
    Integrable (stoppedValue M τ) P ∧
      stoppedValue M (fun ω ↦ min (σ ω) (τ ω)) =ᵐ[P] P[stoppedValue M τ | hσ.ambientSpace] :=
  have : Countable (WithTop ι) := inferInstanceAs (Countable (Option ι))
  stoppedValue_min_ae_eq_condExp_of_countable_range hM hσ hτ (Set.to_countable _)
    (Set.to_countable _) hbdd

/-- [kallenberg2021], Corollary 9.13: the time change of a martingale by an ordered family of
bounded optional times, each with countably many values, is a martingale for `𝓖 s = 𝓕_{τ s}`. -/
theorem martingale_timeChange {κ : Type*} [Preorder κ] [Nonempty ι] {M : ι → Ω → ℝ}
    (hM : Martingale M 𝓕 P) {τ : κ → Ω → WithTop ι} (hτ : ∀ s, IsStoppingTime 𝓕 (τ s))
    (hmono : ∀ ω, Monotone fun s ↦ τ s ω) (hbdd : ∀ s, IsAEBoundedTime P (τ s))
    (hcount : ∀ s, (Set.range (τ s)).Countable) :
    Martingale (fun s ↦ stoppedValue M (τ s)) (𝓕.timeChange τ hτ hmono) P := by
  refine ⟨fun s ↦ Measurable.stronglyMeasurable
    (measurable_stoppedValue_of_countable_range hM.1 (hτ s) (hcount s)), fun s t hst ↦ ?_⟩
  have h := (stoppedValue_min_ae_eq_condExp_of_countable_range hM (hτ s) (hτ t) (hcount s)
    (hcount t) (hbdd t)).2
  have h' : (fun ω ↦ min (τ s ω) (τ t ω)) = τ s := funext fun ω ↦ min_eq_left (hmono ω hst)
  rw [h'] at h
  exact h.symm

/-- [kallenberg2021], Corollary 9.14: for an integrable adapted process `M`, equivalent are: `M` is
a martingale; `E M_σ = E M_τ`, with `M_σ` and `M_τ` integrable, for all bounded optional times in
the index set with countably many values; the same equality for times with at most two values, for
which boundedness and integrability are automatic. -/
theorem martingale_tfae_integral_eq {M : ι → Ω → ℝ} (hM : StronglyAdapted 𝓕 M)
    (hint : ∀ t, Integrable (M t) P) :
    List.TFAE [
      Martingale M 𝓕 P,
      ∀ σ τ : Ω → ι, IsStoppingTime 𝓕 (fun ω ↦ (σ ω : WithTop ι)) →
        IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ι)) →
        IsAEBoundedTime P (fun ω ↦ (σ ω : WithTop ι)) →
        IsAEBoundedTime P (fun ω ↦ (τ ω : WithTop ι)) →
        (Set.range σ).Countable → (Set.range τ).Countable →
        Integrable (fun ω ↦ M (σ ω) ω) P ∧ Integrable (fun ω ↦ M (τ ω) ω) P ∧
          ∫ ω, M (σ ω) ω ∂P = ∫ ω, M (τ ω) ω ∂P,
      ∀ σ τ : Ω → ι, IsStoppingTime 𝓕 (fun ω ↦ (σ ω : WithTop ι)) →
        IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ι)) →
        (Set.range σ).encard ≤ 2 → (Set.range τ).encard ≤ 2 →
        ∫ ω, M (σ ω) ω ∂P = ∫ ω, M (τ ω) ω ∂P] := by
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  tfae_have 1 → 2 := by
    rintro h σ τ hσ hτ ⟨u, hu⟩ ⟨v, hv⟩ hcσ hcτ
    have hι : Nonempty ι := ⟨u⟩
    have h1 := integral_stoppedValue_eq h hσ (countable_range_comp hcσ _) (u := max u v)
      (hu.mono fun ω h ↦ h.trans (WithTop.coe_le_coe.2 (le_max_left _ _)))
    have h2 := integral_stoppedValue_eq h hτ (countable_range_comp hcτ _) (u := max u v)
      (hv.mono fun ω h ↦ h.trans (WithTop.coe_le_coe.2 (le_max_right _ _)))
    exact ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩
  tfae_have 2 → 3 := by
    intro h σ τ hσ hτ hcσ hcτ
    have key (ρ : Ω → ι) (hρ : (Set.range ρ).encard ≤ 2) :
        (Set.range ρ).Countable ∧ IsAEBoundedTime P (fun ω ↦ (ρ ω : WithTop ι)) := by
      have hfin : (Set.range ρ).Finite :=
        Set.finite_of_encard_le_coe (k := 2) (by exact_mod_cast hρ)
      have hι : Nonempty ι := hΩ.map ρ
      obtain ⟨u, hu⟩ := hfin.bddAbove
      exact ⟨hfin.countable, u, .of_forall fun ω ↦ WithTop.coe_le_coe.2 (hu ⟨ω, rfl⟩)⟩
    exact (h σ τ hσ hτ (key σ hcσ).2 (key τ hcτ).2 (key σ hcσ).1 (key τ hcτ).1).2.2
  tfae_have 3 → 1 := by
    classical
    intro h
    refine ⟨hM, fun s t hst ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hint t)
      (fun _ _ _ ↦ (hint s).integrableOn) (fun A hA _ ↦ ?_) (hM s).aestronglyMeasurable).symm
    have hA' := 𝓕.le s _ hA
    have hσ : IsStoppingTime 𝓕 (fun ω ↦ ((if ω ∈ A then s else t : ι) : WithTop ι)) := by
      intro r
      have he : {ω | ((if ω ∈ A then s else t : ι) : WithTop ι) ≤ r} =
          (A ∩ {_ω | s ≤ r}) ∪ {_ω | t ≤ r} := by
        ext ω
        by_cases hω : ω ∈ A
        · simpa [hω] using fun h : t ≤ r ↦ hst.trans h
        · simp [hω]
      rw [he]
      refine MeasurableSet.union ?_ (MeasurableSet.const _)
      by_cases hsr : s ≤ r
      · simpa [hsr] using 𝓕.mono hsr _ hA
      · simp [hsr]
    have h1 := h (fun ω ↦ if ω ∈ A then s else t) (fun _ ↦ t) hσ (isStoppingTime_const 𝓕 t)
      (encard_range_le_two (s := s) (t := t) fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω])
      (encard_range_le_two (s := t) (t := t) fun ω ↦ .inl rfl)
    have h2 : (fun ω ↦ M (if ω ∈ A then s else t) ω) = A.piecewise (M s) (M t) := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [h2, integral_piecewise hA' (hint s).integrableOn (hint t).integrableOn,
      ← integral_add_compl hA' (hint t)] at h1
    exact add_right_cancel h1
  tfae_finish

/-- [kallenberg2021], after Corollary 9.15, optional stopping: a martingale stopped at an optional
time with countably many values is a martingale. -/
theorem martingale_stoppedProcess [Nonempty ι] {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 P)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) (hcount : (Set.range τ).Countable) :
    Martingale (stoppedProcess M τ) 𝓕 P := by
  refine ⟨stronglyAdapted_stoppedProcess_of_countable_range hM.1 hτ hcount, fun s t hst ↦ ?_⟩
  have h := condExp_stoppedValue_const hM ((isStoppingTime_const 𝓕 t).min hτ)
    (countable_range_comp hcount _) (u := t) (.of_forall fun ω ↦ min_le_left _ _) s
  refine h.trans (.of_forall fun ω ↦ ?_)
  have hst' : (s : WithTop ι) ≤ t := WithTop.coe_le_coe.2 hst
  simp only [stoppedProcess, ← min_assoc, min_eq_left hst']

/-- [kallenberg2021], Corollary 9.15: if `τ` is an optional time with countably many values and `η`
is bounded and `𝓕_τ`-measurable, then `η (M t - M (t ∧ τ))` is a martingale. -/
theorem martingale_mul_sub_stoppedProcess [Nonempty ι] {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 P)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) (hcount : (Set.range τ).Countable) {η : Ω → ℝ}
    (hη : Measurable[hτ.ambientSpace] η) {C : ℝ} (hC : ∀ᵐ ω ∂P, |η ω| ≤ C) :
    Martingale (fun t ω ↦ η ω * (M t ω - stoppedProcess M τ t ω)) 𝓕 P := by
  have had := stronglyAdapted_mul_sub_stoppedProcess hM.1 hτ hcount hη
  have hS := martingale_stoppedProcess hM hτ hcount
  refine ⟨had, fun s t hst ↦ ?_⟩
  have hρ : IsStoppingTime 𝓕 (fun ω ↦ min (max (s : WithTop ι) (τ ω)) t) :=
    ((isStoppingTime_const 𝓕 s).max hτ).min_const t
  have hcρ : (Set.range fun ω ↦ min (max (s : WithTop ι) (τ ω)) t).Countable :=
    countable_range_comp hcount fun x ↦ min (max (s : WithTop ι) x) t
  have hsρ (ω : Ω) : (s : WithTop ι) ≤ min (max (s : WithTop ι) (τ ω)) t :=
    le_min (le_max_left _ _) (WithTop.coe_le_coe.2 hst)
  have h1 := stoppedValue_ae_eq_condExp_const hM hρ hcρ (u := t)
    (.of_forall fun ω ↦ min_le_right _ _)
  have i1 : Integrable (stoppedValue M fun ω ↦ min (max (s : WithTop ι) (τ ω)) t) P :=
    integrable_condExp.congr h1.symm
  have h2 : P[M t - stoppedValue M (fun ω ↦ min (max (s : WithTop ι) (τ ω)) t) |
      hρ.ambientSpace] =ᵐ[P] 0 := by
    refine (condExp_sub (hM.integrable t) i1 _).trans ?_
    rw [condExp_of_stronglyMeasurable (ambientSpace_le hρ)
      (measurable_stoppedValue_of_countable_range hM.1 hρ hcρ).stronglyMeasurable i1]
    filter_upwards [h1] with ω h
    simp [h]
  obtain ⟨i2, h3⟩ := condExp_mul_tower hρ hsρ (measurable_indicator_lt hτ hcount hη hρ)
    (ae_abs_indicator_le hC _) ((hM.integrable t).sub i1)
  have h4 : P[{ω | τ ω < t}.indicator η *
      (M t - stoppedValue M (fun ω ↦ min (max (s : WithTop ι) (τ ω)) t)) | 𝓕 s] =ᵐ[P] 0 := by
    refine h3.trans ((condExp_congr_ae (g := 0) ?_).trans (by rw [condExp_zero]))
    filter_upwards [h2] with ω h
    simp [h]
  have i3 : Integrable (fun ω ↦ η ω * (M s ω - stoppedProcess M τ s ω)) P :=
    ((hM.integrable s).sub (hS.integrable s)).bdd_mul
      (hη.mono (ambientSpace_le hτ) le_rfl).aestronglyMeasurable hC
  have h5 : (fun ω ↦ η ω * (M t ω - stoppedProcess M τ t ω)) =
      (fun ω ↦ η ω * (M s ω - stoppedProcess M τ s ω)) + {ω | τ ω < t}.indicator η *
        (M t - stoppedValue M (fun ω ↦ min (max (s : WithTop ι) (τ ω)) t)) := by
    ext ω
    have := increment_eq M τ η hst ω
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    linarith
  change P[fun ω ↦ η ω * (M t ω - stoppedProcess M τ t ω) | 𝓕 s] =ᵐ[P] _
  rw [h5]
  refine (condExp_add i3 i2 _).trans ?_
  rw [condExp_of_stronglyMeasurable (𝓕.le s) (had s) i3]
  filter_upwards [h4] with ω h
  simp [h]

/-- [kallenberg2021], after Corollary 9.15: the elementary stochastic integral
`∑ k, η k (X t - X (t ∧ τ k))` of a predictable step process with respect to a martingale is a
martingale. -/
theorem martingale_sum_mul_sub_stoppedProcess [Nonempty ι] {X : ι → Ω → ℝ} (hX : Martingale X 𝓕 P)
    {n : ℕ} {τ : Fin n → Ω → WithTop ι} (hτ : ∀ k, IsStoppingTime 𝓕 (τ k))
    (hcount : ∀ k, (Set.range (τ k)).Countable) {η : Fin n → Ω → ℝ}
    (hη : ∀ k, Measurable[(hτ k).ambientSpace] (η k)) {C : ℝ} (hC : ∀ k, ∀ᵐ ω ∂P, |η k ω| ≤ C) :
    Martingale (fun t ω ↦ ∑ k, η k ω * (X t ω - stoppedProcess X (τ k) t ω)) 𝓕 P := by
  classical
  have key (S : Finset (Fin n)) :
      Martingale (fun t ω ↦ ∑ k ∈ S, η k ω * (X t ω - stoppedProcess X (τ k) t ω)) 𝓕 P := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact martingale_zero ℝ 𝓕 P
    | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (martingale_mul_sub_stoppedProcess hX (hτ a) (hcount a) (hη a) (hC a)).add ih
  exact key Finset.univ

end Sampling

/-! ### Optional sampling for sub-martingales -/

section Submartingale

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] {𝓕 : Filtration ι m} {τ : Ω → WithTop ι} {X : ι → Ω → ℝ}

private theorem submartingale_ae_le_condExp_const [Nonempty ι] (hX : Submartingale X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) (hc : (Set.range τ).Countable) {u : ι} (hu : ∀ ω, τ ω ≤ u) :
    stoppedValue X τ ≤ᵐ[P] P[X u | hτ.ambientSpace] := by
  refine ae_of_forall_eq (p := fun ω ↦ stoppedValue X τ ω ≤ (P[X u | hτ.ambientSpace]) ω) hc ?_
  rintro x ⟨ω₀, hx⟩
  have hxu : x ≤ u := hx ▸ hu ω₀
  lift x to ι using ne_top_of_le_ne_top WithTop.coe_ne_top hxu
  filter_upwards [condExp_ambientSpace_eq_on hτ hc x (hX.integrable u) (hX.integrable u)
    (.of_forall fun _ _ ↦ rfl), hX.ae_le_condExp (WithTop.coe_le_coe.1 hxu)] with ω h1 h2 h3
  rw [h1 h3, stoppedValue, h3]
  exact h2

private theorem submartingale_finset [Nonempty ι] (hX : Submartingale X 𝓕 P) {i : ι} {A : Set Ω}
    (hA : MeasurableSet[𝓕 i] A) (F : Finset ι) :
    ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ → (∀ x ∈ F, i < x) →
      (∀ ω, τ ω = i ∨ ∃ x ∈ F, τ ω = (x : ι)) →
      Integrable (stoppedValue X τ) P ∧
        ∫ ω in A, X i ω ∂P ≤ ∫ ω in A, stoppedValue X τ ω ∂P := by
  induction F using Finset.induction_on_max with
  | empty =>
    intro τ _ _ h
    have h' : stoppedValue X τ = X i := by
      ext ω
      have h1 : τ ω = i := by simpa using h ω
      rw [stoppedValue, h1]
      rfl
    rw [h']
    exact ⟨hX.integrable i, le_rfl⟩
  | insert a F hF ih =>
    intro τ hτ hiF hval
    obtain ⟨w, hiw, hwa, hw, hwF⟩ : ∃ w, i ≤ w ∧ w < a ∧ (w = i ∨ w ∈ F) ∧ ∀ x ∈ F, x ≤ w := by
      rcases F.eq_empty_or_nonempty with rfl | hne
      · exact ⟨i, le_rfl, hiF a (by simp), .inl rfl, by simp⟩
      · exact ⟨F.max' hne, (hiF _ (Finset.mem_insert_of_mem (F.max'_mem hne))).le,
          hF _ (F.max'_mem hne), .inr (F.max'_mem hne), fun x hx ↦ F.le_max' x hx⟩
    have hwa' : (w : WithTop ι) < a := WithTop.coe_lt_coe.2 hwa
    have hcase (ω : Ω) : τ ω = a ∨ τ ω ≤ w := by
      rcases hval ω with h | ⟨x, hx, h⟩
      · exact .inr (h ▸ WithTop.coe_le_coe.2 hiw)
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact .inl h
        · exact .inr (h ▸ WithTop.coe_le_coe.2 (hwF x hx))
    obtain ⟨h1, h2⟩ := ih (fun ω ↦ min (τ ω) w) (hτ.min_const w)
      (fun x hx ↦ hiF x (Finset.mem_insert_of_mem hx)) (fun ω ↦ by
        rcases hval ω with h | ⟨x, hx, h⟩
        · exact .inl (by rw [h]; exact min_eq_left (WithTop.coe_le_coe.2 hiw))
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · have h3 : min (τ ω) w = w := by rw [h]; exact min_eq_right hwa'.le
            rcases hw with rfl | hw
            · exact .inl h3
            · exact .inr ⟨w, hw, h3⟩
          · exact .inr ⟨x, hx, by rw [h]; exact min_eq_left (WithTop.coe_le_coe.2 (hwF x hx))⟩)
    have hE : MeasurableSet[𝓕 w] {ω | w < τ ω} := hτ.measurableSet_gt w
    have heq : stoppedValue X τ = stoppedValue X (fun ω ↦ min (τ ω) w) +
        {ω | w < τ ω}.indicator (X a - X w) := by
      ext ω
      have hrfl (j : ι) : (j : WithTop ι).untopA = j := rfl
      rcases hcase ω with h | h
      · have h3 : ω ∈ {ω | (w : WithTop ι) < τ ω} := by
          change (w : WithTop ι) < τ ω
          rwa [h]
        simp only [Pi.add_apply, Set.indicator_of_mem h3, stoppedValue, h, min_eq_right hwa'.le,
          hrfl, Pi.sub_apply]
        ring
      · have h3 : ω ∉ {ω | (w : WithTop ι) < τ ω} := not_lt.2 h
        simp only [Pi.add_apply, Set.indicator_of_notMem h3, stoppedValue, min_eq_left h, add_zero]
    have i1 : Integrable (X a - X w) P := (hX.integrable a).sub (hX.integrable w)
    have i2 : Integrable ({ω | w < τ ω}.indicator (X a - X w)) P := i1.indicator (𝓕.le w _ hE)
    rw [heq]
    refine ⟨h1.add i2, h2.trans ?_⟩
    rw [integral_add' h1.integrableOn i2.integrableOn, setIntegral_indicator (𝓕.le w _ hE),
      integral_sub' (hX.integrable a).integrableOn (hX.integrable w).integrableOn]
    linarith [hX.setIntegral_le hwa.le ((𝓕.mono hiw _ hA).inter hE)]

private theorem abs_eq_two_mul_max_sub (x : ℝ) : |x| = 2 * max x 0 - x := by
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]
    ring
  · rw [abs_of_nonneg h, max_eq_left h]
    ring

private theorem submartingale_integral_abs_le [Nonempty ι] (hX : Submartingale X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) {i u : ι} (F : Finset ι) (hF : ∀ x ∈ F, i < x)
    (hval : ∀ ω, τ ω = i ∨ ∃ x ∈ F, τ ω = (x : ι)) (hu : ∀ ω, τ ω ≤ u) :
    ∫ ω, |stoppedValue X τ ω| ∂P ≤ 2 * ∫ ω, max (X u ω) 0 ∂P - ∫ ω, X i ω ∂P := by
  have hY : Submartingale (fun t ω ↦ max (X t ω) 0) 𝓕 P := hX.pos
  have hc : (Set.range τ).Countable := by
    classical
    refine (((insert i F).finite_toSet.image (fun x : ι ↦ (x : WithTop ι))).countable).mono ?_
    rintro _ ⟨ω, rfl⟩
    rcases hval ω with h | ⟨x, hx, h⟩
    · exact ⟨i, by simp, h.symm⟩
    · exact ⟨x, by simp [hx], h.symm⟩
  obtain ⟨h1, h2⟩ := submartingale_finset hX (@MeasurableSet.univ _ (𝓕 i)) F τ hτ hF hval
  obtain ⟨h3, -⟩ := submartingale_finset hY (@MeasurableSet.univ _ (𝓕 i)) F τ hτ hF hval
  rw [setIntegral_univ, setIntegral_univ] at h2
  have h3' : Integrable (fun ω ↦ max (stoppedValue X τ ω) 0) P := h3
  have h4 : ∫ ω, max (stoppedValue X τ ω) 0 ∂P ≤ ∫ ω, max (X u ω) 0 ∂P :=
    (integral_mono_ae h3 integrable_condExp
      (submartingale_ae_le_condExp_const hY hτ hc hu)).trans
      (integral_condExp (ambientSpace_le hτ)).le
  simp_rw [abs_eq_two_mul_max_sub]
  rw [integral_sub (h3'.const_mul 2) h1, integral_const_mul]
  linarith

/-- Optional sampling for a sub-martingale between a fixed time `i` and an optional time
`i ≤ τ ≤ u` with countably many values. -/
theorem submartingale_setIntegral_le_of_countable_range [Nonempty ι] (hX : Submartingale X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) (hc : (Set.range τ).Countable) {i u : ι}
    (hi : ∀ ω, (i : WithTop ι) ≤ τ ω) (hu : ∀ ω, τ ω ≤ u) :
    Integrable (stoppedValue X τ) P ∧ ∀ A, MeasurableSet[𝓕 i] A →
      ∫ ω in A, X i ω ∂P ≤ ∫ ω in A, stoppedValue X τ ω ∂P := by
  classical
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨f, hf⟩ := hc.exists_eq_range (Set.range_nonempty τ)
  have hiu : i ≤ u := hΩ.elim fun ω ↦ WithTop.coe_le_coe.1 ((hi ω).trans (hu ω))
  let T (n : ℕ) (ω : Ω) : WithTop ι := if ∃ k < n, f k = τ ω then τ ω else u
  have hTpos {n : ℕ} {ω : Ω} (h : ∃ k < n, f k = τ ω) : T n ω = τ ω := by simp only [T, h, ite_true]
  have hTneg {n : ℕ} {ω : Ω} (h : ¬ ∃ k < n, f k = τ ω) : T n ω = u := by
    simp only [T, h, ite_false]
  have hTcase (n : ℕ) (ω : Ω) : T n ω = τ ω ∨ T n ω = u := by
    by_cases h : ∃ k < n, f k = τ ω
    · exact .inl (hTpos h)
    · exact .inr (hTneg h)
  have hTu (n : ℕ) (ω : Ω) : T n ω ≤ u := by
    rcases hTcase n ω with h | h
    · exact h ▸ hu ω
    · exact h.le
  have hT (n : ℕ) : IsStoppingTime 𝓕 (T n) := by
    intro t
    by_cases hut : u ≤ t
    · have h : {ω | T n ω ≤ t} = Set.univ :=
        Set.eq_univ_of_forall fun ω ↦ (hTu n ω).trans (WithTop.coe_le_coe.2 hut)
      rw [h]
      exact @MeasurableSet.univ _ (𝓕 t)
    · have h : {ω | T n ω ≤ t} = ⋃ k ∈ Finset.range n, {ω | τ ω = f k ∧ f k ≤ t} := by
        ext ω
        simp only [Set.mem_iUnion, Finset.mem_range]
        constructor
        · intro h
          have h' : T n ω ≤ t := h
          by_cases hk : ∃ k < n, f k = τ ω
          · have h1 := hTpos hk
            obtain ⟨k, hk1, hk2⟩ := hk
            exact ⟨k, hk1, hk2.symm, hk2.trans_le (h1.symm.trans_le h')⟩
          · exact absurd (WithTop.coe_le_coe.1 ((hTneg hk).symm.trans_le h')) hut
        · rintro ⟨k, hk1, hk2, hk3⟩
          exact ((hTpos ⟨k, hk1, hk2.symm⟩).trans hk2).trans_le hk3
      rw [h]
      refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
      by_cases hk : f k ≤ t
      · obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hk)
        rw [← hj] at hk ⊢
        simp only [hk, and_true]
        exact 𝓕.mono (WithTop.coe_le_coe.1 hk) _ (hτ.measurableSet_eq_of_countable_range hc j)
      · simp [hk]
  have hval (n : ℕ) : ∃ F : Finset ι, (∀ x ∈ F, i < x) ∧
      ∀ ω, T n ω = i ∨ ∃ x ∈ F, T n ω = (x : ι) := by
    refine ⟨(insert u ((Finset.range n).image fun k ↦ (f k).untopA)).filter (i < ·),
      fun x hx ↦ (Finset.mem_filter.1 hx).2, fun ω ↦ ?_⟩
    have key (y : ι) (hy : T n ω = y) (hiy : i ≤ y)
        (hmem : y ∈ insert u ((Finset.range n).image fun k ↦ (f k).untopA)) :
        T n ω = i ∨ ∃ x ∈ (insert u ((Finset.range n).image fun k ↦ (f k).untopA)).filter (i < ·),
          T n ω = (x : ι) := by
      rcases hiy.eq_or_lt with rfl | hlt
      · exact .inl hy
      · exact .inr ⟨y, Finset.mem_filter.2 ⟨hmem, hlt⟩, hy⟩
    by_cases hk : ∃ k < n, f k = τ ω
    · have h1 := hTpos hk
      obtain ⟨y, hy⟩ :=
        WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hu ω))
      obtain ⟨k, hk1, hk2⟩ := hk
      refine key y (h1.trans hy.symm) (WithTop.coe_le_coe.1 (hy ▸ hi ω))
        (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk1, ?_⟩))
      rw [hk2, ← hy]
      rfl
    · exact key u (hTneg hk) hiu (Finset.mem_insert_self _ _)
  have hlim (ω : Ω) : Tendsto (fun n ↦ stoppedValue X (T n) ω) atTop (𝓝 (stoppedValue X τ ω)) := by
    obtain ⟨k, hk⟩ : τ ω ∈ Set.range f := hf ▸ ⟨ω, rfl⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [stoppedValue, stoppedValue, hTpos ⟨k, hn, hk⟩]
  have hTint (n : ℕ) : Integrable (stoppedValue X (T n)) P := by
    obtain ⟨F, hF1, hF2⟩ := hval n
    exact (submartingale_finset hX (@MeasurableSet.univ _ (𝓕 i)) F _ (hT n) hF1 hF2).1
  have hint : Integrable (stoppedValue X τ) P := by
    refine ⟨((measurable_stoppedValue_of_countable_range hX.1 hτ hc).mono (ambientSpace_le hτ)
      le_rfl).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top
      (r := 2 * ∫ ω, max (X u ω) 0 ∂P - ∫ ω, X i ω ∂P))
    calc ∫⁻ ω, ‖stoppedValue X τ ω‖ₑ ∂P
        = ∫⁻ ω, liminf (fun n ↦ ‖stoppedValue X (T n) ω‖ₑ) atTop ∂P :=
          lintegral_congr fun ω ↦ ((hlim ω).enorm.liminf_eq).symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ‖stoppedValue X (T n) ω‖ₑ ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ (hTint n).1.enorm
      _ ≤ _ := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
          rw [← ofReal_integral_norm_eq_lintegral_enorm (hTint n)]
          obtain ⟨F, hF1, hF2⟩ := hval n
          exact ENNReal.ofReal_le_ofReal
            (submartingale_integral_abs_le hX (hT n) F hF1 hF2 (hTu n))
  refine ⟨hint, fun A hA ↦ ?_⟩
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence
    (μ := P.restrict A) (F := fun n ↦ stoppedValue X (T n))
    (fun ω ↦ |stoppedValue X τ ω| + |X u ω|) (fun n ↦ (hTint n).integrableOn.1)
    (hint.abs.add (hX.integrable u).abs).integrableOn (fun n ↦ .of_forall fun ω ↦ ?_)
    (.of_forall hlim)) fun n ↦ ?_
  · rw [Real.norm_eq_abs]
    rcases hTcase n ω with h | h
    · rw [stoppedValue, h]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [stoppedValue, h]
      exact le_add_of_nonneg_left (abs_nonneg _)
  · obtain ⟨F, hF1, hF2⟩ := hval n
    exact (submartingale_finset hX hA F _ (hT n) hF1 hF2).2

/-- Optional sampling for a sub-martingale at two optional times `s ≤ ρ ≤ ρ' ≤ t` with countably
many values. -/
theorem submartingale_stoppedValue_ae_le_condExp [Nonempty ι] (hX : Submartingale X 𝓕 P)
    {ρ ρ' : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) (hρ' : IsStoppingTime 𝓕 ρ')
    (hc : (Set.range ρ).Countable) (hc' : (Set.range ρ').Countable) (hle : ∀ ω, ρ ω ≤ ρ' ω)
    {s t : ι} (hs : ∀ ω, (s : WithTop ι) ≤ ρ ω) (ht : ∀ ω, ρ' ω ≤ t) :
    stoppedValue X ρ ≤ᵐ[P] P[stoppedValue X ρ' | hρ.ambientSpace] := by
  have hint' := (submartingale_setIntegral_le_of_countable_range hX hρ' hc'
    (fun ω ↦ (hs ω).trans (hle ω)) ht).1
  refine ae_of_forall_eq
    (p := fun ω ↦ stoppedValue X ρ ω ≤ (P[stoppedValue X ρ' | hρ.ambientSpace]) ω) hc ?_
  rintro x ⟨ω₀, hx⟩
  have hxt : x ≤ t := hx ▸ (hle ω₀).trans (ht ω₀)
  lift x to ι using ne_top_of_le_ne_top WithTop.coe_ne_top hxt
  have hσ : IsStoppingTime 𝓕 (fun ω ↦ max (x : WithTop ι) (ρ' ω)) :=
    (isStoppingTime_const 𝓕 x).max hρ'
  obtain ⟨h1, h2⟩ := submartingale_setIntegral_le_of_countable_range hX hσ
    (countable_range_comp hc' _) (fun ω ↦ le_max_left _ _) (fun ω ↦ max_le hxt (ht ω))
  have h3 : X x ≤ᵐ[P] P[stoppedValue X (fun ω ↦ max (x : WithTop ι) (ρ' ω)) | 𝓕 x] := by
    refine ae_le_of_ae_le_trim (hm := 𝓕.le x) ?_
    refine ae_le_of_forall_setIntegral_le ((hX.integrable x).trim (𝓕.le x) (hX.1 x))
      (integrable_condExp.trim (𝓕.le x) stronglyMeasurable_condExp) fun A hA _ ↦ ?_
    rw [← setIntegral_trim (𝓕.le x) (hX.1 x) hA,
      ← setIntegral_trim (𝓕.le x) stronglyMeasurable_condExp hA, setIntegral_condExp (𝓕.le x) h1 hA]
    exact h2 A hA
  filter_upwards [h3, condExp_ambientSpace_eq_on hρ hc x hint' h1 (.of_forall fun ω h ↦ by
    have h4 : (x : WithTop ι) ≤ ρ' ω := h ▸ hle ω
    simp only [stoppedValue, max_eq_right h4])] with ω h4 h5 h6
  rw [h5 h6, stoppedValue, h6]
  exact h4

private theorem sum_mul_sub_eq (e x : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, e k * (x n - x k) =
      ∑ j ∈ Finset.range n, (∑ k ∈ Finset.range (j + 1), e k) * (x (j + 1) - x j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ k ∈ Finset.range n, e k * (x (n + 1) - x k) =
        ∑ k ∈ Finset.range n, e k * (x n - x k) +
          (∑ k ∈ Finset.range n, e k) * (x (n + 1) - x n) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_range_succ (fun j ↦ (∑ k ∈ Finset.range (j + 1), e k) * (x (j + 1) - x j)), ← ih,
      Finset.sum_range_succ, h, Finset.sum_range_succ e]
    ring

omit [IsProbabilityMeasure P] in
/-- The coefficient of the increment between the successive times `τ j` and `τ (j + 1)`, cut at `s`
and `t`, is non-negative when these cut times differ. -/
private theorem coefficient_nonneg {n : ℕ} {τ : ℕ → Ω → WithTop ι}
    (hmono : ∀ ω, Monotone fun k ↦ τ k ω) {η : ℕ → Ω → ℝ}
    (hV : ∀ (t : ι) (ω : Ω), 0 ≤ ∑ k ∈ Finset.range n, {ω | τ k ω < t}.indicator (η k) ω)
    {s t : ι} {j : ℕ} (hj : j < n) (ω : Ω)
    (hlt : min (max (s : WithTop ι) (τ j ω)) t < min (max (s : WithTop ι) (τ (j + 1) ω)) t) :
    0 ≤ ∑ k ∈ Finset.range (j + 1), {ω | τ k ω < t}.indicator (η k) ω := by
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right (max (s : WithTop ι) (τ (j + 1) ω)) t))
  have hvt : (v : WithTop ι) ≤ t := hv.trans_le (min_le_right _ _)
  rw [← hv] at hlt
  have h1 : max (s : WithTop ι) (τ j ω) < v :=
    (min_lt_iff.1 hlt).resolve_right (not_lt.2 hvt)
  have h2 : (v : WithTop ι) ≤ τ (j + 1) ω :=
    (le_max_iff.1 (hv.trans_le (min_le_left _ _))).resolve_left
      (not_le.2 ((le_max_left _ _).trans_lt h1))
  have h3 : ∑ k ∈ Finset.range (j + 1), {ω | τ k ω < t}.indicator (η k) ω =
      ∑ k ∈ Finset.range (j + 1), {ω | τ k ω < v}.indicator (η k) ω := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h4 : τ k ω < v := (hmono ω (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans_lt
      ((le_max_right _ _).trans_lt h1)
    have h6 : ω ∈ {ω | τ k ω < v} := h4
    have h7 : ω ∈ {ω | τ k ω < t} := h4.trans_le hvt
    rw [Set.indicator_of_mem h6, Set.indicator_of_mem h7]
  have h5 : ∑ k ∈ Finset.range (j + 1), {ω | τ k ω < v}.indicator (η k) ω =
      ∑ k ∈ Finset.range n, {ω | τ k ω < v}.indicator (η k) ω := by
    refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.2
      (lt_of_lt_of_le (Finset.mem_range.1 hk) hj)) fun k _ hk ↦ ?_
    have h4 : j + 1 ≤ k := not_lt.1 fun h ↦ hk (Finset.mem_range.2 h)
    have h6 : ω ∉ {ω | τ k ω < v} := not_lt.2 (h2.trans (hmono ω h4))
    exact Set.indicator_of_notMem h6 _
  rw [h3, h5]
  exact hV v ω

private theorem submartingale_sum_aux [Nonempty ι] (hX : Submartingale X 𝓕 P) {n : ℕ}
    {τ : ℕ → Ω → WithTop ι} (hτ : ∀ k, IsStoppingTime 𝓕 (τ k))
    (hmono : ∀ ω, Monotone fun k ↦ τ k ω) (htop : ∀ ω, τ n ω = ⊤)
    (hcount : ∀ k, (Set.range (τ k)).Countable) {η : ℕ → Ω → ℝ}
    (hη : ∀ k, Measurable[(hτ k).ambientSpace] (η k)) {C : ℝ} (hC : ∀ k, ∀ᵐ ω ∂P, |η k ω| ≤ C)
    (hV : ∀ (t : ι) (ω : Ω), 0 ≤ ∑ k ∈ Finset.range n, {ω | τ k ω < t}.indicator (η k) ω)
    {s t : ι} (hst : s ≤ t) :
    0 ≤ᵐ[P] P[fun ω ↦ ∑ k ∈ Finset.range n, {ω | τ k ω < t}.indicator (η k) ω *
      (X t ω - stoppedValue X (fun ω ↦ min (max (s : WithTop ι) (τ k ω)) t) ω) | 𝓕 s] := by
  let ρ (k : ℕ) (ω : Ω) : WithTop ι := min (max (s : WithTop ι) (τ k ω)) t
  have hρ (k : ℕ) : IsStoppingTime 𝓕 (ρ k) :=
    ((isStoppingTime_const 𝓕 s).max (hτ k)).min_const t
  have hcρ (k : ℕ) : (Set.range (ρ k)).Countable :=
    countable_range_comp (hcount k) fun x ↦ min (max (s : WithTop ι) x) t
  have hsρ (k : ℕ) (ω : Ω) : (s : WithTop ι) ≤ ρ k ω :=
    le_min (le_max_left _ _) (WithTop.coe_le_coe.2 hst)
  have hρt (k : ℕ) (ω : Ω) : ρ k ω ≤ t := min_le_right _ _
  have hρmono {k l : ℕ} (hkl : k ≤ l) (ω : Ω) : ρ k ω ≤ ρ l ω :=
    min_le_min_right _ (max_le_max le_rfl (hmono ω hkl))
  have hint (k : ℕ) : Integrable (stoppedValue X (ρ k)) P :=
    (submartingale_setIntegral_le_of_countable_range hX (hρ k) (hcρ k) (hsρ k) (hρt k)).1
  let Z (j : ℕ) (ω : Ω) : ℝ :=
    max 0 (∑ k ∈ Finset.range (j + 1), {ω | τ k ω < t}.indicator (η k) ω)
  have hZm (j : ℕ) : Measurable[(hρ j).ambientSpace] (Z j) := by
    refine measurable_const.max (Finset.measurable_fun_sum _ fun k hk ↦ ?_)
    exact (measurable_indicator_lt (hτ k) (hcount k) (hη k) (hρ k)).mono (ambientSpace_mono (hρ k)
      (hρ j) (hρmono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))) le_rfl
  have hZC (j : ℕ) : ∀ᵐ ω ∂P, |Z j ω| ≤ ∑ _k ∈ Finset.range (j + 1), C := by
    filter_upwards [ae_all_iff.2 fun k ↦ ae_abs_indicator_le (hC k) {ω | τ k ω < t}] with ω h
    rw [abs_of_nonneg (le_max_left _ _)]
    exact (max_le (abs_nonneg _) (le_abs_self _)).trans
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ h k))
  have heq : (fun ω ↦ ∑ k ∈ Finset.range n, {ω | τ k ω < t}.indicator (η k) ω *
      (X t ω - stoppedValue X (ρ k) ω)) = ∑ j ∈ Finset.range n,
        Z j * (stoppedValue X (ρ (j + 1)) - stoppedValue X (ρ j)) := by
    ext ω
    have h1 : X t ω = stoppedValue X (ρ n) ω := by
      have h2 : ρ n ω = t := by simp [ρ, htop ω]
      rw [stoppedValue, h2]
      rfl
    rw [h1, sum_mul_sub_eq (fun k ↦ {ω | τ k ω < t}.indicator (η k) ω)
      (fun k ↦ stoppedValue X (ρ k) ω) n, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Pi.mul_apply, Pi.sub_apply]
    rcases (hρmono j.le_succ ω).eq_or_lt with h | h
    · have h2 : stoppedValue X (ρ j) ω = stoppedValue X (ρ (j + 1)) ω := by
        rw [stoppedValue, stoppedValue, h]
      rw [h2, sub_self, mul_zero, mul_zero]
    · have h2 : Z j ω = ∑ k ∈ Finset.range (j + 1), {ω | τ k ω < t}.indicator (η k) ω :=
        max_eq_right (coefficient_nonneg hmono hV (Finset.mem_range.1 hj) ω h)
      rw [h2]
  have hstep (j : ℕ) : Integrable (Z j * (stoppedValue X (ρ (j + 1)) - stoppedValue X (ρ j))) P ∧
      0 ≤ᵐ[P] P[Z j * (stoppedValue X (ρ (j + 1)) - stoppedValue X (ρ j)) | 𝓕 s] := by
    obtain ⟨h1, h2⟩ := condExp_mul_tower (hρ j) (hsρ j) (hZm j) (hZC j)
      ((hint (j + 1)).sub (hint j))
    refine ⟨h1, ?_⟩
    have h3 : 0 ≤ᵐ[P] Z j *
        P[stoppedValue X (ρ (j + 1)) - stoppedValue X (ρ j) | (hρ j).ambientSpace] := by
      have h4 := condExp_of_stronglyMeasurable (μ := P) (ambientSpace_le (hρ j))
        (measurable_stoppedValue_of_countable_range hX.1 (hρ j) (hcρ j)).stronglyMeasurable (hint j)
      filter_upwards [condExp_sub (hint (j + 1)) (hint j) (hρ j).ambientSpace,
        submartingale_stoppedValue_ae_le_condExp hX (hρ j) (hρ (j + 1)) (hcρ j) (hcρ (j + 1))
          (hρmono j.le_succ) (hsρ j) (hρt (j + 1))] with ω h5 h6
      rw [Pi.mul_apply, h5, Pi.sub_apply, h4]
      exact mul_nonneg (le_max_left _ _) (sub_nonneg.2 h6)
    filter_upwards [h2, condExp_nonneg (m := 𝓕 s) h3] with ω h5 h6
    rw [h5]
    exact h6
  change 0 ≤ᵐ[P] P[fun ω ↦ ∑ k ∈ Finset.range n, {ω | τ k ω < t}.indicator (η k) ω *
      (X t ω - stoppedValue X (ρ k) ω) | 𝓕 s]
  rw [heq]
  filter_upwards [condExp_finsetSum (s := Finset.range n) (fun j _ ↦ (hstep j).1) (𝓕 s),
    ae_all_iff.2 fun j ↦ (hstep j).2] with ω h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_nonneg fun j _ ↦ h2 j

end Submartingale

section SubmartingaleSum

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] {𝓕 : Filtration ι m}

/-- [kallenberg2021], after Corollary 9.15, for sub-martingales: the elementary stochastic integral
of a non-negative predictable step process `∑ k, η k 1{t > τ k}`, with `τ 0 ≤ τ 1 ≤ ⋯`, is a
sub-martingale. The index set is assumed to have a first element, without which this fails. -/
theorem submartingale_sum_mul_sub_stoppedProcess [OrderBot ι] {X : ι → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) {n : ℕ} {τ : Fin n → Ω → WithTop ι}
    (hτ : ∀ k, IsStoppingTime 𝓕 (τ k)) (hmono : ∀ ω, Monotone fun k ↦ τ k ω)
    (hcount : ∀ k, (Set.range (τ k)).Countable) {η : Fin n → Ω → ℝ}
    (hη : ∀ k, Measurable[(hτ k).ambientSpace] (η k)) {C : ℝ} (hC : ∀ k, ∀ᵐ ω ∂P, |η k ω| ≤ C)
    (hV : ∀ (t : ι) (ω : Ω), 0 ≤ ∑ k, {ω | τ k ω < t}.indicator (η k) ω) :
    Submartingale (fun t ω ↦ ∑ k, η k ω * (X t ω - stoppedProcess X (τ k) t ω)) 𝓕 P := by
  have had : StronglyAdapted 𝓕
      (fun t ω ↦ ∑ k, η k ω * (X t ω - stoppedProcess X (τ k) t ω)) := fun t ↦
    Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
      stronglyAdapted_mul_sub_stoppedProcess hX.1 (hτ k) (hcount k) (hη k) t
  have hint (t : ι) : Integrable (fun ω ↦ ∑ k, η k ω * (X t ω - stoppedProcess X (τ k) t ω)) P := by
    refine integrable_finsetSum _ fun k _ ↦ ?_
    have h := (submartingale_setIntegral_le_of_countable_range hX
      ((isStoppingTime_const 𝓕 t).min (hτ k)) (countable_range_comp (hcount k) _) (i := ⊥)
      (fun ω ↦ le_min (WithTop.coe_le_coe.2 bot_le) bot_le) (fun ω ↦ min_le_left _ _)).1
    exact ((hX.integrable t).sub h).bdd_mul
      ((hη k).mono (ambientSpace_le (hτ k)) le_rfl).aestronglyMeasurable (hC k)
  refine submartingale_of_condExp_sub_nonneg had hint fun s t hst ↦ ?_
  let τ' (k : ℕ) : Ω → WithTop ι := if h : k < n then τ ⟨k, h⟩ else fun _ ↦ ⊤
  let η' (k : ℕ) : Ω → ℝ := if h : k < n then η ⟨k, h⟩ else fun _ ↦ 0
  have hτ'lt {k : ℕ} (h : k < n) : τ' k = τ ⟨k, h⟩ := by simp only [τ', h, dite_true]
  have hτ'ge {k : ℕ} (h : ¬ k < n) : τ' k = fun _ ↦ ⊤ := by simp only [τ', h, dite_false]
  have hη'lt {k : ℕ} (h : k < n) : η' k = η ⟨k, h⟩ := by simp only [η', h, dite_true]
  have hη'ge {k : ℕ} (h : ¬ k < n) : η' k = fun _ ↦ 0 := by simp only [η', h, dite_false]
  have hτ' (k : ℕ) : IsStoppingTime 𝓕 (τ' k) := by
    by_cases h : k < n
    · rw [hτ'lt h]
      exact hτ _
    · rw [hτ'ge h]
      exact (ambientSpace_top 𝓕).1
  have hη' (k : ℕ) : Measurable[(hτ' k).ambientSpace] (η' k) := by
    by_cases h : k < n
    · have key (ρ : Ω → WithTop ι) (hρ : IsStoppingTime 𝓕 ρ) (h' : ρ = τ ⟨k, h⟩) :
          Measurable[hρ.ambientSpace] (η ⟨k, h⟩) := by
        subst h'
        exact hη _
      rw [hη'lt h]
      exact key _ _ (hτ'lt h)
    · rw [hη'ge h]
      exact measurable_const
  have h := submartingale_sum_aux hX (n := n) (τ := τ') (η := η') (C := max C 0) hτ'
    (fun ω k l hkl ↦ by
      by_cases hl : l < n
      · simp only [hτ'lt hl, hτ'lt (hkl.trans_lt hl)]
        exact hmono ω (by exact hkl)
      · simp only [hτ'ge hl]
        exact le_top)
    (fun ω ↦ by rw [hτ'ge (lt_irrefl n)])
    (fun k ↦ by
      by_cases h : k < n
      · rw [hτ'lt h]
        exact hcount _
      · rw [hτ'ge h]
        exact (Set.finite_range_const).countable)
    hη'
    (fun k ↦ by
      by_cases h : k < n
      · rw [hη'lt h]
        filter_upwards [hC ⟨k, h⟩] with ω h1 using h1.trans (le_max_left _ _)
      · rw [hη'ge h]
        exact .of_forall fun ω ↦ by simp)
    (fun r ω ↦ by
      rw [Finset.sum_range]
      simpa only [hτ'lt (Fin.is_lt _), hη'lt (Fin.is_lt _)] using hV r ω)
    hst
  have heq : ((fun ω ↦ ∑ k, η k ω * (X t ω - stoppedProcess X (τ k) t ω)) -
      fun ω ↦ ∑ k, η k ω * (X s ω - stoppedProcess X (τ k) s ω)) =
      fun ω ↦ ∑ k ∈ Finset.range n, {ω | τ' k ω < t}.indicator (η' k) ω *
        (X t ω - stoppedValue X (fun ω ↦ min (max (s : WithTop ι) (τ' k ω)) t) ω) := by
    ext ω
    rw [Pi.sub_apply, ← Finset.sum_sub_distrib, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hτ'lt (Fin.is_lt _), hη'lt (Fin.is_lt _)]
    exact increment_eq X (τ k) (η k) hst ω
  rw [heq]
  exact h

end SubmartingaleSum

/-! ### Discrete time -/

section Discrete

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], after Corollary 9.15, in discrete time: for a bounded predictable sequence
`V`, the sums `∑_{1 ≤ k ≤ n} V k (X k - X (k - 1))` form a martingale if `X` is one, and a
sub-martingale if `X` is one and `V ≥ 0`. -/
theorem martingale_and_submartingale_sum_mul_sub {𝓕 : Filtration ℕ m} {X V : ℕ → Ω → ℝ}
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (hC : ∀ n, ∀ᵐ ω ∂P, |V n ω| ≤ C) :
    (Martingale X 𝓕 P →
      Martingale (fun n ω ↦ ∑ k ∈ Finset.range n, V (k + 1) ω * (X (k + 1) ω - X k ω)) 𝓕 P) ∧
    (Submartingale X 𝓕 P → (∀ n, ∀ᵐ ω ∂P, 0 ≤ V n ω) →
      Submartingale (fun n ω ↦ ∑ k ∈ Finset.range n, V (k + 1) ω * (X (k + 1) ω - X k ω)) 𝓕 P) := by
  have hVm (n : ℕ) : StronglyMeasurable[𝓕 n] (V (n + 1)) := hV.measurable_add_one n
  have hint (hX : ∀ n, Integrable (X n) P) (n : ℕ) :
      Integrable (V (n + 1) * (X (n + 1) - X n)) P :=
    ((hX (n + 1)).sub (hX n)).bdd_mul ((hVm n).mono (𝓕.le n)).aestronglyMeasurable (hC (n + 1))
  have hsum (hX : ∀ n, Integrable (X n) P) (n : ℕ) :
      Integrable (fun ω ↦ ∑ k ∈ Finset.range n, V (k + 1) ω * (X (k + 1) ω - X k ω)) P :=
    integrable_finsetSum _ fun k _ ↦ hint hX k
  have had (hX : StronglyAdapted 𝓕 X) :
      StronglyAdapted 𝓕 (fun n ω ↦ ∑ k ∈ Finset.range n, V (k + 1) ω * (X (k + 1) ω - X k ω)) := by
    intro n
    induction n with
    | zero => simpa using stronglyMeasurable_const
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact (ih.mono (𝓕.mono n.le_succ)).add (((hVm n).mono (𝓕.mono n.le_succ)).mul
        ((hX (n + 1)).sub ((hX n).mono (𝓕.mono n.le_succ))))
  have hdiff (n : ℕ) :
      ((fun ω ↦ ∑ k ∈ Finset.range (n + 1), V (k + 1) ω * (X (k + 1) ω - X k ω)) -
        fun ω ↦ ∑ k ∈ Finset.range n, V (k + 1) ω * (X (k + 1) ω - X k ω)) =
      V (n + 1) * (X (n + 1) - X n) := by
    ext ω
    simp [Finset.sum_range_succ]
  have hpull (hX : ∀ n, Integrable (X n) P) (n : ℕ) :
      P[V (n + 1) * (X (n + 1) - X n) | 𝓕 n] =ᵐ[P] V (n + 1) * P[X (n + 1) - X n | 𝓕 n] :=
    condExp_mul_of_stronglyMeasurable_left (hVm n) (hint hX n) ((hX (n + 1)).sub (hX n))
  refine ⟨fun hX ↦ ?_, fun hX hV0 ↦ ?_⟩
  · refine martingale_of_condExp_sub_eq_zero_nat (had hX.1) (hsum hX.integrable) fun n ↦ ?_
    rw [hdiff]
    filter_upwards [hpull hX.integrable n, condExp_sub (hX.integrable (n + 1)) (hX.integrable n)
      (𝓕 n), hX.condExp_ae_eq n.le_succ, hX.condExp_ae_eq (le_refl n)] with ω h1 h2 h3 h4
    rw [h1, Pi.mul_apply, h2, Pi.sub_apply, h3, h4]
    simp
  · refine submartingale_of_condExp_sub_nonneg_nat (had hX.1) (hsum hX.integrable) fun n ↦ ?_
    rw [hdiff]
    filter_upwards [hpull hX.integrable n, hX.condExp_sub_nonneg n.le_succ, hV0 (n + 1)]
      with ω h1 h2 h3
    rw [h1]
    exact mul_nonneg h3 h2

end Discrete

end Kallenberg.Internal.Martingale
