/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Martingale.Base
public import Kallenberg.Internal.Martingale.Crossings
public import Kallenberg.Internal.Martingale.Debut
public import Kallenberg.Internal.Martingale.HittingTimes
public import Kallenberg.Internal.Martingale.Regularization
public import Kallenberg.Internal.Martingale.OptionalSampling
public import Mathlib.Data.NNRat.Encodable
public import Mathlib.MeasureTheory.Function.Floor

/-! # Auxiliary results ([kallenberg2021], 9.30–9.33)

Lemmas for the proofs of the statements of `Kallenberg.Martingale.ContinuousTime`. -/

set_option linter.style.longFile 1700

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Martingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### 9.30: bounded times -/

section Bounded

private theorem zero_le_time (x : WithTop ℝ≥0) : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ x := by
  cases x with
  | top => exact le_top
  | coe r => exact WithTop.coe_le_coe.2 zero_le

private theorem ambient_le {ι : Type*} [Preorder ι] {𝓕 : Filtration ι m} {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) : hτ.ambientSpace ≤ m := fun _ h ↦ h.1

private theorem ae_le_condExp_of_forall_setIntegral_le {m' : MeasurableSpace Ω} (hm : m' ≤ m)
    {f g : Ω → ℝ} (hf : AEStronglyMeasurable[m'] f P) (hfi : Integrable f P) (hg : Integrable g P)
    (h : ∀ A, MeasurableSet[m'] A → ∫ ω in A, f ω ∂P ≤ ∫ ω in A, g ω ∂P) :
    f ≤ᵐ[P] P[g | m'] := by
  have h1 : P[f | m'] ≤ᵐ[P] P[g | m'] := by
    refine ae_le_of_ae_le_trim (hm := hm) ?_
    refine ae_le_of_forall_setIntegral_le (integrable_condExp.trim hm stronglyMeasurable_condExp)
      (integrable_condExp.trim hm stronglyMeasurable_condExp) fun A hA _ ↦ ?_
    rw [← setIntegral_trim hm stronglyMeasurable_condExp hA,
      ← setIntegral_trim hm stronglyMeasurable_condExp hA, setIntegral_condExp hm hfi hA,
      setIntegral_condExp hm hg hA]
    exact h A hA
  exact (condExp_of_aestronglyMeasurable' hm hf hfi).symm.le.trans h1

private theorem countable_range_min {σ τ : Ω → WithTop ℝ≥0} (hσ : (Set.range σ).Countable)
    (hτ : (Set.range τ).Countable) : (Set.range fun ω ↦ min (σ ω) (τ ω)).Countable := by
  refine (hσ.image2 hτ min).mono ?_
  rintro _ ⟨ω, rfl⟩
  exact Set.mem_image2_of_mem ⟨ω, rfl⟩ ⟨ω, rfl⟩

/-- Optional sampling for a sub-martingale at times with countably many values, integrated over an
event of `𝓕_σ`. -/
private theorem setIntegral_min_le_of_countable {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ)
    (hτ : IsStoppingTime 𝓕 τ) (hcσ : (Set.range σ).Countable) (hcτ : (Set.range τ).Countable)
    {v : ℝ≥0} (hv : ∀ ω, τ ω ≤ v) {A : Set Ω} (hA : MeasurableSet[hσ.ambientSpace] A) :
    ∫ ω in A, stoppedValue X (fun ω ↦ min (σ ω) (τ ω)) ω ∂P ≤ ∫ ω in A, stoppedValue X τ ω ∂P := by
  have hρ := hσ.min hτ
  have hcρ := countable_range_min hcσ hcτ
  have i1 := (submartingale_setIntegral_le_of_countable_range hX hρ hcρ (i := 0)
    (fun _ ↦ zero_le_time _) (fun ω ↦ (min_le_right _ _).trans (hv ω))).1
  have i2 := (submartingale_setIntegral_le_of_countable_range hX hτ hcτ (i := 0)
    (fun _ ↦ zero_le_time _) hv).1
  have hS := measurableSet_ambientSpace_min_inter_le hσ hτ hA
  have hS' : MeasurableSet {ω | σ ω ≤ τ ω} := (measurableSet_ambientSpace_inter_le hσ hτ).1.1
  rw [← integral_inter_add_sdiff hS' i1.integrableOn, ← integral_inter_add_sdiff hS' i2.integrableOn]
  refine add_le_add ?_ (le_of_eq ?_)
  · have h := submartingale_stoppedValue_ae_le_condExp hX hρ hτ hcρ hcτ
      (fun ω ↦ min_le_right _ _) (s := 0) (t := v) (fun _ ↦ zero_le_time _) hv
    exact (setIntegral_mono_ae i1.integrableOn integrable_condExp.integrableOn h).trans
      (setIntegral_condExp (ambient_le hρ) i2 hS).le
  · refine setIntegral_congr_fun (hA.1.diff hS') fun ω hω ↦ ?_
    have h' : ¬ σ ω ≤ τ ω := hω.2
    simp only [stoppedValue, min_eq_right (not_le.1 h').le]

/-- An almost sure limit of a sub-martingale along a non-increasing sequence of bounded optional
times with countably many values is also a limit in `L¹`. -/
private theorem tendsto_eLpNorm_of_antitone_times {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : ∀ n, IsStoppingTime 𝓕 (ρ n))
    (hc : ∀ n, (Set.range (ρ n)).Countable) (hanti : ∀ ω, Antitone fun n ↦ ρ n ω) {v : ℝ≥0}
    (hv : ∀ n ω, ρ n ω ≤ v) {ζ : Ω → ℝ}
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ stoppedValue X (ρ n) ω) atTop (𝓝 (ζ ω))) :
    Integrable ζ P ∧ Tendsto (fun n ↦ eLpNorm (stoppedValue X (ρ n) - ζ) 1 P) atTop (𝓝 0) := by
  let 𝓖 : Filtration ℕᵒᵈ m :=
    { seq := fun n ↦ (hρ (OrderDual.ofDual n)).ambientSpace
      mono' := fun i j hij ↦ ambientSpace_mono _ _ fun ω ↦ hanti ω hij
      le' := fun _ _ hA ↦ hA.1 }
  have hint (n : ℕ) := submartingale_setIntegral_le_of_countable_range hX (hρ n) (hc n) (i := 0)
    (fun _ ↦ zero_le_time _) (hv n)
  have hY : Submartingale (fun n : ℕᵒᵈ ↦ stoppedValue X (ρ (OrderDual.ofDual n))) 𝓖 P :=
    ⟨fun n ↦ (measurable_stoppedValue_of_countable_range hX.1 (hρ _) (hc _)).stronglyMeasurable,
      fun i j hij ↦ submartingale_stoppedValue_ae_le_condExp hX (hρ _) (hρ _) (hc _) (hc _)
        (fun ω ↦ hanti ω hij) (s := 0) (fun _ ↦ zero_le_time _) (hv _), fun n ↦ (hint _).1⟩
  have hU := (submartingale_uniformIntegrable_iff_bounded_mean hY).2
    ⟨max |∫ ω, X 0 ω ∂P| |∫ ω, X v ω ∂P|, fun n ↦ by
      refine abs_le_max_abs_abs ?_ ?_
      · simpa using (hint (OrderDual.ofDual n)).2 Set.univ MeasurableSet.univ
      · have h1 := setIntegral_min_le_of_countable hX (hρ (OrderDual.ofDual n))
          (isStoppingTime_const 𝓕 v) (hc _) (Set.finite_range_const).countable (v := v) (fun _ ↦ le_rfl)
          MeasurableSet.univ
        have h2 : (fun ω ↦ min (ρ (OrderDual.ofDual n) ω) v) = ρ (OrderDual.ofDual n) :=
          funext fun ω ↦ min_eq_left (hv _ ω)
        rw [h2, stoppedValue_const, setIntegral_univ, setIntegral_univ] at h1
        exact h1⟩
  have hU' : UniformIntegrable (fun n ↦ stoppedValue X (ρ n)) 1 P :=
    ⟨hU.1.comp OrderDual.toDual, hU.2.imp fun C hC n ↦ hC (OrderDual.toDual n)⟩
  have hζ := hU'.memLp_of_ae_tendsto h
  exact ⟨memLp_one_iff_integrable.1 hζ, tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    hU'.aestronglyMeasurable hζ hU'.1 h⟩

/-- Right-continuity of a path along finite times that converge from above. -/
private theorem tendsto_stoppedValue_of_le {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hrc : IsRightContinuous fun t ↦ X t ω) {ρ : ℕ → Ω → WithTop ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    (h : Tendsto (fun n ↦ ρ n ω) atTop (𝓝 (τ ω))) (hle : ∀ n, τ ω ≤ ρ n ω)
    (hfin : ∀ n, ρ n ω ≠ ⊤) :
    Tendsto (fun n ↦ stoppedValue X (ρ n) ω) atTop (𝓝 (stoppedValue X τ ω)) := by
  have hτ : τ ω ≠ ⊤ := ne_top_of_le_ne_top (hfin 0) (hle 0)
  have h1 : Tendsto (fun n ↦ (ρ n ω).untopA) atTop (𝓝 (τ ω).untopA) :=
    (WithTop.tendsto_untopA hτ).comp h
  have h2 : ContinuousWithinAt (fun t ↦ X t ω) (Set.Ici (τ ω).untopA) (τ ω).untopA :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc _)
  refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall fun n ↦ ?_⟩)
  have h3 := hle n
  have h4 := hfin n
  rw [Set.mem_Ici]
  generalize ρ n ω = a at *
  generalize τ ω = b at *
  lift a to ℝ≥0 using h4
  lift b to ℝ≥0 using hτ
  exact WithTop.coe_le_coe.1 h3

private theorem isWeaklyOptional_of_isStoppingTime {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : IsWeaklyOptional 𝓕 τ :=
  fun t _ ↦ hτ.measurableSet_lt t

/-- Approximation from above of a bounded optional time by bounded times with countably many
values. -/
private theorem exists_bounded_approx {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {u : ℝ≥0} (hu : ∀ ω, τ ω ≤ u) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime 𝓕 (ρ n)) ∧ (∀ n, (Set.range (ρ n)).Countable) ∧
      (∀ ω, Antitone fun n ↦ ρ n ω) ∧ (∀ n ω, ρ n ω ≤ ((u + 1 : ℝ≥0) : WithTop ℝ≥0)) ∧
      (∀ n ω, τ ω ≤ ρ n ω) ∧ ∀ ω, Tendsto (fun n ↦ ρ n ω) atTop (𝓝 (τ ω)) := by
  obtain ⟨ρ, h1, h2, h3⟩ := exists_isStoppingTime_antitone (isWeaklyOptional_of_isStoppingTime hτ)
  have hu' (ω : Ω) : τ ω ≤ ((u + 1 : ℝ≥0) : WithTop ℝ≥0) :=
    (hu ω).trans (WithTop.coe_le_coe.2 (le_add_of_nonneg_right zero_le))
  refine ⟨fun n ω ↦ min (ρ n ω) ((u + 1 : ℝ≥0) : WithTop ℝ≥0), fun n ↦ (h1 n).min_const _,
    fun n ↦ countable_range_min (h2 n) (Set.finite_range_const).countable,
    fun ω i j hij ↦ min_le_min_right _ ((h3 ω).1 hij), fun n ω ↦ min_le_right _ _,
    fun n ω ↦ le_min ((h3 ω).1.le_of_tendsto (h3 ω).2 n) (hu' ω), fun ω ↦ ?_⟩
  have h4 := (h3 ω).2.min (tendsto_const_nhds (x := ((u + 1 : ℝ≥0) : WithTop ℝ≥0)))
  rwa [min_eq_left (hu' ω)] at h4

/-- Optional sampling for a right-continuous sub-martingale at times `σ` and `τ ≤ u`, integrated
over an event of `𝓕_σ`. The filtration is arbitrary. -/
theorem submartingale_setIntegral_min_le {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) {u : ℝ≥0}
    (hu : ∀ ω, τ ω ≤ u) :
    Integrable (stoppedValue X τ) P ∧ Integrable (stoppedValue X fun ω ↦ min (σ ω) (τ ω)) P ∧
      ∀ A, MeasurableSet[hσ.ambientSpace] A →
        ∫ ω in A, stoppedValue X (fun ω ↦ min (σ ω) (τ ω)) ω ∂P ≤
          ∫ ω in A, stoppedValue X τ ω ∂P := by
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6⟩ := exists_bounded_approx hτ hu
  obtain ⟨η, g1, g2, g3⟩ := exists_isStoppingTime_antitone (isWeaklyOptional_of_isStoppingTime hσ)
  have g5 (n : ℕ) (ω : Ω) : σ ω ≤ η n ω := (g3 ω).1.le_of_tendsto (g3 ω).2 n
  have hfin (n : ℕ) (ω : Ω) : ρ n ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (h4 n ω)
  have hfin' (n : ℕ) (ω : Ω) : min (η n ω) (ρ n ω) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin n ω) (min_le_right _ _)
  obtain ⟨i1, l1⟩ := tendsto_eLpNorm_of_antitone_times hX h1 h2 h3 h4 (ζ := stoppedValue X τ)
    (hrc.mono fun ω hω ↦ tendsto_stoppedValue_of_le hω (h6 ω) (fun n ↦ h5 n ω) fun n ↦ hfin n ω)
  have j1 (n : ℕ) : IsStoppingTime 𝓕 fun ω ↦ min (η n ω) (ρ n ω) := (g1 n).min (h1 n)
  have j2 (n : ℕ) := countable_range_min (g2 n) (h2 n)
  obtain ⟨i2, l2⟩ := tendsto_eLpNorm_of_antitone_times hX (ρ := fun n ω ↦ min (η n ω) (ρ n ω)) j1 j2
    (fun ω i j hij ↦ min_le_min ((g3 ω).1 hij) (h3 ω hij))
    (fun n ω ↦ (min_le_right _ _).trans (h4 n ω))
    (ζ := stoppedValue X fun ω ↦ min (σ ω) (τ ω))
    (hrc.mono fun ω hω ↦ tendsto_stoppedValue_of_le (ρ := fun n ω ↦ min (η n ω) (ρ n ω)) hω
      ((g3 ω).2.min (h6 ω)) (fun n ↦ min_le_min (g5 n ω) (h5 n ω)) fun n ↦ hfin' n ω)
  refine ⟨i1, i2, fun A hA ↦ ?_⟩
  have k1 (n : ℕ) : Integrable (stoppedValue X (ρ n)) P :=
    (submartingale_setIntegral_le_of_countable_range hX (h1 n) (h2 n) (i := 0)
      (fun _ ↦ zero_le_time _) (h4 n)).1
  have k2 (n : ℕ) : Integrable (stoppedValue X fun ω ↦ min (η n ω) (ρ n ω)) P :=
    (submartingale_setIntegral_le_of_countable_range hX (j1 n) (j2 n) (i := 0)
      (fun _ ↦ zero_le_time _) (fun ω ↦ (min_le_right _ _).trans (h4 n ω))).1
  exact le_of_tendsto_of_tendsto' (tendsto_setIntegral_of_L1' _ (.of_forall k2) l2 A)
    (tendsto_setIntegral_of_L1' _ (.of_forall k1) l1 A) fun n ↦
      setIntegral_min_le_of_countable hX (g1 n) (h1 n) (g2 n) (h2 n) (h4 n)
        (ambientSpace_mono hσ (g1 n) (g5 n) _ hA)

private theorem measurable_limsup_seq {Ω' : Type*} {m' : MeasurableSpace Ω'} {f : ℕ → Ω' → ℝ}
    (hf : ∀ n, Measurable (f n)) : Measurable fun ω ↦ limsup (fun n ↦ f n ω) atTop :=
  Measurable.limsup hf

omit [IsProbabilityMeasure P] in
/-- For a right-continuous filtration, the value of a right-continuous adapted process at a bounded
optional time `τ` agrees almost surely with an `𝓕_τ`-measurable variable. -/
private theorem aestronglyMeasurable_stoppedValue {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {u : ℝ≥0} (hu : ∀ ω, τ ω ≤ u) :
    AEStronglyMeasurable[hτ.ambientSpace] (stoppedValue X τ) P := by
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6⟩ := exists_bounded_approx hτ hu
  have hm (k : ℕ) : Measurable[(h1 k).ambientSpace]
      fun ω ↦ limsup (fun n ↦ stoppedValue X (ρ n) ω) atTop := by
    have h : (fun ω ↦ limsup (fun n ↦ stoppedValue X (ρ n) ω) atTop) =
        fun ω ↦ limsup (fun n ↦ stoppedValue X (ρ (n + k)) ω) atTop :=
      funext fun ω ↦ (limsup_nat_add (fun n ↦ stoppedValue X (ρ n) ω) k).symm
    rw [h]
    exact measurable_limsup_seq fun n ↦ (measurable_stoppedValue_of_countable_range hX (h1 _)
      (h2 _)).mono (ambientSpace_mono _ _ fun ω ↦ h3 ω (Nat.le_add_left k n)) le_rfl
  have hle : ⨅ k, (h1 k).ambientSpace ≤ hτ.ambientSpace := by
    intro A hA
    have hA' := MeasurableSpace.measurableSet_iInf.1 hA
    refine (measurableSet_ambientSpace_iff_lt hτ A).2 ⟨(hA' 0).1, fun t ht ↦ ?_⟩
    have h : A ∩ {ω | τ ω < t} = ⋃ k, A ∩ {ω | ρ k ω < t} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_and_left,
        and_congr_right_iff]
      exact fun _ ↦ ⟨fun h ↦ ((h6 ω).eventually (gt_mem_nhds h)).exists,
        fun ⟨k, hk⟩ ↦ (h5 k ω).trans_lt hk⟩
    rw [h]
    exact MeasurableSet.iUnion fun k ↦ ((measurableSet_ambientSpace_iff_lt (h1 k) A).1 (hA' k)).2 t ht
  have hm' : Measurable[hτ.ambientSpace] fun ω ↦ limsup (fun n ↦ stoppedValue X (ρ n) ω) atTop :=
    fun B hB ↦ hle _ (MeasurableSpace.measurableSet_iInf.2 fun k ↦ hm k hB)
  refine ⟨_, hm'.stronglyMeasurable, hrc.mono fun ω hω ↦ ?_⟩
  exact (tendsto_stoppedValue_of_le hω (h6 ω) (fun n ↦ h5 n ω) fun n ↦
    ne_top_of_le_ne_top WithTop.coe_ne_top (h4 n ω)).limsup_eq.symm

/-- [kallenberg2021], Theorem 9.30, bounded times: optional sampling for a right-continuous
sub-martingale and a right-continuous filtration, with the σ-field of the book at `σ`. The time `σ`
is arbitrary and `τ` is almost surely bounded. -/
theorem submartingale_stoppedValue_min_le_condExp {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (hbdd : IsAEBoundedTime P τ) :
    Integrable (stoppedValue X τ) P ∧
      stoppedValue X (fun ω ↦ min (σ ω) (τ ω)) ≤ᵐ[P] P[stoppedValue X τ | hσ.ambientSpace] := by
  obtain ⟨u, hu⟩ := hbdd
  have hτ' : IsStoppingTime 𝓕 fun ω ↦ min (τ ω) u := hτ.min_const u
  have hu' (ω : Ω) : min (τ ω) u ≤ u := min_le_right _ _
  have e1 : stoppedValue X (fun ω ↦ min (τ ω) u) =ᵐ[P] stoppedValue X τ :=
    hu.mono fun ω hω ↦ by simp only [stoppedValue, min_eq_left hω]
  have e2 : stoppedValue X (fun ω ↦ min (σ ω) (min (τ ω) u)) =ᵐ[P]
      stoppedValue X (fun ω ↦ min (σ ω) (τ ω)) :=
    hu.mono fun ω hω ↦ by simp only [stoppedValue, min_eq_left hω]
  obtain ⟨i1, i2, h⟩ := submartingale_setIntegral_min_le hX hrc hσ hτ' hu'
  refine ⟨i1.congr e1, ?_⟩
  have hm := (aestronglyMeasurable_stoppedValue hX.1 hrc (hσ.min hτ')
    fun ω ↦ (min_le_right _ _).trans (hu' ω)).mono
      (ambientSpace_mono (hσ.min hτ') hσ fun ω ↦ min_le_left _ _)
  exact e2.symm.le.trans ((ae_le_condExp_of_forall_setIntegral_le (ambient_le hσ) hm i2 i1 h).trans
    (condExp_congr_ae e1).le)

end Bounded

/-! ### 9.30: a time change of `[0, ∞]` onto `[0, 1]` -/

section Compression

/-- The increasing map from `[0, ∞)` to `[0, ∞]` equal to `s / (1 - s)` for `s < 1` and to `∞` for
`s ≥ 1`. -/
private noncomputable def stretch (s : ℝ≥0) : WithTop ℝ≥0 :=
  if s < 1 then ((s / (1 - s) : ℝ≥0) : WithTop ℝ≥0) else ⊤

/-- The increasing map `t ↦ t / (1 + t)` from `[0, ∞]` to `[0, 1]`. -/
private noncomputable def squeeze (x : WithTop ℝ≥0) : ℝ≥0 :=
  WithTop.recTopCoe (C := fun _ ↦ ℝ≥0) 1 (fun t ↦ t / (1 + t)) x

private theorem stretch_of_lt {s : ℝ≥0} (h : s < 1) :
    stretch s = ((s / (1 - s) : ℝ≥0) : WithTop ℝ≥0) := ite_eq_left h

private theorem stretch_of_ge {s : ℝ≥0} (h : ¬ s < 1) : stretch s = ⊤ := ite_eq_right h

private theorem squeeze_coe (t : ℝ≥0) : squeeze t = t / (1 + t) := rfl

private theorem squeeze_coe_lt_one (t : ℝ≥0) : squeeze t < 1 := by
  rw [squeeze_coe, div_lt_one₀ (by positivity)]
  exact lt_add_of_pos_left t one_pos

private theorem squeeze_le_one (x : WithTop ℝ≥0) : squeeze x ≤ 1 := by
  cases x with
  | top => exact le_rfl
  | coe t => exact (squeeze_coe_lt_one t).le

private theorem squeeze_le_iff {x : WithTop ℝ≥0} {s : ℝ≥0} : squeeze x ≤ s ↔ x ≤ stretch s := by
  by_cases h : s < 1
  · rw [stretch_of_lt h]
    cases x with
    | top => exact iff_of_false (not_le.2 h) (WithTop.not_top_le_coe _)
    | coe t =>
      obtain ⟨c, hc⟩ := exists_add_of_le h.le
      have h1 : 1 - s = c := by rw [hc, add_tsub_cancel_left]
      have h0 : 0 < c := h1 ▸ tsub_pos_of_lt h
      have h2 : t = t * s + t * c := by rw [← mul_add, ← hc, mul_one]
      have h3 : s * (1 + t) = t * s + s := by ring
      rw [squeeze_coe, WithTop.coe_le_coe, div_le_iff₀ (by positivity), h1, le_div_iff₀ h0, h3]
      nth_rw 1 [h2]
      exact add_le_add_iff_left _
  · rw [stretch_of_ge h]
    exact iff_of_true ((squeeze_le_one x).trans (not_lt.1 h)) le_top

private theorem lt_squeeze_iff {x : WithTop ℝ≥0} {s : ℝ≥0} : s < squeeze x ↔ stretch s < x := by
  rw [← not_le, squeeze_le_iff, not_le]

private theorem stretch_squeeze (x : WithTop ℝ≥0) : stretch (squeeze x) = x := by
  cases x with
  | top => exact stretch_of_ge (lt_irrefl _)
  | coe t =>
    have h1 : 1 - t / (1 + t) = 1 / (1 + t) := by
      refine tsub_eq_of_eq_add ?_
      rw [← add_div, div_self (by positivity)]
    rw [stretch_of_lt (squeeze_coe_lt_one t), squeeze_coe, h1]
    congr 1
    field_simp

private theorem stretch_mono : Monotone stretch := fun _ _ h ↦
  squeeze_le_iff.1 ((squeeze_le_iff.2 le_rfl).trans h)

private theorem squeeze_mono : Monotone squeeze := fun _ y h ↦
  squeeze_le_iff.2 (h.trans (stretch_squeeze y).ge)

/-- The filtration `𝓕` in the time scale of `[0, 1]`; from time `1` on it is the ambient σ-field. -/
private noncomputable def compressed (𝓕 : Filtration ℝ≥0 m) : Filtration ℝ≥0 m :=
  𝓕.timeChange (fun s _ ↦ stretch s) (fun s t ↦ @MeasurableSet.const Ω (𝓕 t) (stretch s ≤ t))
    fun _ _ _ h ↦ stretch_mono h

private theorem measurableSet_compressed {𝓕 : Filtration ℝ≥0 m} {s : ℝ≥0} {A : Set Ω} :
    MeasurableSet[compressed 𝓕 s] A ↔
      MeasurableSet[m] A ∧ ∀ t : ℝ≥0, stretch s ≤ t → MeasurableSet[𝓕 t] A := by
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  by_cases h : stretch s ≤ t
  · have h' : A ∩ {_ω : Ω | stretch s ≤ t} = A := Set.inter_eq_left.2 fun _ _ ↦ h
    rw [h']
    exact ⟨fun hA _ ↦ hA, fun hA ↦ hA h⟩
  · have h' : A ∩ {_ω : Ω | stretch s ≤ t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hω ↦ h hω.2
    rw [h']
    exact iff_of_true (@MeasurableSet.empty _ (𝓕 t)) fun h'' ↦ absurd h'' h

private instance isRightContinuous_compressed {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] :
    (compressed 𝓕).IsRightContinuous := by
  refine ⟨fun s A hA ↦ ?_⟩
  rw [Filtration.rightCont_eq] at hA
  simp only [MeasurableSpace.measurableSet_iInf] at hA
  refine measurableSet_compressed.2
    ⟨(measurableSet_compressed.1 (hA (s + 1) (lt_add_one s))).1, fun t ht ↦ ?_⟩
  refine Filtration.IsRightContinuous.measurableSet ?_
  rw [Filtration.rightCont_eq]
  simp only [MeasurableSpace.measurableSet_iInf]
  intro v hv
  exact (measurableSet_compressed.1 (hA (squeeze v)
    (lt_squeeze_iff.2 (ht.trans_lt (WithTop.coe_lt_coe.2 hv))))).2 v (stretch_squeeze v).le

private theorem measurableSet_inter_squeeze {𝓕 : Filtration ℝ≥0 m} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) {A : Set Ω} (hA : MeasurableSet[hσ.ambientSpace] A) (s : ℝ≥0) :
    MeasurableSet[compressed 𝓕 s] (A ∩ {ω | (squeeze (σ ω) : WithTop ℝ≥0) ≤ s}) := by
  have h : A ∩ {ω | (squeeze (σ ω) : WithTop ℝ≥0) ≤ s} = A ∩ {ω | σ ω ≤ stretch s} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_le_coe, squeeze_le_iff]
  rw [h, measurableSet_compressed]
  cases stretch s with
  | top => exact ⟨by simpa using hA.1, fun t ht ↦ absurd ht (WithTop.not_top_le_coe _)⟩
  | coe c => exact ⟨𝓕.le _ _ (hA.2 c), fun t ht ↦ 𝓕.mono (WithTop.coe_le_coe.1 ht) _ (hA.2 c)⟩

private theorem isStoppingTime_squeeze {𝓕 : Filtration ℝ≥0 m} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) :
    IsStoppingTime (compressed 𝓕) fun ω ↦ (squeeze (σ ω) : WithTop ℝ≥0) := fun s ↦ by
  simpa only [Set.univ_inter] using
    measurableSet_inter_squeeze hσ (@MeasurableSet.univ _ hσ.ambientSpace) s

private theorem ambientSpace_squeeze {𝓕 : Filtration ℝ≥0 m} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) :
    (isStoppingTime_squeeze hσ).ambientSpace = hσ.ambientSpace := by
  refine le_antisymm (fun A hA ↦ ⟨hA.1, fun t ↦ ?_⟩) fun A hA ↦
    ⟨hA.1, measurableSet_inter_squeeze hσ hA⟩
  have h := (measurableSet_compressed.1 (hA.2 (squeeze t))).2 t (stretch_squeeze t).le
  have h' : A ∩ {ω | (squeeze (σ ω) : WithTop ℝ≥0) ≤ (squeeze t : ℝ≥0)} = A ∩ {ω | σ ω ≤ t} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_le_coe, squeeze_le_iff,
      stretch_squeeze]
  rwa [h'] at h

/-- The process `X`, followed by the terminal value `ξ`, in the time scale of `[0, 1]`. -/
private noncomputable def compressedProcess (X : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  stoppedValueWithTop X ξ (fun _ ↦ stretch s) ω

private theorem compressedProcess_coe (X : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) {s c : ℝ≥0}
    (h : stretch s = c) : compressedProcess X ξ s = X c := by
  funext ω
  simp only [compressedProcess, stoppedValueWithTop, h]
  rfl

private theorem compressedProcess_top (X : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) {s : ℝ≥0}
    (h : stretch s = ⊤) : compressedProcess X ξ s = ξ := by
  funext ω
  simp only [compressedProcess, stoppedValueWithTop, h]
  rfl

private theorem stoppedValue_compressedProcess (X : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) :
    stoppedValue (compressedProcess X ξ) (fun ω ↦ (squeeze (τ ω) : WithTop ℝ≥0)) =
      stoppedValueWithTop X ξ τ := by
  funext ω
  change stoppedValueWithTop X ξ (fun _ ↦ stretch (squeeze (τ ω))) ω = _
  rw [stretch_squeeze]
  rfl

private theorem submartingale_compressedProcess {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) {ξ : Ω → ℝ} (hξm : Measurable ξ) (hξ : Integrable ξ P)
    (h : ∀ (c : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 c] A →
      ∫ ω in A, X c ω ∂P ≤ ∫ ω in A, ξ ω ∂P) :
    Submartingale (compressedProcess X ξ) (compressed 𝓕) P := by
  refine submartingale_of_setIntegral_le (fun s ↦ ?_) (fun s ↦ ?_) fun s t hst A hA ↦ ?_
  · refine Measurable.stronglyMeasurable fun B hB ↦ measurableSet_compressed.2 ?_
    cases hs : stretch s with
    | top =>
      rw [compressedProcess_top X ξ hs]
      exact ⟨hξm hB, fun t ht ↦ absurd ht (WithTop.not_top_le_coe _)⟩
    | coe c =>
      rw [compressedProcess_coe X ξ hs]
      have h1 := (hX.1 c).measurable hB
      exact ⟨𝓕.le _ _ h1, fun t ht ↦ 𝓕.mono (WithTop.coe_le_coe.1 ht) _ h1⟩
  · cases hs : stretch s with
    | top => rwa [compressedProcess_top X ξ hs]
    | coe c =>
      rw [compressedProcess_coe X ξ hs]
      exact hX.integrable c
  · have hst' := stretch_mono hst
    obtain ⟨-, hA⟩ := measurableSet_compressed.1 hA
    cases hs : stretch s with
    | top =>
      rw [hs, top_le_iff] at hst'
      rw [compressedProcess_top X ξ hs, compressedProcess_top X ξ hst']
    | coe c =>
      rw [compressedProcess_coe X ξ hs]
      have hA' := hA c hs.le
      cases ht : stretch t with
      | top =>
        rw [compressedProcess_top X ξ ht]
        exact h c A hA'
      | coe d =>
        rw [compressedProcess_coe X ξ ht]
        rw [hs, ht] at hst'
        exact hX.setIntegral_le (WithTop.coe_le_coe.1 hst') hA'

private theorem isRightContinuous_compressedProcess {X : ℝ≥0 → Ω → ℝ} (ξ : Ω → ℝ) {ω : Ω}
    (hrc : IsRightContinuous fun t ↦ X t ω) :
    IsRightContinuous fun s ↦ compressedProcess X ξ s ω := by
  intro s
  by_cases hs : s < 1
  · have h1 : ContinuousWithinAt (fun t ↦ X t ω) (Set.Ici (s / (1 - s))) (s / (1 - s)) :=
      continuousWithinAt_Ioi_iff_Ici.1 (hrc _)
    have h2 : ContinuousAt (fun s : ℝ≥0 ↦ s / (1 - s)) s :=
      continuousAt_id.div₀ (continuousAt_const.sub continuousAt_id) (tsub_pos_of_lt hs).ne'
    have h3 : ∀ᶠ r in 𝓝[>] s, r < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)
    have h4 : Tendsto (fun s : ℝ≥0 ↦ s / (1 - s)) (𝓝[>] s) (𝓝[≥] (s / (1 - s))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h2.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [h3, self_mem_nhdsWithin] with r hr hsr
      have h5 := stretch_mono (le_of_lt hsr)
      rw [stretch_of_lt hs, stretch_of_lt hr] at h5
      have h7 : s / (1 - s) ≤ r / (1 - r) := WithTop.coe_le_coe.1 h5
      exact h7
    have h6 := h1.tendsto.comp h4
    change Tendsto _ _ _
    simp only [compressedProcess_coe X ξ (stretch_of_lt hs)]
    refine h6.congr' ?_
    filter_upwards [h3] with r hr
    simp only [Function.comp_apply, compressedProcess_coe X ξ (stretch_of_lt hr)]
  · change Tendsto _ _ _
    simp only [compressedProcess_top X ξ (stretch_of_ge hs)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [compressedProcess_top X ξ (stretch_of_ge fun h ↦ hs (lt_trans hr h))]

/-- Optional sampling at arbitrary optional times for a right-continuous sub-martingale with a
terminal value `ξ`, that is, `X c ≤ E(ξ | 𝓕 c)` for all `c`. -/
private theorem sampling_of_terminal {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) {ξ : Ω → ℝ} (hξm : Measurable ξ)
    (hξ : Integrable ξ P) (h : ∀ (c : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 c] A →
      ∫ ω in A, X c ω ∂P ≤ ∫ ω in A, ξ ω ∂P) {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    Integrable (stoppedValueWithTop X ξ τ) P ∧
      stoppedValueWithTop X ξ (fun ω ↦ min (σ ω) (τ ω)) ≤ᵐ[P]
        P[stoppedValueWithTop X ξ τ | hσ.ambientSpace] := by
  have h1 := submartingale_stoppedValue_min_le_condExp
    (submartingale_compressedProcess hX hξm hξ h)
    (hrc.mono fun ω hω ↦ isRightContinuous_compressedProcess ξ hω) (isStoppingTime_squeeze hσ)
    (isStoppingTime_squeeze hτ) ⟨1, .of_forall fun ω ↦ WithTop.coe_le_coe.2 (squeeze_le_one _)⟩
  have h2 : (fun ω ↦ min (squeeze (σ ω) : WithTop ℝ≥0) (squeeze (τ ω))) =
      fun ω ↦ (squeeze (min (σ ω) (τ ω)) : WithTop ℝ≥0) :=
    funext fun ω ↦ by rw [squeeze_mono.map_min, WithTop.coe_min]
  rwa [h2, stoppedValue_compressedProcess, stoppedValue_compressedProcess X ξ fun ω ↦
    min (σ ω) (τ ω), ambientSpace_squeeze] at h1

end Compression

/-! ### 9.30: unbounded times -/

section Unbounded

private theorem exists_tendsto_atTop_of_dense {f : ℝ≥0 → ℝ} (hrc : IsRightContinuous f)
    {D : Set ℝ≥0} (hD : Dense D) (h : ∀ s : ℕ → D, Monotone s →
      ∃ l, Tendsto (fun n ↦ f (s n)) atTop (𝓝 l)) : ∃ l, Tendsto f atTop (𝓝 l) := by
  have key (ε : ℝ) (hε : 0 < ε) : ∃ t : D, ∀ u : D, t ≤ u → dist (f u) (f t) < ε := by
    by_contra! hc
    choose g hg hg' using hc
    obtain ⟨t₀, ht₀⟩ := hD.nonempty
    let s : ℕ → D := fun n ↦ g^[n] ⟨t₀, ht₀⟩
    have hs (n : ℕ) : s (n + 1) = g (s n) := Function.iterate_succ_apply' g n _
    obtain ⟨l, hl⟩ := h s (monotone_nat_of_le_succ fun n ↦ by rw [hs]; exact hg _)
    have h1 := (hl.comp (tendsto_add_atTop_nat 1)).dist hl
    rw [dist_self] at h1
    refine absurd (ge_of_tendsto' h1 fun n ↦ ?_) (not_le.2 hε)
    simp only [Function.comp_apply, hs]
    exact hg' _
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  obtain ⟨t, ht⟩ := key (ε / 2) (half_pos hε)
  refine ⟨t, fun r hr ↦ ?_⟩
  by_contra! hc
  have h1 : ∀ᶠ v in 𝓝[>] r, ε / 2 < dist (f v) (f t) :=
    ((hrc r).tendsto.dist tendsto_const_nhds).eventually
      (lt_mem_nhds ((half_lt_self hε).trans_le hc))
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  obtain ⟨q, hq, h2, h3⟩ := hD.exists_between hw
  exact absurd (ht ⟨q, hq⟩ (hr.trans h2.le)) (not_lt.2 (le_of_lt (hsub ⟨h2, h3⟩)))

/-- A right-continuous sub-martingale bounded in `L¹` converges almost surely at infinity. -/
theorem submartingale_ae_exists_tendsto_atTop {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) {C : ℝ≥0}
    (hC : ∀ t, eLpNorm (X t) 1 P ≤ C) :
    ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun t ↦ X t ω) atTop (𝓝 l) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable D := hDc.to_subtype
  let 𝓖 : Filtration D m :=
    { seq := fun q ↦ 𝓕 q
      mono' := fun i j hij ↦ 𝓕.mono hij
      le' := fun _ ↦ 𝓕.le _ }
  have hY : Submartingale (fun q : D ↦ X q) 𝓖 P :=
    ⟨fun _ ↦ hX.1 _, fun i j hij ↦ hX.2.1 _ _ hij, fun _ ↦ hX.2.2 _⟩
  filter_upwards [hrc, ae_forall_monotone_or_antitone_exists_tendsto hY
    (lt_of_le_of_lt (iSup_le fun q ↦ hC q) ENNReal.coe_lt_top)] with ω h1 h2
  exact exists_tendsto_atTop_of_dense h1 hDd fun s hs ↦ h2 s (.inl hs)

omit [IsProbabilityMeasure P] in
private theorem uniformIntegrable_of_norm_le {ι : Type*} {f g : ι → Ω → ℝ}
    (hg : UniformIntegrable g 1 P) (hf : ∀ i, AEStronglyMeasurable (f i) P)
    (h : ∀ i, ∀ᵐ ω ∂P, ‖f i ω‖ ≤ ‖g i ω‖) : UniformIntegrable f 1 P := by
  refine ⟨unifIntegrable_iff.2 fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, h1⟩ := unifIntegrable_iff.1 hg.1 ε hε
    exact ⟨δ, hδ, fun i s hs ↦ (eLpNorm_mono_ae (hf i).restrict
      (ae_restrict_of_ae (h i))).trans (h1 i s hs)⟩
  · exact hg.2.imp fun C hC i ↦ (eLpNorm_mono_ae (hf i) (h i)).trans (hC i)

omit [IsProbabilityMeasure P] in
private theorem eLpNorm_one_eq_ofReal {f : Ω → ℝ} (hf : Integrable f P) :
    eLpNorm f 1 P = ENNReal.ofReal (∫ ω, |f ω| ∂P) := by
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hf]
  rfl

/-- A sub-martingale whose positive part is bounded in `L¹` is bounded in `L¹`. -/
private theorem exists_eLpNorm_le {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) {C : ℝ≥0} (hC : ∀ t, eLpNorm (fun ω ↦ (X t ω)⁺) 1 P ≤ C) :
    ∃ C' : ℝ≥0, ∀ t, eLpNorm (X t) 1 P ≤ C' := by
  refine ⟨(2 * (C : ℝ) - ∫ ω, X 0 ω ∂P).toNNReal, fun t ↦ ?_⟩
  have h1 : Integrable (fun ω ↦ (X t ω)⁺) P := (hX.integrable t).pos_part
  have h2 : ∫ ω, (X t ω)⁺ ∂P ≤ C := by
    have h := hC t
    rw [eLpNorm_one_eq_ofReal h1, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top] at h
    simpa only [abs_of_nonneg (posPart_nonneg _), ENNReal.coe_toReal] using h
  have h3 : ∫ ω, X 0 ω ∂P ≤ ∫ ω, X t ω ∂P := by
    simpa using hX.setIntegral_le (zero_le (a := t)) MeasurableSet.univ
  rw [eLpNorm_one_eq_ofReal (hX.integrable t)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 (x : ℝ) : |x| = 2 * x⁺ - x := by
    linarith [posPart_add_negPart x, posPart_sub_negPart x]
  simp_rw [h4]
  rw [integral_sub (h1.const_mul 2) (hX.integrable t), integral_const_mul]
  linarith

/-- The almost sure limit of a sub-martingale with uniformly integrable positive part is a terminal
value. -/
private theorem setIntegral_le_limit {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hU : UniformIntegrable (fun t ω ↦ (X t ω)⁺) 1 P) {ξ : Ω → ℝ}
    (hξ : Integrable ξ P) (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ X t ω) atTop (𝓝 (ξ ω)))
    (c : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 c] A) :
    ∫ ω in A, X c ω ∂P ≤ ∫ ω in A, ξ ω ∂P := by
  have hlim' : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X n ω) atTop (𝓝 (ξ ω)) :=
    hlim.mono fun ω hω ↦ hω.comp tendsto_natCast_atTop_atTop
  have hξ1 : Integrable (fun ω ↦ (ξ ω)⁺) P := hξ.pos_part
  have hξ2 : Integrable (fun ω ↦ (ξ ω)⁻) P := hξ.neg_part
  have hX1 (t : ℝ≥0) : Integrable (fun ω ↦ (X t ω)⁺) P := (hX.integrable t).pos_part
  have hX2 (t : ℝ≥0) : Integrable (fun ω ↦ (X t ω)⁻) P := (hX.integrable t).neg_part
  have hm (f : Ω → ℝ) (hf : Integrable (fun ω ↦ (f ω)⁻) P) (k : ℕ) :
      Integrable (fun ω ↦ min (f ω)⁻ (k : ℝ)) P := hf.inf (integrable_const _)
  have h1 : Tendsto (fun n : ℕ ↦ ∫ ω in A, (X n ω)⁺ ∂P) atTop (𝓝 (∫ ω in A, (ξ ω)⁺ ∂P)) := by
    refine tendsto_setIntegral_of_L1' (F := fun (n : ℕ) ω ↦ (X n ω)⁺) _
      (.of_forall fun n ↦ hX1 n) ?_ A
    exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n ↦ (hX1 n).aestronglyMeasurable) (memLp_one_iff_integrable.2 hξ1)
      (hU.1.comp fun n : ℕ ↦ (n : ℝ≥0))
      (hlim'.mono fun ω hω ↦ (continuous_posPart.tendsto _).comp hω)
  have h2 (k : ℕ) : ∫ ω in A, X c ω ∂P ≤
      ∫ ω in A, (ξ ω)⁺ ∂P - ∫ ω in A, min (ξ ω)⁻ (k : ℝ) ∂P := by
    have h3 : Tendsto (fun n : ℕ ↦ ∫ ω in A, min (X n ω)⁻ (k : ℝ) ∂P) atTop
        (𝓝 (∫ ω in A, min (ξ ω)⁻ (k : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (k : ℝ))
        (fun n ↦ (hm _ (hX2 n) k).aestronglyMeasurable.restrict) (integrable_const _)
        (fun n ↦ .of_forall fun ω ↦ ?_) (ae_restrict_of_ae (hlim'.mono fun ω hω ↦
          ((continuous_negPart.tendsto _).comp hω).min tendsto_const_nhds))
      rw [Real.norm_of_nonneg (le_min (negPart_nonneg _) (Nat.cast_nonneg k))]
      exact min_le_right _ _
    refine ge_of_tendsto (h1.sub h3) ?_
    obtain ⟨N, hN⟩ := exists_nat_ge c
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (hX.setIntegral_le (hN.trans (Nat.cast_le.2 hn)) hA).trans ?_
    rw [← integral_sub (hX1 n).integrableOn (hm _ (hX2 n) k).integrableOn]
    refine integral_mono (hX.integrable _).integrableOn
      ((hX1 n).sub (hm _ (hX2 n) k)).integrableOn fun ω ↦ ?_
    have h4 := posPart_sub_negPart (X n ω)
    have h5 := min_le_left (X n ω)⁻ (k : ℝ)
    simp only
    linarith
  have h6 : Tendsto (fun k : ℕ ↦ ∫ ω in A, min (ξ ω)⁻ (k : ℝ) ∂P) atTop
      (𝓝 (∫ ω in A, (ξ ω)⁻ ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ (ξ ω)⁻)
      (fun n ↦ (hm _ hξ2 n).aestronglyMeasurable.restrict) hξ2.integrableOn
      (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
    · rw [Real.norm_of_nonneg (le_min (negPart_nonneg _) (Nat.cast_nonneg n))]
      exact min_le_left _ _
    · obtain ⟨N, hN⟩ := exists_nat_ge (ξ ω)⁻
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (min_eq_left (hN.trans (Nat.cast_le.2 hn))).symm
  refine (ge_of_tendsto' (tendsto_const_nhds.sub h6) h2).trans (le_of_eq ?_)
  rw [← integral_sub hξ1.integrableOn hξ2.integrableOn]
  simp only [posPart_sub_negPart]

/-- [kallenberg2021], Theorem 9.30, unbounded times: the positive part is uniformly integrable iff
optional sampling holds for all pairs of optional times, for some integrable value of the process at
infinity. This value may be taken to be the almost sure limit (second form); conversely, it is
enough that sampling hold with some integrable value at infinity (third form). -/
theorem submartingale_uniformIntegrable_posPart_tfae {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    [UniformIntegrable (fun t ω ↦ (X t ω)⁺) 1 P,
      ∃ ξ : Ω → ℝ, Integrable ξ P ∧ (∀ᵐ ω ∂P, Tendsto (fun t ↦ X t ω) atTop (𝓝 (ξ ω))) ∧
        ∀ (σ τ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ), IsStoppingTime 𝓕 τ →
          Integrable (stoppedValueWithTop X ξ τ) P ∧
            stoppedValueWithTop X ξ (fun ω ↦ min (σ ω) (τ ω)) ≤ᵐ[P]
              P[stoppedValueWithTop X ξ τ | hσ.ambientSpace],
      ∃ ξ : Ω → ℝ, Integrable ξ P ∧
        ∀ (σ τ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ), IsStoppingTime 𝓕 τ →
          Integrable (stoppedValueWithTop X ξ τ) P ∧
            stoppedValueWithTop X ξ (fun ω ↦ min (σ ω) (τ ω)) ≤ᵐ[P]
              P[stoppedValueWithTop X ξ τ | hσ.ambientSpace]].TFAE := by
  tfae_have 1 → 2 := by
    intro hU
    obtain ⟨C, hC⟩ := hU.2
    obtain ⟨C', hC'⟩ := exists_eLpNorm_le hX hC
    have hξm : Measurable fun ω ↦ limsup (fun n : ℕ ↦ X n ω) atTop :=
      measurable_limsup_seq fun n ↦ ((hX.1 n).mono (𝓕.le n)).measurable
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ X t ω) atTop
        (𝓝 (limsup (fun n : ℕ ↦ X n ω) atTop)) := by
      filter_upwards [submartingale_ae_exists_tendsto_atTop hX hrc hC'] with ω ⟨l, hl⟩
      have h : limsup (fun n : ℕ ↦ X n ω) atTop = l :=
        (hl.comp tendsto_natCast_atTop_atTop).limsup_eq
      rwa [h]
    have hξ : Integrable (fun ω ↦ limsup (fun n : ℕ ↦ X n ω) atTop) P := by
      refine memLp_one_iff_integrable.1 (lt_of_le_of_lt (Lp.eLpNorm_lim_le_liminf_eLpNorm
        (fun n : ℕ ↦ (hX.integrable n).aestronglyMeasurable) _ hξm.aestronglyMeasurable
          (hlim.mono fun ω hω ↦ hω.comp tendsto_natCast_atTop_atTop))
        (lt_of_le_of_lt (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
          (ENNReal.coe_lt_top (r := C'))))
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (hC' n)
    exact ⟨_, hξ, hlim, fun σ τ hσ hτ ↦ sampling_of_terminal hX hrc hξm hξ
      (fun c A hA ↦ setIntegral_le_limit hX hU hξ hlim c hA) hσ hτ⟩
  tfae_have 2 → 3 := fun ⟨ξ, h1, _, h2⟩ ↦ ⟨ξ, h1, h2⟩
  tfae_have 3 → 1 := by
    rintro ⟨ξ, hξ, h⟩
    refine uniformIntegrable_of_norm_le (hξ.uniformIntegrable_condExp_filtration (f := 𝓕))
      (fun t ↦ (hX.integrable t).pos_part.aestronglyMeasurable) fun t ↦ ?_
    obtain ⟨h1, h2⟩ := ambientSpace_const 𝓕 t
    have h3 := (h (fun _ ↦ t) (fun _ ↦ ⊤) h1 (ambientSpace_top 𝓕).choose).2
    rw [h2] at h3
    have h4 : stoppedValueWithTop X ξ (fun _ ↦ min (t : WithTop ℝ≥0) ⊤) = X t := by
      funext ω
      simp only [stoppedValueWithTop, min_top_right]
      rfl
    have h5 : stoppedValueWithTop X ξ (fun _ ↦ ⊤) = ξ := rfl
    rw [h4, h5] at h3
    filter_upwards [h3] with ω hω
    rw [Real.norm_of_nonneg (posPart_nonneg _), Real.norm_eq_abs]
    exact max_le (hω.trans (le_abs_self _)) (abs_nonneg _)
  tfae_finish

end Unbounded

/-! ### Reduction to complete filtrations and regular paths -/

section Reduction

/-- A right-continuous sub-martingale is a sub-martingale for the augmented filtration, on the
completed space. -/
theorem submartingale_augmentation {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    Submartingale (Ω := NullMeasurableSpace Ω P) X (𝓕.augmentation P) P.completion :=
  submartingale_augmentation_of_rational_rightLimit hX
    (hrc.mono fun _ hω t ↦ (hω t).tendsto.comp tendsto_comap)

omit [IsProbabilityMeasure P] in
private theorem stronglyMeasurable_of_ae_eq {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P)
    {f g : Ω → ℝ} {t : ℝ≥0} (hf : StronglyMeasurable[𝓕 t] f) (h : f =ᵐ[P] g) :
    StronglyMeasurable[𝓕 t] g := by
  refine Measurable.stronglyMeasurable fun B hB ↦ ?_
  have h1 : MeasurableSet[𝓕 t] {ω | f ω ≠ g ω} := h𝓕.measurableSet_of_null t _ (ae_iff.1 h)
  have h2 : MeasurableSet[𝓕 t] (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) :=
    h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right (ae_iff.1 h))
  have h3 : g ⁻¹' B = (f ⁻¹' B \ {ω | f ω ≠ g ω}) ∪ (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    by_cases hω : f ω = g ω
    · simp [hω]
    · simp [hω]
  rw [h3]
  exact ((hf.measurable hB).diff h1).union h2

omit [IsProbabilityMeasure P] in
/-- For a complete filtration, a sub-martingale may be replaced by zero off an almost sure event. -/
private theorem submartingale_indicator {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P) {G : Set Ω} (hG : ∀ᵐ ω ∂P, ω ∈ G) :
    Submartingale (fun t ↦ G.indicator (X t)) 𝓕 P := by
  have h (t : ℝ≥0) : X t =ᵐ[P] G.indicator (X t) :=
    hG.mono fun ω hω ↦ (Set.indicator_of_mem hω _).symm
  exact hX.congr (fun t ↦ stronglyMeasurable_of_ae_eq h𝓕 (hX.1 t) (h t)) h

private theorem isRightContinuous_indicator {X : ℝ≥0 → Ω → ℝ} {G : Set Ω}
    (hG : ∀ ω ∈ G, IsRightContinuous fun t ↦ X t ω) (ω : Ω) :
    IsRightContinuous fun t ↦ G.indicator (X t) ω := by
  by_cases hω : ω ∈ G
  · simpa only [Set.indicator_of_mem hω] using hG ω hω
  · simp only [Set.indicator_of_notMem hω]
    exact IsRightContinuous.const

private theorem forall_nonneg_of_dense {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) {D : Set ℝ≥0}
    (hD : Dense D) (h : ∀ q ∈ D, 0 ≤ f q) (t : ℝ≥0) : 0 ≤ f t := by
  by_contra! hc
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((hf t).tendsto.eventually (gt_mem_nhds hc))
  obtain ⟨q, hq, h2, h3⟩ := hD.exists_between hw
  exact absurd (h q hq) (not_le.2 (hsub ⟨h2, h3⟩))

omit [IsProbabilityMeasure P] in
private theorem ae_forall_nonneg {X : ℝ≥0 → Ω → ℝ}
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) (h : ∀ t, ∀ᵐ ω ∂P, 0 ≤ X t ω) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  filter_upwards [hrc, (ae_ball_iff hDc).2 fun q _ ↦ h q] with ω h1 h2
  exact forall_nonneg_of_dense h1 hDd h2

private theorem isStoppingTime_of_isWeaklyOptional {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) : IsStoppingTime 𝓕 τ := by
  have h := isWeaklyOptional_iff.1 hτ
  rwa [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)] at h

private theorem mem_closure_of_hittingPos {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hrc : IsRightContinuous fun t ↦ X t ω) {B : Set ℝ} {r : ℝ≥0}
    (h : hittingPos X B ω = r) : X r ω ∈ closure B := by
  by_contra hc
  have h1 : ContinuousWithinAt (fun t ↦ X t ω) (Set.Ici r) r :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc r)
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (h1.tendsto.eventually (isClosed_closure.isOpen_compl.mem_nhds hc))
  obtain ⟨s, hs0, hs, hsw⟩ := hittingPos_lt_iff.1 (h.trans_lt (WithTop.coe_lt_coe.2 hw))
  have hrs : (r : WithTop ℝ≥0) ≤ s := h ▸ sInf_le ⟨s, ⟨hs0, hs⟩, rfl⟩
  exact hsub ⟨WithTop.coe_le_coe.1 hrs, WithTop.coe_lt_coe.1 hsw⟩ (subset_closure hs)

end Reduction

/-! ### 9.32 -/

section Absorption

private theorem hittingPos_lt_of_lt {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hrc : IsRightContinuous fun t ↦ X t ω) {c : ℝ} {r q : ℝ≥0} (hr : X r ω < c) (hrq : r < q) :
    hittingPos X (Set.Iio c) ω < q := by
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((hrc r).tendsto.eventually (gt_mem_nhds hr))
  obtain ⟨s, h1, h2⟩ : ∃ s : ℝ≥0, r < s ∧ s < min w q := exists_between (lt_min hw hrq)
  exact hittingPos_lt_iff.2 ⟨s, zero_le.trans_lt h1, hsub ⟨h1, h2.trans_le (min_le_left _ _)⟩,
    WithTop.coe_lt_coe.2 (h2.trans_le (min_le_right _ _))⟩

/-- At a fixed time, a nonnegative super-martingale vanishes almost surely on the event that it came
arbitrarily close to zero before. -/
private theorem ae_eq_zero_of_hittingPos_le {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → ℝ} (hX : Supermartingale X 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) (h0 : ∀ t ω, 0 ≤ X t ω) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ n : ℕ, hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ t) → X t ω = 0 := by
  have hτ (n : ℕ) : IsStoppingTime 𝓕 (hittingPos X (Set.Iio (1 / ((n : ℝ) + 1)))) :=
    isStoppingTime_of_isWeaklyOptional (isWeaklyOptional_hittingPos_of_isOpen
      (fun t ↦ (hX.1 t).measurable) hrc measurableSet_Iio isOpen_Iio)
  have hB (n : ℕ) : MeasurableSet {ω | hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ t} :=
    𝓕.le t _ (hτ n t)
  have key (n : ℕ) : ∫ ω in {ω | hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ t}, X t ω ∂P ≤
      1 / ((n : ℝ) + 1) := by
    obtain ⟨-, i2, h3⟩ := submartingale_setIntegral_min_le hX.neg
      (.of_forall fun ω ↦ (hrc ω).neg) (hτ n) (isStoppingTime_const 𝓕 t) (u := t)
      fun _ ↦ le_rfl
    have hA : MeasurableSet[(hτ n).ambientSpace]
        {ω | hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ t} := by
      refine ⟨hB n, fun s ↦ ?_⟩
      have h : {ω | hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ t} ∩
          {ω | hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ s} =
          {ω | hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ (min t s : ℝ≥0)} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_min, le_min_iff]
      rw [h]
      exact 𝓕.mono (min_le_right _ _) _ (hτ n _)
    have h4 := h3 _ hA
    have e1 : ∫ ω in {ω | hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ t},
        stoppedValue (-X) (fun _ ↦ (t : WithTop ℝ≥0)) ω ∂P =
          -∫ ω in {ω | hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ t}, X t ω ∂P :=
      integral_neg _
    have e2 : ∫ ω in {ω | hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ t},
        -(1 / ((n : ℝ) + 1)) ∂P ≤ ∫ ω in {ω | hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ t},
          stoppedValue (-X)
            (fun ω ↦ min (hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω) (t : WithTop ℝ≥0)) ω ∂P := by
      refine setIntegral_mono_on (integrable_const _).integrableOn i2.integrableOn (hB n)
        fun ω hω ↦ ?_
      have hω' : hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ t := hω
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hω')
      have h5 := mem_closure_of_hittingPos (hrc ω) hr.symm
      rw [closure_Iio] at h5
      have h6 := (min_eq_left hω').trans hr.symm
      simp only [stoppedValue, h6]
      exact neg_le_neg h5
    rw [setIntegral_const, smul_eq_mul] at e2
    have h6 : P.real {ω | hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ t} ≤ 1 :=
      measureReal_le_one
    have h7 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [e1] at h4
    nlinarith
  have hC : MeasurableSet (⋂ n : ℕ, {ω | hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ t}) :=
    MeasurableSet.iInter hB
  have h1 : ∫ ω in ⋂ n : ℕ, {ω | hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ t}, X t ω ∂P ≤ 0 :=
    ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦
      (setIntegral_mono_set (hX.integrable t).integrableOn (.of_forall fun ω ↦ h0 t ω)
        (Set.iInter_subset _ n).eventuallyLE).trans (key n)
  have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun ω ↦ h0 t ω)
    (hX.integrable t).integrableOn).1 (le_antisymm h1 (setIntegral_nonneg hC fun ω _ ↦ h0 t ω))
  filter_upwards [(ae_restrict_iff' hC).1 h2] with ω hω h
  exact hω (Set.mem_iInter.2 h)

private theorem eq_zero_of_debut_le {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hrc : IsRightContinuous fun t ↦ X t ω) {D : Set ℝ≥0} (hD : Dense D)
    (h : ∀ q ∈ D, (∀ n : ℕ, hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ q) → X q ω = 0)
    {t : ℝ≥0} (ht : debut {p : ℝ≥0 × Ω | min (X p.1 p.2)
      (Function.leftLim (fun s ↦ X s p.2) p.1) = 0} ω ≤ t) : X t ω = 0 := by
  have key (q : ℝ≥0) (hq : t < q) (n : ℕ) :
      hittingPos X (Set.Iio (1 / ((n : ℝ) + 1))) ω ≤ q := by
    obtain ⟨_, ⟨s, hs, rfl⟩, hsq⟩ := sInf_lt_iff.1 (ht.trans_lt (WithTop.coe_lt_coe.2 hq))
    have hsq' : s < q := WithTop.coe_lt_coe.1 hsq
    have hs' : min (X s ω) (Function.leftLim (fun s ↦ X s ω) s) = 0 := hs
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases h1 : X s ω = 0
    · exact (hittingPos_lt_of_lt hrc (h1.trans_lt hpos) hsq').le
    have h2 : Function.leftLim (fun s ↦ X s ω) s = 0 := by
      rcases min_choice (X s ω) (Function.leftLim (fun s ↦ X s ω) s) with h3 | h3
      · exact absurd (h3.symm.trans hs') h1
      · exact h3.symm.trans hs'
    rcases eq_or_neBot (𝓝[<] s) with h3 | h3
    · exact absurd ((leftLim_eq_of_eq_bot (fun s ↦ X s ω) h3).symm.trans h2) h1
    by_cases h4 : ∃ y, Tendsto (fun s ↦ X s ω) (𝓝[<] s) (𝓝 y)
    · have h5 := tendsto_leftLim_of_tendsto h4
      rw [h2] at h5
      obtain ⟨r, hr1, hr2⟩ := ((h5.eventually (gt_mem_nhds hpos)).and self_mem_nhdsWithin).exists
      exact (hittingPos_lt_of_lt hrc hr1 (lt_trans hr2 hsq')).le
    · exact absurd ((leftLim_eq_of_not_tendsto (fun s ↦ X s ω) h4).symm.trans h2) h1
  by_contra hc
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((hrc t).tendsto.eventually (isOpen_ne.mem_nhds hc))
  obtain ⟨q, hq, h2, h3⟩ := hD.exists_between hw
  exact hsub ⟨h2, h3⟩ (h q hq (key q h2))

private theorem ae_eq_zero_of_debut_le_of_isCompleteFor {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale (-X) 𝓕 P) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hnonneg : ∀ t, ∀ᵐ ω ∂P, 0 ≤ X t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      debut {p : ℝ≥0 × Ω | min (X p.1 p.2) (Function.leftLim (fun s ↦ X s p.2) p.1) = 0} ω ≤ t →
        X t ω = 0 := by
  let G : Set Ω := {ω | (IsRightContinuous fun t ↦ X t ω) ∧ ∀ t, 0 ≤ X t ω}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := hrc.and (ae_forall_nonneg hrc hnonneg)
  let Y : ℝ≥0 → Ω → ℝ := fun t ↦ G.indicator (X t)
  have hY : Supermartingale Y 𝓕 P := by
    have h := (submartingale_indicator h𝓕 hX hG).neg
    have h' : (-fun t ↦ G.indicator ((-X) t)) = Y := by
      funext t ω
      by_cases hω : ω ∈ G <;> simp [Y, hω]
    rwa [h'] at h
  have hYX (ω : Ω) (hω : ω ∈ G) (t : ℝ≥0) : Y t ω = X t ω := Set.indicator_of_mem hω _
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  filter_upwards [hG, (ae_ball_iff hDc).2 fun q _ ↦ ae_eq_zero_of_hittingPos_le hY
    (isRightContinuous_indicator fun ω hω ↦ hω.1)
    (fun t ω ↦ Set.indicator_nonneg (fun ω hω ↦ hω.2 t) ω) q] with ω h1 h2 t ht
  refine eq_zero_of_debut_le h1.1 hDd (fun q hq h ↦ ?_) ht
  rw [← hYX ω h1]
  refine h2 q hq fun n ↦ le_trans (le_of_eq ?_) (h n)
  simp only [hittingPos, hYX ω h1]

/-- [kallenberg2021], Lemma 9.32: almost surely, a nonnegative right-continuous super-martingale
vanishes from the first time `τ` on at which the process or its left limit is zero. The left limit
is Mathlib's `Function.leftLim`: it is `X 0` at time `0`, and `X t` if there is no left limit at
`t`. -/
theorem supermartingale_ae_eq_zero_of_debut_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Supermartingale X 𝓕 P) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hnonneg : ∀ t, 0 ≤ᵐ[P] X t) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      debut {p : ℝ≥0 × Ω | min (X p.1 p.2) (Function.leftLim (fun s ↦ X s p.2) p.1) = 0} ω ≤ t →
        X t ω = 0 := by
  have h3 := submartingale_augmentation hX.neg (hrc.mono fun ω hω ↦ hω.neg)
  obtain ⟨⟨h1, h2, -⟩, -⟩ := augmentation_isLeast 𝓕 P
  have hP : IsProbabilityMeasure P.completion :=
    ⟨(Measure.completion_apply P Set.univ).trans measure_univ⟩
  exact ae_eq_zero_of_debut_le_of_isCompleteFor (Ω := NullMeasurableSpace Ω P) (P := P.completion)
    h2 h3 hrc hnonneg

end Absorption

/-! ### 9.31 -/

section Exit

private theorem measurableSet_exists_ne_zero {M : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (M t))
    (hc : ∀ ω, Continuous fun t ↦ M t ω) : MeasurableSet {ω | ∃ t, M t ω ≠ 0} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have h : {ω | ∃ t, M t ω ≠ 0} = ⋃ q ∈ D, {ω | M q ω ≠ 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨q, _, hq⟩ ↦ ⟨q, hq⟩⟩
    obtain ⟨q, h1, h2⟩ := hDd.exists_mem_open (isOpen_ne.preimage (hc ω)) ⟨t, ht⟩
    exact ⟨q, h1, h2⟩
  rw [h]
  exact MeasurableSet.biUnion hDc fun q _ ↦ (hm q (measurableSet_singleton 0)).compl

/-- The first inequality of [kallenberg2021], Corollary 9.31, for regular paths. -/
private theorem measureReal_hittingPos_lt_le {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P) (hc : ∀ ω, Continuous fun t ↦ M t ω)
    (h0 : ∀ ω, M 0 ω = 0) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    MeasurableSet {ω | hittingPos M {a} ω < hittingPos M {b} ω} ∧
      P.real {ω | hittingPos M {a} ω < hittingPos M {b} ω} * (b - a) ≤
        b * P.real {ω | ∃ t, M t ω ≠ 0} := by
  have hτ (x : ℝ) : IsStoppingTime 𝓕 (hittingPos M {x}) :=
    isStoppingTime_of_isWeaklyOptional (isWeaklyOptional_hittingPos_of_isClosed
      (fun t ↦ (hM.1 t).measurable) hc isClosed_singleton)
  have hE := measurableSet_exists_ne_zero (fun t ↦ ((hM.1 t).mono (𝓕.le t)).measurable) hc
  have hS : MeasurableSet {ω | hittingPos M {a} ω < hittingPos M {b} ω} :=
    measurableSet_lt (hτ a).measurable' (hτ b).measurable'
  refine ⟨hS, ?_⟩
  set E : Set Ω := {ω | ∃ t, M t ω ≠ 0} with hEdef
  let A : ℕ → Set Ω := fun n ↦ {ω | hittingPos M {a} ω < hittingPos M {b} ω} ∩
    {ω | hittingPos M {a} ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
  have hA (n : ℕ) : MeasurableSet (A n) := hS.inter (𝓕.le _ _ (hτ a n))
  have hval {x : ℝ} {ω : Ω} {r : ℝ≥0} (h : hittingPos M {x} ω = r) : M r ω = x := by
    simpa using mem_closure_of_hittingPos (hc ω).isRightContinuous h
  have hAE (n : ℕ) : A n ⊆ E := by
    rintro ω ⟨-, h2⟩
    have h2' : hittingPos M {a} ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := h2
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h2')
    exact ⟨r, by rw [hval hr.symm]; exact ha.ne⟩
  have key (n : ℕ) : P.real (A n) * (b - a) ≤ b * P.real E := by
    obtain ⟨-, i2, h3⟩ := submartingale_setIntegral_min_le hM.neg.submartingale
      (.of_forall fun ω ↦ (hc ω).neg.isRightContinuous) ((hτ a).min (hτ b))
      (isStoppingTime_const 𝓕 (n : ℝ≥0)) (u := n) fun _ ↦ le_rfl
    have h4 := h3 _ MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h4
    have h5 : ∫ ω, stoppedValue (-M) (fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) ω ∂P = 0 := by
      have h := hM.setIntegral_eq (zero_le (a := (n : ℝ≥0))) (s := Set.univ) MeasurableSet.univ
      simp only [setIntegral_univ, h0, integral_zero] at h
      rw [stoppedValue_const]
      exact (integral_neg _).trans (by rw [← h, neg_zero])
    rw [h5] at h4
    have h6 : ∫ ω, (E.indicator (fun _ ↦ -b) ω + (A n).indicator (fun _ ↦ b - a) ω) ∂P ≤
        ∫ ω, stoppedValue (-M)
          (fun ω ↦ min (min (hittingPos M {a} ω) (hittingPos M {b} ω)) ((n : ℝ≥0) : WithTop ℝ≥0))
            ω ∂P := by
      refine integral_mono (((integrable_const _).indicator hE).add
        ((integrable_const _).indicator (hA n))) i2 fun ω ↦ ?_
      by_cases h1 : ω ∈ E
      · by_cases h2 : ω ∈ A n
        · obtain ⟨h7, h8⟩ := id h2
          have h7' : hittingPos M {a} ω < hittingPos M {b} ω := h7
          have h8' : hittingPos M {a} ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := h8
          obtain ⟨r, hr⟩ :=
            WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h8')
          have h9 : min (min (hittingPos M {a} ω) (hittingPos M {b} ω))
              ((n : ℝ≥0) : WithTop ℝ≥0) = r := by
            rw [min_eq_left h7'.le, min_eq_left h8', hr]
          have h10 : stoppedValue (-M) (fun ω ↦ min (min (hittingPos M {a} ω) (hittingPos M {b} ω))
              ((n : ℝ≥0) : WithTop ℝ≥0)) ω = -a := by
            simp only [stoppedValue, h9]
            exact congrArg Neg.neg (hval hr.symm)
          simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          rw [h10]
          linarith
        · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top
            (min_le_right (min (hittingPos M {a} ω) (hittingPos M {b} ω)) ((n : ℝ≥0) : WithTop ℝ≥0)))
          have h9 : (r : WithTop ℝ≥0) ≤ hittingPos M {b} ω :=
            hr.trans_le ((min_le_left _ _).trans (min_le_right _ _))
          have h10 : M r ω ≤ b := by
            by_contra! hlt
            obtain ⟨s, hs, hsb⟩ := intermediate_value_Icc (zero_le (a := r)) (hc ω).continuousOn
              (show b ∈ Set.Icc (M 0 ω) (M r ω) from ⟨(h0 ω).trans_le hb.le, hlt.le⟩)
            have hsb' : M s ω = b := hsb
            have hs0 : 0 < s := pos_iff_ne_zero.2 fun h ↦ by
              rw [h, h0] at hsb'
              exact hb.ne hsb'
            have hsr : s < r := lt_of_le_of_ne hs.2 fun h ↦ by
              rw [h] at hsb'
              exact hlt.ne' hsb'
            exact absurd (h9.trans (sInf_le ⟨s, ⟨hs0, hsb'⟩, rfl⟩))
              (not_le.2 (WithTop.coe_lt_coe.2 hsr))
          simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, stoppedValue, ← hr,
            add_zero]
          exact neg_le_neg h10
      · have h2 : ω ∉ A n := fun h ↦ h1 (hAE n h)
        have h3 (t : ℝ≥0) : M t ω = 0 := by_contra fun h ↦ h1 ⟨t, h⟩
        simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, stoppedValue, h3]
    rw [integral_add ((integrable_const _).indicator hE) ((integrable_const _).indicator (hA n)),
      integral_indicator_const _ hE, integral_indicator_const _ (hA n), smul_eq_mul,
      smul_eq_mul] at h6
    linarith
  have hmono : Monotone A := by
    intro i j hij ω hω
    have h1 : hittingPos M {a} ω ≤ ((i : ℝ≥0) : WithTop ℝ≥0) := hω.2
    have h2 : hittingPos M {a} ω ≤ ((j : ℝ≥0) : WithTop ℝ≥0) :=
      h1.trans (WithTop.coe_le_coe.2 (Nat.cast_le.2 hij))
    exact ⟨hω.1, h2⟩
  have hU : ⋃ n, A n = {ω | hittingPos M {a} ω < hittingPos M {b} ω} := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun n ↦ Set.inter_subset_left) fun ω hω ↦ ?_
    have hω' : hittingPos M {a} ω < hittingPos M {b} ω := hω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hω'.ne_top
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact Set.mem_iUnion.2 ⟨n, hω, by
      change hittingPos M {a} ω ≤ _
      rw [← hr]
      exact WithTop.coe_le_coe.2 hn⟩
  have hlim : Tendsto (fun n ↦ P.real (A n)) atTop
      (𝓝 (P.real {ω | hittingPos M {a} ω < hittingPos M {b} ω})) := by
    rw [← hU]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hmono)
  exact le_of_tendsto' (hlim.mul_const _) key

private theorem hittingPos_neg (M : ℝ≥0 → Ω → ℝ) (x : ℝ) :
    hittingPos (-M) {-x} = hittingPos M {x} := by
  funext ω
  simp only [hittingPos, Pi.neg_apply, Set.mem_singleton_iff, neg_inj]

private theorem hittingPos_estimates_of_isCompleteFor {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) {a b : ℝ} (ha : a < 0)
    (hb : 0 < b) :
    NullMeasurableSet {ω | ∃ t, M t ω ≠ 0} P ∧
      NullMeasurableSet {ω | hittingPos M {b} ω < hittingPos M {a} ω} P ∧
      P.real {ω | hittingPos M {a} ω < hittingPos M {b} ω} * (b - a) ≤
        b * P.real {ω | ∃ t, M t ω ≠ 0} ∧
      P.real {ω | hittingPos M {b} ω < hittingPos M {a} ω} * (b - a) ≤
        -a * P.real {ω | ∃ t, M t ω ≠ 0} := by
  let G : Set Ω := {ω | (Continuous fun t ↦ M t ω) ∧ M 0 ω = 0}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := hcont.and hM0
  let N : ℝ≥0 → Ω → ℝ := fun t ↦ G.indicator (M t)
  have hN : Martingale N 𝓕 P := hM.congr (fun t ↦ stronglyMeasurable_of_ae_eq h𝓕 (hM.1 t)
    (hG.mono fun ω hω ↦ (Set.indicator_of_mem hω _).symm))
    fun t ↦ hG.mono fun ω hω ↦ (Set.indicator_of_mem hω _).symm
  have hNM (ω : Ω) (hω : ω ∈ G) (t : ℝ≥0) : N t ω = M t ω := Set.indicator_of_mem hω _
  have hNG (ω : Ω) (hω : ω ∉ G) (t : ℝ≥0) : N t ω = 0 := Set.indicator_of_notMem hω _
  have hc (ω : Ω) : Continuous fun t ↦ N t ω := by
    by_cases hω : ω ∈ G
    · simpa only [hNM ω hω] using hω.1
    · simpa only [hNG ω hω] using continuous_const
  have h0 (ω : Ω) : N 0 ω = 0 := by
    by_cases hω : ω ∈ G
    · exact (hNM ω hω 0).trans hω.2
    · exact hNG ω hω 0
  have hhit (x : ℝ) (ω : Ω) (hω : ω ∈ G) : hittingPos N {x} ω = hittingPos M {x} ω := by
    simp only [hittingPos, hNM ω hω]
  have e1 : {ω | ∃ t, N t ω ≠ 0} =ᵐ[P] {ω | ∃ t, M t ω ≠ 0} :=
    eventuallyEqSet_iff.2 (hG.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hNM ω hω])
  have e2 (x y : ℝ) : {ω | hittingPos N {x} ω < hittingPos N {y} ω} =ᵐ[P]
      {ω | hittingPos M {x} ω < hittingPos M {y} ω} :=
    eventuallyEqSet_iff.2 (hG.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hhit _ ω hω])
  have hE := measurableSet_exists_ne_zero (fun t ↦ ((hN.1 t).mono (𝓕.le t)).measurable) hc
  obtain ⟨-, h1⟩ := measureReal_hittingPos_lt_le hN hc h0 ha hb
  obtain ⟨h2, h3⟩ := measureReal_hittingPos_lt_le hN.neg (fun ω ↦ (hc ω).neg)
    (fun ω ↦ by simp [h0]) (neg_lt_zero.2 hb) (neg_pos.2 ha)
  rw [hittingPos_neg, hittingPos_neg] at h2 h3
  have h4 : {ω | ∃ t, (-N) t ω ≠ 0} = {ω | ∃ t, N t ω ≠ 0} := by
    simp only [Pi.neg_apply, ne_eq, neg_eq_zero]
  rw [h4, neg_sub_neg] at h3
  refine ⟨hE.nullMeasurableSet.congr e1, h2.nullMeasurableSet.congr (e2 _ _), ?_, ?_⟩
  · rwa [measureReal_congr e1, measureReal_congr (e2 _ _)] at h1
  · rwa [measureReal_congr e1, measureReal_congr (e2 _ _)] at h3

/-- [kallenberg2021], Corollary 9.31: for a continuous martingale started at zero and not almost
surely identically zero, bounds for the conditional probability of reaching `a < 0` before `b > 0`,
given that the martingale leaves zero. The hitting times are taken after time `0`. -/
theorem cond_hittingPos_lt_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hM0 : M 0 =ᵐ[P] 0)
    (hpos : 0 < P {ω | ∃ t, M t ω ≠ 0}) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (P[|{ω | ∃ t, M t ω ≠ 0}]).real {ω | hittingPos M {a} ω < hittingPos M {b} ω} ≤ b / (b - a) ∧
      b / (b - a) ≤
        (P[|{ω | ∃ t, M t ω ≠ 0}]).real {ω | hittingPos M {a} ω ≤ hittingPos M {b} ω} := by
  have h1 := submartingale_augmentation hM.submartingale
    (hcont.mono fun ω hω ↦ hω.isRightContinuous)
  have h2 := submartingale_augmentation hM.neg.submartingale
    (hcont.mono fun ω hω ↦ hω.neg.isRightContinuous)
  obtain ⟨⟨h3, h4, -⟩, -⟩ := augmentation_isLeast 𝓕 P
  have hP : IsProbabilityMeasure P.completion :=
    ⟨(Measure.completion_apply P Set.univ).trans measure_univ⟩
  have h5 : Martingale (Ω := NullMeasurableSpace Ω P) M (𝓕.augmentation P) P.completion :=
    martingale_iff.2 ⟨h2.neg.congr h1.1 fun t ↦ .of_forall fun ω ↦ neg_neg (M t ω), h1⟩
  obtain ⟨k1, k2, k3, k4⟩ := hittingPos_estimates_of_isCompleteFor
    (Ω := NullMeasurableSpace Ω P) (P := P.completion) h4 h5 hcont hM0 ha hb
  have hreal (S : Set Ω) : P.completion.real S = P.real S :=
    congrArg ENNReal.toReal (Measure.completion_apply P S)
  have hE : NullMeasurableSet {ω | ∃ t, M t ω ≠ 0} P := k1.measurable_of_complete
  have hS : NullMeasurableSet {ω | hittingPos M {b} ω < hittingPos M {a} ω} P :=
    k2.measurable_of_complete
  replace k3 : P.real {ω | hittingPos M {a} ω < hittingPos M {b} ω} * (b - a) ≤
      b * P.real {ω | ∃ t, M t ω ≠ 0} := by
    rw [← hreal, ← hreal]
    exact k3
  replace k4 : P.real {ω | hittingPos M {b} ω < hittingPos M {a} ω} * (b - a) ≤
      -a * P.real {ω | ∃ t, M t ω ≠ 0} := by
    rw [← hreal, ← hreal]
    exact k4
  have hcond (S : Set Ω) : (P[|{ω | ∃ t, M t ω ≠ 0}]).real S =
      (P.real {ω | ∃ t, M t ω ≠ 0})⁻¹ * P.real (S ∩ {ω | ∃ t, M t ω ≠ 0}) := by
    simp only [Measure.real, ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply₀' hE, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hp : 0 < P.real {ω | ∃ t, M t ω ≠ 0} := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hba : 0 < b - a := by linarith
  rw [hcond, hcond]
  set E : Set Ω := {ω | ∃ t, M t ω ≠ 0}
  constructor
  · rw [inv_mul_le_iff₀ hp, mul_div_assoc', le_div_iff₀ hba]
    have h6 : P.real ({ω | hittingPos M {a} ω < hittingPos M {b} ω} ∩ E) ≤
        P.real {ω | hittingPos M {a} ω < hittingPos M {b} ω} :=
      measureReal_mono Set.inter_subset_left
    nlinarith
  · rw [le_inv_mul_iff₀ hp, mul_div_assoc', div_le_iff₀ hba]
    have h6 : P.real (E ∩ {ω | hittingPos M {b} ω < hittingPos M {a} ω}) +
        P.real (E \ {ω | hittingPos M {b} ω < hittingPos M {a} ω}) = P.real E :=
      measureReal_inter_add_sdiff₀ hS
    have h7 : E \ {ω | hittingPos M {b} ω < hittingPos M {a} ω} =
        {ω | hittingPos M {a} ω ≤ hittingPos M {b} ω} ∩ E := by
      ext ω
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt, Set.mem_inter_iff, and_comm]
    have h8 : P.real (E ∩ {ω | hittingPos M {b} ω < hittingPos M {a} ω}) ≤
        P.real {ω | hittingPos M {b} ω < hittingPos M {a} ω} :=
      measureReal_mono Set.inter_subset_right
    rw [h7] at h6
    nlinarith

end Exit

/-! ### 9.33 -/

section Meyer

private theorem coe_toReal_iSup {x : ℕ → ℝ} (hx : Monotone x) (h : (⨆ n, (x n : EReal)) < ⊤) :
    (((⨆ n, (x n : EReal)).toReal : ℝ) : EReal) = ⨆ n, (x n : EReal) ∧
      Tendsto x atTop (𝓝 (⨆ n, (x n : EReal)).toReal) := by
  have h0 : (⨆ n, (x n : EReal)) ≠ ⊥ :=
    ((EReal.bot_lt_coe (x 0)).trans_le (le_iSup (fun n ↦ (x n : EReal)) 0)).ne'
  have h1 := EReal.coe_toReal h.ne h0
  refine ⟨h1, EReal.tendsto_coe.1 ?_⟩
  rw [h1]
  exact tendsto_atTop_iSup fun i j hij ↦ EReal.coe_le_coe_iff.2 (hx hij)

omit [IsProbabilityMeasure P] in
/-- Monotone convergence for real functions with bounded integrals, with the supremum taken in
`EReal`. -/
private theorem iSup_estimates {f : ℕ → Ω → ℝ} (hf : ∀ n, Integrable (f n) P)
    (hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ f n ω) {C : ℝ} (hC : ∀ n, ∫ ω, f n ω ∂P ≤ C) :
    (∀ᵐ ω ∂P, (⨆ n, (f n ω : EReal)) < ⊤) ∧
      Integrable (fun ω ↦ (⨆ n, (f n ω : EReal)).toReal) P ∧
        ∀ A, Tendsto (fun n ↦ ∫ ω in A, f n ω ∂P) atTop
          (𝓝 (∫ ω in A, (⨆ n, (f n ω : EReal)).toReal ∂P)) := by
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (f n ω - f 0 ω)
  have hg (n : ℕ) : AEMeasurable (g n) P := ((hf n).sub (hf 0)).aemeasurable.ennreal_ofReal
  have hgm : ∀ᵐ ω ∂P, Monotone fun n ↦ g n ω :=
    hmono.mono fun ω hω i j hij ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_right (hω hij) _)
  have h1 : ∫⁻ ω, ⨆ n, g n ω ∂P ≠ ⊤ := by
    rw [lintegral_iSup' hg hgm]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - ∫ ω, f 0 ω ∂P)) (iSup_le fun n ↦ ?_)
    refine (ofReal_integral_eq_lintegral_ofReal ((hf n).sub (hf 0))
      (hmono.mono fun ω hω ↦ sub_nonneg.2 (hω (Nat.zero_le n)))).symm.trans_le ?_
    exact ENNReal.ofReal_le_ofReal
      ((integral_sub (hf n) (hf 0)).trans_le (sub_le_sub_right (hC n) _))
  have hb : ∀ᵐ ω ∂P, (⨆ n, g n ω) < ⊤ := ae_lt_top' (AEMeasurable.iSup hg) h1
  have hle : ∀ᵐ ω ∂P, ∀ n, f n ω ≤ f 0 ω + (⨆ n, g n ω).toReal := by
    filter_upwards [hb] with ω h n
    have h2 := (ENNReal.ofReal_le_iff_le_toReal h.ne).1 (le_iSup (fun n ↦ g n ω) n)
    linarith
  have hfin : ∀ᵐ ω ∂P, (⨆ n, (f n ω : EReal)) < ⊤ := hle.mono fun ω h ↦
    (iSup_le fun n ↦ EReal.coe_le_coe_iff.2 (h n)).trans_lt (EReal.coe_lt_top _)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (⨆ n, (f n ω : EReal)).toReal) := by
    filter_upwards [hfin, hmono] with ω h2 h3
    exact (coe_toReal_iSup h3 h2).2
  have hFm := aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hf n).1) hlim
  have hF : Integrable (fun ω ↦ (⨆ n, (f n ω : EReal)).toReal) P := by
    have h2 : Integrable (fun ω ↦ (⨆ n, (f n ω : EReal)).toReal - f 0 ω) P := by
      refine (integrable_toReal_of_lintegral_ne_top (AEMeasurable.iSup hg) h1).mono'
        (hFm.sub (hf 0).1) ?_
      filter_upwards [hlim, hle, hmono] with ω a b c
      rw [Real.norm_of_nonneg (sub_nonneg.2 (c.ge_of_tendsto a 0))]
      linarith [le_of_tendsto' a b]
    exact (h2.add (hf 0)).congr (.of_forall fun ω ↦ sub_add_cancel _ _)
  refine ⟨hfin, hF, fun A ↦ tendsto_integral_of_dominated_convergence
    (fun ω ↦ |f 0 ω| + |(⨆ n, (f n ω : EReal)).toReal|) (fun n ↦ (hf n).1.restrict)
    ((hf 0).abs.add hF.abs).integrableOn (fun n ↦ ae_restrict_of_ae ?_) (ae_restrict_of_ae hlim)⟩
  filter_upwards [hlim, hmono] with ω a c
  exact (abs_le_max_abs_abs (c (Nat.zero_le n)) (c.ge_of_tendsto a n)).trans
    (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem exists_antitone_nnrat (t : ℝ≥0) : ∃ u : ℕ → ℚ≥0, Antitone u ∧
    (∀ n, t < (u n : ℝ≥0)) ∧
      Tendsto u atTop (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) := by
  have hd : DenseRange fun q : ℚ≥0 ↦ (q : ℝ≥0) := dense_of_exists_between fun a b hab ↦ by
    obtain ⟨q, hq0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 hab
    lift q to ℚ≥0 using hq0
    have hq : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
      ext
      have h3 : ((q : ℝ≥0) : ℝ) = (q : ℝ) := map_nnratCast NNReal.toRealHom q
      rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 q.coe_nonneg), h3]
      simp
    rw [hq] at h1 h2
    exact ⟨_, ⟨q, rfl⟩, h1, h2⟩
  obtain ⟨u, hu, htu, hut⟩ := hd.exists_seq_strictAnti_tendsto NNRat.cast_mono t
  exact ⟨u, hu.antitone, htu,
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨hut, .of_forall htu⟩)⟩

/-- Regularization of a super-martingale that is, at each time, the limit of a sequence of
right-continuous processes below it. The regular process is a version, it is written with the
opposite sign, and it bounds the sequence at all times simultaneously. -/
private theorem exists_regular_limit {𝓕 : Filtration ℝ≥0 m} {X : ℕ → ℝ≥0 → Ω → ℝ}
    {R : ℝ≥0 → Ω → ℝ} (hR : Supermartingale R 𝓕 P)
    (hrc : ∀ n, ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X n t ω) (hle : ∀ n t, X n t ≤ᵐ[P] R t)
    (hlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n t ω) atTop (𝓝 (R t ω))) :
    ∃ Z : ℝ≥0 → Ω → ℝ, (∀ ω, IsRightContinuous fun t ↦ Z t ω) ∧
      Submartingale (Ω := NullMeasurableSpace Ω P) Z (𝓕.augmentation P) P.completion ∧
        (∀ᵐ ω ∂P, ∀ n t, X n t ω ≤ -Z t ω) ∧ ∀ t, ∀ᵐ ω ∂P, Z t ω = -R t ω := by
  obtain ⟨A, Z, hA, hZ, -, hc, hs⟩ := exists_isCadlag_rational_rightLimit hR.neg
  have hZ' := (measure_eq_zero_iff_ae_notMem.1 hA).mono hZ
  have hq : ∀ᵐ ω ∂P, ∀ n (q : ℚ≥0), X n q ω ≤ R q ω :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun q ↦ hle n q
  have hXZ : ∀ᵐ ω ∂P, ∀ n t, X n t ω ≤ -Z t ω := by
    filter_upwards [hZ', hq, ae_all_iff.2 hrc] with ω h1 h2 h3 n t
    obtain ⟨u, -, -, hu⟩ := exists_antitone_nnrat t
    have a := ((h1 t).comp hu).neg
    have b : Tendsto (fun k ↦ X n (u k) ω) atTop (𝓝 (X n t ω)) :=
      (h3 n t).tendsto.comp (tendsto_comap_iff.1 hu)
    refine le_of_tendsto_of_tendsto' b a fun k ↦ (h2 n (u k)).trans (le_of_eq ?_)
    exact (neg_neg _).symm
  refine ⟨Z, fun ω ↦ (hc ω).isRightContinuous, hs, hXZ, fun t ↦ ?_⟩
  obtain ⟨u, hu, htu, hu'⟩ := exists_antitone_nnrat t
  obtain ⟨i1, l1⟩ := submartingale_tendsto_eLpNorm_of_antitone hR.neg
    (u := fun n ↦ (u n : ℝ≥0)) (fun i j hij ↦ NNRat.cast_mono (hu hij)) (ζ := Z t)
    (hZ'.mono fun ω h ↦ (h t).comp hu')
  have h1 : Z t ≤ᵐ[P] (-R) t := by
    filter_upwards [hXZ, hlim t] with ω h2 h3
    exact le_neg_of_le_neg (le_of_tendsto' h3 fun n ↦ h2 n t)
  have h2 : ∫ ω, (-R) t ω ∂P ≤ ∫ ω, Z t ω ∂P := by
    refine ge_of_tendsto' (tendsto_integral_of_L1' _
      (.of_forall fun n ↦ hR.neg.integrable (u n)) l1) fun n ↦ ?_
    have h := hR.neg.setIntegral_le (htu n).le (s := Set.univ) MeasurableSet.univ
    rwa [setIntegral_univ, setIntegral_univ] at h
  exact (integral_eq_iff_of_ae_le i1 (hR.neg.integrable t) h1).1
    (le_antisymm (integral_mono_ae i1 (hR.neg.integrable t) h1) h2)

/-- A process with right-continuous paths that is measurable at the times up to `t` is jointly
measurable up to `t`. -/
private theorem measurable_uncurry_of_isRightContinuous {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {f : ℝ≥0 → Ω' → ℝ} {t : ℝ≥0} (hm : ∀ s ≤ t, Measurable (f s))
    (hrc : ∀ ω, IsRightContinuous fun s ↦ f s ω) :
    Measurable fun p : Set.Iic t × Ω' ↦ f p.1 p.2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ≥0, ∀ k n, c k n = min t (((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨a, ham, ha⟩ : ∃ a : ℕ → ℝ≥0 → ℕ, (∀ k, Measurable (a k)) ∧
      ∀ k s, a k s = ⌊((k : ℝ≥0) + 1) * s⌋₊ :=
    ⟨fun k s ↦ ⌊((k : ℝ≥0) + 1) * s⌋₊,
      fun k ↦ Nat.measurable_floor.comp (measurable_id.const_mul _), fun _ _ ↦ rfl⟩
  have h1 (k : ℕ) : Measurable fun p : Set.Iic t × Ω' ↦ f (c k (a k p.1)) p.2 := by
    have h : Measurable fun q : ℕ × Ω' ↦ f (c k q.1) q.2 :=
      measurable_from_prod_countable_right fun n ↦ by
        exact hm (c k n) ((hc k n).trans_le (min_le_left _ _))
    have h' : Measurable fun p : Set.Iic t × Ω' ↦ (a k p.1, p.2) :=
      ((ham k).comp (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd
    exact h.comp h'
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨⟨s, hs⟩, ω⟩ := p
  have hs' : s ≤ t := hs
  change Tendsto (fun k ↦ f (c k (a k s)) ω) atTop (𝓝 (f s ω))
  have h2 (k : ℕ) : s ≤ c k (a k s) := by
    rw [hc, ha]
    refine le_min hs' ((le_div_iff₀ (by positivity)).2 ?_)
    rw [mul_comm]
    exact (Nat.lt_floor_add_one _).le
  have h3 (k : ℕ) : c k (a k s) ≤ s + 1 / ((k : ℝ≥0) + 1) := by
    have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
    rw [hc, ha]
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity), add_mul s, one_div_mul_cancel hk, mul_comm s]
    exact add_le_add (Nat.floor_le zero_le) le_rfl
  have h4 : Tendsto (fun k ↦ c k (a k s)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h2 h3
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt (fun s ↦ f s ω) (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, .of_forall h2⟩)

private theorem measurable_indicator_gap {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {U : ℕ → ℝ≥0 → Ω' → ℝ} {Z : ℝ≥0 → Ω' → ℝ} {t : ℝ≥0}
    (hU : ∀ n, ∀ s ≤ t, Measurable (U n s)) (hZ : ∀ s ≤ t, Measurable (Z s))
    (hUc : ∀ n ω, IsRightContinuous fun t ↦ U n t ω) (hZc : ∀ ω, IsRightContinuous fun t ↦ Z t ω)
    (ε : ℝ) : Measurable fun p : Set.Iic t × Ω' ↦
      {q : ℝ≥0 × Ω' | ∀ n, ε ≤ U n q.1 q.2 - Z q.1 q.2}.indicator (fun _ ↦ (1 : ℝ))
        ((p.1 : ℝ≥0), p.2) := by
  have h : MeasurableSet {p : Set.Iic t × Ω' | ∀ n, ε ≤ U n p.1 p.2 - Z p.1 p.2} := by
    have h1 : {p : Set.Iic t × Ω' | ∀ n, ε ≤ U n p.1 p.2 - Z p.1 p.2} =
        ⋂ n, {p : Set.Iic t × Ω' | ε ≤ U n p.1 p.2 - Z p.1 p.2} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [h1]
    exact MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const
      ((measurable_uncurry_of_isRightContinuous (hU n) (hUc n)).sub
        (measurable_uncurry_of_isRightContinuous hZ hZc))
  exact (measurable_const (a := (1 : ℝ))).indicator h

private theorem le_sub_of_debut_eq {U : ℕ → ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hU : ∀ n, IsRightContinuous fun t ↦ U n t ω) (hZ : IsRightContinuous fun t ↦ Z t ω) {ε : ℝ}
    {r : ℝ≥0} (h : debut {q : ℝ≥0 × Ω | ∀ n, ε ≤ U n q.1 q.2 - Z q.1 q.2} ω = r) (n : ℕ) :
    ε ≤ U n r ω - Z r ω := by
  by_contra! hc
  have h1 : ContinuousWithinAt (fun t ↦ U n t ω - Z t ω) (Set.Ici r) r :=
    continuousWithinAt_Ioi_iff_Ici.1 ((hU n r).sub (hZ r))
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (h1.tendsto.eventually (gt_mem_nhds hc))
  obtain ⟨_, ⟨s, hs, rfl⟩, hsw⟩ := sInf_lt_iff.1 (h.trans_lt (WithTop.coe_lt_coe.2 hw))
  have hs' : ∀ n, ε ≤ U n s ω - Z s ω := hs
  have hrs : (r : WithTop ℝ≥0) ≤ s := h ▸ sInf_le ⟨s, hs, rfl⟩
  have h2 : U n s ω - Z s ω < ε := hsub ⟨WithTop.coe_le_coe.1 hrs, WithTop.coe_lt_coe.1 hsw⟩
  exact absurd (hs' n) (not_le.2 h2)

/-- A non-increasing sequence of right-continuous sub-martingales that converges to a
right-continuous sub-martingale at each fixed time stays at no time at distance `ε` from its limit.
-/
private theorem ae_not_debut_le {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {U : ℕ → ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hU : ∀ n, Submartingale (U n) 𝓕 P) (hZ : Submartingale Z 𝓕 P)
    (hUc : ∀ n ω, IsRightContinuous fun t ↦ U n t ω) (hZc : ∀ ω, IsRightContinuous fun t ↦ Z t ω)
    (hanti : ∀ t ω, Antitone fun n ↦ U n t ω) (hle : ∀ n t ω, Z t ω ≤ U n t ω)
    (hlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n ↦ U n t ω) atTop (𝓝 (Z t ω))) {ε : ℝ} (hε : 0 < ε)
    (N : ℕ) :
    ∀ᵐ ω ∂P, ¬ debut {q : ℝ≥0 × Ω | ∀ n, ε ≤ U n q.1 q.2 - Z q.1 q.2} ω ≤
      ((N : ℝ≥0) : WithTop ℝ≥0) := by
  have hσ : IsStoppingTime 𝓕 (debut {q : ℝ≥0 × Ω | ∀ n, ε ≤ U n q.1 q.2 - Z q.1 q.2}) :=
    isStoppingTime_debut h𝓕 fun t ↦ measurable_indicator_gap (m' := 𝓕 t)
      (fun n s hs ↦ (((hU n).1 s).mono (𝓕.mono hs)).measurable)
      (fun s hs ↦ ((hZ.1 s).mono (𝓕.mono hs)).measurable) hUc hZc ε
  have hval (ω : Ω) (r : ℝ≥0) (n : ℕ)
      (h : debut {q : ℝ≥0 × Ω | ∀ n, ε ≤ U n q.1 q.2 - Z q.1 q.2} ω = r) : ε ≤ U n r ω - Z r ω :=
    le_sub_of_debut_eq (fun n ↦ hUc n ω) (hZc ω) h n
  generalize debut {q : ℝ≥0 × Ω | ∀ n, ε ≤ U n q.1 q.2 - Z q.1 q.2} = σ at hσ hval
  have hS : MeasurableSet {ω | σ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)} := 𝓕.le _ _ (hσ N)
  let τ : Ω → WithTop ℝ≥0 := fun ω ↦ min (σ ω) ((N : ℝ≥0) : WithTop ℝ≥0)
  have hτ : IsStoppingTime 𝓕 τ := hσ.min_const N
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6⟩ := exists_bounded_approx hτ (u := N) fun ω ↦ min_le_right _ _
  have hmin (k : ℕ) : (fun ω ↦ min (τ ω) (ρ k ω)) = τ := funext fun ω ↦ min_eq_left (h5 k ω)
  have key {Y : ℝ≥0 → Ω → ℝ} (hY : Submartingale Y 𝓕 P)
      (hYc : ∀ ω, IsRightContinuous fun t ↦ Y t ω) (k : ℕ) :
      Integrable (stoppedValue Y (ρ k)) P ∧ Integrable (stoppedValue Y τ) P ∧
        ∫ ω, stoppedValue Y τ ω ∂P ≤ ∫ ω, stoppedValue Y (ρ k) ω ∂P := by
    obtain ⟨i1, i2, h⟩ := submartingale_setIntegral_min_le hY (.of_forall hYc) hτ (h1 k) (h4 k)
    have h' := h Set.univ MeasurableSet.univ
    rw [hmin k] at i2 h'
    rw [setIntegral_univ, setIntegral_univ] at h'
    exact ⟨i1, i2, h'⟩
  have hgap (n : ℕ) : ∫ ω, stoppedValue Z τ ω ∂P + P.real {ω | σ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)} * ε ≤
      ∫ ω, stoppedValue (U n) τ ω ∂P := by
    have i1 := (key hZ hZc 0).2.1
    have i2 : Integrable ({ω | σ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)}.indicator fun _ ↦ ε) P :=
      (integrable_const ε).indicator hS
    have h7 := integral_mono (i1.add i2) (key (hU n) (hUc n) 0).2.1 fun ω ↦ ?_
    · have h8 := (integral_add i1 i2).symm.trans_le h7
      rwa [integral_indicator_const _ hS, smul_eq_mul] at h8
    · change stoppedValue Z τ ω + _ ≤ _
      by_cases hω : σ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)
      · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hω)
        have h9 : τ ω = r := (min_eq_left hω).trans hr.symm
        have h10 := hval ω r n hr.symm
        rw [Set.indicator_of_mem (show ω ∈ {ω | σ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)} from hω)]
        simp only [stoppedValue, h9]
        change Z r ω + ε ≤ U n r ω
        linarith
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | σ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)} from hω),
          add_zero]
        exact hle n _ ω
  have hk (k : ℕ) : ∫ ω, stoppedValue Z τ ω ∂P +
      P.real {ω | σ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)} * ε ≤ ∫ ω, stoppedValue Z (ρ k) ω ∂P := by
    have hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ stoppedValue (U n) (ρ k) ω) atTop
        (𝓝 (stoppedValue Z (ρ k) ω)) := by
      filter_upwards [(ae_ball_iff (h2 k)).2 fun x _ ↦ hlim x.untopA] with ω h
      exact h (ρ k ω) ⟨ω, rfl⟩
    have hdc : Tendsto (fun n ↦ ∫ ω, stoppedValue (U n) (ρ k) ω ∂P) atTop
        (𝓝 (∫ ω, stoppedValue Z (ρ k) ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ |stoppedValue Z (ρ k) ω| + |stoppedValue (U 0) (ρ k) ω|)
        (fun n ↦ (key (hU n) (hUc n) k).1.1)
        ((key hZ hZc k).1.abs.add (key (hU 0) (hUc 0) k).1.abs) (fun n ↦ .of_forall fun ω ↦ ?_) hae
      exact (abs_le_max_abs_abs (hle n _ ω) (hanti _ ω (Nat.zero_le n))).trans
        (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
    exact ge_of_tendsto' hdc fun n ↦ (hgap n).trans (key (hU n) (hUc n) k).2.2
  obtain ⟨-, l1⟩ := tendsto_eLpNorm_of_antitone_times hZ h1 h2 h3 h4 (ζ := stoppedValue Z τ)
    (.of_forall fun ω ↦ tendsto_stoppedValue_of_le (hZc ω) (h6 ω) (fun n ↦ h5 n ω)
      fun n ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (h4 n ω))
  have h7 := ge_of_tendsto' (tendsto_integral_of_L1' _
    (.of_forall fun k ↦ (key hZ hZc k).1) l1) hk
  have h8 : P.real {ω | σ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)} = 0 := by
    have h9 : 0 ≤ P.real {ω | σ ω ≤ ((N : ℝ≥0) : WithTop ℝ≥0)} := measureReal_nonneg
    nlinarith
  exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h8)

/-- For a complete right-continuous filtration, convergence at each fixed time implies convergence
at all times simultaneously. -/
private theorem ae_forall_tendsto_of_isCompleteFor {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {U : ℕ → ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hU : ∀ n, Submartingale (U n) 𝓕 P) (hZ : Submartingale Z 𝓕 P)
    (hUc : ∀ n, ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ U n t ω)
    (hZc : ∀ ω, IsRightContinuous fun t ↦ Z t ω)
    (h : ∀ᵐ ω ∂P, ∀ t, (Antitone fun n ↦ U n t ω) ∧ ∀ n, Z t ω ≤ U n t ω)
    (hlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n ↦ U n t ω) atTop (𝓝 (Z t ω))) :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ U n t ω) atTop (𝓝 (Z t ω)) := by
  let G : Set Ω := {ω | (∀ n, IsRightContinuous fun t ↦ U n t ω) ∧
    ∀ t, (Antitone fun n ↦ U n t ω) ∧ ∀ n, Z t ω ≤ U n t ω}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := (ae_all_iff.2 hUc).and h
  have key (j N : ℕ) := ae_not_debut_le h𝓕 (U := fun n t ↦ G.indicator (U n t))
    (Z := fun t ↦ G.indicator (Z t)) (fun n ↦ submartingale_indicator h𝓕 (hU n) hG)
    (submartingale_indicator h𝓕 hZ hG)
    (fun n ↦ isRightContinuous_indicator fun ω hω ↦ hω.1 n)
    (isRightContinuous_indicator fun ω _ ↦ hZc ω)
    (fun t ω i j hij ↦ by
      by_cases hω : ω ∈ G
      · simpa only [Set.indicator_of_mem hω] using (hω.2 t).1 hij
      · simp only [Set.indicator_of_notMem hω, le_refl])
    (fun n t ω ↦ Set.indicator_le_indicator' fun hω ↦ (hω.2 t).2 n)
    (fun t ↦ by
      filter_upwards [hG, hlim t] with ω hω h1
      simpa only [Set.indicator_of_mem hω] using h1)
    (ε := 1 / ((j : ℝ) + 1)) (by positivity) N
  filter_upwards [hG, ae_all_iff.2 fun j ↦ ae_all_iff.2 (key j)] with ω h1 h2 t
  refine Metric.tendsto_atTop.2 fun δ hδ ↦ ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := exists_nat_ge t
  obtain ⟨n, hn⟩ : ∃ n, U n t ω - Z t ω < 1 / ((j : ℝ) + 1) := by
    by_contra! hc
    have hc' : (t, ω) ∈ {q : ℝ≥0 × Ω | ∀ n, 1 / ((j : ℝ) + 1) ≤
        G.indicator (U n q.1) q.2 - G.indicator (Z q.1) q.2} := fun n ↦ by
      simp only [Set.indicator_of_mem h1]
      exact hc n
    have h3 : debut {q : ℝ≥0 × Ω | ∀ n, 1 / ((j : ℝ) + 1) ≤
        G.indicator (U n q.1) q.2 - G.indicator (Z q.1) q.2} ω ≤ t := sInf_le ⟨t, hc', rfl⟩
    exact h2 j N (h3.trans (WithTop.coe_le_coe.2 hN))
  refine ⟨n, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ((h1.2 t).2 k))]
  have h3 : U k t ω ≤ U n t ω := (h1.2 t).1 hk
  linarith

/-- [kallenberg2021], Theorem 9.33, Meyer's theorem: the supremum of an increasing sequence of
right-continuous super-martingales with bounded initial means. Almost surely, the supremum is finite
at all times and right-continuous; its real value is a super-martingale for the same filtration. -/
theorem supermartingale_iSup_of_monotone {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℕ → ℝ≥0 → Ω → ℝ}
    (hX : ∀ n, Supermartingale (X n) 𝓕 P)
    (hrc : ∀ n, ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X n t ω)
    (hmono : ∀ n t, X n t ≤ᵐ[P] X (n + 1) t)
    (hbdd : BddAbove (Set.range fun n ↦ ∫ ω, X n 0 ω ∂P)) :
    (∀ᵐ ω ∂P, ∀ t, (⨆ n, (X n t ω : EReal)) < ⊤) ∧
      (∀ᵐ ω ∂P, IsRightContinuous fun t ↦ ⨆ n, (X n t ω : EReal)) ∧
      Supermartingale (fun t ω ↦ (⨆ n, (X n t ω : EReal)).toReal) 𝓕 P := by
  have hm : ∀ᵐ ω ∂P, ∀ t, Monotone fun n ↦ X n t ω := by
    have h (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X (n + 1) t ω - X n t ω :=
      ae_forall_nonneg (X := fun t ω ↦ X (n + 1) t ω - X n t ω)
        (by filter_upwards [hrc n, hrc (n + 1)] with ω h1 h2 using h2.sub h1)
        fun t ↦ (hmono n t).mono fun ω hω ↦ sub_nonneg.2 hω
    filter_upwards [ae_all_iff.2 h] with ω hω t
    exact monotone_nat_of_le_succ fun n ↦ sub_nonneg.1 (hω n t)
  obtain ⟨C, hC⟩ := hbdd
  have hC' (t : ℝ≥0) (n : ℕ) : ∫ ω, X n t ω ∂P ≤ C := by
    have h := (hX n).setIntegral_le (zero_le (a := t)) (s := Set.univ) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h
    exact h.trans (hC ⟨n, rfl⟩)
  have est (t : ℝ≥0) := iSup_estimates (fun n ↦ (hX n).integrable t) (hm.mono fun ω h ↦ h t) (hC' t)
  have hR : Supermartingale (fun t ω ↦ (⨆ n, (X n t ω : EReal)).toReal) 𝓕 P := by
    have had : StronglyAdapted 𝓕 fun t ω ↦ (⨆ n, (X n t ω : EReal)).toReal := fun t ↦
      (Measurable.iSup fun n ↦ ((hX n).1 t).measurable.coe_real_ereal).ereal_toReal.stronglyMeasurable
    have h := submartingale_of_setIntegral_le had.neg (fun t ↦ (est t).2.1.neg)
      fun i j hij A hA ↦ ?_
    · have h' := h.neg
      rwa [neg_neg] at h'
    · have h1 := le_of_tendsto_of_tendsto' ((est j).2.2 A) ((est i).2.2 A) fun n ↦
        (hX n).setIntegral_le hij hA
      exact (integral_neg _).trans_le ((neg_le_neg h1).trans (integral_neg _).ge)
  have hlim (t : ℝ≥0) : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ X n t ω) atTop (𝓝 (⨆ n, (X n t ω : EReal)).toReal) := by
    filter_upwards [hm, (est t).1] with ω h1 h2
    exact (coe_toReal_iSup (h1 t) h2).2
  obtain ⟨Z, hZc, hZ, hXZ, hZR⟩ := exists_regular_limit hR hrc
    (fun n t ↦ by
      filter_upwards [hm, hlim t] with ω h1 h2
      exact (h1 t).ge_of_tendsto h2 n) hlim
  obtain ⟨⟨h1, h2, -⟩, -⟩ := augmentation_isLeast 𝓕 P
  have hP : IsProbabilityMeasure P.completion :=
    ⟨(Measure.completion_apply P Set.univ).trans measure_univ⟩
  have hrc' (n : ℕ) : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (-X n) t ω :=
    (hrc n).mono fun ω hω ↦ hω.neg
  have hle : ∀ᵐ ω ∂P, ∀ t, (Antitone fun n ↦ (-X n) t ω) ∧ ∀ n, Z t ω ≤ (-X n) t ω := by
    filter_upwards [hm, hXZ] with ω h3 h4 t
    exact ⟨fun i j hij ↦ neg_le_neg (h3 t hij), fun n ↦ le_neg_of_le_neg (h4 n t)⟩
  have hlim' (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (-X n) t ω) atTop (𝓝 (Z t ω)) := by
    filter_upwards [hlim t, hZR t] with ω h3 h4
    rw [h4]
    exact h3.neg
  have hD : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (-X n) t ω) atTop (𝓝 (Z t ω)) :=
    ae_forall_tendsto_of_isCompleteFor (Ω := NullMeasurableSpace Ω P) (P := P.completion) h2
      (fun n ↦ submartingale_augmentation (hX n).neg (hrc' n)) hZ hrc' hZc hle hlim'
  have hS : ∀ᵐ ω ∂P, ∀ t, (⨆ n, (X n t ω : EReal)) = ((-Z t ω : ℝ) : EReal) := by
    filter_upwards [hm, hD] with ω h3 h4 t
    have h5 : Tendsto (fun n ↦ X n t ω) atTop (𝓝 (-Z t ω)) := by
      simpa only [Pi.neg_apply, neg_neg] using (h4 t).neg
    exact tendsto_nhds_unique
      (tendsto_atTop_iSup fun i j hij ↦ EReal.coe_le_coe_iff.2 (h3 t hij))
      (EReal.tendsto_coe.2 h5)
  refine ⟨hS.mono fun ω h t ↦ (h t).trans_lt (EReal.coe_lt_top _), hS.mono fun ω h ↦ ?_, hR⟩
  simp only [h]
  exact (hZc ω).neg.continuous_comp continuous_coe_real_ereal

end Meyer

end Kallenberg.Internal.Martingale
