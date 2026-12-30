/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
import Kallenberg.Internal.LevyProcesses.JumpIntegrals
import Kallenberg.Internal.Semimartingales.Predictability
import Kallenberg.Internal.Semimartingales.StoppedPaths
import Kallenberg.StochasticCalculus.LocalMartingales
import Kallenberg.StochasticCalculus.QuadraticVariation
-- `import all` for the private `untopA_min_le`
import all Kallenberg.Internal.Compensator.Meyer

/-! # Auxiliary results: Conditioning and increments after a stopping time

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialMaxima`.

For an optional time `τ`, the increments `X - X^τ` after `τ` are studied on the event `{τ < ∞}`,
with the conditional law and the trace of the filtration. A local martingale that vanishes up to `τ`
vanishes off this event, so that it stays a local martingale there. This is applied to every local
martingale in the definition of the local characteristics. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales.RestartPair

open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.LevyProcesses

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}

/-! ### The conditional law and the trace of the filtration -/

section Trace

/-- The event that `τ` is finite. -/
private abbrev fin (τ : Ω → WithTop ℝ≥0) : Set Ω := {ω | τ ω < ⊤}

/-- The conditional law, on the event that `τ` is finite. -/
private noncomputable abbrev law (P : Measure Ω) (τ : Ω → WithTop ℝ≥0) : Measure (fin τ) :=
  (P (fin τ))⁻¹ • P.comap (fun a : fin τ ↦ a.val)

/-- The trace of the filtration on the event that `τ` is finite. -/
private abbrev tr (𝓕 : Filtration ℝ≥0 m) (τ : Ω → WithTop ℝ≥0) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (fin τ)) :=
  𝓕.comap (fun a : fin τ ↦ a.val) measurable_subtype_coe

private lemma measurableSet_fin (ht : IsStoppingTime 𝓕 τ) : MeasurableSet (fin τ) := by
  have h : fin τ = ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [fin, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hω
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hω.ne
      obtain ⟨n, hn⟩ := exists_nat_ge s
      exact ⟨n, hs ▸ WithTop.coe_le_coe.2 hn⟩
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (WithTop.coe_lt_top _)
  rw [h]
  exact MeasurableSet.iUnion fun n ↦ 𝓕.le _ _ (ht n)

private lemma isProbabilityMeasure_law [IsProbabilityMeasure P] (ht : IsStoppingTime 𝓕 τ) (ha : P (fin τ) ≠ 0) :
    IsProbabilityMeasure (law P τ) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, comap_subtype_coe_apply (measurableSet_fin ht), Set.image_univ, Subtype.range_coe, smul_eq_mul]
  exact ENNReal.inv_mul_cancel ha (measure_ne_top _ _)

private lemma ae_law (hB : MeasurableSet (fin τ)) {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ a ∂law P τ, p a.val := by
  refine Measure.ae_smul_measure ?_ _
  have h1 := (MeasurableEmbedding.subtype_coe hB).ae_map_iff (p := p) (μ := P.comap (Subtype.val : fin τ → Ω))
  refine h1.1 ?_
  rw [map_comap_subtype_coe hB]
  exact ae_restrict_of_ae h

private lemma lintegral_law (hB : MeasurableSet (fin τ)) (f : Ω → ℝ≥0∞) :
    ∫⁻ a, f a.val ∂law P τ = (P (fin τ))⁻¹ * ∫⁻ ω in fin τ, f ω ∂P := by
  rw [lintegral_smul_measure, smul_eq_mul, ← map_comap_subtype_coe hB, (MeasurableEmbedding.subtype_coe hB).lintegral_map]

private lemma lintegral_law_le (hB : MeasurableSet (fin τ)) (f : Ω → ℝ≥0∞) :
    ∫⁻ a, f a.val ∂law P τ ≤ (P (fin τ))⁻¹ * ∫⁻ ω, f ω ∂P := by
  rw [lintegral_law hB]
  gcongr
  exact Measure.restrict_le_self

private lemma isRightContinuous_tr [𝓕.IsRightContinuous] : (tr 𝓕 τ).IsRightContinuous := by
  refine ⟨fun i S hS ↦ ?_⟩
  rw [Filtration.rightCont_eq] at hS
  have hS' : ∀ j > i, MeasurableSet[tr 𝓕 τ j] S := fun j hj ↦ (iInf₂_le (f := fun j (_ : j > i) ↦ tr 𝓕 τ j) j hj) _ hS
  let u : ℕ → ℝ≥0 := fun n ↦ i + 1 / ((n : ℝ≥0) + 1)
  have hu : ∀ n, i < u n := fun n ↦ lt_add_of_pos_right _ (by positivity)
  have hlim : Tendsto u atTop (𝓝 i) := by
    simpa [u] using (tendsto_const_nhds (x := i)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  choose A hA hAS using fun n ↦ hS' (u n) (hu n)
  have hanti : Antitone u := fun a b hab ↦ by
    simp only [u]
    gcongr
  refine ⟨⋂ n, ⋃ k, A (n + k), ?_, ?_⟩
  · refine Filtration.IsRightContinuous.measurableSet ?_
    rw [Filtration.rightCont_eq]
    simp only [MeasurableSpace.measurableSet_iInf]
    intro j hj
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hj)).exists_forall_of_atTop
    have heq : ⋂ n, ⋃ k, A (n + k) = ⋂ n, ⋃ k, A (N + n + k) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_iUnion]
      constructor
      · exact fun h n ↦ h (N + n)
      · intro h n
        obtain ⟨k, hk⟩ := h n
        exact ⟨N + k, by rwa [show n + (N + k) = N + n + k by ring]⟩
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦ ?_
    exact 𝓕.mono (hN (N + n + k) (by omega)).le _ (hA _)
  · ext a
    have h1 : ∀ n, a.val ∈ A n ↔ a ∈ S := fun n ↦ by rw [← hAS n]; rfl
    simp [h1]

private lemma isCompleteFor_tr [IsProbabilityMeasure P] (hf : 𝓕.IsCompleteFor P) (ht : IsStoppingTime 𝓕 τ) :
    (tr 𝓕 τ).IsCompleteFor (law P τ) := by
  have key : ∀ N : Set (fin τ), law P τ N = 0 → P (Subtype.val '' N) = 0 := by
    intro N hN
    rw [Measure.smul_apply, comap_subtype_coe_apply (measurableSet_fin ht), smul_eq_mul, mul_eq_zero] at hN
    exact hN.resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
  have h2 : ∀ t (N : Set (fin τ)), law P τ N = 0 → MeasurableSet[tr 𝓕 τ t] N := fun t N hN ↦
    ⟨Subtype.val '' N, hf.measurableSet_of_null t _ (key N hN), Set.preimage_image_eq _ Subtype.val_injective⟩
  exact ⟨⟨fun N hN ↦ (tr 𝓕 τ).le 0 _ (h2 0 N hN)⟩, h2⟩

private lemma isStoppingTime_tr {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) : IsStoppingTime (tr 𝓕 τ) fun a ↦ σ a.val :=
  fun t ↦ ⟨_, hσ t, rfl⟩

private lemma isLocalizingSequence_tr (hB : MeasurableSet (fin τ)) {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsLocalizingSequence 𝓕 σ P) :
    IsLocalizingSequence (tr 𝓕 τ) (fun n a ↦ σ n a.val) (law P τ) where
  isStoppingTime n := isStoppingTime_tr (hσ.isStoppingTime n)
  tendsto_top := ae_law hB hσ.tendsto_top
  mono := ae_law hB hσ.mono

private lemma stronglyAdapted_tr {Z : ℝ≥0 → Ω → ℝ} (hZ : StronglyAdapted 𝓕 Z) : StronglyAdapted (tr 𝓕 τ) fun t a ↦ Z t a.val :=
  fun t ↦ (hZ t).comp_measurable (comap_measurable _)

private lemma isStronglyPredictable_tr {Z : ℝ≥0 → Ω → ℝ} (hZ : IsStronglyPredictable 𝓕 Z) :
    IsStronglyPredictable (tr 𝓕 τ) fun t a ↦ Z t a.val := by
  have h : Measurable[(tr 𝓕 τ).predictable, 𝓕.predictable] fun p : ℝ≥0 × fin τ ↦ (p.1, p.2.val) := by
    rw [measurable_iff_le_map, Filtration.predictable]
    refine MeasurableSpace.generateFrom_le ?_
    rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
    · exact measurableSet_predictable_singleton_bot_prod (𝓕 := tr 𝓕 τ) ⟨A, hA, rfl⟩
    · exact measurableSet_predictable_Ioi_prod (𝓕 := tr 𝓕 τ) ⟨A, hA, rfl⟩
  exact (hZ.measurable.comp h).stronglyMeasurable

/-- A martingale that vanishes off the event stays a martingale on it. -/
private lemma martingale_tr [IsProbabilityMeasure P] (ht : IsStoppingTime 𝓕 τ) (ha : P (fin τ) ≠ 0) {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N 𝓕 P) (h0 : ∀ t ω, ω ∉ fin τ → N t ω = 0) : Martingale (fun t (a : fin τ) ↦ N t a.val) (tr 𝓕 τ) (law P τ) := by
  have hB := measurableSet_fin ht
  have := isProbabilityMeasure_law (P := P) ht ha
  have he := MeasurableEmbedding.subtype_coe hB
  have hc : (P (fin τ))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 ha
  have hint : ∀ t, Integrable (fun a : fin τ ↦ N t a.val) (law P τ) := by
    intro t
    refine Integrable.smul_measure ?_ hc
    have h1 := he.integrable_map_iff (μ := P.comap (Subtype.val : fin τ → Ω)) (g := N t)
    refine h1.1 ?_
    rw [map_comap_subtype_coe hB]
    exact (hN.integrable t).integrableOn
  have hset : ∀ t (A : Set Ω), MeasurableSet A →
      ∫ a in (Subtype.val ⁻¹' A : Set (fin τ)), N t a.val ∂law P τ = ((P (fin τ))⁻¹).toReal * ∫ ω in A, N t ω ∂P := by
    intro t A hA
    have h1 := he.setIntegral_map (μ := P.comap (Subtype.val : fin τ → Ω)) (N t) A
    rw [map_comap_subtype_coe hB, Measure.restrict_restrict hA] at h1
    rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul]
    congr 1
    refine h1.symm.trans ?_
    refine Eq.symm (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA Set.inter_subset_left fun ω hω ↦ ?_)
    exact h0 t ω fun h ↦ hω.2 ⟨hω.1, h⟩
  refine ⟨stronglyAdapted_tr hN.stronglyAdapted, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((tr 𝓕 τ).le s) (hint t) (fun _ _ _ ↦ (hint s).integrableOn) ?_
    (stronglyAdapted_tr hN.stronglyAdapted s).aestronglyMeasurable).symm
  rintro _ ⟨A, hA, rfl⟩ -
  rw [hset s A (𝓕.le s _ hA), hset t A (𝓕.le s _ hA), hN.setIntegral_eq hst hA]

/-- A local martingale that vanishes up to `τ` stays a local martingale on the event that `τ` is
finite. -/
private lemma isLocalMartingale_tr [IsProbabilityMeasure P] (ht : IsStoppingTime 𝓕 τ) (ha : P (fin τ) ≠ 0) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsLocalMartingale 𝓕 P Z) (h0 : ∀ (t : ℝ≥0) ω, (t : WithTop ℝ≥0) ≤ τ ω → Z t ω = 0) :
    IsLocalMartingale (tr 𝓕 τ) (law P τ) fun t a ↦ Z t a.val := by
  obtain ⟨σ, hσ, hm⟩ := hZ.exists_localizing
  refine ⟨stronglyAdapted_tr hZ.stronglyAdapted, _, isLocalizingSequence_tr (measurableSet_fin ht) hσ, fun n ↦ ?_⟩
  refine martingale_tr ht ha (hm n) fun t ω hω ↦ ?_
  have hω' : τ ω = ⊤ := not_lt_top_iff.1 hω
  simp only [stoppedProcess]
  rw [h0 _ ω (by rw [hω']; exact le_top), h0 _ ω (by rw [hω']; exact le_top), sub_zero]

end Trace

/-! ### The increments after `τ` -/

section Increments

/-- The increments `Z - Z^τ` of a process after `τ`. -/
private noncomputable abbrev incr {E : Type*} [Sub E] (τ : Ω → WithTop ℝ≥0) (Z : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) : E :=
  Z t ω - stoppedProcess Z τ t ω

private lemma incr_eq {E : Type*} [AddCommGroup E] (Z : ℝ≥0 → Ω → E) {ω : Ω} {s : ℝ≥0} (hs : τ ω = s) (t : ℝ≥0) :
    incr τ Z t ω = Z (max t s) ω - Z s ω := by
  simp only [incr, stoppedProcess, hs, untopA_min_coe]
  rcases le_total t s with h | h
  · rw [min_eq_left h, max_eq_right h, sub_self, sub_self]
  · rw [min_eq_right h, max_eq_left h]

private lemma incr_eq_zero {E : Type*} [AddCommGroup E] (Z : ℝ≥0 → Ω → E) {ω : Ω} {t : ℝ≥0} (h : (t : WithTop ℝ≥0) ≤ τ ω) :
    incr τ Z t ω = 0 := by
  rw [incr, stoppedProcess_eq_of_le h, sub_self]

private lemma exists_eq (a : fin τ) : ∃ s : ℝ≥0, τ a.val = s := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (show τ a.val < ⊤ from a.2).ne
  exact ⟨s, hs.symm⟩

private lemma isCadlag_incr {Z : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : IsCadlag fun t ↦ Z t ω) : IsCadlag fun t ↦ incr τ Z t ω :=
  h.fun_sub (isCadlag_stoppedProcess h τ)

private lemma isLocalMartingale_incr [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (hf : 𝓕.IsCompleteFor P)
    (ht : IsStoppingTime 𝓕 τ) (ha : P (fin τ) ≠ 0) {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) :
    IsLocalMartingale (tr 𝓕 τ) (law P τ) fun t a ↦ incr τ M t a.val :=
  isLocalMartingale_tr ht ha
    (IsLocalMartingale.sub hf hM (Kallenberg.isLocalMartingale_stoppedProcess hf hM (hc.mono fun _ h ↦ h.isRightContinuous) ht)
      (hc.mono fun _ h ↦ h.isRightContinuous) (hc.mono fun _ h ↦ (isCadlag_stoppedProcess h τ).isRightContinuous))
    fun _ _ h ↦ incr_eq_zero M h

private lemma adapted_incr [IsProbabilityMeasure P] (hf : 𝓕.IsCompleteFor P)
    (ht : IsStoppingTime 𝓕 τ) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    Adapted (tr 𝓕 τ) fun t a ↦ incr τ X t a.val := by
  have hX' : StronglyAdapted 𝓕 X := fun t ↦ (hX t).stronglyMeasurable
  have h : StronglyAdapted 𝓕 (incr τ X) := fun t ↦
    (hX' t).sub (stronglyAdapted_stoppedProcess_of_rc hf hX' (hc.mono fun _ h ↦ h.isRightContinuous) ht t)
  exact fun t ↦ (stronglyAdapted_tr h t).measurable

private lemma hasLocallyFiniteVariation_incr (hB : MeasurableSet (fin τ)) {A : ℝ≥0 → Ω → ℝ} (hA : HasLocallyFiniteVariation P A) :
    HasLocallyFiniteVariation (law P τ) fun t a ↦ incr τ A t a.val := by
  filter_upwards [ae_law hB hA] with a h x y _ _
  obtain ⟨s, hs⟩ := exists_eq a
  have h1 : eVariationOn (fun t ↦ incr τ A t a.val) (Set.univ ∩ Set.Icc x y) =
      eVariationOn ((fun t ↦ A t a.val) ∘ fun t ↦ max t s) (Set.univ ∩ Set.Icc x y) := by
    simp only [incr_eq _ hs, eVariationOn, edist_sub_right, Function.comp]
  rw [BoundedVariationOn, h1]
  refine ne_top_of_le_ne_top (h (max x s) (max y s) trivial trivial) ?_
  exact eVariationOn.comp_le_of_monotoneOn _ _ (fun _ _ _ _ h ↦ max_le_max_right s h)
    fun t ht ↦ ⟨trivial, max_le_max_right s ht.2.1, max_le_max_right s ht.2.2⟩

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

private lemma isSemimartingaleDecomposition_incr (hf : 𝓕.IsCompleteFor P)
    (ht : IsStoppingTime 𝓕 τ) (ha : P (fin τ) ≠ 0) {X M A : ℝ≥0 → Ω → ℝ} (h : IsSemimartingaleDecomposition 𝓕 P X M A) :
    IsSemimartingaleDecomposition (tr 𝓕 τ) (law P τ) (fun t a ↦ incr τ X t a.val) (fun t a ↦ incr τ M t a.val)
      fun t a ↦ incr τ A t a.val := by
  have hB := measurableSet_fin ht
  have hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := by
    filter_upwards [h.isCadlag_martingale, h.isCadlag_variation, h.indistinguishable] with ω h1 h2 h3
    rw [funext h3]
    exact h1.fun_add h2
  exact
    { adapted := adapted_incr hf ht h.adapted hXc
      isLocalMartingale := isLocalMartingale_incr hf ht ha h.isLocalMartingale h.isCadlag_martingale
      isCadlag_martingale := ae_law hB (h.isCadlag_martingale.mono fun _ ↦ isCadlag_incr)
      adapted_variation := adapted_incr hf ht h.adapted_variation h.isCadlag_variation
      isCadlag_variation := ae_law hB (h.isCadlag_variation.mono fun _ ↦ isCadlag_incr)
      zero_variation := .of_forall fun a ↦ incr_eq_zero A bot_le
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_incr hB h.hasLocallyFiniteVariation
      indistinguishable := by
        refine ae_law hB (p := fun ω ↦ ∀ t, incr τ X t ω = incr τ M t ω + incr τ A t ω) ?_
        filter_upwards [h.indistinguishable] with ω hω t
        simp only [incr, stoppedProcess, hω]
        ring }

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma runningSup_incr_le (M N : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    runningSup (fun s ω ↦ incr τ M s ω - incr τ N s ω) t ω ≤ 2 * runningSup (fun s ω ↦ M s ω - N s ω) t ω := by
  refine iSup₂_le fun s hs ↦ ?_
  let r : ℝ≥0 := (min (s : WithTop ℝ≥0) (τ ω)).untopA
  have hr : r ≤ s := by
    rw [← WithTop.coe_le_coe, coe_untopA_min]
    exact min_le_left _ _
  have h1 : incr τ M s ω - incr τ N s ω = (M s ω - N s ω) - (M r ω - N r ω) := by
    simp only [incr, stoppedProcess, r]
    ring
  change ‖incr τ M s ω - incr τ N s ω‖ₑ ≤ _
  rw [h1, two_mul]
  refine enorm_sub_le.trans (add_le_add ?_ ?_)
  · exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖M s ω - N s ω‖ₑ) s hs
  · exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖M s ω - N s ω‖ₑ) r (hr.trans hs)

private lemma isPurelyDiscontinuousSemimartingale_incr (hf : 𝓕.IsCompleteFor P)
    (ht : IsStoppingTime 𝓕 τ) (ha : P (fin τ) ≠ 0) {X : ℝ≥0 → Ω → ℝ} (h : IsPurelyDiscontinuousSemimartingale 𝓕 P X) :
    IsPurelyDiscontinuousSemimartingale (tr 𝓕 τ) (law P τ) fun t a ↦ incr τ X t a.val := by
  have hB := measurableSet_fin ht
  obtain ⟨M, A, hd, N, hN, hlim⟩ := h
  refine ⟨_, _, isSemimartingaleDecomposition_incr hf ht ha hd, fun n t a ↦ incr τ (N n) t a.val, fun n ↦ ⟨?_, ?_, ?_⟩, fun t h0 ↦ ?_⟩
  · exact isLocalMartingale_incr hf ht ha (hN n).1 (hN n).2.1
  · exact ae_law hB ((hN n).2.1.mono fun _ ↦ isCadlag_incr)
  · exact hasLocallyFiniteVariation_incr hB (hN n).2.2
  · have hc : (P (fin τ))⁻¹ * 4 ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ha) (by finiteness)
    have h1 := ENNReal.Tendsto.const_mul (hlim t h0) (Or.inr hc)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun n ↦ ?_
    refine (lintegral_law_le hB fun ω ↦ runningSup (fun s ω ↦ incr τ M s ω - incr τ (N n) s ω) t ω ^ 2).trans ?_
    rw [mul_assoc, ← lintegral_const_mul' 4 _ (by finiteness)]
    refine mul_le_mul_right (lintegral_mono fun ω ↦ ?_) _
    refine (pow_le_pow_left' (runningSup_incr_le M (N n) t ω) 2).trans_eq ?_
    rw [mul_pow]
    norm_num

private lemma isContinuousMartingalePart_incr (hf : 𝓕.IsCompleteFor P)
    (ht : IsStoppingTime 𝓕 τ) (ha : P (fin τ) ≠ 0) {X Y : ℝ≥0 → Ω → ℝ} (h : IsContinuousMartingalePart 𝓕 P X Y) :
    IsContinuousMartingalePart (tr 𝓕 τ) (law P τ) (fun t a ↦ incr τ X t a.val) fun t a ↦ incr τ Y t a.val := by
  have hB := measurableSet_fin ht
  obtain ⟨M, A, hd⟩ := h.isSemimartingale
  have hY := h.isContinuousLocalMartingale
  refine ⟨⟨_, _, isSemimartingaleDecomposition_incr hf ht ha hd⟩, ⟨isLocalMartingale_incr hf ht ha hY.toIsLocalMartingale
    (hY.continuous.mono fun _ h ↦ h.isCadlag), ?_⟩, .of_forall fun a ↦ incr_eq_zero Y bot_le, ?_⟩
  · filter_upwards [ae_law hB hY.continuous] with a hc
    obtain ⟨s, hs⟩ := exists_eq a
    simp only [incr_eq _ hs]
    fun_prop
  · convert isPurelyDiscontinuousSemimartingale_incr hf ht ha h.isPurelyDiscontinuous using 3 with t a
    rw [incr_eq_zero X (t := 0) bot_le]
    simp only [incr, stoppedProcess]
    ring

private lemma isCovariation_incr (hf : 𝓕.IsCompleteFor P)
    (ht : IsStoppingTime 𝓕 τ) (ha : P (fin τ) ≠ 0) {M N V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (h : IsCovariation 𝓕 P M N V) :
    IsCovariation (tr 𝓕 τ) (law P τ) (fun t a ↦ incr τ M t a.val) (fun t a ↦ incr τ N t a.val) fun t a ↦ incr τ V t a.val := by
  have hB := measurableSet_fin ht
  refine ⟨?_, .of_forall fun a ↦ incr_eq_zero V bot_le, hasLocallyFiniteVariation_incr hB h.hasLocallyFiniteVariation, ?_⟩
  · filter_upwards [ae_law hB h.continuous] with a hc
    obtain ⟨s, hs⟩ := exists_eq a
    simp only [incr_eq _ hs]
    fun_prop
  · obtain ⟨h1, h2⟩ := Kallenberg.isCovariation_stoppedProcess hf hM hN h ht
    have h3 := (Kallenberg.isCovariation_stoppedProcess hf hN hM (Kallenberg.isCovariation_comm.1 h) ht).1
    have hst : ∀ {Z : ℝ≥0 → Ω → ℝ}, (∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) → ∀ᵐ ω ∂P, IsCadlag fun t ↦ stoppedProcess Z τ t ω :=
      fun hZ ↦ hZ.mono fun _ h ↦ isCadlag_stoppedProcess h.isCadlag τ
    have hMc := hM.continuous.mono fun _ h ↦ h.isCadlag
    have hNc := hN.continuous.mono fun _ h ↦ h.isCadlag
    have hVc := h.continuous.mono fun _ h ↦ h.isCadlag
    have r0 : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω * N t ω - V t ω := by
      filter_upwards [hMc, hNc, hVc] with ω a b c using ((a.fun_mul b).fun_sub c).isRightContinuous
    have r1 : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess M τ t ω * N t ω - stoppedProcess V τ t ω := by
      filter_upwards [hst hM.continuous, hNc, hst h.continuous] with ω a b c using ((a.fun_mul b).fun_sub c).isRightContinuous
    have r2 : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess M τ t ω * stoppedProcess N τ t ω - stoppedProcess V τ t ω := by
      filter_upwards [hst hM.continuous, hst hN.continuous, hst h.continuous] with ω a b c
        using ((a.fun_mul b).fun_sub c).isRightContinuous
    have r3 : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess N τ t ω * M t ω - stoppedProcess V τ t ω := by
      filter_upwards [hst hN.continuous, hMc, hst h.continuous] with ω a b c using ((a.fun_mul b).fun_sub c).isRightContinuous
    have l1 := IsLocalMartingale.sub hf h.isLocalMartingale h1.isLocalMartingale r0 r1
    have l2 := IsLocalMartingale.sub hf h2.isLocalMartingale h3.isLocalMartingale r2 r3
    have l3 := IsLocalMartingale.add hf l1 l2
      (by filter_upwards [r0, r1] with ω a b using fun t ↦ (a t).fun_sub (b t))
      (by filter_upwards [r2, r3] with ω a b using fun t ↦ (a t).fun_sub (b t))
    have heq : (fun t ω ↦ M t ω * N t ω - V t ω - (stoppedProcess M τ t ω * N t ω - stoppedProcess V τ t ω) +
        (stoppedProcess M τ t ω * stoppedProcess N τ t ω - stoppedProcess V τ t ω -
          (stoppedProcess N τ t ω * M t ω - stoppedProcess V τ t ω))) =
        fun t ω ↦ incr τ M t ω * incr τ N t ω - incr τ V t ω := by
      funext t ω
      simp only [incr]
      ring
    rw [heq] at l3
    exact isLocalMartingale_tr ht ha l3 fun t ω h ↦ by
      rw [incr_eq_zero M h, incr_eq_zero V h, zero_mul, sub_zero]

private lemma eVariationOn_incr_le (A : ℝ≥0 → Ω → ℝ) (a : fin τ) :
    eVariationOn (fun t ↦ incr τ A t a.val) Set.univ ≤ eVariationOn (fun t ↦ A t a.val) Set.univ := by
  obtain ⟨s, hs⟩ := exists_eq a
  have h1 : eVariationOn (fun t ↦ incr τ A t a.val) Set.univ = eVariationOn ((fun t ↦ A t a.val) ∘ fun t ↦ max t s) Set.univ := by
    simp only [incr_eq _ hs, eVariationOn, edist_sub_right, Function.comp]
  rw [h1]
  exact eVariationOn.comp_le_of_monotoneOn _ _ (fun _ _ _ _ h ↦ max_le_max_right s h) (Set.mapsTo_univ _ _)

private lemma stoppedProcess_incr (A : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0) :
    stoppedProcess (incr τ A) σ = incr τ (stoppedProcess A σ) := by
  funext t ω
  simp only [incr, stoppedProcess, coe_untopA_min]
  rw [min_right_comm]

private lemma isSpecialSemimartingaleDecomposition_incr (hf : 𝓕.IsCompleteFor P)
    (ht : IsStoppingTime 𝓕 τ) (ha : P (fin τ) ≠ 0) {X M A : ℝ≥0 → Ω → ℝ} (h : IsSpecialSemimartingaleDecomposition 𝓕 P X M A) :
    IsSpecialSemimartingaleDecomposition (tr 𝓕 τ) (law P τ) (fun t a ↦ incr τ X t a.val) (fun t a ↦ incr τ M t a.val)
      fun t a ↦ incr τ A t a.val := by
  have hB := measurableSet_fin ht
  have hd := isSemimartingaleDecomposition_incr hf ht ha h.toIsSemimartingaleDecomposition
  refine { hd with isPredictableProcess := ?_, hasLocallyIntegrableVariation := ⟨hd.hasLocallyFiniteVariation, ?_⟩ }
  · obtain ⟨V, hV, hAV⟩ := h.isPredictableProcess
    refine ⟨_, isStronglyPredictable_tr
      (Kallenberg.Internal.Compensator.isStronglyPredictable_sub hV (isStronglyPredictable_stoppedProcess hV ht)), ?_⟩
    filter_upwards [ae_law hB hAV] with a h1 t
    simp only [incr, stoppedProcess, h1]
  · obtain ⟨σ, hσ, hint⟩ := h.hasLocallyIntegrableVariation.exists_localizing
    refine ⟨_, isLocalizingSequence_tr hB hσ, fun n ↦ ?_⟩
    have h1 : ∀ a : fin τ, eVariationOn (fun t ↦ stoppedProcess (fun t (a : fin τ) ↦ incr τ A t a.val) (fun a ↦ σ n a.val) t a) Set.univ ≤
        eVariationOn (fun t ↦ stoppedProcess A (σ n) t a.val) Set.univ := fun a ↦ by
      refine le_trans (le_of_eq ?_) (eVariationOn_incr_le (stoppedProcess A (σ n)) a)
      rw [← stoppedProcess_incr]
      rfl
    refine (lintegral_mono h1).trans_lt ((lintegral_law_le hB fun ω ↦ eVariationOn (fun t ↦ stoppedProcess A (σ n) t ω) Set.univ).trans_lt ?_)
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 ha)) (hint n)

end Increments

/-! ### The marks after `τ` -/

section Marks

variable {S : Type*} [MeasurableSpace S]

/-- The points with a time larger than `c`. -/
private abbrev late (S : Type*) (c : WithTop ℝ≥0) : Set (ℝ≥0 × S) := {p | c < (p.1 : WithTop ℝ≥0)}

private lemma measurableSet_late (c : WithTop ℝ≥0) : MeasurableSet (late S c) := by
  cases c with
  | top =>
    have h : late S ⊤ = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦
      not_top_lt (show (⊤ : WithTop ℝ≥0) < (p.1 : WithTop ℝ≥0) from hp)
    rw [h]
    exact MeasurableSet.empty
  | coe c =>
    have h : late S (c : WithTop ℝ≥0) = Prod.fst ⁻¹' Set.Ioi c := Set.ext fun p ↦ WithTop.coe_lt_coe
    rw [h]
    exact measurable_fst measurableSet_Ioi

/-- The restriction of a random measure to the times after `τ`. -/
private noncomputable abbrev lateMeasure (τ : Ω → WithTop ℝ≥0) (ξ : Ω → Measure (ℝ≥0 × S)) (ω : Ω) : Measure (ℝ≥0 × S) :=
  (ξ ω).restrict (late S (τ ω))

private lemma measurable_lateMeasure (ht : IsStoppingTime 𝓕 τ) {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : Measurable ξ) :
    Measurable (lateMeasure τ ξ) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  let U : ℚ≥0 → Ω → Set (ℝ≥0 × S) := fun q ω ↦ if τ ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0) then A ∩ Prod.fst ⁻¹' Set.Ioi (q : ℝ≥0) else ∅
  have h1 : ∀ ω, A ∩ late S (τ ω) = ⋃ q, U q ω := by
    intro ω
    ext p
    simp only [Set.mem_iUnion, U]
    constructor
    · rintro ⟨hpA, hp⟩
      obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (show τ ω < (p.1 : WithTop ℝ≥0) from hp).ne_top
      have hp' : (c : WithTop ℝ≥0) < p.1 := hc ▸ hp
      obtain ⟨q, hq1, hq2⟩ := exists_nnrat_between (WithTop.coe_lt_coe.1 hp')
      refine ⟨q, ?_⟩
      rw [ite_eq_left (by rw [← hc]; exact WithTop.coe_le_coe.2 hq1.le)]
      exact ⟨hpA, hq2⟩
    · rintro ⟨q, hq⟩
      split_ifs at hq with h
      · exact ⟨hq.1, h.trans_lt (WithTop.coe_lt_coe.2 hq.2)⟩
      · exact hq.elim
  have h2 : ∀ ω, Directed (· ⊆ ·) fun q ↦ U q ω := by
    intro ω p q
    simp only [U]
    by_cases hp : τ ω ≤ ((p : ℝ≥0) : WithTop ℝ≥0)
    · by_cases hq : τ ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0)
      · rcases le_total p q with hpq | hpq
        · refine ⟨p, subset_rfl, ?_⟩
          rw [ite_eq_left hp, ite_eq_left hq]
          exact Set.inter_subset_inter_right _ fun x hx ↦ lt_of_le_of_lt (NNRat.cast_le.2 hpq) hx
        · refine ⟨q, ?_, subset_rfl⟩
          rw [ite_eq_left hp, ite_eq_left hq]
          exact Set.inter_subset_inter_right _ fun x hx ↦ lt_of_le_of_lt (NNRat.cast_le.2 hpq) hx
      · refine ⟨p, subset_rfl, ?_⟩
        rw [ite_eq_right hq]
        exact Set.empty_subset _
    · refine ⟨q, ?_, subset_rfl⟩
      rw [ite_eq_right hp]
      exact Set.empty_subset _
  have h3 : (fun ω ↦ lateMeasure τ ξ ω A) = fun ω ↦ ⨆ q : ℚ≥0,
      if τ ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0) then ξ ω (A ∩ Prod.fst ⁻¹' Set.Ioi (q : ℝ≥0)) else 0 := by
    funext ω
    rw [Measure.restrict_apply hA, h1, (h2 ω).measure_iUnion]
    refine iSup_congr fun q ↦ ?_
    simp only [U]
    split_ifs
    · rfl
    · exact measure_empty
  rw [h3]
  refine Measurable.iSup fun q ↦ Measurable.ite (𝓕.le _ _ (ht q)) ?_ measurable_const
  exact (Measure.measurable_coe (hA.inter (measurable_fst measurableSet_Ioi))).comp hξ

private lemma mem_Ioc_and_late_iff (c : WithTop ℝ≥0) (s t : ℝ≥0) :
    s ∈ Set.Ioc 0 t ∧ c < (s : WithTop ℝ≥0) ↔ s ∈ Set.Ioc 0 t ∧ s ∉ Set.Ioc 0 (min (t : WithTop ℝ≥0) c).untopA := by
  refine and_congr_right fun hs ↦ ?_
  have h : (min (t : WithTop ℝ≥0) c).untopA < s ↔ (t : WithTop ℝ≥0) < s ∨ c < s := by
    rw [← WithTop.coe_lt_coe, coe_untopA_min, min_lt_iff]
  rw [Set.mem_Ioc, not_and, not_le, h]
  constructor
  · exact fun h _ ↦ Or.inr h
  · exact fun h ↦ (h hs.1).resolve_left (not_lt.2 (WithTop.coe_le_coe.2 hs.2))

variable [Bornology S]

private lemma markProcess_lateMeasure {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ) {A : Set S}
    (hA : MeasurableSet A) (hb : Bornology.IsBounded A) :
    markProcess (lateMeasure τ ξ) A = incr τ (markProcess ξ A) := by
  funext t ω
  have hsub : Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)).untopA ×ˢ A ⊆ Set.Ioc 0 t ×ˢ A :=
    Set.prod_mono (Set.Ioc_subset_Ioc_right (Kallenberg.Internal.Compensator.untopA_min_le t _)) subset_rfl
  have hfin : ∀ s : ℝ≥0, ξ ω (Set.Ioc 0 s ×ˢ A) ≠ ∞ := fun s ↦
    ((hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded ((Metric.isBounded_Ioc (0 : ℝ≥0) s).prod hb)).ne
  have h1 : Set.Ioc 0 t ×ˢ A ∩ late S (τ ω) = (Set.Ioc 0 t ×ˢ A) \ (Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)).untopA ×ˢ A) := by
    ext p
    have h := mem_Ioc_and_late_iff (τ ω) p.1 t
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_sdiff, late, Set.mem_ofPred_eq]
    tauto
  simp only [markProcess, incr, stoppedProcess]
  rw [Measure.restrict_apply (measurableSet_Ioc.prod hA), h1,
    measure_sdiff hsub (measurableSet_Ioc.prod hA).nullMeasurableSet (hfin _), ENNReal.toReal_sub_of_le (measure_mono hsub) (hfin _)]

private lemma isMarkedRandomMeasure_lateMeasure (ht : IsStoppingTime 𝓕 τ) {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ) :
    IsMarkedRandomMeasure fun a : fin τ ↦ lateMeasure τ ξ a.val where
  measurable := (measurable_lateMeasure ht hξ.measurable).comp measurable_subtype_coe
  measure_zero a := le_antisymm ((Measure.restrict_le_self _).trans_eq (hξ.measure_zero a.val)) zero_le
  isBoundedlyFinite a := ⟨fun _ hA ↦ (Measure.restrict_le_self _).trans_lt ((hξ.isBoundedlyFinite a.val).measure_lt_top_of_isBounded hA)⟩

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

private lemma isCompensator_incr (hf : 𝓕.IsCompleteFor P)
    (ht : IsStoppingTime 𝓕 τ) (ha : P (fin τ) ≠ 0) {X A : ℝ≥0 → Ω → ℝ} (h : IsCompensator 𝓕 P X A) :
    IsCompensator (tr 𝓕 τ) (law P τ) (fun t a ↦ incr τ X t a.val) fun t a ↦ incr τ A t a.val := by
  have hB := measurableSet_fin ht
  have hA := h.isIncreasingProcess
  have hpred : IsStronglyPredictable 𝓕 (incr τ A) :=
    Kallenberg.Internal.Compensator.isStronglyPredictable_sub h.isPredictable (isStronglyPredictable_stoppedProcess h.isPredictable ht)
  have hnn : ∀ t ω, 0 ≤ A t ω := fun t ω ↦ (hA.zero ω).symm.trans_le (hA.mono ω zero_le)
  have hrc : ∀ {Z : ℝ≥0 → Ω → ℝ} {ω : Ω}, (IsRightContinuous fun t ↦ Z t ω) → IsRightContinuous fun t ↦ incr τ Z t ω :=
    fun hZ t ↦ (hZ t).fun_sub (isRightContinuous_stoppedProcess hZ τ t)
  refine ⟨⟨fun t ↦ (stronglyAdapted_tr hpred.stronglyAdapted t).measurable, fun a ↦ incr_eq_zero A bot_le, fun a s t hst ↦ ?_,
    fun a ↦ hrc (hA.isRightContinuous a.val)⟩, ?_, isStronglyPredictable_tr hpred, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := exists_eq a
    simp only [incr_eq _ hr]
    exact sub_le_sub_right (hA.mono a.val (max_le_max_right r hst)) _
  · obtain ⟨σ, hσ, hint⟩ := h.hasLocallyIntegrableLimit
    refine ⟨_, isLocalizingSequence_tr hB hσ, fun n ↦ ?_⟩
    have h1 : ∀ a : fin τ, terminalValue (stoppedProcess (fun t (a : fin τ) ↦ incr τ A t a.val) fun a ↦ σ n a.val) a ≤
        terminalValue (stoppedProcess A (σ n)) a.val := fun a ↦
      iSup_mono fun t ↦ ENNReal.ofReal_le_ofReal (sub_le_self _ (hnn _ _))
    refine (lintegral_mono h1).trans_lt ((lintegral_law_le hB _).trans_lt ?_)
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 ha)) (hint n)
  · have hc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω - A t ω := by
      filter_upwards [h.isRightContinuous] with ω h1 t using (h1 t).fun_sub (hA.isRightContinuous ω t)
    have hZ := IsLocalMartingale.sub hf h.isLocalMartingale (Kallenberg.isLocalMartingale_stoppedProcess hf h.isLocalMartingale hc ht)
      hc (hc.mono fun ω h ↦ isRightContinuous_stoppedProcess (M := fun t ω ↦ X t ω - A t ω) h τ)
    have hZ' := isLocalMartingale_tr ht ha hZ fun t ω h ↦ incr_eq_zero (fun t ω ↦ X t ω - A t ω) h
    convert hZ' using 3 with t a
    simp only [incr, stoppedProcess]
    ring
  · exact ae_law hB (h.isRightContinuous.mono fun _ ↦ hrc)

private lemma isCompensatorMeasure_lateMeasure (hf : 𝓕.IsCompleteFor P)
    (ht : IsStoppingTime 𝓕 τ) (ha : P (fin τ) ≠ 0) {ξ ν : Ω → Measure (ℝ≥0 × S)} (h : IsCompensatorMeasure 𝓕 P ξ ν) :
    IsCompensatorMeasure (tr 𝓕 τ) (law P τ) (fun a ↦ lateMeasure τ ξ a.val) fun a ↦ lateMeasure τ ν a.val := by
  refine ⟨isMarkedRandomMeasure_lateMeasure ht h.source, isMarkedRandomMeasure_lateMeasure ht h.isMarkedRandomMeasure, fun A hA hb ↦ ?_⟩
  have h1 := isCompensator_incr hf ht ha (h.isCompensator A hA hb)
  rw [← markProcess_lateMeasure h.source hA hb, ← markProcess_lateMeasure h.isMarkedRandomMeasure hA hb] at h1
  exact h1

end Marks

/-! ### The jumps after `τ` -/

section Jumps

variable {d : ℕ}

local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

private lemma jumpMeasure_incr {X : ℝ≥0 → Ω → 𝐄} (a : fin τ) (hX : IsCadlag fun t ↦ X t a.val) :
    jumpMeasure (fun t (a : fin τ) ↦ incr τ X t a.val) a = lateMeasure τ (jumpMeasure X) a.val := by
  classical
  obtain ⟨s, hs⟩ := exists_eq a
  obtain ⟨h1, h2⟩ := isCadlag_comp_sub_const_and_pathJump hX (c := fun u ↦ max u s) (by fun_prop)
    (fun _ _ h ↦ max_le_max_right s h) (X s a.val)
  have hfun : (fun t ↦ incr τ X t a.val) = fun u ↦ X (max u s) a.val - X s a.val := funext fun t ↦ incr_eq X hs t
  have hjump : ∀ u, 0 < u → pathJump (fun u ↦ X (max u s) a.val - X s a.val) u = if s < u then pathJump (fun t ↦ X t a.val) u else 0 := by
    intro u hu
    split_ifs with hsu
    · have h3 := (h2 u hu).1 fun w hw ↦ by
        rw [max_eq_left hsu.le]
        exact max_lt hw hsu
      rwa [max_eq_left hsu.le] at h3
    · have hus := not_lt.1 hsu
      exact (h2 u hu).2 ⟨0, hu, by rw [max_eq_right hus, max_eq_right zero_le]⟩
  have hU := measurableSet_late (S := JumpVector 𝐄) (τ a.val)
  change jumpPointMeasure (fun t ↦ incr τ X t a.val) = (jumpPointMeasure fun t ↦ X t a.val).restrict _
  rw [hfun]
  refine eq_of_isPointMeasure_of_singleton (isPointMeasure_jumpPointMeasure h1)
    (isPointMeasure_restrict (isPointMeasure_jumpPointMeasure hX) hU) fun p ↦ ?_
  rw [Measure.restrict_apply (measurableSet_singleton p), jumpPointMeasure_singleton h1]
  by_cases hp : s < p.1
  · have hmem : p ∈ late (JumpVector 𝐄) (τ a.val) := by
      change τ a.val < _
      rw [hs]
      exact WithTop.coe_lt_coe.2 hp
    rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hmem), jumpPointMeasure_singleton hX]
    have h0 : 0 < p.1 := bot_le.trans_lt hp
    have h3 := hjump _ h0
    rw [ite_eq_left hp] at h3
    rw [h3]
  · have hmem : p ∉ late (JumpVector 𝐄) (τ a.val) := by
      change ¬ τ a.val < _
      rw [hs]
      exact fun h ↦ hp (WithTop.coe_lt_coe.1 h)
    rw [Set.singleton_inter_eq_empty.2 hmem, measure_empty, ite_eq_right]
    rintro ⟨h0, h⟩
    rw [hjump _ h0, ite_eq_right hp] at h
    exact p.2.2 h.symm

private lemma largeJumpSum_incr {X : ℝ≥0 → Ω → 𝐄} (a : fin τ) (hX : IsCadlag fun t ↦ X t a.val) (t : ℝ≥0) :
    largeJumpSum (fun t (a : fin τ) ↦ incr τ X t a.val) t a = incr τ (largeJumpSum X) t a.val := by
  have hsub : largeJumps 𝐄 (min (t : WithTop ℝ≥0) (τ a.val)).untopA ⊆ largeJumps 𝐄 t := fun p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans (Kallenberg.Internal.Compensator.untopA_min_le t _)⟩, hp.2⟩
  have h1 : largeJumps 𝐄 t ∩ late (JumpVector 𝐄) (τ a.val) =
      largeJumps 𝐄 t \ largeJumps 𝐄 (min (t : WithTop ℝ≥0) (τ a.val)).untopA := by
    ext p
    have h := mem_Ioc_and_late_iff (τ a.val) p.1 t
    simp only [Set.mem_inter_iff, Set.mem_sdiff, late, Set.mem_ofPred_eq, largeJumps]
    tauto
  have hint : IntegrableOn (fun p : 𝐉 ↦ p.2.val) (largeJumps 𝐄 t) (jumpMeasure X a.val) :=
    integrableOn_jump_of_isPointMeasure (isPointMeasure_jumpPointMeasure hX) (measurableSet_largeJumps _ t) (isBounded_largeJumps _ t)
  rw [largeJumpSum, jumpMeasure_incr a hX, Measure.restrict_restrict (measurableSet_largeJumps _ t), h1,
    setIntegral_sdiff (measurableSet_largeJumps _ _) hint hsub]
  rfl

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- The increments of a semi-martingale after `τ`, on the event that `τ` is finite, have the local
characteristics given by the restriction of `ν` to the times after `τ` and by the increments of `C`
and `A` after `τ`. -/
private lemma isLocalCharacteristics_incr (hf : 𝓕.IsCompleteFor P) (ht : IsStoppingTime 𝓕 τ) (ha : P (fin τ) ≠ 0) {X : ℝ≥0 → Ω → 𝐄}
    {ν : Ω → Measure 𝐉} {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → 𝐄} (h : IsLocalCharacteristics 𝓕 P X ν C A) :
    IsLocalCharacteristics (tr 𝓕 τ) (law P τ) (fun t a ↦ incr τ X t a.val) (fun a ↦ lateMeasure τ ν a.val)
      (fun t a ↦ incr τ C t a.val) fun t a ↦ incr τ A t a.val := by
  have hB := measurableSet_fin ht
  have := isProbabilityMeasure_law (P := P) ht ha
  have hf' := isCompleteFor_tr hf ht
  obtain ⟨ξ, hξ, hcomp⟩ := h.exists_isCompensatorMeasure
  obtain ⟨M, hM, hC⟩ := h.exists_isContinuousMartingalePart
  have hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := (JumpWindows.windows hf fun i ↦ (hM i).isSemimartingale).2.1
  refine ⟨⟨_, ?_, isCompensatorMeasure_lateMeasure hf ht ha hcomp⟩, ⟨fun t a ↦ incr τ M t a.val, fun i ↦ ?_, fun i j ↦ ?_⟩, fun i ↦ ?_⟩
  · filter_upwards [ae_law hB hξ, ae_law hB hXc] with a h1 h2
    rw [jumpMeasure_incr a h2, lateMeasure, h1]
  · exact isContinuousMartingalePart_incr hf ht ha (hM i)
  · exact isCovariation_incr hf ht ha (hM i).isContinuousLocalMartingale (hM j).isContinuousLocalMartingale (hC i j)
  · obtain ⟨N, hN⟩ := h.exists_isSpecialSemimartingaleDecomposition i
    have h1 := isSpecialSemimartingaleDecomposition_incr hf ht ha hN
    refine ⟨_, { IsSemimartingaleDecomposition.congr hf' h1.toIsSemimartingaleDecomposition ?_ with
      isPredictableProcess := h1.isPredictableProcess
      hasLocallyIntegrableVariation := h1.hasLocallyIntegrableVariation }⟩
    filter_upwards [ae_law hB hXc] with a h2 t
    rw [largeJumpSum_incr a h2, incr_eq_zero X (t := 0) bot_le]
    simp only [incr, stoppedProcess, PiLp.sub_apply, PiLp.zero_apply]
    ring

/-- Two tangential semi-martingales, restarted at an optional time `τ`: on the event that `τ` is
finite, with the conditional law and the trace of the filtration, which is again right-continuous
and complete, the increments `X - X^τ` and `Y - Y^τ` after `τ` are tangential. If `X` is locally
symmetric, then `X - X^τ` is locally symmetric. -/
theorem restart {X Y : ℝ≥0 → Ω → 𝐄} (hf : 𝓕.IsCompleteFor P) (h : IsTangential 𝓕 P X Y) {τ : Ω → WithTop ℝ≥0}
    (ht : IsStoppingTime 𝓕 τ) (ha : P {ω | τ ω < ⊤} ≠ 0) :
    let B := {ω | τ ω < ⊤}
    let Q : Measure B := (P B)⁻¹ • P.comap (fun a : B ↦ a.val)
    let F := 𝓕.comap (fun a : B ↦ a.val) measurable_subtype_coe
    let R := fun (Z : ℝ≥0 → Ω → 𝐄) t (a : B) ↦ Z t a.val - stoppedProcess Z τ t a.val
    IsProbabilityMeasure Q ∧ F.IsRightContinuous ∧ F.IsCompleteFor Q ∧ IsTangential F Q (R X) (R Y) ∧
      (IsLocallySymmetric 𝓕 P X → IsLocallySymmetric F Q (R X)) := by
  intro B Q F R
  refine ⟨isProbabilityMeasure_law ht ha, isRightContinuous_tr, isCompleteFor_tr hf ht, ?_, ?_⟩
  · obtain ⟨ν, C, A, hX, hY⟩ := h
    exact ⟨fun a ↦ lateMeasure τ ν a.val, fun t a ↦ incr τ C t a.val, fun t a ↦ incr τ A t a.val,
      isLocalCharacteristics_incr hf ht ha hX, isLocalCharacteristics_incr hf ht ha hY⟩
  · rintro ⟨ν, C, hX, hν⟩
    have h1 := isLocalCharacteristics_incr hf ht ha hX
    have h0 : (fun t (a : fin τ) ↦ incr τ (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : 𝐄)) t a.val) = fun _ _ ↦ 0 := by
      funext t a
      exact sub_self _
    rw [h0] at h1
    refine ⟨_, _, h1, ?_⟩
    filter_upwards [ae_law (measurableSet_fin ht) hν] with a hs
    have hm1 : Measurable fun p : 𝐉 ↦ (p.1, -p.2.val) := measurable_fst.prodMk (JumpVector.measurable_val.comp measurable_snd).neg
    have hm2 : Measurable fun p : 𝐉 ↦ (p.1, p.2.val) := measurable_fst.prodMk (JumpVector.measurable_val.comp measurable_snd)
    have hU := measurableSet_late (S := 𝐄) (τ a.val)
    have e1 := Measure.restrict_map (μ := ν a.val) hm1 hU
    have e2 := Measure.restrict_map (μ := ν a.val) hm2 hU
    rw [hs] at e1
    exact e1.symm.trans e2

end Jumps

end Kallenberg.Internal.Semimartingales.RestartPair
