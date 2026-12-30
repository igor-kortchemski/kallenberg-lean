/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.GirsanovSemimartingales
public import Kallenberg.Internal.BrownianCalculus.PathAlgebra

/-! # Auxiliary results

Semi-martingales and covariations under the change of measure, no completeness.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Girsanov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

/-! ### Extension of a function on the rational times -/

section RationalPaths

/-- The rational approximation `⌊t (n + 1)⌋ / (n + 1)` of `t`, from below. -/
private noncomputable def floorTime (n : ℕ) (t : ℝ≥0) : ℚ≥0 := (⌊t * ((n : ℝ≥0) + 1)⌋₊ : ℚ≥0) / ((n : ℚ≥0) + 1)

private lemma coe_floorTime (n : ℕ) (t : ℝ≥0) :
    ((floorTime n t : ℚ≥0) : ℝ≥0) = (⌊t * ((n : ℝ≥0) + 1)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1) := by
  simp [floorTime]

private lemma floorTime_le (n : ℕ) (t : ℝ≥0) : ((floorTime n t : ℚ≥0) : ℝ≥0) ≤ t := by
  rw [coe_floorTime, div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

private lemma dist_floorTime_le (n : ℕ) (t : ℝ≥0) : dist ((floorTime n t : ℚ≥0) : ℝ≥0) t ≤ 1 / ((n : ℝ) + 1) := by
  have h1 : t ≤ ((floorTime n t : ℚ≥0) : ℝ≥0) + 1 / ((n : ℝ≥0) + 1) := by
    rw [coe_floorTime, ← add_div, le_div_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have h2 : (t : ℝ) ≤ ((floorTime n t : ℚ≥0) : ℝ≥0) + 1 / ((n : ℝ) + 1) := by exact_mod_cast h1
  have h3 : (((floorTime n t : ℚ≥0) : ℝ≥0) : ℝ) ≤ t := floorTime_le n t
  rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

private lemma tendsto_floorTime (t : ℝ≥0) : Tendsto (fun n ↦ ((floorTime n t : ℚ≥0) : ℝ≥0)) atTop (𝓝 t) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_floorTime_le n t)
    tendsto_one_div_add_atTop_nhds_zero_nat)

/-- Uniform continuity on the rational times of `[0, T]`. -/
private def RationalUC (f : ℚ≥0 → ℝ) (T : ℝ≥0) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, ∀ q r : ℚ≥0, (q : ℝ≥0) ≤ T → (r : ℝ≥0) ≤ T → dist (q : ℝ≥0) (r : ℝ≥0) ≤ 1 / ((k : ℝ) + 1) →
    dist (f q) (f r) ≤ 1 / ((n : ℝ) + 1)

/-- The extension to all times of a function on the rational times. -/
private noncomputable def rationalExt (f : ℚ≥0 → ℝ) (t : ℝ≥0) : ℝ := limsup (fun n ↦ f (floorTime n t)) atTop

private lemma tendsto_rationalExt {f : ℚ≥0 → ℝ} {T : ℝ≥0} (hf : RationalUC f T) {t : ℝ≥0} (ht : t ≤ T) :
    Tendsto (fun n ↦ f (floorTime n t)) atTop (𝓝 (rationalExt f t)) := by
  have hc : CauchySeq fun n ↦ f (floorTime n t) := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk⟩ := hf n
    have hev := (Metric.cauchySeq_iff.1 (tendsto_floorTime t).cauchySeq) (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨N, hN⟩ := hev
    exact ⟨N, fun a ha b hb ↦ (hk _ _ ((floorTime_le a t).trans ht) ((floorTime_le b t).trans ht) (hN a ha b hb).le).trans_lt hn⟩
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  rwa [rationalExt, hl.limsup_eq]

private lemma continuousOn_rationalExt {f : ℚ≥0 → ℝ} {T : ℝ≥0} (hf : RationalUC f T) :
    ContinuousOn (rationalExt f) (Set.Icc 0 T) := by
  refine Metric.continuousOn_iff.2 fun t ht ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk⟩ := hf n
  refine ⟨1 / ((k : ℝ) + 1), by positivity, fun s hs hst ↦ lt_of_le_of_lt ?_ hn⟩
  refine le_of_tendsto ((tendsto_rationalExt hf hs.2).dist (tendsto_rationalExt hf ht.2)) ?_
  filter_upwards [((tendsto_floorTime s).dist (tendsto_floorTime t)).eventually (gt_mem_nhds hst)] with j hj
  exact hk _ _ ((floorTime_le j s).trans hs.2) ((floorTime_le j t).trans ht.2) hj.le

private lemma rationalUC_and_rationalExt_eq {f : ℚ≥0 → ℝ} {x : ℝ≥0 → ℝ} {T : ℝ≥0} (hx : ContinuousOn x (Set.Icc 0 T))
    (hfx : ∀ q : ℚ≥0, f q = x (q : ℝ≥0)) : RationalUC f T ∧ ∀ t ≤ T, rationalExt f t = x t := by
  refine ⟨fun n ↦ ?_, fun t ht ↦ ?_⟩
  · have hu := isCompact_Icc.uniformContinuousOn_of_continuous hx
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun q r hq hr hqr ↦ ?_⟩
    rw [hfx, hfx]
    exact (h _ ⟨zero_le, hq⟩ _ ⟨zero_le, hr⟩ (hqr.trans_lt hk)).le
  · have h1 : Tendsto (fun n ↦ f (floorTime n t)) atTop (𝓝 (x t)) := by
      simp only [hfx]
      exact (hx t ⟨zero_le, ht⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_floorTime t, .of_forall fun n ↦ ⟨zero_le, (floorTime_le n t).trans ht⟩⟩)
    exact h1.limsup_eq

end RationalPaths

/-! ### Progressive versions and events of the paths up to a time -/

section Version

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

private lemma measurableSet_dist_le {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) (c : ℝ) :
    MeasurableSet {ω | dist (f ω) (g ω) ≤ c} :=
  measurableSet_le (hf.dist hg) measurable_const

private lemma measurable_eval_floorTime {Ω : Type*} {m : MeasurableSpace Ω} {t : ℝ≥0} {y : ℚ≥0 → Ω → ℝ}
    (hy : ∀ q : ℚ≥0, (q : ℝ≥0) ≤ t → Measurable (y q)) (n : ℕ) :
    Measurable fun p : Set.Iic t × Ω ↦ y (floorTime n p.1) p.2 := by
  classical
  let g : ℕ × Ω → ℝ := fun p ↦
    if (((p.1 : ℚ≥0) / ((n : ℚ≥0) + 1) : ℚ≥0) : ℝ≥0) ≤ t then y ((p.1 : ℚ≥0) / ((n : ℚ≥0) + 1)) p.2 else 0
  have hg : Measurable g := by
    refine measurable_from_prod_countable_right fun k ↦ ?_
    by_cases hk : (((k : ℚ≥0) / ((n : ℚ≥0) + 1) : ℚ≥0) : ℝ≥0) ≤ t
    · simp only [g, hk, ite_true]
      exact hy _ hk
    · simp only [g, hk, ite_false]
      exact measurable_const
  have heq : (fun p : Set.Iic t × Ω ↦ y (floorTime n p.1) p.2) =
      fun p ↦ g (⌊(p.1 : ℝ≥0) * ((n : ℝ≥0) + 1)⌋₊, p.2) := by
    funext p
    have h1 : (((⌊(p.1 : ℝ≥0) * ((n : ℝ≥0) + 1)⌋₊ : ℚ≥0) / ((n : ℚ≥0) + 1) : ℚ≥0) : ℝ≥0) ≤ t :=
      (floorTime_le n p.1).trans p.1.2
    simp only [g, h1, ite_true, floorTime]
  rw [heq]
  exact hg.comp (((Nat.measurable_floor.comp (measurable_subtype_coe.mul_const _)).comp measurable_fst).prodMk measurable_snd)

private lemma measurable_rationalExt {Ω : Type*} {m : MeasurableSpace Ω} {t : ℝ≥0} {y : ℚ≥0 → Ω → ℝ}
    (hy : ∀ q : ℚ≥0, (q : ℝ≥0) ≤ t → Measurable (y q)) :
    Measurable fun p : Set.Iic t × Ω ↦ rationalExt (fun q ↦ y q p.2) p.1 :=
  .limsup fun n ↦ measurable_eval_floorTime hy n

private lemma measurableSet_rationalUC {y : ℚ≥0 → Ω → ℝ} (hy : ∀ q : ℚ≥0, Measurable[𝓕 (q : ℝ≥0)] (y q)) (T : ℝ≥0) :
    MeasurableSet[𝓕 T] {ω | RationalUC (fun q ↦ y q ω) T} := by
  have h : {ω | RationalUC (fun q ↦ y q ω) T} = ⋂ n : ℕ, ⋃ k : ℕ, ⋂ (q : ℚ≥0) (r : ℚ≥0) (_ : (q : ℝ≥0) ≤ T)
      (_ : (r : ℝ≥0) ≤ T) (_ : dist (q : ℝ≥0) (r : ℝ≥0) ≤ 1 / ((k : ℝ) + 1)),
        {ω | dist (y q ω) (y r ω) ≤ 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [RationalUC, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
  rw [h]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun r ↦
    MeasurableSet.iInter fun hq ↦ MeasurableSet.iInter fun hr ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_dist_le ((hy q).mono (𝓕.mono hq) le_rfl) ((hy r).mono (𝓕.mono hr) le_rfl) _

private lemma isStronglyProgressive_rationalExt {y : ℚ≥0 → Ω → ℝ} (hy : ∀ q : ℚ≥0, Measurable[𝓕 (q : ℝ≥0)] (y q)) :
    IsStronglyProgressive 𝓕 fun t ω ↦ rationalExt (fun q ↦ y q ω) t :=
  IsProgressive.isStronglyProgressive fun t ↦
    @measurable_rationalExt Ω (𝓕 t) t y fun q hq ↦ (hy q).mono (𝓕.mono hq) le_rfl

/-- Let `Y` be adapted to `𝓕.completed P`. There are a process `Y'`, progressive for `𝓕`, and events
`G T` of `𝓕 T`, such that `Y'` is continuous on `[0, T]` on `G T`, and such that for `P`-almost
every `ω`, if the path of `Y` is continuous on `[0, T]`, then `ω` is in `G T` and `Y' = Y` on
`[0, T]`. No continuity of `Y` is assumed. -/
theorem exists_progressive_version_of_adapted_completed {P : Measure Ω} {Y : ℝ≥0 → Ω → ℝ} (hY : Adapted (𝓕.completed P) Y) :
    ∃ (Y' : ℝ≥0 → Ω → ℝ) (G : ℝ≥0 → Set Ω), IsStronglyProgressive 𝓕 Y' ∧ (∀ T, MeasurableSet[𝓕 T] (G T)) ∧
      (∀ T, ∀ ω ∈ G T, ContinuousOn (fun t ↦ Y' t ω) (Set.Icc 0 T)) ∧
      ∀ᵐ ω ∂P, ∀ T, ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T) → ω ∈ G T ∧ ∀ t ≤ T, Y' t ω = Y t ω := by
  have h (q : ℚ≥0) := (P.measurable_completionWithin_iff (𝓕 (q : ℝ≥0)) (𝓕.le _) (Y (q : ℝ≥0))).1 (hY (q : ℝ≥0))
  choose y hy hyY using h
  refine ⟨fun t ω ↦ rationalExt (fun q ↦ y q ω) t, fun T ↦ {ω | RationalUC (fun q ↦ y q ω) T},
    isStronglyProgressive_rationalExt hy, measurableSet_rationalUC hy, fun T ω hω ↦ continuousOn_rationalExt hω, ?_⟩
  filter_upwards [ae_all_iff.2 hyY] with ω hω T hT
  exact rationalUC_and_rationalExt_eq hT fun q ↦ (hω q).symm

/-- For an adapted process `A` and a time `T`, there is an event of `𝓕 T` which, for the paths that
are continuous on `[0, T]`, is the event that the variation on `[0, T]` is finite. -/
theorem exists_measurableSet_eVariationOn_ne_top {A : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A) (T : ℝ≥0) :
    ∃ E : Set Ω, MeasurableSet[𝓕 T] E ∧ ∀ ω, ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T) →
      (ω ∈ E ↔ eVariationOn (fun t ↦ A t ω) (Set.Icc 0 T) ≠ ∞) := by
  classical
  let y : ℚ≥0 → Ω → ℝ := fun q ↦ A (q : ℝ≥0)
  have hy (q : ℚ≥0) : Measurable[𝓕 (q : ℝ≥0)] (y q) := hA _
  let U : Set Ω := {ω | RationalUC (fun q ↦ y q ω) T}
  have hU : MeasurableSet[𝓕 T] U := measurableSet_rationalUC hy T
  let B : ℝ≥0 → Ω → ℝ := fun t ↦ U.indicator fun ω ↦ rationalExt (fun q ↦ y q ω) (min t T)
  let 𝓖 : Filtration ℝ≥0 m := ⟨fun _ ↦ 𝓕 T, fun _ _ _ ↦ le_rfl, fun _ ↦ 𝓕.le T⟩
  have hB : Adapted 𝓖 B := fun t ↦ Measurable.indicator
    (((isStronglyProgressive_rationalExt hy).stronglyAdapted (min t T)).measurable.mono (𝓕.mono (min_le_right _ _)) le_rfl) hU
  have hBc (ω : Ω) : Continuous fun t ↦ B t ω := by
    by_cases hω : ω ∈ U
    · simp only [B, Set.indicator_of_mem hω]
      exact (continuousOn_rationalExt hω).comp_continuous (continuous_id.min continuous_const) fun t ↦ ⟨zero_le, min_le_right _ _⟩
    · simp only [B, Set.indicator_of_notMem hω]
      exact continuous_const
  have hv : Measurable[𝓕 T] fun ω ↦ eVariationOn (fun s ↦ B s ω) (Set.Icc 0 T) :=
    measurable_eVariationOn_Icc hB (fun ω ↦ (hBc ω).isRightContinuous) T
  refine ⟨{ω | eVariationOn (fun s ↦ B s ω) (Set.Icc 0 T) ≠ ∞}, (hv (measurableSet_singleton ∞)).compl, fun ω hω ↦ ?_⟩
  obtain ⟨h1, h2⟩ := rationalUC_and_rationalExt_eq hω fun q ↦ (rfl : y q ω = A (q : ℝ≥0) ω)
  have h3 : eVariationOn (fun s ↦ B s ω) (Set.Icc 0 T) = eVariationOn (fun t ↦ A t ω) (Set.Icc 0 T) := by
    refine eVariationOn.congr fun s hs ↦ ?_
    simp only [B, Set.indicator_of_mem (show ω ∈ U from h1), min_eq_left hs.2]
    exact h2 s hs.2
  rw [Set.mem_ofPred_eq, h3]

/-- An event of `𝓕 T` which is almost sure for `P` is almost sure for `Q`. -/
private lemma ae_of_ae_of_measurableSet {P Q : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalDensity 𝓕 P Q Z) {T : ℝ≥0} {E : Set Ω}
    (hE : MeasurableSet[𝓕 T] E) (h : ∀ᵐ ω ∂P, ω ∈ E) : ∀ᵐ ω ∂Q, ω ∈ E :=
  hZ.absolutelyContinuous_on (A := Eᶜ) hE.compl h

/-- Let `Q = Z_t · P` on `𝓕 t` for every `t`, and let `Y` be adapted to `𝓕.completed P` and
continuous almost surely for `P`. There is a version `Y'` of `Y` for `P`, progressive for `𝓕`
itself, that is continuous almost surely for `Q` as well. -/
theorem exists_progressive_version {P Q : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalDensity 𝓕 P Q Z) {Y : ℝ≥0 → Ω → ℝ}
    (hY : Adapted (𝓕.completed P) Y) (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) :
    ∃ Y' : ℝ≥0 → Ω → ℝ, IsStronglyProgressive 𝓕 Y' ∧ Indistinguishable P Y Y' ∧ ∀ᵐ ω ∂Q, Continuous fun t ↦ Y' t ω := by
  obtain ⟨Y', G, hY', hG, hGc, h⟩ := exists_progressive_version_of_adapted_completed hY
  refine ⟨Y', hY', ?_, ?_⟩
  · filter_upwards [h, hYc] with ω h1 h2 t
    exact ((h1 t h2.continuousOn).2 t le_rfl).symm
  · have h1 (n : ℕ) : ∀ᵐ ω ∂Q, ω ∈ G (n : ℝ≥0) := by
      refine ae_of_ae_of_measurableSet hZ (hG _) ?_
      filter_upwards [h, hYc] with ω h1 h2 using (h1 _ h2.continuousOn).1
    filter_upwards [ae_all_iff.2 h1] with ω hω
    exact continuous_of_forall_nat_continuousOn fun n ↦ hGc _ ω (hω n)

/-- Let `Q = Z_t · P` on `𝓕 t` for every `t`, and let `A` be adapted to `𝓕`, and continuous almost
surely for `P` and almost surely for `Q`. If `A` has locally finite variation for `P`, then it has
locally finite variation for `Q`. -/
theorem hasLocallyFiniteVariation_of_isLocalDensity_of_ae_continuous {P Q : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalDensity 𝓕 P Q Z)
    {A : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A) (hAP : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) (hAQ : ∀ᵐ ω ∂Q, Continuous fun t ↦ A t ω)
    (hAv : HasLocallyFiniteVariation P A) : HasLocallyFiniteVariation Q A := by
  choose E hE hEv using exists_measurableSet_eVariationOn_ne_top hA
  have h1 (n : ℕ) : ∀ᵐ ω ∂Q, ω ∈ E (n : ℝ≥0) := by
    refine ae_of_ae_of_measurableSet hZ (hE _) ?_
    filter_upwards [hAP, hAv] with ω h1 h2
    exact (hEv _ ω h1.continuousOn).2 (eVariationOn_Icc_ne_top h2 _ _)
  filter_upwards [hAQ, ae_all_iff.2 h1] with ω h2 h3
  exact locallyBoundedVariationOn_of_forall_nat_ne_top fun n ↦ (hEv _ ω h2.continuousOn).1 (h3 n)

end Version

/-! ### Optional times and local martingales up to a fixed time -/

section Descent

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- If `𝓕` is right-continuous, an optional time for `𝓕.completed P` is almost surely equal to an
optional time for `𝓕`. -/
theorem exists_isStoppingTime_ae_eq_of_completed [𝓕.IsRightContinuous] {P : Measure Ω} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (𝓕.completed P) τ) : ∃ σ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 σ ∧ ∀ᵐ ω ∂P, σ ω = τ ω := by
  have h (q : ℚ≥0) : ∃ B : Set Ω, MeasurableSet[𝓕 (q : ℝ≥0)] B ∧ ({ω | τ ω ≤ ((q : ℝ≥0) : WithTop ℝ≥0)} : Set Ω) =ᵐ[P] B :=
    hτ (q : ℝ≥0)
  choose B hB hτB using h
  refine ⟨fun ω ↦ ⨅ (q : ℚ≥0) (_ : ω ∈ B q), ((q : ℝ≥0) : WithTop ℝ≥0), ?_, ?_⟩
  · have hw : IsWeaklyOptional 𝓕 fun ω ↦ ⨅ (q : ℚ≥0) (_ : ω ∈ B q), ((q : ℝ≥0) : WithTop ℝ≥0) := by
      intro t _
      have hset : {ω | (⨅ (q : ℚ≥0) (_ : ω ∈ B q), ((q : ℝ≥0) : WithTop ℝ≥0)) < (t : WithTop ℝ≥0)} =
          ⋃ (q : ℚ≥0) (_ : (q : ℝ≥0) < t), B q := by
        ext ω
        simp only [Set.mem_ofPred_eq, iInf_lt_iff, Set.mem_iUnion, WithTop.coe_lt_coe, exists_prop]
        exact exists_congr fun q ↦ and_comm
      rw [hset]
      exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hq ↦ 𝓕.mono hq.le _ (hB q)
    have h := (Kallenberg.isWeaklyOptional_iff (𝓕 := 𝓕)).1 hw
    rwa [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)] at h
  · filter_upwards [ae_all_iff.2 fun q ↦ (hτB q).mem_iff] with ω hω
    apply le_antisymm
    · refine le_of_forall_gt fun c hc ↦ ?_
      obtain ⟨r, hr, hrc⟩ : ∃ r : ℝ≥0, τ ω = r ∧ (r : WithTop ℝ≥0) < c := by
        cases hτω : τ ω with
        | top => exact absurd (hτω ▸ hc) not_top_lt
        | coe r => exact ⟨r, rfl, hτω ▸ hc⟩
      obtain ⟨u, hru, huc⟩ : ∃ u : ℝ≥0, r < u ∧ (u : WithTop ℝ≥0) ≤ c := by
        cases c with
        | top => exact ⟨r + 1, lt_add_one r, le_top⟩
        | coe v => exact ⟨v, WithTop.coe_lt_coe.1 hrc, le_rfl⟩
      obtain ⟨q, hq1, hq2⟩ : ∃ q : ℚ≥0, r < (q : ℝ≥0) ∧ (q : ℝ≥0) < u := by
        obtain ⟨p, hp0, hp1, hp2⟩ := (NNReal.lt_iff_exists_rat_btwn r u).1 hru
        lift p to ℚ≥0 using hp0
        have hp : Real.toNNReal ((p : ℚ) : ℝ) = (p : ℝ≥0) :=
          NNReal.eq ((Real.coe_toNNReal _ (by positivity)).trans (Rat.cast_nnratCast p))
        exact ⟨p, hp ▸ hp1, hp ▸ hp2⟩
      refine lt_of_le_of_lt (iInf₂_le q ((hω q).1 ?_)) (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hq2) huc)
      rw [hr]
      exact WithTop.coe_le_coe.2 hq1.le
    · exact le_iInf₂ fun q hq ↦ (hω q).2 hq

private lemma setIntegral_eq_of_martingale {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝓖 : Filtration ℝ≥0 m} {f : ℝ≥0 → Ω → ℝ} (hf : Martingale f 𝓖 μ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓖 s] A) :
    ∫ ω in A, f s ω ∂μ = ∫ ω in A, f t ω ∂μ :=
  hf.setIntegral_eq hst hA

/-- Two measures equal on a σ-field give the same integrals of the variables measurable for it. -/
private lemma integrable_iff_and_setIntegral_eq {Ω : Type*} {m₀ m₁ m₂ : MeasurableSpace Ω} {μ : @Measure Ω m₁} {ν : @Measure Ω m₂}
    (h1 : m₀ ≤ m₁) (h2 : m₀ ≤ m₂) (h : ∀ A, MeasurableSet[m₀] A → μ A = ν A) {f : Ω → ℝ} (hf : StronglyMeasurable[m₀] f) :
    (Integrable f μ ↔ Integrable f ν) ∧
      ∀ A, MeasurableSet[m₀] A → ∫ ω in A, f ω ∂μ = ∫ ω in A, f ω ∂ν := by
  have ht : μ.trim h1 = ν.trim h2 := by
    refine @Measure.ext Ω m₀ _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq h1 hA, trim_measurableSet_eq h2 hA, h A hA]
  refine ⟨⟨fun hi ↦ integrable_of_integrable_trim h2 (by have h3 := hi.trim h1 hf; rwa [ht] at h3),
    fun hi ↦ integrable_of_integrable_trim h1 (by have h3 := hi.trim h2 hf; rwa [← ht] at h3)⟩, fun A hA ↦ ?_⟩
  rw [setIntegral_trim h1 hf hA, setIntegral_trim h2 hf hA, ht]

/-- The time `σ`, replaced by `∞` when it is at least `T`. -/
private noncomputable def beforeTime (T : ℝ≥0) (σ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  open Classical in if σ ω < T then σ ω else ⊤

omit m in
private lemma beforeTime_of_lt {T : ℝ≥0} {σ : Ω → WithTop ℝ≥0} {ω : Ω} (h : σ ω < T) : beforeTime T σ ω = σ ω :=
  ite_eq_left h

omit m in
private lemma beforeTime_of_not_lt {T : ℝ≥0} {σ : Ω → WithTop ℝ≥0} {ω : Ω} (h : ¬ σ ω < T) : beforeTime T σ ω = ⊤ :=
  ite_eq_right h

private lemma measurableSet_le_withTop {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → WithTop ℝ≥0} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {ω | f ω ≤ g ω} :=
  measurableSet_le hf hg

private lemma isStoppingTime_beforeTime (T : ℝ≥0) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    IsStoppingTime 𝓕 (beforeTime T σ) := by
  intro t
  have h : {ω | beforeTime T σ ω ≤ t} = {ω | σ ω ≤ t} ∩ {ω | σ ω < T} := by
    ext ω
    rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_cases hω : σ ω < T
    · rw [beforeTime_of_lt hω]
      exact ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
    · rw [beforeTime_of_not_lt hω]
      exact ⟨fun h ↦ absurd (top_le_iff.1 h) WithTop.coe_ne_top, fun h ↦ absurd h.2 hω⟩
  rw [h]
  rcases le_or_gt T t with hT | hT
  · exact (hσ t).inter (𝓕.mono hT _ (hσ.measurableSet_lt T))
  · have h1 : {ω | σ ω ≤ t} ∩ {ω | σ ω < T} = {ω | σ ω ≤ t} :=
      Set.inter_eq_left.2 fun ω hω ↦ lt_of_le_of_lt (show σ ω ≤ t from hω) (WithTop.coe_lt_coe.2 hT)
    rw [h1]
    exact hσ t

private lemma stoppedProcess_beforeTime (N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (σ : Ω → WithTop ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    stoppedProcess (stoppedProcess N fun _ ↦ (T : WithTop ℝ≥0)) (beforeTime T σ) s ω = stoppedProcess N σ (min s T) ω := by
  simp only [stoppedProcess, untopA_min_coe]
  by_cases hω : σ ω < T
  · rw [beforeTime_of_lt hω]
    cases hσ : σ ω with
    | top => exact absurd (hσ ▸ hω) not_top_lt
    | coe c => simp only [untopA_min_coe, min_right_comm]
  · rw [beforeTime_of_not_lt hω, untopA_min_top]
    cases hσ : σ ω with
    | top => rw [untopA_min_top]
    | coe c =>
      rw [untopA_min_coe, min_eq_left ((min_le_right s T).trans (not_lt.1 fun hc ↦ hω (hσ ▸ WithTop.coe_lt_coe.2 hc)))]

/-- Descent of local martingales up to a time `T`. Let `R` be a finite measure on the completed
space, absolutely continuous for `P`, equal to `Q` on `𝓕 T`. Let `N` be progressive for `𝓕` and
equal on `[0, T]`, almost surely for `R`, to a local martingale for `𝓕.completed P` and `R`. Then
`N` stopped at `T` is a local martingale for `𝓕` and `Q`. -/
theorem isLocalMartingale_stoppedProcess_const_of_completed [𝓕.IsRightContinuous] {P Q : Measure Ω} [IsProbabilityMeasure Q]
    {R : Measure (NullMeasurableSpace Ω P)} [IsFiniteMeasure R] (hRP : R ≪ P.completion) {T : ℝ≥0}
    (hRQ : ∀ A : Set Ω, MeasurableSet[𝓕 T] A → R A = Q A) {N N' : ℝ≥0 → Ω → ℝ} (hN : IsStronglyProgressive 𝓕 N)
    (hN' : IsLocalMartingale (𝓕.completed P) R N') (hNN' : ∀ᵐ ω ∂R, ∀ t ≤ T, N t ω = N' t ω) :
    IsLocalMartingale 𝓕 Q (stoppedProcess N fun _ ↦ (T : WithTop ℝ≥0)) := by
  obtain ⟨τ, hτ, hmart⟩ := hN'.exists_localizing
  choose σ hσ hστ using fun n ↦ exists_isStoppingTime_ae_eq_of_completed (hτ.isStoppingTime n)
  have hστR : ∀ᵐ ω ∂R, ∀ n, σ n ω = τ n ω := ae_all_iff.2 fun n ↦ hRP.ae_le (hστ n)
  have hle : 𝓕 T ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) := fun A hA ↦ (𝓕.le T A hA).nullMeasurableSet
  have hcle (s : ℝ≥0) : 𝓕 s ≤ (𝓕.completed P) s := P.le_completionWithin (𝓕 s) (𝓕.le s)
  -- the times are localizing for `Q` as well
  let K : Set Ω := {ω | (∀ n, min (σ n ω) (T : WithTop ℝ≥0) ≤ min (σ (n + 1) ω) (T : WithTop ℝ≥0)) ∧ ∃ n, (T : WithTop ℝ≥0) ≤ σ n ω}
  have hKm : MeasurableSet[𝓕 T] K := by
    have h1 (n : ℕ) : Measurable[𝓕 T] fun ω ↦ min (σ n ω) (T : WithTop ℝ≥0) :=
      ((hσ n).min_const T).measurable_of_le fun ω ↦ min_le_right _ _
    have h2 : K = (⋂ n, {ω | min (σ n ω) (T : WithTop ℝ≥0) ≤ min (σ (n + 1) ω) (T : WithTop ℝ≥0)}) ∩ ⋃ n, {ω | σ n ω < T}ᶜ := by
      ext ω
      simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_compl_iff]
      exact and_congr_right fun _ ↦ exists_congr fun n ↦ not_lt.symm
    rw [h2]
    exact (MeasurableSet.iInter fun n ↦ measurableSet_le_withTop (h1 n) (h1 (n + 1))).inter
      (MeasurableSet.iUnion fun n ↦ ((hσ n).measurableSet_lt T).compl)
  have hKR : ∀ᵐ ω ∂R, ω ∈ K := by
    filter_upwards [hστR, hτ.mono, hτ.tendsto_top] with ω h1 h2 h3
    refine ⟨fun n ↦ ?_, ?_⟩
    · rw [h1, h1]
      exact min_le_min_right _ (h2 n.le_succ)
    · obtain ⟨n, hn⟩ := (h3.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))).exists
      exact ⟨n, by rw [h1]; exact le_of_lt hn⟩
  have hKQ : ∀ᵐ ω ∂Q, ω ∈ K := by
    have h : Q Kᶜ = 0 := (hRQ _ hKm.compl).symm.trans hKR
    exact h
  have hloc : IsLocalizingSequence 𝓕 (fun n ↦ beforeTime T (σ n)) Q := by
    refine ⟨⟨fun n ↦ isStoppingTime_beforeTime T (hσ n), ?_⟩, ?_⟩
    all_goals
      filter_upwards [hKQ] with ω hω
      have hmono : Monotone fun n ↦ min (σ n ω) (T : WithTop ℝ≥0) := monotone_nat_of_le_succ hω.1
    · obtain ⟨n, hn⟩ := hω.2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with k hk
      have h1 := hmono hk
      simp only [min_eq_right hn] at h1
      exact (beforeTime_of_not_lt (not_lt.2 (h1.trans (min_le_left _ _)))).symm
    · intro n k hnk
      by_cases hk : σ k ω < T
      · have h1 : min (σ n ω) (T : WithTop ℝ≥0) ≤ σ k ω := (hmono hnk).trans (min_le_left _ _)
        have h2 : σ n ω ≤ σ k ω := (min_le_iff.1 h1).resolve_right (not_le.2 hk)
        change beforeTime T (σ n) ω ≤ beforeTime T (σ k) ω
        rwa [beforeTime_of_lt hk, beforeTime_of_lt (h2.trans_lt hk)]
      · change _ ≤ beforeTime T (σ k) ω
        rw [beforeTime_of_not_lt hk]
        exact le_top
  refine ⟨hN.stronglyAdapted_stoppedProcess (isStoppingTime_const 𝓕 T), _, hloc, fun n ↦ ?_⟩
  -- the stopped process is measurable for `𝓕 T`
  have h0 (ω : Ω) : stoppedProcess N (fun _ ↦ (T : WithTop ℝ≥0)) 0 ω = N 0 ω := stoppedProcess_zero_time _ _ _
  simp only [stoppedProcess_beforeTime, h0]
  let W : ℝ≥0 → Ω → ℝ := fun s ω ↦ stoppedProcess N (σ n) (min s T) ω - N 0 ω
  let U : ℝ≥0 → Ω → ℝ := fun s ω ↦ stoppedProcess N' (τ n) s ω - N' 0 ω
  have hU : Martingale U (𝓕.completed P) R := hmart n
  have hWm (s : ℝ≥0) : StronglyMeasurable[𝓕 (min s T)] (W s) := (hN.stronglyAdapted_stoppedProcess (hσ n) (min s T)).sub
    ((hN.stronglyAdapted 0).mono (𝓕.mono zero_le))
  have hWT (s : ℝ≥0) : StronglyMeasurable[𝓕 T] (W s) := (hWm s).mono (𝓕.mono (min_le_right _ _))
  have hWU (s : ℝ≥0) : ∀ᵐ ω ∂R, W s ω = U (min s T) ω := by
    filter_upwards [hστR, hNN'] with ω h1 h2
    have h3 : (min ((min s T : ℝ≥0) : WithTop ℝ≥0) (τ n ω)).untopA ≤ T := by
      rw [← WithTop.coe_le_coe, coe_untopA_min]
      exact (min_le_left _ _).trans (WithTop.coe_le_coe.2 (min_le_right _ _))
    simp only [W, U, stoppedProcess, h1, h2 _ h3, h2 0 zero_le]
  have hWR (s : ℝ≥0) : Integrable (W s) R :=
    (hU.integrable (min s T)).congr ((hWU s).mono fun ω h ↦ h.symm)
  have hint (s : ℝ≥0) := integrable_iff_and_setIntegral_eq hle (𝓕.le T) hRQ (hWT s)
  refine (martingale_iff_setIntegral_eq (f := W) (fun s ↦ (hWm s).mono (𝓕.mono (min_le_left _ _)))
    fun s ↦ (hint s).1.1 (hWR s)).2 fun s t hst A hA ↦ ?_
  rcases le_or_gt T s with hT | hT
  · simp only [W, min_eq_right hT, min_eq_right (hT.trans hst)]
  · have hAT : MeasurableSet[𝓕 T] A := 𝓕.mono hT.le _ hA
    have hsT : s ≤ min t T := le_min hst hT.le
    rw [← (hint s).2 A hAT, ← (hint t).2 A hAT, integral_congr_ae (ae_restrict_of_ae (hWU s)),
      integral_congr_ae (ae_restrict_of_ae (hWU t)), min_eq_left hT.le]
    exact setIntegral_eq_of_martingale (Ω := NullMeasurableSpace Ω P) hU hsT (hcle s A hA)

private lemma setLIntegral_eq_of_forall_measure_eq {Ω : Type*} {m₀ m₁ m₂ : MeasurableSpace Ω} {μ : @Measure Ω m₁} {ν : @Measure Ω m₂}
    (h1 : m₀ ≤ m₁) (h2 : m₀ ≤ m₂) (h : ∀ A, MeasurableSet[m₀] A → μ A = ν A) {f : Ω → ℝ≥0∞} (hf : Measurable[m₀] f) {A : Set Ω}
    (hA : MeasurableSet[m₀] A) : ∫⁻ ω in A, f ω ∂μ = ∫⁻ ω in A, f ω ∂ν := by
  have ht : μ.trim h1 = ν.trim h2 := by
    refine @Measure.ext Ω m₀ _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq h1 hA, trim_measurableSet_eq h2 hA, h A hA]
  rw [← setLIntegral_trim h1 hf hA, ← setLIntegral_trim h2 hf hA, ht]

/-- Let `Q = Z_t · P` on `𝓕 t` for every `t`. For every `T` there is a probability `R` on the space
completed for `P`, namely `Z_T · P`, which is absolutely continuous for `P`, equal to `Q` on `𝓕 T`,
and has the density process `Z` stopped at `T` for the filtration `𝓕.completed P`. -/
theorem exists_isLocalDensity_completed_stoppedProcess {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalDensity 𝓕 P Q Z) (T : ℝ≥0) :
    ∃ R : Measure (NullMeasurableSpace Ω P), IsProbabilityMeasure R ∧ R ≪ P.completion ∧
      (∀ A : Set Ω, MeasurableSet[𝓕 T] A → R A = Q A) ∧
      IsLocalDensity (𝓕.completed P) P.completion R (stoppedProcess Z fun _ ↦ (T : WithTop ℝ≥0)) := by
  have hle (t : ℝ≥0) : 𝓕 t ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) := fun A hA ↦ (𝓕.le t A hA).nullMeasurableSet
  have hZm : Martingale Z (𝓕.completed P) P.completion := martingale_completed (martingale_of_isLocalDensity hZ)
  let R : Measure (NullMeasurableSpace Ω P) := P.completion.withDensity fun ω ↦ ENNReal.ofReal (Z T ω)
  have hRQ : ∀ A : Set Ω, MeasurableSet[𝓕 T] A → R A = Q A := by
    intro A hA
    rw [hZ.measure_eq T A hA]
    refine (withDensity_apply _ (hle T A hA)).trans ?_
    exact setLIntegral_eq_of_forall_measure_eq (hle T) (𝓕.le T) (fun B _ ↦ Measure.completion_apply P B)
      (hZ.stronglyAdapted T).measurable.ennreal_ofReal hA
  refine ⟨R, ⟨(hRQ Set.univ MeasurableSet.univ).trans measure_univ⟩, withDensity_absolutelyContinuous _ _, hRQ, ?_, ?_, ?_⟩
  · exact fun t ↦ (hZm.stronglyAdapted (min t T)).mono ((𝓕.completed P).mono (min_le_left _ _))
  · exact fun t ↦ hZ.nonneg _
  · intro t A hA
    simp only [stoppedProcess, untopA_min_coe]
    refine (withDensity_apply _ ((𝓕.completed P).le t A hA)).trans ?_
    rcases le_total T t with hT | hT
    · rw [min_eq_right hT]
    · have h0 (s : ℝ≥0) : 0 ≤ᵐ[P.completion.restrict A] Z s := ae_restrict_of_ae (hZ.nonneg s)
      have hPfin : IsFiniteMeasure P.completion :=
        ⟨(Measure.completion_apply P Set.univ).trans_lt (measure_lt_top P _)⟩
      rw [min_eq_left hT]
      exact (ofReal_integral_eq_lintegral_ofReal (hZm.integrable T).integrableOn (h0 T)).symm.trans
        ((congrArg ENNReal.ofReal (setIntegral_eq_of_martingale (Ω := NullMeasurableSpace Ω P) hZm hT hA).symm).trans
          (ofReal_integral_eq_lintegral_ofReal (hZm.integrable t).integrableOn (h0 t)))

end Descent

/-! ### Semi-martingales and covariations under the change of measure -/

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Proposition 19.21 (i), with no completeness: if `Z` and `X` are continuous for
every `ω`, and `X` is a semi-martingale for `P`, then it is one for `Q`, with the same filtration.
-/
theorem isContinuousSemimartingale_of_isLocalDensity_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X) (hXc : ∀ ω, Continuous fun t ↦ X t ω) :
    IsContinuousSemimartingale 𝓕 Q X := by
  obtain ⟨hrc, hcomp⟩ := isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := 𝓕)
  have hPc : IsProbabilityMeasure P.completion := isProbabilityMeasure_completion _
  have hXad : Adapted 𝓕 X := by
    obtain ⟨_, _, h⟩ := hX
    exact h.adapted
  obtain ⟨M, A, hdec⟩ := isContinuousSemimartingale_completed hX
  have hM := hdec.isContinuousLocalMartingale
  have hZm : IsContinuousLocalMartingale (𝓕.completed P) P.completion Z := isContinuousLocalMartingale_completed
    ⟨isLocalMartingale_of_martingale (martingale_of_isLocalDensity hZ), .of_forall hZc⟩
  obtain ⟨C, hC, hCr⟩ := exists_isCovariation hcomp hZm hM
  -- the decomposition up to a time `T`, for the probability `Z_T · P`
  choose R hRp hRP hRQ hRZ using exists_isLocalDensity_completed_stoppedProcess hZ
  let NT : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun T ↦
    girsanovTransform M (stoppedProcess Z fun _ ↦ (T : WithTop ℝ≥0)) (stoppedProcess C fun _ ↦ (T : WithTop ℝ≥0))
  have hNT (T : ℝ≥0) : ∃ B : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition (𝓕.completed P) (R T) X (NT T) B := by
    have h := (isCovariation_stoppedProcess hcomp hZm hM hC (isStoppingTime_const (𝓕.completed P) T)).1
    have h' : IsCovariation (𝓕.completed P) P.completion M (stoppedProcess Z fun _ ↦ (T : WithTop ℝ≥0))
        (stoppedProcess C fun _ ↦ (T : WithTop ℝ≥0)) :=
      ⟨h.continuous, h.zero, h.hasLocallyFiniteVariation, by simpa only [mul_comm] using h.isLocalMartingale⟩
    exact ⟨_, isContinuousSemimartingaleDecomposition_of_isLocalDensity hcomp (hRZ T)
      (.of_forall fun ω ↦ continuous_stoppedProcess (hZc ω) _) hdec h'⟩
  choose B hB using hNT
  let Y : ℝ≥0 → Ω → ℝ := girsanovTransform M Z C
  have hYeq (T : ℝ≥0) (ω : Ω) (t : ℝ≥0) (ht : t ≤ T) : NT T t ω = Y t ω := by
    change M t ω - _ = M t ω - _
    rw [finiteVariationIntegral_stoppedProcess_eq _ _ (hCr ω).2.2 (hCr ω).1.isRightContinuous]
    simp only [stoppedProcess, untopA_min_coe, min_eq_left ht, finiteVariationIntegral]
    congr 1
    exact pathIntegral_congr _ fun s _ hs ↦ by rw [min_eq_left (hs.trans ht)]
  have hYad : Adapted (𝓕.completed P) Y := by
    intro t
    have h : NT t t = Y t := funext fun ω ↦ hYeq t ω t le_rfl
    rw [← h]
    exact ((hB t).isContinuousLocalMartingale.stronglyAdapted t).measurable
  -- a progressive version for `𝓕`
  obtain ⟨N, G, hN, hG, hGc, hNY⟩ := exists_progressive_version_of_adapted_completed hYad
  have hNR (T : ℝ≥0) : ∀ᵐ ω ∂R T, ω ∈ G T ∧ ∀ t ≤ T, N t ω = NT T t ω := by
    filter_upwards [(hRP T).ae_le hNY, (hB T).isContinuousLocalMartingale.continuous] with ω h1 h2
    obtain ⟨h3, h4⟩ := h1 T (h2.continuousOn.congr fun t ht ↦ (hYeq T ω t ht.2).symm)
    exact ⟨h3, fun t ht ↦ (h4 t ht).trans (hYeq T ω t ht).symm⟩
  have hRae (T : ℝ≥0) {E : Set Ω} (hE : MeasurableSet[𝓕 T] E) (h : ∀ᵐ ω ∂R T, ω ∈ E) : ∀ᵐ ω ∂Q, ω ∈ E := by
    have h1 : Q Eᶜ = 0 := (hRQ T _ hE.compl).symm.trans h
    exact h1
  have hNc : ∀ᵐ ω ∂Q, Continuous fun t ↦ N t ω := by
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦ hRae n (hG n) ((hNR n).mono fun ω h ↦ h.1)] with ω hω
    exact continuous_of_forall_nat_continuousOn fun n ↦ hGc _ ω (hω n)
  have hNl : IsLocalMartingale 𝓕 Q N :=
    Kallenberg.Internal.Semimartingales.isLocalMartingale_of_isLocalMartingale_stoppedProcess_nat hN.stronglyAdapted
      (hNc.mono fun ω h ↦ h.isRightContinuous) (fun τ hτ ↦ hN.stronglyAdapted_stoppedProcess hτ) fun n ↦
        isLocalMartingale_stoppedProcess_const_of_completed (hRP n) (hRQ n) hN (hB n).isContinuousLocalMartingale.toIsLocalMartingale
          ((hNR n).mono fun ω h ↦ h.2)
  -- the part of locally finite variation
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω - N t ω
  have hDad : Adapted 𝓕 D := fun t ↦ (hXad t).sub (hN.stronglyAdapted t).measurable
  have hDR (T : ℝ≥0) : ∀ᵐ ω ∂R T, ∀ t ≤ T, D t ω = B T t ω := by
    filter_upwards [hNR T, (hB T).indistinguishable] with ω h1 h2 t ht
    change X t ω - N t ω = _
    rw [h1.2 t ht, h2 t]
    ring
  choose E hE hEv using exists_measurableSet_eVariationOn_ne_top hDad
  have hDv : HasLocallyFiniteVariation Q D := by
    have h1 (n : ℕ) : ∀ᵐ ω ∂Q, ω ∈ E (n : ℝ≥0) := by
      refine hRae n (hE _) ?_
      filter_upwards [hNR n, hDR n, (hB n).hasLocallyFiniteVariation] with ω h1 h2 h3
      refine (hEv _ ω ((hXc ω).continuousOn.sub (hGc _ ω h1.1))).2 ?_
      rw [eVariationOn.congr fun t ht ↦ h2 t ht.2]
      exact eVariationOn_Icc_ne_top h3 _ _
    filter_upwards [hNc, ae_all_iff.2 h1] with ω h2 h3
    exact locallyBoundedVariationOn_of_forall_nat_ne_top fun n ↦ (hEv _ ω ((hXc ω).sub h2).continuousOn).1 (h3 n)
  have hD0 : ∀ᵐ ω ∂Q, D 0 ω = 0 := by
    refine hRae 0 (E := {ω | D 0 ω = 0}) (hDad 0 (measurableSet_singleton 0)) ?_
    filter_upwards [hDR 0, (hB 0).zero_variation] with ω h1 h2
    exact (h1 0 le_rfl).trans h2
  exact ⟨N, D, hXad, ⟨hNl, hNc⟩, hDad, hNc.mono fun ω h ↦ (hXc ω).sub h, hD0, hDv,
    .of_forall fun ω t ↦ (add_sub_cancel (N t ω) (X t ω)).symm⟩

set_option linter.style.haveILetI false in
omit [𝓕.IsRightContinuous] in
/-- Let `Q = Z_t · P` on `𝓕 t` for every `t`. For variables measurable for `𝓕 t`, with `t` fixed,
convergence in probability for `P` implies convergence in probability for `Q`. -/
theorem tendstoInMeasure_of_isLocalDensity (hZ : IsLocalDensity 𝓕 P Q Z) {t : ℝ≥0} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable[𝓕 t] (f n)) (hg : Measurable[𝓕 t] g) (h : TendstoInMeasure P f atTop g) : TendstoInMeasure Q f atTop g := by
  have hfm (n : ℕ) : Measurable (f n) := (hf n).mono (𝓕.le t) le_rfl
  rw [exists_seq_tendstoInMeasure_atTop_iff fun n ↦ (hfm n).aestronglyMeasurable] at h ⊢
  intro ns hns
  obtain ⟨ns', hns', hae⟩ := h ns hns
  have hset : MeasurableSet[𝓕 t] {ω | Tendsto (fun n ↦ f (ns (ns' n)) ω) atTop (𝓝 (g ω))} := by
    letI measurableSpaceFiltration : MeasurableSpace Ω := 𝓕 t
    exact measurableSet_tendsto_fun (fun n ↦ hf (ns (ns' n))) hg
  exact ⟨ns', hns', ae_of_ae_of_measurableSet hZ hset hae⟩

/-- [kallenberg2021], Proposition 19.21 (i), `[X, Y]_P = [X, Y]_Q`, with no completeness: `C` is a
version of `[X, Y]` for `P` and the filtration `𝓕`, and `Z`, `X`, `Y` and `C` are continuous for
every `ω`. -/
theorem isSemimartingaleCovariation_completed_iff_indistinguishable_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) {X Y C : ℝ≥0 → Ω → ℝ}
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hYc : ∀ ω, Continuous fun t ↦ Y t ω)
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) (hCc : ∀ ω, Continuous fun t ↦ C t ω) (C' : ℝ≥0 → Ω → ℝ) :
    IsSemimartingaleCovariation (𝓕.completed Q) Q.completion X Y C' ↔ Indistinguishable Q C' C := by
  have hCP := isSemimartingaleCovariation_completed hC
  obtain ⟨M, A, N, B, hXdec, hYdec, hCov⟩ := hC
  have hCad : StronglyAdapted 𝓕 C := stronglyAdapted_of_isCovariation hXdec.isContinuousLocalMartingale.stronglyAdapted
    hYdec.isContinuousLocalMartingale.stronglyAdapted hCov
  obtain ⟨hrcP, hcompP⟩ := isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := 𝓕)
  obtain ⟨hrcQ, hcompQ⟩ := isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)
  have hPc : IsProbabilityMeasure P.completion := isProbabilityMeasure_completion _
  have hQc : IsProbabilityMeasure Q.completion := isProbabilityMeasure_completion _
  have hXQ := isContinuousSemimartingale_completed
    (isContinuousSemimartingale_of_isLocalDensity_of_continuous hZ hZc ⟨M, A, hXdec⟩ hXc)
  have hYQ := isContinuousSemimartingale_completed
    (isContinuousSemimartingale_of_isLocalDensity_of_continuous hZ hZc ⟨N, B, hYdec⟩ hYc)
  obtain ⟨⟨C₁, hC₁⟩, huniq⟩ := exists_isSemimartingaleCovariation_and_unique hcompQ hXQ hYQ
  -- the same partition sums converge to `C t` for `P`, hence for `Q`, and to `C₁ t` for `Q`
  have hpoint (t : ℝ≥0) : C t =ᵐ[Q] C₁ t := by
    let F : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (2 ^ n),
      (X (dyadicPartition t n (k + 1)) ω - X (dyadicPartition t n k) ω) *
        (Y (dyadicPartition t n (k + 1)) ω - Y (dyadicPartition t n k) ω)
    have hFP : TendstoInMeasure P.completion F atTop (C t) :=
      tendstoInMeasure_sum_increments hcompP hCP (fun n ↦ dyadicPartition_zero t n)
        (fun n ↦ dyadicPartition_top t n) (fun n k _ ↦ dyadicPartition_mono t n (Nat.le_succ k)) (tendsto_dyadicPartition_mesh t)
    have hFQc : TendstoInMeasure Q.completion F atTop (C₁ t) :=
      tendstoInMeasure_sum_increments hcompQ hC₁ (fun n ↦ dyadicPartition_zero t n)
        (fun n ↦ dyadicPartition_top t n) (fun n k _ ↦ dyadicPartition_mono t n (Nat.le_succ k)) (tendsto_dyadicPartition_mesh t)
    have hle (n k : ℕ) (hk : k ≤ 2 ^ n) : dyadicPartition t n k ≤ t :=
      (dyadicPartition_mono t n hk).trans_eq (dyadicPartition_top t n)
    have hFm (n : ℕ) : Measurable[𝓕 t] (F n) := by
      refine Finset.measurable_fun_sum _ fun k hk ↦ ?_
      have hk' := Finset.mem_range.1 hk
      have hX' (j : ℕ) (hj : j ≤ 2 ^ n) := (hXdec.adapted (dyadicPartition t n j)).mono (𝓕.mono (hle n j hj)) le_rfl
      have hY' (j : ℕ) (hj : j ≤ 2 ^ n) := (hYdec.adapted (dyadicPartition t n j)).mono (𝓕.mono (hle n j hj)) le_rfl
      exact ((hX' _ hk').sub (hX' _ hk'.le)).mul ((hY' _ hk').sub (hY' _ hk'.le))
    have hFQ : TendstoInMeasure Q F atTop (C t) := tendstoInMeasure_of_isLocalDensity hZ hFm (hCad t).measurable hFP
    exact tendstoInMeasure_ae_unique hFQ hFQc
  have hC₁c : ∀ᵐ ω ∂Q, Continuous fun t ↦ C₁ t ω := by
    obtain ⟨_, _, _, _, _, _, h⟩ := hC₁
    exact h.continuous
  have hC₁C : Indistinguishable Q C₁ C := (indistinguishable_of_forall_ae_eq (.of_forall hCc) hC₁c hpoint).symm
  refine ⟨fun hC' ↦ (indistinguishable_completion_iff.1 (huniq C' C₁ hC' hC₁)).trans hC₁C, fun h ↦ ?_⟩
  exact isSemimartingaleCovariation_congr hcompQ hC₁ (Indistinguishable.refl Q.completion X) (Indistinguishable.refl Q.completion Y)
    (indistinguishable_completion_iff.2 (hC₁C.trans h.symm))

end Main

end Kallenberg.Internal.BrownianCalculus
