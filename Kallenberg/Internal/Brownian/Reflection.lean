/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.Definitions
public import Kallenberg.Brownian.IncrementDefinitions
import Kallenberg.Internal.Martingale.HittingTimes
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.Brownian.BrownianMotion
import Kallenberg.Internal.Brownian.Suprema
import Kallenberg.Internal.Brownian.FutureIncrements
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Auxiliary results ([kallenberg2021], 14.13, 14.14)

Results of Chapter 14 that proofs of Chapters 11 to 13 use.

* `exists_continuous_modification`: a Brownian motion is indistinguishable from a measurable process
  with continuous paths that starts from `0`.
* `isPreBrownianReal_reflectedProcess`: the reflected process has the finite-dimensional laws of
  `B`. This is proved first for optional times with countably many values, then by approximation.
* `isBrownianReal_reverse`: a Brownian motion that extends the time reversal of `B` on `[0, t]`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.Brownian

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Checks of the definitions -/

/-- Check of `maxProcess`: for a continuous path, `M t` is the largest value of the path on
`[0, t]`. -/
theorem isGreatest_maxProcess {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hX : Continuous fun t ↦ X t ω)
    (t : ℝ≥0) : IsGreatest ((fun s ↦ X s ω) '' Set.Iic t) (maxProcess X t ω) := by
  have hc : IsCompact (Set.Iic t) := by
    rw [← Set.Icc_bot]
    exact isCompact_Icc
  have h := (hc.image hX).isGreatest_sSup ⟨_, t, Set.self_mem_Iic, rfl⟩
  rwa [sSup_image'] at h

/-- Check of `reflectedProcess`: it is `X t` for `t ≤ τ`, and `2 X_τ - X t` after the time `τ`. -/
theorem reflectedProcess_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    ((t : WithTop ℝ≥0) ≤ τ ω → reflectedProcess X τ t ω = X t ω) ∧
      ∀ s : ℝ≥0, τ ω = s → s ≤ t → reflectedProcess X τ t ω = 2 * X s ω - X t ω := by
  refine ⟨fun h ↦ ?_, fun s hs hst ↦ ?_⟩
  · rw [reflectedProcess, stoppedProcess_eq_of_le h, sub_self, sub_zero]
  · have h : τ ω ≤ t := hs ▸ WithTop.coe_le_coe.2 hst
    have e : (s : WithTop ℝ≥0).untopA = s := rfl
    rw [reflectedProcess, stoppedProcess_eq_of_ge h, hs, e]
    ring

/-! ### Paths and laws on the path space -/

/-- A Brownian motion is indistinguishable from a measurable process with continuous paths that
starts from `0`. -/
theorem exists_continuous_modification [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧
      (∀ ω, Y 0 ω = 0) ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = B t ω := by
  obtain ⟨Z, hZm, hZB, hZ⟩ := exists_holder_version hB.toIsPreBrownianReal 0
  have hZc (ω : Ω) : Continuous fun t ↦ Z t ω := by
    refine continuous_of_forall_holderOnWith (p := 1 / 8) (by positivity)
      (hZ ω (1 / 8) (by positivity) ?_)
    push_cast
    norm_num
  refine ⟨fun t ω ↦ Z t ω - Z 0 ω, fun t ↦ (hZm t).sub (hZm 0), fun ω ↦ (hZc ω).sub continuous_const,
    fun ω ↦ sub_self _, ?_⟩
  filter_upwards [ae_all_iff.2 fun k ↦ hZB (TopologicalSpace.denseSeq ℝ≥0 k), hB.cont,
    hB.eval_zero_ae_eq_zero, hZB 0] with ω h1 h2 h3 h4 t
  have h5 : (fun t ↦ Z t ω) = fun t ↦ B t ω :=
    Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) (hZc ω) h2 (Set.forall_mem_range.2 h1)
  rw [h4, h3, sub_zero]
  exact congrFun h5 t

/-- Two pre-Brownian motions have the same law on the path space. -/
theorem map_path_eq_of_isPreBrownianReal {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ} (hX : IsPreBrownianReal X P) (hY : IsPreBrownianReal Y P')
    (hXm : AEMeasurable (fun ω t ↦ X t ω) P) (hYm : AEMeasurable (fun ω t ↦ Y t ω) P') :
    P.map (fun ω t ↦ X t ω) = P'.map fun ω t ↦ Y t ω := by
  refine IsProjectiveLimit.unique (P := BrownianReal.projectiveFamily) (fun I ↦ ?_) fun I ↦ ?_
  · rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable hXm]
    exact (hX.hasLaw I).map_eq
  · rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable hYm]
    exact (hY.hasLaw I).map_eq

/-- The process reflected at a random time is almost everywhere equal to a measurable map into the
path space. -/
theorem aemeasurable_reflectedProcess [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ) :
    AEMeasurable (fun ω (t : ℝ≥0) ↦ reflectedProcess B τ t ω) P := by
  obtain ⟨Y, hYm, hYc, -, hYB⟩ := exists_continuous_modification hB
  have hYu : Measurable (Function.uncurry Y) := measurable_uncurry_of_continuous_of_measurable hYc hYm
  refine ⟨fun ω t ↦ reflectedProcess Y τ t ω, measurable_pi_iff.2 fun t ↦ ?_, ?_⟩
  · have h : Measurable fun ω ↦ stoppedProcess Y τ t ω :=
      hYu.comp ((measurable_const.min hτ).untopA.prodMk measurable_id)
    exact h.sub ((hYm t).sub h)
  · filter_upwards [hYB] with ω hω
    funext t
    simp only [reflectedProcess, stoppedProcess, hω]

/-! ### 14.14: the reflection principle -/

section Reflection

variable [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}

/-- A process and the indicator of an event form a measurable map. -/
private theorem measurable_path_prodMk_indicator {Ω : Type*} {𝓖 : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) {H : Set Ω} (hH : MeasurableSet H) :
    Measurable fun ω ↦ ((fun t ↦ X t ω), H.indicator (1 : Ω → ℝ) ω) :=
  (measurable_pi_iff.2 hX).prodMk (measurable_one.indicator hH)

/-- [kallenberg2021], Lemma 14.14, for a fixed time `r`, on an event `H` of `𝓕 r`: the path up to
`r` and the event `H` are independent of the later increments, whose law is symmetric. -/
private theorem measure_inter_reflectedProcess_const (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) (r : ℝ≥0) {H : Set Ω} (hH : MeasurableSet[𝓕 r] H)
    {G : Set (ℝ≥0 → ℝ)} (hG : MeasurableSet G) :
    P (H ∩ (fun ω (t : ℝ≥0) ↦ reflectedProcess B (fun _ ↦ (r : WithTop ℝ≥0)) t ω) ⁻¹' G) =
      P (H ∩ (fun ω t ↦ B t ω) ⁻¹' G) := by
  classical
  have hBm (t : ℝ≥0) : Measurable (B t) := (hB𝓕.adapted t).mono (𝓕.le t) le_rfl
  let V : Ω → (ℝ≥0 → ℝ) × ℝ := fun ω ↦ (fun t ↦ B (min t r) ω, H.indicator 1 ω)
  let Δ : Ω → ℝ≥0 → ℝ := fun ω t ↦ B (r + t) ω - B r ω
  have hV : Measurable[𝓕 r] V :=
    measurable_path_prodMk_indicator
      (fun t ↦ (hB𝓕.adapted (min t r)).mono (𝓕.mono (min_le_right t r)) le_rfl) hH
  have hVm : Measurable V := hV.mono (𝓕.le r) le_rfl
  have hΔ : Measurable Δ := measurable_pi_iff.2 fun t ↦ (hBm _).sub (hBm _)
  have hn : Measurable fun (y : ℝ≥0 → ℝ) ↦ -y := measurable_pi_iff.2 fun t ↦ (measurable_pi_apply t).neg
  have hnΔ : Measurable fun ω ↦ -Δ ω := hn.comp hΔ
  have hind : IndepFun V Δ P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (hB𝓕.indep r).symm hV.comap_le)
  have hind' : IndepFun V (fun ω ↦ -Δ ω) P := hind.comp measurable_id hn
  have hlaw : P.map (fun ω ↦ -Δ ω) = P.map Δ :=
    map_path_eq_of_isPreBrownianReal (hB.shift r).neg.toIsPreBrownianReal (hB.shift r).toIsPreBrownianReal
      hnΔ.aemeasurable hΔ.aemeasurable
  have hjoint : P.map (fun ω ↦ (V ω, -Δ ω)) = P.map fun ω ↦ (V ω, Δ ω) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hVm.aemeasurable hnΔ.aemeasurable).1 hind',
      (indepFun_iff_map_prod_eq_prod_map_map hVm.aemeasurable hΔ.aemeasurable).1 hind]
    exact congrArg _ hlaw
  let Φ : ((ℝ≥0 → ℝ) × ℝ) × (ℝ≥0 → ℝ) → ℝ≥0 → ℝ := fun p t ↦ p.1.1 t + p.2 (t - r)
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun t ↦
    ((measurable_pi_apply t).comp (measurable_fst.comp measurable_fst)).add
      ((measurable_pi_apply (t - r)).comp measurable_snd)
  have hS : MeasurableSet ((fun p : ((ℝ≥0 → ℝ) × ℝ) × (ℝ≥0 → ℝ) ↦ p.1.2) ⁻¹' {1} ∩ Φ ⁻¹' G) :=
    ((measurable_snd.comp measurable_fst) (measurableSet_singleton 1)).inter (hΦ hG)
  have hHi (ω : Ω) : H.indicator (1 : Ω → ℝ) ω = 1 ↔ ω ∈ H := by
    by_cases h : ω ∈ H <;> simp [h]
  have e1 (ω : Ω) : Φ (V ω, Δ ω) = fun t ↦ B t ω := by
    funext t
    change B (min t r) ω + (B (r + (t - r)) ω - B r ω) = B t ω
    rcases le_total t r with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero, sub_self, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h, add_sub_cancel]
  have e2 (ω : Ω) : Φ (V ω, -Δ ω) =
      fun t ↦ reflectedProcess B (fun _ ↦ (r : WithTop ℝ≥0)) t ω := by
    funext t
    change B (min t r) ω + -(B (r + (t - r)) ω - B r ω) = _
    rcases le_total t r with h | h
    · rw [(reflectedProcess_eq B _ t ω).1 (WithTop.coe_le_coe.2 h), min_eq_left h, tsub_eq_zero_of_le h,
        add_zero, sub_self, neg_zero, add_zero]
    · rw [(reflectedProcess_eq B _ t ω).2 r rfl h, min_eq_right h, add_tsub_cancel_of_le h]
      ring
  have h1 := congrArg (fun ν ↦ ν ((fun p : ((ℝ≥0 → ℝ) × ℝ) × (ℝ≥0 → ℝ) ↦ p.1.2) ⁻¹' {1} ∩ Φ ⁻¹' G))
    hjoint
  simp only [Measure.map_apply (hVm.prodMk hΔ) hS,
    Measure.map_apply (hVm.prodMk hnΔ) hS] at h1
  convert h1 using 2
  · ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, e2]
    exact and_congr_left fun _ ↦ (hHi ω).symm
  · ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, e1]
    exact and_congr_left fun _ ↦ (hHi ω).symm

/-- [kallenberg2021], Lemma 14.14, for an optional time with countably many values. -/
private theorem map_reflectedProcess_of_countable_range (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    (hcount : (Set.range ρ).Countable) :
    P.map (fun ω (t : ℝ≥0) ↦ reflectedProcess B ρ t ω) = P.map fun ω t ↦ B t ω := by
  have hBm (t : ℝ≥0) : Measurable (B t) := (hB𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hBp : Measurable fun ω t ↦ B t ω := measurable_pi_iff.2 hBm
  have hρm (c : WithTop ℝ≥0) : MeasurableSet (ρ ⁻¹' {c}) := hρ.measurable' (measurableSet_singleton c)
  have hcm (c : WithTop ℝ≥0) : Measurable fun ω (t : ℝ≥0) ↦ reflectedProcess B (fun _ ↦ c) t ω :=
    measurable_pi_iff.2 fun t ↦ (hBm _).sub ((hBm _).sub (hBm _))
  have hpart (E : Set Ω) : E = ⋃ c ∈ Set.range ρ, ρ ⁻¹' {c} ∩ E := by
    ext ω
    simp
  have hpiece (c : WithTop ℝ≥0) (G : Set (ℝ≥0 → ℝ)) :
      ρ ⁻¹' {c} ∩ (fun ω (t : ℝ≥0) ↦ reflectedProcess B ρ t ω) ⁻¹' G =
        ρ ⁻¹' {c} ∩ (fun ω (t : ℝ≥0) ↦ reflectedProcess B (fun _ ↦ c) t ω) ⁻¹' G := by
    ext ω
    refine and_congr_right fun h ↦ ?_
    have h' : ρ ω = c := h
    simp only [Set.mem_preimage, reflectedProcess, stoppedProcess, h']
  have hdisj (E : Set Ω) : (Set.range ρ).PairwiseDisjoint fun c ↦ ρ ⁻¹' {c} ∩ E := by
    intro c _ c' _ hcc'
    exact Set.disjoint_left.2 fun ω h1 h2 ↦ hcc' ((h1.1 : ρ ω = c).symm.trans h2.1)
  have hRm : Measurable fun ω (t : ℝ≥0) ↦ reflectedProcess B ρ t ω := fun G hG ↦ by
    rw [hpart (_ ⁻¹' G)]
    refine MeasurableSet.biUnion hcount fun c _ ↦ ?_
    rw [hpiece]
    exact (hρm c).inter (hcm c hG)
  refine Measure.ext fun G hG ↦ ?_
  rw [Measure.map_apply hRm hG, Measure.map_apply hBp hG, hpart (_ ⁻¹' G),
    hpart ((fun ω t ↦ B t ω) ⁻¹' G),
    measure_biUnion hcount (hdisj _) fun c _ ↦ (hρm c).inter (hRm hG),
    measure_biUnion hcount (hdisj _) fun c _ ↦ (hρm c).inter (hBp hG)]
  refine tsum_congr fun c ↦ ?_
  rw [hpiece]
  obtain ⟨c, hc⟩ := c
  induction c with
  | top =>
    have h (t : ℝ≥0) (ω : Ω) : reflectedProcess B (fun _ ↦ ⊤) t ω = B t ω :=
      (reflectedProcess_eq B (fun _ ↦ ⊤) t ω).1 le_top
    simp only [h]
  | coe r =>
    exact measure_inter_reflectedProcess_const hB hB𝓕 r
      (hρ.measurableSet_eq_of_countable_range hcount r) hG

/-- [kallenberg2021], Lemma 14.14, for the finite-dimensional laws: the process reflected at an
`𝓕⁺`-optional time is pre-Brownian. -/
theorem isPreBrownianReal_reflectedProcess (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) :
    IsPreBrownianReal (reflectedProcess B τ) P := by
  have hBm (t : ℝ≥0) : Measurable (B t) := (hB𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hBp : Measurable fun ω t ↦ B t ω := measurable_pi_iff.2 hBm
  have hτm : Measurable τ := (Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1 hτ).measurable'
  obtain ⟨σ, hσ, hcount, hlim⟩ := Kallenberg.Internal.Martingale.exists_isStoppingTime_antitone hτ
  refine ⟨fun I ↦ ?_⟩
  have hI : Measurable (I.restrict (π := fun _ ↦ ℝ)) := Finset.measurable_restrict I
  have hR := aemeasurable_reflectedProcess hB hτm
  have hRn (n : ℕ) := aemeasurable_reflectedProcess hB (hσ n).measurable'
  have hRI : AEMeasurable (fun ω ↦ I.restrict fun t ↦ reflectedProcess B τ t ω) P :=
    hI.comp_aemeasurable hR
  refine ⟨hRI, ?_⟩
  rw [← (hB.hasLaw I).map_eq]
  have hBI : Measurable fun ω ↦ I.restrict (B · ω) := hI.comp hBp
  have := (Measure.isProbabilityMeasure_map_iff hRI).2 ‹IsProbabilityMeasure P›
  have := (Measure.isProbabilityMeasure_map_iff hBI.aemeasurable).2 ‹IsProbabilityMeasure P›
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hf : Measurable f := f.continuous.measurable
  rw [integral_map hRI hf.aestronglyMeasurable, integral_map hBI.aemeasurable hf.aestronglyMeasurable]
  have hconst (n : ℕ) : ∫ ω, f (I.restrict fun t ↦ reflectedProcess B (σ n) t ω) ∂P =
      ∫ ω, f (I.restrict (B · ω)) ∂P := by
    have h1 := integral_map (f := fun y ↦ f (I.restrict y)) (hRn n)
      (hf.comp hI).aestronglyMeasurable
    have h2 := integral_map (μ := P) (f := fun y ↦ f (I.restrict y)) hBp.aemeasurable
      (hf.comp hI).aestronglyMeasurable
    rw [← h1, map_reflectedProcess_of_countable_range hB hB𝓕 (hσ n) (hcount n), h2]
  have hconv : Tendsto (fun n ↦ ∫ ω, f (I.restrict fun t ↦ reflectedProcess B (σ n) t ω) ∂P) atTop
      (𝓝 (∫ ω, f (I.restrict fun t ↦ reflectedProcess B τ t ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ ((hf.comp hI).comp_aemeasurable (hRn n)).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _) ?_
    filter_upwards [hB.cont] with ω hω
    refine (f.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun t ↦ ?_)
    have h1 : Tendsto (fun n ↦ stoppedProcess B (σ n) t ω) atTop (𝓝 (stoppedProcess B τ t ω)) := by
      have h2 : min ((t : ℝ≥0) : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
      exact (hω.tendsto _).comp ((WithTop.tendsto_untopA h2).comp
        (tendsto_const_nhds.min (hlim ω).2))
    exact h1.sub (tendsto_const_nhds.sub h1)
  simp only [hconst] at hconv
  exact (tendsto_nhds_unique tendsto_const_nhds hconv).symm

/-- [kallenberg2021], Lemma 14.14 (reflection principle): let `B` be an `𝓕`-Brownian motion and `τ`
an `𝓕⁺`-optional time, possibly infinite. Then the process reflected at `τ`,
`B_{t ∧ τ} - (B t - B_{t ∧ τ})`, has the law of `B` on the path space. The optional times of `𝓕`,
and those of the filtration induced by `B`, are covered. -/
theorem identDistrib_reflectedProcess {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ reflectedProcess B τ t ω) P P := by
  have hBp : AEMeasurable (fun ω (t : ℝ≥0) ↦ B t ω) P :=
    (measurable_pi_iff.2 fun t ↦ (hB𝓕.adapted t).mono (𝓕.le t) le_rfl).aemeasurable
  have hR := aemeasurable_reflectedProcess hB
    (Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1 hτ).measurable'
  exact ⟨hBp, hR, map_path_eq_of_isPreBrownianReal hB.toIsPreBrownianReal
    (isPreBrownianReal_reflectedProcess hB hB𝓕 hτ) hBp hR⟩

end Reflection

/-! ### 14.13: the maximum process -/

section Maximum

variable [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- For a continuous path that starts from `0` and `x > 0`, the hitting time of `x` is at most `t`
iff the maximum over `[0, t]` is at least `x`, and the path is at `x` at that time. -/
private theorem hittingPos_singleton_spec {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : Continuous fun t ↦ X t ω) (h0 : X 0 ω = 0) {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    (x ≤ maxProcess X t ω → ∃ s ≤ t, hittingPos X {x} ω = s ∧ X s ω = x) ∧
      (maxProcess X t ω < x → (t : WithTop ℝ≥0) ≤ hittingPos X {x} ω) := by
  obtain ⟨⟨s, hst, hs⟩, hmax⟩ := isGreatest_maxProcess hX t
  constructor
  · intro h
    have hs' : x ≤ X s ω := h.trans_eq hs.symm
    obtain ⟨u, hu, hux⟩ : ∃ u ∈ Set.Icc 0 s, X u ω = x :=
      intermediate_value_Icc zero_le hX.continuousOn ⟨h0.trans_le hx.le, hs'⟩
    let S : Set ℝ≥0 := {v | X v ω = x}
    have hS : IsClosed S := isClosed_eq hX continuous_const
    have hmem : sInf S ∈ S := hS.csInf_mem ⟨u, hux⟩ (OrderBot.bddBelow S)
    have hpos {v : ℝ≥0} (hv : X v ω = x) : 0 < v := by
      refine pos_of_ne_zero fun h ↦ hx.ne' ?_
      rw [← hv, h, h0]
    refine ⟨sInf S, (csInf_le (OrderBot.bddBelow S) hux).trans (hu.2.trans hst), ?_, hmem⟩
    refine le_antisymm (sInf_le ⟨_, ⟨hpos hmem, hmem⟩, rfl⟩) (le_sInf ?_)
    rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
    exact WithTop.coe_le_coe.2 (csInf_le (OrderBot.bddBelow S) hv)
  · intro h
    refine le_sInf ?_
    rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
    refine WithTop.coe_le_coe.2 (le_of_not_ge fun hvt ↦ h.not_ge ?_)
    exact (hv : X v ω = x).symm.trans_le (hmax ⟨v, hvt, rfl⟩)

/-- The maximum over `[0, t]` of a measurable process with continuous paths is measurable. -/
private theorem measurable_maxProcess {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (t : ℝ≥0) : Measurable (maxProcess X t) := by
  have h : maxProcess X t = fun ω ↦ supOn 0 t fun s ↦ X s ω := by
    funext ω
    obtain ⟨⟨s, hst, hs⟩, hmax⟩ := isGreatest_maxProcess (hXc ω) t
    rw [← hs]
    refine (supOn_eq_of_isMaxOn (hXc ω) ⟨zero_le, by simpa using hst⟩ fun u hu ↦ ?_).symm
    exact (hmax ⟨u, by simpa using hu.2, rfl⟩).trans_eq hs.symm
  rw [h]
  exact (measurable_supOn 0 t).comp (measurable_pi_iff.2 hXm)

/-- [kallenberg2021], Proposition 14.13, for the variables `M t` and `|B t|`, by reflection at the
hitting time of each level `x > 0`. The paths are continuous and start from `0`, without exception.
-/
private theorem map_maxProcess_eq (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (h0 : ∀ ω, B 0 ω = 0) (t : ℝ≥0) :
    P.map (maxProcess B t) = P.map fun ω ↦ |B t ω| := by
  have hM := measurable_maxProcess hBm hBc t
  have hA : Measurable fun ω ↦ |B t ω| := continuous_abs.measurable.comp (hBm t)
  have := (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).2 ‹IsProbabilityMeasure P›
  refine Measure.ext_of_Ici _ _ fun x ↦ ?_
  rw [Measure.map_apply hM measurableSet_Ici, Measure.map_apply hA measurableSet_Ici]
  rcases le_or_gt x 0 with hx | hx
  · congr 1
    ext ω
    have h1 : B 0 ω ≤ maxProcess B t ω :=
      (isGreatest_maxProcess (hBc ω) t).2 ⟨0, Set.mem_Iic.2 zero_le, rfl⟩
    exact iff_of_true (hx.trans ((h0 ω).symm.trans_le h1)) (hx.trans (abs_nonneg _))
  have hB𝓕 := hasIndepFutureIncrements_induced_real hBm hB
  have hτ := Kallenberg.Internal.Martingale.isWeaklyOptional_hittingPos_of_isClosed hB𝓕.adapted hBc
    (isClosed_singleton (x := x))
  have hle (ω : Ω) : B t ω ≤ maxProcess B t ω :=
    (isGreatest_maxProcess (hBc ω) t).2 ⟨t, Set.self_mem_Iic, rfl⟩
  have hR : P (reflectedProcess B (hittingPos B {x}) t ⁻¹' Set.Ici x) = P (B t ⁻¹' Set.Ici x) :=
    (((isPreBrownianReal_reflectedProcess hB hB𝓕 hτ).hasLaw_eval t).identDistrib
      (hB.hasLaw_eval t)).measure_mem_eq measurableSet_Ici
  have hneg : P (B t ⁻¹' Set.Iic (-x)) = P (B t ⁻¹' Set.Ici x) := by
    have h1 := ((hB.neg.hasLaw_eval t).identDistrib (hB.hasLaw_eval t)).measure_mem_eq
      (measurableSet_Ici (a := x))
    rw [← h1]
    congr 1
    ext ω
    exact le_neg
  have hnull : P (B t ⁻¹' {x}) = 0 := by
    rcases eq_or_ne t 0 with rfl | ht
    · have h1 : B 0 ⁻¹' {x} = ∅ := by
        ext ω
        simp [h0 ω, hx.ne]
      rw [h1, measure_empty]
    · have := nullSingletonClass_gaussianReal (μ := 0) ht
      rw [← Measure.map_apply (hBm t) (measurableSet_singleton x), (hB.hasLaw_eval t).map_eq]
      exact measure_singleton x
  have hIoi : P (B t ⁻¹' Set.Ioi x) = P (B t ⁻¹' Set.Ici x) := by
    refine le_antisymm (measure_mono fun ω h ↦ le_of_lt h) ?_
    have h1 : B t ⁻¹' Set.Ici x ⊆ B t ⁻¹' Set.Ioi x ∪ B t ⁻¹' {x} := fun ω h ↦
      (lt_or_eq_of_le (h : x ≤ B t ω)).imp id fun h ↦ h.symm
    refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
    rw [hnull, add_zero]
  have e1 : maxProcess B t ⁻¹' Set.Ici x =
      B t ⁻¹' Set.Ioi x ∪ reflectedProcess B (hittingPos B {x}) t ⁻¹' Set.Ici x := by
    ext ω
    obtain ⟨h1, h2⟩ := hittingPos_singleton_spec (hBc ω) (h0 ω) hx t
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_union, Set.mem_Ioi]
    constructor
    · intro h
      obtain ⟨s, hst, hs, hsx⟩ := h1 h
      rw [(reflectedProcess_eq B _ t ω).2 s hs hst, hsx]
      rcases lt_or_ge x (B t ω) with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact h.le.trans (hle ω)
      · by_contra h3
        rw [(reflectedProcess_eq B _ t ω).1 (h2 (not_le.1 h3))] at h
        exact h3 (h.trans (hle ω))
  have e2 : Disjoint (B t ⁻¹' Set.Ioi x)
      (reflectedProcess B (hittingPos B {x}) t ⁻¹' Set.Ici x) := by
    refine Set.disjoint_left.2 fun ω h h' ↦ ?_
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Ioi] at h h'
    obtain ⟨s, hst, hs, hsx⟩ := (hittingPos_singleton_spec (hBc ω) (h0 ω) hx t).1 (h.le.trans (hle ω))
    rw [(reflectedProcess_eq B _ t ω).2 s hs hst, hsx] at h'
    linarith
  have e3 : (fun ω ↦ |B t ω|) ⁻¹' Set.Ici x = B t ⁻¹' Set.Ici x ∪ B t ⁻¹' Set.Iic (-x) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_union, Set.mem_Iic, le_abs, le_neg]
  have e4 : Disjoint (B t ⁻¹' Set.Ici x) (B t ⁻¹' Set.Iic (-x)) := by
    refine Set.disjoint_left.2 fun ω h h' ↦ ?_
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic] at h h'
    linarith
  rw [e1, measure_union' e2 (hBm t measurableSet_Ioi), e3,
    measure_union' e4 (hBm t measurableSet_Ici), hR, hneg, hIoi]

/-- For a Brownian motion `B` and a fixed `t`, a Brownian motion equal to `B (t - s) - B t` for
`s ≤ t`, and to `B 0 + B s - 2 B t` for `s ≥ t`. -/
theorem isBrownianReal_reverse (hB : IsBrownianReal B P) (t : ℝ≥0) :
    IsBrownianReal (fun s ω ↦ B (t - s) ω + B (max s t) ω - 2 * B t ω) P := by
  classical
  have hL (s : ℝ≥0) : MemLp (B s) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  refine ⟨IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun s ↦ ?_) fun s u hsu ↦ ?_, ?_⟩
  · refine hB.isGaussianProcess.of_isGaussianProcess fun s ↦ ⟨{t - s, max s t, t},
      { toFun x := x ⟨t - s, by simp⟩ + x ⟨max s t, by simp⟩ - 2 * x ⟨t, by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, fun ω ↦ by simp⟩
  · have h1 := hB.integrable_eval
    have h2 : Integrable (fun ω ↦ B (t - s) ω + B (max s t) ω) P := (h1 _).add (h1 _)
    rw [integral_sub h2 ((h1 _).const_mul 2), integral_add (h1 _) (h1 _),
      integral_const_mul, hB.integral_eval, hB.integral_eval, hB.integral_eval]
    simp
  · have h2 : MemLp (fun ω ↦ 2 * B t ω) 2 P := (hL t).const_mul 2
    have h3 (v : ℝ≥0) : MemLp (fun ω ↦ B (t - v) ω + B (max v t) ω) 2 P := (hL _).add (hL _)
    have h4 : MemLp (fun ω ↦ B (t - u) ω + B (max u t) ω - 2 * B t ω) 2 P := (h3 u).sub h2
    have hl {X Y Z : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
        cov[fun ω ↦ X ω + Y ω, Z; P] = cov[X, Z; P] + cov[Y, Z; P] := covariance_add_left hX hY hZ
    have hr {X Y Z : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
        cov[X, fun ω ↦ Y ω + Z ω; P] = cov[X, Y; P] + cov[X, Z; P] := covariance_add_right hX hY hZ
    rw [covariance_fun_sub_left (h3 s) h2 h4, covariance_fun_sub_right (h3 s) (h3 u) h2,
      covariance_fun_sub_right h2 (h3 u) h2, hl (hL _) (hL _) (h3 u),
      hr (hL (t - s)) (hL _) (hL _), hr (hL (max s t)) (hL _) (hL _), hl (hL _) (hL _) h2,
      hr h2 (hL _) (hL _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval]
    rcases le_total u t with h | h
    · have hs := hsu.trans h
      rw [max_eq_right h, max_eq_right hs, min_eq_right (tsub_le_tsub_left hsu t),
        min_eq_left (tsub_le_self : t - s ≤ t), min_eq_right (tsub_le_self : t - u ≤ t), min_self,
        NNReal.coe_sub h, NNReal.coe_sub hs]
      ring
    · rw [max_eq_left h, tsub_eq_zero_of_le h]
      rcases le_total s t with hs | hs
      · rw [max_eq_right hs, min_eq_left h, min_eq_left (tsub_le_self : t - s ≤ t),
          min_eq_left (tsub_le_self.trans h : t - s ≤ u), min_self, NNReal.coe_sub hs]
        simp
        ring
      · rw [max_eq_left hs, tsub_eq_zero_of_le hs, min_eq_left hsu, min_eq_right hs, min_eq_left h,
          min_self]
        simp
        ring
  · filter_upwards [hB.cont] with ω hω
    have h1 : Continuous fun s : ℝ≥0 ↦ t - s := by fun_prop
    exact ((hω.comp h1).add (hω.comp (continuous_id.max continuous_const))).sub continuous_const

/-- [kallenberg2021], Proposition 14.13 (Bachelier): for a Brownian motion `B` with maximum process
`M t = sup_{s ≤ t} B s`, and for each fixed `t ≥ 0`, the variables `M t`, `M t - B t` and `|B t|`
have the same law. -/
theorem identDistrib_maxProcess (hB : IsBrownianReal B P) (t : ℝ≥0) :
    IdentDistrib (maxProcess B t) (fun ω ↦ maxProcess B t ω - B t ω) P P ∧
      IdentDistrib (fun ω ↦ maxProcess B t ω - B t ω) (fun ω ↦ |B t ω|) P P := by
  obtain ⟨Y, hYm, hYc, hY0, hYB⟩ := exists_continuous_modification hB
  have hY : IsBrownianReal Y P :=
    ⟨hB.toIsPreBrownianReal.congr fun s ↦ hYB.mono fun ω h ↦ (h s).symm, ae_of_all _ hYc⟩
  have hMm := measurable_maxProcess hYm hYc t
  -- the maximum of the reversed path
  let C : ℝ≥0 → Ω → ℝ := fun s ω ↦ Y (t - s) ω + Y (max s t) ω - 2 * Y t ω
  have hCm (s : ℝ≥0) : Measurable (C s) := ((hYm _).add (hYm _)).sub ((hYm t).const_mul 2)
  have hCc (ω : Ω) : Continuous fun s ↦ C s ω := by
    have h1 : Continuous fun s : ℝ≥0 ↦ t - s := by fun_prop
    exact (((hYc ω).comp h1).add ((hYc ω).comp (continuous_id.max continuous_const))).sub
      continuous_const
  have hC0 (ω : Ω) : C 0 ω = 0 := by
    simp only [C, tsub_zero, max_eq_right (zero_le : 0 ≤ t)]
    ring
  have hCt (ω : Ω) {s : ℝ≥0} (hs : s ≤ t) : C s ω = Y (t - s) ω - Y t ω := by
    simp only [C, max_eq_right hs]
    ring
  have hMC : maxProcess C t = fun ω ↦ maxProcess Y t ω - Y t ω := by
    funext ω
    refine (isGreatest_maxProcess (hCc ω) t).unique ?_
    obtain ⟨⟨s, hst, hs⟩, hmax⟩ := isGreatest_maxProcess (hYc ω) t
    refine ⟨⟨t - s, Set.mem_Iic.2 tsub_le_self, ?_⟩, ?_⟩
    · change C (t - s) ω = _
      rw [hCt ω tsub_le_self, tsub_tsub_cancel_of_le (Set.mem_Iic.1 hst), ← hs]
    · rintro _ ⟨u, hu, rfl⟩
      change C u ω ≤ _
      rw [hCt ω hu]
      exact sub_le_sub_right (hmax ⟨t - u, Set.mem_Iic.2 tsub_le_self, rfl⟩) _
  have hCabs : (fun ω ↦ |C t ω|) = fun ω ↦ |Y t ω| := by
    funext ω
    rw [hCt ω le_rfl, tsub_self, hY0, zero_sub, abs_neg]
  have h1 := map_maxProcess_eq hY hYm hYc hY0 t
  have h2 := map_maxProcess_eq (isBrownianReal_reverse hY t) hCm hCc hC0 t
  rw [hMC, hCabs] at h2
  have hDm : Measurable fun ω ↦ maxProcess Y t ω - Y t ω := hMm.sub (hYm t)
  have hAm : Measurable fun ω ↦ |Y t ω| := continuous_abs.measurable.comp (hYm t)
  have i1 : IdentDistrib (maxProcess Y t) (maxProcess B t) P P :=
    .of_ae_eq hMm.aemeasurable (hYB.mono fun ω h ↦ by simp only [maxProcess, h])
  have i2 : IdentDistrib (fun ω ↦ maxProcess Y t ω - Y t ω) (fun ω ↦ maxProcess B t ω - B t ω) P P :=
    .of_ae_eq hDm.aemeasurable (hYB.mono fun ω h ↦ by simp only [maxProcess, h])
  have i3 : IdentDistrib (fun ω ↦ |Y t ω|) (fun ω ↦ |B t ω|) P P :=
    .of_ae_eq hAm.aemeasurable (hYB.mono fun ω h ↦ by simp only [h])
  have j1 : IdentDistrib (maxProcess Y t) (fun ω ↦ maxProcess Y t ω - Y t ω) P P :=
    ⟨hMm.aemeasurable, hDm.aemeasurable, h1.trans h2.symm⟩
  have j2 : IdentDistrib (fun ω ↦ maxProcess Y t ω - Y t ω) (fun ω ↦ |Y t ω|) P P :=
    ⟨hDm.aemeasurable, hAm.aemeasurable, h2⟩
  exact ⟨(i1.symm.trans j1).trans i2, (i2.symm.trans j2).trans i3⟩

end Maximum

end Kallenberg.Internal.Brownian
