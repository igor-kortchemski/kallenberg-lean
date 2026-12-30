/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.Brownian.BrownianMotion
import Kallenberg.Internal.Brownian.Reflection
import Kallenberg.Internal.Brownian.StrongMarkov
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Auxiliary results ([kallenberg2021], 14.14 in several dimensions)

Lemmas for the proofs of the statements of `Kallenberg.Markov.Supplements`.

* `reflectedProcess_coord`: the coordinates of the reflected process in `ℝᵈ`.
* `identDistrib_reflected_vec`: the reflection principle in `ℝᵈ`. It is proved at a fixed time, then
  for optional times with countably many values, then by approximation. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.Supplements

/-- Check of the formula used in `identDistrib_reflected_vec`: the coordinates of the reflected
process in `ℝᵈ` are the reflections, by `reflectedProcess`, of the coordinates of the process. -/
theorem reflectedProcess_coord {Ω : Type*} {d : ℕ} (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) (i : Fin d) :
    reflectedProcess (fun s ω ↦ B s ω i) τ t ω =
      (stoppedProcess B τ t ω - (B t ω - stoppedProcess B τ t ω)) i := rfl

section Reflection

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {𝓕 : Filtration ℝ≥0 m}

/-- The path in `ℝᵈ` whose increments after the time `τ` have changed sign. -/
private noncomputable def reflectedPath {Ω : Type*} (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) (t : ℝ≥0) : EuclideanSpace ℝ (Fin d) :=
  stoppedProcess B τ t ω - (B t ω - stoppedProcess B τ t ω)

/-- The reflected path is almost everywhere equal to a measurable map into the path space. -/
private theorem aemeasurable_reflectedPath (hB : IsBrownianVec B P) {τ : Ω → WithTop ℝ≥0}
    (hτ : Measurable τ) : AEMeasurable (reflectedPath B τ) P := by
  have h1 : AEMeasurable (fun ω (i : Fin d) (t : ℝ≥0) ↦ reflectedProcess (fun s ω ↦ B s ω i) τ t ω) P :=
    aemeasurable_pi_iff.2 fun i ↦
      Kallenberg.Internal.Brownian.aemeasurable_reflectedProcess (hB.isBrownianReal i) hτ
  have h2 : Measurable fun (y : Fin d → ℝ≥0 → ℝ) (t : ℝ≥0) ↦ WithLp.toLp 2 fun i ↦ y i t :=
    measurable_pi_iff.2 fun t ↦ (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply t).comp (measurable_pi_apply i))
  exact h2.comp_aemeasurable h1

/-- A process in `ℝᵈ` and the indicator of an event form a measurable map. -/
private theorem measurable_path_prodMk_indicator {Ω : Type*} {𝓖 : MeasurableSpace Ω} {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ t, Measurable (X t)) {H : Set Ω}
    (hH : MeasurableSet H) : Measurable fun ω ↦ ((fun t ↦ X t ω), H.indicator (1 : Ω → ℝ) ω) :=
  (measurable_pi_iff.2 hX).prodMk (measurable_one.indicator hH)

/-- [kallenberg2021], Lemma 14.14, in `ℝᵈ` and for a fixed time `r`, on an event `H` of `𝓕 r`: the
path up to `r` and the event `H` are independent of the later increments, whose law is symmetric. -/
private theorem measure_inter_reflectedPath_const (hB : IsBrownianVec B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) (r : ℝ≥0) {H : Set Ω} (hH : MeasurableSet[𝓕 r] H)
    {G : Set (ℝ≥0 → EuclideanSpace ℝ (Fin d))} (hG : MeasurableSet G) :
    P (H ∩ reflectedPath B (fun _ ↦ (r : WithTop ℝ≥0)) ⁻¹' G) = P (H ∩ (fun ω t ↦ B t ω) ⁻¹' G) := by
  classical
  have hBm (t : ℝ≥0) : Measurable (B t) := (hB𝓕.adapted t).mono (𝓕.le t) le_rfl
  let V : Ω → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) × ℝ := fun ω ↦ (fun t ↦ B (min t r) ω, H.indicator 1 ω)
  let Δ : Ω → ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun ω t ↦ B (r + t) ω - B r ω
  have hV : Measurable[𝓕 r] V :=
    measurable_path_prodMk_indicator
      (fun t ↦ (hB𝓕.adapted (min t r)).mono (𝓕.mono (min_le_right t r)) le_rfl) hH
  have hVm : Measurable V := hV.mono (𝓕.le r) le_rfl
  have hΔt (t : ℝ≥0) : Measurable fun ω ↦ B (r + t) ω - B r ω := (hBm _).sub (hBm _)
  have hΔ : Measurable Δ := measurable_pi_iff.2 hΔt
  have hn : Measurable fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ -y :=
    measurable_pi_iff.2 fun t ↦ (measurable_pi_apply t).neg
  have hnΔ : Measurable fun ω ↦ -Δ ω := hn.comp hΔ
  have hind : IndepFun V Δ P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (hB𝓕.indep r).symm hV.comap_le)
  have hind' : IndepFun V (fun ω ↦ -Δ ω) P := hind.comp measurable_id hn
  have hshift := Kallenberg.Internal.Brownian.isBrownianVec_shift hB r
  have hlaw : P.map (fun ω ↦ -Δ ω) = P.map Δ :=
    Kallenberg.Internal.Brownian.map_path_eq_of_isBrownianVec hΔt hshift (fun t ↦ (hΔt t).neg)
      (Kallenberg.Internal.Brownian.isBrownianVec_linearIsometryEquiv hshift (LinearIsometryEquiv.neg ℝ))
  have hjoint : P.map (fun ω ↦ (V ω, -Δ ω)) = P.map fun ω ↦ (V ω, Δ ω) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hVm.aemeasurable hnΔ.aemeasurable).1 hind',
      (indepFun_iff_map_prod_eq_prod_map_map hVm.aemeasurable hΔ.aemeasurable).1 hind]
    exact congrArg _ hlaw
  let Φ : ((ℝ≥0 → EuclideanSpace ℝ (Fin d)) × ℝ) × (ℝ≥0 → EuclideanSpace ℝ (Fin d)) →
    ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun p t ↦ p.1.1 t + p.2 (t - r)
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun t ↦
    ((measurable_pi_apply t).comp (measurable_fst.comp measurable_fst)).add
      ((measurable_pi_apply (t - r)).comp measurable_snd)
  let S : Set (((ℝ≥0 → EuclideanSpace ℝ (Fin d)) × ℝ) × (ℝ≥0 → EuclideanSpace ℝ (Fin d))) :=
    (fun p ↦ p.1.2) ⁻¹' {1} ∩ Φ ⁻¹' G
  have hS : MeasurableSet S :=
    ((measurable_snd.comp measurable_fst) (measurableSet_singleton 1)).inter (hΦ hG)
  have hHi (ω : Ω) : H.indicator (1 : Ω → ℝ) ω = 1 ↔ ω ∈ H := by
    by_cases h : ω ∈ H <;> simp [h]
  have e1 (ω : Ω) : Φ (V ω, Δ ω) = fun t ↦ B t ω := by
    funext t
    change B (min t r) ω + (B (r + (t - r)) ω - B r ω) = B t ω
    rcases le_total t r with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero, sub_self, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h, add_sub_cancel]
  have e2 (ω : Ω) : Φ (V ω, -Δ ω) = reflectedPath B (fun _ ↦ (r : WithTop ℝ≥0)) ω := by
    funext t
    change B (min t r) ω + -(B (r + (t - r)) ω - B r ω) = B (min t r) ω - (B t ω - B (min t r) ω)
    rcases le_total t r with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero, sub_self, sub_self, neg_zero, add_zero, sub_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h, ← sub_eq_add_neg]
  have h1 := congrArg (fun ν ↦ ν S) hjoint
  simp only [Measure.map_apply (hVm.prodMk hΔ) hS, Measure.map_apply (hVm.prodMk hnΔ) hS] at h1
  convert h1 using 2
  · ext ω
    simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, e2]
    exact and_congr_left fun _ ↦ (hHi ω).symm
  · ext ω
    simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, e1]
    exact and_congr_left fun _ ↦ (hHi ω).symm

/-- [kallenberg2021], Lemma 14.14, in `ℝᵈ` and for an optional time with countably many values. -/
private theorem map_reflectedPath_of_countable_range (hB : IsBrownianVec B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    (hcount : (Set.range ρ).Countable) :
    P.map (reflectedPath B ρ) = P.map fun ω t ↦ B t ω := by
  have hBm (t : ℝ≥0) : Measurable (B t) := (hB𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hBp : Measurable fun ω t ↦ B t ω := measurable_pi_iff.2 hBm
  have hρm (c : WithTop ℝ≥0) : MeasurableSet (ρ ⁻¹' {c}) := hρ.measurable' (measurableSet_singleton c)
  have hcm (c : WithTop ℝ≥0) : Measurable (reflectedPath B fun _ ↦ c) :=
    measurable_pi_iff.2 fun t ↦ (hBm _).sub ((hBm _).sub (hBm _))
  have hpart (E : Set Ω) : E = ⋃ c ∈ Set.range ρ, ρ ⁻¹' {c} ∩ E := by
    ext ω
    simp
  have hpiece (c : WithTop ℝ≥0) (G : Set (ℝ≥0 → EuclideanSpace ℝ (Fin d))) :
      ρ ⁻¹' {c} ∩ reflectedPath B ρ ⁻¹' G = ρ ⁻¹' {c} ∩ (reflectedPath B fun _ ↦ c) ⁻¹' G := by
    ext ω
    refine and_congr_right fun h ↦ ?_
    have h' : ρ ω = c := h
    have h2 : reflectedPath B ρ ω = reflectedPath B (fun _ ↦ c) ω := by
      funext t
      simp only [reflectedPath, stoppedProcess, h']
    simp only [Set.mem_preimage, h2]
  have hdisj (E : Set Ω) : (Set.range ρ).PairwiseDisjoint fun c ↦ ρ ⁻¹' {c} ∩ E := by
    intro c _ c' _ hcc'
    exact Set.disjoint_left.2 fun ω h1 h2 ↦ hcc' ((h1.1 : ρ ω = c).symm.trans h2.1)
  have hRm : Measurable (reflectedPath B ρ) := fun G hG ↦ by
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
    have h : (reflectedPath B fun _ ↦ ⊤) = fun ω t ↦ B t ω := by
      funext ω t
      have h1 : stoppedProcess B (fun _ ↦ ⊤) t ω = B t ω := stoppedProcess_eq_of_le (τ := fun _ ↦ ⊤) le_top
      rw [reflectedPath, h1, sub_self, sub_zero]
    rw [h]
  | coe r =>
    exact measure_inter_reflectedPath_const hB hB𝓕 r
      (hρ.measurableSet_eq_of_countable_range hcount r) hG

/-- [kallenberg2021], Lemma 14.14 (reflection principle), in `ℝᵈ`: let `B` be an `𝓕`-Brownian motion
in `ℝᵈ` and `τ` an `𝓕⁺`-optional time, possibly infinite. Then the process
`B_{t ∧ τ} - (B t - B_{t ∧ τ})`, in which the increments after `τ` have changed sign, has the law of
`B` on the path space. Where `τ = ∞`, it is `B`. The optional times of `𝓕` are covered. -/
theorem identDistrib_reflected_vec {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianVec B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ B t ω)
      (fun ω (t : ℝ≥0) ↦ stoppedProcess B τ t ω - (B t ω - stoppedProcess B τ t ω)) P P := by
  have hBp : Measurable fun ω t ↦ B t ω :=
    measurable_pi_iff.2 fun t ↦ (hB𝓕.adapted t).mono (𝓕.le t) le_rfl
  obtain ⟨σ, hσ, hcount, hlim⟩ := Kallenberg.Internal.Martingale.exists_isStoppingTime_antitone hτ
  have hR := aemeasurable_reflectedPath hB (Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1 hτ).measurable'
  have hRn (n : ℕ) := aemeasurable_reflectedPath hB (hσ n).measurable'
  refine ⟨hBp.aemeasurable, hR, ?_⟩
  change P.map (fun ω t ↦ B t ω) = P.map (reflectedPath B τ)
  have := (Measure.isProbabilityMeasure_map_iff hR).2 ‹IsProbabilityMeasure P›
  have := (Measure.isProbabilityMeasure_map_iff hBp.aemeasurable).2 ‹IsProbabilityMeasure P›
  -- the finite-dimensional laws determine the law on the path space
  refine IsProjectiveLimit.unique (P := fun J : Finset ℝ≥0 ↦ (P.map (reflectedPath B τ)).map J.restrict)
    (fun J ↦ ?_) fun J ↦ rfl
  have hJ : Measurable (J.restrict (π := fun _ ↦ EuclideanSpace ℝ (Fin d))) :=
    Finset.measurable_restrict J
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hf : Measurable f := f.continuous.measurable
  have hg : Measurable fun y : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ f (J.restrict y) := hf.comp hJ
  rw [integral_map hJ.aemeasurable hf.aestronglyMeasurable,
    integral_map hJ.aemeasurable hf.aestronglyMeasurable,
    integral_map (f := fun y ↦ f (J.restrict y)) hR hg.aestronglyMeasurable]
  have hconst (n : ℕ) : ∫ ω, f (J.restrict (reflectedPath B (σ n) ω)) ∂P =
      ∫ y, f (J.restrict y) ∂P.map fun ω t ↦ B t ω := by
    rw [← map_reflectedPath_of_countable_range hB hB𝓕 (hσ n) (hcount n),
      integral_map (f := fun y ↦ f (J.restrict y)) (hRn n) hg.aestronglyMeasurable]
  have hconv : Tendsto (fun n ↦ ∫ ω, f (J.restrict (reflectedPath B (σ n) ω)) ∂P) atTop
      (𝓝 (∫ ω, f (J.restrict (reflectedPath B τ ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (hg.comp_aemeasurable (hRn n)).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _) ?_
    filter_upwards [(Kallenberg.Internal.Brownian.isBrownianVec_iff.1 hB).2.2] with ω hω
    refine (f.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun t ↦ ?_)
    have h1 : Tendsto (fun n ↦ stoppedProcess B (σ n) t ω) atTop (𝓝 (stoppedProcess B τ t ω)) := by
      have h2 : min ((t : ℝ≥0) : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
      exact (hω.tendsto _).comp ((WithTop.tendsto_untopA h2).comp
        (tendsto_const_nhds.min (hlim ω).2))
    exact h1.sub (tendsto_const_nhds.sub h1)
  simp only [hconst] at hconv
  exact tendsto_nhds_unique tendsto_const_nhds hconv

end Reflection

end Kallenberg.Internal.Supplements
