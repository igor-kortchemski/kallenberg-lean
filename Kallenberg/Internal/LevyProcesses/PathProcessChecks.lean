/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.JumpSets

/-! # Checks of the clocks, of the space of jumps and of continuity in probability

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

/-! ### Helpers for `JumpVector` and `levyIntensity` -/

/-! ### Helpers for `jumpPointMeasure_indicator` -/

/-- The indicator of `[s, ∞)` with value `v`. -/
private lemma indicator_Ici_apply {E : Type*} [Zero E] (s : ℝ≥0) (v : E) (t : ℝ≥0) :
    (Set.Ici s).indicator (fun _ : ℝ≥0 ↦ v) t = if s ≤ t then v else 0 := by
  simp [Set.indicator]

/-- The indicator of `[s, ∞)` with value `v` tends to `0` from the left of any `t ≤ s`. -/
private lemma tendsto_indicator_Ici_zero {E : Type*} [NormedAddCommGroup E]
    {s : ℝ≥0} (v : E) {t : ℝ≥0} (hts : t ≤ s) :
    Tendsto ((Set.Ici s).indicator fun _ : ℝ≥0 ↦ v) (𝓝[<] t) (𝓝 0) := by
  have hev : (fun _ : ℝ≥0 => (0 : E)) =ᶠ[𝓝[<] t] ((Set.Ici s).indicator fun _ : ℝ≥0 ↦ v) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [indicator_Ici_apply, ite_eq_right]
    exact not_le.mpr (lt_of_lt_of_le hu hts)
  exact Filter.Tendsto.congr' hev (tendsto_const_nhds (x := (0 : E)))

/-- The indicator of `[s, ∞)` with value `v` tends to `v` from the left of any `t > s`. -/
private lemma tendsto_indicator_Ici_v {E : Type*} [NormedAddCommGroup E]
    {s : ℝ≥0} (v : E) {t : ℝ≥0} (hst : s < t) :
    Tendsto ((Set.Ici s).indicator fun _ : ℝ≥0 ↦ v) (𝓝[<] t) (𝓝 v) := by
  have hIoi : Set.Ioi s ∈ 𝓝 t := isOpen_Ioi.mem_nhds hst
  have hev : (fun _ : ℝ≥0 => v) =ᶠ[𝓝[<] t] ((Set.Ici s).indicator fun _ : ℝ≥0 ↦ v) := by
    filter_upwards [nhdsWithin_le_nhds hIoi] with u hu
    rw [indicator_Ici_apply, ite_eq_left]
    exact le_of_lt hu
  exact Filter.Tendsto.congr' hev (tendsto_const_nhds (x := v))

/-- The jump of the indicator of `[s, ∞)` at a time `0 < t < s` is `0`. -/
private lemma pathJump_indicator_Ici_zero {E : Type*} [NormedAddCommGroup E]
    {s : ℝ≥0} (v : E) {t : ℝ≥0} (ht : 0 < t) (hts : t < s) :
    pathJump ((Set.Ici s).indicator fun _ : ℝ≥0 ↦ v) t = 0 := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hleft : Function.leftLim ((Set.Ici s).indicator fun _ : ℝ≥0 ↦ v) t = 0 :=
    leftLim_eq_of_tendsto (h := hne) (tendsto_indicator_Ici_zero (v := v) (le_of_lt hts))
  rw [pathJump, hleft, indicator_Ici_apply, ite_eq_right (not_le.mpr hts), sub_zero]

/-- The jump of the indicator of `[s, ∞)` at a time `t > s` is `0`. -/
private lemma pathJump_indicator_Ici_v {E : Type*} [NormedAddCommGroup E]
    {s : ℝ≥0} (v : E) {t : ℝ≥0} (ht : 0 < t) (hst : s < t) :
    pathJump ((Set.Ici s).indicator fun _ : ℝ≥0 ↦ v) t = 0 := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hleft : Function.leftLim ((Set.Ici s).indicator fun _ : ℝ≥0 ↦ v) t = v :=
    leftLim_eq_of_tendsto (h := hne) (tendsto_indicator_Ici_v (v := v) hst)
  rw [pathJump, hleft, indicator_Ici_apply, ite_eq_left (le_of_lt hst), sub_self]

/-- The jump of the indicator of `[s, ∞)` at time `s > 0` is `v`. -/
private lemma pathJump_indicator_Ici_s {E : Type*} [NormedAddCommGroup E]
    {s : ℝ≥0} (hs : 0 < s) (v : E) :
    pathJump ((Set.Ici s).indicator fun _ : ℝ≥0 ↦ v) s = v := by
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hleft : Function.leftLim ((Set.Ici s).indicator fun _ : ℝ≥0 ↦ v) s = 0 :=
    leftLim_eq_of_tendsto (h := hne) (tendsto_indicator_Ici_zero (v := v) (le_refl s))
  rw [pathJump, hleft, indicator_Ici_apply, ite_eq_left (le_refl s), sub_zero]

/-! ### Checks of the definitions -/

section Checks

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Check of `Measure.clock` and `Measure.inverseClock`: for the measure `c λ` on `ℝ₊`, with
`c > 0`, the clock is `c t` and the inverse clock is `t / c`. -/
theorem clock_and_inverseClock_smul_lebesgue {c : ℝ≥0} (hc : 0 < c) (t : ℝ≥0) :
    Measure.clock (c • lebesgueNNReal) t = c * t ∧ Measure.inverseClock (c • lebesgueNNReal) t = t / c := by
  have hmass : ∀ s : ℝ≥0, (c • lebesgueNNReal) (Set.Ioc 0 s) = (c : ℝ≥0∞) * (s : ℝ≥0∞) := by
    intro s
    rw [Measure.smul_apply, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp [ENNReal.smul_def]
  constructor
  · rw [Measure.clock, hmass t, ← ENNReal.coe_mul, ENNReal.toNNReal_coe]
  · unfold Measure.inverseClock
    have hset : {s : ℝ≥0 | 0 < s ∧ (t : ℝ≥0∞) < (c • lebesgueNNReal) (Set.Ioc 0 s)}
        = Set.Ioi (t / c) := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
      rw [hmass s, ← ENNReal.coe_mul, ENNReal.coe_lt_coe]
      constructor
      · rintro ⟨_, hlt⟩
        exact (div_lt_iff₀ hc).2 (by simpa [mul_comm] using hlt)
      · intro hts
        have hpos : 0 < s := (div_nonneg (zero_le : 0 ≤ t) (le_of_lt hc)).trans_lt hts
        exact ⟨hpos, by simpa [mul_comm] using (div_lt_iff₀ hc).1 hts⟩
    rw [hset, csInf_Ioi]

/-- Check of `IsContinuousInProbability` and `IsCadlagInProbability`: a process with `X_0 = 0` and
with stationary, independent increments is a Lévy process iff it is continuous in probability. A
process that is continuous in probability is right-continuous with left limits in probability. -/
theorem isLevyProcess_iff_and_isCadlagInProbability_of_isContinuousInProbability {X : ℝ≥0 → Ω → E} (hX : ∀ t, AEMeasurable (X t) P) :
    (IsLevyProcess X P ↔ (∀ᵐ ω ∂P, X 0 ω = 0) ∧ HasStationaryIncrements X P ∧ HasIndepIncrements X P ∧
        IsContinuousInProbability X P) ∧
      (IsContinuousInProbability X P → IsCadlagInProbability X P) := by
  constructor
  · exact ⟨fun h => ⟨h.zero, h.hasStationaryIncrements, h.hasIndepIncrements, h.tendstoInMeasure⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  · intro hcont
    exact ⟨fun t => TendstoInMeasure.mono nhdsWithin_le_nhds (hcont t),
      fun t => ⟨X t, hX t, TendstoInMeasure.mono nhdsWithin_le_nhds (hcont t)⟩⟩

/-- Check of `symmetrizedLaw`: if `ξ` and `ξ'` are independent with the same law, then it is the law
of `ξ - ξ'`. -/
theorem map_sub_eq_symmetrizedLaw [IsProbabilityMeasure P] [BorelSpace E] [SecondCountableTopology E] {ξ ξ' : Ω → E}
    (h : IdentDistrib ξ ξ' P P) (hindep : IndepFun ξ ξ' P) :
    P.map (fun ω ↦ ξ ω - ξ' ω) = symmetrizedLaw (P.map ξ) := by
  unfold symmetrizedLaw
  have hjoint : P.map (fun ω => (ξ ω, ξ' ω)) = (P.map ξ).prod (P.map ξ') :=
    (indepFun_iff_map_prod_eq_prod_map_map h.aemeasurable_fst h.aemeasurable_snd).mp hindep
  have hsub : Measurable (fun p : E × E => p.1 - p.2) :=
    (continuous_fst.sub continuous_snd).measurable
  calc P.map (fun ω => ξ ω - ξ' ω)
      = (P.map (fun ω => (ξ ω, ξ' ω))).map (fun p : E × E => p.1 - p.2) :=
        (AEMeasurable.map_map_of_aemeasurable (g := fun p : E × E => p.1 - p.2)
          (f := fun ω => (ξ ω, ξ' ω)) hsub.aemeasurable
          (h.aemeasurable_fst.prodMk h.aemeasurable_snd)).symm
    _ = ((P.map ξ).prod (P.map ξ')).map (fun p : E × E => p.1 - p.2) := by rw [hjoint]
    _ = ((P.map ξ).prod (P.map ξ)).map (fun p : E × E => p.1 - p.2) := by rw [← h.map_eq]

/-- Check of `JumpVector`: a set of jumps is bounded iff it keeps away from `0`. -/
theorem JumpVector_isBounded_iff (B : Set (JumpVector E)) :
    Bornology.IsBounded B ↔ ∃ r : ℝ, 0 < r ∧ ∀ x ∈ B, r ≤ ‖x.val‖ := by
  have _ : MeasurableSpace E := inferInstance
  constructor
  · intro hB
    rw [Bornology.isBounded_induced] at hB
    obtain ⟨R, hR⟩ := hB.bddAbove
    have hpos : 0 < R + 1 := add_pos_of_nonneg_of_pos (zero_le : (0 : ℝ≥0) ≤ R) zero_lt_one
    refine ⟨((R + 1)⁻¹ : ℝ≥0), ?_, ?_⟩
    · exact_mod_cast (inv_pos.2 hpos : (0 : ℝ≥0) < (R + 1)⁻¹)
    · intro x hx
      have hxR : ‖x.val‖₊⁻¹ ≤ R := hR ⟨x, hx, rfl⟩
      have hnorm_ne : x.val ≠ 0 := x.2
      have hnorm_pos : 0 < ‖x.val‖₊ := NNReal.coe_pos.mp (by
        simpa [coe_nnnorm] using norm_pos_iff.2 hnorm_ne)
      have hle : (R + 1)⁻¹ ≤ ‖x.val‖₊ :=
        (inv_le_comm₀ hpos hnorm_pos).2 (hxR.trans (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ 1)))
      exact_mod_cast hle
  · rintro ⟨r, hr, hB⟩
    rw [Bornology.isBounded_induced, Metric.isBounded_iff_subset_closedBall (0 : ℝ≥0)]
    refine ⟨r⁻¹, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, NNReal.dist_eq]
    have hcoee : ((‖x.val‖₊⁻¹ : ℝ≥0) : ℝ) = ‖x.val‖⁻¹ := by
      rw [NNReal.coe_inv, coe_nnnorm]
    rw [hcoee, NNReal.coe_zero, sub_zero, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    exact inv_anti₀ hr (hB x hx)

/-- Check of `jumpPointMeasure`: the path `v 1 {t ≥ s}`, with `s > 0` and `v ≠ 0`, has one jump, `v`
at the time `s`. -/
theorem jumpPointMeasure_indicator {s : ℝ≥0} (hs : 0 < s) {v : E} (hv : v ≠ 0) :
    jumpPointMeasure ((Set.Ici s).indicator fun _ ↦ v) = Measure.dirac (s, (⟨v, hv⟩ : JumpVector E)) := by
  set x : ℝ≥0 → E := (Set.Ici s).indicator fun _ : ℝ≥0 ↦ v
  ext S hS
  rw [jumpPointMeasure, Measure.sum_apply _ hS]
  have hpath_s : pathJump x s = v := pathJump_indicator_Ici_s hs v
  let e : {t : ℝ≥0 // 0 < t ∧ pathJump x t ≠ 0} := ⟨s, hs, by rw [hpath_s]; exact hv⟩
  have huniq : ∀ t : {t : ℝ≥0 // 0 < t ∧ pathJump x t ≠ 0}, t = e := by
    rintro ⟨t, ht0, htpath⟩
    have hts : t = s := by
      rcases lt_trichotomy t s with hlt | heq | hgt
      · exact absurd (pathJump_indicator_Ici_zero v ht0 hlt) htpath
      · exact heq
      · exact absurd (pathJump_indicator_Ici_v v ht0 hgt) htpath
    exact Subtype.ext hts
  rw [tsum_eq_single e (fun t ht => False.elim (ht (huniq t)))]
  have hpt : ((e : ℝ≥0), (⟨pathJump x e.1, e.2.2⟩ : JumpVector E)) = (s, (⟨v, hv⟩ : JumpVector E)) :=
    Prod.ext rfl (Subtype.ext hpath_s)
  exact congrArg (fun p : ℝ≥0 × JumpVector E => Measure.dirac p S) hpt

/-- Check of `levyIntensity`: the mass of a rectangle. -/
theorem levyIntensity_prod (ν : Measure E) [SFinite ν] [MeasurableSingletonClass E] {A : Set ℝ≥0}
    {B : Set E} (hB : MeasurableSet B) (h0 : (0 : E) ∉ B) :
    levyIntensity ν (A ×ˢ (JumpVector.val ⁻¹' B)) = lebesgueNNReal A * ν B := by
  have hsf : SFinite (ν.comap (JumpVector.val : JumpVector E → E)) :=
    sfinite_comap_jumpVector_val
  rw [levyIntensity, Measure.prod_prod (hν := hsf)]
  congr 1
  rw [Measure.comap_apply (JumpVector.val : JumpVector E → E) jumpVector_val_injective
    (fun _ hs => measurableSet_image_jumpVector_val hs) ν (JumpVector.measurable_val hB)]
  have himg : (JumpVector.val : JumpVector E → E) '' (JumpVector.val ⁻¹' B) = B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hxne : x ≠ 0 := by
        rintro rfl
        exact h0 hx
      exact ⟨⟨x, hxne⟩, hx, rfl⟩
  rw [himg]

end Checks

end Kallenberg.Internal.LevyProcesses
