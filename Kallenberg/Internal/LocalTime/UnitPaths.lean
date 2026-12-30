/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.BrownianSupport
public import Kallenberg.Internal.LocalTime.PathScaling
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ConditionalProbability

/-! # Auxiliary results: Continuity and positivity of normalized paths

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.UnitExcursions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-! ### Deterministic properties of unit excursions -/

/-- A path whose return infimum to `0` is `1` does not vanish at an interior time. -/
theorem UnitPaths.interior_nonzero {u : CadlagPath ℝ} (h : u.excursionLength 0 = 1) {t : ℝ≥0}
    (ht0 : 0 < t) (ht1 : t < 1) : u.1 t ≠ 0 := by
  intro hzero
  have hmem : (t : ℝ≥0∞) ∈ (fun s : ℝ≥0 ↦ (s : ℝ≥0∞)) '' {s : ℝ≥0 | 0 < s ∧ s ∈ u.timesAt 0} :=
    ⟨t, ⟨ht0, hzero⟩, rfl⟩
  have hle : u.excursionLength 0 ≤ (t : ℝ≥0∞) := sInf_le hmem
  rw [h] at hle
  exact not_lt_of_ge hle (by exact_mod_cast ht1)

/-- A right-continuous real function that is at most `a` at all nonnegative rationals is at most `a`
everywhere. -/
private lemma forall_le_iff_forall_rat_le {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) {a : ℝ} :
    (∀ t : ℝ≥0, f t ≤ a) ↔ ∀ q : ℚ, f (Real.toNNReal q) ≤ a := by
  refine ⟨fun h q ↦ h _, fun h t ↦ ?_⟩
  by_contra hlt
  have hgt : a < f t := lt_of_not_ge hlt
  have hev : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, a < f s :=
    (hf t).eventually (isOpen_Ioi.mem_nhds hgt)
  obtain ⟨y, hty, hy⟩ := (nhdsGT_basis t).mem_iff.1 hev
  obtain ⟨q, hq1, hq2⟩ :=
    exists_rat_btwn (show (t : ℝ) < (y : ℝ) from NNReal.coe_lt_coe.2 hty)
  have hqpos : 0 ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt (NNReal.coe_nonneg t) hq1)
  have htq : t < Real.toNNReal q := by
    rw [← NNReal.coe_lt_coe]
    simpa [Real.coe_toNNReal q hqpos] using hq1
  have hqy : Real.toNNReal q < y := by
    rw [← NNReal.coe_lt_coe]
    simpa [Real.coe_toNNReal q hqpos] using hq2
  exact not_lt_of_ge (h q) (hy ⟨htq, hqy⟩)

/-- A right-continuous real function that is at least `a` at all nonnegative rationals is at least
`a` everywhere. -/
private lemma forall_ge_iff_forall_rat_ge {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) {a : ℝ} :
    (∀ t : ℝ≥0, a ≤ f t) ↔ ∀ q : ℚ, a ≤ f (Real.toNNReal q) := by
  have hneg : IsRightContinuous fun t : ℝ≥0 ↦ -f t := hf.continuous_comp continuous_neg
  simpa using (forall_le_iff_forall_rat_le hneg (a := -a))

/-- The set of càdlàg paths that are nonnegative everywhere is measurable. -/
theorem UnitPaths.measurableSet_nonneg :
    MeasurableSet {u : CadlagPath ℝ | ∀ t : ℝ≥0, 0 ≤ u.1 t} := by
  have heq : {u : CadlagPath ℝ | ∀ t : ℝ≥0, 0 ≤ u.1 t} =
      ⋂ q : ℚ, {u : CadlagPath ℝ | 0 ≤ u.1 (Real.toNNReal q)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact forall_ge_iff_forall_rat_ge u.2.1
  rw [heq]
  exact MeasurableSet.iInter fun q ↦ measurableSet_le measurable_const
    ((measurable_pi_apply (Real.toNNReal q)).comp measurable_subtype_coe)

/-- The set of càdlàg paths that are nonpositive everywhere is measurable. -/
theorem UnitPaths.measurableSet_nonpos :
    MeasurableSet {u : CadlagPath ℝ | ∀ t : ℝ≥0, u.1 t ≤ 0} := by
  have heq : {u : CadlagPath ℝ | ∀ t : ℝ≥0, u.1 t ≤ 0} =
      ⋂ q : ℚ, {u : CadlagPath ℝ | u.1 (Real.toNNReal q) ≤ 0} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact forall_le_iff_forall_rat_le u.2.1
  rw [heq]
  exact MeasurableSet.iInter fun q ↦ measurableSet_le
    ((measurable_pi_apply (Real.toNNReal q)).comp measurable_subtype_coe) measurable_const

/-! ### Continuity and unit length under a unit excursion law -/

/-- Continuity and the value at `0` pass from a positively scaled path to the original path. -/
private lemma continuous_zero_of_continuous_zero_brownianScale {u : CadlagPath ℝ} {r : ℝ≥0} (hr : 0 < r)
    (h : Continuous (u.brownianScale r).1 ∧ (u.brownianScale r).1 0 = 0) :
    Continuous u.1 ∧ u.1 0 = 0 := by
  have hinv : (u.brownianScale r).brownianScale r⁻¹ = u :=
    (excursionLength_brownianScale (u := u) hr).2.2
  have hcont : Continuous ((u.brownianScale r).brownianScale r⁻¹).1 := by
    simp only [CadlagPath.brownianScale]
    exact continuous_const.mul (h.1.comp (continuous_id.div_const _))
  have hzero : ((u.brownianScale r).brownianScale r⁻¹).1 0 = 0 := by
    change Real.sqrt ((r⁻¹ : ℝ≥0) : ℝ) * (u.brownianScale r).1 ((0 : ℝ≥0) / r⁻¹) = 0
    rw [zero_div, h.2, mul_zero]
  rw [hinv] at hcont hzero
  exact ⟨hcont, hzero⟩

/-- Under a unit Brownian excursion law, almost every path is continuous and starts at `0`. -/
theorem UnitPaths.unit_continuous {ρ : Measure (CadlagPath ℝ)} (hρ : IsUnitBrownianExcursionLaw ρ) :
    ∀ᵐ u ∂ρ, Continuous u.1 ∧ u.1 0 = 0 := by
  have hprob : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
  have hsf : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hcontν : ∀ᵐ u ∂brownianScaleMixture ρ, Continuous u.1 ∧ u.1 0 = 0 :=
    ae_continuous_of_isBrownianExcursionLaw hρ.isBrownianExcursionLaw
  let d : ℝ≥0 → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (r : ℝ) ^ (-(3 / 2) : ℝ))
  let m : Measure ℝ≥0 := lebesgueNNReal.withDensity d
  have hmap : brownianScaleMixture ρ =
      ((m.prod ρ).map (Function.uncurry CadlagPath.brownianScale)) := by
    simpa [m, d] using mixture_map ρ
  have hprod : ∀ᵐ p ∂(m.prod ρ),
      (Function.uncurry CadlagPath.brownianScale) p ∈
        {u : CadlagPath ℝ | Continuous u.1 ∧ u.1 0 = 0} := by
    rw [hmap] at hcontν
    exact ae_of_ae_map measurable_scale.aemeasurable hcontν
  have hae : ∀ᵐ r ∂m, ∀ᵐ w ∂ρ,
      (Function.uncurry CadlagPath.brownianScale) (r, w) ∈
        {u : CadlagPath ℝ | Continuous u.1 ∧ u.1 0 = 0} :=
    MeasureTheory.Measure.ae_ae_of_ae_prod hprod
  have hmpos : m (Set.Ioc (1 : ℝ≥0) 2) ≠ 0 := by
    have hd : Measurable d := by fun_prop
    have hval : m (Set.Ioc (1 : ℝ≥0) 2) =
        ∫⁻ r in Set.Ioc (1 : ℝ≥0) 2, d r ∂lebesgueNNReal := by
      dsimp [m]
      rw [withDensity_apply _ measurableSet_Ioc]
    rw [hval]
    have hpos : 0 < ∫⁻ r in Set.Ioc (1 : ℝ≥0) 2, d r ∂lebesgueNNReal := by
      rw [setLIntegral_pos_iff hd]
      have hsub : Set.Ioc (1 : ℝ≥0) 2 ⊆ Function.support d ∩ Set.Ioc (1 : ℝ≥0) 2 := by
        intro r hr
        refine ⟨?_, hr⟩
        have hr0 : 0 < (r : ℝ) := by
          exact_mod_cast lt_trans zero_lt_one hr.1
        have hc : 0 < (√(2 * Real.pi))⁻¹ := by positivity
        have hpow : 0 < (r : ℝ) ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hr0 _
        exact ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hc hpow)
      have hvol : (0 : ℝ≥0∞) < lebesgueNNReal (Set.Ioc (1 : ℝ≥0) 2) := by
        rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        norm_num
      exact lt_of_lt_of_le hvol (measure_mono (μ := lebesgueNNReal) hsub)
    exact hpos.ne'
  have hN : m {r : ℝ≥0 | ¬ (∀ᵐ w ∂ρ,
      (Function.uncurry CadlagPath.brownianScale) (r, w) ∈
        {u : CadlagPath ℝ | Continuous u.1 ∧ u.1 0 = 0})} = 0 := ae_iff.1 hae
  obtain ⟨r, hr, hqr⟩ : ∃ r ∈ Set.Ioc (1 : ℝ≥0) 2, ∀ᵐ w ∂ρ,
      (Function.uncurry CadlagPath.brownianScale) (r, w) ∈
        {u : CadlagPath ℝ | Continuous u.1 ∧ u.1 0 = 0} := by
    by_contra hno
    have hsub : Set.Ioc (1 : ℝ≥0) 2 ⊆ {r : ℝ≥0 | ¬ (∀ᵐ w ∂ρ,
        (Function.uncurry CadlagPath.brownianScale) (r, w) ∈
          {u : CadlagPath ℝ | Continuous u.1 ∧ u.1 0 = 0})} := by
      intro r hr hq
      exact hno ⟨r, hr, hq⟩
    exact hmpos (measure_mono_null hsub hN)
  have hrpos : 0 < r := lt_trans zero_lt_one hr.1
  filter_upwards [hqr] with w hw
  change Continuous (w.brownianScale r).1 ∧ (w.brownianScale r).1 0 = 0 at hw
  exact continuous_zero_of_continuous_zero_brownianScale hrpos hw

/-- Under a unit Brownian excursion law, almost every path is an excursion path of length `1`. -/
theorem UnitPaths.unit_event {ρ : Measure (CadlagPath ℝ)} (hρ : IsUnitBrownianExcursionLaw ρ) :
    ∀ᵐ u ∂ρ, u ∈ excursionPathsOfLength 0 1 := by
  rw [ae_iff]
  have hset : {a : CadlagPath ℝ | ¬ a ∈ excursionPathsOfLength 0 1} =
      (excursionPathsOfLength 0 1)ᶜ := by
    ext u
    simp
  rw [hset]
  exact hρ.measure_compl

/-! ### The normalized Brownian excursion -/

/-- Check of `IsNormalizedBrownianExcursion`: a normalized Brownian excursion is almost surely a
continuous path, positive on `(0, 1)`, and `0` at the time `0` and from the time `1` on. -/
theorem ae_pos_iff_of_isNormalizedBrownianExcursion {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → CadlagPath ℝ}
    (hY : IsNormalizedBrownianExcursion Y P) :
    ∀ᵐ ω ∂P, Continuous (Y ω).1 ∧ ∀ t : ℝ≥0, 0 ≤ (Y ω).1 t ∧ (0 < (Y ω).1 t ↔ 0 < t ∧ t < 1) := by
  rcases hY with ⟨hYmeas, ρ, hρ, hlaw⟩
  let Pos : Set (CadlagPath ℝ) := {u : CadlagPath ℝ | ∀ t : ℝ≥0, 0 ≤ u.1 t}
  have hpos_meas : MeasurableSet Pos := UnitPaths.measurableSet_nonneg
  have hcont : ∀ᵐ u ∂ρ, Continuous u.1 ∧ u.1 0 = 0 := UnitPaths.unit_continuous hρ
  have hunit : ∀ᵐ u ∂ρ, u ∈ excursionPathsOfLength 0 1 := UnitPaths.unit_event hρ
  have hcont' : ∀ᵐ u ∂positiveExcursionPart ρ, Continuous u.1 ∧ u.1 0 = 0 :=
    (cond_absolutelyContinuous (μ := ρ) (s := Pos)).ae_le hcont
  have hunit' : ∀ᵐ u ∂positiveExcursionPart ρ, u ∈ excursionPathsOfLength 0 1 :=
    (cond_absolutelyContinuous (μ := ρ) (s := Pos)).ae_le hunit
  have hpos_ae : ∀ᵐ u ∂positiveExcursionPart ρ, u ∈ Pos := by
    rw [ae_iff]
    have hzero : positiveExcursionPart ρ Posᶜ = 0 := by
      unfold positiveExcursionPart
      rw [cond_apply hpos_meas]
      have hinter : Pos ∩ Posᶜ = (∅ : Set (CadlagPath ℝ)) := by
        ext u
        simp
      rw [hinter]
      simp
    have hset : {a : CadlagPath ℝ | ¬ a ∈ Pos} = Posᶜ := by
      ext u
      simp
    rw [hset]
    exact hzero
  have hcommon : ∀ᵐ u ∂positiveExcursionPart ρ,
      Continuous u.1 ∧ u.1 0 = 0 ∧ u ∈ excursionPathsOfLength 0 1 ∧ ∀ t : ℝ≥0, 0 ≤ u.1 t := by
    filter_upwards [hcont', hunit', hpos_ae] with u hc hu hp
    exact ⟨hc.1, hc.2, hu, hp⟩
  have hgoal : ∀ᵐ u ∂positiveExcursionPart ρ,
      Continuous u.1 ∧ ∀ t : ℝ≥0, 0 ≤ u.1 t ∧ (0 < u.1 t ↔ 0 < t ∧ t < 1) := by
    filter_upwards [hcommon] with u h
    rcases h with ⟨hcont_u, hzero_u, hunit_u, hpos_u⟩
    refine ⟨hcont_u, fun t ↦ ⟨hpos_u t, ?_⟩⟩
    constructor
    · intro hpos
      refine ⟨?_, ?_⟩
      · rcases eq_or_ne t 0 with rfl | ht0
        · rw [hzero_u] at hpos
          exact hpos
        · exact pos_iff_ne_zero.2 ht0
      · by_contra hnot
        have hge : 1 ≤ t := le_of_not_gt hnot
        have hle : u.excursionLength 0 ≤ (t : ℝ≥0∞) := by
          rw [hunit_u.2]
          exact_mod_cast hge
        have habs : u.1 t = 0 := hunit_u.1.2 t hle
        rw [habs] at hpos
        exact lt_irrefl 0 hpos
    · rintro ⟨ht0, ht1⟩
      have hne : u.1 t ≠ 0 := UnitPaths.interior_nonzero hunit_u.2 ht0 ht1
      exact lt_of_le_of_ne (hpos_u t) (Ne.symm hne)
  rw [← hlaw.map_eq] at hgoal
  exact ae_of_ae_map hlaw.aemeasurable hgoal

end Kallenberg.Internal.LocalTime
