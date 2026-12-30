/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Internal.Discounted.Hazard
public import Kallenberg.Internal.Discounted.Atoms
public import Kallenberg.Internal.Discounted.LinearEquation
public import Kallenberg.Internal.Discounted.InverseEquation
public import Kallenberg.Internal.Discounted.LinearEquationExistence

/-! # Auxiliary results ([kallenberg2021], 10.24, existence and uniqueness, and (iv))

Lemmas for the proofs of the statements of `Kallenberg.Compensator.Discounted`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Kallenberg.Internal.Discounted

section Support

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η ζ : Ω → Measure (ℝ≥0 × S)}

private lemma fst_singleton_le_one_of_support
    {η : Ω → Measure (ℝ≥0 × S)} {ω : Ω}
    (hsupp : η ω {p | τ ω < p.1} = 0)
    (hsing : ∀ t : ℝ≥0, ((t : WithTop ℝ≥0) < τ ω → (η ω).fst {t} < 1) ∧
      (τ ω = (t : WithTop ℝ≥0) → (η ω).fst {t} ≤ 1))
    (s : ℝ≥0) : (η ω).fst {s} ≤ 1 := by
  by_cases hlt : (s : WithTop ℝ≥0) < τ ω
  · exact le_of_lt ((hsing s).1 hlt)
  · by_cases heq : τ ω = (s : WithTop ℝ≥0)
    · exact (hsing s).2 heq
    · have hgt : τ ω < (s : WithTop ℝ≥0) := lt_of_le_of_ne (le_of_not_gt hlt) heq
      have hzero : (η ω).fst {s} = 0 := by
        rw [Measure.fst_apply (measurableSet_singleton s)]
        have hsub : Prod.fst ⁻¹' ({s} : Set ℝ≥0) ⊆ {p : ℝ≥0 × S | τ ω < p.1} := by
          intro p hp
          have hp1 : p.1 = s := by simpa using hp
          show τ ω < (p.1 : WithTop ℝ≥0)
          rw [hp1]; exact hgt
        exact measure_mono_null hsub hsupp
      simp [hzero]

end Support

section PredictiveSet

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η ζ : Ω → Measure (ℝ≥0 × S)}

private noncomputable def nonnegRatToNNReal (q : {q : ℚ // 0 ≤ q}) : ℝ≥0 :=
  ⟨(q.1 : ℝ), by exact_mod_cast q.2⟩

private lemma measurableSet_predictable_tau_lt
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) :
    MeasurableSet[𝓕.predictable] {q : ℝ≥0 × Ω | τ q.2 < (q.1 : WithTop ℝ≥0)} := by
  let Q := {q : ℚ // 0 ≤ q}
  have hunion : {q : ℝ≥0 × Ω | τ q.2 < (q.1 : WithTop ℝ≥0)} =
      ⋃ r : Q, Set.Ioi (nonnegRatToNNReal r) ×ˢ
        {ω | τ ω ≤ (nonnegRatToNNReal r : WithTop ℝ≥0)} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi]
    constructor
    · intro hlt
      have hlt_top : τ q.2 < ⊤ := lt_of_lt_of_le hlt le_top
      have htop : τ q.2 ≠ ⊤ := ne_of_lt hlt_top
      let x : ℝ≥0 := (τ q.2).untopD 0
      have hx : (x : WithTop ℝ≥0) = τ q.2 := by
        cases h : τ q.2 with
        | top => exact absurd h htop
        | coe y =>
          dsimp [x]
          rw [h]
          exact congrArg (fun z : ℝ≥0 => (z : WithTop ℝ≥0)) (WithTop.untopD_coe 0 y)
      have hxq : x < q.1 := by
        rw [← WithTop.coe_lt_coe, hx]
        exact hlt
      have hxqR : (x : ℝ) < (q.1 : ℝ) := by exact_mod_cast hxq
      obtain ⟨r, hxr, hqrt⟩ := exists_rat_btwn hxqR
      have hr0R : (0 : ℝ) ≤ (r : ℝ) := le_trans x.2 (le_of_lt hxr)
      have hr0 : 0 ≤ r := Rat.cast_nonneg.mp hr0R
      refine ⟨⟨r, hr0⟩, ?_, ?_⟩
      · change (r : ℝ) < (q.1 : ℝ)
        exact hqrt
      · rw [← hx]
        refine WithTop.coe_le_coe.mpr ?_
        rw [← NNReal.coe_le_coe]
        exact le_of_lt hxr
    · rintro ⟨r, hrlt, hrle⟩
      exact lt_of_le_of_lt hrle (WithTop.coe_lt_coe.mpr hrlt)
  rw [hunion]
  refine MeasurableSet.iUnion fun r => ?_
  exact measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := nonnegRatToNNReal r)
    (s := {ω | τ ω ≤ (nonnegRatToNNReal r : WithTop ℝ≥0)})
    (measurableSet_time_le hη (nonnegRatToNNReal r))

end PredictiveSet

section SupportMeasurable

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η ζ : Ω → Measure (ℝ≥0 × S)}

private lemma isPredictableOnMarks_indicator_tau_lt
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) :
    IsPredictableOnMarks 𝓕 (fun t ω (_ : S) => if τ ω < (t : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) := by
  have hset := measurableSet_predictable_tau_lt hη
  have hbase : Measurable[𝓕.predictable] (fun q : ℝ≥0 × Ω =>
      if τ q.2 < (q.1 : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (p := fun q : ℝ≥0 × Ω => τ q.2 < (q.1 : WithTop ℝ≥0)) hset
      measurable_const measurable_const
  have hfst : Measurable[𝓕.predictable.prod (inferInstance : MeasurableSpace S), 𝓕.predictable]
      (Prod.fst : (ℝ≥0 × Ω) × S → ℝ≥0 × Ω) := measurable_fst
  have hlift : Measurable[𝓕.predictable.prod (inferInstance : MeasurableSpace S)]
      (fun p : (ℝ≥0 × Ω) × S =>
        if τ p.1.2 < (p.1.1 : WithTop ℝ≥0) then (1 : ℝ≥0∞) else 0) :=
    hbase.comp hfst
  exact hlift

private lemma ae_compensator_measure_gt_tau_eq_zero
    (h𝓕 : 𝓕.IsCompleteFor P) (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) :
    ∀ᵐ ω ∂P, η ω {p | τ ω < p.1} = 0 := by
  let W : ℝ≥0 → Ω → S → ℝ≥0∞ := fun t ω _ => if τ ω < (t : WithTop ℝ≥0) then 1 else 0
  have hW : IsPredictableOnMarks 𝓕 W :=
    isPredictableOnMarks_indicator_tau_lt hη
  have hηm := hη.isMarkedRandomMeasure
  have hηpred := isPredictableMeasure_of_isCompensatorMeasure hη
  have hadapted := isAdaptedMeasure_of_isCompensatorMeasure hη
  have hint := isLocallyIntegrableMeasure_singlePointMeasure (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
  have hiff := (isCompensatorMeasure_iff_lintegral_eq (𝓕 := 𝓕) (P := P)
    (ξ := singlePointMeasure τ χ) (η := η) h𝓕 hη.source hadapted hint hηm hηpred).mp hη
  have hleft : ∀ ω, markedLIntegral W (singlePointMeasure τ χ) ω = 0 := by
    intro ω
    unfold markedLIntegral
    by_cases htop : τ ω = ⊤
    · have hzero : singlePointMeasure τ χ ω = 0 := by
        unfold singlePointMeasure
        rw [ite_eq_left htop]
      simp [hzero]
    · let r : ℝ≥0 := (τ ω).untopD 0
      have hr : (r : WithTop ℝ≥0) = τ ω := by
        cases h : τ ω with
        | top => exact absurd h htop
        | coe y =>
          dsimp [r]
          rw [h]
          exact congrArg (fun z : ℝ≥0 => (z : WithTop ℝ≥0)) (WithTop.untopD_coe 0 y)
      have hdirac : singlePointMeasure τ χ ω = Measure.dirac (r, χ ω) := by
        unfold singlePointMeasure
        rw [ite_eq_right htop]
      have hmeasW : Measurable fun p : ℝ≥0 × S => W p.1 ω p.2 := by
        have hfun : (fun p : ℝ≥0 × S => W p.1 ω p.2) =
            (Prod.fst ⁻¹' Set.Ioi r).indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext p
          simp only [W]
          rw [← hr]
          by_cases h : r < p.1
          · have hmem : p ∈ Prod.fst ⁻¹' Set.Ioi r := h
            rw [Set.indicator_of_mem hmem, ite_eq_left (WithTop.coe_lt_coe.mpr h)]
          · have hmem : p ∉ Prod.fst ⁻¹' Set.Ioi r := h
            rw [Set.indicator_of_notMem hmem,
              ite_eq_right (fun hh => h (WithTop.coe_lt_coe.mp hh))]
        rw [hfun]
        exact measurable_const.indicator (measurable_fst measurableSet_Ioi)
      rw [hdirac, lintegral_dirac' _ hmeasW]
      simp only [W]
      rw [← hr]
      exact ite_eq_right (lt_irrefl _)
  have hright : ∀ ω, markedLIntegral W η ω = η ω {p | τ ω < p.1} := by
    intro ω
    unfold markedLIntegral
    by_cases htop : τ ω = ⊤
    · have hfun : (fun p : ℝ≥0 × S => W p.1 ω p.2) = fun _ => (0 : ℝ≥0∞) := by
        funext p
        simp only [W]
        rw [htop]
        exact ite_eq_right (not_lt_of_ge le_top)
      rw [hfun, lintegral_zero]
      have hset : {p : ℝ≥0 × S | τ ω < p.1} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [htop]
        exact not_lt_of_ge le_top
      rw [hset, measure_empty]
    · let r : ℝ≥0 := (τ ω).untopD 0
      have hr : (r : WithTop ℝ≥0) = τ ω := by
        cases h : τ ω with
        | top => exact absurd h htop
        | coe y =>
          dsimp [r]
          rw [h]
          exact congrArg (fun z : ℝ≥0 => (z : WithTop ℝ≥0)) (WithTop.untopD_coe 0 y)
      have hfun : (fun p : ℝ≥0 × S => W p.1 ω p.2) =
          (Prod.fst ⁻¹' Set.Ioi r).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext p
        simp only [W]
        rw [← hr]
        by_cases h : r < p.1
        · have hmem : p ∈ Prod.fst ⁻¹' Set.Ioi r := h
          rw [Set.indicator_of_mem hmem, ite_eq_left (WithTop.coe_lt_coe.mpr h)]
        · have hmem : p ∉ Prod.fst ⁻¹' Set.Ioi r := h
          rw [Set.indicator_of_notMem hmem,
            ite_eq_right (fun hh => h (WithTop.coe_lt_coe.mp hh))]
      have hset : {p : ℝ≥0 × S | τ ω < p.1} = Prod.fst ⁻¹' Set.Ioi r := by
        ext p
        rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, ← hr]
        exact WithTop.coe_lt_coe
      rw [hfun, hset]
      simp only [lintegral_indicator (measurable_fst measurableSet_Ioi), setLIntegral_one]
  have heq := hiff W hW
  have hzero_int : ∫⁻ ω, η ω {p | τ ω < p.1} ∂P = 0 := by
    have hcongr : ∫⁻ ω, markedLIntegral W η ω ∂P =
        ∫⁻ ω, η ω {p | τ ω < p.1} ∂P := lintegral_congr hright
    rw [← hcongr, ← heq]
    simp [hleft]
  have hmeas : Measurable fun ω => η ω {p | τ ω < p.1} := by
    have h := measurable_markedLIntegral hηm hW
    simpa only [hright] using h
  exact (lintegral_eq_zero_iff hmeas).mp hzero_int

end SupportMeasurable

section TargetIIV

open scoped ENNReal NNReal Topology

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
  {η ζ : Ω → Measure (ℝ≥0 × S)}

private lemma antitone_survivalProcess_of_measure_univ_le_one {ζ : Ω → Measure (ℝ≥0 × S)} (ω : Ω)
    (hle : ζ ω Set.univ ≤ 1) :
    Antitone (fun t => survivalProcess ζ t ω) := by
  intro s t hst
  have hsub : Set.Ioc 0 s ×ˢ (Set.univ : Set S) ⊆ Set.Ioc 0 t ×ˢ (Set.univ : Set S) :=
    Set.prod_mono_left (Set.Ioc_subset_Ioc_right hst)
  have hmeas := measure_mono hsub (μ := ζ ω)
  have hne : ζ ω (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono (Set.subset_univ _) |>.trans hle)
  have h1 : (ζ ω (Set.Ioc 0 s ×ˢ (Set.univ : Set S))).toReal ≤
      (ζ ω (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal :=
    ENNReal.toReal_mono hne hmeas
  simp only [survivalProcess, markProcess]
  linarith

/-- [kallenberg2021], Theorem 10.24 (ii): almost surely, for all `t`,
`Z_t = exp (-η̄^c_t) ∏_{s ≤ t} (1 - Δη̄_s)`, where `η̄^c` is the diffuse part of `η̄ = η (· × S)`.
The product is over all `s ∈ (0, t]`; at most countably many factors differ from `1`, and it
converges unconditionally. One factor may be `0`, and then the product is `0`. -/
theorem ae_survivalProcess_eq_exp_mul_tprod
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Multipliable (fun s : Set.Ioc (0 : ℝ≥0) t ↦ 1 - ((η ω).fst {(s : ℝ≥0)}).toReal) ∧
      survivalProcess ζ t ω = Real.exp (-((η ω).fst (Set.Ioc 0 t \ Measure.atoms (η ω).fst)).toReal) *
        ∏' s : Set.Ioc (0 : ℝ≥0) t, (1 - ((η ω).fst {(s : ℝ≥0)}).toReal) := by
  filter_upwards [ae_eq_weightedMeasure_and_unique hη hζ, ae_compensatorMeasure_univ_lt_top hη]
    with ω hdata hfin
  haveI : IsFiniteMeasure (η ω) := ⟨hfin⟩
  haveI : IsFiniteMeasure (η ω).fst := inferInstance
  intro t
  exact linearSolution_eq_exp_mul_tprod (a := (η ω).fst) (z := fun t => survivalProcess ζ t ω)
    hdata.2.1 hdata.2.2.1 t

/-- [kallenberg2021], Theorem 10.24 (v): `Y = Z⁻¹` satisfies `dY_t = Y_t dη̄_t` on `{Z_t > 0}`, in
integrated form: almost surely, for all `t` with `Z_t > 0`, `Y_t = 1 + ∫_{(0, t]} Y_s dη̄_s`. The
integrand is the current value `Y_s`, not `Y_{s-}`. As `Z` is non-increasing, `Z_s > 0` for all
`s ≤ t`. -/
theorem ae_inv_survivalProcess_eq
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < survivalProcess ζ t ω →
      IntegrableOn (fun s ↦ (survivalProcess ζ s ω)⁻¹) (Set.Ioc 0 t) (η ω).fst ∧
        (survivalProcess ζ t ω)⁻¹ = 1 + ∫ s in Set.Ioc 0 t, (survivalProcess ζ s ω)⁻¹ ∂(η ω).fst := by
  filter_upwards [ae_eq_weightedMeasure_and_unique hη hζ, ae_compensatorMeasure_univ_lt_top hη,
    hζ.measure_univ_le_one] with ω hdata hfin hle
  haveI : IsFiniteMeasure (η ω) := ⟨hfin⟩
  haveI : IsFiniteMeasure (η ω).fst := inferInstance
  have hanti : Antitone (fun t => survivalProcess ζ t ω) :=
    antitone_survivalProcess_of_measure_univ_le_one ω hle
  intro t ht
  exact inv_linearSolution_eq (a := (η ω).fst) (z := fun t => survivalProcess ζ t ω)
    hdata.2.1 hanti hdata.2.2.1 ht

end TargetIIV

section Positivity

variable {a : Measure ℝ≥0} [IsFiniteMeasure a]

private lemma measurableSet_atoms : MeasurableSet (Measure.atoms a) :=
  (countable_atoms a).measurableSet

private lemma discount_leftLim_pos_of_lt_one
    {z : ℝ≥0 → ℝ} (hz : IsCadlag z)
    (hz_eq : ∀ t, z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a)
    {t0 : ℝ≥0} (hlt : ∀ s, s < t0 → a {s} < 1) :
    0 < Function.leftLim z t0 := by
  by_cases ht0 : t0 = 0
  · subst t0
    have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
    rw [leftLim_eq_of_isBot (f := z) (a := 0) hbot]
    have hz0 : z 0 = 1 := by simpa using hz_eq 0
    rw [hz0]
    norm_num
  · have ht0pos : 0 < t0 := pos_iff_ne_zero.mpr ht0
    let a' : Measure ℝ≥0 := a.restrict (Set.Iio t0)
    haveI : IsFiniteMeasure a' := inferInstance
    have hlt' : ∀ s, a' {s} < 1 := by
      intro s
      by_cases hs : s < t0
      · have hsub : ({s} : Set ℝ≥0) ⊆ Set.Iio t0 := by
          intro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hs
        rw [Measure.restrict_apply (measurableSet_singleton s),
          Set.inter_eq_self_of_subset_left hsub]
        exact hlt s hs
      · have hempty : ({s} : Set ℝ≥0) ∩ Set.Iio t0 = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Iio, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro hx hxlt
          exact hs (by rw [← hx]; exact hxlt)
        rw [Measure.restrict_apply (measurableSet_singleton s), hempty, measure_empty]
        exact zero_lt_one
    obtain ⟨z', -, -, -, y', hy'cad, hy'eq, -, -⟩ := exists_linearSolution a'
    obtain ⟨c, hcpos, hc⟩ := exists_pos_forall_le_linearSolution (a := a') hy'cad hy'eq hlt'
    have hEq : ∀ t, t < t0 → y' t = z t := by
      intro t ht
      have hz_prod := linearSolution_eq_exp_mul_tprod (a := a) hz hz_eq t
      have hy_prod := linearSolution_eq_exp_mul_tprod (a := a') hy'cad hy'eq t
      rw [hz_prod.2, hy_prod.2]
      congr 1
      · congr 1
        have hIoc_sub : Set.Ioc (0 : ℝ≥0) t ⊆ Set.Iio t0 := by
          intro s hs; exact lt_of_le_of_lt hs.2 ht
        have hEqOn : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t, a' {s} = a {s} := by
          intro s hs
          have hslt : s < t0 := lt_of_le_of_lt hs.2 ht
          rw [Measure.restrict_apply (measurableSet_singleton s),
            Set.inter_eq_self_of_subset_left (by
              intro x hx
              rw [Set.mem_singleton_iff] at hx
              rw [Set.mem_Iio, hx]
              exact hslt)]
        have hset : Set.Ioc (0 : ℝ≥0) t \ Measure.atoms a' =
            Set.Ioc (0 : ℝ≥0) t \ Measure.atoms a := by
          ext s
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Measure.atoms]
          constructor
          · rintro ⟨hs, hnot⟩
            refine ⟨hs, ?_⟩
            intro hpos
            exact hnot (by rw [hEqOn s hs]; exact hpos)
          · rintro ⟨hs, hnot⟩
            refine ⟨hs, ?_⟩
            intro hpos
            exact hnot (by rw [← hEqOn s hs]; exact hpos)
        rw [hset]
        have hmeasS : MeasurableSet (Set.Ioc (0 : ℝ≥0) t \ Measure.atoms a) :=
          measurableSet_Ioc.diff (measurableSet_atoms (a := a))
        rw [Measure.restrict_apply hmeasS,
          Set.inter_eq_self_of_subset_left (fun s hs => hIoc_sub hs.1)]
      · refine tprod_congr fun s => ?_
        have hse : (s : ℝ≥0) ∈ Set.Ioc (0 : ℝ≥0) t := s.2
        have hslt : (s : ℝ≥0) < t0 := lt_of_le_of_lt hse.2 ht
        have h1 : a' {(s : ℝ≥0)} = a {(s : ℝ≥0)} := by
          rw [Measure.restrict_apply (measurableSet_singleton _),
            Set.inter_eq_self_of_subset_left (by
              intro x hx
              rw [Set.mem_singleton_iff] at hx
              rw [Set.mem_Iio, hx]
              exact hslt)]
        rw [h1]
    have hbound : ∀ t, t < t0 → c ≤ z t := by
      intro t ht
      rw [← hEq t ht]
      exact hc t
    have hne : (𝓝[<] t0).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0pos⟩
    refine lt_of_lt_of_le hcpos ?_
    refine ge_of_tendsto (hz.tendsto_nhdsLT_leftLim t0) ?_
    filter_upwards [Ioo_mem_nhdsLT ht0pos] with s hs
    exact hbound s hs.2

end Positivity

section TargetIV

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
  {η ζ : Ω → Measure (ℝ≥0 × S)}

/-- [kallenberg2021], Theorem 10.24 (iv): almost surely, `Z` is non-increasing and `≥ 0`, and
`Z_{τ-} > 0`. This includes the event `{τ = ∞}`, where `Z_{τ-}` is the limit `Z_∞`. -/
theorem ae_antitone_survivalProcess
    (h𝓕 : 𝓕.IsCompleteFor P) (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) :
    ∀ᵐ ω ∂P, Antitone (fun t ↦ survivalProcess ζ t ω) ∧ (∀ t, 0 ≤ survivalProcess ζ t ω) ∧
      0 < survivalBefore ζ τ ω := by
  filter_upwards [ae_eq_weightedMeasure_and_unique hη hζ, ae_compensatorMeasure_univ_lt_top hη,
    hζ.measure_univ_le_one, ae_measure_singleton_lt_one h𝓕 hη, ae_compensator_measure_gt_tau_eq_zero h𝓕 hη]
    with ω hdata hfin hle hsing hηsupp
  have hanti : Antitone (fun t => survivalProcess ζ t ω) :=
    antitone_survivalProcess_of_measure_univ_le_one (ζ := ζ) ω hle
  have hnonneg : ∀ t, 0 ≤ survivalProcess ζ t ω :=
    survivalProcess_nonneg_of_measure_univ_le_one (ζ := ζ) ω hle
  have hζfin : ζ ω Set.univ < ∞ := hle.trans_lt ENNReal.one_lt_top
  have hζzero : ζ ω ({0} ×ˢ (Set.univ : Set S)) = 0 :=
    hζ.isMarkedRandomMeasure.measure_zero ω
  have hcad := isCadlag_survivalProcess (τ := τ) (ζ := ζ) (ω := ω) hζfin hζzero
  refine ⟨hanti, hnonneg, ?_⟩
  haveI : IsFiniteMeasure (η ω) := ⟨hfin⟩
  haveI : IsFiniteMeasure (η ω).fst := inferInstance
  by_cases htop : τ ω = ⊤
  · rw [hcad.2.2.2.2 htop]
    have hlt : ∀ s : ℝ≥0, (η ω).fst {s} < 1 := by
      intro s
      refine (hsing s).1 ?_
      rw [htop]
      exact WithTop.coe_lt_top s
    obtain ⟨c, hcpos, hc⟩ :=
      exists_pos_forall_le_linearSolution (a := (η ω).fst)
        (z := fun t => survivalProcess ζ t ω) hdata.2.1 hdata.2.2.1 hlt
    refine lt_of_lt_of_le hcpos ?_
    refine ge_of_tendsto hcad.2.2.1 (Eventually.of_forall ?_)
    intro t
    exact hc t
  · let r : ℝ≥0 := (τ ω).untopD 0
    have hr : (r : WithTop ℝ≥0) = τ ω := by
      cases h : τ ω with
      | top => exact absurd h htop
      | coe y =>
        dsimp [r]
        rw [h]
        exact congrArg (fun z : ℝ≥0 => (z : WithTop ℝ≥0)) (WithTop.untopD_coe 0 y)
    rw [hcad.2.2.2.1 r hr.symm, ← hcad.2.1 r]
    refine discount_leftLim_pos_of_lt_one (a := (η ω).fst)
      (z := fun t => survivalProcess ζ t ω) hdata.2.1 hdata.2.2.1 ?_
    intro s hs
    apply (hsing s).1
    rw [← hr]
    exact WithTop.coe_lt_coe.mpr hs

end TargetIV

section SolutionData

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}

private structure DiscountSolutionData (a : Measure ℝ≥0) where
  z : ℕ → ℝ≥0 → ℝ
  y : ℝ≥0 → ℝ
  z0 : z 0 = fun _ => 1
  zsucc : ∀ n t, z (n + 1) t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim (z n) s ∂a
  zcad : ∀ n, IsCadlag (z n)
  ycad : IsCadlag y
  yeq : ∀ t, y t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim y s ∂a
  ytend : ∀ t, Tendsto (fun n => z n t) atTop (𝓝 (y t))
  ylefttend : ∀ t, Tendsto (fun n => Function.leftLim (z n) t) atTop (𝓝 (Function.leftLim y t))

private noncomputable def discountSolData (a : Measure ℝ≥0) [IsFiniteMeasure a] :
    DiscountSolutionData a := by
  classical
  let h := exists_linearSolution a
  let z : ℕ → ℝ≥0 → ℝ := Classical.choose h
  have hzspec := Classical.choose_spec h
  let hy : ∃ y : ℝ≥0 → ℝ, IsCadlag y ∧
      (∀ t, y t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim y s ∂a) ∧
        (∀ t, Tendsto (fun n => z n t) atTop (𝓝 (y t))) ∧
          ∀ t, Tendsto (fun n => Function.leftLim (z n) t) atTop (𝓝 (Function.leftLim y t)) :=
    hzspec.2.2.2
  let y : ℝ≥0 → ℝ := Classical.choose hy
  have hyspec := Classical.choose_spec hy
  exact { z := z, y := y, z0 := hzspec.1, zsucc := hzspec.2.1, zcad := hzspec.2.2.1,
          ycad := hyspec.1, yeq := hyspec.2.1, ytend := hyspec.2.2.1,
          ylefttend := hyspec.2.2.2 }

open Classical in
private noncomputable def discountA (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S)) (ω : Ω) :
    Measure ℝ≥0 :=
  if ω ∈ N then 0 else (η ω).fst

private lemma discount_a_fin (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) :
    discountA N η ω Set.univ < ∞ := by
  classical
  by_cases h : ω ∈ N
  · simp [discountA, h]
  · simp only [discountA, h, ite_false]
    rw [Measure.fst_univ]
    exact hfin ω h

private noncomputable def discountData (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) :
    DiscountSolutionData (discountA N η ω) :=
  letI : IsFiniteMeasure (discountA N η ω) := ⟨discount_a_fin N η hfin ω⟩
  discountSolData (discountA N η ω)

end SolutionData

section ZBound

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}

private noncomputable def discountZ (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) : ℕ → ℝ≥0 → ℝ :=
  (discountData N η hfin ω).z

private noncomputable def discountY (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) : ℝ≥0 → ℝ :=
  (discountData N η hfin ω).y

private lemma discount_z_zero (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) :
    discountZ N η hfin ω 0 = fun _ => 1 :=
  (discountData N η hfin ω).z0

private lemma discount_z_succ (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) (n : ℕ) (t : ℝ≥0) :
    discountZ N η hfin ω (n + 1) t =
      1 - ∫ s in Set.Ioc 0 t, Function.leftLim (discountZ N η hfin ω n) s
        ∂(discountA N η ω) :=
  (discountData N η hfin ω).zsucc n t

private lemma discount_z_cadlag (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) (n : ℕ) :
    IsCadlag (discountZ N η hfin ω n) :=
  (discountData N η hfin ω).zcad n

private lemma discount_y_cadlag (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) :
    IsCadlag (discountY N η hfin ω) :=
  (discountData N η hfin ω).ycad

private lemma discount_y_eq (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) (t : ℝ≥0) :
    discountY N η hfin ω t =
      1 - ∫ s in Set.Ioc 0 t, Function.leftLim (discountY N η hfin ω) s
        ∂(discountA N η ω) :=
  (discountData N η hfin ω).yeq t

private lemma discount_y_tendsto (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun n => discountZ N η hfin ω n t) atTop (𝓝 (discountY N η hfin ω t)) :=
  (discountData N η hfin ω).ytend t

private noncomputable def discountBound (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S)) (n : ℕ) :
    Ω → ℝ :=
  match n with
  | 0 => fun _ => 1
  | n + 1 => fun ω => 1 + discountBound N η n ω * (discountA N η ω).real Set.univ

private lemma discount_bound_nonneg (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S)) (n : ℕ) (ω : Ω) :
    0 ≤ discountBound N η n ω := by
  induction n with
  | zero => simp [discountBound]
  | succ n ih =>
    simp only [discountBound]
    have hreal : 0 ≤ (discountA N η ω).real Set.univ := measureReal_nonneg
    positivity

private lemma discount_z_abs_le_bound (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) :
    ∀ n t, |discountZ N η hfin ω n t| ≤ discountBound N η n ω := by
  intro n
  induction n with
  | zero =>
    intro t
    have h0 := discount_z_zero N η hfin ω
    simp [h0, discountBound]
  | succ n ih =>
    haveI : IsFiniteMeasure (discountA N η ω) := ⟨discount_a_fin N η hfin ω⟩
    have hleft_bound : ∀ s, |Function.leftLim (discountZ N η hfin ω n) s| ≤
        discountBound N η n ω := by
      exact abs_leftLim_le_of_abs_le (discount_z_cadlag N η hfin ω n) ih
    intro t
    have hsucc := discount_z_succ N η hfin ω n t
    have hB := discount_bound_nonneg N η n ω
    have hIbound : |∫ s in Set.Ioc 0 t, Function.leftLim (discountZ N η hfin ω n) s
        ∂(discountA N η ω)| ≤ discountBound N η n ω * (discountA N η ω).real Set.univ := by
      have hnorm := norm_integral_le_of_norm_le_const
        (μ := (discountA N η ω).restrict (Set.Ioc 0 t))
        (f := fun s => Function.leftLim (discountZ N η hfin ω n) s)
        (C := discountBound N η n ω)
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun s _ => by
          rw [Real.norm_eq_abs]
          exact hleft_bound s))
      rw [Real.norm_eq_abs] at hnorm
      refine hnorm.trans ?_
      apply mul_le_mul_of_nonneg_left _ hB
      simpa [Measure.real, Measure.restrict_apply] using
        measureReal_mono (μ := discountA N η ω) (Set.subset_univ (Set.Ioc 0 t))
    rw [hsucc, discountBound]
    have htri := abs_sub (1 : ℝ) (∫ s in Set.Ioc 0 t,
      Function.leftLim (discountZ N η hfin ω n) s ∂(discountA N η ω))
    -- |1 - I| ≤ |1| + |I|
    calc |1 - (∫ s in Set.Ioc 0 t, Function.leftLim (discountZ N η hfin ω n) s
            ∂(discountA N η ω))|
        = |(1 : ℝ) - (∫ s in Set.Ioc 0 t, Function.leftLim (discountZ N η hfin ω n) s
            ∂(discountA N η ω))| := rfl
      _ ≤ |(1 : ℝ)| + |∫ s in Set.Ioc 0 t, Function.leftLim (discountZ N η hfin ω n) s
            ∂(discountA N η ω)| := by
          exact abs_sub (1 : ℝ) (∫ s in Set.Ioc 0 t,
            Function.leftLim (discountZ N η hfin ω n) s ∂(discountA N η ω))
      _ ≤ 1 + discountBound N η n ω * (discountA N η ω).real Set.univ := by
          rw [abs_one]
          linarith [hIbound]

end ZBound

section PredictableInduction

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

private lemma measurableSet_predictable_univ_prod_of_zero {N : Set Ω}
    (hN : MeasurableSet[𝓕 0] N) :
    MeasurableSet[𝓕.predictable] {q : ℝ≥0 × Ω | q.2 ∈ N} := by
  have h1 : MeasurableSet[𝓕.predictable] (({⊥} : Set ℝ≥0) ×ˢ N) :=
    measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕) hN
  have h2 : MeasurableSet[𝓕.predictable] (Set.Ioi (⊥ : ℝ≥0) ×ˢ N) :=
    measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := (⊥ : ℝ≥0)) hN
  have hunion : {q : ℝ≥0 × Ω | q.2 ∈ N} =
      (({⊥} : Set ℝ≥0) ×ˢ N) ∪ (Set.Ioi (⊥ : ℝ≥0) ×ˢ N) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi]
    constructor
    · intro hq
      by_cases ht : q.1 = ⊥
      · exact Or.inl ⟨ht, hq⟩
      · exact Or.inr ⟨lt_of_le_of_ne bot_le (Ne.symm ht), hq⟩
    · rintro (⟨_, hq⟩ | ⟨_, hq⟩) <;> exact hq
  rw [hunion]
  exact h1.union h2

open Classical in
private lemma isPredictableOnMarks_ofReal_max_zero_off_set {N : Set Ω}
    {f : (ℝ≥0 × Ω) → ℝ} (hf : Measurable[𝓕.predictable] f)
    (hN : MeasurableSet[𝓕 0] N) :
    IsPredictableOnMarks 𝓕 (fun t ω (_ : S) =>
      if ω ∈ N then 0 else ENNReal.ofReal (max (f (t, ω)) 0)) := by
  have hset := measurableSet_predictable_univ_prod_of_zero (𝓕 := 𝓕) hN
  have hbase : Measurable[𝓕.predictable] (fun q : ℝ≥0 × Ω =>
      if q.2 ∈ N then (0 : ℝ≥0∞) else ENNReal.ofReal (max (f q) 0)) := by
    refine Measurable.ite (p := fun q : ℝ≥0 × Ω => q.2 ∈ N) hset measurable_const ?_
    have hmax : Measurable[𝓕.predictable] (fun q : ℝ≥0 × Ω => max (f q) 0) :=
      hf.max measurable_const
    exact ENNReal.measurable_ofReal.comp hmax
  have hfst : Measurable[𝓕.predictable.prod (inferInstance : MeasurableSpace S), 𝓕.predictable]
      (Prod.fst : (ℝ≥0 × Ω) × S → ℝ≥0 × Ω) := measurable_fst
  exact hbase.comp hfst

open Classical in
private lemma weightedMeasure_apply_prod_univ_of_nonneg
    (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S)) {L : ℝ≥0 → ℝ} {B : ℝ}
    (ω : Ω) (hω : ω ∉ N) (A : Set ℝ≥0) (hA : MeasurableSet A)
    (hL_meas : Measurable L) (hL_nonneg : ∀ s, 0 ≤ L s)
    (hL_le : ∀ s, L s ≤ B) (hB : 0 ≤ B)
    (hηfin : η ω Set.univ < ∞) :
    weightedMeasure (fun s ω' (_ : S) => if ω' ∈ N then 0 else ENNReal.ofReal (L s)) η ω
        (A ×ˢ (Set.univ : Set S)) =
      ENNReal.ofReal (∫ s in A, L s ∂(η ω).fst) := by
  classical
  haveI : IsFiniteMeasure (η ω) := ⟨hηfin⟩
  haveI : IsFiniteMeasure (η ω).fst := inferInstance
  let G : ℝ≥0 → ℝ≥0∞ := fun s => ENNReal.ofReal (L s)
  let F : ℝ≥0 × S → ℝ≥0∞ := fun p => G p.1
  have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp hL_meas
  have hstep1 : weightedMeasure (fun s ω' (_ : S) => if ω' ∈ N then 0 else ENNReal.ofReal (L s))
      η ω (A ×ˢ (Set.univ : Set S)) =
      ∫⁻ p in A ×ˢ (Set.univ : Set S), F p ∂η ω := by
    rw [weightedMeasure, withDensity_apply _ (hA.prod MeasurableSet.univ)]
    refine setLIntegral_congr_fun (hA.prod MeasurableSet.univ) ?_
    intro p _
    simp [F, G, hω]
  have hstep2 : (∫⁻ p in A ×ˢ (Set.univ : Set S), F p ∂η ω) =
      ∫⁻ s in A, G s ∂(η ω).fst := by
    rw [Measure.fst, setLIntegral_map hA hG_meas measurable_fst]
    have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set S) := by
      ext p; simp
    rw [hpre]
  have hint : IntegrableOn L A (η ω).fst := by
    refine IntegrableOn.of_bound (measure_lt_top (η ω).fst _) hL_meas.aestronglyMeasurable B ?_
    exact ae_restrict_of_forall_mem hA (fun s _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hL_nonneg s)]
      exact hL_le s)
  have hof : ENNReal.ofReal (∫ s in A, L s ∂(η ω).fst) =
      ∫⁻ s in A, G s ∂(η ω).fst := by
    simpa [G] using (ofReal_integral_eq_lintegral_ofReal (μ := (η ω).fst.restrict A)
      hint (Eventually.of_forall hL_nonneg))
  rw [hstep1, hstep2, ← hof]

end PredictableInduction

section WeightedStep

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

private noncomputable def discountL (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Function.leftLim (discountZ N η hfin ω n) t

private noncomputable def discountLp (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  max (discountL N η hfin n t ω) 0

private noncomputable def discountLm (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  max (-(discountL N η hfin n t ω)) 0

open Classical in
private noncomputable def discountWp (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (n : ℕ) : ℝ≥0 → Ω → S → ℝ≥0∞ :=
  fun t ω _ => if ω ∈ N then 0 else ENNReal.ofReal (discountLp N η hfin n t ω)

open Classical in
private noncomputable def discountWm (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (n : ℕ) : ℝ≥0 → Ω → S → ℝ≥0∞ :=
  fun t ω _ => if ω ∈ N then 0 else ENNReal.ofReal (discountLm N η hfin n t ω)

private lemma discount_leftLim_abs_le_bound (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) (n : ℕ) (s : ℝ≥0) :
    |discountL N η hfin n s ω| ≤ discountBound N η n ω := by
  exact abs_leftLim_le_of_abs_le (discount_z_cadlag N η hfin ω n)
    (discount_z_abs_le_bound N η hfin ω n) s

private lemma discount_Lp_le_bound (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) (n : ℕ) (s : ℝ≥0) :
    discountLp N η hfin n s ω ≤ discountBound N η n ω := by
  have h := discount_leftLim_abs_le_bound N η hfin ω n s
  have hB := discount_bound_nonneg N η n ω
  simp only [discountLp]
  rw [max_le_iff]
  exact ⟨le_trans (le_abs_self _) h, hB⟩

private lemma discount_Lm_le_bound (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) (n : ℕ) (s : ℝ≥0) :
    discountLm N η hfin n s ω ≤ discountBound N η n ω := by
  have h := discount_leftLim_abs_le_bound N η hfin ω n s
  have hB := discount_bound_nonneg N η n ω
  simp only [discountLm]
  rw [max_le_iff]
  refine ⟨?_, hB⟩
  have h2 : -discountL N η hfin n s ω ≤ |discountL N η hfin n s ω| := neg_le_abs _
  exact le_trans h2 h

private lemma discount_L_eq_sub (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (n : ℕ) (s : ℝ≥0) (ω : Ω) :
    discountL N η hfin n s ω = discountLp N η hfin n s ω - discountLm N η hfin n s ω := by
  simp only [discountLp, discountLm]
  by_cases h : 0 ≤ discountL N η hfin n s ω
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · have hlt : discountL N η hfin n s ω < 0 := lt_of_not_ge h
    rw [max_eq_right (le_of_lt hlt), max_eq_left (by linarith)]
    ring

private lemma discount_measurable_L {N : Set Ω} {η : Ω → Measure (ℝ≥0 × S)}
    {hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞} {n : ℕ}
    (hL : Measurable[𝓕.predictable] (Function.uncurry fun t ω =>
      discountZ N η hfin ω n t)) :
    Measurable[𝓕.predictable] (Function.uncurry fun t ω => discountL N η hfin n t ω) := by
  have hstrong : IsStronglyPredictable 𝓕 (fun t ω => discountZ N η hfin ω n t) :=
    hL.stronglyMeasurable
  have hcad : ∀ ω, IsCadlag fun t => discountZ N η hfin ω n t :=
    fun ω => discount_z_cadlag N η hfin ω n
  simpa [discountL] using measurable_leftLim_of_isStronglyPredictable hstrong hcad

private lemma weightedMeasure_congr {η : Ω → Measure (ℝ≥0 × S)}
    {V W : ℝ≥0 → Ω → S → ℝ≥0∞} {ω : Ω}
    (h : ∀ t s, V t ω s = W t ω s) :
    weightedMeasure V η ω = weightedMeasure W η ω := by
  unfold weightedMeasure
  congr 1
  funext p
  exact h p.1 p.2

open Classical in
private lemma discount_z_succ_eq_weighted
    (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (n : ℕ)
    (hL : Measurable[𝓕.predictable] (Function.uncurry fun t ω =>
      discountZ N η hfin ω n t))
    (hN : MeasurableSet[𝓕 0] N) :
    ∀ t ω, discountZ N η hfin ω (n + 1) t =
      1 - ((weightedMeasure (discountWp N η hfin n) η ω
            (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal -
          (weightedMeasure (discountWm N η hfin n) η ω
            (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal) := by
  intro t ω
  by_cases hω : ω ∈ N
  · have ha0 : discountA N η ω = 0 := by
      simp [discountA, hω]
    rw [discount_z_succ, ha0]
    have hWp0 : weightedMeasure (discountWp N η hfin n) η ω
        (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) = 0 := by
      have hV : ∀ s x, discountWp N η hfin n s ω x = (0 : ℝ≥0∞) := by
        intro s x
        simp [discountWp, hω]
      rw [weightedMeasure_congr (η := η) (ω := ω) (W := fun _ _ _ => (0 : ℝ≥0∞)) hV]
      have hzero : (η ω).withDensity (fun _ : ℝ≥0 × S => (0 : ℝ≥0∞)) = 0 := by
        simp
      rw [weightedMeasure, hzero]
      simp
    have hWm0 : weightedMeasure (discountWm N η hfin n) η ω
        (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) = 0 := by
      have hV : ∀ s x, discountWm N η hfin n s ω x = (0 : ℝ≥0∞) := by
        intro s x
        simp [discountWm, hω]
      rw [weightedMeasure_congr (η := η) (ω := ω) (W := fun _ _ _ => (0 : ℝ≥0∞)) hV]
      have hzero : (η ω).withDensity (fun _ : ℝ≥0 × S => (0 : ℝ≥0∞)) = 0 := by
        simp
      rw [weightedMeasure, hzero]
      simp
    rw [hWp0, hWm0]
    simp [integral_zero_measure]
  · have ha : discountA N η ω = (η ω).fst := by
      simp [discountA, hω]
    have hfinω : η ω Set.univ < ∞ := hfin ω hω
    haveI : IsFiniteMeasure (η ω) := ⟨hfinω⟩
    haveI : IsFiniteMeasure (η ω).fst := inferInstance
    have hLL := discount_measurable_L (𝓕 := 𝓕) (N := N) (η := η) (hfin := hfin) (n := n) hL
    have hLfixed : Measurable fun s : ℝ≥0 => discountL N η hfin n s ω :=
      measurable_apply_of_measurable_predictable (𝓕 := 𝓕) hLL ω
    have hB := discount_bound_nonneg N η n ω
    have hLp_meas : Measurable fun s : ℝ≥0 => discountLp N η hfin n s ω :=
      (hLfixed.max measurable_const)
    have hLm_meas : Measurable fun s : ℝ≥0 => discountLm N η hfin n s ω :=
      ((hLfixed.neg).max measurable_const)
    have hLp_nonneg : ∀ s, 0 ≤ discountLp N η hfin n s ω := fun s => le_max_right _ _
    have hLm_nonneg : ∀ s, 0 ≤ discountLm N η hfin n s ω := fun s => le_max_right _ _
    have hLp_le : ∀ s, discountLp N η hfin n s ω ≤ discountBound N η n ω :=
      fun s => discount_Lp_le_bound N η hfin ω n s
    have hLm_le : ∀ s, discountLm N η hfin n s ω ≤ discountBound N η n ω :=
      fun s => discount_Lm_le_bound N η hfin ω n s
    have hL_abs := discount_leftLim_abs_le_bound N η hfin ω n
    have hL_meas : Measurable fun s : ℝ≥0 => discountL N η hfin n s ω := hLfixed
    have hintLp : IntegrableOn (fun s : ℝ≥0 => discountLp N η hfin n s ω)
        (Set.Ioc 0 t) (η ω).fst := by
      refine IntegrableOn.of_bound (measure_lt_top (η ω).fst _) hLp_meas.aestronglyMeasurable
        (discountBound N η n ω) ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioc (fun s _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hLp_nonneg s)]
        exact hLp_le s)
    have hintLm : IntegrableOn (fun s : ℝ≥0 => discountLm N η hfin n s ω)
        (Set.Ioc 0 t) (η ω).fst := by
      refine IntegrableOn.of_bound (measure_lt_top (η ω).fst _) hLm_meas.aestronglyMeasurable
        (discountBound N η n ω) ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioc (fun s _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hLm_nonneg s)]
        exact hLm_le s)
    have hInt_sub : ∫ s in Set.Ioc 0 t, discountL N η hfin n s ω ∂(η ω).fst =
        (∫ s in Set.Ioc 0 t, discountLp N η hfin n s ω ∂(η ω).fst) -
          ∫ s in Set.Ioc 0 t, discountLm N η hfin n s ω ∂(η ω).fst := by
      have hcongr : (fun s : ℝ≥0 => discountL N η hfin n s ω) =
          fun s => discountLp N η hfin n s ω - discountLm N η hfin n s ω := by
        funext s
        exact discount_L_eq_sub N η hfin n s ω
      rw [hcongr, integral_sub hintLp hintLm]
    have hWp_eq : weightedMeasure (discountWp N η hfin n) η ω
        (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) =
        ENNReal.ofReal (∫ s in Set.Ioc 0 t, discountLp N η hfin n s ω ∂(η ω).fst) := by
      have h := weightedMeasure_apply_prod_univ_of_nonneg N η
        (L := fun s : ℝ≥0 => discountLp N η hfin n s ω) (B := discountBound N η n ω)
        ω hω (Set.Ioc 0 t) measurableSet_Ioc hLp_meas hLp_nonneg hLp_le hB hfinω
      have hV : weightedMeasure (discountWp N η hfin n) η ω =
          weightedMeasure (fun s ω' (_ : S) =>
            if ω' ∈ N then 0 else ENNReal.ofReal (discountLp N η hfin n s ω)) η ω := by
        apply weightedMeasure_congr
        intro s x
        simp [discountWp, hω]
      rw [hV]
      exact h
    have hWm_eq : weightedMeasure (discountWm N η hfin n) η ω
        (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) =
        ENNReal.ofReal (∫ s in Set.Ioc 0 t, discountLm N η hfin n s ω ∂(η ω).fst) := by
      have h := weightedMeasure_apply_prod_univ_of_nonneg N η
        (L := fun s : ℝ≥0 => discountLm N η hfin n s ω) (B := discountBound N η n ω)
        ω hω (Set.Ioc 0 t) measurableSet_Ioc hLm_meas hLm_nonneg hLm_le hB hfinω
      have hV : weightedMeasure (discountWm N η hfin n) η ω =
          weightedMeasure (fun s ω' (_ : S) =>
            if ω' ∈ N then 0 else ENNReal.ofReal (discountLm N η hfin n s ω)) η ω := by
        apply weightedMeasure_congr
        intro s x
        simp [discountWm, hω]
      rw [hV]
      exact h
    have htoReal_p : (weightedMeasure (discountWp N η hfin n) η ω
        (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal =
        ∫ s in Set.Ioc 0 t, discountLp N η hfin n s ω ∂(η ω).fst := by
      rw [hWp_eq, ENNReal.toReal_ofReal (integral_nonneg hLp_nonneg)]
    have htoReal_m : (weightedMeasure (discountWm N η hfin n) η ω
        (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal =
        ∫ s in Set.Ioc 0 t, discountLm N η hfin n s ω ∂(η ω).fst := by
      rw [hWm_eq, ENNReal.toReal_ofReal (integral_nonneg hLm_nonneg)]
    rw [discount_z_succ, ha]
    change 1 - ∫ s in Set.Ioc 0 t, discountL N η hfin n s ω ∂(η ω).fst = _
    rw [hInt_sub, htoReal_p, htoReal_m]

end WeightedStep

section MeasurableZ

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}

private lemma discount_measurable_z (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hN : MeasurableSet[𝓕 0] N) :
    ∀ n : ℕ, Measurable[𝓕.predictable] (Function.uncurry fun t ω =>
      discountZ N η hfin ω n t) := by
  have hηm := hη.isMarkedRandomMeasure
  have hηpred := isPredictableMeasure_of_isCompensatorMeasure hη
  intro n
  induction n with
  | zero =>
    have hfun : (Function.uncurry fun t ω => discountZ N η hfin ω 0 t) =
        fun _ : ℝ≥0 × Ω => (1 : ℝ) := by
      funext q
      exact congrFun (discount_z_zero N η hfin q.2) q.1
    rw [hfun]
    exact measurable_const
  | succ n ih =>
    have hLL : Measurable[𝓕.predictable] (Function.uncurry fun t ω =>
        discountL N η hfin n t ω) :=
      discount_measurable_L (𝓕 := 𝓕) (N := N) (η := η) (hfin := hfin) (n := n) ih
    have hWp_pred : IsPredictableOnMarks 𝓕 (discountWp N η hfin n) := by
      have h := isPredictableOnMarks_ofReal_max_zero_off_set (𝓕 := 𝓕) (S := S) (Ω := Ω) (N := N)
        (f := Function.uncurry fun t ω => discountL N η hfin n t ω) hLL hN
      convert h using 1
      funext t ω s
      simp [discountWp, discountLp]
    have hWm_pred : IsPredictableOnMarks 𝓕 (discountWm N η hfin n) := by
      have hneg : Measurable[𝓕.predictable]
          (fun q : ℝ≥0 × Ω => -Function.uncurry (fun t ω => discountL N η hfin n t ω) q) :=
        hLL.neg
      have h := isPredictableOnMarks_ofReal_max_zero_off_set (𝓕 := 𝓕) (S := S) (Ω := Ω) (N := N)
        (f := fun q : ℝ≥0 × Ω => -Function.uncurry (fun t ω => discountL N η hfin n t ω) q)
        hneg hN
      convert h using 1
      funext t ω s
      simp [discountWm, discountLm]
    have hmeas_p := measurable_predictable_weightedMeasure (𝓕 := 𝓕)
      hηm hηpred hWp_pred (B := Set.univ) MeasurableSet.univ
    have hmeas_m := measurable_predictable_weightedMeasure (𝓕 := 𝓕)
      hηm hηpred hWm_pred (B := Set.univ) MeasurableSet.univ
    have hmeas_p_real : Measurable[𝓕.predictable] (fun q : ℝ≥0 × Ω =>
        (weightedMeasure (discountWp N η hfin n) η q.2
          (Set.Ioc 0 q.1 ×ˢ (Set.univ : Set S))).toReal) :=
      hmeas_p.ennreal_toReal
    have hmeas_m_real : Measurable[𝓕.predictable] (fun q : ℝ≥0 × Ω =>
        (weightedMeasure (discountWm N η hfin n) η q.2
          (Set.Ioc 0 q.1 ×ˢ (Set.univ : Set S))).toReal) :=
      hmeas_m.ennreal_toReal
    have hfun : (Function.uncurry fun t ω => discountZ N η hfin ω (n + 1) t) =
        fun q : ℝ≥0 × Ω => 1 -
          ((weightedMeasure (discountWp N η hfin n) η q.2
              (Set.Ioc 0 q.1 ×ˢ (Set.univ : Set S))).toReal -
            (weightedMeasure (discountWm N η hfin n) η q.2
              (Set.Ioc 0 q.1 ×ˢ (Set.univ : Set S))).toReal) := by
      funext q
      exact discount_z_succ_eq_weighted N η hfin n ih hN q.1 q.2
    rw [hfun]
    exact measurable_const.sub (hmeas_p_real.sub hmeas_m_real)

end MeasurableZ

section IntegralLimit

variable {a : Measure ℝ≥0} [IsFiniteMeasure a]

private lemma integral_Iio_eq_Ioo_of_bounded_of_no_atom_zero {g : ℝ≥0 → ℝ} (hgm : Measurable g)
    {C : ℝ} (hg : ∀ t, |g t| ≤ C) {t : ℝ≥0} (h0 : a {0} = 0) :
    (∫ s in Set.Iio t, g s ∂a) = ∫ s in Set.Ioo 0 t, g s ∂a := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  have hzero_ae : ∀ᵐ s ∂a, s ≠ (0 : ℝ≥0) := by
    rw [ae_iff]
    simpa using h0
  filter_upwards [hzero_ae] with s hs
  by_cases hst : s < t
  · have hs' : s ∈ Set.Iio t := hst
    have hs'' : s ∈ Set.Ioo 0 t := ⟨lt_of_le_of_ne zero_le (Ne.symm hs), hst⟩
    rw [Set.indicator_of_mem hs', Set.indicator_of_mem hs'']
  · have hs' : s ∉ Set.Iio t := hst
    have hs'' : s ∉ Set.Ioo 0 t := fun h => hst h.2
    rw [Set.indicator_of_notMem hs', Set.indicator_of_notMem hs'']

end IntegralLimit

section Construction

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}

open Classical in
private noncomputable def discountV (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) : ℝ≥0 → Ω → S → ℝ≥0∞ :=
  fun t ω _ => if ω ∈ N then 0 else
    ENNReal.ofReal (Function.leftLim (discountY N η hfin ω) t)

private noncomputable def discountZeta (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) : Ω → Measure (ℝ≥0 × S) :=
  weightedMeasure (discountV N η hfin) η

private lemma discount_y_zero (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω) :
    discountY N η hfin ω 0 = 1 := by
  rw [discount_y_eq]
  simp

private lemma discount_y_antitone_nonneg (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) {ω : Ω} (hω : ω ∉ N)
    (hle : ∀ s : ℝ≥0, (η ω).fst {s} ≤ 1) :
    Antitone (discountY N η hfin ω) ∧
      ∀ t, 0 ≤ discountY N η hfin ω t := by
  haveI : IsFiniteMeasure (discountA N η ω) := ⟨discount_a_fin N η hfin ω⟩
  have ha : discountA N η ω = (η ω).fst := by simp [discountA, hω]
  have hle' : ∀ s : ℝ≥0, discountA N η ω {s} ≤ 1 := by
    intro s; rw [ha]; exact hle s
  exact antitone_linearSolution (a := discountA N η ω)
    (z := discountY N η hfin ω) (discount_y_cadlag N η hfin ω)
    (discount_y_eq N η hfin ω) hle'

private lemma discount_y_leftLim_mem (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) (ω : Ω)
    (hanti : Antitone (discountY N η hfin ω))
    (hnonneg : ∀ t, 0 ≤ discountY N η hfin ω t) (t : ℝ≥0) :
    0 ≤ Function.leftLim (discountY N η hfin ω) t ∧
      Function.leftLim (discountY N η hfin ω) t ≤ 1 := by
  by_cases ht : t = 0
  · subst t
    have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
    rw [leftLim_eq_of_isBot (f := discountY N η hfin ω) (a := 0) hbot,
      discount_y_zero N η hfin ω]
    norm_num
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have hlim := (discount_y_cadlag N η hfin ω).tendsto_nhdsLT_leftLim t
    constructor
    · refine ge_of_tendsto hlim (Eventually.of_forall fun s => hnonneg s)
    · refine le_of_tendsto hlim (Eventually.of_forall fun s => ?_)
      rw [← discount_y_zero N η hfin ω]
      exact hanti (zero_le : (0 : ℝ≥0) ≤ s)

private lemma discount_leftLim_y_eq (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) {ω : Ω} (hω : ω ∉ N)
    (hL_meas : Measurable fun s : ℝ≥0 => Function.leftLim (discountY N η hfin ω) s)
    (hL_bound : ∀ s, |Function.leftLim (discountY N η hfin ω) s| ≤ 1)
    (h0 : (η ω).fst {0} = 0) (t : ℝ≥0) :
    Function.leftLim (discountY N η hfin ω) t =
      1 - ∫ s in Set.Iio t, Function.leftLim (discountY N η hfin ω) s ∂(η ω).fst := by
  haveI : IsFiniteMeasure (η ω) := ⟨hfin ω hω⟩
  haveI : IsFiniteMeasure (η ω).fst := inferInstance
  by_cases ht0 : t = 0
  · subst t
    have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
    rw [leftLim_eq_of_isBot (f := discountY N η hfin ω) (a := 0) hbot,
      discount_y_zero N η hfin ω]
    have hIio : Set.Iio (0 : ℝ≥0) = ∅ := by ext s; simp
    rw [hIio]
    simp
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have hlim_int : Tendsto (fun r => ∫ s in Set.Ioc 0 r,
        Function.leftLim (discountY N η hfin ω) s ∂(η ω).fst) (𝓝[<] t)
        (𝓝 (∫ s in Set.Ioo 0 t,
          Function.leftLim (discountY N η hfin ω) s ∂(η ω).fst)) :=
      tendsto_integral_Ioc_nhdsLT (a := (η ω).fst) hL_meas hL_bound htpos
    have hlim_int' : Tendsto (fun r => ∫ s in Set.Ioc 0 r,
        Function.leftLim (discountY N η hfin ω) s ∂(η ω).fst) (𝓝[<] t)
        (𝓝 (∫ s in Set.Iio t,
          Function.leftLim (discountY N η hfin ω) s ∂(η ω).fst)) := by
      rw [integral_Iio_eq_Ioo_of_bounded_of_no_atom_zero (a := (η ω).fst) hL_meas hL_bound h0]
      exact hlim_int
    have hlim_sub : Tendsto (fun s => 1 - ∫ r in Set.Ioc 0 s,
        Function.leftLim (discountY N η hfin ω) r ∂(η ω).fst) (𝓝[<] t)
        (𝓝 (1 - ∫ s in Set.Iio t,
          Function.leftLim (discountY N η hfin ω) s ∂(η ω).fst)) :=
      tendsto_const_nhds.sub hlim_int'
    have hfun_eq : (fun s => discountY N η hfin ω s) =
        fun s => 1 - ∫ r in Set.Ioc 0 s,
          Function.leftLim (discountY N η hfin ω) r ∂(η ω).fst := by
      funext s
      have ha : discountA N η ω = (η ω).fst := by simp [discountA, hω]
      rw [discount_y_eq, ha]
    have hlimY : Tendsto (fun s => discountY N η hfin ω s) (𝓝[<] t)
        (𝓝 (Function.leftLim (discountY N η hfin ω) t)) :=
      (discount_y_cadlag N η hfin ω).tendsto_nhdsLT_leftLim t
    rw [hfun_eq] at hlimY
    exact tendsto_nhds_unique hlimY hlim_sub

private lemma discount_leftSurvival_eq (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) {ω : Ω} (hω : ω ∉ N)
    (hL_meas : Measurable fun s : ℝ≥0 => Function.leftLim (discountY N η hfin ω) s)
    (hL_nonneg : ∀ s, 0 ≤ Function.leftLim (discountY N η hfin ω) s)
    (hL_le_one : ∀ s, Function.leftLim (discountY N η hfin ω) s ≤ 1)
    (hL_eq : ∀ t, Function.leftLim (discountY N η hfin ω) t =
      1 - ∫ s in Set.Iio t, Function.leftLim (discountY N η hfin ω) s ∂(η ω).fst)
    (t : ℝ≥0) :
    leftSurvival (discountZeta N η hfin) t ω =
      Function.leftLim (discountY N η hfin ω) t := by
  classical
  let L : ℝ≥0 → ℝ := fun s => Function.leftLim (discountY N η hfin ω) s
  have hW := weightedMeasure_apply_prod_univ_of_nonneg N η
    (L := fun s : ℝ≥0 => L s) (B := 1) ω hω (Set.Iio t) measurableSet_Iio
    hL_meas hL_nonneg hL_le_one zero_le_one (hfin ω hω)
  have hcongr : weightedMeasure (discountV N η hfin) η ω =
      weightedMeasure (fun s ω' (_ : S) => if ω' ∈ N then 0 else ENNReal.ofReal (L s)) η ω := by
    apply weightedMeasure_congr
    intro s x
    simp [discountV, L, hω]
  rw [discountZeta, leftSurvival, hcongr, hW,
    ENNReal.toReal_ofReal (integral_nonneg hL_nonneg)]
  exact (hL_eq t).symm

private lemma discount_leftLim_y_pos (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) {ω : Ω} (hω : ω ∉ N)
    (hatoms_lt : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → (η ω).fst {s} < 1)
    {t : ℝ≥0} (htτ : (t : WithTop ℝ≥0) ≤ τ ω) :
    0 < Function.leftLim (discountY N η hfin ω) t := by
  haveI : IsFiniteMeasure (discountA N η ω) := ⟨discount_a_fin N η hfin ω⟩
  have hlt : ∀ s : ℝ≥0, s < t → discountA N η ω {s} < 1 := by
    intro s hs
    have ha : discountA N η ω {s} = (η ω).fst {s} := by simp [discountA, hω]
    rw [ha]
    exact hatoms_lt s (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs) htτ)
  exact discount_leftLim_pos_of_lt_one (a := discountA N η ω)
    (z := discountY N η hfin ω) (discount_y_cadlag N η hfin ω)
    (discount_y_eq N η hfin ω) hlt

end Construction

section VProperties

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}

private lemma discount_measurable_y (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hN : MeasurableSet[𝓕 0] N) :
    Measurable[𝓕.predictable] (Function.uncurry fun t ω =>
      discountY N η hfin ω t) := by
  have hz := discount_measurable_z N η hfin hη hN
  have hlim : Tendsto (fun n : ℕ => Function.uncurry fun t ω =>
      discountZ N η hfin ω n t) atTop
      (𝓝 (Function.uncurry fun t ω => discountY N η hfin ω t)) := by
    rw [tendsto_pi_nhds]
    rintro ⟨t, ω⟩
    exact discount_y_tendsto N η hfin ω t
  exact @measurable_of_tendsto_metrizable (ℝ≥0 × Ω) ℝ 𝓕.predictable _ _ _ _
    (fun n => Function.uncurry fun t ω => discountZ N η hfin ω n t)
    (Function.uncurry fun t ω => discountY N η hfin ω t)
    (fun n => hz n) hlim

private lemma discount_measurable_y_leftLim (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hN : MeasurableSet[𝓕 0] N) :
    Measurable[𝓕.predictable] (Function.uncurry fun t ω =>
      Function.leftLim (discountY N η hfin ω) t) := by
  have hy := discount_measurable_y N η hfin hη hN
  have hstrong : IsStronglyPredictable 𝓕 (fun t ω => discountY N η hfin ω t) :=
    hy.stronglyMeasurable
  have hcad : ∀ ω, IsCadlag fun t => discountY N η hfin ω t :=
    fun ω => discount_y_cadlag N η hfin ω
  exact measurable_leftLim_of_isStronglyPredictable hstrong hcad

private lemma discount_V_isPredictableOnMarks (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hN : MeasurableSet[𝓕 0] N) :
    IsPredictableOnMarks 𝓕 (discountV N η hfin) := by
  classical
  have hLy := discount_measurable_y_leftLim N η hfin hη hN
  have hset := measurableSet_predictable_univ_prod_of_zero (𝓕 := 𝓕) hN
  have hbase : Measurable[𝓕.predictable] (fun q : ℝ≥0 × Ω =>
      if q.2 ∈ N then (0 : ℝ≥0∞) else
        ENNReal.ofReal (Function.leftLim (discountY N η hfin q.2) q.1)) := by
    refine Measurable.ite (p := fun q : ℝ≥0 × Ω => q.2 ∈ N) hset measurable_const ?_
    exact ENNReal.measurable_ofReal.comp hLy
  have hfst : Measurable[𝓕.predictable.prod (inferInstance : MeasurableSpace S), 𝓕.predictable]
      (Prod.fst : (ℝ≥0 × Ω) × S → ℝ≥0 × Ω) := measurable_fst
  exact hbase.comp hfst

private lemma weightedMeasure_discountV_lt_top (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hle_atoms : ∀ ω, ω ∉ N → ∀ s : ℝ≥0, (η ω).fst {s} ≤ 1) :
    ∀ ω (t : ℝ≥0) B, MeasurableSet B → Bornology.IsBounded B →
      weightedMeasure (discountV N η hfin) η ω (Set.Ioc 0 t ×ˢ B) < ∞ := by
  intro ω t B hB hBbdd
  by_cases hω : ω ∈ N
  · have hV0 : ∀ s x, discountV N η hfin s ω x = (0 : ℝ≥0∞) := by
      intro s x
      simp [discountV, hω]
    have hcongr := weightedMeasure_congr (η := η) (ω := ω)
      (W := fun _ _ _ => (0 : ℝ≥0∞)) hV0
    have hzero : (η ω).withDensity (fun _ : ℝ≥0 × S => (0 : ℝ≥0∞)) = 0 := by
      simp
    rw [hcongr, weightedMeasure, hzero]
    simp
  · have hfinω := hfin ω hω
    haveI : IsFiniteMeasure (η ω) := ⟨hfinω⟩
    have hanti := (discount_y_antitone_nonneg N η hfin hω (hle_atoms ω hω)).1
    have hnonneg := (discount_y_antitone_nonneg N η hfin hω (hle_atoms ω hω)).2
    have hLmem := fun s => discount_y_leftLim_mem N η hfin ω hanti hnonneg s
    have hV_le_one : ∀ p : ℝ≥0 × S, discountV N η hfin p.1 ω p.2 ≤ 1 := by
      intro p
      simp only [discountV, hω, ite_false]
      exact ENNReal.ofReal_le_one.mpr (hLmem p.1).2
    have hmeas_pair : MeasurableSet (Set.Ioc 0 t ×ˢ B) := measurableSet_Ioc.prod hB
    have hbdd : Bornology.IsBounded (Set.Ioc 0 t ×ˢ B) :=
      (Metric.isBounded_Ioc (0 : ℝ≥0) t).prod hBbdd
    have hηfin : η ω (Set.Ioc 0 t ×ˢ B) < ∞ :=
      (hη.isMarkedRandomMeasure.isBoundedlyFinite ω).measure_lt_top_of_isBounded hbdd
    rw [weightedMeasure, withDensity_apply _ hmeas_pair]
    refine lt_of_le_of_lt ?_ hηfin
    calc ∫⁻ p in Set.Ioc 0 t ×ˢ B, discountV N η hfin p.1 ω p.2 ∂η ω
        ≤ ∫⁻ p in Set.Ioc 0 t ×ˢ B, (1 : ℝ≥0∞) ∂η ω :=
          setLIntegral_mono measurable_const (fun p _ => hV_le_one p)
      _ = η ω (Set.Ioc 0 t ×ˢ B) := setLIntegral_one _

end VProperties

section ZetaBounds

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}

private lemma discount_integral_univ_le_one (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞) {ω : Ω} (hω : ω ∉ N)
    (hL_meas : Measurable fun s : ℝ≥0 => Function.leftLim (discountY N η hfin ω) s)
    (hL_nonneg : ∀ s, 0 ≤ Function.leftLim (discountY N η hfin ω) s)
    (hL_le_one : ∀ s, Function.leftLim (discountY N η hfin ω) s ≤ 1)
    (hy_nonneg : ∀ t, 0 ≤ discountY N η hfin ω t)
    (hy_eq : ∀ t : ℝ≥0, discountY N η hfin ω t =
      1 - ∫ s in Set.Ioc 0 t, Function.leftLim (discountY N η hfin ω) s ∂(η ω).fst)
    (h0 : (η ω).fst {(0 : ℝ≥0)} = 0) :
    ∫ s in Set.univ, Function.leftLim (discountY N η hfin ω) s ∂(η ω).fst ≤ 1 := by
  haveI : IsFiniteMeasure (η ω) := ⟨hfin ω hω⟩
  haveI : IsFiniteMeasure (η ω).fst := inferInstance
  let a := (η ω).fst
  let L : ℝ≥0 → ℝ := fun s => Function.leftLim (discountY N η hfin ω) s
  let S : ℕ → Set ℝ≥0 := fun n => Set.Ioc 0 (n : ℝ≥0)
  have hsm : ∀ n, MeasurableSet (S n) := fun n => measurableSet_Ioc
  have hmono : Monotone S := fun m n hmn =>
    Set.Ioc_subset_Ioc_right (by exact_mod_cast hmn)
  have hunion : (⋃ n : ℕ, S n) = Set.Ioi (0 : ℝ≥0) := by
    ext s
    simp only [S, Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨n, hs0, _⟩; exact hs0
    · intro hs0
      obtain ⟨n, hn⟩ := exists_nat_gt (s : ℝ)
      refine ⟨n, hs0, ?_⟩
      exact_mod_cast hn.le
  have hfi : IntegrableOn L (⋃ n, S n) a := by
    rw [hunion]
    refine IntegrableOn.of_bound (measure_lt_top a _) hL_meas.aestronglyMeasurable 1 ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioi (fun r _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hL_nonneg r)]
      exact hL_le_one r)
  have ht := tendsto_setIntegral_of_monotone (f := L) (μ := a) hsm hmono hfi
  rw [hunion] at ht
  have hbound : ∫ r in Set.Ioi (0 : ℝ≥0), L r ∂a ≤ 1 := by
    refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have h := hy_eq (n : ℝ≥0)
    have hn := hy_nonneg (n : ℝ≥0)
    linarith
  have hae : ∀ᵐ r ∂a, r ≠ (0 : ℝ≥0) := by
    rw [ae_iff]
    simpa [a] using h0
  have huniv : (∫ r in Set.univ, L r ∂a) = ∫ r in Set.Ioi (0 : ℝ≥0), L r ∂a := by
    rw [← integral_indicator MeasurableSet.univ, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [hae] with r hr
    by_cases hpos : 0 < r
    · have hr' : r ∈ Set.Ioi (0 : ℝ≥0) := hpos
      rw [Set.indicator_of_mem (Set.mem_univ r), Set.indicator_of_mem hr']
    · have hz : r = 0 := le_antisymm (le_of_not_gt hpos) (zero_le : (0 : ℝ≥0) ≤ r)
      exact absurd hz hr
  rw [huniv]
  exact hbound

private lemma discount_ζ_univ_le_one (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hle_atoms : ∀ ω, ω ∉ N → ∀ s : ℝ≥0, (η ω).fst {s} ≤ 1)
    (hN : MeasurableSet[𝓕 0] N) (ω : Ω) :
    discountZeta N η hfin ω Set.univ ≤ 1 := by
  classical
  by_cases hω : ω ∈ N
  · have hV0 : ∀ s x, discountV N η hfin s ω x = (0 : ℝ≥0∞) := by
      intro s x; simp [discountV, hω]
    have hcongr := weightedMeasure_congr (η := η) (ω := ω)
      (W := fun _ _ _ => (0 : ℝ≥0∞)) hV0
    have hzero : (η ω).withDensity (fun _ : ℝ≥0 × S => (0 : ℝ≥0∞)) = 0 := by
      simp
    rw [discountZeta, hcongr, weightedMeasure, hzero]
    simp
  · have hfinω := hfin ω hω
    haveI : IsFiniteMeasure (η ω) := ⟨hfinω⟩
    have hanti := (discount_y_antitone_nonneg N η hfin hω (hle_atoms ω hω)).1
    have hnonneg := (discount_y_antitone_nonneg N η hfin hω (hle_atoms ω hω)).2
    have hLmem := fun s => discount_y_leftLim_mem N η hfin ω hanti hnonneg s
    have hL_meas : Measurable fun s : ℝ≥0 =>
        Function.leftLim (discountY N η hfin ω) s :=
      measurable_apply_of_measurable_predictable (𝓕 := 𝓕) (discount_measurable_y_leftLim N η hfin hη hN) ω
    have hW := weightedMeasure_apply_prod_univ_of_nonneg N η
      (L := fun s : ℝ≥0 => Function.leftLim (discountY N η hfin ω) s) (B := 1)
      ω hω Set.univ MeasurableSet.univ hL_meas (fun s => (hLmem s).1)
      (fun s => (hLmem s).2) zero_le_one hfinω
    have hcongr : weightedMeasure (discountV N η hfin) η ω =
        weightedMeasure (fun s ω' (_ : S) => if ω' ∈ N then 0 else
          ENNReal.ofReal (Function.leftLim (discountY N η hfin ω) s)) η ω := by
      apply weightedMeasure_congr
      intro s x
      simp [discountV, hω]
    have hW' : weightedMeasure (fun s ω' (_ : S) => if ω' ∈ N then 0 else
        ENNReal.ofReal (Function.leftLim (discountY N η hfin ω) s)) η ω
          (Set.univ : Set (ℝ≥0 × S)) =
        ENNReal.ofReal (∫ s in Set.univ,
          Function.leftLim (discountY N η hfin ω) s ∂(η ω).fst) := by
      simpa using hW
    rw [discountZeta, hcongr, hW']
    refine ENNReal.ofReal_le_one.mpr ?_
    have ha : discountA N η ω = (η ω).fst := by simp [discountA, hω]
    have hy_eq : ∀ t : ℝ≥0, discountY N η hfin ω t =
        1 - ∫ s in Set.Ioc 0 t,
          Function.leftLim (discountY N η hfin ω) s ∂(η ω).fst := by
      intro t; rw [discount_y_eq, ha]
    have h0 : (η ω).fst {(0 : ℝ≥0)} = 0 := by
      rw [Measure.fst_apply (measurableSet_singleton (0 : ℝ≥0))]
      have hset : Prod.fst ⁻¹' ({0} : Set ℝ≥0) = ({0} ×ˢ (Set.univ : Set S)) := by
        ext p; simp
      rw [hset]
      exact hη.isMarkedRandomMeasure.measure_zero ω
    exact discount_integral_univ_le_one N η hfin hω hL_meas (fun s => (hLmem s).1)
      (fun s => (hLmem s).2) hnonneg hy_eq h0

private lemma discount_ζ_gt_eq_zero (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hle_atoms : ∀ ω, ω ∉ N → ∀ s : ℝ≥0, (η ω).fst {s} ≤ 1)
    (hN : MeasurableSet[𝓕 0] N)
    (hsupp : ∀ ω, ω ∉ N → η ω {p | τ ω < p.1} = 0) (ω : Ω) :
    discountZeta N η hfin ω {p | τ ω < p.1} = 0 := by
  classical
  by_cases hω : ω ∈ N
  · have hV0 : ∀ s x, discountV N η hfin s ω x = (0 : ℝ≥0∞) := by
      intro s x; simp [discountV, hω]
    have hcongr := weightedMeasure_congr (η := η) (ω := ω)
      (W := fun _ _ _ => (0 : ℝ≥0∞)) hV0
    have hzero : (η ω).withDensity (fun _ : ℝ≥0 × S => (0 : ℝ≥0∞)) = 0 := by
      simp
    rw [discountZeta, hcongr, weightedMeasure, hzero]
    simp
  · have hfinω := hfin ω hω
    haveI : IsFiniteMeasure (η ω) := ⟨hfinω⟩
    have hanti := (discount_y_antitone_nonneg N η hfin hω (hle_atoms ω hω)).1
    have hnonneg := (discount_y_antitone_nonneg N η hfin hω (hle_atoms ω hω)).2
    have hLmem := fun s => discount_y_leftLim_mem N η hfin ω hanti hnonneg s
    have hset := measurableSet_lt_coe_fst (S := S) (τ ω)
    have hV_le_one : ∀ p : ℝ≥0 × S, discountV N η hfin p.1 ω p.2 ≤ 1 := by
      intro p
      simp only [discountV, hω, ite_false]
      exact ENNReal.ofReal_le_one.mpr (hLmem p.1).2
    rw [discountZeta, weightedMeasure, withDensity_apply _ hset]
    have hle0 : ∫⁻ p in {p : ℝ≥0 × S | τ ω < p.1},
        discountV N η hfin p.1 ω p.2 ∂η ω ≤ 0 :=
      calc ∫⁻ p in {p : ℝ≥0 × S | τ ω < p.1}, discountV N η hfin p.1 ω p.2 ∂η ω
          ≤ ∫⁻ p in {p : ℝ≥0 × S | τ ω < p.1}, (1 : ℝ≥0∞) ∂η ω :=
            setLIntegral_mono measurable_const (fun p _ => hV_le_one p)
        _ = η ω {p | τ ω < p.1} := setLIntegral_one _
        _ = 0 := hsupp ω hω
    exact le_antisymm hle0 zero_le

end ZetaBounds

section ZetaAeEq

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}

private lemma withDensity_withDensity_inv_eq_self {μ : Measure (ℝ≥0 × S)}
    {f : ℝ≥0 × S → ℝ≥0∞} (hf : Measurable f)
    (h0 : ∀ᵐ p ∂μ, f p ≠ 0) (htop : ∀ p, f p ≠ ⊤) :
    (μ.withDensity f).withDensity (fun p => (f p)⁻¹) = μ := by
  have hfi : Measurable fun p => (f p)⁻¹ := hf.inv
  have hcomp : (μ.withDensity f).withDensity (fun p => (f p)⁻¹) =
      μ.withDensity (fun p => f p * (f p)⁻¹) := by
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      setLIntegral_withDensity_eq_setLIntegral_mul μ hf hfi hs]
    simp only [Pi.mul_apply]
  rw [hcomp]
  have hprod : (fun p => f p * (f p)⁻¹) =ᵐ[μ] (1 : (ℝ≥0 × S) → ℝ≥0∞) := by
    filter_upwards [h0] with p hp
    exact ENNReal.mul_inv_cancel hp (htop p)
  rw [withDensity_congr_ae hprod, withDensity_one]

private lemma discount_ζ_ae_eq (N : Set Ω) (η : Ω → Measure (ℝ≥0 × S))
    (hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hle_atoms : ∀ ω, ω ∉ N → ∀ s : ℝ≥0, (η ω).fst {s} ≤ 1)
    (hatoms_lt : ∀ ω, ω ∉ N → ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → (η ω).fst {s} < 1)
    (hN : MeasurableSet[𝓕 0] N) (hN0 : P N = 0)
    (hsupp : ∀ ω, ω ∉ N → η ω {p | τ ω < p.1} = 0) :
    ∀ᵐ ω ∂P, η ω = weightedMeasure (fun t ω' (_ : S) =>
      (ENNReal.ofReal (leftSurvival (discountZeta N η hfin) t ω'))⁻¹)
        (discountZeta N η hfin) ω := by
  classical
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simpa using hN0
  filter_upwards [hNae] with ω hω
  · let L : ℝ≥0 → ℝ := fun s => Function.leftLim (discountY N η hfin ω) s
    have hfinω := hfin ω hω
    haveI : IsFiniteMeasure (η ω) := ⟨hfinω⟩
    have hanti := (discount_y_antitone_nonneg N η hfin hω (hle_atoms ω hω)).1
    have hnonneg := (discount_y_antitone_nonneg N η hfin hω (hle_atoms ω hω)).2
    have hLmem := fun s => discount_y_leftLim_mem N η hfin ω hanti hnonneg s
    have hL_meas : Measurable L :=
      measurable_apply_of_measurable_predictable (𝓕 := 𝓕) (discount_measurable_y_leftLim N η hfin hη hN) ω
    have h0fst : (η ω).fst {(0 : ℝ≥0)} = 0 := by
      rw [Measure.fst_apply (measurableSet_singleton (0 : ℝ≥0))]
      have hset : Prod.fst ⁻¹' ({0} : Set ℝ≥0) = ({0} ×ˢ (Set.univ : Set S)) := by
        ext p; simp
      rw [hset]
      exact hη.isMarkedRandomMeasure.measure_zero ω
    have hL_eq : ∀ t, L t = 1 - ∫ s in Set.Iio t, L s ∂(η ω).fst :=
      fun t => discount_leftLim_y_eq N η hfin hω hL_meas
        (fun s => by
          rw [abs_of_nonneg (hLmem s).1]
          exact (hLmem s).2) h0fst t
    have hleftSurv : ∀ t, leftSurvival (discountZeta N η hfin) t ω = L t :=
      fun t => discount_leftSurvival_eq N η hfin hω hL_meas (fun s => (hLmem s).1)
        (fun s => (hLmem s).2) hL_eq t
    have hLpos : ∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → 0 < L t :=
      fun t _ htτ => discount_leftLim_y_pos N η hfin hω (hatoms_lt ω hω) htτ
    have hsupp_L0 : η ω {p : ℝ≥0 × S | L p.1 = 0} = 0 := by
      have hsub : {p : ℝ≥0 × S | L p.1 = 0} ⊆
          ({p : ℝ≥0 × S | p.1 = 0} ∪ {p : ℝ≥0 × S | τ ω < (p.1 : WithTop ℝ≥0)}) := by
        intro p hp
        by_cases hzero : p.1 = 0
        · exact Or.inl hzero
        · right
          by_contra hnot
          have hleτ : (p.1 : WithTop ℝ≥0) ≤ τ ω := le_of_not_gt hnot
          have hpos : 0 < L p.1 := hLpos p.1 (lt_of_le_of_ne zero_le (Ne.symm hzero)) hleτ
          exact hpos.ne' hp
      have h1 : η ω {p : ℝ≥0 × S | p.1 = 0} = 0 := by
        have hset : {p : ℝ≥0 × S | p.1 = 0} = ({0} ×ˢ (Set.univ : Set S)) := by
          ext p; simp
        rw [hset]
        exact hη.isMarkedRandomMeasure.measure_zero ω
      have h2 : η ω {p : ℝ≥0 × S | τ ω < (p.1 : WithTop ℝ≥0)} = 0 := hsupp ω hω
      exact measure_mono_null hsub (measure_union_null h1 h2)
    have h0_ae : ∀ᵐ p ∂η ω, ENNReal.ofReal (L p.1) ≠ 0 := by
      have hne : ∀ᵐ p ∂η ω, L p.1 ≠ 0 := by
        rw [ae_iff]
        simpa using hsupp_L0
      filter_upwards [hne] with p hp
      have hpos : 0 < L p.1 := lt_of_le_of_ne (hLmem p.1).1 (Ne.symm hp)
      exact ENNReal.ofReal_ne_zero_iff.mpr hpos
    have htop : ∀ p : ℝ≥0 × S, ENNReal.ofReal (L p.1) ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
    have hf_meas : Measurable fun p : ℝ≥0 × S => ENNReal.ofReal (L p.1) :=
      ENNReal.measurable_ofReal.comp (hL_meas.comp measurable_fst)
    -- Identify ζ ω and the weighted measure
    have hζω : discountZeta N η hfin ω =
        (η ω).withDensity (fun p : ℝ≥0 × S => ENNReal.ofReal (L p.1)) := by
      rw [discountZeta, weightedMeasure]
      congr 1
      funext p
      simp [discountV, L, hω]
    have hW : weightedMeasure (fun t ω' (_ : S) =>
          (ENNReal.ofReal (leftSurvival (discountZeta N η hfin) t ω'))⁻¹)
        (discountZeta N η hfin) ω =
        ((η ω).withDensity (fun p : ℝ≥0 × S => ENNReal.ofReal (L p.1))).withDensity
          (fun p : ℝ≥0 × S => (ENNReal.ofReal (L p.1))⁻¹) := by
      rw [weightedMeasure, hζω]
      congr 1
      funext p
      rw [hleftSurv p.1]
    rw [hW]
    exact (withDensity_withDensity_inv_eq_self hf_meas h0_ae htop).symm

end ZetaAeEq

section TargetI

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
  {η ζ : Ω → Measure (ℝ≥0 × S)}

/-- [kallenberg2021], Theorem 10.24: an adapted pair `(τ, χ)` in `(0, ∞] × S` with compensator `η`
has a discounted compensator `ζ`, and it is almost surely unique. One can choose `ζ` of total mass
at most `1` and carried by `(0, τ] × S` for every `ω`. For the denominator in formula (5), see
`IsDiscountedCompensator`. -/
theorem exists_isDiscountedCompensator_and_unique
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) :
    (∃ ζ : Ω → Measure (ℝ≥0 × S), IsDiscountedCompensator 𝓕 P τ η ζ ∧ (∀ ω, ζ ω Set.univ ≤ 1) ∧
      ∀ ω, ζ ω {p | τ ω < p.1} = 0) ∧
      ∀ ζ ζ' : Ω → Measure (ℝ≥0 × S), IsDiscountedCompensator 𝓕 P τ η ζ → IsDiscountedCompensator 𝓕 P τ η ζ' →
        ∀ᵐ ω ∂P, ζ' ω = ζ ω := by
  classical
  have hηm := hη.isMarkedRandomMeasure
  have hηpred := isPredictableMeasure_of_isCompensatorMeasure hη
  have hs := ae_compensator_measure_gt_tau_eq_zero (𝓕 := 𝓕) (P := P) h𝓕 hη
  have hat := ae_measure_singleton_lt_one (𝓕 := 𝓕) (P := P) h𝓕 hη
  have hfin_ae := ae_compensatorMeasure_univ_lt_top (𝓕 := 𝓕) (P := P) hη
  let N1 : Set Ω := {ω | ¬ η ω Set.univ < ∞}
  let N2 : Set Ω := {ω | η ω {p | τ ω < p.1} ≠ 0}
  let N3 : Set Ω := {ω | ¬ ∀ t : ℝ≥0, ((t : WithTop ℝ≥0) < τ ω → (η ω).fst {t} < 1) ∧
      (τ ω = (t : WithTop ℝ≥0) → (η ω).fst {t} ≤ 1)}
  let N : Set Ω := N1 ∪ N2 ∪ N3
  have hN1 : P N1 = 0 := by
    simpa [N1] using (ae_iff.mp hfin_ae)
  have hN2 : P N2 = 0 := by
    simpa [N2] using (ae_iff.mp hs)
  have hN3 : P N3 = 0 := by
    simpa [N3] using (ae_iff.mp hat)
  have hN0 : P N = 0 := by
    dsimp [N]
    exact measure_union_null (measure_union_null hN1 hN2) hN3
  have hN_meas : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN0
  have hfin : ∀ ω, ω ∉ N → η ω Set.univ < ∞ := by
    intro ω hω
    have h1 : ω ∉ N1 := fun h => hω (Or.inl (Or.inl h))
    by_contra h
    exact h1 h
  have hsupp : ∀ ω, ω ∉ N → η ω {p | τ ω < p.1} = 0 := by
    intro ω hω
    have h2 : ω ∉ N2 := fun h => hω (Or.inl (Or.inr h))
    by_contra h
    exact h2 h
  have hsing : ∀ ω, ω ∉ N → ∀ t : ℝ≥0,
      ((t : WithTop ℝ≥0) < τ ω → (η ω).fst {t} < 1) ∧
        (τ ω = (t : WithTop ℝ≥0) → (η ω).fst {t} ≤ 1) := by
    intro ω hω
    have h3 : ω ∉ N3 := fun h => hω (Or.inr h)
    have h3' : ¬ ¬ (∀ t : ℝ≥0, ((t : WithTop ℝ≥0) < τ ω → (η ω).fst {t} < 1) ∧
        (τ ω = (t : WithTop ℝ≥0) → (η ω).fst {t} ≤ 1)) := by
      simpa [N3] using h3
    exact Classical.not_not.mp h3'
  have hle_atoms : ∀ ω, ω ∉ N → ∀ s : ℝ≥0, (η ω).fst {s} ≤ 1 := by
    intro ω hω s
    exact fst_singleton_le_one_of_support (τ := τ) (η := η) (ω := ω) (hsupp ω hω) (hsing ω hω) s
  have hatoms_lt : ∀ ω, ω ∉ N → ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → (η ω).fst {s} < 1 := by
    intro ω hω s hs
    exact ((hsing ω hω) s).1 hs
  have hV_pred := discount_V_isPredictableOnMarks N η hfin hη hN_meas
  have hfinV := weightedMeasure_discountV_lt_top N η hfin hη hle_atoms
  have hζ_marked_pred := isPredictableMeasure_weightedMeasure (𝓕 := 𝓕)
    hηm hηpred hV_pred hfinV
  have hζ_marked : IsMarkedRandomMeasure (discountZeta N η hfin) := hζ_marked_pred.1
  have hζ_pred : IsPredictableMeasure 𝓕 (discountZeta N η hfin) := hζ_marked_pred.2
  have hζ_univ : ∀ ω, discountZeta N η hfin ω Set.univ ≤ 1 :=
    fun ω => discount_ζ_univ_le_one N η hfin hη hle_atoms hN_meas ω
  have hζ_gt : ∀ ω, discountZeta N η hfin ω {p | τ ω < p.1} = 0 :=
    fun ω => discount_ζ_gt_eq_zero N η hfin hη hle_atoms hN_meas hsupp ω
  have hζ_ae_eq : ∀ᵐ ω ∂P, η ω = weightedMeasure (fun t ω' (_ : S) =>
      (ENNReal.ofReal (leftSurvival (discountZeta N η hfin) t ω'))⁻¹)
        (discountZeta N η hfin) ω :=
    discount_ζ_ae_eq N η hfin hη hle_atoms hatoms_lt hN_meas hN0 hsupp
  have hζ_disc : IsDiscountedCompensator 𝓕 P τ η (discountZeta N η hfin) :=
    { isMarkedRandomMeasure := hζ_marked
      isPredictableMeasure := hζ_pred
      measure_univ_le_one := Eventually.of_forall hζ_univ
      measure_gt_eq_zero := Eventually.of_forall hζ_gt
      ae_eq := hζ_ae_eq }
  refine ⟨?_, ?_⟩
  · exact ⟨discountZeta N η hfin, hζ_disc, hζ_univ, hζ_gt⟩
  · intro ζ ζ' hζ hζ'
    filter_upwards [ae_eq_weightedMeasure_and_unique (𝓕 := 𝓕) (P := P) hη hζ,
      ae_eq_weightedMeasure_and_unique (𝓕 := 𝓕) (P := P) hη hζ',
      hζ.measure_univ_le_one, hζ'.measure_univ_le_one] with ω hdata hdata' hle hle'
    let Z : ℝ≥0 → ℝ := fun t => survivalProcess ζ t ω
    let Z' : ℝ≥0 → ℝ := fun t => survivalProcess ζ' t ω
    have hZeq : Z' = Z := hdata.2.2.2 Z' hdata'.2.1 (by simpa [Z'] using hdata'.2.2.1)
    have hcad := isCadlag_survivalProcess (τ := τ) (ζ := ζ) (ω := ω)
      (hle.trans_lt ENNReal.one_lt_top) (hζ.isMarkedRandomMeasure.measure_zero ω)
    have hcad' := isCadlag_survivalProcess (τ := τ) (ζ := ζ') (ω := ω)
      (hle'.trans_lt ENNReal.one_lt_top) (hζ'.isMarkedRandomMeasure.measure_zero ω)
    have hleft : ∀ t, leftSurvival ζ' t ω = leftSurvival ζ t ω := by
      intro t
      calc leftSurvival ζ' t ω = Function.leftLim Z' t := (hcad'.2.1 t).symm
        _ = Function.leftLim Z t := by rw [hZeq]
        _ = leftSurvival ζ t ω := hcad.2.1 t
    have hwm : weightedMeasure (fun t ω' (_ : S) =>
          ENNReal.ofReal (leftSurvival ζ' t ω')) η ω =
        weightedMeasure (fun t ω' (_ : S) =>
          ENNReal.ofReal (leftSurvival ζ t ω')) η ω := by
      apply weightedMeasure_congr (η := η) (ω := ω)
      intro t s
      rw [hleft t]
    calc ζ' ω = weightedMeasure (fun t ω' (_ : S) =>
          ENNReal.ofReal (leftSurvival ζ' t ω')) η ω := hdata'.1
      _ = weightedMeasure (fun t ω' (_ : S) =>
          ENNReal.ofReal (leftSurvival ζ t ω')) η ω := hwm
      _ = ζ ω := hdata.1.symm

end TargetI

end Kallenberg.Internal.Discounted
