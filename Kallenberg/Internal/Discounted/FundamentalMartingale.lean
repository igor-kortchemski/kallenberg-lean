/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Discounted.Counterexample
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Internal.Discounted.Integrand
public import Kallenberg.Internal.Discounted.DefinitionChecks
public import Kallenberg.Internal.Discounted.Hazard
public import Kallenberg.Internal.Discounted.Atoms
public import Kallenberg.Internal.Discounted.Existence
public import Mathlib.MeasureTheory.Integral.Prod
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Martingale.Convergence

/-! # Auxiliary results ([kallenberg2021], 10.25)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.Discounted`. -/

set_option linter.style.longFile 0

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Discounted

set_option linter.unusedSectionVars false

section C10FundPathData

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η ζ : Ω → Measure (ℝ≥0 × S)}
  {V : ℝ≥0 → Ω → S → ℝ}

/-- The almost-sure pathwise facts about a discounted compensator used in the proof of Proposition
10.25. -/
private structure FundamentalPath (τ : Ω → WithTop ℝ≥0) (χ : Ω → S) (η ζ : Ω → Measure (ℝ≥0 × S))
    (V : ℝ≥0 → Ω → S → ℝ) (ω : Ω) : Prop where
  hηfin : η ω Set.univ < ∞
  hζle : ζ ω Set.univ ≤ 1
  hζzero : ζ ω ({0} ×ˢ (Set.univ : Set S)) = 0
  hηzero : η ω ({0} ×ˢ (Set.univ : Set S)) = 0
  htau_pos : 0 < τ ω
  hYeq : ∀ t : ℝ≥0, 0 < survivalProcess ζ t ω →
    IntegrableOn (fun s ↦ (survivalProcess ζ s ω)⁻¹) (Set.Ioc 0 t) (η ω).fst ∧
      (survivalProcess ζ t ω)⁻¹ =
        1 + ∫ s in Set.Ioc 0 t, (survivalProcess ζ s ω)⁻¹ ∂(η ω).fst
  hζcad : IsCadlag (fun t ↦ survivalProcess ζ t ω)
  hZleft : ∀ t : ℝ≥0, Function.leftLim (fun s ↦ survivalProcess ζ s ω) t = leftSurvival ζ t ω
  hZtop : Tendsto (fun t ↦ survivalProcess ζ t ω) atTop (𝓝 (terminalSurvival ζ ω))
  hZeq : ∀ t : ℝ≥0, survivalProcess ζ t ω =
    1 - ∫ s in Set.Ioc 0 t, Function.leftLim (fun r ↦ survivalProcess ζ r ω) s ∂(η ω).fst
  hanti : Antitone (fun t ↦ survivalProcess ζ t ω)
  hnonneg : ∀ t : ℝ≥0, 0 ≤ survivalProcess ζ t ω
  hposBefore : 0 < survivalBefore ζ τ ω
  hZbeforeFin : ∀ t : ℝ≥0, τ ω = (t : WithTop ℝ≥0) → survivalBefore ζ τ ω = leftSurvival ζ t ω
  hZbeforeTop : τ ω = ⊤ → survivalBefore ζ τ ω = terminalSurvival ζ ω
  hZeqTerm : ∀ t : ℝ≥0, τ ω ≤ (t : WithTop ℝ≥0) → survivalProcess ζ t ω = terminalSurvival ζ ω
  hζeq : ζ ω = weightedMeasure (fun t ω' _ ↦ ENNReal.ofReal (leftSurvival ζ t ω')) η ω
  hηeq : η ω = weightedMeasure (fun t ω' _ ↦ (ENNReal.ofReal (leftSurvival ζ t ω'))⁻¹) ζ ω
  hζsupp : ζ ω {p | τ ω < (p.1 : WithTop ℝ≥0)} = 0
  hVint : Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω)
  hzero : terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0

/-- Almost surely, all the pathwise hypotheses used in Proposition 10.25 hold at one fixed `ω`. -/
private lemma ae_path_data (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0) :
    ∀ᵐ ω ∂P, FundamentalPath τ χ η ζ V ω := by
  filter_upwards [ae_eq_weightedMeasure_and_unique hη hζ, ae_compensatorMeasure_univ_lt_top hη,
    hζ.measure_univ_le_one, hζ.measure_gt_eq_zero,
    Filter.Eventually.of_forall hζ.isMarkedRandomMeasure.measure_zero,
    Filter.Eventually.of_forall hη.isMarkedRandomMeasure.measure_zero,
    ae_antitone_survivalProcess h𝓕 hη hζ,
    ae_survivalProcess_eq_terminalSurvival hζ, hζ.ae_eq, hint, hzero,
    ae_inv_survivalProcess_eq hη hζ]
    with ω hdata hηfin hζle hζsupp hζzero hηzero hanti hZterm hηeq hVint hzeroω hYeq
  have hζfin : ζ ω Set.univ < ∞ := hζle.trans_lt ENNReal.one_lt_top
  have hcad := isCadlag_survivalProcess (τ := τ) (ζ := ζ) (ω := ω) hζfin hζzero
  have htau_pos : 0 < τ ω := by
    have hne : τ ω ≠ 0 := by
      intro h0
      have hzero := hη.source.measure_zero ω
      rw [singlePointMeasure, h0] at hzero
      simp at hzero
    exact lt_of_le_of_ne zero_le (Ne.symm hne)
  refine ⟨hηfin, hζle, hζzero, hηzero, htau_pos, hYeq, hcad.1, hcad.2.1, hcad.2.2.1,
    hdata.2.2.1, hanti.1, hanti.2.1, hanti.2.2, hcad.2.2.2.1, hcad.2.2.2.2, hZterm,
    hdata.1, hηeq, hζsupp, hVint, hzeroω⟩

variable {ω : Ω}

/-- For a good path, `Z_t > 0` strictly before `τ`. -/
private lemma fundamentalPath_Z_pos_before (hp : FundamentalPath τ χ η ζ V ω) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < τ ω) : 0 < survivalProcess ζ t ω := by
  classical
  cases hτ : τ ω with
  | top =>
    have hposTop : 0 < terminalSurvival ζ ω := by
      rw [← hp.hZbeforeTop hτ]
      exact hp.hposBefore
    have hZinf_le : terminalSurvival ζ ω ≤ survivalProcess ζ t ω := by
      refine le_of_tendsto hp.hZtop ?_
      filter_upwards [eventually_ge_atTop t] with s hs
      exact hp.hanti hs
    exact lt_of_lt_of_le hposTop hZinf_le
  | coe r =>
    have htr : t < r := by
      exact WithTop.coe_lt_coe.mp (by simpa [hτ] using ht)
    have hpre : 0 < leftSurvival ζ r ω := by
      rw [← hp.hZbeforeFin r hτ]
      exact hp.hposBefore
    have hleft_le : leftSurvival ζ r ω ≤ survivalProcess ζ t ω := by
      have htend : Tendsto (fun s : ℝ≥0 ↦ survivalProcess ζ s ω) (𝓝[<] r)
          (𝓝 (leftSurvival ζ r ω)) := by
        simpa [hp.hZleft r] using hp.hζcad.tendsto_nhdsLT_leftLim r
      have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, htr⟩
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT htr] with s hs
      exact hp.hanti hs.1.le
    exact lt_of_lt_of_le hpre hleft_le

/-- For a good path, `Z_t ≤ Z_{t-}`: the value of `Z` at `t` is at most its left limit. -/
private lemma fundamentalPath_Z_le_leftSurvival (hp : FundamentalPath τ χ η ζ V ω) (t : ℝ≥0) :
    survivalProcess ζ t ω ≤ leftSurvival ζ t ω := by
  by_cases ht : t = 0
  · subst ht
    have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
    have hleft0 : Function.leftLim (fun s ↦ survivalProcess ζ s ω) (0 : ℝ≥0) =
        survivalProcess ζ 0 ω := leftLim_eq_of_isBot (f := fun s ↦ survivalProcess ζ s ω) hbot
    rw [← hp.hZleft 0, hleft0]
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    have htend : Tendsto (fun s : ℝ≥0 ↦ survivalProcess ζ s ω) (𝓝[<] t)
        (𝓝 (leftSurvival ζ t ω)) := by
      simpa [hp.hZleft t] using hp.hζcad.tendsto_nhdsLT_leftLim t
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT htpos] with s hs
    exact hp.hanti hs.2.le

/-- For a good path, `Z_{t-}` is positive for all `t ≤ τ`. -/
private lemma fundamentalPath_leftSurvival_pos (hp : FundamentalPath τ χ η ζ V ω) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ τ ω) : 0 < leftSurvival ζ t ω := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [leftSurvival]
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
    by_cases htτ : (t : WithTop ℝ≥0) = τ ω
    · cases hτ : τ ω with
      | top => exact absurd (htτ.trans hτ) WithTop.coe_ne_top
      | coe r =>
        have htr : t = r := WithTop.coe_injective (htτ.trans hτ)
        subst htr
        rw [← hp.hZbeforeFin t hτ]
        exact hp.hposBefore
    · have htlt : (t : WithTop ℝ≥0) < τ ω := lt_of_le_of_ne ht htτ
      exact lt_of_lt_of_le (fundamentalPath_Z_pos_before hp htlt) (fundamentalPath_Z_le_leftSurvival hp t)

/-- For a good path, `Z_{t-} ≥ Z_{τ-}` for `t ≤ τ`. -/
private lemma fundamentalPath_survivalBefore_le_leftSurvival (hp : FundamentalPath τ χ η ζ V ω) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ τ ω) : survivalBefore ζ τ ω ≤ leftSurvival ζ t ω := by
  classical
  cases hτ : τ ω with
  | top =>
    rw [hp.hZbeforeTop hτ]
    have hinf_le : terminalSurvival ζ ω ≤ survivalProcess ζ t ω := by
      refine le_of_tendsto hp.hZtop ?_
      filter_upwards [eventually_ge_atTop t] with s hs
      exact hp.hanti hs
    exact hinf_le.trans (fundamentalPath_Z_le_leftSurvival hp t)
  | coe r =>
    have htr : t ≤ r := WithTop.coe_le_coe.mp (by simpa [hτ] using ht)
    rw [hp.hZbeforeFin r hτ]
    rcases eq_or_lt_of_le htr with rfl | hlt
    · exact le_rfl
    · have hleft_le : leftSurvival ζ r ω ≤ survivalProcess ζ t ω := by
        have htend : Tendsto (fun s : ℝ≥0 ↦ survivalProcess ζ s ω) (𝓝[<] r)
            (𝓝 (leftSurvival ζ r ω)) := by
          simpa [hp.hZleft r] using hp.hζcad.tendsto_nhdsLT_leftLim r
        have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, hlt⟩
        refine le_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
        exact hp.hanti hs.1.le
      exact hleft_le.trans (fundamentalPath_Z_le_leftSurvival hp t)

/-- For a good path, `Z_t = 0` forces `τ < ∞` and `τ ≤ t`. -/
private lemma fundamentalPath_Z_zero_tau_le (hp : FundamentalPath τ χ η ζ V ω) {t : ℝ≥0}
    (hZ : survivalProcess ζ t ω = 0) : τ ω ≠ ⊤ ∧ τ ω ≤ (t : WithTop ℝ≥0) := by
  constructor
  · intro htop
    have hlt : (t : WithTop ℝ≥0) < τ ω := by simpa [htop] using WithTop.coe_lt_top t
    exact (ne_of_gt (fundamentalPath_Z_pos_before hp hlt)) hZ
  · by_contra h
    have hlt : (t : WithTop ℝ≥0) < τ ω := lt_of_not_ge h
    exact (ne_of_gt (fundamentalPath_Z_pos_before hp hlt)) hZ

/-- A measure with no mass at time `0` and no mass beyond `τ` has full mass on `(0, t]` for `t ≥ τ`.
-/
private lemma measure_Ioc_prod_univ_eq_univ_of_support (μ : Measure (ℝ≥0 × S)) {τv : WithTop ℝ≥0}
    (hzero : μ ({0} ×ˢ (Set.univ : Set S)) = 0)
    (hsupp : μ {p : ℝ≥0 × S | τv < (p.1 : WithTop ℝ≥0)} = 0)
    {t : ℝ≥0} (ht : τv ≤ (t : WithTop ℝ≥0)) :
    μ (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) = μ Set.univ := by
  have hmeas : MeasurableSet (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hcompl_sub : (Set.Ioc 0 t ×ˢ (Set.univ : Set S))ᶜ ⊆
      ({0} ×ˢ (Set.univ : Set S)) ∪ {p : ℝ≥0 × S | τv < (p.1 : WithTop ℝ≥0)} := by
    intro p hp
    by_cases hp0 : p.1 = 0
    · left
      exact Set.mk_mem_prod hp0 (Set.mem_univ p.2)
    · right
      have hpnot : ¬ (0 < p.1 ∧ p.1 ≤ t) := by
        intro hmem
        exact hp ⟨hmem, trivial⟩
      have hpos : 0 < p.1 := lt_of_le_of_ne zero_le (Ne.symm hp0)
      have ht_lt : t < p.1 := lt_of_not_ge (fun hle => hpnot ⟨hpos, hle⟩)
      exact lt_of_le_of_lt ht (WithTop.coe_lt_coe.mpr ht_lt)
  have hcompl_zero : μ (Set.Ioc 0 t ×ˢ (Set.univ : Set S))ᶜ = 0 :=
    measure_mono_null hcompl_sub (measure_union_null hzero hsupp)
  have h := measure_union (μ := μ) (s₁ := Set.Ioc 0 t ×ˢ (Set.univ : Set S))
    (s₂ := (Set.Ioc 0 t ×ˢ (Set.univ : Set S))ᶜ)
    disjoint_compl_right hmeas.compl
  rw [Set.union_compl_self, hcompl_zero, add_zero] at h
  exact h.symm

/-- For a good path, `η` has no mass beyond `τ`. -/
private lemma fundamentalPath_eta_supp (hp : FundamentalPath τ χ η ζ V ω) :
    η ω {p : ℝ≥0 × S | τ ω < (p.1 : WithTop ℝ≥0)} = 0 := by
  have hmeas := measurableSet_lt_coe_fst (S := S) (τ ω)
  rw [hp.hηeq, weightedMeasure, withDensity_apply _ hmeas]
  exact setLIntegral_measure_zero _ _ hp.hζsupp

/-- For a good path, `ζ` has full mass on `(0, t]` whenever `t ≥ τ`. -/
private lemma fundamentalPath_zeta_Ioc_eq_univ (hp : FundamentalPath τ χ η ζ V ω) {t : ℝ≥0}
    (ht : τ ω ≤ (t : WithTop ℝ≥0)) :
    ζ ω (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) = ζ ω Set.univ :=
  measure_Ioc_prod_univ_eq_univ_of_support (ζ ω) hp.hζzero hp.hζsupp ht

/-- For a good path, `Z_{τ-} ≤ Z_t` for `t < τ`. -/
private lemma fundamentalPath_survivalBefore_le_Z (hp : FundamentalPath τ χ η ζ V ω) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < τ ω) : survivalBefore ζ τ ω ≤ survivalProcess ζ t ω := by
  classical
  cases hτ : τ ω with
  | top =>
    rw [hp.hZbeforeTop hτ]
    refine le_of_tendsto hp.hZtop ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hp.hanti hs
  | coe r =>
    have htr : t < r := WithTop.coe_lt_coe.mp (by simpa [hτ] using ht)
    rw [hp.hZbeforeFin r hτ]
    have htend : Tendsto (fun s : ℝ≥0 ↦ survivalProcess ζ s ω) (𝓝[<] r)
        (𝓝 (leftSurvival ζ r ω)) := by
      simpa [hp.hZleft r] using hp.hζcad.tendsto_nhdsLT_leftLim r
    have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, htr⟩
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT htr] with s hs
    exact hp.hanti hs.1.le

/-- A finite bound for `Y_t = Z_t⁻¹` along a good path. -/
private lemma fundamentalPath_inv_Z_le (hp : FundamentalPath τ χ η ζ V ω) (t : ℝ≥0) :
    (survivalProcess ζ t ω)⁻¹ ≤
      max (survivalBefore ζ τ ω)⁻¹
        (if terminalSurvival ζ ω = 0 then 0 else (terminalSurvival ζ ω)⁻¹) := by
  by_cases hlt : (t : WithTop ℝ≥0) < τ ω
  · have hle := fundamentalPath_survivalBefore_le_Z hp hlt
    exact (inv_anti₀ hp.hposBefore hle).trans (le_max_left _ _)
  · have hge : τ ω ≤ (t : WithTop ℝ≥0) := le_of_not_gt hlt
    rw [hp.hZeqTerm t hge]
    by_cases hz : terminalSurvival ζ ω = 0
    · simp [hz]
    · have hnonneg : 0 ≤ terminalSurvival ζ ω := by
        simpa [hp.hZeqTerm t hge] using hp.hnonneg t
      simp [hz]

/-- The complement of `{p.1 ≤ τ ω}` has zero `ζ`-measure. -/
private lemma fundamentalPath_zeta_compl_le_tau_zero (hp : FundamentalPath τ χ η ζ V ω) :
    ζ ω {p : ℝ≥0 × S | (p.1 : WithTop ℝ≥0) ≤ τ ω}ᶜ = 0 := by
  have hsub : {p : ℝ≥0 × S | (p.1 : WithTop ℝ≥0) ≤ τ ω}ᶜ ⊆
      ({0} ×ˢ (Set.univ : Set S)) ∪ {p : ℝ≥0 × S | τ ω < (p.1 : WithTop ℝ≥0)} := by
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp
    by_cases h0 : p.1 = 0
    · left
      exact Set.mk_mem_prod h0 (Set.mem_univ p.2)
    · right
      exact hp
  exact measure_mono_null hsub (measure_union_null hp.hζzero hp.hζsupp)

/-- The weight of `η` with respect to `ζ` is bounded by `(Z_{τ-})⁻¹`. -/
private lemma fundamentalPath_eta_le_smul_zeta (hp : FundamentalPath τ χ η ζ V ω) :
    η ω ≤ (ENNReal.ofReal (survivalBefore ζ τ ω))⁻¹ • ζ ω := by
  let C : ℝ≥0∞ := (ENNReal.ofReal (survivalBefore ζ τ ω))⁻¹
  have hleft_meas : Measurable fun p : ℝ≥0 × S => leftSurvival ζ p.1 ω := by
    have hmeas_left : Measurable (Function.leftLim (fun s ↦ survivalProcess ζ s ω)) :=
      measurable_leftLim_of_isCadlag hp.hζcad
    have hcomp : (fun p : ℝ≥0 × S => leftSurvival ζ p.1 ω) =
        (Function.leftLim (fun s ↦ survivalProcess ζ s ω)) ∘ Prod.fst := by
      funext p
      exact (hp.hZleft p.1).symm
    rw [hcomp]
    exact hmeas_left.comp measurable_fst
  have hae : ∀ᵐ p ∂ζ ω, (ENNReal.ofReal (leftSurvival ζ p.1 ω))⁻¹ ≤ C := by
    rw [ae_iff]
    refine measure_mono_null ?_ (fundamentalPath_zeta_compl_le_tau_zero hp)
    intro p hpnot
    by_contra hmem
    apply hpnot
    have hmem' : (p.1 : WithTop ℝ≥0) ≤ τ ω := by simpa using hmem
    have hle := fundamentalPath_survivalBefore_le_leftSurvival hp hmem'
    have hof : ENNReal.ofReal (survivalBefore ζ τ ω) ≤
        ENNReal.ofReal (leftSurvival ζ p.1 ω) := ENNReal.ofReal_le_ofReal hle
    exact ENNReal.inv_le_inv' hof
  have hle_weighted : weightedMeasure
      (fun t ω' _ ↦ (ENNReal.ofReal (leftSurvival ζ t ω'))⁻¹) ζ ω ≤
      (ζ ω).withDensity (fun _ ↦ C) := by
    rw [weightedMeasure]
    exact withDensity_mono hae
  rw [hp.hηeq]
  simpa [C, withDensity_const] using hle_weighted

/-- On a good path, `V` is integrable with respect to `η`. -/
private lemma fundamentalPath_integrable_V_eta (hp : FundamentalPath τ χ η ζ V ω) :
    Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (η ω) := by
  let C : ℝ≥0∞ := (ENNReal.ofReal (survivalBefore ζ τ ω))⁻¹
  have hCeq : C = ENNReal.ofReal (survivalBefore ζ τ ω)⁻¹ :=
    (ENNReal.ofReal_inv_of_pos hp.hposBefore).symm
  have hCne : C ≠ ∞ := by
    rw [hCeq]
    exact ENNReal.ofReal_ne_top
  have hηle : η ω ≤ C • ζ ω := by
    simpa [C] using fundamentalPath_eta_le_smul_zeta hp
  exact (hp.hVint.smul_measure hCne).mono_measure hηle

/-- On a good path, the discounted integrand is integrable with respect to `η`. -/
private lemma fundamentalPath_integrable_discountedIntegrand
    (hp : FundamentalPath τ χ η ζ V ω) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hV : IsPredictableOnMarks 𝓕 V) :
    Integrable (fun p : ℝ≥0 × S ↦ discountedIntegrand V ζ p.1 ω p.2) (η ω) := by
  classical
  have : IsFiniteMeasure (η ω) := ⟨hp.hηfin⟩
  let Yb : ℝ := max (survivalBefore ζ τ ω)⁻¹
    (if terminalSurvival ζ ω = 0 then 0 else (terminalSurvival ζ ω)⁻¹)
  let A : ℝ := ∫ p : ℝ≥0 × S, ‖V p.1 ω p.2‖ ∂ζ ω
  have hYb_nonneg : 0 ≤ Yb := by
    apply le_max_of_le_left
    exact inv_nonneg.mpr hp.hposBefore.le
  have hA_nonneg : 0 ≤ A := integral_nonneg (fun p => norm_nonneg _)
  have hF_bound : ∀ t : ℝ≥0, |markedIntegral V ζ t ω| ≤ A := by
    intro t
    let s : Set (ℝ≥0 × S) := Set.Ioc 0 t ×ˢ (Set.univ : Set S)
    have hIntOn : IntegrableOn (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) s (ζ ω) :=
      hp.hVint.integrableOn
    have h1 : |∫ p in s, V p.1 ω p.2 ∂ζ ω| =
        ‖∫ p in s, V p.1 ω p.2 ∂ζ ω‖ := (Real.norm_eq_abs _).symm
    have h2 : ‖∫ p in s, V p.1 ω p.2 ∂ζ ω‖ ≤
        ∫ p in s, ‖V p.1 ω p.2‖ ∂ζ ω :=
      norm_integral_le_integral_norm _
    have h3 : ∫ p in s, ‖V p.1 ω p.2‖ ∂ζ ω ≤ A :=
      setIntegral_le_integral hp.hVint.norm (Eventually.of_forall (fun p => norm_nonneg _))
    exact h1.trans_le (h2.trans h3)
  have hUpred_meas : Measurable fun p : ℝ≥0 × S ↦ predictableDiscountedIntegrand V ζ p.1 ω p.2 :=
    measurable_prodMk_of_isPredictableOnMarks (isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) (P := P)
      (τ := τ) (η := η) hζ hV) ω
  have hU_aestrong : AEStronglyMeasurable (fun p : ℝ≥0 × S ↦ discountedIntegrand V ζ p.1 ω p.2) (η ω) := by
    refine hUpred_meas.aestronglyMeasurable.congr ?_
    filter_upwards with p
    exact predictableDiscountedIntegrand_eq_discountedIntegrand hV hp.hVint p.1 p.2
  let g : ℝ≥0 × S → ℝ := fun p => ‖V p.1 ω p.2‖ + Yb * A
  have hg_nonneg : ∀ p, 0 ≤ g p := fun p => by
    simp only [g]
    exact add_nonneg (norm_nonneg _) (mul_nonneg hYb_nonneg hA_nonneg)
  have hg_int : Integrable g (η ω) := by
    have h1 : Integrable (fun p : ℝ≥0 × S ↦ ‖V p.1 ω p.2‖) (η ω) :=
      (fundamentalPath_integrable_V_eta hp).norm
    exact h1.add (integrable_const (Yb * A))
  refine hg_int.mono hU_aestrong ?_
  filter_upwards with p
  have hZnonneg : 0 ≤ survivalProcess ζ p.1 ω := hp.hnonneg p.1
  have hYnonneg : 0 ≤ (survivalProcess ζ p.1 ω)⁻¹ := inv_nonneg.mpr hZnonneg
  have hYle : (survivalProcess ζ p.1 ω)⁻¹ ≤ Yb := fundamentalPath_inv_Z_le hp p.1
  have hFle := hF_bound p.1
  have hbound : ‖discountedIntegrand V ζ p.1 ω p.2‖ ≤ g p := by
    simp only [discountedIntegrand, g]
    calc
      ‖V p.1 ω p.2 + (survivalProcess ζ p.1 ω)⁻¹ * markedIntegral V ζ p.1 ω‖
          ≤ ‖V p.1 ω p.2‖ + ‖(survivalProcess ζ p.1 ω)⁻¹ * markedIntegral V ζ p.1 ω‖ :=
            norm_add_le _ _
      _ = ‖V p.1 ω p.2‖ + (survivalProcess ζ p.1 ω)⁻¹ * |markedIntegral V ζ p.1 ω| := by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hYnonneg]
      _ ≤ ‖V p.1 ω p.2‖ + Yb * A := by
            gcongr
  have hgnorm : ‖g p‖ = g p := Real.norm_of_nonneg (hg_nonneg p)
  rw [hgnorm]
  exact hbound

/-- `leftSurvival` is nonnegative for every time. -/
private lemma fundamentalPath_leftSurvival_nonneg (hp : FundamentalPath τ χ η ζ V ω) (s : ℝ≥0) :
    0 ≤ leftSurvival ζ s ω := by
  have hle : ζ ω (Set.Iio s ×ˢ (Set.univ : Set S)) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans hp.hζle
  have hreal : (ζ ω (Set.Iio s ×ˢ (Set.univ : Set S))).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hle
  simp only [leftSurvival]
  linarith

/-- The marginal `η.fst` has no atom at `0`. -/
private lemma fundamentalPath_eta_fst_singleton_zero (hp : FundamentalPath τ χ η ζ V ω) :
    (η ω).fst {0} = 0 := by
  rw [Measure.fst_apply (measurableSet_singleton (0 : ℝ≥0))]
  have hpre : Prod.fst ⁻¹' ({0} : Set ℝ≥0) = ({0} ×ˢ (Set.univ : Set S) : Set (ℝ≥0 × S)) := by
    ext p
    simp
  rw [hpre]
  exact hp.hηzero

/-- For `s > 0`, `Z_s = Z_{s-} (1 - η{s})` along a good path. -/
private lemma fundamentalPath_Z_eq_leftSurvival_mul_one_sub (hp : FundamentalPath τ χ η ζ V ω)
    {s : ℝ≥0} (hs : 0 < s) :
    survivalProcess ζ s ω = leftSurvival ζ s ω * (1 - ((η ω).fst {s}).toReal) := by
  have hIoc_eq : ζ ω (Set.Ioc 0 s ×ˢ (Set.univ : Set S)) =
      ζ ω (Set.Ioo 0 s ×ˢ (Set.univ : Set S)) + ζ ω ({s} ×ˢ (Set.univ : Set S)) := by
    have hset : Set.Ioc 0 s ×ˢ (Set.univ : Set S) =
        (Set.Ioo 0 s ×ˢ (Set.univ : Set S)) ∪ ({s} ×ˢ (Set.univ : Set S)) := by
      ext p
      simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_univ, and_true]
      constructor
      · rintro ⟨h0, hle⟩
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact Or.inl ⟨h0, hlt⟩
        · exact Or.inr rfl
      · rintro (⟨h0, hlt⟩ | rfl)
        · exact ⟨h0, hlt.le⟩
        · exact ⟨hs, le_rfl⟩
    have hdisj : Disjoint (Set.Ioo 0 s ×ˢ (Set.univ : Set S))
        ({s} ×ˢ (Set.univ : Set S)) := by
      refine Set.disjoint_left.mpr ?_
      intro p hp1 hp2
      simp only [Set.mem_prod, Set.mem_univ, and_true] at hp1 hp2
      rw [hp2] at hp1
      exact (lt_irrefl s) hp1.2
    rw [hset]
    exact measure_union hdisj ((measurableSet_singleton s).prod MeasurableSet.univ)
  have hIio_set : Set.Iio s ×ˢ (Set.univ : Set S) =
      ({0} ×ˢ (Set.univ : Set S)) ∪ (Set.Ioo 0 s ×ˢ (Set.univ : Set S)) := by
    ext p
    simp only [Set.mem_prod, Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo,
      Set.mem_univ, and_true]
    constructor
    · intro hps
      by_cases hp0 : p.1 = 0
      · exact Or.inl hp0
      · exact Or.inr ⟨lt_of_le_of_ne zero_le (Ne.symm hp0), hps⟩
    · rintro (h0 | ⟨_, hlt⟩)
      · rw [h0]
        exact hs
      · exact hlt
  have hIio_measure : ζ ω (Set.Iio s ×ˢ (Set.univ : Set S)) =
      ζ ω (Set.Ioo 0 s ×ˢ (Set.univ : Set S)) := by
    have hdisj : Disjoint ({0} ×ˢ (Set.univ : Set S))
        (Set.Ioo 0 s ×ˢ (Set.univ : Set S)) := by
      refine Set.disjoint_left.mpr ?_
      intro p hp1 hp2
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true] at hp1
      simp only [Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true] at hp2
      rw [hp1] at hp2
      exact (lt_irrefl (0 : ℝ≥0)) hp2.1
    rw [hIio_set]
    exact (measure_union hdisj (measurableSet_Ioo.prod MeasurableSet.univ)).trans
      (by rw [hp.hζzero, zero_add])
  have hζ_atom_enn : ζ ω ({s} ×ˢ (Set.univ : Set S)) =
      ENNReal.ofReal (leftSurvival ζ s ω) * η ω ({s} ×ˢ (Set.univ : Set S)) := by
    rw [hp.hζeq]
    unfold weightedMeasure
    rw [withDensity_apply _ ((measurableSet_singleton s).prod MeasurableSet.univ)]
    have hcongr : ∫⁻ p in ({s} ×ˢ (Set.univ : Set S)),
        ENNReal.ofReal (leftSurvival ζ p.1 ω) ∂η ω =
        ∫⁻ p in ({s} ×ˢ (Set.univ : Set S)),
          ENNReal.ofReal (leftSurvival ζ s ω) ∂η ω := by
      refine setLIntegral_congr_fun ((measurableSet_singleton s).prod MeasurableSet.univ) ?_
      intro p hp
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true] at hp
      change ENNReal.ofReal (leftSurvival ζ p.1 ω) = ENNReal.ofReal (leftSurvival ζ s ω)
      rw [hp]
    rw [hcongr, setLIntegral_const]
  have hfst_s : (η ω).fst {s} = η ω ({s} ×ˢ (Set.univ : Set S)) := by
    rw [Measure.fst_apply (measurableSet_singleton s)]
    congr 1
    ext p
    simp
  have hζ_atom_real : (ζ ω ({s} ×ˢ (Set.univ : Set S))).toReal =
      leftSurvival ζ s ω * ((η ω).fst {s}).toReal := by
    rw [hζ_atom_enn, hfst_s, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (fundamentalPath_leftSurvival_nonneg hp s)]
  have hfin1 : ζ ω (Set.Ioo 0 s ×ˢ (Set.univ : Set S)) ≠ ∞ := by
    have hle : ζ ω (Set.Ioo 0 s ×ˢ (Set.univ : Set S)) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans hp.hζle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hfin2 : ζ ω ({s} ×ˢ (Set.univ : Set S)) ≠ ∞ := by
    have hle : ζ ω ({s} ×ˢ (Set.univ : Set S)) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans hp.hζle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hIoc_real : (ζ ω (Set.Ioc 0 s ×ˢ (Set.univ : Set S))).toReal =
      (ζ ω (Set.Ioo 0 s ×ˢ (Set.univ : Set S))).toReal +
        (ζ ω ({s} ×ˢ (Set.univ : Set S))).toReal := by
    rw [hIoc_eq, ENNReal.toReal_add hfin1 hfin2]
  have hZdef : survivalProcess ζ s ω =
      1 - (ζ ω (Set.Ioc 0 s ×ˢ (Set.univ : Set S))).toReal := rfl
  have hLdef : leftSurvival ζ s ω =
      1 - (ζ ω (Set.Ioo 0 s ×ˢ (Set.univ : Set S))).toReal := by
    simp only [leftSurvival]
    rw [hIio_measure]
  calc
    survivalProcess ζ s ω = 1 - (ζ ω (Set.Ioc 0 s ×ˢ (Set.univ : Set S))).toReal := hZdef
    _ = 1 - ((ζ ω (Set.Ioo 0 s ×ˢ (Set.univ : Set S))).toReal +
        (ζ ω ({s} ×ˢ (Set.univ : Set S))).toReal) := by rw [hIoc_real]
    _ = 1 - (ζ ω (Set.Ioo 0 s ×ˢ (Set.univ : Set S))).toReal -
        leftSurvival ζ s ω * ((η ω).fst {s}).toReal := by
      rw [hζ_atom_real]
      ring
    _ = leftSurvival ζ s ω * (1 - ((η ω).fst {s}).toReal) := by
      rw [hLdef]
      ring

/-- An elementary integral identity on `ℝ≥0` when the measure has no atom at `0`. -/
private lemma integral_Iio_eq_Ioo_of_no_atom_zero (ν : Measure ℝ≥0) (h0 : ν {0} = 0)
    {f : ℝ≥0 → ℝ} {s : ℝ≥0} :
    ∫ x in Set.Iio s, f x ∂ν = ∫ x in Set.Ioo 0 s, f x ∂ν := by
  apply setIntegral_congr_set
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null ?_ (by simpa using h0)
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_Ioo] at hx
    have hx0 : ¬ (0 < x) := fun h => hx.2 ⟨h, hx.1⟩
    simp only [Set.mem_singleton_iff]
    exact le_antisymm (le_of_not_gt hx0) zero_le
  · have hempty : Set.Ioo (0 : ℝ≥0) s \ Set.Iio s = ∅ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_Iio, Set.mem_empty_iff_false]
      tauto
    rw [hempty, measure_empty]

/-- For a good path and `s > 0` with `Z_s > 0`, the initial value formula for `Y_{s-}`. -/
private lemma fundamentalPath_Yleft_eq (hp : FundamentalPath τ χ η ζ V ω) {s : ℝ≥0} (hs : 0 < s)
    (hZpos : 0 < survivalProcess ζ s ω) :
    (leftSurvival ζ s ω)⁻¹ = 1 + ∫ u in Set.Iio s, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst := by
  have hν0 : (η ω).fst {0} = 0 := fundamentalPath_eta_fst_singleton_zero hp
  have hYeq_s := hp.hYeq s hZpos
  have hint_Ioc : IntegrableOn (fun u ↦ (survivalProcess ζ u ω)⁻¹) (Set.Ioc 0 s) (η ω).fst := hYeq_s.1
  have hYeq_val : (survivalProcess ζ s ω)⁻¹ =
      1 + ∫ u in Set.Ioc 0 s, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst := hYeq_s.2
  let a : ℝ := ((η ω).fst {s}).toReal
  have hIoc_eq_set : Set.Ioc 0 s = Set.Ioo 0 s ∪ ({s} : Set ℝ≥0) := by
    ext u
    simp only [Set.mem_Ioc, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, hle⟩
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact Or.inl ⟨h0, hlt⟩
      · exact Or.inr rfl
    · rintro (⟨h0, hlt⟩ | rfl)
      · exact ⟨h0, hlt.le⟩
      · exact ⟨hs, le_rfl⟩
  have hint_oo : IntegrableOn (fun u ↦ (survivalProcess ζ u ω)⁻¹) (Set.Ioo 0 s) (η ω).fst :=
    hint_Ioc.mono_set (by
      intro u hu
      exact ⟨hu.1, hu.2.le⟩)
  have hint_sing : IntegrableOn (fun u ↦ (survivalProcess ζ u ω)⁻¹) ({s} : Set ℝ≥0) (η ω).fst :=
    hint_Ioc.mono_set (by intro u hu; simp only [Set.mem_singleton_iff] at hu; subst hu; exact ⟨hs, le_rfl⟩)
  have hsplit : ∫ u in Set.Ioc 0 s, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst =
      ∫ u in Set.Ioo 0 s, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst +
        ∫ u in ({s} : Set ℝ≥0), (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst := by
    rw [hIoc_eq_set]
    have hdisj : Disjoint (Set.Ioo 0 s) ({s} : Set ℝ≥0) := by
      refine Set.disjoint_left.mpr ?_
      intro u hu1 hu2
      simp only [Set.mem_Ioo] at hu1
      simp only [Set.mem_singleton_iff] at hu2
      rw [hu2] at hu1
      exact (lt_irrefl s) hu1.2
    exact setIntegral_union (s := Set.Ioo 0 s) (t := ({s} : Set ℝ≥0))
      hdisj (measurableSet_singleton s) hint_oo hint_sing
  have hsing_val : ∫ u in ({s} : Set ℝ≥0), (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst =
      a * (survivalProcess ζ s ω)⁻¹ := by
    rw [integral_singleton]
    simp [a, Measure.real, smul_eq_mul, mul_comm]
  have hYeq_Ioo : (survivalProcess ζ s ω)⁻¹ =
      1 + ∫ u in Set.Ioo 0 s, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst + a * (survivalProcess ζ s ω)⁻¹ := by
    calc
      (survivalProcess ζ s ω)⁻¹ =
          1 + ∫ u in Set.Ioc 0 s, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst := hYeq_val
      _ = 1 + (∫ u in Set.Ioo 0 s, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst +
            ∫ u in ({s} : Set ℝ≥0), (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst) := by rw [hsplit]
      _ = 1 + (∫ u in Set.Ioo 0 s, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst +
            a * (survivalProcess ζ s ω)⁻¹) := by rw [hsing_val]
      _ = 1 + ∫ u in Set.Ioo 0 s, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst +
            a * (survivalProcess ζ s ω)⁻¹ := by rw [add_assoc]
  have hZrel := fundamentalPath_Z_eq_leftSurvival_mul_one_sub hp hs
  have hLpos : 0 < leftSurvival ζ s ω := by
    have hnonneg := fundamentalPath_leftSurvival_nonneg hp s
    rcases lt_or_eq_of_le hnonneg with hpos | hzero
    · exact hpos
    · exfalso
      have hz : leftSurvival ζ s ω = 0 := hzero.symm
      rw [hz, zero_mul] at hZrel
      linarith
  have h1a_pos : 0 < 1 - a := by
    have hprod : 0 < leftSurvival ζ s ω * (1 - a) := by
      simpa [hZrel] using hZpos
    have hprod' : 0 < (1 - a) * leftSurvival ζ s ω := by rw [mul_comm]; exact hprod
    exact pos_of_mul_pos_left hprod' hLpos.le
  have hY_mul : (survivalProcess ζ s ω)⁻¹ * (1 - a) = (leftSurvival ζ s ω)⁻¹ := by
    rw [hZrel]
    change ((leftSurvival ζ s ω * (1 - ((η ω).fst {s}).toReal))⁻¹) *
        (1 - ((η ω).fst {s}).toReal) = (leftSurvival ζ s ω)⁻¹
    have hLne : leftSurvival ζ s ω ≠ 0 := hLpos.ne'
    have h1ne : 1 - ((η ω).fst {s}).toReal ≠ 0 := by simpa [a] using h1a_pos.ne'
    field_simp [hLne, h1ne]
  have hsub : (survivalProcess ζ s ω)⁻¹ - a * (survivalProcess ζ s ω)⁻¹ =
      1 + ∫ u in Set.Ioo 0 s, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst := by
    linarith [hYeq_Ioo]
  have hfactor : (survivalProcess ζ s ω)⁻¹ - a * (survivalProcess ζ s ω)⁻¹ =
      (survivalProcess ζ s ω)⁻¹ * (1 - a) := by ring
  rw [hfactor, hY_mul] at hsub
  rw [integral_Iio_eq_Ioo_of_no_atom_zero (s := s) (η ω).fst hν0 (f := fun u : ℝ≥0 => (survivalProcess ζ u ω)⁻¹)]
  exact hsub

/-- For a good path and `Z_t > 0`, `Y_t - Y_{s-}` is the integral of `Y` over `[s,t]`. -/
private lemma fundamentalPath_Y_diff_eq_integral (hp : FundamentalPath τ χ η ζ V ω) {s t : ℝ≥0}
    (hs : 0 < s) (hst : s ≤ t) (hZt : 0 < survivalProcess ζ t ω) :
    (survivalProcess ζ t ω)⁻¹ - (leftSurvival ζ s ω)⁻¹ =
      ∫ r in Set.Icc s t, (survivalProcess ζ r ω)⁻¹ ∂(η ω).fst := by
  have hZs_pos : 0 < survivalProcess ζ s ω := lt_of_lt_of_le hZt (hp.hanti hst)
  have hYeq_t := hp.hYeq t hZt
  have hYleft := fundamentalPath_Yleft_eq hp hs hZs_pos
  have hint_t : IntegrableOn (fun u ↦ (survivalProcess ζ u ω)⁻¹) (Set.Ioc 0 t) (η ω).fst := hYeq_t.1
  have hIoc_eq_set : Set.Ioc 0 t = Set.Ioo 0 s ∪ (Set.Icc s t : Set ℝ≥0) := by
    ext u
    simp only [Set.mem_Ioc, Set.mem_Ioo, Set.mem_union, Set.mem_Icc]
    constructor
    · rintro ⟨h0, hle⟩
      by_cases hus : u < s
      · exact Or.inl ⟨h0, hus⟩
      · exact Or.inr ⟨le_of_not_gt hus, hle⟩
    · rintro (⟨h0, hlt⟩ | ⟨hle, hle'⟩)
      · exact ⟨h0, hlt.le.trans hst⟩
      · exact ⟨hs.trans_le hle, hle'⟩
  have hint_oo : IntegrableOn (fun u ↦ (survivalProcess ζ u ω)⁻¹) (Set.Ioo 0 s) (η ω).fst :=
    hint_t.mono_set (by
      intro u hu
      exact ⟨hu.1, hu.2.le.trans hst⟩)
  have hint_Icc : IntegrableOn (fun u ↦ (survivalProcess ζ u ω)⁻¹) (Set.Icc s t) (η ω).fst :=
    hint_t.mono_set (by
      intro u hu
      exact ⟨hs.trans_le hu.1, hu.2⟩)
  have hsplit : ∫ u in Set.Ioc 0 t, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst =
      ∫ u in Set.Ioo 0 s, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst +
        ∫ u in Set.Icc s t, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst := by
    rw [hIoc_eq_set]
    have hdisj : Disjoint (Set.Ioo 0 s) (Set.Icc s t) := by
      refine Set.disjoint_left.mpr ?_
      intro u hu1 hu2
      simp only [Set.mem_Ioo] at hu1
      simp only [Set.mem_Icc] at hu2
      exact not_lt_of_ge hu2.1 hu1.2
    exact setIntegral_union (s := Set.Ioo 0 s) (t := Set.Icc s t)
      hdisj measurableSet_Icc hint_oo hint_Icc
  have hIio_eq := integral_Iio_eq_Ioo_of_no_atom_zero (s := s) (η ω).fst (fundamentalPath_eta_fst_singleton_zero hp) (f := fun u : ℝ≥0 => (survivalProcess ζ u ω)⁻¹)
  have hYt_val : (survivalProcess ζ t ω)⁻¹ =
      1 + ∫ u in Set.Ioc 0 t, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst := hYeq_t.2
  have hYs_val : (leftSurvival ζ s ω)⁻¹ =
      1 + ∫ u in Set.Iio s, (survivalProcess ζ u ω)⁻¹ ∂(η ω).fst := hYleft
  rw [hYt_val, hsplit, hYs_val, ← hIio_eq]
  ring

/-- On a good path, when `Z_t > 0`, every left limit `Z_{r-}` for `r ≤ t` is positive. -/
private lemma fundamentalPath_leftSurvival_pos_of_Z_pos (hp : FundamentalPath τ χ η ζ V ω)
    {r t : ℝ≥0} (hrt : r ≤ t) (hZt : 0 < survivalProcess ζ t ω) :
    0 < leftSurvival ζ r ω := by
  by_cases hr0 : r = 0
  · subst hr0
    simp [leftSurvival]
  · by_cases hrτ : (r : WithTop ℝ≥0) ≤ τ ω
    · exact fundamentalPath_leftSurvival_pos hp hrτ
    · have hτ_lt : τ ω < (r : WithTop ℝ≥0) := lt_of_not_ge hrτ
      have hτ_ne_top : τ ω ≠ ⊤ := by
        intro htop
        rw [htop] at hτ_lt
        exact (not_lt_of_ge le_top) hτ_lt
      have hτt : τ ω ≤ (t : WithTop ℝ≥0) := le_trans hτ_lt.le (WithTop.coe_le_coe.mpr hrt)
      have hterm : terminalSurvival ζ ω = survivalProcess ζ t ω := (hp.hZeqTerm t hτt).symm
      have hτ_untop_pos : 0 < (τ ω).untopD 0 := by
        cases h : τ ω with
        | top => exact absurd h hτ_ne_top
        | coe q =>
          have hq : 0 < q := by
            have hqne : q ≠ 0 := by
              intro hq0
              have hzero : τ ω = (0 : ℝ≥0) := by simp [h, hq0]
              exact hp.htau_pos.ne' hzero
            exact lt_of_le_of_ne zero_le (Ne.symm hqne)
          rw [WithTop.untopD_coe]
          exact hq
      have hτ_eq_untop : (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) = τ ω := by
        cases h : τ ω with
        | top => exact absurd h hτ_ne_top
        | coe q =>
          rw [WithTop.untopD_coe]
      have hτ_untop_lt : (τ ω).untopD 0 < r := by
        cases h : τ ω with
        | top => exact absurd h hτ_ne_top
        | coe q =>
          rw [WithTop.untopD_coe]
          exact WithTop.coe_lt_coe.mp (by simpa [h] using hτ_lt)
      have hIoc_τ_sub : Set.Ioc 0 ((τ ω).untopD 0) ×ˢ (Set.univ : Set S) ⊆
          Set.Iio r ×ˢ (Set.univ : Set S) := by
        intro p hp'
        exact ⟨lt_of_le_of_lt hp'.1.2 hτ_untop_lt, trivial⟩
      have hζIio_eq : ζ ω (Set.Iio r ×ˢ (Set.univ : Set S)) = ζ ω Set.univ := by
        apply le_antisymm (measure_mono (Set.subset_univ _))
        calc
          ζ ω Set.univ = ζ ω (Set.Ioc 0 ((τ ω).untopD 0) ×ˢ (Set.univ : Set S)) := by
            symm
            rw [fundamentalPath_zeta_Ioc_eq_univ hp (by rw [hτ_eq_untop])]
          _ ≤ ζ ω (Set.Iio r ×ˢ (Set.univ : Set S)) := measure_mono hIoc_τ_sub
      have hleft_eq : leftSurvival ζ r ω = terminalSurvival ζ ω := by
        simp only [leftSurvival, terminalSurvival, hζIio_eq]
      rw [hleft_eq, hterm]
      exact hZt

/-- Fixing `ω`, a process measurable for the predictable σ-field is measurable in time. -/
private lemma measurable_time_section_of_predictable {f : ℝ≥0 → Ω → ℝ}
    (hf : Measurable[𝓕.predictable] (Function.uncurry f)) (ω : Ω) :
    Measurable fun t : ℝ≥0 => f t ω := by
  have hg : @Measurable ℝ≥0 (ℝ≥0 × Ω) inferInstance 𝓕.predictable
      fun t : ℝ≥0 => (t, ω) := by
    apply measurable_generateFrom
    rintro s (⟨A, _hA, rfl⟩ | ⟨i, A, _hA, rfl⟩)
    · by_cases hω : ω ∈ A
      · have hpre : (fun t : ℝ≥0 => (t, ω)) ⁻¹' ({⊥} ×ˢ A) = {⊥} := by
          ext t
          simp [hω]
        rw [hpre]
        exact measurableSet_singleton _
      · have hpre : (fun t : ℝ≥0 => (t, ω)) ⁻¹' ({⊥} ×ˢ A) = ∅ := by
          ext t
          simp [hω]
        rw [hpre]
        exact MeasurableSet.empty
    · by_cases hω : ω ∈ A
      · have hpre : (fun t : ℝ≥0 => (t, ω)) ⁻¹' (Set.Ioi i ×ˢ A) = Set.Ioi i := by
          ext t
          simp [hω]
        rw [hpre]
        exact measurableSet_Ioi
      · have hpre : (fun t : ℝ≥0 => (t, ω)) ⁻¹' (Set.Ioi i ×ˢ A) = ∅ := by
          ext t
          simp [hω]
        rw [hpre]
        exact MeasurableSet.empty
  exact hf.comp hg

/-- The integral of a time-only function with respect to a product measure is its integral with
respect to the first marginal. -/
private lemma integral_comp_fst_eq_integral_fst (μ : Measure (ℝ≥0 × S)) {H : ℝ≥0 → ℝ} (hH : Measurable H) :
    ∫ p, H p.1 ∂μ = ∫ r, H r ∂μ.fst := by
  rw [Measure.fst]
  exact (integral_map measurable_fst.aemeasurable (hH.aestronglyMeasurable (μ := μ.fst))).symm

/-- The first marginal of the restriction to `(0, t] × S` is the restriction of the first marginal.
-/
private lemma fst_restrict_Ioc_prod_univ (μ : Measure (ℝ≥0 × S)) (t : ℝ≥0) :
    (μ.restrict (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).fst = μ.fst.restrict (Set.Ioc 0 t) := by
  ext B hB
  rw [Measure.fst_apply hB, Measure.restrict_apply (hB.preimage measurable_fst),
    Measure.restrict_apply hB, Measure.fst_apply (hB.inter measurableSet_Ioc)]
  congr 1
  ext p
  simp [Set.preimage]

/-- For fixed `ω`, `leftSurvival` is measurable on `ℝ≥0 × S`. -/
private lemma fundamentalPath_leftSurvival_measurable_fixed (hp : FundamentalPath τ χ η ζ V ω) :
    Measurable fun p : ℝ≥0 × S => leftSurvival ζ p.1 ω := by
  have hmeas_left : Measurable (Function.leftLim (fun s ↦ survivalProcess ζ s ω)) :=
    measurable_leftLim_of_isCadlag hp.hζcad
  have hcomp : (fun p : ℝ≥0 × S => leftSurvival ζ p.1 ω) =
      (Function.leftLim (fun s ↦ survivalProcess ζ s ω)) ∘ Prod.fst := by
    funext p
    exact (hp.hZleft p.1).symm
  rw [hcomp]
  exact hmeas_left.comp measurable_fst

/-- Along a good path, `Z_t ≤ 1`. -/
private lemma fundamentalPath_Z_le_one (_hp : FundamentalPath τ χ η ζ V ω) (t : ℝ≥0) :
    survivalProcess ζ t ω ≤ 1 := by
  have hnonneg : 0 ≤ (ζ ω (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal := ENNReal.toReal_nonneg
  simp only [survivalProcess, markProcess]
  linarith

/-- When `Z_t > 0`, `leftSurvival r ≥ Z_t` for all `r ≤ t`. -/
private lemma fundamentalPath_leftSurvival_ge_Z (hp : FundamentalPath τ χ η ζ V ω) {r t : ℝ≥0}
    (hrt : r ≤ t) (_hZt : 0 < survivalProcess ζ t ω) :
    survivalProcess ζ t ω ≤ leftSurvival ζ r ω := by
  by_cases hr0 : r = 0
  · subst hr0
    have hleft0 : leftSurvival ζ 0 ω = 1 := by simp [leftSurvival]
    rw [hleft0]
    exact fundamentalPath_Z_le_one hp t
  · have hpos : 0 < r := pos_iff_ne_zero.mpr hr0
    exact (hp.hanti hrt).trans (fundamentalPath_Z_le_leftSurvival hp r)

/-- On the support `(0, t]`, integrating `V` with respect to `η` converts to integrating
`V Z_-⁻¹` with respect to `ζ`. -/
private lemma fundamentalPath_integral_eta_eq_left (hp : FundamentalPath τ χ η ζ V ω)
    (_hV : IsPredictableOnMarks 𝓕 V) {t : ℝ≥0} (hZt : 0 < survivalProcess ζ t ω) :
    ∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set S), V p.1 ω p.2 ∂η ω =
      ∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set S),
        V p.1 ω p.2 * (leftSurvival ζ p.1 ω)⁻¹ ∂ζ ω := by
  let s0 : Set (ℝ≥0 × S) := Set.Ioc 0 t ×ˢ (Set.univ : Set S)
  have hs0 : MeasurableSet s0 := measurableSet_Ioc.prod MeasurableSet.univ
  let w : ℝ≥0 × S → ℝ≥0∞ := fun p => (ENNReal.ofReal (leftSurvival ζ p.1 ω))⁻¹
  have hw_meas : Measurable w :=
    (ENNReal.measurable_ofReal.comp (fundamentalPath_leftSurvival_measurable_fixed hp)).inv
  have hw_top : ∀ᵐ p ∂(ζ ω).restrict s0, w p < ∞ := by
    refine ae_restrict_of_forall_mem hs0 ?_
    intro p hp0
    have hLpos : 0 < leftSurvival ζ p.1 ω :=
      fundamentalPath_leftSurvival_pos_of_Z_pos hp hp0.1.2 hZt
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hLpos)
  have hη_eq : η ω = (ζ ω).withDensity w := by
    simpa [weightedMeasure, w] using hp.hηeq
  calc
    ∫ p in s0, V p.1 ω p.2 ∂η ω = ∫ p in s0, V p.1 ω p.2 ∂(ζ ω).withDensity w := by
      rw [hη_eq]
    _ = ∫ p in s0, (w p).toReal • V p.1 ω p.2 ∂ζ ω :=
      setIntegral_withDensity_eq_setIntegral_toReal_smul hw_meas hw_top _ hs0
    _ = ∫ p in s0, V p.1 ω p.2 * (leftSurvival ζ p.1 ω)⁻¹ ∂ζ ω := by
      apply setIntegral_congr_fun hs0
      intro p _hp
      have hLnonneg : 0 ≤ leftSurvival ζ p.1 ω := fundamentalPath_leftSurvival_nonneg hp p.1
      have hto : (w p).toReal = (leftSurvival ζ p.1 ω)⁻¹ := by
        simp only [w, ENNReal.toReal_inv, ENNReal.toReal_ofReal hLnonneg]
      change (w p).toReal • V p.1 ω p.2 = V p.1 ω p.2 * (leftSurvival ζ p.1 ω)⁻¹
      rw [hto, smul_eq_mul, mul_comm]

/-- When `Z_t > 0`, integration by parts on `(0, t]` gives
`∫_{(0, t]} U dη = Z_t⁻¹ ∫_{(0, t]} V dζ`. -/
private lemma fundamentalPath_integral_discountedIntegrand_eq
    (hp : FundamentalPath τ χ η ζ V ω) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hV : IsPredictableOnMarks 𝓕 V) {t : ℝ≥0} (hZt : 0 < survivalProcess ζ t ω) :
    ∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set S),
        discountedIntegrand V ζ p.1 ω p.2 ∂η ω =
      (survivalProcess ζ t ω)⁻¹ * markedIntegral V ζ t ω := by
  classical
  let s0 : Set (ℝ≥0 × S) := Set.Ioc 0 t ×ˢ (Set.univ : Set S)
  let Vf : ℝ≥0 × S → ℝ := fun p => V p.1 ω p.2
  let Yf : ℝ≥0 → ℝ := fun r => (survivalProcess ζ r ω)⁻¹
  let Ff : ℝ≥0 → ℝ := fun r => markedIntegral V ζ r ω
  let Yt : ℝ := Yf t
  have hs0 : MeasurableSet s0 := measurableSet_Ioc.prod MeasurableSet.univ
  have hVf_meas : Measurable Vf := measurable_prodMk_of_isPredictableOnMarks hV ω
  have hZf_meas : Measurable fun r : ℝ≥0 => survivalProcess ζ r ω :=
    measurable_of_isRightContinuous hp.hζcad.isRightContinuous
  have hYf_meas : Measurable Yf := measurable_inv.comp hZf_meas
  have hYt_pos : 0 < Yt := inv_pos.mpr hZt
  have hFf_meas : Measurable Ff := by
    have hpred_meas : Measurable[𝓕.predictable]
        (Function.uncurry fun (r : ℝ≥0) (ω' : Ω) => predictableMarkedIntegral V ζ r ω') :=
      measurable_predictableMarkedIntegral (𝓕 := 𝓕) (P := P) (τ := τ) (η := η) hζ hV
    have hfixed := measurable_time_section_of_predictable (𝓕 := 𝓕) hpred_meas ω
    have hfun : Ff = fun r => predictableMarkedIntegral V ζ r ω := by
      funext r
      exact (predictableMarkedIntegral_eq_markedIntegral hV hp.hVint r).symm
    rw [hfun]
    exact hfixed
  let ψ : (ℝ≥0 × S) → ℝ≥0 → ℝ := fun p r =>
    ({q : (ℝ≥0 × S) × ℝ≥0 | q.1.1 ∈ Set.Ioc 0 t ∧ q.2 ∈ Set.Icc q.1.1 t}).indicator
      (fun q : (ℝ≥0 × S) × ℝ≥0 => Vf q.1 * Yf q.2) (p, r)
  have hψ_meas : Measurable fun q : (ℝ≥0 × S) × ℝ≥0 => ψ q.1 q.2 := by
    have hq1 : Measurable fun q : (ℝ≥0 × S) × ℝ≥0 => q.1.1 := measurable_fst.comp measurable_fst
    have hq2 : Measurable fun q : (ℝ≥0 × S) × ℝ≥0 => q.2 := measurable_snd
    have hA : MeasurableSet {q : (ℝ≥0 × S) × ℝ≥0 | q.1.1 ∈ Set.Ioc 0 t} :=
      measurableSet_Ioc.preimage hq1
    have hB : MeasurableSet {q : (ℝ≥0 × S) × ℝ≥0 | q.2 ∈ Set.Icc q.1.1 t} := by
      have hle1 : MeasurableSet {q : (ℝ≥0 × S) × ℝ≥0 | q.1.1 ≤ q.2} :=
        measurableSet_le hq1 hq2
      have hle2 : MeasurableSet {q : (ℝ≥0 × S) × ℝ≥0 | q.2 ≤ t} :=
        measurableSet_le hq2 measurable_const
      have hset : {q : (ℝ≥0 × S) × ℝ≥0 | q.2 ∈ Set.Icc q.1.1 t} =
          {q : (ℝ≥0 × S) × ℝ≥0 | q.1.1 ≤ q.2} ∩ {q : (ℝ≥0 × S) × ℝ≥0 | q.2 ≤ t} := by
        ext q
        simp [Set.mem_Icc]
      rw [hset]
      exact hle1.inter hle2
    have hcond : MeasurableSet {q : (ℝ≥0 × S) × ℝ≥0 |
        q.1.1 ∈ Set.Ioc 0 t ∧ q.2 ∈ Set.Icc q.1.1 t} := hA.inter hB
    have hVq : Measurable fun q : (ℝ≥0 × S) × ℝ≥0 => Vf q.1 := hVf_meas.comp measurable_fst
    have hYq : Measurable fun q : (ℝ≥0 × S) × ℝ≥0 => Yf q.2 := hYf_meas.comp measurable_snd
    have hVYq : Measurable fun q : (ℝ≥0 × S) × ℝ≥0 => Vf q.1 * Yf q.2 := hVq.mul hYq
    simpa [ψ] using Measurable.indicator hVYq hcond
  have hVnorm : Integrable (fun p : ℝ≥0 × S => ‖Vf p‖) (ζ ω) := hp.hVint.norm
  have hFinEta : IsFiniteMeasure (η ω) := ⟨hp.hηfin⟩
  have hFinFst : IsFiniteMeasure (η ω).fst := inferInstance
  have hbound_int : Integrable
      (fun q : (ℝ≥0 × S) × ℝ≥0 => ‖Vf q.1‖ * Yt) ((ζ ω).prod (η ω).fst) :=
    hVnorm.mul_prod (integrable_const (μ := (η ω).fst) Yt)
  have hψ_int : Integrable (Function.uncurry ψ)
      ((ζ ω).prod (η ω).fst) := by
    refine hbound_int.mono hψ_meas.aestronglyMeasurable ?_
    filter_upwards with q
    have hnorm_bound : ‖ψ q.1 q.2‖ ≤ ‖Vf q.1‖ * Yt := by
      by_cases hc : (q.1, q.2) ∈ {q : (ℝ≥0 × S) × ℝ≥0 |
          q.1.1 ∈ Set.Ioc 0 t ∧ q.2 ∈ Set.Icc q.1.1 t}
      · have hcond' : q.1.1 ∈ Set.Ioc 0 t ∧ q.2 ∈ Set.Icc q.1.1 t := hc
        have hrt : q.2 ≤ t := hcond'.2.2
        have hZr_pos : 0 < survivalProcess ζ q.2 ω := lt_of_lt_of_le hZt (hp.hanti hrt)
        have hYle : Yf q.2 ≤ Yt := inv_anti₀ hZt (hp.hanti hrt)
        have hYnonneg : 0 ≤ Yf q.2 := inv_nonneg.mpr hZr_pos.le
        dsimp only [ψ]
        rw [Set.indicator_of_mem hc, norm_mul, Real.norm_of_nonneg hYnonneg]
        exact mul_le_mul_of_nonneg_left hYle (norm_nonneg _)
      · dsimp only [ψ]
        rw [Set.indicator_of_notMem hc]
        simp only [norm_zero]
        exact mul_nonneg (norm_nonneg _) hYt_pos.le
    have hnorm_g : ‖‖Vf q.1‖ * Yt‖ = ‖Vf q.1‖ * Yt :=
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hYt_pos.le)
    rw [hnorm_g]
    exact hnorm_bound
  have hFinZeta : IsFiniteMeasure (ζ ω) := ⟨hp.hζle.trans_lt ENNReal.one_lt_top⟩
  have hswap := integral_integral_swap (μ := ζ ω) (ν := (η ω).fst) hψ_int
  -- Compute the left-hand side of Fubini.
  have hinner_p : ∀ p : ℝ≥0 × S,
      ∫ r, ψ p r ∂(η ω).fst =
        s0.indicator (fun p => Vf p * (Yt - (leftSurvival ζ p.1 ω)⁻¹)) p := by
    intro p
    by_cases hp0 : p ∈ s0
    · have hpIoc : p.1 ∈ Set.Ioc 0 t := hp0.1
      have hp1pos : 0 < p.1 := hpIoc.1
      have hp1le : p.1 ≤ t := hpIoc.2
      have hψp : ψ p = (Set.Icc p.1 t).indicator (fun r => Vf p * Yf r) := by
        funext r
        by_cases hr : r ∈ Set.Icc p.1 t
        · have hc : (p, r) ∈ {q : (ℝ≥0 × S) × ℝ≥0 |
              q.1.1 ∈ Set.Ioc 0 t ∧ q.2 ∈ Set.Icc q.1.1 t} := ⟨hpIoc, hr⟩
          dsimp only [ψ]
          rw [Set.indicator_of_mem hc, Set.indicator_of_mem hr]
        · have hc : (p, r) ∉ {q : (ℝ≥0 × S) × ℝ≥0 |
              q.1.1 ∈ Set.Ioc 0 t ∧ q.2 ∈ Set.Icc q.1.1 t} := fun h => hr h.2
          dsimp only [ψ]
          rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hr]
      have hYdiff := fundamentalPath_Y_diff_eq_integral hp hp1pos hp1le hZt
      have hinner_eq : ∫ r, ψ p r ∂(η ω).fst =
          Vf p * ∫ r in Set.Icc p.1 t, Yf r ∂(η ω).fst := by
        rw [hψp, integral_indicator measurableSet_Icc]
        rw [integral_const_mul]
      have hinner_val : Vf p * ∫ r in Set.Icc p.1 t, Yf r ∂(η ω).fst =
          Vf p * (Yt - (leftSurvival ζ p.1 ω)⁻¹) := by
        have hYdiff' : Yt - (leftSurvival ζ p.1 ω)⁻¹ =
            ∫ r in Set.Icc p.1 t, Yf r ∂(η ω).fst := by
          simpa [Yt, Yf] using hYdiff
        rw [hYdiff']
      rw [hinner_eq, hinner_val, Set.indicator_of_mem hp0]
    · have hpnot : p.1 ∉ Set.Ioc 0 t := by
        intro hpIoc
        exact hp0 ⟨hpIoc, trivial⟩
      have hzero : ∫ r, ψ p r ∂(η ω).fst = 0 := by
        have hψp : ψ p = fun _ => 0 := by
          funext r
          have hc : (p, r) ∉ {q : (ℝ≥0 × S) × ℝ≥0 |
              q.1.1 ∈ Set.Ioc 0 t ∧ q.2 ∈ Set.Icc q.1.1 t} := fun h => hpnot h.1
          dsimp only [ψ]
          rw [Set.indicator_of_notMem hc]
        rw [hψp]
        simp
      rw [hzero, Set.indicator_of_notMem hp0]
  have hleft_fubini : ∫ p, ∫ r, ψ p r ∂(η ω).fst ∂ζ ω =
      ∫ p in s0, Vf p * (Yt - (leftSurvival ζ p.1 ω)⁻¹) ∂ζ ω := by
    simp_rw [hinner_p]
    rw [integral_indicator hs0]
  -- Splitting the outer integral.
  have hint_s0_V : IntegrableOn Vf s0 (ζ ω) := hp.hVint.integrableOn
  have hleft_le : ∀ᵐ p ∂(ζ ω).restrict s0,
      (leftSurvival ζ p.1 ω)⁻¹ ≤ Yt := by
    refine ae_restrict_of_forall_mem hs0 ?_
    intro p hp0
    have hZle := fundamentalPath_leftSurvival_ge_Z hp hp0.1.2 hZt
    have hpos : 0 < survivalProcess ζ t ω := hZt
    exact inv_anti₀ hpos hZle
  have hVYleft_int : IntegrableOn (fun p : ℝ≥0 × S => Vf p * (leftSurvival ζ p.1 ω)⁻¹) s0 (ζ ω) := by
    have hg : Integrable (fun p : ℝ≥0 × S => ‖Vf p‖ * Yt) ((ζ ω).restrict s0) :=
      (hp.hVint.norm.integrableOn).mul_const Yt
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ≥0 × S => Vf p * (leftSurvival ζ p.1 ω)⁻¹) ((ζ ω).restrict s0) :=
      (hVf_meas.mul (fundamentalPath_leftSurvival_measurable_fixed hp).inv).aestronglyMeasurable
    refine hg.mono hmeas ?_
    filter_upwards [hleft_le] with p hp_le
    have hLnonneg : 0 ≤ (leftSurvival ζ p.1 ω)⁻¹ :=
      inv_nonneg.mpr (fundamentalPath_leftSurvival_nonneg hp p.1)
    have hnorm : ‖Vf p * (leftSurvival ζ p.1 ω)⁻¹‖ = ‖Vf p‖ * (leftSurvival ζ p.1 ω)⁻¹ := by
      rw [norm_mul, Real.norm_of_nonneg hLnonneg]
    rw [hnorm, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hYt_pos.le)]
    exact mul_le_mul_of_nonneg_left hp_le (norm_nonneg _)
  have hint_VYt : IntegrableOn (fun p : ℝ≥0 × S => Vf p * Yt) s0 (ζ ω) :=
    hp.hVint.integrableOn.mul_const Yt
  have hsplit_s0 : ∫ p in s0, Vf p * (Yt - (leftSurvival ζ p.1 ω)⁻¹) ∂ζ ω =
      Yt * ∫ p in s0, Vf p ∂ζ ω -
        ∫ p in s0, Vf p * (leftSurvival ζ p.1 ω)⁻¹ ∂ζ ω := by
    have hsub : (fun p : ℝ≥0 × S => Vf p * (Yt - (leftSurvival ζ p.1 ω)⁻¹)) =
        fun p => Vf p * Yt - Vf p * (leftSurvival ζ p.1 ω)⁻¹ := by
      funext p
      ring
    rw [hsub, integral_sub hint_VYt hVYleft_int, integral_mul_const]
    ring
  have hVeta : ∫ p in s0, Vf p ∂η ω =
      ∫ p in s0, Vf p * (leftSurvival ζ p.1 ω)⁻¹ ∂ζ ω := by
    simpa [Vf, s0] using fundamentalPath_integral_eta_eq_left (𝓕 := 𝓕) (τ := τ) (χ := χ)
      (η := η) (ζ := ζ) (V := V) hp hV hZt
  have hleft_final : ∫ p in s0, Vf p * (Yt - (leftSurvival ζ p.1 ω)⁻¹) ∂ζ ω =
      Yt * markedIntegral V ζ t ω - ∫ p in s0, Vf p ∂η ω := by
    rw [hsplit_s0, hVeta]
    simp only [markedIntegral, Vf, s0, mul_comm]
  -- Compute the right-hand side of Fubini.
  have hinner_r : ∀ r : ℝ≥0,
      ∫ p, ψ p r ∂ζ ω = (Set.Ioc 0 t).indicator (fun r => Yf r * Ff r) r := by
    intro r
    by_cases hr : r ∈ Set.Ioc 0 t
    · have hrpos : 0 < r := hr.1
      have hrle : r ≤ t := hr.2
      let s_r : Set (ℝ≥0 × S) := Set.Ioc 0 r ×ˢ (Set.univ : Set S)
      have hsr : MeasurableSet s_r := measurableSet_Ioc.prod MeasurableSet.univ
      have hψr : (fun p => ψ p r) = s_r.indicator (fun p => Vf p * Yf r) := by
        funext p
        by_cases hp : p ∈ s_r
        · have hpIoc : p.1 ∈ Set.Ioc 0 r := hp.1
          have hp0t : p.1 ∈ Set.Ioc 0 t := ⟨hpIoc.1, hpIoc.2.trans hrle⟩
          have hc : (p, r) ∈ {q : (ℝ≥0 × S) × ℝ≥0 |
              q.1.1 ∈ Set.Ioc 0 t ∧ q.2 ∈ Set.Icc q.1.1 t} :=
            ⟨hp0t, ⟨hpIoc.2, hrle⟩⟩
          dsimp only [ψ]
          rw [Set.indicator_of_mem hc, Set.indicator_of_mem hp]
        · have hpnot : p.1 ∉ Set.Ioc 0 r := by
            intro hpi
            exact hp ⟨hpi, trivial⟩
          have hc : (p, r) ∉ {q : (ℝ≥0 × S) × ℝ≥0 |
              q.1.1 ∈ Set.Ioc 0 t ∧ q.2 ∈ Set.Icc q.1.1 t} := by
            intro h
            exact hpnot ⟨h.1.1, h.2.1⟩
          dsimp only [ψ]
          rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hp]
      have hinner_eq : ∫ p, ψ p r ∂ζ ω =
          ∫ p in s_r, Vf p * Yf r ∂ζ ω := by
        rw [hψr, integral_indicator hsr]
      have hinner_val : ∫ p in s_r, Vf p * Yf r ∂ζ ω = Yf r * Ff r := by
        rw [integral_mul_const, mul_comm]
        congr 1
      rw [hinner_eq, hinner_val, Set.indicator_of_mem hr]
    · have hzero : ∫ p, ψ p r ∂ζ ω = 0 := by
        have hψr : (fun p => ψ p r) = fun _ => 0 := by
          funext p
          have hc : (p, r) ∉ {q : (ℝ≥0 × S) × ℝ≥0 |
              q.1.1 ∈ Set.Ioc 0 t ∧ q.2 ∈ Set.Icc q.1.1 t} := by
            intro h
            exact hr ⟨lt_of_lt_of_le h.1.1 h.2.1, h.2.2⟩
          dsimp only [ψ]
          rw [Set.indicator_of_notMem hc]
        rw [hψr]
        simp
      rw [hzero, Set.indicator_of_notMem hr]
  have hright_fubini : ∫ r, ∫ p, ψ p r ∂ζ ω ∂(η ω).fst =
      ∫ r in Set.Ioc 0 t, Yf r * Ff r ∂(η ω).fst := by
    simp_rw [hinner_r]
    rw [integral_indicator measurableSet_Ioc]
  have hYF_eq_fst : ∫ p in s0, Yf p.1 * Ff p.1 ∂η ω =
      ∫ r in Set.Ioc 0 t, Yf r * Ff r ∂(η ω).fst := by
    have hH : Measurable fun r : ℝ≥0 => Yf r * Ff r := hYf_meas.mul hFf_meas
    have h := integral_comp_fst_eq_integral_fst (μ := (η ω).restrict s0) hH
    rw [fst_restrict_Ioc_prod_univ (η ω) t] at h
    simpa [s0] using h
  -- Integrability of `Y F` with respect to `η` on `s0`.
  let A : ℝ := ∫ p : ℝ≥0 × S, ‖Vf p‖ ∂ζ ω
  have hA_nonneg : 0 ≤ A := integral_nonneg (fun p => norm_nonneg _)
  have hF_bound : ∀ r : ℝ≥0, |Ff r| ≤ A := by
    intro r
    let sr : Set (ℝ≥0 × S) := Set.Ioc 0 r ×ˢ (Set.univ : Set S)
    have h1 : |∫ p in sr, Vf p ∂ζ ω| = ‖∫ p in sr, Vf p ∂ζ ω‖ := (Real.norm_eq_abs _).symm
    have h2 : ‖∫ p in sr, Vf p ∂ζ ω‖ ≤ ∫ p in sr, ‖Vf p‖ ∂ζ ω :=
      norm_integral_le_integral_norm _
    have h3 : ∫ p in sr, ‖Vf p‖ ∂ζ ω ≤ A :=
      setIntegral_le_integral hp.hVint.norm (Eventually.of_forall (fun p => norm_nonneg _))
    have hF_eq : Ff r = ∫ p in sr, Vf p ∂ζ ω := by
      simp only [Ff, markedIntegral, Vf, sr]
    rw [hF_eq]
    exact h1.trans_le (h2.trans h3)
  have hYF_int : IntegrableOn (fun p : ℝ≥0 × S => Yf p.1 * Ff p.1) s0 (η ω) := by
    have hConstOn : Integrable (fun _ : ℝ≥0 × S => Yt * A) ((η ω).restrict s0) :=
      (integrable_const (μ := η ω) (Yt * A)).mono_measure (Measure.restrict_le_self)
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ≥0 × S => Yf p.1 * Ff p.1) ((η ω).restrict s0) :=
      ((hYf_meas.comp measurable_fst).mul (hFf_meas.comp measurable_fst)).aestronglyMeasurable
    refine hConstOn.mono hmeas ?_
    filter_upwards [ae_restrict_of_forall_mem hs0 (fun p hp0 => by
      have hp1le : p.1 ≤ t := hp0.1.2
      have hZr_pos : 0 < survivalProcess ζ p.1 ω := lt_of_lt_of_le hZt (hp.hanti hp1le)
      have hYle : Yf p.1 ≤ Yt := inv_anti₀ hZt (hp.hanti hp1le)
      have hYnonneg : 0 ≤ Yf p.1 := inv_nonneg.mpr hZr_pos.le
      have hFle : |Ff p.1| ≤ A := hF_bound p.1
      calc
        ‖Yf p.1 * Ff p.1‖ = Yf p.1 * |Ff p.1| := by
          rw [norm_mul, Real.norm_of_nonneg hYnonneg, Real.norm_eq_abs]
        _ ≤ Yt * A := mul_le_mul hYle hFle (abs_nonneg _) hYt_pos.le
        _ = |Yt * A| := by
          rw [abs_of_nonneg (mul_nonneg hYt_pos.le hA_nonneg)]
    )] with p hp
    rw [Real.norm_eq_abs]
    exact hp
  have hint_Veta_s0 : IntegrableOn Vf s0 (η ω) :=
    (fundamentalPath_integrable_V_eta hp).integrableOn
  have hdisc_split : ∫ p in s0, discountedIntegrand V ζ p.1 ω p.2 ∂η ω =
      ∫ p in s0, Vf p ∂η ω + ∫ p in s0, Yf p.1 * Ff p.1 ∂η ω := by
    have hEq : (fun p : ℝ≥0 × S => discountedIntegrand V ζ p.1 ω p.2) =
        fun p => Vf p + Yf p.1 * Ff p.1 := by
      funext p
      simp only [discountedIntegrand, Vf, Yf, Ff]
    rw [hEq, integral_add hint_Veta_s0 hYF_int]
  rw [hdisc_split, hYF_eq_fst, ← hright_fubini, ← hswap, hleft_fubini, hleft_final]
  ring

/-- A smooth rational approximation factor increasing to `1`. -/
private noncomputable def increasingFactor (n : ℕ) : ℝ≥0 :=
  ((n : ℝ≥0) + 1) / ((n : ℝ≥0) + 2)

/-- A sequence increasing to `r` from below, starting strictly above `0` when `r > 0`. -/
private noncomputable def increasingApprox (r : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  r * increasingFactor n

private lemma increasingFactor_lt_one (n : ℕ) : increasingFactor n < 1 := by
  unfold increasingFactor
  rw [div_lt_one (by positivity)]
  norm_num

private lemma increasingFactor_mono : Monotone increasingFactor := by
  intro m n hmn
  unfold increasingFactor
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hreal : ((m : ℝ) + 1) * ((n : ℝ) + 2) ≤ ((n : ℝ) + 1) * ((m : ℝ) + 2) := by
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    nlinarith
  exact_mod_cast hreal

private lemma increasingFactor_tendsto : Tendsto increasingFactor atTop (𝓝 1) := by
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hbase := (tendsto_natCast_div_add_atTop (𝕜 := ℝ≥0) (1 : ℝ≥0)).comp hshift
  have hbase' : Tendsto (fun n : ℕ => ((n : ℝ≥0) + 1) / ((n : ℝ≥0) + 2)) atTop (𝓝 1) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
      show (1 : ℝ≥0) + 1 = 2 from by norm_num] using hbase
  have hfun : increasingFactor = fun n : ℕ => ((n : ℝ≥0) + 1) / ((n : ℝ≥0) + 2) := rfl
  rwa [hfun]

private lemma increasingApprox_lt {r : ℝ≥0} (hr : 0 < r) (n : ℕ) : increasingApprox r n < r := by
  unfold increasingApprox
  simpa using mul_lt_mul_of_pos_left (increasingFactor_lt_one n) hr

private lemma increasingApprox_mono (r : ℝ≥0) : Monotone (increasingApprox r) := by
  intro m n hmn
  exact mul_le_mul_of_nonneg_left (increasingFactor_mono hmn) zero_le

private lemma increasingApprox_tendsto (r : ℝ≥0) :
    Tendsto (increasingApprox r) atTop (𝓝 r) := by
  have h := (tendsto_const_nhds (x := r)).mul increasingFactor_tendsto
  change Tendsto (fun n => r * increasingFactor n) atTop (𝓝 r)
  simpa using h

private lemma increasingApprox_tendsto_nhdsLT {r : ℝ≥0} (hr : 0 < r) :
    Tendsto (increasingApprox r) atTop (𝓝[<] r) :=
  tendsto_nhdsWithin_iff.2 ⟨increasingApprox_tendsto r,
    Filter.Eventually.of_forall (increasingApprox_lt hr)⟩

private lemma iUnion_Ioc_increasingApprox {r : ℝ≥0} (hr : 0 < r) :
    (⋃ n, Set.Ioc 0 (increasingApprox r n)) = Set.Ioo 0 r := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    exact ⟨hn.1, lt_of_le_of_lt hn.2 (increasingApprox_lt hr n)⟩
  · rintro ⟨hx0, hxr⟩
    have hev : ∀ᶠ n in atTop, x < increasingApprox r n :=
      (increasingApprox_tendsto r).eventually (Ioi_mem_nhds hxr)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact Set.mem_iUnion.mpr ⟨N, ⟨hx0, le_of_lt (hN N le_rfl)⟩⟩

/-- On any measurable set where `Z_- > 0`, integration with respect to `η` converts to integration
of `V Z_-⁻¹` with respect to `ζ`. -/
private lemma fundamentalPath_integral_eta_eq_zeta_set (hp : FundamentalPath τ χ η ζ V ω)
    {s : Set (ℝ≥0 × S)} (hs : MeasurableSet s)
    (hpos : ∀ p ∈ s, 0 < leftSurvival ζ p.1 ω) :
    ∫ p in s, V p.1 ω p.2 ∂η ω =
      ∫ p in s, V p.1 ω p.2 * (leftSurvival ζ p.1 ω)⁻¹ ∂ζ ω := by
  let w : ℝ≥0 × S → ℝ≥0∞ := fun p => (ENNReal.ofReal (leftSurvival ζ p.1 ω))⁻¹
  have hw_meas : Measurable w :=
    (ENNReal.measurable_ofReal.comp (fundamentalPath_leftSurvival_measurable_fixed hp)).inv
  have hw_top : ∀ᵐ p ∂(ζ ω).restrict s, w p < ∞ := by
    refine ae_restrict_of_forall_mem hs ?_
    intro p hp0
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (hpos p hp0))
  have hη_eq : η ω = (ζ ω).withDensity w := by
    simpa [weightedMeasure, w] using hp.hηeq
  calc
    ∫ p in s, V p.1 ω p.2 ∂η ω = ∫ p in s, V p.1 ω p.2 ∂(ζ ω).withDensity w := by
      rw [hη_eq]
    _ = ∫ p in s, (w p).toReal • V p.1 ω p.2 ∂ζ ω :=
      setIntegral_withDensity_eq_setIntegral_toReal_smul hw_meas hw_top _ hs
    _ = ∫ p in s, V p.1 ω p.2 * (leftSurvival ζ p.1 ω)⁻¹ ∂ζ ω := by
      apply setIntegral_congr_fun hs
      intro p _hp
      have hLnonneg : 0 ≤ leftSurvival ζ p.1 ω := fundamentalPath_leftSurvival_nonneg hp p.1
      have hto : (w p).toReal = (leftSurvival ζ p.1 ω)⁻¹ := by
        simp only [w, ENNReal.toReal_inv, ENNReal.toReal_ofReal hLnonneg]
      change (w p).toReal • V p.1 ω p.2 = V p.1 ω p.2 * (leftSurvival ζ p.1 ω)⁻¹
      rw [hto, smul_eq_mul, mul_comm]

/-- When `Z_t = 0`, the integral of the discounted integrand over `(0, t]` vanishes. -/
private lemma fundamentalPath_integral_discountedIntegrand_eq_zero
    (hp : FundamentalPath τ χ η ζ V ω) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hV : IsPredictableOnMarks 𝓕 V) {t : ℝ≥0} (hZ0 : survivalProcess ζ t ω = 0) :
    ∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set S),
        discountedIntegrand V ζ p.1 ω p.2 ∂η ω = 0 := by
  classical
  obtain ⟨hτ_ne_top, hτ_le_t⟩ := fundamentalPath_Z_zero_tau_le hp hZ0
  let r : ℝ≥0 := (τ ω).untopD 0
  have hτeq : (r : WithTop ℝ≥0) = τ ω := by
    cases h : τ ω with
    | top => exact absurd h hτ_ne_top
    | coe q =>
      dsimp [r]
      rw [h]
      exact congrArg (fun z : ℝ≥0 => (z : WithTop ℝ≥0)) (WithTop.untopD_coe 0 q)
  have hrpos : 0 < r := by
    have h := hp.htau_pos
    rw [← hτeq] at h
    exact WithTop.coe_lt_coe.mp h
  have hrle : r ≤ t := by
    have h : (r : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by rw [hτeq]; exact hτ_le_t
    exact WithTop.coe_le_coe.mp h
  have hterm0 : terminalSurvival ζ ω = 0 := by
    rw [← hp.hZeqTerm t hτ_le_t]
    exact hZ0
  have hZr0 : survivalProcess ζ r ω = 0 := by
    rw [hp.hZeqTerm r (by rw [hτeq])]
    exact hterm0
  let Ufun : ℝ≥0 × S → ℝ := fun p => discountedIntegrand V ζ p.1 ω p.2
  let Vfun : ℝ≥0 × S → ℝ := fun p => V p.1 ω p.2
  have hUint : Integrable Ufun (η ω) :=
    fundamentalPath_integrable_discountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) hp hζ hV
  have hVeta : Integrable Vfun (η ω) := fundamentalPath_integrable_V_eta hp
  have hVzeta : Integrable Vfun (ζ ω) := hp.hVint
  let An : ℕ → ℝ≥0 := increasingApprox r
  let sn : ℕ → Set (ℝ≥0 × S) := fun n => Set.Ioc 0 (An n) ×ˢ (Set.univ : Set S)
  have hsm : ∀ n, MeasurableSet (sn n) := fun n => measurableSet_Ioc.prod MeasurableSet.univ
  have hmono : Monotone sn := by
    intro m n hmn
    exact Set.prod_mono_left (Set.Ioc_subset_Ioc_right (increasingApprox_mono r hmn))
  have hUnion : (⋃ n, sn n) = Set.Ioo 0 r ×ˢ (Set.univ : Set S) := by
    ext p
    constructor
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨n, hn⟩
      exact ⟨⟨hn.1.1, lt_of_le_of_lt hn.1.2 (increasingApprox_lt hrpos n)⟩, trivial⟩
    · intro hp
      have hx : p.1 ∈ ⋃ n, Set.Ioc 0 (An n) := by
        rw [show (⋃ n, Set.Ioc 0 (An n)) = Set.Ioo 0 r from iUnion_Ioc_increasingApprox hrpos]
        exact hp.1
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      exact Set.mem_iUnion.mpr ⟨n, ⟨hn, trivial⟩⟩
  have hU_int_union : IntegrableOn Ufun (⋃ n, sn n) (η ω) :=
    hUint.integrableOn.mono_set (Set.iUnion_subset (fun n => Set.subset_univ _))
  have hV_int_union : IntegrableOn Vfun (⋃ n, sn n) (ζ ω) :=
    hVzeta.integrableOn.mono_set (Set.iUnion_subset (fun n => Set.subset_univ _))
  have hUtend : Tendsto (fun n => ∫ p in sn n, Ufun p ∂η ω) atTop
      (𝓝 (∫ p in Set.Ioo 0 r ×ˢ (Set.univ : Set S), Ufun p ∂η ω)) := by
    simpa [hUnion] using tendsto_setIntegral_of_monotone hsm hmono hU_int_union
  have hFtend : Tendsto (fun n => markedIntegral V ζ (An n) ω) atTop
      (𝓝 (∫ p in Set.Ioo 0 r ×ˢ (Set.univ : Set S), Vfun p ∂ζ ω)) := by
    have hVint : Tendsto (fun n => ∫ p in sn n, Vfun p ∂ζ ω) atTop
        (𝓝 (∫ p in Set.Ioo 0 r ×ˢ (Set.univ : Set S), Vfun p ∂ζ ω)) := by
      simpa [hUnion] using tendsto_setIntegral_of_monotone hsm hmono hV_int_union
    refine hVint.congr' ?_
    exact Eventually.of_forall (fun n => by simp [markedIntegral, sn, Vfun])
  have hZbefore_pos : 0 < leftSurvival ζ r ω := fundamentalPath_leftSurvival_pos hp (by rw [hτeq])
  have hZtend : Tendsto (fun n => survivalProcess ζ (An n) ω) atTop (𝓝 (leftSurvival ζ r ω)) := by
    have ht := hp.hζcad.tendsto_nhdsLT_leftLim r
    have ht' : Tendsto (fun s : ℝ≥0 => survivalProcess ζ s ω) (𝓝[<] r) (𝓝 (leftSurvival ζ r ω)) := by
      simpa [hp.hZleft r] using ht
    exact ht'.comp (increasingApprox_tendsto_nhdsLT hrpos)
  have hYtend : Tendsto (fun n => (survivalProcess ζ (An n) ω)⁻¹) atTop
      (𝓝 (leftSurvival ζ r ω)⁻¹) :=
    hZtend.inv₀ hZbefore_pos.ne'
  have hFtend' : Tendsto (fun n => markedIntegral V ζ (An n) ω) atTop
      (𝓝 (∫ p in Set.Ioo 0 r ×ˢ (Set.univ : Set S), Vfun p ∂ζ ω)) := by
    refine hFtend.congr' ?_
    exact Eventually.of_forall (fun n => by simp [markedIntegral, An])
  have hprod_tend : Tendsto (fun n => (survivalProcess ζ (An n) ω)⁻¹ * markedIntegral V ζ (An n) ω)
      atTop (𝓝 ((leftSurvival ζ r ω)⁻¹ *
        ∫ p in Set.Ioo 0 r ×ˢ (Set.univ : Set S), Vfun p ∂ζ ω)) :=
    hYtend.mul hFtend'
  have hZn_pos : ∀ n, 0 < survivalProcess ζ (An n) ω := by
    intro n
    apply fundamentalPath_Z_pos_before hp
    rw [← hτeq]
    exact WithTop.coe_lt_coe.mpr (increasingApprox_lt hrpos n)
  have hcongr : ∀ n, ∫ p in sn n, Ufun p ∂η ω =
      (survivalProcess ζ (An n) ω)⁻¹ * markedIntegral V ζ (An n) ω := by
    intro n
    simpa [sn, Ufun, An] using
      fundamentalPath_integral_discountedIntegrand_eq (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
        (η := η) (ζ := ζ) (V := V) hp hζ hV (hZn_pos n)
  have hUtend' : Tendsto (fun n => (survivalProcess ζ (An n) ω)⁻¹ * markedIntegral V ζ (An n) ω)
      atTop (𝓝 (∫ p in Set.Ioo 0 r ×ˢ (Set.univ : Set S), Ufun p ∂η ω)) :=
    hUtend.congr' (Eventually.of_forall hcongr)
  have hIoo_U : ∫ p in Set.Ioo 0 r ×ˢ (Set.univ : Set S), Ufun p ∂η ω =
      (leftSurvival ζ r ω)⁻¹ *
        ∫ p in Set.Ioo 0 r ×ˢ (Set.univ : Set S), Vfun p ∂ζ ω :=
    tendsto_nhds_unique hUtend' hprod_tend
  -- Split off the atom at `r`.
  have hIoc_split_set : Set.Ioc 0 r ×ˢ (Set.univ : Set S) =
      (Set.Ioo 0 r ×ˢ (Set.univ : Set S)) ∪ ({r} ×ˢ (Set.univ : Set S)) := by
    ext p
    simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_univ, and_true]
    constructor
    · rintro ⟨h0, hle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨h0, hlt⟩
      · exact Or.inr heq
    · rintro (⟨h0, hlt⟩ | heq)
      · exact ⟨h0, hlt.le⟩
      · exact ⟨heq ▸ hrpos, le_of_eq heq⟩
  have hdisj : Disjoint (Set.Ioo 0 r ×ˢ (Set.univ : Set S))
      ({r} ×ˢ (Set.univ : Set S)) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp1 hp2
    simp only [Set.mem_prod, Set.mem_univ, and_true] at hp1 hp2
    rw [hp2] at hp1
    exact (lt_irrefl r) hp1.2
  have hatom_meas : MeasurableSet ({r} ×ˢ (Set.univ : Set S)) :=
    (measurableSet_singleton r).prod MeasurableSet.univ
  have hIooIcc_eq : Set.Ioo 0 r ×ˢ (Set.univ : Set S) ∪ ({r} ×ˢ (Set.univ : Set S)) =
      Set.Ioc 0 r ×ˢ (Set.univ : Set S) := hIoc_split_set.symm
  have hUatom : ∫ p in ({r} ×ˢ (Set.univ : Set S)), Ufun p ∂η ω =
      (leftSurvival ζ r ω)⁻¹ * ∫ p in ({r} ×ˢ (Set.univ : Set S)), Vfun p ∂ζ ω := by
    have hUatom_eq : ∫ p in ({r} ×ˢ (Set.univ : Set S)), Ufun p ∂η ω =
        ∫ p in ({r} ×ˢ (Set.univ : Set S)), Vfun p ∂η ω := by
      apply setIntegral_congr_fun hatom_meas
      intro p hp
      have hp1 : p.1 = r := hp.1
      simp only [Ufun, discountedIntegrand, Vfun]
      rw [hp1, hZr0, inv_zero, zero_mul, add_zero]
    have hVeta_atom : ∫ p in ({r} ×ˢ (Set.univ : Set S)), Vfun p ∂η ω =
        ∫ p in ({r} ×ˢ (Set.univ : Set S)), Vfun p * (leftSurvival ζ p.1 ω)⁻¹ ∂ζ ω := by
      simpa [Vfun] using fundamentalPath_integral_eta_eq_zeta_set (τ := τ) (χ := χ)
        (η := η) (ζ := ζ) (V := V) hp hatom_meas (s := {r} ×ˢ (Set.univ : Set S))
        (by
          intro p hp
          have hp1 : p.1 = r := hp.1
          rw [hp1]
          exact hZbefore_pos)
    have hcongr_atom : ∫ p in ({r} ×ˢ (Set.univ : Set S)),
        Vfun p * (leftSurvival ζ p.1 ω)⁻¹ ∂ζ ω =
        (leftSurvival ζ r ω)⁻¹ * ∫ p in ({r} ×ˢ (Set.univ : Set S)), Vfun p ∂ζ ω := by
      have := setIntegral_congr_fun hatom_meas (μ := ζ ω)
        (f := fun p => Vfun p * (leftSurvival ζ p.1 ω)⁻¹)
        (g := fun p => Vfun p * (leftSurvival ζ r ω)⁻¹) (by
          intro p hp
          have hp1 : p.1 = r := hp.1
          change Vfun p * (leftSurvival ζ p.1 ω)⁻¹ = Vfun p * (leftSurvival ζ r ω)⁻¹
          rw [hp1])
      rw [this]
      rw [integral_mul_const, mul_comm]
    rw [hUatom_eq, hVeta_atom, hcongr_atom]
  have hFatom_eq : ∫ p in ({r} ×ˢ (Set.univ : Set S)), Vfun p ∂ζ ω =
      markedIntegral V ζ r ω -
        ∫ p in Set.Ioo 0 r ×ˢ (Set.univ : Set S), Vfun p ∂ζ ω := by
    rw [markedIntegral]
    have hint_oo : IntegrableOn Vfun (Set.Ioo 0 r ×ˢ (Set.univ : Set S)) (ζ ω) :=
      hVzeta.integrableOn.mono_set (Set.subset_univ _)
    have hint_atom : IntegrableOn Vfun ({r} ×ˢ (Set.univ : Set S)) (ζ ω) :=
      hVzeta.integrableOn.mono_set (Set.subset_univ _)
    have hsplit := setIntegral_union (s := Set.Ioo 0 r ×ˢ (Set.univ : Set S))
      (t := {r} ×ˢ (Set.univ : Set S)) hdisj hatom_meas hint_oo hint_atom
    rw [hIoc_split_set, hsplit]
    ring
  have hFr0 : markedIntegral V ζ r ω = 0 := by
    have hIoc_eq_univ : ζ ω (Set.Ioc 0 r ×ˢ (Set.univ : Set S)) = ζ ω Set.univ :=
      fundamentalPath_zeta_Ioc_eq_univ hp (by rw [hτeq])
    have hsIoc : MeasurableSet (Set.Ioc 0 r ×ˢ (Set.univ : Set S)) :=
      measurableSet_Ioc.prod MeasurableSet.univ
    have hfin : ζ ω (Set.Ioc 0 r ×ˢ (Set.univ : Set S)) ≠ ∞ := by
      have hle : ζ ω (Set.Ioc 0 r ×ˢ (Set.univ : Set S)) ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans hp.hζle
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hcompl : ζ ω (Set.Ioc 0 r ×ˢ (Set.univ : Set S))ᶜ = 0 := by
      rw [measure_compl hsIoc hfin, hIoc_eq_univ, tsub_self]
    have hae : Set.Ioc 0 r ×ˢ (Set.univ : Set S) =ᵐ[ζ ω] Set.univ := by
      rw [ae_eq_set]
      constructor
      · have : Set.Ioc 0 r ×ˢ (Set.univ : Set S) \ Set.univ = ∅ := by
          ext p
          simp
        rw [this, measure_empty]
      · have hset : Set.univ \ (Set.Ioc 0 r ×ˢ (Set.univ : Set S)) =
            (Set.Ioc 0 r ×ˢ (Set.univ : Set S))ᶜ := by
          ext p
          simp
        rw [hset, hcompl]
    have hFr_eq_univ : markedIntegral V ζ r ω = ∫ p, Vfun p ∂ζ ω := by
      rw [markedIntegral]
      calc
        ∫ p in Set.Ioc 0 r ×ˢ (Set.univ : Set S), V p.1 ω p.2 ∂ζ ω =
            ∫ p in Set.univ, V p.1 ω p.2 ∂ζ ω := setIntegral_congr_set hae
        _ = ∫ p, Vfun p ∂ζ ω := by simp [Vfun]
    rw [hFr_eq_univ, hp.hzero hterm0]
  have hIoc_r_U : ∫ p in Set.Ioc 0 r ×ˢ (Set.univ : Set S), Ufun p ∂η ω = 0 := by
    have hint_oo : IntegrableOn Ufun (Set.Ioo 0 r ×ˢ (Set.univ : Set S)) (η ω) :=
      hUint.integrableOn.mono_set (Set.subset_univ _)
    have hint_atom : IntegrableOn Ufun ({r} ×ˢ (Set.univ : Set S)) (η ω) :=
      hUint.integrableOn.mono_set (Set.subset_univ _)
    have hsplit := setIntegral_union (s := Set.Ioo 0 r ×ˢ (Set.univ : Set S))
      (t := {r} ×ˢ (Set.univ : Set S)) hdisj hatom_meas hint_oo hint_atom
    rw [hIoc_split_set, hsplit, hIoo_U, hUatom, hFatom_eq, hFr0]
    ring
  have hIoc_t_eq : ∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set S), Ufun p ∂η ω =
      ∫ p in Set.Ioc 0 r ×ˢ (Set.univ : Set S), Ufun p ∂η ω := by
    have hsupp_r : η ω {p : ℝ≥0 × S | (r : WithTop ℝ≥0) < (p.1 : WithTop ℝ≥0)} = 0 := by
      have h := fundamentalPath_eta_supp hp
      simpa [hτeq] using h
    have hdiff1 : η ω ((Set.Ioc 0 t ×ˢ (Set.univ : Set S)) \
        (Set.Ioc 0 r ×ˢ (Set.univ : Set S))) = 0 := by
      refine measure_mono_null ?_ hsupp_r
      intro p hp
      simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true,
        Set.mem_ofPred_eq] at hp ⊢
      exact lt_of_not_ge (fun hle => hp.2 ⟨hp.1.1, WithTop.coe_le_coe.mp hle⟩)
    have hdiff2 : η ω ((Set.Ioc 0 r ×ˢ (Set.univ : Set S)) \
        (Set.Ioc 0 t ×ˢ (Set.univ : Set S))) = 0 := by
      have hsub : (Set.Ioc 0 r ×ˢ (Set.univ : Set S)) ⊆
          (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) := by
        intro p hp
        have hp' : 0 < p.1 ∧ p.1 ≤ r := hp.1
        exact ⟨⟨hp'.1, hp'.2.trans hrle⟩, trivial⟩
      rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
    have hae : Set.Ioc 0 t ×ˢ (Set.univ : Set S) =ᵐ[η ω]
        Set.Ioc 0 r ×ˢ (Set.univ : Set S) := by
      rw [ae_eq_set]
      exact ⟨hdiff1, hdiff2⟩
    exact setIntegral_congr_set hae
  simpa [Ufun, sn] using hIoc_t_eq.trans hIoc_r_U

/-- For `s ≤ t` with both at or after `τ`, the marked integral over `(0, t]` equals the one over
`(0, s]`. -/
private lemma fundamentalPath_markedIntegral_eq_of_tau_le (hp : FundamentalPath τ χ η ζ V ω)
    {s t : ℝ≥0} (hτs : τ ω ≤ (s : WithTop ℝ≥0)) (hst : s ≤ t) :
    markedIntegral V ζ t ω = markedIntegral V ζ s ω := by
  have hs_t : MeasurableSet (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hs_s : MeasurableSet (Set.Ioc 0 s ×ˢ (Set.univ : Set S)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hdiff1 : ζ ω ((Set.Ioc 0 t ×ˢ (Set.univ : Set S)) \
      (Set.Ioc 0 s ×ˢ (Set.univ : Set S))) = 0 := by
    refine measure_mono_null ?_ hp.hζsupp
    intro p hp
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true,
      Set.mem_ofPred_eq] at hp ⊢
    have hps : s < p.1 := lt_of_not_ge (fun hle => hp.2 ⟨hp.1.1, hle⟩)
    exact lt_of_le_of_lt hτs (WithTop.coe_lt_coe.mpr hps)
  have hdiff2 : ζ ω ((Set.Ioc 0 s ×ˢ (Set.univ : Set S)) \
      (Set.Ioc 0 t ×ˢ (Set.univ : Set S))) = 0 := by
    have hsub : (Set.Ioc 0 s ×ˢ (Set.univ : Set S)) ⊆
        (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) := by
      intro p hp
      exact ⟨⟨hp.1.1, hp.1.2.trans hst⟩, trivial⟩
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  have hae : Set.Ioc 0 t ×ˢ (Set.univ : Set S) =ᵐ[ζ ω]
      Set.Ioc 0 s ×ˢ (Set.univ : Set S) := by
    rw [ae_eq_set]
    exact ⟨hdiff1, hdiff2⟩
  exact setIntegral_congr_set hae

/-- For `s ≥ τ`, the marked integral over `(0, s]` equals the integral over all of `ℝ≥0 × S`. -/
private lemma fundamentalPath_markedIntegral_eq_integral_univ_of_tau_le
    (hp : FundamentalPath τ χ η ζ V ω) {s : ℝ≥0} (hτs : τ ω ≤ (s : WithTop ℝ≥0)) :
    markedIntegral V ζ s ω = ∫ p, V p.1 ω p.2 ∂ζ ω := by
  have htop : τ ω ≠ ⊤ := by
    intro h
    rw [h] at hτs
    exact (not_le_of_gt (WithTop.coe_lt_top s)) hτs
  have hcoe : ∃ r : ℝ≥0, τ ω = (r : WithTop ℝ≥0) := by
    cases h : τ ω with
    | top => exact absurd h htop
    | coe r => exact ⟨r, rfl⟩
  obtain ⟨r, hr⟩ := hcoe
  have hrs : r ≤ s := WithTop.coe_le_coe.mp (by simpa [hr] using hτs)
  have hs : MeasurableSet (Set.Ioc 0 s ×ˢ (Set.univ : Set S)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hcompl : ζ ω (Set.Ioc 0 s ×ˢ (Set.univ : Set S))ᶜ = 0 := by
    have hsub : (Set.Ioc 0 s ×ˢ (Set.univ : Set S))ᶜ ⊆
        ({0} ×ˢ (Set.univ : Set S)) ∪ {p : ℝ≥0 × S | τ ω < (p.1 : WithTop ℝ≥0)} := by
      intro p hp
      simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true] at hp
      by_cases hp0 : p.1 = 0
      · left
        exact Set.mk_mem_prod hp0 (Set.mem_univ p.2)
      · right
        simp only [Set.mem_ofPred_eq]
        have hpos : 0 < p.1 := lt_of_le_of_ne zero_le (Ne.symm hp0)
        have hps : s < p.1 := lt_of_not_ge (fun hle => hp ⟨hpos, hle⟩)
        rw [hr]
        exact WithTop.coe_lt_coe.mpr (lt_of_le_of_lt hrs hps)
    exact measure_mono_null hsub (measure_union_null hp.hζzero hp.hζsupp)
  have hae : Set.Ioc 0 s ×ˢ (Set.univ : Set S) =ᵐ[ζ ω] Set.univ := by
    rw [ae_eq_set]
    constructor
    · have hsub : (Set.Ioc 0 s ×ˢ (Set.univ : Set S)) ⊆ Set.univ := Set.subset_univ _
      rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
    · have hset : Set.univ \ (Set.Ioc 0 s ×ˢ (Set.univ : Set S)) =
          (Set.Ioc 0 s ×ˢ (Set.univ : Set S))ᶜ := by
        ext p; simp
      rw [hset, hcompl]
  rw [markedIntegral]
  simpa using setIntegral_congr_set (μ := ζ ω) (f := fun p : ℝ≥0 × S => V p.1 ω p.2) hae

/-- Pathwise formula for the fundamental process `M_t`. -/
private lemma fundamentalPath_fundamentalProcess_eq (hp : FundamentalPath τ χ η ζ V ω)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V) (t : ℝ≥0) :
    fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω =
      {ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator (valueAtPair V τ χ) ω -
        {ω | (t : WithTop ℝ≥0) < τ ω}.indicator
          (fun ω => (survivalProcess ζ t ω)⁻¹ * markedIntegral V ζ t ω) ω := by
  by_cases hlt : (t : WithTop ℝ≥0) < τ ω
  · have hnotle : ¬ τ ω ≤ (t : WithTop ℝ≥0) := not_le_of_gt hlt
    rw [Set.indicator_of_notMem (show ω ∉ {ω | τ ω ≤ (t : WithTop ℝ≥0)} from hnotle),
      Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℝ≥0) < τ ω} from hlt)]
    rw [fundamentalProcess, Set.indicator_of_notMem (show ω ∉ {ω | τ ω ≤ (t : WithTop ℝ≥0)} from hnotle)]
    have hZt : 0 < survivalProcess ζ t ω := fundamentalPath_Z_pos_before hp hlt
    have hInt := fundamentalPath_integral_discountedIntegrand_eq (𝓕 := 𝓕) (P := P) (τ := τ)
      (χ := χ) (η := η) (ζ := ζ) (V := V) hp hζ hV hZt
    rw [show markedIntegral (discountedIntegrand V ζ) η t ω =
        ∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set S),
          discountedIntegrand V ζ p.1 ω p.2 ∂η ω from rfl, hInt]
  · have hge : τ ω ≤ (t : WithTop ℝ≥0) := le_of_not_gt hlt
    have hnotlt : ¬ (t : WithTop ℝ≥0) < τ ω := not_lt_of_ge hge
    rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω ≤ (t : WithTop ℝ≥0)} from hge),
      Set.indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) < τ ω} from hnotlt)]
    have htop : τ ω ≠ ⊤ := by
      intro h
      rw [h] at hge
      exact (not_le_of_gt (WithTop.coe_lt_top t)) hge
    have hcoe : ∃ r : ℝ≥0, τ ω = (r : WithTop ℝ≥0) := by
      cases h : τ ω with
      | top => exact absurd h htop
      | coe r => exact ⟨r, rfl⟩
    obtain ⟨r, hr⟩ := hcoe
    have hrt : r ≤ t := WithTop.coe_le_coe.mp (by simpa [hr] using hge)
    have hZeq_tr : survivalProcess ζ t ω = survivalProcess ζ r ω := by
      have h1 := hp.hZeqTerm t hge
      have h2 := hp.hZeqTerm r (by rw [hr])
      exact h1.trans h2.symm
    have hFeq_tr : markedIntegral V ζ t ω = markedIntegral V ζ r ω :=
      fundamentalPath_markedIntegral_eq_of_tau_le hp (by rw [hr]) hrt
    have hvalueV : valueAtPair V τ χ ω = V r ω (χ ω) := by
      unfold valueAtPair
      rw [hr, WithTop.untopD_coe]
    have hvalueU : valueAtPair (discountedIntegrand V ζ) τ χ ω =
        V r ω (χ ω) + (survivalProcess ζ r ω)⁻¹ * markedIntegral V ζ r ω := by
      unfold valueAtPair discountedIntegrand
      rw [hr, WithTop.untopD_coe]
    rw [fundamentalProcess, Set.indicator_of_mem (show ω ∈ {ω | τ ω ≤ (t : WithTop ℝ≥0)} from hge)]
    rw [hvalueU, hvalueV]
    rw [show markedIntegral (discountedIntegrand V ζ) η t ω =
        ∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set S),
          discountedIntegrand V ζ p.1 ω p.2 ∂η ω from rfl]
    by_cases hZr0 : survivalProcess ζ r ω = 0
    · have hZt0 : survivalProcess ζ t ω = 0 := hZeq_tr.trans hZr0
      have hInt0 := fundamentalPath_integral_discountedIntegrand_eq_zero (𝓕 := 𝓕) (P := P)
        (τ := τ) (χ := χ) (η := η) (ζ := ζ) (V := V) hp hζ hV hZt0
      rw [hInt0, hZr0, inv_zero, zero_mul, add_zero]
    · have hZr_pos : 0 < survivalProcess ζ r ω :=
        lt_of_le_of_ne (hp.hnonneg r) (Ne.symm hZr0)
      have hZt_pos : 0 < survivalProcess ζ t ω := by rwa [hZeq_tr]
      have hInt := fundamentalPath_integral_discountedIntegrand_eq (𝓕 := 𝓕) (P := P) (τ := τ)
        (χ := χ) (η := η) (ζ := ζ) (V := V) hp hζ hV hZt_pos
      rw [hInt, hZeq_tr, hFeq_tr]
      ring

/-- For a good path, the fundamental process converges to its terminal value. -/
private lemma fundamentalPath_tendsto_fundamentalProcess (hp : FundamentalPath τ χ η ζ V ω)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V) :
    Tendsto (fun t ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω) atTop
      (𝓝 (fundamentalTerminalValue τ χ ζ V ω)) := by
  classical
  by_cases htop : τ ω = ⊤
  · have hZpos : 0 < terminalSurvival ζ ω := by
      rw [← hp.hZbeforeTop htop]
      exact hp.hposBefore
    let Vf : ℝ≥0 × S → ℝ := fun p => V p.1 ω p.2
    have hVf_int : Integrable Vf (ζ ω) := hp.hVint
    let sn : Set (ℝ≥0 × S) → Set (ℝ≥0 × S) := fun _ => Set.univ
    let s : ℝ≥0 → Set (ℝ≥0 × S) := fun t => Set.Ioc 0 t ×ˢ (Set.univ : Set S)
    have hsm : ∀ t : ℝ≥0, MeasurableSet (s t) := fun t => measurableSet_Ioc.prod MeasurableSet.univ
    have hmono : Monotone s := by
      intro a b hab
      exact Set.prod_mono_left (Set.Ioc_subset_Ioc_right hab)
    have hUnion : (⋃ t : ℝ≥0, s t) = Set.Ioi 0 ×ˢ (Set.univ : Set S) := by
      ext p
      constructor
      · intro hp
        rcases Set.mem_iUnion.mp hp with ⟨t, ht⟩
        exact ⟨ht.1.1, trivial⟩
      · intro hp
        refine Set.mem_iUnion.mpr ⟨p.1, ⟨hp.1, le_rfl⟩, trivial⟩
    have hint_union : IntegrableOn Vf (⋃ t : ℝ≥0, s t) (ζ ω) :=
      hVf_int.integrableOn.mono_set (Set.subset_univ _)
    have hFtend_union : Tendsto (fun t : ℝ≥0 => ∫ p in s t, Vf p ∂ζ ω) atTop
        (𝓝 (∫ p in Set.Ioi 0 ×ˢ (Set.univ : Set S), Vf p ∂ζ ω)) := by
      simpa [hUnion] using tendsto_setIntegral_of_monotone hsm hmono hint_union
    have hIoi_univ : Set.Ioi 0 ×ˢ (Set.univ : Set S) =ᵐ[ζ ω] Set.univ := by
      rw [ae_eq_set]
      constructor
      · exact measure_mono_null (by
          intro p hp
          exact (hp.2 (Set.mem_univ p)).elim) measure_empty
      · have hcompl : ζ ω (Set.Ioi 0 ×ˢ (Set.univ : Set S))ᶜ = 0 := by
          have hsub : (Set.Ioi 0 ×ˢ (Set.univ : Set S))ᶜ ⊆
              ({0} ×ˢ (Set.univ : Set S) : Set (ℝ≥0 × S)) := by
            intro p hp
            simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true] at hp
            have hp0 : p.1 = 0 := le_antisymm (le_of_not_gt hp) zero_le
            exact Set.mk_mem_prod hp0 (Set.mem_univ p.2)
          exact measure_mono_null hsub hp.hζzero
        exact measure_mono_null (by intro p hp; exact hp.2) hcompl
    have hFtend : Tendsto (fun t : ℝ≥0 => markedIntegral V ζ t ω) atTop
        (𝓝 (∫ p, Vf p ∂ζ ω)) := by
      have hIoi_eq_univ : ∫ p in Set.Ioi 0 ×ˢ (Set.univ : Set S), Vf p ∂ζ ω =
          ∫ p, Vf p ∂ζ ω := by
        calc
          ∫ p in Set.Ioi 0 ×ˢ (Set.univ : Set S), Vf p ∂ζ ω =
              ∫ p in Set.univ, Vf p ∂ζ ω :=
            setIntegral_congr_set (μ := ζ ω) (f := Vf) hIoi_univ
          _ = ∫ p, Vf p ∂ζ ω := by simp
      have hFtend_union' : Tendsto (fun t : ℝ≥0 => ∫ p in s t, Vf p ∂ζ ω) atTop
          (𝓝 (∫ p, Vf p ∂ζ ω)) := by
        rwa [hIoi_eq_univ] at hFtend_union
      refine hFtend_union'.congr' ?_
      exact Eventually.of_forall (fun t => by simp [markedIntegral, s, Vf])
    have hYtend : Tendsto (fun t : ℝ≥0 => (survivalProcess ζ t ω)⁻¹) atTop
        (𝓝 ((terminalSurvival ζ ω)⁻¹)) :=
      hp.hZtop.inv₀ hZpos.ne'
    have hprod_tend : Tendsto (fun t : ℝ≥0 => (survivalProcess ζ t ω)⁻¹ * markedIntegral V ζ t ω)
        atTop (𝓝 ((terminalSurvival ζ ω)⁻¹ * ∫ p, Vf p ∂ζ ω)) :=
      hYtend.mul hFtend
    have hMtend : Tendsto (fun t : ℝ≥0 => fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω)
        atTop (𝓝 (-((terminalSurvival ζ ω)⁻¹ * ∫ p, Vf p ∂ζ ω))) := by
      refine (hprod_tend.neg).congr' ?_
      exact Eventually.of_forall (fun t => by
        have hlt : (t : WithTop ℝ≥0) < τ ω := by rw [htop]; exact WithTop.coe_lt_top t
        change -((survivalProcess ζ t ω)⁻¹ * markedIntegral V ζ t ω) =
          fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω
        rw [fundamentalPath_fundamentalProcess_eq hp hζ hV t]
        rw [Set.indicator_of_notMem (show ω ∉ {ω | τ ω ≤ (t : WithTop ℝ≥0)} from not_le_of_gt hlt),
          Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℝ≥0) < τ ω} from hlt)]
        simp)
    have hterm : fundamentalTerminalValue τ χ ζ V ω =
        -((terminalSurvival ζ ω)⁻¹ * ∫ p, Vf p ∂ζ ω) := by
      unfold fundamentalTerminalValue
      rw [Set.indicator_of_notMem (show ω ∉ {ω | τ ω < ⊤} from by simp [htop]),
        Set.indicator_of_mem (show ω ∈ {ω | τ ω = ⊤} from htop)]
      simp [Vf]
    rw [hterm]
    exact hMtend
  · have hcoe : ∃ r : ℝ≥0, τ ω = (r : WithTop ℝ≥0) := by
      cases h : τ ω with
      | top => exact absurd h htop
      | coe r => exact ⟨r, rfl⟩
    obtain ⟨r, hr⟩ := hcoe
    have hterm : fundamentalTerminalValue τ χ ζ V ω = valueAtPair V τ χ ω := by
      unfold fundamentalTerminalValue
      have hlt : τ ω < ⊤ := by rw [hr]; exact WithTop.coe_lt_top r
      rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω < ⊤} from hlt),
        Set.indicator_of_notMem (show ω ∉ {ω | τ ω = ⊤} from htop)]
      simp
    rw [hterm]
    refine (tendsto_const_nhds (x := valueAtPair V τ χ ω)).congr' ?_
    filter_upwards [eventually_ge_atTop r] with t ht
    have hge : τ ω ≤ (t : WithTop ℝ≥0) := by
      rw [hr]
      exact WithTop.coe_le_coe.mpr ht
    have hnotlt : ¬ (t : WithTop ℝ≥0) < τ ω := not_lt_of_ge hge
    rw [fundamentalPath_fundamentalProcess_eq hp hζ hV t]
    rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω ≤ (t : WithTop ℝ≥0)} from hge),
      Set.indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) < τ ω} from hnotlt)]
    simp

/-- Along a good path, the marked integral of `U` over `(0, t]` converges to the total integral. -/
private lemma fundamentalPath_tendsto_markedIntegral_discountedIntegrand
    (hp : FundamentalPath τ χ η ζ V ω) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hV : IsPredictableOnMarks 𝓕 V) :
    Tendsto (fun t : ℝ≥0 => markedIntegral (discountedIntegrand V ζ) η t ω) atTop
      (𝓝 (∫ p, discountedIntegrand V ζ p.1 ω p.2 ∂η ω)) := by
  let Ufun : ℝ≥0 × S → ℝ := fun p => discountedIntegrand V ζ p.1 ω p.2
  let s : ℝ≥0 → Set (ℝ≥0 × S) := fun t => Set.Ioc 0 t ×ˢ (Set.univ : Set S)
  have hUint : Integrable Ufun (η ω) :=
    fundamentalPath_integrable_discountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) hp hζ hV
  have hsm : ∀ t : ℝ≥0, MeasurableSet (s t) := fun t => measurableSet_Ioc.prod MeasurableSet.univ
  have hmono : Monotone s := by
    intro a b hab
    exact Set.prod_mono_left (Set.Ioc_subset_Ioc_right hab)
  have hUnion : (⋃ t : ℝ≥0, s t) = Set.Ioi 0 ×ˢ (Set.univ : Set S) := by
    ext p
    constructor
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨t, ht⟩
      exact ⟨ht.1.1, trivial⟩
    · intro hp
      exact Set.mem_iUnion.mpr ⟨p.1, ⟨hp.1, le_rfl⟩, trivial⟩
  have hint_union : IntegrableOn Ufun (⋃ t : ℝ≥0, s t) (η ω) :=
    hUint.integrableOn.mono_set (Set.subset_univ _)
  have hUtend_union : Tendsto (fun t : ℝ≥0 => ∫ p in s t, Ufun p ∂η ω) atTop
      (𝓝 (∫ p in Set.Ioi 0 ×ˢ (Set.univ : Set S), Ufun p ∂η ω)) := by
    simpa [hUnion] using tendsto_setIntegral_of_monotone hsm hmono hint_union
  have hIoi_univ : Set.Ioi 0 ×ˢ (Set.univ : Set S) =ᵐ[η ω] Set.univ := by
    rw [ae_eq_set]
    constructor
    · exact measure_mono_null (by intro p hp; exact (hp.2 (Set.mem_univ p)).elim) measure_empty
    · have hcompl : η ω (Set.Ioi 0 ×ˢ (Set.univ : Set S))ᶜ = 0 := by
        have hsub : (Set.Ioi 0 ×ˢ (Set.univ : Set S))ᶜ ⊆
            ({0} ×ˢ (Set.univ : Set S) : Set (ℝ≥0 × S)) := by
          intro p hp
          simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true] at hp
          have hp0 : p.1 = 0 := le_antisymm (le_of_not_gt hp) zero_le
          exact Set.mk_mem_prod hp0 (Set.mem_univ p.2)
        exact measure_mono_null hsub hp.hηzero
      exact measure_mono_null (by intro p hp; exact hp.2) hcompl
  have hIoi_eq_univ : ∫ p in Set.Ioi 0 ×ˢ (Set.univ : Set S), Ufun p ∂η ω =
      ∫ p, Ufun p ∂η ω := by
    calc
      ∫ p in Set.Ioi 0 ×ˢ (Set.univ : Set S), Ufun p ∂η ω =
          ∫ p in Set.univ, Ufun p ∂η ω :=
        setIntegral_congr_set (μ := η ω) (f := Ufun) hIoi_univ
      _ = ∫ p, Ufun p ∂η ω := by simp
  have hUtend_union' : Tendsto (fun t : ℝ≥0 => ∫ p in s t, Ufun p ∂η ω) atTop
      (𝓝 (∫ p, Ufun p ∂η ω)) := by
    rwa [hIoi_eq_univ] at hUtend_union
  refine hUtend_union'.congr' ?_
  exact Eventually.of_forall (fun t => by simp [markedIntegral, s, Ufun])

end C10FundPathData

section C10FundMain

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η ζ : Ω → Measure (ℝ≥0 × S)}
  {V : ℝ≥0 → Ω → S → ℝ}

/-- [kallenberg2021], Proposition 10.25 (i), for `τ` in `(0, ∞]`. -/
theorem ae_tendsto_fundamentalProcess (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hV : IsPredictableOnMarks 𝓕 V) (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0) :
    ∀ᵐ ω ∂P, (∀ t, survivalProcess ζ t ω = 0 → markedIntegral V ζ t ω = 0) ∧
      Integrable (fun p : ℝ≥0 × S ↦ discountedIntegrand V ζ p.1 ω p.2) (η ω) ∧
        (τ ω = ⊤ → 0 < terminalSurvival ζ ω) ∧
          Tendsto (fun t ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω) atTop
            (𝓝 (fundamentalTerminalValue τ χ ζ V ω)) ∧
            {ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ) ω -
              ∫ p, discountedIntegrand V ζ p.1 ω p.2 ∂η ω = fundamentalTerminalValue τ χ ζ V ω := by
  filter_upwards [ae_path_data h𝓕 hη hζ hint hzero] with ω hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t hZ0
    obtain ⟨_, hτle⟩ := fundamentalPath_Z_zero_tau_le hp hZ0
    have hterm0 : terminalSurvival ζ ω = 0 := by
      rw [← hp.hZeqTerm t hτle]
      exact hZ0
    rw [fundamentalPath_markedIntegral_eq_integral_univ_of_tau_le hp hτle]
    exact hp.hzero hterm0
  · exact fundamentalPath_integrable_discountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) hp hζ hV
  · intro htop
    rw [← hp.hZbeforeTop htop]
    exact hp.hposBefore
  · exact fundamentalPath_tendsto_fundamentalProcess hp hζ hV
  · have hUtend := fundamentalPath_tendsto_markedIntegral_discountedIntegrand hp hζ hV
    by_cases htop : τ ω = ⊤
    · have hYpos : 0 < terminalSurvival ζ ω := by
        rw [← hp.hZbeforeTop htop]
        exact hp.hposBefore
      let Yinf : ℝ := (terminalSurvival ζ ω)⁻¹
      let Finf : ℝ := ∫ p, V p.1 ω p.2 ∂ζ ω
      have hlim_top : -fundamentalTerminalValue τ χ ζ V ω = Yinf * Finf := by
        unfold fundamentalTerminalValue
        rw [Set.indicator_of_notMem (show ω ∉ {ω | τ ω < ⊤} from by simp [htop]),
          Set.indicator_of_mem (show ω ∈ {ω | τ ω = ⊤} from htop)]
        simp [Yinf, Finf]
      have hMt' := (fundamentalPath_tendsto_fundamentalProcess hp hζ hV).neg
      rw [hlim_top] at hMt'
      have hstep : Tendsto (fun t : ℝ≥0 => markedIntegral (discountedIntegrand V ζ) η t ω)
          atTop (𝓝 (Yinf * Finf)) := by
        refine hMt'.congr' ?_
        exact Eventually.of_forall (fun t => by
          change -({ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator
              (valueAtPair (discountedIntegrand V ζ) τ χ) ω -
            markedIntegral (discountedIntegrand V ζ) η t ω) =
            markedIntegral (discountedIntegrand V ζ) η t ω
          rw [Set.indicator_of_notMem (show ω ∉ {ω | τ ω ≤ (t : WithTop ℝ≥0)} from by
            intro h
            exact not_le_of_gt (WithTop.coe_lt_top t) (by simpa [htop] using h))]
          ring)
      have hUeq : (∫ p, discountedIntegrand V ζ p.1 ω p.2 ∂η ω) = Yinf * Finf :=
        tendsto_nhds_unique hUtend hstep
      have hterm : fundamentalTerminalValue τ χ ζ V ω = -(Yinf * Finf) := by
        rw [← hlim_top]
        ring
      rw [hterm]
      rw [Set.indicator_of_notMem (show ω ∉ {ω | τ ω < ⊤} from by simp [htop])]
      rw [hUeq]
      ring
    · have hcoe : ∃ r : ℝ≥0, τ ω = (r : WithTop ℝ≥0) := by
        cases h : τ ω with
        | top => exact absurd h htop
        | coe r => exact ⟨r, rfl⟩
      obtain ⟨r, hr⟩ := hcoe
      have hterm : fundamentalTerminalValue τ χ ζ V ω = valueAtPair V τ χ ω := by
        unfold fundamentalTerminalValue
        have hlt : τ ω < ⊤ := by rw [hr]; exact WithTop.coe_lt_top r
        rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω < ⊤} from hlt),
          Set.indicator_of_notMem (show ω ∉ {ω | τ ω = ⊤} from htop)]
        simp
      have hstep : Tendsto (fun t : ℝ≥0 => markedIntegral (discountedIntegrand V ζ) η t ω)
          atTop (𝓝 (valueAtPair (discountedIntegrand V ζ) τ χ ω - valueAtPair V τ χ ω)) := by
        refine (tendsto_const_nhds (x := valueAtPair (discountedIntegrand V ζ) τ χ ω -
          valueAtPair V τ χ ω)).congr' ?_
        filter_upwards [eventually_ge_atTop r] with t ht
        have hge : τ ω ≤ (t : WithTop ℝ≥0) := by
          rw [hr]
          exact WithTop.coe_le_coe.mpr ht
        have hnotlt : ¬ (t : WithTop ℝ≥0) < τ ω := not_lt_of_ge hge
        have hMV : fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω =
            valueAtPair V τ χ ω := by
          rw [fundamentalPath_fundamentalProcess_eq hp hζ hV t]
          rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω ≤ (t : WithTop ℝ≥0)} from hge),
            Set.indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) < τ ω} from hnotlt)]
          simp
        have hMU : fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω =
            valueAtPair (discountedIntegrand V ζ) τ χ ω -
              markedIntegral (discountedIntegrand V ζ) η t ω := by
          unfold fundamentalProcess
          rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω ≤ (t : WithTop ℝ≥0)} from hge)]
        linarith
      have hUeq : (∫ p, discountedIntegrand V ζ p.1 ω p.2 ∂η ω) =
          valueAtPair (discountedIntegrand V ζ) τ χ ω - valueAtPair V τ χ ω :=
        tendsto_nhds_unique hUtend hstep
      rw [hterm]
      have hlt : τ ω < ⊤ := by rw [hr]; exact WithTop.coe_lt_top r
      rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω < ⊤} from hlt), hUeq]
      ring

/-- [kallenberg2021], Proposition 10.25 (i), for `τ < ∞` almost surely. -/
theorem ae_tendsto_fundamentalProcess_of_lt_top (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hfin : ∀ᵐ ω ∂P, τ ω < ⊤) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0) :
    ∀ᵐ ω ∂P, (∀ t, survivalProcess ζ t ω = 0 → markedIntegral V ζ t ω = 0) ∧
      Integrable (fun p : ℝ≥0 × S ↦ discountedIntegrand V ζ p.1 ω p.2) (η ω) ∧
        Tendsto (fun t ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω) atTop (𝓝 (valueAtPair V τ χ ω)) ∧
          valueAtPair (discountedIntegrand V ζ) τ χ ω - ∫ p, discountedIntegrand V ζ p.1 ω p.2 ∂η ω =
            valueAtPair V τ χ ω := by
  filter_upwards [ae_tendsto_fundamentalProcess (𝓕 := 𝓕) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
    (V := V) h𝓕 hη hζ hV hint hzero, hfin] with ω hgen hlt
  obtain ⟨hzeroPath, hUint, _hZtop, htend, hident⟩ := hgen
  have hterm : fundamentalTerminalValue τ χ ζ V ω = valueAtPair V τ χ ω := by
    unfold fundamentalTerminalValue
    rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω < ⊤} from hlt),
      Set.indicator_of_notMem (show ω ∉ {ω | τ ω = ⊤} from ne_of_lt hlt)]
    simp
  refine ⟨hzeroPath, hUint, ?_, ?_⟩
  · rwa [hterm] at htend
  · rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω < ⊤} from hlt), hterm] at hident
    exact hident

/-! ### Compensation and measurability for the martingale part -/

/-- On a good path, the predictable version `predictableDiscountedIntegrand` of the discounted
integrand is integrable with respect to `η`. -/
private lemma fundamentalPath_integrable_predU {ω : Ω} (hp : FundamentalPath τ χ η ζ V ω)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V) :
    Integrable (fun p : ℝ≥0 × S ↦ predictableDiscountedIntegrand V ζ p.1 ω p.2) (η ω) := by
  have hUint := fundamentalPath_integrable_discountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) hp hζ hV
  refine hUint.congr ?_
  filter_upwards with p
  exact (predictableDiscountedIntegrand_eq_discountedIntegrand hV hp.hVint p.1 p.2).symm

/-- The `η`-integral of `‖predictableDiscountedIntegrand‖` is integrable as a function of `ω`. -/
private lemma fundamentalProcess_integrable_norm_predU_eta (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    Integrable (fun ω ↦ ∫ p : ℝ≥0 × S, ‖predictableDiscountedIntegrand V ζ p.1 ω p.2‖ ∂η ω) P := by
  have hU_pred : IsPredictableOnMarks 𝓕 (predictableDiscountedIntegrand V ζ) :=
    isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) (η := η) hζ hV
  have hnorm_pred : IsPredictableOnMarks 𝓕 (fun t ω x ↦ ‖predictableDiscountedIntegrand V ζ t ω x‖) :=
    (continuous_norm.measurable.comp measurable_id).comp hU_pred
  exact integrable_integral_marks_of_nonneg (𝓕 := 𝓕) hηc.isMarkedRandomMeasure hnorm_pred
    (fun _ _ _ ↦ norm_nonneg _) (lintegral_norm_predictableDiscountedIntegrand_lt_top (P := P)
      h𝓕 hηc hζ hV hint hU)

/-- The `η`-integral of `predictableDiscountedIntegrand` is integrable as a function of `ω`. -/
private lemma fundamentalProcess_integrable_integral_predU_eta (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    Integrable (fun ω ↦ ∫ p : ℝ≥0 × S, predictableDiscountedIntegrand V ζ p.1 ω p.2 ∂η ω) P := by
  have hU_pred : IsPredictableOnMarks 𝓕 (predictableDiscountedIntegrand V ζ) :=
    isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) (η := η) hζ hV
  let fp : ℝ≥0 → Ω → S → ℝ := fun t ω x ↦ max (predictableDiscountedIntegrand V ζ t ω x) 0
  let fm : ℝ≥0 → Ω → S → ℝ := fun t ω x ↦ max (-(predictableDiscountedIntegrand V ζ t ω x)) 0
  have hfp_pred : IsPredictableOnMarks 𝓕 fp :=
    (measurable_id.max measurable_const).comp hU_pred
  have hfm_pred : IsPredictableOnMarks 𝓕 fm :=
    ((measurable_id.comp measurable_id).neg.max measurable_const |>.comp measurable_id) |>.comp hU_pred
  have hfp_nn : ∀ t ω x, 0 ≤ fp t ω x := fun _ _ _ ↦ le_max_right _ _
  have hfm_nn : ∀ t ω x, 0 ≤ fm t ω x := fun _ _ _ ↦ le_max_right _ _
  have hnorm_fin := lintegral_norm_predictableDiscountedIntegrand_lt_top (P := P) h𝓕 hηc hζ hV hint hU
  have hfp_le : ∀ t ω x, ENNReal.ofReal (fp t ω x) ≤
      ENNReal.ofReal ‖predictableDiscountedIntegrand V ζ t ω x‖ := by
    intro t ω x
    apply ENNReal.ofReal_le_ofReal
    exact max_le (Real.le_norm_self _) (norm_nonneg _)
  have hfm_le : ∀ t ω x, ENNReal.ofReal (fm t ω x) ≤
      ENNReal.ofReal ‖predictableDiscountedIntegrand V ζ t ω x‖ := by
    intro t ω x
    apply ENNReal.ofReal_le_ofReal
    exact max_le ((Real.le_norm_self _).trans_eq (norm_neg _)) (norm_nonneg _)
  have hfp_fin : ∫⁻ ω, ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal (fp p.1 ω p.2) ∂η ω ∂P < ∞ := by
    refine lt_of_le_of_lt ?_ hnorm_fin
    refine lintegral_mono fun ω ↦ lintegral_mono fun p ↦ ?_
    exact hfp_le p.1 ω p.2
  have hfm_fin : ∫⁻ ω, ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal (fm p.1 ω p.2) ∂η ω ∂P < ∞ := by
    refine lt_of_le_of_lt ?_ hnorm_fin
    refine lintegral_mono fun ω ↦ lintegral_mono fun p ↦ ?_
    exact hfm_le p.1 ω p.2
  have hIp : Integrable (fun ω ↦ ∫ p : ℝ≥0 × S, fp p.1 ω p.2 ∂η ω) P :=
    integrable_integral_marks_of_nonneg (𝓕 := 𝓕) hηc.isMarkedRandomMeasure hfp_pred hfp_nn hfp_fin
  have hIm : Integrable (fun ω ↦ ∫ p : ℝ≥0 × S, fm p.1 ω p.2 ∂η ω) P :=
    integrable_integral_marks_of_nonneg (𝓕 := 𝓕) hηc.isMarkedRandomMeasure hfm_pred hfm_nn hfm_fin
  have hdiff : Integrable (fun ω ↦ (∫ p : ℝ≥0 × S, fp p.1 ω p.2 ∂η ω) -
      ∫ p : ℝ≥0 × S, fm p.1 ω p.2 ∂η ω) P := hIp.sub hIm
  refine hdiff.congr ?_
  filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
    (V := V) h𝓕 hηc hζ hint hzero] with ω hp
  have hUint := fundamentalPath_integrable_predU (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
    (η := η) (ζ := ζ) (V := V) hp hζ hV
  have hfp_int : Integrable (fun p : ℝ≥0 × S ↦ fp p.1 ω p.2) (η ω) := hUint.pos_part
  have hfm_int : Integrable (fun p : ℝ≥0 × S ↦ fm p.1 ω p.2) (η ω) := hUint.neg_part
  have hsub : (fun p : ℝ≥0 × S ↦ predictableDiscountedIntegrand V ζ p.1 ω p.2) =
      fun p : ℝ≥0 × S ↦ fp p.1 ω p.2 - fm p.1 ω p.2 := by
    funext p
    simp only [fp, fm]
    rcases le_total (predictableDiscountedIntegrand V ζ p.1 ω p.2) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      simp
    · rw [max_eq_left h, max_eq_right (by linarith)]
      simp
  rw [hsub, integral_sub hfp_int hfm_int]

/-- A real predictable process is adapted at every fixed time. -/
private lemma measurable_at_time_of_predictable {g : ℝ≥0 → Ω → ℝ}
    (hg : Measurable[𝓕.predictable] (Function.uncurry g)) (t : ℝ≥0) :
    Measurable[𝓕 t] (fun ω => g t ω) := by
  have hsp : IsStronglyPredictable 𝓕 g := hg.stronglyMeasurable
  exact (hsp.stronglyAdapted t).measurable

/-- A function almost surely equal, for a complete filtration, to an `𝓕 t`-measurable function is
`𝓕 t`-measurable. -/
private lemma measurable_of_ae_eq_of_isCompleteFor (h𝓕 : 𝓕.IsCompleteFor P) {t : ℝ≥0}
    {f g : Ω → ℝ} (hg : Measurable[𝓕 t] g) (hfg : f =ᵐ[P] g) :
    Measurable[𝓕 t] f := by
  have hN : P {ω | f ω ≠ g ω} = 0 := by
    have h := ae_iff.mp hfg
    simpa [ne_eq] using h
  have hN_meas : MeasurableSet[𝓕 t] {ω | f ω ≠ g ω} :=
    h𝓕.measurableSet_of_null t _ hN
  intro B hB
  have hEq : f ⁻¹' B = (g ⁻¹' B \ {ω | f ω ≠ g ω}) ∪
      (f ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    by_cases h : f ω = g ω
    · simp [h]
    · simp [h]
  rw [hEq]
  refine (hg hB |>.diff hN_meas).union ?_
  exact h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right hN)

/-- The stopped indicator `1 {τ ≤ t} V_{τ, χ}` is `𝓕 t`-measurable. -/
private lemma measurable_indicator_valueAtPair
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hV : IsPredictableOnMarks 𝓕 V) (t : ℝ≥0) :
    Measurable[𝓕 t] ({ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator (valueAtPair V τ χ)) := by
  have hset_le : MeasurableSet[𝓕 t] {ω | τ ω ≤ (t : WithTop ℝ≥0)} :=
    measurableSet_time_le hηc t
  intro B hB
  have hval := measurableSet_time_le_and_valueAtPair_mem hηc hV t hB
  by_cases h0 : (0 : ℝ) ∈ B
  · have hEq : ({ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator (valueAtPair V τ χ)) ⁻¹' B =
        ({ω | τ ω ≤ (t : WithTop ℝ≥0)} ∩ {ω | valueAtPair V τ χ ω ∈ B}) ∪
          {ω | τ ω ≤ (t : WithTop ℝ≥0)}ᶜ := by
      ext ω
      by_cases h : τ ω ≤ (t : WithTop ℝ≥0)
      · have hmem : ω ∈ {ω | τ ω ≤ (t : WithTop ℝ≥0)} := h
        rw [Set.mem_preimage, Set.indicator_of_mem hmem]
        constructor
        · intro hB
          exact Or.inl ⟨h, hB⟩
        · rintro (⟨_, hB⟩ | hnot)
          · exact hB
          · exact False.elim (hnot h)
      · have hnot : ω ∉ {ω | τ ω ≤ (t : WithTop ℝ≥0)} := h
        rw [Set.mem_preimage, Set.indicator_of_notMem hnot]
        constructor
        · intro _
          exact Or.inr h
        · intro _
          exact h0
    rw [hEq]
    exact hval.union hset_le.compl
  · have hEq : ({ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator (valueAtPair V τ χ)) ⁻¹' B =
        {ω | τ ω ≤ (t : WithTop ℝ≥0)} ∩ {ω | valueAtPair V τ χ ω ∈ B} := by
      ext ω
      by_cases h : τ ω ≤ (t : WithTop ℝ≥0)
      · have hmem : ω ∈ {ω | τ ω ≤ (t : WithTop ℝ≥0)} := h
        rw [Set.mem_preimage, Set.indicator_of_mem hmem]
        constructor
        · intro hB
          exact ⟨h, hB⟩
        · rintro ⟨_, hB⟩
          exact hB
      · have hnot : ω ∉ {ω | τ ω ≤ (t : WithTop ℝ≥0)} := h
        rw [Set.mem_preimage, Set.indicator_of_notMem hnot]
        constructor
        · intro h0B
          exact False.elim (h0 h0B)
        · rintro ⟨hle, _⟩
          exact False.elim (h hle)
    rw [hEq]
    exact hval

/-- The fundamental process is strongly adapted. -/
private lemma stronglyAdapted_fundamentalProcess (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0) :
    StronglyAdapted 𝓕 (fundamentalProcess τ χ η (discountedIntegrand V ζ)) := by
  intro t
  let Q : Ω → ℝ := fun ω =>
    ({ω | τ ω ≤ (t : WithTop ℝ≥0)}.indicator (valueAtPair V τ χ)) ω -
      ({ω | (t : WithTop ℝ≥0) < τ ω}.indicator
        (fun ω => (survivalProcess ζ t ω)⁻¹ * predictableMarkedIntegral V ζ t ω)) ω
  have hset_le : MeasurableSet[𝓕 t] {ω | τ ω ≤ (t : WithTop ℝ≥0)} :=
    measurableSet_time_le hηc t
  have hset_lt : MeasurableSet[𝓕 t] {ω | (t : WithTop ℝ≥0) < τ ω} := by
    have hset : {ω | (t : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (t : WithTop ℝ≥0)}ᶜ := by
      ext ω
      exact (lt_iff_not_ge (a := (t : WithTop ℝ≥0)) (b := τ ω))
    rw [hset]
    exact hset_le.compl
  have hY : Measurable[𝓕 t] (fun ω => (survivalProcess ζ t ω)⁻¹) :=
    measurable_inv.comp (measurable_at_time_of_predictable
      (measurable_survivalProcess_of_isDiscountedCompensator (𝓕 := 𝓕) (P := P) (τ := τ) (η := η) hζ) t)
  have hF : Measurable[𝓕 t] (fun ω => predictableMarkedIntegral V ζ t ω) :=
    measurable_at_time_of_predictable (measurable_predictableMarkedIntegral hζ hV) t
  have hg : Measurable[𝓕 t]
      (fun ω => (survivalProcess ζ t ω)⁻¹ * predictableMarkedIntegral V ζ t ω) := hY.mul hF
  have hQ : Measurable[𝓕 t] Q :=
    (measurable_indicator_valueAtPair hηc hV t).sub (hg.indicator hset_lt)
  have hEq : (fun ω => fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω) =ᵐ[P] Q := by
    filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
      (V := V) h𝓕 hηc hζ hint hzero] with ω hp
    rw [fundamentalPath_fundamentalProcess_eq hp hζ hV t]
    unfold Q
    simp only [Set.indicator_apply]
    rw [predictableMarkedIntegral_eq_markedIntegral hV hp.hVint t]
  exact (measurable_of_ae_eq_of_isCompleteFor h𝓕 hQ hEq).stronglyMeasurable

/-- The `η`-integral of the discounted integrand is integrable. -/
private lemma fundamentalProcess_integrable_integral_discountedIntegrand_eta (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    Integrable (fun ω ↦ ∫ p : ℝ≥0 × S, discountedIntegrand V ζ p.1 ω p.2 ∂η ω) P := by
  have hIpred := fundamentalProcess_integrable_integral_predU_eta (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
    (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU
  refine hIpred.congr ?_
  filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
    (V := V) h𝓕 hηc hζ hint hzero] with ω hp
  apply integral_congr_ae
  exact Eventually.of_forall fun p =>
    predictableDiscountedIntegrand_eq_discountedIntegrand hV hp.hVint p.1 p.2

/-- The `η`-integral of the norm of the discounted integrand is integrable. -/
private lemma fundamentalProcess_integrable_norm_discountedIntegrand_eta (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    Integrable (fun ω ↦ ∫ p : ℝ≥0 × S, ‖discountedIntegrand V ζ p.1 ω p.2‖ ∂η ω) P := by
  have hIpred := fundamentalProcess_integrable_norm_predU_eta (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
    (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hU
  refine hIpred.congr ?_
  filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
    (V := V) h𝓕 hηc hζ hint hzero] with ω hp
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    change ‖predictableDiscountedIntegrand V ζ p.1 ω p.2‖ = ‖discountedIntegrand V ζ p.1 ω p.2‖
    rw [predictableDiscountedIntegrand_eq_discountedIntegrand hV hp.hVint p.1 p.2]

/-- The dominating integrable function for the fundamental process. -/
private lemma fundamentalProcess_integrable_dom (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    Integrable (fun ω ↦
      ‖{ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ) ω‖ +
        ∫ p : ℝ≥0 × S, ‖discountedIntegrand V ζ p.1 ω p.2‖ ∂η ω) P := by
  exact hU.norm.add (fundamentalProcess_integrable_norm_discountedIntegrand_eta (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU)

/-- Pathwise uniform bound for the fundamental process. -/
private lemma fundamentalPath_fundamentalProcess_abs_le {ω : Ω} (hp : FundamentalPath τ χ η ζ V ω)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V) (t : ℝ≥0) :
    |fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω| ≤
      ‖{ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ) ω‖ +
        ∫ p : ℝ≥0 × S, ‖discountedIntegrand V ζ p.1 ω p.2‖ ∂η ω := by
  let U := discountedIntegrand V ζ
  have hUint : Integrable (fun p : ℝ≥0 × S ↦ U p.1 ω p.2) (η ω) :=
    fundamentalPath_integrable_discountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) hp hζ hV
  have hsecond : |markedIntegral U η t ω| ≤ ∫ p : ℝ≥0 × S, ‖U p.1 ω p.2‖ ∂η ω := by
    let s : Set (ℝ≥0 × S) := Set.Ioc 0 t ×ˢ Set.univ
    have hs : MeasurableSet s := measurableSet_Ioc.prod MeasurableSet.univ
    have h1 : |markedIntegral U η t ω| =
        ‖∫ p in s, U p.1 ω p.2 ∂η ω‖ := by
      simp only [markedIntegral, s, Real.norm_eq_abs]
    have h2 : ‖∫ p in s, U p.1 ω p.2 ∂η ω‖ ≤ ∫ p in s, ‖U p.1 ω p.2‖ ∂η ω :=
      norm_integral_le_integral_norm _
    have h3 : ∫ p in s, ‖U p.1 ω p.2‖ ∂η ω ≤ ∫ p : ℝ≥0 × S, ‖U p.1 ω p.2‖ ∂η ω :=
      setIntegral_le_integral hUint.norm (Eventually.of_forall (fun p ↦ norm_nonneg _))
    exact h1.trans_le (h2.trans h3)
  by_cases h : τ ω ≤ (t : WithTop ℝ≥0)
  · have hlt : τ ω < ⊤ := lt_of_le_of_lt h (WithTop.coe_lt_top t)
    have hmem : ω ∈ {ω | τ ω ≤ (t : WithTop ℝ≥0)} := h
    have hmem' : ω ∈ {ω | τ ω < ⊤} := hlt
    rw [fundamentalProcess, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    have htri : |valueAtPair U τ χ ω - markedIntegral U η t ω| ≤
        |valueAtPair U τ χ ω| + |markedIntegral U η t ω| := by
      simpa [Real.norm_eq_abs] using norm_sub_le (valueAtPair U τ χ ω) (markedIntegral U η t ω)
    exact htri.trans (add_le_add le_rfl hsecond)
  · have hnot : ω ∉ {ω | τ ω ≤ (t : WithTop ℝ≥0)} := h
    rw [fundamentalProcess, Set.indicator_of_notMem hnot, zero_sub, abs_neg]
    exact hsecond.trans (le_add_of_nonneg_left (norm_nonneg _))

/-- Compensation formula for Bochner integrals of the predictable version
`predictableDiscountedIntegrand`. -/
private lemma fundamentalProcess_integral_compensatorMeasure_predU (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    ∫ ω, (∫ p : ℝ≥0 × S, predictableDiscountedIntegrand V ζ p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P =
      ∫ ω, (∫ p : ℝ≥0 × S, predictableDiscountedIntegrand V ζ p.1 ω p.2 ∂η ω) ∂P := by
  have hU_pred : IsPredictableOnMarks 𝓕 (predictableDiscountedIntegrand V ζ) :=
    isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) (η := η) hζ hV
  let fp : ℝ≥0 → Ω → S → ℝ := fun t ω x ↦ max (predictableDiscountedIntegrand V ζ t ω x) 0
  let fm : ℝ≥0 → Ω → S → ℝ := fun t ω x ↦ max (-(predictableDiscountedIntegrand V ζ t ω x)) 0
  have hfp_pred : IsPredictableOnMarks 𝓕 fp :=
    (measurable_id.max measurable_const).comp hU_pred
  have hfm_pred : IsPredictableOnMarks 𝓕 fm :=
    (measurable_id.neg.max measurable_const).comp hU_pred
  have hfp_nn : ∀ t ω x, 0 ≤ fp t ω x := fun _ _ _ ↦ le_max_right _ _
  have hfm_nn : ∀ t ω x, 0 ≤ fm t ω x := fun _ _ _ ↦ le_max_right _ _
  have hnorm_fin := lintegral_norm_predictableDiscountedIntegrand_lt_top (P := P) h𝓕 hηc hζ hV hint hU
  have hfp_fin : ∫⁻ ω, ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal (fp p.1 ω p.2) ∂η ω ∂P < ∞ := by
    refine lt_of_le_of_lt ?_ hnorm_fin
    refine lintegral_mono fun ω ↦ lintegral_mono fun p ↦ ?_
    apply ENNReal.ofReal_le_ofReal
    exact max_le (Real.le_norm_self _) (norm_nonneg _)
  have hfm_fin : ∫⁻ ω, ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal (fm p.1 ω p.2) ∂η ω ∂P < ∞ := by
    refine lt_of_le_of_lt ?_ hnorm_fin
    refine lintegral_mono fun ω ↦ lintegral_mono fun p ↦ ?_
    apply ENNReal.ofReal_le_ofReal
    exact max_le ((Real.le_norm_self _).trans_eq (norm_neg _)) (norm_nonneg _)
  have hcomp_p := integral_singlePointMeasure_eq_of_isCompensatorMeasure_of_nonneg (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) h𝓕 hηc hfp_pred hfp_nn hfp_fin
  have hcomp_m := integral_singlePointMeasure_eq_of_isCompensatorMeasure_of_nonneg (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) h𝓕 hηc hfm_pred hfm_nn hfm_fin
  have hInt_fp_xi : Integrable (fun ω ↦
      ∫ p : ℝ≥0 × S, fp p.1 ω p.2 ∂singlePointMeasure τ χ ω) P := by
    refine integrable_integral_marks_of_nonneg (𝓕 := 𝓕) hηc.source hfp_pred hfp_nn ?_
    have hWfp : IsPredictableOnMarks 𝓕 (fun t ω x ↦ ENNReal.ofReal (fp t ω x)) :=
      (ENNReal.measurable_ofReal.comp measurable_id).comp hfp_pred
    have hcomp := lintegral_markedLIntegral_eq_of_isCompensatorMeasure (𝓕 := 𝓕) (P := P)
      (τ := τ) (χ := χ) (η := η) h𝓕 hηc hWfp
    change ∫⁻ ω, markedLIntegral (fun t ω x ↦ ENNReal.ofReal (fp t ω x))
      (singlePointMeasure τ χ) ω ∂P < ∞
    rw [hcomp]
    exact hfp_fin
  have hInt_fm_xi : Integrable (fun ω ↦
      ∫ p : ℝ≥0 × S, fm p.1 ω p.2 ∂singlePointMeasure τ χ ω) P := by
    refine integrable_integral_marks_of_nonneg (𝓕 := 𝓕) hηc.source hfm_pred hfm_nn ?_
    have hWfm : IsPredictableOnMarks 𝓕 (fun t ω x ↦ ENNReal.ofReal (fm t ω x)) :=
      (ENNReal.measurable_ofReal.comp measurable_id).comp hfm_pred
    have hcomp := lintegral_markedLIntegral_eq_of_isCompensatorMeasure (𝓕 := 𝓕) (P := P)
      (τ := τ) (χ := χ) (η := η) h𝓕 hηc hWfm
    change ∫⁻ ω, markedLIntegral (fun t ω x ↦ ENNReal.ofReal (fm t ω x))
      (singlePointMeasure τ χ) ω ∂P < ∞
    rw [hcomp]
    exact hfm_fin
  have hInt_fp_eta : Integrable (fun ω ↦ ∫ p : ℝ≥0 × S, fp p.1 ω p.2 ∂η ω) P :=
    integrable_integral_marks_of_nonneg (𝓕 := 𝓕) hηc.isMarkedRandomMeasure hfp_pred hfp_nn hfp_fin
  have hInt_fm_eta : Integrable (fun ω ↦ ∫ p : ℝ≥0 × S, fm p.1 ω p.2 ∂η ω) P :=
    integrable_integral_marks_of_nonneg (𝓕 := 𝓕) hηc.isMarkedRandomMeasure hfm_pred hfm_nn hfm_fin
  have hpoint_sub : ∀ (ω : Ω) (p : ℝ≥0 × S), predictableDiscountedIntegrand V ζ p.1 ω p.2 =
      fp p.1 ω p.2 - fm p.1 ω p.2 := by
    intro ω p
    simp only [fp, fm]
    rcases le_total (predictableDiscountedIntegrand V ζ p.1 ω p.2) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      simp
    · rw [max_eq_left h, max_eq_right (by linarith)]
      simp
  calc
    ∫ ω, (∫ p : ℝ≥0 × S, predictableDiscountedIntegrand V ζ p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P
        = ∫ ω, ((∫ p : ℝ≥0 × S, fp p.1 ω p.2 ∂singlePointMeasure τ χ ω) -
            ∫ p : ℝ≥0 × S, fm p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          have hsub : (fun p : ℝ≥0 × S ↦ predictableDiscountedIntegrand V ζ p.1 ω p.2) =
              fun p : ℝ≥0 × S ↦ fp p.1 ω p.2 - fm p.1 ω p.2 :=
            funext (hpoint_sub ω)
          rw [hsub]
          exact integral_sub
            (integrable_prodMk_singlePointMeasure hfp_pred ω)
            (integrable_prodMk_singlePointMeasure hfm_pred ω)
    _ = ∫ ω, (∫ p : ℝ≥0 × S, fp p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P -
          ∫ ω, (∫ p : ℝ≥0 × S, fm p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P :=
          integral_sub hInt_fp_xi hInt_fm_xi
    _ = ∫ ω, (∫ p : ℝ≥0 × S, fp p.1 ω p.2 ∂η ω) ∂P -
          ∫ ω, (∫ p : ℝ≥0 × S, fm p.1 ω p.2 ∂η ω) ∂P := by rw [hcomp_p, hcomp_m]
    _ = ∫ ω, ((∫ p : ℝ≥0 × S, fp p.1 ω p.2 ∂η ω) -
            ∫ p : ℝ≥0 × S, fm p.1 ω p.2 ∂η ω) ∂P :=
          (integral_sub hInt_fp_eta hInt_fm_eta).symm
    _ = ∫ ω, (∫ p : ℝ≥0 × S, predictableDiscountedIntegrand V ζ p.1 ω p.2 ∂η ω) ∂P := by
          apply integral_congr_ae
          filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
            (V := V) h𝓕 hηc hζ hint hzero] with ω hp
          have hUint := fundamentalPath_integrable_predU (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
            (η := η) (ζ := ζ) (V := V) hp hζ hV
          have hsub : (fun p : ℝ≥0 × S ↦ predictableDiscountedIntegrand V ζ p.1 ω p.2) =
              fun p : ℝ≥0 × S ↦ fp p.1 ω p.2 - fm p.1 ω p.2 :=
            funext (hpoint_sub ω)
          rw [hsub, integral_sub hUint.pos_part hUint.neg_part]

/-- Compensation formula for Bochner integrals of the discounted integrand. -/
private lemma fundamentalProcess_integral_compensatorMeasure_U (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    ∫ ω, (∫ p : ℝ≥0 × S, discountedIntegrand V ζ p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P =
      ∫ ω, (∫ p : ℝ≥0 × S, discountedIntegrand V ζ p.1 ω p.2 ∂η ω) ∂P := by
  have hpred := fundamentalProcess_integral_compensatorMeasure_predU (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU
  have hleft : ∫ ω, (∫ p : ℝ≥0 × S, discountedIntegrand V ζ p.1 ω p.2
      ∂singlePointMeasure τ χ ω) ∂P =
      ∫ ω, (∫ p : ℝ≥0 × S, predictableDiscountedIntegrand V ζ p.1 ω p.2
        ∂singlePointMeasure τ χ ω) ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
      (V := V) h𝓕 hηc hζ hint hzero] with ω hp
    apply integral_congr_ae
    exact Eventually.of_forall fun p =>
      (predictableDiscountedIntegrand_eq_discountedIntegrand hV hp.hVint p.1 p.2).symm
  have hright : ∫ ω, (∫ p : ℝ≥0 × S, discountedIntegrand V ζ p.1 ω p.2 ∂η ω) ∂P =
      ∫ ω, (∫ p : ℝ≥0 × S, predictableDiscountedIntegrand V ζ p.1 ω p.2 ∂η ω) ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
      (V := V) h𝓕 hηc hζ hint hzero] with ω hp
    apply integral_congr_ae
    exact Eventually.of_forall fun p =>
      (predictableDiscountedIntegrand_eq_discountedIntegrand hV hp.hVint p.1 p.2).symm
  rw [hleft, hright]
  exact hpred

/-- The fundamental process is integrable at every time. -/
private lemma fundamentalProcess_integrable_M (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P)
    (t : ℝ≥0) :
    Integrable (fun ω ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω) P := by
  have hDom := fundamentalProcess_integrable_dom (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η)
    (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU
  have hStrong := stronglyAdapted_fundamentalProcess (𝓕 := 𝓕) (P := P) (τ := τ)
    (χ := χ) (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω) P :=
    ((hStrong t).measurable.mono (𝓕.le t) le_rfl).aestronglyMeasurable
  refine hDom.mono hmeas ?_
  filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
    (V := V) h𝓕 hηc hζ hint hzero] with ω hp
  have hnorm_dom : ‖(‖{ω | τ ω < ⊤}.indicator
        (valueAtPair (discountedIntegrand V ζ) τ χ) ω‖ +
      ∫ p : ℝ≥0 × S, ‖discountedIntegrand V ζ p.1 ω p.2‖ ∂η ω)‖ =
      ‖{ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ) ω‖ +
        ∫ p : ℝ≥0 × S, ‖discountedIntegrand V ζ p.1 ω p.2‖ ∂η ω :=
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (integral_nonneg fun p ↦ norm_nonneg _))
  rw [Real.norm_eq_abs, hnorm_dom]
  exact fundamentalPath_fundamentalProcess_abs_le (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
    (η := η) (ζ := ζ) (V := V) hp hζ hV t

/-- The terminal value of the fundamental process is integrable. -/
private lemma fundamentalProcess_integrable_Minfty (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    Integrable (fundamentalTerminalValue τ χ ζ V) P := by
  have hI := fundamentalProcess_integrable_integral_discountedIntegrand_eta (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU
  have hG : Integrable (fun ω ↦ {ω | τ ω < ⊤}.indicator
      (valueAtPair (discountedIntegrand V ζ) τ χ) ω -
      ∫ p : ℝ≥0 × S, discountedIntegrand V ζ p.1 ω p.2 ∂η ω) P := hU.sub hI
  refine hG.congr ?_
  filter_upwards [ae_tendsto_fundamentalProcess (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
    (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero] with ω hgen
  exact hgen.2.2.2.2

/-- The terminal value has mean zero. -/
private lemma fundamentalProcess_integral_Minfty_eq_zero (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    ∫ ω, fundamentalTerminalValue τ χ ζ V ω ∂P = 0 := by
  let U := discountedIntegrand V ζ
  have hI := fundamentalProcess_integrable_integral_discountedIntegrand_eta (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU
  have hcomp := fundamentalProcess_integral_compensatorMeasure_U (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU
  have hEq : ∀ᵐ ω ∂P, fundamentalTerminalValue τ χ ζ V ω =
      {ω | τ ω < ⊤}.indicator (valueAtPair U τ χ) ω -
        ∫ p : ℝ≥0 × S, U p.1 ω p.2 ∂η ω := by
    filter_upwards [ae_tendsto_fundamentalProcess (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
      (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero] with ω hgen
    exact hgen.2.2.2.2.symm
  rw [integral_congr_ae hEq, integral_sub hU hI]
  have hind_eq : ∫ ω, {ω | τ ω < ⊤}.indicator (valueAtPair U τ χ) ω ∂P =
      ∫ ω, (∫ p : ℝ≥0 × S, U p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
      (V := V) h𝓕 hηc hζ hint hzero] with ω hp
    have hsingle : (∫ p : ℝ≥0 × S, U p.1 ω p.2 ∂singlePointMeasure τ χ ω) =
        ∫ p : ℝ≥0 × S, predictableDiscountedIntegrand V ζ p.1 ω p.2 ∂singlePointMeasure τ χ ω := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p =>
        (predictableDiscountedIntegrand_eq_discountedIntegrand hV hp.hVint p.1 p.2).symm
    rw [hsingle, ← indicator_valueAtPair_eq_integral (𝓕 := 𝓕) (τ := τ) (χ := χ)
      (V := predictableDiscountedIntegrand V ζ) (isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) (P := P)
        (τ := τ) (η := η) hζ hV) ω]
    have hvaleq : valueAtPair (predictableDiscountedIntegrand V ζ) τ χ ω = valueAtPair U τ χ ω := by
      unfold valueAtPair
      exact predictableDiscountedIntegrand_eq_discountedIntegrand hV hp.hVint ((τ ω).untopD 0) (χ ω)
    change {ω | τ ω < ⊤}.indicator (valueAtPair U τ χ) ω =
      {ω | τ ω < ⊤}.indicator (valueAtPair (predictableDiscountedIntegrand V ζ) τ χ) ω
    simp only [Set.indicator_apply]
    by_cases h : τ ω < ⊤ <;> simp [h, hvaleq]
  rw [hind_eq, hcomp]
  ring

/-- Evaluating the `ξ`-integral of a predictable process restricted to `(s, t] × A`. -/
private lemma integral_indicator_Ioc_singlePointMeasure
    {s t : ℝ≥0} {A : Set Ω} {f : ℝ≥0 → Ω → S → ℝ}
    (hf : IsPredictableOnMarks 𝓕 f) (ω : Ω) :
    (∫ p : ℝ≥0 × S,
        (Set.Ioc s t ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) (p.1, ω) * f p.1 ω p.2
        ∂singlePointMeasure τ χ ω) =
      A.indicator (fun ω' ↦
        ({ω'' | (s : WithTop ℝ≥0) < τ ω'' ∧ τ ω'' ≤ (t : WithTop ℝ≥0)}.indicator
          (valueAtPair f τ χ) ω')) ω := by
  classical
  by_cases hω : ω ∈ A
  · have hEq_fun : (fun p : ℝ≥0 × S ↦
        (Set.Ioc s t ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) (p.1, ω) * f p.1 ω p.2) =
        (Set.Ioc s t ×ˢ (Set.univ : Set S)).indicator (fun p : ℝ≥0 × S ↦ f p.1 ω p.2) := by
      funext p
      by_cases hp : p.1 ∈ Set.Ioc s t
      · have hp' : (p.1, ω) ∈ Set.Ioc s t ×ˢ A := ⟨hp, hω⟩
        have hp'' : p ∈ Set.Ioc s t ×ˢ (Set.univ : Set S) := ⟨hp, trivial⟩
        rw [Set.indicator_of_mem hp' _, Set.indicator_of_mem hp'' _]
        simp
      · have hp' : (p.1, ω) ∉ Set.Ioc s t ×ˢ A := fun hh ↦ hp hh.1
        have hp'' : p ∉ Set.Ioc s t ×ˢ (Set.univ : Set S) := fun hh ↦ hp hh.1
        rw [Set.indicator_of_notMem hp' _, Set.indicator_of_notMem hp'' _]
        simp
    rw [hEq_fun, Set.indicator_of_mem hω _]
    by_cases htop : τ ω = ⊤
    · have hnot : ¬ ((s : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0)) := by
        intro h
        rw [htop] at h
        exact (not_le_of_gt (WithTop.coe_lt_top t)) h.2
      rw [Set.indicator_of_notMem (show ω ∉ {ω' | (s : WithTop ℝ≥0) < τ ω' ∧
        τ ω' ≤ (t : WithTop ℝ≥0)} from hnot) _]
      have hsp : singlePointMeasure τ χ ω = 0 := by simp [singlePointMeasure, htop]
      rw [hsp]; simp
    · have hlt : τ ω < ⊤ := lt_top_iff_ne_top.mpr htop
      let r : ℝ≥0 := (τ ω).untopD 0
      have hr : (r : WithTop ℝ≥0) = τ ω := coe_untopD_of_lt_top hlt
      have hsp : singlePointMeasure τ χ ω = Measure.dirac (r, χ ω) := by
        unfold singlePointMeasure
        rw [ite_eq_right htop]
      have hset : MeasurableSet (Set.Ioc s t ×ˢ (Set.univ : Set S)) :=
        measurableSet_Ioc.prod MeasurableSet.univ
      have hmeas : StronglyMeasurable fun p : ℝ≥0 × S ↦
          (Set.Ioc s t ×ˢ (Set.univ : Set S)).indicator (fun p : ℝ≥0 × S ↦ f p.1 ω p.2) p :=
        ((measurable_prodMk_of_isPredictableOnMarks hf ω).indicator hset).stronglyMeasurable
      rw [hsp, integral_dirac' _ _ hmeas]
      have hiff : r ∈ Set.Ioc s t ↔
          (s : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0) := by
        simp only [Set.mem_Ioc]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · rw [← hr]; exact WithTop.coe_lt_coe.mpr h1
          · rw [← hr]; exact WithTop.coe_le_coe.mpr h2
        · rintro ⟨h1, h2⟩
          have h1' : (s : WithTop ℝ≥0) < (r : WithTop ℝ≥0) := by simpa [hr] using h1
          have h2' : (r : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by simpa [hr] using h2
          exact ⟨WithTop.coe_lt_coe.mp h1', WithTop.coe_le_coe.mp h2'⟩
      by_cases hmem : r ∈ Set.Ioc s t
      · have hmem' : (r, χ ω) ∈ Set.Ioc s t ×ˢ (Set.univ : Set S) := ⟨hmem, trivial⟩
        have hmem2 : ω ∈ {ω'' | (s : WithTop ℝ≥0) < τ ω'' ∧
            τ ω'' ≤ (t : WithTop ℝ≥0)} := hiff.mp hmem
        rw [Set.indicator_of_mem hmem' _, Set.indicator_of_mem hmem2 _]
        rfl
      · have hmem' : (r, χ ω) ∉ Set.Ioc s t ×ˢ (Set.univ : Set S) := fun hh ↦ hmem hh.1
        have hnot : ω ∉ {ω' | (s : WithTop ℝ≥0) < τ ω' ∧ τ ω' ≤ (t : WithTop ℝ≥0)} := by
          intro h
          exact hmem (hiff.mpr h)
        rw [Set.indicator_of_notMem hmem' _, Set.indicator_of_notMem hnot _]
  · have hEq_fun : (fun p : ℝ≥0 × S ↦
        (Set.Ioc s t ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) (p.1, ω) * f p.1 ω p.2) = 0 := by
      funext p
      have hnot : (p.1, ω) ∉ Set.Ioc s t ×ˢ A := fun hh ↦ hω hh.2
      rw [Set.indicator_of_notMem hnot _]
      simp
    rw [hEq_fun, Set.indicator_of_notMem hω _]; simp

/-- Evaluating the `η`-integral of a process restricted to `(s, t] × A`. -/
private lemma integral_indicator_Ioc_prod_eq_indicator_setIntegral
    {s t : ℝ≥0} {A : Set Ω} {f : ℝ≥0 → Ω → S → ℝ} {ν : Ω → Measure (ℝ≥0 × S)} (ω : Ω) :
    (∫ p : ℝ≥0 × S,
        (Set.Ioc s t ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) (p.1, ω) * f p.1 ω p.2 ∂ν ω) =
      A.indicator (fun ω' ↦
        ∫ p in Set.Ioc s t ×ˢ (Set.univ : Set S), f p.1 ω' p.2 ∂ν ω') ω := by
  classical
  by_cases hω : ω ∈ A
  · have hEq_fun : (fun p : ℝ≥0 × S ↦
        (Set.Ioc s t ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) (p.1, ω) * f p.1 ω p.2) =
        (Set.Ioc s t ×ˢ (Set.univ : Set S)).indicator (fun p : ℝ≥0 × S ↦ f p.1 ω p.2) := by
      funext p
      by_cases hp : p.1 ∈ Set.Ioc s t
      · have hp' : (p.1, ω) ∈ Set.Ioc s t ×ˢ A := ⟨hp, hω⟩
        have hp'' : p ∈ Set.Ioc s t ×ˢ (Set.univ : Set S) := ⟨hp, trivial⟩
        rw [Set.indicator_of_mem hp' _, Set.indicator_of_mem hp'' _]
        simp
      · have hp' : (p.1, ω) ∉ Set.Ioc s t ×ˢ A := fun hh ↦ hp hh.1
        have hp'' : p ∉ Set.Ioc s t ×ˢ (Set.univ : Set S) := fun hh ↦ hp hh.1
        rw [Set.indicator_of_notMem hp' _, Set.indicator_of_notMem hp'' _]
        simp
    rw [hEq_fun, Set.indicator_of_mem hω _, integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  · have hEq_fun : (fun p : ℝ≥0 × S ↦
        (Set.Ioc s t ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) (p.1, ω) * f p.1 ω p.2) = 0 := by
      funext p
      have hnot : (p.1, ω) ∉ Set.Ioc s t ×ˢ A := fun hh ↦ hω hh.2
      rw [Set.indicator_of_notMem hnot _]
      simp
    rw [hEq_fun, Set.indicator_of_notMem hω _]; simp

/-- Compensation formula restricted to a set `A ∈ 𝓕 s`, applied to the predictable version `U'`. -/
private lemma fundamentalProcess_compensation_Ioc_predU (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P)
    {s t : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, ({ω' | (s : WithTop ℝ≥0) < τ ω' ∧ τ ω' ≤ (t : WithTop ℝ≥0)}.indicator
        (valueAtPair (predictableDiscountedIntegrand V ζ) τ χ) ω) ∂P =
      ∫ ω in A, (∫ p in Set.Ioc s t ×ˢ (Set.univ : Set S),
        predictableDiscountedIntegrand V ζ p.1 ω p.2 ∂η ω) ∂P := by
  let U' := predictableDiscountedIntegrand V ζ
  have hU'_pred : IsPredictableOnMarks 𝓕 U' :=
    isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) (η := η) hζ hV
  let ind : ℝ≥0 × Ω → ℝ := fun q =>
    (Set.Ioc s t ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) q
  have hPset : MeasurableSet[𝓕.predictable] (Set.Ioc s t ×ˢ A) :=
    measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) s t hA
  have hInd : Measurable[𝓕.predictable] ind := measurable_const.indicator hPset
  have hInd' : IsPredictableOnMarks 𝓕 (fun (r : ℝ≥0) (ω : Ω) (_x : S) ↦ ind (r, ω)) := by
    have hmap : @Measurable ((ℝ≥0 × Ω) × S) (ℝ≥0 × Ω)
        ((𝓕.predictable).prod (inferInstance : MeasurableSpace S)) 𝓕.predictable
        (fun p : (ℝ≥0 × Ω) × S ↦ p.1) := measurable_fst
    exact hInd.comp hmap
  let W : ℝ≥0 → Ω → S → ℝ := fun r ω x ↦ ind (r, ω) * U' r ω x
  have hW : IsPredictableOnMarks 𝓕 W := hInd'.mul hU'_pred
  have hInd_nn : ∀ r ω, 0 ≤ ind (r, ω) := by
    intro r ω
    by_cases h : (r, ω) ∈ Set.Ioc s t ×ˢ A <;> simp [ind, h]
  have hInd_le_one : ∀ r ω, ind (r, ω) ≤ 1 := by
    intro r ω
    by_cases h : (r, ω) ∈ Set.Ioc s t ×ˢ A <;> simp [ind, h]
  have hW_le_norm : ∀ r ω x, ‖W r ω x‖ ≤ ‖U' r ω x‖ := by
    intro r ω x
    simp only [W]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hInd_nn r ω)]
    calc ind (r, ω) * |U' r ω x| ≤ 1 * |U' r ω x| :=
          mul_le_mul_of_nonneg_right (hInd_le_one r ω) (abs_nonneg _)
      _ = |U' r ω x| := one_mul _
  have hWint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ W p.1 ω p.2) (η ω) := by
    filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
      (V := V) h𝓕 hηc hζ hint hzero] with ω hp
    have hUint := fundamentalPath_integrable_predU (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
      (η := η) (ζ := ζ) (V := V) hp hζ hV
    refine hUint.norm.mono (measurable_prodMk_of_isPredictableOnMarks hW ω).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hW_le_norm p.1 ω p.2
  have hfin0 := lintegral_norm_predictableDiscountedIntegrand_lt_top (P := P) h𝓕 hηc hζ hV hint hU
  have hfin : ∫⁻ ω, ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal ‖W p.1 ω p.2‖ ∂η ω ∂P < ∞ := by
    refine lt_of_le_of_lt ?_ hfin0
    refine lintegral_mono fun ω ↦ lintegral_mono fun p ↦ ?_
    apply ENNReal.ofReal_le_ofReal
    exact hW_le_norm p.1 ω p.2
  have hcomp := (integral_singlePointMeasure_eq_of_isCompensatorMeasure (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) h𝓕 hηc hW hWint hfin).2
  have hleft : ∫ ω, (∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P =
      ∫ ω in A, ({ω' | (s : WithTop ℝ≥0) < τ ω' ∧ τ ω' ≤ (t : WithTop ℝ≥0)}.indicator
        (valueAtPair U' τ χ) ω) ∂P := by
    calc
      ∫ ω, (∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P
          = ∫ ω, A.indicator (fun ω' ↦
              ({ω'' | (s : WithTop ℝ≥0) < τ ω'' ∧ τ ω'' ≤ (t : WithTop ℝ≥0)}.indicator
                (valueAtPair U' τ χ) ω')) ω ∂P := by
              apply integral_congr_ae
              exact Eventually.of_forall fun ω ↦ by
                simpa [W, ind] using integral_indicator_Ioc_singlePointMeasure (𝓕 := 𝓕)
                  (τ := τ) (χ := χ) (s := s) (t := t) (A := A) (f := U') hU'_pred ω
      _ = ∫ ω in A, ({ω' | (s : WithTop ℝ≥0) < τ ω' ∧ τ ω' ≤ (t : WithTop ℝ≥0)}.indicator
              (valueAtPair U' τ χ) ω) ∂P := by
              rw [integral_indicator ((𝓕.le s) A hA)]
  have hright : ∫ ω, (∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂η ω) ∂P =
      ∫ ω in A, (∫ p in Set.Ioc s t ×ˢ (Set.univ : Set S),
        U' p.1 ω p.2 ∂η ω) ∂P := by
    calc
      ∫ ω, (∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂η ω) ∂P
          = ∫ ω, A.indicator (fun ω' ↦
              ∫ p in Set.Ioc s t ×ˢ (Set.univ : Set S), U' p.1 ω' p.2 ∂η ω') ω ∂P := by
              apply integral_congr_ae
              exact Eventually.of_forall fun ω ↦ by
                simpa [W, ind] using integral_indicator_Ioc_prod_eq_indicator_setIntegral (s := s) (t := t) (A := A)
                  (f := U') (ν := η) ω
      _ = ∫ ω in A, (∫ p in Set.Ioc s t ×ˢ (Set.univ : Set S),
              U' p.1 ω p.2 ∂η ω) ∂P := by
              rw [integral_indicator ((𝓕.le s) A hA)]
  rw [← hleft, ← hright]
  exact hcomp

/-- The integral over `(0, t]` is the sum over `(0, s]` and `(s, t]`. -/
private lemma setIntegral_Ioc_prod_univ_sub {μ : Measure (ℝ≥0 × S)} {f : ℝ≥0 × S → ℝ}
    (hint : Integrable f μ) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set S), f p ∂μ) -
        (∫ p in Set.Ioc 0 s ×ˢ (Set.univ : Set S), f p ∂μ) =
      ∫ p in Set.Ioc s t ×ˢ (Set.univ : Set S), f p ∂μ := by
  let A : Set (ℝ≥0 × S) := Set.Ioc 0 s ×ˢ (Set.univ : Set S)
  let B : Set (ℝ≥0 × S) := Set.Ioc s t ×ˢ (Set.univ : Set S)
  have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hB : MeasurableSet B := measurableSet_Ioc.prod MeasurableSet.univ
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro p hpA hpB
    exact not_lt_of_ge hpA.1.2 hpB.1.1
  have hunion : A ∪ B = Set.Ioc 0 t ×ˢ (Set.univ : Set S) := by
    ext p
    simp only [A, B, Set.mem_union, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
    constructor
    · rintro (⟨h0, hs⟩ | ⟨hs, ht⟩)
      · exact ⟨h0, hs.trans hst⟩
      · exact ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hs, ht⟩
    · rintro ⟨h0, ht⟩
      by_cases hps : p.1 ≤ s
      · exact Or.inl ⟨h0, hps⟩
      · exact Or.inr ⟨lt_of_not_ge hps, ht⟩
  rw [← hunion]
  rw [setIntegral_union hdisj hB (hint.integrableOn : IntegrableOn f A μ)
    (hint.integrableOn : IntegrableOn f B μ)]
  ring

/-- On a good path, `M_t - M_s` is the jump at `τ ∈ (s, t]` minus the integral over `(s, t]`. -/
private lemma fundamentalPath_fundamentalProcess_sub_eq_Ioc {ω : Ω}
    (hp : FundamentalPath τ χ η ζ V ω) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hV : IsPredictableOnMarks 𝓕 V) {s t : ℝ≥0} (hst : s ≤ t) :
    fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω -
        fundamentalProcess τ χ η (discountedIntegrand V ζ) s ω =
      ({ω' | (s : WithTop ℝ≥0) < τ ω' ∧ τ ω' ≤ (t : WithTop ℝ≥0)}.indicator
          (valueAtPair (discountedIntegrand V ζ) τ χ) ω) -
        ∫ p in Set.Ioc s t ×ˢ (Set.univ : Set S),
          discountedIntegrand V ζ p.1 ω p.2 ∂η ω := by
  let U := discountedIntegrand V ζ
  have hUint := fundamentalPath_integrable_discountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) hp hζ hV
  have hind_diff : ({ω' | τ ω' ≤ (t : WithTop ℝ≥0)}.indicator (valueAtPair U τ χ) ω) -
      ({ω' | τ ω' ≤ (s : WithTop ℝ≥0)}.indicator (valueAtPair U τ χ) ω) =
      ({ω' | (s : WithTop ℝ≥0) < τ ω' ∧ τ ω' ≤ (t : WithTop ℝ≥0)}.indicator
        (valueAtPair U τ χ) ω) := by
    by_cases hle : τ ω ≤ (s : WithTop ℝ≥0)
    · have hle_t : τ ω ≤ (t : WithTop ℝ≥0) := le_trans hle (WithTop.coe_le_coe.mpr hst)
      have hnot : ω ∉ {ω' | (s : WithTop ℝ≥0) < τ ω' ∧ τ ω' ≤ (t : WithTop ℝ≥0)} := by
        intro h
        exact (not_lt_of_ge hle) h.1
      rw [Set.indicator_of_mem (show ω ∈ {ω' | τ ω' ≤ (t : WithTop ℝ≥0)} from hle_t) _,
        Set.indicator_of_mem (show ω ∈ {ω' | τ ω' ≤ (s : WithTop ℝ≥0)} from hle) _,
        Set.indicator_of_notMem hnot _]
      ring
    · have hnot_s : ω ∉ {ω' | τ ω' ≤ (s : WithTop ℝ≥0)} := hle
      rw [Set.indicator_of_notMem hnot_s _]
      by_cases hle_t : τ ω ≤ (t : WithTop ℝ≥0)
      · have hmem : ω ∈ {ω' | (s : WithTop ℝ≥0) < τ ω' ∧
            τ ω' ≤ (t : WithTop ℝ≥0)} := ⟨lt_of_not_ge hle, hle_t⟩
        rw [Set.indicator_of_mem (show ω ∈ {ω' | τ ω' ≤ (t : WithTop ℝ≥0)} from hle_t) _,
          Set.indicator_of_mem hmem _]
        ring
      · have hnot_t : ω ∉ {ω' | τ ω' ≤ (t : WithTop ℝ≥0)} := hle_t
        have hnot : ω ∉ {ω' | (s : WithTop ℝ≥0) < τ ω' ∧ τ ω' ≤ (t : WithTop ℝ≥0)} := by
          intro h; exact hle_t h.2
        rw [Set.indicator_of_notMem hnot_t _, Set.indicator_of_notMem hnot _]
        ring
  have hint_diff : markedIntegral U η t ω - markedIntegral U η s ω =
      ∫ p in Set.Ioc s t ×ˢ (Set.univ : Set S), U p.1 ω p.2 ∂η ω := by
    unfold markedIntegral
    exact setIntegral_Ioc_prod_univ_sub (μ := η ω)
      (f := fun p : ℝ≥0 × S ↦ U p.1 ω p.2) hUint hst
  unfold fundamentalProcess
  rw [← hind_diff, ← hint_diff]
  ring

/-- For `s ≤ t`, the indicator of `{s < τ ≤ t}` is the difference of the indicators of `{τ ≤ t}`
and `{τ ≤ s}`. -/
private lemma indicator_tau_mem_Ioc_eq_sub {f : Ω → ℝ} {s t : ℝ≥0} (hst : s ≤ t) :
    ({ω' | (s : WithTop ℝ≥0) < τ ω' ∧ τ ω' ≤ (t : WithTop ℝ≥0)}.indicator f) =
      ({ω' | τ ω' ≤ (t : WithTop ℝ≥0)}.indicator f) -
        ({ω' | τ ω' ≤ (s : WithTop ℝ≥0)}.indicator f) := by
  funext ω
  simp only [Pi.sub_apply]
  by_cases hle : τ ω ≤ (s : WithTop ℝ≥0)
  · have hle_t : τ ω ≤ (t : WithTop ℝ≥0) := le_trans hle (WithTop.coe_le_coe.mpr hst)
    have hnot : ω ∉ {ω' | (s : WithTop ℝ≥0) < τ ω' ∧ τ ω' ≤ (t : WithTop ℝ≥0)} := by
      intro h
      exact (not_lt_of_ge hle) h.1
    rw [Set.indicator_of_notMem hnot _,
      Set.indicator_of_mem (show ω ∈ {ω' | τ ω' ≤ (t : WithTop ℝ≥0)} from hle_t) _,
      Set.indicator_of_mem (show ω ∈ {ω' | τ ω' ≤ (s : WithTop ℝ≥0)} from hle) _]
    ring
  · have hnot_s : ω ∉ {ω' | τ ω' ≤ (s : WithTop ℝ≥0)} := hle
    rw [Set.indicator_of_notMem hnot_s _]
    by_cases hle_t : τ ω ≤ (t : WithTop ℝ≥0)
    · have hmem : ω ∈ {ω' | (s : WithTop ℝ≥0) < τ ω' ∧
          τ ω' ≤ (t : WithTop ℝ≥0)} := ⟨lt_of_not_ge hle, hle_t⟩
      rw [Set.indicator_of_mem hmem _,
        Set.indicator_of_mem (show ω ∈ {ω' | τ ω' ≤ (t : WithTop ℝ≥0)} from hle_t) _]
      ring
    · have hnot_t : ω ∉ {ω' | τ ω' ≤ (t : WithTop ℝ≥0)} := hle_t
      have hnot : ω ∉ {ω' | (s : WithTop ℝ≥0) < τ ω' ∧ τ ω' ≤ (t : WithTop ℝ≥0)} := by
        intro h; exact hle_t h.2
      rw [Set.indicator_of_notMem hnot _, Set.indicator_of_notMem hnot_t _]
      ring

/-- The stopped indicator `1 {s < τ ≤ t} V'_{τ, χ}` is integrable for `s ≤ t`. -/
private lemma fundamentalProcess_integrable_Ioc_indicator_predU (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun ω ↦ ({ω' | (s : WithTop ℝ≥0) < τ ω' ∧
      τ ω' ≤ (t : WithTop ℝ≥0)}.indicator
        (valueAtPair (predictableDiscountedIntegrand V ζ) τ χ) ω)) P := by
  let U' := predictableDiscountedIntegrand V ζ
  have hU'_pred : IsPredictableOnMarks 𝓕 U' :=
    isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) (η := η) hζ hV
  have hmeas_t : Measurable[𝓕 t] ({ω' | τ ω' ≤ (t : WithTop ℝ≥0)}.indicator
      (valueAtPair U' τ χ)) :=
    measurable_indicator_valueAtPair hηc hU'_pred t
  have hmeas_s : Measurable[𝓕 t] ({ω' | τ ω' ≤ (s : WithTop ℝ≥0)}.indicator
      (valueAtPair U' τ χ)) :=
    (measurable_indicator_valueAtPair hηc hU'_pred s).mono (𝓕.mono hst) le_rfl
  have hmeas : Measurable fun ω ↦ ({ω' | (s : WithTop ℝ≥0) < τ ω' ∧
      τ ω' ≤ (t : WithTop ℝ≥0)}.indicator (valueAtPair U' τ χ) ω) := by
    have heq : (fun ω ↦ ({ω' | (s : WithTop ℝ≥0) < τ ω' ∧
        τ ω' ≤ (t : WithTop ℝ≥0)}.indicator (valueAtPair U' τ χ) ω)) =
        ({ω' | τ ω' ≤ (t : WithTop ℝ≥0)}.indicator (valueAtPair U' τ χ)) -
          ({ω' | τ ω' ≤ (s : WithTop ℝ≥0)}.indicator (valueAtPair U' τ χ)) :=
      indicator_tau_mem_Ioc_eq_sub (f := valueAtPair U' τ χ) hst
    rw [heq]
    exact (hmeas_t.sub hmeas_s).mono (𝓕.le t) le_rfl
  refine hU.norm.mono hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
    (V := V) h𝓕 hηc hζ hint hzero] with ω hp
  have hnormRHS : ‖‖{ω' | τ ω' < ⊤}.indicator
      (valueAtPair (discountedIntegrand V ζ) τ χ) ω‖‖ =
      ‖{ω' | τ ω' < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ) ω‖ :=
    Real.norm_of_nonneg (norm_nonneg _)
  rw [hnormRHS, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases h : (s : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0)
  · have hlt : τ ω < ⊤ := lt_of_le_of_lt h.2 (WithTop.coe_lt_top t)
    have hmem : ω ∈ {ω' | (s : WithTop ℝ≥0) < τ ω' ∧
        τ ω' ≤ (t : WithTop ℝ≥0)} := h
    have hmem' : ω ∈ {ω' | τ ω' < ⊤} := hlt
    rw [Set.indicator_of_mem hmem _, Set.indicator_of_mem hmem' _]
    have hvaleq : valueAtPair U' τ χ ω =
        valueAtPair (discountedIntegrand V ζ) τ χ ω := by
      unfold valueAtPair
      exact predictableDiscountedIntegrand_eq_discountedIntegrand hV hp.hVint ((τ ω).untopD 0) (χ ω)
    rw [hvaleq]
  · have hnot : ω ∉ {ω' | (s : WithTop ℝ≥0) < τ ω' ∧
        τ ω' ≤ (t : WithTop ℝ≥0)} := h
    rw [Set.indicator_of_notMem hnot _, abs_zero]
    exact abs_nonneg _

/-- On a good path, the integral over `(s, t]` of `U'` equals the difference of integrals of its
positive and negative parts. -/
private lemma fundamentalPath_integral_Ioc_predU_eq_sub {ω : Ω}
    (hp : FundamentalPath τ χ η ζ V ω) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hV : IsPredictableOnMarks 𝓕 V) {s t : ℝ≥0} :
    (∫ p in Set.Ioc s t ×ˢ (Set.univ : Set S),
        predictableDiscountedIntegrand V ζ p.1 ω p.2 ∂η ω) =
      (∫ p : ℝ≥0 × S, (Set.Ioc s t ×ˢ (Set.univ : Set S)).indicator
        (fun q : ℝ≥0 × S ↦ max (predictableDiscountedIntegrand V ζ q.1 ω q.2) 0) p ∂η ω) -
      (∫ p : ℝ≥0 × S, (Set.Ioc s t ×ˢ (Set.univ : Set S)).indicator
        (fun q : ℝ≥0 × S ↦ max (-(predictableDiscountedIntegrand V ζ q.1 ω q.2)) 0) p ∂η ω) := by
  let U' := predictableDiscountedIntegrand V ζ
  let sset : Set (ℝ≥0 × S) := Set.Ioc s t ×ˢ (Set.univ : Set S)
  let fp : ℝ≥0 × S → ℝ := sset.indicator (fun p : ℝ≥0 × S ↦ max (U' p.1 ω p.2) 0)
  let fm : ℝ≥0 × S → ℝ := sset.indicator (fun p : ℝ≥0 × S ↦ max (-(U' p.1 ω p.2)) 0)
  have hUint := fundamentalPath_integrable_predU (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
    (η := η) (ζ := ζ) (V := V) hp hζ hV
  have hset : MeasurableSet sset := measurableSet_Ioc.prod MeasurableSet.univ
  have hfp_int : Integrable fp (η ω) := by
    have hsub : fp = sset.indicator (fun p : ℝ≥0 × S ↦ max (U' p.1 ω p.2) 0) := rfl
    rw [hsub]
    exact hUint.pos_part.indicator hset
  have hfm_int : Integrable fm (η ω) := by
    have hsub : fm = sset.indicator (fun p : ℝ≥0 × S ↦ max (-(U' p.1 ω p.2)) 0) := rfl
    rw [hsub]
    exact hUint.neg_part.indicator hset
  have hsub : (fun p : ℝ≥0 × S ↦ sset.indicator
      (fun q : ℝ≥0 × S ↦ U' q.1 ω q.2) p) = fun p : ℝ≥0 × S ↦ fp p - fm p := by
    funext p
    by_cases hp_mem : p ∈ sset
    · have h1 : sset.indicator (fun q : ℝ≥0 × S ↦ U' q.1 ω q.2) p = U' p.1 ω p.2 :=
        Set.indicator_of_mem hp_mem _
      have h2 : fp p = max (U' p.1 ω p.2) 0 := Set.indicator_of_mem hp_mem _
      have h3 : fm p = max (-(U' p.1 ω p.2)) 0 := Set.indicator_of_mem hp_mem _
      rw [h1, h2, h3]
      rcases le_total (U' p.1 ω p.2) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]
        simp
      · rw [max_eq_left h, max_eq_right (by linarith)]
        simp
    · have h1 : sset.indicator (fun q : ℝ≥0 × S ↦ U' q.1 ω q.2) p = 0 :=
        Set.indicator_of_notMem hp_mem _
      have h2 : fp p = 0 := Set.indicator_of_notMem hp_mem _
      have h3 : fm p = 0 := Set.indicator_of_notMem hp_mem _
      rw [h1, h2, h3]
      simp
  have hrewrite : (∫ p in Set.Ioc s t ×ˢ (Set.univ : Set S), U' p.1 ω p.2 ∂η ω) =
      ∫ p : ℝ≥0 × S, sset.indicator (fun q : ℝ≥0 × S ↦ U' q.1 ω q.2) p ∂η ω := by
    rw [← integral_indicator (μ := η ω) (f := fun q : ℝ≥0 × S ↦ U' q.1 ω q.2) hset]
  rw [hrewrite, hsub, integral_sub hfp_int hfm_int]

/-- The `η`-integral over `(s, t]` of `U'` is almost surely measurable. -/
private lemma aestronglyMeasurable_integral_Ioc_predictableDiscountedIntegrand (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    {s t : ℝ≥0} :
    AEStronglyMeasurable (fun ω ↦ ∫ p in Set.Ioc s t ×ˢ (Set.univ : Set S),
      predictableDiscountedIntegrand V ζ p.1 ω p.2 ∂η ω) P := by
  let U' := predictableDiscountedIntegrand V ζ
  have hU'_pred : IsPredictableOnMarks 𝓕 U' :=
    isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) (η := η) hζ hV
  have hPset : MeasurableSet[𝓕.predictable] (Set.Ioc s t ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) s t MeasurableSet.univ
  let ind : ℝ≥0 × Ω → ℝ := fun q ↦
    (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator (fun _ ↦ (1 : ℝ)) q
  have hInd : Measurable[𝓕.predictable] ind := measurable_const.indicator hPset
  have hInd' : IsPredictableOnMarks 𝓕 (fun (r : ℝ≥0) (ω : Ω) (_x : S) ↦ ind (r, ω)) := by
    have hmap : @Measurable ((ℝ≥0 × Ω) × S) (ℝ≥0 × Ω)
        ((𝓕.predictable).prod (inferInstance : MeasurableSpace S)) 𝓕.predictable
        (fun p : (ℝ≥0 × Ω) × S ↦ p.1) := measurable_fst
    exact hInd.comp hmap
  let fp : ℝ≥0 → Ω → S → ℝ := fun r ω x ↦ ind (r, ω) * max (U' r ω x) 0
  let fm : ℝ≥0 → Ω → S → ℝ := fun r ω x ↦ ind (r, ω) * max (-(U' r ω x)) 0
  have hfp_pred : IsPredictableOnMarks 𝓕 fp :=
    hInd'.mul ((measurable_id.max measurable_const).comp hU'_pred)
  have hfm_pred : IsPredictableOnMarks 𝓕 fm :=
    hInd'.mul ((measurable_id.neg.max measurable_const).comp hU'_pred)
  have hfp_nn : ∀ r ω x, 0 ≤ fp r ω x := by
    intro r ω x
    refine mul_nonneg ?_ (le_max_right _ _)
    by_cases h : (r, ω) ∈ Set.Ioc s t ×ˢ (Set.univ : Set Ω) <;> simp [ind, h]
  have hfm_nn : ∀ r ω x, 0 ≤ fm r ω x := by
    intro r ω x
    refine mul_nonneg ?_ (le_max_right _ _)
    by_cases h : (r, ω) ∈ Set.Ioc s t ×ˢ (Set.univ : Set Ω) <;> simp [ind, h]
  have hfp_meas : Measurable fun ω ↦ ∫ p : ℝ≥0 × S, fp p.1 ω p.2 ∂η ω :=
    measurable_integral_marks_of_nonneg (𝓕 := 𝓕) hηc.isMarkedRandomMeasure hfp_pred hfp_nn
  have hfm_meas : Measurable fun ω ↦ ∫ p : ℝ≥0 × S, fm p.1 ω p.2 ∂η ω :=
    measurable_integral_marks_of_nonneg (𝓕 := 𝓕) hηc.isMarkedRandomMeasure hfm_pred hfm_nn
  refine (hfp_meas.sub hfm_meas).aestronglyMeasurable.congr ?_
  filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
    (V := V) h𝓕 hηc hζ hint hzero] with ω hp
  have hpath := fundamentalPath_integral_Ioc_predU_eq_sub (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
    (η := η) (ζ := ζ) (V := V) hp hζ hV (s := s) (t := t)
  have hint_fp : (∫ p : ℝ≥0 × S,
      (Set.Ioc s t ×ˢ (Set.univ : Set S)).indicator
        (fun q : ℝ≥0 × S ↦ max (U' q.1 ω q.2) 0) p ∂η ω) =
      ∫ p : ℝ≥0 × S, fp p.1 ω p.2 ∂η ω := by
    apply integral_congr_ae
    exact Eventually.of_forall fun p ↦ by
      by_cases h : p.1 ∈ Set.Ioc s t
      · have hmem : p ∈ Set.Ioc s t ×ˢ (Set.univ : Set S) := ⟨h, trivial⟩
        have hmem' : (p.1, ω) ∈ Set.Ioc s t ×ˢ (Set.univ : Set Ω) := ⟨h, trivial⟩
        rw [Set.indicator_of_mem hmem _]
        change max (U' p.1 ω p.2) 0 = ind (p.1, ω) * max (U' p.1 ω p.2) 0
        rw [show ind (p.1, ω) = 1 by simp only [ind, Set.indicator_of_mem hmem' _]]
        ring
      · have hnot : p ∉ Set.Ioc s t ×ˢ (Set.univ : Set S) := fun hh ↦ h hh.1
        have hnot' : (p.1, ω) ∉ Set.Ioc s t ×ˢ (Set.univ : Set Ω) := fun hh ↦ h hh.1
        rw [Set.indicator_of_notMem hnot _]
        change 0 = ind (p.1, ω) * max (U' p.1 ω p.2) 0
        rw [show ind (p.1, ω) = 0 by simp only [ind, Set.indicator_of_notMem hnot' _]]
        simp
  have hint_fm : (∫ p : ℝ≥0 × S,
      (Set.Ioc s t ×ˢ (Set.univ : Set S)).indicator
        (fun q : ℝ≥0 × S ↦ max (-(U' q.1 ω q.2)) 0) p ∂η ω) =
      ∫ p : ℝ≥0 × S, fm p.1 ω p.2 ∂η ω := by
    apply integral_congr_ae
    exact Eventually.of_forall fun p ↦ by
      by_cases h : p.1 ∈ Set.Ioc s t
      · have hmem : p ∈ Set.Ioc s t ×ˢ (Set.univ : Set S) := ⟨h, trivial⟩
        have hmem' : (p.1, ω) ∈ Set.Ioc s t ×ˢ (Set.univ : Set Ω) := ⟨h, trivial⟩
        rw [Set.indicator_of_mem hmem _]
        change max (-(U' p.1 ω p.2)) 0 = ind (p.1, ω) * max (-(U' p.1 ω p.2)) 0
        rw [show ind (p.1, ω) = 1 by simp only [ind, Set.indicator_of_mem hmem' _]]
        ring
      · have hnot : p ∉ Set.Ioc s t ×ˢ (Set.univ : Set S) := fun hh ↦ h hh.1
        have hnot' : (p.1, ω) ∉ Set.Ioc s t ×ˢ (Set.univ : Set Ω) := fun hh ↦ h hh.1
        rw [Set.indicator_of_notMem hnot _]
        change 0 = ind (p.1, ω) * max (-(U' p.1 ω p.2)) 0
        rw [show ind (p.1, ω) = 0 by simp only [ind, Set.indicator_of_notMem hnot' _]]
        simp
  rw [hint_fp, hint_fm] at hpath
  exact hpath.symm

/-- The `η`-integral over `(s, t]` of `U'` is integrable as a function of `ω`. -/
private lemma fundamentalProcess_integrable_integral_Ioc_predU (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P)
    {s t : ℝ≥0} :
    Integrable (fun ω ↦ ∫ p in Set.Ioc s t ×ˢ (Set.univ : Set S),
      predictableDiscountedIntegrand V ζ p.1 ω p.2 ∂η ω) P := by
  let U' := predictableDiscountedIntegrand V ζ
  let sset : Set (ℝ≥0 × S) := Set.Ioc s t ×ˢ (Set.univ : Set S)
  have hsset : MeasurableSet sset := measurableSet_Ioc.prod MeasurableSet.univ
  have hNormInt := fundamentalProcess_integrable_norm_predU_eta (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
    (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hU
  have hAEMeas := aestronglyMeasurable_integral_Ioc_predictableDiscountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
    (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero (s := s) (t := t)
  refine hNormInt.mono hAEMeas ?_
  filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
    (V := V) h𝓕 hηc hζ hint hzero] with ω hp
  have hUint := fundamentalPath_integrable_predU (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
    (η := η) (ζ := ζ) (V := V) hp hζ hV
  have hnormRHS : ‖∫ p : ℝ≥0 × S, ‖U' p.1 ω p.2‖ ∂η ω‖ =
      ∫ p : ℝ≥0 × S, ‖U' p.1 ω p.2‖ ∂η ω :=
    Real.norm_of_nonneg (integral_nonneg fun p ↦ norm_nonneg _)
  rw [hnormRHS, Real.norm_eq_abs]
  have h1 : |∫ p in sset, U' p.1 ω p.2 ∂η ω| =
      ‖∫ p : ℝ≥0 × S, sset.indicator (fun q : ℝ≥0 × S ↦ U' q.1 ω q.2) p ∂η ω‖ := by
    rw [← integral_indicator (μ := η ω) (f := fun q : ℝ≥0 × S ↦ U' q.1 ω q.2) hsset]
    exact (Real.norm_eq_abs _).symm
  have h2 : ‖∫ p : ℝ≥0 × S, sset.indicator (fun q : ℝ≥0 × S ↦ U' q.1 ω q.2) p ∂η ω‖ ≤
      ∫ p : ℝ≥0 × S, ‖sset.indicator (fun q : ℝ≥0 × S ↦ U' q.1 ω q.2) p‖ ∂η ω :=
    norm_integral_le_integral_norm _
  have h3 : ∫ p : ℝ≥0 × S, ‖sset.indicator (fun q : ℝ≥0 × S ↦ U' q.1 ω q.2) p‖ ∂η ω ≤
      ∫ p : ℝ≥0 × S, ‖U' p.1 ω p.2‖ ∂η ω := by
    have hnorm_ind : (fun p : ℝ≥0 × S ↦
        ‖sset.indicator (fun q : ℝ≥0 × S ↦ U' q.1 ω q.2) p‖) =
        sset.indicator (fun p : ℝ≥0 × S ↦ ‖U' p.1 ω p.2‖) := by
      funext p
      by_cases h : p ∈ sset
      · rw [Set.indicator_of_mem h _, Set.indicator_of_mem h _]
      · rw [Set.indicator_of_notMem h _, Set.indicator_of_notMem h _, norm_zero]
    rw [hnorm_ind, integral_indicator hsset]
    exact setIntegral_le_integral hUint.norm (Eventually.of_forall fun p ↦ norm_nonneg _)
  exact h1.trans_le (h2.trans h3)

/-- For `s ≤ t` and `A ∈ 𝓕 s`, `M_t` and `M_s` have the same integral over `A`. -/
private lemma setIntegral_fundamentalProcess_eq (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    (∫ ω in A, fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω ∂P) =
      ∫ ω in A, fundamentalProcess τ χ η (discountedIntegrand V ζ) s ω ∂P := by
  let U := discountedIntegrand V ζ
  let U' := predictableDiscountedIntegrand V ζ
  let sset : Set (ℝ≥0 × S) := Set.Ioc s t ×ˢ (Set.univ : Set S)
  let f1 : Ω → ℝ := fun ω =>
    ({ω' | (s : WithTop ℝ≥0) < τ ω' ∧ τ ω' ≤ (t : WithTop ℝ≥0)}.indicator
      (valueAtPair U' τ χ) ω)
  let f2 : Ω → ℝ := fun ω => ∫ p in sset, U' p.1 ω p.2 ∂η ω
  have hA_meas : MeasurableSet A := (𝓕.le s) A hA
  have hU'_pred : IsPredictableOnMarks 𝓕 U' :=
    isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) (P := P) (τ := τ) (η := η) hζ hV
  have hInt_f1 := fundamentalProcess_integrable_Ioc_indicator_predU (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
    (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU hst
  have hInt_f2 := fundamentalProcess_integrable_integral_Ioc_predU (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
    (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU (s := s) (t := t)
  have hInt_Af1 : Integrable (A.indicator f1) P := hInt_f1.indicator hA_meas
  have hInt_Af2 : Integrable (A.indicator f2) P := hInt_f2.indicator hA_meas
  have hcomp : (∫ ω in A, f1 ω ∂P) = ∫ ω in A, f2 ω ∂P :=
    fundamentalProcess_compensation_Ioc_predU (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
      (V := V) h𝓕 hηc hζ hV hint hzero hU hA
  have hpath_ae : (fun ω => A.indicator (fun ω' =>
      fundamentalProcess τ χ η U t ω' - fundamentalProcess τ χ η U s ω') ω) =ᵐ[P]
      fun ω => A.indicator f1 ω - A.indicator f2 ω := by
    filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
      (V := V) h𝓕 hηc hζ hint hzero] with ω hp
    have hpath := fundamentalPath_fundamentalProcess_sub_eq_Ioc (𝓕 := 𝓕) (P := P) (τ := τ)
      (χ := χ) (η := η) (ζ := ζ) (V := V) hp hζ hV hst
    have hval : valueAtPair U τ χ ω = valueAtPair U' τ χ ω := by
      unfold valueAtPair
      exact (predictableDiscountedIntegrand_eq_discountedIntegrand hV hp.hVint ((τ ω).untopD 0) (χ ω)).symm
    have hint_eq : (∫ p in sset, U p.1 ω p.2 ∂η ω) =
        ∫ p in sset, U' p.1 ω p.2 ∂η ω := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p =>
        (predictableDiscountedIntegrand_eq_discountedIntegrand hV hp.hVint p.1 p.2).symm
    have hpath' : fundamentalProcess τ χ η U t ω - fundamentalProcess τ χ η U s ω =
        f1 ω - f2 ω := by
      rw [hpath]
      simp only [f1, f2]
      by_cases h : (s : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0)
      · have hmem : ω ∈ {ω' | (s : WithTop ℝ≥0) < τ ω' ∧
            τ ω' ≤ (t : WithTop ℝ≥0)} := h
        rw [Set.indicator_of_mem hmem _, Set.indicator_of_mem hmem _]
        rw [hval, hint_eq]
      · have hnot : ω ∉ {ω' | (s : WithTop ℝ≥0) < τ ω' ∧
            τ ω' ≤ (t : WithTop ℝ≥0)} := h
        rw [Set.indicator_of_notMem hnot _, Set.indicator_of_notMem hnot _]
        rw [hint_eq]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω _, Set.indicator_of_mem hω _,
        Set.indicator_of_mem hω _]
      exact hpath'
    · rw [Set.indicator_of_notMem hω _, Set.indicator_of_notMem hω _,
        Set.indicator_of_notMem hω _]
      simp
  have hintegral_ae : (∫ ω, A.indicator (fun ω' =>
      fundamentalProcess τ χ η U t ω' - fundamentalProcess τ χ η U s ω') ω ∂P) =
      (∫ ω, A.indicator f1 ω ∂P) - (∫ ω, A.indicator f2 ω ∂P) := by
    rw [integral_congr_ae hpath_ae, integral_sub hInt_Af1 hInt_Af2]
  have hcomp_zero : (∫ ω, A.indicator f1 ω ∂P) - (∫ ω, A.indicator f2 ω ∂P) = 0 := by
    rw [integral_indicator hA_meas, integral_indicator hA_meas]
    exact sub_eq_zero.mpr hcomp
  have hM_t_int := fundamentalProcess_integrable_M (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η)
    (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU t
  have hM_s_int := fundamentalProcess_integrable_M (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η)
    (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU s
  have hMdiff : (∫ ω, A.indicator (fun ω' =>
      fundamentalProcess τ χ η U t ω' - fundamentalProcess τ χ η U s ω') ω ∂P) =
      (∫ ω in A, fundamentalProcess τ χ η U t ω ∂P) -
        (∫ ω in A, fundamentalProcess τ χ η U s ω ∂P) := by
    have hpoint : (fun ω => A.indicator (fun ω' =>
        fundamentalProcess τ χ η U t ω' - fundamentalProcess τ χ η U s ω') ω) =
        (A.indicator (fun ω => fundamentalProcess τ χ η U t ω)) -
          (A.indicator (fun ω => fundamentalProcess τ χ η U s ω)) := by
      funext ω
      by_cases hω : ω ∈ A
      · rw [Pi.sub_apply, Set.indicator_of_mem hω _, Set.indicator_of_mem hω _,
          Set.indicator_of_mem hω _]
      · rw [Pi.sub_apply, Set.indicator_of_notMem hω _, Set.indicator_of_notMem hω _,
          Set.indicator_of_notMem hω _]
        simp
    rw [hpoint]
    change (∫ ω, A.indicator (fun ω => fundamentalProcess τ χ η U t ω) ω -
        A.indicator (fun ω => fundamentalProcess τ χ η U s ω) ω ∂P) =
      (∫ ω in A, fundamentalProcess τ χ η U t ω ∂P) -
        (∫ ω in A, fundamentalProcess τ χ η U s ω ∂P)
    rw [integral_sub (hM_t_int.indicator hA_meas) (hM_s_int.indicator hA_meas),
      integral_indicator hA_meas, integral_indicator hA_meas]
  have hdiff_zero : (∫ ω in A, fundamentalProcess τ χ η U t ω ∂P) -
      (∫ ω in A, fundamentalProcess τ χ η U s ω ∂P) = 0 := by
    rw [← hMdiff, hintegral_ae, hcomp_zero]
  exact sub_eq_zero.mp hdiff_zero

/-- The fundamental process is uniformly integrable, by pathwise domination. -/
private lemma fundamentalProcess_uniformIntegrable_M (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    UniformIntegrable (fun t : ℝ≥0 ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) t) 1 P := by
  let U := discountedIntegrand V ζ
  let D : Ω → ℝ := fun ω ↦ ‖{ω | τ ω < ⊤}.indicator (valueAtPair U τ χ) ω‖ +
      ∫ p : ℝ≥0 × S, ‖U p.1 ω p.2‖ ∂η ω
  have hD : Integrable D P := by
    exact fundamentalProcess_integrable_dom (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η)
      (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU
  have hD_mem : MemLp D 1 P := memLp_one_iff_integrable.mpr hD
  have hD_nonneg : ∀ ω, 0 ≤ D ω := fun ω ↦
    add_nonneg (norm_nonneg _) (integral_nonneg fun p ↦ norm_nonneg _)
  have hStrong := stronglyAdapted_fundamentalProcess (𝓕 := 𝓕) (P := P) (τ := τ)
    (χ := χ) (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero
  have hMeas : ∀ t : ℝ≥0, AEStronglyMeasurable
      (fun ω ↦ fundamentalProcess τ χ η U t ω) P := fun t ↦
    ((hStrong t).measurable.mono (𝓕.le t) le_rfl).aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |fundamentalProcess τ χ η U t ω| ≤ D ω := by
    filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
      (V := V) h𝓕 hηc hζ hint hzero] with ω hp t
    exact fundamentalPath_fundamentalProcess_abs_le (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
      (η := η) (ζ := ζ) (V := V) hp hζ hV t
  have hdom : ∀ t : ℝ≥0, (fun ω ↦ ‖fundamentalProcess τ χ η U t ω‖ₑ) ≤ᵐ[P]
      (fun ω ↦ ‖D ω‖ₑ) := by
    intro t
    filter_upwards [hbound] with ω hω
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (hD_nonneg ω)]
    exact ENNReal.ofReal_le_ofReal (hω t)
  have hUI_D : UniformIntegrable (fun _ : ℝ≥0 ↦ D) 1 P :=
    uniformIntegrable_const le_rfl ENNReal.one_ne_top hD_mem
  have hUnif : UnifIntegrable (fun t : ℝ≥0 ↦ fundamentalProcess τ χ η U t) 1 P :=
    hUI_D.1.ae_mono hMeas hdom
  refine ⟨hUnif, ⟨(eLpNorm D 1 P).toNNReal, fun t ↦ ?_⟩⟩
  rw [ENNReal.coe_toNNReal hD_mem.eLpNorm_ne_top]
  exact eLpNorm_mono_enorm_ae (hMeas t) (hdom t)

/-- The fundamental process is a martingale for the filtration. -/
private lemma fundamentalProcess_martingale_M (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    Martingale (fun t : ℝ≥0 ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) t) 𝓕 P := by
  refine ⟨stronglyAdapted_fundamentalProcess (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
    (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero, fun s t hst ↦ ?_⟩
  have hMs_int := fundamentalProcess_integrable_M (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η)
    (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU s
  have hgsm : AEStronglyMeasurable[𝓕 s]
      (fun ω ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) s ω) P :=
    ((stronglyAdapted_fundamentalProcess (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
      (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero s).measurable.aestronglyMeasurable)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (m := 𝓕 s) (m₀ := m) (𝓕.le s)
    (fundamentalProcess_integrable_M (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η)
      (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU t) ?_ ?_ hgsm).symm
  · intro A _ _
    exact hMs_int.integrableOn
  · intro A hA _
    exact (setIntegral_fundamentalProcess_eq (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η)
      (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU hst hA).symm

/-- The fundamental process is the conditional expectation of its terminal value. -/
private lemma fundamentalProcess_condExp_Minfty (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    ∀ t : ℝ≥0, fundamentalProcess τ χ η (discountedIntegrand V ζ) t =ᵐ[P]
      P[fundamentalTerminalValue τ χ ζ V | 𝓕 t] := by
  let U := discountedIntegrand V ζ
  have hM := fundamentalProcess_martingale_M (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η)
    (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU
  have hUI := fundamentalProcess_uniformIntegrable_M (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η)
    (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU
  have hTF := Kallenberg.martingale_uniformIntegrable_tfae hM
  obtain ⟨ξ, hξint, hξcond⟩ := (hTF.1.out 1 2).mp hUI
  let 𝓕N : Filtration ℕ m :=
    { seq := fun n => 𝓕 (n : ℝ≥0)
      mono' := fun a b hab => 𝓕.mono (by exact_mod_cast hab)
      le' := fun n => 𝓕.le (n : ℝ≥0) }
  have h𝓕N_eq : (⨆ n : ℕ, 𝓕N n) = ⨆ t : ℝ≥0, 𝓕 t := by
    apply le_antisymm
    · refine iSup_le fun n => ?_
      exact le_iSup (fun t : ℝ≥0 => 𝓕 t) (n : ℝ≥0)
    · refine iSup_le fun t => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge t
      have hle : 𝓕 t ≤ 𝓕N n := 𝓕.mono hn
      exact hle.trans (le_iSup (fun n : ℕ => 𝓕N n) n)
  have hcond_tend := (Kallenberg.tendsto_condExp_atTop 𝓕N hξint).1
  have hM_tend_ae : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ fundamentalProcess τ χ η U t ω) atTop
      (𝓝 (fundamentalTerminalValue τ χ ζ V ω)) := by
    filter_upwards [ae_tendsto_fundamentalProcess (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
      (η := η) (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero] with ω hgen
    exact hgen.2.2.2.1
  have hM_tend_N : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ fundamentalProcess τ χ η U (n : ℝ≥0) ω)
      atTop (𝓝 (fundamentalTerminalValue τ χ ζ V ω)) := by
    filter_upwards [hM_tend_ae] with ω hω
    exact hω.comp tendsto_natCast_atTop_atTop
  have hξcondN : ∀ n : ℕ, fundamentalProcess τ χ η U (n : ℝ≥0) =ᵐ[P]
      P[ξ | 𝓕N n] := fun n => hξcond (n : ℝ≥0)
  have hcond_count : ∀ᵐ ω ∂P, ∀ n : ℕ,
      fundamentalProcess τ χ η U (n : ℝ≥0) ω = (P[ξ | 𝓕N n]) ω :=
    ae_all_iff.mpr hξcondN
  have hM_inf_eq_ae_N : fundamentalTerminalValue τ χ ζ V =ᵐ[P]
      P[ξ | ⨆ n : ℕ, 𝓕N n] := by
    filter_upwards [hM_tend_N, hcond_tend, hcond_count] with ω hMtend hCtend hcount
    have hCseq : Tendsto (fun n : ℕ ↦ fundamentalProcess τ χ η U (n : ℝ≥0) ω) atTop
        (𝓝 ((P[ξ | ⨆ n : ℕ, 𝓕N n]) ω)) := by
      refine hCtend.congr' ?_
      filter_upwards with n
      exact (hcount n).symm
    exact tendsto_nhds_unique hMtend hCseq
  have hM_inf_eq_ae : fundamentalTerminalValue τ χ ζ V =ᵐ[P]
      P[ξ | ⨆ t : ℝ≥0, 𝓕 t] := by
    filter_upwards [hM_inf_eq_ae_N] with ω hω
    rwa [h𝓕N_eq] at hω
  intro t
  filter_upwards [hM_inf_eq_ae,
    condExp_congr_ae (μ := P) (m := 𝓕 t) hM_inf_eq_ae,
    condExp_condExp_of_le (m₁ := 𝓕 t) (m₂ := ⨆ s : ℝ≥0, 𝓕 s) (m₀ := m)
      (le_iSup (fun s : ℝ≥0 ↦ 𝓕 s) t) (iSup_le fun s ↦ 𝓕.le s) (f := ξ),
    hξcond t] with ω hM_inf h1 h2 h3
  rw [h3, ← h2, ← h1]

/-- For a finite measure without mass at time `0`, `t ↦ ν((0, t] × S)` is càdlàg. -/
private lemma isCadlag_measure_Ioc_prod_univ {ν : Measure (ℝ≥0 × S)}
    (hfin : ν Set.univ < ∞) (h0 : ν ({0} ×ˢ (Set.univ : Set S)) = 0) :
    IsCadlag fun t : ℝ≥0 => (ν (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have hμ := tendsto_measure_Ioc_prod_univ_nhdsGT (S := S) ν hfin t
    have hfin_t : ν (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) < ∞ :=
      (measure_mono (Set.subset_univ _)).trans_lt hfin
    exact (ENNReal.tendsto_toReal (ne_of_lt hfin_t)).comp hμ
  · by_cases ht : t = 0
    · subst ht
      have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
        rw [show (Set.Iio (0 : ℝ≥0)) = ∅ from by simp]
        simp [nhdsWithin]
      rw [hbot]
      exact ⟨0, tendsto_bot⟩
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
      have hμ := tendsto_measure_Ioc_prod_univ_nhdsLT (S := S) ν h0 htpos
      have hfin_t : ν (Set.Iio t ×ˢ (Set.univ : Set S)) < ∞ :=
        (measure_mono (Set.subset_univ _)).trans_lt hfin
      exact ⟨(ν (Set.Iio t ×ˢ (Set.univ : Set S))).toReal,
        (ENNReal.tendsto_toReal (ne_of_lt hfin_t)).comp hμ⟩

/-- On a good path, `t ↦ ∫_{(0, t]} V dζ` is càdlàg. -/
private lemma fundamentalPath_isCadlag_markedIntegral_V_zeta {ω : Ω}
    (hp : FundamentalPath τ χ η ζ V ω) (_hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hV : IsPredictableOnMarks 𝓕 V) :
    IsCadlag fun t : ℝ≥0 => markedIntegral V ζ t ω := by
  let νp : Measure (ℝ≥0 × S) :=
    weightedMeasure (fun s ω' x ↦ ENNReal.ofReal (max (V s ω' x) 0)) ζ ω
  let νm : Measure (ℝ≥0 × S) :=
    weightedMeasure (fun s ω' x ↦ ENNReal.ofReal (max (-V s ω' x) 0)) ζ ω
  have hfinp : νp Set.univ < ∞ := by
    have hVp_int : Integrable (fun p : ℝ≥0 × S ↦ max (V p.1 ω p.2) 0) (ζ ω) :=
      hp.hVint.pos_part
    have heq : νp Set.univ = ENNReal.ofReal (∫ p : ℝ≥0 × S, max (V p.1 ω p.2) 0 ∂ζ ω) := by
      unfold νp weightedMeasure
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (ofReal_integral_eq_lintegral_ofReal hVp_int
        (Eventually.of_forall fun p ↦ le_max_right _ _)).symm
    rw [heq]
    exact ENNReal.ofReal_lt_top
  have hfinm : νm Set.univ < ∞ := by
    have hVm_int : Integrable (fun p : ℝ≥0 × S ↦ max (-V p.1 ω p.2) 0) (ζ ω) :=
      hp.hVint.neg_part
    have heq : νm Set.univ = ENNReal.ofReal (∫ p : ℝ≥0 × S, max (-V p.1 ω p.2) 0 ∂ζ ω) := by
      unfold νm weightedMeasure
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (ofReal_integral_eq_lintegral_ofReal hVm_int
        (Eventually.of_forall fun p ↦ le_max_right _ _)).symm
    rw [heq]
    exact ENNReal.ofReal_lt_top
  have hzerop : νp ({0} ×ˢ (Set.univ : Set S)) = 0 := by
    unfold νp weightedMeasure
    rw [withDensity_apply _ ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)]
    exact setLIntegral_measure_zero _ _ hp.hζzero
  have hzerom : νm ({0} ×ˢ (Set.univ : Set S)) = 0 := by
    unfold νm weightedMeasure
    rw [withDensity_apply _ ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)]
    exact setLIntegral_measure_zero _ _ hp.hζzero
  have hcadp : IsCadlag fun t : ℝ≥0 =>
      (νp (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal :=
    isCadlag_measure_Ioc_prod_univ hfinp hzerop
  have hcadm : IsCadlag fun t : ℝ≥0 =>
      (νm (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal :=
    isCadlag_measure_Ioc_prod_univ hfinm hzerom
  have hfun : (fun t : ℝ≥0 => markedIntegral V ζ t ω) =
      fun t : ℝ≥0 => (νp (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal -
        (νm (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal := by
    funext t
    rw [← predictableMarkedIntegral_eq_markedIntegral hV hp.hVint t]
    rfl
  rw [hfun]
  exact hcadp.sub hcadm

/-- On a good path, `t ↦ Z_t⁻¹` is càdlàg. -/
private lemma fundamentalPath_isCadlag_inv_survival {ω : Ω} (hp : FundamentalPath τ χ η ζ V ω) :
    IsCadlag fun t : ℝ≥0 => (survivalProcess ζ t ω)⁻¹ := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · by_cases ht : (t : WithTop ℝ≥0) < τ ω
    · have hZpos : 0 < survivalProcess ζ t ω := fundamentalPath_Z_pos_before hp ht
      exact (hp.hζcad.isRightContinuous t).inv₀ (ne_of_gt hZpos)
    · have hge : τ ω ≤ (t : WithTop ℝ≥0) := le_of_not_gt ht
      have hev : ∀ᶠ s in 𝓝[>] t,
          (survivalProcess ζ s ω)⁻¹ = (survivalProcess ζ t ω)⁻¹ := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hge_s : τ ω ≤ (s : WithTop ℝ≥0) :=
          le_trans hge (WithTop.coe_le_coe.mpr (le_of_lt hs))
        rw [hp.hZeqTerm s hge_s, hp.hZeqTerm t hge]
      exact (tendsto_const_nhds (x := (survivalProcess ζ t ω)⁻¹)).congr'
        (hev.mono fun s hs => hs.symm)
  · by_cases ht0 : t = 0
    · subst ht0
      have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
        rw [show (Set.Iio (0 : ℝ≥0)) = ∅ from by simp]
        simp [nhdsWithin]
      rw [hbot]
      exact ⟨0, tendsto_bot⟩
    · by_cases htτ : (t : WithTop ℝ≥0) ≤ τ ω
      · have hZleft_pos : 0 < leftSurvival ζ t ω := fundamentalPath_leftSurvival_pos hp htτ
        have hleft_tend : Tendsto (fun s : ℝ≥0 => survivalProcess ζ s ω) (𝓝[<] t)
            (𝓝 (leftSurvival ζ t ω)) := by
          simpa [hp.hZleft t] using hp.hζcad.tendsto_nhdsLT_leftLim t
        exact ⟨(leftSurvival ζ t ω)⁻¹, hleft_tend.inv₀ (ne_of_gt hZleft_pos)⟩
      · have ht_gt : τ ω < (t : WithTop ℝ≥0) := lt_of_not_ge htτ
        cases hτ : τ ω with
        | top =>
          rw [hτ] at ht_gt
          exact absurd ht_gt (not_lt_of_ge le_top)
        | coe r =>
          have hrt : r < t := WithTop.coe_lt_coe.mp (by simpa [hτ] using ht_gt)
          have hev : ∀ᶠ s in 𝓝[<] t,
              (survivalProcess ζ s ω)⁻¹ = (survivalProcess ζ t ω)⁻¹ := by
            filter_upwards [Ioo_mem_nhdsLT hrt] with s hs
            have hge_s : τ ω ≤ (s : WithTop ℝ≥0) := by
              rw [hτ]; exact WithTop.coe_le_coe.mpr (le_of_lt hs.1)
            have hge_t : τ ω ≤ (t : WithTop ℝ≥0) := by
              rw [hτ]; exact WithTop.coe_le_coe.mpr hrt.le
            rw [hp.hZeqTerm s hge_s, hp.hZeqTerm t hge_t]
          exact ⟨(survivalProcess ζ t ω)⁻¹,
            (tendsto_const_nhds (x := (survivalProcess ζ t ω)⁻¹)).congr'
              (hev.mono fun s hs => hs.symm)⟩

/-- The fundamental process is almost surely càdlàg. -/
private lemma fundamentalProcess_ae_isCadlag_M (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0) :
    ∀ᵐ ω ∂P, IsCadlag fun t : ℝ≥0 =>
      fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω := by
  filter_upwards [ae_path_data (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
    (V := V) h𝓕 hηc hζ hint hzero] with ω hp
  have hF_cad := fundamentalPath_isCadlag_markedIntegral_V_zeta (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) (ζ := ζ) (V := V) hp hζ hV
  have hY_cad := fundamentalPath_isCadlag_inv_survival (τ := τ) (χ := χ) (η := η) (ζ := ζ)
    (V := V) hp
  have hYF_cad : IsCadlag fun t : ℝ≥0 =>
      (survivalProcess ζ t ω)⁻¹ * markedIntegral V ζ t ω := hY_cad.mul hF_cad
  let g : ℝ≥0 → ℝ := fun t => if (t : WithTop ℝ≥0) < τ ω then (1 : ℝ) else 0
  have hg_cad : IsCadlag g := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · change Tendsto g (𝓝[>] t) (𝓝 (g t))
      by_cases ht : (t : WithTop ℝ≥0) < τ ω
      · cases hτ : τ ω with
        | top =>
          have hgt : g t = 1 := by
            simp only [g]
            rw [ite_eq_left ht]
          have hev : ∀ᶠ s in 𝓝[>] t, g s = 1 := by
            filter_upwards [self_mem_nhdsWithin] with s _
            simp only [g]
            rw [ite_eq_left (by rw [hτ]; exact WithTop.coe_lt_top s)]
          rw [hgt]
          exact (tendsto_const_nhds (x := (1 : ℝ))).congr'
            (hev.mono fun s hs => hs.symm)
        | coe r =>
          have htr : t < r := WithTop.coe_lt_coe.mp (by simpa [hτ] using ht)
          have hgt : g t = 1 := by
            simp only [g]
            rw [ite_eq_left ht]
          have hev : ∀ᶠ s in 𝓝[>] t, g s = 1 := by
            have hmem : ∀ᶠ s in 𝓝[>] t, s < (r : ℝ≥0) :=
              eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds htr)
            filter_upwards [hmem] with s hs
            have hslt : (s : WithTop ℝ≥0) < τ ω := by
              rw [hτ]; exact WithTop.coe_lt_coe.mpr hs
            simp only [g]
            rw [ite_eq_left hslt]
          rw [hgt]
          exact (tendsto_const_nhds (x := (1 : ℝ))).congr'
            (hev.mono fun s hs => hs.symm)
      · have htge : τ ω ≤ (t : WithTop ℝ≥0) := le_of_not_gt ht
        have hgt : g t = 0 := by
          simp only [g]
          rw [ite_eq_right ht]
        have hev : ∀ᶠ s in 𝓝[>] t, g s = 0 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hst : (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) :=
            WithTop.coe_lt_coe.mpr hs
          have hnot : ¬ (s : WithTop ℝ≥0) < τ ω :=
            not_lt_of_ge (le_trans htge hst.le)
          simp only [g]
          rw [ite_eq_right hnot]
        rw [hgt]
        exact (tendsto_const_nhds (x := (0 : ℝ))).congr'
          (hev.mono fun s hs => hs.symm)
    · by_cases htτ : (t : WithTop ℝ≥0) ≤ τ ω
      · have hev : ∀ᶠ s in 𝓝[<] t, g s = 1 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hst : (s : WithTop ℝ≥0) < τ ω :=
            lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs) htτ
          simp only [g]
          rw [ite_eq_left hst]
        exact ⟨1, (tendsto_const_nhds (x := (1 : ℝ))).congr'
          (hev.mono fun s hs => hs.symm)⟩
      · have ht_gt : τ ω < (t : WithTop ℝ≥0) := lt_of_not_ge htτ
        cases hτ : τ ω with
        | top =>
          rw [hτ] at ht_gt
          exact absurd ht_gt (not_lt_of_ge le_top)
        | coe r =>
          have hrt : r < t := WithTop.coe_lt_coe.mp (by simpa [hτ] using ht_gt)
          have hev : ∀ᶠ s in 𝓝[<] t, g s = 0 := by
            filter_upwards [Ioo_mem_nhdsLT hrt] with s hs
            have hsgt : (r : WithTop ℝ≥0) < (s : WithTop ℝ≥0) :=
              WithTop.coe_lt_coe.mpr hs.1
            have hnot : ¬ (s : WithTop ℝ≥0) < τ ω := by
              rw [hτ]; exact not_lt_of_ge hsgt.le
            simp only [g]
            rw [ite_eq_right hnot]
          exact ⟨0, (tendsto_const_nhds (x := (0 : ℝ))).congr'
            (hev.mono fun s hs => hs.symm)⟩
  have hfirst : IsCadlag fun t : ℝ≥0 => (1 : ℝ) - g t :=
    (IsCadlag.const : IsCadlag fun _ : ℝ≥0 => (1 : ℝ)).sub hg_cad
  have hA : IsCadlag fun t : ℝ≥0 => valueAtPair V τ χ ω * (1 - g t) :=
    hfirst.continuous_comp (continuous_const.mul continuous_id)
  have hB : IsCadlag fun t : ℝ≥0 =>
      g t * ((survivalProcess ζ t ω)⁻¹ * markedIntegral V ζ t ω) :=
    hg_cad.mul hYF_cad
  have hcad : IsCadlag fun t : ℝ≥0 => valueAtPair V τ χ ω * (1 - g t) -
      g t * ((survivalProcess ζ t ω)⁻¹ * markedIntegral V ζ t ω) := hA.sub hB
  have hfun : (fun t : ℝ≥0 => fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω) =
      fun t : ℝ≥0 => valueAtPair V τ χ ω * (1 - g t) -
        g t * ((survivalProcess ζ t ω)⁻¹ * markedIntegral V ζ t ω) := by
    funext t
    rw [fundamentalPath_fundamentalProcess_eq hp hζ hV t]
    by_cases h : (t : WithTop ℝ≥0) < τ ω
    · have hnot : ¬ τ ω ≤ (t : WithTop ℝ≥0) := not_le_of_gt h
      have hmem : ω ∈ {ω' | (t : WithTop ℝ≥0) < τ ω'} := h
      rw [Set.indicator_of_notMem (show ω ∉ {ω' | τ ω' ≤ (t : WithTop ℝ≥0)} from hnot) _,
        Set.indicator_of_mem hmem _]
      have hgt : g t = 1 := by
        simp only [g]
        rw [ite_eq_left h]
      rw [hgt]
      ring
    · have hge : τ ω ≤ (t : WithTop ℝ≥0) := le_of_not_gt h
      have hnot : ¬ (t : WithTop ℝ≥0) < τ ω := h
      rw [Set.indicator_of_mem (show ω ∈ {ω' | τ ω' ≤ (t : WithTop ℝ≥0)} from hge) _,
        Set.indicator_of_notMem (show ω ∉ {ω' | (t : WithTop ℝ≥0) < τ ω'} from hnot) _]
      have hgt : g t = 0 := by
        simp only [g]
        rw [ite_eq_right h]
      rw [hgt]
      ring
  rwa [hfun]

/-- Monotone convergence for `eLpNorm` along a monotone sequence of `ℝ≥0∞`-valued functions. -/
private lemma eLpNorm_iSup_nat_le_of_monotone {G : ℕ → Ω → ℝ≥0∞} (hG : ∀ n, Measurable (G n))
    (hmono : Monotone G) {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞}
    (hC : ∀ n, eLpNorm (G n) (ENNReal.ofReal p) P ≤ C) :
    eLpNorm (fun ω ↦ ⨆ n, G n ω) (ENNReal.ofReal p) P ≤ C := by
  let G_inf : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n, G n ω
  have hG_inf_meas : Measurable G_inf := Measurable.iSup hG
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have heLp_n (n : ℕ) : eLpNorm (G n) (ENNReal.ofReal p) P =
      (∫⁻ ω, G n ω ^ p ∂P) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop (hG n).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
    simp only [enorm_eq_self]
  have heLp_inf : eLpNorm G_inf (ENNReal.ofReal p) P =
      (∫⁻ ω, G_inf ω ^ p ∂P) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hG_inf_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
    simp only [enorm_eq_self]
  have hAn_le : ∀ n, ∫⁻ ω, G n ω ^ p ∂P ≤ C ^ p := by
    intro n
    have h := hC n
    rw [heLp_n n] at h
    have hpow := ENNReal.rpow_le_rpow h hp.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hpow_sup : ∀ ω, G_inf ω ^ p = ⨆ n, G n ω ^ p := by
    intro ω
    apply le_antisymm
    · have hG_le : G_inf ω ≤ (⨆ n, G n ω ^ p) ^ p⁻¹ := by
        refine iSup_le fun n ↦ ?_
        rw [ENNReal.le_rpow_inv_iff hp]
        exact le_iSup (fun n ↦ G n ω ^ p) n
      calc G_inf ω ^ p ≤ ((⨆ n, G n ω ^ p) ^ p⁻¹) ^ p :=
            ENNReal.rpow_le_rpow hG_le hp.le
        _ = ⨆ n, G n ω ^ p := by
            rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
    · refine iSup_le fun n ↦ ?_
      exact ENNReal.rpow_le_rpow (le_iSup (fun n ↦ G n ω) n) hp.le
  have hInt_eq : ∫⁻ ω, G_inf ω ^ p ∂P = ⨆ n, ∫⁻ ω, G n ω ^ p ∂P := by
    calc
      ∫⁻ ω, G_inf ω ^ p ∂P = ∫⁻ ω, ⨆ n, G n ω ^ p ∂P :=
        lintegral_congr fun ω ↦ hpow_sup ω
      _ = ⨆ n, ∫⁻ ω, G n ω ^ p ∂P := by
        refine lintegral_iSup ?_ ?_
        · intro n
          fun_prop
        · intro m n hmn ω
          exact ENNReal.rpow_le_rpow (hmono hmn ω) hp.le
  have hInt_le : ∫⁻ ω, G_inf ω ^ p ∂P ≤ C ^ p := by
    rw [hInt_eq]
    exact iSup_le hAn_le
  rw [heLp_inf]
  calc (∫⁻ ω, G_inf ω ^ p ∂P) ^ (1 / p) ≤ (C ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hInt_le (one_div_nonneg.mpr hp.le)
    _ = C := by
        rw [← ENNReal.rpow_mul]
        have hpq : p * (1 / p) = 1 := by field_simp
        rw [hpq, ENNReal.rpow_one]

/-- Doob's `L^p` maximal inequality for the fundamental process, via countable rational times. -/
private lemma fundamentalProcess_eLpNorm_iSup_M_le (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1) :
    eLpNorm (fun ω ↦ ⨆ t : ℝ≥0, ‖fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω‖ₑ)
        (ENNReal.ofReal p) P ≤
      ENNReal.ofReal q * eLpNorm (fundamentalTerminalValue τ χ ζ V) (ENNReal.ofReal p) P := by
  classical
  let M : ℝ≥0 → Ω → ℝ := fun t ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) t
  let M_inf : Ω → ℝ := fundamentalTerminalValue τ χ ζ V
  have hM := fundamentalProcess_martingale_M (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η)
    (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU
  have hMcond := fundamentalProcess_condExp_Minfty (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η)
    (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero hU
  let 𝓕ℚ : Filtration ℚ≥0 m :=
    { seq := fun r ↦ 𝓕 (r : ℝ≥0)
      mono' := fun a b hab ↦ 𝓕.mono (by exact_mod_cast hab)
      le' := fun r ↦ 𝓕.le (r : ℝ≥0) }
  let Mℚ : ℚ≥0 → Ω → ℝ := fun r ↦ M (r : ℝ≥0)
  have hMℚ : Martingale Mℚ 𝓕ℚ P := by
    refine ⟨fun r ↦ hM.stronglyAdapted (r : ℝ≥0), fun r s hrs ↦ ?_⟩
    exact hM.condExp_ae_eq (by exact_mod_cast hrs)
  let G : ℚ≥0 → Ω → ℝ≥0∞ := fun r ω =>
    ⨆ s : ℚ≥0, ⨆ (_ : s ≤ r), ‖Mℚ s ω‖ₑ
  let Gnat : ℕ → Ω → ℝ≥0∞ := fun n ↦ G (n : ℚ≥0)
  let G_all : Ω → ℝ≥0∞ := fun ω ↦ ⨆ s : ℚ≥0, ‖Mℚ s ω‖ₑ
  let C : ℝ≥0∞ := ENNReal.ofReal q * eLpNorm M_inf (ENNReal.ofReal p) P
  have hM_meas (t : ℝ≥0) : Measurable (M t) :=
    (hM.stronglyMeasurable t).measurable.mono (𝓕.le t) le_rfl
  have hGnat_meas : ∀ n : ℕ, Measurable (Gnat n) := by
    intro n
    change Measurable fun ω ↦ ⨆ s : ℚ≥0, ⨆ (_ : s ≤ (n : ℚ≥0)), ‖Mℚ s ω‖ₑ
    refine Measurable.iSup fun s ↦ ?_
    exact Measurable.iSup_Prop _ ((hM_meas (s : ℝ≥0)).enorm)
  have hG_mono (r s : ℚ≥0) (hrs : r ≤ s) : G r ≤ G s := by
    intro ω
    refine iSup_le fun t ↦ iSup_le fun htr ↦ ?_
    exact le_iSup_of_le t (le_iSup_of_le (le_trans htr hrs) le_rfl)
  have hGnat_mono : Monotone Gnat := fun m n hmn ↦
    hG_mono (m : ℚ≥0) (n : ℚ≥0) (by exact_mod_cast hmn)
  have hp_enn : 1 ≤ ENNReal.ofReal p := by
    have h1 : (1 : ℝ) ≤ p := le_of_lt hp
    simpa using ENNReal.ofReal_le_ofReal h1
  have hC_nat : ∀ n : ℕ, eLpNorm (Gnat n) (ENNReal.ofReal p) P ≤ C := by
    intro n
    have hcmp := Kallenberg.eLpNorm_iSup_enorm_le (M := Mℚ) (𝓕 := 𝓕ℚ) hMℚ hp hq hpq (n : ℚ≥0)
    have hcond := hMcond (n : ℝ≥0)
    have hM_le : eLpNorm (Mℚ (n : ℚ≥0)) (ENNReal.ofReal p) P ≤
        eLpNorm M_inf (ENNReal.ofReal p) P := by
      calc eLpNorm (Mℚ (n : ℚ≥0)) (ENNReal.ofReal p) P
          = eLpNorm (P[M_inf | 𝓕 (n : ℝ≥0)]) (ENNReal.ofReal p) P :=
              eLpNorm_congr_ae hcond
        _ ≤ eLpNorm M_inf (ENNReal.ofReal p) P :=
              eLpNorm_condExp_le_eLpNorm (m := 𝓕 (n : ℝ≥0)) (μ := P) M_inf hp_enn
    calc eLpNorm (Gnat n) (ENNReal.ofReal p) P
        ≤ ENNReal.ofReal q * eLpNorm (Mℚ (n : ℚ≥0)) (ENNReal.ofReal p) P := hcmp
      _ ≤ ENNReal.ofReal q * eLpNorm M_inf (ENNReal.ofReal p) P := by gcongr
  have hInf_le : eLpNorm G_all (ENNReal.ofReal p) P ≤ C := by
    have h := eLpNorm_iSup_nat_le_of_monotone (P := P) (G := Gnat) hGnat_meas hGnat_mono
      (p := p) (by linarith) (C := C) hC_nat
    have hEq : G_all = fun ω ↦ ⨆ n : ℕ, Gnat n ω := by
      funext ω
      apply le_antisymm
      · refine iSup_le fun s ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_ge s
        have hs : ‖Mℚ s ω‖ₑ ≤ Gnat n ω := by
          change ‖Mℚ s ω‖ₑ ≤ ⨆ t : ℚ≥0, ⨆ (_ : t ≤ (n : ℚ≥0)), ‖Mℚ t ω‖ₑ
          exact le_iSup_of_le s (le_iSup_of_le hn le_rfl)
        exact hs.trans (le_iSup (fun n : ℕ ↦ Gnat n ω) n)
      · refine iSup_le fun n ↦ ?_
        refine iSup_le fun s ↦ iSup_le fun _ ↦ ?_
        exact le_iSup (fun t : ℚ≥0 ↦ ‖Mℚ t ω‖ₑ) s
    rw [hEq]
    exact h
  have hcad_ae := fundamentalProcess_ae_isCadlag_M (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η)
    (ζ := ζ) (V := V) h𝓕 hηc hζ hV hint hzero
  have hS_eq : (fun ω ↦ ⨆ t : ℝ≥0, ‖M t ω‖ₑ) =ᵐ[P] G_all := by
    filter_upwards [hcad_ae] with ω hcadω
    apply le_antisymm
    · refine iSup_le fun t ↦ ?_
      exact enorm_le_iSup_nnrat_of_isCadlag (f := fun t ↦ M t ω) hcadω t
    · refine iSup_le fun r : ℚ≥0 ↦ ?_
      exact le_iSup (fun t : ℝ≥0 ↦ ‖M t ω‖ₑ) (r : ℝ≥0)
  calc eLpNorm (fun ω ↦ ⨆ t : ℝ≥0, ‖M t ω‖ₑ) (ENNReal.ofReal p) P
      = eLpNorm G_all (ENNReal.ofReal p) P := eLpNorm_congr_ae hS_eq
    _ ≤ C := hInf_le

/-- [kallenberg2021], Proposition 10.25 (ii), for `τ` in `(0, ∞]`. -/
theorem martingale_fundamentalProcess (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hV : IsPredictableOnMarks 𝓕 V) (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    (Integrable (fundamentalTerminalValue τ χ ζ V) P ∧ ∫ ω, fundamentalTerminalValue τ χ ζ V ω ∂P = 0) ∧
      Martingale (fundamentalProcess τ χ η (discountedIntegrand V ζ)) 𝓕 P ∧
        UniformIntegrable (fundamentalProcess τ χ η (discountedIntegrand V ζ)) 1 P ∧
          (∀ᵐ ω ∂P, IsCadlag fun t ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω) ∧
            ∀ p q : ℝ, 1 < p → 1 < q → p⁻¹ + q⁻¹ = 1 →
              eLpNorm (fun ω ↦ ⨆ t, ‖fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω‖ₑ) (ENNReal.ofReal p) P ≤
                ENNReal.ofReal q * eLpNorm (fundamentalTerminalValue τ χ ζ V) (ENNReal.ofReal p) P := by
  refine ⟨⟨fundamentalProcess_integrable_Minfty (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
      (V := V) h𝓕 hη hζ hV hint hzero hU,
    fundamentalProcess_integral_Minfty_eq_zero (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
      (V := V) h𝓕 hη hζ hV hint hzero hU⟩,
    fundamentalProcess_martingale_M (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
      (V := V) h𝓕 hη hζ hV hint hzero hU,
    fundamentalProcess_uniformIntegrable_M (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
      (V := V) h𝓕 hη hζ hV hint hzero hU,
    fundamentalProcess_ae_isCadlag_M (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
      (V := V) h𝓕 hη hζ hV hint hzero,
    fun p q hp hq hpq ↦ fundamentalProcess_eLpNorm_iSup_M_le (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
      (η := η) (ζ := ζ) (V := V) h𝓕 hη hζ hV hint hzero hU hp hq hpq⟩

/-- [kallenberg2021], Proposition 10.25 (ii), for `τ < ∞` almost surely. -/
theorem martingale_fundamentalProcess_of_lt_top (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) (hζ : IsDiscountedCompensator 𝓕 P τ η ζ)
    (hfin : ∀ᵐ ω ∂P, τ ω < ⊤) (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hzero : ∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0)
    (hU : Integrable (valueAtPair (discountedIntegrand V ζ) τ χ) P) :
    (Integrable (valueAtPair V τ χ) P ∧ ∫ ω, valueAtPair V τ χ ω ∂P = 0) ∧
      Martingale (fundamentalProcess τ χ η (discountedIntegrand V ζ)) 𝓕 P ∧
        UniformIntegrable (fundamentalProcess τ χ η (discountedIntegrand V ζ)) 1 P ∧
          (∀ᵐ ω ∂P, IsCadlag fun t ↦ fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω) ∧
            ∀ p q : ℝ, 1 < p → 1 < q → p⁻¹ + q⁻¹ = 1 →
              eLpNorm (fun ω ↦ ⨆ t, ‖fundamentalProcess τ χ η (discountedIntegrand V ζ) t ω‖ₑ) (ENNReal.ofReal p) P ≤
                ENNReal.ofReal q * eLpNorm (valueAtPair V τ χ) (ENNReal.ofReal p) P := by
  have hU' : Integrable ({ω | τ ω < ⊤}.indicator
      (valueAtPair (discountedIntegrand V ζ) τ χ)) P := by
    refine hU.congr ?_
    filter_upwards [hfin] with ω hlt
    exact (Set.indicator_of_mem (show ω ∈ {ω | τ ω < ⊤} from hlt) _).symm
  obtain ⟨⟨hTint, hTmean⟩, hMart, hUI, hCad, hLp⟩ :=
    martingale_fundamentalProcess (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ) (η := η) (ζ := ζ)
      (V := V) h𝓕 hη hζ hV hint hzero hU'
  have hTerm_eq_ae : fundamentalTerminalValue τ χ ζ V =ᵐ[P] valueAtPair V τ χ := by
    filter_upwards [hfin] with ω hlt
    unfold fundamentalTerminalValue
    rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω < ⊤} from hlt) _,
      Set.indicator_of_notMem (show ω ∉ {ω | τ ω = ⊤} from ne_of_lt hlt) _]
    simp
  refine ⟨⟨hTint.congr hTerm_eq_ae, ?_⟩, hMart, hUI, hCad, fun p q hp hq hpq ↦ ?_⟩
  · rw [← integral_congr_ae hTerm_eq_ae, hTmean]
  · have h := hLp p q hp hq hpq
    rwa [eLpNorm_congr_ae hTerm_eq_ae] at h

end C10FundMain

end Kallenberg.Internal.Discounted
