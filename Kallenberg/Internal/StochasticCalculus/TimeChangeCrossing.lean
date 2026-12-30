/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Zero
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.TimeChangedFiltration
public import Kallenberg.Internal.StochasticCalculus.TimeChangeDecomposition
public import Kallenberg.Internal.StochasticCalculus.ExponentialSmoothing
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralConvergence
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.StepProcessChecks
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralExistence

/-! # Change of variables for path measures and the time-change crossing process

Change of variables for path measures and the crossing process describing when a finite time
change passes a given level.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0

namespace Kallenberg.Internal.StochasticCalculus

/-! ### Change of variables for path measures -/

/-- A continuous path gives zero mass to singletons for its Lebesgue–Stieltjes path measure. -/
lemma pathMeasure_singleton_zero_of_continuous {x : ℝ≥0 → ℝ} (hx : Continuous x) (t : ℝ≥0) :
    pathMeasure x {t} = 0 := by
  by_cases hmono : Monotone x
  · rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hmono hx.isRightContinuous).2.1 t]
    have hcw : ContinuousWithinAt x (Set.Iic t) t := hx.continuousWithinAt
    have hlim : Function.leftLim x t = x t := hcw.leftLim_eq
    simp [pathJump, hlim]
  · simp [pathMeasure, hmono]

/-- A continuous path gives zero mass to every finite set for its path measure. -/
private lemma pathMeasure_finite_zero_of_continuous {x : ℝ≥0 → ℝ} (hx : Continuous x)
    (F : Finset ℝ≥0) : pathMeasure x (F : Set ℝ≥0) = 0 := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcoe : ((insert a s : Finset ℝ≥0) : Set ℝ≥0) = {a} ∪ (s : Set ℝ≥0) := by simp
    rw [hcoe]
    exact measure_union_null (pathMeasure_singleton_zero_of_continuous hx a) ih

/-- A continuous function composed with a monotone right-continuous time change is continuous when
the function is flat on the intervals `[0, τ_0]` and `[τ_{s-}, τ_s]` of the time change. -/
lemma continuous_comp_of_flat {τ : ℝ≥0 → ℝ≥0} {x : ℝ≥0 → ℝ}
    (hτmono : Monotone τ) (hτrc : IsRightContinuous τ) (hxcont : Continuous x)
    (hxflat : ∀ s u, (∀ r < s, τ r ≤ u) → u ≤ τ s → x u = x (τ s)) :
    Continuous fun r ↦ x (τ r) := by
  have hrc : IsRightContinuous fun r ↦ x (τ r) := hτrc.continuous_comp hxcont
  refine continuous_iff_continuousAt.2 fun s ↦ ?_
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, hrc s⟩
  by_cases hs : s = 0
  · subst s
    rw [ContinuousWithinAt, show Set.Iio (0 : ℝ≥0) = ∅ by ext; simp, nhdsWithin_empty]
    exact tendsto_bot
  · have hpos : 0 < s := pos_iff_ne_zero.mpr hs
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
    have hbdd : BddAbove (τ '' Set.Iio s) :=
      ⟨τ s, by rintro _ ⟨r, hr, rfl⟩; exact hτmono hr.le⟩
    let a : ℝ≥0 := sSup (τ '' Set.Iio s)
    have hne_img : (τ '' Set.Iio s).Nonempty := ⟨τ 0, ⟨0, hpos, rfl⟩⟩
    have hlim : Tendsto τ (𝓝[<] s) (𝓝 a) := hτmono.tendsto_nhdsLT s
    have ha_le : a ≤ τ s := csSup_le hne_img (by rintro _ ⟨r, hr, rfl⟩; exact hτmono hr.le)
    have hleft : ∀ r < s, τ r ≤ a := fun r hr ↦ le_csSup hbdd ⟨r, hr, rfl⟩
    have hflat_eq : x a = x (τ s) := hxflat s a hleft ha_le
    have hxlim : Tendsto (fun r ↦ x (τ r)) (𝓝[<] s) (𝓝 (x (τ s))) := by
      have h1 := (hxcont.tendsto a).comp hlim
      rwa [hflat_eq] at h1
    exact hxlim

set_option linter.style.haveILetI false in
/-- The measure `(pathMeasure (x ∘ τ)).restrict (0, s]` pushed forward by `τ` is
`(pathMeasure x).restrict (0, τ s]`, for a continuous nondecreasing path `x` that is flat on the
intervals of `τ`. -/
private lemma map_restrict_pathMeasure_comp_timeChange {τ : ℝ≥0 → ℝ≥0} {x : ℝ≥0 → ℝ}
    (hτmono : Monotone τ) (hτrc : IsRightContinuous τ)
    (hxcont : Continuous x) (hxmono : Monotone x)
    (hxflat : ∀ s u, (∀ r < s, τ r ≤ u) → u ≤ τ s → x u = x (τ s)) (s : ℝ≥0) :
    Measure.map τ ((pathMeasure (fun r ↦ x (τ r))).restrict (Set.Ioc 0 s)) =
      (pathMeasure x).restrict (Set.Ioc 0 (τ s)) := by
  let g : ℝ≥0 → ℝ := fun r ↦ x (τ r)
  have hgmono : Monotone g := hxmono.comp hτmono
  have hgrc : IsRightContinuous g := hτrc.continuous_comp hxcont
  have hgcont : Continuous g := continuous_comp_of_flat hτmono hτrc hxcont hxflat
  have hg_spec := Kallenberg.Internal.Compensator.pathMeasure_spec hgmono hgrc
  have hx_spec := Kallenberg.Internal.Compensator.pathMeasure_spec hxmono hxcont.isRightContinuous
  have hx0 : x 0 = x (τ 0) :=
    hxflat 0 0 (by intro r hr; exact absurd hr (not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ r))) zero_le
  have hτmeas : Measurable τ := hτmono.measurable
  haveI : IsFiniteMeasure (Measure.map τ ((pathMeasure g).restrict (Set.Ioc 0 s))) := by
    constructor
    rw [Measure.map_apply hτmeas MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ,
      hg_spec.1 0 s]
    exact ENNReal.ofReal_lt_top
  refine Measure.ext_of_Iic _ _ fun u ↦ ?_
  rw [Measure.map_apply hτmeas measurableSet_Iic, Measure.restrict_apply (measurableSet_Iic.preimage hτmeas),
    Measure.restrict_apply measurableSet_Iic, Set.inter_comm (τ ⁻¹' _), Set.inter_comm (Set.Iic u)]
  by_cases hge : τ s ≤ u
  · have hL : Set.Ioc 0 s ∩ τ ⁻¹' Set.Iic u = Set.Ioc 0 s := by
      refine Set.inter_eq_left.mpr ?_
      intro r hr
      exact Set.mem_Iic.mpr ((hτmono hr.2).trans hge)
    have hR : Set.Ioc 0 (τ s) ∩ Set.Iic u = Set.Ioc 0 (τ s) := by
      refine Set.inter_eq_left.mpr ?_
      exact Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hge)
    rw [hL, hR, hg_spec.1 0 s, hx_spec.1 0 (τ s)]
    congr 1
    dsimp only [g]
    rw [hx0]
  · by_cases hu0 : u < τ 0
    · have hτ0s : τ 0 ≤ τ s := hτmono zero_le
      have hL : Set.Ioc 0 s ∩ τ ⁻¹' Set.Iic u = ∅ := by
        ext r
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨hr0, -⟩, hru⟩
        exact not_lt_of_ge ((hτmono hr0.le).trans hru) hu0
      have hR : Set.Ioc 0 (τ s) ∩ Set.Iic u = Set.Ioc 0 u := by
        ext r
        constructor
        · rintro ⟨⟨hr0, -⟩, hru⟩
          exact ⟨hr0, hru⟩
        · rintro ⟨hr0, hru⟩
          exact ⟨⟨hr0, hru.trans (hu0.le.trans hτ0s)⟩, hru⟩
      have hx_u : x u = x 0 := (hxflat 0 u (by intro r hr; exact absurd hr (not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ r))) hu0.le).trans hx0.symm
      rw [hL, hR, measure_empty, hx_spec.1 0 u]
      simp [hx_u]
    · push Not at hu0
      have hlt : u < τ s := lt_of_not_ge hge
      let S : Set ℝ≥0 := {r | u < τ r}
      let r₀ : ℝ≥0 := sInf S
      have hSne : S.Nonempty := ⟨s, hlt⟩
      have hBdd : BddBelow S := ⟨0, fun r _ ↦ zero_le⟩
      have hr₀_le_s : r₀ ≤ s := csInf_le hBdd (show s ∈ S from hlt)
      have hbelow : ∀ r < r₀, τ r ≤ u := by
        intro r hr
        by_contra hnot
        push Not at hnot
        exact not_lt_of_ge (csInf_le hBdd (show r ∈ S from hnot)) hr
      have hge_r₀ : u ≤ τ r₀ := by
        by_contra hnot
        push Not at hnot
        have hev : ∀ᶠ r : ℝ≥0 in 𝓝[>] r₀, τ r < u :=
          (hτrc r₀).eventually (Iio_mem_nhds hnot)
        rw [eventually_nhdsWithin_iff] at hev
        obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp hev
        let δ : ℝ≥0 := Real.toNNReal (ε / 2)
        have hδpos : 0 < δ := Real.toNNReal_pos.mpr (by linarith)
        have hδ_eq : (δ : ℝ) = ε / 2 := Real.coe_toNNReal (ε / 2) (by linarith)
        have hlb : ∀ r ∈ S, r₀ + δ ≤ r := by
          intro r hr
          by_contra hcon
          have hr_lt : r < r₀ + δ := lt_of_not_ge hcon
          have hr_gt : r₀ < r := by
            by_contra hle2
            exact not_lt_of_ge (hτmono (le_of_not_gt hle2)) (hnot.trans hr)
          have hdist : dist r r₀ < ε := by
            rw [NNReal.dist_eq]
            have hnonneg : 0 ≤ (r : ℝ) - (r₀ : ℝ) := by
              have h2 : (r₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_gt.le
              linarith
            have hltR : (r : ℝ) - (r₀ : ℝ) < ε := by
              have h1 : (r : ℝ) < (r₀ : ℝ) + (δ : ℝ) := by exact_mod_cast hr_lt
              have h2 : (r₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_gt.le
              rw [hδ_eq] at h1
              linarith
            rw [abs_of_nonneg hnonneg]
            exact hltR
          have hτr : τ r < u := hε hdist hr_gt
          exact not_lt_of_ge hr.le hτr
        have hle : r₀ + δ ≤ r₀ := by
          change r₀ + δ ≤ sInf S
          exact le_csInf hSne hlb
        exact not_lt_of_ge hle (lt_add_of_pos_right r₀ hδpos)
      have hxr₀ : x u = x (τ r₀) := hxflat r₀ u hbelow hge_r₀
      have hLsub : Set.Ioc 0 s ∩ τ ⁻¹' Set.Iic u ⊆ Set.Ioc 0 r₀ := by
        intro r hr
        refine ⟨hr.1.1, ?_⟩
        by_contra hgt
        push Not at hgt
        obtain ⟨q, hqS, hqr⟩ := exists_lt_of_csInf_lt hSne hgt
        have hrS : u < τ r := hqS.trans_le (hτmono hqr.le)
        exact not_lt_of_ge hr.2 hrS
      have hLsup : Set.Ioo 0 r₀ ⊆ Set.Ioc 0 s ∩ τ ⁻¹' Set.Iic u := by
        intro r hr
        refine ⟨⟨hr.1, hr.2.le.trans hr₀_le_s⟩, ?_⟩
        exact hbelow r hr.2
      have hIoo_eq : (pathMeasure g) (Set.Ioo 0 r₀) = (pathMeasure g) (Set.Ioc 0 r₀) := by
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r₀) with h0 | hpos
        · rw [← h0]
          simp only [Set.Ioo_self, Set.Ioc_self, measure_empty]
        · have hunion : Set.Ioc 0 r₀ = Set.Ioo 0 r₀ ∪ {r₀} := by
            ext r
            simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
            constructor
            · rintro ⟨h0r, hle⟩
              rcases eq_or_lt_of_le hle with rfl | hlt2
              · exact Or.inr rfl
              · exact Or.inl ⟨h0r, hlt2⟩
            · rintro (⟨h0r, hlt2⟩ | rfl)
              · exact ⟨h0r, hlt2.le⟩
              · exact ⟨hpos, le_rfl⟩
          have hdisj : Disjoint (Set.Ioo 0 r₀) ({r₀} : Set ℝ≥0) := by
            refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
            rw [Set.mem_singleton_iff] at hx'
            rw [hx'] at hx
            exact lt_irrefl r₀ hx.2
          rw [hunion, measure_union hdisj (measurableSet_singleton r₀),
            pathMeasure_singleton_zero_of_continuous hgcont r₀, add_zero]
      have hL_eq : (pathMeasure g) (Set.Ioc 0 s ∩ τ ⁻¹' Set.Iic u) =
          (pathMeasure g) (Set.Ioc 0 r₀) := by
        apply le_antisymm
        · exact measure_mono hLsub
        · rw [← hIoo_eq]
          exact measure_mono hLsup
      have hR : Set.Ioc 0 (τ s) ∩ Set.Iic u = Set.Ioc 0 u := by
        ext r
        constructor
        · rintro ⟨⟨hr0, -⟩, hru⟩
          exact ⟨hr0, hru⟩
        · rintro ⟨hr0, hru⟩
          exact ⟨⟨hr0, hru.trans hlt.le⟩, hru⟩
      rw [hL_eq, hR, hg_spec.1 0 r₀, hx_spec.1 0 u]
      congr 1
      dsimp only [g]
      rw [hxr₀, hx0]

/-- [kallenberg2021], proof of Theorem 18.24 (ii): for a continuous nondecreasing path `x` that is
constant on `[0, τ_0]` and on every `[τ_{s-}, τ_s]`, the change of variables
`∫_{(0, s]} f (τ r) d(x ∘ τ)_r = ∫_{(0, τ_s]} f dx` holds for every measurable `f ≥ 0`. -/
theorem lintegral_comp_timeChange {τ : ℝ≥0 → ℝ≥0} {x : ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ≥0∞}
    (hτmono : Monotone τ) (hτrc : IsRightContinuous τ)
    (hxcont : Continuous x) (hxmono : Monotone x)
    (hxflat : ∀ s u, (∀ r < s, τ r ≤ u) → u ≤ τ s → x u = x (τ s))
    (hf : Measurable f) (s : ℝ≥0) :
    ∫⁻ r in Set.Ioc 0 s, f (τ r) ∂pathMeasure (fun r ↦ x (τ r)) =
      ∫⁻ u in Set.Ioc 0 (τ s), f u ∂pathMeasure x := by
  have hmap := map_restrict_pathMeasure_comp_timeChange hτmono hτrc hxcont hxmono hxflat s
  have hmeasτ : Measurable τ := hτmono.measurable
  calc
    ∫⁻ r in Set.Ioc 0 s, f (τ r) ∂pathMeasure (fun r ↦ x (τ r))
        = ∫⁻ u, f u ∂Measure.map τ ((pathMeasure (fun r ↦ x (τ r))).restrict (Set.Ioc 0 s)) := by
          rw [lintegral_map hf hmeasτ]
    _ = ∫⁻ u, f u ∂((pathMeasure x).restrict (Set.Ioc 0 (τ s))) := by rw [hmap]
    _ = ∫⁻ u in Set.Ioc 0 (τ s), f u ∂pathMeasure x := rfl

/-! ### The strict inverse of a time change -/

section TimeChangeCrossing

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {τ : ℝ≥0 → Ω → ℝ≥0}

/-- The first time `τ` strictly exceeds `a`, `inf {s | a < τ s}`, with value `⊤` if `τ` never
exceeds `a`. -/
noncomputable def timeChangeCrossing (τ : ℝ≥0 → Ω → ℝ≥0) (a : WithTop ℝ≥0) :
    Ω → WithTop ℝ≥0 :=
  debut {p : ℝ≥0 × Ω | a < (τ p.1 p.2 : WithTop ℝ≥0)}

/-- The crossing time of the top level `⊤` is `⊤`. -/
lemma timeChangeCrossing_top (τ : ℝ≥0 → Ω → ℝ≥0) (ω : Ω) :
    timeChangeCrossing τ ⊤ ω = ⊤ := by
  change sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) ''
    {t | (⊤ : WithTop ℝ≥0) < (τ t ω : WithTop ℝ≥0)}) = ⊤
  have h : {t : ℝ≥0 | (⊤ : WithTop ℝ≥0) < (τ t ω : WithTop ℝ≥0)} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_top_lt
  rw [h, Set.image_empty, sInf_empty]

private lemma timeChangeCrossing_lt_iff_exists {τ : ℝ≥0 → Ω → ℝ≥0} (a : WithTop ℝ≥0)
    (s : ℝ≥0) (ω : Ω) :
    timeChangeCrossing τ a ω < (s : WithTop ℝ≥0) ↔
      ∃ r : ℝ≥0, r < s ∧ a < (τ r ω : WithTop ℝ≥0) := by
  change sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) ''
    {t | a < (τ t ω : WithTop ℝ≥0)}) < (s : WithTop ℝ≥0) ↔ _
  constructor
  · intro hlt
    by_contra h
    push Not at h
    have hbound : ∀ x ∈ (fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) ''
        {t | a < (τ t ω : WithTop ℝ≥0)}, (s : WithTop ℝ≥0) ≤ x := by
      rintro _ ⟨r, hr, rfl⟩
      by_contra hlt'
      have hrs : r < s := WithTop.coe_lt_coe.1 (not_le.mp hlt')
      exact not_lt_of_ge (h r hrs) hr
    exact not_lt_of_ge (le_sInf hbound) hlt
  · rintro ⟨r, hrlt, hrS⟩
    exact lt_of_le_of_lt (sInf_le (Set.mem_image_of_mem _ hrS)) (WithTop.coe_lt_coe.2 hrlt)

/-- Before the crossing time `σ_a`, the time change `τ` is at most `a`. -/
lemma le_of_lt_timeChangeCrossing {τ : ℝ≥0 → Ω → ℝ≥0} {a : WithTop ℝ≥0} {s : ℝ≥0} {ω : Ω}
    (h : s < timeChangeCrossing τ a ω) : (τ s ω : WithTop ℝ≥0) ≤ a := by
  by_contra hnot
  push Not at hnot
  have hle : timeChangeCrossing τ a ω ≤ (s : WithTop ℝ≥0) := by
    change sInf _ ≤ _
    exact sInf_le (Set.mem_image_of_mem _ hnot)
  exact not_lt_of_ge hle h

/-- At the crossing time `σ_a` (when finite), the time change `τ` is at least `a`. -/
lemma le_timeChange_at_crossing {τ : ℝ≥0 → Ω → ℝ≥0}
    (hτ : IsFiniteTimeChange 𝓕 τ) {a : WithTop ℝ≥0} {ω : Ω}
    (hne : timeChangeCrossing τ a ω ≠ ⊤) :
    a ≤ (τ ((timeChangeCrossing τ a ω).untopA) ω : WithTop ℝ≥0) := by
  by_cases ha : a = ⊤
  · subst ha
    rw [timeChangeCrossing_top] at hne
    exact absurd rfl hne
  · obtain ⟨a₀, rfl⟩ : ∃ a₀ : ℝ≥0, (a₀ : WithTop ℝ≥0) = a :=
      ⟨a.untopA, by rw [WithTop.untopA_eq_untop ha, WithTop.coe_untop]⟩
    let r : ℝ≥0 := (timeChangeCrossing τ (a₀ : WithTop ℝ≥0) ω).untopA
    have hrcoe : (r : WithTop ℝ≥0) = timeChangeCrossing τ (a₀ : WithTop ℝ≥0) ω := by
      dsimp only [r]
      rw [WithTop.untopA_eq_untop hne]
      exact WithTop.coe_untop _ hne
    have hgoal : a₀ ≤ τ r ω := by
      by_contra hnot
      push Not at hnot
      have hrc : ContinuousWithinAt (fun t : ℝ≥0 ↦ τ t ω) (Set.Ioi r) r := hτ.isRightContinuous ω r
      have hev : ∀ᶠ t : ℝ≥0 in 𝓝[>] r, τ t ω < a₀ :=
        hrc.eventually (Iio_mem_nhds hnot)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp hev
      let δ : ℝ≥0 := Real.toNNReal (ε / 2)
      have hδpos : 0 < δ := Real.toNNReal_pos.mpr (by linarith)
      have hδ_eq : (δ : ℝ) = ε / 2 := Real.coe_toNNReal (ε / 2) (by linarith)
      have hbound : ∀ q ∈ (fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) ''
          {t | (a₀ : WithTop ℝ≥0) < (τ t ω : WithTop ℝ≥0)}, (r + δ : WithTop ℝ≥0) ≤ q := by
        rintro _ ⟨q, hqS, rfl⟩
        have hqS' : a₀ < τ q ω := WithTop.coe_lt_coe.1 hqS
        have hq_gt : r < q := by
          by_contra hle2
          have hqr : q ≤ r := le_of_not_gt hle2
          exact not_lt_of_ge (hτ.mono ω hqr) (hnot.trans hqS')
        by_contra hcon
        have hq_lt : q < r + δ := WithTop.coe_lt_coe.1 (not_le.mp hcon)
        have hdist : dist q r < ε := by
          rw [NNReal.dist_eq]
          have hnonneg : 0 ≤ (q : ℝ) - (r : ℝ) := by
            have h2 : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_gt.le
            linarith
          have hltR : (q : ℝ) - (r : ℝ) < ε := by
            have h1 : (q : ℝ) < (r : ℝ) + (δ : ℝ) := by exact_mod_cast hq_lt
            have h2 : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_gt.le
            rw [hδ_eq] at h1
            linarith
          rw [abs_of_nonneg hnonneg]
          exact hltR
        have hτq : τ q ω < a₀ := hε hdist hq_gt
        exact not_lt_of_ge (le_of_lt hqS') hτq
      have hle : (r + δ : WithTop ℝ≥0) ≤ timeChangeCrossing τ (a₀ : WithTop ℝ≥0) ω := by
        change (r + δ : WithTop ℝ≥0) ≤ sInf _
        exact le_sInf hbound
      have hle' : r + δ ≤ r := by
        have h2 := hle
        rw [← hrcoe] at h2
        exact WithTop.coe_le_coe.1 h2
      exact not_lt_of_ge hle' (lt_add_of_pos_right r hδpos)
    exact WithTop.coe_le_coe.2 hgoal

/-- If the crossing time `σ_a` is at most `s`, then `a ≤ τ s`. -/
lemma timeChangeCrossing_le_imp_le {τ : ℝ≥0 → Ω → ℝ≥0}
    (hτ : IsFiniteTimeChange 𝓕 τ) {a : WithTop ℝ≥0} {s : ℝ≥0} {ω : Ω}
    (h : timeChangeCrossing τ a ω ≤ (s : WithTop ℝ≥0)) :
    a ≤ (τ s ω : WithTop ℝ≥0) := by
  have hne : timeChangeCrossing τ a ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top h
  let r : ℝ≥0 := (timeChangeCrossing τ a ω).untopA
  have hrcoe : (r : WithTop ℝ≥0) = timeChangeCrossing τ a ω := by
    dsimp only [r]
    rw [WithTop.untopA_eq_untop hne, WithTop.coe_untop]
  have hr_le_s : r ≤ s := WithTop.coe_le_coe.1 (hrcoe ▸ h)
  exact (le_timeChange_at_crossing hτ hne).trans (WithTop.coe_le_coe.2 (hτ.mono ω hr_le_s))

/-- Away from the crossing time `σ_a`, `τ s > a` iff `s > σ_a`. -/
lemma lt_timeChangeCrossing_iff_of_ne {τ : ℝ≥0 → Ω → ℝ≥0}
    (hmono : ∀ ω, Monotone fun r ↦ τ r ω) {a : WithTop ℝ≥0} {s : ℝ≥0} {ω : Ω}
    (hne : (s : WithTop ℝ≥0) ≠ timeChangeCrossing τ a ω) :
    a < (τ s ω : WithTop ℝ≥0) ↔ timeChangeCrossing τ a ω < (s : WithTop ℝ≥0) := by
  constructor
  · intro h
    have hle : timeChangeCrossing τ a ω ≤ (s : WithTop ℝ≥0) := by
      change sInf _ ≤ _
      exact sInf_le (Set.mem_image_of_mem _ h)
    exact lt_of_le_of_ne hle (Ne.symm hne)
  · intro h
    obtain ⟨r, hrlt, hrS⟩ := (timeChangeCrossing_lt_iff_exists (τ := τ) a s ω).1 h
    exact hrS.trans_le (WithTop.coe_le_coe.2 (hmono ω hrlt.le))

/-- Away from the crossing time `σ_a`, `τ s ≤ a` iff `s < σ_a`. -/
lemma le_timeChange_iff_lt_timeChangeCrossing_of_ne {τ : ℝ≥0 → Ω → ℝ≥0}
    (hmono : ∀ ω, Monotone fun r ↦ τ r ω) {a : WithTop ℝ≥0} {s : ℝ≥0} {ω : Ω}
    (hne : (s : WithTop ℝ≥0) ≠ timeChangeCrossing τ a ω) :
    (τ s ω : WithTop ℝ≥0) ≤ a ↔ s < timeChangeCrossing τ a ω := by
  have h := lt_timeChangeCrossing_iff_of_ne hmono hne
  constructor
  · intro hle
    by_contra hnot
    push Not at hnot
    have hlt : timeChangeCrossing τ a ω < (s : WithTop ℝ≥0) := lt_of_le_of_ne hnot (Ne.symm hne)
    exact not_lt_of_ge hle (h.2 hlt)
  · intro hlt
    by_contra hnot
    push Not at hnot
    exact not_lt_of_ge (le_of_lt hlt) (h.1 hnot)

/-- The crossing time is monotone in `a`. -/
lemma timeChangeCrossing_mono {τ : ℝ≥0 → Ω → ℝ≥0} {a b : WithTop ℝ≥0} (hab : a ≤ b)
    (ω : Ω) : timeChangeCrossing τ a ω ≤ timeChangeCrossing τ b ω := by
  change sInf _ ≤ sInf _
  refine le_sInf ?_
  rintro _ ⟨r, hr, rfl⟩
  exact sInf_le (Set.mem_image_of_mem _ (lt_of_le_of_lt hab hr))

/-- A finite time change is measurable at every time. -/
lemma measurable_timeChange {𝓕 : Filtration ℝ≥0 m} {τ : ℝ≥0 → Ω → ℝ≥0}
    (hτ : IsFiniteTimeChange 𝓕 τ) (s : ℝ≥0) : Measurable fun ω ↦ τ s ω := by
  refine measurable_of_Iic fun u ↦ ?_
  change MeasurableSet {ω : Ω | τ s ω ≤ u}
  simpa only [WithTop.coe_le_coe] using (𝓕.le u) _ (hτ.isStoppingTime s u)

set_option linter.style.haveILetI false in
/-- The crossing time of a constant level is an optional time for the time-changed filtration. -/
lemma isStoppingTime_timeChangeCrossing {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] {τ : ℝ≥0 → Ω → ℝ≥0} (hτ : IsFiniteTimeChange 𝓕 τ) (a : WithTop ℝ≥0) :
    IsStoppingTime hτ.filtration (timeChangeCrossing τ a) := by
  haveI h𝓖rc : hτ.filtration.IsRightContinuous :=
    (isRightContinuous_and_isCompleteFor_timeChange (P := 0) (𝓕 := 𝓕) hτ).1 ‹𝓕.IsRightContinuous›
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun s ↦ ?_
  have hset : {ω | timeChangeCrossing τ a ω < (s : WithTop ℝ≥0)} =
      ⋃ q : {q : ℚ // 0 ≤ q ∧ Real.toNNReal q < s},
        {ω | a < (τ (Real.toNNReal q) ω : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨r, hrlt, hrS⟩ := (timeChangeCrossing_lt_iff_exists (τ := τ) a s ω).1 hlt
      obtain ⟨q, hq0, hq_r, hq_s⟩ := (NNReal.lt_iff_exists_rat_btwn r s).1 hrlt
      exact ⟨⟨q, hq0, hq_s⟩, hrS.trans_le (WithTop.coe_le_coe.2 (hτ.mono ω hq_r.le))⟩
    · rintro ⟨⟨q, hq0, hq_s⟩, hq⟩
      exact (timeChangeCrossing_lt_iff_exists (τ := τ) a s ω).2
        ⟨Real.toNNReal q, hq_s, hq⟩
  rw [hset]
  refine MeasurableSet.iUnion fun q ↦ ?_
  have hqle : (Real.toNNReal q.1 : ℝ≥0) ≤ s := q.2.2.le
  have hmem : MeasurableSet[hτ.filtration (Real.toNNReal q.1)]
      {ω | a < (τ (Real.toNNReal q.1) ω : WithTop ℝ≥0)} := by
    by_cases ha : a = ⊤
    · subst ha
      have hempty : {ω | (⊤ : WithTop ℝ≥0) < (τ (Real.toNNReal q.1) ω : WithTop ℝ≥0)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact not_top_lt
      rw [hempty]
      exact @MeasurableSet.empty Ω (hτ.filtration (Real.toNNReal q.1))
    · obtain ⟨a₀, rfl⟩ : ∃ a₀ : ℝ≥0, (a₀ : WithTop ℝ≥0) = a :=
        ⟨a.untopA, by rw [WithTop.untopA_eq_untop ha, WithTop.coe_untop]⟩
      rw [mem_filtration_iff hτ]
      constructor
      · have hmeas1 : MeasurableSet {ω : Ω | a₀ < τ (Real.toNNReal q.1) ω} :=
          (measurable_timeChange hτ (Real.toNNReal q.1)) measurableSet_Ioi
        simpa only [WithTop.coe_lt_coe] using hmeas1
      · intro t
        have hconv : {ω | (a₀ : WithTop ℝ≥0) < (τ (Real.toNNReal q.1) ω : WithTop ℝ≥0)} ∩
            {ω | τ (Real.toNNReal q.1) ω ≤ t} =
            {ω | a₀ < τ (Real.toNNReal q.1) ω} ∩ {ω | τ (Real.toNNReal q.1) ω ≤ t} := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_lt_coe]
        rw [hconv]
        by_cases hct : a₀ < t
        · have hset_t : {ω | a₀ < τ (Real.toNNReal q.1) ω} ∩
              {ω | τ (Real.toNNReal q.1) ω ≤ t} =
              {ω | τ (Real.toNNReal q.1) ω ≤ t} \ {ω | τ (Real.toNNReal q.1) ω ≤ a₀} := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨hlt, hle⟩
              exact ⟨hle, fun hle' ↦ not_lt_of_ge hle' hlt⟩
            · rintro ⟨hle, hnot⟩
              exact ⟨lt_of_not_ge hnot, hle⟩
          rw [hset_t]
          have hle_t : MeasurableSet[𝓕 t] {ω : Ω | τ (Real.toNNReal q.1) ω ≤ t} := by
            simpa only [WithTop.coe_le_coe] using hτ.isStoppingTime (Real.toNNReal q.1) t
          have hle_a : MeasurableSet[𝓕 t] {ω : Ω | τ (Real.toNNReal q.1) ω ≤ a₀} := by
            have h := (𝓕.mono hct.le) _ (hτ.isStoppingTime (Real.toNNReal q.1) a₀)
            simpa only [WithTop.coe_le_coe] using h
          exact hle_t.diff hle_a
        · have hempty : {ω | a₀ < τ (Real.toNNReal q.1) ω} ∩
              {ω | τ (Real.toNNReal q.1) ω ≤ t} = ∅ := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
            rintro ⟨hlt, hle⟩
            exact not_lt_of_ge (le_of_not_gt hct) (hlt.trans_le hle)
          rw [hempty]
          exact @MeasurableSet.empty Ω (𝓕 t)
  exact (hτ.filtration.mono hqle _ hmem)

end TimeChangeCrossing

end Kallenberg.Internal.StochasticCalculus
