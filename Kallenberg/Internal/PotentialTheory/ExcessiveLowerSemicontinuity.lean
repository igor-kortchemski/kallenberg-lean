/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.PotentialZeroExtension
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.KilledDensitySymmetry
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! # Auxiliary results: Excessive functions are the lower semicontinuous ones

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.SuperharmonicFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- On an open set `D`, being excessive depends only on the values of the function in `D`. -/
theorem isExcessiveOn_congr_of_eqOn (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hfg : Set.EqOn f g D) :
    IsExcessiveOn Q f D ↔ IsExcessiveOn Q g D := by
  have hind : D.indicator f = D.indicator g := by
    funext x
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hfg hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hT : ∀ t x, x ∈ D →
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x =
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g x := by
    intro t x hx
    rw [killedTransitionENNReal_indicator_eq_of_mem hQ hD f hx t,
      killedTransitionENNReal_indicator_eq_of_mem hQ hD g hx t, hind]
  have hdom : D.domRestrict f = D.domRestrict g := by
    funext x
    exact hfg x.2
  constructor
  · intro hf
    refine ⟨?_, ?_, ?_⟩
    · rw [← hdom]
      exact hf.measurable
    · intro t x hx
      rw [← hT t x hx, ← hfg hx]
      exact hf.le t x hx
    · intro x hx
      have h_eq : (fun t : ℝ≥0 =>
          killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g x) =
          fun t : ℝ≥0 =>
          killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x := by
        funext t
        exact (hT t x hx).symm
      rw [h_eq, ← hfg hx]
      exact hf.tendsto x hx
  · intro hg
    refine ⟨?_, ?_, ?_⟩
    · rw [hdom]
      exact hg.measurable
    · intro t x hx
      rw [hT t x hx, hfg hx]
      exact hg.le t x hx
    · intro x hx
      have h_eq : (fun t : ℝ≥0 =>
          killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x) =
          fun t : ℝ≥0 =>
          killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g x := by
        funext t
        exact hT t x hx
      rw [h_eq, hfg hx]
      exact hg.tendsto x hx

/-- At time `0`, the killed transition operator acts as the identity on functions at points of
`D`. -/
private lemma killedTransitionENNReal_zero_of_mem (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) 0 f x = f x := by
  have : IsProbabilityMeasure (Q x) := (hQ x).iIndepFun.isProbabilityMeasure
  have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      ((0 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω} :=
    (measurable_domainExitTime (E := EuclideanSpace ℝ (Fin d)) hD) measurableSet_Ioi
  rw [killedTransitionENNReal]
  rw [← lintegral_indicator hS]
  have h_ae : ({ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      ((0 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω}.indicator fun ω => f (ω.1 0)) =ᵐ[Q x] fun _ => f x := by
    filter_upwards [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω hω0
    have hpos : ((0 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω :=
      domainExitTime_pos_of_mem hD (by rw [hω0]; exact hx)
    rw [Set.indicator_of_mem (show ω ∈ {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      ((0 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω} from hpos), hω0]
  rw [lintegral_congr_ae h_ae, lintegral_const, measure_univ, mul_one]

/-- For `t > 0` and a measurable function `g ≥ 0`, the integral
`x ↦ ∫ p_t^D(x, y) g(y) dy` is lower semicontinuous on `D`. -/
private lemma lowerSemicontinuousOn_integral_killedDensity (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {t : ℝ≥0} (ht : 0 < t) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    LowerSemicontinuousOn
      (fun x => ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) * g y ∂volume) D := by
  intro x hx
  refine lowerSemicontinuousWithinAt_iff_le_liminf.2 ?_
  have hFatou : ∫⁻ y, liminf (fun x' => ENNReal.ofReal (killedDensity Q D t x' y) * g y) (𝓝[D] x)
      ∂volume ≤
      liminf (fun x' => ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x' y) * g y ∂volume)
        (𝓝[D] x) := by
    refine lintegral_liminf_le (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (f := fun (x' : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) =>
        ENNReal.ofReal (killedDensity Q D t x' y) * g y) (u := 𝓝[D] x) ?_
    intro x'
    exact ((measurable_killedDensity_right hQ hD t x').ennreal_ofReal).mul hg
  have hpoint : ∀ y, ENNReal.ofReal (killedDensity Q D t x y) * g y ≤
      liminf (fun x' => ENNReal.ofReal (killedDensity Q D t x' y) * g y) (𝓝[D] x) := by
    intro y
    have hc : ContinuousOn (fun x' => ENNReal.ofReal (killedDensity Q D t x' y)) D :=
      ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_killedDensity_left hQ hD ht y)
    by_cases hgtop : g y = ⊤
    · rw [hgtop]
      by_cases hcx : ENNReal.ofReal (killedDensity Q D t x y) = 0
      · simp [hcx]
      · have hcx_pos : 0 < ENNReal.ofReal (killedDensity Q D t x y) := pos_iff_ne_zero.mpr hcx
        have hev : ∀ᶠ x' in 𝓝[D] x, 0 < ENNReal.ofReal (killedDensity Q D t x' y) :=
          (hc x hx).eventually (isOpen_Ioi.mem_nhds hcx_pos)
        have heq : (fun x' => ENNReal.ofReal (killedDensity Q D t x' y) * ⊤) =ᶠ[𝓝[D] x]
            fun _ => (⊤ : ℝ≥0∞) := by
          filter_upwards [hev] with x' hx'
          exact ENNReal.mul_top (ne_of_gt hx')
        rw [liminf_congr heq]
        have : NeBot (𝓝[D] x) := nhdsWithin_neBot_of_mem hx
        rw [liminf_const]
        exact le_top
    · have : NeBot (𝓝[D] x) := nhdsWithin_neBot_of_mem hx
      calc ENNReal.ofReal (killedDensity Q D t x y) * g y
          = g y * ENNReal.ofReal (killedDensity Q D t x y) := mul_comm _ _
        _ = g y * liminf (fun x' => ENNReal.ofReal (killedDensity Q D t x' y)) (𝓝[D] x) := by
            rw [(hc x hx).liminf_eq]
        _ = liminf (fun x' => ENNReal.ofReal (killedDensity Q D t x' y) * g y) (𝓝[D] x) := by
            rw [ENNReal.liminf_mul_const_of_ne_top hgtop, mul_comm]
      exact le_rfl
  have hmono : ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) * g y ∂volume ≤
      ∫⁻ y, liminf (fun x' => ENNReal.ofReal (killedDensity Q D t x' y) * g y) (𝓝[D] x)
        ∂volume :=
    lintegral_mono fun y => hpoint y
  exact hmono.trans hFatou

/-- [kallenberg2021], Lemma 34.25: let `f ≥ 0` be measurable on an open set `D`, with
`T_t^D f ≤ f` on `D` for all `t > 0`. Then `f` is excessive iff it is lower semi-continuous on
`D`. -/
theorem isExcessiveOn_iff_lowerSemicontinuousOn (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : Measurable (D.domRestrict f))
    (hle : ∀ t, 0 < t → ∀ x ∈ D,
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x ≤ f x) :
    IsExcessiveOn Q f D ↔ LowerSemicontinuousOn f D := by
  constructor
  · intro hfexc
    have hf₀ : Measurable (D.indicator f) :=
      measurable_indicator_of_measurable_domRestrict hD.measurableSet hf
    have hT_lsc : ∀ t : ℝ≥0, 0 < t → LowerSemicontinuousOn
        (fun x => killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x) D := by
      intro t ht
      have hG := lowerSemicontinuousOn_integral_killedDensity hQ hD ht hf₀
      intro x hx
      refine LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hG x hx) hx ?_
      filter_upwards [self_mem_nhdsWithin] with x' hx'
      rw [killedTransitionENNReal_indicator_eq_of_mem hQ hD f hx' t,
        killedTransitionENNReal_eq_lintegral hQ hD ht hf₀ hx']
    have hU_lsc : LowerSemicontinuousOn
        (fun x => ⨆ t : {t : ℝ≥0 // 0 < t},
          killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t.val f x) D :=
      lowerSemicontinuousOn_iSup fun t => hT_lsc t.val t.2
    have hfU : ∀ x ∈ D, f x = ⨆ t : {t : ℝ≥0 // 0 < t},
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t.val f x := by
      intro x hx
      refine le_antisymm ?_ ?_
      · refine le_of_tendsto (hfexc.tendsto x hx) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact le_iSup (fun s : {t : ℝ≥0 // 0 < t} =>
          killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s.val f x) ⟨t, ht⟩
      · exact iSup_le fun t => hfexc.le t.val x hx
    intro x hx
    refine LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hU_lsc x hx) hx ?_
    filter_upwards [self_mem_nhdsWithin] with x' hx'
    exact (hfU x' hx').symm
  · intro hlsc
    let f₀ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := D.indicator f
    have hf₀ : Measurable f₀ :=
      measurable_indicator_of_measurable_domRestrict hD.measurableSet hf
    refine ⟨hf, ?_, ?_⟩
    · intro t x hx
      by_cases ht : t = 0
      · subst ht
        rw [killedTransitionENNReal_zero_of_mem hQ hD f hx]
      · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
        exact hle t htpos x hx
    · intro x hx
      have hlimsup : limsup (fun t : ℝ≥0 =>
          killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x)
            (𝓝[>] (0 : ℝ≥0)) ≤ f x := by
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hle t ht x hx
      have hliminf : f x ≤ liminf (fun t : ℝ≥0 =>
          killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x)
            (𝓝[>] (0 : ℝ≥0)) := by
        let h : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
          fun t ω => {ω' : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
            (t : WithTop ℝ≥0) < domainExitTime D ω'}.indicator (fun ω' => f₀ (ω'.1 t)) ω
        have hh_meas : ∀ t : ℝ≥0, Measurable (h t) := by
          intro t
          have hS : MeasurableSet {ω' : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
              (t : WithTop ℝ≥0) < domainExitTime D ω'} :=
            (measurable_domainExitTime (E := EuclideanSpace ℝ (Fin d)) hD) measurableSet_Ioi
          change Measurable ({ω' : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
            (t : WithTop ℝ≥0) < domainExitTime D ω'}.indicator (fun ω' => f₀ (ω'.1 t)))
          exact (hf₀.comp (Internal.LocalTime.measurable_continuousPath_eval t)).indicator hS
        have hFatou : ∫⁻ ω, liminf (fun t : ℝ≥0 => h t ω) (𝓝[>] (0 : ℝ≥0)) ∂Q x ≤
            liminf (fun t : ℝ≥0 => ∫⁻ ω, h t ω ∂Q x) (𝓝[>] (0 : ℝ≥0)) :=
          lintegral_liminf_le (μ := Q x) (f := h) (u := 𝓝[>] (0 : ℝ≥0)) hh_meas
        have hint_eq : ∀ t : ℝ≥0, ∫⁻ ω, h t ω ∂Q x =
            killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x := by
          intro t
          have hS : MeasurableSet {ω' : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
              (t : WithTop ℝ≥0) < domainExitTime D ω'} :=
            (measurable_domainExitTime (E := EuclideanSpace ℝ (Fin d)) hD) measurableSet_Ioi
          have h1 : ∫⁻ ω, h t ω ∂Q x =
              ∫⁻ ω in {ω' : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
                (t : WithTop ℝ≥0) < domainExitTime D ω'}, f₀ (ω.1 t) ∂Q x :=
            lintegral_indicator hS (fun ω => f₀ (ω.1 t))
          rw [h1, killedTransitionENNReal_indicator_eq_of_mem hQ hD f hx t]
          rfl
        have hInt : f x ≤ ∫⁻ ω, liminf (fun t : ℝ≥0 => h t ω) (𝓝[>] (0 : ℝ≥0)) ∂Q x := by
          have : IsProbabilityMeasure (Q x) := (hQ x).iIndepFun.isProbabilityMeasure
          have h_ae : ∀ᵐ ω ∂Q x, f x ≤ liminf (fun t : ℝ≥0 => h t ω) (𝓝[>] (0 : ℝ≥0)) := by
            filter_upwards
              [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω hω0
            have hxmem : ω.1 0 ∈ D := by rw [hω0]; exact hx
            have hζpos : (0 : WithTop ℝ≥0) < domainExitTime D ω :=
              domainExitTime_pos_of_mem hD hxmem
            have htend0 : Tendsto (fun t : ℝ≥0 => ω.1 t) (𝓝 (0 : ℝ≥0)) (𝓝 x) := by
              have hc0 := ω.2.continuousAt (x := (0 : ℝ≥0))
              change Tendsto (fun t : ℝ≥0 => ω.1 t) (𝓝 0) (𝓝 (ω.1 0)) at hc0
              rwa [hω0] at hc0
            have hcontD : ∀ᶠ t in 𝓝 (0 : ℝ≥0), ω.1 t ∈ D :=
              htend0.eventually (hD.mem_nhds hx)
            have hζev : ∀ᶠ t : ℝ≥0 in 𝓝 (0 : ℝ≥0), (t : WithTop ℝ≥0) < domainExitTime D ω := by
              have htend_coe : Tendsto (fun t : ℝ≥0 => (t : WithTop ℝ≥0))
                  (𝓝 (0 : ℝ≥0)) (𝓝 (0 : WithTop ℝ≥0)) :=
                WithTop.continuous_coe.continuousAt (x := (0 : ℝ≥0))
              exact htend_coe.eventually (isOpen_Iio.mem_nhds hζpos)
            have hcutD : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), ω.1 t ∈ D :=
              nhdsWithin_le_nhds hcontD
            have hcutζ : ∀ᶠ t : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), (t : WithTop ℝ≥0) < domainExitTime D ω :=
              nhdsWithin_le_nhds hζev
            have heq : (fun t : ℝ≥0 => h t ω) =ᶠ[𝓝[>] (0 : ℝ≥0)] fun t : ℝ≥0 => f (ω.1 t) := by
              filter_upwards [hcutζ, hcutD] with t hζt hDt
              simp only [h]
              rw [Set.indicator_of_mem (show ω ∈ {ω' : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
                (t : WithTop ℝ≥0) < domainExitTime D ω'} from hζt)]
              exact Set.indicator_of_mem hDt f
            have hpath : Tendsto (fun t : ℝ≥0 => ω.1 t) (𝓝[>] (0 : ℝ≥0)) (𝓝[D] x) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t => ω.1 t)
                (htend0.mono_left nhdsWithin_le_nhds) hcutD
            have hle_liminf : f x ≤ liminf (fun t : ℝ≥0 => f (ω.1 t)) (𝓝[>] (0 : ℝ≥0)) :=
              (hlsc.le_liminf x hx).trans (hpath.liminf_le_liminf_comp (u := f))
            have heq_lim : liminf (fun t : ℝ≥0 => h t ω) (𝓝[>] (0 : ℝ≥0)) =
                liminf (fun t : ℝ≥0 => f (ω.1 t)) (𝓝[>] (0 : ℝ≥0)) := liminf_congr heq
            rwa [heq_lim]
          calc f x = ∫⁻ _ω : ContinuousPath (EuclideanSpace ℝ (Fin d)), f x ∂Q x := by
                rw [lintegral_const, measure_univ, mul_one]
            _ ≤ ∫⁻ ω, liminf (fun t : ℝ≥0 => h t ω) (𝓝[>] (0 : ℝ≥0)) ∂Q x :=
                lintegral_mono_ae h_ae
        calc f x ≤ ∫⁻ ω, liminf (fun t : ℝ≥0 => h t ω) (𝓝[>] (0 : ℝ≥0)) ∂Q x := hInt
          _ ≤ liminf (fun t : ℝ≥0 => ∫⁻ ω, h t ω ∂Q x) (𝓝[>] (0 : ℝ≥0)) := hFatou
          _ = liminf (fun t : ℝ≥0 =>
                killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x)
                (𝓝[>] (0 : ℝ≥0)) := by
                congr 1
                funext t
                exact hint_eq t
      exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup

/-- Used for [kallenberg2021], Theorems 34.24 and 34.27: if `f` is excessive on `D`, then `f ∧ k` is
excessive on `D` for every constant `k`. -/
theorem isExcessiveOn_inf_const (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) (k : ℝ≥0∞) :
    IsExcessiveOn Q (fun x => f x ⊓ k) D := by
  have hf_lsc : LowerSemicontinuousOn f D :=
    (isExcessiveOn_iff_lowerSemicontinuousOn hQ hD hf.measurable
      (fun t _ x hx => hf.le t x hx)).1 hf
  have hmeas : Measurable (D.domRestrict (fun x => f x ⊓ k)) :=
    hf.measurable.inf_const k
  have hlsc : LowerSemicontinuousOn (fun x => f x ⊓ k) D := by
    have hconst : LowerSemicontinuousOn (fun _ : EuclideanSpace ℝ (Fin d) => k) D :=
      continuousOn_const.lowerSemicontinuousOn
    exact hf_lsc.inf hconst
  refine (isExcessiveOn_iff_lowerSemicontinuousOn hQ hD hmeas ?_).2 hlsc
  intro t ht x hx
  have h1 : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
        (fun x => f x ⊓ k) x ≤
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x :=
    killedTransitionENNReal_mono t (fun _ => inf_le_left) x
  have h2 : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
        (fun x => f x ⊓ k) x ≤
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
        (fun _ : EuclideanSpace ℝ (Fin d) => k) x :=
    killedTransitionENNReal_mono t (fun _ => inf_le_right) x
  have h3 : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
        (fun _ : EuclideanSpace ℝ (Fin d) => k) x ≤ k := by
    rw [killedTransitionENNReal_eq_lintegral hQ hD ht measurable_const hx]
    calc ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) * k ∂volume
        = (∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) ∂volume) * k := by
          rw [lintegral_mul_const k ((measurable_killedDensity_right hQ hD t x).ennreal_ofReal)]
      _ ≤ 1 * k := by
          gcongr
          exact lintegral_killedDensity_le_one hQ ht x
      _ = k := one_mul k
  calc killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
        (fun x => f x ⊓ k) x
      ≤ killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x ⊓
          killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
            (fun _ : EuclideanSpace ℝ (Fin d) => k) x := le_inf h1 h2
    _ ≤ f x ⊓ k := inf_le_inf (hf.le t x hx) h3

/-- Used for [kallenberg2021], Theorem 34.27: if `f` is excessive on `D`, then `t ↦ T_t f(x)` is
nonincreasing at every `x ∈ D`. -/
theorem antitone_killedTransitionENNReal_of_isExcessiveOn (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    Antitone (fun t : ℝ≥0 =>
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x) := by
  intro s t hst
  have hf₀ : Measurable (D.indicator f) :=
    measurable_indicator_of_measurable_domRestrict hD.measurableSet hf.measurable
  set r : ℝ≥0 := t - s
  have htr : t = s + r := (add_tsub_cancel_of_le hst).symm
  have hle_f₀ : D.indicator (killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
      (domainExitTime D) r (D.indicator f)) ≤ D.indicator f := by
    intro y
    by_cases hy : y ∈ D
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
        ← killedTransitionENNReal_indicator_eq_of_mem hQ hD f hy r]
      exact hf.le r y hy
    · rw [Set.indicator_of_notMem hy]
      exact (zero_le : (0 : ℝ≥0∞) ≤ D.indicator f y)
  calc killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x
      = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t (D.indicator f) x :=
        killedTransitionENNReal_indicator_eq_of_mem hQ hD f hx t
    _ = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) (s + r) (D.indicator f) x := by
        rw [htr]
    _ = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s
          (killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) r (D.indicator f)) x :=
        killedTransitionENNReal_add hQ hD s r hf₀ x
    _ = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s
          (D.indicator (killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) r
            (D.indicator f))) x := by
        rw [killedTransitionENNReal_indicator_eq_of_mem hQ hD
          (killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) r (D.indicator f))
          hx s]
    _ ≤ killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s (D.indicator f) x :=
        killedTransitionENNReal_mono s hle_f₀ x
    _ = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f x :=
        (killedTransitionENNReal_indicator_eq_of_mem hQ hD f hx s).symm

end Kallenberg.Internal.PotentialTheory
