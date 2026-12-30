/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Compensator.RandomMeasures
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The discounted integrand and signed compensation

Predictable versions of the integral `∫_{(0, t]} V dζ` and of the discounted integrand, and the
compensation formula for a single point measure and predictable functions on marks. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Discounted

section Predictable

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]

/-- The positive part of a predictable function on marks, as a `[0, ∞]`-valued function, is
predictable. -/
lemma isPredictableOnMarks_ofReal_max_zero {S : Type*} [MeasurableSpace S]
    {𝓕 : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → S → ℝ} (hV : IsPredictableOnMarks 𝓕 V) :
    IsPredictableOnMarks 𝓕 (fun t ω x ↦ ENNReal.ofReal (max (V t ω x) 0)) := by
  exact (ENNReal.measurable_ofReal.comp (measurable_id.max measurable_const)).comp hV

/-- The negative part of a predictable function on marks, as a `[0, ∞]`-valued function, is
predictable. -/
lemma isPredictableOnMarks_ofReal_max_zero_neg {S : Type*} [MeasurableSpace S]
    {𝓕 : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → S → ℝ} (hV : IsPredictableOnMarks 𝓕 V) :
    IsPredictableOnMarks 𝓕 (fun t ω x ↦ ENNReal.ofReal (max (-V t ω x) 0)) := by
  exact (ENNReal.measurable_ofReal.comp (measurable_id.neg.max measurable_const)).comp hV

/-- The survival process of a discounted compensator is measurable for the predictable σ-field. -/
lemma measurable_survivalProcess_of_isDiscountedCompensator {S : Type*} [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S]
    {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {τ : Ω → WithTop ℝ≥0} {η ζ : Ω → Measure (ℝ≥0 × S)}
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) :
    Measurable[𝓕.predictable] (Function.uncurry fun (t : ℝ≥0) (ω : Ω) ↦ survivalProcess ζ t ω) := by
  have h1 : IsPredictableOnMarks 𝓕 (fun (_ : ℝ≥0) (_ : Ω) (_ : S) ↦ (1 : ℝ≥0∞)) :=
    measurable_const
  have hmeas := measurable_predictable_weightedMeasure (𝓕 := 𝓕)
    hζ.isMarkedRandomMeasure hζ.isPredictableMeasure h1 (B := Set.univ) MeasurableSet.univ
  have hmeas' : Measurable[𝓕.predictable] fun q : ℝ≥0 × Ω ↦
      ζ q.2 (Set.Ioc 0 q.1 ×ˢ (Set.univ : Set S)) := by
    convert hmeas using 1
    funext q
    simp [weightedMeasure]
  have hreal : Measurable[𝓕.predictable] fun q : ℝ≥0 × Ω ↦
      (ζ q.2 (Set.Ioc 0 q.1 ×ˢ (Set.univ : Set S))).toReal :=
    hmeas'.ennreal_toReal
  have hsub : Measurable[𝓕.predictable] fun q : ℝ≥0 × Ω =>
      (1 : ℝ) - (ζ q.2 (Set.Ioc 0 q.1 ×ˢ (Set.univ : Set S))).toReal :=
    (measurable_const (a := (1 : ℝ))).sub hreal
  change Measurable[𝓕.predictable] fun q : ℝ≥0 × Ω =>
      (1 : ℝ) - (ζ q.2 (Set.Ioc 0 q.1 ×ˢ (Set.univ : Set S))).toReal
  exact hsub

/-- The predictable version of the integral `∫_{(0, t] × S} V dζ`, built from the positive and
negative
parts of `V`. -/
noncomputable def predictableMarkedIntegral {S : Type*} [MeasurableSpace S]
    (V : ℝ≥0 → Ω → S → ℝ) (ζ : Ω → Measure (ℝ≥0 × S)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (weightedMeasure (fun s ω' x ↦ ENNReal.ofReal (max (V s ω' x) 0)) ζ ω
      (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal -
    (weightedMeasure (fun s ω' x ↦ ENNReal.ofReal (max (-V s ω' x) 0)) ζ ω
      (Set.Ioc 0 t ×ˢ (Set.univ : Set S))).toReal

/-- The predictable version of the discounted integrand of `V`. -/
noncomputable def predictableDiscountedIntegrand {S : Type*} [MeasurableSpace S]
    (V : ℝ≥0 → Ω → S → ℝ) (ζ : Ω → Measure (ℝ≥0 × S)) (t : ℝ≥0) (ω : Ω) (x : S) : ℝ :=
  V t ω x + (survivalProcess ζ t ω)⁻¹ * predictableMarkedIntegral V ζ t ω

/-- `predictableMarkedIntegral` is measurable for the predictable σ-field. -/
lemma measurable_predictableMarkedIntegral {S : Type*} [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S]
    {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {τ : Ω → WithTop ℝ≥0} {η ζ : Ω → Measure (ℝ≥0 × S)}
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) {V : ℝ≥0 → Ω → S → ℝ}
    (hV : IsPredictableOnMarks 𝓕 V) :
    Measurable[𝓕.predictable] (Function.uncurry fun (t : ℝ≥0) (ω : Ω) ↦
      predictableMarkedIntegral V ζ t ω) := by
  have hp := isPredictableOnMarks_ofReal_max_zero (𝓕 := 𝓕) (V := V) hV
  have hm := isPredictableOnMarks_ofReal_max_zero_neg (𝓕 := 𝓕) (V := V) hV
  have hmeas_p := measurable_predictable_weightedMeasure (𝓕 := 𝓕)
    hζ.isMarkedRandomMeasure hζ.isPredictableMeasure hp (B := Set.univ) MeasurableSet.univ
  have hmeas_m := measurable_predictable_weightedMeasure (𝓕 := 𝓕)
    hζ.isMarkedRandomMeasure hζ.isPredictableMeasure hm (B := Set.univ) MeasurableSet.univ
  exact hmeas_p.ennreal_toReal.sub hmeas_m.ennreal_toReal

/-- `predictableDiscountedIntegrand` is predictable on marks. -/
lemma isPredictableOnMarks_predictableDiscountedIntegrand {S : Type*} [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S]
    {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {τ : Ω → WithTop ℝ≥0} {η ζ : Ω → Measure (ℝ≥0 × S)}
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) {V : ℝ≥0 → Ω → S → ℝ}
    (hV : IsPredictableOnMarks 𝓕 V) :
    IsPredictableOnMarks 𝓕 (predictableDiscountedIntegrand V ζ) := by
  have hZ := measurable_survivalProcess_of_isDiscountedCompensator (𝓕 := 𝓕) (P := P) (τ := τ) (η
      := η) hζ
  have hF := measurable_predictableMarkedIntegral (𝓕 := 𝓕) (P := P) (τ := τ) (η := η) hζ hV
  have hprod : Measurable[𝓕.predictable] fun q : ℝ≥0 × Ω ↦
      (survivalProcess ζ q.1 q.2)⁻¹ * predictableMarkedIntegral V ζ q.1 q.2 :=
    (measurable_inv.comp hZ).mul hF
  have hprod' : Measurable[(𝓕.predictable).prod inferInstance]
      fun p : (ℝ≥0 × Ω) × S ↦
        (survivalProcess ζ p.1.1 p.1.2)⁻¹ * predictableMarkedIntegral V ζ p.1.1 p.1.2 :=
    hprod.comp measurable_fst
  exact hV.add hprod'

/-- Where `V` is integrable against `ζ`, `predictableMarkedIntegral` is `markedIntegral`. -/
lemma predictableMarkedIntegral_eq_markedIntegral {S : Type*} [MeasurableSpace S]
    {𝓕 : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → S → ℝ} (hV : IsPredictableOnMarks 𝓕 V)
    {ζ : Ω → Measure (ℝ≥0 × S)} {ω : Ω}
    (hVint : Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω)) (t : ℝ≥0) :
    predictableMarkedIntegral V ζ t ω = markedIntegral V ζ t ω := by
  let s : Set (ℝ≥0 × S) := Set.Ioc 0 t ×ˢ (Set.univ : Set S)
  let Vp : ℝ≥0 × S → ℝ := fun p ↦ max (V p.1 ω p.2) 0
  let Vm : ℝ≥0 × S → ℝ := fun p ↦ max (-V p.1 ω p.2) 0
  have hs : MeasurableSet s := measurableSet_Ioc.prod MeasurableSet.univ
  have hVp_meas : Measurable Vp :=
    (measurable_prodMk_of_isPredictableOnMarks hV ω).max measurable_const
  have hVm_meas : Measurable Vm :=
    ((measurable_prodMk_of_isPredictableOnMarks hV ω).neg).max measurable_const
  have hint_p : Integrable Vp (ζ ω) := hVint.pos_part
  have hint_m : Integrable Vm (ζ ω) := hVint.neg_part
  have hvp_nonneg : ∀ p, 0 ≤ Vp p := fun p => le_max_right _ _
  have hvm_nonneg : ∀ p, 0 ≤ Vm p := fun p => le_max_right _ _
  have hsub : ∀ p, V p.1 ω p.2 = Vp p - Vm p := by
    intro p
    simp only [Vp, Vm]
    rcases le_total (V p.1 ω p.2) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      simp
    · rw [max_eq_left h, max_eq_right (by linarith)]
      simp
  have hFp : (weightedMeasure (fun s ω' x ↦ ENNReal.ofReal (max (V s ω' x) 0)) ζ ω s).toReal =
      ∫ p in s, Vp p ∂ζ ω := by
    rw [weightedMeasure, withDensity_apply _ hs]
    have h_ofreal : ENNReal.ofReal (∫ p in s, Vp p ∂ζ ω) =
        ∫⁻ p in s, ENNReal.ofReal (Vp p) ∂ζ ω := by
      simpa [Vp] using
        (ofReal_integral_eq_lintegral_ofReal (μ := (ζ ω).restrict s)
          (hint_p.integrableOn) (ae_restrict_of_forall_mem hs (fun p _ => hvp_nonneg p)))
    rw [← h_ofreal, ENNReal.toReal_ofReal (setIntegral_nonneg hs (fun p _ => hvp_nonneg p))]
  have hFm : (weightedMeasure (fun s ω' x ↦ ENNReal.ofReal (max (-V s ω' x) 0)) ζ ω s).toReal =
      ∫ p in s, Vm p ∂ζ ω := by
    rw [weightedMeasure, withDensity_apply _ hs]
    have h_ofreal : ENNReal.ofReal (∫ p in s, Vm p ∂ζ ω) =
        ∫⁻ p in s, ENNReal.ofReal (Vm p) ∂ζ ω := by
      simpa [Vm] using
        (ofReal_integral_eq_lintegral_ofReal (μ := (ζ ω).restrict s)
          (hint_m.integrableOn) (ae_restrict_of_forall_mem hs (fun p _ => hvm_nonneg p)))
    rw [← h_ofreal, ENNReal.toReal_ofReal (setIntegral_nonneg hs (fun p _ => hvm_nonneg p))]
  have hmarked : markedIntegral V ζ t ω = ∫ p in s, (Vp p - Vm p) ∂ζ ω := by
    simp only [markedIntegral, s]
    congr 1
    funext p
    exact hsub p
  unfold predictableMarkedIntegral
  change (weightedMeasure (fun s ω' x ↦ ENNReal.ofReal (max (V s ω' x) 0)) ζ ω s).toReal -
    (weightedMeasure (fun s ω' x ↦ ENNReal.ofReal (max (-V s ω' x) 0)) ζ ω s).toReal =
    markedIntegral V ζ t ω
  rw [hFp, hFm, ← integral_sub hint_p.integrableOn hint_m.integrableOn]
  exact hmarked.symm

/-- Where `V` is integrable against `ζ`, `predictableDiscountedIntegrand` is `discountedIntegrand`.
-/
lemma predictableDiscountedIntegrand_eq_discountedIntegrand {S : Type*} [MeasurableSpace S]
    {𝓕 : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → S → ℝ} (hV : IsPredictableOnMarks 𝓕 V)
    {ζ : Ω → Measure (ℝ≥0 × S)} {ω : Ω}
    (hVint : Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (t : ℝ≥0) (x : S) :
    predictableDiscountedIntegrand V ζ t ω x = discountedIntegrand V ζ t ω x := by
  simp only [predictableDiscountedIntegrand, discountedIntegrand]
  rw [predictableMarkedIntegral_eq_markedIntegral hV hVint t]

end Predictable

section Compensation

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η ζ : Ω → Measure (ℝ≥0 × S)}

omit [𝓕.IsRightContinuous] in
/-- The integral of a nonnegative predictable function on marks against a marked random measure is
measurable. -/
lemma measurable_integral_marks_of_nonneg
    {η : Ω → Measure (ℝ≥0 × S)} (hη : IsMarkedRandomMeasure η)
    {f : ℝ≥0 → Ω → S → ℝ} (hf : IsPredictableOnMarks 𝓕 f) (hfnn : ∀ t ω x, 0 ≤ f t ω x) :
    Measurable fun ω ↦ ∫ p : ℝ≥0 × S, f p.1 ω p.2 ∂η ω := by
  let W : ℝ≥0 → Ω → S → ℝ≥0∞ := fun t ω x ↦ ENNReal.ofReal (f t ω x)
  have hW : IsPredictableOnMarks 𝓕 W :=
    (ENNReal.measurable_ofReal.comp measurable_id).comp hf
  have hmeasL : Measurable fun ω ↦ markedLIntegral W η ω :=
    measurable_markedLIntegral (𝓕 := 𝓕) hη hW
  have hfun : (fun ω ↦ ∫ p : ℝ≥0 × S, f p.1 ω p.2 ∂η ω) =
      fun ω ↦ (markedLIntegral W η ω).toReal := by
    funext ω
    have hfω_meas : Measurable fun p : ℝ≥0 × S ↦ f p.1 ω p.2 :=
        measurable_prodMk_of_isPredictableOnMarks hf ω
    have hint_eq := integral_eq_lintegral_of_nonneg_ae (μ := η ω)
      (f := fun p : ℝ≥0 × S ↦ f p.1 ω p.2)
      (Eventually.of_forall (fun p ↦ hfnn p.1 ω p.2)) hfω_meas.aestronglyMeasurable
    rw [hint_eq]
    rfl
  rw [hfun]
  exact hmeasL.ennreal_toReal

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The integral of a nonnegative predictable function on marks against a marked random measure is
integrable when its expected `lintegral` is finite. -/
lemma integrable_integral_marks_of_nonneg
    {η : Ω → Measure (ℝ≥0 × S)} (hη : IsMarkedRandomMeasure η)
    {f : ℝ≥0 → Ω → S → ℝ} (hf : IsPredictableOnMarks 𝓕 f) (hfnn : ∀ t ω x, 0 ≤ f t ω x)
    (hfin : ∫⁻ ω, ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal (f p.1 ω p.2) ∂η ω ∂P < ∞) :
    Integrable (fun ω ↦ ∫ p : ℝ≥0 × S, f p.1 ω p.2 ∂η ω) P := by
  let W : ℝ≥0 → Ω → S → ℝ≥0∞ := fun t ω x ↦ ENNReal.ofReal (f t ω x)
  have hW : IsPredictableOnMarks 𝓕 W :=
    (ENNReal.measurable_ofReal.comp measurable_id).comp hf
  have hL : Measurable fun ω ↦ markedLIntegral W η ω :=
    measurable_markedLIntegral (𝓕 := 𝓕) hη hW
  have hLfin : ∀ᵐ ω ∂P, markedLIntegral W η ω < ∞ :=
    ae_lt_top hL (ne_of_lt hfin)
  have hgmeas : Measurable fun ω ↦ ∫ p : ℝ≥0 × S, f p.1 ω p.2 ∂η ω :=
    measurable_integral_marks_of_nonneg (𝓕 := 𝓕) hη hf hfnn
  have hcongr : (fun ω ↦ ENNReal.ofReal (∫ p : ℝ≥0 × S, f p.1 ω p.2 ∂η ω)) =ᵐ[P]
      fun ω ↦ markedLIntegral W η ω := by
    filter_upwards [hLfin] with ω hωfin
    have hfω_meas : Measurable fun p : ℝ≥0 × S ↦ f p.1 ω p.2 :=
        measurable_prodMk_of_isPredictableOnMarks hf ω
    have hint_eq := integral_eq_lintegral_of_nonneg_ae (μ := η ω)
      (f := fun p : ℝ≥0 × S ↦ f p.1 ω p.2)
      (Eventually.of_forall (fun p ↦ hfnn p.1 ω p.2)) hfω_meas.aestronglyMeasurable
    have hωfin' : (∫⁻ p : ℝ≥0 × S, ENNReal.ofReal (f p.1 ω p.2) ∂η ω) ≠ ∞ := by
      simpa [markedLIntegral, W] using hωfin.ne
    simp only [markedLIntegral, W]
    rw [hint_eq, ENNReal.ofReal_toReal hωfin']
  have hlin : ∫⁻ ω, ENNReal.ofReal (∫ p : ℝ≥0 × S, f p.1 ω p.2 ∂η ω) ∂P =
      ∫⁻ ω, markedLIntegral W η ω ∂P := lintegral_congr_ae hcongr
  have hne : ∫⁻ ω, ENNReal.ofReal (∫ p : ℝ≥0 × S, f p.1 ω p.2 ∂η ω) ∂P ≠ ∞ := by
    rw [hlin]
    exact ne_of_lt hfin
  exact (lintegral_ofReal_ne_top_iff_integrable hgmeas.aestronglyMeasurable
    (Eventually.of_forall (fun ω ↦ integral_nonneg (fun p ↦ hfnn p.1 ω p.2)))).mp hne

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For a nonnegative predictable function on marks, the integral against a marked random measure
and
the `lintegral` have the same expectation, when the latter is finite. -/
lemma lintegral_ofReal_integral_marks_of_nonneg
    {ν : Ω → Measure (ℝ≥0 × S)} (hν : IsMarkedRandomMeasure ν)
    {f : ℝ≥0 → Ω → S → ℝ} (hf : IsPredictableOnMarks 𝓕 f) (hfnn : ∀ t ω x, 0 ≤ f t ω x)
    (hfin : ∫⁻ ω, markedLIntegral (fun t ω x ↦ ENNReal.ofReal (f t ω x)) ν ω ∂P < ∞) :
    ∫⁻ ω, ENNReal.ofReal (∫ p : ℝ≥0 × S, f p.1 ω p.2 ∂ν ω) ∂P =
      ∫⁻ ω, markedLIntegral (fun t ω x ↦ ENNReal.ofReal (f t ω x)) ν ω ∂P := by
  let W : ℝ≥0 → Ω → S → ℝ≥0∞ := fun t ω x ↦ ENNReal.ofReal (f t ω x)
  have hW : IsPredictableOnMarks 𝓕 W :=
    (ENNReal.measurable_ofReal.comp measurable_id).comp hf
  have hL : Measurable fun ω ↦ markedLIntegral W ν ω :=
    measurable_markedLIntegral (𝓕 := 𝓕) hν hW
  have hLfin : ∀ᵐ ω ∂P, markedLIntegral W ν ω < ∞ := ae_lt_top hL (ne_of_lt hfin)
  apply lintegral_congr_ae
  filter_upwards [hLfin] with ω hωfin
  have hfω_meas : Measurable fun p : ℝ≥0 × S ↦ f p.1 ω p.2 :=
      measurable_prodMk_of_isPredictableOnMarks hf ω
  have hint_eq := integral_eq_lintegral_of_nonneg_ae (μ := ν ω)
    (f := fun p : ℝ≥0 × S ↦ f p.1 ω p.2)
    (Eventually.of_forall (fun p ↦ hfnn p.1 ω p.2)) hfω_meas.aestronglyMeasurable
  have hωfin' : (∫⁻ p : ℝ≥0 × S, ENNReal.ofReal (f p.1 ω p.2) ∂ν ω) ≠ ∞ := by
    simpa [markedLIntegral, W] using hωfin.ne
  simp only [markedLIntegral]
  rw [hint_eq, ENNReal.ofReal_toReal hωfin']

/-- The compensation formula for a single point measure and a predictable `[0, ∞]`-valued function
on
marks. -/
lemma lintegral_markedLIntegral_eq_of_isCompensatorMeasure (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    {W : ℝ≥0 → Ω → S → ℝ≥0∞} (hW : IsPredictableOnMarks 𝓕 W) :
    ∫⁻ ω, markedLIntegral W (singlePointMeasure τ χ) ω ∂P =
      ∫⁻ ω, markedLIntegral W η ω ∂P := by
  have hiff := isCompensatorMeasure_iff_lintegral_eq (𝓕 := 𝓕) (P := P)
    (ξ := singlePointMeasure τ χ) (η := η) h𝓕 hη.source
    (isAdaptedMeasure_of_isCompensatorMeasure hη)
    (isLocallyIntegrableMeasure_singlePointMeasure (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ))
    hη.isMarkedRandomMeasure (isPredictableMeasure_of_isCompensatorMeasure hη)
  exact hiff.mp hη W hW

/-- The compensation formula for a single point measure and a nonnegative predictable function on
marks with finite expected integral against the compensator. -/
lemma integral_singlePointMeasure_eq_of_isCompensatorMeasure_of_nonneg (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    {f : ℝ≥0 → Ω → S → ℝ} (hf : IsPredictableOnMarks 𝓕 f) (hfnn : ∀ t ω x, 0 ≤ f t ω x)
    (hfin : ∫⁻ ω, ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal (f p.1 ω p.2) ∂η ω ∂P < ∞) :
    ∫ ω, (∫ p : ℝ≥0 × S, f p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P =
      ∫ ω, (∫ p : ℝ≥0 × S, f p.1 ω p.2 ∂η ω) ∂P := by
  let W : ℝ≥0 → Ω → S → ℝ≥0∞ := fun t ω x ↦ ENNReal.ofReal (f t ω x)
  have hW : IsPredictableOnMarks 𝓕 W :=
    (ENNReal.measurable_ofReal.comp measurable_id).comp hf
  have hcomp := lintegral_markedLIntegral_eq_of_isCompensatorMeasure (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) h𝓕 hη hW
  have hfin_xi : ∫⁻ ω, markedLIntegral W (singlePointMeasure τ χ) ω ∂P < ∞ := by
    rw [hcomp]
    simpa [markedLIntegral, W] using hfin
  have hInt_xi : Integrable (fun ω ↦
      ∫ p : ℝ≥0 × S, f p.1 ω p.2 ∂singlePointMeasure τ χ ω) P :=
    integrable_integral_marks_of_nonneg (𝓕 := 𝓕) hη.source hf hfnn
      (by simpa [markedLIntegral, W] using hfin_xi)
  have hInt_eta : Integrable (fun ω ↦ ∫ p : ℝ≥0 × S, f p.1 ω p.2 ∂η ω) P :=
    integrable_integral_marks_of_nonneg (𝓕 := 𝓕) hη.isMarkedRandomMeasure hf hfnn
      (by simpa [markedLIntegral, W] using hfin)
  have hnn_xi : 0 ≤ ∫ ω, (∫ p : ℝ≥0 × S, f p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P :=
    integral_nonneg fun ω ↦ integral_nonneg fun p ↦ hfnn p.1 ω p.2
  have hnn_eta : 0 ≤ ∫ ω, (∫ p : ℝ≥0 × S, f p.1 ω p.2 ∂η ω) ∂P :=
    integral_nonneg fun ω ↦ integral_nonneg fun p ↦ hfnn p.1 ω p.2
  refine (ENNReal.ofReal_eq_ofReal_iff hnn_xi hnn_eta).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hInt_xi (Eventually.of_forall fun ω ↦
      integral_nonneg fun p ↦ hfnn p.1 ω p.2),
    ofReal_integral_eq_lintegral_ofReal hInt_eta (Eventually.of_forall fun ω ↦
      integral_nonneg fun p ↦ hfnn p.1 ω p.2)]
  rw [lintegral_ofReal_integral_marks_of_nonneg (𝓕 := 𝓕) hη.source hf hfnn
      (by simpa [markedLIntegral, W] using hfin_xi),
    lintegral_ofReal_integral_marks_of_nonneg (𝓕 := 𝓕) hη.isMarkedRandomMeasure hf hfnn
      (by simpa [markedLIntegral, W] using hfin)]
  exact hcomp

/-- The compensation formula for a single point measure and a real predictable function on marks
with
finite expected integral of its norm against the compensator, with integrability of both sides. -/
lemma integral_singlePointMeasure_eq_of_isCompensatorMeasure (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    {W : ℝ≥0 → Ω → S → ℝ} (hW : IsPredictableOnMarks 𝓕 W)
    (hWint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ W p.1 ω p.2) (η ω))
    (hfin0 : ∫⁻ ω, ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal ‖W p.1 ω p.2‖ ∂η ω ∂P < ∞) :
    (Integrable (fun ω ↦ ∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂singlePointMeasure τ χ ω) P ∧
      Integrable (fun ω ↦ ∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂η ω) P) ∧
      ∫ ω, (∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P =
        ∫ ω, (∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂η ω) ∂P := by
  let Wp : ℝ≥0 → Ω → S → ℝ := fun r ω x ↦ max (W r ω x) 0
  let Wm : ℝ≥0 → Ω → S → ℝ := fun r ω x ↦ max (-(W r ω x)) 0
  have hWp_pred : IsPredictableOnMarks 𝓕 Wp :=
    (measurable_id.max measurable_const).comp hW
  have hWm_pred : IsPredictableOnMarks 𝓕 Wm :=
    ((measurable_id.comp measurable_id).neg.max measurable_const |>.comp measurable_id) |>.comp hW
  have hWm_pred' : IsPredictableOnMarks 𝓕 Wm :=
    (measurable_id.neg.max measurable_const).comp hW
  have hWp_nn : ∀ r ω x, 0 ≤ Wp r ω x := fun _ _ _ ↦ le_max_right _ _
  have hWm_nn : ∀ r ω x, 0 ≤ Wm r ω x := fun _ _ _ ↦ le_max_right _ _
  have hWp_le : ∀ r ω x, ENNReal.ofReal (Wp r ω x) ≤ ENNReal.ofReal ‖W r ω x‖ := by
    intro r ω x
    apply ENNReal.ofReal_le_ofReal
    exact max_le (Real.le_norm_self _) (norm_nonneg _)
  have hWm_le : ∀ r ω x, ENNReal.ofReal (Wm r ω x) ≤ ENNReal.ofReal ‖W r ω x‖ := by
    intro r ω x
    apply ENNReal.ofReal_le_ofReal
    exact max_le ((Real.le_norm_self _).trans_eq (norm_neg _)) (norm_nonneg _)
  have hWp_fin : ∫⁻ ω, ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal (Wp p.1 ω p.2) ∂η ω ∂P < ∞ := by
    refine lt_of_le_of_lt ?_ hfin0
    exact lintegral_mono fun ω => lintegral_mono fun p => hWp_le p.1 ω p.2
  have hWm_fin : ∫⁻ ω, ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal (Wm p.1 ω p.2) ∂η ω ∂P < ∞ := by
    refine lt_of_le_of_lt ?_ hfin0
    exact lintegral_mono fun ω => lintegral_mono fun p => hWm_le p.1 ω p.2
  have hcomp_p := integral_singlePointMeasure_eq_of_isCompensatorMeasure_of_nonneg (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) h𝓕 hη hWp_pred hWp_nn hWp_fin
  have hcomp_m := integral_singlePointMeasure_eq_of_isCompensatorMeasure_of_nonneg (𝓕 := 𝓕) (P := P)
    (τ := τ) (χ := χ) (η := η) h𝓕 hη hWm_pred' hWm_nn hWm_fin
  have hInt_Wp_xi : Integrable (fun ω ↦
      ∫ p : ℝ≥0 × S, Wp p.1 ω p.2 ∂singlePointMeasure τ χ ω) P := by
    refine integrable_integral_marks_of_nonneg (𝓕 := 𝓕) hη.source hWp_pred hWp_nn ?_
    have hWpMeas : IsPredictableOnMarks 𝓕 (fun r ω x ↦ ENNReal.ofReal (Wp r ω x)) :=
      (ENNReal.measurable_ofReal.comp measurable_id).comp hWp_pred
    have hcomp := lintegral_markedLIntegral_eq_of_isCompensatorMeasure (𝓕 := 𝓕) (P := P)
      (τ := τ) (χ := χ) (η := η) h𝓕 hη hWpMeas
    change ∫⁻ ω, markedLIntegral (fun r ω x ↦ ENNReal.ofReal (Wp r ω x))
      (singlePointMeasure τ χ) ω ∂P < ∞
    rw [hcomp]
    exact hWp_fin
  have hInt_Wm_xi : Integrable (fun ω ↦
      ∫ p : ℝ≥0 × S, Wm p.1 ω p.2 ∂singlePointMeasure τ χ ω) P := by
    refine integrable_integral_marks_of_nonneg (𝓕 := 𝓕) hη.source hWm_pred' hWm_nn ?_
    have hWmMeas : IsPredictableOnMarks 𝓕 (fun r ω x ↦ ENNReal.ofReal (Wm r ω x)) :=
      (ENNReal.measurable_ofReal.comp measurable_id).comp hWm_pred'
    have hcomp := lintegral_markedLIntegral_eq_of_isCompensatorMeasure (𝓕 := 𝓕) (P := P)
      (τ := τ) (χ := χ) (η := η) h𝓕 hη hWmMeas
    change ∫⁻ ω, markedLIntegral (fun r ω x ↦ ENNReal.ofReal (Wm r ω x))
      (singlePointMeasure τ χ) ω ∂P < ∞
    rw [hcomp]
    exact hWm_fin
  have hInt_Wp_eta : Integrable (fun ω ↦ ∫ p : ℝ≥0 × S, Wp p.1 ω p.2 ∂η ω) P :=
    integrable_integral_marks_of_nonneg (𝓕 := 𝓕) hη.isMarkedRandomMeasure hWp_pred hWp_nn hWp_fin
  have hInt_Wm_eta : Integrable (fun ω ↦ ∫ p : ℝ≥0 × S, Wm p.1 ω p.2 ∂η ω) P :=
    integrable_integral_marks_of_nonneg (𝓕 := 𝓕) hη.isMarkedRandomMeasure hWm_pred' hWm_nn hWm_fin
  have hpoint_sub : ∀ (ω : Ω) (p : ℝ≥0 × S), W p.1 ω p.2 = Wp p.1 ω p.2 - Wm p.1 ω p.2 := by
    intro ω p
    simp only [Wp, Wm]
    rcases le_total (W p.1 ω p.2) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      simp
    · rw [max_eq_left h, max_eq_right (by linarith)]
      simp
  have hWp_xi_int : ∀ ω, Integrable (fun p : ℝ≥0 × S ↦ Wp p.1 ω p.2)
      (singlePointMeasure τ χ ω) := by
    intro ω
    by_cases htop : τ ω = ⊤
    · have hzero : singlePointMeasure τ χ ω = 0 := by
        unfold singlePointMeasure
        rw [ite_eq_left htop]
      rw [hzero]
      exact integrable_zero_measure
    · have hdirac : singlePointMeasure τ χ ω = Measure.dirac ((τ ω).untopD 0, χ ω) := by
        unfold singlePointMeasure
        rw [ite_eq_right htop]
      rw [hdirac]
      have hmeas : StronglyMeasurable fun p : ℝ≥0 × S ↦ Wp p.1 ω p.2 :=
        (measurable_prodMk_of_isPredictableOnMarks hWp_pred ω).stronglyMeasurable
      exact integrable_dirac' hmeas (by simp)
  have hWm_xi_int : ∀ ω, Integrable (fun p : ℝ≥0 × S ↦ Wm p.1 ω p.2)
      (singlePointMeasure τ χ ω) := by
    intro ω
    by_cases htop : τ ω = ⊤
    · have hzero : singlePointMeasure τ χ ω = 0 := by
        unfold singlePointMeasure
        rw [ite_eq_left htop]
      rw [hzero]
      exact integrable_zero_measure
    · have hdirac : singlePointMeasure τ χ ω = Measure.dirac ((τ ω).untopD 0, χ ω) := by
        unfold singlePointMeasure
        rw [ite_eq_right htop]
      rw [hdirac]
      have hmeas : StronglyMeasurable fun p : ℝ≥0 × S ↦ Wm p.1 ω p.2 :=
        (measurable_prodMk_of_isPredictableOnMarks hWm_pred' ω).stronglyMeasurable
      exact integrable_dirac' hmeas (by simp)
  have hW_xi_int : ∀ ω, Integrable (fun p : ℝ≥0 × S ↦ W p.1 ω p.2)
      (singlePointMeasure τ χ ω) := by
    intro ω
    by_cases htop : τ ω = ⊤
    · have hzero : singlePointMeasure τ χ ω = 0 := by
        unfold singlePointMeasure
        rw [ite_eq_left htop]
      rw [hzero]
      exact integrable_zero_measure
    · have hdirac : singlePointMeasure τ χ ω = Measure.dirac ((τ ω).untopD 0, χ ω) := by
        unfold singlePointMeasure
        rw [ite_eq_right htop]
      rw [hdirac]
      exact integrable_dirac' (measurable_prodMk_of_isPredictableOnMarks hW ω).stronglyMeasurable
        (by simp)
  have hInt_W_xi : Integrable (fun ω ↦
      ∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂singlePointMeasure τ χ ω) P := by
    refine (hInt_Wp_xi.sub hInt_Wm_xi).congr ?_
    filter_upwards with ω
    have hsub : (fun p : ℝ≥0 × S ↦ W p.1 ω p.2) =
        fun p : ℝ≥0 × S ↦ Wp p.1 ω p.2 - Wm p.1 ω p.2 :=
      funext (hpoint_sub ω)
    rw [hsub]
    exact (integral_sub (hWp_xi_int ω) (hWm_xi_int ω)).symm
  have hInt_W_eta : Integrable (fun ω ↦
      ∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂η ω) P := by
    refine (hInt_Wp_eta.sub hInt_Wm_eta).congr ?_
    filter_upwards [hWint] with ω hωint
    have hsub : (fun p : ℝ≥0 × S ↦ W p.1 ω p.2) =
        fun p : ℝ≥0 × S ↦ Wp p.1 ω p.2 - Wm p.1 ω p.2 :=
      funext (hpoint_sub ω)
    rw [hsub]
    exact (integral_sub hωint.pos_part hωint.neg_part).symm
  refine ⟨⟨hInt_W_xi, hInt_W_eta⟩, ?_⟩
  calc
    ∫ ω, (∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P
        = ∫ ω, ((∫ p : ℝ≥0 × S, Wp p.1 ω p.2 ∂singlePointMeasure τ χ ω) -
            ∫ p : ℝ≥0 × S, Wm p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          have hsub : (fun p : ℝ≥0 × S ↦ W p.1 ω p.2) =
              fun p : ℝ≥0 × S ↦ Wp p.1 ω p.2 - Wm p.1 ω p.2 :=
            funext (hpoint_sub ω)
          rw [hsub]
          exact integral_sub (hWp_xi_int ω) (hWm_xi_int ω)
    _ = ∫ ω, (∫ p : ℝ≥0 × S, Wp p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P -
          ∫ ω, (∫ p : ℝ≥0 × S, Wm p.1 ω p.2 ∂singlePointMeasure τ χ ω) ∂P :=
          integral_sub hInt_Wp_xi hInt_Wm_xi
    _ = ∫ ω, (∫ p : ℝ≥0 × S, Wp p.1 ω p.2 ∂η ω) ∂P -
          ∫ ω, (∫ p : ℝ≥0 × S, Wm p.1 ω p.2 ∂η ω) ∂P := by rw [hcomp_p, hcomp_m]
    _ = ∫ ω, ((∫ p : ℝ≥0 × S, Wp p.1 ω p.2 ∂η ω) -
            ∫ p : ℝ≥0 × S, Wm p.1 ω p.2 ∂η ω) ∂P :=
          (integral_sub hInt_Wp_eta hInt_Wm_eta).symm
    _ = ∫ ω, (∫ p : ℝ≥0 × S, W p.1 ω p.2 ∂η ω) ∂P := by
          apply integral_congr_ae
          filter_upwards [hWint] with ω hωint
          have hsub : (fun p : ℝ≥0 × S ↦ W p.1 ω p.2) =
              fun p : ℝ≥0 × S ↦ Wp p.1 ω p.2 - Wm p.1 ω p.2 :=
            funext (hpoint_sub ω)
          rw [hsub, integral_sub hωint.pos_part hωint.neg_part]

/-- If the discounted integrand at the point is integrable, the expected integral of the norm of
its predictable version against the compensator is finite. -/
lemma lintegral_norm_predictableDiscountedIntegrand_lt_top
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) {V : ℝ≥0 → Ω → S → ℝ}
    (hV : IsPredictableOnMarks 𝓕 V)
    (hint : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ V p.1 ω p.2) (ζ ω))
    (hU : Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ χ)) P) :
    ∫⁻ ω, ∫⁻ p : ℝ≥0 × S,
      ENNReal.ofReal ‖predictableDiscountedIntegrand V ζ p.1 ω p.2‖ ∂η ω ∂P < ∞ := by
  let W : ℝ≥0 → Ω → S → ℝ≥0∞ :=
    fun t ω x ↦ ENNReal.ofReal ‖predictableDiscountedIntegrand V ζ t ω x‖
  have hU_pred : IsPredictableOnMarks 𝓕 (predictableDiscountedIntegrand V ζ) :=
    isPredictableOnMarks_predictableDiscountedIntegrand hζ hV
  have hW : IsPredictableOnMarks 𝓕 W :=
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp measurable_id)).comp hU_pred
  change ∫⁻ ω, markedLIntegral W η ω ∂P < ∞
  rw [← lintegral_markedLIntegral_eq_of_isCompensatorMeasure h𝓕 hη hW]
  have hRHS_eq : ∀ᵐ ω ∂P, markedLIntegral W (singlePointMeasure τ χ) ω =
      ENNReal.ofReal ‖{ω | τ ω < ⊤}.indicator
        (valueAtPair (discountedIntegrand V ζ) τ χ) ω‖ := by
    filter_upwards [hint] with ω hω
    have hvaleq : valueAtPair (predictableDiscountedIntegrand V ζ) τ χ ω =
        valueAtPair (discountedIntegrand V ζ) τ χ ω :=
      predictableDiscountedIntegrand_eq_discountedIntegrand hV hω _ _
    unfold markedLIntegral
    rw [lintegral_ofReal_norm_singlePointMeasure hU_pred ω]
    simp only [Set.indicator_apply, hvaleq]
  rw [lintegral_congr_ae hRHS_eq, ← ofReal_integral_eq_lintegral_ofReal hU.norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_lt_top

end Compensation

end Kallenberg.Internal.Discounted
