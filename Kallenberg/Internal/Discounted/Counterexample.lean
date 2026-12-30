/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.Existence
public import Kallenberg.Internal.Discounted.Examples

/-! # Auxiliary results: the counterexample for 10.25 -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Discounted

section CounterexampleHelpers

private noncomputable def fundamentalExampleTau : Bool → WithTop ℝ≥0 :=
  fun b => if b then (1 : ℝ≥0) else ⊤

private noncomputable def fundamentalExampleXi : Bool → Measure (ℝ≥0 × Unit) :=
  singlePointMeasure fundamentalExampleTau fun _ => ()

private noncomputable def fundamentalExampleEta : Bool → Measure (ℝ≥0 × Unit) := fun _ =>
  (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ≥0), ())

private lemma fundamentalExampleXi_true :
    fundamentalExampleXi true = Measure.dirac ((1 : ℝ≥0), ()) := by
  unfold fundamentalExampleXi singlePointMeasure fundamentalExampleTau
  simp

private lemma fundamentalExampleXi_false :
    fundamentalExampleXi false = 0 := by
  unfold fundamentalExampleXi singlePointMeasure fundamentalExampleTau
  simp

private lemma fundamentalExample_integral_eq (f : Bool → ℝ) :
    ∫ ω, f ω ∂twoPointMeasure = 2⁻¹ * f true + 2⁻¹ * f false := by
  change ∫ ω, f ω ∂((2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)) = _
  have h1 : Integrable f (Measure.dirac (true : Bool)) := integrable_dirac (by simp)
  have h2 : Integrable f (Measure.dirac (false : Bool)) := integrable_dirac (by simp)
  rw [integral_smul_measure, integral_add_measure h1 h2, integral_dirac, integral_dirac]
  have hc : (2⁻¹ : ℝ≥0∞).toReal = (2⁻¹ : ℝ) := by norm_num
  rw [hc, smul_eq_mul]
  ring

private lemma fundamentalExample_ae_at_false {Q : Bool → Prop}
    (h : ∀ᵐ ω ∂twoPointMeasure, Q ω) : Q false := by
  rw [ae_iff] at h
  by_contra hQ
  have hsub : ({false} : Set Bool) ⊆ {ω | ¬ Q ω} := by
    intro ω hω
    rw [Set.mem_singleton_iff] at hω
    subst hω
    exact hQ
  have hle : twoPointMeasure {false} ≤ twoPointMeasure {ω | ¬ Q ω} := measure_mono hsub
  rw [twoPointMeasure_singleton_false, h] at hle
  exact (not_le_of_gt (by simp : (0 : ℝ≥0∞) < 2⁻¹)) hle

private lemma fundamentalExampleEta_apply (ω : Bool) :
    fundamentalExampleEta ω = (2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ≥0), ()) := rfl

private lemma fundamentalExampleEta_univ (ω : Bool) :
    fundamentalExampleEta ω Set.univ = 2⁻¹ := by
  rw [fundamentalExampleEta_apply, Measure.smul_apply, smul_eq_mul]
  simp

private lemma fundamentalExampleEta_measure_zero (ω : Bool) :
    fundamentalExampleEta ω ({0} ×ˢ (Set.univ : Set Unit)) = 0 := by
  rw [fundamentalExampleEta_apply, Measure.smul_apply, smul_eq_mul]
  have hmem : ((1 : ℝ≥0), ()) ∉ ({0} ×ˢ (Set.univ : Set Unit) : Set (ℝ≥0 × Unit)) := by simp
  have hzero : Measure.dirac ((1 : ℝ≥0), ()) ({0} ×ˢ (Set.univ : Set Unit)) = 0 := by
    rw [Measure.dirac_apply, Set.indicator_of_notMem hmem]
  rw [hzero, mul_zero]

private lemma fundamentalExampleEta_marked : IsMarkedRandomMeasure fundamentalExampleEta :=
  { measurable := measurable_const
    measure_zero := fundamentalExampleEta_measure_zero
    isBoundedlyFinite := fun ω =>
      ⟨fun B _ => (measure_mono (Set.subset_univ B)).trans_lt (by
        rw [fundamentalExampleEta_univ]
        norm_num)⟩ }

private lemma fundamentalExampleEta_Ioc_univ_apply (t : ℝ≥0) (ω : Bool) :
    fundamentalExampleEta ω (Set.Ioc 0 t ×ˢ (Set.univ : Set Unit)) =
      (2⁻¹ : ℝ≥0∞) * (if (1 : ℝ≥0) ≤ t then (1 : ℝ≥0∞) else 0) := by
  rw [fundamentalExampleEta_apply, Measure.smul_apply, smul_eq_mul,
    dirac_prodMk_unit_Ioc_prod_univ (by norm_num : (0 : ℝ≥0) < 1)]

private lemma fundamentalExampleEta_markProcess_univ (t : ℝ≥0) (ω : Bool) :
    markProcess fundamentalExampleEta Set.univ t ω =
      (2⁻¹ : ℝ) * (if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) := by
  unfold markProcess
  rw [fundamentalExampleEta_Ioc_univ_apply]
  by_cases h : (1 : ℝ≥0) ≤ t
  · simp [h]
  · simp [h]

private lemma fundamentalExampleEta_predictable :
    IsPredictableMeasure twoPointFiltration fundamentalExampleEta := by
  intro B _ hb
  by_cases hmem : () ∈ B
  · have hBuniv : B = Set.univ := by
      ext x; cases x; simp [hmem]
    subst hBuniv
    have hmeas : Measurable fun t : ℝ≥0 =>
        (2⁻¹ : ℝ) * (if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) := by
      have hset : MeasurableSet {t : ℝ≥0 | (1 : ℝ≥0) ≤ t} := measurableSet_Ici
      exact Measurable.mul measurable_const (Measurable.ite hset measurable_const measurable_const)
    have hsp := isStronglyPredictable_of_measurable_time
      (𝓕 := twoPointFiltration) hmeas
    convert hsp using 1
    funext t ω
    exact fundamentalExampleEta_markProcess_univ t ω
  · have hBempty : B = ∅ := by
      ext x; cases x; simp [hmem]
    subst hBempty
    have hzero : markProcess fundamentalExampleEta ∅ = fun _ _ => (0 : ℝ) := by
      funext t ω; unfold markProcess; simp
    have hmeas : Measurable fun _ : ℝ≥0 => (0 : ℝ) := measurable_const
    have hsp := isStronglyPredictable_of_measurable_time
      (𝓕 := twoPointFiltration) hmeas
    rw [hzero]
    exact hsp

private lemma fundamentalExampleEta_gt_eq_zero (ω : Bool) :
    fundamentalExampleEta ω {p : ℝ≥0 × Unit | fundamentalExampleTau ω < p.1} = 0 := by
  rw [fundamentalExampleEta_apply, Measure.smul_apply, smul_eq_mul]
  have hmem : ((1 : ℝ≥0), ()) ∉ {p : ℝ≥0 × Unit | fundamentalExampleTau ω < p.1} := by
    change ¬ fundamentalExampleTau ω < ((1 : ℝ≥0) : WithTop ℝ≥0)
    cases ω with
    | false =>
      rw [show fundamentalExampleTau false = (⊤ : WithTop ℝ≥0) from rfl]
      exact not_lt_of_ge le_top
    | true =>
      rw [show fundamentalExampleTau true = ((1 : ℝ≥0) : WithTop ℝ≥0) from rfl]
      exact lt_irrefl _
  have hzero : Measure.dirac ((1 : ℝ≥0), ()) {p : ℝ≥0 × Unit | fundamentalExampleTau ω < p.1} = 0 := by
    rw [Measure.dirac_apply, Set.indicator_of_notMem hmem]
  rw [hzero, mul_zero]

private lemma fundamentalExample_leftSurvival_eta_one (ω : Bool) :
    leftSurvival fundamentalExampleEta (1 : ℝ≥0) ω = 1 := by
  unfold leftSurvival
  have hmem : ((1 : ℝ≥0), ()) ∉ Set.Iio (1 : ℝ≥0) ×ˢ (Set.univ : Set Unit) := by simp
  have hzero : fundamentalExampleEta ω (Set.Iio (1 : ℝ≥0) ×ˢ (Set.univ : Set Unit)) = 0 := by
    rw [fundamentalExampleEta_apply, Measure.smul_apply, smul_eq_mul]
    have hd : Measure.dirac ((1 : ℝ≥0), ()) (Set.Iio (1 : ℝ≥0) ×ˢ (Set.univ : Set Unit)) = 0 := by
      rw [Measure.dirac_apply, Set.indicator_of_notMem hmem]
    rw [hd, mul_zero]
  rw [hzero]
  norm_num

private lemma fundamentalExample_weightedMeasure_eta (ω : Bool) :
    weightedMeasure (fun t ω _ => (ENNReal.ofReal (leftSurvival fundamentalExampleEta t ω))⁻¹)
      fundamentalExampleEta ω = fundamentalExampleEta ω := by
  rw [weightedMeasure, fundamentalExampleEta_apply, withDensity_smul_measure,
    dirac_withDensity]
  have hleft : leftSurvival fundamentalExampleEta (1 : ℝ≥0) ω = 1 :=
    fundamentalExample_leftSurvival_eta_one ω
  rw [hleft]
  simp

private lemma fundamentalExample_isDiscountedCompensator :
    IsDiscountedCompensator twoPointFiltration twoPointMeasure fundamentalExampleTau
      fundamentalExampleEta fundamentalExampleEta := by
  refine
    { isMarkedRandomMeasure := fundamentalExampleEta_marked
      isPredictableMeasure := fundamentalExampleEta_predictable
      measure_univ_le_one := Eventually.of_forall fun ω => by
        rw [fundamentalExampleEta_univ]
        norm_num
      measure_gt_eq_zero := Eventually.of_forall fun ω => fundamentalExampleEta_gt_eq_zero ω
      ae_eq := Eventually.of_forall fun ω => (fundamentalExample_weightedMeasure_eta ω).symm }

private lemma fundamentalExampleXi_marked : IsMarkedRandomMeasure fundamentalExampleXi := by
  exact isMarkedRandomMeasure_singlePointMeasure
    (τ := fundamentalExampleTau) (χ := fun _ => ())
    (fun ω => by cases ω <;> simp [fundamentalExampleTau])
    (measurable_singlePointMeasure measurable_from_top measurable_const)

private lemma fundamentalExampleXi_markProcess_univ (t : ℝ≥0) (ω : Bool) :
    markProcess fundamentalExampleXi Set.univ t ω =
      if fundamentalExampleTau ω ≤ (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
  cases ω
  · unfold markProcess
    rw [fundamentalExampleXi_false]
    have h : ¬ fundamentalExampleTau false ≤ (t : WithTop ℝ≥0) := by
      rw [show fundamentalExampleTau false = (⊤ : WithTop ℝ≥0) from rfl]
      exact not_le_of_gt (WithTop.coe_lt_top t)
    simp only [Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero]
    rw [ite_eq_right h]
  · unfold markProcess
    rw [fundamentalExampleXi_true, dirac_prodMk_unit_Ioc_prod_univ (by norm_num : (0 : ℝ≥0) < 1)]
    change (if (1 : ℝ≥0) ≤ t then (1 : ℝ≥0∞) else 0).toReal =
      if ((1 : ℝ≥0) : WithTop ℝ≥0) ≤ ((t : ℝ≥0) : WithTop ℝ≥0) then (1 : ℝ) else 0
    simp only [WithTop.coe_le_coe]
    split_ifs <;> simp

private lemma fundamentalExampleXi_adapted :
    IsAdaptedMeasure twoPointFiltration fundamentalExampleXi := by
  intro B _ hb
  by_cases hmem : () ∈ B
  · have hBuniv : B = Set.univ := by
      ext x; cases x; simp [hmem]
    subst hBuniv
    intro t
    by_cases ht : t < 1
    · have hzero : markProcess fundamentalExampleXi Set.univ t = fun _ : Bool => (0 : ℝ) := by
        funext ω
        rw [fundamentalExampleXi_markProcess_univ]
        have h : ¬ fundamentalExampleTau ω ≤ (t : WithTop ℝ≥0) := by
          cases ω with
          | false =>
            rw [show fundamentalExampleTau false = (⊤ : WithTop ℝ≥0) from rfl]
            exact not_le_of_gt (WithTop.coe_lt_top t)
          | true =>
            rw [show fundamentalExampleTau true = ((1 : ℝ≥0) : WithTop ℝ≥0) from rfl,
              WithTop.coe_le_coe]
            exact not_le.mpr ht
        rw [ite_eq_right h]
      rw [hzero]
      exact measurable_const
    · have htop : twoPointFiltration t = (⊤ : MeasurableSpace Bool) := by
        dsimp [twoPointFiltration]
        rw [ite_eq_right ht]
      rw [htop]
      exact measurable_from_top
  · have hBempty : B = ∅ := by
      ext x; cases x; simp [hmem]
    subst hBempty
    intro t
    have hzero : markProcess fundamentalExampleXi ∅ t = fun _ : Bool => (0 : ℝ) := by
      funext ω; unfold markProcess; simp
    rw [hzero]
    exact measurable_const

private lemma fundamentalExample_ENNReal_arith (a : ℝ≥0∞) :
    (2⁻¹ : ℝ≥0∞) * a = (2⁻¹ : ℝ≥0∞) * (2⁻¹ * a) + (2⁻¹ : ℝ≥0∞) * (2⁻¹ * a) := by
  rw [← mul_add, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

private lemma fundamentalExample_isCompensatorMeasure :
    IsCompensatorMeasure twoPointFiltration twoPointMeasure fundamentalExampleXi fundamentalExampleEta := by
  have nodeC10FundExPProb : IsProbabilityMeasure twoPointMeasure := ⟨twoPointMeasure_univ⟩
  have nodeC10FundExRightCont : twoPointFiltration.IsRightContinuous :=
    isRightContinuous_twoPointFiltration
  have hξm := fundamentalExampleXi_marked
  have hadapted := fundamentalExampleXi_adapted
  have hint : IsLocallyIntegrableMeasure twoPointFiltration twoPointMeasure fundamentalExampleXi :=
    isLocallyIntegrableMeasure_singlePointMeasure
      (𝓕 := twoPointFiltration) (P := twoPointMeasure)
  have hηm := fundamentalExampleEta_marked
  have hηpred := fundamentalExampleEta_predictable
  refine (isCompensatorMeasure_iff_lintegral_eq (𝓕 := twoPointFiltration) (P := twoPointMeasure)
    (ξ := fundamentalExampleXi) (η := fundamentalExampleEta) isCompleteFor_twoPointFiltration hξm hadapted hint
    hηm hηpred).mpr ?_
  intro V hV
  have hpair : V ((1 : ℝ≥0)) true () = V ((1 : ℝ≥0)) false () := by
    let f : ℝ≥0 × Bool → ℝ≥0∞ := fun q => V q.1 q.2 ()
    have hf : Measurable[twoPointFiltration.predictable] f := by
      have hmap : Measurable[twoPointFiltration.predictable,
          (twoPointFiltration.predictable).prod (inferInstance : MeasurableSpace Unit)]
          (fun q : ℝ≥0 × Bool => (q, ())) :=
        measurable_id.prodMk measurable_const
      exact hV.comp hmap
    exact predictable_twoPointFiltration_apply_one hf
  have hxi_true : markedLIntegral V fundamentalExampleXi true = V 1 true () := by
    unfold markedLIntegral
    rw [fundamentalExampleXi_true, lintegral_dirac]
  have hxi_false : markedLIntegral V fundamentalExampleXi false = 0 := by
    unfold markedLIntegral
    rw [fundamentalExampleXi_false, lintegral_zero_measure]
  have heta (ω : Bool) : markedLIntegral V fundamentalExampleEta ω = 2⁻¹ * V 1 ω () := by
    unfold markedLIntegral
    rw [fundamentalExampleEta_apply, lintegral_smul_measure, lintegral_dirac]
    simp
  rw [lintegral_twoPointMeasure (fun ω => markedLIntegral V fundamentalExampleXi ω),
    lintegral_twoPointMeasure (fun ω => markedLIntegral V fundamentalExampleEta ω),
    hxi_true, hxi_false, heta true, heta false, hpair]
  simp
  exact fundamentalExample_ENNReal_arith (V ((1 : ℝ≥0)) false ())

private lemma fundamentalExample_isPredictableOnMarks_one :
    IsPredictableOnMarks twoPointFiltration
      (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ)) := by
  unfold IsPredictableOnMarks
  exact measurable_const

private lemma fundamentalExample_integrable_one_eta (ω : Bool) :
    Integrable (fun _ : ℝ≥0 × Unit => (1 : ℝ)) (fundamentalExampleEta ω) := by
  rw [fundamentalExampleEta_apply]
  exact (integrable_dirac (by simp)).smul_measure (by simp)

private lemma fundamentalExample_terminalSurvival_eta (ω : Bool) :
    terminalSurvival fundamentalExampleEta ω = 2⁻¹ := by
  unfold terminalSurvival
  rw [fundamentalExampleEta_univ]
  norm_num

private lemma fundamentalExample_survivalProcess_eta_one (ω : Bool) :
    survivalProcess fundamentalExampleEta (1 : ℝ≥0) ω = 2⁻¹ := by
  unfold survivalProcess
  rw [fundamentalExampleEta_markProcess_univ]
  norm_num

private lemma fundamentalExample_markedIntegral_one_eta_one (ω : Bool) :
    markedIntegral (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ))
      fundamentalExampleEta (1 : ℝ≥0) ω = 2⁻¹ := by
  unfold markedIntegral
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    fundamentalExampleEta_Ioc_univ_apply]
  norm_num

private lemma fundamentalExample_discountedIntegrand_one_eta_one (ω : Bool) :
    discountedIntegrand (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ))
      fundamentalExampleEta (1 : ℝ≥0) ω () = 2 := by
  unfold discountedIntegrand
  rw [fundamentalExample_survivalProcess_eta_one, fundamentalExample_markedIntegral_one_eta_one]
  norm_num

private lemma fundamentalExample_markedIntegral_eta_ge_one {U : ℝ≥0 → Bool → Unit → ℝ}
    {t : ℝ≥0} (ht : (1 : ℝ≥0) ≤ t) (ω : Bool) :
    markedIntegral U fundamentalExampleEta t ω = (2⁻¹ : ℝ) * U 1 ω () := by
  unfold markedIntegral
  have hmem : ((1 : ℝ≥0), ()) ∈ Set.Ioc 0 t ×ˢ (Set.univ : Set Unit) :=
    ⟨⟨by norm_num, ht⟩, trivial⟩
  change ∫ p, U p.1 ω p.2 ∂(((2⁻¹ : ℝ≥0∞) • Measure.dirac ((1 : ℝ≥0), ())).restrict
    (Set.Ioc 0 t ×ˢ (Set.univ : Set Unit))) = (2⁻¹ : ℝ) * U 1 ω ()
  rw [Measure.restrict_smul, restrict_dirac, ite_eq_left hmem,
    integral_smul_measure, integral_dirac, smul_eq_mul]
  norm_num

private lemma fundamentalExample_fundamentalProcess_false_eq_neg_one_of_one_le (t : ℝ≥0) (ht : (1 : ℝ≥0) ≤ t) :
    fundamentalProcess fundamentalExampleTau (fun _ : Bool => ())
      fundamentalExampleEta
      (discountedIntegrand (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ))
        fundamentalExampleEta) t false = -1 := by
  unfold fundamentalProcess
  have hnot : false ∉ {ω : Bool | fundamentalExampleTau ω ≤ (t : WithTop ℝ≥0)} := by
    change ¬ fundamentalExampleTau false ≤ (t : WithTop ℝ≥0)
    rw [show fundamentalExampleTau false = (⊤ : WithTop ℝ≥0) from rfl]
    exact not_le_of_gt (WithTop.coe_lt_top t)
  rw [Set.indicator_of_notMem hnot]
  rw [fundamentalExample_markedIntegral_eta_ge_one ht false]
  rw [fundamentalExample_discountedIntegrand_one_eta_one false]
  norm_num

private lemma fundamentalExample_indicator_valueAtPair_one (ω : Bool) :
    {ω : Bool | fundamentalExampleTau ω < ⊤}.indicator
      (valueAtPair (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ))
        fundamentalExampleTau (fun _ : Bool => ())) ω = if ω then (1 : ℝ) else 0 := by
  cases ω with
  | false =>
    have hnot : false ∉ {ω : Bool | fundamentalExampleTau ω < ⊤} := by
      change ¬ fundamentalExampleTau false < (⊤ : WithTop ℝ≥0)
      rw [show fundamentalExampleTau false = (⊤ : WithTop ℝ≥0) from rfl]
      exact lt_irrefl _
    rw [Set.indicator_of_notMem hnot]
    simp
  | true =>
    have hmem : true ∈ {ω : Bool | fundamentalExampleTau ω < ⊤} := by
      change fundamentalExampleTau true < (⊤ : WithTop ℝ≥0)
      rw [show fundamentalExampleTau true = ((1 : ℝ≥0) : WithTop ℝ≥0) from rfl]
      exact WithTop.coe_lt_top _
    rw [Set.indicator_of_mem hmem]
    unfold valueAtPair
    rw [show fundamentalExampleTau true = ((1 : ℝ≥0) : WithTop ℝ≥0) from rfl, WithTop.untopD_coe]
    simp

private lemma fundamentalExample_indicator_valueAtPair_discountedIntegrand (ω : Bool) :
    {ω : Bool | fundamentalExampleTau ω < ⊤}.indicator
      (valueAtPair (discountedIntegrand (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ))
        fundamentalExampleEta) fundamentalExampleTau (fun _ : Bool => ())) ω = if ω then (2 : ℝ) else 0 := by
  cases ω with
  | false =>
    have hnot : false ∉ {ω : Bool | fundamentalExampleTau ω < ⊤} := by
      change ¬ fundamentalExampleTau false < (⊤ : WithTop ℝ≥0)
      rw [show fundamentalExampleTau false = (⊤ : WithTop ℝ≥0) from rfl]
      exact lt_irrefl _
    rw [Set.indicator_of_notMem hnot]
    simp
  | true =>
    have hmem : true ∈ {ω : Bool | fundamentalExampleTau ω < ⊤} := by
      change fundamentalExampleTau true < (⊤ : WithTop ℝ≥0)
      rw [show fundamentalExampleTau true = ((1 : ℝ≥0) : WithTop ℝ≥0) from rfl]
      exact WithTop.coe_lt_top _
    rw [Set.indicator_of_mem hmem]
    unfold valueAtPair
    rw [show fundamentalExampleTau true = ((1 : ℝ≥0) : WithTop ℝ≥0) from rfl, WithTop.untopD_coe]
    simp [fundamentalExample_discountedIntegrand_one_eta_one true]

private lemma fundamentalExample_integrable_indicator_discountedIntegrand :
    Integrable ({ω : Bool | fundamentalExampleTau ω < ⊤}.indicator
      (valueAtPair (discountedIntegrand (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ))
        fundamentalExampleEta) fundamentalExampleTau (fun _ : Bool => ()))) twoPointMeasure := by
  have hfun : ({ω : Bool | fundamentalExampleTau ω < ⊤}.indicator
      (valueAtPair (discountedIntegrand (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ))
        fundamentalExampleEta) fundamentalExampleTau (fun _ : Bool => ()))) =
      fun ω : Bool => if ω then (2 : ℝ) else 0 := by
    funext ω
    exact fundamentalExample_indicator_valueAtPair_discountedIntegrand ω
  rw [hfun]
  unfold twoPointMeasure
  have hsum : Integrable (fun ω : Bool => if ω then (2 : ℝ) else 0)
      (Measure.dirac true + Measure.dirac false) :=
    (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
  exact hsum.smul_measure (c := (2⁻¹ : ℝ≥0∞)) (by norm_num)

private lemma fundamentalExample_integral_indicator_one :
    ∫ ω, ({ω : Bool | fundamentalExampleTau ω < ⊤}.indicator
      (valueAtPair (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ))
        fundamentalExampleTau (fun _ : Bool => ())) ω) ∂twoPointMeasure = 2⁻¹ := by
  have hfun : (fun ω : Bool => ({ω : Bool | fundamentalExampleTau ω < ⊤}.indicator
      (valueAtPair (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ))
        fundamentalExampleTau (fun _ : Bool => ())) ω)) =
      fun ω : Bool => if ω then (1 : ℝ) else 0 := by
    funext ω
    exact fundamentalExample_indicator_valueAtPair_one ω
  rw [hfun, fundamentalExample_integral_eq]
  norm_num

end CounterexampleHelpers

/-- [kallenberg2021], Proposition 10.25, with `V_{τ, χ}` read as `0` where `τ = ∞`: the limit in (i)
and the zero mean in (ii) fail. -/
theorem exists_fundamentalProcess_not_tendsto_indicator :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 ‹_›)
      (τ : Ω → WithTop ℝ≥0) (η ζ : Ω → Measure (ℝ≥0 × Unit)) (V : ℝ≥0 → Ω → Unit → ℝ),
        𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsCompensatorMeasure 𝓕 P (singlePointMeasure τ fun _ ↦ ()) η ∧
          IsDiscountedCompensator 𝓕 P τ η ζ ∧ IsPredictableOnMarks 𝓕 V ∧
            (∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × Unit ↦ V p.1 ω p.2) (ζ ω)) ∧
              (∀ᵐ ω ∂P, terminalSurvival ζ ω = 0 → ∫ p, V p.1 ω p.2 ∂ζ ω = 0) ∧
                Integrable ({ω | τ ω < ⊤}.indicator (valueAtPair (discountedIntegrand V ζ) τ fun _ ↦ ())) P ∧
                  (¬ ∀ᵐ ω ∂P, Tendsto (fun t ↦ fundamentalProcess τ (fun _ ↦ ()) η (discountedIntegrand V ζ) t ω) atTop
                    (𝓝 ({ω | τ ω < ⊤}.indicator (valueAtPair V τ fun _ ↦ ()) ω))) ∧
                    ∫ ω, {ω | τ ω < ⊤}.indicator (valueAtPair V τ fun _ ↦ ()) ω ∂P = 2⁻¹ := by
  refine ⟨Bool, (⊤ : MeasurableSpace Bool), twoPointMeasure, ⟨twoPointMeasure_univ⟩,
    twoPointFiltration, fundamentalExampleTau, fundamentalExampleEta, fundamentalExampleEta,
    fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ), ?_⟩
  refine ⟨isRightContinuous_twoPointFiltration, isCompleteFor_twoPointFiltration,
    ?_, fundamentalExample_isDiscountedCompensator, fundamentalExample_isPredictableOnMarks_one,
    ?_, ?_, ?_, ?_, ?_⟩
  · change IsCompensatorMeasure twoPointFiltration twoPointMeasure
      fundamentalExampleXi fundamentalExampleEta
    exact fundamentalExample_isCompensatorMeasure
  · exact Eventually.of_forall fun ω => fundamentalExample_integrable_one_eta ω
  · refine Eventually.of_forall fun ω hzero => ?_
    rw [fundamentalExample_terminalSurvival_eta ω] at hzero
    norm_num at hzero
  · exact fundamentalExample_integrable_indicator_discountedIntegrand
  · intro h
    have hfalse := fundamentalExample_ae_at_false
      (Q := fun ω => Tendsto
        (fun t : ℝ≥0 => fundamentalProcess fundamentalExampleTau (fun _ : Bool => ()) fundamentalExampleEta
          (discountedIntegrand (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ))
            fundamentalExampleEta) t ω) atTop
        (𝓝 ({ω : Bool | fundamentalExampleTau ω < ⊤}.indicator
          (valueAtPair (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ))
            fundamentalExampleTau (fun _ : Bool => ())) ω))) h
    have htarget : ({ω : Bool | fundamentalExampleTau ω < ⊤}.indicator
        (valueAtPair (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ))
          fundamentalExampleTau (fun _ : Bool => ()))) false = 0 := by
      rw [fundamentalExample_indicator_valueAtPair_one false]
      rfl
    rw [htarget] at hfalse
    have hev : ∀ᶠ t : ℝ≥0 in atTop,
        fundamentalProcess fundamentalExampleTau (fun _ : Bool => ()) fundamentalExampleEta
          (discountedIntegrand (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ))
            fundamentalExampleEta) t false = -1 :=
      Filter.eventually_atTop.mpr ⟨1, fun t ht => fundamentalExample_fundamentalProcess_false_eq_neg_one_of_one_le t ht⟩
    have hlim : Tendsto
        (fun t : ℝ≥0 => fundamentalProcess fundamentalExampleTau (fun _ : Bool => ()) fundamentalExampleEta
          (discountedIntegrand (fun (_ : ℝ≥0) (_ : Bool) (_ : Unit) => (1 : ℝ))
            fundamentalExampleEta) t false) atTop (𝓝 (-1)) :=
      tendsto_const_nhds.congr' (hev.mono fun _ ht => ht.symm)
    have hzeroeq : (0 : ℝ) = -1 := tendsto_nhds_unique hfalse hlim
    norm_num at hzeroeq
  · exact fundamentalExample_integral_indicator_one

end Kallenberg.Internal.Discounted
