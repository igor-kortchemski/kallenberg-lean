/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.LargeDeviations.StrassenSetScaling
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Auxiliary results: Positive terminal value and change of units

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.TanakaClocks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-- The support of a positive scalar multiple of a measure on `ℝ≥0` is unchanged. -/
private lemma support_smul_of_pos {c : ℝ≥0} (hc : 0 < c) (μ : Measure ℝ≥0) :
    ((c : ℝ≥0∞) • μ).support = μ.support := by
  ext x
  simp only [Measure.mem_support_iff_forall]
  have hc0 : (0 : ℝ≥0∞) < c := by exact_mod_cast hc
  constructor
  · intro h U hU
    have hpos := h U hU
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.mul_pos_iff] at hpos
    exact hpos.2
  · intro h U hU
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.mul_pos_iff]
    exact ⟨hc0, h U hU⟩

namespace ClockRescaling

/-- Scaling an excursion local time by a positive constant scales the excursion law and the
occupation constant by its inverse, keeping the process and the probability space. -/
theorem rescale {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {a : ℝ} {X : Ω → CadlagPath ℝ}
    {ν' : Measure (CadlagPath ℝ)} {c' : ℝ≥0} {L' : ℝ≥0 → Ω → ℝ} {r : ℝ≥0}
    (hL' : IsExcursionLocalTime 𝓕 P a X ν' c' L') (hr : 0 < r)
    {L : ℝ≥0 → Ω → ℝ} (hL : Adapted 𝓕 L)
    (hscale : ∀ᵐ ω ∂P, ∀ t, L t ω = r * L' t ω) :
    IsExcursionLocalTime 𝓕 P a X (r⁻¹ • ν') (r⁻¹ * c') L := by
  refine
    { adapted := hL
      ae_zero := ?_
      ae_monotone := ?_
      ae_continuous := ?_
      ae_support_eq := ?_
      ae_lebesgueNNReal_eq := ?_
      exists_isExcursionPointProcess := ?_ }
  · filter_upwards [hscale, hL'.ae_zero] with ω hsc hz
    rw [hsc 0, hz, mul_zero]
  · filter_upwards [hscale, hL'.ae_monotone] with ω hsc hm
    intro s t hst
    change L s ω ≤ L t ω
    rw [hsc s, hsc t]
    exact mul_le_mul_of_nonneg_left (hm hst) (NNReal.coe_nonneg r)
  · filter_upwards [hscale, hL'.ae_continuous] with ω hsc hc
    simp_rw [hsc]
    exact continuous_const.mul hc
  · filter_upwards [hscale, hL'.ae_monotone, hL'.ae_continuous, hL'.ae_support_eq] with ω hsc hm hc hsupp
    have hpath : pathMeasure (fun t => L t ω) = (r : ℝ≥0∞) • pathMeasure (fun t => L' t ω) := by
      have hfun : (fun t => L t ω) = fun t => (r : ℝ) * L' t ω := funext hsc
      rw [hfun, Kallenberg.Internal.StochasticCalculus.pathMeasure_const_mul hm hc.isRightContinuous (NNReal.coe_nonneg r),
        ENNReal.ofReal_coe_nnreal]
    rw [hpath, support_smul_of_pos hr, hsupp]
  · filter_upwards [hscale, hL'.ae_lebesgueNNReal_eq] with ω hsc hocc
    intro t
    rw [hocc t, hsc t]
    congr 1
    have hrr : (r : ℝ)⁻¹ * (r : ℝ) = 1 := by
      exact inv_mul_cancel₀ (by exact_mod_cast hr.ne')
    rw [NNReal.coe_mul]
    calc
      (c' : ℝ) * L' t ω = ((r : ℝ)⁻¹ * (r : ℝ)) * ((c' : ℝ) * L' t ω) := by rw [hrr, one_mul]
      _ = (r : ℝ)⁻¹ * (c' : ℝ) * ((r : ℝ) * L' t ω) := by ring
  · obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hL'.exists_isExcursionPointProcess
    have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
    have : SigmaFinite ν' := hξ.sigmaFinite
    let g : ℝ≥0 × CadlagPath ℝ → ℝ≥0 × CadlagPath ℝ := Prod.map (fun s : ℝ≥0 => r * s) id
    have hg_meas : Measurable g := (measurable_const_mul r).prodMap measurable_id
    have hmap : (lebesgueNNReal.prod ν').map g = lebesgueNNReal.prod (r⁻¹ • ν') := by
      calc
        (lebesgueNNReal.prod ν').map g
            = (lebesgueNNReal.map (fun s : ℝ≥0 => r * s)).prod (ν'.map id) :=
              (Measure.map_prod_map lebesgueNNReal ν' (measurable_const_mul r) measurable_id).symm
        _ = (((r⁻¹ : ℝ≥0) : ℝ≥0∞) • lebesgueNNReal).prod ν' := by
              rw [Kallenberg.Internal.LargeDeviations.lebesgueNNReal_map_const_mul_left hr, Measure.map_id]
        _ = lebesgueNNReal.prod (r⁻¹ • ν') := by
              rw [Measure.coe_nnreal_smul, Measure.prod_smul_left, Measure.prod_smul_right]
    have : SigmaFinite ((lebesgueNNReal.prod ν').map g) := by
      rw [hmap]
      infer_instance
    have hpois : IsPoissonProcess (fun ω => (ξ ω).map g) (lebesgueNNReal.prod (r⁻¹ • ν')) P' := by
      have h := Kallenberg.Internal.PointProcesses.isPoissonProcess_map_of_measurable (g := g) hg_meas hξ.isPoissonProcess
      rwa [hmap] at h
    refine ⟨Ω', m', P', π, fun ω => (ξ ω).map g, ?_⟩
    refine ⟨hξ.measurePreserving, hξ.surjective, ?_, hpois, ?_⟩
    · infer_instance
    · filter_upwards [hξ.ae_restrict_eq, hξ.measurePreserving.quasiMeasurePreserving.ae hscale]
        with ω hξω hscω
      have hterm : terminalValue L (π ω) = (r : ℝ≥0∞) * terminalValue L' (π ω) := by
        unfold terminalValue
        calc
          (⨆ t, ENNReal.ofReal (L t (π ω)))
              = ⨆ t, (r : ℝ≥0∞) * ENNReal.ofReal (L' t (π ω)) := by
                refine iSup_congr fun t => ?_
                rw [hscω t, ENNReal.ofReal_mul (NNReal.coe_nonneg r), ENNReal.ofReal_coe_nnreal]
          _ = (r : ℝ≥0∞) * ⨆ t, ENNReal.ofReal (L' t (π ω)) := (ENNReal.mul_iSup _ _).symm
      have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
      have hrt : (r : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
      have hpre : g ⁻¹' ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ terminalValue L (π ω)} ×ˢ Set.univ) =
          {s : ℝ≥0 | (s : ℝ≥0∞) ≤ terminalValue L' (π ω)} ×ˢ Set.univ := by
        ext p
        rcases p with ⟨s, w⟩
        simp only [g, Prod.map_apply, id_eq, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ,
          and_true]
        rw [hterm, ENNReal.coe_mul, ENNReal.mul_le_mul_iff_right hr0 hrt]
      have hI_meas : MeasurableSet ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ terminalValue L (π ω)} ×ˢ
          (Set.univ : Set (CadlagPath ℝ))) :=
        (measurableSet_le measurable_coe_nnreal_ennreal measurable_const).prod MeasurableSet.univ
      have hstep1 : ((ξ ω).map g).restrict ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ terminalValue L (π ω)} ×ˢ Set.univ) =
          ((ξ ω).restrict ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ terminalValue L' (π ω)} ×ˢ Set.univ)).map g := by
        rw [Measure.restrict_map (μ := ξ ω) hg_meas hI_meas, hpre]
      rw [hstep1, hξω]
      ext S hS
      rw [Measure.map_apply hg_meas hS]
      simp only [CadlagPath.excursionPointMeasure]
      rw [Measure.sum_apply _ (hg_meas hS), Measure.sum_apply _ hS]
      refine tsum_congr fun s => ?_
      have htoNN : (r * (L' (s : ℝ≥0) (π ω)).toNNReal : ℝ≥0) = (L (s : ℝ≥0) (π ω)).toNNReal := by
        rw [hscω (s : ℝ≥0), Real.toNNReal_mul (NNReal.coe_nonneg r), Real.toNNReal_coe]
      have hpoint : g ((L' (s : ℝ≥0) (π ω)).toNNReal, (X (π ω)).excursionFrom a s) =
          ((L (s : ℝ≥0) (π ω)).toNNReal, (X (π ω)).excursionFrom a s) := by
        simp only [g, Prod.map_apply, id_eq, htoNN]
      rw [Measure.dirac_apply' _ (hg_meas hS), Measure.dirac_apply' _ hS]
      classical
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_preimage]
      rw [hpoint]

end ClockRescaling

section TerminalValue

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {a : ℝ} {X : Ω → CadlagPath ℝ} {L : ℝ≥0 → Ω → ℝ}

/-- Check of the hypothesis of Proposition 29.14: an excursion local time started at the state is
almost surely not `0`. -/
theorem ae_terminalValue_pos_of_isExcursionLocalTime (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath ℝ)} {c : ℝ≥0}
    (hL : IsExcursionLocalTime 𝓕 P a X ν c L) : ∀ᵐ ω ∂P, 0 < terminalValue L ω := by
  have _ : IsProbabilityMeasure P := inferInstance
  filter_upwards [h0, hL.ae_zero, hL.ae_monotone, hL.ae_continuous, hL.ae_support_eq]
    with ω h0ω hzero hmono hcont hsupp
  have hmem0 : (0 : ℝ≥0) ∈ (pathMeasure fun t => L t ω).support := by
    rw [hsupp]
    exact subset_closure (show (0 : ℝ≥0) ∈ (X ω).timesAt a from h0ω)
  have hpos_Iio : 0 < pathMeasure (fun t => L t ω) (Set.Iio 1) :=
    (Measure.mem_support_iff_forall 0).1 hmem0 (Set.Iio 1) (isOpen_Iio.mem_nhds (by simp))
  have hpos_Ioc : 0 < pathMeasure (fun t => L t ω) (Set.Ioc 0 1) := by
    have hsub : Set.Iio (1 : ℝ≥0) ⊆ ({0} ∪ Set.Ioc 0 1) := by
      intro s hs
      rcases eq_or_ne s 0 with rfl | hs0
      · exact Or.inl rfl
      · exact Or.inr ⟨pos_iff_ne_zero.mpr hs0, le_of_lt hs⟩
    have hle : pathMeasure (fun t => L t ω) (Set.Iio 1) ≤
        pathMeasure (fun t => L t ω) (Set.Ioc 0 1) := by
      calc
        pathMeasure (fun t => L t ω) (Set.Iio 1)
            ≤ pathMeasure (fun t => L t ω) ({0} ∪ Set.Ioc 0 1) := measure_mono hsub
        _ ≤ pathMeasure (fun t => L t ω) {0} + pathMeasure (fun t => L t ω) (Set.Ioc 0 1) :=
              measure_union_le _ _
        _ = pathMeasure (fun t => L t ω) (Set.Ioc 0 1) := by
              rw [Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero hmono hcont.isRightContinuous, zero_add]
    exact lt_of_lt_of_le hpos_Iio hle
  have hspec := (Kallenberg.Internal.Compensator.pathMeasure_spec hmono hcont.isRightContinuous).1 0 1
  rw [hspec, hzero, sub_zero] at hpos_Ioc
  have hL1 : 0 < L 1 ω := ENNReal.ofReal_pos.mp hpos_Ioc
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hL1) (le_iSup (fun t => ENNReal.ofReal (L t ω)) 1)

end TerminalValue

end Kallenberg.Internal.LocalTime
