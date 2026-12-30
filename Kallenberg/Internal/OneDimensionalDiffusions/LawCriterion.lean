/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ForwardClock
public import Kallenberg.Internal.OneDimensionalDiffusions.ReciprocalClock
import all Kallenberg.Internal.OneDimensionalDiffusions.ReciprocalClock -- private `levelClock_strictMono_of_lt_top`
import Kallenberg.Internal.OneDimensionalDiffusions.BackwardClock
import Kallenberg.Internal.OneDimensionalDiffusions.ScalarBracket
import Kallenberg.Internal.OneDimensionalDiffusions.SingularDebut
import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLift
import Kallenberg.Internal.OneDimensionalDiffusions.ClockGrowth
import Kallenberg.Internal.OneDimensionalDiffusions.ClockInverse
import Kallenberg.StochasticCalculus.CovariationChecks
import Kallenberg.Internal.FunctionalConvergence.PathMeasurability
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.JumpProcess.Points

/-! # Auxiliary results: Law determined by the inverse

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.DriftlessEquations`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.LocalTime
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace LawCriterion

/-- Pathwise uniqueness of the inverse clock: if a continuous path `x` and a Brownian path `w` are
related by the bracket identity and the reciprocal-clock identity of `BackwardClock.bound`, and the
clock of `w` jumps to infinity after every visit to the singular set, then `x` is `w` read at the
inverse clock. -/
private lemma eq_invClock_of_bound {σ : ℝ → ℝ} (hσ : Measurable σ)
    (hEq : (reciprocalSquareMeasure σ).singularitySet = {x | σ x = 0})
    {w : ContinuousPath ℝ} (hw : IsOccGood w)
    (hafter : ∀ s t : ℝ≥0, s < t → w.1 s ∈ (reciprocalSquareMeasure σ).singularitySet →
      levelClock (reciprocalSquareMeasure σ) occDensity t w = ∞)
    {x : C(ℝ≥0, Fin 1 → ℝ)}
    (hx : ∀ t : ℝ≥0,
      let c := ∫⁻ s in Set.Ioc 0 t, ‖σ (x s 0)‖ₑ ^ 2 ∂lebesgueNNReal
      c < ∞ ∧ x t 0 = w.1 c.toNNReal ∧
        levelClock (reciprocalSquareMeasure σ) occDensity c.toNNReal w =
          ∫⁻ s in Set.Ioc 0 t, Set.indicator {u : ℝ≥0 | σ (x u 0) ≠ 0} 1 s ∂lebesgueNNReal) :
    ∀ t : ℝ≥0, x t 0 = w.1 ((ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0) := by
  intro t
  let ν := reciprocalSquareMeasure σ
  let c : ℝ≥0 → ℝ≥0∞ := fun t ↦ ∫⁻ s in Set.Ioc 0 t, ‖σ (x s 0)‖ₑ ^ 2 ∂lebesgueNNReal
  let cr : ℝ≥0 → ℝ≥0 := fun t ↦ (c t).toNNReal
  have hc_lt : ∀ t, c t < ∞ := fun t ↦ (hx t).1
  have hcr_coe : ∀ t, (cr t : ℝ≥0∞) = c t := fun t ↦ ENNReal.coe_toNNReal (hc_lt t).ne
  have hxt : ∀ t, x t 0 = w.1 (cr t) := fun t ↦ (hx t).2.1
  have hAle : levelClock ν occDensity (cr t) w ≤ (t : ℝ≥0∞) := by
    rw [(hx t).2.2]
    calc ∫⁻ s in Set.Ioc 0 t, Set.indicator {u : ℝ≥0 | σ (x u 0) ≠ 0} 1 s ∂lebesgueNNReal
        ≤ ∫⁻ s in Set.Ioc 0 t, (1 : ℝ≥0∞) ∂lebesgueNNReal := by
          refine setLIntegral_mono' measurableSet_Ioc ?_
          intro s _
          by_cases h : σ (x s 0) = 0
          · rw [Set.indicator_of_notMem (show s ∉ {u : ℝ≥0 | σ (x u 0) ≠ 0} by simpa using h)]
            simp
          · rw [Set.indicator_of_mem (show s ∈ {u : ℝ≥0 | σ (x u 0) ≠ 0} by simpa using h)]
            simp
      _ = lebesgueNNReal (Set.Ioc 0 t) := by rw [setLIntegral_const, one_mul]
      _ = (t : ℝ≥0∞) := by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp
  have hgt : ∀ r : ℝ≥0, cr t < r → (t : ℝ≥0∞) < levelClock ν occDensity r w := by
    intro r hcrr
    by_cases htop : levelClock ν occDensity r w = ∞
    · rw [htop]
      exact ENNReal.coe_lt_top
    · have hnonzero : ∀ s ∈ Set.Ioc 0 t, σ (x s 0) ≠ 0 := by
        intro s hs
        have hcs_le : c s ≤ c t := by
          refine lintegral_mono_set ?_
          exact Set.Ioc_subset_Ioc_right hs.2
        have hcrs_le : cr s ≤ cr t := by
          rw [← ENNReal.coe_le_coe, hcr_coe, hcr_coe]
          exact hcs_le
        have hcrs_lt : cr s < r := lt_of_le_of_lt hcrs_le hcrr
        have hnotS : w.1 (cr s) ∉ ν.singularitySet := by
          intro hmem
          exact htop (hafter (cr s) r hcrs_lt hmem)
        rw [hxt s]
        rwa [hEq] at hnotS
      have hAt : levelClock ν occDensity (cr t) w = (t : ℝ≥0∞) := by
        rw [(hx t).2.2]
        calc ∫⁻ s in Set.Ioc 0 t, Set.indicator {u : ℝ≥0 | σ (x u 0) ≠ 0} 1 s ∂lebesgueNNReal
            = ∫⁻ s in Set.Ioc 0 t, (1 : ℝ≥0∞) ∂lebesgueNNReal := by
              refine setLIntegral_congr_fun measurableSet_Ioc ?_
              intro s hs
              rw [Set.indicator_of_mem (show s ∈ {u : ℝ≥0 | σ (x u 0) ≠ 0} from hnonzero s hs)]
              simp
          _ = (t : ℝ≥0∞) := by
              rw [setLIntegral_const, one_mul, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp
      have hstrict := ReciprocalClock.levelClock_strictMono_of_lt_top hσ hw (r := cr t) (s := r) hcrr
        (by rw [hAt]; exact ENNReal.coe_lt_top)
      rwa [hAt] at hstrict
  have hinv : ClockInverse.inv ν t w = (cr t : WithTop ℝ≥0) := by
    rw [ClockInverse.eq ν hw t]
    unfold inverseRate debut
    change sInf ((fun p : ℝ≥0 ↦ (p : WithTop ℝ≥0)) ''
      {p : ℝ≥0 | (t : ℝ≥0∞) < levelClock ν occDensity p w}) = (cr t : WithTop ℝ≥0)
    refine le_antisymm ?_ ?_
    · by_contra hlt
      push Not at hlt
      obtain ⟨r, hcrr, hrlt⟩ := WithTop.lt_iff_exists_coe_btwn.1 hlt
      have hrT : (t : ℝ≥0∞) < levelClock ν occDensity r w := hgt r (WithTop.coe_lt_coe.1 hcrr)
      have hmem : (r : WithTop ℝ≥0) ∈ (fun p : ℝ≥0 ↦ (p : WithTop ℝ≥0)) ''
          {p : ℝ≥0 | (t : ℝ≥0∞) < levelClock ν occDensity p w} := ⟨r, hrT, rfl⟩
      exact (not_lt_of_ge (sInf_le hmem)) hrlt
    · refine le_sInf ?_
      rintro _ ⟨r, hrT, rfl⟩
      exact WithTop.coe_le_coe.2 (le_of_not_gt fun hrc =>
        not_lt_of_ge ((ClockGrowth.levelClock_mono ν hw (le_of_lt hrc)).trans hAle) hrT)
  have hval : (ClockInverse.inv ν t w).untopD 0 = cr t := by
    rw [hinv, WithTop.untopD_coe]
  rw [hval, hxt t]

/-- The path read at the inverse of the reciprocal-square clock is almost surely measurable with
respect to a Brownian mixture. -/
private lemma aemeasurable_invClockPath {σ : ℝ → ℝ} (hσ : Measurable σ)
    (h : (reciprocalSquareMeasure σ).singularitySet ⊆ {x | σ x = 0})
    {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    AEMeasurable (fun w : ContinuousPath ℝ ↦
      ContinuousMap.ofPath (fun t (_ : Fin 1) ↦
        w.1 ((ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0))) (μ.bind W) := by
  refine Kallenberg.Internal.FunctionalConvergence.aemeasurable_continuousMap_of_eval fun t => ?_
  refine AEMeasurable.of_eval fun i => ?_
  have hcont : ∀ᵐ w ∂μ.bind W, Continuous fun s : ℝ≥0 ↦
      (ClockInverse.inv (reciprocalSquareMeasure σ) s w).untopD 0 := by
    filter_upwards [ReciprocalClock.change hσ h hW μ] with w hw
    exact hw.2.1
  have hcongr : (fun w : ContinuousPath ℝ ↦
      ContinuousMap.ofPath (fun s (_ : Fin 1) ↦
        w.1 ((ClockInverse.inv (reciprocalSquareMeasure σ) s w).untopD 0)) t i) =ᵐ[μ.bind W]
      fun w : ContinuousPath ℝ ↦
        w.1 ((ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0) := by
    filter_upwards [hcont] with w hw
    have hcont' : Continuous fun s : ℝ≥0 => fun _ : Fin 1 ↦
        w.1 ((ClockInverse.inv (reciprocalSquareMeasure σ) s w).untopD 0) :=
      continuous_pi fun _ => w.2.comp hw
    simp [ContinuousMap.ofPath, hcont']
  have hmeas : Measurable fun w : ContinuousPath ℝ ↦
      w.1 ((ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0) := by
    have hstop := ClockInverse.stop (reciprocalSquareMeasure σ) t
    have hmeas_inv : Measurable (ClockInverse.inv (reciprocalSquareMeasure σ) t) :=
      (Kallenberg.measurable_ambientSpace hstop).mono (fun _ hA => hA.1) le_rfl
    have hmeas_time : Measurable fun w : ContinuousPath ℝ ↦
        (ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0 :=
      hmeas_inv.untopD 0
    exact measurable_continuousPath_eval_time hmeas_time
  exact (aemeasurable_congr hcongr).2 hmeas.aemeasurable

/-- A weak solution law of the scalar driftless equation is determined by its initial law and by a
Brownian family: it is the law of the Brownian path read at the inverse of its reciprocal-square
clock. -/
private lemma map_eq_of_isWeakSolutionLaw {σ : ℝ → ℝ} (hσ : Measurable σ)
    (hEq : (reciprocalSquareMeasure σ).singularitySet = {x | σ x = 0})
    {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W)
    {μ : Measure (Fin 1 → ℝ)} [IsProbabilityMeasure μ]
    {Q : Measure C(ℝ≥0, Fin 1 → ℝ)}
    (hQ : IsWeakSolutionLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) Q)
    (hQμ : Q.map (fun x ↦ x 0) = μ) :
    Q = ((μ.map (fun y : Fin 1 → ℝ ↦ y 0)).bind W).map
      (fun w : ContinuousPath ℝ ↦ ContinuousMap.ofPath
        (fun t (_ : Fin 1) ↦ w.1 ((ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0))) := by
  let ν := reciprocalSquareMeasure σ
  let Φ : ContinuousPath ℝ → C(ℝ≥0, Fin 1 → ℝ) := fun w ↦
    ContinuousMap.ofPath (fun t (_ : Fin 1) ↦ w.1 ((ClockInverse.inv ν t w).untopD 0))
  have hQprob : IsProbabilityMeasure Q := by
    obtain ⟨Ω, m, P, 𝓕, B, X, hP, -, hmap⟩ := hQ
    rw [← hmap]
    infer_instance
  have hQx : IsProbabilityMeasure (Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0)) := inferInstance
  obtain ⟨-, R, hRfst, hRsnd, hbound⟩ := BackwardClock.bound hQ hW
  have hgoodR : ∀ᵐ p ∂R, IsOccGood p.2 := by
    refine ae_of_ae_map measurable_snd.aemeasurable ?_
    rw [hRsnd]
    exact BrownianLift.good (W := W) hW (Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0))
  let AfterHit : ContinuousPath ℝ → Prop := fun w ↦ ∀ s t : ℝ≥0, s < t →
    w.1 s ∈ ν.singularitySet → levelClock ν occDensity t w = ∞
  have hafterW : ∀ᵐ w ∂(Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0)).bind W, AfterHit w :=
    SingularDebut.mixture (W := W) hW ν (Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0))
  have hafterR : ∀ᵐ p ∂R, AfterHit p.2 := by
    refine ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable ?_
    rw [hRsnd]
    exact hafterW
  let ContInv : ContinuousPath ℝ → Prop := fun w ↦
    Continuous fun t : ℝ≥0 ↦ (ClockInverse.inv ν t w).untopD 0
  have hcontW : ∀ᵐ w ∂(Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0)).bind W, ContInv w := by
    filter_upwards [ReciprocalClock.change hσ hEq.subset hW
      (Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0))] with w hw
    exact hw.2.1
  have hcontR : ∀ᵐ p ∂R, ContInv p.2 := by
    refine ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable ?_
    rw [hRsnd]
    exact hcontW
  have hpath : ∀ᵐ p ∂R, p.1 = Φ p.2 := by
    filter_upwards [hbound, hgoodR, hafterR, hcontR] with p hp hgood hafter hcont
    ext t i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hcont' : Continuous fun s : ℝ≥0 => fun _ : Fin 1 ↦
        p.2.1 ((ClockInverse.inv ν s p.2).untopD 0) :=
      continuous_pi fun _ => p.2.2.comp hcont
    have hof : (ContinuousMap.ofPath (fun s (_ : Fin 1) ↦
        p.2.1 ((ClockInverse.inv ν s p.2).untopD 0))) t 0 =
        p.2.1 ((ClockInverse.inv ν t p.2).untopD 0) := by
      rw [ContinuousMap.ofPath, dite_eq_left hcont']
      rfl
    rw [hof]
    exact eq_invClock_of_bound hσ hEq hgood hafter hp t
  have hΦmeas : AEMeasurable Φ ((Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0)).bind W) :=
    aemeasurable_invClockPath hσ hEq.subset hW (Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0))
  have hmap1 : Q = (R.map Prod.snd).map Φ := by
    rw [← hRfst]
    rw [Measure.map_congr hpath]
    exact (AEMeasurable.map_map_of_aemeasurable (by rwa [hRsnd]) measurable_snd.aemeasurable).symm
  have hQmap0 : Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0) = μ.map (fun y : Fin 1 → ℝ ↦ y 0) := by
    rw [show (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0) =
      (fun y : Fin 1 → ℝ ↦ y 0) ∘ (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0) from rfl]
    rw [← Measure.map_map (measurable_pi_apply 0) (ContinuousMap.measurable_eval 0), hQμ]
  have hRmap : (R.map Prod.snd).map Φ =
      ((μ.map (fun y : Fin 1 → ℝ ↦ y 0)).bind W).map Φ := by
    rw [hRsnd, hQmap0]
  exact hmap1.trans hRmap

/-- The constant path at a zero of `σ` is a weak solution law of the scalar driftless equation, with
initial law the unit mass at the zero. -/
private lemma constantWeakSolutionLaw {σ : ℝ → ℝ} (hσ : Measurable σ) {x : ℝ} (hx : σ x = 0) :
    ∃ Q : Measure C(ℝ≥0, Fin 1 → ℝ),
      IsWeakSolutionLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) Q ∧
      Q.map (fun z : C(ℝ≥0, Fin 1 → ℝ) ↦ z 0) = Measure.dirac (fun _ : Fin 1 ↦ x) ∧
      Q {z | ∀ t : ℝ≥0, z t 0 = x} = 1 := by
  let Xconst : C(ℝ≥0, Fin 1 → ℝ) := ContinuousMap.const ℝ≥0 (fun _ : Fin 1 ↦ x)
  let X : PUnit.{1} → C(ℝ≥0, Fin 1 → ℝ) := fun _ ↦ Xconst
  let P : Measure PUnit.{1} := Measure.dirac PUnit.unit
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace PUnit.{1}) :=
    Filtration.const ℝ≥0 inferInstance le_rfl
  have hrc : 𝓕.IsRightContinuous := ⟨fun t A hA => 𝓕.rightCont.le t A hA⟩
  have hcomplete : 𝓕.IsCompleteFor P :=
    ⟨⟨fun s _ => by change MeasurableSet[(⊤ : MeasurableSpace PUnit.{1})] s; exact trivial⟩,
      fun t A _ => by change MeasurableSet[(⊤ : MeasurableSpace PUnit.{1})] A; exact trivial⟩
  have hPprob : IsProbabilityMeasure P := inferInstance
  have hFrc : 𝓕.IsRightContinuous := hrc
  have ha : Adapted 𝓕 (fun t w => X w t) := fun _ => measurable_const
  have hf : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖σ (X w s 0)‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by
    filter_upwards with w t
    have h0 : (fun s : ℝ≥0 => ‖σ (X w s 0)‖ₑ ^ 2) = fun _ => 0 := by
      funext s
      simp [X, Xconst, hx]
    rw [h0, lintegral_zero]
    exact ENNReal.zero_lt_top
  have hm : IsContinuousLocalMartingale 𝓕 P (fun t w => X w t 0 - X w 0 0) := by
    have hzero : IsContinuousLocalMartingale 𝓕 P (fun _ : ℝ≥0 => fun _ : PUnit.{1} => (0 : ℝ)) :=
      (isCovariation_const (𝓕 := 𝓕) (P := P) (ξ := fun _ : PUnit.{1} => (0 : ℝ)) measurable_const).1
    refine StochasticCalculus.IsContinuousLocalMartingale.congr hcomplete hzero (.of_forall fun w t => ?_)
    simp [X, Xconst]
  have hq : IsCovariation 𝓕 P (fun t w => X w t 0 - X w 0 0) (fun t w => X w t 0 - X w 0 0)
      (fun t w => ∫ s in Set.Ioc 0 t, σ (X w s 0) ^ 2 ∂lebesgueNNReal) := by
    have hconst : IsCovariation 𝓕 P (fun _ : ℝ≥0 => fun _ : PUnit.{1} => (0 : ℝ))
        (fun _ : ℝ≥0 => fun _ : PUnit.{1} => (0 : ℝ)) (fun _ _ => (0 : ℝ)) :=
      (isCovariation_const (𝓕 := 𝓕) (P := P) (ξ := fun _ : PUnit.{1} => (0 : ℝ)) measurable_const).2.1
    refine StochasticCalculus.IsCovariation.congr hcomplete hconst
      (.of_forall fun w t => ?_) (.of_forall fun w t => ?_) (.of_forall fun w t => ?_)
    · simp [X, Xconst]
    · simp [X, Xconst]
    · have h0 : (fun s : ℝ≥0 => σ (X w s 0) ^ 2) = fun _ => 0 := by
        funext s
        simp [X, Xconst, hx]
      simp [h0]
  have hweak : IsWeakSolutionLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) (P.map X) :=
    ScalarBracket.weak (F := 𝓕) hcomplete hσ ha hf hm hq
  have hPeq : P.map X = Measure.dirac Xconst := by
    rw [show P = Measure.dirac PUnit.unit from rfl, Measure.map_dirac' measurable_const PUnit.unit]
  refine ⟨P.map X, hweak, ?_, ?_⟩
  · rw [hPeq, Measure.map_dirac' (ContinuousMap.measurable_eval 0)]
    rfl
  · rw [hPeq]
    exact Measure.dirac_apply_of_mem (by intro t; rfl)

end LawCriterion

/-- [kallenberg2021], Theorem 33.1 (ii) (Engelbert and Schmidt): suppose that `S_σ ⊆ N_σ`, so that
weak existence holds for every initial law. Then uniqueness in law holds for the equation
`dX = σ(X) dB` and every initial law iff `S_σ = N_σ`. -/
theorem forall_uniquenessInLaw_iff_singularitySet_eq {σ : ℝ → ℝ} (hσ : Measurable σ)
    (h : (reciprocalSquareMeasure σ).singularitySet ⊆ {x | σ x = 0}) :
    (∀ μ : Measure (Fin 1 → ℝ), IsProbabilityMeasure μ → UniquenessInLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) μ) ↔
      (reciprocalSquareMeasure σ).singularitySet = {x | σ x = 0} := by
  constructor
  · intro huniq
    refine Set.Subset.antisymm h ?_
    intro x hxN
    by_contra hxS
    obtain ⟨W, hW⟩ := Internal.LocalTime.exists_isRealBrownianFamily
    obtain ⟨Q1, hQ1, hQ1μ, hQ1zero⟩ :=
      ForwardClock.build hσ h hW (Measure.dirac (fun _ : Fin 1 ↦ x))
    have hQ1const : Q1 {z | ∀ t : ℝ≥0, z t 0 = x} = 0 :=
      hQ1zero x rfl hxS
    obtain ⟨Q2, hQ2, hQ2μ, hQ2const⟩ := LawCriterion.constantWeakSolutionLaw hσ hxN
    have heq := huniq (Measure.dirac (fun _ : Fin 1 ↦ x)) inferInstance
      Q1 Q2 hQ1 hQ2 hQ1μ hQ2μ
    rw [heq] at hQ1const
    rw [hQ2const] at hQ1const
    exact one_ne_zero hQ1const
  · intro hEq μ hμ Q Q' hQ hQ' hQμ hQ'μ
    obtain ⟨W, hW⟩ := Internal.LocalTime.exists_isRealBrownianFamily
    have h1 := LawCriterion.map_eq_of_isWeakSolutionLaw hσ hEq hW hQ hQμ
    have h2 := LawCriterion.map_eq_of_isWeakSolutionLaw hσ hEq hW hQ' hQ'μ
    exact h1.trans h2.symm

end Kallenberg.Internal.OneDimensionalDiffusions
