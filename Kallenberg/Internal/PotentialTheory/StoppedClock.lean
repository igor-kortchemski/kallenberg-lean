/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.LocalTime.ProgressiveAdditiveVersions
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.Process.Indistinguishable

import Kallenberg.Internal.LocalTime.RegularAdditiveVersions
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Compensator.PredictableTimes
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness
import Kallenberg.Internal.LevyProcesses.RationalTimes
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Process.Adapted

/-! # Auxiliary results: Progressive clocks and restriction to smaller domains

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.KilledFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.StoppedClock

private lemma iSup_ofReal_eq_iSup_nnrat_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    (⨆ t : ℝ≥0, ENNReal.ofReal (f t)) = ⨆ q : ℚ≥0, ENNReal.ofReal (f (q : ℝ≥0)) := by
  apply le_antisymm
  · refine iSup_le fun t => ?_
    have ht : t ∈ closure (Set.range (fun q : ℚ≥0 => (q : ℝ≥0))) := by
      rw [Kallenberg.Internal.LevyProcesses.denseRange_nnratCast.closure_eq]
      trivial
    have hft : f t ∈ closure (f '' Set.range (fun q : ℚ≥0 => (q : ℝ≥0))) :=
      image_closure_subset_closure_image hf ⟨t, ht, rfl⟩
    have hof : ENNReal.ofReal (f t) ∈
        closure (ENNReal.ofReal '' (f '' Set.range (fun q : ℚ≥0 => (q : ℝ≥0)))) :=
      image_closure_subset_closure_image ENNReal.continuous_ofReal ⟨f t, hft, rfl⟩
    have hsub : ENNReal.ofReal '' (f '' Set.range (fun q : ℚ≥0 => (q : ℝ≥0))) ⊆
        Set.Iic (⨆ q : ℚ≥0, ENNReal.ofReal (f (q : ℝ≥0))) := by
      rintro x ⟨_, ⟨_, ⟨q, rfl⟩, rfl⟩, rfl⟩
      exact le_iSup (fun q : ℚ≥0 => ENNReal.ofReal (f (q : ℝ≥0))) q
    exact (closure_minimal hsub isClosed_Iic) hof
  · refine iSup_le fun q => ?_
    exact le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (f t)) (q : ℝ≥0)

private lemma aemeasurable_terminalValue_stoppedProcess_leftVersion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : ℝ≥0 → Ω → ℝ} (ha : ∀ t, Measurable (A t))
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) (σ : Ω → WithTop ℝ≥0) (hσ : Measurable σ) :
    AEMeasurable (fun ω ↦ terminalValue (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) σ) ω) P := by
  let 𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω› := ⊤
  have hAdapted : Adapted 𝓕 A := fun t => by
    change Measurable[‹MeasurableSpace Ω›] (A t)
    exact ha t
  have hProg : IsProgressive 𝓕 (Kallenberg.Internal.LocalTime.leftVersion A) :=
    Kallenberg.Internal.LocalTime.isProgressive_leftVersion hAdapted
  have hUncurry : Measurable fun p : ℝ≥0 × Ω => Kallenberg.Internal.LocalTime.leftVersion A p.1 p.2 :=
    Kallenberg.Internal.LocalTime.measurable_uncurry_of_isProgressive hProg
  have hTerm (q : ℝ≥0) :
      Measurable fun ω ↦ ENNReal.ofReal (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) σ q ω) := by
    have hmin : Measurable fun ω : Ω => (min (q : WithTop ℝ≥0) (σ ω)).untopA :=
      (measurable_const.min hσ).untopA
    have hg : Measurable fun ω : Ω => (((min (q : WithTop ℝ≥0) (σ ω)).untopA), ω) :=
      hmin.prodMk measurable_id
    have hcomp : Measurable fun ω : Ω =>
        Kallenberg.Internal.LocalTime.leftVersion A ((min (q : WithTop ℝ≥0) (σ ω)).untopA) ω :=
      @Measurable.comp Ω (ℝ≥0 × Ω) ℝ _ _ _
        (fun p : ℝ≥0 × Ω => Kallenberg.Internal.LocalTime.leftVersion A p.1 p.2)
        (fun ω : Ω => (((min (q : WithTop ℝ≥0) (σ ω)).untopA), ω)) hUncurry hg
    change Measurable fun ω : Ω => ENNReal.ofReal
      (Kallenberg.Internal.LocalTime.leftVersion A ((min (q : WithTop ℝ≥0) (σ ω)).untopA) ω)
    exact @Measurable.comp Ω ℝ ℝ≥0∞ _ _ _
      (fun x : ℝ => ENNReal.ofReal x)
      (fun ω : Ω => Kallenberg.Internal.LocalTime.leftVersion A ((min (q : WithTop ℝ≥0) (σ ω)).untopA) ω)
      ENNReal.measurable_ofReal hcomp
  let F : Ω → ℝ≥0∞ := fun ω =>
    ⨆ q : ℚ≥0, ENNReal.ofReal
      (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) σ (q : ℝ≥0) ω)
  have hFmeas : Measurable F := Measurable.iSup fun q : ℚ≥0 => hTerm (q : ℝ≥0)
  have hEq : F =ᵐ[P] fun ω ↦ terminalValue (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) σ) ω := by
    filter_upwards [hc] with ω hcont
    have hleft : ∀ t : ℝ≥0, Kallenberg.Internal.LocalTime.leftVersion A t ω = A t ω := fun t =>
      Kallenberg.Internal.LocalTime.leftVersion_eq_of_continuous hcont t
    have hcontLV : Continuous fun t : ℝ≥0 => Kallenberg.Internal.LocalTime.leftVersion A t ω := by
      have hfun : (fun t : ℝ≥0 => Kallenberg.Internal.LocalTime.leftVersion A t ω) = fun t => A t ω :=
        funext hleft
      rw [hfun]
      exact hcont
    have hcontStop : Continuous fun t : ℝ≥0 =>
        stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) σ t ω :=
      Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess hcontLV σ
    have hsup := iSup_ofReal_eq_iSup_nnrat_of_continuous hcontStop
    simp only [terminalValue]
    rw [hsup]
  exact AEMeasurable.congr hFmeas.aemeasurable hEq

private lemma tendsto_terminalValue_stoppedProcess_of_tendsto {Ω : Type*} {A : ℝ≥0 → Ω → ℝ}
    {σ : ℕ → Ω → WithTop ℝ≥0} {ζ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hcont : Continuous fun t ↦ A t ω) (hmono : Monotone fun n ↦ σ n ω)
    (htendsto : Tendsto (fun n ↦ σ n ω) atTop (𝓝 (ζ ω))) :
    Tendsto (fun n ↦ terminalValue (stoppedProcess A (σ n)) ω) atTop
      (𝓝 (terminalValue (stoppedProcess A ζ) ω)) := by
  have hsup : ζ ω = ⨆ n, σ n ω :=
    tendsto_nhds_unique htendsto (tendsto_atTop_iSup hmono)
  have hσle : ∀ n, σ n ω ≤ ζ ω := fun n => by
    rw [hsup]
    exact le_iSup (fun m => σ m ω) n
  have hfmono : Monotone fun n ↦ terminalValue (stoppedProcess A (σ n)) ω :=
    Kallenberg.Internal.StochasticCalculus.monotone_terminalValue_stoppedProcess hmono
  have hfle : ∀ n, terminalValue (stoppedProcess A (σ n)) ω ≤
      terminalValue (stoppedProcess A ζ) ω := by
    intro n
    refine iSup_le fun t => ?_
    let s : ℝ≥0 := (min (t : WithTop ℝ≥0) (σ n ω)).untopA
    have hs_coe : (s : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σ n ω) :=
      Kallenberg.Internal.StochasticCalculus.coe_untopA_min t (σ n ω)
    have hs_le : (s : WithTop ℝ≥0) ≤ ζ ω :=
      hs_coe.le.trans ((min_le_right _ _).trans (hσle n))
    have hs_min : min (s : WithTop ℝ≥0) (ζ ω) = (s : WithTop ℝ≥0) := min_eq_left hs_le
    have hs_untop : (min (s : WithTop ℝ≥0) (ζ ω)).untopA = s := by
      apply WithTop.coe_injective
      rw [Kallenberg.Internal.StochasticCalculus.coe_untopA_min, hs_min]
    have hs_le_σ : (s : WithTop ℝ≥0) ≤ σ n ω := hs_coe.le.trans (min_le_right _ _)
    have hu : ((s : WithTop ℝ≥0)).untopA = s := Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal s
    have hstop : stoppedProcess A (σ n) t ω = stoppedProcess A ζ s ω := by
      simp only [stoppedProcess]
      rw [← hs_coe]
      change A ((s : WithTop ℝ≥0)).untopA ω = A (min (s : WithTop ℝ≥0) (ζ ω)).untopA ω
      rw [hu, hs_untop]
    rw [hstop]
    exact le_iSup (fun u : ℝ≥0 => ENNReal.ofReal (stoppedProcess A ζ u ω)) s
  suffices hF : terminalValue (stoppedProcess A ζ) ω =
      ⨆ n, terminalValue (stoppedProcess A (σ n)) ω by
    have hconv := tendsto_atTop_iSup hfmono
    rwa [← hF] at hconv
  apply le_antisymm
  · refine iSup_le fun t => ?_
    let seq : ℕ → ℝ := fun n => A ((min (t : WithTop ℝ≥0) (σ n ω)).untopA) ω
    have hmin : Tendsto (fun n => min (t : WithTop ℝ≥0) (σ n ω)) atTop
        (𝓝 (min (t : WithTop ℝ≥0) (ζ ω))) :=
      ((continuous_const.min continuous_id).tendsto (ζ ω)).comp htendsto
    have ha : min (t : WithTop ℝ≥0) (ζ ω) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
    have huntop : Tendsto (fun n => (min (t : WithTop ℝ≥0) (σ n ω)).untopA) atTop
        (𝓝 (min (t : WithTop ℝ≥0) (ζ ω)).untopA) :=
      (WithTop.tendsto_untopA ha).comp hmin
    have hlim : Tendsto seq atTop (𝓝 (A ((min (t : WithTop ℝ≥0) (ζ ω)).untopA) ω)) :=
      (hcont.tendsto _).comp huntop
    have hofLim : Tendsto (fun n => ENNReal.ofReal (seq n)) atTop
        (𝓝 (ENNReal.ofReal (A ((min (t : WithTop ℝ≥0) (ζ ω)).untopA) ω))) :=
      ENNReal.continuous_ofReal.tendsto _ |>.comp hlim
    refine le_of_tendsto hofLim (Eventually.of_forall fun n => ?_)
    have hstop : stoppedProcess A (σ n) ((min (t : WithTop ℝ≥0) (σ n ω)).untopA) ω = seq n := by
      simp only [stoppedProcess, seq]
      have hle : (((min (t : WithTop ℝ≥0) (σ n ω)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ σ n ω := by
        rw [Kallenberg.Internal.StochasticCalculus.coe_untopA_min]
        exact min_le_right _ _
      rw [min_eq_left hle, Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal]
    rw [← hstop]
    exact le_trans
      (le_iSup (fun u : ℝ≥0 => ENNReal.ofReal (stoppedProcess A (σ n) u ω))
        ((min (t : WithTop ℝ≥0) (σ n ω)).untopA))
      (le_iSup (fun m => terminalValue (stoppedProcess A (σ m)) ω) n)
  · exact iSup_le hfle

private lemma isKilledAdditiveFunctional_univ_of_isContinuousPathAdditiveFunctional {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A) :
    IsKilledAdditiveFunctional Q Set.univ A := by
  have htop (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
      domainExitTime (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ω = ⊤ := by
    rw [domainExitTime, hittingPos, Set.compl_univ]
    simp only [Set.mem_empty_iff_false, and_false, Set.ofPred_false, Set.image_empty, sInf_empty]
  refine ⟨hA.adapted, fun x => hA.ae_zero x.1, fun x => hA.ae_monotone x.1,
    fun x => hA.ae_continuous x.1, fun x => ?_, fun x s => ?_⟩
  · filter_upwards with ω s t hs hst
    rw [htop ω] at hs
    exact absurd hs (not_le_of_gt (WithTop.coe_lt_top s))
  · filter_upwards [hA.ae_add x.1 s] with ω hω t ht
    rw [htop ω] at ht
    exact hω t ht

/-- Restricting a continuous additive functional killed at the exit from an open set `D` to a
smaller open set `V ⊆ D`: the stopped left version along dyadic times inherits the continuous
additive functional property, and is almost surely equal to the stopped original functional. -/
theorem cut {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (_hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (_hD : IsOpen D)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V) (hs : V ⊆ D)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} (hA : IsKilledAdditiveFunctional Q D A) :
    IsKilledAdditiveFunctional Q V (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (domainExitTime V)) ∧
      ∀ x ∈ V, Indistinguishable (Q x) (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (domainExitTime V)) (stoppedProcess A (domainExitTime V)) := by
  let B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
    stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (domainExitTime V)
  have hB_adapted : Adapted (Filtration.pathRightCont Continuous) B := by
    have hProg : IsProgressive (Filtration.pathRightCont Continuous) (Kallenberg.Internal.LocalTime.leftVersion A) :=
      Kallenberg.Internal.LocalTime.isProgressive_leftVersion hA.adapted
    have hStrong : IsStronglyProgressive (Filtration.pathRightCont Continuous)
        (Kallenberg.Internal.LocalTime.leftVersion A) :=
      hProg.isStronglyProgressive
    have hτ : IsStoppingTime (Filtration.pathRightCont Continuous) (domainExitTime V) :=
      (isTerminalTime_domainExitTime_and_mem_frontier hV).1.isStoppingTime
    exact (hStrong.stronglyAdapted_stoppedProcess hτ).adapted
  have hleft (x : V) :
      ∀ᵐ ω ∂Q (x : EuclideanSpace ℝ (Fin d)), ∀ t : ℝ≥0,
        Kallenberg.Internal.LocalTime.leftVersion A t ω = A t ω := by
    filter_upwards [hA.ae_continuous ⟨x, hs x.2⟩] with ω hω t
    exact Kallenberg.Internal.LocalTime.leftVersion_eq_of_continuous hω t
  have hB_killed : IsKilledAdditiveFunctional Q V B := by
    refine ⟨hB_adapted, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x s => ?_⟩
    · filter_upwards [hleft x, hA.ae_zero ⟨x, hs x.2⟩] with ω hleft hzero
      change stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (domainExitTime V) 0 ω = 0
      rw [Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time]
      exact (hleft 0).trans hzero
    · filter_upwards [hleft x, hA.ae_monotone ⟨x, hs x.2⟩] with ω hleft hmono
      simpa only [B, stoppedProcess, hleft] using
        (Kallenberg.Internal.StochasticCalculus.monotone_stoppedProcess hmono (τ := domainExitTime V))
    · filter_upwards [hleft x, hA.ae_continuous ⟨x, hs x.2⟩] with ω hleft hcont
      simpa only [B, stoppedProcess, hleft] using
        (Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess hcont (domainExitTime V))
    · filter_upwards with ω s t hs hst
      have hmin : min (t : WithTop ℝ≥0) (domainExitTime V ω) =
          min (s : WithTop ℝ≥0) (domainExitTime V ω) := by
        rw [min_eq_right (hs.trans (WithTop.coe_le_coe.2 hst)), min_eq_right hs]
      simp only [B, stoppedProcess, hmin]
    · filter_upwards [hleft x,
        Kallenberg.Internal.LocalTime.regular_shift hA ⟨x, hs x.2⟩ s,
        Eventually.of_forall (fun ω => domainExitTime_le_of_subset hs ω)] with ω hleft hreg hle t hst
      have hsD : (s : WithTop ℝ≥0) < domainExitTime D ω := lt_of_lt_of_le hst hle
      obtain ⟨hshift_reg, hshift_eq⟩ := hreg hsD
      have hleft_shift : ∀ u : ℝ≥0,
          Kallenberg.Internal.LocalTime.leftVersion A u (ContinuousPath.shift s ω) =
            A u (ContinuousPath.shift s ω) := fun u =>
        Kallenberg.Internal.LocalTime.leftVersion_eq_of_continuous hshift_reg.2.2 u
      let r : ℝ≥0 := (min (t : WithTop ℝ≥0) (domainExitTime V (ContinuousPath.shift s ω))).untopA
      have hr_coe : (r : WithTop ℝ≥0) =
          min (t : WithTop ℝ≥0) (domainExitTime V (ContinuousPath.shift s ω)) :=
        Kallenberg.Internal.StochasticCalculus.coe_untopA_min t _
      have hζshift : domainExitTime V ω =
          (s : WithTop ℝ≥0) + domainExitTime V (ContinuousPath.shift s ω) :=
        (isTerminalTime_domainExitTime_and_mem_frontier hV).1.eq_add_shift s ω hst
      have hmin_add : min ((s + t : ℝ≥0) : WithTop ℝ≥0) ((s : WithTop ℝ≥0) + domainExitTime V (ContinuousPath.shift s ω)) =
          (s : WithTop ℝ≥0) + min (t : WithTop ℝ≥0) (domainExitTime V (ContinuousPath.shift s ω)) := by
        rw [WithTop.coe_add]
        exact min_add_add_left _ _ _
      have hmin_st : (min ((s + t : ℝ≥0) : WithTop ℝ≥0) (domainExitTime V ω)).untopA = s + r := by
        apply WithTop.coe_injective
        rw [Kallenberg.Internal.StochasticCalculus.coe_untopA_min, hζshift, hmin_add, ← hr_coe, ← WithTop.coe_add]
      have hmin_s : (min (s : WithTop ℝ≥0) (domainExitTime V ω)).untopA = s := by
        apply WithTop.coe_injective
        rw [Kallenberg.Internal.StochasticCalculus.coe_untopA_min]
        exact min_eq_left hst.le
      simp only [B, stoppedProcess]
      rw [hmin_s, hmin_st, hleft (s + r), hleft s, hleft_shift r]
      have hshift := hshift_eq r
      rw [hshift]
      ring
  refine ⟨hB_killed, fun x hx => ?_⟩
  filter_upwards [hleft ⟨x, hx⟩] with ω hleft t
  simp only [stoppedProcess, hleft]

/-- Restricting a continuous additive functional of Brownian motion without killing to an open set
`V`: the stopped left version along dyadic times is a continuous additive functional killed at the
exit from `V`, and is almost surely equal to the stopped original functional. -/
theorem cutPath {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A) :
    IsKilledAdditiveFunctional Q V (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (domainExitTime V)) ∧
      ∀ x ∈ V, Indistinguishable (Q x) (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (domainExitTime V)) (stoppedProcess A (domainExitTime V)) :=
  cut hQ isOpen_univ hV (Set.subset_univ V)
    (isKilledAdditiveFunctional_univ_of_isContinuousPathAdditiveFunctional hA)

/-- The zero-potential of a continuous additive functional killed at the exit from `D`, evaluated at
a point of `D`, is the integral of its terminal value. -/
theorem total {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (_hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (_hD : IsOpen D)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} (hA : IsKilledAdditiveFunctional Q D A)
    {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ D) :
    additivePotential Q A 0 x = ∫⁻ ω, terminalValue A ω ∂Q x := by
  unfold additivePotential
  refine lintegral_congr_ae ?_
  have hmono_ae : ∀ᵐ ω ∂Q x, Monotone fun t : ℝ≥0 => A t ω := hA.ae_monotone ⟨x, hx⟩
  have hcont_ae : ∀ᵐ ω ∂Q x, Continuous fun t : ℝ≥0 => A t ω := hA.ae_continuous ⟨x, hx⟩
  have hzero_ae : ∀ᵐ ω ∂Q x, A 0 ω = 0 := hA.ae_zero ⟨x, hx⟩
  filter_upwards [hmono_ae, hcont_ae, hzero_ae] with ω hmono hcont hzero
  have hrc : IsRightContinuous fun t : ℝ≥0 => A t ω := hcont.isRightContinuous
  have hspec := Kallenberg.pathMeasure_spec hmono hrc
  have hinner : (fun t : ℝ≥0 => ENNReal.ofReal
      (Real.exp (-(((0 : ℝ≥0) : ℝ) * (t : ℝ))))) = fun _ => (1 : ℝ≥0∞) := by
    funext t
    simp
  rw [hinner, lintegral_one, hspec.2.2]
  have hsub : (fun t : ℝ≥0 => ENNReal.ofReal (A t ω - A 0 ω)) =
      fun t => ENNReal.ofReal (A t ω) := by
    funext t
    rw [hzero, sub_zero]
  rw [hsub]
  rfl

/-- The integrals of the terminal values of a continuous process stopped at a monotone sequence of
times that converges to a limit time converge to the integral at the limit time. -/
theorem limitStops {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℝ≥0 → Ω → ℝ}
    (ha : ∀ t, Measurable (A t)) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    {σ : ℕ → Ω → WithTop ℝ≥0} {ζ : Ω → WithTop ℝ≥0} (hm : ∀ n, Measurable (σ n))
    (hi : ∀ᵐ ω ∂P, Monotone fun n ↦ σ n ω)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n ↦ σ n ω) atTop (𝓝 (ζ ω))) :
    Tendsto (fun n ↦ ∫⁻ ω, terminalValue (stoppedProcess A (σ n)) ω ∂P) atTop
      (𝓝 (∫⁻ ω, terminalValue (stoppedProcess A ζ) ω ∂P)) := by
  have hleft : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Kallenberg.Internal.LocalTime.leftVersion A t ω = A t ω := by
    filter_upwards [hc] with ω hω t
    exact Kallenberg.Internal.LocalTime.leftVersion_eq_of_continuous hω t
  have hAEMeas (n : ℕ) : AEMeasurable (fun ω ↦ terminalValue (stoppedProcess A (σ n)) ω) P := by
    have hleftTerm := aemeasurable_terminalValue_stoppedProcess_leftVersion ha hc (σ n) (hm n)
    have hEq : (fun ω ↦ terminalValue (stoppedProcess A (σ n)) ω) =ᵐ[P]
        (fun ω ↦ terminalValue (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion A) (σ n)) ω) := by
      filter_upwards [hleft] with ω hω
      simp only [terminalValue, stoppedProcess, hω]
    exact AEMeasurable.congr hleftTerm hEq.symm
  have hmono_ae : ∀ᵐ ω ∂P, Monotone fun n ↦ terminalValue (stoppedProcess A (σ n)) ω := by
    filter_upwards [hi] with ω hω
    exact Kallenberg.Internal.StochasticCalculus.monotone_terminalValue_stoppedProcess hω
  have htendsto_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ terminalValue (stoppedProcess A (σ n)) ω) atTop
        (𝓝 (terminalValue (stoppedProcess A ζ) ω)) := by
    filter_upwards [hc, hi, ht] with ω hcont hmono htσ
    exact tendsto_terminalValue_stoppedProcess_of_tendsto hcont hmono htσ
  exact lintegral_tendsto_of_tendsto_of_monotone hAEMeas hmono_ae htendsto_ae

end Kallenberg.Internal.PotentialTheory.StoppedClock
