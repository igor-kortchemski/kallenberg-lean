/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.ClockPatching
public import Kallenberg.Internal.PotentialTheory.GreenFiniteness
public import Kallenberg.Internal.PotentialTheory.InducedUniqueness
public import Kallenberg.Internal.PotentialTheory.TotalRevuz
public import Kallenberg.Internal.PotentialTheory.VisitSupport
public import Kallenberg.Internal.PotentialTheory.BoundedDirichletUniqueness
-- `import all` for the private `openExhaustion`, `openExhaustion_spec`
import all Kallenberg.Internal.PotentialTheory.BoundedDirichletUniqueness
import Kallenberg.LocalTime.RevuzMeasures
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Basic.ENNReal.Operations

/-! # Auxiliary results: Spatial identification by restriction

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.RevuzRecovery

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {ν : Measure (EuclideanSpace ℝ (Fin d))}

private lemma hasBoundedGreenPotentials_restrict
    (hν : HasBoundedGreenPotentials Q ν) (S : Set (EuclideanSpace ℝ (Fin d))) :
    HasBoundedGreenPotentials Q (ν.restrict S) := by
  intro D hD hDb
  obtain ⟨C, hC⟩ := hν D hD hDb
  refine ⟨C, fun x hx => ?_⟩
  calc greenPotential Q D (ν.restrict S) x
      = ∫⁻ y, greenFunction Q D x y ∂(ν.restrict S) := rfl
    _ ≤ ∫⁻ y, greenFunction Q D x y ∂ν := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = greenPotential Q D ν x := rfl
    _ ≤ C := hC x hx

private lemma greenPotential_restrict_add_restrict_compl
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (D : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    greenPotential Q D (ν.restrict S) x + greenPotential Q D (ν.restrict Sᶜ) x =
      greenPotential Q D ν x := by
  have h := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
    ∫⁻ y, greenFunction Q D x y ∂μ) (Measure.restrict_add_restrict_compl hS (μ := ν))
  change (∫⁻ y, greenFunction Q D x y ∂(ν.restrict S)) +
      (∫⁻ y, greenFunction Q D x y ∂(ν.restrict Sᶜ)) = ∫⁻ y, greenFunction Q D x y ∂ν
  rw [← lintegral_add_measure, ← h]

private lemma nonneg_stoppedProcess_of_monotone_zero {A : ℝ≥0 → ℝ} (hmono : Monotone A)
    (h0 : A 0 = 0) (τ : WithTop ℝ≥0) (t : ℝ≥0) :
    0 ≤ A (min (t : WithTop ℝ≥0) τ).untopA := by
  have hcoeeq : ((min (t : WithTop ℝ≥0) τ).untopA : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) τ :=
    Kallenberg.Internal.StochasticCalculus.coe_untopA_min t τ
  have hle : (0 : ℝ≥0) ≤ (min (t : WithTop ℝ≥0) τ).untopA := by
    rw [← WithTop.coe_le_coe, hcoeeq]
    exact le_min (WithTop.coe_le_coe.mpr bot_le) zero_le
  rw [← h0]
  exact hmono hle

private lemma iSup_ofReal_add_of_monotone_nonneg {X Y : ℝ≥0 → ℝ}
    (hXm : Monotone X) (hYm : Monotone Y)
    (hX0 : ∀ t, 0 ≤ X t) (hY0 : ∀ t, 0 ≤ Y t) :
    (⨆ t : ℝ≥0, ENNReal.ofReal (X t + Y t)) =
      (⨆ t : ℝ≥0, ENNReal.ofReal (X t)) + (⨆ t : ℝ≥0, ENNReal.ofReal (Y t)) := by
  rw [ENNReal.iSup_add_iSup_of_monotone
    (f := fun t => ENNReal.ofReal (X t)) (g := fun t => ENNReal.ofReal (Y t))
    (fun s t hst => ENNReal.ofReal_le_ofReal (hXm hst))
    (fun s t hst => ENNReal.ofReal_le_ofReal (hYm hst))]
  refine iSup_congr fun t => ?_
  exact ENNReal.ofReal_add (hX0 t) (hY0 t)

private lemma isContinuousPathAdditiveFunctional_add
    {B C : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hB : IsContinuousPathAdditiveFunctional Q B)
    (hC : IsContinuousPathAdditiveFunctional Q C) :
    IsContinuousPathAdditiveFunctional Q (fun t ω => B t ω + C t ω) where
  adapted := fun t => (hB.adapted t).add (hC.adapted t)
  ae_zero := fun x => by
    filter_upwards [hB.ae_zero x, hC.ae_zero x] with ω h1 h2
    simp [h1, h2]
  ae_monotone := fun x => by
    filter_upwards [hB.ae_monotone x, hC.ae_monotone x] with ω h1 h2 s t hst
    exact add_le_add (h1 hst) (h2 hst)
  ae_continuous := fun x => by
    filter_upwards [hB.ae_continuous x, hC.ae_continuous x] with ω h1 h2
    exact h1.add h2
  ae_eq_of_lifetime_le := fun x => by
    refine ae_of_all _ fun ω s t hs _ => ?_
    exact absurd hs (WithTop.not_top_le_coe s)
  ae_add := fun x s => by
    filter_upwards [hB.ae_add x s, hC.ae_add x s] with ω h1 h2 t ht
    rw [h1 t ht, h2 t ht]
    ring

private lemma terminalValue_stoppedProcess_add
    {B C : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hB : IsContinuousPathAdditiveFunctional Q B)
    (hC : IsContinuousPathAdditiveFunctional Q C)
    {D : Set (EuclideanSpace ℝ (Fin d))} (x : EuclideanSpace ℝ (Fin d)) :
    terminalValue (stoppedProcess (fun t ω => B t ω + C t ω) (domainExitTime D)) =ᵐ[Q x]
      terminalValue (stoppedProcess B (domainExitTime D)) +
        terminalValue (stoppedProcess C (domainExitTime D)) := by
  filter_upwards [hB.ae_monotone x, hC.ae_monotone x, hB.ae_zero x, hC.ae_zero x] with
    ω hBm hCm hB0 hC0
  have hXm : Monotone fun t : ℝ≥0 => stoppedProcess B (domainExitTime D) t ω :=
    Kallenberg.Internal.StochasticCalculus.monotone_stoppedProcess (V := B) (τ := domainExitTime D) (ω := ω) hBm
  have hYm : Monotone fun t : ℝ≥0 => stoppedProcess C (domainExitTime D) t ω :=
    Kallenberg.Internal.StochasticCalculus.monotone_stoppedProcess (V := C) (τ := domainExitTime D) (ω := ω) hCm
  have hX0 : ∀ t, 0 ≤ stoppedProcess B (domainExitTime D) t ω :=
    fun t => nonneg_stoppedProcess_of_monotone_zero hBm hB0 _ t
  have hY0 : ∀ t, 0 ≤ stoppedProcess C (domainExitTime D) t ω :=
    fun t => nonneg_stoppedProcess_of_monotone_zero hCm hC0 _ t
  have hpoint : ∀ t : ℝ≥0, stoppedProcess (fun t ω => B t ω + C t ω) (domainExitTime D) t ω =
      stoppedProcess B (domainExitTime D) t ω + stoppedProcess C (domainExitTime D) t ω :=
    fun _ => rfl
  show terminalValue (stoppedProcess (fun t ω => B t ω + C t ω) (domainExitTime D)) ω =
    terminalValue (stoppedProcess B (domainExitTime D)) ω +
      terminalValue (stoppedProcess C (domainExitTime D)) ω
  unfold terminalValue
  have h1 : (⨆ t : ℝ≥0,
      ENNReal.ofReal (stoppedProcess (fun t ω => B t ω + C t ω) (domainExitTime D) t ω)) =
      ⨆ t : ℝ≥0,
        ENNReal.ofReal (stoppedProcess B (domainExitTime D) t ω +
          stoppedProcess C (domainExitTime D) t ω) :=
    iSup_congr fun t => congrArg ENNReal.ofReal (hpoint t)
  rw [h1]
  exact iSup_ofReal_add_of_monotone_nonneg hXm hYm hX0 hY0

private lemma aemeasurable_terminalValue_stoppedProcess
    {B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hB : IsContinuousPathAdditiveFunctional Q B)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (x : EuclideanSpace ℝ (Fin d)) :
    AEMeasurable (terminalValue (stoppedProcess B (domainExitTime D))) (Q x) := by
  let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 := domainExitTime D
  have hτ : Measurable τ := measurable_domainExitTime hD
  have hProg : IsProgressive (Filtration.pathRightCont Continuous)
      (Kallenberg.Internal.LocalTime.leftVersion B) :=
    Kallenberg.Internal.LocalTime.isProgressive_leftVersion hB.adapted
  have hUncurry : Measurable fun p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      Kallenberg.Internal.LocalTime.leftVersion B p.1 p.2 :=
    Kallenberg.Internal.LocalTime.measurable_uncurry_of_isProgressive hProg
  have hTerm (n : ℕ) : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      ENNReal.ofReal (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion B) τ (n : ℝ≥0) ω) := by
    have hmin : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
        (min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA :=
      (measurable_const.min hτ).untopA
    have hpair : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
        ((min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA, ω) :=
      hmin.prodMk measurable_id
    have hcomp : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
        Kallenberg.Internal.LocalTime.leftVersion B ((min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA) ω :=
      @Measurable.comp (ContinuousPath (EuclideanSpace ℝ (Fin d)))
        (ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d))) ℝ _ _ _
        (fun p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
          Kallenberg.Internal.LocalTime.leftVersion B p.1 p.2)
        (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
          (((min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA), ω)) hUncurry hpair
    exact ENNReal.measurable_ofReal.comp hcomp
  have hmeas : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      ⨆ n : ℕ, ENNReal.ofReal (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion B) τ (n : ℝ≥0) ω) :=
    Measurable.iSup hTerm
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [hB.ae_monotone x, hB.ae_continuous x] with ω hmono hcont
  have hlv : ∀ t : ℝ≥0, Kallenberg.Internal.LocalTime.leftVersion B t ω = B t ω :=
    fun t => Kallenberg.Internal.LocalTime.leftVersion_eq_of_continuous hcont t
  have hstop : ∀ t : ℝ≥0, stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion B) τ t ω =
      stoppedProcess B τ t ω := by
    intro t
    simp only [stoppedProcess]
    exact hlv _
  show (⨆ n : ℕ, ENNReal.ofReal (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion B) τ (n : ℝ≥0) ω)) =
    terminalValue (stoppedProcess B (domainExitTime D)) ω
  unfold terminalValue
  calc (⨆ n : ℕ, ENNReal.ofReal (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion B) τ (n : ℝ≥0) ω))
      = ⨆ n : ℕ, ENNReal.ofReal (stoppedProcess B τ (n : ℝ≥0) ω) := by
        exact iSup_congr fun n => congrArg ENNReal.ofReal (hstop n)
    _ = ⨆ t : ℝ≥0, ENNReal.ofReal (stoppedProcess B τ t ω) := by
        simpa only [terminalValue] using
          (Kallenberg.Internal.BrownianCalculus.terminalValue_eq_iSup_nat_of_monotone
            (A := fun t (_ : Unit) => stoppedProcess B τ t ω)
            (fun _ => Kallenberg.Internal.StochasticCalculus.monotone_stoppedProcess
              (V := B) (τ := τ) (ω := ω) hmono) ()).symm

private lemma isInducedAdditiveFunctional_add
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    {B C : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hB : IsInducedAdditiveFunctional Q (ν.restrict S) B)
    (hC : IsInducedAdditiveFunctional Q (ν.restrict Sᶜ) C) :
    IsInducedAdditiveFunctional Q ν (fun t ω => B t ω + C t ω) := by
  refine ⟨isContinuousPathAdditiveFunctional_add hB.isContinuousPathAdditiveFunctional
    hC.isContinuousPathAdditiveFunctional, ?_⟩
  intro D hD hDb x hx
  have hterm_add0 := terminalValue_stoppedProcess_add hB.isContinuousPathAdditiveFunctional
    hC.isContinuousPathAdditiveFunctional (D := D) x
  have hterm_add : (fun ω => terminalValue (stoppedProcess (fun t ω => B t ω + C t ω)
        (domainExitTime D)) ω) =ᵐ[Q x]
      fun ω => terminalValue (stoppedProcess B (domainExitTime D)) ω +
        terminalValue (stoppedProcess C (domainExitTime D)) ω := by
    filter_upwards [hterm_add0] with ω hω
    exact hω
  have hmeasB : AEMeasurable (terminalValue (stoppedProcess B (domainExitTime D))) (Q x) :=
    aemeasurable_terminalValue_stoppedProcess hB.isContinuousPathAdditiveFunctional hD x
  have hmeasC : AEMeasurable (terminalValue (stoppedProcess C (domainExitTime D))) (Q x) :=
    aemeasurable_terminalValue_stoppedProcess hC.isContinuousPathAdditiveFunctional hD x
  calc ∫⁻ ω, terminalValue (stoppedProcess (fun t ω => B t ω + C t ω) (domainExitTime D)) ω ∂Q x
      = ∫⁻ ω, (terminalValue (stoppedProcess B (domainExitTime D)) ω +
          terminalValue (stoppedProcess C (domainExitTime D)) ω) ∂Q x := by
        exact lintegral_congr_ae hterm_add
    _ = (∫⁻ ω, terminalValue (stoppedProcess B (domainExitTime D)) ω ∂Q x) +
        (∫⁻ ω, terminalValue (stoppedProcess C (domainExitTime D)) ω ∂Q x) :=
        lintegral_add_left' hmeasB _
    _ = greenPotential Q D (ν.restrict S) x + greenPotential Q D (ν.restrict Sᶜ) x := by
        rw [hB.lintegral_eq D hD hDb x hx, hC.lintegral_eq D hD hDb x hx]
    _ = greenPotential Q D ν x := greenPotential_restrict_add_restrict_compl hS D x

private lemma exists_split_clocks
    (hQ : IsBrownianFamily Q) (hν : HasBoundedGreenPotentials Q ν)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsInducedAdditiveFunctional Q ν A)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    ∃ B C : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ,
      IsInducedAdditiveFunctional Q (ν.restrict S) B ∧
      IsInducedAdditiveFunctional Q (ν.restrict Sᶜ) C ∧
      (∀ x, Indistinguishable (Q x) A (fun t ω => B t ω + C t ω)) ∧
      (∀ x, ∀ᵐ ω ∂Q x,
        pathMeasure (fun t => A t ω) = pathMeasure (fun t => B t ω) + pathMeasure (fun t => C t ω)) := by
  obtain ⟨B, hBcaf, hBpot⟩ :=
    exists_isContinuousPathAdditiveFunctional_lintegral_eq_greenPotential hQ
      (hasBoundedGreenPotentials_restrict hν S)
  obtain ⟨C, hCcaf, hCpot⟩ :=
    exists_isContinuousPathAdditiveFunctional_lintegral_eq_greenPotential hQ
      (hasBoundedGreenPotentials_restrict hν Sᶜ)
  have hB : IsInducedAdditiveFunctional Q (ν.restrict S) B :=
    ⟨hBcaf, fun D hD _ x hx => hBpot D hD x hx⟩
  have hC : IsInducedAdditiveFunctional Q (ν.restrict Sᶜ) C :=
    ⟨hCcaf, fun D hD _ x hx => hCpot D hD x hx⟩
  have hBC : IsInducedAdditiveFunctional Q ν (fun t ω => B t ω + C t ω) :=
    isInducedAdditiveFunctional_add hS hB hC
  have hind : ∀ x, Indistinguishable (Q x) A (fun t ω => B t ω + C t ω) :=
    (forall_indistinguishable_iff_eq_of_isInducedAdditiveFunctional hQ hν hA hBC).2 rfl
  refine ⟨B, C, hB, hC, hind, ?_⟩
  intro x
  filter_upwards [(Kallenberg.Internal.StochasticCalculus.pathMeasure_congr_of_indistinguishable (hind x)).1,
    hBcaf.ae_monotone x, hBcaf.ae_continuous x, hCcaf.ae_monotone x, hCcaf.ae_continuous x] with
      ω hω hBm hBc hCm hCc
  rw [hω, Kallenberg.Internal.StochasticCalculus.pathMeasure_add hBm hBc.isRightContinuous
    hCm hCc.isRightContinuous]

private lemma setLIntegral_indicator_preimage_eq_zero
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {μ : Measure ℝ≥0} (hμ : μ {t : ℝ≥0 | ω.1 t ∈ U} = 0) :
    ∫⁻ t in Set.Iic 1, (U.indicator fun _ => (1 : ℝ≥0∞)) (ω.1 t) ∂μ = 0 := by
  have hset : MeasurableSet {t : ℝ≥0 | ω.1 t ∈ U} :=
    hU.measurableSet.preimage ω.2.measurable
  have hfun : (fun t : ℝ≥0 => (U.indicator fun _ => (1 : ℝ≥0∞)) (ω.1 t)) =
      Set.indicator {t : ℝ≥0 | ω.1 t ∈ U} (fun _ => (1 : ℝ≥0∞)) := by
    funext t
    rfl
  rw [hfun, setLIntegral_indicator hset]
  exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left hμ)

private lemma setLIntegral_indicator_preimage_eq_one
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure ℝ≥0} (hμ : ∀ᵐ t ∂μ, ω.1 t ∈ U) :
    ∫⁻ t in Set.Iic 1, (U.indicator fun _ => (1 : ℝ≥0∞)) (ω.1 t) ∂μ =
      ∫⁻ _ in Set.Iic 1, (1 : ℝ≥0∞) ∂μ := by
  refine setLIntegral_congr_fun_ae measurableSet_Iic ?_
  filter_upwards [hμ] with t ht _
  simp [Set.indicator, ht]

private lemma revuzMeasure_apply_le_of_isOpen
    (hQ : IsBrownianFamily Q) (hν : HasBoundedGreenPotentials Q ν)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsInducedAdditiveFunctional Q ν A)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    revuzMeasure volume Q (fun t ω ↦ ω.1 t) A U ≤ ν U := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := U.indicator fun _ => (1 : ℝ≥0∞)
  have hg : Measurable g := measurable_const.indicator hU.measurableSet
  obtain ⟨B, C, hB, hC, _, hpath⟩ := exists_split_clocks hQ hν hA hU.measurableSet
  have hleft : ∫⁻ y, g y ∂revuzMeasure volume Q (fun t ω ↦ ω.1 t) A =
      revuzMeasure volume Q (fun t ω ↦ ω.1 t) A U := by
    simp only [g, lintegral_indicator hU.measurableSet, lintegral_one]
    exact Measure.restrict_apply_univ U
  rw [← hleft, lintegral_revuzMeasure hQ hA.isContinuousPathAdditiveFunctional hg]
  have hx_bound : ∀ x, (∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t => A t ω) ∂Q x) ≤
      ∫⁻ ω, ∫⁻ t in Set.Iic 1, (1 : ℝ≥0∞) ∂pathMeasure (fun t => B t ω) ∂Q x := by
    intro x
    have hCsupp := ae_support_pathMeasure_subset_of_isInducedAdditiveFunctional hQ hC x
    have hω_bound : ∀ᵐ ω ∂Q x,
        ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t => A t ω) ≤
          ∫⁻ t in Set.Iic 1, (1 : ℝ≥0∞) ∂pathMeasure (fun t => B t ω) := by
      filter_upwards [hpath x, hCsupp] with ω hω hCsuppω
      rw [hω, Measure.restrict_add, lintegral_add_measure]
      have hCzero : ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t => C t ω) = 0 := by
        refine setLIntegral_indicator_preimage_eq_zero hU ?_
        have hsupp : {t : ℝ≥0 | ω.1 t ∈ U} ⊆ (pathMeasure (fun t => C t ω)).supportᶜ := by
          intro t htU htsupp
          have htUc_supp : ω.1 t ∈ (ν.restrict Uᶜ).support := hCsuppω htsupp
          have htClosure : ω.1 t ∈ closure Uᶜ := (Measure.support_restrict_subset htUc_supp).1
          have htUc : ω.1 t ∈ Uᶜ := by
            rwa [hU.isClosed_compl.closure_eq] at htClosure
          exact htUc htU
        exact measure_mono_null hsupp
          (Measure.measure_compl_support (μ := pathMeasure (fun t => C t ω)))
      have hBmono : ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t => B t ω) ≤
          ∫⁻ t in Set.Iic 1, (1 : ℝ≥0∞) ∂pathMeasure (fun t => B t ω) := by
        refine lintegral_mono fun t => ?_
        by_cases ht : ω.1 t ∈ U <;> simp [g, ht]
      rw [hCzero, add_zero]
      exact hBmono
    exact lintegral_mono_ae hω_bound
  calc ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t => A t ω) ∂Q x
      ≤ ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, (1 : ℝ≥0∞) ∂pathMeasure (fun t => B t ω) ∂Q x :=
        lintegral_mono hx_bound
    _ = revuzMeasure volume Q (fun t ω ↦ ω.1 t) B Set.univ := by
        rw [← lintegral_revuzMeasure hQ hB.isContinuousPathAdditiveFunctional measurable_const]
        simp
    _ = (ν.restrict U) Set.univ :=
        TotalRevuz.revuzMeasure_univ_eq_of_isInducedAdditiveFunctional hQ (hasBoundedGreenPotentials_restrict hν U) hB
    _ = ν U := by simp

private lemma le_revuzMeasure_apply_of_isCompact_subset
    (hQ : IsBrownianFamily Q) (hν : HasBoundedGreenPotentials Q ν)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsInducedAdditiveFunctional Q ν A)
    {K U : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsOpen U) :
    ν K ≤ revuzMeasure volume Q (fun t ω ↦ ω.1 t) A U := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := U.indicator fun _ => (1 : ℝ≥0∞)
  have hg : Measurable g := measurable_const.indicator hU.measurableSet
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨B, C, hB, _, _, hpath⟩ := exists_split_clocks hQ hν hA hKmeas
  have hleft : ∫⁻ y, g y ∂revuzMeasure volume Q (fun t ω ↦ ω.1 t) A =
      revuzMeasure volume Q (fun t ω ↦ ω.1 t) A U := by
    simp only [g, lintegral_indicator hU.measurableSet, lintegral_one]
    exact Measure.restrict_apply_univ U
  have hB_univ : revuzMeasure volume Q (fun t ω ↦ ω.1 t) B Set.univ = ν K := by
    rw [TotalRevuz.revuzMeasure_univ_eq_of_isInducedAdditiveFunctional hQ (hasBoundedGreenPotentials_restrict hν K) hB]
    simp
  have hBmass : revuzMeasure volume Q (fun t ω ↦ ω.1 t) B Set.univ =
      ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, (1 : ℝ≥0∞) ∂pathMeasure (fun t => B t ω) ∂Q x := by
    have h := lintegral_revuzMeasure hQ hB.isContinuousPathAdditiveFunctional
      (g := fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ≥0∞)) measurable_const
    simpa using h
  have hx_bound : ∀ x, (∫⁻ ω, ∫⁻ t in Set.Iic 1, (1 : ℝ≥0∞) ∂pathMeasure (fun t => B t ω) ∂Q x) ≤
      ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t => A t ω) ∂Q x := by
    intro x
    have hBsupp := ae_support_pathMeasure_subset_of_isInducedAdditiveFunctional hQ hB x
    have hω_bound : ∀ᵐ ω ∂Q x,
        ∫⁻ t in Set.Iic 1, (1 : ℝ≥0∞) ∂pathMeasure (fun t => B t ω) ≤
          ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t => A t ω) := by
      filter_upwards [hpath x, hBsupp] with ω hω hBsuppω
      have hBaeU : ∀ᵐ t ∂pathMeasure (fun t => B t ω), ω.1 t ∈ U := by
        rw [ae_iff]
        refine measure_mono_null ?_ (Measure.measure_compl_support (μ := pathMeasure (fun t => B t ω)))
        intro t ht htsupp
        have htKsupp : ω.1 t ∈ (ν.restrict K).support := hBsuppω htsupp
        have htClosure : ω.1 t ∈ closure K := (Measure.support_restrict_subset htKsupp).1
        have htK : ω.1 t ∈ K := by
          rwa [hK.isClosed.closure_eq] at htClosure
        exact ht (hKU htK)
      have hBeq : ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t => B t ω) =
          ∫⁻ t in Set.Iic 1, (1 : ℝ≥0∞) ∂pathMeasure (fun t => B t ω) :=
        setLIntegral_indicator_preimage_eq_one hBaeU
      rw [← hBeq, hω, Measure.restrict_add, lintegral_add_measure]
      exact le_add_of_nonneg_right zero_le
    exact lintegral_mono_ae hω_bound
  calc ν K = revuzMeasure volume Q (fun t ω ↦ ω.1 t) B Set.univ := hB_univ.symm
    _ = ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, (1 : ℝ≥0∞) ∂pathMeasure (fun t => B t ω) ∂Q x := hBmass
    _ ≤ ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t => A t ω) ∂Q x :=
        lintegral_mono hx_bound
    _ = revuzMeasure volume Q (fun t ω ↦ ω.1 t) A U := by
        rw [← hleft, lintegral_revuzMeasure hQ hA.isContinuousPathAdditiveFunctional hg]

end Kallenberg.Internal.PotentialTheory.RevuzRecovery

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {ν : Measure (EuclideanSpace ℝ (Fin d))}

/-- The Revuz measure of an additive functional `A` induced by a measure `ν` is `ν`. -/
theorem revuzMeasure_eq_of_isInducedAdditiveFunctional (hQ : IsBrownianFamily Q) (hν : HasBoundedGreenPotentials Q ν)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} (hA : IsInducedAdditiveFunctional Q ν A) :
    revuzMeasure volume Q (fun t ω ↦ ω.1 t) A = ν := by
  classical
  have hlocν : IsLocallyFiniteMeasure ν := GreenFiniteness.finite hQ hν
  have hEq : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → Bornology.IsBounded U →
      revuzMeasure volume Q (fun t ω ↦ ω.1 t) A U = ν U := by
    intro U hU _
    refine le_antisymm (RevuzRecovery.revuzMeasure_apply_le_of_isOpen hQ hν hA hU) ?_
    obtain ⟨_, hcomp, hclosure, hstep, hunion⟩ := openExhaustion_spec hU
    let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n => closure (openExhaustion U n)
    have hKmono : Monotone K := monotone_nat_of_le_succ fun n =>
      closure_mono (hstep n)
    have hKcover : ⋃ n, K n = U := by
      apply Set.Subset.antisymm
      · exact Set.iUnion_subset hclosure
      · rw [← hunion]
        exact Set.iUnion_mono fun n => subset_closure
    have hνU : ν U = ⨆ n, ν (K n) := by
      rw [← hKcover]
      exact Monotone.measure_iUnion hKmono
    rw [hνU]
    exact iSup_le fun n =>
      RevuzRecovery.le_revuzMeasure_apply_of_isCompact_subset hQ hν hA (hcomp n) (hclosure n) hU
  have hlocA : IsLocallyFiniteMeasure (revuzMeasure volume Q (fun t ω ↦ ω.1 t) A) := by
    refine ⟨fun y => ?_⟩
    let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y 1
    have hUopen : IsOpen U := Metric.isOpen_ball
    have hUbdd : Bornology.IsBounded U := Metric.isBounded_ball
    have hyU : y ∈ U := Metric.mem_ball_self zero_lt_one
    have hfin : revuzMeasure volume Q (fun t ω ↦ ω.1 t) A U < ∞ := by
      rw [hEq U hUopen hUbdd]
      exact hUbdd.measure_lt_top (μ := ν)
    exact ⟨U, hUopen.mem_nhds hyU, hfin⟩
  have hlocAinst : IsLocallyFiniteMeasure (revuzMeasure volume Q (fun t ω ↦ ω.1 t) A) := hlocA
  exact Measure.OuterRegular.ext_isOpen_isBounded hEq

end Kallenberg.Internal.PotentialTheory
