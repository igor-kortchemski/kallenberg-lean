/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BackwardClock
public import Kallenberg.Internal.OneDimensionalDiffusions.ExitOccupation
public import Kallenberg.Internal.OneDimensionalDiffusions.ExitPotential
public import Kallenberg.Internal.OneDimensionalDiffusions.RateSubstitution
public import Kallenberg.Internal.OneDimensionalDiffusions.TraceExit
import Kallenberg.Internal.OneDimensionalDiffusions.BoundedExit
import Kallenberg.Internal.OneDimensionalDiffusions.BrownianGreen
import Kallenberg.Internal.OneDimensionalDiffusions.ClockInverse
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
-- `import all` for the private `firstHitTimePair_coe_ereal`
import all Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
-- `import all` for the private `intervalGreenFunction_coe`, `measurable_intervalGreenFunction_coe`
import all Kallenberg.Internal.OneDimensionalDiffusions.OccupationRows
-- `import all` for the private `green_ne_top`
import all Kallenberg.Internal.OneDimensionalDiffusions.RowComparison
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
-- `import all` for the private `eval_pair`
import all Kallenberg.Internal.OneDimensionalDiffusions.TraceExit
import Kallenberg.Internal.OneDimensionalDiffusions.TraceContinuity
-- `import all` for the private `guarded`, `lintegral_guarded`, `lintegral_mul_swap`, `measurable_iSup_guarded`, `measurable_pair`, `occupation_path`
import all Kallenberg.Internal.OneDimensionalDiffusions.ExitPotential
-- `import all` for the private `continuous_prefixClock`, `prefixClock`, `prefixMass`
import all Kallenberg.Internal.OneDimensionalDiffusions.RateSubstitution
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.Feller.MeanEscapeTime
import Kallenberg.Internal.FunctionalConvergence.PathMeasurability
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.UpperLower

/-! # Auxiliary results: Identify the interior density

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.LocalTime
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace EquationSpeed

/-- A path with continuous coordinates that avoids both infinities at all times is a real-valued
continuous path, so `ContinuousMap.ofPath` takes its usual value. -/
private lemma ofPath_toReal_eq {ω : ContinuousPath EReal}
    (hω : ∀ t : ℝ≥0, ω.1 t ≠ ⊤ ∧ ω.1 t ≠ ⊥) :
    ContinuousMap.ofPath (fun t (_ : Fin 1) ↦ (ω.1 t).toReal) =
      ⟨fun t (_ : Fin 1) ↦ (ω.1 t).toReal, by
        refine continuous_pi fun _ ↦ ?_
        exact EReal.continuousOn_toReal.comp_continuous ω.2 fun t ↦ by
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact not_or.2 ⟨(hω t).2, (hω t).1⟩⟩ := by
  have hcont : Continuous fun t : ℝ≥0 ↦ (fun _ : Fin 1 ↦ (ω.1 t).toReal) :=
    continuous_pi fun _ ↦ EReal.continuousOn_toReal.comp_continuous ω.2 fun t ↦ by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact not_or.2 ⟨(hω t).2, (hω t).1⟩
  rw [ContinuousMap.ofPath, dite_eq_left hcont]

/-- The first hitting time of a state is infinite exactly when the path never visits the state. -/
private lemma firstHitTime_eq_top_iff {S : Type*} {y : S} {u : ℝ≥0 → S} :
    firstHitTime y u = ⊤ ↔ ∀ t : ℝ≥0, u t ≠ y := by
  constructor
  · intro h t ht
    have hle : firstHitTime y u ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t, ht, rfl⟩
    rw [h] at hle
    exact WithTop.not_top_le_coe t hle
  · intro h
    unfold firstHitTime
    have hempty : {t : ℝ≥0 | u t = y} = ∅ := by
      ext t
      simp [h t]
    rw [hempty, Set.image_empty]
    exact sInf_empty

/-- If the diffusion `P` is a time change based on `ν`, its paths started at a finite point of the
closure of `I` avoid both infinities almost surely. -/
private lemma ae_finite_path_of_isTimeChangeMeasure {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}
    {ν : Measure ℝ} (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W) {x : ℝ} (hx : x ∈ closure I) :
    ∀ᵐ ω ∂P (x : EReal), ∀ t : ℝ≥0, ω.1 t ≠ ⊤ ∧ ω.1 t ≠ ⊥ := by
  let hbase : SpeedSupport.Base I ν :=
    ⟨hP.ordConnected, hP.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩
  let S : Set (ContinuousPath EReal) :=
    {ω | firstHitTime (⊤ : EReal) ω.1 = ⊤ ∧ firstHitTime (⊥ : EReal) ω.1 = ⊤}
  have hS : MeasurableSet S := by
    have htop : MeasurableSet {ω : ContinuousPath EReal | firstHitTime (⊤ : EReal) ω.1 = ⊤} :=
      (HitEvents.hit (⊤ : EReal)).measurable' (measurableSet_singleton ⊤)
    have hbot : MeasurableSet {ω : ContinuousPath EReal | firstHitTime (⊥ : EReal) ω.1 = ⊤} :=
      (HitEvents.hit (⊥ : EReal)).measurable' (measurableSet_singleton ⊤)
    exact htop.inter hbot
  have haeChanged : ∀ᵐ w ∂W x, TraceContinuity.changed ν w ∈ S := by
    filter_upwards [TraceContinuity.paths hbase hW hx] with w hw
    refine ⟨(firstHitTime_eq_top_iff).2 ?_, (firstHitTime_eq_top_iff).2 ?_⟩
    · intro t ht
      rw [hw.2.1 t] at ht
      exact EReal.coe_ne_top _ ht
    · intro t ht
      rw [hw.2.1 t] at ht
      exact EReal.coe_ne_bot _ ht
  have haeMap : ∀ᵐ ω ∂(W x).map (TraceContinuity.changed ν), ω ∈ S :=
    (ae_map_iff (TraceContinuity.meas ν).aemeasurable hS).2 haeChanged
  rw [← NaturalClock.law hν hbase hW hx] at haeMap
  filter_upwards [haeMap] with ω hω
  have htop := (firstHitTime_eq_top_iff).1 hω.1
  have hbot := (firstHitTime_eq_top_iff).1 hω.2
  exact fun t ↦ ⟨htop t, hbot t⟩

/-- The strict sublevel set of a nonnegative real time and the half-open interval `(0, T]` are
equal almost everywhere for Lebesgue measure on `ℝ≥0`. -/
private lemma ae_eq_Iio_coe_Ioc (T : ℝ≥0) :
    {t : ℝ≥0 | (t : WithTop ℝ≥0) < (T : WithTop ℝ≥0)} =ᵐ[lebesgueNNReal] Set.Ioc 0 T := by
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null ?_ (by simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton (0 : ℝ≥0))
    intro t ht
    rw [Set.mem_sdiff] at ht
    rw [Set.mem_ofPred_eq] at ht
    rw [Set.mem_singleton_iff]
    by_contra h0
    have h0' : (0 : ℝ≥0) < t := pos_iff_ne_zero.2 h0
    exact ht.2 ⟨h0', (WithTop.coe_lt_coe.1 ht.1).le⟩
  · refine measure_mono_null ?_ (by simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton T)
    intro t ht
    rw [Set.mem_sdiff] at ht
    rw [Set.mem_singleton_iff]
    have htIoc := ht.1
    have hnot : ¬ (t : WithTop ℝ≥0) < (T : WithTop ℝ≥0) := ht.2
    exact le_antisymm htIoc.2 (WithTop.coe_le_coe.1 (le_of_not_gt hnot))

/-- On a finite prefix, the integral over the strict sublevel set is the integral over `(0, T]`. -/
private lemma setLIntegral_lt_coe_eq_Ioc (T : ℝ≥0) (g : ℝ≥0 → ℝ≥0∞) :
    ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < (T : WithTop ℝ≥0)}, g t ∂lebesgueNNReal =
      ∫⁻ t in Set.Ioc 0 T, g t ∂lebesgueNNReal := by
  rw [← Measure.restrict_congr_set (ae_eq_Iio_coe_Ioc T)]

/-- Pathwise change of variables for a time-changed solution of `dX = σ(X) dB`: before its first
exit from an interval where `σ ≠ 0`, the physical occupation weighted by `σ²` is the Brownian
occupation before the corresponding Brownian exit time. -/
private lemma coupling_integral_path {σ : ℝ → ℝ} {a b x : ℝ}
    (hσm : Measurable σ)
    (hax : a < x) (hxb : x < b)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {p : C(ℝ≥0, Fin 1 → ℝ) × ContinuousPath ℝ}
    (hp0 : p.1 0 0 = x)
    (hclk : ∀ t : ℝ≥0, p.1 t 0 =
      p.2.1 (∫⁻ s in Set.Ioc 0 t, ‖σ (p.1 s 0)‖ₑ ^ 2 ∂lebesgueNNReal).toNNReal)
    (hcfin : ∀ t : ℝ≥0,
      (∫⁻ s in Set.Ioc 0 t, ‖σ (p.1 s 0)‖ₑ ^ 2 ∂lebesgueNNReal) < ∞)
    (hTfin : firstHitTimePair a b (fun t ↦ p.1 t 0) < ⊤) :
    ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b (fun t ↦ p.1 t 0)},
        f (p.1 t 0) * ‖σ (p.1 t 0)‖ₑ ^ 2 ∂lebesgueNNReal =
      ∫⁻ u in {u : ℝ≥0 | (u : WithTop ℝ≥0) < firstHitTimePair a b p.2.1}, f (p.2.1 u)
        ∂lebesgueNNReal := by
  let γ : ℝ≥0 → ℝ := fun t ↦ p.1 t 0
  let w : ContinuousPath ℝ := p.2
  let v : ℝ≥0 → ℝ≥0∞ := fun s ↦ ‖σ (γ s)‖ₑ ^ 2
  let c : ℝ≥0 → ℝ≥0 := fun r ↦ (∫⁻ s in Set.Ioc 0 r, v s ∂lebesgueNNReal).toNNReal
  have hclk' : ∀ t : ℝ≥0, γ t = w.1 (c t) := by
    intro t
    simpa only [γ, w, c, v] using hclk t
  obtain ⟨T, hTeq⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hTfin)
  have hγ_cont : Continuous γ := (continuous_apply 0).comp p.1.continuous
  have hv : Measurable v := (hσm.comp hγ_cont.measurable).enorm.pow_const 2
  have hfin : RateSubstitution.prefixMass v T < ∞ := by
    change (∫⁻ s in Set.Ioc 0 T, v s ∂lebesgueNNReal) < ∞
    exact hcfin T
  have hc_cont : ContinuousOn c (Set.Icc 0 T) := by
    refine (RateSubstitution.continuous_prefixClock hv hfin.ne).continuousOn.congr fun r hr ↦ ?_
    simp [c, v, RateSubstitution.prefixClock, RateSubstitution.prefixMass, min_eq_left hr.2]
  have hc0 : c 0 = 0 := by simp [c, v]
  have hinside : ∀ t : ℝ≥0, t < T → γ t ∈ Set.Ioo a b := by
    intro t ht
    let γE : ContinuousPath EReal :=
      ⟨fun s ↦ (γ s : EReal), continuous_coe_real_ereal.comp hγ_cont⟩
    have h0 : γE.1 0 ∈ Set.Icc (a : EReal) (b : EReal) := by
      simp only [γE, Set.mem_Icc, EReal.coe_le_coe_iff, γ, hp0]
      exact ⟨hax.le, hxb.le⟩
    have hs : (t : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) γE.1 := by
      rw [firstHitTimePair_coe_ereal]
      rw [← hTeq]
      exact WithTop.coe_lt_coe.2 ht
    have hin := HitEvents.inside γE h0 hs
    simpa [γE] using hin
  have hhitT : γ T = a ∨ γ T = b := by
    let γE : ContinuousPath EReal :=
      ⟨fun s ↦ (γ s : EReal), continuous_coe_real_ereal.comp hγ_cont⟩
    have hE : firstHitTimePair (a : EReal) (b : EReal) γE.1 = (T : WithTop ℝ≥0) := by
      rw [firstHitTimePair_coe_ereal]
      exact hTeq.symm
    have := TraceExit.eval_pair γE.2 hE
    simpa [γE] using this
  have hH_ge : (c T : WithTop ℝ≥0) ≤ firstHitTimePair a b w.1 := by
    unfold firstHitTimePair
    refine le_min ?_ ?_
    · rw [firstHitTime, le_sInf_iff]
      rintro y ⟨u, hu, rfl⟩
      by_contra hnot
      have hult : u < c T := WithTop.coe_lt_coe.1 (lt_of_not_ge hnot)
      have humem : u ∈ Set.Icc (c 0) (c T) := by
        rw [hc0]
        exact ⟨bot_le, hult.le⟩
      obtain ⟨t, htIcc, hct⟩ := intermediate_value_Icc bot_le hc_cont humem
      have htlt : t < T := by
        refine lt_of_le_of_ne htIcc.2 ?_
        intro hteq
        rw [hteq] at hct
        rw [hct] at hult
        exact (lt_irrefl u) hult
      have hγeq : γ t = a := by
        have hcw : w.1 (c t) = a := by
          rw [hct]
          exact hu
        exact (hclk' t).trans hcw
      exact (hinside t htlt).1.ne' hγeq
    · rw [firstHitTime, le_sInf_iff]
      rintro y ⟨u, hu, rfl⟩
      by_contra hnot
      have hult : u < c T := WithTop.coe_lt_coe.1 (lt_of_not_ge hnot)
      have humem : u ∈ Set.Icc (c 0) (c T) := by
        rw [hc0]
        exact ⟨bot_le, hult.le⟩
      obtain ⟨t, htIcc, hct⟩ := intermediate_value_Icc bot_le hc_cont humem
      have htlt : t < T := by
        refine lt_of_le_of_ne htIcc.2 ?_
        intro hteq
        rw [hteq] at hct
        rw [hct] at hult
        exact (lt_irrefl u) hult
      have hγeq : γ t = b := by
        have hcw : w.1 (c t) = b := by
          rw [hct]
          exact hu
        exact (hclk' t).trans hcw
      exact (hinside t htlt).2.ne hγeq
  have hH_le : firstHitTimePair a b w.1 ≤ (c T : WithTop ℝ≥0) := by
    rcases hhitT with hT | hT
    · refine (min_le_left _ _).trans ?_
      rw [firstHitTime]
      refine sInf_le ⟨c T, ?_, rfl⟩
      exact (hclk' T).symm.trans hT
    · refine (min_le_right _ _).trans ?_
      rw [firstHitTime]
      refine sInf_le ⟨c T, ?_, rfl⟩
      exact (hclk' T).symm.trans hT
  have hHeq : firstHitTimePair a b w.1 = (c T : WithTop ℝ≥0) :=
    le_antisymm hH_le hH_ge
  have hsub : (∫⁻ s in Set.Ioc 0 T, f (w.1 (c s)) * v s ∂lebesgueNNReal) =
      ∫⁻ u in Set.Ioc 0 (c T), f (w.1 u) ∂lebesgueNNReal := by
    have h := RateSubstitution.sub v hv T hfin (fun u ↦ f (w.1 u)) (hf.comp w.2.measurable)
    simpa [c, v] using h
  change ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b γ},
      f (γ t) * v t ∂lebesgueNNReal =
    ∫⁻ u in {u : ℝ≥0 | (u : WithTop ℝ≥0) < firstHitTimePair a b w.1}, f (w.1 u)
      ∂lebesgueNNReal
  calc
    ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b γ},
        f (γ t) * v t ∂lebesgueNNReal
        = ∫⁻ t in Set.Ioc 0 T, f (γ t) * v t ∂lebesgueNNReal := by
            rw [← hTeq]
            exact setLIntegral_lt_coe_eq_Ioc T _
    _ = ∫⁻ t in Set.Ioc 0 T, f (w.1 (c t)) * v t ∂lebesgueNNReal := by
            refine setLIntegral_congr_fun measurableSet_Ioc ?_
            intro t _
            dsimp only
            rw [hclk' t]
    _ = ∫⁻ u in Set.Ioc 0 (c T), f (w.1 u) ∂lebesgueNNReal := hsub
    _ = ∫⁻ u in {u : ℝ≥0 | (u : WithTop ℝ≥0) < firstHitTimePair a b w.1},
        f (w.1 u) ∂lebesgueNNReal := by
            rw [hHeq]
            exact (setLIntegral_lt_coe_eq_Ioc (c T) _).symm

/-- The value of `timeToENNReal` is the supremum of the finite times strictly below it. -/
private lemma timeToENNReal_eq_iSup_lt (H : WithTop ℝ≥0) :
    timeToENNReal H = ⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) < H), (s : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · induction H using WithTop.recTopCoe with
    | top =>
        refine le_of_forall_lt fun c hc => ?_
        obtain ⟨r, hcr, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
        have hle : c < ((r + 1 : ℝ≥0) : ℝ≥0∞) := by
          refine hcr.trans_le ?_
          exact ENNReal.coe_le_coe.2 (le_add_right le_rfl)
        exact hle.trans_le (le_iSup₂ (f := fun (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) < (⊤ : WithTop ℝ≥0)) ↦ (s : ℝ≥0∞))
          (r + 1) (WithTop.coe_lt_top (r + 1)))
    | coe T =>
        refine le_of_forall_lt fun c hc => ?_
        obtain ⟨r, hcr, hrT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
        have hrT' : r < T := ENNReal.coe_lt_coe.1 hrT
        exact hcr.trans_le (le_iSup₂ (f := fun (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) < (T : WithTop ℝ≥0)) ↦ (s : ℝ≥0∞))
          r (WithTop.coe_lt_coe.2 hrT'))
  · refine iSup_le fun s => iSup_le fun hs => ?_
    exact ((Kallenberg.Internal.Feller.coe_lt_timeToENNReal_iff s H).2 hs).le

/-- For a path with a continuous occupation density, the clock of Lebesgue measure at time `s`
is `s`. -/
private lemma levelClock_volume_occDensity {w : ContinuousPath ℝ} (hw : IsOccGood w) (s : ℝ≥0) :
    levelClock volume occDensity s w = (s : ℝ≥0∞) := by
  have hgood := (isOccGood_iff w).1 hw
  have hmeas : Measurable fun y : ℝ ↦ ENNReal.ofReal (occDensity y s w) :=
    ENNReal.measurable_ofReal.comp (continuous_occDensity_spatial hw s).measurable
  calc
    levelClock volume occDensity s w
        = ∫⁻ y, ENNReal.ofReal (occDensity y s w) ∂volume := rfl
    _ = (volume.withDensity fun y ↦ ENNReal.ofReal (occDensity y s w)) Set.univ := by
          rw [withDensity_apply _ MeasurableSet.univ]
          simp
    _ = (occ w s) Set.univ := by rw [hgood.2.2 s]
    _ = ((lebesgueNNReal.restrict (Set.Iic s)).map w.1) Set.univ := rfl
    _ = lebesgueNNReal (Set.Iic s) := by
          rw [Measure.map_apply w.2.measurable MeasurableSet.univ]
          simp
    _ = (s : ℝ≥0∞) := Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic s

/-- For Lebesgue measure, the inverse clock is the identity, on a path with a continuous
occupation density. -/
private lemma ClockInverse.inv_volume_occDensity {w : ContinuousPath ℝ} (hw : IsOccGood w) (t : ℝ≥0) :
    ClockInverse.inv volume t w = (t : WithTop ℝ≥0) := by
  rw [ClockInverse.eq volume hw]
  rw [inverseRate, debut]
  have hset : {s : ℝ≥0 | (t : ℝ≥0∞) < levelClock volume occDensity s w} = Set.Ioi t := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, levelClock_volume_occDensity hw s, ENNReal.coe_lt_coe]
  change sInf ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) ''
      {s : ℝ≥0 | (t : ℝ≥0∞) < levelClock volume occDensity s w}) = (t : WithTop ℝ≥0)
  rw [hset]
  refine le_antisymm ?_ ?_
  · by_contra hle
    have htlt : (t : WithTop ℝ≥0) <
        sInf ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' Set.Ioi t) := lt_of_not_ge hle
    obtain ⟨c, htc, hc⟩ := lt_sInf_iff.1 htlt
    have huc : ∃ u : ℝ≥0, (t : WithTop ℝ≥0) < (u : WithTop ℝ≥0) ∧ (u : WithTop ℝ≥0) < c := by
      induction c using WithTop.recTopCoe with
      | top => exact ⟨t + 1, WithTop.coe_lt_coe.2 (lt_add_one t), WithTop.coe_lt_top _⟩
      | coe β =>
          have htβ : t < β := WithTop.coe_lt_coe.1 htc
          obtain ⟨u, htu, huβ⟩ := exists_between htβ
          exact ⟨u, WithTop.coe_lt_coe.2 htu, WithTop.coe_lt_coe.2 huβ⟩
    obtain ⟨u, htu, huc⟩ := huc
    have hmem : (u : WithTop ℝ≥0) ∈ (fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' Set.Ioi t :=
      ⟨u, WithTop.coe_lt_coe (α := ℝ≥0).1 htu, rfl⟩
    exact (not_lt_of_ge (hc hmem)) huc
  · refine le_sInf ?_
    rintro y ⟨s, hs, rfl⟩
    exact WithTop.coe_le_coe.2 hs.le

/-- The mean of a Brownian occupation before its first visit to two real barriers is the integral
of the Green function against Lebesgue measure. -/
private lemma lintegral_brownian_exit {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W)
    {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, ∫⁻ u in {u : ℝ≥0 | (u : WithTop ℝ≥0) < firstHitTimePair a b w.1}, f (w.1 u)
        ∂lebesgueNNReal ∂W x =
      ∫⁻ y, intervalGreenFunction (a : EReal) (b : EReal) x y * f y ∂volume := by
  have : IsProbabilityMeasure (W x) := (hW x).isGaussianProcess.isProbabilityMeasure
  have hocc : ∀ᵐ w ∂W x,
      (∫⁻ u in {u : ℝ≥0 | (u : WithTop ℝ≥0) < firstHitTimePair a b w.1}, f (w.1 u)
        ∂lebesgueNNReal) =
        ∫⁻ y, (⨆ n, ExitPotential.guarded
          (firstHitTimePair (a : EReal) (b : EReal) (fun t ↦ (w.1 t : EReal))) n w y) * f y
            ∂volume := by
    filter_upwards [Internal.LocalTime.ae_isOccGood hW x] with w hw
    let H : WithTop ℝ≥0 := firstHitTimePair a b w.1
    let HE : WithTop ℝ≥0 := firstHitTimePair (a : EReal) (b : EReal) (fun t ↦ (w.1 t : EReal))
    have hHE : HE = H := by
      dsimp [HE, H]
      exact firstHitTimePair_coe_ereal a b w.1
    have hfin : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < HE →
        levelClock volume occDensity s w < ∞ := by
      intro s _
      rw [levelClock_volume_occDensity hw s]
      exact ENNReal.coe_lt_top
    have hT : timeToENNReal H =
        ⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) < HE), levelClock volume occDensity s w := by
      rw [hHE]
      calc
        timeToENNReal H
            = ⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) < H), (s : ℝ≥0∞) :=
                timeToENNReal_eq_iSup_lt H
        _ = ⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) < H), levelClock volume occDensity s w := by
              refine iSup_congr fun s => iSup_congr fun _ => ?_
              rw [levelClock_volume_occDensity hw s]
    have hbase := ExitPotential.occupation_path (ν := volume) hw (H := HE) (T := H) hfin hT hf
    have hcongr : (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < H},
        f (w.1 ((ClockInverse.inv volume t w).untopD 0)) ∂lebesgueNNReal) =
        ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < H}, f (w.1 t) ∂lebesgueNNReal := by
      refine setLIntegral_congr_fun (measurableSet_lt (WithTop.continuous_coe.measurable) measurable_const) ?_
      intro t _
      dsimp only
      rw [ClockInverse.inv_volume_occDensity hw t, WithTop.untopD_coe]
    rw [← hcongr]
    simpa [HE, H] using hbase
  calc
    ∫⁻ w, ∫⁻ u in {u : ℝ≥0 | (u : WithTop ℝ≥0) < firstHitTimePair a b w.1}, f (w.1 u)
        ∂lebesgueNNReal ∂W x
        = ∫⁻ w, ∫⁻ y, (⨆ n, ExitPotential.guarded
            (firstHitTimePair (a : EReal) (b : EReal) (fun t ↦ (w.1 t : EReal))) n w y) * f y
              ∂volume ∂W x := lintegral_congr_ae hocc
    _ = ∫⁻ y, (∫⁻ w, ⨆ n, ExitPotential.guarded
            (firstHitTimePair (a : EReal) (b : EReal) (fun t ↦ (w.1 t : EReal))) n w y ∂W x) * f y
              ∂volume :=
          ExitPotential.lintegral_mul_swap
            (ExitPotential.measurable_iSup_guarded (a : EReal) (b : EReal)) hf
    _ = ∫⁻ y, intervalGreenFunction (a : EReal) (b : EReal) x y * f y ∂volume := by
          refine lintegral_congr fun y => ?_
          rw [ExitPotential.lintegral_guarded hW (EReal.coe_le_coe_iff.2 hax) (EReal.coe_le_coe_iff.2 hxb) y]

/-- The first hitting time of two real points by a real path in `C(ℝ≥0, Fin 1 → ℝ)` is a
measurable function of the path. -/
private lemma measurable_firstHitTimePair_coord (a b : ℝ) :
    Measurable fun z : C(ℝ≥0, Fin 1 → ℝ) ↦ firstHitTimePair a b (fun t ↦ z t 0) := by
  let castPath : C(ℝ≥0, Fin 1 → ℝ) → ContinuousPath EReal := fun z ↦
    ⟨fun t ↦ ((z t 0 : ℝ) : EReal), continuous_coe_real_ereal.comp ((continuous_apply 0).comp z.continuous)⟩
  have hcast : Measurable castPath := by
    change Measurable fun z : C(ℝ≥0, Fin 1 → ℝ) ↦
      (⟨fun t ↦ ((z t 0 : ℝ) : EReal), continuous_coe_real_ereal.comp ((continuous_apply 0).comp z.continuous)⟩ :
        ContinuousPath EReal)
    exact (measurable_pi_iff.2 fun t ↦
      measurable_coe_real_ereal.comp ((measurable_pi_apply 0).comp (ContinuousMap.measurable_eval t))).subtype_mk
  have hE : Measurable fun z : C(ℝ≥0, Fin 1 → ℝ) ↦
      firstHitTimePair (a : EReal) (b : EReal) (fun t ↦ ((z t 0 : ℝ) : EReal)) :=
    (HitEvents.hit_pair (a : EReal) (b : EReal)).measurable'.comp hcast
  simpa only [firstHitTimePair_coe_ereal] using hE

/-- The first hitting time of two real points by a Brownian path is a measurable function of the
path. -/
private lemma measurable_firstHitTimePair_path (a b : ℝ) :
    Measurable fun w : ContinuousPath ℝ ↦ firstHitTimePair a b w.1 := by
  have hE : Measurable fun w : ContinuousPath ℝ ↦
      firstHitTimePair (a : EReal) (b : EReal) (fun t ↦ (w.1 t : EReal)) :=
    ExitPotential.measurable_pair (a : EReal) (b : EReal)
  simpa only [firstHitTimePair_coe_ereal] using hE

/-- Evaluation at a time of a path in `C(ℝ≥0, Fin 1 → ℝ)` is jointly measurable. -/
private lemma measurable_coord_eval_uncurry :
    Measurable fun p : C(ℝ≥0, Fin 1 → ℝ) × ℝ≥0 ↦ p.1 p.2 0 := by
  have hu : Measurable fun p : ℝ≥0 × C(ℝ≥0, Fin 1 → ℝ) ↦ p.2 p.1 0 :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (t : ℝ≥0) (z : C(ℝ≥0, Fin 1 → ℝ)) ↦ z t 0)
      (fun z ↦ (continuous_apply 0).comp z.continuous)
      (fun t ↦ (measurable_pi_apply 0).comp (ContinuousMap.measurable_eval t))
  exact hu.comp measurable_swap

/-- Evaluation at a time of a real continuous path is jointly measurable. -/
private lemma measurable_path_eval_uncurry :
    Measurable fun p : ContinuousPath ℝ × ℝ≥0 ↦ p.1.1 p.2 := by
  have hu : Measurable fun p : ℝ≥0 × ContinuousPath ℝ ↦ p.2.1 p.1 :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (t : ℝ≥0) (w : ContinuousPath ℝ) ↦ w.1 t)
      (fun w ↦ w.2)
      (fun t ↦ measurable_continuousPath_eval t)
  exact hu.comp measurable_swap

/-- The weighted physical occupation integral before first exit from `(a, b)` is measurable in
the solution path. -/
private lemma measurable_solution_exit_integral {σ : ℝ → ℝ} (hσm : Measurable σ) (a b : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun z : C(ℝ≥0, Fin 1 → ℝ) ↦
      ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b (fun s ↦ z s 0)},
        f (z t 0) * ‖σ (z t 0)‖ₑ ^ 2 ∂lebesgueNNReal := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let H : C(ℝ≥0, Fin 1 → ℝ) → WithTop ℝ≥0 := fun z ↦ firstHitTimePair a b (fun s ↦ z s 0)
  have hH : Measurable H := measurable_firstHitTimePair_coord a b
  have hev : Measurable fun p : C(ℝ≥0, Fin 1 → ℝ) × ℝ≥0 ↦ p.1 p.2 0 := measurable_coord_eval_uncurry
  have hset : MeasurableSet {p : C(ℝ≥0, Fin 1 → ℝ) × ℝ≥0 |
      (p.2 : WithTop ℝ≥0) < H p.1} :=
    measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_snd) (hH.comp measurable_fst)
  have hg : Measurable fun p : C(ℝ≥0, Fin 1 → ℝ) × ℝ≥0 ↦
      f (p.1 p.2 0) * ‖σ (p.1 p.2 0)‖ₑ ^ 2 :=
    (hf.comp hev).mul ((hσm.comp hev).enorm.pow_const 2)
  have hK : Measurable fun p : C(ℝ≥0, Fin 1 → ℝ) × ℝ≥0 ↦
      if (p.2 : WithTop ℝ≥0) < H p.1 then f (p.1 p.2 0) * ‖σ (p.1 p.2 0)‖ₑ ^ 2 else 0 :=
    Measurable.ite hset hg measurable_const
  have hInt : Measurable fun z : C(ℝ≥0, Fin 1 → ℝ) ↦
      ∫⁻ t : ℝ≥0, (if (t : WithTop ℝ≥0) < H z then f (z t 0) * ‖σ (z t 0)‖ₑ ^ 2 else 0)
        ∂lebesgueNNReal := hK.lintegral_prod_right'
  convert hInt using 1
  funext z
  have hs : MeasurableSet {t : ℝ≥0 | (t : WithTop ℝ≥0) < H z} :=
    measurableSet_lt (WithTop.continuous_coe.measurable) measurable_const
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun t ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-- The Brownian occupation integral before first exit from `(a, b)` is measurable in the
Brownian path. -/
private lemma measurable_brownian_exit_integral (a b : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun w : ContinuousPath ℝ ↦
      ∫⁻ u in {u : ℝ≥0 | (u : WithTop ℝ≥0) < firstHitTimePair a b w.1}, f (w.1 u)
        ∂lebesgueNNReal := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let H : ContinuousPath ℝ → WithTop ℝ≥0 := fun w ↦ firstHitTimePair a b w.1
  have hH : Measurable H := measurable_firstHitTimePair_path a b
  have hev : Measurable fun p : ContinuousPath ℝ × ℝ≥0 ↦ p.1.1 p.2 := measurable_path_eval_uncurry
  have hset : MeasurableSet {p : ContinuousPath ℝ × ℝ≥0 |
      (p.2 : WithTop ℝ≥0) < H p.1} :=
    measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_snd) (hH.comp measurable_fst)
  have hg : Measurable fun p : ContinuousPath ℝ × ℝ≥0 ↦ f (p.1.1 p.2) := hf.comp hev
  have hK : Measurable fun p : ContinuousPath ℝ × ℝ≥0 ↦
      if (p.2 : WithTop ℝ≥0) < H p.1 then f (p.1.1 p.2) else 0 :=
    Measurable.ite hset hg measurable_const
  have hInt : Measurable fun w : ContinuousPath ℝ ↦
      ∫⁻ t : ℝ≥0, (if (t : WithTop ℝ≥0) < H w then f (w.1 t) else 0) ∂lebesgueNNReal :=
    hK.lintegral_prod_right'
  convert hInt using 1
  funext w
  have hs : MeasurableSet {t : ℝ≥0 | (t : WithTop ℝ≥0) < H w} :=
    measurableSet_lt (WithTop.continuous_coe.measurable) measurable_const
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun t ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-- For a continuous path in the extended line that never visits either infinity, the first exit
time from a real interval computed through `toReal` is the first hitting time in the extended
line. -/
private lemma firstHitTimePair_toReal_eq {ω : ContinuousPath EReal}
    (hω : ∀ t : ℝ≥0, ω.1 t ≠ ⊤ ∧ ω.1 t ≠ ⊥) (a b : ℝ) :
    firstHitTimePair a b (fun t ↦ (ω.1 t).toReal) =
      firstHitTimePair (a : EReal) (b : EReal) ω.1 := by
  have hset (r : ℝ) : {t : ℝ≥0 | (ω.1 t).toReal = r} = {t : ℝ≥0 | ω.1 t = (r : EReal)} := by
    ext t
    constructor
    · intro h
      rw [Set.mem_ofPred_eq] at h ⊢
      calc
        ω.1 t = (((ω.1 t).toReal : ℝ) : EReal) := (EReal.coe_toReal (hω t).1 (hω t).2).symm
        _ = (r : EReal) := congrArg (fun x : ℝ ↦ (x : EReal)) h
    · intro h
      rw [Set.mem_ofPred_eq] at h ⊢
      rw [h, EReal.toReal_coe]
  simp only [firstHitTimePair, firstHitTime]
  rw [hset a, hset b]

/-- The weighted physical occupation of a weak solution of `dX = σ(X) dB` before its first exit
from `(a, b)` has mean the Green function against Lebesgue measure. -/
private lemma lintegral_weighted_exit_eq_green {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}
    {ν : Measure ℝ} (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W) {σ : ℝ → ℝ}
    (hX : ∀ x ∈ interior I, IsWeakSolutionLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0)
      ((P (x : EReal)).map fun ω ↦ ContinuousMap.ofPath fun t (_ : Fin 1) ↦ (ω.1 t).toReal))
    {a b x : ℝ} (ha : a ∈ interior I) (hb : b ∈ interior I)
    (hax : a < x) (hxb : x < b) (hx : x ∈ interior I) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) <
        firstHitTimePair (a : EReal) (b : EReal) ω.1},
        f ((ω.1 t).toReal) * ‖σ ((ω.1 t).toReal)‖ₑ ^ 2 ∂lebesgueNNReal) ∂P (x : EReal) =
      ∫⁻ y, intervalGreenFunction (a : EReal) (b : EReal) x y * f y ∂volume := by
  let Z0 : ContinuousPath EReal → C(ℝ≥0, Fin 1 → ℝ) := fun ω ↦
    ContinuousMap.ofPath fun t (_ : Fin 1) ↦ (ω.1 t).toReal
  let Q : Measure C(ℝ≥0, Fin 1 → ℝ) := (P (x : EReal)).map Z0
  have hXweak : IsWeakSolutionLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) Q := hX x hx
  obtain ⟨hσm, R, hfst, hsnd, hRclock⟩ := BackwardClock.bound hXweak hW
  have hxcl : x ∈ closure I := subset_closure (interior_subset hx)
  have hfiniteP : ∀ᵐ ω ∂P (x : EReal), ∀ t : ℝ≥0, ω.1 t ≠ ⊤ ∧ ω.1 t ≠ ⊥ :=
    ae_finite_path_of_isTimeChangeMeasure hP hν hW hxcl
  have hZmeas : AEMeasurable Z0 (P (x : EReal)) := by
    refine Kallenberg.Internal.FunctionalConvergence.aemeasurable_continuousMap_of_eval fun t ↦ ?_
    rw [aemeasurable_pi_iff]
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hcongr : (fun ω : ContinuousPath EReal ↦ Z0 ω t 0) =ᵐ[P (x : EReal)]
        fun ω ↦ (ω.1 t).toReal := by
      filter_upwards [hfiniteP] with ω hω
      dsimp only [Z0]
      rw [ofPath_toReal_eq hω]
      rfl
    exact (aemeasurable_congr hcongr).2
      (measurable_ereal_toReal.comp ((measurable_pi_apply t).comp measurable_subtype_coe)).aemeasurable
  have hinit_coord : Measurable fun z : C(ℝ≥0, Fin 1 → ℝ) ↦ z 0 0 :=
    (measurable_pi_apply 0).comp (ContinuousMap.measurable_eval 0)
  have hZinit : (P (x : EReal)).map (fun ω ↦ Z0 ω 0 0) = Measure.dirac x := by
    have hcongr : (fun ω : ContinuousPath EReal ↦ Z0 ω 0 0) =ᵐ[P (x : EReal)] fun _ ↦ x := by
      filter_upwards [hfiniteP, hP.toIsDiffusion.ae_eval_zero (x : EReal)] with ω hω hω0
      dsimp only [Z0]
      rw [ofPath_toReal_eq hω]
      change (ω.1 0).toReal = x
      rw [hω0, EReal.toReal_coe]
    rw [Measure.map_congr hcongr]
    have : IsProbabilityMeasure (P (x : EReal)) :=
      hP.toIsDiffusion.isMarkovKernel.isProbabilityMeasure x
    simp [measure_univ]
  have hQinit : Q.map (fun z : C(ℝ≥0, Fin 1 → ℝ) ↦ z 0 0) = Measure.dirac x := by
    change ((P (x : EReal)).map Z0).map (fun z : C(ℝ≥0, Fin 1 → ℝ) ↦ z 0 0) = _
    rw [hinit_coord.aemeasurable.map_map_of_aemeasurable hZmeas]
    exact hZinit
  have hsndW : R.map Prod.snd = W x := by
    rw [hsnd, hQinit]
    exact Measure.dirac_bind W.measurable x
  have hPfin : ∀ᵐ ω ∂P (x : EReal),
      firstHitTimePair (a : EReal) (b : EReal) ω.1 < ⊤ :=
    (exists_meanExitTime_le hP (interior_subset ha) (interior_subset hb)).2 x ⟨hax.le, hxb.le⟩
  have hHcoord := measurable_firstHitTimePair_coord a b
  have hsetQ : MeasurableSet {z : C(ℝ≥0, Fin 1 → ℝ) |
      firstHitTimePair a b (fun t ↦ z t 0) < ⊤} :=
    measurableSet_lt hHcoord measurable_const
  have hQfin : ∀ᵐ z ∂Q, firstHitTimePair a b (fun t ↦ z t 0) < ⊤ := by
    change ∀ᵐ z ∂((P (x : EReal)).map Z0), firstHitTimePair a b (fun t ↦ z t 0) < ⊤
    rw [ae_map_iff hZmeas hsetQ]
    filter_upwards [hfiniteP, hPfin] with ω hωfin hωhit
    dsimp only [Z0]
    rw [ofPath_toReal_eq hωfin]
    change firstHitTimePair a b (fun t ↦ (ω.1 t).toReal) < ⊤
    rw [firstHitTimePair_toReal_eq hωfin]
    exact hωhit
  have hRfin : ∀ᵐ p ∂R, firstHitTimePair a b (fun t ↦ p.1 t 0) < ⊤ := by
    have h := hQfin
    rw [← hfst] at h
    exact (ae_map_iff measurable_fst.aemeasurable hsetQ).1 h
  have hRinit : ∀ᵐ p ∂R, p.1 0 0 = x := by
    have hDirac : ∀ᵐ y ∂(Measure.dirac x), y = x := by simp
    have hQinitAe : ∀ᵐ z ∂Q, z 0 0 = x := by
      have h := hDirac
      rw [← hQinit] at h
      exact (ae_map_iff hinit_coord.aemeasurable (measurableSet_singleton x)).1 h
    have hRmap : ∀ᵐ p ∂R.map Prod.fst, p.1 0 0 = x := hfst.symm ▸ hQinitAe
    exact (ae_map_iff measurable_fst.aemeasurable (hinit_coord (measurableSet_singleton x))).1 hRmap
  have hRpoint : ∀ᵐ p ∂R, ∀ t : ℝ≥0,
      (∫⁻ s in Set.Ioc 0 t, ‖σ (p.1 s 0)‖ₑ ^ 2 ∂lebesgueNNReal) < ∞ ∧
      p.1 t 0 = p.2.1
        (∫⁻ s in Set.Ioc 0 t, ‖σ (p.1 s 0)‖ₑ ^ 2 ∂lebesgueNNReal).toNNReal := by
    filter_upwards [hRclock] with p hp t
    exact ⟨(hp t).1, (hp t).2.1⟩
  let Fsol : ContinuousPath EReal → ℝ≥0∞ := fun ω ↦
    ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) ω.1},
      f ((ω.1 t).toReal) * ‖σ ((ω.1 t).toReal)‖ₑ ^ 2 ∂lebesgueNNReal
  let Freal : C(ℝ≥0, Fin 1 → ℝ) → ℝ≥0∞ := fun z ↦
    ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair a b (fun s ↦ z s 0)},
      f (z t 0) * ‖σ (z t 0)‖ₑ ^ 2 ∂lebesgueNNReal
  let G : ContinuousPath ℝ → ℝ≥0∞ := fun w ↦
    ∫⁻ u in {u : ℝ≥0 | (u : WithTop ℝ≥0) < firstHitTimePair a b w.1}, f (w.1 u)
      ∂lebesgueNNReal
  have hFreal_meas : Measurable Freal := measurable_solution_exit_integral hσm a b hf
  have hG_meas : Measurable G := measurable_brownian_exit_integral a b hf
  have hsol_eq : ∀ᵐ ω ∂P (x : EReal), Fsol ω = Freal (Z0 ω) := by
    filter_upwards [hfiniteP] with ω hω
    dsimp only [Fsol, Freal]
    have hZval : ∀ t : ℝ≥0, (Z0 ω) t 0 = (ω.1 t).toReal := by
      intro t
      dsimp only [Z0]
      rw [ofPath_toReal_eq hω]
      rfl
    have hH : firstHitTimePair a b (fun s ↦ (ω.1 s).toReal) =
        firstHitTimePair (a : EReal) (b : EReal) ω.1 :=
      firstHitTimePair_toReal_eq hω a b
    simp only [hZval]
    rw [hH]
  have hRpath : ∀ᵐ p ∂R, Freal p.1 = G p.2 := by
    filter_upwards [hRfin, hRinit, hRpoint] with p hT hp0 hclk
    exact coupling_integral_path hσm hax hxb hf hp0
      (fun t ↦ (hclk t).2) (fun t ↦ (hclk t).1) hT
  calc
    ∫⁻ ω, Fsol ω ∂P (x : EReal)
        = ∫⁻ ω, Freal (Z0 ω) ∂P (x : EReal) := lintegral_congr_ae hsol_eq
    _ = ∫⁻ z, Freal z ∂Q :=
          (lintegral_map' hFreal_meas.aemeasurable hZmeas).symm
    _ = ∫⁻ p, Freal p.1 ∂R := by
          rw [← hfst]
          exact lintegral_map hFreal_meas measurable_fst
    _ = ∫⁻ p, G p.2 ∂R := lintegral_congr_ae hRpath
    _ = ∫⁻ w, G w ∂W x := by
          rw [← hsndW]
          exact (lintegral_map hG_meas measurable_snd).symm
    _ = ∫⁻ y, intervalGreenFunction (a : EReal) (b : EReal) x y * f y ∂volume :=
          lintegral_brownian_exit hW hax.le hxb.le hf

/-- The Green function of a finite open interval is strictly positive inside the interval. -/
private lemma intervalGreenFunction_pos {a b x y : ℝ}
    (hax : a < x) (hxb : x < b) (hay : a < y) (hyb : y < b) :
    0 < intervalGreenFunction (a : EReal) (b : EReal) x y := by
  rw [OccupationRows.intervalGreenFunction_coe]
  refine ENNReal.ofReal_pos.2 ?_
  have hden : 0 < b - a := by linarith
  have h1 : 0 < min x y - a := sub_pos.2 (lt_min hax hay)
  have h2 : 0 < b - max x y := sub_pos.2 (max_lt hxb hyb)
  exact div_pos (by positivity) hden

/-- The measure `ν` and `σ⁻² dy` agree on every measurable subset of `(a, b)`. -/
private lemma measure_eq_on_Ioo {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}
    {ν : Measure ℝ} (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W) {σ : ℝ → ℝ}
    (hX : ∀ x ∈ interior I, IsWeakSolutionLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0)
      ((P (x : EReal)).map fun ω ↦ ContinuousMap.ofPath fun t (_ : Fin 1) ↦ (ω.1 t).toReal))
    (hσne : ∀ y ∈ interior I, σ y ≠ 0) {a b x : ℝ}
    (ha : a ∈ interior I) (hb : b ∈ interior I) (hax : a < x) (hxb : x < b)
    {B : Set ℝ} (hB : MeasurableSet B) (hBsub : B ⊆ Set.Ioo a b) :
    ν B = (reciprocalSquareMeasure σ) B := by
  classical
  have hIint : (interior I).OrdConnected := Set.OrdConnected.interior hP.ordConnected
  have hxint : x ∈ interior I := hIint.out ha hb ⟨hax.le, hxb.le⟩
  have hxcl : x ∈ closure I := subset_closure (interior_subset hxint)
  have hσm : Measurable σ := (BackwardClock.bound (hX x hxint) hW).1
  let Sy : ℝ → ℝ≥0∞ := fun y ↦ ‖σ y‖ₑ ^ 2
  have hSmeas : Measurable Sy := (hσm.enorm.pow_const 2)
  let g : ℝ → ℝ≥0∞ := fun y ↦ intervalGreenFunction (a : EReal) (b : EReal) x y
  have hgmeas : Measurable g := OccupationRows.measurable_intervalGreenFunction_coe a b x
  let f : ℝ → ℝ≥0∞ := fun y ↦ if y ∈ B then (g y * Sy y)⁻¹ else 0
  have hfmeas : Measurable f := by
    refine Measurable.ite hB ?_ measurable_const
    exact (hgmeas.mul hSmeas).inv
  have hweighted := lintegral_weighted_exit_eq_green (I := I) (P := P) (ν := ν) hP hν hW hX
    ha hb hax hxb hxint hfmeas
  have hExit := lintegral_lintegral_firstHitTimePair_eq (I := I) (P := P) (ν := ν) hP hν
    (f := fun y ↦ f y * Sy y) (hfmeas.mul hSmeas)
    (Or.inl ⟨subset_closure ⟨a, interior_subset ha, rfl⟩,
      subset_closure ⟨b, interior_subset hb, rfl⟩⟩)
    hxcl (EReal.coe_le_coe_iff.2 hax.le) (EReal.coe_le_coe_iff.2 hxb.le)
  have hident : (∫⁻ y, g y * (f y * Sy y) ∂ν) = ∫⁻ y, g y * f y ∂volume := by
    calc
      ∫⁻ y, g y * (f y * Sy y) ∂ν
          = ∫⁻ y, g y * (f y * Sy y) ∂ν := rfl
      _ = ∫⁻ y, intervalGreenFunction (a : EReal) (b : EReal) x y * (f y * Sy y) ∂ν := rfl
      _ = ∫⁻ y, intervalGreenFunction (a : EReal) (b : EReal) x y * f y ∂volume := hExit.symm.trans hweighted
  have hleft : (∫⁻ y, g y * (f y * Sy y) ∂ν) = ν B := by
    calc
      ∫⁻ y, g y * (f y * Sy y) ∂ν
          = ∫⁻ y, B.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) y ∂ν := by
              refine lintegral_congr fun y ↦ ?_
              by_cases hy : y ∈ B
              · have hyab := hBsub hy
                have hg0 : g y ≠ 0 := (intervalGreenFunction_pos hax hxb hyab.1 hyab.2).ne'
                have hgt : g y ≠ ⊤ := RowComparison.green_ne_top a b x y
                have hS0 : Sy y ≠ 0 := by
                  intro hzero
                  have hnorm : ‖σ y‖ₑ = 0 := (pow_eq_zero_iff two_ne_zero).1 hzero
                  exact hσne y (hIint.out ha hb ⟨hyab.1.le, hyab.2.le⟩)
                    (enorm_eq_zero.1 hnorm)
                have hSt : Sy y ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
                have hmul : g y * ((g y * Sy y)⁻¹ * Sy y) = 1 := by
                  rw [ENNReal.mul_inv (Or.inl hg0) (Or.inl hgt)]
                  calc
                    g y * ((g y)⁻¹ * (Sy y)⁻¹ * Sy y)
                        = (g y * (g y)⁻¹) * ((Sy y)⁻¹ * Sy y) := by ac_rfl
                    _ = 1 * 1 := by
                          rw [ENNReal.mul_inv_cancel hg0 hgt, ENNReal.inv_mul_cancel hS0 hSt]
                    _ = 1 := one_mul 1
                have hfy : f y = (g y * Sy y)⁻¹ := by simp [f, hy]
                simp only [hfy, Set.indicator_of_mem hy]
                exact hmul
              · have hfz : f y = 0 := by simp [f, hy]
                simp [hfz, hy]
      _ = ν B := lintegral_indicator_one hB
  have hright : (∫⁻ y, g y * f y ∂volume) = (reciprocalSquareMeasure σ) B := by
    calc
      ∫⁻ y, g y * f y ∂volume
          = ∫⁻ y, B.indicator (fun y : ℝ ↦ (Sy y)⁻¹) y ∂volume := by
              refine lintegral_congr fun y ↦ ?_
              by_cases hy : y ∈ B
              · have hyab := hBsub hy
                have hg0 : g y ≠ 0 := (intervalGreenFunction_pos hax hxb hyab.1 hyab.2).ne'
                have hgt : g y ≠ ⊤ := RowComparison.green_ne_top a b x y
                have hmul : g y * (g y * Sy y)⁻¹ = (Sy y)⁻¹ := by
                  rw [ENNReal.mul_inv (Or.inl hg0) (Or.inl hgt)]
                  calc
                    g y * ((g y)⁻¹ * (Sy y)⁻¹) = (g y * (g y)⁻¹) * (Sy y)⁻¹ := by
                      rw [← mul_assoc]
                    _ = 1 * (Sy y)⁻¹ := by rw [ENNReal.mul_inv_cancel hg0 hgt]
                    _ = (Sy y)⁻¹ := one_mul _
                have hfy : f y = (g y * Sy y)⁻¹ := by simp [f, hy]
                simp only [hfy, Set.indicator_of_mem hy]
                exact hmul
              · have hfz : f y = 0 := by simp [f, hy]
                simp [hfz, hy]
      _ = ∫⁻ y in B, (Sy y)⁻¹ ∂volume := by
            rw [lintegral_indicator hB]
      _ = (reciprocalSquareMeasure σ) B := by
            rw [reciprocalSquareMeasure, withDensity_apply _ hB]
  exact hleft.symm.trans (hident.trans hright)

/-- A measure equality known on every measurable subset of every open interval contained in
`interior I` extends to the restrictions to `interior I`. -/
private lemma restrict_eq_of_local_Ioo {I : Set ℝ} {μ ρ : Measure ℝ} (hI : I.OrdConnected)
    (hlocal : ∀ a ∈ interior I, ∀ b ∈ interior I, a < b →
      ∀ B : Set ℝ, MeasurableSet B → B ⊆ Set.Ioo a b → μ B = ρ B) :
    μ.restrict (interior I) = ρ.restrict (interior I) := by
  classical
  have hIint : (interior I).OrdConnected := Set.OrdConnected.interior hI
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
  let valid : ℚ × ℚ → Prop := fun q ↦
    ((q.1 : ℚ) : ℝ) ∈ interior I ∧ ((q.2 : ℚ) : ℝ) ∈ interior I ∧ ((q.1 : ℚ) : ℝ) < ((q.2 : ℚ) : ℝ)
  let J : ℕ → Set ℝ := fun n ↦
    if valid (e n) then Set.Ioo ((e n).1 : ℝ) ((e n).2 : ℝ) else ∅
  have hJmeas : ∀ n, MeasurableSet (J n) := by
    intro n
    dsimp only [J]
    split_ifs
    · exact measurableSet_Ioo
    · exact MeasurableSet.empty
  have hJsub : ∀ n, J n ⊆ interior I := by
    intro n x hx
    dsimp only [J] at hx
    split_ifs at hx with hv
    · obtain ⟨ha, hb, hab⟩ := hv
      exact hIint.out ha hb ⟨hx.1.le, hx.2.le⟩
    · exact hx.elim
  have hcover : interior I ⊆ ⋃ n, J n := by
    intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (by linarith : x - δ < x)
    obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (by linarith : x < x + δ)
    have hq1ball : ((q1 : ℚ) : ℝ) ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hq2ball : ((q2 : ℚ) : ℝ) ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hvalid : valid (q1, q2) := ⟨hball hq1ball, hball hq2ball, by linarith⟩
    obtain ⟨n, hn⟩ := he (q1, q2)
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    dsimp only [J]
    rw [hn]
    simp only [hvalid, ↓reduceIte]
    exact ⟨hq1b, hq2a⟩
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  let A : ℕ → Set ℝ := fun n ↦
    (B ∩ J n) \ (⋃ k ∈ Finset.range n, J k)
  have hAmeas : ∀ n, MeasurableSet (A n) := by
    intro n
    refine (hB.inter (hJmeas n)).diff ?_
    exact Finset.measurableSet_biUnion _ fun k _ ↦ hJmeas k
  have hAdisj : Pairwise (Function.onFun Disjoint A) := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · refine Set.disjoint_left.2 fun x hxm ↦ ?_
      intro hxn
      have hxmJ : x ∈ J m := hxm.1.2
      have hmem : x ∈ ⋃ k ∈ Finset.range n, J k :=
        Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hlt, hxmJ⟩
      exact hxn.2 hmem
    · refine Set.disjoint_right.2 fun x hxn ↦ ?_
      intro hxm
      have hxnJ : x ∈ J n := hxn.1.2
      have hmem : x ∈ ⋃ k ∈ Finset.range m, J k :=
        Set.mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hlt, hxnJ⟩
      exact hxm.2 hmem
  have hUnionA : B ∩ interior I = ⋃ n, A n := by
    ext x
    constructor
    · rintro ⟨hxB, hxint⟩
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.1 (hcover hxint)
      let N := Nat.find (p := fun k ↦ x ∈ J k) ⟨n, hxn⟩
      have hxN : x ∈ J N := Nat.find_spec (p := fun k ↦ x ∈ J k) ⟨n, hxn⟩
      have hxNot : x ∉ ⋃ k ∈ Finset.range N, J k := by
        rintro hmem
        obtain ⟨k, hkN, hxk⟩ := Set.mem_iUnion₂.1 hmem
        exact (Nat.find_min (p := fun k ↦ x ∈ J k) ⟨n, hxn⟩ (Finset.mem_range.1 hkN)) hxk
      exact Set.mem_iUnion.2 ⟨N, ⟨⟨hxB, hxN⟩, hxNot⟩⟩
    · intro hx
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.1 hx
      exact ⟨hxn.1.1, hJsub n hxn.1.2⟩
  have hAeq : ∀ n, μ (A n) = ρ (A n) := by
    intro n
    dsimp only [A]
    by_cases hv : valid (e n)
    · have hJn : J n = Set.Ioo ((e n).1 : ℝ) ((e n).2 : ℝ) := by
        simp [J, hv]
      let a : ℝ := ((e n).1 : ℚ)
      let b : ℝ := ((e n).2 : ℚ)
      let x : ℝ := (a + b) / 2
      have hab : a < b := hv.2.2
      have hax : a < x := by dsimp only [x]; linarith
      have hxb : x < b := by dsimp only [x]; linarith
      have hsub : (B ∩ J n) \ (⋃ k ∈ Finset.range n, J k) ⊆ Set.Ioo a b := by
        intro y hy
        have hyJ : y ∈ J n := hy.1.2
        rw [hJn] at hyJ
        simpa only [a, b] using hyJ
      exact hlocal a hv.1 b hv.2.1 hab _
        (by simpa only [A] using hAmeas n) hsub
    · have hJn : J n = ∅ := by
        simp [J, hv]
      have hEmpty : (B ∩ J n) \ (⋃ k ∈ Finset.range n, J k) = ∅ := by
        simp [hJn]
      rw [hEmpty, measure_empty, measure_empty]
  calc
    μ (B ∩ interior I) = μ (⋃ n, A n) := by rw [hUnionA]
    _ = ∑' n, μ (A n) := measure_iUnion hAdisj hAmeas
    _ = ∑' n, ρ (A n) := tsum_congr hAeq
    _ = ρ (⋃ n, A n) := (measure_iUnion hAdisj hAmeas).symm
    _ = ρ (B ∩ interior I) := by rw [hUnionA]

end EquationSpeed

/-- [kallenberg2021], after Theorem 33.9: if a regular diffusion on a natural scale solves the
scalar equation `dX = σ(X) dB` with a nonvanishing coefficient on the interior, its interior speed
measure is the reciprocal-square density of `σ`. -/
theorem restrict_interior_eq_reciprocalSquareMeasure_of_isWeakSolutionLaw {I : Set ℝ}
    {P : Kernel EReal (ContinuousPath EReal)} (hP : IsRegularDiffusion I P) {ν : Measure ℝ}
    (hν : IsTimeChangeMeasure I P ν) {σ : ℝ → ℝ} (hσ : ∀ x ∈ interior I, σ x ≠ 0)
    (hX : ∀ x ∈ interior I, IsWeakSolutionLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0)
      ((P (x : EReal)).map fun ω ↦ ContinuousMap.ofPath fun t (_ : Fin 1) ↦ (ω.1 t).toReal)) :
    ν.restrict (interior I) = (reciprocalSquareMeasure σ).restrict (interior I) := by
  classical
  obtain ⟨W, hW⟩ := Internal.LocalTime.exists_isRealBrownianFamily
  refine EquationSpeed.restrict_eq_of_local_Ioo hP.ordConnected ?_
  intro a ha b hb hab B hB hBsub
  let x : ℝ := (a + b) / 2
  have hax : a < x := by dsimp only [x]; linarith
  have hxb : x < b := by dsimp only [x]; linarith
  exact EquationSpeed.measure_eq_on_Ioo hP hν hW hX hσ ha hb hax hxb hB hBsub

end Kallenberg.Internal.OneDimensionalDiffusions
