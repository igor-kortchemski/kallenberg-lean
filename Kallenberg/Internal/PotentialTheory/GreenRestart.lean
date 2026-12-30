/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.ExitDensitySplit
public import Kallenberg.Internal.PotentialTheory.GreenFiniteness
-- `import all` for the private `lintegral_tail_killedDensity`
import all Kallenberg.Internal.PotentialTheory.GreenSplit
import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.ErgodicTheory.HarrisLebesgue
import Kallenberg.Internal.JumpProcess.Points
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Auxiliary results: Restarts for singular Green potentials

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Function

namespace Kallenberg.Internal.PotentialTheory
namespace GreenRestart

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}

/-- The killed density evaluated after the exit from `V` is jointly measurable in the spatial
variable, the time and the path. -/
private lemma measurable_exit_killedDensity (hQ : IsBrownianFamily Q) {D V : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hv : IsOpen V) :
    Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ≥0) × ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      ENNReal.ofReal (killedDensity Q D (q.1.2 - (domainExitTime V q.2).untopD 0)
        (q.2.1 ((domainExitTime V q.2).untopD 0)) q.1.1) := by
  let raw : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (killedDensity Q D p.1 p.2.1 p.2.2)
  have hraw : Measurable raw := (measurable_killedDensity hQ hD).ennreal_ofReal
  have hτ : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      (domainExitTime V ω).untopD 0 :=
    (measurable_domainExitTime hv).untopD 0
  have hXτ : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      ω.1 ((domainExitTime V ω).untopD 0) :=
    Internal.LocalTime.measurable_continuousPath_eval_time hτ
  let htuple_f : ((EuclideanSpace ℝ (Fin d) × ℝ≥0) ×
      ContinuousPath (EuclideanSpace ℝ (Fin d))) →
      ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun q => (q.1.2 - (domainExitTime V q.2).untopD 0,
      (q.2.1 ((domainExitTime V q.2).untopD 0), q.1.1))
  have htuple : Measurable htuple_f := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_snd.comp measurable_fst).sub (hτ.comp measurable_snd)
    · exact (hXτ.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)
  change Measurable (raw ∘ htuple_f)
  exact hraw.comp htuple

/-- Strong Markov restart identity for the Green potential of a measure with bounded Green
potentials, helper for the proof of [kallenberg2021], Proposition 34.32. -/
theorem restart {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : HasBoundedGreenPotentials Q ν)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hv : IsOpen V) (hs : closure V ⊆ D)
    (hn : ν (frontier V) = 0) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ V)
    (ht : ∀ᵐ ω ∂Q x, domainExitTime V ω < ⊤) :
    greenPotential Q D ν x = greenPotential Q V ν x +
      ∫⁻ ω, greenPotential Q D ν (ω.1 ((domainExitTime V ω).untopD 0)) ∂Q x := by
  have hνloc : IsLocallyFiniteMeasure ν := GreenFiniteness.finite hQ hν
  have hνσ : SigmaFinite ν := MeasureTheory.sigmaFinite_of_locallyFinite
  have hlebσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hQprob : IsProbabilityMeasure (Q x) :=
    (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  let S : Set ((EuclideanSpace ℝ (Fin d) × ℝ≥0) ×
      ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {q | domainExitTime V q.2 < (q.1.2 : WithTop ℝ≥0)}
  have hS : MeasurableSet S :=
    measurableSet_lt ((measurable_domainExitTime hv).comp measurable_snd)
      (WithTop.measurable_coe.comp (measurable_snd.comp measurable_fst))
  let Hraw : ((EuclideanSpace ℝ (Fin d) × ℝ≥0) ×
      ContinuousPath (EuclideanSpace ℝ (Fin d))) → ℝ≥0∞ :=
    fun q => ENNReal.ofReal (killedDensity Q D (q.1.2 - (domainExitTime V q.2).untopD 0)
      (q.2.1 ((domainExitTime V q.2).untopD 0)) q.1.1)
  have hHraw : Measurable Hraw := measurable_exit_killedDensity hQ hD hv
  let H : EuclideanSpace ℝ (Fin d) → ℝ≥0 →
      ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun y t ω => S.indicator Hraw ((y, t), ω)
  have hH : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ≥0) ×
      ContinuousPath (EuclideanSpace ℝ (Fin d)) => H q.1.1 q.1.2 q.2 := by
    change Measurable (S.indicator Hraw)
    exact hHraw.indicator hS
  have hfD : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
      ENNReal.ofReal (killedDensity Q D p.2 x p.1) := by
    let raw : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun p => ENNReal.ofReal (killedDensity Q D p.1 p.2.1 p.2.2)
    have hraw : Measurable raw := (measurable_killedDensity hQ hD).ennreal_ofReal
    let hmap_f : EuclideanSpace ℝ (Fin d) × ℝ≥0 →
        ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun p => (p.2, (x, p.1))
    have hmap : Measurable hmap_f :=
      measurable_snd.prodMk (measurable_const.prodMk measurable_fst)
    change Measurable (raw ∘ hmap_f)
    exact hraw.comp hmap
  have hfV : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
      ENNReal.ofReal (killedDensity Q V p.2 x p.1) := by
    let raw : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun p => ENNReal.ofReal (killedDensity Q V p.1 p.2.1 p.2.2)
    have hraw : Measurable raw := (measurable_killedDensity hQ hv).ennreal_ofReal
    let hmap_f : EuclideanSpace ℝ (Fin d) × ℝ≥0 →
        ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun p => (p.2, (x, p.1))
    have hmap : Measurable hmap_f :=
      measurable_snd.prodMk (measurable_const.prodMk measurable_fst)
    change Measurable (raw ∘ hmap_f)
    exact hraw.comp hmap
  have hg : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
      ∫⁻ ω, H p.1 p.2 ω ∂Q x :=
    hH.lintegral_prod_right' (ν := Q x)
  have hsplit_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ≥0 |
      ENNReal.ofReal (killedDensity Q D p.2 x p.1) =
        ENNReal.ofReal (killedDensity Q V p.2 x p.1) +
          ∫⁻ ω, H p.1 p.2 ω ∂Q x} :=
    measurableSet_eq_fun hfD (hfV.add hg)
  have hae_split : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × ℝ≥0 ∂ν.prod lebesgueNNReal,
      ENNReal.ofReal (killedDensity Q D p.2 x p.1) =
        ENNReal.ofReal (killedDensity Q V p.2 x p.1) +
          ∫⁻ ω, H p.1 p.2 ω ∂Q x := by
    rw [Measure.ae_prod_iff_ae_ae hsplit_meas]
    have hfront_ae : ∀ᵐ y ∂ν, y ∉ frontier V := by
      rw [ae_iff]
      simpa using hn
    filter_upwards [hfront_ae] with y hyfront
    filter_upwards [Kallenberg.Internal.ErgodicTheory.ae_pos_lebesgueNNReal] with t htpos
    have hsplit := ExitDensitySplit.splitRow hQ hD hv hs hx htpos hyfront
    have hSlt : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        domainExitTime V ω < (t : WithTop ℝ≥0)} :=
      measurableSet_lt (measurable_domainExitTime hv) measurable_const
    have hHyt : (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) => H y t ω) =
        {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          domainExitTime V ω < (t : WithTop ℝ≥0)}.indicator
          (fun ω => ENNReal.ofReal (killedDensity Q D (t - (domainExitTime V ω).untopD 0)
            (ω.1 ((domainExitTime V ω).untopD 0)) y)) := by
      funext ω
      rfl
    rw [hHyt, lintegral_indicator hSlt]
    exact hsplit
  have hD_eq : greenPotential Q D ν x =
      ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ≥0,
        ENNReal.ofReal (killedDensity Q D p.2 x p.1) ∂ν.prod lebesgueNNReal := by
    unfold greenPotential greenFunction
    exact MeasureTheory.lintegral_lintegral hfD.aemeasurable
  have hV_eq : greenPotential Q V ν x =
      ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ≥0,
        ENNReal.ofReal (killedDensity Q V p.2 x p.1) ∂ν.prod lebesgueNNReal := by
    unfold greenPotential greenFunction
    exact MeasureTheory.lintegral_lintegral hfV.aemeasurable
  have hsplit_int :
      ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ≥0,
          ENNReal.ofReal (killedDensity Q D p.2 x p.1) ∂ν.prod lebesgueNNReal =
      ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ≥0,
          (ENNReal.ofReal (killedDensity Q V p.2 x p.1) +
            ∫⁻ ω, H p.1 p.2 ω ∂Q x) ∂ν.prod lebesgueNNReal :=
    lintegral_congr_ae hae_split
  have hadd :
      ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ≥0,
          (ENNReal.ofReal (killedDensity Q V p.2 x p.1) +
            ∫⁻ ω, H p.1 p.2 ω ∂Q x) ∂ν.prod lebesgueNNReal =
      ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ≥0,
          ENNReal.ofReal (killedDensity Q V p.2 x p.1) ∂ν.prod lebesgueNNReal +
      ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ≥0,
          ∫⁻ ω, H p.1 p.2 ω ∂Q x ∂ν.prod lebesgueNNReal :=
    lintegral_add_left hfV _
  have hswap :
      ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ≥0,
          ∫⁻ ω, H p.1 p.2 ω ∂Q x ∂ν.prod lebesgueNNReal =
      ∫⁻ ω, ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ≥0,
          H p.1 p.2 ω ∂ν.prod lebesgueNNReal ∂Q x :=
    MeasureTheory.lintegral_lintegral_swap hH.aemeasurable
  have hinner : ∀ᵐ ω ∂Q x,
      ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ≥0,
          H p.1 p.2 ω ∂ν.prod lebesgueNNReal =
      greenPotential Q D ν (ω.1 ((domainExitTime V ω).untopD 0)) := by
    filter_upwards [ht] with ω hfin
    have hHω : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 => H p.1 p.2 ω := by
      let hmap_f : EuclideanSpace ℝ (Fin d) × ℝ≥0 →
          (EuclideanSpace ℝ (Fin d) × ℝ≥0) × ContinuousPath (EuclideanSpace ℝ (Fin d)) :=
        fun p => (p, ω)
      have hmap : Measurable hmap_f := measurable_id.prodMk measurable_const
      change Measurable ((fun q : (EuclideanSpace ℝ (Fin d) × ℝ≥0) ×
          ContinuousPath (EuclideanSpace ℝ (Fin d)) => H q.1.1 q.1.2 q.2) ∘ hmap_f)
      exact hH.comp hmap
    rw [MeasureTheory.lintegral_prod (fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 => H p.1 p.2 ω)
      hHω.aemeasurable]
    rw [greenPotential]
    refine lintegral_congr fun y => ?_
    have hHy : (fun t : ℝ≥0 => H y t ω) = (fun t : ℝ≥0 =>
        if domainExitTime V ω < (t : WithTop ℝ≥0) then
          ENNReal.ofReal (killedDensity Q D (t - (domainExitTime V ω).untopD 0)
            (ω.1 ((domainExitTime V ω).untopD 0)) y) else 0) := by
      funext t
      dsimp only [H, S, Hraw]
      by_cases h : domainExitTime V ω < (t : WithTop ℝ≥0)
      · rw [Set.indicator_of_mem (show ((y, t), ω) ∈
            {q : (EuclideanSpace ℝ (Fin d) × ℝ≥0) × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
              domainExitTime V q.2 < (q.1.2 : WithTop ℝ≥0)} from h)]
        rw [ite_eq_left h]
      · rw [Set.indicator_of_notMem (show ((y, t), ω) ∉
            {q : (EuclideanSpace ℝ (Fin d) × ℝ≥0) × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
              domainExitTime V q.2 < (q.1.2 : WithTop ℝ≥0)} from h)]
        rw [ite_eq_right h]
    rw [hHy]
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hfin.ne
    rw [← hr]
    simpa only [WithTop.untopD_coe, WithTop.coe_lt_coe] using
      GreenSplit.lintegral_tail_killedDensity hQ hD (ω.1 r) y r
  have htail :
      ∫⁻ ω, ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ≥0,
          H p.1 p.2 ω ∂ν.prod lebesgueNNReal ∂Q x =
      ∫⁻ ω, greenPotential Q D ν (ω.1 ((domainExitTime V ω).untopD 0)) ∂Q x :=
    lintegral_congr_ae hinner
  rw [hD_eq, hsplit_int, hadd, ← hV_eq, hswap, htail]

/-- Exhaustion by increasing open sets whose closures lie in `D` and whose frontiers have zero
`ν`-measure, helper for the proof of [kallenberg2021], Proposition 34.32. -/
theorem exists_monotone_exhaustion {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : HasBoundedGreenPotentials Q ν) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    ∃ V : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      Monotone V ∧ (⋃ n, V n) = D ∧
        ∀ n, IsOpen (V n) ∧ closure (V n) ⊆ D ∧ ν (frontier (V n)) = 0 := by
  have hνloc : IsLocallyFiniteMeasure ν := GreenFiniteness.finite hQ hν
  have hνσ : SigmaFinite ν := MeasureTheory.sigmaFinite_of_locallyFinite
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y => Metric.infEDist y Dᶜ
  have hf_cont : Continuous f := Metric.continuous_infEDist (s := Dᶜ)
  have hf_meas : Measurable f := hf_cont.measurable
  let A : {r : ℝ // 0 < r} → Set (EuclideanSpace ℝ (Fin d)) :=
    fun r => {y | f y = ENNReal.ofReal r.1}
  have hA_meas : ∀ r, MeasurableSet (A r) := fun r =>
    hf_meas (measurableSet_singleton (ENNReal.ofReal r.1))
  have hA_disj : Pairwise (Disjoint on A) := by
    intro r s hrs
    rw [Function.onFun, Set.disjoint_left]
    intro y hyr hys
    have hval : ENNReal.ofReal r.1 = ENNReal.ofReal s.1 := hyr.symm.trans hys
    have hEq : r.1 = s.1 := (ENNReal.ofReal_eq_ofReal_iff r.2.le s.2.le).1 hval
    exact hrs (Subtype.ext hEq)
  have hcount : Set.Countable {r : {r : ℝ // 0 < r} | 0 < ν (A r)} :=
    Measure.countable_meas_pos_of_disjoint_iUnion hA_meas hA_disj
  let B : Set ℝ := {r : ℝ | 0 < r ∧ 0 < ν {y | Metric.infEDist y Dᶜ = ENNReal.ofReal r}}
  have hBcount : B.Countable := by
    have himg : B = Subtype.val '' ({r : {r : ℝ // 0 < r} | 0 < ν (A r)}) := by
      ext r
      constructor
      · rintro ⟨hr, hpos⟩
        exact ⟨⟨r, hr⟩, hpos, rfl⟩
      · rintro ⟨r', hr', rfl⟩
        exact ⟨r'.2, hr'⟩
    rw [himg]
    exact hcount.image _
  have hexists : ∀ n : ℕ, ∃ r : ℝ, r ∈ Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) ∧
      ν {y | Metric.infEDist y Dᶜ = ENNReal.ofReal r} = 0 := by
    intro n
    let a : ℝ := 1 / ((n : ℝ) + 2)
    let b : ℝ := 1 / ((n : ℝ) + 1)
    have hab : a < b := by
      have hb : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
      simpa [a, b] using one_div_lt_one_div_of_lt hb hlt
    have hnotsub : ¬ (Set.Ioo a b ⊆ B) := by
      intro hsub
      have hIoo_count : (Set.Ioo a b).Countable := hBcount.mono hsub
      exact (not_le.mpr hab) ((Cardinal.Real.Ioo_countable_iff).1 hIoo_count)
    obtain ⟨r, hrI, hrB⟩ := Set.not_subset.1 hnotsub
    have hpos : 0 < r := by
      have ha : (0 : ℝ) < a := by positivity
      exact ha.trans hrI.1
    have hzero : ν {y | Metric.infEDist y Dᶜ = ENNReal.ofReal r} = 0 := by
      by_contra hne
      exact hrB ⟨hpos, pos_iff_ne_zero.mpr hne⟩
    exact ⟨r, hrI, hzero⟩
  let r : ℕ → ℝ := fun n => Classical.choose (hexists n)
  have hrI : ∀ n : ℕ, r n ∈ Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) :=
    fun n => (Classical.choose_spec (hexists n)).1
  have hrnull : ∀ n : ℕ, ν {y | Metric.infEDist y Dᶜ = ENNReal.ofReal (r n)} = 0 :=
    fun n => (Classical.choose_spec (hexists n)).2
  have hrpos : ∀ n : ℕ, 0 < r n := by
    intro n
    have h : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    exact h.trans (hrI n).1
  have hrsucc : ∀ n : ℕ, r (n + 1) < r n := by
    intro n
    have h1 := (hrI (n + 1)).2
    have h2 := (hrI n).1
    have hcast : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast] at h1
    exact h1.trans h2
  have hr_anti : Antitone r := antitone_nat_of_succ_le fun n => (hrsucc n).le
  let V : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n =>
    {y | ENNReal.ofReal (r n) < f y}
  refine ⟨V, ?_, ?_, ?_⟩
  · intro m n hmn y hy
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hr_anti hmn)) hy
  · ext y
    constructor
    · intro hy
      rw [Set.mem_iUnion] at hy
      obtain ⟨n, hn⟩ := hy
      change ENNReal.ofReal (r n) < f y at hn
      by_contra hyD
      have hzero : f y = 0 := Metric.infEDist_zero_of_mem hyD
      rw [hzero] at hn
      exact (not_lt_of_ge (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (r n))) hn
    · intro hyD
      obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.1 hD y hyD
      have hdist : ENNReal.ofReal δ ≤ f y := by
        rw [Metric.le_infEDist]
        intro z hz
        have hznot : z ∉ Metric.ball y δ := fun hzball => hz (hball hzball)
        have hle : δ ≤ dist z y := le_of_not_gt (by simpa [Metric.mem_ball] using hznot)
        rw [edist_dist, dist_comm]
        exact ENNReal.ofReal_le_ofReal hle
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδpos
      refine Set.mem_iUnion.2 ⟨n, ?_⟩
      have hrn : r n < δ := (hrI n).2.trans hn
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hδpos).mpr hrn) hdist
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · exact (Metric.continuous_infEDist (s := Dᶜ)).isOpen_preimage _ isOpen_Ioi
    · have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal (r n) ≤ f y} :=
        isClosed_le continuous_const hf_cont
      have hsub : V n ⊆ {y : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal (r n) ≤ f y} := by
        intro y hy
        change ENNReal.ofReal (r n) < f y at hy
        exact le_of_lt hy
      have hclos_sub : closure (V n) ⊆ {y : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal (r n) ≤ f y} :=
        closure_minimal hsub hclosed
      intro y hy
      by_contra hyD
      have hle : ENNReal.ofReal (r n) ≤ f y := hclos_sub hy
      have hzero : f y = 0 := Metric.infEDist_zero_of_mem hyD
      rw [hzero] at hle
      exact (not_lt_of_ge hle) (ENNReal.ofReal_pos.mpr (hrpos n))
    · have hfront_sub : frontier (V n) ⊆
          {y | Metric.infEDist y Dᶜ = ENNReal.ofReal (r n)} := by
        have h := frontier_lt_subset_eq
          (f := fun _ : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (r n))
          continuous_const hf_cont
        simpa [V, f, eq_comm] using h
      exact measure_mono_null hfront_sub (hrnull n)

end GreenRestart
end Kallenberg.Internal.PotentialTheory
