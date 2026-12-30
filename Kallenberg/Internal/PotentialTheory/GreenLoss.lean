/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.GreenFiniteness
public import Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
-- `import all` for the private `greenPotential_eq_lintegral_killedDensity`, `killedTransitionENNReal_greenPotential_eq_setLIntegral`
import all Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
import Kallenberg.PotentialTheory.KilledDensity
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.ErgodicTheory.HarrisLebesgue
import Mathlib.Probability.Kernel.Composition.MapComap

/-! # Auxiliary results: Integrated loss of a Green potential

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.PotentialTheory.GreenLoss

/-- The occupation time of `D` up to `t` is measurable in the path. -/
theorem measurable_occupationLength {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (t : ℝ≥0) :
    Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} := by
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0) :=
    {p | (p.2 : ℝ≥0) ≤ t ∧ (p.2 : WithTop ℝ≥0) < domainExitTime D p.1}
  have hS : MeasurableSet S := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_le
        (f := fun p : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 => (p.2 : ℝ≥0))
        (g := fun _ : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 => t)
        measurable_snd measurable_const
    · exact measurableSet_lt (WithTop.measurable_coe.comp measurable_snd)
        ((measurable_domainExitTime hD).comp measurable_fst)
  have hInd : Measurable fun p : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 =>
      S.indicator (fun _ => (1 : ℝ≥0∞)) p :=
    measurable_const.indicator hS
  have hInt := hInd.lintegral_prod_right' (ν := lebesgueNNReal)
  have hpoint : ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      (∫⁻ s : ℝ≥0, S.indicator (fun _ => (1 : ℝ≥0∞)) (ω, s) ∂lebesgueNNReal) =
        lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} := by
    intro ω
    have hs : MeasurableSet {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} :=
      (measurableSet_le (f := fun s : ℝ≥0 => s) (g := fun _ : ℝ≥0 => t)
        measurable_id measurable_const).inter
        (measurableSet_lt WithTop.measurable_coe measurable_const)
    have hind : (fun s : ℝ≥0 => S.indicator (fun _ => (1 : ℝ≥0∞)) (ω, s)) =
        ({s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω}).indicator 1 := by
      funext s
      rfl
    rw [hind, lintegral_indicator_one hs]
  rw [← funext hpoint]
  exact hInt

/-- The integral over `D` of the Green potential lost before time `t` equals the expected
occupation time of `D` up to time `t`. -/
theorem lintegral_greenPotential_sub_killedTransition_eq_occupation {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : HasBoundedGreenPotentials Q ν) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (t : ℝ≥0) :
    (∫⁻ x in D, (greenPotential Q D ν x -
        killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) t
          (greenPotential Q D ν) x)) =
      ∫⁻ y in D, ∫⁻ ω,
        lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y ∂ν := by
  classical
  have : IsLocallyFiniteMeasure ν := Kallenberg.Internal.PotentialTheory.GreenFiniteness.finite hQ hν
  have : SigmaFinite ν := inferInstance
  have : IsMarkovKernel Q :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  let p : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun s x y => ENNReal.ofReal (killedDensity Q D s x y)
  let h : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun s x => ∫⁻ y, p s x y ∂ν
  let S : Set (ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {q | (q.1 : WithTop ℝ≥0) < domainExitTime D q.2}
  let K : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun s y => (Q y) {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      (s : WithTop ℝ≥0) < domainExitTime D ω}
  have hp : Measurable fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      p q.1 q.2.1 q.2.2 :=
    (measurable_killedDensity hQ hD).ennreal_ofReal
  have hh_meas : Measurable fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => h q.1 q.2 := by
    have hf : Measurable fun q : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
        p q.1.1 q.1.2 q.2 := by
      have hm : Measurable fun q :
          (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
            (q.1.1, (q.1.2, q.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      exact Measurable.comp
        (g := fun r : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          p r.1 r.2.1 r.2.2)
        (f := fun q : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
          (q.1.1, (q.1.2, q.2)))
        hp hm
    exact hf.lintegral_prod_right' (ν := ν)
  have hS : MeasurableSet S := by
    refine measurableSet_lt ?_ ?_
    · exact Measurable.comp (g := fun t : ℝ≥0 => (t : WithTop ℝ≥0))
        (f := fun q : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) => q.1)
        WithTop.measurable_coe measurable_fst
    · exact Measurable.comp (g := domainExitTime D)
        (f := fun q : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) => q.2)
        (measurable_domainExitTime hD) measurable_snd
  have hK_eq (s : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
      K s y = ∫⁻ ω, S.indicator (fun _ => (1 : ℝ≥0∞)) (s, ω) ∂Q y := by
    have hmeas : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        (s : WithTop ℝ≥0) < domainExitTime D ω} :=
      measurableSet_lt measurable_const (measurable_domainExitTime hD)
    dsimp only [K]
    rw [← lintegral_indicator_one hmeas]
    refine lintegral_congr fun ω => ?_
    rfl
  have hK_meas : Measurable fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => K q.1 q.2 := by
    let κ : Kernel (ℝ≥0 × EuclideanSpace ℝ (Fin d))
        (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
      Q.comap Prod.snd measurable_snd
    have hf : Measurable fun r : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) ×
        ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
        S.indicator (fun _ => (1 : ℝ≥0∞)) (r.1.1, r.2) := by
      have hg : Measurable fun r : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) ×
          ContinuousPath (EuclideanSpace ℝ (Fin d)) => (r.1.1, r.2) :=
        (measurable_fst.comp measurable_fst).prodMk measurable_snd
      exact Measurable.comp
        (g := fun q : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
          S.indicator (fun _ => (1 : ℝ≥0∞)) q)
        (f := fun r : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) ×
          ContinuousPath (EuclideanSpace ℝ (Fin d)) => (r.1.1, r.2))
        (measurable_const.indicator hS) hg
    have h' := hf.lintegral_kernel_prod_right' (κ := κ)
    have h'' : Measurable fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        ∫⁻ ω, S.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, ω) ∂Q q.2 := by
      simpa only [κ, Kernel.comap_apply] using h'
    convert h'' using 1
    funext q
    exact hK_eq q.1 q.2
  have hG_eq (x : EuclideanSpace ℝ (Fin d)) :
      greenPotential Q D ν x = ∫⁻ s, h s x ∂lebesgueNNReal :=
    greenPotential_eq_lintegral_killedDensity hQ hD ν x
  have hT_eq (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ D) :
      killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) t (greenPotential Q D ν) x =
        ∫⁻ s in Set.Ioi t, h s x ∂lebesgueNNReal :=
    killedTransitionENNReal_greenPotential_eq_setLIntegral hQ hD ν t hx
  obtain ⟨C, hC⟩ := hν D hD hb
  have htail_ne_top (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ D) :
      (∫⁻ s in Set.Ioi t, h s x ∂lebesgueNNReal) ≠ ⊤ := by
    have hle : (∫⁻ s in Set.Ioi t, h s x ∂lebesgueNNReal) ≤ (C : ℝ≥0∞) := by
      calc
        _ ≤ ∫⁻ s, h s x ∂lebesgueNNReal := setLIntegral_le_lintegral _ _
        _ = greenPotential Q D ν x := (hG_eq x).symm
        _ ≤ (C : ℝ≥0∞) := hC x hx
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hloss_point (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ D) :
      greenPotential Q D ν x -
          killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) t (greenPotential Q D ν) x =
        ∫⁻ s in Set.Iic t, h s x ∂lebesgueNNReal := by
    rw [hT_eq x hx]
    have hadd := lintegral_add_compl (μ := lebesgueNNReal) (fun s => h s x) (measurableSet_Iic (a := t))
    rw [Set.compl_Iic] at hadd
    have heq : (∫⁻ s in Set.Iic t, h s x ∂lebesgueNNReal) +
        (∫⁻ s in Set.Ioi t, h s x ∂lebesgueNNReal) = greenPotential Q D ν x := by
      rw [hadd, hG_eq x]
    exact (ENNReal.eq_sub_of_add_eq (htail_ne_top x hx) heq).symm
  have hL :
      (∫⁻ x in D, (greenPotential Q D ν x -
          killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) t
            (greenPotential Q D ν) x)) =
        ∫⁻ x in D, ∫⁻ s in Set.Iic t, h s x ∂lebesgueNNReal := by
    exact setLIntegral_congr_fun hD.measurableSet fun x hx => hloss_point x hx
  have hswap_xs :
      (∫⁻ x in D, ∫⁻ s in Set.Iic t, h s x ∂lebesgueNNReal) =
        ∫⁻ s in Set.Iic t, ∫⁻ x in D, h s x ∂volume ∂lebesgueNNReal := by
    have hf : Measurable (Function.uncurry fun x : EuclideanSpace ℝ (Fin d) =>
        fun s : ℝ≥0 => h s x) := by
      change Measurable fun q : EuclideanSpace ℝ (Fin d) × ℝ≥0 => h q.2 q.1
      exact Measurable.comp
        (g := fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => h q.1 q.2)
        (f := fun q : EuclideanSpace ℝ (Fin d) × ℝ≥0 => (q.2, q.1))
        hh_meas measurable_swap
    exact lintegral_lintegral_swap (μ := volume.restrict D)
      (ν := lebesgueNNReal.restrict (Set.Iic t))
      (f := fun x s => h s x) hf.aemeasurable
  have hrestrict_y (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
      (∫⁻ y, p s x y ∂ν) = ∫⁻ y in D, p s x y ∂ν := by
    rw [← lintegral_indicator hD.measurableSet (p s x)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ D
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      simp [p, killedDensity_of_notMem_right (Q := Q) (D := D) (t := s) x hy]
  have hext (s : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
      (∫⁻ x in D, p s y x ∂volume) = ∫⁻ x, p s y x ∂volume := by
    rw [← lintegral_indicator hD.measurableSet (p s y)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      simp [p, killedDensity_of_notMem_right (Q := Q) (D := D) (t := s) y hx]
  have hspatial (s : ℝ≥0) (hs : 0 < s) :
      (∫⁻ x in D, h s x ∂volume) =
        ∫⁻ y in D, ∫⁻ x, p s y x ∂volume ∂ν := by
    have h1 : (∫⁻ x in D, h s x ∂volume) =
        ∫⁻ x in D, ∫⁻ y in D, p s x y ∂ν := by
      refine setLIntegral_congr_fun hD.measurableSet fun x _ => ?_
      dsimp [h]
      exact hrestrict_y s x
    have h2 : (∫⁻ x in D, ∫⁻ y in D, p s x y ∂ν) =
        ∫⁻ y in D, ∫⁻ x in D, p s x y ∂volume ∂ν := by
      have hm : Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (s, z) := measurable_const.prodMk measurable_id
      have hps : Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          p s z.1 z.2 :=
        Measurable.comp
          (g := fun r : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
            p r.1 r.2.1 r.2.2)
          (f := fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => (s, z))
          hp hm
      exact lintegral_lintegral_swap (μ := volume.restrict D) (ν := ν.restrict D)
        (f := fun x y => p s x y) hps.aemeasurable
    have h3 : (∫⁻ y in D, ∫⁻ x in D, p s x y ∂volume ∂ν) =
        ∫⁻ y in D, ∫⁻ x in D, p s y x ∂volume ∂ν := by
      refine setLIntegral_congr_fun hD.measurableSet fun y _ => ?_
      refine lintegral_congr fun x => ?_
      exact congrArg ENNReal.ofReal ((killedDensity_comm_and_continuousOn hQ hD hs).1 x y)
    have h4 : (∫⁻ y in D, ∫⁻ x in D, p s y x ∂volume ∂ν) =
        ∫⁻ y in D, ∫⁻ x, p s y x ∂volume ∂ν := by
      refine setLIntegral_congr_fun hD.measurableSet fun y _ => ?_
      exact hext s y
    exact h1.trans (h2.trans (h3.trans h4))
  have hsurv_state (s : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
      killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) s (fun _ => 1) y =
        K s y := by
    dsimp [K]
    unfold killedTransitionENNReal
    rw [setLIntegral_const, one_mul]
    rfl
  have hsurv (s : ℝ≥0) (hs : 0 < s) :
      (∫⁻ y in D, ∫⁻ x, p s y x ∂volume ∂ν) =
        ∫⁻ y in D, K s y ∂ν := by
    refine setLIntegral_congr_fun hD.measurableSet fun y hy => ?_
    rw [← hsurv_state s y]
    rw [killedTransitionENNReal_eq_lintegral hQ hD hs measurable_const hy]
    simp [p]
  have hstep_ae (s : ℝ≥0) (hs : 0 < s) :
      (∫⁻ x in D, h s x ∂volume) = ∫⁻ y in D, K s y ∂ν :=
    (hspatial s hs).trans (hsurv s hs)
  have hstep :
      (∫⁻ s in Set.Iic t, ∫⁻ x in D, h s x ∂volume ∂lebesgueNNReal) =
        ∫⁻ s in Set.Iic t, ∫⁻ y in D, K s y ∂ν ∂lebesgueNNReal := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae Kallenberg.Internal.ErgodicTheory.ae_pos_lebesgueNNReal] with s hs
    exact hstep_ae s hs
  have hswap_sy :
      (∫⁻ s in Set.Iic t, ∫⁻ y in D, K s y ∂ν ∂lebesgueNNReal) =
        ∫⁻ y in D, ∫⁻ s in Set.Iic t, K s y ∂lebesgueNNReal ∂ν := by
    exact lintegral_lintegral_swap (μ := lebesgueNNReal.restrict (Set.Iic t))
      (ν := ν.restrict D) (f := fun s y => K s y) hK_meas.aemeasurable
  have hswap_sω (y : EuclideanSpace ℝ (Fin d)) :
      (∫⁻ s in Set.Iic t, K s y ∂lebesgueNNReal) =
        ∫⁻ ω, lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y := by
    have hA (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
        MeasurableSet {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} :=
      (measurableSet_le (f := fun s : ℝ≥0 => s) (g := fun _ : ℝ≥0 => t)
        measurable_id measurable_const).inter
        (measurableSet_lt WithTop.measurable_coe measurable_const)
    have hK_step :
        (∫⁻ s in Set.Iic t, K s y ∂lebesgueNNReal) =
          ∫⁻ s in Set.Iic t, ∫⁻ ω,
            S.indicator (fun _ => (1 : ℝ≥0∞)) (s, ω) ∂Q y ∂lebesgueNNReal := by
      refine lintegral_congr fun s => ?_
      exact hK_eq s y
    have hswap := lintegral_lintegral_swap (μ := lebesgueNNReal.restrict (Set.Iic t))
      (ν := Q y) (f := fun s ω => S.indicator (fun _ => (1 : ℝ≥0∞)) (s, ω))
      (measurable_const.indicator hS).aemeasurable
    rw [hK_step, hswap]
    refine lintegral_congr fun ω => ?_
    have hcongr : (∫⁻ s in Set.Iic t,
          S.indicator (fun _ => (1 : ℝ≥0∞)) (s, ω) ∂lebesgueNNReal) =
        ∫⁻ s in Set.Iic t,
          ({s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω}).indicator
            (fun _ => (1 : ℝ≥0∞)) s ∂lebesgueNNReal := by
      refine setLIntegral_congr_fun measurableSet_Iic fun s hs => ?_
      have hst : s ≤ t := hs
      by_cases hlt : (s : WithTop ℝ≥0) < domainExitTime D ω
      · have hmemS : (s, ω) ∈ S := hlt
        have hmemA : s ∈ {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} :=
          ⟨hst, hlt⟩
        rw [Set.indicator_of_mem hmemS, Set.indicator_of_mem hmemA]
      · have hnotS : (s, ω) ∉ S := hlt
        have hnotA : s ∉ {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} :=
          fun h => hlt h.2
        rw [Set.indicator_of_notMem hnotS, Set.indicator_of_notMem hnotA]
    rw [hcongr, ← lintegral_indicator_one (hA ω)]
    rw [← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Set.Iic t
    · rw [Set.indicator_of_mem hs]
      rfl
    · rw [Set.indicator_of_notMem hs]
      have hs' : s ∉ {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} :=
        fun h => hs h.1
      rw [Set.indicator_of_notMem hs']
  have hfinal :
      (∫⁻ y in D, ∫⁻ s in Set.Iic t, K s y ∂lebesgueNNReal ∂ν) =
        ∫⁻ y in D, ∫⁻ ω,
          lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y ∂ν := by
    refine setLIntegral_congr_fun hD.measurableSet fun y _ => ?_
    exact hswap_sω y
  calc
    (∫⁻ x in D, (greenPotential Q D ν x -
        killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) t
          (greenPotential Q D ν) x)) =
        ∫⁻ x in D, ∫⁻ s in Set.Iic t, h s x ∂lebesgueNNReal := hL
    _ = ∫⁻ s in Set.Iic t, ∫⁻ x in D, h s x ∂volume ∂lebesgueNNReal := hswap_xs
    _ = ∫⁻ s in Set.Iic t, ∫⁻ y in D, K s y ∂ν ∂lebesgueNNReal := hstep
    _ = ∫⁻ y in D, ∫⁻ s in Set.Iic t, K s y ∂lebesgueNNReal ∂ν := hswap_sy
    _ = ∫⁻ y in D, ∫⁻ ω,
          lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y ∂ν := hfinal

end Kallenberg.Internal.PotentialTheory.GreenLoss
