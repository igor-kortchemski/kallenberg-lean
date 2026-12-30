/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium

import Kallenberg.Internal.PotentialTheory.HitDensity
import Kallenberg.Internal.PotentialTheory.TraceHit
import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
-- `import all` for the private `measurable_killedDensity_time`
import all Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
import Kallenberg.Internal.PotentialTheory.RegularUnions
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.ErgodicTheory.HarrisLebesgue
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-! # Auxiliary results: Integrating the hitting decomposition

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Sweeping`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.PotentialTheory.GreenSplit

/-- The inner time integral of the killed density from time `a` onwards is the Green function. -/
private lemma lintegral_tail_killedDensity {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (x y : EuclideanSpace ℝ (Fin d)) (a : ℝ≥0) :
    (∫⁻ t : ℝ≥0, (if a < t then ENNReal.ofReal (killedDensity Q D (t - a) x y) else 0)
      ∂lebesgueNNReal) = greenFunction Q D x y := by
  let F : ℝ≥0 → ℝ≥0∞ := fun s => ENNReal.ofReal (killedDensity Q D s x y)
  have hF : Measurable F := (measurable_killedDensity_time hQ hD x y).ennreal_ofReal
  let G : ℝ≥0 → ℝ≥0∞ := fun t => if a < t then F (t - a) else 0
  have hG : Measurable G := by
    have hG_eq : G = (Set.Ioi a).indicator (fun t : ℝ≥0 => F (t - a)) := rfl
    rw [hG_eq]
    exact (hF.comp (measurable_id.sub measurable_const)).indicator measurableSet_Ioi
  have htrans := Kallenberg.Internal.ErgodicTheory.lintegral_lebesgueNNReal_add_right hG a
  have hright : (∫⁻ t : ℝ≥0, G t ∂lebesgueNNReal) =
      ∫⁻ u in Set.Ici a, G u ∂lebesgueNNReal := by
    have hind : (Set.Ici a).indicator G = G := by
      funext t
      by_cases ht : a ≤ t
      · rw [Set.indicator_of_mem (show t ∈ Set.Ici a from ht)]
      · have hlt : t < a := lt_of_not_ge ht
        have hnot : ¬ a < t := not_lt.mpr hlt.le
        rw [Set.indicator_of_notMem (show t ∉ Set.Ici a from ht)]
        dsimp only [G]
        exact (ite_eq_right hnot).symm
    rw [← lintegral_indicator measurableSet_Ici G, hind]
  have hleft : (∫⁻ s : ℝ≥0, G (s + a) ∂lebesgueNNReal) =
      ∫⁻ s : ℝ≥0, F s ∂lebesgueNNReal := by
    refine lintegral_congr_ae ?_
    filter_upwards [Kallenberg.Internal.ErgodicTheory.ae_pos_lebesgueNNReal] with s hs
    have hcond : a < s + a := lt_add_of_pos_left a hs
    dsimp only [G]
    rw [ite_eq_left hcond]
    congr 1
    rw [add_tsub_cancel_right]
  have hGint : (∫⁻ t : ℝ≥0, G t ∂lebesgueNNReal) = ∫⁻ s : ℝ≥0, F s ∂lebesgueNNReal := by
    rw [hright, ← htrans, hleft]
  simpa [F, greenFunction] using hGint

/-- For a path, the inner time integral of the post-hit killed density is the Green function at
the hit position when the hit precedes the exit, and vanishes otherwise. -/
private lemma lintegral_lt_exitTime_killedDensity {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D B : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (y : EuclideanSpace ℝ (Fin d)) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    (∫⁻ t : ℝ≥0,
      if (domainExitTime (D \ B) ω : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧
        domainExitTime (D \ B) ω < domainExitTime D ω
      then ENNReal.ofReal (killedDensity Q D (t - (domainExitTime (D \ B) ω).untopD 0)
        (ω.1 ((domainExitTime (D \ B) ω).untopD 0)) y)
      else 0 ∂lebesgueNNReal) =
    if domainExitTime (D \ B) ω < domainExitTime D ω
    then greenFunction Q D (ω.1 ((domainExitTime (D \ B) ω).untopD 0)) y
    else 0 := by
  by_cases hlt : domainExitTime (D \ B) ω < domainExitTime D ω
  · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    have hlt' : (a : WithTop ℝ≥0) < domainExitTime D ω := by
      simpa only [← ha] using hlt
    have hcongr : (fun t : ℝ≥0 =>
        if (domainExitTime (D \ B) ω : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧
          domainExitTime (D \ B) ω < domainExitTime D ω
        then ENNReal.ofReal (killedDensity Q D (t - (domainExitTime (D \ B) ω).untopD 0)
          (ω.1 ((domainExitTime (D \ B) ω).untopD 0)) y)
        else 0) =
        (fun t : ℝ≥0 => if a < t then ENNReal.ofReal (killedDensity Q D (t - a) (ω.1 a) y) else 0) := by
      funext t
      rw [← ha]
      simp only [WithTop.untopD_coe, WithTop.coe_lt_coe]
      by_cases hat : a < t
      · rw [ite_eq_left ⟨hat, hlt'⟩, ite_eq_left hat]
      · rw [ite_eq_right (fun h => hat h.1), ite_eq_right hat]
    rw [hcongr, ite_eq_left hlt, ← ha, WithTop.untopD_coe]
    exact lintegral_tail_killedDensity hQ hD (ω.1 a) y a
  · rw [ite_eq_right hlt]
    have hzero : (fun t : ℝ≥0 =>
        if (domainExitTime (D \ B) ω : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ∧
          domainExitTime (D \ B) ω < domainExitTime D ω
        then ENNReal.ofReal (killedDensity Q D (t - (domainExitTime (D \ B) ω).untopD 0)
          (ω.1 ((domainExitTime (D \ B) ω).untopD 0)) y)
        else 0) = fun _ => 0 := by
      funext t
      simp [hlt]
    rw [hzero, lintegral_zero]

end Kallenberg.Internal.PotentialTheory.GreenSplit

namespace Kallenberg.Internal.PotentialTheory

/-- [kallenberg2021], Lemma 34.13: integrating the hitting decomposition of the killed density
gives the Green function decomposition in terms of the hitting kernel. -/
theorem greenFunction_eq_add_lintegral_hittingKernel {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsRegularClosedIn Q D B)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (y : EuclideanSpace ℝ (Fin d)) :
    greenFunction Q D x y =
      greenFunction Q (D \ B) x y +
        ∫⁻ z in B, greenFunction Q D z y ∂
          hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B x := by
  classical
  have hU : IsOpen (D \ B) :=
    (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB).2
  let Ω := ContinuousPath (EuclideanSpace ℝ (Fin d))
  let σ : Ω → WithTop ℝ≥0 := domainExitTime (D \ B)
  let ζ : Ω → WithTop ℝ≥0 := domainExitTime D
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω => ω.1 t
  have hσ : Measurable σ := measurable_domainExitTime hU
  have hζ : Measurable ζ := measurable_domainExitTime hD
  have hprob : IsProbabilityMeasure (Q x) :=
    (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  let A : Set (ℝ≥0 × Ω) := {p | σ p.2 < (p.1 : WithTop ℝ≥0) ∧ σ p.2 < ζ p.2}
  let H : ℝ≥0 × Ω → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (killedDensity Q D (p.1 - (σ p.2).untopD 0)
      (X ((σ p.2).untopD 0) p.2) y)
  let F : ℝ≥0 × Ω → ℝ≥0∞ := A.indicator H
  have hA : MeasurableSet A := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt (hσ.comp measurable_snd)
        (WithTop.measurable_coe.comp measurable_fst)
    · exact measurableSet_lt (hσ.comp measurable_snd) (hζ.comp measurable_snd)
  have hτΩ : Measurable fun ω : Ω => (σ ω).untopD 0 :=
    (WithTop.measurable_untopD (0 : ℝ≥0)).comp hσ
  have hXΩ : Measurable fun ω : Ω => X ((σ ω).untopD 0) ω :=
    Internal.LocalTime.measurable_continuousPath_eval_time hτΩ
  have hτ : Measurable fun p : ℝ≥0 × Ω => (σ p.2).untopD 0 :=
    hτΩ.comp measurable_snd
  have hX : Measurable fun p : ℝ≥0 × Ω => X ((σ p.2).untopD 0) p.2 :=
    hXΩ.comp measurable_snd
  have hH : Measurable H := by
    have h1 : Measurable fun p : ℝ≥0 × Ω => p.1 - (σ p.2).untopD 0 :=
      measurable_fst.sub hτ
    have h2 : Measurable fun p : ℝ≥0 × Ω =>
        (p.1 - (σ p.2).untopD 0, (X ((σ p.2).untopD 0) p.2, y)) :=
      h1.prodMk (hX.prodMk measurable_const)
    have h3 := (measurable_killedDensity hQ hD).comp h2
    exact h3.ennreal_ofReal
  have hF : Measurable F := hH.indicator hA
  have hF_eq : ∀ t : ℝ≥0,
      (∫⁻ ω in {ω : Ω | σ ω < (t : WithTop ℝ≥0) ∧ σ ω < ζ ω},
        ENNReal.ofReal (killedDensity Q D (t - (σ ω).untopD 0)
          (X ((σ ω).untopD 0) ω) y) ∂Q x) =
      ∫⁻ ω, F (t, ω) ∂Q x := by
    intro t
    have hset : MeasurableSet {ω : Ω | σ ω < (t : WithTop ℝ≥0) ∧ σ ω < ζ ω} :=
      (hσ measurableSet_Iio).inter (measurableSet_lt hσ hζ)
    rw [← lintegral_indicator hset]
    refine lintegral_congr fun ω => ?_
    simp only [F, A, H, X, Set.indicator, Set.mem_ofPred_eq]
  have hdecomp : ∀ᵐ t ∂lebesgueNNReal,
      ENNReal.ofReal (killedDensity Q D t x y) =
        ENNReal.ofReal (killedDensity Q (D \ B) t x y) +
          ∫⁻ ω, F (t, ω) ∂Q x := by
    filter_upwards [Kallenberg.Internal.ErgodicTheory.ae_pos_lebesgueNNReal] with t ht
    have hdens := HitDensity.density hQ hD hB hx y ht
    dsimp only at hdens
    rw [hdens]
    congr 1
    simpa only [Ω, σ, ζ, X] using hF_eq t
  have hstep3 : (∫⁻ t : ℝ≥0, ∫⁻ ω, F (t, ω) ∂Q x ∂lebesgueNNReal) =
      ∫⁻ ω, ∫⁻ t : ℝ≥0, F (t, ω) ∂lebesgueNNReal ∂Q x := by
    exact lintegral_lintegral_swap (μ := lebesgueNNReal) (ν := Q x)
      (f := fun (t : ℝ≥0) (ω : Ω) => F (t, ω)) hF.aemeasurable
  have hinner : ∀ ω : Ω,
      (∫⁻ t : ℝ≥0, F (t, ω) ∂lebesgueNNReal) =
        if σ ω < ζ ω then greenFunction Q D (X ((σ ω).untopD 0) ω) y else 0 := by
    intro ω
    have hFω : (fun t : ℝ≥0 => F (t, ω)) =
        (fun t : ℝ≥0 =>
          if σ ω < (t : WithTop ℝ≥0) ∧ σ ω < ζ ω
          then ENNReal.ofReal (killedDensity Q D (t - (σ ω).untopD 0)
            (X ((σ ω).untopD 0) ω) y)
          else 0) := by
      funext t
      simp only [F, A, H, X, Set.indicator, Set.mem_ofPred_eq]
    rw [hFω]
    exact GreenSplit.lintegral_lt_exitTime_killedDensity hQ hD y ω
  have hS : MeasurableSet {ω : Ω | σ ω < ζ ω} := measurableSet_lt hσ hζ
  have hstep4 : (∫⁻ ω, ∫⁻ t : ℝ≥0, F (t, ω) ∂lebesgueNNReal ∂Q x) =
      ∫⁻ ω in {ω : Ω | σ ω < ζ ω},
        greenFunction Q D (X ((σ ω).untopD 0) ω) y ∂Q x := by
    simp_rw [hinner]
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun ω => ?_
    simp [Set.indicator]
  have hlaw := TraceHit.law hQ hD hB hx
  have hKsupp : (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B) x Bᶜ = 0 := hlaw.1
  have hKlaw : (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B) x =
      ((Q x).restrict {ω : Ω | σ ω < ζ ω}).map (fun ω => X ((σ ω).untopD 0) ω) := by
    simpa [Ω, σ, ζ, X] using hlaw.2.2
  have hz : Measurable fun z : EuclideanSpace ℝ (Fin d) => greenFunction Q D z y :=
    (measurable_greenFunction hQ hD).comp (measurable_id.prodMk measurable_const)
  have hstep5 : (∫⁻ ω in {ω : Ω | σ ω < ζ ω},
        greenFunction Q D (X ((σ ω).untopD 0) ω) y ∂Q x) =
      ∫⁻ z, greenFunction Q D z y ∂
        hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B x := by
    rw [hKlaw, lintegral_map hz hXΩ]
  have hBmeas : MeasurableSet B := by
    obtain ⟨C, hCcl, hCD⟩ := hB.exists_isClosed_inter_eq
    rw [← hCD]
    exact hCcl.measurableSet.inter hD.measurableSet
  have hsupp : (∫⁻ z, greenFunction Q D z y ∂
        hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B x) =
      ∫⁻ z in B, greenFunction Q D z y ∂
        hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B x := by
    rw [← lintegral_indicator hBmeas (fun z => greenFunction Q D z y)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.2 hKsupp] with z hzB
    rw [Set.indicator_of_mem hzB]
  calc
    greenFunction Q D x y
      = ∫⁻ t : ℝ≥0, ENNReal.ofReal (killedDensity Q D t x y) ∂lebesgueNNReal := rfl
    _ = ∫⁻ t : ℝ≥0, (ENNReal.ofReal (killedDensity Q (D \ B) t x y) +
          ∫⁻ ω, F (t, ω) ∂Q x) ∂lebesgueNNReal := lintegral_congr_ae hdecomp
    _ = greenFunction Q (D \ B) x y +
          ∫⁻ t : ℝ≥0, ∫⁻ ω, F (t, ω) ∂Q x ∂lebesgueNNReal := by
        rw [lintegral_add_left (measurable_killedDensity_time hQ hU x y).ennreal_ofReal]
        rfl
    _ = greenFunction Q (D \ B) x y +
          ∫⁻ ω, ∫⁻ t : ℝ≥0, F (t, ω) ∂lebesgueNNReal ∂Q x := by
        rw [hstep3]
    _ = greenFunction Q (D \ B) x y +
          ∫⁻ ω in {ω : Ω | σ ω < ζ ω},
            greenFunction Q D (X ((σ ω).untopD 0) ω) y ∂Q x := by
        rw [hstep4]
    _ = greenFunction Q (D \ B) x y +
          ∫⁻ z, greenFunction Q D z y ∂
            hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B x := by
        rw [hstep5]
    _ = greenFunction Q (D \ B) x y +
          ∫⁻ z in B, greenFunction Q D z y ∂
            hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B x := by
        rw [hsupp]

end Kallenberg.Internal.PotentialTheory
