/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.RandomEvaluation
public import Kallenberg.Internal.PotentialTheory.SmoothCharge
public import Kallenberg.Internal.PotentialTheory.SegmentFlip
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.LastVisits
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Auxiliary results: Continuity of surviving tests

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.LastExitReversal`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.PotentialTheory.ForwardPrefix

section Forward

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- The forward integral test: over paths that survive past `T`, the product of a bounded
continuous test of the path at finitely many times `u i` and a terminal weight at time `T`. -/
noncomputable def forward (Q : Kernel E (ContinuousPath E)) (D : Set E) {ι : Type} [Fintype ι]
    (u : ι → ℝ≥0) (T : ℝ≥0) (f : (ι → E) →ᵇ ℝ≥0) (a : E → ℝ≥0∞) (y : E) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < domainExitTime D ω},
    (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) * a (ω.1 T) ∂Q y

end Forward

section Euclidean

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The forward integral test is measurable in the starting point for measurable terminal data. -/
private lemma measurable_forward (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {ι : Type} [Fintype ι] (u : ι → ℝ≥0) (T : ℝ≥0)
    (f : (ι → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ≥0)
    {a : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (ha : Measurable a) :
    Measurable (forward Q D u T f a) := by
  have hTfam := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let forwardPrefixMarkovKernel : IsMarkovKernel Q := hTfam.isMarkovKernel
  have hf : Measurable (f : (ι → EuclideanSpace ℝ (Fin d)) → ℝ≥0) :=
    f.continuous.measurable
  have hcoord : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      (fun i ↦ ω.1 (u i)) :=
    measurable_pi_iff.2 fun i ↦
      Kallenberg.Internal.LocalTime.measurable_continuousPath_eval (u i)
  have hF : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable.comp (hf.comp hcoord)
  have haT : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ a (ω.1 T) :=
    ha.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval T)
  have hg : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) * a (ω.1 T) := hF.mul haT
  have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      (T : WithTop ℝ≥0) < domainExitTime D ω} :=
    measurableSet_lt measurable_const (measurable_domainExitTime hD)
  change Measurable (fun y ↦ ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < domainExitTime D ω},
    (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) * a (ω.1 T) ∂Q y)
  exact hg.setLIntegral_kernel (κ := Q) hS

/-- Shifting by `δ` and reducing all times by `δ` expresses the forward integral as the killed
transition at time `δ` of the forward integral with reduced times. -/
private lemma forward_eq_killedTransition_shift (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {ι : Type} [Fintype ι] (u : ι → ℝ≥0) (T δ : ℝ≥0) (hδT : δ < T) (hδu : ∀ i, δ ≤ u i)
    (f : (ι → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ≥0) {a : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (ha : Measurable a) (y : EuclideanSpace ℝ (Fin d)) :
    forward Q D u T f a y =
      killedTransitionENNReal Q (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (domainExitTime D) δ (forward Q D (fun i ↦ u i - δ) (T - δ) f a) y := by
  have hTfam := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let ζ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 := domainExitTime D
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | (T : WithTop ℝ≥0) < ζ ω}
  let S' : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | (δ : WithTop ℝ≥0) < ζ ω}
  let S'' : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | ((T - δ : ℝ≥0) : WithTop ℝ≥0) < ζ ω}
  let g : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun ω ↦
    (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) * a (ω.1 T)
  let g' : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := S''.indicator fun ω ↦
    (f (fun i ↦ ω.1 (u i - δ)) : ℝ≥0∞) * a (ω.1 (T - δ))
  have hf : Measurable (f : (ι → EuclideanSpace ℝ (Fin d)) → ℝ≥0) := f.continuous.measurable
  have hcoord_sub : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      (fun i ↦ ω.1 (u i - δ)) :=
    measurable_pi_iff.2 fun i ↦
      Kallenberg.Internal.LocalTime.measurable_continuousPath_eval (u i - δ)
  have hF_sub : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      (f (fun i ↦ ω.1 (u i - δ)) : ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable.comp (hf.comp hcoord_sub)
  have ha_sub : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      a (ω.1 (T - δ)) :=
    ha.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval (T - δ))
  have hS_amb : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_domainExitTime hD)
  have hS'_amb : MeasurableSet S' :=
    measurableSet_lt measurable_const (measurable_domainExitTime hD)
  have hS''_amb : MeasurableSet S'' :=
    measurableSet_lt measurable_const (measurable_domainExitTime hD)
  have hg' : Measurable g' := (hF_sub.mul ha_sub).indicator hS''_amb
  have hS'_stop : MeasurableSet[Filtration.pathRightCont
      (S := EuclideanSpace ℝ (Fin d)) Continuous δ] S' :=
    (isStoppingTime_domainExitTime hD).measurableSet_gt δ
  have hpoint : S'.indicator (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      g' (ω.shift δ)) = S.indicator g := by
    funext ω
    by_cases hS'ω : ω ∈ S'
    · rw [Set.indicator_of_mem hS'ω]
      have hζeq : ζ ω = (δ : WithTop ℝ≥0) + ζ (ω.shift δ) :=
        (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift δ ω hS'ω
      have hind_eq : ω.shift δ ∈ S'' ↔ ω ∈ S := by
        change ((T - δ : ℝ≥0) : WithTop ℝ≥0) < ζ (ω.shift δ) ↔ (T : WithTop ℝ≥0) < ζ ω
        rw [hζeq]
        rw [show (T : WithTop ℝ≥0) = (δ : WithTop ℝ≥0) + ((T - δ : ℝ≥0) : WithTop ℝ≥0) by
          rw [← WithTop.coe_add, add_tsub_cancel_of_le hδT.le]]
        exact (WithTop.add_lt_add_iff_left
          (WithTop.coe_ne_top : (δ : WithTop ℝ≥0) ≠ ⊤)).symm
      by_cases hSω : ω ∈ S
      · rw [Set.indicator_of_mem hSω]
        have hmem'' : ω.shift δ ∈ S'' := hind_eq.2 hSω
        dsimp [g', g]
        rw [Set.indicator_of_mem hmem'']
        have harg : (fun i ↦ (ω.shift δ).1 (u i - δ)) = fun i ↦ ω.1 (u i) := by
          funext i
          change ω.1 ((u i - δ) + δ) = ω.1 (u i)
          rw [tsub_add_cancel_of_le (hδu i)]
        have hargT : (ω.shift δ).1 (T - δ) = ω.1 T := by
          change ω.1 ((T - δ) + δ) = ω.1 T
          rw [tsub_add_cancel_of_le hδT.le]
        rw [harg, hargT]
      · rw [Set.indicator_of_notMem hSω]
        have hnot'' : ω.shift δ ∉ S'' := fun h ↦ hSω (hind_eq.1 h)
        dsimp [g']
        rw [Set.indicator_of_notMem hnot'']
    · rw [Set.indicator_of_notMem hS'ω, Set.indicator_of_notMem]
      intro hSω
      have hTω : (T : WithTop ℝ≥0) < ζ ω := hSω
      exact hS'ω (lt_trans (WithTop.coe_lt_coe.2 hδT) hTω)
  have hset : ∫⁻ ω in S, g ω ∂Q y = ∫⁻ ω in S', g' (ω.shift δ) ∂Q y := by
    rw [← lintegral_indicator hS_amb, ← lintegral_indicator hS'_amb, hpoint]
  have hshift := hTfam.setLIntegral_shift_const y δ hS'_stop hg'
  have hinner : ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      (∫⁻ ω', g' ω' ∂Q (ω.1 δ)) =
        forward Q D (fun i ↦ u i - δ) (T - δ) f a (ω.1 δ) := by
    intro ω
    dsimp [g', forward]
    rw [lintegral_indicator hS''_amb]
    rfl
  calc
    forward Q D u T f a y = ∫⁻ ω in S, g ω ∂Q y := rfl
    _ = ∫⁻ ω in S', g' (ω.shift δ) ∂Q y := hset
    _ = ∫⁻ ω in S', (∫⁻ ω', g' ω' ∂Q (ω.1 δ)) ∂Q y := hshift
    _ = ∫⁻ ω in S', forward Q D (fun i ↦ u i - δ) (T - δ) f a (ω.1 δ) ∂Q y := by
          apply lintegral_congr
          intro ω
          exact hinner ω
    _ = killedTransitionENNReal Q (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
          (domainExitTime D) δ (forward Q D (fun i ↦ u i - δ) (T - δ) f a) y := rfl

/-- For a Brownian family and an open set, the forward integral test with measurable terminal
weight bounded by `1` is measurable in the starting point and continuous on the open set, when
`0 < T` and all observation times `u i` are positive. -/
theorem regular (hQ : IsBrownianFamily Q) (hD : IsOpen D) {ι : Type} [Fintype ι]
    (u : ι → ℝ≥0) (T : ℝ≥0)
    (f : (ι → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ≥0) (ht : 0 < T) (hp : ∀ i, 0 < u i)
    {a : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (ha : Measurable a) (hb : ∀ y, a y ≤ 1) :
    Measurable (forward Q D u T f a) ∧ ContinuousOn (forward Q D u T f a) D := by
  refine ⟨measurable_forward hQ hD u T f ha, ?_⟩
  have hTfam := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let forwardPrefixMarkovKernel : IsMarkovKernel Q := hTfam.isMarkovKernel
  obtain ⟨δ, hδpos, hδT, hδu⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ δ < T ∧ ∀ i, δ ≤ u i := by
    by_cases hne : Nonempty ι
    · let m : ℝ≥0 := Finset.univ.inf' Finset.univ_nonempty u
      have hmpos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro i _
        exact hp i
      have hle : ∀ i, m ≤ u i := fun i ↦ Finset.inf'_le u (Finset.mem_univ i)
      refine ⟨min (T / 2) (m / 2), ?_, ?_, ?_⟩
      · exact lt_min (half_pos ht) (half_pos hmpos)
      · exact (min_le_left _ _).trans_lt (half_lt_self ht)
      · intro i
        exact (min_le_right _ _).trans ((half_le_self zero_le).trans (hle i))
    · refine ⟨T / 2, half_pos ht, half_lt_self ht, fun i ↦ ?_⟩
      exact (hne ⟨i⟩).elim
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    forward Q D (fun i ↦ u i - δ) (T - δ) f a
  have hg_meas : Measurable g :=
    measurable_forward hQ hD (fun i ↦ u i - δ) (T - δ) f ha
  have hg_bound : ∀ x, g x ≤ nndist f 0 := by
    intro x
    dsimp [g, forward]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    calc
      ∫⁻ ω, (f (fun i ↦ ω.1 (u i - δ)) : ℝ≥0∞) * a (ω.1 (T - δ)) ∂Q x
          ≤ ∫⁻ _, (nndist f 0 : ℝ≥0∞) ∂Q x := by
            refine lintegral_mono fun ω ↦ ?_
            calc
              (f (fun i ↦ ω.1 (u i - δ)) : ℝ≥0∞) * a (ω.1 (T - δ))
                  ≤ (f (fun i ↦ ω.1 (u i - δ)) : ℝ≥0∞) * 1 :=
                    mul_le_mul_right (hb (ω.1 (T - δ))) _
              _ = (f (fun i ↦ ω.1 (u i - δ)) : ℝ≥0∞) := mul_one _
              _ ≤ (nndist f 0 : ℝ≥0∞) :=
                    ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _)
      _ = (nndist f 0 : ℝ≥0∞) := by simp
  have hcont := SmoothCharge.strong (Q := Q) (D := D) hQ hD hδpos hg_meas hg_bound
  have hfun : forward Q D u T f a =
      killedTransitionENNReal Q (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (domainExitTime D) δ g :=
    funext fun y ↦ forward_eq_killedTransition_shift hQ hD u T δ hδT hδu f ha y
  rw [hfun]
  exact hcont

/-- For starting points in the open set `D`, the forward integral test with terminal weight
`a y = Q y {0 < lastExitTime D K}` agrees with the integral over paths whose last exit time
from the closed set `K` exceeds `T`. -/
theorem survive (hQ : IsBrownianFamily Q) (hD : IsOpen D) {ι : Type} [Fintype ι]
    (u : ι → ℝ≥0) (T : ℝ≥0) (hu : ∀ i, u i ≤ T)
    (f : (ι → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ≥0)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (ha : ∀ y ∈ D, a y = Q y {ω | 0 < lastExitTime D K ω}) (hk : IsClosed K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    forward Q D u T f a x =
      ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω},
        (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) ∂Q x := by
  have hTfam := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let forwardPrefixMarkovKernel : IsMarkovKernel Q := hTfam.isMarkovKernel
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | (T : WithTop ℝ≥0) < domainExitTime D ω}
  let Sγ0 : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | (0 : WithTop ℝ≥0) < lastExitTime D K ω}
  let SγT : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω}
  let P : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun ω ↦ (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞)
  let J : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    Sγ0.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hlast : Measurable (lastExitTime D K) := RandomEvaluation.last hD hk
  have hS_amb : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_domainExitTime hD)
  have hSγ0_amb : MeasurableSet Sγ0 := measurableSet_lt measurable_const hlast
  have hSγT_amb : MeasurableSet SγT := measurableSet_lt measurable_const hlast
  have hJ : Measurable J := measurable_const.indicator hSγ0_amb
  have hS_T : MeasurableSet[Filtration.pathRightCont
      (S := EuclideanSpace ℝ (Fin d)) Continuous T] S :=
    (isStoppingTime_domainExitTime hD).measurableSet_gt T
  have hcoord_T : Measurable[Filtration.pathRightCont
      (S := EuclideanSpace ℝ (Fin d)) Continuous T]
      (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ fun i ↦ ω.1 (u i)) := by
    rw [measurable_iff_comap_le]
    simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def, iSup_le_iff]
    intro i
    exact measurable_iff_comap_le.1
      ((Kallenberg.Internal.LocalTime.adapted_pathRightCont (u i)).mono
        ((Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).mono (hu i)) le_rfl)
  have hP_T : Measurable[Filtration.pathRightCont
      (S := EuclideanSpace ℝ (Fin d)) Continuous T] P :=
    ENNReal.continuous_coe.measurable.comp (f.continuous.measurable.comp hcoord_T)
  have hw : Measurable[Filtration.pathRightCont
      (S := EuclideanSpace ℝ (Fin d)) Continuous T] (S.indicator P) :=
    hP_T.indicator hS_T
  have hmark := SegmentFlip.mark (Q := Q) hQ x T hw hJ
  have hae : ∀ᵐ ω ∂Q x, ω ∈ S → ω.1 T ∈ D := by
    filter_upwards [hTfam.ae_eval_zero x] with ω hω0 hωS
    have hmem0 : ω.1 0 ∈ D := by
      rw [hω0]
      exact hx
    have hωS' : (T : WithTop ℝ≥0) < domainExitTime D ω := hωS
    exact (lt_domainExitTime_iff hD hmem0 T).1 hωS' T le_rfl
  have hR : ∫⁻ ω in S, P ω * (∫⁻ v, J v ∂Q (ω.1 T)) ∂Q x
      = ∫⁻ ω in S, P ω * a (ω.1 T) ∂Q x := by
    refine setLIntegral_congr_fun_ae hS_amb ?_
    filter_upwards [hae] with ω hωD hωS
    have hTmem : ω.1 T ∈ D := hωD hωS
    rw [ha (ω.1 T) hTmem]
    dsimp [J]
    change P ω * ∫⁻ v, Sγ0.indicator (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) v
        ∂Q (ω.1 T) = P ω * Q (ω.1 T) Sγ0
    rw [lintegral_indicator_one hSγ0_amb]
  have hpoint_fun : S.indicator (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      P ω * J (ω.shift T)) = SγT.indicator P := by
    funext ω
    by_cases hSω : ω ∈ S
    · rw [Set.indicator_of_mem hSω]
      have hTζ : (T : WithTop ℝ≥0) < domainExitTime D ω := hSω
      have hiff : (T : WithTop ℝ≥0) < lastExitTime D K ω ↔
          (0 : WithTop ℝ≥0) < lastExitTime D K (ω.shift T) := by
        have hsh := LastVisits.add_lt_lastExitTime_iff D K ω T 0
        rw [add_zero] at hsh
        constructor
        · intro h
          exact (hsh.1 h).2
        · intro h
          exact hsh.2 ⟨hTζ, h⟩
      by_cases hγ : ω ∈ SγT
      · rw [Set.indicator_of_mem hγ]
        have hγ' : (T : WithTop ℝ≥0) < lastExitTime D K ω := hγ
        have hpos : (0 : WithTop ℝ≥0) < lastExitTime D K (ω.shift T) := hiff.mp hγ'
        have hmem : ω.shift T ∈ Sγ0 := hpos
        simp [J, hmem]
      · rw [Set.indicator_of_notMem hγ]
        have hγ' : ¬ ((T : WithTop ℝ≥0) < lastExitTime D K ω) := hγ
        have hpos : ¬ (0 : WithTop ℝ≥0) < lastExitTime D K (ω.shift T) :=
          fun hp ↦ hγ' (hiff.mpr hp)
        have hmem : ω.shift T ∉ Sγ0 := hpos
        simp [J, hmem]
    · rw [Set.indicator_of_notMem hSω]
      by_cases hγ : ω ∈ SγT
      · rw [Set.indicator_of_mem hγ]
        exfalso
        have hγ' : (T : WithTop ℝ≥0) < lastExitTime D K ω := hγ
        have hsh := (LastVisits.add_lt_lastExitTime_iff D K ω T 0).1 (by simpa using hγ')
        exact hSω hsh.1
      · rw [Set.indicator_of_notMem hγ]
  have hinner_eq : ∫⁻ ω, S.indicator P ω * (∫⁻ v, J v ∂Q (ω.1 T)) ∂Q x
      = ∫⁻ ω in S, P ω * (∫⁻ v, J v ∂Q (ω.1 T)) ∂Q x := by
    have hmul : (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
        S.indicator P ω * (∫⁻ v, J v ∂Q (ω.1 T))) =
        S.indicator (fun ω ↦ P ω * (∫⁻ v, J v ∂Q (ω.1 T))) := by
      funext ω
      by_cases hω : ω ∈ S <;> simp [hω]
    rw [hmul, lintegral_indicator hS_amb]
  have hL : ∫⁻ ω, S.indicator P ω * J (ω.shift T) ∂Q x
      = ∫⁻ ω in SγT, P ω ∂Q x := by
    have hmul : (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
        S.indicator P ω * J (ω.shift T)) =
        S.indicator (fun ω ↦ P ω * J (ω.shift T)) := by
      funext ω
      by_cases hω : ω ∈ S <;> simp [hω]
    calc
      ∫⁻ ω, S.indicator P ω * J (ω.shift T) ∂Q x
          = ∫⁻ ω, S.indicator (fun ω ↦ P ω * J (ω.shift T)) ω ∂Q x := by rw [hmul]
      _ = ∫⁻ ω, SγT.indicator P ω ∂Q x := by rw [hpoint_fun]
      _ = ∫⁻ ω in SγT, P ω ∂Q x := lintegral_indicator hSγT_amb P
  calc
    forward Q D u T f a x = ∫⁻ ω in S, P ω * a (ω.1 T) ∂Q x := rfl
    _ = ∫⁻ ω in S, P ω * (∫⁻ v, J v ∂Q (ω.1 T)) ∂Q x := hR.symm
    _ = ∫⁻ ω, S.indicator P ω * (∫⁻ v, J v ∂Q (ω.1 T)) ∂Q x := hinner_eq.symm
    _ = ∫⁻ ω, S.indicator P ω * J (ω.shift T) ∂Q x := hmark.symm
    _ = ∫⁻ ω in SγT, P ω ∂Q x := hL

end Euclidean

end Kallenberg.Internal.PotentialTheory.ForwardPrefix
