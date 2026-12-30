/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.AnchorMeasure
public import Kallenberg.Internal.PotentialTheory.ExcessiveSuperharmonicity
-- `import all` for the private `measurableSet_lt_domainExitTime_pathRightCont`
import all Kallenberg.Internal.PotentialTheory.ExcessiveSuperharmonicity
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
import Kallenberg.Internal.PotentialTheory.GreenSymmetry
import Kallenberg.Internal.PotentialTheory.RandomEvaluation
import Kallenberg.Internal.PotentialTheory.LastVisits
-- `import all` for the private `lastExitTime_le_domainExitTime`
import all Kallenberg.Internal.PotentialTheory.FiniteLastExit
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Basic

/-! # Auxiliary results: Lifting the density to every start

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.EquilibriumMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D K : Set (EuclideanSpace ℝ (Fin d))}

/-- On the survival event `{t < ζ_D}`, the last exit time after shifting by `t` is the old last exit
time minus `t`. -/
private lemma lastExitTime_shift_eq {d : ℕ} {D K : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hK : IsClosed K)
    (hKD : K ⊆ D) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) {t r : ℝ≥0}
    (htζ : (t : WithTop ℝ≥0) < domainExitTime D ω)
    (hγ : lastExitTime D K ω = (r : WithTop ℝ≥0)) :
    lastExitTime D K (ω.shift t) = ((r - t : ℝ≥0) : WithTop ℝ≥0) := by
  let u : ℝ≥0 := r - t
  have hζeq := (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift t ω htζ
  refine le_antisymm ?_ ?_
  · by_contra hle
    obtain ⟨a, ha, hua⟩ := lt_sSup_iff.1 (lt_of_not_ge hle)
    obtain ⟨v, ⟨hvζ, hvK⟩, rfl⟩ := ha
    have huv : u < v := WithTop.coe_lt_coe.1 hua
    have htvζ : ((t + v : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω := by
      rw [hζeq, WithTop.coe_add]
      exact (WithTop.add_lt_add_iff_left (x := (t : WithTop ℝ≥0)) WithTop.coe_ne_top).2 hvζ
    have htvK : ω.1 (t + v) ∈ K := by
      have hcomm : ω.1 (t + v) = (ω.shift t).1 v := by
        change ω.1 (t + v) = ω.1 (v + t)
        rw [add_comm]
      rw [hcomm]
      exact hvK
    have hleγ : ((t + v : ℝ≥0) : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0) := by
      rw [← hγ]
      exact le_sSup ⟨t + v, ⟨htvζ, htvK⟩, rfl⟩
    have hle_r : t + v ≤ r := WithTop.coe_le_coe.1 hleγ
    have hrtv : r < t + v := by
      by_cases htr : r ≤ t
      · have hvpos : 0 < v := by
          have hu0 : u = 0 := tsub_eq_zero_of_le htr
          rw [hu0] at huv
          exact huv
        calc r ≤ t := htr
          _ < t + v := lt_add_of_pos_right t hvpos
      · have htu : t + u = r := by
          change t + (r - t) = r
          rw [add_comm, tsub_add_cancel_of_le (le_of_not_ge htr)]
        calc r = t + u := htu.symm
          _ < t + v := by simpa [add_comm] using add_lt_add_left huv t
    exact not_lt_of_ge hle_r hrtv
  · by_cases hu0 : u = 0
    · change (u : WithTop ℝ≥0) ≤ lastExitTime D K (ω.shift t)
      rw [hu0]
      exact zero_le
    · have hu_pos : 0 < u := pos_iff_ne_zero.mpr hu0
      have htr : t < r := tsub_pos_iff_lt.mp (by simpa [u] using hu_pos)
      have hrpos : 0 < r := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ t) htr
      have hsrc := lastExitTime_lt_domainExitTime_and_mem_frontier hD hK hKD
        (by rw [hγ]; exact WithTop.coe_lt_coe.mpr hrpos)
        (by rw [hγ]; exact WithTop.coe_lt_top r)
      obtain ⟨hrζ, hrKfront, -⟩ := hsrc
      have hrK : ω.1 r ∈ K := by
        have hmem := hrKfront
        rw [hγ] at hmem
        simp only [WithTop.untopD_coe] at hmem
        exact hK.frontier_subset hmem
      have huζ : (u : WithTop ℝ≥0) < domainExitTime D (ω.shift t) := by
        have hru : ((r : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω := by
          rwa [← hγ]
        have htu : t + u = r := by
          change t + (r - t) = r
          rw [add_comm, tsub_add_cancel_of_le htr.le]
        have h1 : ((t + u : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω := by
          rw [htu]
          exact hru
        rw [hζeq, WithTop.coe_add] at h1
        exact (WithTop.add_lt_add_iff_left (x := (t : WithTop ℝ≥0)) WithTop.coe_ne_top).1 h1
      have huK : (ω.shift t).1 u ∈ K := by
        change ω.1 (u + t) ∈ K
        have htu : u + t = r := by
          change (r - t) + t = r
          exact tsub_add_cancel_of_le htr.le
        rw [htu]
        exact hrK
      exact le_sSup ⟨u, ⟨huζ, huK⟩, rfl⟩

/-- An infinite last exit time remains infinite after shifting by a nonnegative time. -/
private lemma lastExitTime_shift_eq_top {E : Type*} [TopologicalSpace E] {D K : Set E} (ω : ContinuousPath E) {t : ℝ≥0}
    (hγ : lastExitTime D K ω = ⊤) :
    lastExitTime D K (ω.shift t) = ⊤ := by
  have hall : ∀ u : ℝ≥0, (u : WithTop ℝ≥0) < lastExitTime D K (ω.shift t) := by
    intro u
    have h1 : ((t + u : ℝ≥0) : WithTop ℝ≥0) < lastExitTime D K ω := by
      rw [hγ]
      exact WithTop.coe_lt_top (t + u)
    exact ((LastVisits.add_lt_lastExitTime_iff D K ω t u).1 h1).2
  by_contra hne
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hne
  have h := hall u
  rw [hu] at h
  exact lt_irrefl _ h

/-- On the survival event `{t < ζ_D}`, the last exit time after shifting by `t` matches the original
last exit time. -/
private lemma indicator_shift_eq_indicator {d : ℕ} {D K C : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hK : IsClosed K) (hKD : K ⊆ D) (t : ℝ≥0)
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    ({ω | (t : WithTop ℝ≥0) < domainExitTime D ω}).indicator
        (fun ω' => ({ω'' | 0 < lastExitTime D K ω'' ∧ lastExitTime D K ω'' < ⊤ ∧
          ω''.1 ((lastExitTime D K ω'').untopD 0) ∈ C}).indicator
            (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (ω'.shift t)) ω =
      ({ω | (t : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤ ∧
        ω.1 ((lastExitTime D K ω).untopD 0) ∈ C}).indicator
          (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) ω := by
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}
  let T : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω'' | 0 < lastExitTime D K ω'' ∧ lastExitTime D K ω'' < ⊤ ∧
      ω''.1 ((lastExitTime D K ω'').untopD 0) ∈ C}
  let U : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | (t : WithTop ℝ≥0) < lastExitTime D K ω ∧
      lastExitTime D K ω < ⊤ ∧ ω.1 ((lastExitTime D K ω).untopD 0) ∈ C}
  change S.indicator (fun ω' => T.indicator
    (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (ω'.shift t)) ω =
      U.indicator (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) ω
  by_cases htζ : (t : WithTop ℝ≥0) < domainExitTime D ω
  · have hmemS : ω ∈ S := htζ
    rw [Set.indicator_of_mem (s := S) (a := ω) hmemS]
    by_cases hγtop : lastExitTime D K ω = ⊤
    · have hγstop : lastExitTime D K (ω.shift t) = ⊤ := lastExitTime_shift_eq_top ω hγtop
      have hnotT : ω.shift t ∉ T := by
        intro hT
        have hlt := hT.2.1
        rw [hγstop] at hlt
        exact lt_irrefl _ hlt
      have hnotU : ω ∉ U := by
        intro hU
        have hlt := hU.2.1
        rw [hγtop] at hlt
        exact lt_irrefl _ hlt
      rw [Set.indicator_of_notMem (s := T) (a := ω.shift t) hnotT]
      rw [Set.indicator_of_notMem (s := U) (a := ω) hnotU]
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hγtop
      have hγ : lastExitTime D K ω = (r : WithTop ℝ≥0) := hr.symm
      have hγs : lastExitTime D K (ω.shift t) = ((r - t : ℝ≥0) : WithTop ℝ≥0) :=
        lastExitTime_shift_eq hD hK hKD ω htζ hγ
      by_cases htr : t < r
      · have hγs_pos : 0 < lastExitTime D K (ω.shift t) := by
          rw [hγs]
          exact WithTop.coe_lt_coe.mpr (tsub_pos_of_lt htr)
        have hγs_lt : lastExitTime D K (ω.shift t) < ⊤ := by
          rw [hγs]
          exact WithTop.coe_lt_top (r - t)
        have heval : (ω.shift t).1 ((lastExitTime D K (ω.shift t)).untopD 0) =
            ω.1 ((lastExitTime D K ω).untopD 0) := by
          rw [hγs, hγ]
          simp only [WithTop.untopD_coe]
          change ω.1 ((r - t) + t) = ω.1 r
          rw [tsub_add_cancel_of_le htr.le]
        have hpred_iff : ω.shift t ∈ T ↔ ω ∈ U := by
          constructor
          · rintro ⟨-, -, hC⟩
            exact ⟨by rw [hγ]; exact WithTop.coe_lt_coe.mpr htr,
              by rw [hγ]; exact WithTop.coe_lt_top r,
              by simpa [heval] using hC⟩
          · rintro ⟨-, -, hC⟩
            exact ⟨hγs_pos, hγs_lt, by simpa [heval] using hC⟩
        by_cases hpred : ω.shift t ∈ T
        · have hU : ω ∈ U := hpred_iff.1 hpred
          rw [Set.indicator_of_mem (s := T) (a := ω.shift t) hpred,
            Set.indicator_of_mem (s := U) (a := ω) hU]
          rfl
        · have hnotU : ω ∉ U := fun h => hpred (hpred_iff.2 h)
          rw [Set.indicator_of_notMem (s := T) (a := ω.shift t) hpred,
            Set.indicator_of_notMem (s := U) (a := ω) hnotU]
      · have hnot : ¬ (t : WithTop ℝ≥0) < lastExitTime D K ω := by
          rw [hγ]
          exact not_lt.mpr (WithTop.coe_le_coe.mpr (le_of_not_gt htr))
        have hnots : ω.shift t ∉ T := by
          intro hT
          have hpos := hT.1
          rw [hγs, tsub_eq_zero_of_le (le_of_not_gt htr)] at hpos
          exact lt_irrefl _ hpos
        have hnotU : ω ∉ U := fun hU => hnot hU.1
        rw [Set.indicator_of_notMem (s := T) (a := ω.shift t) hnots,
          Set.indicator_of_notMem (s := U) (a := ω) hnotU]
  · have hnotS : ω ∉ S := htζ
    rw [Set.indicator_of_notMem (s := S) (a := ω) hnotS]
    have hle : lastExitTime D K ω ≤ domainExitTime D ω := lastExitTime_le_domainExitTime D K ω
    have hnot : ¬ (t : WithTop ℝ≥0) < lastExitTime D K ω :=
      not_lt.mpr (hle.trans (le_of_not_gt htζ))
    have hnotU : ω ∉ U := fun hU => hnot hU.1
    rw [Set.indicator_of_notMem (s := U) (a := ω) hnotU]

/-- The anchor identity for bounded measurable initial sets gives an almost-everywhere identity
between the quitting kernel and the Green potential of a fixed measurable set. -/
private lemma ae_eq_greenPotential_of_anchor {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D K : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → Bornology.IsBounded A → A ⊆ D →
      (volume.restrict A).bind (quittingKernel Q D K) =
        μ.withDensity (greenPotential Q D (volume.restrict A)))
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : MeasurableSet C) :
    (fun x => quittingKernel Q D K x C) =ᵐ[volume.restrict D] greenPotential Q D (μ.restrict C) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => quittingKernel Q D K x C
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := greenPotential Q D (μ.restrict C)
  have hf : Measurable f := Kernel.measurable_coe (quittingKernel Q D K) hC
  have hg : Measurable g := measurable_greenPotential hQ hD (μ.restrict C)
  have hAeq : ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → Bornology.IsBounded A → A ⊆ D →
      ∫⁻ x in A, f x ∂volume = ∫⁻ x in A, g x ∂volume := by
    intro A hAm hAb hAD
    have h1 : ∫⁻ x in A, f x ∂volume = ((volume.restrict A).bind (quittingKernel Q D K)) C := by
      rw [Measure.bind_apply hC (Kernel.aemeasurable _)]
    have h2 : (μ.withDensity (greenPotential Q D (volume.restrict A))) C =
        ∫⁻ y in C, greenPotential Q D (volume.restrict A) y ∂μ := by
      rw [withDensity_apply _ hC]
    have hswap : (∫⁻ y in C, ∫⁻ x in A, greenFunction Q D x y ∂volume ∂μ) =
        ∫⁻ x in A, ∫⁻ y in C, greenFunction Q D x y ∂μ ∂volume := by
      have hmeas : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          greenFunction Q D p.2 p.1 :=
        (measurable_greenFunction hQ hD).comp measurable_swap
      exact lintegral_lintegral_swap (μ := μ.restrict C) (ν := volume.restrict A)
        (f := fun y x => greenFunction Q D x y) hmeas.aemeasurable
    calc
      ∫⁻ x in A, f x ∂volume
          = ((volume.restrict A).bind (quittingKernel Q D K)) C := h1
      _ = (μ.withDensity (greenPotential Q D (volume.restrict A))) C := by rw [hμ A hAm hAb hAD]
      _ = ∫⁻ y in C, greenPotential Q D (volume.restrict A) y ∂μ := h2
      _ = ∫⁻ y in C, ∫⁻ x in A, greenFunction Q D y x ∂volume ∂μ := rfl
      _ = ∫⁻ y in C, ∫⁻ x in A, greenFunction Q D x y ∂volume ∂μ := by
          refine lintegral_congr fun y => lintegral_congr fun x => ?_
          exact (greenFunction_comm hQ hD x y).symm
      _ = ∫⁻ x in A, ∫⁻ y in C, greenFunction Q D x y ∂μ ∂volume := hswap
      _ = ∫⁻ x in A, g x ∂volume := rfl
  have hball : ∀ n : ℕ, f =ᵐ[volume.restrict (D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ))] g := by
    intro n
    let S : Set (EuclideanSpace ℝ (Fin d)) := D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)
    have hSm : MeasurableSet S := hD.measurableSet.inter Metric.isOpen_ball.measurableSet
    have hSb : Bornology.IsBounded S := Metric.isBounded_ball.subset Set.inter_subset_right
    have hSD : S ⊆ D := Set.inter_subset_left
    have hfin : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSb.measure_lt_top.ne
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf hg ?_
    intro s hs _
    rw [show (volume.restrict S).restrict s = volume.restrict (s ∩ S) from Measure.restrict_restrict hs]
    exact hAeq (s ∩ S) (hs.inter hSm) (hSb.subset Set.inter_subset_right)
      (Set.inter_subset_right.trans hSD)
  have hunion : (⋃ n : ℕ, D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) = D := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨n, hxD, -⟩
      exact hxD
    · intro hxD
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact ⟨n, hxD, by rw [Metric.mem_ball, dist_zero_right]; exact hn⟩
  have hae_union : ∀ᵐ x ∂volume.restrict (⋃ n : ℕ, D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)),
      f x = g x :=
    (ae_restrict_iUnion_iff (fun n : ℕ => D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ))
      (fun x => f x = g x)).2 hball
  rw [hunion] at hae_union
  exact hae_union

/-- The killed transition operators applied to the quitting kernel at a measurable set converge to
the quitting kernel itself as `t ↓ 0`. -/
private lemma tendsto_killedTransition_quittingKernel {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D K : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hK : IsClosed K) (hKD : K ⊆ D)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : MeasurableSet C)
    {x : EuclideanSpace ℝ (Fin d)} :
    Tendsto (fun t : ℝ≥0 => killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t
        (fun y => quittingKernel Q D K y C) x) (𝓝[>] (0 : ℝ≥0)) (𝓝 (quittingKernel Q D K x C)) := by
  let γ := lastExitTime D K
  let S0 : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | 0 < γ ω ∧ γ ω < ⊤ ∧ ω.1 ((γ ω).untopD 0) ∈ C}
  let S : ℝ≥0 → Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := fun t =>
    {ω | (t : WithTop ℝ≥0) < γ ω ∧ γ ω < ⊤ ∧ ω.1 ((γ ω).untopD 0) ∈ C}
  let ξ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := S0.indicator 1
  let F : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun t => (S t).indicator 1
  have hγ : Measurable γ := RandomEvaluation.last hD hK
  have heval : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      ω.1 ((γ ω).untopD 0) := RandomEvaluation.eval hγ
  have hS0 : MeasurableSet S0 :=
    (measurableSet_lt measurable_const hγ).inter
      ((measurableSet_lt hγ measurable_const).inter (heval hC))
  have hS : ∀ t : ℝ≥0, MeasurableSet (S t) := fun t =>
    (measurableSet_lt measurable_const hγ).inter
      ((measurableSet_lt hγ measurable_const).inter (heval hC))
  have hξ : Measurable ξ := measurable_one.indicator hS0
  have hF_meas : ∀ t : ℝ≥0, Measurable (F t) := fun t => measurable_one.indicator (hS t)
  have hquitting : ∀ y : EuclideanSpace ℝ (Fin d), quittingKernel Q D K y C = ∫⁻ ω, ξ ω ∂Q y := by
    intro y
    rw [quittingKernel_apply Q hD hK y hC]
    exact (lintegral_indicator_one hS0).symm
  have hT_f : ∀ (t : ℝ≥0), 0 < t →
      killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t
        (fun y => quittingKernel Q D K y C) x = ∫⁻ ω, F t ω ∂Q x := by
    intro t ht
    have hTfam := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
    have hFset_filt : MeasurableSet[Filtration.pathRightCont
        (S := EuclideanSpace ℝ (Fin d)) Continuous t]
        {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (t : WithTop ℝ≥0) < domainExitTime D ω} :=
      measurableSet_lt_domainExitTime_pathRightCont hD t
    have hFset : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        (t : WithTop ℝ≥0) < domainExitTime D ω} :=
      (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).le t _ hFset_filt
    calc
      killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t
            (fun y => quittingKernel Q D K y C) x
          = ∫⁻ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime D ω},
                quittingKernel Q D K (ω.1 t) C ∂Q x := rfl
      _ = ∫⁻ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime D ω},
                ∫⁻ ω', ξ ω' ∂Q (ω.1 t) ∂Q x := by
          refine setLIntegral_congr_fun hFset ?_
          intro ω _
          exact hquitting (ω.1 t)
      _ = ∫⁻ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime D ω},
                ξ (ω.shift t) ∂Q x := by
          exact (hTfam.setLIntegral_shift_const x t hFset_filt hξ).symm
      _ = ∫⁻ ω, ({ω | (t : WithTop ℝ≥0) < domainExitTime D ω}).indicator
            (fun ω' => ξ (ω'.shift t)) ω ∂Q x :=
          (lintegral_indicator hFset (fun ω' => ξ (ω'.shift t))).symm
      _ = ∫⁻ ω, F t ω ∂Q x := by
          refine lintegral_congr fun ω => ?_
          simpa [F, S, ξ, S0, γ] using indicator_shift_eq_indicator hD hK hKD t ω
  have hF_bound : ∀ t : ℝ≥0, ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)), F t ω ≤ 1 := by
    intro t ω
    by_cases hmem : ω ∈ S t
    · rw [show F t ω = 1 from Set.indicator_of_mem (s := S t) (a := ω) hmem 1]
    · rw [show F t ω = 0 from Set.indicator_of_notMem (s := S t) (a := ω) hmem 1]
      exact zero_le
  have hF_lim : ∀ᵐ ω ∂Q x, Tendsto (fun t : ℝ≥0 => F t ω) (𝓝[>] (0 : ℝ≥0)) (𝓝 (ξ ω)) := by
    refine ae_of_all _ fun ω => ?_
    by_cases hpred : ω ∈ S0
    · have hξω : ξ ω = 1 := Set.indicator_of_mem (s := S0) (a := ω) hpred 1
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hpred.2.1.ne
      have hγr : γ ω = (r : WithTop ℝ≥0) := hr.symm
      have hrpos : 0 < r := WithTop.coe_lt_coe.1 (by simpa [hγr] using hpred.1)
      have hev : ∀ᶠ t : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), t < r :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hrpos)
      have hev_eq : (fun _ : ℝ≥0 => ξ ω) =ᶠ[𝓝[>] (0 : ℝ≥0)] (fun t : ℝ≥0 => F t ω) := by
        filter_upwards [hev] with t ht
        rw [hξω]
        change 1 = (S t).indicator 1 ω
        exact (Set.indicator_of_mem (s := S t) (a := ω)
          ⟨by rw [hγr]; exact WithTop.coe_lt_coe.mpr ht, hpred.2⟩ 1).symm
      exact Filter.Tendsto.congr' hev_eq tendsto_const_nhds
    · have hξ0 : ξ ω = 0 := Set.indicator_of_notMem (s := S0) (a := ω) hpred 1
      have hev_eq : (fun _ : ℝ≥0 => ξ ω) =ᶠ[𝓝[>] (0 : ℝ≥0)] (fun t : ℝ≥0 => F t ω) := by
        by_cases hmemC : ω.1 ((γ ω).untopD 0) ∈ C
        · by_cases hpos : 0 < γ ω
          · have htop : γ ω = ⊤ := by
              by_contra hne
              exact hpred ⟨hpos, lt_top_iff_ne_top.mpr hne, hmemC⟩
            filter_upwards with t
            rw [hξ0]
            change 0 = (S t).indicator 1 ω
            exact (Set.indicator_of_notMem (s := S t) (a := ω) (by
              intro h
              have hlt := h.2.1
              rw [htop] at hlt
              exact lt_irrefl _ hlt) 1).symm
          · have hγ0 : γ ω = 0 := le_antisymm (not_lt.mp hpos) zero_le
            filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ≥0))] with t ht
            rw [hξ0]
            change 0 = (S t).indicator 1 ω
            exact (Set.indicator_of_notMem (s := S t) (a := ω) (by
              intro h
              have hlt := h.1
              rw [hγ0] at hlt
              have htpos : (0 : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr ht
              exact not_lt_of_ge (le_of_lt htpos) hlt) 1).symm
        · filter_upwards with t
          rw [hξ0]
          change 0 = (S t).indicator 1 ω
          exact (Set.indicator_of_notMem (s := S t) (a := ω) (fun h => hmemC h.2.2) 1).symm
      exact Filter.Tendsto.congr' hev_eq tendsto_const_nhds
  have hprob : IsProbabilityMeasure (Q x) :=
    (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  have hF_fin : ∫⁻ ω, (1 : ℝ≥0∞) ∂Q x ≠ ⊤ := by
    rw [lintegral_one, measure_univ]
    exact ENNReal.one_ne_top
  have hDCT := tendsto_lintegral_filter_of_dominated_convergence
    (μ := Q x) (l := 𝓝[>] (0 : ℝ≥0))
    (F := F) (f := ξ) (bound := fun _ => (1 : ℝ≥0∞))
    (Eventually.of_forall fun t => hF_meas t)
    (Eventually.of_forall fun t => ae_of_all _ fun ω => hF_bound t ω)
    hF_fin hF_lim
  have hlim : ∫⁻ ω, ξ ω ∂Q x = quittingKernel Q D K x C := (hquitting x).symm
  rw [← hlim]
  refine Filter.Tendsto.congr' ?_ hDCT
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ≥0))] with t ht
  exact (hT_f t ht).symm

/-- [kallenberg2021], Theorem 34.14 (i) (Chung): for a Greenian open set `D` and a compact set
`K ⊆ D`, the measure `μ_K^D = equilibriumMeasure Q D K` is finite, it is carried by the boundary of
`K`, and `L_K^D(x, dy) = g^D(x, y) μ_K^D(dy)` for every `x ∈ D`. The boundary of `K` need not be
regular. For `x ∈ ∂K` and `d ≥ 2` the density is infinite at `y = x`, but `{x}` has mass `0` for
both measures. -/
theorem isEquilibriumMeasure_equilibriumMeasure (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ D) :
    IsEquilibriumMeasure Q D K (equilibriumMeasure Q D K) := by
  obtain ⟨μ, hμfin, hμfront, hμanchor⟩ := AnchorMeasure.anchor hQ hD hG hK hKD
  have hfin : IsFiniteMeasure μ := hμfin
  have hqeq : ∀ x ∈ D, quittingKernel Q D K x = μ.withDensity (greenFunction Q D x) := by
    intro x hx
    ext C hC
    let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y => quittingKernel Q D K y C
    let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := greenPotential Q D (μ.restrict C)
    have hae : f =ᵐ[volume.restrict D] g :=
      ae_eq_greenPotential_of_anchor hQ hD hμanchor hC
    have hf : Measurable f := Kernel.measurable_coe (quittingKernel Q D K) hC
    have hg : Measurable g := measurable_greenPotential hQ hD (μ.restrict C)
    have htrans_eq : ∀ t : ℝ≥0, 0 < t →
        killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t f x =
          killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t g x := by
      intro t ht
      rw [killedTransitionENNReal_eq_lintegral hQ hD ht hf hx,
          killedTransitionENNReal_eq_lintegral hQ hD ht hg hx]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_imp_of_ae_restrict hae] with y hy
      by_cases hyD : y ∈ D
      · rw [hy hyD]
      · rw [killedDensity_of_notMem_right x hyD, ENNReal.ofReal_zero, zero_mul, zero_mul]
    have hTendsto_f : Tendsto (fun t : ℝ≥0 =>
        killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t f x)
        (𝓝[>] (0 : ℝ≥0)) (𝓝 (f x)) :=
      tendsto_killedTransition_quittingKernel hQ hD hK.isClosed hKD hC
    have hTendsto_g : Tendsto (fun t : ℝ≥0 =>
        killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t g x)
        (𝓝[>] (0 : ℝ≥0)) (𝓝 (g x)) :=
      (isExcessiveOn_greenPotential hQ hD (μ.restrict C)).tendsto x hx
    have hTendsto_f' : Tendsto (fun t : ℝ≥0 =>
        killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t f x)
        (𝓝[>] (0 : ℝ≥0)) (𝓝 (g x)) := by
      refine Filter.Tendsto.congr' ?_ hTendsto_g
      filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ≥0))] with t ht
      exact (htrans_eq t ht).symm
    have hfg : f x = g x := tendsto_nhds_unique hTendsto_f hTendsto_f'
    rw [withDensity_apply _ hC]
    exact hfg
  have hμequil : IsEquilibriumMeasure Q D K μ := ⟨hμfin, hμfront, hqeq⟩
  have hex : ∃ μ, IsEquilibriumMeasure Q D K μ := ⟨μ, hμequil⟩
  unfold equilibriumMeasure
  rw [dite_eq_left hex]
  exact hex.choose_spec

end Kallenberg.Internal.PotentialTheory

