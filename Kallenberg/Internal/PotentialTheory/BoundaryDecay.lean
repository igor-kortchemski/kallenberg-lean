/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.BallGreen
public import Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
-- `import all` for the private `greenPotential_eq_lintegral_killedDensity`, `killedTransitionENNReal_greenPotential_eq_setLIntegral`
import all Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
public import Kallenberg.Internal.PotentialTheory.GreenianDomains
-- `import all` for the private `not_exists_ae_domainExitTime_lt_top_fin_zero`
import all Kallenberg.Internal.PotentialTheory.GreenianDomains
import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
import Kallenberg.Internal.PotentialTheory.RegularBoundaryLimits
import Kallenberg.Internal.PotentialTheory.BoundedGreenPotentials
import Kallenberg.Internal.JumpProcess.Points

/-! # Auxiliary results: Occupation near a regular boundary

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.GreenFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- In [kallenberg2021], Theorem 34.8 (iii), let `D` be a Greenian open set and `b` a regular
boundary point. For every `y`, `g^D(x, y) → 0` as `x → b` in `D`. The limit is taken in `[0, ∞]`.
For `y ∉ D` the function is `0`. -/
theorem tendsto_greenFunction_of_isRegularBoundaryPoint {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {b : EuclideanSpace ℝ (Fin d)} (hb : IsRegularBoundaryPoint Q D b) (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun x ↦ greenFunction Q D x y) (𝓝[D] b) (𝓝 0) := by
  classical
  by_cases hyD : y ∈ D
  swap
  · have hzero : (fun x ↦ greenFunction Q D x y) = fun _ ↦ 0 :=
      funext fun x ↦ GreenSymmetry.greenFunction_eq_zero_of_notMem Q D x y (Or.inr hyD)
    rw [hzero]
    exact tendsto_const_nhds
  by_cases hd0 : d = 0
  · subst d
    exfalso
    rcases hG with h3 | hfin
    · omega
    · exact (not_exists_ae_domainExitTime_lt_top_fin_zero hQ) ⟨y, hyD, hfin y hyD⟩
  let boundaryDecayNeZero : NeZero d := ⟨hd0⟩
  obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp hD y hyD
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hRpos
  have hr_lt : r < R := by
    dsimp [r]
    exact half_lt_self hRpos
  have hclosed_sub_D : Metric.closedBall y r ⊆ D :=
    (Metric.closedBall_subset_ball hr_lt).trans hRsub
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Metric.ball y r)
  let v : ℝ≥0∞ := volume (Metric.ball y r)
  have hv0 : v ≠ 0 := by
    have hpos : 0 < volume (Metric.ball y r) := Metric.measure_ball_pos volume y hr
    exact ne_of_gt hpos
  have hvt : v ≠ ⊤ := by
    have hlt : volume (Metric.ball y r) < ⊤ := measure_ball_lt_top
    exact ne_of_lt hlt
  obtain ⟨C, hC⟩ := exists_greenPotential_restrict_le (B := Metric.ball y r) hQ hD hG Metric.isBounded_ball
  have hb_notD : b ∉ D := by
    intro hbD
    have hmem : b ∈ D ∩ frontier D := ⟨hbD, hb.1⟩
    rw [hD.inter_frontier_eq] at hmem
    exact hmem
  have hb_not_closed : b ∉ Metric.closedBall y r :=
    fun hbcl ↦ hb_notD (hclosed_sub_D hbcl)
  have hcompl_mem : (Metric.closedBall y r)ᶜ ∈ 𝓝 b :=
    Metric.isClosed_closedBall.isOpen_compl.mem_nhds hb_not_closed
  have hx_not_ball : ∀ᶠ x in 𝓝[D] b, x ∉ Metric.ball y r := by
    filter_upwards [nhdsWithin_le_nhds hcompl_mem] with x hx hxball
    exact hx (Metric.ball_subset_closedBall hxball)
  have hx_in_D : ∀ᶠ x in 𝓝[D] b, x ∈ D := self_mem_nhdsWithin
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hvε_pos : 0 < v * ε := ENNReal.mul_pos hv0 hε.ne'
  have hhalf_pos : 0 < (v * ε) / 2 := ENNReal.half_pos hvε_pos.ne'
  rcases ENNReal.lt_iff_exists_nnreal_btwn.1 hhalf_pos with ⟨s, hs_enn_pos, hs_lt_half⟩
  have hs_pos : 0 < s := ENNReal.coe_pos.mp hs_enn_pos
  rcases ENNReal.exists_nnreal_pos_mul_lt (a := (C : ℝ≥0∞)) (b := (v * ε) / 2)
      ENNReal.coe_ne_top hhalf_pos.ne' with ⟨η, hηpos, hη_lt_half⟩
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | (s : WithTop ℝ≥0) < domainExitTime D ω}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_domainExitTime hD)
  have hsurv_tendsto :
      Tendsto (fun x ↦ Q x S) (𝓝 b) (𝓝 0) :=
    tendsto_measure_lt_domainExitTime_of_isRegularBoundaryPoint hQ hD hb hs_pos
  have hsurv_lt : ∀ᶠ x in 𝓝 b, Q x S < (η : ℝ≥0∞) :=
    hsurv_tendsto.eventually_lt_const (ENNReal.coe_pos.2 hηpos)
  have hsurv_lt_within : ∀ᶠ x in 𝓝[D] b, Q x S < (η : ℝ≥0∞) :=
    nhdsWithin_le_nhds hsurv_lt
  filter_upwards [hx_in_D, hx_not_ball, hsurv_lt_within] with x hxD hxnotball hsurv
  let h : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun t z ↦
    ∫⁻ w, ENNReal.ofReal (killedDensity Q D t z w) ∂μ
  have hshort : ∫⁻ t in Set.Iic s, h t x ∂lebesgueNNReal ≤ (s : ℝ≥0∞) := by
    have hIic_eq : Set.Iic s = ({0} : Set ℝ≥0) ∪ Set.Ioc 0 s := by
      ext t
      constructor
      · intro ht
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0 | hpos
        · left
          exact h0.symm
        · right
          exact ⟨hpos, ht⟩
      · rintro (h0 | ⟨hpos, hts⟩)
        · rw [Set.mem_singleton_iff] at h0
          rw [h0]
          exact (zero_le : (0 : ℝ≥0) ≤ s)
        · exact hts
    have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioc 0 s) := by
      rw [Set.disjoint_singleton_left]
      simp
    have hsingle : ∫⁻ t in ({0} : Set ℝ≥0), h t x ∂lebesgueNNReal = 0 := by
      rw [Measure.restrict_eq_zero.2 (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0),
        lintegral_zero_measure]
    have hIoc : ∫⁻ t in Set.Ioc (0 : ℝ≥0) s, h t x ∂lebesgueNNReal ≤ (s : ℝ≥0∞) := by
      calc
        ∫⁻ t in Set.Ioc (0 : ℝ≥0) s, h t x ∂lebesgueNNReal
            ≤ ∫⁻ t in Set.Ioc (0 : ℝ≥0) s, (1 : ℝ≥0∞) ∂lebesgueNNReal := by
              refine setLIntegral_mono' measurableSet_Ioc ?_
              intro t ht
              dsimp [h, μ]
              exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
                (lintegral_killedDensity_le_one hQ ht.1 x)
        _ = (s : ℝ≥0∞) := by
              rw [setLIntegral_one]
              simpa using (Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc (0 : ℝ≥0) s)
    rw [hIic_eq, lintegral_union measurableSet_Ioc hdisj, hsingle, zero_add]
    exact hIoc
  have htail :
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s
          (greenPotential Q D μ) x ≤ (C : ℝ≥0∞) * Q x S := by
    rw [killedTransitionENNReal]
    calc
      ∫⁻ ω in S, greenPotential Q D μ (ω.1 s) ∂Q x
          ≤ ∫⁻ ω in S, (C : ℝ≥0∞) ∂Q x := by
            refine setLIntegral_mono' hS_meas ?_
            intro ω _
            exact hC (ω.1 s)
      _ = (C : ℝ≥0∞) * Q x S := by
            rw [setLIntegral_const]
  have hpot_le :
      greenPotential Q D μ x ≤ (s : ℝ≥0∞) + (C : ℝ≥0∞) * Q x S := by
    have hG_eq := greenPotential_eq_lintegral_killedDensity hQ hD μ x
    have hT_eq := killedTransitionENNReal_greenPotential_eq_setLIntegral hQ hD μ s hxD
    have hsplit :
        ∫⁻ t in Set.Ioi s, h t x ∂lebesgueNNReal +
            ∫⁻ t in Set.Iic s, h t x ∂lebesgueNNReal =
          ∫⁻ t, h t x ∂lebesgueNNReal := by
      have hadd := lintegral_add_compl (μ := lebesgueNNReal) (fun t : ℝ≥0 ↦ h t x)
        (measurableSet_Ioi (a := s))
      rw [Set.compl_Ioi] at hadd
      exact hadd
    calc
      greenPotential Q D μ x = ∫⁻ t, h t x ∂lebesgueNNReal := hG_eq
      _ = ∫⁻ t in Set.Ioi s, h t x ∂lebesgueNNReal +
            ∫⁻ t in Set.Iic s, h t x ∂lebesgueNNReal := hsplit.symm
      _ = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s
            (greenPotential Q D μ) x +
            ∫⁻ t in Set.Iic s, h t x ∂lebesgueNNReal := by rw [← hT_eq]
      _ ≤ (C : ℝ≥0∞) * Q x S + (s : ℝ≥0∞) := add_le_add htail hshort
      _ = (s : ℝ≥0∞) + (C : ℝ≥0∞) * Q x S := add_comm _ _
  have hterm_lt : (C : ℝ≥0∞) * Q x S < (v * ε) / 2 := by
    calc
      (C : ℝ≥0∞) * Q x S ≤ (C : ℝ≥0∞) * (η : ℝ≥0∞) :=
        mul_le_mul_right hsurv.le _
      _ = (η : ℝ≥0∞) * (C : ℝ≥0∞) := mul_comm _ _
      _ < (v * ε) / 2 := hη_lt_half
  have hpot_lt : greenPotential Q D μ x < v * ε := by
    calc
      greenPotential Q D μ x ≤ (s : ℝ≥0∞) + (C : ℝ≥0∞) * Q x S := hpot_le
      _ < (v * ε) / 2 + (v * ε) / 2 := ENNReal.add_lt_add hs_lt_half hterm_lt
      _ = v * ε := ENNReal.add_halves (v * ε)
  have havg := BallGreen.average hQ hD x y hclosed_sub_D hxnotball
  have havg' : v * greenFunction Q D x y = greenPotential Q D μ x := by
    dsimp [v, μ]
    exact havg.symm
  have hmul_lt : v * greenFunction Q D x y < v * ε := by
    rw [havg']
    exact hpot_lt
  exact ((ENNReal.mul_lt_mul_iff_right hv0 hvt).1 hmul_lt).le

end Kallenberg.Internal.PotentialTheory
