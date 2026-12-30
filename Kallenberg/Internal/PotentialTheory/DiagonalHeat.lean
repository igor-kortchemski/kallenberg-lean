/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
-- `import all` for the private `ae_le_norm_eval_sub`, `integrable_exitIntegrand`
import all Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
public import Kallenberg.Internal.PotentialTheory.GreenianDomains
-- `import all` for the private `not_exists_ae_domainExitTime_lt_top_fin_zero`
import all Kallenberg.Internal.PotentialTheory.GreenianDomains
import Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Kallenberg.PotentialTheory.KilledDensity
import Kallenberg.Internal.PotentialTheory.GreenSymmetry
import Kallenberg.Internal.PotentialTheory.BallGreen
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Internal.JumpProcess.Points
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Auxiliary results: Short time divergence and finite tails

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.GreenFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- Splitting a lower Lebesgue integral over `ℝ≥0` at `1`: the point `0` has measure zero. -/
private lemma lintegral_split_at_one (F : ℝ≥0 → ℝ≥0∞) :
    (∫⁻ t : ℝ≥0, F t ∂lebesgueNNReal) =
      (∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, F t ∂lebesgueNNReal) +
        (∫⁻ t in Set.Ioi (1 : ℝ≥0), F t ∂lebesgueNNReal) := by
  have hcompl : (Set.Ioc (0 : ℝ≥0) 1 ∪ Set.Ioi 1)ᶜ = {0} := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Ioc, Set.mem_Ioi,
      Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      have ht0 : ¬ (0 < t) := fun h0 => h1 ⟨h0, not_lt.1 h2⟩
      exact le_antisymm (not_lt.1 ht0) (bot_le : (0 : ℝ≥0) ≤ t)
    · rintro rfl
      constructor
      · simp
      · simp
  have hae : (Set.Ioc (0 : ℝ≥0) 1 ∪ Set.Ioi 1) =ᵐ[lebesgueNNReal] Set.univ := by
    rw [ae_eq_univ, hcompl]
    exact Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
  have hae' : lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1 ∪ Set.Ioi 1) = lebesgueNNReal := by
    rw [Measure.restrict_congr_set hae]
    exact Measure.restrict_univ
  have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) 1) (Set.Ioi 1) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact (not_lt_of_ge ht1.2) ht2
  have step1 : (∫⁻ t : ℝ≥0, F t ∂lebesgueNNReal) =
      ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1 ∪ Set.Ioi 1, F t ∂lebesgueNNReal := by
    conv_lhs => rw [← hae']
  rw [step1, lintegral_union measurableSet_Ioi hdisj]

/-- The Gaussian power `t ↦ (2π t)^(-d/2)` is integrable on `(0, 1]` when `d < 2`. -/
private lemma integrableOn_gaussian_rpow_Ioc_one (n : ℕ) (hn : n < 2) :
    IntegrableOn (fun t : ℝ => (2 * Real.pi * t) ^ (-(n : ℝ) / 2)) (Set.Ioc 0 1) := by
  have hI : IntegrableOn (fun t : ℝ => t ^ (-(n : ℝ) / 2)) (Set.Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    have : (n : ℝ) < 2 := by exact_mod_cast hn
    linarith
  have hpow : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (2 * Real.pi * t) ^ (-(n : ℝ) / 2) = (2 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) := by
    intro t ht
    rw [Real.mul_rpow (by positivity) (le_of_lt ht.1)]
  refine (hI.const_mul ((2 * Real.pi) ^ (-(n : ℝ) / 2))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (hpow t ht).symm

/-- The Gaussian power `t ↦ (2π t)^(-d/2)` is not integrable on `(0, 1]` when `d ≥ 2`. -/
private lemma not_integrableOn_gaussian_rpow_Ioc_one (n : ℕ) (hn : 2 ≤ n) :
    ¬ IntegrableOn (fun t : ℝ => (2 * Real.pi * t) ^ (-(n : ℝ) / 2)) (Set.Ioc 0 1) := by
  intro h
  have hpow : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (2 * Real.pi * t) ^ (-(n : ℝ) / 2) = (2 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) := by
    intro t ht
    rw [Real.mul_rpow (by positivity) (le_of_lt ht.1)]
  have h2 : IntegrableOn (fun t : ℝ => (2 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2)) (Set.Ioc 0 1) :=
    h.congr_fun (fun t ht => hpow t ht) measurableSet_Ioc
  have hc : (2 * Real.pi) ^ (-(n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h3 : IntegrableOn (fun t : ℝ =>
      ((2 * Real.pi) ^ (-(n : ℝ) / 2))⁻¹ * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2)))
      (Set.Ioc 0 1) :=
    h2.const_mul ((2 * Real.pi) ^ (-(n : ℝ) / 2))⁻¹
  have hI : IntegrableOn (fun t : ℝ => t ^ (-(n : ℝ) / 2)) (Set.Ioc 0 1) := by
    refine h3.congr_fun (fun t _ => ?_) measurableSet_Ioc
    field_simp [hc]
  have hIoo : IntegrableOn (fun t : ℝ => t ^ (-(n : ℝ) / 2)) (Set.Ioo 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).1 hI
  have hiff := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hIoo
  have hge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- The lower Lebesgue integral of the Gaussian power on `(0, 1]` is infinite when `d ≥ 2`. -/
private lemma lintegral_gaussian_rpow_Ioc_one_eq_top (n : ℕ) (hn : 2 ≤ n) :
    (∫⁻ t in Set.Ioc (0 : ℝ≥0) 1,
      ENNReal.ofReal ((2 * Real.pi * (t : ℝ)) ^ (-(n : ℝ) / 2)) ∂lebesgueNNReal) = ⊤ := by
  rw [Kallenberg.Internal.BrownianCalculus.lintegral_Ioc_lebesgueNNReal_eq
    (F := fun x : ℝ => ENNReal.ofReal ((2 * Real.pi * x) ^ (-(n : ℝ) / 2))) (a := 0) (b := 1)]
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (2 * Real.pi * t) ^ (-(n : ℝ) / 2))
      (volume.restrict (Set.Ioc 0 1)) :=
    (by fun_prop : Measurable (fun t : ℝ => (2 * Real.pi * t) ^ (-(n : ℝ) / 2))).aestronglyMeasurable
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 1)]
      (fun t : ℝ => (2 * Real.pi * t) ^ (-(n : ℝ) / 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg (mul_nonneg (by positivity) ht.1.le) _
  by_contra hne
  exact not_integrableOn_gaussian_rpow_Ioc_one n hn
    ((MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).1 hne)

/-- The tail integral of the killed density on the diagonal after time `1` is finite. -/
private lemma lintegral_Ioi_one_killedDensity_self_lt_top
    {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∫⁻ s in Set.Ioi (1 : ℝ≥0), ENNReal.ofReal (killedDensity Q D s x x) ∂lebesgueNNReal < ⊤ := by
  classical
  have hmeasg : Measurable (fun z : EuclideanSpace ℝ (Fin d) => greenFunction Q D z x) :=
    (measurable_greenFunction hQ hD).comp (measurable_id.prodMk measurable_const)
  have hT1 : ∫⁻ s in Set.Ioi (1 : ℝ≥0), ENNReal.ofReal (killedDensity Q D s x x) ∂lebesgueNNReal =
      killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) 1
        (fun z => greenFunction Q D z x) x :=
    (killedTransitionENNReal_greenFunction hQ hD 1 hx x).symm
  rw [hT1, killedTransitionENNReal_eq_lintegral hQ hD (by norm_num) hmeasg hx]
  obtain ⟨r, hr, _⟩ := Metric.isOpen_iff.1 hD x hx
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x r
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hsymm : ∀ y, greenFunction Q D y x = greenFunction Q D x y :=
    fun y => greenFunction_comm hQ hD y x
  obtain ⟨C₁, hC₁⟩ := exists_greenPotential_restrict_le (B := B) hQ hD hG Metric.isBounded_ball
  have hball_green : ∫⁻ y in B, greenFunction Q D y x ∂volume =
      greenPotential Q D (volume.restrict B) x := by
    rw [greenPotential]
    exact setLIntegral_congr_fun hB_meas fun y _ => hsymm y
  have hball_lt :
      ∫⁻ y in B, ENNReal.ofReal (killedDensity Q D 1 x y) * greenFunction Q D y x ∂volume < ⊤ := by
    have hc_lt : ENNReal.ofReal ((2 * Real.pi * ((1 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2)) < ⊤ :=
      ENNReal.ofReal_lt_top
    calc
      ∫⁻ y in B, ENNReal.ofReal (killedDensity Q D 1 x y) * greenFunction Q D y x ∂volume
          ≤ ∫⁻ y in B, ENNReal.ofReal ((2 * Real.pi * ((1 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2)) *
              greenFunction Q D y x ∂volume := by
            refine setLIntegral_mono' hB_meas fun y _ => ?_
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (killedDensity_le_rpow Q D 1 x y)) _
      _ = ENNReal.ofReal ((2 * Real.pi * ((1 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2)) *
            ∫⁻ y in B, greenFunction Q D y x ∂volume := by
            simpa using lintegral_const_mul' (μ := volume.restrict B)
              (ENNReal.ofReal ((2 * Real.pi * ((1 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2)))
              (fun y => greenFunction Q D y x) hc_lt.ne
      _ ≤ ENNReal.ofReal ((2 * Real.pi * ((1 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2)) * (C₁ : ℝ≥0∞) := by
            rw [hball_green]
            exact mul_le_mul_right (hC₁ x) _
      _ < ⊤ := ENNReal.mul_lt_top hc_lt ENNReal.coe_lt_top
  have hBc_lt :
      ∫⁻ y in Bᶜ, ENNReal.ofReal (killedDensity Q D 1 x y) * greenFunction Q D y x ∂volume < ⊤ := by
    have hxK : ({x} : Set (EuclideanSpace ℝ (Fin d))) ⊆ D := by
      rw [Set.singleton_subset_iff]; exact hx
    have hxB : ({x} : Set (EuclideanSpace ℝ (Fin d))) ⊆ B := by
      rw [Set.singleton_subset_iff]; exact Metric.mem_ball_self hr
    obtain ⟨C₂, hC₂⟩ := BallGreen.separated hQ hD hG isCompact_singleton hxK Metric.isOpen_ball hxB
    have hc₂_lt : (C₂ : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
    calc
      ∫⁻ y in Bᶜ, ENNReal.ofReal (killedDensity Q D 1 x y) * greenFunction Q D y x ∂volume
          ≤ ∫⁻ y in Bᶜ, ENNReal.ofReal (killedDensity Q D 1 x y) * (C₂ : ℝ≥0∞) ∂volume := by
            refine setLIntegral_mono' hB_meas.compl fun y hy => ?_
            have hb : greenFunction Q D y x ≤ (C₂ : ℝ≥0∞) :=
              hC₂ y hy x (Set.mem_singleton_iff.2 rfl)
            exact mul_le_mul_right hb _
      _ = (∫⁻ y in Bᶜ, ENNReal.ofReal (killedDensity Q D 1 x y) ∂volume) * (C₂ : ℝ≥0∞) := by
            simpa using lintegral_mul_const' (μ := volume.restrict Bᶜ)
              ((C₂ : ℝ≥0∞)) (fun y => ENNReal.ofReal (killedDensity Q D 1 x y)) hc₂_lt.ne
      _ ≤ (∫⁻ y, ENNReal.ofReal (killedDensity Q D 1 x y) ∂volume) * (C₂ : ℝ≥0∞) := by
            exact mul_le_mul_left (setLIntegral_le_lintegral Bᶜ _) _
      _ ≤ 1 * (C₂ : ℝ≥0∞) := by
            exact mul_le_mul_left (lintegral_killedDensity_le_one hQ (by norm_num) x) _
      _ = (C₂ : ℝ≥0∞) := by rw [one_mul]
      _ < ⊤ := ENNReal.coe_lt_top
  rw [← lintegral_add_compl (μ := volume)
    (f := fun y => ENNReal.ofReal (killedDensity Q D 1 x y) * greenFunction Q D y x) hB_meas]
  exact ENNReal.add_lt_top.2 ⟨hball_lt, hBc_lt⟩

/-- On `(0, 1]` in dimension `1`, the killed density on the diagonal has finite integral. -/
private lemma lintegral_Ioc_zero_one_killedDensity_self_lt_top
    {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hd : d = 1) :
    ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, ENNReal.ofReal (killedDensity Q D t x x) ∂lebesgueNNReal < ⊤ := by
  have hint : IntegrableOn (fun t : ℝ => (2 * Real.pi * t) ^ (-(d : ℝ) / 2)) (Set.Ioc 0 1) :=
    integrableOn_gaussian_rpow_Ioc_one d (by omega)
  calc
    ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, ENNReal.ofReal (killedDensity Q D t x x) ∂lebesgueNNReal
        ≤ ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1,
            ENNReal.ofReal ((2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2)) ∂lebesgueNNReal := by
          refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
          exact ENNReal.ofReal_le_ofReal (killedDensity_le_rpow Q D t x x)
    _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal ((2 * Real.pi * t) ^ (-(d : ℝ) / 2)) ∂volume := by
          rw [Kallenberg.Internal.BrownianCalculus.lintegral_Ioc_lebesgueNNReal_eq
            (F := fun t : ℝ => ENNReal.ofReal ((2 * Real.pi * t) ^ (-(d : ℝ) / 2))) (a := 0) (b := 1)]
          norm_num
    _ = ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, (2 * Real.pi * t) ^ (-(d : ℝ) / 2) ∂volume) := by
          exact (ofReal_integral_eq_lintegral_ofReal hint (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact Real.rpow_nonneg (mul_nonneg (by positivity) ht.1.le) _)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Suppose the ball of radius `ε` about `x ∈ D` lies in `D`, and `C ≥ 0` bounds the free density at
distances at least `ε` at all times. Then the killed density at `(x, x)` plus `C` is at least
`(2πt)^(-d/2)` for every `t ≥ 0`. -/
private lemma killedDensity_self_add_const_ge
    {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    {ε : ℝ} (hεD : Metric.ball x ε ⊆ D)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (s : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)), ε ≤ ‖z‖ →
      (brownianDensity d s z).toReal ≤ C)
    {t : ℝ≥0} :
    (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2) ≤ killedDensity Q D t x x + C := by
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | domainExitTime D ω < t}
  have hprob : IsProbabilityMeasure (Q x) :=
    (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  have hint := integrable_exitIntegrand hQ hD t hx hx
  have hae : ∀ᵐ ω ∂((Q x).restrict S),
      (brownianDensity d (t - (domainExitTime D ω).untopD 0)
        (ω.1 ((domainExitTime D ω).untopD 0) - x)).toReal ≤ C := by
    filter_upwards [ae_le_norm_eval_sub hQ hD t hx] with ω hω
    exact hC _ _ (hω ε x hεD)
  have hSdoc : (Q x) S ≤ 1 := by
    calc Q x S ≤ Q x Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hSreal : (Q x S).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hSdoc
  have hE : ∫ ω in S, (brownianDensity d (t - (domainExitTime D ω).untopD 0)
        (ω.1 ((domainExitTime D ω).untopD 0) - x)).toReal ∂Q x ≤ C := by
    calc
      ∫ ω in S, (brownianDensity d (t - (domainExitTime D ω).untopD 0)
            (ω.1 ((domainExitTime D ω).untopD 0) - x)).toReal ∂Q x
          = ∫ ω, (brownianDensity d (t - (domainExitTime D ω).untopD 0)
              (ω.1 ((domainExitTime D ω).untopD 0) - x)).toReal ∂((Q x).restrict S) := rfl
      _ ≤ ∫ ω, C ∂((Q x).restrict S) := by
            refine integral_mono_ae hint (integrable_const C) ?_
            filter_upwards [hae] with ω hω
            exact hω
      _ = C * (Q x S).toReal := by
            rw [integral_const, measureReal_def, smul_eq_mul, Measure.restrict_apply_univ, mul_comm]
      _ ≤ C := by
            calc C * (Q x S).toReal ≤ C * 1 := by
                  exact mul_le_mul_of_nonneg_left hSreal hC0
              _ = C := by rw [mul_one]
  have hfree : (brownianDensity d t (x - x)).toReal = (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2) := by
    rw [toReal_brownianDensity]
    simp
  rw [killedDensity_of_mem (t := t) (x := x) (y := x) hx hx, hfree]
  linarith

/-- On `(0, 1]` in dimension `d ≥ 2`, the killed density on the diagonal has infinite integral. -/
private lemma lintegral_Ioc_zero_one_killedDensity_self_eq_top
    {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hd : 2 ≤ d) :
    ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, ENNReal.ofReal (killedDensity Q D t x x) ∂lebesgueNNReal = ⊤ := by
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD x hx
  obtain ⟨C, hC0, hC⟩ := exists_forall_toReal_brownianDensity_le d hε
  have hfree := lintegral_gaussian_rpow_Ioc_one_eq_top d hd
  have hmeas : Measurable (fun t : ℝ≥0 => ENNReal.ofReal (killedDensity Q D t x x)) := by
    have hpair : Measurable (fun t : ℝ≥0 =>
        (t, (x, x)) : ℝ≥0 → ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      measurable_id.prodMk (measurable_const.prodMk measurable_const)
    have h := (measurable_killedDensity hQ hD).comp hpair
    exact h.ennreal_ofReal
  have hconst : (∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, ENNReal.ofReal C ∂lebesgueNNReal) = ENNReal.ofReal C := by
    rw [lintegral_const, Measure.restrict_apply_univ, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hle : (∫⁻ t in Set.Ioc (0 : ℝ≥0) 1,
        ENNReal.ofReal ((2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2)) ∂lebesgueNNReal) ≤
      ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1,
        (ENNReal.ofReal (killedDensity Q D t x x) + ENNReal.ofReal C) ∂lebesgueNNReal := by
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    have hpos : 0 < t := ht.1
    have h := killedDensity_self_add_const_ge (t := t) hQ hD hx hεD hC0 hC
    calc
      ENNReal.ofReal ((2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2))
          ≤ ENNReal.ofReal (killedDensity Q D t x x + C) := ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal (killedDensity Q D t x x) + ENNReal.ofReal C :=
          ENNReal.ofReal_add (killedDensity_nonneg hQ hD hpos x x) hC0
  have hadd : (∫⁻ t in Set.Ioc (0 : ℝ≥0) 1,
        (ENNReal.ofReal (killedDensity Q D t x x) + ENNReal.ofReal C) ∂lebesgueNNReal) =
      (∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, ENNReal.ofReal (killedDensity Q D t x x) ∂lebesgueNNReal)
        + ENNReal.ofReal C := by
    rw [lintegral_add_left (μ := lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) hmeas, hconst]
  rw [hadd] at hle
  rw [hfree] at hle
  have htop : (∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, ENNReal.ofReal (killedDensity Q D t x x) ∂lebesgueNNReal)
      + ENNReal.ofReal C = ⊤ := top_unique hle
  rcases ENNReal.add_eq_top.1 htop with h | h
  · exact h
  · exact (ENNReal.ofReal_ne_top h).elim

/-- The Green function on the diagonal is finite in dimension `d < 2`. -/
private lemma greenFunction_self_lt_top
    {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hd : d < 2) :
    greenFunction Q D x x < ⊤ := by
  match d with
  | 0 =>
    exfalso
    rcases hG with h3 | hfin
    · omega
    · exact not_exists_ae_domainExitTime_lt_top_fin_zero hQ ⟨x, hx, hfin x hx⟩
  | 1 =>
    calc
      greenFunction Q D x x
          = ∫⁻ t : ℝ≥0, ENNReal.ofReal (killedDensity Q D t x x) ∂lebesgueNNReal := rfl
      _ = ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, ENNReal.ofReal (killedDensity Q D t x x) ∂lebesgueNNReal
            + ∫⁻ t in Set.Ioi (1 : ℝ≥0), ENNReal.ofReal (killedDensity Q D t x x) ∂lebesgueNNReal :=
          lintegral_split_at_one _
      _ < ⊤ := by
          rw [ENNReal.add_lt_top]
          exact ⟨lintegral_Ioc_zero_one_killedDensity_self_lt_top rfl,
            lintegral_Ioi_one_killedDensity_self_lt_top hQ hD hG hx⟩
  | n + 2 => omega

/-- Check of `greenFunction` on the diagonal, which is used in the proof of [kallenberg2021],
Theorem 34.14: for a Greenian open set `D` and `x ∈ D`, the value `g^D(x, x)` is infinite iff
`d ≥ 2`. -/
theorem greenFunction_self_eq_top_iff
    {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) : greenFunction Q D x x = ⊤ ↔ 2 ≤ d := by
  constructor
  · intro htop
    by_contra hlt
    rw [not_le] at hlt
    exact ne_of_lt (greenFunction_self_lt_top hQ hD hG hx hlt) htop
  · intro hd
    calc
      greenFunction Q D x x
          = ∫⁻ t : ℝ≥0, ENNReal.ofReal (killedDensity Q D t x x) ∂lebesgueNNReal := rfl
      _ = ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, ENNReal.ofReal (killedDensity Q D t x x) ∂lebesgueNNReal
            + ∫⁻ t in Set.Ioi (1 : ℝ≥0), ENNReal.ofReal (killedDensity Q D t x x) ∂lebesgueNNReal :=
          lintegral_split_at_one _
      _ = ⊤ := by
          rw [lintegral_Ioc_zero_one_killedDensity_self_eq_top hQ hD hx hd, top_add]

end Kallenberg.Internal.PotentialTheory
