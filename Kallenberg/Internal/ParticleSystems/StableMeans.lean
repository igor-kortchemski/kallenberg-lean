/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.GenerationTails
public import Kallenberg.Internal.ParticleSystems.VanishingFields
public import Kallenberg.Internal.ParticleSystems.PoissonOrbit
public import Kallenberg.Internal.ParticleSystems.SpinePermutations
import Kallenberg.Internal.ParticleSystems.StationaryLaws
import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
import Kallenberg.ErgodicTheory.ShiftInvariance
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Auxiliary results: From uniform tails to intensity preservation

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterStability`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.ParticleSystems

open Kallenberg.Internal.ParticleSystems.GenerationTails
open Kallenberg.Internal.ParticleSystems.PalmLimits

variable {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

local instance stableMeansMetrizableSpace :
    TopologicalSpace.MetrizableSpace (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
  Kallenberg.Internal.VagueConvergence.metrizableSpace_boundedlyFiniteMeasure

local instance stableMeansSecondCountableTopology :
    SecondCountableTopology (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
  Kallenberg.Internal.VagueConvergence.secondCountableTopology_boundedlyFiniteMeasure

local instance stableMeansBorelSpace :
    BorelSpace (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
  Kallenberg.Internal.VagueConvergence.borelSpace_boundedlyFiniteMeasure

/-- A critical, shift-invariant cluster kernel whose hitting limit is positive at every positive
radius has uniform integrability of the generations. -/
theorem StableMeans.positive (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν)
    (hi : IsShiftInvariantCluster ν) (hl : ∀ r : ℝ, 0 < r → 0 < clusterHitLimit ν r) : IsUniformlyIntegrableGenerations ν := by
  refine Kallenberg.Internal.ParticleSystems.GenerationTails.ui hν hc hi ?_
  intro r hr
  exact (Kallenberg.Internal.ParticleSystems.SpinePermutations.alternatives hν hc hi hr).1 (hl r hr)

namespace StableMeans

private lemma lintegral_le_truncated_add_tail {f : EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hf : IsVagueTestFunction f) {C : ℝ≥0} (hC : ∀ x, f x ≤ C) (hC1 : 1 ≤ C)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (hsupp : Function.support f ⊆ B)
    (weight : Measure (Measure (EuclideanSpace ℝ (Fin d)))) (a : ℕ) :
    ∫⁻ μ, (∫⁻ x, f x ∂(μ : Measure (EuclideanSpace ℝ (Fin d)))) ∂weight ≤
      (∫⁻ μ, min ((C : ℝ≥0∞) * (a : ℝ≥0∞))
          (∫⁻ x, f x ∂(μ : Measure (EuclideanSpace ℝ (Fin d)))) ∂weight) +
        (C : ℝ≥0∞) * ∫⁻ μ in
          {μ : Measure (EuclideanSpace ℝ (Fin d)) | (a : ℝ≥0∞) < μ B}, μ B ∂weight := by
  let Z : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun μ => ∫⁻ x, f x ∂μ
  let S : Set (Measure (EuclideanSpace ℝ (Fin d))) :=
    {μ | (a : ℝ≥0∞) < μ B}
  have hZ_meas : Measurable Z :=
    Measure.measurable_lintegral hf.continuous.measurable.coe_nnreal_ennreal
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (Measure.measurable_coe hB)
  have hC0_ne : (C : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (ne_of_gt (lt_of_lt_of_le zero_lt_one hC1))
  have hC_ne_top : (C : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hZ_le : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)), Z μ ≤ (C : ℝ≥0∞) * μ B := by
    intro μ
    have hle : ∀ x, (f x : ℝ≥0∞) ≤
        (C : ℝ≥0∞) * B.indicator (fun _ => (1 : ℝ≥0∞)) x := by
      intro x
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, mul_one]
        exact ENNReal.coe_le_coe.mpr (hC x)
      · rw [Set.indicator_of_notMem hx, mul_zero]
        have hx0 : f x = 0 := by
          by_contra hne
          exact hx (hsupp (Function.mem_support.mpr hne))
        simp [hx0]
    calc Z μ = ∫⁻ x, (f x : ℝ≥0∞) ∂μ := rfl
      _ ≤ ∫⁻ x, (C : ℝ≥0∞) * B.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := lintegral_mono hle
      _ = (C : ℝ≥0∞) * ∫⁻ x, B.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
          rw [lintegral_const_mul (C : ℝ≥0∞) (measurable_const.indicator hB)]
      _ = (C : ℝ≥0∞) * μ B := by
          congr 1
          rw [lintegral_indicator hB (fun _ => (1 : ℝ≥0∞))]
          exact setLIntegral_one B
  have hpoint : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
      Z μ ≤ min ((C : ℝ≥0∞) * (a : ℝ≥0∞)) (Z μ) +
        (C : ℝ≥0∞) * μ B * S.indicator (fun _ => (1 : ℝ≥0∞)) μ := by
    intro μ
    by_cases h : Z μ ≤ (C : ℝ≥0∞) * (a : ℝ≥0∞)
    · calc Z μ = min ((C : ℝ≥0∞) * (a : ℝ≥0∞)) (Z μ) := (min_eq_right h).symm
        _ ≤ min ((C : ℝ≥0∞) * (a : ℝ≥0∞)) (Z μ) +
              (C : ℝ≥0∞) * μ B * S.indicator (fun _ => (1 : ℝ≥0∞)) μ := le_add_right le_rfl
    · have hlt : (C : ℝ≥0∞) * (a : ℝ≥0∞) < Z μ := lt_of_not_ge h
      have hltN : (a : ℝ≥0∞) < μ B := by
        have h1 : (C : ℝ≥0∞) * (a : ℝ≥0∞) < (C : ℝ≥0∞) * μ B :=
          lt_of_lt_of_le hlt (hZ_le μ)
        exact (ENNReal.mul_lt_mul_iff_right hC0_ne hC_ne_top).mp h1
      have hmem : μ ∈ S := hltN
      rw [min_eq_left (le_of_lt hlt), Set.indicator_of_mem hmem, mul_one]
      calc Z μ ≤ (C : ℝ≥0∞) * μ B := hZ_le μ
        _ ≤ (C : ℝ≥0∞) * (a : ℝ≥0∞) + (C : ℝ≥0∞) * μ B := le_add_self
  calc ∫⁻ μ, Z μ ∂weight
      ≤ ∫⁻ μ, (min ((C : ℝ≥0∞) * (a : ℝ≥0∞)) (Z μ) +
          (C : ℝ≥0∞) * μ B * S.indicator (fun _ => (1 : ℝ≥0∞)) μ) ∂weight :=
          lintegral_mono hpoint
    _ = (∫⁻ μ, min ((C : ℝ≥0∞) * (a : ℝ≥0∞)) (Z μ) ∂weight) +
          ∫⁻ μ, (C : ℝ≥0∞) * μ B * S.indicator (fun _ => (1 : ℝ≥0∞)) μ ∂weight := by
          rw [lintegral_add_left]
          exact measurable_const.min hZ_meas
    _ = (∫⁻ μ, min ((C : ℝ≥0∞) * (a : ℝ≥0∞)) (Z μ) ∂weight) +
          (C : ℝ≥0∞) * ∫⁻ μ in S, μ B ∂weight := by
          congr 1
          have h_eq_ind :
              (fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
                  (C : ℝ≥0∞) * μ B * S.indicator (fun _ => (1 : ℝ≥0∞)) μ) =
                fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
                  (C : ℝ≥0∞) * S.indicator (fun μ => μ B) μ := by
            funext μ
            by_cases h : μ ∈ S <;> simp [Set.indicator, h]
          rw [h_eq_ind, lintegral_const_mul _ ((Measure.measurable_coe hB).indicator hS)]
          rw [lintegral_indicator hS]

private lemma tendsto_truncated_mean
    {P : ℕ → Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hPprob : ∀ j, IsProbabilityMeasure (P j))
    (hPrand : ∀ j, IsRandomMeasure
      (fun μ : Measure (EuclideanSpace ℝ (Fin d)) => μ) (P j))
    {Q' : Measure (Measure (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure Q']
    (hQ'rand : IsRandomMeasure (fun μ : Measure (EuclideanSpace ℝ (Fin d)) => μ) Q')
    (hconv : TendstoInLawVague (fun _ μ => μ) atTop (fun μ => μ) P Q')
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : IsVagueTestFunction f)
    (C : ℝ≥0) (a : ℕ) :
    Tendsto (fun j => ∫⁻ μ, min ((C : ℝ≥0∞) * (a : ℝ≥0∞))
        (∫⁻ x, f x ∂(μ : Measure (EuclideanSpace ℝ (Fin d))))
        ∂P j) atTop
      (𝓝 (∫⁻ μ, min ((C : ℝ≥0∞) * (a : ℝ≥0∞))
        (∫⁻ x, f x ∂(μ : Measure (EuclideanSpace ℝ (Fin d)))) ∂Q')) := by
  let b : ℝ≥0∞ := (C : ℝ≥0∞) * (a : ℝ≥0∞)
  have hb : b ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top a)
  let Z : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun μ => ∫⁻ x, f x ∂μ
  let T : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun μ => ENNReal.truncateToReal b (Z (μ : Measure (EuclideanSpace ℝ (Fin d))))
  have hZ_cont : Continuous fun μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) =>
      Z (μ : Measure (EuclideanSpace ℝ (Fin d))) :=
    Kallenberg.Internal.VagueConvergence.continuous_lintegral_of_isVagueTestFunction hf
  have hT_cont : Continuous T :=
    (ENNReal.continuous_truncateToReal hb).comp hZ_cont
  have hT_nonneg : ∀ μ, 0 ≤ T μ := fun μ => ENNReal.truncateToReal_nonneg
  have hT_le : ∀ μ, T μ ≤ b.toReal := fun μ => ENNReal.truncateToReal_le hb
  let F : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨T, hT_cont⟩ (2 * b.toReal) (by
      intro x y
      rw [Real.dist_eq]
      calc |T x - T y| ≤ |T x| + |T y| := abs_sub _ _
        _ = T x + T y := by
            rw [abs_of_nonneg (hT_nonneg x), abs_of_nonneg (hT_nonneg y)]
        _ ≤ b.toReal + b.toReal := add_le_add (hT_le x) (hT_le y)
        _ = 2 * b.toReal := by ring)
  have hconvF : Tendsto (fun j => ∫ μ : Measure (EuclideanSpace ℝ (Fin d)),
      F (μ.boundedlyFiniteVersion) ∂P j) atTop
      (𝓝 (∫ μ : Measure (EuclideanSpace ℝ (Fin d)),
        F (μ.boundedlyFiniteVersion) ∂Q')) := hconv F
  have hWeight_eq (weight : Measure (Measure (EuclideanSpace ℝ (Fin d))))
      [IsProbabilityMeasure weight]
      (hw : IsRandomMeasure
        (fun μ : Measure (EuclideanSpace ℝ (Fin d)) => μ) weight) :
      ENNReal.ofReal (∫ μ : Measure (EuclideanSpace ℝ (Fin d)),
          F (μ.boundedlyFiniteVersion) ∂weight)
        = ∫⁻ μ, min b (Z μ) ∂weight := by
    have hInt_eq : ∫ μ : Measure (EuclideanSpace ℝ (Fin d)),
        F (μ.boundedlyFiniteVersion) ∂weight
          = ∫ μ : Measure (EuclideanSpace ℝ (Fin d)), ENNReal.truncateToReal b (Z μ) ∂weight := by
      calc ∫ μ, F (μ.boundedlyFiniteVersion) ∂weight
          = ∫ μ, ENNReal.truncateToReal b (Z (μ.boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d)))) ∂weight := rfl
        _ = ∫ μ, ENNReal.truncateToReal b (Z μ) ∂weight := by
              refine integral_congr_ae ?_
              filter_upwards [Kallenberg.Internal.VagueConvergence.ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure hw] with μ hμ
              rw [hμ]
    rw [hInt_eq]
    have hZ_meas : Measurable Z :=
      Measure.measurable_lintegral hf.continuous.measurable.coe_nnreal_ennreal
    have hg_meas : Measurable (fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
        ENNReal.truncateToReal b (Z μ)) :=
      (ENNReal.continuous_truncateToReal hb).measurable.comp hZ_meas
    have hg_int : Integrable (fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
        ENNReal.truncateToReal b (Z μ)) weight := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable b.toReal ?_
      filter_upwards with μ
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.truncateToReal_nonneg]
      exact ENNReal.truncateToReal_le hb
    have hg_nn : 0 ≤ᵐ[weight] (fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
        ENNReal.truncateToReal b (Z μ)) :=
      Filter.Eventually.of_forall fun μ => ENNReal.truncateToReal_nonneg
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
    refine lintegral_congr fun μ => ?_
    rw [ENNReal.truncateToReal]
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top hb (min_le_left _ _))
  have hconv_ofReal : Tendsto (fun j => ENNReal.ofReal (∫ μ : Measure (EuclideanSpace ℝ (Fin d)),
      F (μ.boundedlyFiniteVersion) ∂P j)) atTop
      (𝓝 (ENNReal.ofReal (∫ μ : Measure (EuclideanSpace ℝ (Fin d)),
        F (μ.boundedlyFiniteVersion) ∂Q'))) :=
    (ENNReal.continuous_ofReal.tendsto (∫ μ : Measure (EuclideanSpace ℝ (Fin d)),
      F (μ.boundedlyFiniteVersion) ∂Q')).comp hconvF
  have hP_eq : ∀ j, ENNReal.ofReal (∫ μ : Measure (EuclideanSpace ℝ (Fin d)),
      F (μ.boundedlyFiniteVersion) ∂P j) = ∫⁻ μ, min b (Z μ) ∂P j := by
    intro j
    have : IsProbabilityMeasure (P j) := hPprob j
    exact hWeight_eq (P j) (hPrand j)
  have hQ_eq : ENNReal.ofReal (∫ μ : Measure (EuclideanSpace ℝ (Fin d)),
      F (μ.boundedlyFiniteVersion) ∂Q') = ∫⁻ μ, min b (Z μ) ∂Q' :=
    hWeight_eq Q' hQ'rand
  simpa [hP_eq, hQ_eq, b, Z] using hconv_ofReal

end StableMeans

/-- [kallenberg2021], Theorem 30.20: a critical, invariant cluster kernel is stable iff, for every
stationary point process with finite intensity and every bounded Borel set `B`, the variables
`ξ_n B` of the generated process are uniformly integrable. -/
theorem isStableCluster_iff_tendsto_iSup_lintegral (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) :
    IsStableCluster ν ↔ ∀ Q : Measure (Measure (EuclideanSpace ℝ (Fin d))),
      IsStationaryPointLaw Q → Q.join (euclideanCube 1) < ∞ →
        ∀ B, MeasurableSet B → Bornology.IsBounded B →
          Tendsto (fun a : ℝ≥0 ↦ ⨆ n, ∫⁻ μ in {μ | (a : ℝ≥0∞) < μ B}, μ B ∂clusterLaw ν Q n)
            atTop (𝓝 0) := by
  constructor
  · intro hstable
    have hl : ∀ r : ℝ, 0 < r → 0 < clusterHitLimit ν r := by
      suffices ¬ (∀ r : ℝ, 0 < r → clusterHitLimit ν r = 0) by
        rcases Kallenberg.Internal.ParticleSystems.clusterHitLimit_eq_zero_or_pos hν hcrit hinv with hz | hpos
        · exact (this hz).elim
        · exact hpos
      intro hz
      have hvan : IsVanishingCluster ν :=
        Kallenberg.Internal.ParticleSystems.VanishingFields.vanish hν hcrit hinv hz
      obtain ⟨hQ0, hjoin0⟩ := Kallenberg.Internal.ParticleSystems.PoissonOrbit.isStationaryPointLaw_poissonStart (d := d) (1 : ℝ≥0)
      have hfin0 : (Kallenberg.Internal.ParticleSystems.PoissonOrbit.poissonStart d (1 : ℝ≥0)).join
          (euclideanCube 1) < ∞ := by
        rw [hjoin0]
        exact ENNReal.coe_lt_top
      have hp0 : 0 < (Kallenberg.Internal.ParticleSystems.PoissonOrbit.poissonStart d (1 : ℝ≥0)).join
          (euclideanCube 1) := by
        rw [hjoin0]
        norm_num
      exact (Kallenberg.Internal.ParticleSystems.VanishingFields.exclude
        hQ0 hfin0 hp0 hvan).1 hstable
    exact StableMeans.positive hν hcrit hinv hl
  · intro hUI Q hQ hfin φ Q' _hφ hQ'prob hQ'rand hconv
    have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
    have : IsProbabilityMeasure Q' := hQ'prob
    have hstat := Kallenberg.Internal.ParticleSystems.join_clusterLaw_eq_and_isVaguelyTight
      hν hcrit hinv hQ hfin
    have hQn_prob : ∀ n, IsProbabilityMeasure (clusterLaw ν Q n) :=
      fun n => (hstat.1 n).1.isProbabilityMeasure
    have hQn_rand : ∀ n, IsRandomMeasure
        (fun μ : Measure (EuclideanSpace ℝ (Fin d)) => μ) (clusterLaw ν Q n) :=
      fun n => (hstat.1 n).1.isPointProcess.toIsRandomMeasure
    have hQn_join : ∀ n, (clusterLaw ν Q n).join = Q.join :=
      fun n => (hstat.1 n).2
    have hQjoin_eq : Q.join =
        (Q.join (euclideanCube 1)) • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      have h := Kallenberg.bind_eq_smul_volume_of_isStationaryRandomMeasure (P := Q)
        (hξ := hQ.isStationaryRandomMeasure)
      simp only [Measure.join_eq_bind] at h ⊢
      exact h
    have hQjoin_bf : Q.join.IsBoundedlyFinite := by
      refine ⟨fun B hB => ?_⟩
      rw [hQjoin_eq, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hfin hB.measure_lt_top
    refine (Kallenberg.Internal.VagueConvergence.ext_of_forall_isVagueTestFunction
      (μ := Q.join) (ν := Q'.join) hQjoin_bf ?_).symm
    intro f hf
    obtain ⟨C₀, hC₀⟩ := hf.exists_le
    let C : ℝ≥0 := max C₀ 1
    have hC : ∀ x, f x ≤ C := fun x => (hC₀ x).trans (le_max_left _ _)
    have hC1 : 1 ≤ C := le_max_right _ _
    have hC_ne_top : (C : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    obtain ⟨r, hr, hsupp⟩ :=
      hf.isBounded_support.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin d))
    let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r
    have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hBb : Bornology.IsBounded B := Metric.isBounded_ball
    let Z : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun μ => ∫⁻ x, f x ∂μ
    let m : ℝ≥0∞ := ∫⁻ x, f x ∂Q.join
    have hmean_n (n : ℕ) : ∫⁻ μ, Z μ ∂clusterLaw ν Q n = m := by
      have h := (Measure.lintegral_join (f := fun x => (f x : ℝ≥0∞))
        (m := clusterLaw ν Q n)
        hf.continuous.measurable.coe_nnreal_ennreal.aemeasurable).symm
      rw [hQn_join n] at h
      simpa [m, Z] using h
    have htail_UI := hUI Q hQ hfin B hB hBb
    let tail : ℕ → ℝ≥0∞ := fun a =>
      ⨆ n, ∫⁻ μ in {μ | (a : ℝ≥0∞) < μ B}, μ B ∂clusterLaw ν Q n
    have htail : Tendsto tail atTop (𝓝 0) := by
      have hnat : Tendsto (fun a : ℕ => (a : ℝ≥0)) atTop atTop :=
        tendsto_natCast_atTop_atTop
      simpa [tail, Function.comp_def] using htail_UI.comp hnat
    let L : ℕ → ℝ≥0∞ := fun a =>
      ∫⁻ μ, min ((C : ℝ≥0∞) * (a : ℝ≥0∞)) (Z μ) ∂Q'
    have hL_le (a : ℕ) : L a ≤ m := by
      have hlim_a := StableMeans.tendsto_truncated_mean (d := d)
        (P := fun j => clusterLaw ν Q (φ j))
        (fun j => hQn_prob (φ j)) (fun j => hQn_rand (φ j)) hQ'rand hconv hf C a
      refine le_of_tendsto_of_tendsto' hlim_a tendsto_const_nhds ?_
      intro j
      calc ∫⁻ μ, min ((C : ℝ≥0∞) * (a : ℝ≥0∞)) (Z μ) ∂clusterLaw ν Q (φ j)
          ≤ ∫⁻ μ, Z μ ∂clusterLaw ν Q (φ j) := lintegral_mono fun μ => min_le_right _ _
        _ = m := hmean_n (φ j)
    have hm_le (a : ℕ) : m ≤ L a + (C : ℝ≥0∞) * tail a := by
      have hlim_a := StableMeans.tendsto_truncated_mean (d := d)
        (P := fun j => clusterLaw ν Q (φ j))
        (fun j => hQn_prob (φ j)) (fun j => hQn_rand (φ j)) hQ'rand hconv hf C a
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds
        (hlim_a.add tendsto_const_nhds) ?_
      intro j
      have : IsProbabilityMeasure (clusterLaw ν Q (φ j)) := hQn_prob (φ j)
      have h1 := StableMeans.lintegral_le_truncated_add_tail (d := d) hf hC hC1 hB hsupp
        (weight := clusterLaw ν Q (φ j)) a
      have htail_le :
          (∫⁻ μ in {μ | (a : ℝ≥0∞) < μ B}, μ B ∂clusterLaw ν Q (φ j)) ≤ tail a :=
        le_iSup (fun n => ∫⁻ μ in {μ | (a : ℝ≥0∞) < μ B}, μ B ∂clusterLaw ν Q n) (φ j)
      calc m = ∫⁻ μ, Z μ ∂clusterLaw ν Q (φ j) := (hmean_n (φ j)).symm
        _ ≤ (∫⁻ μ, min ((C : ℝ≥0∞) * (a : ℝ≥0∞)) (Z μ) ∂clusterLaw ν Q (φ j)) +
              (C : ℝ≥0∞) * ∫⁻ μ in {μ | (a : ℝ≥0∞) < μ B},
                μ B ∂clusterLaw ν Q (φ j) := h1
        _ ≤ (∫⁻ μ, min ((C : ℝ≥0∞) * (a : ℝ≥0∞)) (Z μ) ∂clusterLaw ν Q (φ j)) +
              (C : ℝ≥0∞) * tail a := by
            gcongr
    have hL_sup : (⨆ a : ℕ, L a) = ∫⁻ μ, Z μ ∂Q' := by
      have hmono : Monotone (fun (a : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) =>
          min ((C : ℝ≥0∞) * (a : ℝ≥0∞)) (Z μ)) := by
        intro a b hab μ
        refine le_min ?_ (min_le_right _ _)
        exact (min_le_left _ _).trans
          (mul_le_mul_right (by exact_mod_cast hab) (C : ℝ≥0∞))
      have hmeas : ∀ a : ℕ, Measurable (fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
          min ((C : ℝ≥0∞) * (a : ℝ≥0∞)) (Z μ)) := by
        intro a
        exact measurable_const.min (Measure.measurable_lintegral
          hf.continuous.measurable.coe_nnreal_ennreal)
      have hsup : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
          (⨆ a : ℕ, min ((C : ℝ≥0∞) * (a : ℝ≥0∞)) (Z μ)) = Z μ := by
        intro μ
        refine le_antisymm (iSup_le fun a => min_le_right _ _) ?_
        by_cases hZtop : Z μ = ∞
        · rw [hZtop]
          simp only [min_eq_left le_top]
          have hC0_ne : (C : ℝ≥0∞) ≠ 0 :=
            ENNReal.coe_ne_zero.2 (ne_of_gt (lt_of_lt_of_le zero_lt_one hC1))
          have heq : (∞ : ℝ≥0∞) = ⨆ a : ℕ, (C : ℝ≥0∞) * (a : ℝ≥0∞) := by
            calc (∞ : ℝ≥0∞) = (C : ℝ≥0∞) * ∞ := (ENNReal.mul_top hC0_ne).symm
              _ = (C : ℝ≥0∞) * (⨆ a : ℕ, (a : ℝ≥0∞)) := by rw [ENNReal.iSup_natCast]
              _ = ⨆ a : ℕ, (C : ℝ≥0∞) * (a : ℝ≥0∞) := ENNReal.mul_iSup _ _
          exact le_of_eq heq
        · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hZtop
          refine le_iSup_of_le N ?_
          rw [min_eq_right]
          calc Z μ ≤ (N : ℝ≥0∞) := le_of_lt hN
            _ = 1 * (N : ℝ≥0∞) := (one_mul _).symm
            _ ≤ (C : ℝ≥0∞) * (N : ℝ≥0∞) := by
                gcongr
                exact_mod_cast hC1
      rw [← lintegral_iSup hmeas hmono]
      exact lintegral_congr hsup
    have hL_lim : Tendsto L atTop (𝓝 (∫⁻ μ, Z μ ∂Q')) := by
      have hL_mono : Monotone L := by
        intro a b hab
        refine lintegral_mono fun μ => ?_
        refine le_min ?_ (min_le_right _ _)
        exact (min_le_left _ _).trans
          (mul_le_mul_right (by exact_mod_cast hab) (C : ℝ≥0∞))
      have h := tendsto_atTop_iSup hL_mono
      rwa [hL_sup] at h
    have hInt_le : m ≤ ∫⁻ μ, Z μ ∂Q' := by
      have hRHS_lim : Tendsto (fun a : ℕ => L a + (C : ℝ≥0∞) * tail a) atTop
          (𝓝 (∫⁻ μ, Z μ ∂Q' + (C : ℝ≥0∞) * 0)) :=
        hL_lim.add (ENNReal.Tendsto.const_mul htail (Or.inr hC_ne_top))
      have hconst : Tendsto (fun _ : ℕ => m) atTop (𝓝 m) := tendsto_const_nhds
      exact le_of_tendsto_of_tendsto' hconst (by simpa using hRHS_lim) hm_le
    have hInt_ge : ∫⁻ μ, Z μ ∂Q' ≤ m :=
      le_of_tendsto_of_tendsto' hL_lim tendsto_const_nhds hL_le
    have hInt_eq : ∫⁻ μ, Z μ ∂Q' = m := le_antisymm hInt_ge hInt_le
    have hjoin' : ∫⁻ x, f x ∂Q'.join = ∫⁻ μ, Z μ ∂Q' :=
      Measure.lintegral_join (f := fun x => (f x : ℝ≥0∞)) (m := Q')
        hf.continuous.measurable.coe_nnreal_ennreal.aemeasurable
    rw [hjoin']
    exact hInt_eq.symm

end Kallenberg.Internal.ParticleSystems
