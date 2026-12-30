/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.RevuzRecovery
public import Kallenberg.Internal.PotentialTheory.LineTransport
import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
import Kallenberg.Internal.PotentialTheory.KilledDensityDecay
import Kallenberg.LocalTime.RevuzMeasures
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Internal.JumpProcess.Points
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Auxiliary results: Dirac bound and simultaneous occupation limit

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace PointOccupation

private noncomputable def lineKilledDensityMajorant (T : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ r in Set.Ioc (0 : ℝ) (T : ℝ),
    (2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) * r ^ (-((1 : ℕ) : ℝ) / 2))

private lemma lintegral_killedDensity_Ioc_le_majorant
    {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    {D : Set (EuclideanSpace ℝ (Fin 1))} (T : ℝ≥0)
    (x a : EuclideanSpace ℝ (Fin 1)) :
    ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (killedDensity Q D t x a) ∂lebesgueNNReal ≤
      lineKilledDensityMajorant T := by
  let e : ℝ := -((1 : ℕ) : ℝ) / 2
  let K : ℝ := (2 * Real.pi) ^ e
  have hKnonneg : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  have hmono : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
      ENNReal.ofReal (killedDensity Q D t x a) ≤
        ENNReal.ofReal (K * (t : ℝ) ^ e) := by
    intro t ht
    have htd : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht.1
    have hle := killedDensity_le_rpow Q D t x a
    have hrpow : (2 * Real.pi * (t : ℝ)) ^ e = K * (t : ℝ) ^ e := by
      rw [show 2 * Real.pi * (t : ℝ) = (2 * Real.pi) * (t : ℝ) by ring]
      exact Real.mul_rpow (by positivity) htd.le
    rw [hrpow] at hle
    exact ENNReal.ofReal_le_ofReal hle
  have hbase : IntervalIntegrable (fun r : ℝ => r ^ e) volume 0 (T : ℝ) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num [e])
  have hbaseOn : IntegrableOn (fun r : ℝ => r ^ e) (Set.Ioc 0 (T : ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).1 hbase
  have hFint : IntegrableOn (fun r : ℝ => K * r ^ e)
      (Set.Ioc 0 (T : ℝ)) volume :=
    hbaseOn.const_mul K
  calc
    ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (killedDensity Q D t x a) ∂lebesgueNNReal
        ≤ ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (K * (t : ℝ) ^ e)
            ∂lebesgueNNReal :=
          setLIntegral_mono' measurableSet_Ioc hmono
    _ = ∫⁻ r in Set.Ioc (0 : ℝ) (T : ℝ), ENNReal.ofReal (K * r ^ e) :=
          Kallenberg.Internal.BrownianCalculus.lintegral_Ioc_lebesgueNNReal_eq
            (F := fun r : ℝ => ENNReal.ofReal (K * r ^ e)) (a := 0) (b := T)
    _ = ENNReal.ofReal (∫ r in Set.Ioc (0 : ℝ) (T : ℝ), K * r ^ e) := by
          refine (ofReal_integral_eq_lintegral_ofReal hFint ?_).symm
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact mul_nonneg hKnonneg (Real.rpow_nonneg (le_of_lt hr.1) _)
    _ = lineKilledDensityMajorant T := rfl

private lemma hasBoundedGreenPotentials_dirac_line
    {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (hQ : IsBrownianFamily Q) (a : EuclideanSpace ℝ (Fin 1)) :
    HasBoundedGreenPotentials Q (Measure.dirac a) := by
  intro D hD hDb
  by_cases ha : a ∈ D
  · have hlim := tendsto_iSup_lintegral_killedDensity_atTop (Q := Q) (D := D) hQ hD (fun _ => hDb)
    have hlt1 : ∀ᶠ t in atTop, (⨆ x ∈ D, ⨆ y ∈ D,
        ∫⁻ s in Set.Ioi t, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal) < 1 :=
      hlim.eventually (Iio_mem_nhds zero_lt_one)
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hlt1
    let T : ℝ≥0 := max T₀ 1
    have htail_sup_lt : (⨆ x ∈ D, ⨆ y ∈ D,
        ∫⁻ s in Set.Ioi T, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal) < 1 :=
      hT₀ T (le_max_left _ _)
    let M : ℝ≥0∞ := lineKilledDensityMajorant T
    have hM_lt_top : M < ⊤ := by
      dsimp [M, lineKilledDensityMajorant]
      exact ENNReal.ofReal_lt_top
    have hM1_ne_top : M + 1 ≠ ⊤ :=
      (ENNReal.add_lt_top.mpr ⟨hM_lt_top, ENNReal.one_lt_top⟩).ne
    let C : ℝ≥0 := (M + 1).toNNReal
    have hCcoe : (C : ℝ≥0∞) = M + 1 := ENNReal.coe_toNNReal hM1_ne_top
    refine ⟨C, fun x hx => ?_⟩
    have hgp : greenPotential Q D (Measure.dirac a) x =
        ∫⁻ t, ENNReal.ofReal (killedDensity Q D t x a) ∂lebesgueNNReal := by
      rw [greenPotential, lintegral_dirac, greenFunction]
    rw [hgp, hCcoe]
    let f : ℝ≥0 → ℝ≥0∞ := fun t => ENNReal.ofReal (killedDensity Q D t x a)
    have hsplit_univ : Set.Iic T ∪ Set.Ioi T = Set.univ := Set.Iic_union_Ioi (a := T)
    have hdisj : Disjoint (Set.Iic T) (Set.Ioi T) := by
      rw [Set.disjoint_left]
      intro z h1 h2
      exact (not_le_of_gt h2) h1
    have hmeas_Ioi : MeasurableSet (Set.Ioi T) := measurableSet_Ioi
    have hfull_eq : (∫⁻ t, f t ∂lebesgueNNReal) =
        (∫⁻ t in Set.Iic T, f t ∂lebesgueNNReal) +
          (∫⁻ t in Set.Ioi T, f t ∂lebesgueNNReal) := by
      calc
        ∫⁻ t, f t ∂lebesgueNNReal
            = ∫⁻ t in Set.univ, f t ∂lebesgueNNReal := by
              rw [Measure.restrict_univ]
        _ = ∫⁻ t in Set.Iic T ∪ Set.Ioi T, f t ∂lebesgueNNReal := by
              rw [hsplit_univ]
        _ = (∫⁻ t in Set.Iic T, f t ∂lebesgueNNReal) +
              (∫⁻ t in Set.Ioi T, f t ∂lebesgueNNReal) :=
              lintegral_union hmeas_Ioi hdisj
    rw [hfull_eq]
    refine add_le_add ?_ ?_
    · calc
        ∫⁻ t in Set.Iic T, f t ∂lebesgueNNReal
            = ∫⁻ t in Set.Ioc 0 T, f t ∂lebesgueNNReal := by
              rw [Measure.restrict_congr_set (Kallenberg.Internal.ErgodicTheory.Iic_ae_eq_Ioc_zero T)]
        _ ≤ M := by
              dsimp [M, f]
              exact lintegral_killedDensity_Ioc_le_majorant T x a
    · calc
        ∫⁻ t in Set.Ioi T, f t ∂lebesgueNNReal
            ≤ (⨆ x ∈ D, ⨆ y ∈ D,
                ∫⁻ s in Set.Ioi T, ENNReal.ofReal (killedDensity Q D s x y)
                  ∂lebesgueNNReal) :=
              le_iSup₂_of_le x hx (le_iSup₂_of_le a ha le_rfl)
        _ ≤ 1 := htail_sup_lt.le
  · refine ⟨0, fun x hx => ?_⟩
    have hzero : (fun t : ℝ≥0 => ENNReal.ofReal (killedDensity Q D t x a)) = fun _ => 0 := by
      funext t
      rw [killedDensity_of_notMem_right x ha, ENNReal.ofReal_zero]
    have hgp : greenPotential Q D (Measure.dirac a) x = 0 := by
      rw [greenPotential, lintegral_dirac, greenFunction, hzero]
      simp
    simp [hgp]

private lemma norm_coord_sub_eq (x a : EuclideanSpace ℝ (Fin 1)) :
    ‖x - a‖ = |x 0 - a 0| := by
  rw [PiLp.norm_eq_of_L2]
  simp [Real.sqrt_sq_eq_abs]

private lemma occupation_ball_eq_lintegral_withDensity
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) (t : ℝ≥0)
    (a : EuclideanSpace ℝ (Fin 1)) {l : ℝ → ℝ} (ε : ℝ)
    (hmap : (lebesgueNNReal.restrict (Set.Iic t)).map (fun s : ℝ≥0 => ω.1 s 0) =
      volume.withDensity (fun y => ENNReal.ofReal (l y))) :
    lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ ‖ω.1 s - a‖ < ε} =
      ∫⁻ y in Metric.ball (a 0) ε, ENNReal.ofReal (l y) ∂volume := by
  let coord : ℝ≥0 → ℝ := fun s => ω.1 s 0
  let B : Set ℝ := Metric.ball (a 0) ε
  have hmeas_coord : Measurable coord :=
    ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp
      ω.2).measurable
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hset : {s : ℝ≥0 | s ≤ t ∧ ‖ω.1 s - a‖ < ε} = (coord ⁻¹' B) ∩ Set.Iic t := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, coord, B,
      Metric.mem_ball, Real.dist_eq]
    rw [norm_coord_sub_eq]
    exact and_comm
  calc
    lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ ‖ω.1 s - a‖ < ε}
        = (lebesgueNNReal.restrict (Set.Iic t)).map coord B := by
          rw [Measure.map_apply hmeas_coord hBmeas, Measure.restrict_apply' measurableSet_Iic]
          exact congrArg lebesgueNNReal hset
    _ = (volume.withDensity (fun y => ENNReal.ofReal (l y))) B := by
          rw [hmap]
    _ = ∫⁻ y in Metric.ball (a 0) ε, ENNReal.ofReal (l y) ∂volume := by
          rw [withDensity_apply _ hBmeas]

private lemma ball_integral_le_constant
    {l : ℝ → ℝ} {a0 ε U : ℝ}
    (hU : ∀ y ∈ Metric.ball a0 ε, l y ≤ U) :
    ∫⁻ y in Metric.ball a0 ε, ENNReal.ofReal (l y) ∂volume ≤
      ENNReal.ofReal U * ENNReal.ofReal (2 * ε) := by
  calc
    ∫⁻ y in Metric.ball a0 ε, ENNReal.ofReal (l y) ∂volume
        ≤ ∫⁻ y in Metric.ball a0 ε, ENNReal.ofReal U ∂volume :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet
            (fun y hy => ENNReal.ofReal_le_ofReal (hU y hy))
    _ = ENNReal.ofReal U * volume (Metric.ball a0 ε) := by
          rw [setLIntegral_const]
    _ = ENNReal.ofReal U * ENNReal.ofReal (2 * ε) := by
          rw [Real.volume_ball]

private lemma constant_mul_ball_le_integral
    {l : ℝ → ℝ} {a0 ε C : ℝ}
    (hC : ∀ y ∈ Metric.ball a0 ε, C ≤ l y) :
    ENNReal.ofReal C * ENNReal.ofReal (2 * ε) ≤
      ∫⁻ y in Metric.ball a0 ε, ENNReal.ofReal (l y) ∂volume := by
  calc
    ENNReal.ofReal C * ENNReal.ofReal (2 * ε)
        = ENNReal.ofReal C * volume (Metric.ball a0 ε) := by
          rw [Real.volume_ball]
    _ = ∫⁻ _ in Metric.ball a0 ε, ENNReal.ofReal C ∂volume := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ y in Metric.ball a0 ε, ENNReal.ofReal (l y) ∂volume :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet
            (fun y hy => ENNReal.ofReal_le_ofReal (hC y hy))

private lemma tendsto_of_eventually_bounds
    (L : ℝ) (f : ℝ → ℝ≥0∞) (hL : 0 ≤ L)
    (hupper : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≤ ENNReal.ofReal (L + δ))
    (hlower : ∀ δ > 0, δ < L → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ENNReal.ofReal (L - δ) ≤ f ε) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal L)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have hb_lt_top : b < ⊤ := hb.trans_le le_top
    have hbL : ENNReal.toReal b < L := ENNReal.toReal_lt_of_lt_ofReal hb
    let δ : ℝ := (L - ENNReal.toReal b) / 2
    have hδpos : 0 < δ := by
      dsimp [δ]
      linarith [ENNReal.toReal_nonneg (a := b)]
    have hδltL : δ < L := by
      dsimp [δ]
      linarith [ENNReal.toReal_nonneg (a := b)]
    have hb_lt_bound : b < ENNReal.ofReal (L - δ) := by
      rw [ENNReal.lt_ofReal_iff_toReal_lt hb_lt_top.ne]
      dsimp [δ]
      linarith
    filter_upwards [hlower δ hδpos hδltL] with ε hε
    exact hb_lt_bound.trans_le hε
  · intro c hc
    by_cases hctop : c = ⊤
    · subst c
      filter_upwards [hupper 1 zero_lt_one] with ε hε
      exact lt_of_le_of_lt hε ENNReal.ofReal_lt_top
    · have hLc : L < ENNReal.toReal c :=
        (ENNReal.ofReal_lt_iff_lt_toReal hL hctop).1 hc
      let δ : ℝ := (ENNReal.toReal c - L) / 2
      have hδpos : 0 < δ := by
        dsimp [δ]
        linarith
      have hLδ_lt : L + δ < ENNReal.toReal c := by
        dsimp [δ]
        linarith
      have hofReal_lt_c : ENNReal.ofReal (L + δ) < c := by
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hctop]
        exact hLδ_lt
      filter_upwards [hupper δ hδpos] with ε hε
      exact lt_of_le_of_lt hε hofReal_lt_c

private lemma tendsto_occupation_ratio
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) (t : ℝ≥0)
    (a : EuclideanSpace ℝ (Fin 1)) {l : ℝ → ℝ}
    (hlcont : Continuous l) (hlnonneg : ∀ y, 0 ≤ l y)
    (hmap : (lebesgueNNReal.restrict (Set.Iic t)).map (fun s : ℝ≥0 => ω.1 s 0) =
      volume.withDensity (fun y => ENNReal.ofReal (l y))) :
    Tendsto (fun ε : ℝ => lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ ‖ω.1 s - a‖ < ε} /
        ENNReal.ofReal (2 * ε)) (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (l (a 0)))) := by
  have hnum : ∀ ε : ℝ,
      lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ ‖ω.1 s - a‖ < ε} =
        ∫⁻ y in Metric.ball (a 0) ε, ENNReal.ofReal (l y) ∂volume := fun ε =>
    occupation_ball_eq_lintegral_withDensity ω t a ε hmap
  simp_rw [hnum]
  let L : ℝ := l (a 0)
  have hLnonneg : 0 ≤ L := hlnonneg (a 0)
  have hcontAt : ContinuousAt l (a 0) := hlcont.continuousAt
  refine tendsto_of_eventually_bounds L _ hLnonneg ?_ ?_
  · intro δ hδ
    obtain ⟨η, hηpos, hη⟩ := Metric.continuousAt_iff.1 hcontAt δ hδ
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hηpos),
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with ε hεlt hεpos
    have hεlt' : ε < η := Set.mem_Iio.mp hεlt
    have hεpos' : 0 < ε := Set.mem_Ioi.mp hεpos
    have hdenpos : 0 < 2 * ε := by linarith
    have hden0 : ENNReal.ofReal (2 * ε) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hdenpos
    have hbound : ∀ y ∈ Metric.ball (a 0) ε, l y ≤ L + δ := by
      intro y hy
      have hdist : dist (l y) L < δ := hη (lt_trans (Metric.mem_ball.mp hy) hεlt')
      have habs : |l y - L| < δ := by simpa [Real.dist_eq, L] using hdist
      linarith [(abs_lt.mp habs).2]
    calc
      (∫⁻ y in Metric.ball (a 0) ε, ENNReal.ofReal (l y) ∂volume) /
          ENNReal.ofReal (2 * ε)
          ≤ (ENNReal.ofReal (L + δ) * ENNReal.ofReal (2 * ε)) /
              ENNReal.ofReal (2 * ε) :=
            ENNReal.div_le_div_right (ball_integral_le_constant hbound) _
      _ = ENNReal.ofReal (L + δ) :=
            ENNReal.mul_div_cancel_right hden0 ENNReal.ofReal_ne_top
  · intro δ hδ hδL
    obtain ⟨η, hηpos, hη⟩ := Metric.continuousAt_iff.1 hcontAt δ hδ
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hηpos),
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with ε hεlt hεpos
    have hεlt' : ε < η := Set.mem_Iio.mp hεlt
    have hεpos' : 0 < ε := Set.mem_Ioi.mp hεpos
    have hdenpos : 0 < 2 * ε := by linarith
    have hden0 : ENNReal.ofReal (2 * ε) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hdenpos
    have hbound : ∀ y ∈ Metric.ball (a 0) ε, L - δ ≤ l y := by
      intro y hy
      have hdist : dist (l y) L < δ := hη (lt_trans (Metric.mem_ball.mp hy) hεlt')
      have habs : |l y - L| < δ := by simpa [Real.dist_eq, L] using hdist
      linarith [(abs_lt.mp habs).1]
    calc
      ENNReal.ofReal (L - δ)
          = (ENNReal.ofReal (L - δ) * ENNReal.ofReal (2 * ε)) /
              ENNReal.ofReal (2 * ε) := by
            rw [ENNReal.mul_div_cancel_right hden0 ENNReal.ofReal_ne_top]
      _ ≤ (∫⁻ y in Metric.ball (a 0) ε, ENNReal.ofReal (l y) ∂volume) /
            ENNReal.ofReal (2 * ε) :=
          ENNReal.div_le_div_right (constant_mul_ball_le_integral hbound) _

end PointOccupation

/-- In dimension one, the Dirac mass at a point has bounded Green potentials, and any additive
functional it induces agrees almost surely, for every time, with the occupation-density limit at
that point. -/
theorem hasBoundedGreenPotentials_dirac_and_ae_tendsto_occupation
    {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (hQ : IsBrownianFamily Q) (a : EuclideanSpace ℝ (Fin 1)) :
    HasBoundedGreenPotentials Q (Measure.dirac a) ∧
      ∀ A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin 1)) → ℝ,
        IsInducedAdditiveFunctional Q (Measure.dirac a) A →
          ∀ x, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0,
            Tendsto (fun ε : ℝ ↦
                lebesgueNNReal {s | s ≤ t ∧ ‖ω.1 s - a‖ < ε} / ENNReal.ofReal (2 * ε))
              (𝓝[>] 0) (𝓝 (ENNReal.ofReal (A t ω))) := by
  have hν : HasBoundedGreenPotentials Q (Measure.dirac a) :=
    PointOccupation.hasBoundedGreenPotentials_dirac_line hQ a
  refine ⟨hν, ?_⟩
  intro A hA x
  obtain ⟨B, hBcaf, hBrev, hBocc⟩ :=
    Kallenberg.Internal.PotentialTheory.LineTransport.exists_clock_revuzMeasure_eq_dirac_and_occupation hQ a
  have hArev : revuzMeasure volume Q (fun t ω ↦ ω.1 t) A = Measure.dirac a :=
    revuzMeasure_eq_of_isInducedAdditiveFunctional hQ hν hA
  have hAind : ∀ y, Indistinguishable (Q y) A B := by
    rw [Kallenberg.forall_indistinguishable_iff_revuzMeasure_eq hQ
      hA.isContinuousPathAdditiveFunctional hBcaf]
    rw [hArev, hBrev]
  filter_upwards [hAind x, hBocc x] with ω hωAB hωocc
  intro t
  obtain ⟨l, hlcont, hlnonneg, hla, hmap⟩ := hωocc t
  rw [hωAB t, ← hla]
  exact PointOccupation.tendsto_occupation_ratio ω t a hlcont hlnonneg hmap

end Kallenberg.Internal.PotentialTheory

