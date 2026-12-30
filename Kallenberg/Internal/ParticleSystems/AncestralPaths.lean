/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.RootSegments
public import Kallenberg.Internal.ParticleSystems.TimedBirths
public import Kallenberg.Internal.ParticleSystems.SurvivalEquation
public import Kallenberg.Internal.ParticleSystems.RenewalWeights
-- `import all` for the private `measurable_add_Z`
import all Kallenberg.Internal.ParticleSystems.RootSegments
-- `import all` for the private `measurable_traj`, `traj`
import all Kallenberg.Internal.ParticleSystems.TimedBirths
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.ParticleSystems.SurvivalEquation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ConditionalProbability

/-! # Auxiliary results: Removing invisible splits by renewal

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BrownianBranching`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval
open Kallenberg.Internal.JumpProcess Kallenberg.Internal.ParticleSystems.MotionInputs
  Kallenberg.Internal.ParticleSystems.RootSegments

namespace Kallenberg.Internal.ParticleSystems

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Z" => ℝ → Measure E
local notation "C₀" => C(ℝ≥0, E)
local notation "Wd" => List Bool → C₀

/-- The Brownian path law is a probability measure. -/
local instance ancestralPathsIsProbabilityMeasureBeta (n : ℕ) : IsProbabilityMeasure (β n) :=
  (brown n).1

/-- The exponential law with rate `1` is a probability measure. -/
local instance ancestralPathsIsProbabilityMeasureExp : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure (by norm_num)

attribute [local instance] rootSegmentsMeasurableAdd₂Z rootSegmentsMeasurableAddZ

/-! ### Uniqueness for the renewal equation -/

/-- A family of path laws with the survival masses that solves the renewal equation. -/
private structure AncestralPaths.Sol (t : ℝ≥0) (G : ℝ → E → Measure Z) : Prop where
  meas : ∀ s, Measurable (G s)
  mass : ∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ y, G s y Set.univ = p t s
  eqn : ∀ b : ℝ, 0 ≤ b → b ≤ t → ∀ x, ∀ B, MeasurableSet B →
    G b x B = e b t * N b t x B + ∫⁻ s in Set.Ioc b (t : ℝ), e b s *
      (J b s (fun y => G s y ∗ G s y) x B + 2 * (1 - p t s) * J b s (G s) x B)

private lemma AncestralPaths.p_le_one {t s : ℝ} (h : s ≤ t) : p t s ≤ 1 := by
  rw [p, ENNReal.ofReal_le_one]
  exact inv_le_one_of_one_le₀ (by linarith)

private lemma AncestralPaths.conv_step {ρ μ ν : Measure Z} [IsFiniteMeasure ρ] [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {ε : ℝ≥0∞} (h : ∀ B, MeasurableSet B → μ B ≤ ν B + ε) {B : Set Z}
    (hB : MeasurableSet B) : (ρ ∗ μ) B ≤ (ρ ∗ ν) B + ρ Set.univ * ε := by
  have hS : MeasurableSet ((fun q : Z × Z => q.1 + q.2) ⁻¹' B) := hB.preimage measurable_add_Z
  rw [Measure.conv, Measure.conv, Measure.map_apply measurable_add_Z hB,
    Measure.map_apply measurable_add_Z hB, Measure.prod_apply hS, Measure.prod_apply hS]
  calc _ ≤ ∫⁻ z, (ν (Prod.mk z ⁻¹' ((fun q : Z × Z => q.1 + q.2) ⁻¹' B)) + ε) ∂ρ :=
        lintegral_mono fun z => h _ (hS.preimage measurable_prodMk_left)
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, mul_comm ε]

private lemma AncestralPaths.conv_le {μ ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε c : ℝ≥0∞} (h : ∀ B, MeasurableSet B → μ B ≤ ν B + ε) (hμ : μ Set.univ = c)
    (hν : ν Set.univ = c) {B : Set Z} (hB : MeasurableSet B) :
    (μ ∗ μ) B ≤ (ν ∗ ν) B + 2 * c * ε := by
  calc (μ ∗ μ) B ≤ (μ ∗ ν) B + c * ε := hμ ▸ AncestralPaths.conv_step h hB
    _ = (ν ∗ μ) B + c * ε := by rw [Measure.conv_comm]
    _ ≤ (ν ∗ ν) B + c * ε + c * ε := by
        gcongr
        exact hν ▸ AncestralPaths.conv_step h hB
    _ = _ := by ring

/-- Prepending a common Brownian segment preserves a uniform bound on events. -/
private lemma AncestralPaths.J_le {b s : ℝ} {G K : E → Measure Z} (hG : Measurable G)
    (hK : Measurable K) (hG1 : ∀ y, G y Set.univ ≤ 1) (hK1 : ∀ y, K y Set.univ ≤ 1) {ε : ℝ≥0∞}
    (h : ∀ y, ∀ B, MeasurableSet B → G y B ≤ K y B + ε) (x : E) {B : Set Z}
    (hB : MeasurableSet B) : J b s G x B ≤ J b s K x B + ε := by
  rw [SurvivalEquation.J_apply b s x G hG ⟨1, ENNReal.one_lt_top, hG1⟩ hB,
    SurvivalEquation.J_apply b s x K hK ⟨1, ENNReal.one_lt_top, hK1⟩ hB]
  calc _ ≤ ∫⁻ w, (((K (x + w (s - b).toNNReal)).map (pre b s x w + ·)) B + ε) ∂β d := by
        refine lintegral_mono fun w => ?_
        have hm : Measurable fun z : Z => pre b s x w + z :=
          measurable_const_add _
        rw [Measure.map_apply hm hB, Measure.map_apply hm hB]
        exact h _ _ (hB.preimage hm)
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

private lemma AncestralPaths.lintegral_e {t b : ℝ} (hb : 0 ≤ b) (ht : b ≤ t) :
    ∫⁻ s in Set.Ioc b t, e b s * 2 ≤ ENNReal.ofReal (1 - Real.exp (-2 * t)) := by
  have hP : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure (by norm_num)
  have h := SurvivalEquation.lintegral_life ht 1 (fun _ => 2)
  have h2 : ∀ l : ℝ, (if t < b + l then (1 : ℝ≥0∞) else 2⁻¹ * 2) = 1 := fun l => by
    split_ifs
    · rfl
    · exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  simp only [h2, lintegral_const, measure_univ, mul_one] at h
  have he : e b t ≠ ∞ := ENNReal.ofReal_ne_top
  have h3 : ∫⁻ s in Set.Ioc b t, e b s * 2 = 1 - e b t :=
    ENNReal.eq_sub_of_add_eq he (by rw [add_comm]; exact h.symm)
  rw [h3, e, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (sub_le_sub_left (Real.exp_le_exp.2 (by linarith)) 1)

private lemma AncestralPaths.bound {t : ℝ≥0} {G K : ℝ → E → Measure Z}
    (hG : AncestralPaths.Sol t G) (hK : AncestralPaths.Sol t K) (n : ℕ) :
    ∀ b : ℝ, 0 ≤ b → b ≤ t → ∀ x, ∀ B, MeasurableSet B →
      G b x B ≤ K b x B + ENNReal.ofReal (1 - Real.exp (-2 * (t : ℝ))) ^ n := by
  induction n with
  | zero =>
    intro b hb ht x B _
    rw [pow_zero]
    calc G b x B ≤ G b x Set.univ := measure_mono (Set.subset_univ _)
      _ = p t b := hG.mass b hb ht x
      _ ≤ 1 := AncestralPaths.p_le_one ht
      _ ≤ _ := le_add_self
  | succ n ih =>
    intro b hb ht x B hB
    set q : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-2 * (t : ℝ))) with hq
    rw [hG.eqn b hb ht x B hB, hK.eqn b hb ht x B hB, add_assoc]
    gcongr
    have hem : Measurable fun s : ℝ => e b s * 2 := by
      unfold e
      fun_prop
    calc _ ≤ ∫⁻ s in Set.Ioc b (t : ℝ), (e b s *
          (J b s (fun y => K s y ∗ K s y) x B + 2 * (1 - p t s) * J b s (K s) x B) +
            e b s * 2 * q ^ n) := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have hs0 : 0 ≤ s := hb.trans hs.1.le
          have hp1 : p t s ≤ 1 := AncestralPaths.p_le_one hs.2
          have hG1 : ∀ y, G s y Set.univ ≤ 1 := fun y => (hG.mass s hs0 hs.2 y).trans_le hp1
          have hK1 : ∀ y, K s y Set.univ ≤ 1 := fun y => (hK.mass s hs0 hs.2 y).trans_le hp1
          have hGf : ∀ y, IsFiniteMeasure (G s y) := fun y =>
            ⟨(hG1 y).trans_lt ENNReal.one_lt_top⟩
          have hKf : ∀ y, IsFiniteMeasure (K s y) := fun y =>
            ⟨(hK1 y).trans_lt ENNReal.one_lt_top⟩
          have h1 : J b s (fun y => G s y ∗ G s y) x B ≤
              J b s (fun y => K s y ∗ K s y) x B + 2 * p t s * q ^ n :=
            AncestralPaths.J_le (SurvivalEquation.measurable_conv (hG.meas s) hG1)
              (SurvivalEquation.measurable_conv (hK.meas s) hK1)
              (SurvivalEquation.conv_univ_le hG1) (SurvivalEquation.conv_univ_le hK1)
              (fun y B hB => AncestralPaths.conv_le (ih s hs0 hs.2 y)
                (hG.mass s hs0 hs.2 y) (hK.mass s hs0 hs.2 y) hB) x hB
          have h2 : J b s (G s) x B ≤ J b s (K s) x B + q ^ n :=
            AncestralPaths.J_le (hG.meas s) (hK.meas s) hG1 hK1 (ih s hs0 hs.2) x hB
          calc _ ≤ e b s * ((J b s (fun y => K s y ∗ K s y) x B + 2 * p t s * q ^ n) +
                2 * (1 - p t s) * (J b s (K s) x B + q ^ n)) := by gcongr
            _ = e b s * (J b s (fun y => K s y ∗ K s y) x B +
                2 * (1 - p t s) * J b s (K s) x B) +
                e b s * 2 * ((p t s + (1 - p t s)) * q ^ n) := by ring
            _ = _ := by rw [add_tsub_cancel_of_le hp1, one_mul]
      _ = _ := lintegral_add_right _ (hem.mul_const _)
      _ ≤ _ := by
          rw [lintegral_mul_const _ hem, pow_succ']
          gcongr
          exact AncestralPaths.lintegral_e hb ht

private lemma AncestralPaths.le {t : ℝ≥0} {G K : ℝ → E → Measure Z}
    (hG : AncestralPaths.Sol t G) (hK : AncestralPaths.Sol t K) {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ t)
    (x : E) {B : Set Z} (hB : MeasurableSet B) : G b x B ≤ K b x B := by
  have hq : ENNReal.ofReal (1 - Real.exp (-2 * (t : ℝ))) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    linarith [Real.exp_pos (-2 * (t : ℝ))]
  have h := (tendsto_const_nhds (x := K b x B)).add
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
  rw [add_zero] at h
  exact ge_of_tendsto' h fun n => AncestralPaths.bound hG hK n b hb ht x B hB

private lemma AncestralPaths.sol_R (t : ℝ≥0) :
    AncestralPaths.Sol (d := d) t (SurvivalEquation.ancestralPathLaw t) where
  meas s := SurvivalEquation.measurable_R t s
  mass s _hs ht y := (SurvivalEquation.ancestralPathLaw_univ_and_decomposition t s ht y MeasurableSet.univ).1
  eqn b _hb ht x _ hB := (SurvivalEquation.ancestralPathLaw_univ_and_decomposition t b ht x hB).2

private lemma AncestralPaths.sol_V (t : ℝ≥0) :
    AncestralPaths.Sol (d := d) t (RenewalWeights.weightedTrajectoryLaw t) where
  meas s := by
    have hY : Measurable fun y : E => TimedBirths.trajectoryLaw t s y :=
      (TimedBirths.measurable_trajectoryLaw t).comp (measurable_const.prodMk measurable_id)
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [RenewalWeights.weightedTrajectoryLaw, Measure.smul_apply, smul_eq_mul]
    exact ((Measure.measurable_coe hB).comp hY).const_mul _
  mass s hs ht y := (RenewalWeights.weightedTrajectoryLaw_univ_and_first_split t s hs ht y MeasurableSet.univ).1
  eqn b hb ht x _ hB := (RenewalWeights.weightedTrajectoryLaw_univ_and_first_split t b hb ht x hB).2

/-- The law of the ancestral path of a critical Brownian branching tree born at time `b`, restricted
to the survival up to time `t`, is the law of the Brownian Yule trajectory with the ancestral rate,
multiplied by the survival probability. -/
theorem AncestralPaths.restricted_eq_weighted (t : ℝ≥0) {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : SurvivalEquation.ancestralPathLaw t b x = RenewalWeights.weightedTrajectoryLaw t b x :=
  Measure.ext fun _ hB => le_antisymm
    (AncestralPaths.le (AncestralPaths.sol_R t) (AncestralPaths.sol_V t) hb ht x hB)
    (AncestralPaths.le (AncestralPaths.sol_V t) (AncestralPaths.sol_R t) hb ht x hB)

/-! ### Transport to the given probability spaces -/

/-- The restriction of a trajectory to the times in `[0, t]`. -/
private def AncestralPaths.restr (t : ℝ≥0) (z : Z) (s : Set.Iic t) : Measure E := z ((s : ℝ≥0) : ℝ)

private lemma AncestralPaths.measurable_restr (t : ℝ≥0) :
    Measurable (AncestralPaths.restr (d := d) t) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

section Transport

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {L : List Bool → Ω → ℝ}
  {D : List Bool → Ω → Bool} {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

private lemma AncestralPaths.ancestral_eq (hT : IsBrownianBranching L D W P) (x₀ : E) (t : ℝ≥0) :
    (fun ω (s : Set.Iic t) ↦ ancestralTree x₀ L D W t s ω) =
      fun ω => AncestralPaths.restr t (SurvivalEquation.φ t 0 x₀ (BrownianCuts.cfg hT ω)) := by
  funext ω s
  have hs : (0 : ℝ) ≤ ((s : ℝ≥0) : ℝ) ∧ ((s : ℝ≥0) : ℝ) ≤ (t : ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 s.2⟩
  rw [AncestralPaths.restr, SurvivalEquation.φ, ite_eq_left hs, sub_zero, sub_zero,
    Real.toNNReal_coe, Real.toNNReal_coe]
  rfl

private lemma AncestralPaths.ae_finite (hT : IsBrownianBranching L D W P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t).Finite := by
  have hfin : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0, (aliveAt (treeLife T) (treeSplit T) t).Finite := by
    filter_upwards [ae_finite_born] with T hT t
    exact aliveAt_finite (fun s => hT s) t
  have hfin' : ∀ᵐ z ∂BrownianCuts.H d, ∀ t : ℝ≥0,
      (aliveAt (treeLife z.1) (treeSplit z.1) t).Finite :=
    Measure.quasiMeasurePreserving_fst.ae hfin
  obtain ⟨hm, hl⟩ := BrownianCuts.law hT
  rw [← hl] at hfin'
  exact ae_of_ae_map hm.aemeasurable hfin'

/-- Given survival up to time `t`, the ancestral path has the law of the Yule trajectory. -/
private lemma AncestralPaths.map_cond (hT : IsBrownianBranching L D W P) (x₀ : E) (t : ℝ≥0) :
    (P[|{ω | 0 < population L D t ω}]).map
        (fun ω (s : Set.Iic t) ↦ ancestralTree x₀ L D W t s ω) =
      (TimedBirths.trajectoryLaw t 0 x₀).map (AncestralPaths.restr t) := by
  obtain ⟨hm, hl⟩ := BrownianCuts.law hT
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
  let S : Set (Tree × Wd) := SurvivalEquation.Sv ((t : ℝ) - 0).toNNReal
  have hS : MeasurableSet S := SurvivalEquation.measurableSet_Sv _
  have hφ : Measurable (SurvivalEquation.φ (d := d) t 0 x₀) := SurvivalEquation.measurable_φ t 0 x₀
  have hset : {ω | 0 < population L D t ω} =ᵐ[P] BrownianCuts.cfg hT ⁻¹' S := by
    filter_upwards [AncestralPaths.ae_finite hT] with ω hω
    refine propext ?_
    change 0 < population L D t ω ↔ (aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω)
      ((t : ℝ) - 0).toNNReal).Nonempty
    rw [sub_zero, Real.toNNReal_coe, population, Set.ncard_pos (hω t)]
  have hmass : P {ω | 0 < population L D t ω} = p t 0 := by
    rw [measure_congr hset, ← Measure.map_apply hm hS, hl]
    exact SurvivalEquation.mass ht0
  have hp0 : p t 0 ≠ 0 := by
    rw [p]
    exact (ENNReal.ofReal_pos.2 (inv_pos.2 (by linarith))).ne'
  have hptop : p t 0 ≠ ∞ := ENNReal.ofReal_ne_top
  have hR : (P.restrict (BrownianCuts.cfg hT ⁻¹' S)).map
      (fun ω => AncestralPaths.restr t (SurvivalEquation.φ t 0 x₀ (BrownianCuts.cfg hT ω))) =
      (SurvivalEquation.ancestralPathLaw t 0 x₀).map (AncestralPaths.restr t) := by
    rw [SurvivalEquation.R_eq, Measure.map_map (AncestralPaths.measurable_restr t) hφ, ← hl,
      Measure.restrict_map hm hS,
      Measure.map_map ((AncestralPaths.measurable_restr t).comp hφ) hm]
    rfl
  have hf : Measurable fun ω =>
      AncestralPaths.restr t (SurvivalEquation.φ t 0 x₀ (BrownianCuts.cfg hT ω)) :=
    (AncestralPaths.measurable_restr t).comp (hφ.comp hm)
  rw [AncestralPaths.ancestral_eq hT, ProbabilityTheory.cond, Measure.map_smul _
      hf.aemeasurable, hmass,
    Measure.restrict_congr_set hset, hR,
    AncestralPaths.restricted_eq_weighted t le_rfl ht0 x₀, RenewalWeights.weightedTrajectoryLaw,
    Measure.map_smul _ (AncestralPaths.measurable_restr t).aemeasurable, smul_smul,
    ENNReal.inv_mul_cancel hp0 hptop, one_smul]

/-- The trajectory of a Brownian Yule tree on a given probability space, with its law. -/
private lemma AncestralPaths.yule {e : List Bool → Ω → ℝ} (hY : IsBrownianYule e W P) (x₀ : E)
    (t : ℝ≥0) :
    Measurable (fun ω (s : Set.Iic t) ↦ branchingTree x₀
        (fun u ω ↦ timeChangedLife (ancestralRate t) (fun v ↦ e v ω) u) (fun _ _ ↦ true) W s ω) ∧
      P.map (fun ω (s : Set.Iic t) ↦ branchingTree x₀
        (fun u ω ↦ timeChangedLife (ancestralRate t) (fun v ↦ e v ω) u) (fun _ _ ↦ true) W s ω) =
        (TimedBirths.trajectoryLaw t 0 x₀).map (AncestralPaths.restr t) := by
  have hP : IsProbabilityMeasure P := hY.iIndepFun_clock.isProbabilityMeasure
  let c : Ω → (List Bool → ℝ) := fun ω u => e u ω
  let w : Ω → Wd := pack hY.isBrownianMotionFamily
  have hc : Measurable c := measurable_pi_iff.2 hY.measurable_clock
  have hw : Measurable w := measurable_pi_iff.2 fun u => ContinuousMap.measurable_iff_eval.2
    fun r => hY.isBrownianMotionFamily.measurable u r
  have hcl : HasLaw c (Measure.infinitePi fun _ : List Bool => expMeasure 1) P :=
    hY.iIndepFun_clock.hasLaw_infinitePi hY.hasLaw_clock hc.aemeasurable
  have hwl : HasLaw w (Measure.infinitePi fun _ : List Bool => β d) P :=
    MotionInputs.law hY.isBrownianMotionFamily
  have hind : IndepFun c w P := by
    refine (IndepFun_iff_Indep c w P).2 ?_
    rw [MotionInputs.field hY.isBrownianMotionFamily]
    exact (IndepFun_iff_Indep _ _ P).1 hY.indepFun
  have hprod : P.map (fun ω => (c ω, w ω)) =
      (Measure.infinitePi fun _ : List Bool => expMeasure 1).prod
        (Measure.infinitePi fun _ : List Bool => β d) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hc.aemeasurable hw.aemeasurable).1 hind,
      hcl.map_eq, hwl.map_eq]
  have htraj := TimedBirths.measurable_traj (d := d) t 0 x₀
  have heq : (fun ω (s : Set.Iic t) ↦ branchingTree x₀
      (fun u ω ↦ timeChangedLife (ancestralRate t) (fun v ↦ e v ω) u) (fun _ _ ↦ true) W s ω) =
      fun ω => AncestralPaths.restr t (TimedBirths.traj t 0 x₀ (c ω, w ω)) := by
    funext ω s
    have hs : (0 : ℝ) ≤ ((s : ℝ≥0) : ℝ) ∧ ((s : ℝ≥0) : ℝ) ≤ (t : ℝ) :=
      ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 s.2⟩
    rw [AncestralPaths.restr, TimedBirths.traj, ite_eq_left hs, sub_zero, sub_zero,
      Real.toNNReal_coe, Real.toNNReal_coe]
    rfl
  have hall := (AncestralPaths.measurable_restr t).comp htraj
  rw [heq]
  refine ⟨hall.comp (hc.prodMk hw), ?_⟩
  have hYdef : TimedBirths.trajectoryLaw t 0 x₀ = ((Measure.infinitePi fun _ : List Bool => expMeasure 1).prod
      (Measure.infinitePi fun _ : List Bool => β d)).map (TimedBirths.traj t 0 x₀) := rfl
  rw [hYdef, Measure.map_map (AncestralPaths.measurable_restr t) htraj, ← hprod,
    Measure.map_map hall (hc.prodMk hw)]
  rfl

/-- [kallenberg2021], Corollary 13.17 (iii), with the initial state made explicit: given that the
population survives up to time `t`, the ancestral process on `[0, t]` is distributed as a Brownian
Yule tree with rate function `s ↦ (1 + t - s)⁻¹` started from one particle at `x₀`. If the
population is extinct at time `t`, there are no ancestors. -/
theorem identDistrib_ancestralTree_yule (hT : IsBrownianBranching L D W P) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {e : List Bool → Ω' → ℝ} {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)} (hY : IsBrownianYule e W' P') :
    IdentDistrib (fun ω (s : Set.Iic t) ↦ ancestralTree x₀ L D W t s ω)
        (fun ω (s : Set.Iic t) ↦ branchingTree x₀ (fun u ω ↦ timeChangedLife (ancestralRate t) (fun v ↦ e v ω) u) (fun _ _ ↦ true) W' s ω)
        P[|{ω | 0 < population L D t ω}] P' ∧
      ∀ᵐ ω ∂P, population L D t ω = 0 → ∀ s ≤ t, ancestralTree x₀ L D W t s ω = 0 := by
  obtain ⟨hY1, hY2⟩ := AncestralPaths.yule hY x₀ t
  refine ⟨⟨?_, hY1.aemeasurable, (AncestralPaths.map_cond hT x₀ t).trans hY2.symm⟩, ?_⟩
  · rw [AncestralPaths.ancestral_eq hT]
    exact ((AncestralPaths.measurable_restr t).comp ((SurvivalEquation.measurable_φ t 0 x₀).comp
      (BrownianCuts.law hT).1)).aemeasurable
  · filter_upwards [AncestralPaths.ae_finite hT] with ω hω h0 s _
    have hempty : aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t = ∅ :=
      (Set.ncard_eq_zero (hω t)).1 h0
    refine SurvivalEquation.A_of_empty (x := x₀) (τ := t) (r := s) (z := BrownianCuts.cfg hT ω) ?_
    refine Set.eq_empty_of_forall_notMem ?_
    rintro v ⟨-, u, hu, -⟩
    exact Set.eq_empty_iff_forall_notMem.1 hempty u hu

end Transport

end Kallenberg.Internal.ParticleSystems
