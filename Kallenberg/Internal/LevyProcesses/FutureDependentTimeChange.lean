/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.BrownianPassageTimes
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Internal.Markov.Shift
public import Kallenberg.Internal.Semimartingales.JumpPathDecomposition
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.Feller.LevyProcess
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Variance
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements
public import Kallenberg.Internal.LevyProcesses.LebesgueTime
public import Kallenberg.Internal.LevyProcesses.RationalExitTimes
public import Kallenberg.Internal.Feller.GoodPath
public import Kallenberg.Internal.LevyProcesses.SigmaFields

/-! # The time change fails if the integrand depends on the future

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.CouplingAndTimeChange`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### Measurability of first passage times -/

/-! ### Elementary measurability and path facts -/

/-- Left limits of a jointly measurable càdlàg process are jointly measurable. -/
private lemma measurable_leftLim_of_isCadlag {Ω : Type*} {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Measurable (Function.uncurry X)) (hcad : ∀ ω, IsCadlag fun t ↦ X t ω) :
    Measurable fun p : ℝ≥0 × Ω ↦ Function.leftLim (fun s ↦ X s p.2) p.1 := by
  let u : ℕ → ℝ≥0 → ℝ≥0 := fun n t ↦ t * ((n : ℝ≥0) / ((n : ℝ≥0) + 1))
  have hu_meas (n : ℕ) : Measurable (u n) := by
    simp only [u]
    exact measurable_id.mul measurable_const
  have h1 (n : ℕ) : Measurable fun p : ℝ≥0 × Ω ↦ X (u n p.1) p.2 := by
    have hmap : Measurable fun p : ℝ≥0 × Ω ↦ (u n p.1, p.2) :=
      ((hu_meas n).comp measurable_fst).prodMk measurable_snd
    simpa [Function.comp_def] using hX.comp hmap
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨t, ω⟩ := p
  change Tendsto (fun n ↦ X (u n t) ω) atTop
    (𝓝 (Function.leftLim (fun s ↦ X s ω) t))
  by_cases ht : t = 0
  · subst ht
    have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
    rw [leftLim_eq_of_isBot hbot]
    have hu0 : ∀ n, u n 0 = 0 := fun n => by simp [u]
    have hconst : (fun n => X (u n 0) ω) = fun _ => X 0 ω := funext fun n => by rw [hu0 n]
    rw [hconst]
    exact tendsto_const_nhds
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hu_lt (n : ℕ) : u n t < t := by
      simp only [u]
      have hfrac : (n : ℝ≥0) / ((n : ℝ≥0) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast Nat.lt_succ_self n
      have := mul_lt_mul_of_pos_left hfrac htpos
      simpa [mul_one] using this
    have hu_tend : Tendsto (fun n : ℕ => u n t) atTop (𝓝 t) := by
      have hlim : Tendsto (fun n : ℕ => (n : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 1) := by
        simpa [add_comm] using tendsto_natCast_div_add_atTop (𝕜 := ℝ≥0) (1 : ℝ≥0)
      have := (tendsto_const_nhds (x := t)).mul hlim
      simpa [u, mul_comm, mul_one] using this
    have hu_mem : Tendsto (fun n : ℕ => u n t) atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_iff.2 ⟨hu_tend, Filter.Eventually.of_forall hu_lt⟩
    exact (hcad ω).tendsto_nhdsLT_leftLim t |>.comp hu_mem

/-- The jump of a jointly measurable càdlàg process is jointly measurable. -/
private lemma measurable_pathJump_of_isCadlag {Ω : Type*} {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Measurable (Function.uncurry X)) (hcad : ∀ ω, IsCadlag fun t ↦ X t ω) :
    Measurable fun p : ℝ≥0 × Ω ↦ pathJump (fun s ↦ X s p.2) p.1 := by
  have hleft := measurable_leftLim_of_isCadlag hX hcad
  have hsub : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2 - Function.leftLim (fun s ↦ X s p.2) p.1 :=
    hX.sub hleft
  simpa [pathJump] using hsub

private lemma pathJump_clamp_one {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    pathJump (fun u : ℝ≥0 ↦ x (min u 1)) t =
      if t ∈ Set.Ioc 0 1 then pathJump x t else 0 := by
  have hy : IsCadlag fun u : ℝ≥0 ↦ x (min (max u 0) 1) - x 0 :=
    Kallenberg.Internal.LevyProcesses.isCadlag_clamp_sub hx 0 1
  have hconst : (fun u : ℝ≥0 ↦ x (min u 1)) =
      fun u : ℝ≥0 ↦ (x (min (max u 0) 1) - x 0) + x 0 := by
    funext u; rw [max_eq_left zero_le, sub_add_cancel]
  rw [hconst, pathJump_add_continuous hy continuous_const t]
  simpa [max_eq_left zero_le] using Kallenberg.Internal.LevyProcesses.pathJump_clamp_sub hx 0 1 t

/-! ### Lebesgue measure on `ℝ≥0`, finite-variation jumps and time change -/

private lemma lebesgueNNReal_countable_null {s : Set ℝ≥0} (hs : s.Countable) :
    lebesgueNNReal s = 0 := by
  rw [← Set.biUnion_of_singleton s, measure_biUnion_null_iff hs]
  intro x _
  exact Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton x

private lemma inverseClock_lebesgueNNReal (s : ℝ≥0) :
    Measure.inverseClock lebesgueNNReal s = s := by
  unfold Measure.inverseClock
  have hset : {r : ℝ≥0 | 0 < r ∧ (s : ℝ≥0∞) < lebesgueNNReal (Set.Ioc 0 r)} =
      Set.Ioi s := by
    ext r
    simp only [Set.mem_ofPred_eq]
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0 r]
    constructor
    · intro h
      simpa using h.2
    · intro hsr
      refine ⟨lt_of_le_of_lt zero_le hsr, ?_⟩
      simpa using hsr
  rw [hset, csInf_Ioi]

/-! ### Symmetrization on a product space -/

private lemma isLevyProcess_sub_prod {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℝ≥0 → Ω → ℝ} (hSm : ∀ t, Measurable (S t))
    (hS : IsLevyProcess S P) :
    IsLevyProcess (fun t (p : Ω × Ω) => S t p.1 - S t p.2) (P.prod P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hS.zero,
      measurePreserving_snd.quasiMeasurePreserving.ae hS.zero] with p hp1 hp2
    simp [hp1, hp2]
  · intro s t h
    have hf_s : Measurable (fun ω ↦ S (s + h) ω - S s ω) := (hSm _).sub (hSm _)
    have hf_t : Measurable (fun ω ↦ S (t + h) ω - S t ω) := (hSm _).sub (hSm _)
    have hid := identDistrib_sub_prod P hf_s hf_t (hS.hasStationaryIncrements s t h)
    convert hid using 1 <;> ext z <;> ring
  · intro n t ht
    exact hasIndepIncrements_sub_prod (fun r => (hSm r).aemeasurable) hS.hasIndepIncrements n t ht
  · intro t
    have hf := tendstoInMeasure_comp_measurePreserving (P := P) (Q := P.prod P) measurePreserving_fst
      (fun r => hSm r) (hSm t) (hS.tendstoInMeasure t)
    have hg := tendstoInMeasure_comp_measurePreserving (P := P) (Q := P.prod P) measurePreserving_snd
      (fun r => hSm r) (hSm t) (hS.tendstoInMeasure t)
    exact tendstoInMeasure_sub hf hg

private lemma isStrictlyStable_sub_prod {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℝ≥0 → Ω → ℝ} {p : ℝ} (hSm : ∀ t, Measurable (S t))
    (hS : IsStrictlyStable S p P) :
    IsStrictlyStable (fun t (z : Ω × Ω) => S t z.1 - S t z.2) p (P.prod P) := by
  intro r hr
  have hf : Measurable fun ω : Ω ↦ (fun t : ℝ≥0 ↦ S (r * t) ω) :=
    measurable_pi_iff.2 fun t => hSm (r * t)
  have hg : Measurable fun ω : Ω ↦ (fun t : ℝ≥0 ↦ (r : ℝ) ^ p⁻¹ * S t ω) :=
    measurable_pi_iff.2 fun t => (hSm t).const_mul _
  have hsub := identDistrib_sub_prod P hf hg (hS r hr)
  convert hsub using 1
  ext z t
  simp only [Pi.sub_apply]
  ring

/-! ### Finite-variation integrals of the jump sign indicator -/

/-- The sum of the absolute values of the negative jumps of `x` up to time `t`. -/
private noncomputable def negativeJumpPart (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∑' s : Set.Iic t, if pathJump x (s : ℝ≥0) < 0 then -pathJump x (s : ℝ≥0) else 0

private lemma summable_negativeJumpPart {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) (t : ℝ≥0) :
    Summable fun s : Set.Iic t =>
      if pathJump x (s : ℝ≥0) < 0 then -pathJump x (s : ℝ≥0) else 0 := by
  have hsum := Kallenberg.Internal.Semimartingales.summable_abs_pathJump hx hrc t
  refine Summable.of_nonneg_of_le (fun s => ?_) (fun s => ?_) hsum
  · split_ifs with h
    · linarith
    · exact le_rfl
  · split_ifs with h
    · rw [abs_of_neg h]
    · exact abs_nonneg _

private lemma integrableOn_V_pathVariationMeasure {x : ℝ≥0 → ℝ}
    (hmeasJ : Measurable fun s : ℝ≥0 ↦ pathJump x s) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ if 0 ≤ pathJump x s then (1 : ℝ) else 0)
      (Set.Ioc 0 t) (pathVariationMeasure x) := by
  have instLocFin : IsLocallyFiniteMeasure (pathVariationMeasure x) :=
    Kallenberg.Internal.StochasticCalculus.isLocallyFiniteMeasure_pathVariationMeasure x
  refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne ?_ ?_
  · exact (Measurable.ite (measurableSet_le measurable_const hmeasJ)
      measurable_const measurable_const).aestronglyMeasurable
  · filter_upwards with s
    by_cases h : 0 ≤ pathJump x s <;> simp [h]

private lemma pathIntegral_eq_add_negativeJumpPart {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hx0 : x 0 = 0) (hmeasJ : Measurable fun s : ℝ≥0 ↦ pathJump x s) (t : ℝ≥0) :
    pathIntegral (fun s : ℝ≥0 ↦ if 0 ≤ pathJump x s then (1 : ℝ) else 0) x t =
      x t + negativeJumpPart x t := by
  classical
  let V : ℝ≥0 → ℝ := fun s => if 0 ≤ pathJump x s then 1 else 0
  let W : ℝ≥0 → ℝ := fun s => if pathJump x s < 0 then 1 else 0
  have hWV : V = fun s => 1 - W s := by
    funext s
    by_cases h : 0 ≤ pathJump x s
    · have h' : ¬ pathJump x s < 0 := not_lt.mpr h
      simp [V, W, h, h']
    · have h' : pathJump x s < 0 := lt_of_not_ge h
      simp [V, W, h, h']
  have hWint : IntegrableOn W (Set.Ioc 0 t) (pathVariationMeasure x) := by
    have instLocFin : IsLocallyFiniteMeasure (pathVariationMeasure x) :=
      Kallenberg.Internal.StochasticCalculus.isLocallyFiniteMeasure_pathVariationMeasure x
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne ?_ ?_
    · exact (Measurable.ite (measurableSet_lt hmeasJ measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
    · filter_upwards with s
      by_cases h : pathJump x s < 0 <;> simp [W, h]
  have hone : pathIntegral (fun _ : ℝ≥0 => (1 : ℝ)) x t = x t - x 0 := by
    have hset : {s : ℝ≥0 | (0 : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} = Set.Ioi (0 : ℝ≥0) := by
      ext s
      constructor
      · rintro ⟨h, -⟩
        exact (WithTop.coe_lt_coe (a := s) (b := (0 : ℝ≥0))).mp h
      · intro h
        exact ⟨(WithTop.coe_lt_coe (a := s) (b := (0 : ℝ≥0))).mpr h, le_top⟩
    have h1 := Kallenberg.Internal.StochasticCalculus.pathIntegral_indicator_Ioc (x := x) hx hrc
      (a := (0 : WithTop ℝ≥0)) (b := (⊤ : WithTop ℝ≥0)) le_top t
    rw [hset] at h1
    have heq : pathIntegral (fun _ : ℝ≥0 => (1 : ℝ)) x t =
        pathIntegral ((Set.Ioi (0 : ℝ≥0)).indicator fun _ => (1 : ℝ)) x t := by
      refine Kallenberg.Internal.StochasticCalculus.pathIntegral_congr x ?_
      intro s hs0 hst
      simp [hs0]
    rw [heq, h1]
    have hmin1 : min ((t : ℝ≥0) : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0) = (t : WithTop ℝ≥0) :=
      min_eq_left le_top
    have hmin2 : min ((t : ℝ≥0) : WithTop ℝ≥0) (0 : WithTop ℝ≥0) = (0 : WithTop ℝ≥0) :=
      min_eq_right (WithTop.coe_le_coe.mpr zero_le)
    rw [hmin1, hmin2]
    have ht_untop : ((t : ℝ≥0) : WithTop ℝ≥0).untopA = t := by
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    have h0_untop : (((0 : ℝ≥0) : WithTop ℝ≥0)).untopA = (0 : ℝ≥0) := by
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    change x ((t : ℝ≥0) : WithTop ℝ≥0).untopA - x (((0 : ℝ≥0) : WithTop ℝ≥0)).untopA = x t - x 0
    rw [ht_untop, h0_untop, hx0]
  have h1int : IntegrableOn (fun _ : ℝ≥0 => (1 : ℝ)) (Set.Ioc 0 t) (pathVariationMeasure x) := by
    have instLocFin : IsLocallyFiniteMeasure (pathVariationMeasure x) :=
      Kallenberg.Internal.StochasticCalculus.isLocallyFiniteMeasure_pathVariationMeasure x
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne ?_ ?_
    · exact aestronglyMeasurable_const
    · filter_upwards with s; simp
  change pathIntegral V x t = x t + negativeJumpPart x t
  rw [hWV, Kallenberg.Internal.StochasticCalculus.pathIntegral_sub hx hrc h1int hWint, hone]
  have hWtsum : pathIntegral W x t =
      ∑' s : Set.Iic t, W s * pathJump x (s : ℝ≥0) := by
    refine Kallenberg.Internal.Semimartingales.pathIntegral_eq_tsum_of_support hx hrc hWint ?_
    intro s hs
    simp [W, hs]
  rw [hWtsum]
  have hterm : (fun s : Set.Iic t => W s * pathJump x (s : ℝ≥0)) =
      fun s : Set.Iic t =>
        -(if pathJump x (s : ℝ≥0) < 0 then -pathJump x (s : ℝ≥0) else 0) := by
    funext s
    by_cases h : pathJump x (s : ℝ≥0) < 0 <;> simp [W, h]
  rw [hterm, tsum_neg, hx0, sub_zero, negativeJumpPart]
  ring

private lemma nonneg_pathJump_of_negativeJumpPart_eq_zero {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hzero : negativeJumpPart x 1 = 0) {s : ℝ≥0} (hs1 : s ≤ 1) :
    0 ≤ pathJump x s := by
  by_contra hneg
  have hlt : pathJump x s < 0 := lt_of_not_ge hneg
  have hsum := summable_negativeJumpPart hx hrc (1 : ℝ≥0)
  have hnonneg : ∀ r : Set.Iic (1 : ℝ≥0),
      0 ≤ (if pathJump x (r : ℝ≥0) < 0 then -pathJump x (r : ℝ≥0) else 0) := by
    intro r
    by_cases h : pathJump x (r : ℝ≥0) < 0
    · simp [h]; linarith
    · simp [h]
  have hpos : 0 < (if pathJump x s < 0 then -pathJump x s else 0) := by
    simp [hlt]
  have h : 0 < negativeJumpPart x 1 :=
    hsum.tsum_pos hnonneg ⟨s, hs1⟩ hpos
  linarith

/-- A nonconstant strictly `1/2`-stable subordinator takes a nonconstant value at time one. -/
private lemma not_exists_ae_eq_const_of_isSubordinator_strictlyStable
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℝ≥0 → Ω → ℝ} (hS : IsSubordinator S P) (hstable : IsStrictlyStable S (1 / 2 : ℝ) P)
    (hpos : ∀ᵐ ω ∂P, 0 < S 1 ω) :
    ¬ ∃ c, ∀ᵐ ω ∂P, S 1 ω = c := by
  rintro ⟨c, hc⟩
  have hSm : ∀ t, AEMeasurable (S t) P :=
    (Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable hS.toIsLevyProcess).2
  have hstab2 := hstable 2 (by norm_num)
  have hfour : (2 : ℝ) ^ ((1 / 2 : ℝ)⁻¹) = 4 := by
    rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, Real.rpow_two]
    norm_num
  have hstab_half : IdentDistrib (fun ω ↦ S 1 ω) (fun ω ↦ 4 * S (1 / 2 : ℝ≥0) ω) P P := by
    have h := hstab2.comp (measurable_pi_apply (1 / 2 : ℝ≥0))
    simpa [Function.comp_def, hfour, Real.rpow_two, show (1 / 2 : ℝ)⁻¹ = (2 : ℝ) by norm_num,
      show (2 : ℝ) ^ 2 = 4 by norm_num, show (2 : ℝ≥0) * (1 / 2 : ℝ≥0) = 1 by norm_num] using h
  have hhalf : ∀ᵐ ω ∂P, S (1 / 2 : ℝ≥0) ω = c / 4 := by
    have hmeasC : MeasurableSet ({c}ᶜ : Set ℝ) := (measurableSet_singleton c).compl
    have hzeroL : P ((fun ω ↦ S 1 ω) ⁻¹' ({c}ᶜ : Set ℝ)) = 0 := by
      simpa [Set.preimage, ne_eq] using (ae_iff.mp hc)
    have hsame := hstab_half.measure_mem_eq hmeasC
    have hzeroR : P ((fun ω ↦ 4 * S (1 / 2 : ℝ≥0) ω) ⁻¹' ({c}ᶜ : Set ℝ)) = 0 := by
      rw [← hsame]
      exact hzeroL
    have hfour_ae : ∀ᵐ ω ∂P, 4 * S (1 / 2 : ℝ≥0) ω = c :=
      ae_iff.mpr (by simpa [Set.preimage, ne_eq] using hzeroR)
    filter_upwards [hfour_ae] with ω hω
    linarith
  have hstat := hS.hasStationaryIncrements 0 (1 / 2 : ℝ≥0) (1 / 2 : ℝ≥0)
  have hstat' : IdentDistrib (fun ω ↦ S (1 / 2 : ℝ≥0) ω - S 0 ω)
      (fun ω ↦ S 1 ω - S (1 / 2 : ℝ≥0) ω) P P := by
    have hhalfsum : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
    simpa [zero_add, hhalfsum] using hstat
  have hstat_half : IdentDistrib (fun ω ↦ S (1 / 2 : ℝ≥0) ω)
      (fun ω ↦ S 1 ω - S (1 / 2 : ℝ≥0) ω) P P := by
    refine (IdentDistrib.of_ae_eq (hSm (1 / 2)) ?_).trans hstat'
    filter_upwards [hS.zero] with ω h0
    simp [h0]
  have hf_eq : ∀ᵐ ω ∂P, (S 1 ω - S (1 / 2 : ℝ≥0) ω) = c / 4 := by
    have hmeasC : MeasurableSet ({c / 4}ᶜ : Set ℝ) := (measurableSet_singleton _).compl
    have hzeroL : P ((fun ω ↦ S (1 / 2 : ℝ≥0) ω) ⁻¹' ({c / 4}ᶜ : Set ℝ)) = 0 := by
      simpa [Set.preimage, ne_eq] using (ae_iff.mp hhalf)
    have hsame := hstat_half.measure_mem_eq hmeasC
    have hzeroR : P ((fun ω ↦ S 1 ω - S (1 / 2 : ℝ≥0) ω) ⁻¹' ({c / 4}ᶜ : Set ℝ)) = 0 := by
      rw [← hsame]
      exact hzeroL
    exact ae_iff.mpr (by simpa [Set.preimage, ne_eq] using hzeroR)
  have hf_val : ∀ᵐ ω ∂P, (S 1 ω - S (1 / 2 : ℝ≥0) ω) = 3 * c / 4 := by
    filter_upwards [hc, hhalf] with ω h1 h2
    rw [h1, h2]
    ring
  have hceq : c / 4 = 3 * c / 4 := by
    obtain ⟨ω, h1, h2⟩ := (hf_eq.and hf_val).exists
    linarith
  have hc0 : c = 0 := by linarith
  have hS1_zero : ∀ᵐ ω ∂P, S 1 ω = 0 := by
    filter_upwards [hc] with ω hω
    simpa [hc0] using hω
  have hfalse : ∀ᵐ ω ∂P, (0 : ℝ) < 0 := by
    filter_upwards [hpos, hS1_zero] with ω h1 h2
    linarith
  obtain ⟨ω, hω⟩ := hfalse.exists
  exact lt_irrefl (0 : ℝ) hω

private lemma firstExitTime_pos_of_continuous {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hBc : Continuous fun t ↦ B t ω) (hB0 : B 0 ω = 0) {r : ℝ≥0} (hr : 0 < r)
    (hfin : firstExitTime B (Set.Iic (r : ℝ)) ω ≠ ⊤) :
    0 < (firstExitTime B (Set.Iic (r : ℝ)) ω).untopD 0 := by
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hBc.continuousAt r hr
  let δ' : ℝ≥0 := Real.toNNReal δ
  have hδ'pos : 0 < δ' := Real.toNNReal_pos.mpr hδ0
  have hδ'le : (δ' : ℝ) = δ := Real.coe_toNNReal _ hδ0.le
  have hδ'le' : (δ' : WithTop ℝ≥0) ≤ firstExitTime B (Set.Iic (r : ℝ)) ω := by
    unfold firstExitTime debut
    refine le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    by_contra hle
    have hlt' : (t : WithTop ℝ≥0) < (δ' : WithTop ℝ≥0) := lt_of_not_ge hle
    have hlt : t < δ' := (WithTop.coe_lt_coe (a := δ') (b := t)).mp hlt'
    have hdist : dist t (0 : ℝ≥0) < δ := by
      rw [NNReal.dist_eq, ← hδ'le]
      simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
      exact_mod_cast hlt
    have hbd := hδ hdist
    rw [hB0] at hbd
    rw [Real.dist_eq] at hbd
    have hlt_r : B t ω < r := by simpa using (abs_lt.mp hbd).2
    exact ht hlt_r.le
  cases hT : firstExitTime B (Set.Iic (r : ℝ)) ω with
  | top => exact absurd hT hfin
  | coe u =>
      have hδ'u : δ' ≤ u := by
        rw [hT] at hδ'le'
        exact (WithTop.coe_le_coe (a := u) (b := δ')).mp hδ'le'
      rw [WithTop.untopD_coe]
      exact lt_of_lt_of_le hδ'pos hδ'u

/-- [kallenberg2021], Proposition 16.19: it is not enough that `X` is a Lévy process, adapted to
`𝓕`; it must be a Lévy process for `𝓕`. If all the σ-fields of the filtration are equal, a
predictable process `V` can depend on the future of `X`, and the conclusion fails. -/
theorem exists_not_identDistrib_finiteVariationIntegral_inverseClock :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (X V : ℝ≥0 → Ω → ℝ) (p : ℝ)
      (A : Ω → Measure ℝ≥0), IsProbabilityMeasure P ∧ 0 < p ∧ p < 1 ∧ IsLevyProcess X P ∧ Adapted 𝓕 X ∧
        (∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) ∧ IsStrictlyStable X p P ∧ (∀ t ω, 0 ≤ V t ω) ∧ IsStronglyPredictable 𝓕 V ∧
          (∀ ω, A ω = lebesgueNNReal.withDensity fun t ↦ ENNReal.ofReal (V t ω ^ p)) ∧
            (∀ᵐ ω ∂P, ∀ t, A ω (Set.Ioc 0 t) < ∞) ∧ (∀ᵐ ω ∂P, A ω Set.univ = ∞) ∧
              (∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ X s ω)) ∧
                ¬ IdentDistrib (fun ω s ↦ finiteVariationIntegral V X (Measure.inverseClock (A ω) s) ω) (fun ω s ↦ X s ω) P P := by
  classical
  obtain ⟨Ω₁, m₁, P₁, Bvec, hP₁, hBm, hB0, hBc, hBv⟩ :=
    Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous 1
  have stabExP₁Prob : IsProbabilityMeasure P₁ := hP₁
  let B : ℝ≥0 → Ω₁ → ℝ := fun t ω ↦ Bvec t ω 0
  have hB : IsBrownianReal B P₁ := hBv.isBrownianReal 0
  have hBm' : ∀ t, Measurable (B t) := fun t =>
    ((show Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 by fun_prop).measurable).comp (hBm t)
  have hB0' : ∀ ω, B 0 ω = 0 := fun ω => by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (hB0 ω)
    simpa [B] using h
  have hBc' : ∀ ω, Continuous fun t ↦ B t ω := fun ω => by
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 := by fun_prop
    exact hc.comp (hBc ω)
  let T : ℝ≥0 → Ω₁ → WithTop ℝ≥0 := fun r ω => firstExitTime B (Set.Iic (r : ℝ)) ω
  let Sraw : ℝ≥0 → Ω₁ → ℝ := fun r ω => (((T r ω).untopD 0 : ℝ≥0) : ℝ)
  have hT : ∀ r : ℝ≥0, T r = firstExitTime B (Set.Iic (r : ℝ)) := fun r => rfl
  obtain ⟨hT_good, hSraw_sub, hSraw_stab, _⟩ :=
    isSubordinator_firstExitTime_of_isBrownianReal hB hT
  have hSraw_meas (r : ℝ≥0) : Measurable (Sraw r) := by
    have hpath : Measurable fun ω : Ω₁ ↦ (fun t : ℝ≥0 ↦ B t ω) :=
      measurable_pi_iff.2 hBm'
    have hrat : Measurable fun ω : Ω₁ ↦ (exitTimeRat r (fun t : ℝ≥0 ↦ B t ω)).untopD 0 :=
      ((measurable_exitTimeRat r).comp hpath).untopD 0
    have hreal : Measurable fun ω : Ω₁ ↦
        (((exitTimeRat r (fun t : ℝ≥0 ↦ B t ω)).untopD 0 : ℝ≥0) : ℝ) :=
      measurable_coe_nnreal_real.comp hrat
    have hfun : Sraw r = fun ω : Ω₁ ↦
        (((exitTimeRat r (fun t : ℝ≥0 ↦ B t ω)).untopD 0 : ℝ≥0) : ℝ) := by
      funext ω
      simp only [Sraw, T]
      rw [firstExitTime_eq_sInf B r ω,
        exitTimeRat_eq_sInf (hBc' ω) (by simp [hB0'])]
    rw [hfun]
    exact hreal
  let bad : Set Ω₁ :=
    {ω | ¬ ((∀ r, T r ω ≠ ⊤) ∧ (Monotone fun r ↦ T r ω) ∧
      IsCadlag fun r ↦ (T r ω).untopD 0)} ∪ {ω | Sraw 0 ω ≠ 0}
  have hbad_null : P₁ bad = 0 := by
    have h1 : P₁ {ω | ¬ ((∀ r, T r ω ≠ ⊤) ∧ (Monotone fun r ↦ T r ω) ∧
        IsCadlag fun r ↦ (T r ω).untopD 0)} = 0 := ae_iff.mp hT_good
    have h2 : P₁ {ω | Sraw 0 ω ≠ 0} = 0 := by
      have hzero : ∀ᵐ ω ∂P₁, Sraw 0 ω = 0 := hSraw_sub.zero
      simpa [ne_eq] using (ae_iff.mp hzero)
    simpa [bad] using measure_union_null h1 h2
  let N : Set Ω₁ := toMeasurable P₁ bad
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable P₁ bad
  have hN_null : P₁ N = 0 := (measure_toMeasurable bad).trans hbad_null
  let S : ℝ≥0 → Ω₁ → ℝ := fun r => Nᶜ.indicator (Sraw r)
  have hS_meas (r : ℝ≥0) : Measurable (S r) := by
    have h := (hSraw_meas r).indicator hN_meas.compl
    simpa [S] using h
  have hS_zero : ∀ ω, S 0 ω = 0 := by
    intro ω
    by_cases hω : ω ∈ N
    · simp [S, hω]
    · have hnotbad : ω ∉ bad := fun hb => hω (subset_toMeasurable P₁ bad hb)
      have hnot2 : ω ∉ {ω | Sraw 0 ω ≠ 0} := fun h => hnotbad (Or.inr h)
      have hSraw0 : Sraw 0 ω = 0 := by
        by_contra h
        exact hnot2 h
      simp [S, hω, hSraw0]
  have hS_mono : ∀ ω, Monotone fun r ↦ S r ω := by
    intro ω
    by_cases hω : ω ∈ N
    · simpa [S, hω] using (monotone_const : Monotone fun _ : ℝ≥0 ↦ (0 : ℝ))
    · have hnotbad : ω ∉ bad := fun hb => hω (subset_toMeasurable P₁ bad hb)
      have hgood : (∀ r, T r ω ≠ ⊤) ∧ (Monotone fun r ↦ T r ω) ∧
          IsCadlag fun r ↦ (T r ω).untopD 0 := by
        by_contra h
        exact hnotbad (Or.inl h)
      have hraw_mono : Monotone fun r ↦ Sraw r ω := by
        have hmono_nn : Monotone fun r ↦ (T r ω).untopD 0 := by
          intro a b hab
          have hle : T a ω ≤ T b ω := hgood.2.1 hab
          cases hTa : T a ω with
          | top => exact absurd hTa (hgood.1 a)
          | coe u =>
            cases hTb : T b ω with
            | top => exact absurd hTb (hgood.1 b)
            | coe v =>
              have huv : u ≤ v := by
                have hle' : (↑u : WithTop ℝ≥0) ≤ ↑v := by simpa [hTa, hTb] using hle
                exact (WithTop.coe_le_coe (a := v) (b := u)).mp hle'
              have hua : (T a ω).untopD 0 = u := by rw [hTa, WithTop.untopD_coe]
              have hvb : (T b ω).untopD 0 = v := by rw [hTb, WithTop.untopD_coe]
              change (T a ω).untopD 0 ≤ (T b ω).untopD 0
              rwa [hua, hvb]
        intro a b hab
        exact_mod_cast hmono_nn hab
      simpa [S, hω] using hraw_mono
  have hS_cad : ∀ ω, IsCadlag fun r ↦ S r ω := by
    intro ω
    by_cases hω : ω ∈ N
    · simp [S, hω, IsCadlag.const]
    · have hnotbad : ω ∉ bad := fun hb => hω (subset_toMeasurable P₁ bad hb)
      have hgood : (∀ r, T r ω ≠ ⊤) ∧ (Monotone fun r ↦ T r ω) ∧
          IsCadlag fun r ↦ (T r ω).untopD 0 := by
        by_contra h
        exact hnotbad (Or.inl h)
      have hraw_cad : IsCadlag fun r ↦ Sraw r ω := by
        have h := hgood.2.2.continuous_comp NNReal.continuous_coe
        simpa [Sraw, Function.comp_def] using h
      simpa [S, hω] using hraw_cad
  have hS_eq_ae : ∀ᵐ ω ∂P₁, ∀ r, S r ω = Sraw r ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN_null] with ω hω
    intro r
    simp [S, hω]
  have hS_sub : IsSubordinator S P₁ := by
    refine isSubordinator_congr hSraw_sub (fun t => (hSraw_meas t).aemeasurable) ?_
    filter_upwards [hS_eq_ae] with ω hω r
    exact (hω r).symm
  have hS_stab : IsStrictlyStable S (1 / 2 : ℝ) P₁ := by
    intro r hr
    have h := hSraw_stab r hr
    have hf : Measurable fun ω : Ω₁ ↦ (fun t : ℝ≥0 ↦ S (r * t) ω) :=
      measurable_pi_iff.2 fun t => hS_meas (r * t)
    have hg : Measurable fun ω : Ω₁ ↦ (fun t : ℝ≥0 ↦ (r : ℝ) ^ (1 / 2 : ℝ)⁻¹ * S t ω) :=
      measurable_pi_iff.2 fun t => (hS_meas t).const_mul _
    have hf_eq : (fun ω : Ω₁ ↦ (fun t : ℝ≥0 ↦ S (r * t) ω)) =ᵐ[P₁]
        fun ω : Ω₁ ↦ (fun t : ℝ≥0 ↦ Sraw (r * t) ω) := by
      filter_upwards [hS_eq_ae] with ω hω
      funext t
      exact hω (r * t)
    have hg_eq : (fun ω : Ω₁ ↦ (fun t : ℝ≥0 ↦ (r : ℝ) ^ (1 / 2 : ℝ)⁻¹ * S t ω)) =ᵐ[P₁]
        fun ω : Ω₁ ↦ (fun t : ℝ≥0 ↦ (r : ℝ) ^ (1 / 2 : ℝ)⁻¹ * Sraw t ω) := by
      filter_upwards [hS_eq_ae] with ω hω
      funext t
      rw [hω t]
    exact ((IdentDistrib.of_ae_eq hf.aemeasurable hf_eq).trans h).trans
      (IdentDistrib.of_ae_eq hg.aemeasurable hg_eq).symm
  have hSraw_pos : ∀ᵐ ω ∂P₁, 0 < Sraw 1 ω := by
    filter_upwards [hT_good] with ω hω
    have hpos := firstExitTime_pos_of_continuous (hBc' ω) (hB0' ω)
      (by norm_num : (0 : ℝ≥0) < 1) (hω.1 1)
    exact_mod_cast hpos
  have hS_pos : ∀ᵐ ω ∂P₁, 0 < S 1 ω := by
    filter_upwards [hSraw_pos, measure_eq_zero_iff_ae_notMem.1 hN_null] with ω hpos hnot
    simpa [S, hnot] using hpos
  let Ω : Type := Ω₁ × Ω₁
  let mΩ : MeasurableSpace Ω := m₁.prod m₁
  let Q : Measure Ω := P₁.prod P₁
  have stabExQProb : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  let X : ℝ≥0 → Ω → ℝ := fun t z => S t z.1 - S t z.2
  have hXm (t : ℝ≥0) : Measurable (X t) :=
    ((hS_meas t).comp measurable_fst).sub ((hS_meas t).comp measurable_snd)
  have hX0 : ∀ z, X 0 z = 0 := fun z => by
    simp [X, hS_zero z.1, hS_zero z.2]
  have hXcad : ∀ z, IsCadlag fun t ↦ X t z := fun z => (hS_cad z.1).sub (hS_cad z.2)
  have hXlevy : IsLevyProcess X Q := isLevyProcess_sub_prod hS_meas hS_sub.toIsLevyProcess
  have hXstab : IsStrictlyStable X (1 / 2 : ℝ) Q := isStrictlyStable_sub_prod hS_meas hS_stab
  let 𝓕 : Filtration ℝ≥0 mΩ := Filtration.const ℝ≥0 mΩ le_rfl
  have hAdapted : Adapted 𝓕 X := fun t => hXm t
  have hXjoint : Measurable (Function.uncurry X) := by
    have hY : ∀ t : ℝ≥0, Measurable (fun p : ℝ≥0 × Ω ↦ X t p.2) :=
      fun t => (hXm t).comp measurable_snd
    have hrc : ∀ p : ℝ≥0 × Ω, IsRightContinuous fun t ↦ X t p.2 :=
      fun p => (hXcad p.2).isRightContinuous
    have h := Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous
      (Y := fun t (p : ℝ≥0 × Ω) => X t p.2) hY hrc measurable_fst
    change Measurable fun p : ℝ≥0 × Ω => X p.1 p.2
    exact h
  have hmeasJ : Measurable fun p : ℝ≥0 × Ω ↦ pathJump (fun s ↦ X s p.2) p.1 :=
    measurable_pathJump_of_isCadlag hXjoint hXcad
  let V : ℝ≥0 → Ω → ℝ := fun t z =>
    if 0 ≤ pathJump (fun s ↦ X s z) t then 1 else 0
  have hVmeas : Measurable (Function.uncurry V) := by
    have hset : MeasurableSet {p : ℝ≥0 × Ω | 0 ≤ pathJump (fun s ↦ X s p.2) p.1} :=
      measurableSet_le measurable_const hmeasJ
    have h : Measurable fun p : ℝ≥0 × Ω =>
        if 0 ≤ pathJump (fun s ↦ X s p.2) p.1 then (1 : ℝ) else 0 :=
      Measurable.ite hset measurable_const measurable_const
    change Measurable fun p : ℝ≥0 × Ω =>
      (if 0 ≤ pathJump (fun s ↦ X s p.2) p.1 then (1 : ℝ) else 0)
    exact h
  have hV_pred : IsStronglyPredictable 𝓕 V := by
    unfold IsStronglyPredictable
    change StronglyMeasurable[(Filtration.const ℝ≥0 mΩ le_rfl).predictable] (Function.uncurry V)
    rw [predictable_const_eq_prod _]
    exact hVmeas.stronglyMeasurable
  have hV_nonneg : ∀ t z, 0 ≤ V t z := by
    intro t z
    simp only [V]
    split_ifs <;> norm_num
  let A : Ω → Measure ℝ≥0 := fun z =>
    lebesgueNNReal.withDensity fun t => ENNReal.ofReal (V t z ^ (1 / 2 : ℝ))
  have hA_eq (z : Ω) : A z = lebesgueNNReal := by
    have hcount : {t : ℝ≥0 | pathJump (fun s ↦ X s z) t < 0}.Countable :=
      (countable_setOf_pathJump_ne_zero (hXcad z)).mono (fun t ht => ne_of_lt ht)
    have hae_nonneg : ∀ᵐ t ∂lebesgueNNReal, 0 ≤ pathJump (fun s ↦ X s z) t := by
      rw [ae_iff]
      refine measure_mono_null ?_ (lebesgueNNReal_countable_null hcount)
      intro t ht
      exact lt_of_not_ge ht
    have hae_eq : (fun t : ℝ≥0 ↦ ENNReal.ofReal (V t z ^ (1 / 2 : ℝ))) =ᵐ[lebesgueNNReal] 1 := by
      filter_upwards [hae_nonneg] with t ht
      have hV1 : V t z = 1 := by simp [V, ht]
      rw [hV1]
      simp
    have h := withDensity_congr_ae (μ := lebesgueNNReal) hae_eq
    rw [withDensity_one] at h
    exact h
  have hAfin : ∀ᵐ z ∂Q, ∀ t, A z (Set.Ioc 0 t) < ∞ := by
    filter_upwards with z t
    rw [hA_eq z, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0 t]
    simp
  have hAunbdd : ∀ᵐ z ∂Q, A z Set.univ = ∞ := by
    filter_upwards with z
    rw [hA_eq z, lebesgueNNReal_univ]
  have hX_var (z : Ω) : LocallyBoundedVariationOn (fun t ↦ X t z) Set.univ := by
    have h1 : LocallyBoundedVariationOn (fun t ↦ S t z.1) Set.univ :=
      Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone (hS_mono z.1)
    have h2 : LocallyBoundedVariationOn (fun t ↦ S t z.2) Set.univ :=
      Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone (hS_mono z.2)
    exact Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_sub h1 h2
  have hmeasJ_z (z : Ω) : Measurable fun s : ℝ≥0 ↦ pathJump (fun u ↦ X u z) s := by
    have hm : Measurable fun s : ℝ≥0 ↦ (s, z) := measurable_id.prodMk measurable_const
    simpa only [Function.comp_def] using hmeasJ.comp hm
  have hV_int : ∀ᵐ z ∂Q, ∀ t,
      IntegrableOn (fun s ↦ V s z) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ X s z) := by
    refine ae_of_all _ fun z t => ?_
    exact integrableOn_V_pathVariationMeasure (hmeasJ_z z) t
  have hnotID : ¬ IdentDistrib
      (fun z s ↦ finiteVariationIntegral V X (Measure.inverseClock (A z) s) z)
      (fun z s ↦ X s z) Q Q := by
    intro hID
    have hY_eq (z : Ω) (s : ℝ≥0) :
        finiteVariationIntegral V X (Measure.inverseClock (A z) s) z =
          X s z + negativeJumpPart (fun r ↦ X r z) s := by
      rw [finiteVariationIntegral, hA_eq z, inverseClock_lebesgueNNReal]
      simpa [V] using pathIntegral_eq_add_negativeJumpPart (hX_var z) (hXcad z).isRightContinuous
        (hX0 z) (hmeasJ_z z) s
    let R : Ω → ℝ := fun z => negativeJumpPart (fun r ↦ X r z) 1
    have hID1 : IdentDistrib (fun z ↦ finiteVariationIntegral V X (Measure.inverseClock (A z) 1) z)
        (fun z ↦ X 1 z) Q Q :=
      hID.comp (measurable_pi_apply (1 : ℝ≥0))
    have hfuneq : (fun z ↦ finiteVariationIntegral V X (Measure.inverseClock (A z) 1) z) =
        fun z ↦ X 1 z + R z := by
      funext z
      exact hY_eq z 1
    rw [hfuneq] at hID1
    let X1 : Ω → ℝ := fun z => X 1 z
    have hR_nonneg : ∀ z, 0 ≤ R z := by
      intro z
      unfold R negativeJumpPart
      exact tsum_nonneg fun s => by
        split_ifs with h
        · linarith
        · exact le_rfl
    have hID_arctan : IdentDistrib (fun z ↦ Real.arctan (X1 z + R z))
        (fun z ↦ Real.arctan (X1 z)) Q Q :=
      hID1.comp Real.continuous_arctan.measurable
    have hint_arctan : Integrable (fun z ↦ Real.arctan (X1 z)) Q := by
      refine Integrable.of_bound (C := Real.pi / 2) ?_ (ae_of_all _ fun z => ?_)
      · exact (Real.continuous_arctan.measurable.comp_aemeasurable
          hID1.aemeasurable_snd).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        exact le_of_lt (abs_lt.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan (X1 z)],
          Real.arctan_lt_pi_div_two (X1 z)⟩)
    have hint_arctan_add : Integrable (fun z ↦ Real.arctan (X1 z + R z)) Q := by
      refine Integrable.of_bound (C := Real.pi / 2) ?_ (ae_of_all _ fun z => ?_)
      · exact (Real.continuous_arctan.measurable.comp_aemeasurable
          hID1.aemeasurable_fst).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        exact le_of_lt (abs_lt.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan (X1 z + R z)],
          Real.arctan_lt_pi_div_two (X1 z + R z)⟩)
    have hint_eq : ∫ z, Real.arctan (X1 z + R z) ∂Q = ∫ z, Real.arctan (X1 z) ∂Q :=
      hID_arctan.integral_eq
    have hR_zero : R =ᵐ[Q] 0 := by
      have hle : (fun z ↦ Real.arctan (X1 z)) ≤ᵐ[Q] (fun z ↦ Real.arctan (X1 z + R z)) :=
        ae_of_all _ fun z => Real.arctan_mono (by linarith [hR_nonneg z])
      have heq : (fun z ↦ Real.arctan (X1 z)) =ᵐ[Q] (fun z ↦ Real.arctan (X1 z + R z)) :=
        (integral_eq_iff_of_ae_le hint_arctan hint_arctan_add hle).mp hint_eq.symm
      filter_upwards [heq] with z hz
      have hz' : X1 z = X1 z + R z := Real.arctan_inj.mp hz
      have h0 : X1 z + 0 = X1 z + R z := by simpa using hz'.symm
      exact (add_left_cancel h0).symm
    have hno_neg : ∀ᵐ z ∂Q, ∀ s, 0 < s → s ≤ 1 → 0 ≤ pathJump (fun r ↦ X r z) s := by
      filter_upwards [hR_zero] with z hz s hs0 hs1
      exact nonneg_pathJump_of_negativeJumpPart_eq_zero (hX_var z) (hXcad z).isRightContinuous hz hs1
    have hswap_mp : MeasurePreserving (Prod.swap : Ω → Ω) Q Q := by
      dsimp [Q]
      exact Measure.measurePreserving_swap
    have hR_swap_zero : ∀ᵐ z ∂Q, R (Prod.swap z) = 0 := by
      exact hswap_mp.quasiMeasurePreserving.ae hR_zero
    have hR_neg_zero : ∀ᵐ z ∂Q, negativeJumpPart (fun r ↦ -X r z) 1 = 0 := by
      filter_upwards [hR_swap_zero] with z hz
      have hfun : (fun r : ℝ≥0 ↦ X r (Prod.swap z)) = fun r ↦ -X r z := by
        funext r
        simp [X]
      change negativeJumpPart (fun r : ℝ≥0 ↦ X r (Prod.swap z)) 1 = 0 at hz
      rwa [hfun] at hz
    have hneg_var (z : Ω) : LocallyBoundedVariationOn (fun r ↦ -X r z) Set.univ := by
      have h1 : LocallyBoundedVariationOn (fun r ↦ S r z.2) Set.univ :=
        Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone (hS_mono z.2)
      have h2 : LocallyBoundedVariationOn (fun r ↦ S r z.1) Set.univ :=
        Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone (hS_mono z.1)
      have h := Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_sub h1 h2
      convert h using 1
      ext r
      simp [X]
    have hneg_cad (z : Ω) : IsCadlag fun r ↦ -X r z := by
      have h := (hXcad z).const_smul (-1 : ℝ)
      convert h using 1
      funext r
      simp
    have hno_pos : ∀ᵐ z ∂Q, ∀ s, 0 < s → s ≤ 1 → 0 ≤ pathJump (fun r ↦ -X r z) s := by
      filter_upwards [hR_neg_zero] with z hz s hs0 hs1
      exact nonneg_pathJump_of_negativeJumpPart_eq_zero (hneg_var z) (hneg_cad z).isRightContinuous hz hs1
    have hzero_jump : ∀ᵐ z ∂Q, ∀ s, 0 < s → s ≤ 1 → pathJump (fun r ↦ X r z) s = 0 := by
      filter_upwards [hno_neg, hno_pos] with z hzn hzp s hs0 hs1
      have h1 := hzn s hs0 hs1
      have h2 := hzp s hs0 hs1
      rw [pathJump_neg_of_isCadlag (hXcad z) s] at h2
      linarith
    let Z : ℝ≥0 → Ω → ℝ := fun t z => X (min t 1) z
    have hZm : ∀ t, Measurable (Z t) := fun t => hXm (min t 1)
    have hZ0 : ∀ᵐ z ∂Q, Z 0 z = 0 :=
      ae_of_all _ fun z => by simp [Z, hX0 z]
    have hZcont : ∀ᵐ z ∂Q, Continuous fun t ↦ Z t z := by
      filter_upwards [hzero_jump] with z hz
      have hcadZ : IsCadlag fun t : ℝ≥0 ↦ Z t z := Kallenberg.Internal.Feller.isCadlag_min_const (hXcad z) 1
      have hjumpZ : ∀ t : ℝ≥0, pathJump (fun u : ℝ≥0 ↦ Z u z) t = 0 := by
        intro t
        change pathJump (fun u : ℝ≥0 ↦ X (min u 1) z) t = 0
        rw [pathJump_clamp_one (hXcad z) t]
        by_cases ht : t ∈ Set.Ioc 0 1
        · simp [ht, hz t ht.1 ht.2]
        · simp [ht]
      exact continuous_of_isCadlag_of_pathJump_eq_zero hcadZ hjumpZ
    have hZindep : HasIndepIncrements Z Q := by
      intro n t ht
      have h := hXlevy.hasIndepIncrements n (fun i ↦ min (t i) 1)
        (fun i j hij ↦ min_le_min (ht hij) le_rfl)
      refine h.congr fun i => ?_
      filter_upwards with z
      rfl
    have hX1_memLp : MemLp X1 2 Q := by
      have h := Kallenberg.Internal.Brownian.hasGaussianLaw_sub_of_hasIndepIncrements hZm hZcont hZindep
        (by norm_num : (0 : ℝ≥0) ≤ 1)
      have h' : HasGaussianLaw X1 Q := by
        refine h.congr ?_
        filter_upwards [hZ0] with z hz
        simp [Z, X1, hz]
      exact h'.memLp_two
    have hXh_memLp : MemLp (fun z ↦ X (1 / 2 : ℝ≥0) z) 2 Q := by
      have h := Kallenberg.Internal.Brownian.hasGaussianLaw_sub_of_hasIndepIncrements hZm hZcont hZindep
        (by norm_num : (0 : ℝ≥0) ≤ 1 / 2)
      have h' : HasGaussianLaw (fun z ↦ X (1 / 2 : ℝ≥0) z) Q := by
        refine h.congr ?_
        filter_upwards [hZ0] with z hz
        simp [Z, hz]
      exact h'.memLp_two
    let Xh : Ω → ℝ := fun z => X (1 / 2 : ℝ≥0) z
    let D : Ω → ℝ := fun z => X 1 z - X (1 / 2 : ℝ≥0) z
    have hXh_memLp' : MemLp Xh 2 Q := hXh_memLp
    have hD_memLp : MemLp D 2 Q := hX1_memLp.sub hXh_memLp'
    have hX0_ae : ∀ᵐ z ∂Q, X 0 z = 0 := ae_of_all _ hX0
    have h_ind : Xh ⟂ᵢ[Q] D := by
      have h := hXlevy.hasIndepIncrements.indepFun_eval_sub (r := 0) (s := (1 / 2 : ℝ≥0)) (t := 1)
        (show (0 : ℝ≥0) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num) hX0_ae
      change (fun z : Ω ↦ X (1 / 2 : ℝ≥0) z) ⟂ᵢ[Q]
        (fun z : Ω ↦ X 1 z - X (1 / 2 : ℝ≥0) z) at h
      exact h
    have hvar_split : Var[X1; Q] = Var[Xh; Q] + Var[D; Q] := by
      have hv := h_ind.variance_add hXh_memLp' hD_memLp
      have hfun : Xh + D = X1 := by
        funext z
        simp only [Pi.add_apply, Xh, D, X1]
        ring
      rwa [hfun] at hv
    have hstat := hXlevy.hasStationaryIncrements 0 (1 / 2 : ℝ≥0) (1 / 2 : ℝ≥0)
    have hstat' : IdentDistrib (fun z ↦ X (1 / 2 : ℝ≥0) z - X 0 z) D Q Q := by
      have hhalfsum : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
      simpa [zero_add, hhalfsum, D] using hstat
    have hstat_half : IdentDistrib Xh D Q Q := by
      refine (IdentDistrib.of_ae_eq (hXm (1 / 2)).aemeasurable ?_).trans hstat'
      filter_upwards [hX0_ae] with z hz
      simp [hz]
    have hvarD_eq : Var[D; Q] = Var[Xh; Q] :=
      hstat_half.variance_eq.symm
    have hvar2 : Var[X1; Q] = 2 * Var[Xh; Q] := by
      rw [hvar_split, hvarD_eq]
      ring
    have hstab_half : IdentDistrib X1 (fun z ↦ 4 * Xh z) Q Q := by
      have h := hXstab 2 (by norm_num)
      have h := h.comp (measurable_pi_apply (1 / 2 : ℝ≥0))
      have h4 : (2 : ℝ) ^ ((1 / 2 : ℝ)⁻¹) = 4 := by
        rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, Real.rpow_two]
        norm_num
      simpa [Function.comp_def, X1, Xh, h4, Real.rpow_two,
        show (2 : ℝ≥0) * (1 / 2 : ℝ≥0) = 1 by norm_num,
        show (2 : ℝ) ^ 2 = 4 by norm_num] using h
    have hvar16 : Var[X1; Q] = 16 * Var[Xh; Q] := by
      rw [hstab_half.variance_eq, variance_const_mul]
      norm_num
    have hv0 : Var[Xh; Q] = 0 := by
      have h := hvar2.symm.trans hvar16
      linarith
    have hVarX1 : Var[X1; Q] = 0 := by
      rw [hvar2, hv0]
      ring
    have hX1_ae_const : X1 =ᵐ[Q] fun _ ↦ Q[X1] :=
      ae_eq_integral_of_variance_eq_zero hX1_memLp hVarX1
    have hX1_map_neg : Q.map (fun z ↦ -X1 z) = Q.map X1 := by
      have hcomp : X1 ∘ Prod.swap = fun z ↦ -X1 z := by
        funext z
        simp only [Function.comp_apply, Prod.swap, X1, X]
        ring
      calc
        Q.map (fun z ↦ -X1 z) = Q.map (X1 ∘ Prod.swap) := by rw [hcomp]
        _ = (Q.map Prod.swap).map X1 := by
              rw [← Measure.map_map (hXm 1) measurable_swap]
        _ = Q.map X1 := by rw [hswap_mp.map_eq]
    have hX1m : Measurable X1 := by simpa [X1] using hXm 1
    have hnegm : Measurable fun z ↦ -X1 z := by
      change Measurable (-X1)
      exact (hXm 1).neg
    have hX1_neg : IdentDistrib (fun z ↦ -X1 z) X1 Q Q :=
      { aemeasurable_fst := hnegm.aemeasurable
        aemeasurable_snd := hX1m.aemeasurable
        map_eq := hX1_map_neg }
    have hmean : ∫ z, X1 z ∂Q = 0 := by
      have h := hX1_neg.integral_eq
      rw [integral_neg] at h
      linarith
    have hX1_zero : X1 =ᵐ[Q] 0 := by
      filter_upwards [hX1_ae_const] with z hz
      simpa [hmean] using hz
    have hS1_const : ∃ c, ∀ᵐ ω ∂P₁, S 1 ω = c := by
      let f : Ω₁ → ℝ := fun ω => S 1 ω
      have hf : Measurable f := hS_meas 1
      have hset : MeasurableSet {z : Ω | f z.1 = f z.2} :=
        measurableSet_eq_fun (hf.comp measurable_fst) (hf.comp measurable_snd)
      have hae_prod : ∀ᵐ z ∂Q, f z.1 = f z.2 := by
        filter_upwards [hX1_zero] with z hz
        have hz' : f z.1 - f z.2 = 0 := by simpa [X1, X, f] using hz
        linarith
      have hae_ae : ∀ᵐ x ∂P₁, ∀ᵐ y ∂P₁, f x = f y :=
        (Measure.ae_prod_iff_ae_ae (p := fun z : Ω => f z.1 = f z.2) hset).mp hae_prod
      obtain ⟨y₀, hy₀⟩ := hae_ae.exists
      exact ⟨f y₀, by filter_upwards [hy₀] with y hy; exact hy.symm⟩
    exact (not_exists_ae_eq_const_of_isSubordinator_strictlyStable hS_sub hS_stab hS_pos) hS1_const
  refine ⟨Ω, mΩ, Q, 𝓕, X, V, (1 / 2 : ℝ), A, stabExQProb, by norm_num, by norm_num, hXlevy,
    hAdapted, ae_of_all _ hXcad, hXstab, hV_nonneg, hV_pred, fun z => rfl, hAfin, hAunbdd,
    hV_int, hnotID⟩
