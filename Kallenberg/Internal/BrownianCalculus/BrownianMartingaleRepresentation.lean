/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.BrownianIntegralRepresentation
public import Kallenberg.Internal.StochasticCalculus.MartingaleTerminalValues
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.MeasureTheory.Measure.Prod
public import Kallenberg.Internal.BrownianCalculus.ZeroIntegrator

/-! # Auxiliary results

Local martingales of a Brownian filtration are continuous and are stochastic integrals.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Representation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {d : ℕ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- A centered square-integrable terminal variable closes a continuous square-integrable martingale.
-/
private lemma exists_l2BoundedContinuousMartingale_of_memLp
    (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {ξ : Ω → ℝ} (hξm : AEStronglyMeasurable[⨆ t, 𝓕 t] ξ P) (hξ : MemLp ξ 2 P)
    (hξ0 : ∫ ω, ξ ω ∂P = 0) :
    ∃ N : ℝ≥0 → Ω → ℝ, IsL2BoundedContinuousMartingale 𝓕 P N ∧
      ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω)) := by
  obtain ⟨hc, hrc, hBF⟩ := isRightContinuous_of_isCompleteInducedFiltration hB h𝓕
  let _ : 𝓕.IsRightContinuous := hrc
  obtain ⟨hW, hWW⟩ := isCovariation_coord_of_isFiltrationBrownianVec hc hBF
  obtain ⟨V, hV, J, hJ, hl⟩ :=
    (exists_isTerminalIntegral_and_unique_of_memLp hB h𝓕 hξm hξ hξ0).1
  refine ⟨fun t ω ↦ ∑ k, J k t ω,
    (isL2BoundedContinuousMartingale_sum_isStochasticIntegral hc hWW hJ hV).1, hl⟩

/-- Any square-integrable terminal variable closes a continuous martingale. -/
private lemma exists_continuousMartingale_of_memLp
    (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {ξ : Ω → ℝ} (hξm : AEStronglyMeasurable[⨆ t, 𝓕 t] ξ P) (hξ : MemLp ξ 2 P) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N 𝓕 P ∧ (∀ᵐ ω ∂P, Continuous fun t ↦ N t ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω))) ∧
      ∀ t, N t =ᵐ[P] P[ξ | 𝓕 t] := by
  let η : Ω → ℝ := fun ω ↦ ξ ω - ∫ x, ξ x ∂P
  have hηm : AEStronglyMeasurable[⨆ t, 𝓕 t] η P := hξm.sub aestronglyMeasurable_const
  have hη : MemLp η 2 P := hξ.sub (memLp_const _)
  have hη0 : ∫ ω, η ω ∂P = 0 := by
    rw [integral_sub (hξ.integrable (by norm_num)) (integrable_const _), integral_const]
    simp
  obtain ⟨N, hN, hlim⟩ := exists_l2BoundedContinuousMartingale_of_memLp hB h𝓕 hηm hη hη0
  refine ⟨fun t ω ↦ (∫ x, ξ x ∂P) + N t ω, ?_, ?_, ?_, ?_⟩
  · change Martingale ((fun _ : ℝ≥0 ↦ fun _ : Ω ↦ ∫ x, ξ x ∂P) + N) 𝓕 P
    exact (martingale_const 𝓕 P (∫ x, ξ x ∂P)).add hN.martingale
  · filter_upwards [hN.continuous] with ω hω
    exact continuous_const.add hω
  · filter_upwards [hlim] with ω hω
    convert tendsto_const_nhds.add hω using 1
    simp [η]
  · intro t
    have hcond := Kallenberg.Internal.StochasticCalculus.IsL2BoundedContinuousMartingale.condExp_eq hN hlim t
    have hadd := condExp_add (μ := P) (f := fun _ : Ω ↦ ∫ x, ξ x ∂P) (g := η)
      (integrable_const _) (hη.integrable (by norm_num)) (𝓕 t)
    have hconst := condExp_const (μ := P) (m := 𝓕 t) (𝓕.le t) (∫ x, ξ x ∂P)
    have hfun : (fun _ : Ω ↦ ∫ x, ξ x ∂P) + η = ξ := by
      funext ω
      simp [η]
    rw [hfun] at hadd
    filter_upwards [hcond, hadd] with ω h1 h2
    rw [h2, Pi.add_apply, congrFun hconst ω, ← h1]

/-- An integrable variable measurable for the terminal filtration has simple square-integrable
approximations with arbitrarily small `L¹` error. -/
private lemma exists_simple_approximation_of_integrable
    {ζ : Ω → ℝ} (hζm : AEStronglyMeasurable[⨆ t, 𝓕 t] ζ P) (hζ : Integrable ζ P)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ξ : Ω → ℝ, AEStronglyMeasurable[⨆ t, 𝓕 t] ξ P ∧ MemLp ξ 2 P ∧
      eLpNorm (ζ - ξ) 1 P < ε := by
  let mTerm : MeasurableSpace Ω := ⨆ t, 𝓕 t
  have hle : mTerm ≤ m := iSup_le fun t ↦ 𝓕.le t
  let z : Ω → ℝ := hζm.mk ζ
  have hz : StronglyMeasurable[mTerm] z := hζm.stronglyMeasurable_mk
  have hzz : z =ᵐ[P] ζ := hζm.ae_eq_mk.symm
  have hzi : Integrable z P := hζ.congr hzz.symm
  have hz1 : MemLp z 1 (P.trim hle) := memLp_one_iff_integrable.2 (hzi.trim hle hz)
  obtain ⟨g, hg, hg1⟩ := hz1.exists_simpleFunc_eLpNorm_sub_lt (by norm_num) hε
  have hg' : eLpNorm (z - (g : Ω → ℝ)) 1 P < ε := by
    rwa [eLpNorm_trim hle (hz.sub g.stronglyMeasurable)] at hg
  obtain ⟨C, hC⟩ := g.finite_range.isBounded.exists_norm_le
  have hgm : @Measurable Ω ℝ m _ (g : Ω → ℝ) :=
    @Measurable.mono Ω ℝ mTerm m _ _ (g : Ω → ℝ) g.measurable hle le_rfl
  have hg2 : MemLp (m0 := m) (g : Ω → ℝ) 2 P := by
    refine MemLp.of_bound hgm.aestronglyMeasurable C (.of_forall fun ω ↦ ?_)
    exact hC (g ω) ⟨ω, rfl⟩
  refine ⟨g, g.measurable.aestronglyMeasurable, hg2, ?_⟩
  have heq : ζ - (g : Ω → ℝ) =ᵐ[P] z - (g : Ω → ℝ) := hzz.symm.sub EventuallyEq.rfl
  rw [eLpNorm_congr_ae heq]
  exact hg'

/-- Doob's weak `L¹` bound on rational times for a martingale closed by one variable. -/
private lemma measure_iSup_rat_le_of_martingale
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X 𝓕 P) {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    (hclosed : ∀ t, X t =ᵐ[P] P[ξ | 𝓕 t]) (r : ℝ≥0) :
    (r : ℝ≥0∞) * P {ω | (r : ℝ≥0∞) ≤ ⨆ q : ℚ≥0, ‖X (q : ℝ≥0) ω‖ₑ} ≤
      3 * ∫⁻ ω, ‖ξ ω‖ₑ ∂P := by
  let 𝓕ℚ : Filtration ℚ≥0 m :=
    { seq := fun q ↦ 𝓕 (q : ℝ≥0)
      mono' := fun a b hab ↦ 𝓕.mono (by exact_mod_cast hab)
      le' := fun q ↦ 𝓕.le (q : ℝ≥0) }
  let Xℚ : ℚ≥0 → Ω → ℝ := fun q ↦ X (q : ℝ≥0)
  have hXℚ : Martingale Xℚ 𝓕ℚ P := by
    refine ⟨fun q ↦ hX.stronglyAdapted (q : ℝ≥0), fun a b hab ↦ ?_⟩
    exact hX.condExp_ae_eq (by exact_mod_cast hab)
  have hmax := Kallenberg.mul_measure_iSup_enorm_ge_le (𝓕 := 𝓕ℚ) hXℚ.submartingale r
  have hbound (q : ℚ≥0) : ∫⁻ ω, ‖Xℚ q ω‖ₑ ∂P ≤ ∫⁻ ω, ‖ξ ω‖ₑ ∂P := by
    have hm : AEStronglyMeasurable (Xℚ q) P := (hXℚ.stronglyAdapted q).mono (𝓕ℚ.le q) |>.aestronglyMeasurable
    rw [← eLpNorm_one_eq_lintegral_enorm hm, ← eLpNorm_one_eq_lintegral_enorm hξ.aestronglyMeasurable]
    calc
      eLpNorm (Xℚ q) 1 P = eLpNorm (P[ξ | 𝓕 (q : ℝ≥0)]) 1 P := eLpNorm_congr_ae (hclosed (q : ℝ≥0))
      _ ≤ eLpNorm ξ 1 P := eLpNorm_condExp_le_eLpNorm _ le_rfl
  refine hmax.trans ?_
  gcongr
  exact iSup_le hbound

/-- Cancellation of a geometric factor in the weak `L¹` estimate. -/
private lemma geom_div_bound (k : ℕ) (a : ℝ≥0∞) (h : (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) * a ≤
      3 * (((4 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞)) :
    a ≤ 3 * (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := by
  have h2 : ((2 : ℝ≥0) ^ k : ℝ≥0∞) * (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) = 1 := by
    push_cast
    rw [← mul_pow]
    rw [show (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 from ENNReal.mul_inv_cancel (by norm_num) (by simp)]
    simp
  have hbaseNN : (2 : ℝ≥0) * (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ := by
    field_simp
    norm_num
  have hbase : (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    have hc := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hbaseNN
    simpa only [ENNReal.coe_mul, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using hc
  have hpow : ((2 : ℝ≥0) ^ k : ℝ≥0∞) * (((4 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) =
      (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    rw [← mul_pow, hbase]
  calc
    a = 1 * a := (one_mul _).symm
    _ = (((2 : ℝ≥0) ^ k : ℝ≥0∞) * (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞)) * a := by rw [h2]
    _ = ((2 : ℝ≥0) ^ k : ℝ≥0∞) * ((((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) * a) := by rw [mul_assoc]
    _ ≤ ((2 : ℝ≥0) ^ k : ℝ≥0∞) * (3 * (((4 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞)) := by gcongr
    _ = 3 * (((2 : ℝ≥0) ^ k : ℝ≥0∞) * (((4 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞)) := by ac_rfl
    _ = 3 * (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := by rw [hpow]

/-- A fast sequence of closed martingales is eventually small uniformly on rational times. -/
private lemma ae_eventually_iSup_rat_le_of_martingale
    {X : ℕ → ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ}
    (hX : ∀ n, Martingale (X n) 𝓕 P) (hξ : ∀ n, Integrable (ξ n) P)
    (hclosed : ∀ n t, X n t =ᵐ[P] P[ξ n | 𝓕 t])
    (hfast : ∀ n, eLpNorm (ξ n) 1 P ≤ (((4 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞)) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ n ≥ K, ∀ q : ℚ≥0,
      ‖X n (q : ℝ≥0) ω‖ₑ ≤ (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) := by
  let S : ℕ → Set Ω := fun n ↦
    {ω | (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) ≤ ⨆ q : ℚ≥0, ‖X n (q : ℝ≥0) ω‖ₑ}
  have hmeasure (n : ℕ) : P (S n) ≤ 3 * (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) := by
    have hb := measure_iSup_rat_le_of_martingale (hX n) (hξ n) (hclosed n) ((2 : ℝ≥0)⁻¹ ^ n)
    have hb' : (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) * P (S n) ≤
        3 * (((4 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) := by
      rw [← eLpNorm_one_eq_lintegral_enorm (hξ n).aestronglyMeasurable] at hb
      exact hb.trans (by gcongr; exact hfast n)
    exact geom_div_bound n (P (S n)) hb'
  have hsum : ∑' n, P (S n) ≠ ∞ := by
    have hle : ∑' n, P (S n) ≤ ∑' n, 3 * (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.tsum_le_tsum hmeasure
    have hgeom : ∑' n : ℕ, (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) = 2 := by
      have hcoe : (fun n : ℕ => (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞)) =
          fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ n := by
        funext n
        push_cast
        rfl
      rw [hcoe]
      exact ENNReal.tsum_geometric_two
    have hfin : (∑' n : ℕ, 3 * (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞)) ≠ ∞ := by
      rw [ENNReal.tsum_mul_left, hgeom]
      norm_num
    exact ne_top_of_le_ne_top hfin hle
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  rw [eventually_atTop] at hω
  obtain ⟨K, hK⟩ := hω
  refine ⟨K, fun n hn q ↦ ?_⟩
  have hnot : ¬ (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) ≤
      ⨆ q : ℚ≥0, ‖X n (q : ℝ≥0) ω‖ₑ := hK n hn
  exact (le_iSup (fun q : ℚ≥0 => ‖X n (q : ℝ≥0) ω‖ₑ) q).trans (lt_of_not_ge hnot).le

/-- A right-continuous martingale is continuous on every deterministic bounded horizon. -/
private lemma ae_continuousOn_Iic_of_martingale
    (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω) (Set.Iic T) := by
  obtain ⟨hc, hrcF, hBF⟩ := isRightContinuous_of_isCompleteInducedFiltration hB h𝓕
  let _ : 𝓕.IsRightContinuous := hrcF
  have hζm : AEStronglyMeasurable[⨆ t, 𝓕 t] (M T) P :=
    (hM.stronglyAdapted T).mono (le_iSup (fun t ↦ (𝓕 t : MeasurableSpace Ω)) T) |>.aestronglyMeasurable
  choose ξ hξm hξ2 herr using fun n : ℕ ↦ exists_simple_approximation_of_integrable hζm (hM.integrable T)
    (ε := (((4 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞)) (by positivity)
  choose N hNmart hNcont hNlim hNcond using fun n ↦
    exists_continuousMartingale_of_memLp hB h𝓕 (hξm n) (hξ2 n)
  let D : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦
    stoppedProcess M (fun _ ↦ (T : WithTop ℝ≥0)) t ω -
      stoppedProcess (N n) (fun _ ↦ (T : WithTop ℝ≥0)) t ω
  let η : ℕ → Ω → ℝ := fun n ↦ M T - N n T
  have hDmart (n : ℕ) : Martingale (D n) 𝓕 P := by
    have hMs := martingale_stoppedProcess_of_rc hc hM hrc (isStoppingTime_const 𝓕 T)
    have hNs := martingale_stoppedProcess_of_rc hc (hNmart n)
      ((hNcont n).mono fun ω hω ↦ hω.isRightContinuous) (isStoppingTime_const 𝓕 T)
    exact hMs.sub hNs
  have hηint (n : ℕ) : Integrable (η n) P := (hM.integrable T).sub ((hNmart n).integrable T)
  have hηstrong (n : ℕ) : StronglyMeasurable[𝓕 T] (η n) :=
    (hM.stronglyAdapted T).sub ((hNmart n).stronglyAdapted T)
  have hclosed (n : ℕ) (t : ℝ≥0) : D n t =ᵐ[P] P[η n | 𝓕 t] := by
    by_cases ht : t ≤ T
    · have hsm : stoppedProcess M (fun _ ↦ (T : WithTop ℝ≥0)) t = M t := by
        funext ω
        exact stoppedProcess_eq_of_le (WithTop.coe_le_coe.2 ht)
      have hsn : stoppedProcess (N n) (fun _ ↦ (T : WithTop ℝ≥0)) t = N n t := by
        funext ω
        exact stoppedProcess_eq_of_le (WithTop.coe_le_coe.2 ht)
      change D n t =ᵐ[P] _
      rw [show D n t = M t - N n t from by
        funext ω; dsimp [D]
        exact congrArg₂ (· - ·) (stoppedProcess_eq_of_le (WithTop.coe_le_coe.2 ht))
          (stoppedProcess_eq_of_le (WithTop.coe_le_coe.2 ht))]
      have hmc := (hM.condExp_ae_eq ht).symm
      have hnc := ((hNmart n).condExp_ae_eq ht).symm
      have hsub := condExp_sub (hM.integrable T) ((hNmart n).integrable T) (𝓕 t)
      filter_upwards [hmc, hnc, hsub] with ω h1 h2 h3
      change M t ω - N n t ω = P[η n | 𝓕 t] ω
      rw [h1, h2]
      simpa only [η, Pi.sub_apply] using h3.symm
    · have hTt : T ≤ t := le_of_not_ge ht
      have hsm : stoppedProcess M (fun _ ↦ (T : WithTop ℝ≥0)) t = M T := by
        funext ω
        exact stoppedProcess_eq_of_ge (WithTop.coe_le_coe.2 hTt)
      have hsn : stoppedProcess (N n) (fun _ ↦ (T : WithTop ℝ≥0)) t = N n T := by
        funext ω
        exact stoppedProcess_eq_of_ge (WithTop.coe_le_coe.2 hTt)
      change D n t =ᵐ[P] _
      rw [show D n t = η n from by
        funext ω; dsimp [D]
        exact congrArg₂ (· - ·) (stoppedProcess_eq_of_ge (WithTop.coe_le_coe.2 hTt))
          (stoppedProcess_eq_of_ge (WithTop.coe_le_coe.2 hTt))]
      rw [condExp_of_stronglyMeasurable (𝓕.le t) ((hηstrong n).mono (𝓕.mono hTt)) (hηint n)]
  have hfast (n : ℕ) : eLpNorm (η n) 1 P ≤ (((4 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) := by
    have hmc := hM.condExp_ae_eq (le_refl T)
    have hsub := condExp_sub (hM.integrable T) ((hξ2 n).integrable (by norm_num)) (𝓕 T)
    have hηce : η n =ᵐ[P] P[M T - ξ n | 𝓕 T] := by
      filter_upwards [hmc, hNcond n T, hsub] with ω h1 h2 h3
      change M T ω - N n T ω = P[M T - ξ n | 𝓕 T] ω
      rw [← h1, h2]
      simpa only [η, Pi.sub_apply] using h3.symm
    calc
      eLpNorm (η n) 1 P = eLpNorm (P[M T - ξ n | 𝓕 T]) 1 P := eLpNorm_congr_ae hηce
      _ ≤ eLpNorm (M T - ξ n) 1 P := eLpNorm_condExp_le_eLpNorm _ le_rfl
      _ ≤ (((4 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) := (herr n).le
  have hrat := ae_eventually_iSup_rat_le_of_martingale hDmart hηint hclosed hfast
  have hDrc : ∀ᵐ ω ∂P, ∀ n, IsRightContinuous fun t ↦ D n t ω := by
    filter_upwards [hrc, ae_all_iff.2 hNcont] with ω hMω hNω n
    exact (isRightContinuous_stoppedProcess hMω _).continuous_comp₂ (φ := fun x y ↦ x - y)
      (continuous_stoppedProcess (hNω n) _).isRightContinuous continuous_sub
  filter_upwards [hrat, hDrc, ae_all_iff.2 hNcont] with ω ⟨K, hK⟩ hDω hNω
  have hunif : TendstoUniformlyOn (fun n t ↦ N n t ω) (fun t ↦ M t ω) atTop (Set.Iic T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hgeo : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hgeo.eventually (Iio_mem_nhds hε))
    refine eventually_atTop.2 ⟨max K N₀, fun n hn t ht ↦ ?_⟩
    have hb : ‖D n t ω‖ₑ ≤ (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) := by
      calc
        ‖D n t ω‖ₑ ≤ totalSup (D n) ω := le_iSup (fun s : ℝ≥0 ↦ ‖D n s ω‖ₑ) t
        _ = ⨆ q : ℚ≥0, ‖D n (q : ℝ≥0) ω‖ₑ := totalSup_eq_iSup_rat (D n) ω (hDω n)
        _ ≤ (((2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) := iSup_le (hK n ((le_max_left _ _).trans hn))
    have hbR : ‖D n t ω‖ ≤ (2 : ℝ)⁻¹ ^ n := by exact_mod_cast hb
    have hstopM : stoppedProcess M (fun _ ↦ (T : WithTop ℝ≥0)) t ω = M t ω :=
      stoppedProcess_eq_of_le (WithTop.coe_le_coe.2 ht)
    have hstopN : stoppedProcess (N n) (fun _ ↦ (T : WithTop ℝ≥0)) t ω = N n t ω :=
      stoppedProcess_eq_of_le (WithTop.coe_le_coe.2 ht)
    rw [dist_eq_norm]
    change ‖M t ω - N n t ω‖ < ε
    rw [← hstopM, ← hstopN]
    exact hbR.trans_lt (hN₀ n ((le_max_right _ _).trans hn))
  exact hunif.continuousOn (.of_forall fun n ↦ (hNω n).continuousOn)

/-- A right-continuous martingale of a complete Brownian filtration has continuous paths. -/
private lemma ae_continuous_of_martingale
    (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω := by
  have h := ae_all_iff.2 fun n : ℕ ↦ ae_continuousOn_Iic_of_martingale hB h𝓕 hM hrc (n : ℝ≥0)
  filter_upwards [h] with ω hω
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact (hω n).continuousAt (Iic_mem_nhds hn)

/-- [kallenberg2021], Theorem 19.11: a right-continuous local martingale of a complete Brownian
filtration has continuous paths. -/
theorem ae_continuous_of_isLocalMartingale_of_isCompleteInducedFiltration
    (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω := by
  obtain ⟨τ, hτ, hmart⟩ := hM.exists_localizing
  have hstoprc (n : ℕ) : ∀ᵐ ω ∂P,
      IsRightContinuous fun t ↦ stoppedProcess M (τ n) t ω - M 0 ω := by
    filter_upwards [hrc] with ω hω
    exact (isRightContinuous_stoppedProcess hω (τ n)).continuous_comp₂ (φ := fun x y ↦ x - y)
      (IsRightContinuous.const (c := M 0 ω)) continuous_sub
  have hstopcont (n : ℕ) : ∀ᵐ ω ∂P,
      Continuous fun t ↦ stoppedProcess M (τ n) t ω - M 0 ω :=
    ae_continuous_of_martingale hB h𝓕 (hmart n) (hstoprc n)
  filter_upwards [hτ.tendsto_top, ae_all_iff.2 hstopcont] with ω htop hcont
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top a))).exists
  have hc : ContinuousAt (fun t ↦ stoppedProcess M (τ n) t ω - M 0 ω + M 0 ω) a :=
    (hcont n).continuousAt.add (continuousAt_const (x := a) (y := M 0 ω))
  refine hc.congr ?_
  filter_upwards [eventually_coe_lt hn] with s hs
  rw [stoppedProcess_eq_of_le (le_of_lt hs)]
  ring

omit [IsProbabilityMeasure P] in
/-- Vanishing of the finite-horizon integrals of a sum of squares implies product-a.e. vanishing
of each progressively measurable integrand. -/
private lemma ae_eq_zero_of_sum_integral_sq_eq_zero
    {D : Fin d → ℝ≥0 → Ω → ℝ} (hprog : ∀ k, IsStronglyProgressive 𝓕 (D k))
    (hfi : ∀ k, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (fun s ↦ D k s ω ^ 2) (Set.Ioc 0 t) lebesgueNNReal)
    (hzero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∑ k, ∫ s in Set.Ioc 0 t, D k s ω ^ 2 ∂lebesgueNNReal = 0) (k : Fin d) :
    ∀ᵐ p ∂P.prod lebesgueNNReal, D k p.2 p.1 = 0 := by
  have hU : (⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) n) =ᵐ[lebesgueNNReal] Set.univ := by
    refine ae_eq_univ.2 (measure_mono_null (t := {0}) (fun s hs ↦ ?_)
      (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0))
    by_contra h
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact hs (Set.mem_iUnion.2 ⟨n, pos_iff_ne_zero.2 h, hn⟩)
  have hpath : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ≥0 ∂lebesgueNNReal, D k s ω = 0 := by
    filter_upwards [hzero, hfi k] with ω hzeroω hfiω
    have hterm (t : ℝ≥0) : ∫ s in Set.Ioc 0 t, D k s ω ^ 2 ∂lebesgueNNReal = 0 := by
      have hnonneg : ∀ l ∈ Finset.univ,
          0 ≤ ∫ s in Set.Ioc 0 t, D l s ω ^ 2 ∂lebesgueNNReal :=
        fun l _ ↦ integral_nonneg fun s ↦ sq_nonneg _
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 (hzeroω t) k (Finset.mem_univ k)
    have hsec (n : ℕ) : ∀ᵐ s : ℝ≥0 ∂lebesgueNNReal.restrict (Set.Ioc 0 (n : ℝ≥0)), D k s ω = 0 := by
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun s ↦ sq_nonneg (D k s ω)) (hfiω (n : ℝ≥0))).1 (hterm (n : ℝ≥0))
      filter_upwards [hae] with s hs
      exact sq_eq_zero_iff.mp hs
    have hall := (ae_restrict_iUnion_iff (fun n : ℕ ↦ Set.Ioc (0 : ℝ≥0) n)
      (fun s ↦ D k s ω = 0)).2 hsec
    rw [Measure.restrict_congr_set hU, Measure.restrict_univ] at hall
    exact hall
  have hm : Measurable fun p : Ω × ℝ≥0 ↦ D k p.2 p.1 :=
    (IsStronglyProgressive.measurable_uncurry (hprog k)).comp measurable_swap
  have hset : MeasurableSet {p : Ω × ℝ≥0 | D k p.2 p.1 = 0} := by
    simpa using (hm.eq measurable_const) (measurableSet_singleton True)
  rw [Measure.ae_prod_iff_ae_ae hset]
  exact hpath

/-- Two families of stochastic integrals with indistinguishable sums have the same integrands
almost everywhere for the product of probability and time. -/
private theorem integrand_ae_eq_of_indistinguishable_sum
    (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {V V' J J' : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ k, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω k) (V k) (J k))
    (hJ' : ∀ k, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω k) (V' k) (J' k))
    (hind : Indistinguishable P (fun t ω ↦ ∑ k, J k t ω) (fun t ω ↦ ∑ k, J' k t ω)) :
    ∀ k, ∀ᵐ p ∂P.prod lebesgueNNReal, V k p.2 p.1 = V' k p.2 p.1 := by
  obtain ⟨hc, hrcF, hBF⟩ := isRightContinuous_of_isCompleteInducedFiltration hB h𝓕
  let _ : 𝓕.IsRightContinuous := hrcF
  obtain ⟨hW, hWW⟩ := isCovariation_coord_of_isFiltrationBrownianVec hc hBF
  let D : Fin d → ℝ≥0 → Ω → ℝ := fun k t ω ↦ V k t ω - V' k t ω
  let K : Fin d → ℝ≥0 → Ω → ℝ := fun k t ω ↦ J k t ω - J' k t ω
  have hK (k : Fin d) : IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω k) (D k) (K k) := by
    simpa only [D, K, one_mul, neg_one_mul, sub_eq_add_neg] using
      isStochasticIntegral_linear_integrand hc (hJ k) (hJ' k) 1 (-1)
  have hindK0 : Indistinguishable P (fun t ω ↦ ∑ k, K k t ω) (fun _ _ ↦ 0) := by
    filter_upwards [hind] with ω hω t
    simp only [K, Finset.sum_sub_distrib, hω t, sub_self]
  let Q : ℝ≥0 → Ω → ℝ := fun t ω ↦
    ∑ k, ∫ s in Set.Ioc 0 t, D k s ω ^ 2 ∂lebesgueNNReal
  obtain ⟨hKmart, hK0, hKcov⟩ := isCovariation_sum_isStochasticIntegral hc hWW hK
  have hzeroCLM : IsContinuousLocalMartingale 𝓕 P (fun _ _ ↦ (0 : ℝ)) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).1
  have hzeroCov : IsCovariation 𝓕 P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ 0) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).2.1
  have hKcovZero : IsCovariation 𝓕 P (fun t ω ↦ ∑ k, K k t ω) (fun _ _ ↦ 0) Q :=
    IsCovariation.congr hc hKcov (Indistinguishable.refl P _) hindK0 (Indistinguishable.refl P _)
  have hzeroCovS : IsCovariation 𝓕 P (fun t ω ↦ ∑ k, K k t ω) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
    IsCovariation.congr hc hzeroCov hindK0.symm (Indistinguishable.refl P _) (Indistinguishable.refl P _)
  have hQ0 : Indistinguishable P Q (fun _ _ ↦ 0) := by
    exact isCovariation_unique hc hKmart hzeroCLM hKcovZero hzeroCovS
  have hfi (k : Fin d) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (fun s ↦ D k s ω ^ 2) (Set.Ioc 0 t) lebesgueNNReal := by
    have hcov := (isCovariation_covariation hc (hW k) (hW k)).2 _ (hWW k k)
    filter_upwards [(hK k).integrand.lt_top, hcov] with ω hfin hcovω t
    have hpath : (fun s ↦ covariation 𝓕 P (fun t ω ↦ B t ω k) (fun t ω ↦ B t ω k) s ω) =
        fun s : ℝ≥0 ↦ (s : ℝ) := by
      funext s
      rw [← hcovω s]
      simp
    have hm : Measurable fun s ↦ D k s ω := measurable_section_of_isStronglyProgressive
      (hK k).integrand.isStronglyProgressive ω
    refine integrableOn_of_lintegral_lt_top (hm.pow_const 2) ?_
    have hf := hfin t
    rw [increasingIntegral, hpath, pathMeasure_coe_eq_lebesgueNNReal] at hf
    simpa only [enorm_pow] using hf
  intro k
  have hzero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∑ l, ∫ s in Set.Ioc 0 t, D l s ω ^ 2 ∂lebesgueNNReal = 0 := by
    filter_upwards [hQ0] with ω hω t
    exact hω t
  filter_upwards [ae_eq_zero_of_sum_integral_sq_eq_zero
    (fun l ↦ (hK l).integrand.isStronglyProgressive) hfi hzero k] with p hp
  exact sub_eq_zero.mp hp

set_option linter.style.haveILetI false in
/-- A bounded continuous martingale starting at zero is a sum of Brownian stochastic integrals
with finite energy. -/
private lemma exists_representation_of_bounded
    (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X 𝓕 P)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hbd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t, |X t ω| ≤ C) :
    ∃ V J : Fin d → ℝ≥0 → Ω → ℝ,
      (∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞) ∧
      (∀ k, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω k) (V k) (J k)) ∧
      Indistinguishable P X (fun t ω ↦ ∑ k, J k t ω) := by
  obtain ⟨hc, hrcF, hBF⟩ := isRightContinuous_of_isCompleteInducedFiltration hB h𝓕
  let _ : 𝓕.IsRightContinuous := hrcF
  obtain ⟨hW, hWW⟩ := isCovariation_coord_of_isFiltrationBrownianVec hc hBF
  have hXL2 : IsL2BoundedContinuousMartingale 𝓕 P X :=
    isL2BoundedContinuousMartingale_of_bounded hX hXc hX0 hbd
  obtain ⟨ξ, hξ2, hlim, hL2, hcond, hnorm, hmax⟩ :=
    exists_terminal_of_isL2BoundedContinuousMartingale hXL2
  have hξm : AEStronglyMeasurable[⨆ t, 𝓕 t] ξ P := by
    refine ⟨fun ω ↦ limUnder atTop fun n : ℕ ↦ X (n : ℝ≥0) ω, ?_, ?_⟩
    · letI measurableSpaceTerminal : MeasurableSpace Ω := ⨆ t, 𝓕 t
      exact StronglyMeasurable.limUnder fun n ↦ (hX.stronglyAdapted (n : ℝ≥0)).mono
        (le_iSup (fun t ↦ (𝓕 t : MeasurableSpace Ω)) (n : ℝ≥0))
    · filter_upwards [hlim] with ω hω
      exact (Tendsto.limUnder_eq (hω.comp tendsto_natCast_atTop_atTop)).symm
  have hξ0 : ∫ ω, ξ ω ∂P = 0 := by
    have hi := integral_congr_ae (hcond 0)
    rw [integral_condExp (𝓕.le 0)] at hi
    have hzero : ∫ ω, X 0 ω ∂P = 0 := by
      rw [integral_congr_ae hX0]
      simp
    rw [hzero] at hi
    exact hi.symm
  obtain ⟨V, hV, J, hJ, hl⟩ :=
    (exists_isTerminalIntegral_and_unique_of_memLp hB h𝓕 hξm hξ2 hξ0).1
  have hSL2 := (isL2BoundedContinuousMartingale_sum_isStochasticIntegral hc hWW hJ hV).1
  have hScond := Kallenberg.Internal.StochasticCalculus.IsL2BoundedContinuousMartingale.condExp_eq hSL2 hl
  refine ⟨V, J, hV, hJ, ?_⟩
  exact indistinguishable_of_forall_ae_eq hXc hSL2.continuous
    (fun t ↦ (hcond t).trans (hScond t).symm)

omit [IsProbabilityMeasure P] in
/-- The indicator of `{t ≤ T}` as a function of `t` is left-continuous. -/
private lemma leftContinuous_indicator (T : WithTop ℝ≥0) :
    IsLeftContinuous fun t : ℝ≥0 ↦
      ({x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ T}.indicator fun _ ↦ (1 : ℝ)) t := by
  intro a
  cases T with
  | top =>
      have hconst : (fun t : ℝ≥0 ↦
          ({x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)}.indicator fun _ ↦ (1 : ℝ)) t) =
          fun _ ↦ (1 : ℝ) := by
        funext t
        rw [Set.indicator_of_mem (show t ∈ {x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} from
          show (t : WithTop ℝ≥0) ≤ ⊤ from le_top) (fun _ ↦ (1 : ℝ))]
      rw [hconst]
      exact continuousWithinAt_const
  | coe c =>
      have hset : {x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} = Set.Iic c := by
        ext x; exact WithTop.coe_le_coe
      rw [hset]
      by_cases hac : a ≤ c
      · refine (continuousWithinAt_const (s := Set.Iio a) (x := a) (b := (1 : ℝ))).congr ?_ ?_
        · intro y hy
          have hyc : y ≤ c := le_of_lt (hy.trans_le hac)
          exact Set.indicator_of_mem (show y ∈ Set.Iic c from hyc) (fun _ ↦ (1 : ℝ))
        · exact Set.indicator_of_mem (show a ∈ Set.Iic c from hac) (fun _ ↦ (1 : ℝ))
      · have hca : c < a := lt_of_not_ge hac
        have hev : ∀ᶠ y in 𝓝[Set.Iio a] a,
            (fun t : ℝ≥0 ↦ (Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) t) y = 0 := by
          have hmem : Set.Ioi c ∈ 𝓝 a := isOpen_Ioi.mem_nhds hca
          filter_upwards [nhdsWithin_le_nhds hmem] with y hy
          exact Set.indicator_of_notMem (show y ∉ Set.Iic c from by
            have hcy : c < y := hy
            exact not_le.2 hcy) (fun _ ↦ (1 : ℝ))
        refine (continuousWithinAt_const (s := Set.Iio a) (x := a) (b := (0 : ℝ))).congr_of_eventuallyEq
          hev ?_
        exact Set.indicator_of_notMem (show a ∉ Set.Iic c from by simpa only [Set.mem_Iic, not_le] using hca) (fun _ ↦ (1 : ℝ))

/-- Multiplying a strongly progressive process by the indicator of `{t ≤ τ}` gives a strongly
progressive process. -/
private lemma stronglyProgressive_indicator {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyProgressive 𝓕 (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) := by
  let A : ℝ≥0 → Ω → ℝ := fun t ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator fun _ ↦ (1 : ℝ)
  have hAad : Adapted 𝓕 A := fun t ↦ measurable_const.indicator (hτ.measurableSet_ge t)
  have hAstrong : StronglyAdapted 𝓕 A := hAad.stronglyAdapted
  have hAlc : ∀ ω, IsLeftContinuous fun t ↦ A t ω := by
    intro ω
    have h : (fun t : ℝ≥0 ↦ A t ω) =
        fun t : ℝ≥0 ↦ ({x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ τ ω}.indicator fun _ ↦ (1 : ℝ)) t := rfl
    rw [h]
    exact leftContinuous_indicator (τ ω)
  have hApred : IsStronglyPredictable 𝓕 A :=
    Kallenberg.isStronglyPredictable_of_isLeftContinuous hAstrong hAlc
  have hAprog : IsStronglyProgressive 𝓕 A := hApred.isStronglyProgressive
  have hmul : IsStronglyProgressive 𝓕 fun t ω ↦ V t ω * A t ω := hV.mul hAprog
  convert hmul using 1
  funext t ω
  simpa [A] using (Set.indicator_mul_right (s := {x : Ω | (t : WithTop ℝ≥0) ≤ τ x})
    (f := V t) (g := fun _ ↦ (1 : ℝ)) (i := ω))

omit [IsProbabilityMeasure P] in
/-- The class `L(M)` is stable under multiplication by the indicator of `{t ≤ τ}`. -/
private lemma martingaleIntegrand_indicator {M V : ℝ≥0 → Ω → ℝ}
    (hV : IsMartingaleIntegrand 𝓕 P M V) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsMartingaleIntegrand 𝓕 P M
      (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) := by
  refine ⟨stronglyProgressive_indicator hV.isStronglyProgressive hτ, ?_⟩
  filter_upwards [hV.lt_top] with ω hfin t
  refine lt_of_le_of_lt ?_ (hfin t)
  simp only [increasingIntegral]
  exact lintegral_mono fun s ↦
    ENNReal.pow_le_pow_left (enorm_indicator_le_enorm_self (s := {ω | (s : WithTop ℝ≥0) ≤ τ ω})
      (f := V s) (a := ω))

/-- Stopping a stochastic integral at `τ` integrates the integrand restricted to `{t ≤ τ}`. -/
private lemma stochasticIntegral_indicator [𝓕.IsRightContinuous] {M V I : ℝ≥0 → Ω → ℝ}
    (hc : 𝓕.IsCompleteFor P) (hI : IsStochasticIntegral 𝓕 P M V I)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsMartingaleIntegrand 𝓕 P M (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) ∧
      IsStochasticIntegral 𝓕 P M (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω)
        (stoppedProcess I τ) := by
  have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ ↦ (0 : ℝ)) :=
    { adapted := hI.integrator.toIsLocalMartingale.stronglyAdapted.adapted
      isContinuousLocalMartingale := hI.integrator
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero (P := P)
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hQ : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation hc hI.integrator hI.integrator).1
  have hVsm : IsSemimartingaleIntegrand 𝓕 P M V :=
    ⟨M, fun _ _ ↦ (0 : ℝ), hdec, hI.integrand, isVariationIntegrand_zero_of_stronglyProgressive hI.integrand.isStronglyProgressive⟩
  have hIsm : IsSemimartingaleIntegral 𝓕 P M V I :=
    ((isSemimartingaleIntegral_special_cases hc).1 M hI.integrator hI.integrand).2 hI
  obtain ⟨⟨hVτ, hIτ⟩, hVH, hIH⟩ := isSemimartingaleIntegral_stoppedProcess hc hVsm hIsm hτ
  have hHprog : IsStronglyProgressive 𝓕
      (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) := by
    obtain ⟨M₀, A₀, _, hMV₀, _⟩ := hVH
    exact hMV₀.isStronglyProgressive
  have hH : IsMartingaleIntegrand 𝓕 P M
      (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) :=
    ((isSemimartingaleIntegrand_iff hc hdec hQ hHprog).1.mp hVH).1
  refine ⟨hH, ?_⟩
  exact ((isSemimartingaleIntegral_special_cases hc).1 M hI.integrator hH).1 hIH

/-- A finite supremum of stopping times is a stopping time. -/
private lemma stoppingTime_finset_sup {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hρ : ∀ n, IsStoppingTime 𝓕 (ρ n)) (n : ℕ) :
    IsStoppingTime 𝓕 (fun ω ↦ Finset.sup (Finset.range n) (fun j ↦ ρ j ω)) := by
  induction n with
  | zero =>
      have hfun : (fun ω ↦ Finset.sup (Finset.range 0) (fun j ↦ ρ j ω)) =
          fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0) := by
        funext ω; simp
      rw [hfun]
      exact isStoppingTime_const 𝓕 (0 : ℝ≥0)
  | succ n ih =>
      have hfun : (fun ω ↦ Finset.sup (Finset.range (n + 1)) (fun j ↦ ρ j ω)) =
          fun ω ↦ max (Finset.sup (Finset.range n) (fun j ↦ ρ j ω)) (ρ n ω) := by
        funext ω
        rw [Finset.range_add_one, Finset.sup_insert]
        exact max_comm _ _
      rw [hfun]
      exact ih.max (hρ n)

/-- Membership in the union of the sets `{ω | t ≤ ρ j ω}` over `j < n` is membership in
`{ω | t ≤ sup ρ j ω}`. -/
private lemma mem_iUnion_range_le_sup {ρ : ℕ → Ω → WithTop ℝ≥0} {n : ℕ} (hn : 0 < n)
    (t : ℝ≥0) (ω : Ω) :
    (∃ j ∈ Finset.range n, (t : WithTop ℝ≥0) ≤ ρ j ω) ↔
      (t : WithTop ℝ≥0) ≤ Finset.sup (Finset.range n) (fun j ↦ ρ j ω) := by
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range n) hne (fun j ↦ ρ j ω)
  constructor
  · rintro ⟨j', hj', hle⟩
    exact hle.trans (Finset.le_sup (f := fun j ↦ ρ j ω) hj')
  · intro hle
    refine ⟨j, hj, ?_⟩
    rwa [hmax] at hle

open Classical in
/-- The process which uses the first localizing time covering the current time. -/
private noncomputable def bandIntegrand (ρ : ℕ → Ω → WithTop ℝ≥0)
    (V : ℕ → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := fun t ω ↦
  if h : ∃ n, (t : WithTop ℝ≥0) ≤ ρ n ω then V (Nat.find h) t ω else 0

/-- The glued process on successive stopping-time bands is strongly progressive. -/
private lemma stronglyProgressive_bandIntegrand {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hρ : ∀ n, IsStoppingTime 𝓕 (ρ n)) {V : ℕ → ℝ≥0 → Ω → ℝ}
    (hV : ∀ n, IsStronglyProgressive 𝓕 (V n)) :
    IsStronglyProgressive 𝓕 (bandIntegrand ρ V) := by
  classical
  let maxTime : ℕ → Ω → WithTop ℝ≥0 :=
    fun n ω ↦ Finset.sup (Finset.range n) (fun j ↦ ρ j ω)
  let I : ℕ → ℝ≥0 → Set Ω := fun n t ↦
    {ω | (t : WithTop ℝ≥0) ≤ ρ n ω} \ ⋃ j ∈ Finset.range n, {ω | (t : WithTop ℝ≥0) ≤ ρ j ω}
  have mem_I_iff (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      ω ∈ I n t ↔ (t : WithTop ℝ≥0) ≤ ρ n ω ∧ ∀ j < n, ¬ (t : WithTop ℝ≥0) ≤ ρ j ω := by
    simp only [I, Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun j hj hle ↦ h2 ⟨j, hj, hle⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rintro ⟨j, hj, hle⟩; exact h2 j hj hle⟩
  have mem_I_find (t : ℝ≥0) (ω : Ω) (h : ∃ n, (t : WithTop ℝ≥0) ≤ ρ n ω) :
      ω ∈ I (Nat.find h) t := by
    rw [mem_I_iff]
    refine ⟨Nat.find_spec h, fun j hj hle ↦ ?_⟩
    exact Nat.find_min h hj hle
  let U : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦
    ({ω | (t : WithTop ℝ≥0) ≤ ρ n ω}).indicator (V n t) ω
  let W : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦
    match n with
    | 0 => U 0 t ω
    | k + 1 => U (k + 1) t ω -
        ({ω | (t : WithTop ℝ≥0) ≤ maxTime (k + 1) ω}).indicator (U (k + 1) t) ω
  have hWprog (n : ℕ) : IsStronglyProgressive 𝓕 (W n) := by
    cases n with
    | zero => exact stronglyProgressive_indicator (hV 0) (hρ 0)
    | succ k =>
        have hU : IsStronglyProgressive 𝓕 (U (k + 1)) :=
          stronglyProgressive_indicator (hV (k + 1)) (hρ (k + 1))
        have hmax : IsStoppingTime 𝓕 (maxTime (k + 1)) :=
          stoppingTime_finset_sup hρ (k + 1)
        have hUmax : IsStronglyProgressive 𝓕
            (fun t ω ↦ ({ω | (t : WithTop ℝ≥0) ≤ maxTime (k + 1) ω}).indicator
              (U (k + 1) t) ω) :=
          stronglyProgressive_indicator hU hmax
        exact hU.sub hUmax
  have hW_eq_I (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      W n t ω = (I n t).indicator (V n t) ω := by
    cases n with
    | zero =>
        have hI : I 0 t = {ω | (t : WithTop ℝ≥0) ≤ ρ 0 ω} := by
          ext ω
          simp [I]
        rw [hI]
    | succ k =>
        have hI : I (k + 1) t = {ω | (t : WithTop ℝ≥0) ≤ ρ (k + 1) ω} \            {ω | (t : WithTop ℝ≥0) ≤ maxTime (k + 1) ω} := by
          ext ω
          simp only [I, maxTime, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            intro hmax
            obtain ⟨j, hj, hlej⟩ := (mem_iUnion_range_le_sup (Nat.succ_pos k) t ω).2 hmax
            exact h2 ⟨j, hj, hlej⟩
          · rintro ⟨h1, hmax⟩
            refine ⟨h1, ?_⟩
            rintro ⟨j, hj, hlej⟩
            exact hmax ((mem_iUnion_range_le_sup (Nat.succ_pos k) t ω).1 ⟨j, hj, hlej⟩)
        rw [hI]
        simp only [W, U, Set.indicator]
        by_cases h1 : (t : WithTop ℝ≥0) ≤ ρ (k + 1) ω <;>
          by_cases h2 : (t : WithTop ℝ≥0) ≤ maxTime (k + 1) ω <;> simp_all
  let Upartial : ℕ → ℝ≥0 → Ω → ℝ := fun N t ω ↦ Finset.sum (Finset.range N) (fun n ↦ W n t ω)
  have hUpartial : ∀ N, IsStronglyProgressive 𝓕 (Upartial N) := by
    intro N
    exact IsStronglyProgressive.finsetSum (fun n _ ↦ hWprog n)
  refine isStronglyProgressive_of_tendsto hUpartial ?_
  rw [tendsto_pi_nhds]
  intro t
  rw [tendsto_pi_nhds]
  intro ω
  by_cases hex : ∃ n, (t : WithTop ℝ≥0) ≤ ρ n ω
  · let m := Nat.find hex
    have hmemI : ω ∈ I m t := mem_I_find t ω hex
    have hev : ∀ᶠ N in atTop, Upartial N t ω = bandIntegrand ρ V t ω := by
      filter_upwards [Filter.eventually_gt_atTop m] with N hN
      have hsum : Finset.sum (Finset.range N) (fun n ↦ W n t ω) = W m t ω := by
        refine Finset.sum_eq_single m ?_ ?_
        · intro n _ hnm
          have hnot : ω ∉ I n t := by
            rcases lt_or_gt_of_ne hnm with hlt | hgt
            · intro hmem
              have hnotn : ¬ (t : WithTop ℝ≥0) ≤ ρ n ω := ((mem_I_iff m t ω).1 hmemI).2 n hlt
              exact absurd ((mem_I_iff n t ω).1 hmem).1 hnotn
            · intro hmem
              exact ((mem_I_iff n t ω).1 hmem).2 m hgt ((mem_I_iff m t ω).1 hmemI).1
          rw [hW_eq_I n t ω, Set.indicator_of_notMem hnot]
        · intro hm
          exact absurd (Finset.mem_range.mpr hN) hm
      dsimp only [Upartial]
      rw [hsum, hW_eq_I m t ω, Set.indicator_of_mem hmemI]
      dsimp [bandIntegrand]
      have hval : (if h : ∃ n, (t : WithTop ℝ≥0) ≤ ρ n ω then V (Nat.find h) t ω else 0) =
          V m t ω := by
        dsimp only [m]
        exact dite_eq_left hex
      exact hval.symm
    exact Tendsto.congr' (hev.mono fun N hN ↦ hN.symm) tendsto_const_nhds
  · have hzero_all : ∀ n, W n t ω = 0 := by
      intro n
      rw [hW_eq_I n t ω]
      have hnot : ω ∉ I n t := by
        intro hmem
        exact hex ⟨n, (mem_I_iff n t ω).1 hmem |>.1⟩
      rw [Set.indicator_of_notMem hnot]
    have hev : ∀ᶠ N in atTop, Upartial N t ω = bandIntegrand ρ V t ω := by
      filter_upwards with N
      have hsum : Finset.sum (Finset.range N) (fun n ↦ W n t ω) = 0 := by
        apply Finset.sum_eq_zero
        intro n _
        exact hzero_all n
      dsimp only [Upartial]
      rw [hsum]
      dsimp [bandIntegrand]
      have hval : (if h : ∃ n, (t : WithTop ℝ≥0) ≤ ρ n ω then V (Nat.find h) t ω else 0) = 0 :=
        dite_eq_right hex
      exact hval.symm
    exact Tendsto.congr' (hev.mono fun N hN ↦ hN.symm) tendsto_const_nhds

omit [IsProbabilityMeasure P] in
/-- A consistent family agrees with its band-glued process on every localization band. -/
private lemma bandIntegrand_eq {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hρ : IsLocalizingSequence 𝓕 ρ P) {V : ℕ → ℝ≥0 → Ω → ℝ}
    (hcons : ∀ n, ∀ᵐ ω ∂P, ∀ᵐ s : ℝ≥0 ∂lebesgueNNReal,
      (s : WithTop ℝ≥0) ≤ ρ n ω → V (n + 1) s ω = V n s ω) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ᵐ s : ℝ≥0 ∂lebesgueNNReal,
      (s : WithTop ℝ≥0) ≤ ρ n ω → bandIntegrand ρ V s ω = V n s ω := by
  classical
  filter_upwards [hρ.mono, hρ.tendsto_top, ae_all_iff.2 hcons] with ω hmono htop hc
  have hagree (a b : ℕ) (hab : a ≤ b) : ∀ᵐ s : ℝ≥0 ∂lebesgueNNReal,
      (s : WithTop ℝ≥0) ≤ ρ a ω → V a s ω = V b s ω := by
    induction b, hab using Nat.le_induction with
    | base => exact ae_of_all _ fun s _ ↦ rfl
    | succ b hab ih =>
        filter_upwards [ih, hc b] with s hih hcb hsa
        have hsb : (s : WithTop ℝ≥0) ≤ ρ b ω := hsa.trans (hmono hab)
        exact (hih hsa).trans (hcb hsb).symm
  have hall : ∀ᵐ s : ℝ≥0 ∂lebesgueNNReal, ∀ a b : ℕ, a ≤ b →
      (s : WithTop ℝ≥0) ≤ ρ a ω → V a s ω = V b s ω :=
    ae_all_iff.2 fun a ↦ ae_all_iff.2 fun b ↦ ae_all_iff.2 fun hab ↦ hagree a b hab
  filter_upwards [hall] with s hs hsn
  obtain ⟨m, hm⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top s))).exists
  let hex : ∃ k, (s : WithTop ℝ≥0) ≤ ρ k ω := ⟨m, hm.le⟩
  change (if h : ∃ k, (s : WithTop ℝ≥0) ≤ ρ k ω then V (Nat.find h) s ω else 0) = V n s ω
  rw [dite_eq_left hex]
  rcases le_total (Nat.find hex) n with hfind | hfind
  · exact hs _ _ hfind (Nat.find_spec hex)
  · exact (hs _ _ hfind hsn).symm

/-- Every continuous local martingale starting at zero is a sum of Brownian stochastic integrals. -/
private lemma exists_representation_of_continuousLocalMartingale
    (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousLocalMartingale 𝓕 P X)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) :
    ∃ V J : Fin d → ℝ≥0 → Ω → ℝ,
      (∀ k, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω k) (V k) (J k)) ∧
      Indistinguishable P X (fun t ω ↦ ∑ k, J k t ω) := by
  classical
  obtain ⟨hc, hrcF, hBF⟩ := isRightContinuous_of_isCompleteInducedFiltration hB h𝓕
  let _ : 𝓕.IsRightContinuous := hrcF
  obtain ⟨hW, hWW⟩ := isCovariation_coord_of_isFiltrationBrownianVec hc hBF
  obtain ⟨ρ, hρ, hρn, hmart, hb⟩ :=
    exists_isLocalizingSequence_martingale_bounded hc (ι := Unit) (M := fun _ ↦ X) (fun _ ↦ hX)
  have hXc (n : ℕ) : ∀ᵐ ω ∂P,
      Continuous fun t ↦ stoppedProcess X (ρ n) t ω - X 0 ω := by
    filter_upwards [hX.continuous] with ω hω
    exact (continuous_stoppedProcess hω (ρ n)).sub continuous_const
  have hX0stop (n : ℕ) : ∀ᵐ ω ∂P, stoppedProcess X (ρ n) 0 ω - X 0 ω = 0 := by
    filter_upwards [hX0] with ω hω
    rw [stoppedProcess_zero_time, hω, sub_self]
  have hbd (n : ℕ) : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t,
      |stoppedProcess X (ρ n) t ω - X 0 ω| ≤ C := by
    refine ⟨n + 1, ?_⟩
    filter_upwards [hb] with ω hω t
    exact hω n () t
  choose V J hV hJ hrep using fun n ↦ exists_representation_of_bounded hB h𝓕
    (hmart n ()) (hXc n) (hX0stop n) (hbd n)
  have hcons (n : ℕ) (k : Fin d) : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ≥0 ∂lebesgueNNReal,
      (s : WithTop ℝ≥0) ≤ ρ n ω → V (n + 1) k s ω = V n k s ω := by
    have hstop := stochasticIntegral_indicator hc (hJ (n + 1) k) (hρ.isStoppingTime n)
    have hstoprep := indistinguishable_stoppedProcess (hrep (n + 1)) (ρ n)
    have hXX : Indistinguishable P
        (stoppedProcess (fun t ω ↦ stoppedProcess X (ρ (n + 1)) t ω - X 0 ω) (ρ n))
        (fun t ω ↦ stoppedProcess X (ρ n) t ω - X 0 ω) := by
      filter_upwards [hρ.mono] with ω hmono t
      have hle : ρ n ω ≤ ρ (n + 1) ω := hmono (Nat.le_succ n)
      change stoppedProcess (stoppedProcess X (ρ (n + 1))) (ρ n) t ω - X 0 ω =
        stoppedProcess X (ρ n) t ω - X 0 ω
      rw [stoppedProcess_stoppedProcess, stoppedProcess_congr_time
        (show (ρ n ⊓ ρ (n + 1)) ω = ρ n ω from inf_eq_left.2 hle)]
    have hind : Indistinguishable P (fun t ω ↦ ∑ k, J n k t ω)
        (fun t ω ↦ ∑ k, stoppedProcess (J (n + 1) k) (ρ n) t ω) := by
      have hsum : Indistinguishable P (fun t ω ↦ ∑ k, stoppedProcess (J (n + 1) k) (ρ n) t ω)
          (fun t ω ↦ stoppedProcess X (ρ n) t ω - X 0 ω) := by
        have hleft : Indistinguishable P
            (stoppedProcess (fun t ω ↦ stoppedProcess X (ρ (n + 1)) t ω - X 0 ω) (ρ n))
            (fun t ω ↦ ∑ k, stoppedProcess (J (n + 1) k) (ρ n) t ω) := by
          filter_upwards [hstoprep] with ω hω t
          exact hω t
        exact hleft.symm.trans hXX
      exact (hrep n).symm.trans hsum.symm
    have hu := integrand_ae_eq_of_indistinguishable_sum hB h𝓕 (hJ n) (fun l ↦
      (stochasticIntegral_indicator hc (hJ (n + 1) l) (hρ.isStoppingTime n)).2) hind
    have huω := Measure.ae_ae_of_ae_prod (hu k)
    filter_upwards [huω] with ω hω
    filter_upwards [hω] with s hs hle
    have hmem : ω ∈ {x : Ω | (s : WithTop ℝ≥0) ≤ ρ n x} := hle
    rw [Set.indicator_of_mem hmem] at hs
    exact hs.symm
  let Vg : Fin d → ℝ≥0 → Ω → ℝ := fun k ↦ bandIntegrand ρ (fun n ↦ V n k)
  have hVprog (k : Fin d) : IsStronglyProgressive 𝓕 (Vg k) :=
    stronglyProgressive_bandIntegrand hρ.isStoppingTime
      (fun n ↦ (hJ n k).integrand.isStronglyProgressive)
  have hVlocal (n : ℕ) (k : Fin d) : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ≥0 ∂lebesgueNNReal,
      (s : WithTop ℝ≥0) ≤ ρ n ω → Vg k s ω = V n k s ω :=
    bandIntegrand_eq hρ (fun n ↦ hcons n k) n
  have hVglobal (k : Fin d) : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ B t ω k) (Vg k) := by
    refine ⟨hVprog k, ?_⟩
    have hcov := (isCovariation_covariation hc (hW k) (hW k)).2 _ (hWW k k)
    filter_upwards [hρ.tendsto_top, hcov, ae_all_iff.2 (fun n ↦ hVlocal n k),
      ae_all_iff.2 (fun n ↦ (hJ n k).integrand.lt_top)] with ω htop hcovω hloc hfin t
    obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
    have hpath : (fun s ↦ covariation 𝓕 P (fun t ω ↦ B t ω k) (fun t ω ↦ B t ω k) s ω) =
        fun s : ℝ≥0 ↦ (s : ℝ) := by
      funext s
      rw [← hcovω s]
      simp
    have hEq : (fun s ↦ Vg k s ω) =ᵐ[lebesgueNNReal.restrict (Set.Ioc 0 t)] (fun s ↦ V n k s ω) := by
      filter_upwards [ae_restrict_of_ae (hloc n), self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Set.Ioc 0 t))]
        with s hs hmem
      exact hs ((WithTop.coe_le_coe.2 hmem.2).trans hn.le)
    have hfn := hfin n t
    rw [increasingIntegral, hpath, pathMeasure_coe_eq_lebesgueNNReal] at hfn
    rw [increasingIntegral, hpath, pathMeasure_coe_eq_lebesgueNNReal]
    have hInt : (∫⁻ s in Set.Ioc 0 t, ‖Vg k s ω‖ₑ ^ 2 ∂lebesgueNNReal) =
        ∫⁻ s in Set.Ioc 0 t, ‖V n k s ω‖ₑ ^ 2 ∂lebesgueNNReal :=
      lintegral_congr_ae (hEq.mono fun s hs ↦ by
        change ‖Vg k s ω‖ₑ ^ 2 = ‖V n k s ω‖ₑ ^ 2
        change Vg k s ω = V n k s ω at hs
        rw [hs])
    rw [hInt]
    exact hfn
  choose Jg hJg _ using fun k ↦ exists_isStochasticIntegral hc (hW k) (hVglobal k)
  have hstopped (n : ℕ) (k : Fin d) : Indistinguishable P (stoppedProcess (Jg k) (ρ n))
      (stoppedProcess (J n k) (ρ n)) := by
    have hG := stochasticIntegral_indicator hc (hJg k) (hρ.isStoppingTime n)
    have hN := stochasticIntegral_indicator hc (hJ n k) (hρ.isStoppingTime n)
    have hcov := (isCovariation_covariation hc (hW k) (hW k)).2 _ (hWW k k)
    have hvv : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ≥0 ∂pathMeasure
        (fun t ↦ covariation 𝓕 P (fun t ω ↦ B t ω k) (fun t ω ↦ B t ω k) t ω),
        {x : Ω | (s : WithTop ℝ≥0) ≤ ρ n x}.indicator (Vg k s) ω =
          {x : Ω | (s : WithTop ℝ≥0) ≤ ρ n x}.indicator (V n k s) ω := by
      filter_upwards [hcov, hVlocal n k] with ω hcovω hloc
      have hpath : (fun s ↦ covariation 𝓕 P (fun t ω ↦ B t ω k) (fun t ω ↦ B t ω k) s ω) =
          fun s : ℝ≥0 ↦ (s : ℝ) := by
        funext s
        rw [← hcovω s]
        simp
      rw [hpath, pathMeasure_coe_eq_lebesgueNNReal]
      filter_upwards [hloc] with s hs
      by_cases hle : (s : WithTop ℝ≥0) ≤ ρ n ω
      · have hmem : ω ∈ {x : Ω | (s : WithTop ℝ≥0) ≤ ρ n x} := hle
        simp only [Set.indicator_of_mem hmem, hs hle]
      · have hmem : ω ∉ {x : Ω | (s : WithTop ℝ≥0) ≤ ρ n x} := hle
        simp only [Set.indicator_of_notMem hmem]
    have hGI : IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω k)
        (fun t ω ↦ {x : Ω | (t : WithTop ℝ≥0) ≤ ρ n x}.indicator (V n k t) ω)
        (stoppedProcess (Jg k) (ρ n)) :=
      (isStochasticIntegral_congr_ae hc hG.1 hN.1 hvv).1 hG.2
    exact isStochasticIntegral_unique hc hGI hN.2
  have hrepStopped (n : ℕ) := indistinguishable_stoppedProcess (hrep n) (ρ n)
  have hrepStop (n : ℕ) : Indistinguishable P
      (fun t ω ↦ ∑ k, stoppedProcess (Jg k) (ρ n) t ω)
      (fun t ω ↦ stoppedProcess X (ρ n) t ω - X 0 ω) := by
    filter_upwards [ae_all_iff.2 (hstopped n), hrepStopped n] with ω hk hr t
    calc
      (∑ k, stoppedProcess (Jg k) (ρ n) t ω) =
          ∑ k, stoppedProcess (J n k) (ρ n) t ω :=
        Finset.sum_congr rfl fun k _ ↦ hk k t
      _ = stoppedProcess (fun t ω ↦ stoppedProcess X (ρ n) t ω - X 0 ω) (ρ n) t ω := (hr t).symm
      _ = stoppedProcess X (ρ n) t ω - X 0 ω := by
        change stoppedProcess (stoppedProcess X (ρ n)) (ρ n) t ω - X 0 ω =
          stoppedProcess X (ρ n) t ω - X 0 ω
        rw [stoppedProcess_stoppedProcess, stoppedProcess_congr_time
          (show (ρ n ⊓ ρ n) ω = ρ n ω from by simp)]
  refine ⟨Vg, Jg, hJg, ?_⟩
  filter_upwards [hρ.tendsto_top, ae_all_iff.2 hrepStop, hX0] with ω htop hr h0 t
  obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  have h := hr n t
  simp only [stoppedProcess_eq_of_le (le_of_lt hn)] at h
  rw [h0] at h
  linarith

/-- [kallenberg2021], Theorem 19.11: a right-continuous local martingale of a complete Brownian
filtration is a sum of stochastic integrals, with integrands unique almost everywhere for
probability times time. -/
theorem exists_isStochasticIntegral_sum_eq_and_unique_of_isLocalMartingale
    (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) :
    (∃ V J : Fin d → ℝ≥0 → Ω → ℝ,
      (∀ k, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω k) (V k) (J k)) ∧
      Indistinguishable P M fun t ω ↦ M 0 ω + ∑ k, J k t ω) ∧
      ∀ V V' J J' : Fin d → ℝ≥0 → Ω → ℝ,
        (∀ k, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω k) (V k) (J k)) →
        (∀ k, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω k) (V' k) (J' k)) →
        Indistinguishable P M (fun t ω ↦ M 0 ω + ∑ k, J k t ω) →
        Indistinguishable P M (fun t ω ↦ M 0 ω + ∑ k, J' k t ω) →
        ∀ k, ∀ᵐ p ∂P.prod lebesgueNNReal, V k p.2 p.1 = V' k p.2 p.1 := by
  have hcont := ae_continuous_of_isLocalMartingale_of_isCompleteInducedFiltration hB h𝓕 hM hrc
  have hX : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω - M 0 ω) :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub_initial
      (show IsContinuousLocalMartingale 𝓕 P M from ⟨hM, hcont⟩)
  have hX0 : ∀ᵐ ω ∂P, M 0 ω - M 0 ω = 0 := ae_of_all _ fun _ ↦ sub_self _
  obtain ⟨V, J, hJ, hrep⟩ := exists_representation_of_continuousLocalMartingale hB h𝓕 hX hX0
  refine ⟨⟨V, J, hJ, ?_⟩, ?_⟩
  · filter_upwards [hrep] with ω hω t
    have h := hω t
    change M t ω - M 0 ω = ∑ k, J k t ω at h
    linarith
  · intro V' V'' J' J'' hJ' hJ'' hrep' hrep''
    have hind : Indistinguishable P (fun t ω ↦ ∑ k, J' k t ω) (fun t ω ↦ ∑ k, J'' k t ω) := by
      filter_upwards [hrep', hrep''] with ω h1 h2 t
      have h1t := h1 t
      have h2t := h2 t
      linarith
    exact integrand_ae_eq_of_indistinguishable_sum hB h𝓕 hJ' hJ'' hind

end Kallenberg.Internal.BrownianCalculus
