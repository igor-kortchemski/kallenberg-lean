/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.LeftSignOccupationMeasure
public import Kallenberg.Internal.LocalTime.SemimartingaleIntegrands
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.ComplexSemimartingaleCalculus
public import Kallenberg.StochasticCalculus.CovariationChecks

/-! # Auxiliary results: Integrals of functions of the process; local time at a level

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.TanakaFormula`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

omit [𝓕.IsRightContinuous] in
/-- A strongly adapted process with continuous paths for every `ω`, composed with a Borel measurable
function, is strongly progressive. -/
theorem isStronglyProgressive_comp_of_continuous {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, Continuous fun t ↦ Y t ω) {h : ℝ → ℝ} (hh : Measurable h) :
    IsStronglyProgressive 𝓕 (fun t ω ↦ h (Y t ω)) := by
  have hYprog : IsStronglyProgressive 𝓕 Y :=
    isStronglyProgressive_of_isRightContinuous hY (fun ω ↦ (hYc ω).isRightContinuous)
  exact fun t ↦ (hh.comp (hYprog t).measurable).stronglyMeasurable

/-- A Borel measurable function bounded on bounded sets, composed with a strongly adapted process
with continuous paths, is an integrand of every continuous semi-martingale `X`. -/
theorem isSemimartingaleIntegrand_comp_of_continuous (h𝓕 : 𝓕.IsCompleteFor P)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X)
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, Continuous fun t ↦ Y t ω)
    {h : ℝ → ℝ} (hh : Measurable h) (hb : ∀ r : ℝ, ∃ C : ℝ, ∀ x, |x| ≤ r → |h x| ≤ C) :
    IsSemimartingaleIntegrand 𝓕 P X (fun t ω ↦ h (Y t ω)) := by
  have hprog := isStronglyProgressive_comp_of_continuous hY hYc hh
  have hbound : ∀ᵐ ω ∂P, ∀ t, ∃ C : ℝ, ∀ s ≤ t, |h (Y s ω)| ≤ C := by
    refine .of_forall fun ω t ↦ ?_
    obtain ⟨r, hr⟩ := exists_abs_le_of_continuous (hYc ω) t
    obtain ⟨C, hC⟩ := hb (max r 0)
    refine ⟨C, fun s hs ↦ hC (Y s ω) ?_⟩
    calc |Y s ω| ≤ r := hr s hs
      _ ≤ max r 0 := le_max_left r 0
  exact isSemimartingaleIntegrand_of_bounded h𝓕 hX hprog hbound

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The integral relation `h (X') · X = I` passes to `h (X) · X = I` when `X` and `X'` are
indistinguishable. -/
theorem isSemimartingaleIntegral_comp_congr_of_indistinguishable
    {X X' I : ℝ≥0 → Ω → ℝ} {h : ℝ → ℝ}
    (hI : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ h (X' t ω)) I)
    (hXX' : Indistinguishable P X X') :
    IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ h (X t ω)) I := by
  refine IsSemimartingaleIntegral.congr_integrand_ae_all hI ?_
  filter_upwards [hXX'] with ω hω s
  rw [← hω s]

/-- [kallenberg2021], before Theorem 29.1: for a Borel function `h` that is bounded on bounded sets
and a continuous semi-martingale `X`, the integral `h (X) · X` exists. So the hypotheses
`IsSemimartingaleIntegral` below, for the left-continuous sign and for one-sided derivatives of
differences of convex functions, can be satisfied. -/
theorem exists_isSemimartingaleIntegral_comp (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X)
    {h : ℝ → ℝ} (hh : Measurable h) (hb : ∀ r : ℝ, ∃ C : ℝ, ∀ x, |x| ≤ r → |h x| ≤ C) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ h (X t ω)) I := by
  obtain ⟨X', hX'strong, hX'cont, hXX'⟩ :=
    exists_continuous_indistinguishable h𝓕 (IsContinuousSemimartingale.adapted hX).stronglyAdapted
      (IsContinuousSemimartingale.continuous hX)
  have hVsm : IsSemimartingaleIntegrand 𝓕 P X (fun t ω ↦ h (X' t ω)) :=
    isSemimartingaleIntegrand_comp_of_continuous h𝓕 hX hX'strong hX'cont hh hb
  have hExt := (exists_isSemimartingaleIntegral h𝓕 (X := X) (V := fun t ω ↦ h (X' t ω))).1 hVsm
  obtain ⟨I, hI⟩ :=
    (exists_isSemimartingaleIntegral h𝓕 (X := X) (V := fun t ω ↦ h (X' t ω))).2 hExt
  exact ⟨I, isSemimartingaleIntegral_comp_congr_of_indistinguishable hI hXX'⟩

/-- The shift of a continuous local martingale by a constant is a continuous local martingale. -/
private lemma isContinuousLocalMartingale_sub_const (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (a : ℝ) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω - a) := by
  have hc : IsContinuousLocalMartingale 𝓕 P (fun _ _ ↦ -a) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ -a) measurable_const).1
  have hsum := IsContinuousLocalMartingale.add h𝓕 hM hc
  refine IsContinuousLocalMartingale.congr h𝓕 hsum ?_
  filter_upwards with ω t
  ring

/-- The covariation is unchanged when a constant is subtracted from the left process. -/
private lemma isCovariation_sub_const_left_iff (h𝓕 : 𝓕.IsCompleteFor P)
    {M N V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (a : ℝ) :
    IsCovariation 𝓕 P (fun t ω ↦ M t ω - a) N V ↔ IsCovariation 𝓕 P M N V := by
  have hM' : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω - a) :=
    isContinuousLocalMartingale_sub_const h𝓕 hM a
  have hc_neg : IsContinuousLocalMartingale 𝓕 P (fun _ _ ↦ -a) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ -a) measurable_const).1
  have h0_neg : IsCovariation 𝓕 P (fun _ _ ↦ -a) N (fun _ _ ↦ 0) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ -a) measurable_const).2.2 N hN
  have hc_pos : IsContinuousLocalMartingale 𝓕 P (fun _ _ ↦ a) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ a) measurable_const).1
  have h0_pos : IsCovariation 𝓕 P (fun _ _ ↦ a) N (fun _ _ ↦ 0) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ a) measurable_const).2.2 N hN
  constructor
  · intro h
    have hlin := isCovariation_linear h𝓕 hM' hc_pos hN h h0_pos 1 1
    refine IsCovariation.congr h𝓕 hlin ?_ (Indistinguishable.refl P N) ?_
    · filter_upwards with ω t
      ring
    · filter_upwards with ω t
      ring
  · intro h
    have hlin := isCovariation_linear h𝓕 hM hc_neg hN h h0_neg 1 1
    refine IsCovariation.congr h𝓕 hlin ?_ (Indistinguishable.refl P N) ?_
    · filter_upwards with ω t
      ring
    · filter_upwards with ω t
      ring

/-- The covariation is unchanged when a constant is subtracted from the right process. -/
private lemma isCovariation_sub_const_right_iff (h𝓕 : 𝓕.IsCompleteFor P)
    {M N V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (a : ℝ) :
    IsCovariation 𝓕 P M (fun t ω ↦ N t ω - a) V ↔ IsCovariation 𝓕 P M N V := by
  calc IsCovariation 𝓕 P M (fun t ω ↦ N t ω - a) V
      ↔ IsCovariation 𝓕 P (fun t ω ↦ N t ω - a) M V := isCovariation_comm
    _ ↔ IsCovariation 𝓕 P N M V := isCovariation_sub_const_left_iff h𝓕 hN hM a
    _ ↔ IsCovariation 𝓕 P M N V := isCovariation_comm

/-- For a continuous local martingale `M` and constant `a`, the chosen covariations of `M` and of
`M - a` are indistinguishable. -/
private lemma indistinguishable_covariation_sub_const_self (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (a : ℝ) :
    Indistinguishable P (covariation 𝓕 P (fun t ω ↦ M t ω - a) (fun t ω ↦ M t ω - a))
      (covariation 𝓕 P M M) := by
  have hM' : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω - a) :=
    isContinuousLocalMartingale_sub_const h𝓕 hM a
  have hchosen : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hchosen' : IsCovariation 𝓕 P (fun t ω ↦ M t ω - a) (fun t ω ↦ M t ω - a)
      (covariation 𝓕 P (fun t ω ↦ M t ω - a) (fun t ω ↦ M t ω - a)) :=
    (isCovariation_covariation h𝓕 hM' hM').1
  have hright : IsCovariation 𝓕 P M (fun t ω ↦ M t ω - a) (covariation 𝓕 P M M) :=
    (isCovariation_sub_const_right_iff h𝓕 hM hM a).mpr hchosen
  have hboth : IsCovariation 𝓕 P (fun t ω ↦ M t ω - a) (fun t ω ↦ M t ω - a)
      (covariation 𝓕 P M M) :=
    (isCovariation_sub_const_left_iff h𝓕 hM hM' a).mpr hright
  exact isCovariation_unique h𝓕 hM' hM' hchosen' hboth

/-- Equality of `increasingIntegral` for two pointwise equal clocks along a path. -/
private lemma increasingIntegral_congr_path {W : ℝ≥0 → Ω → ℝ≥0∞} {A B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : ∀ t, A t ω = B t ω) (t : ℝ≥0) :
    increasingIntegral W A t ω = increasingIntegral W B t ω := by
  simp only [increasingIntegral]
  rw [show (fun s ↦ A s ω) = fun s ↦ B s ω from funext h]

/-- The martingale integrand class `L(M)` is unchanged when a constant is subtracted from `M`. -/
private lemma isMartingaleIntegrand_sub_const_iff (h𝓕 : 𝓕.IsCompleteFor P)
    {M V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (a : ℝ) :
    IsMartingaleIntegrand 𝓕 P (fun t ω ↦ M t ω - a) V ↔ IsMartingaleIntegrand 𝓕 P M V := by
  have hcov := indistinguishable_covariation_sub_const_self h𝓕 hM a
  constructor
  · intro h
    refine ⟨h.isStronglyProgressive, ?_⟩
    filter_upwards [h.lt_top, hcov] with ω hlt hω t
    rw [← increasingIntegral_congr_path (W := fun s ω ↦ ‖V s ω‖ₑ ^ 2) hω t]
    exact hlt t
  · intro h
    refine ⟨h.isStronglyProgressive, ?_⟩
    filter_upwards [h.lt_top, hcov] with ω hlt hω t
    rw [← increasingIntegral_congr_path (W := fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (fun s ↦ (hω s).symm) t]
    exact hlt t

/-- The stochastic integral relation is unchanged when a constant is subtracted from the integrator.
-/
private lemma isStochasticIntegral_sub_const_iff (h𝓕 : 𝓕.IsCompleteFor P)
    {M V I : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (a : ℝ) :
    IsStochasticIntegral 𝓕 P (fun t ω ↦ M t ω - a) V I ↔ IsStochasticIntegral 𝓕 P M V I := by
  have hM' : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω - a) :=
    isContinuousLocalMartingale_sub_const h𝓕 hM a
  have hMV : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ M t ω - a) V ↔
      IsMartingaleIntegrand 𝓕 P M V :=
    isMartingaleIntegrand_sub_const_iff h𝓕 (V := V) hM a
  constructor
  · intro h
    refine ⟨hM, hMV.mp h.integrand, h.isContinuousLocalMartingale, h.zero, ?_⟩
    intro N C hN hC
    exact h.isCovariation N C hN ((isCovariation_sub_const_left_iff h𝓕 hM hN a).mpr hC)
  · intro h
    refine ⟨hM', hMV.mpr h.integrand, h.isContinuousLocalMartingale, h.zero, ?_⟩
    intro N C hN hC
    exact h.isCovariation N C hN ((isCovariation_sub_const_left_iff h𝓕 hM hN a).mp hC)

/-- The integrator measure `d[M] + |dA|` does not change when a constant is subtracted from `M`. -/
private lemma integratorMeasure_sub_const_eq (h𝓕 : 𝓕.IsCompleteFor P)
    {M A : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (a : ℝ) :
    ∀ᵐ ω ∂P, integratorMeasure 𝓕 P (fun t ω ↦ M t ω - a) A ω =
      integratorMeasure 𝓕 P M A ω := by
  have hcov := indistinguishable_covariation_sub_const_self h𝓕 hM a
  have hpm := (pathMeasure_congr_of_indistinguishable hcov).1
  filter_upwards [hpm] with ω hω
  simp only [integratorMeasure]
  rw [hω]

/-- Subtracting a constant from the semi-martingale does not change the integral relation. -/
private lemma isSemimartingaleIntegral_sub_const_imp (h𝓕 : 𝓕.IsCompleteFor P)
    {X V I : ℝ≥0 → Ω → ℝ} (a : ℝ)
    (h : IsSemimartingaleIntegral 𝓕 P X V I) :
    IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X t ω - a) V I := by
  obtain ⟨M, A, V', I₀, hXdec, hIst, hAV, hVV, hYind⟩ := h
  have hM' : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω - a) :=
    isContinuousLocalMartingale_sub_const h𝓕 hXdec.isContinuousLocalMartingale a
  have hX'dec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X t ω - a)
      (fun t ω ↦ M t ω - a) A :=
    { adapted := fun t ↦ (hXdec.adapted t).sub_const a
      isContinuousLocalMartingale := hM'
      adapted_variation := hXdec.adapted_variation
      continuous_variation := hXdec.continuous_variation
      zero_variation := hXdec.zero_variation
      hasLocallyFiniteVariation := hXdec.hasLocallyFiniteVariation
      indistinguishable := by
        filter_upwards [hXdec.indistinguishable] with ω hω t
        rw [hω t]
        ring }
  have hIst' : IsStochasticIntegral 𝓕 P (fun t ω ↦ M t ω - a) V' I₀ :=
    (isStochasticIntegral_sub_const_iff h𝓕 hXdec.isContinuousLocalMartingale a).mpr hIst
  have hμ : ∀ᵐ ω ∂P,
      integratorMeasure 𝓕 P (fun t ω ↦ M t ω - a) A ω = integratorMeasure 𝓕 P M A ω :=
    integratorMeasure_sub_const_eq h𝓕 (A := A) hXdec.isContinuousLocalMartingale a
  have hVV' : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P (fun t ω ↦ M t ω - a) A ω, V s ω = V' s ω := by
    filter_upwards [hVV, hμ] with ω hω hμω
    rwa [hμω]
  exact (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hX'dec hIst' hAV hVV' (Y := I)).mpr hYind

/-- The relation `V · (X - a) = I` is the same as `V · X = I`. -/
theorem isSemimartingaleIntegral_sub_const_iff (h𝓕 : 𝓕.IsCompleteFor P)
    {X V I : ℝ≥0 → Ω → ℝ} (a : ℝ) :
    IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X t ω - a) V I ↔
      IsSemimartingaleIntegral 𝓕 P X V I := by
  constructor
  · intro h
    have h' := isSemimartingaleIntegral_sub_const_imp h𝓕 (-a) h
    refine IsSemimartingaleIntegral.congr h𝓕 h' ?_ (Indistinguishable.refl P I)
    filter_upwards with ω t
    ring
  · exact isSemimartingaleIntegral_sub_const_imp h𝓕 a

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A process that has a local time at one level is a continuous semi-martingale. -/
theorem isContinuousSemimartingale_of_isSemimartingaleLocalTime (h𝓕 : 𝓕.IsCompleteFor P) {X L : ℝ≥0 → Ω → ℝ} {a : ℝ}
    (hL : IsSemimartingaleLocalTime 𝓕 P X a L) : IsContinuousSemimartingale 𝓕 P X := by
  obtain ⟨I, hI, -⟩ := hL
  exact (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI).1

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A process that has a field of local times is a continuous semi-martingale. -/
theorem isContinuousSemimartingale_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    {L : ℝ → ℝ≥0 → Ω → ℝ} (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) : IsContinuousSemimartingale 𝓕 P X :=
  isContinuousSemimartingale_of_isSemimartingaleLocalTime h𝓕 (hL.isSemimartingaleLocalTime 0)

/-- [kallenberg2021], before Theorem 29.1: a continuous semi-martingale has a local time at every
level. It is almost surely unique, adapted, continuous, and `0` at time `0`. -/
theorem exists_isSemimartingaleLocalTime_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (a : ℝ) :
    (∃ L : ℝ≥0 → Ω → ℝ, IsSemimartingaleLocalTime 𝓕 P X a L) ∧
      (∀ L L' : ℝ≥0 → Ω → ℝ, IsSemimartingaleLocalTime 𝓕 P X a L → IsSemimartingaleLocalTime 𝓕 P X a L' →
        Indistinguishable P L L') ∧
      ∀ L : ℝ≥0 → Ω → ℝ, IsSemimartingaleLocalTime 𝓕 P X a L →
        Adapted 𝓕 L ∧ ∀ᵐ ω ∂P, Continuous (fun t ↦ L t ω) ∧ L 0 ω = 0 := by
  have hsign : ∃ I : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ Real.leftSign (X t ω - a)) I :=
    exists_isSemimartingaleIntegral_comp h𝓕 hX (h := fun x ↦ Real.leftSign (x - a))
      (measurable_real_leftSign.comp (measurable_id.sub_const a)) fun _ ↦ ⟨1, fun x _ ↦ (abs_real_leftSign _).le⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨I, hI⟩ := hsign
    exact ⟨fun t ω ↦ |X t ω - a| - |X 0 ω - a| - I t ω, I, hI, Indistinguishable.refl P _⟩
  · intro L L' hL hL'
    obtain ⟨I, hI, hLind⟩ := hL
    obtain ⟨I', hI', hL'ind⟩ := hL'
    have hII' : Indistinguishable P I I' := isSemimartingaleIntegral_unique h𝓕 hI hI'
    have hR : Indistinguishable P (fun t ω ↦ |X t ω - a| - |X 0 ω - a| - I t ω)
        (fun t ω ↦ |X t ω - a| - |X 0 ω - a| - I' t ω) := by
      filter_upwards [hII'] with ω hω t
      rw [hω t]
    exact (hLind.trans hR).trans hL'ind.symm
  · intro L hL
    obtain ⟨I, hI, hLind⟩ := hL
    have hIsm : IsContinuousSemimartingale 𝓕 P I :=
      (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI).2
    have hI0 : ∀ᵐ ω ∂P, I 0 ω = 0 := ae_apply_zero_eq_zero_of_isSemimartingaleIntegral hI
    have hLcont : ∀ᵐ ω ∂P, Continuous fun t ↦ L t ω := by
      filter_upwards [IsContinuousSemimartingale.continuous hX,
        IsContinuousSemimartingale.continuous hIsm, hLind] with ω hXc hIc hLω
      have hRc : Continuous fun t ↦ |X t ω - a| - |X 0 ω - a| - I t ω :=
        ((hXc.sub continuous_const).abs.sub continuous_const).sub hIc
      exact hRc.congr (fun t ↦ (hLω t).symm)
    have hL0 : ∀ᵐ ω ∂P, L 0 ω = 0 := by
      filter_upwards [hLind, hI0] with ω hLω hI0ω
      rw [hLω 0, hI0ω]
      ring
    have hRad : Adapted 𝓕 (fun t ω ↦ |X t ω - a| - |X 0 ω - a| - I t ω) := by
      intro t
      have hXt : Measurable[𝓕 t] (fun ω ↦ |X t ω - a|) :=
        continuous_abs.measurable.comp ((IsContinuousSemimartingale.adapted hX t).sub_const a)
      have hX0 : Measurable[𝓕 t] (fun ω ↦ |X 0 ω - a|) :=
        ((continuous_abs.measurable.comp ((IsContinuousSemimartingale.adapted hX 0).sub_const a)).mono
          (𝓕.mono (bot_le : (0 : ℝ≥0) ≤ t)) le_rfl)
      exact (hXt.sub hX0).sub (IsContinuousSemimartingale.adapted hIsm t)
    have hLad : Adapted 𝓕 L :=
      (stronglyAdapted_of_indistinguishable h𝓕 hRad.stronglyAdapted hLind.symm).adapted
    refine ⟨hLad, ?_⟩
    filter_upwards [hLcont, hL0] with ω hc h0
    exact ⟨hc, h0⟩

/-- [kallenberg2021], before Theorem 29.1: the local time of `X` at `a` is the local time of `X - a`
at `0`. -/
theorem isSemimartingaleLocalTime_sub_iff (h𝓕 : 𝓕.IsCompleteFor P) (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (L : ℝ≥0 → Ω → ℝ) :
    IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ X t ω - a) 0 L ↔ IsSemimartingaleLocalTime 𝓕 P X a L := by
  unfold IsSemimartingaleLocalTime
  simp only [sub_zero]
  constructor
  · rintro ⟨I, hI, hLind⟩
    have hI' : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X t ω - a)
        (fun t ω ↦ Real.leftSign (X t ω - a)) I := by
      simpa only [sub_zero] using hI
    refine ⟨I, (isSemimartingaleIntegral_sub_const_iff h𝓕 a).mp hI', ?_⟩
    simpa only [sub_zero] using hLind
  · rintro ⟨I, hI, hLind⟩
    refine ⟨I, (isSemimartingaleIntegral_sub_const_iff h𝓕 a).mpr hI, ?_⟩
    simpa only [sub_zero] using hLind

end Stochastic

end Kallenberg.Internal.LocalTime
