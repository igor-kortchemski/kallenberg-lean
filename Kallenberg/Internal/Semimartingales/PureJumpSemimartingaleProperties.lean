/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.LocalMartingaleIntegralClosure
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities

/-! # Purely discontinuous semi-martingales: basic properties, and the common tools of part B

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.MartingaleParts`. The common
tools are: invariance of the relations under indistinguishability, linearity of the class of purely
discontinuous semi-martingales, nonnegative local martingales and super-martingales, and the regular
local martingales with bracket `0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Invariance under indistinguishability -/

section Congr

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Used for [kallenberg2021], Theorem 20.4: for a complete filtration, a process indistinguishable
from a semi-martingale is a semi-martingale. -/
theorem IsSemimartingale.congr (h𝓕 : 𝓕.IsCompleteFor P) {X X' : ℝ≥0 → Ω → ℝ} (h : IsSemimartingale 𝓕 P X)
    (hX : Indistinguishable P X X') : IsSemimartingale 𝓕 P X' := by
  obtain ⟨M, A, hdec⟩ := h
  exact ⟨M, A, IsSemimartingaleDecomposition.congr h𝓕 hdec hX⟩

/-- Used for [kallenberg2021], Theorem 20.4: the relation `Y = V · X` is unchanged if the three
processes are replaced by indistinguishable ones. -/
theorem IsPredictableIntegral.congr_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {X V Y X' V' Y' : ℝ≥0 → Ω → ℝ}
    (h : IsPredictableIntegral 𝓕 P X V Y) (hX : Indistinguishable P X X') (hV : Indistinguishable P V V')
    (hY : Indistinguishable P Y Y') : IsPredictableIntegral 𝓕 P X' V' Y' := by
  obtain ⟨U, hU, hVU⟩ := h.1.isPredictableProcess
  exact IsPredictableIntegral.congr h𝓕 h hX ⟨U, hU, hV.symm.trans hVU⟩ (hV.mono fun ω h t _ ↦ h t) hY

/-- Used for [kallenberg2021], Theorem 20.14: for a complete filtration, a process indistinguishable
from a purely discontinuous semi-martingale is a purely discontinuous semi-martingale. -/
theorem IsPurelyDiscontinuousSemimartingale.congr (h𝓕 : 𝓕.IsCompleteFor P) {X X' : ℝ≥0 → Ω → ℝ}
    (h : IsPurelyDiscontinuousSemimartingale 𝓕 P X) (hX : Indistinguishable P X X') : IsPurelyDiscontinuousSemimartingale 𝓕 P X' := by
  obtain ⟨M, A, hdec, hN⟩ := h
  exact ⟨M, A, IsSemimartingaleDecomposition.congr h𝓕 hdec hX, hN⟩

/-- Used for [kallenberg2021], Theorem 20.14: a purely discontinuous semi-martingale is a
semi-martingale. -/
theorem IsPurelyDiscontinuousSemimartingale.isSemimartingale {X : ℝ≥0 → Ω → ℝ} (h : IsPurelyDiscontinuousSemimartingale 𝓕 P X) :
    IsSemimartingale 𝓕 P X := by
  obtain ⟨M, A, hdec, -⟩ := h
  exact ⟨M, A, hdec⟩

end Congr

/-! ### Purely discontinuous semi-martingales -/

section PurelyDiscontinuous

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], before Theorem 20.14: the definition of a purely discontinuous semi-martingale
does not depend on the decomposition `X = M + A`. -/
theorem isPurelyDiscontinuousSemimartingale_iff_of_decomposition (h𝓕 : 𝓕.IsCompleteFor P) {X M A : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleDecomposition 𝓕 P X M A) :
    IsPurelyDiscontinuousSemimartingale 𝓕 P X ↔ ∃ N : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n, IsLocalMartingale 𝓕 P (N n) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ N n t ω) ∧ HasLocallyFiniteVariation P (N n)) ∧
        ∀ t : ℝ≥0, 0 < t →
          Tendsto (fun n ↦ ∫⁻ ω, runningSup (fun s ω ↦ M s ω - N n s ω) t ω ^ 2 ∂P) atTop (𝓝 0) := by
  refine ⟨?_, fun h ↦ ⟨M, A, hX, h⟩⟩
  rintro ⟨M', A', hX', N, hN, hlim⟩
  have hD : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω - M' t ω := IsLocalMartingale.sub h𝓕 hX.isLocalMartingale hX'.isLocalMartingale
    (hX.isCadlag_martingale.mono fun ω h ↦ h.isRightContinuous) (hX'.isCadlag_martingale.mono fun ω h ↦ h.isRightContinuous)
  have hDc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω - M' t ω := by
    filter_upwards [hX.isCadlag_martingale, hX'.isCadlag_martingale] with ω h1 h2 using h1.fun_sub h2
  have hDv : HasLocallyFiniteVariation P fun t ω ↦ M t ω - M' t ω := by
    filter_upwards [hasLocallyFiniteVariation_sub hX'.hasLocallyFiniteVariation hX.hasLocallyFiniteVariation, hX.indistinguishable,
      hX'.indistinguishable] with ω h1 h2 h3
    rwa [show (fun t ↦ M t ω - M' t ω) = fun t ↦ A' t ω - A t ω from funext fun t ↦ by linarith [h2 t, h3 t]]
  refine ⟨fun n t ω ↦ N n t ω + (M t ω - M' t ω), fun n ↦ ⟨?_, ?_, hasLocallyFiniteVariation_add (hN n).2.2 hDv⟩, fun t ht ↦ ?_⟩
  · exact IsLocalMartingale.add h𝓕 (hN n).1 hD ((hN n).2.1.mono fun ω h ↦ h.isRightContinuous) (hDc.mono fun ω h ↦ h.isRightContinuous)
  · filter_upwards [(hN n).2.1, hDc] with ω h1 h2 using h1.fun_add h2
  · convert hlim t ht using 5 with n ω
    exact runningSup_congr fun s ↦ by ring

omit [𝓕.IsRightContinuous] in
/-- Check of `IsPurelyDiscontinuousSemimartingale`: an adapted regular process of locally finite
variation is purely discontinuous, even if it is continuous. -/
theorem isPurelyDiscontinuousSemimartingale_of_hasLocallyFiniteVariation {A : ℝ≥0 → Ω → ℝ}
    (hA : Adapted 𝓕 A) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) (hfv : HasLocallyFiniteVariation P A) :
    IsPurelyDiscontinuousSemimartingale 𝓕 P A := by
  have h0 : IsLocalMartingale 𝓕 P fun _ : ℝ≥0 ↦ A 0 := (isCovariation_const (P := P) (hA 0)).1.toIsLocalMartingale
  have hv0 : HasLocallyFiniteVariation P fun _ : ℝ≥0 ↦ A 0 := .of_forall fun ω ↦
    locallyBoundedVariationOn_of_monotone monotone_const
  refine ⟨fun _ ↦ A 0, fun t ω ↦ A t ω - A 0 ω, ?_, fun _ _ ↦ A 0, fun _ ↦ ⟨h0, .of_forall fun ω ↦ IsCadlag.const, hv0⟩, fun t _ ↦ ?_⟩
  · exact
      { adapted := hA
        isLocalMartingale := h0
        isCadlag_martingale := .of_forall fun ω ↦ IsCadlag.const
        adapted_variation := fun t ↦ (hA t).sub ((hA 0).mono (𝓕.mono zero_le) le_rfl)
        isCadlag_variation := hcad.mono fun ω h ↦ h.fun_sub IsCadlag.const
        zero_variation := .of_forall fun ω ↦ sub_self _
        hasLocallyFiniteVariation := hasLocallyFiniteVariation_sub hfv hv0
        indistinguishable := .of_forall fun ω t ↦ by ring }
  · simp [runningSup]

/-- Used for [kallenberg2021], Theorem 20.14: a linear combination of purely discontinuous
semi-martingales is purely discontinuous. -/
theorem isPurelyDiscontinuousSemimartingale_linear (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsPurelyDiscontinuousSemimartingale 𝓕 P X) (hY : IsPurelyDiscontinuousSemimartingale 𝓕 P Y) (a b : ℝ) :
    IsPurelyDiscontinuousSemimartingale 𝓕 P fun t ω ↦ a * X t ω + b * Y t ω := by
  obtain ⟨M, A, hdec, N, hN, hlim⟩ := hX
  obtain ⟨M', A', hdec', N', hN', hlim'⟩ := hY
  refine ⟨_, _, IsSemimartingaleDecomposition.linear h𝓕 hdec hdec' a b, fun n t ω ↦ a * N n t ω + b * N' n t ω, fun n ↦ ⟨?_, ?_, ?_⟩,
    fun t ht ↦ ?_⟩
  · exact IsLocalMartingale.add h𝓕 (IsLocalMartingale.const_mul (hN n).1 a) (IsLocalMartingale.const_mul (hN' n).1 b)
      ((hN n).2.1.mono fun ω h ↦ h.isRightContinuous.const_smul a) ((hN' n).2.1.mono fun ω h ↦ h.isRightContinuous.const_smul b)
  · filter_upwards [(hN n).2.1, (hN' n).2.1] with ω h1 h2 using (h1.const_smul a).fun_add (h2.const_smul b)
  · exact hasLocallyFiniteVariation_add (hasLocallyFiniteVariation_const_mul (hN n).2.2 a)
      (hasLocallyFiniteVariation_const_mul (hN' n).2.2 b)
  · have hmeas (n : ℕ) : AEMeasurable (fun ω ↦ runningSup (fun s ω ↦ M s ω - N n s ω) t ω) P := by
      refine aemeasurable_runningSup _ (fun s ↦ ?_) ?_ t
      · exact (((hdec.isLocalMartingale.stronglyAdapted s).sub ((hN n).1.stronglyAdapted s)).mono (𝓕.le s)).measurable.aemeasurable
      · filter_upwards [hdec.isCadlag_martingale, (hN n).2.1] with ω h1 h2 using (h1.fun_sub h2).isRightContinuous
    have hle (n : ℕ) : ∫⁻ ω, runningSup (fun s ω ↦ (a * M s ω + b * M' s ω) - (a * N n s ω + b * N' n s ω)) t ω ^ 2 ∂P ≤
        4 * (‖a‖ₑ ^ 2 * ∫⁻ ω, runningSup (fun s ω ↦ M s ω - N n s ω) t ω ^ 2 ∂P +
          ‖b‖ₑ ^ 2 * ∫⁻ ω, runningSup (fun s ω ↦ M' s ω - N' n s ω) t ω ^ 2 ∂P) := by
      rw [← lintegral_const_mul' _ _ (by finiteness), ← lintegral_const_mul' _ _ (by finiteness),
        ← lintegral_add_left' (((hmeas n).pow_const 2).const_mul _), ← lintegral_const_mul' _ _ (by finiteness)]
      refine lintegral_mono fun ω ↦ ?_
      have h1 : runningSup (fun s ω ↦ (a * M s ω + b * M' s ω) - (a * N n s ω + b * N' n s ω)) t ω ≤
          ‖a‖ₑ * runningSup (fun s ω ↦ M s ω - N n s ω) t ω + ‖b‖ₑ * runningSup (fun s ω ↦ M' s ω - N' n s ω) t ω := by
        rw [← runningSup_const_mul, ← runningSup_const_mul]
        refine le_of_eq_of_le (runningSup_congr fun s ↦ ?_) (runningSup_add_le _ _ t ω)
        simp only [Pi.add_apply]
        ring
      refine (pow_le_pow_left' h1 2).trans ((add_sq_le_four_mul _ _).trans_eq ?_)
      rw [mul_pow, mul_pow]
    have h0 : Tendsto (fun n ↦ 4 * (‖a‖ₑ ^ 2 * ∫⁻ ω, runningSup (fun s ω ↦ M s ω - N n s ω) t ω ^ 2 ∂P +
        ‖b‖ₑ ^ 2 * ∫⁻ ω, runningSup (fun s ω ↦ M' s ω - N' n s ω) t ω ^ 2 ∂P)) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (a := ‖a‖ₑ ^ 2) (hlim t ht) (.inr (by finiteness))
      have h2 := ENNReal.Tendsto.const_mul (a := ‖b‖ₑ ^ 2) (hlim' t ht) (.inr (by finiteness))
      simpa using ENNReal.Tendsto.const_mul (a := 4) (h1.add h2) (.inr (by finiteness))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le) hle

/-- Used for [kallenberg2021], Theorem 20.14: if `X` is a purely discontinuous semi-martingale and
`ξ` is measurable for `𝓕 0`, integrable or not, then `X + ξ` is purely discontinuous. -/
theorem isPurelyDiscontinuousSemimartingale_add_initial (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsPurelyDiscontinuousSemimartingale 𝓕 P X) {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    IsPurelyDiscontinuousSemimartingale 𝓕 P fun t ω ↦ X t ω + ξ ω := by
  have h1 : IsPurelyDiscontinuousSemimartingale 𝓕 P fun _ : ℝ≥0 ↦ ξ :=
    isPurelyDiscontinuousSemimartingale_of_hasLocallyFiniteVariation (fun t ↦ hξ.mono (𝓕.mono zero_le) le_rfl)
      (.of_forall fun ω ↦ IsCadlag.const) (.of_forall fun ω ↦ locallyBoundedVariationOn_of_monotone monotone_const)
  simpa only [one_mul] using isPurelyDiscontinuousSemimartingale_linear h𝓕 hX h1 1 1

/-- Used for [kallenberg2021], Theorem 20.14: if `X` is a purely discontinuous semi-martingale, so
is `X - X_0`. -/
theorem isPurelyDiscontinuousSemimartingale_sub_initial (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsPurelyDiscontinuousSemimartingale 𝓕 P X) : IsPurelyDiscontinuousSemimartingale 𝓕 P fun t ω ↦ X t ω - X 0 ω := by
  obtain ⟨M, A, hdec, -⟩ := id hX
  simpa only [sub_eq_add_neg] using isPurelyDiscontinuousSemimartingale_add_initial h𝓕 hX (ξ := fun ω ↦ -X 0 ω) (hdec.adapted 0).neg

end PurelyDiscontinuous

/-! ### Nonnegative local martingales and super-martingales -/

section Supermartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- A nonnegative local martingale `Z` with `Z_0` integrable is a super-martingale. The paths need
not be regular. -/
theorem supermartingale_of_isLocalMartingale_of_nonneg {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalMartingale 𝓕 P Z)
    (hnonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) (h0 : Integrable (Z 0) P) : Supermartingale Z 𝓕 P := by
  obtain ⟨τ, hτ, hm⟩ := hZ.exists_localizing
  have hW (n : ℕ) : Martingale (stoppedProcess Z (τ n)) 𝓕 P := by
    convert (hm n).add (martingale_const_fun 𝓕 P (hZ.stronglyAdapted 0) h0) using 1
    funext t ω
    simp
  have hWnonneg (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ stoppedProcess Z (τ n) t ω := hnonneg.mono fun ω h t ↦ h _
  have hlim (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ stoppedProcess Z (τ n) t ω) atTop (𝓝 (Z t ω)) := by
    filter_upwards [hτ.tendsto_top] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
    exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
  have hmeas (t : ℝ≥0) : AEStronglyMeasurable (Z t) P := ((hZ.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
  have hint (t : ℝ≥0) : Integrable (Z t) P := by
    refine ⟨hmeas t, ?_⟩
    have h1 (n : ℕ) : ∫⁻ ω, ‖stoppedProcess Z (τ n) t ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, Z 0 ω ∂P) := by
      have h2 := (hW n).setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
      simp only [setIntegral_univ, stoppedProcess_zero_time] at h2
      rw [h2, ofReal_integral_eq_lintegral_ofReal ((hW n).integrable t) ((hWnonneg n).mono fun ω h ↦ h t)]
      refine lintegral_congr_ae ?_
      filter_upwards [hWnonneg n] with ω h using Real.enorm_of_nonneg (h t)
    calc ∫⁻ ω, ‖Z t ω‖ₑ ∂P = ∫⁻ ω, liminf (fun n ↦ ‖stoppedProcess Z (τ n) t ω‖ₑ) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim t] with ω h using h.enorm.liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ‖stoppedProcess Z (τ n) t ω‖ₑ ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ ((hW n).integrable t).aestronglyMeasurable.enorm
      _ = ENNReal.ofReal (∫ ω, Z 0 ω ∂P) := by simp only [h1, liminf_const]
      _ < ∞ := ENNReal.ofReal_lt_top
  refine ⟨hZ.stronglyAdapted, fun s t hst ↦ ?_, hint⟩
  -- the variables `min (Z_t) (Z^{τ n}_t)` are dominated by `Z_t` and converge to it
  let H : ℕ → Ω → ℝ := fun n ω ↦ min (Z t ω) (stoppedProcess Z (τ n) t ω)
  have hHint (n : ℕ) : Integrable (H n) P := (hint t).inf ((hW n).integrable t)
  have hHlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ H n ω) atTop (𝓝 (Z t ω)) := by
    filter_upwards [hlim t] with ω h
    simpa only [min_self] using (tendsto_const_nhds (x := Z t ω)).min h
  have hHle (n : ℕ) : ∀ᵐ ω ∂P, ‖H n ω‖ ≤ Z t ω := by
    filter_upwards [hnonneg, hWnonneg n] with ω h1 h2
    rw [Real.norm_of_nonneg (le_min (h1 t) (h2 t))]
    exact min_le_left _ _
  have hL1 := tendsto_condExpL1_of_dominated_convergence (𝓕.le s) (Z t) (fun n ↦ (hHint n).aestronglyMeasurable) (hint t) hHle hHlim
  obtain ⟨φ, hφ, hφlim⟩ := (tendstoInMeasure_of_tendsto_Lp hL1).exists_seq_tendsto_ae
  have h1 : ∀ᵐ ω ∂P, ∀ n, (P[H n | 𝓕 s]) ω ≤ stoppedProcess Z (τ n) s ω := by
    refine ae_all_iff.2 fun n ↦ ?_
    filter_upwards [condExp_mono (m := 𝓕 s) (hHint n) ((hW n).integrable t) (.of_forall fun ω ↦ min_le_right _ _),
      (hW n).condExp_ae_eq hst] with ω h2 h3
    exact h2.trans h3.le
  filter_upwards [hφlim, h1, hlim s, ae_all_iff.2 fun n ↦ condExp_ae_eq_condExpL1 (𝓕.le s) (H n),
    condExp_ae_eq_condExpL1 (𝓕.le s) (Z t)] with ω h2 h3 h4 h5 h6
  rw [h6]
  exact le_of_tendsto_of_tendsto' h2 (h4.comp hφ.tendsto_atTop) fun k ↦ (h5 (φ k)).symm.le.trans (h3 (φ k))

/-- The product of a nonnegative super-martingale and of an adapted process `E` with values in
`[0, 1]`, almost surely nonincreasing in time, is a super-martingale. -/
theorem supermartingale_mul_of_antitone {Z E : ℝ≥0 → Ω → ℝ} (hZ : Supermartingale Z 𝓕 P) (hnonneg : ∀ t, 0 ≤ᵐ[P] Z t)
    (hE : Adapted 𝓕 E) (hanti : ∀ᵐ ω ∂P, Antitone fun t ↦ E t ω) (hE01 : ∀ᵐ ω ∂P, ∀ t, E t ω ∈ Set.Icc (0 : ℝ) 1) :
    Supermartingale (fun t ω ↦ E t ω * Z t ω) 𝓕 P := by
  have hEm (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (E t) := (hE t).stronglyMeasurable
  have hEb (t : ℝ≥0) : ∀ᵐ ω ∂P, ‖E t ω‖ ≤ 1 := by
    filter_upwards [hE01] with ω h
    rw [Real.norm_of_nonneg (h t).1]
    exact (h t).2
  have hint (s t : ℝ≥0) : Integrable (fun ω ↦ E s ω * Z t ω) P :=
    (hZ.integrable t).bdd_mul ((hEm s).mono (𝓕.le s)).aestronglyMeasurable (hEb s)
  refine ⟨fun t ↦ (hEm t).mul (hZ.stronglyAdapted t), fun s t hst ↦ ?_, fun t ↦ hint t t⟩
  have h1 : (fun ω ↦ E t ω * Z t ω) ≤ᵐ[P] fun ω ↦ E s ω * Z t ω := by
    filter_upwards [hanti, hnonneg t] with ω h2 h3 using mul_le_mul_of_nonneg_right (h2 hst) h3
  filter_upwards [condExp_mono (m := 𝓕 s) (hint t t) (hint s t) h1,
    condExp_stronglyMeasurable_mul_of_bound (𝓕.le s) (hEm s) (hZ.integrable t) 1 (hEb s), hZ.condExp_ae_le hst, hE01] with ω h2 h3 h4 h5
  refine h2.trans (le_of_eq_of_le h3 ?_)
  exact mul_le_mul_of_nonneg_left h4 (h5 s).1

end Supermartingales

/-! ### Regular local martingales with bracket `0` -/

section ZeroBracket

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- If `M` is a regular local martingale with `[M] = 0`, then almost surely `M_t = M_0` for all `t`.
-/
theorem ae_eq_initial_of_isOptionalCovariation_self_zero (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (h0 : IsOptionalCovariation 𝓕 P M M fun _ _ ↦ 0) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω := by
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω - M 0 ω
  have hL : IsLocalMartingale 𝓕 P L := IsLocalMartingale.sub_initial hM
  have hLc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω := hcad.mono fun ω h ↦ h.fun_sub IsCadlag.const
  have hMs := (isSemimartingale_of_isOptionalCovariation h0).1
  have hLs := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 L hL hLc
  have h1 : IsOptionalCovariation 𝓕 P L L fun _ _ ↦ 0 :=
    (isOptionalCovariation_sub_initial_iff h𝓕 hMs hLs _).1
      (isOptionalCovariation_comm.1 ((isOptionalCovariation_sub_initial_iff h𝓕 hMs hMs _).1 h0))
  -- the integral `I = L_- · L` satisfies `L² = 2 I`
  obtain ⟨I, -, hI, -, -⟩ := id h1
  have h2 := (isOptionalCovariation_self_iff h𝓕 hI _).1 h1
  have h3 : ∀ᵐ ω ∂P, ∀ t, L t ω ^ 2 = 2 * I t ω := by
    filter_upwards [h2] with ω h t
    have h4 := h t
    have h5 : L 0 ω = 0 := sub_self _
    rw [h5] at h4
    linarith
  have hI0 : I 0 =ᵐ[P] 0 := by
    filter_upwards [h3] with ω h
    have h4 := h 0
    have h5 : L 0 ω = 0 := sub_self _
    rw [h5] at h4
    simp only [Pi.zero_apply]
    linarith
  have hInonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ I t ω := h3.mono fun ω h t ↦ by linarith [h t, sq_nonneg (L t ω)]
  have hIs := supermartingale_of_isLocalMartingale_of_nonneg (isLocalMartingale_predictableIntegral h𝓕 hL hI) hInonneg
    ((integrable_zero Ω ℝ P).congr hI0.symm)
  have hLt (t : ℝ≥0) : L t =ᵐ[P] fun _ ↦ 0 := by
    have h4 : ∫ ω, I t ω ∂P ≤ 0 := by
      have h5 := hIs.setIntegral_le (zero_le (a := t)) MeasurableSet.univ
      rwa [setIntegral_univ, setIntegral_univ, integral_congr_ae hI0, Pi.zero_def, integral_zero] at h5
    have h5 : 0 ≤ᵐ[P] I t := hInonneg.mono fun ω h ↦ h t
    have h6 := (integral_eq_zero_iff_of_nonneg_ae h5 (hIs.integrable t)).1 (h4.antisymm (integral_nonneg_of_ae h5))
    filter_upwards [h3, h6] with ω h7 h8
    have h9 := h7 t
    rw [h8, Pi.zero_apply, mul_zero] at h9
    exact pow_eq_zero_iff two_ne_zero |>.1 h9
  filter_upwards [indistinguishable_of_forall_ae_eq_of_isRightContinuous (hLc.mono fun ω h ↦ h.isRightContinuous)
    (.of_forall fun ω ↦ IsRightContinuous.const) hLt] with ω h t
  exact sub_eq_zero.1 (h t)

end ZeroBracket

end Kallenberg.Internal.Semimartingales
