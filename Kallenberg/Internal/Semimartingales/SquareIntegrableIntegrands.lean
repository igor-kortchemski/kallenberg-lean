/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.PredictableBracketCauchySchwarz
public import Kallenberg.Internal.Semimartingales.PredictableIntegralMeasurability
public import Kallenberg.Internal.Semimartingales.PathVariation

/-! # The class L²(M) and existence of the Stieltjes integrals with respect to ⟨M, N⟩

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Predictable processes: sections, sums and multiples -/

section Predictable

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Almost every path of a predictable process is a Borel function of time. -/
theorem ae_measurable_path_of_isPredictableProcess {V : ℝ≥0 → Ω → ℝ} (hV : IsPredictableProcess 𝓕 P V) :
    ∀ᵐ ω ∂P, Measurable fun s ↦ V s ω := by
  obtain ⟨V', hV', hVV'⟩ := hV
  filter_upwards [hVV'] with ω hω
  rw [show (fun s ↦ V s ω) = fun s ↦ V' s ω from funext hω]
  exact measurable_section_of_isStronglyProgressive hV'.isStronglyProgressive ω

/-- A sum of predictable processes is predictable. -/
theorem isPredictableProcess_add {U V : ℝ≥0 → Ω → ℝ} (hU : IsPredictableProcess 𝓕 P U) (hV : IsPredictableProcess 𝓕 P V) :
    IsPredictableProcess 𝓕 P fun t ω ↦ U t ω + V t ω := by
  obtain ⟨U', hU', hUU'⟩ := hU
  obtain ⟨V', hV', hVV'⟩ := hV
  refine ⟨fun t ω ↦ U' t ω + V' t ω, StronglyMeasurable.add hU' hV', ?_⟩
  filter_upwards [hUU', hVV'] with ω h1 h2 t
  rw [h1 t, h2 t]

/-- A multiple of a predictable process is predictable. -/
theorem isPredictableProcess_const_mul (c : ℝ) {V : ℝ≥0 → Ω → ℝ} (hV : IsPredictableProcess 𝓕 P V) :
    IsPredictableProcess 𝓕 P fun t ω ↦ c * V t ω := by
  obtain ⟨V', hV', hVV'⟩ := hV
  refine ⟨fun t ω ↦ c * V' t ω, StronglyMeasurable.const_mul hV' c, ?_⟩
  filter_upwards [hVV'] with ω h t
  rw [h t]

end Predictable

/-! ### The class `L²(M)` -/

section Class

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- If `U` is predictable and `|U| ≤ |V|` on `(0, ∞)`, almost surely, with `V` in `L²(M)`, then `U`
is in `L²(M)`. -/
theorem isPredictableL2Integrand_of_enorm_le {M U V : ℝ≥0 → Ω → ℝ} (hU : IsPredictableProcess 𝓕 P U)
    (hV : IsPredictableL2Integrand 𝓕 P M V) (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ‖U t ω‖ₑ ≤ ‖V t ω‖ₑ) :
    IsPredictableL2Integrand 𝓕 P M U := by
  obtain ⟨Q, hQ, hfin⟩ := hV.exists_lt_top
  refine ⟨hU, Q, hQ, ?_⟩
  filter_upwards [hfin, h] with ω h1 h2 t
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_) (h1 t)
  exact pow_le_pow_left' (h2 s hs.1) 2

/-- A multiple of an integrand of `L²(M)` is in `L²(M)`. -/
theorem isPredictableL2Integrand_const_mul {M V : ℝ≥0 → Ω → ℝ} (hV : IsPredictableL2Integrand 𝓕 P M V) (c : ℝ) :
    IsPredictableL2Integrand 𝓕 P M fun t ω ↦ c * V t ω := by
  obtain ⟨Q, hQ, hfin⟩ := hV.exists_lt_top
  refine ⟨isPredictableProcess_const_mul c hV.isPredictableProcess, Q, hQ, ?_⟩
  filter_upwards [hfin] with ω h1 t
  have h2 : increasingIntegral (fun s ω ↦ ‖c * V s ω‖ₑ ^ 2) Q t ω =
      ‖c‖ₑ ^ 2 * increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω := by
    simp only [increasingIntegral, enorm_mul, mul_pow]
    exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)
  rw [h2]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top) (h1 t)

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- For `V` in `L²(M)`, the integral `V² · ⟨M⟩` is finite for every version of `⟨M⟩`. -/
theorem ae_increasingIntegral_lt_top_of_isPredictableL2Integrand (h𝓕 : 𝓕.IsCompleteFor P) {M V Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hV : IsPredictableL2Integrand 𝓕 P M V) (hQ : IsPredictableCovariation 𝓕 P M M Q) :
    ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞ := by
  obtain ⟨Q', hQ', hfin⟩ := hV.exists_lt_top
  have h := (exists_isPredictableCovariation_and_unique h𝓕 hM hM).2 Q Q' hQ hQ'
  filter_upwards [hfin, (pathMeasure_congr_of_indistinguishable h).1] with ω h1 h2 t
  have h3 := h1 t
  rw [increasingIntegral] at h3 ⊢
  rwa [h2]

/-- The locally bounded, predictable processes are in `L²(M)`. -/
theorem isPredictableL2Integrand_of_isLocallyBoundedPredictable (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hV : IsLocallyBoundedPredictable 𝓕 P V) : IsPredictableL2Integrand 𝓕 P M V := by
  obtain ⟨Q, hQ⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hM hM).1
  obtain ⟨τ, hτ, hb⟩ := hV.exists_localizing
  choose C hC using hb
  refine ⟨hV.isPredictableProcess, Q, hQ, ?_⟩
  filter_upwards [hτ.tendsto_top, ae_all_iff.2 hC, ae_monotone_of_isPredictableCovariation_self h𝓕 hM hQ,
    hQ.isCadlag_compensator] with ω h1 h2 h3 h4 t
  obtain ⟨n, hn⟩ := (h1.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  calc increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω
      ≤ ∫⁻ _ in Set.Ioc 0 t, ENNReal.ofReal (C n) ^ 2 ∂pathMeasure fun s ↦ Q s ω := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ pow_le_pow_left' ?_ 2
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (h2 n s hs.1 ((WithTop.coe_le_coe.2 hs.2).trans (le_of_lt hn)))
    _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (pathMeasure_lt_top h3 h4.isRightContinuous t)

/-- Check of `IsPredictableL2Integrand`: the class `L²(M)` does not depend on the version of `⟨M⟩`,
and it contains the locally bounded, predictable processes. -/
theorem isPredictableL2Integrand_iff_and_of_isLocallyBoundedPredictable (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hQ : IsPredictableCovariation 𝓕 P M M Q) (V : ℝ≥0 → Ω → ℝ) :
    (IsPredictableL2Integrand 𝓕 P M V ↔ IsPredictableProcess 𝓕 P V ∧
      ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞) ∧
      (IsLocallyBoundedPredictable 𝓕 P V → IsPredictableL2Integrand 𝓕 P M V) :=
  ⟨⟨fun h ↦ ⟨h.isPredictableProcess, ae_increasingIntegral_lt_top_of_isPredictableL2Integrand h𝓕 hM h hQ⟩,
    fun h ↦ ⟨h.1, Q, hQ, h.2⟩⟩, isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 hM⟩

/-- A sum of integrands of `L²(M)` is in `L²(M)`. -/
theorem isPredictableL2Integrand_add (h𝓕 : 𝓕.IsCompleteFor P) {M U V : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    (hU : IsPredictableL2Integrand 𝓕 P M U) (hV : IsPredictableL2Integrand 𝓕 P M V) :
    IsPredictableL2Integrand 𝓕 P M fun t ω ↦ U t ω + V t ω := by
  obtain ⟨Q, hQ⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hM hM).1
  refine ⟨isPredictableProcess_add hU.isPredictableProcess hV.isPredictableProcess, Q, hQ, ?_⟩
  filter_upwards [ae_increasingIntegral_lt_top_of_isPredictableL2Integrand h𝓕 hM hU hQ,
    ae_increasingIntegral_lt_top_of_isPredictableL2Integrand h𝓕 hM hV hQ,
    ae_measurable_path_of_isPredictableProcess hU.isPredictableProcess] with ω h1 h2 h3 t
  have h4 (x y : ℝ) : ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
    have h5 : |x + y| ^ 2 ≤ 2 * |x| ^ 2 + 2 * |y| ^ 2 := by
      rw [sq_abs, sq_abs, sq_abs]
      nlinarith [sq_nonneg (x - y)]
    have h6 := ENNReal.ofReal_le_ofReal h5
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow (abs_nonneg _),
      ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_ofNat] at h6
    simpa only [Real.enorm_eq_ofReal_abs] using h6
  have h5 : Measurable fun s ↦ 2 * ‖U s ω‖ₑ ^ 2 := (h3.enorm.pow_const 2).const_mul 2
  refine lt_of_le_of_lt (lintegral_mono fun s ↦ h4 (U s ω) (V s ω)) ?_
  rw [lintegral_add_left h5, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top (h1 t), ENNReal.mul_lt_top ENNReal.ofNat_lt_top (h2 t)⟩

/-- `⟨a M + b N⟩ = a² ⟨M⟩ + 2 a b ⟨M, N⟩ + b² ⟨N⟩`. -/
private lemma isPredictableCovariation_self_linear (h𝓕 : 𝓕.IsCompleteFor P) {M N Q R C : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) (hQ : IsPredictableCovariation 𝓕 P M M Q)
    (hR : IsPredictableCovariation 𝓕 P N N R) (hC : IsPredictableCovariation 𝓕 P M N C) (a b : ℝ) :
    IsPredictableCovariation 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) (fun t ω ↦ a * M t ω + b * N t ω)
      fun t ω ↦ a * (a * Q t ω + b * C t ω) + b * (a * C t ω + b * R t ω) := by
  have hL := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hN).2 a b
  have h1 := isPredictableCovariation_linear h𝓕 hQ (isPredictableCovariation_comm.1 hC) a b
  have h2 := isPredictableCovariation_linear h𝓕 hC hR a b
  exact isPredictableCovariation_linear h𝓕 (isPredictableCovariation_comm.1 h1) (isPredictableCovariation_comm.1 h2) a b

/-- If `V` is in `L²(M)` and in `L²(N)`, it is in `L²(a M + b N)`. -/
theorem isPredictableL2Integrand_linear_integrator (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) (hVM : IsPredictableL2Integrand 𝓕 P M V)
    (hVN : IsPredictableL2Integrand 𝓕 P N V) (a b : ℝ) :
    IsPredictableL2Integrand 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) V := by
  obtain ⟨Q, hQ⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hM hM).1
  obtain ⟨R, hR⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hN hN).1
  obtain ⟨C, hC⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hM hN).1
  have hlin := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hN).2
  have hS := isPredictableCovariation_self_linear h𝓕 hM hN hQ hR hC a b
  have hD := isPredictableCovariation_self_linear h𝓕 hM hN hQ hR hC a (-b)
  refine ⟨hVM.isPredictableProcess, _, hS, ?_⟩
  filter_upwards [ae_increasingIntegral_lt_top_of_isPredictableL2Integrand h𝓕 hM hVM hQ,
    ae_increasingIntegral_lt_top_of_isPredictableL2Integrand h𝓕 hN hVN hR,
    ae_monotone_of_isPredictableCovariation_self h𝓕 hM hQ, hQ.isCadlag_compensator,
    ae_monotone_of_isPredictableCovariation_self h𝓕 hN hR, hR.isCadlag_compensator,
    ae_monotone_of_isPredictableCovariation_self h𝓕 (hlin a b) hS, hS.isCadlag_compensator,
    ae_monotone_of_isPredictableCovariation_self h𝓕 (hlin a (-b)) hD, hD.isCadlag_compensator]
    with ω h1 h2 q1 q2 r1 r2 s1 s2 d1 d2 t
  have ha : 0 ≤ 2 * a ^ 2 := by positivity
  have hb : 0 ≤ 2 * b ^ 2 := by positivity
  have e1 := pathMeasure_add s1 s2.isRightContinuous d1 d2.isRightContinuous
  have e2 := pathMeasure_add (fun s t hst ↦ mul_le_mul_of_nonneg_left (q1 hst) ha : Monotone fun t ↦ 2 * a ^ 2 * Q t ω)
    (q2.isRightContinuous.const_smul (2 * a ^ 2)) (fun s t hst ↦ mul_le_mul_of_nonneg_left (r1 hst) hb : Monotone fun t ↦ 2 * b ^ 2 * R t ω)
    (r2.isRightContinuous.const_smul (2 * b ^ 2))
  rw [pathMeasure_const_mul q1 q2.isRightContinuous ha, pathMeasure_const_mul r1 r2.isRightContinuous hb] at e2
  have hle : pathMeasure (fun t ↦ a * (a * Q t ω + b * C t ω) + b * (a * C t ω + b * R t ω)) ≤
      ENNReal.ofReal (2 * a ^ 2) • pathMeasure (fun t ↦ Q t ω) + ENNReal.ofReal (2 * b ^ 2) • pathMeasure fun t ↦ R t ω := by
    rw [← e2, show (fun t ↦ 2 * a ^ 2 * Q t ω + 2 * b ^ 2 * R t ω) = fun t ↦
      a * (a * Q t ω + b * C t ω) + b * (a * C t ω + b * R t ω) +
        (a * (a * Q t ω + -b * C t ω) + -b * (a * C t ω + -b * R t ω)) from funext fun t ↦ by ring, e1]
    exact Measure.le_add_right le_rfl
  refine lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono_measure hle _) le_rfl) ?_
  rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h1 t), ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h2 t)⟩

end Class

/-! ### The Stieltjes integrals with respect to `⟨M, N⟩` -/

section Stieltjes

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Check of `IsL2MartingaleIntegral`: the integral `V · ⟨M, N⟩` exists. Almost surely, for every
`t`, `∫_0^t |V| |d⟨M, N⟩| < ∞`. So the Stieltjes integrals in the definition have no arbitrary
value. -/
theorem ae_lintegral_enorm_predictableCovariation_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {M N V C : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) (hV : IsPredictableL2Integrand 𝓕 P M V)
    (hC : IsPredictableCovariation 𝓕 P M N C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) < ∞ := by
  obtain ⟨Q, hQ⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hM hM).1
  obtain ⟨R, hR⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hN hN).1
  filter_upwards [ae_forall_lintegral_enorm_mul_predictableCovariation_le h𝓕 hM hN hC hQ hR,
    ae_measurable_path_of_isPredictableProcess hV.isPredictableProcess,
    ae_increasingIntegral_lt_top_of_isPredictableL2Integrand h𝓕 hM hV hQ,
    ae_monotone_of_isPredictableCovariation_self h𝓕 hN hR, hR.isCadlag_compensator] with ω h1 h2 h3 h4 h5 t
  have h6 := h1 (fun s ↦ V s ω) (fun _ ↦ 1) h2 measurable_const t
  simp only [mul_one, enorm_one, one_pow, setLIntegral_const, one_mul] at h6
  exact h6.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.mul_lt_top (h3 t) (pathMeasure_lt_top h4 h5.isRightContinuous t)).ne)

/-- For `V` in `L²(M)`, the paths of `V` are almost surely integrable on every `(0, t]` for
`|d⟨M, N⟩|`. -/
theorem ae_integrableOn_predictableCovariation (h𝓕 : 𝓕.IsCompleteFor P) {M N V C : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) (hV : IsPredictableL2Integrand 𝓕 P M V)
    (hC : IsPredictableCovariation 𝓕 P M N C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ C s ω) := by
  filter_upwards [ae_lintegral_enorm_predictableCovariation_lt_top h𝓕 hM hN hV hC,
    ae_measurable_path_of_isPredictableProcess hV.isPredictableProcess] with ω h1 h2 t
  exact integrableOn_of_lintegral_lt_top h2 (h1 t)

/-- A predictable process with almost surely càdlàg paths of locally finite variation has locally
integrable variation. -/
theorem hasLocallyIntegrableVariation_of_isPredictableProcess (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsPredictableProcess 𝓕 P A) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) (hvar : HasLocallyFiniteVariation P A) :
    HasLocallyIntegrableVariation 𝓕 P A := by
  obtain ⟨τ, hτ, hb⟩ := (isLocallyBoundedPredictable_of_isPredictableProcess h𝓕 hA hcad).exists_localizing
  choose K hK using hb
  have had : Adapted 𝓕 A := by
    obtain ⟨A', hA', hAA'⟩ := hA
    exact fun t ↦ (stronglyAdapted_of_indistinguishable h𝓕 hA'.stronglyAdapted hAA'.symm t).measurable
  have h0 : IsLocalMartingale 𝓕 P (0 : ℝ≥0 → Ω → ℝ) := isLocalMartingale_of_martingale (martingale_zero ℝ 𝓕 P)
  refine hasLocallyIntegrableVariation_of_abs_pathJump_le h𝓕 had hcad hvar h0 (.of_forall fun ω ↦ IsCadlag.const) hτ
    (C := fun n ↦ 2 * K n) ?_
  filter_upwards [ae_all_iff.2 hK, hcad] with ω h1 h2 n t ht htn
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  obtain ⟨l, hl⟩ := h2.2 t
  have h3 : |l| ≤ K n := by
    refine le_of_tendsto hl.abs ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    exact h1 n s hs.1 ((WithTop.coe_le_coe.2 hs.2.le).trans htn)
  have h4 := h1 n t ht htn
  have h5 : 0 ≤ K n := (abs_nonneg _).trans h4
  rw [pathJump, leftLim_eq_of_tendsto hl]
  have h6 := abs_sub (A t ω) l
  have h7 : 0 ≤ |pathJump (fun s ↦ (0 : ℝ≥0 → Ω → ℝ) s ω) t| := abs_nonneg _
  nlinarith

/-- For `V` in `L²(M)`, the integral `V · ⟨M, N⟩` is predictable, with almost surely càdlàg paths,
`0` at time `0`, and of locally integrable variation. So it is the compensator of a process `X` as
soon as `X - V · ⟨M, N⟩` is a local martingale, for `X` with regular paths. -/
theorem finiteVariationIntegral_predictableCovariation_regular (h𝓕 : 𝓕.IsCompleteFor P) {M N V C : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) (hV : IsPredictableL2Integrand 𝓕 P M V)
    (hC : IsPredictableCovariation 𝓕 P M N C) :
    IsPredictableProcess 𝓕 P (finiteVariationIntegral V C) ∧
      (∀ᵐ ω ∂P, IsCadlag fun t ↦ finiteVariationIntegral V C t ω) ∧
        (∀ᵐ ω ∂P, finiteVariationIntegral V C 0 ω = 0) ∧
          HasLocallyIntegrableVariation 𝓕 P (finiteVariationIntegral V C) := by
  have hCvar := hC.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
  have hint := ae_integrableOn_predictableCovariation h𝓕 hM hN hV hC
  have hpred := isPredictableProcess_finiteVariationIntegral h𝓕 hC.isCadlag_compensator hCvar hC.isPredictableProcess
    hV.isPredictableProcess (ae_lintegral_enorm_predictableCovariation_lt_top h𝓕 hM hN hV hC)
  have hvar : HasLocallyFiniteVariation P (finiteVariationIntegral V C) := by
    filter_upwards [hint, hCvar, hC.isCadlag_compensator] with ω h1 h2 h3
    exact locallyBoundedVariationOn_pathIntegral h2 h3.isRightContinuous h1
  have hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ finiteVariationIntegral V C t ω := by
    filter_upwards [hint, hCvar, hC.isCadlag_compensator, hvar] with ω h1 h2 h3 h4
    exact isCadlag_of_isRightContinuous_of_locallyBoundedVariationOn h4 (isRightContinuous_pathIntegral h2 h3.isRightContinuous h1)
  exact ⟨hpred, hcad, .of_forall fun ω ↦ pathIntegral_zero_time _ _,
    hasLocallyIntegrableVariation_of_isPredictableProcess h𝓕 hpred hcad hvar⟩

end Stieltjes

end Kallenberg.Internal.Semimartingales
