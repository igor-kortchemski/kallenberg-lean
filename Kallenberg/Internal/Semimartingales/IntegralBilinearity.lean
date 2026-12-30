/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
public import Kallenberg.Internal.Semimartingales.SemimartingaleIntegralExistence

/-! # Bilinearity and uniqueness of the bilinear extension

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SemimartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Algebra of the locally bounded, predictable processes -/

section Algebra

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Two locally bounded processes have a common localizing sequence. -/
private lemma exists_common_localizing {U V : ℝ≥0 → Ω → ℝ} (hU : IsLocallyBoundedPredictable 𝓕 P U)
    (hV : IsLocallyBoundedPredictable 𝓕 P V) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ n, ∃ C D : ℝ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      (t : WithTop ℝ≥0) ≤ τ n ω → |U t ω| ≤ C ∧ |V t ω| ≤ D := by
  obtain ⟨σ, hσ, h1⟩ := hU.exists_localizing
  obtain ⟨τ, hτ, h2⟩ := hV.exists_localizing
  refine ⟨σ ⊓ τ, hσ.min hτ, fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := h1 n
  obtain ⟨D, hD⟩ := h2 n
  refine ⟨C, D, ?_⟩
  filter_upwards [hC, hD] with ω h3 h4 t ht htn
  exact ⟨h3 t ht (htn.trans (min_le_left _ _)), h4 t ht (htn.trans (min_le_right _ _))⟩

/-- Used for [kallenberg2021], Theorem 20.4: a sum of locally bounded, predictable processes is
locally bounded and predictable. -/
theorem IsLocallyBoundedPredictable.add {U V : ℝ≥0 → Ω → ℝ} (hU : IsLocallyBoundedPredictable 𝓕 P U)
    (hV : IsLocallyBoundedPredictable 𝓕 P V) : IsLocallyBoundedPredictable 𝓕 P fun t ω ↦ U t ω + V t ω := by
  obtain ⟨τ, hτ, hb⟩ := exists_common_localizing hU hV
  refine ⟨isPredictableProcess_add hU.isPredictableProcess hV.isPredictableProcess, τ, hτ, fun n ↦ ?_⟩
  obtain ⟨C, D, h⟩ := hb n
  refine ⟨C + D, ?_⟩
  filter_upwards [h] with ω h1 t ht htn
  exact (abs_add_le _ _).trans (add_le_add (h1 t ht htn).1 (h1 t ht htn).2)

/-- Used for [kallenberg2021], Theorem 20.4: a multiple of a locally bounded, predictable process is
locally bounded and predictable. -/
theorem IsLocallyBoundedPredictable.const_mul {V : ℝ≥0 → Ω → ℝ} (hV : IsLocallyBoundedPredictable 𝓕 P V) (c : ℝ) :
    IsLocallyBoundedPredictable 𝓕 P fun t ω ↦ c * V t ω := by
  obtain ⟨τ, hτ, hb⟩ := hV.exists_localizing
  refine ⟨isPredictableProcess_const_mul c hV.isPredictableProcess, τ, hτ, fun n ↦ ?_⟩
  obtain ⟨C, h⟩ := hb n
  refine ⟨|c| * C, ?_⟩
  filter_upwards [h] with ω h1 t ht htn
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h1 t ht htn) (abs_nonneg c)

/-- Used for [kallenberg2021], Theorem 20.4: a product of locally bounded, predictable processes is
locally bounded and predictable. -/
theorem IsLocallyBoundedPredictable.mul {U V : ℝ≥0 → Ω → ℝ} (hU : IsLocallyBoundedPredictable 𝓕 P U)
    (hV : IsLocallyBoundedPredictable 𝓕 P V) : IsLocallyBoundedPredictable 𝓕 P fun t ω ↦ U t ω * V t ω := by
  obtain ⟨τ, hτ, hb⟩ := exists_common_localizing hU hV
  refine ⟨isPredictableProcess_mul hU.isPredictableProcess hV.isPredictableProcess, τ, hτ, fun n ↦ ?_⟩
  obtain ⟨C, D, h⟩ := hb n
  refine ⟨C * D, ?_⟩
  filter_upwards [h] with ω h1 t ht htn
  obtain ⟨h2, h3⟩ := h1 t ht htn
  rw [abs_mul]
  exact mul_le_mul h2 h3 (abs_nonneg _) ((abs_nonneg _).trans h2)

end Algebra

/-! ### Bilinearity of the Stieltjes integral -/

section Stieltjes

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The Stieltjes integral is linear in the integrand, for locally bounded, predictable integrands.
-/
theorem finiteVariationIntegral_linear_integrand {A U V : ℝ≥0 → Ω → ℝ} (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω)
    (hvar : HasLocallyFiniteVariation P A) (hU : IsLocallyBoundedPredictable 𝓕 P U) (hV : IsLocallyBoundedPredictable 𝓕 P V)
    (a b : ℝ) :
    Indistinguishable P (finiteVariationIntegral (fun t ω ↦ a * U t ω + b * V t ω) A)
      fun t ω ↦ a * finiteVariationIntegral U A t ω + b * finiteVariationIntegral V A t ω := by
  filter_upwards [hcad, hvar, ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hU,
    ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV] with ω h1 h2 h3 h4 t
  have hr := h1.isRightContinuous
  simp only [finiteVariationIntegral]
  rw [pathIntegral_add h2 hr ((h3 _ h2 hr t).const_mul a) ((h4 _ h2 hr t).const_mul b), pathIntegral_const_mul,
    pathIntegral_const_mul]

/-- The Stieltjes integral is linear in the integrator, for a locally bounded, predictable
integrand. -/
theorem finiteVariationIntegral_linear_integrator {A B V : ℝ≥0 → Ω → ℝ} (hAc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω)
    (hAv : HasLocallyFiniteVariation P A) (hBc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ B t ω) (hBv : HasLocallyFiniteVariation P B)
    (hV : IsLocallyBoundedPredictable 𝓕 P V) (a b : ℝ) :
    Indistinguishable P (finiteVariationIntegral V fun t ω ↦ a * A t ω + b * B t ω)
      fun t ω ↦ a * finiteVariationIntegral V A t ω + b * finiteVariationIntegral V B t ω := by
  filter_upwards [hAc, hAv, hBc, hBv, ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV]
    with ω h1 h2 h3 h4 h5 t
  have hr := h1.isRightContinuous
  have hr' := h3.isRightContinuous
  have h6 := locallyBoundedVariationOn_const_mul h2 a
  have h7 := locallyBoundedVariationOn_const_mul h4 b
  have h8 : IsRightContinuous fun t ↦ a * A t ω := hr.const_smul a
  have h9 : IsRightContinuous fun t ↦ b * B t ω := hr'.const_smul b
  simp only [finiteVariationIntegral]
  rw [pathIntegral_add_integrator h6 h8 h7 h9 (h5 _ h6 h8 t) (h5 _ h7 h9 t), pathIntegral_const_mul_integrator a _ h2 hr,
    pathIntegral_const_mul_integrator b _ h4 hr']

end Stieltjes

/-! ### Bilinearity of the integral and uniqueness of the bilinear extension -/

section Integral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Used for [kallenberg2021], Theorem 20.4: if `X = M + A` and `Y = N + B` are decompositions of
semi-martingales, then `a X + b Y = (a M + b N) + (a A + b B)` is one too. -/
theorem IsSemimartingaleDecomposition.linear (h𝓕 : 𝓕.IsCompleteFor P) {X M A Y N B : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleDecomposition 𝓕 P X M A) (hY : IsSemimartingaleDecomposition 𝓕 P Y N B) (a b : ℝ) :
    IsSemimartingaleDecomposition 𝓕 P (fun t ω ↦ a * X t ω + b * Y t ω) (fun t ω ↦ a * M t ω + b * N t ω)
      fun t ω ↦ a * A t ω + b * B t ω := by
  have hc {x y : ℝ≥0 → ℝ} (hx : IsCadlag x) (hy : IsCadlag y) : IsCadlag fun t ↦ a * x t + b * y t := by
    have h1 : IsCadlag fun t ↦ a * x t := hx.continuous_comp (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ a * z)
    have h2 : IsCadlag fun t ↦ b * y t := hy.continuous_comp (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ b * z)
    exact h1.fun_add h2
  exact
    { adapted := fun t ↦ ((hX.adapted t).const_mul a).add ((hY.adapted t).const_mul b)
      isLocalMartingale := by
        refine IsLocalMartingale.add h𝓕 (IsLocalMartingale.const_mul hX.isLocalMartingale a)
          (IsLocalMartingale.const_mul hY.isLocalMartingale b) ?_ ?_
        · exact hX.isCadlag_martingale.mono fun ω h ↦ h.isRightContinuous.const_smul a
        · exact hY.isCadlag_martingale.mono fun ω h ↦ h.isRightContinuous.const_smul b
      isCadlag_martingale := by
        filter_upwards [hX.isCadlag_martingale, hY.isCadlag_martingale] with ω h1 h2 using hc h1 h2
      adapted_variation := fun t ↦ ((hX.adapted_variation t).const_mul a).add ((hY.adapted_variation t).const_mul b)
      isCadlag_variation := by
        filter_upwards [hX.isCadlag_variation, hY.isCadlag_variation] with ω h1 h2 using hc h1 h2
      zero_variation := by
        filter_upwards [hX.zero_variation, hY.zero_variation] with ω h1 h2
        rw [h1, h2, mul_zero, mul_zero, add_zero]
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_add
        (hasLocallyFiniteVariation_const_mul hX.hasLocallyFiniteVariation a)
        (hasLocallyFiniteVariation_const_mul hY.hasLocallyFiniteVariation b)
      indistinguishable := by
        filter_upwards [hX.indistinguishable, hY.indistinguishable] with ω h1 h2 t
        rw [h1 t, h2 t]
        ring }

/-- [kallenberg2021], Theorem 20.4: the integral is bilinear. -/
theorem isPredictableIntegral_linear (h𝓕 : 𝓕.IsCompleteFor P) {X X' U V I J J' : ℝ≥0 → Ω → ℝ}
    (hI : IsPredictableIntegral 𝓕 P X U I) (hJ : IsPredictableIntegral 𝓕 P X V J) (hJ' : IsPredictableIntegral 𝓕 P X' V J')
    (a b : ℝ) :
    IsPredictableIntegral 𝓕 P X (fun t ω ↦ a * U t ω + b * V t ω) (fun t ω ↦ a * I t ω + b * J t ω) ∧
      IsPredictableIntegral 𝓕 P (fun t ω ↦ a * X t ω + b * X' t ω) V fun t ω ↦ a * J t ω + b * J' t ω := by
  obtain ⟨hU, M, A, K, hdec, hK, hIK⟩ := hI
  have hV := hJ.1
  obtain ⟨-, N, B, L', hdec', hL', hJL'⟩ := hJ'
  obtain ⟨L, hL⟩ := exists_isL2MartingaleIntegral h𝓕 hK.integrator
    (isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 hK.integrator hV)
  have hJL := (isPredictableIntegral_iff h𝓕 hdec hV hL J).1 hJ
  have hlin := isL2MartingaleIntegral_linear h𝓕 hK hL hL' a b
  constructor
  · refine ⟨IsLocallyBoundedPredictable.add (IsLocallyBoundedPredictable.const_mul hU a)
      (IsLocallyBoundedPredictable.const_mul hV b), M, A, _, hdec, hlin.1, ?_⟩
    filter_upwards [hIK, hJL, finiteVariationIntegral_linear_integrand hdec.isCadlag_variation hdec.hasLocallyFiniteVariation
      hU hV a b] with ω h1 h2 h3 t
    rw [h1 t, h2 t, h3 t]
    ring
  · have hint : IsL2MartingaleIntegral 𝓕 P (fun t ω ↦ (a * M t ω + b * N t ω) - (a * M 0 ω + b * N 0 ω)) V
        fun t ω ↦ a * L t ω + b * L' t ω := by
      rw [show (fun t ω ↦ (a * M t ω + b * N t ω) - (a * M 0 ω + b * N 0 ω)) =
        fun t ω ↦ a * (M t ω - M 0 ω) + b * (N t ω - N 0 ω) from funext fun t ↦ funext fun ω ↦ by ring]
      exact hlin.2
    refine ⟨hV, _, _, _, IsSemimartingaleDecomposition.linear h𝓕 hdec hdec' a b, hint, ?_⟩
    filter_upwards [hJL, hJL', finiteVariationIntegral_linear_integrator hdec.isCadlag_variation hdec.hasLocallyFiniteVariation
      hdec'.isCadlag_variation hdec'.hasLocallyFiniteVariation hV a b] with ω h1 h2 h3 t
    rw [h1 t, h2 t, h3 t]
    ring

/-- Step for [kallenberg2021], Theorem 20.4: a map whose values are versions of the integrals
`V · X` is a bilinear extension of the integral of Theorem 20.2 and of the Stieltjes integral. -/
theorem isBilinearIntegralExtension_of_isPredictableIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hΦ : ∀ X V : ℝ≥0 → Ω → ℝ, IsSemimartingale 𝓕 P X → IsLocallyBoundedPredictable 𝓕 P V →
      IsPredictableIntegral 𝓕 P X V (Φ X V)) : IsBilinearIntegralExtension 𝓕 P Φ := by
  obtain ⟨hmart, hfv, hlin⟩ := isSemimartingale_of_isLocalMartingale_and_linear h𝓕
  refine ⟨fun M V I hV hI ↦ ?_, fun A V hA hcad hvar hV ↦ ?_, fun X U V hX hU hV a b ↦ ?_, fun X Y V hX hY hV a b ↦ ?_⟩
  · have hM := hI.integrator
    obtain ⟨h1, h2, -⟩ := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hM).1
    have hX := hmart M h1 h2
    exact (exists_isPredictableIntegral_and_unique h𝓕 hX hV).2.1 _ _ (hΦ M V hX hV)
      (((isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable h𝓕 hV).1 M I hM).2 hI)
  · exact ((isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable h𝓕 hV).2 A _ hA hcad hvar).1
      (hΦ A V (hfv A hA hcad hvar) hV)
  · have hUV := IsLocallyBoundedPredictable.add (IsLocallyBoundedPredictable.const_mul hU a)
      (IsLocallyBoundedPredictable.const_mul hV b)
    exact (exists_isPredictableIntegral_and_unique h𝓕 hX hUV).2.1 _ _ (hΦ X _ hX hUV)
      (isPredictableIntegral_linear h𝓕 (hΦ X U hX hU) (hΦ X V hX hV) (hΦ X V hX hV) a b).1
  · have hXY := hlin X Y hX hY a b
    exact (exists_isPredictableIntegral_and_unique h𝓕 hXY hV).2.1 _ _ (hΦ _ V hXY hV)
      (isPredictableIntegral_linear h𝓕 (hΦ X V hX hV) (hΦ X V hX hV) (hΦ Y V hY hV) a b).2

/-- Step for [kallenberg2021], Theorem 20.4, uniqueness: the values of a bilinear extension of the
integral of Theorem 20.2 and of the Stieltjes integral are versions of the integrals `V · X`. -/
theorem IsBilinearIntegralExtension.isPredictableIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hΦ : IsBilinearIntegralExtension 𝓕 P Φ) {X V : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) (hV : IsLocallyBoundedPredictable 𝓕 P V) : IsPredictableIntegral 𝓕 P X V (Φ X V) := by
  obtain ⟨M, A, hdec, hN⟩ := exists_isSemimartingaleDecomposition_isLocalL2Martingale h𝓕 hX
  -- `X = N + B` is an equality of functions, with `N = M - M_0` and `B = X - N`
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω - M 0 ω
  let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω - N t ω
  obtain ⟨hmart, hfv, -⟩ := isSemimartingale_of_isLocalMartingale_and_linear h𝓕
  obtain ⟨hNl, hNc, -⟩ := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hN hN).1
  have hBeq : ∀ᵐ ω ∂P, (fun t ↦ B t ω) = fun t ↦ A t ω - -M 0 ω := by
    filter_upwards [hdec.indistinguishable] with ω h
    funext t
    simp only [B, N, h t]
    ring
  have hBa : Adapted 𝓕 B := fun t ↦ (hdec.adapted t).sub (hN.stronglyAdapted t).measurable
  have hBc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ B t ω := by
    filter_upwards [hBeq, hdec.isCadlag_variation] with ω h1 h2
    rw [h1]
    exact h2.fun_sub IsCadlag.const
  have hBv : HasLocallyFiniteVariation P B := by
    filter_upwards [hBeq, hdec.hasLocallyFiniteVariation] with ω h1 h2
    rw [h1]
    exact locallyBoundedVariationOn_sub h2 (locallyBoundedVariationOn_of_abs_sub_le (g := fun _ ↦ 0) fun s t _ ↦ by simp)
  obtain ⟨I, hI⟩ := exists_isL2MartingaleIntegral h𝓕 hN (isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 hN hV)
  obtain ⟨hL2, hSt⟩ := isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable h𝓕 hV
  have h1 : IsPredictableIntegral 𝓕 P N V (Φ N V) :=
    IsPredictableIntegral.congr h𝓕 ((hL2 N I hN).2 hI) (.refl P N) hV.isPredictableProcess (.of_forall fun _ _ _ ↦ rfl)
      (hΦ.martingale N V I hV hI).symm
  have h2 : IsPredictableIntegral 𝓕 P B V (Φ B V) := (hSt B _ hBa hBc hBv).2 (hΦ.variation B V hBa hBc hBv hV)
  have h3 := (isPredictableIntegral_linear h𝓕 h1 h1 h2 1 1).2
  have h4 := hΦ.linear_integrator N B V (hmart N hNl hNc) (hfv B hBa hBc hBv) hV 1 1
  have hsum : (fun t ω ↦ 1 * N t ω + 1 * B t ω) = X := by
    funext t ω
    simp only [B]
    ring
  rw [hsum] at h3 h4
  exact IsPredictableIntegral.congr h𝓕 h3 (.refl P X) hV.isPredictableProcess (.of_forall fun _ _ _ ↦ rfl) h4.symm

/-- [kallenberg2021], Theorem 20.4, uniqueness of the extension: there is a bilinear map that
extends the integral of Theorem 20.2 and the Stieltjes integral, and a map `Φ` is one iff `Φ X V` is
a version of `V · X` for all semi-martingales `X` and all locally bounded, predictable `V`. -/
theorem exists_isBilinearIntegralExtension_and_iff_isPredictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) :
    (∃ Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsBilinearIntegralExtension 𝓕 P Φ) ∧
      ∀ Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsBilinearIntegralExtension 𝓕 P Φ ↔
        ∀ X V : ℝ≥0 → Ω → ℝ, IsSemimartingale 𝓕 P X → IsLocallyBoundedPredictable 𝓕 P V →
          IsPredictableIntegral 𝓕 P X V (Φ X V) := by
  classical
  refine ⟨⟨fun X V ↦ if h : ∃ Y, IsPredictableIntegral 𝓕 P X V Y then h.choose else 0, ?_⟩, fun Φ ↦
    ⟨fun hΦ X V hX hV ↦ IsBilinearIntegralExtension.isPredictableIntegral h𝓕 hΦ hX hV,
      isBilinearIntegralExtension_of_isPredictableIntegral h𝓕⟩⟩
  refine isBilinearIntegralExtension_of_isPredictableIntegral h𝓕 fun X V hX hV ↦ ?_
  have h := (exists_isPredictableIntegral_and_unique h𝓕 hX hV).1
  rw [dite_eq_left h]
  exact h.choose_spec

end Integral

end Kallenberg.Internal.Semimartingales
