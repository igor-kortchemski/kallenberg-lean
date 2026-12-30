/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.CovariationIncrementSums
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
public import Kallenberg.Internal.Semimartingales.SemimartingaleIntegralExistence
public import Kallenberg.Internal.Semimartingales.IntegralBilinearity
public import Kallenberg.Internal.Semimartingales.StepProcessIntegral
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.Internal.Semimartingales.LeftLimitProcesses
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths

/-! # The covariation [X, Y]: existence, uniqueness, algebra

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.OptionalCovariation`. The
algebra of the covariation is the bilinearity of the integral, together with the additivity of the
left limits. The variation of `[X, Y]` is locally finite by polarization. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Left limits, and the semi-martingales in a covariation -/

section Preliminaries

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Used for [kallenberg2021], formula (1) of Chapter 20: if `X` and `Y` have a covariation, they
are semi-martingales. -/
theorem isSemimartingale_of_isOptionalCovariation {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsOptionalCovariation 𝓕 P X Y C) :
    IsSemimartingale 𝓕 P X ∧ IsSemimartingale 𝓕 P Y := by
  obtain ⟨I, J, hI, hJ, -⟩ := hC
  exact ⟨isSemimartingale_of_isPredictableIntegral hJ, isSemimartingale_of_isPredictableIntegral hI⟩

/-- Used for [kallenberg2021], formula (1) of Chapter 20: the relation `C = [X, Y]` is unchanged if
the three processes are replaced by indistinguishable ones. -/
theorem IsOptionalCovariation.congr (h𝓕 : 𝓕.IsCompleteFor P) {X Y C X' Y' C' : ℝ≥0 → Ω → ℝ} (h : IsOptionalCovariation 𝓕 P X Y C)
    (hX : Indistinguishable P X X') (hY : Indistinguishable P Y Y') (hC : Indistinguishable P C C') :
    IsOptionalCovariation 𝓕 P X' Y' C' := by
  obtain ⟨I, J, hI, hJ, hCIJ⟩ := h
  have key {Z Z' V V' K : ℝ≥0 → Ω → ℝ} (hK : IsPredictableIntegral 𝓕 P Z V K) (hZ : Indistinguishable P Z Z')
      (hV : Indistinguishable P V V') : IsPredictableIntegral 𝓕 P Z' V' K := by
    obtain ⟨U, hU, hVU⟩ := hK.1.isPredictableProcess
    exact IsPredictableIntegral.congr h𝓕 hK hZ ⟨U, hU, hV.symm.trans hVU⟩ (hV.mono fun ω h t _ ↦ h t) (.refl P K)
  refine ⟨I, J, key hI hY (indistinguishable_leftLimProcess hX), key hJ hX (indistinguishable_leftLimProcess hY), ?_⟩
  filter_upwards [hX, hY, hC, hCIJ] with ω h1 h2 h3 h4 t
  rw [← h3 t, h4 t, h1 t, h2 t, h1 0, h2 0]

/-- [kallenberg2021], Theorem 20.6 (i), symmetry: `[X, Y] = [Y, X]`, as an equivalence between the
two relations. -/
theorem isOptionalCovariation_comm {X Y C : ℝ≥0 → Ω → ℝ} :
    IsOptionalCovariation 𝓕 P X Y C ↔ IsOptionalCovariation 𝓕 P Y X C := by
  have key {X Y : ℝ≥0 → Ω → ℝ} (h : IsOptionalCovariation 𝓕 P X Y C) : IsOptionalCovariation 𝓕 P Y X C := by
    obtain ⟨I, J, hI, hJ, hCIJ⟩ := h
    refine ⟨J, I, hJ, hI, ?_⟩
    filter_upwards [hCIJ] with ω h1 t
    rw [h1 t]
    ring
  exact ⟨key, key⟩

end Preliminaries

/-! ### Existence, uniqueness and algebra -/

section Algebra

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Two semi-martingales have a covariation. -/
private lemma exists_isOptionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hY : IsSemimartingale 𝓕 P Y) : ∃ C : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P X Y C := by
  obtain ⟨I, hI⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hY
    (isLocallyBoundedPredictable_leftLimProcess_of_isSemimartingale h𝓕 hX)).1
  obtain ⟨J, hJ⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hX
    (isLocallyBoundedPredictable_leftLimProcess_of_isSemimartingale h𝓕 hY)).1
  exact ⟨_, I, J, hI, hJ, .refl P _⟩

/-- The covariation is almost surely unique. -/
private lemma isOptionalCovariation_unique (h𝓕 : 𝓕.IsCompleteFor P) {X Y C C' : ℝ≥0 → Ω → ℝ} (hC : IsOptionalCovariation 𝓕 P X Y C)
    (hC' : IsOptionalCovariation 𝓕 P X Y C') : Indistinguishable P C C' := by
  obtain ⟨hX, hY⟩ := isSemimartingale_of_isOptionalCovariation hC
  obtain ⟨I, J, hI, hJ, h1⟩ := hC
  obtain ⟨I', J', hI', hJ', h2⟩ := hC'
  filter_upwards [h1, h2, (exists_isPredictableIntegral_and_unique h𝓕 hY hI.1).2.1 I I' hI hI',
    (exists_isPredictableIntegral_and_unique h𝓕 hX hJ.1).2.1 J J' hJ hJ'] with ω h3 h4 h5 h6 t
  rw [h3 t, h4 t, h5 t, h6 t]

/-- [kallenberg2021], before Theorem 20.6: `[X] = X² - X_0² - 2 X_- · X`, and `[X] = [X, X]`. -/
theorem isOptionalCovariation_self_iff (h𝓕 : 𝓕.IsCompleteFor P) {X I : ℝ≥0 → Ω → ℝ}
    (hI : IsPredictableIntegral 𝓕 P X (leftLimProcess X) I) (Q : ℝ≥0 → Ω → ℝ) :
    IsOptionalCovariation 𝓕 P X X Q ↔ Indistinguishable P Q fun t ω ↦ X t ω ^ 2 - X 0 ω ^ 2 - 2 * I t ω := by
  have h1 : IsOptionalCovariation 𝓕 P X X fun t ω ↦ X t ω ^ 2 - X 0 ω ^ 2 - 2 * I t ω :=
    ⟨I, I, hI, hI, .of_forall fun ω t ↦ by ring⟩
  exact ⟨fun hQ ↦ isOptionalCovariation_unique h𝓕 hQ h1, fun hQ ↦ IsOptionalCovariation.congr h𝓕 h1 (.refl P X) (.refl P X) hQ.symm⟩

/-- [kallenberg2021], Theorem 20.6 (i), bilinearity: `[a X₁ + b X₂, Y] = a [X₁, Y] + b [X₂, Y]`. -/
theorem isOptionalCovariation_linear (h𝓕 : 𝓕.IsCompleteFor P) {X₁ X₂ Y C₁ C₂ : ℝ≥0 → Ω → ℝ}
    (hC₁ : IsOptionalCovariation 𝓕 P X₁ Y C₁) (hC₂ : IsOptionalCovariation 𝓕 P X₂ Y C₂) (a b : ℝ) :
    IsOptionalCovariation 𝓕 P (fun t ω ↦ a * X₁ t ω + b * X₂ t ω) Y fun t ω ↦ a * C₁ t ω + b * C₂ t ω := by
  have hX₁ := (isSemimartingale_of_isOptionalCovariation hC₁).1
  have hX₂ := (isSemimartingale_of_isOptionalCovariation hC₂).1
  have hX := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.2 X₁ X₂ hX₁ hX₂ a b
  obtain ⟨I₁, J₁, hI₁, hJ₁, h1⟩ := hC₁
  obtain ⟨I₂, J₂, hI₂, hJ₂, h2⟩ := hC₂
  refine ⟨fun t ω ↦ a * I₁ t ω + b * I₂ t ω, fun t ω ↦ a * J₁ t ω + b * J₂ t ω, ?_, (isPredictableIntegral_linear h𝓕 hJ₁ hJ₁ hJ₂ a b).2, ?_⟩
  · refine IsPredictableIntegral.congr h𝓕 (isPredictableIntegral_linear h𝓕 hI₁ hI₂ hI₂ a b).1 (.refl P Y)
      (isLocallyBoundedPredictable_leftLimProcess_of_isSemimartingale h𝓕 hX).isPredictableProcess ?_ (.refl P _)
    filter_upwards [ae_isCadlag_of_isSemimartingale hX₁, ae_isCadlag_of_isSemimartingale hX₂] with ω h3 h4 t _
    exact (leftLim_linear h3 h4 a b t).symm
  · filter_upwards [h1, h2] with ω h3 h4 t
    rw [h3 t, h4 t]
    ring

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- If `X` is a semi-martingale, so is `X - X_0`, and the two give the same integrals. -/
private lemma isPredictableIntegral_sub_initial {X V J : ℝ≥0 → Ω → ℝ} (hJ : IsPredictableIntegral 𝓕 P X V J) :
    IsPredictableIntegral 𝓕 P (fun t ω ↦ X t ω - X 0 ω) V J := by
  obtain ⟨hV, M, A, I, hdec, hI, hJI⟩ := hJ
  refine ⟨hV, fun t ω ↦ M t ω - M 0 ω, A, I, ?_, by simpa only [sub_self, sub_zero] using hI, hJI⟩
  exact
    { hdec with
      adapted := fun t ↦ (hdec.adapted t).sub ((hdec.adapted 0).mono (𝓕.mono zero_le) le_rfl)
      isLocalMartingale := IsLocalMartingale.sub_initial hdec.isLocalMartingale
      isCadlag_martingale := hdec.isCadlag_martingale.mono fun ω h ↦ h.fun_sub IsCadlag.const
      indistinguishable := by
        filter_upwards [hdec.indistinguishable, hdec.zero_variation] with ω h1 h2 t
        rw [h1 t, h1 0, h2]
        ring }

/-- One half of `[X, Y] = [X - X_0, Y]`. -/
private lemma isOptionalCovariation_sub_initial (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsOptionalCovariation 𝓕 P X Y C) :
    IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - X 0 ω) Y C := by
  obtain ⟨hX, hY⟩ := isSemimartingale_of_isOptionalCovariation hC
  obtain ⟨I, J, hI, hJ, hCIJ⟩ := hC
  have hJ' := isPredictableIntegral_sub_initial hJ
  -- the integral of the constant process `X_0` is `X_0 (Y - Y_0)`
  obtain ⟨h0, h0'⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 (0 : ℝ≥0)
  have hK := isPredictableIntegral_indicator_Ioi h𝓕 hY h0 (ξ := X 0) ((adapted_of_isSemimartingale hX 0).mono h0'.symm.le le_rfl)
  refine ⟨_, J, IsPredictableIntegral.congr h𝓕 (isPredictableIntegral_linear h𝓕 hI hK hK 1 (-1)).1 (.refl P Y)
    (isLocallyBoundedPredictable_leftLimProcess_of_isSemimartingale h𝓕
      (isSemimartingale_of_isPredictableIntegral hJ')).isPredictableProcess ?_ (.refl P _), hJ', ?_⟩
  · filter_upwards [ae_isCadlag_of_isSemimartingale hX] with ω h1 t ht
    have h2 : ω ∈ {_ω : Ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < t} := WithTop.coe_lt_coe.2 ht
    have h3 := leftLim_linear h1 (IsCadlag.const (c := X 0 ω)) 1 (-1) t
    have h4 : Function.leftLim (fun _ : ℝ≥0 ↦ X 0 ω) t = X 0 ω := continuous_const.continuousWithinAt.leftLim_eq
    rw [Set.indicator_of_mem h2]
    simp only [leftLimProcess]
    rw [h4] at h3
    rw [← h3]
    congr 1
    funext s
    ring
  · filter_upwards [hCIJ] with ω h1 t
    have h2 : stoppedProcess Y (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) t ω = Y 0 ω := stoppedProcess_eq_of_ge (WithTop.coe_le_coe.2 zero_le)
    rw [h1 t, h2]
    ring

/-- [kallenberg2021], Theorem 20.6 (i), last assertion: `[X, Y] = [X - X_0, Y]`. -/
theorem isOptionalCovariation_sub_initial_iff (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hY : IsSemimartingale 𝓕 P Y) (C : ℝ≥0 → Ω → ℝ) :
    IsOptionalCovariation 𝓕 P X Y C ↔ IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - X 0 ω) Y C := by
  refine ⟨isOptionalCovariation_sub_initial h𝓕, fun hC ↦ ?_⟩
  obtain ⟨C', hC'⟩ := exists_isOptionalCovariation h𝓕 hX hY
  exact IsOptionalCovariation.congr h𝓕 hC' (.refl P X) (.refl P Y)
    (isOptionalCovariation_unique h𝓕 (isOptionalCovariation_sub_initial h𝓕 hC') hC)

/-- The square of a sum: `[a X + b Y] = a² [X] + 2 a b [X, Y] + b² [Y]`. -/
theorem isOptionalCovariation_self_linear (h𝓕 : 𝓕.IsCompleteFor P) {X Y Q R C : ℝ≥0 → Ω → ℝ}
    (hQ : IsOptionalCovariation 𝓕 P X X Q) (hR : IsOptionalCovariation 𝓕 P Y Y R) (hC : IsOptionalCovariation 𝓕 P X Y C) (a b : ℝ) :
    IsOptionalCovariation 𝓕 P (fun t ω ↦ a * X t ω + b * Y t ω) (fun t ω ↦ a * X t ω + b * Y t ω)
      fun t ω ↦ a * (a * Q t ω + b * C t ω) + b * (a * C t ω + b * R t ω) :=
  isOptionalCovariation_linear h𝓕
    (isOptionalCovariation_comm.1 (isOptionalCovariation_linear h𝓕 hQ (isOptionalCovariation_comm.1 hC) a b))
    (isOptionalCovariation_comm.1 (isOptionalCovariation_linear h𝓕 hC hR a b)) a b

/-- [kallenberg2021], formula (1) of Chapter 20, last equality: `[X, Y] = ([X + Y] - [X - Y]) / 4`.
-/
theorem isOptionalCovariation_polarization (h𝓕 : 𝓕.IsCompleteFor P) {X Y S D : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hY : IsSemimartingale 𝓕 P Y)
    (hS : IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω + Y t ω) (fun t ω ↦ X t ω + Y t ω) S)
    (hD : IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - Y t ω) (fun t ω ↦ X t ω - Y t ω) D) :
    IsOptionalCovariation 𝓕 P X Y fun t ω ↦ (S t ω - D t ω) / 4 := by
  obtain ⟨Q, hQ⟩ := exists_isOptionalCovariation h𝓕 hX hX
  obtain ⟨R, hR⟩ := exists_isOptionalCovariation h𝓕 hY hY
  obtain ⟨C, hC⟩ := exists_isOptionalCovariation h𝓕 hX hY
  have h1 := isOptionalCovariation_self_linear h𝓕 hQ hR hC 1 1
  have h2 := isOptionalCovariation_self_linear h𝓕 hQ hR hC 1 (-1)
  rw [show (fun t ω ↦ 1 * X t ω + 1 * Y t ω) = fun t ω ↦ X t ω + Y t ω from funext fun t ↦ funext fun ω ↦ by ring] at h1
  rw [show (fun t ω ↦ 1 * X t ω + -1 * Y t ω) = fun t ω ↦ X t ω - Y t ω from funext fun t ↦ funext fun ω ↦ by ring] at h2
  refine IsOptionalCovariation.congr h𝓕 hC (.refl P X) (.refl P Y) ?_
  filter_upwards [isOptionalCovariation_unique h𝓕 hS h1, isOptionalCovariation_unique h𝓕 hD h2] with ω h3 h4 t
  rw [h3 t, h4 t]
  ring

/-- A covariation is adapted. -/
private lemma adapted_of_isOptionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsOptionalCovariation 𝓕 P X Y C) :
    Adapted 𝓕 C := by
  obtain ⟨hX, hY⟩ := isSemimartingale_of_isOptionalCovariation hC
  obtain ⟨I, J, hI, hJ, hCIJ⟩ := hC
  have hIa := adapted_of_isSemimartingale ((exists_isPredictableIntegral_and_unique h𝓕 hY hI.1).2.2 I hI).1
  have hJa := adapted_of_isSemimartingale ((exists_isPredictableIntegral_and_unique h𝓕 hX hJ.1).2.2 J hJ).1
  have hXa := adapted_of_isSemimartingale hX
  have hYa := adapted_of_isSemimartingale hY
  refine fun t ↦ (stronglyAdapted_of_indistinguishable h𝓕 (fun s ↦ Measurable.stronglyMeasurable ?_) hCIJ.symm t).measurable
  exact ((((hXa s).mul (hYa s)).sub (((hXa 0).mul (hYa 0)).mono (𝓕.mono zero_le) le_rfl)).sub (hIa s)).sub (hJa s)

/-- A covariation is `0` at time `0`. -/
private lemma ae_zero_of_isOptionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsOptionalCovariation 𝓕 P X Y C) :
    ∀ᵐ ω ∂P, C 0 ω = 0 := by
  obtain ⟨hX, hY⟩ := isSemimartingale_of_isOptionalCovariation hC
  obtain ⟨I, J, hI, hJ, hCIJ⟩ := hC
  filter_upwards [hCIJ, ((exists_isPredictableIntegral_and_unique h𝓕 hY hI.1).2.2 I hI).2,
    ((exists_isPredictableIntegral_and_unique h𝓕 hX hJ.1).2.2 J hJ).2] with ω h1 h2 h3
  rw [h1 0, h2, h3]
  ring

/-- A covariation has locally finite variation: by polarization it is a difference of two
nondecreasing processes. -/
private lemma hasLocallyFiniteVariation_of_isOptionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalCovariation 𝓕 P X Y C) : HasLocallyFiniteVariation P C := by
  obtain ⟨hX, hY⟩ := isSemimartingale_of_isOptionalCovariation hC
  have hlin := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.2 X Y hX hY
  have hs : IsSemimartingale 𝓕 P fun t ω ↦ X t ω + Y t ω := by simpa only [one_mul] using hlin 1 1
  have hd : IsSemimartingale 𝓕 P fun t ω ↦ X t ω - Y t ω := by simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using hlin 1 (-1)
  obtain ⟨S, hS⟩ := exists_isOptionalCovariation h𝓕 hs hs
  obtain ⟨D, hD⟩ := exists_isOptionalCovariation h𝓕 hd hd
  have hv {Z Q : ℝ≥0 → Ω → ℝ} (hQ : IsOptionalCovariation 𝓕 P Z Z Q) : HasLocallyFiniteVariation P Q :=
    (ae_monotone_of_isOptionalCovariation_self h𝓕 hQ).mono fun ω h ↦ locallyBoundedVariationOn_of_monotone h
  filter_upwards [isOptionalCovariation_unique h𝓕 hC (isOptionalCovariation_polarization h𝓕 hX hY hS hD),
    hasLocallyFiniteVariation_const_mul (hasLocallyFiniteVariation_sub (hv hS) (hv hD)) (1 / 4)] with ω h1 h2
  rwa [show (fun t ↦ C t ω) = fun t ↦ 1 / 4 * (S t ω - D t ω) from funext fun t ↦ by rw [h1 t]; ring]

/-- [kallenberg2021], formula (1) of Chapter 20: two semi-martingales have a covariation, and it is
almost surely unique. It is adapted, `0` at time `0`, with regular paths of locally finite
variation. -/
theorem exists_isOptionalCovariation_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hY : IsSemimartingale 𝓕 P Y) :
    (∃ C : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P X Y C) ∧
      (∀ C C' : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P X Y C → IsOptionalCovariation 𝓕 P X Y C' → Indistinguishable P C C') ∧
      ∀ C : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P X Y C → Adapted 𝓕 C ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ C t ω) ∧
        (∀ᵐ ω ∂P, C 0 ω = 0) ∧ HasLocallyFiniteVariation P C :=
  ⟨exists_isOptionalCovariation h𝓕 hX hY, fun _ _ ↦ isOptionalCovariation_unique h𝓕, fun _ hC ↦
    ⟨adapted_of_isOptionalCovariation h𝓕 hC, ae_isCadlag_of_isOptionalCovariation h𝓕 hC, ae_zero_of_isOptionalCovariation h𝓕 hC,
      hasLocallyFiniteVariation_of_isOptionalCovariation h𝓕 hC⟩⟩

end Algebra

end Kallenberg.Internal.Semimartingales
