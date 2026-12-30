/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks

/-! # Auxiliary results: checks of the complex covariation and integral

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Ito`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

section ComplexCovariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsComplexCovariation`: for `Z = X + i Y`, `[Z] = [X] + 2 i [X, Y] - [Y]`. It is a
complex continuous semi-martingale. -/
theorem isComplexCovariation_self_iff (h𝓕 : 𝓕.IsCompleteFor P) {X Y Q R K : ℝ≥0 → Ω → ℝ}
    (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) (hR : IsSemimartingaleCovariation 𝓕 P Y Y R)
    (hK : IsSemimartingaleCovariation 𝓕 P X Y K) (C : ℝ≥0 → Ω → ℂ) :
    (IsComplexCovariation 𝓕 P (fun t ω ↦ (X t ω : ℂ) + Y t ω * Complex.I) (fun t ω ↦ (X t ω : ℂ) + Y t ω * Complex.I) C ↔
      Indistinguishable P C fun t ω ↦ (Q t ω : ℂ) + 2 * Complex.I * K t ω - R t ω) ∧
      IsComplexContinuousSemimartingale 𝓕 P fun t ω ↦ (Q t ω : ℂ) + 2 * Complex.I * K t ω - R t ω := by
  let Z : ℝ≥0 → Ω → ℂ := fun t ω ↦ (X t ω : ℂ) + Y t ω * Complex.I
  have hZr : (fun t ω ↦ (Z t ω).re) = X := by
    funext t ω
    simp [Z]
  have hZi : (fun t ω ↦ (Z t ω).im) = Y := by
    funext t ω
    simp [Z]
  have hQ0 : IsSemimartingaleCovariation 𝓕 P X X Q := hQ
  have hR0 : IsSemimartingaleCovariation 𝓕 P Y Y R := hR
  obtain ⟨MX, AX, _, _, hXdec, _, _⟩ := hQ0
  obtain ⟨_, _, MY, AY, _, hYdec, _⟩ := hR0
  have hsmX : IsContinuousSemimartingale 𝓕 P X := ⟨MX, AX, hXdec⟩
  have hsmY : IsContinuousSemimartingale 𝓕 P Y := ⟨MY, AY, hYdec⟩
  have hQR : ∀ C C' : ℝ≥0 → Ω → ℝ, IsSemimartingaleCovariation 𝓕 P X X C →
      IsSemimartingaleCovariation 𝓕 P X X C' → Indistinguishable P C C' :=
    (exists_isSemimartingaleCovariation_and_unique h𝓕 hsmX hsmX).2
  have hRR : ∀ C C' : ℝ≥0 → Ω → ℝ, IsSemimartingaleCovariation 𝓕 P Y Y C →
      IsSemimartingaleCovariation 𝓕 P Y Y C' → Indistinguishable P C C' :=
    (exists_isSemimartingaleCovariation_and_unique h𝓕 hsmY hsmY).2
  have hXY : ∀ C C' : ℝ≥0 → Ω → ℝ, IsSemimartingaleCovariation 𝓕 P X Y C →
      IsSemimartingaleCovariation 𝓕 P X Y C' → Indistinguishable P C C' :=
    (exists_isSemimartingaleCovariation_and_unique h𝓕 hsmX hsmY).2
  constructor
  · constructor
    · intro hC
      obtain ⟨C₁₁, C₂₂, C₁₂, C₂₁, h11, h22, h12, h21, hCind⟩ := hC
      rw [hZr] at h11 h12 h21
      rw [hZi] at h22 h12 h21
      have h11eq : Indistinguishable P C₁₁ Q := hQR C₁₁ Q h11 hQ
      have h22eq : Indistinguishable P C₂₂ R := hRR C₂₂ R h22 hR
      have h12eq : Indistinguishable P C₁₂ K := hXY C₁₂ K h12 hK
      have h21eq : Indistinguishable P C₂₁ K :=
        hXY C₂₁ K (isSemimartingaleCovariation_comm.mp h21) hK
      filter_upwards [hCind, h11eq, h22eq, h12eq, h21eq] with ω hω h₁ h₂ h₃ h₄ t
      rw [hω t, h₁ t, h₂ t, h₃ t, h₄ t]
      push_cast
      ring
    · intro hInd
      have hQ' : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (Z t ω).re) Q := by
        rw [hZr]; exact hQ
      have hR' : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ (Z t ω).im) (fun t ω ↦ (Z t ω).im) R := by
        rw [hZi]; exact hR
      have hK' : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (Z t ω).im) K := by
        rw [hZr, hZi]; exact hK
      refine ⟨Q, R, K, K, hQ', hR', hK', isSemimartingaleCovariation_comm.mpr hK', ?_⟩
      filter_upwards [hInd] with ω hω t
      rw [hω t]
      push_cast
      ring
  · obtain ⟨MQ, AQ, hdecQ⟩ := isContinuousSemimartingale_of_covariation hQ
    obtain ⟨MR, AR, hdecR⟩ := isContinuousSemimartingale_of_covariation hR
    obtain ⟨MK, AK, hdecK⟩ := isContinuousSemimartingale_of_covariation hK
    constructor
    · refine ⟨_, _, IsContinuousSemimartingaleDecomposition.congr h𝓕
        (IsContinuousSemimartingaleDecomposition.add h𝓕 hdecQ
          (IsContinuousSemimartingaleDecomposition.const_mul (-1 : ℝ) hdecR))
        (.of_forall fun ω t ↦ ?_) (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)⟩
      simp
      ring
    · refine ⟨_, _, IsContinuousSemimartingaleDecomposition.congr h𝓕
        (IsContinuousSemimartingaleDecomposition.const_mul (2 : ℝ) hdecK)
        (.of_forall fun ω t ↦ ?_) (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)⟩
      simp

end ComplexCovariation

section ComplexIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsComplexIntegral`: for `W` in `L(Z)` the integral `W · Z` exists; it is almost surely
unique, and it is a complex continuous semi-martingale. -/
theorem exists_isComplexIntegral_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {Z W : ℝ≥0 → Ω → ℂ} :
    (IsComplexIntegrand 𝓕 P Z W → ∃ I : ℝ≥0 → Ω → ℂ, IsComplexIntegral 𝓕 P Z W I) ∧
      ∀ I I' : ℝ≥0 → Ω → ℂ, IsComplexIntegral 𝓕 P Z W I → IsComplexIntegral 𝓕 P Z W I' →
        Indistinguishable P I I' ∧ IsComplexContinuousSemimartingale 𝓕 P I := by
  constructor
  · intro hInt
    obtain ⟨h₁₁, h₂₁, h₁₂, h₂₂⟩ := hInt
    obtain ⟨I₁, hI₁⟩ := (exists_isSemimartingaleIntegral h𝓕).2 ((exists_isSemimartingaleIntegral h𝓕).1 h₁₁)
    obtain ⟨I₂, hI₂⟩ := (exists_isSemimartingaleIntegral h𝓕).2 ((exists_isSemimartingaleIntegral h𝓕).1 h₂₂)
    obtain ⟨I₃, hI₃⟩ := (exists_isSemimartingaleIntegral h𝓕).2 ((exists_isSemimartingaleIntegral h𝓕).1 h₂₁)
    obtain ⟨I₄, hI₄⟩ := (exists_isSemimartingaleIntegral h𝓕).2 ((exists_isSemimartingaleIntegral h𝓕).1 h₁₂)
    refine ⟨fun t ω ↦ ((I₁ t ω - I₂ t ω : ℝ) : ℂ) + ((I₃ t ω + I₄ t ω : ℝ) : ℂ) * Complex.I,
      I₁, I₂, I₃, I₄, hI₁, hI₂, hI₃, hI₄, ?_⟩
    exact Indistinguishable.refl _ _
  · intro I I' hI hI'
    obtain ⟨I₁, I₂, I₃, I₄, hI₁, hI₂, hI₃, hI₄, hInd⟩ := hI
    obtain ⟨I₁', I₂', I₃', I₄', hI₁', hI₂', hI₃', hI₄', hInd'⟩ := hI'
    have h1 : Indistinguishable P I₁ I₁' := isSemimartingaleIntegral_unique h𝓕 hI₁ hI₁'
    have h2 : Indistinguishable P I₂ I₂' := isSemimartingaleIntegral_unique h𝓕 hI₂ hI₂'
    have h3 : Indistinguishable P I₃ I₃' := isSemimartingaleIntegral_unique h𝓕 hI₃ hI₃'
    have h4 : Indistinguishable P I₄ I₄' := isSemimartingaleIntegral_unique h𝓕 hI₄ hI₄'
    constructor
    · filter_upwards [hInd, hInd', h1, h2, h3, h4] with ω hω hω' h1ω h2ω h3ω h4ω t
      rw [hω t, hω' t, h1ω t, h2ω t, h3ω t, h4ω t]
    · have hsm₁ : IsContinuousSemimartingale 𝓕 P I₁ :=
        (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI₁).2
      have hsm₂ : IsContinuousSemimartingale 𝓕 P I₂ :=
        (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI₂).2
      have hsm₃ : IsContinuousSemimartingale 𝓕 P I₃ :=
        (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI₃).2
      have hsm₄ : IsContinuousSemimartingale 𝓕 P I₄ :=
        (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI₄).2
      have hre : Indistinguishable P (fun t ω ↦ I₁ t ω + (-1 : ℝ) * I₂ t ω)
          (fun t ω ↦ (I t ω).re) := by
        filter_upwards [hInd] with ω hω t
        rw [hω t]
        simp
        ring
      have him : Indistinguishable P (fun t ω ↦ I₃ t ω + I₄ t ω)
          (fun t ω ↦ (I t ω).im) := by
        filter_upwards [hInd] with ω hω t
        rw [hω t]
        simp
      constructor
      · obtain ⟨M₁, A₁, hdec₁⟩ := hsm₁
        obtain ⟨M₂, A₂, hdec₂⟩ := hsm₂
        exact ⟨_, _, IsContinuousSemimartingaleDecomposition.congr h𝓕
          (IsContinuousSemimartingaleDecomposition.add h𝓕 hdec₁
            (IsContinuousSemimartingaleDecomposition.const_mul (-1 : ℝ) hdec₂))
          hre (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)⟩
      · obtain ⟨M₃, A₃, hdec₃⟩ := hsm₃
        obtain ⟨M₄, A₄, hdec₄⟩ := hsm₄
        exact ⟨_, _, IsContinuousSemimartingaleDecomposition.congr h𝓕
          (IsContinuousSemimartingaleDecomposition.add h𝓕 hdec₃ hdec₄)
          him (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)⟩

end ComplexIntegral

section ComplexPublic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- For a complex continuous semi-martingale `Z` and an adapted integrand `W` with almost surely
continuous paths, the complex integral `W · Z` exists. -/
theorem isComplexIntegral_of_continuous (h𝓕 : 𝓕.IsCompleteFor P) {Z W : ℝ≥0 → Ω → ℂ}
    (hZ : IsComplexContinuousSemimartingale 𝓕 P Z)
    (hWre : Adapted 𝓕 fun t ω ↦ (W t ω).re) (hWim : Adapted 𝓕 fun t ω ↦ (W t ω).im)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) :
    ∃ I : ℝ≥0 → Ω → ℂ, IsComplexIntegral 𝓕 P Z W I := by
  have hWrec : ∀ᵐ ω ∂P, Continuous fun t ↦ (W t ω).re :=
    hWc.mono fun ω hω ↦ Complex.continuous_re.comp hω
  have hWimc : ∀ᵐ ω ∂P, Continuous fun t ↦ (W t ω).im :=
    hWc.mono fun ω hω ↦ Complex.continuous_im.comp hω
  obtain ⟨I₁, hI₁⟩ :=
    (exists_isSemimartingaleIntegral_of_continuous h𝓕 hZ.1 hWre).2 hWrec
  obtain ⟨I₂, hI₂⟩ :=
    (exists_isSemimartingaleIntegral_of_continuous h𝓕 hZ.2 hWim).2 hWimc
  obtain ⟨I₃, hI₃⟩ :=
    (exists_isSemimartingaleIntegral_of_continuous h𝓕 hZ.2 hWre).2 hWrec
  obtain ⟨I₄, hI₄⟩ :=
    (exists_isSemimartingaleIntegral_of_continuous h𝓕 hZ.1 hWim).2 hWimc
  exact ⟨fun t ω ↦ ((I₁ t ω - I₂ t ω : ℝ) : ℂ) + ((I₃ t ω + I₄ t ω : ℝ) : ℂ) * Complex.I,
    I₁, I₂, I₃, I₄, hI₁, hI₂, hI₃, hI₄, Indistinguishable.refl _ _⟩

/-- Check of `IsComplexCovariation`: the covariation of two complex continuous semi-martingales
exists. -/
theorem exists_isComplexCovariation (h𝓕 : 𝓕.IsCompleteFor P) {Z W : ℝ≥0 → Ω → ℂ}
    (hZ : IsComplexContinuousSemimartingale 𝓕 P Z) (hW : IsComplexContinuousSemimartingale 𝓕 P W) :
    ∃ C : ℝ≥0 → Ω → ℂ, IsComplexCovariation 𝓕 P Z W C := by
  obtain ⟨C₁₁, h11⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 hZ.1 hW.1).1
  obtain ⟨C₂₂, h22⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 hZ.2 hW.2).1
  obtain ⟨C₁₂, h12⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 hZ.1 hW.2).1
  obtain ⟨C₂₁, h21⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 hZ.2 hW.1).1
  exact ⟨fun t ω ↦ ((C₁₁ t ω - C₂₂ t ω : ℝ) : ℂ) + ((C₁₂ t ω + C₂₁ t ω : ℝ) : ℂ) * Complex.I,
    C₁₁, C₂₂, C₁₂, C₂₁, h11, h22, h12, h21, Indistinguishable.refl _ _⟩

/-- Check of `IsComplexCovariation`: the complex covariation of two complex continuous
semi-martingales is almost surely unique. -/
theorem isComplexCovariation_unique (h𝓕 : 𝓕.IsCompleteFor P) {Z W C C' : ℝ≥0 → Ω → ℂ}
    (hC : IsComplexCovariation 𝓕 P Z W C) (hC' : IsComplexCovariation 𝓕 P Z W C') :
    Indistinguishable P C C' := by
  obtain ⟨C₁₁, C₂₂, C₁₂, C₂₁, h11, h22, h12, h21, hCind⟩ := hC
  obtain ⟨C₁₁', C₂₂', C₁₂', C₂₁', h11', h22', h12', h21', hCind'⟩ := hC'
  have h11mem := h11
  have h22mem := h22
  obtain ⟨M, A, N, B, hZre, hWre, _⟩ := h11mem
  obtain ⟨M', A', N', B', hZim, hWim, _⟩ := h22mem
  have hZsm : IsComplexContinuousSemimartingale 𝓕 P Z := ⟨⟨M, A, hZre⟩, ⟨M', A', hZim⟩⟩
  have hWsm : IsComplexContinuousSemimartingale 𝓕 P W := ⟨⟨N, B, hWre⟩, ⟨N', B', hWim⟩⟩
  have e11 : Indistinguishable P C₁₁ C₁₁' :=
    (exists_isSemimartingaleCovariation_and_unique h𝓕 hZsm.1 hWsm.1).2 C₁₁ C₁₁' h11 h11'
  have e22 : Indistinguishable P C₂₂ C₂₂' :=
    (exists_isSemimartingaleCovariation_and_unique h𝓕 hZsm.2 hWsm.2).2 C₂₂ C₂₂' h22 h22'
  have e12 : Indistinguishable P C₁₂ C₁₂' :=
    (exists_isSemimartingaleCovariation_and_unique h𝓕 hZsm.1 hWsm.2).2 C₁₂ C₁₂' h12 h12'
  have e21 : Indistinguishable P C₂₁ C₂₁' :=
    (exists_isSemimartingaleCovariation_and_unique h𝓕 hZsm.2 hWsm.1).2 C₂₁ C₂₁' h21 h21'
  filter_upwards [hCind, hCind', e11, e22, e12, e21] with ω hω hω' e11ω e22ω e12ω e21ω t
  rw [hω t, hω' t, e11ω t, e22ω t, e12ω t, e21ω t]

end ComplexPublic

end Kallenberg.Internal.StochasticCalculus
