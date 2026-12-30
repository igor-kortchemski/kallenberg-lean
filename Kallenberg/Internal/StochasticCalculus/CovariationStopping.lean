/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationConstruction
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Kallenberg.Internal.StochasticCalculus.MartingaleTerminalValues
public import Kallenberg.Internal.Compensator.Doleans

/-! # Auxiliary results ([kallenberg2021], 18.5 (vi): covariation and stopping; energy identity)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.QuadraticVariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

/-! ### Stopping and the covariation relation -/

section CovariationStopping

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Stopping a process of locally finite variation at any optional time gives a process of locally
finite variation. -/
theorem hasLocallyFiniteVariation_stoppedProcess {V : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    (hV : HasLocallyFiniteVariation P V) : HasLocallyFiniteVariation P (stoppedProcess V τ) := by
  filter_upwards [hV] with ω hVω a b _ _
  let g : ℝ≥0 → ℝ≥0 := fun t ↦ (min (t : WithTop ℝ≥0) (τ ω)).untopA
  have hgmono : Monotone g := fun s t hst ↦ by
    rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min]
    exact min_le_min_right _ (WithTop.coe_le_coe.2 hst)
  have hcomp : (fun t ↦ stoppedProcess V τ t ω) = (fun t ↦ V t ω) ∘ g := rfl
  rw [hcomp, Set.univ_inter]
  refine ne_top_of_le_ne_top ?_ (eVariationOn.comp_le_of_monotoneOn (s := Set.Icc (g a) (g b))
    (t := Set.Icc a b) (fun t ↦ V t ω) g (hgmono.monotoneOn _) fun x hx ↦ ⟨hgmono hx.1, hgmono hx.2⟩)
  have hbound := hVω (g a) (g b) (by simp) (by simp)
  simpa only [Set.univ_inter, BoundedVariationOn] using hbound

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 18.5 (vi): `[M^τ, N] = [M^τ, N^τ] = [M, N]^τ` for every optional time
`τ`. -/
theorem isCovariation_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hV : IsCovariation 𝓕 P M N V) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsCovariation 𝓕 P (stoppedProcess M τ) N (stoppedProcess V τ) ∧
      IsCovariation 𝓕 P (stoppedProcess M τ) (stoppedProcess N τ) (stoppedProcess V τ) := by
  have hVcont : ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess V τ t ω :=
    hV.continuous.mono fun ω h ↦ continuous_stoppedProcess h τ
  have hVzero : ∀ᵐ ω ∂P, stoppedProcess V τ 0 ω = 0 := by
    filter_upwards [hV.zero] with ω h
    rw [stoppedProcess_zero_time, h]
  have hVvar : HasLocallyFiniteVariation P (stoppedProcess V τ) :=
    hasLocallyFiniteVariation_stoppedProcess hV.hasLocallyFiniteVariation
  have hMNVrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω * N t ω - V t ω := by
    filter_upwards [hM.continuous, hN.continuous, hV.continuous] with ω h1 h2 h3
    exact ((h1.mul h2).sub h3).isRightContinuous
  have hMNstp : IsCovariation 𝓕 P (stoppedProcess M τ) (stoppedProcess N τ)
      (stoppedProcess V τ) := by
    refine ⟨hVcont, hVzero, hVvar, ?_⟩
    have h1 := isLocalMartingale_stoppedProcess h𝓕 hV.isLocalMartingale hMNVrc hτ
    have heq : stoppedProcess (fun t ω ↦ M t ω * N t ω - V t ω) τ =
        fun t ω ↦ stoppedProcess M τ t ω * stoppedProcess N τ t ω - stoppedProcess V τ t ω := by
      funext t ω
      rfl
    rw [heq] at h1
    exact h1
  refine ⟨?_, hMNstp⟩
  obtain ⟨M', hM'ad, hM'cont, hMM'⟩ :=
    exists_continuous_indistinguishable h𝓕 hM.stronglyAdapted hM.continuous
  have hM'prog : IsStronglyProgressive 𝓕 M' :=
    isStronglyProgressive_of_isRightContinuous hM'ad fun ω ↦ (hM'cont ω).isRightContinuous
  let ξ : Ω → ℝ := stoppedValue M' τ
  have hξ : Measurable[hτ.ambientSpace] ξ :=
    (measurable_stoppedValue hM'prog hτ).mono
      (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace hτ) le_rfl
  have hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω :=
    hN.continuous.mono fun ω h ↦ h.isRightContinuous
  have hfirst : IsLocalMartingale 𝓕 P (stoppedProcess (fun t ω ↦ M t ω * N t ω - V t ω) τ) :=
    isLocalMartingale_stoppedProcess h𝓕 hV.isLocalMartingale hMNVrc hτ
  have hsecond : IsLocalMartingale 𝓕 P
      (fun t ω ↦ ξ ω * (N t ω - stoppedProcess N τ t ω)) :=
    isLocalMartingale_mul_sub_stoppedProcess h𝓕 hN.toIsLocalMartingale hNrc hτ hξ
  have hfirst_rc : ∀ᵐ ω ∂P,
      IsRightContinuous fun t ↦ stoppedProcess (fun t ω ↦ M t ω * N t ω - V t ω) τ t ω := by
    filter_upwards [hMNVrc] with ω h
    exact isRightContinuous_stoppedProcess h τ
  have hsecond_rc : ∀ᵐ ω ∂P,
      IsRightContinuous fun t ↦ ξ ω * (N t ω - stoppedProcess N τ t ω) := by
    filter_upwards [hN.continuous] with ω h
    exact (continuous_const.mul (h.sub (continuous_stoppedProcess h τ))).isRightContinuous
  have hsum : IsLocalMartingale 𝓕 P
      (fun t ω ↦ stoppedProcess (fun t ω ↦ M t ω * N t ω - V t ω) τ t ω +
        ξ ω * (N t ω - stoppedProcess N τ t ω)) :=
    IsLocalMartingale.add h𝓕 hfirst hsecond hfirst_rc hsecond_rc
  have hind : Indistinguishable P
      (fun t ω ↦ stoppedProcess M τ t ω * N t ω - stoppedProcess V τ t ω)
      (fun t ω ↦ stoppedProcess (fun t ω ↦ M t ω * N t ω - V t ω) τ t ω +
        ξ ω * (N t ω - stoppedProcess N τ t ω)) := by
    filter_upwards [hMM'] with ω hω t
    have hξeq : ξ ω = stoppedValue M τ ω := by
      simp only [ξ, stoppedValue]
      exact (hω _).symm
    rw [hξeq]
    by_cases ht : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht,
        stoppedProcess_eq_of_le ht]
      ring
    · have hle : τ ω ≤ (t : WithTop ℝ≥0) := le_of_lt (not_le.1 ht)
      have hmin : min (t : WithTop ℝ≥0) (τ ω) = τ ω := min_eq_right hle
      simp only [stoppedProcess, stoppedValue, hmin]
      ring
  refine ⟨hVcont, hVzero, hVvar, ?_⟩
  exact IsLocalMartingale.congr_indistinguishable h𝓕 hsum hind.symm

/-- [kallenberg2021], Theorem 18.5 (ii) to (vi), as almost sure equalities between the chosen
versions. -/
theorem covariation_properties (h𝓕 : 𝓕.IsCompleteFor P) {M M' N : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM' : IsContinuousLocalMartingale 𝓕 P M')
    (hN : IsContinuousLocalMartingale 𝓕 P N) :
    Indistinguishable P (covariation 𝓕 P M N) (covariation 𝓕 P N M) ∧
      (∀ a b : ℝ, Indistinguishable P (covariation 𝓕 P (fun t ω ↦ a * M t ω + b * M' t ω) N)
        fun t ω ↦ a * covariation 𝓕 P M N t ω + b * covariation 𝓕 P M' N t ω) ∧
      Indistinguishable P (covariation 𝓕 P M N) (covariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) N) ∧
      (∀ᵐ ω ∂P, Monotone fun t ↦ covariation 𝓕 P M M t ω) ∧
      ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ →
        Indistinguishable P (covariation 𝓕 P (stoppedProcess M τ) N)
            (covariation 𝓕 P (stoppedProcess M τ) (stoppedProcess N τ)) ∧
          Indistinguishable P (covariation 𝓕 P (stoppedProcess M τ) (stoppedProcess N τ))
            (stoppedProcess (covariation 𝓕 P M N) τ) := by
  have hC_MN : IsCovariation 𝓕 P M N (covariation 𝓕 P M N) :=
    (isCovariation_covariation h𝓕 hM hN).1
  have hcomm : Indistinguishable P (covariation 𝓕 P M N) (covariation 𝓕 P N M) := by
    have hC_NM : IsCovariation 𝓕 P N M (covariation 𝓕 P N M) :=
      (isCovariation_covariation h𝓕 hN hM).1
    exact isCovariation_unique h𝓕 hM hN hC_MN (isCovariation_comm.2 hC_NM)
  have hlin : ∀ a b : ℝ, Indistinguishable P
      (covariation 𝓕 P (fun t ω ↦ a * M t ω + b * M' t ω) N)
      (fun t ω ↦ a * covariation 𝓕 P M N t ω + b * covariation 𝓕 P M' N t ω) := by
    intro a b
    have hL : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ a * M t ω + b * M' t ω) :=
      IsContinuousLocalMartingale.add h𝓕 (IsContinuousLocalMartingale.const_mul hM a)
        (IsContinuousLocalMartingale.const_mul hM' b)
    have hlinC : IsCovariation 𝓕 P (fun t ω ↦ a * M t ω + b * M' t ω) N
        (fun t ω ↦ a * covariation 𝓕 P M N t ω + b * covariation 𝓕 P M' N t ω) :=
      isCovariation_linear h𝓕 hM hM' hN hC_MN
        (isCovariation_covariation h𝓕 hM' hN).1 a b
    exact isCovariation_unique h𝓕 hL hN (isCovariation_covariation h𝓕 hL hN).1 hlinC
  have hcent : Indistinguishable P (covariation 𝓕 P M N)
      (covariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) N) := by
    have hM0 : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω - M 0 ω) :=
      IsContinuousLocalMartingale.sub_initial hM
    have hC0 : IsCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) N (covariation 𝓕 P M N) :=
      (isCovariation_sub_initial_iff h𝓕 hM hN).1.1 hC_MN
    exact isCovariation_unique h𝓕 hM0 hN hC0 (isCovariation_covariation h𝓕 hM0 hN).1
  have hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ covariation 𝓕 P M M t ω :=
    ae_monotone_covariation h𝓕 hM
  refine ⟨hcomm, hlin, hcent, hmono, fun τ hτ ↦ ?_⟩
  have hMτ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M τ) :=
    isContinuousLocalMartingale_stoppedProcess h𝓕 hM hτ
  have hNτ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess N τ) :=
    isContinuousLocalMartingale_stoppedProcess h𝓕 hN hτ
  have hStp := isCovariation_stoppedProcess h𝓕 hM hN hC_MN hτ
  have h1 : Indistinguishable P (covariation 𝓕 P (stoppedProcess M τ) N)
      (stoppedProcess (covariation 𝓕 P M N) τ) :=
    isCovariation_unique h𝓕 hMτ hN (isCovariation_covariation h𝓕 hMτ hN).1 hStp.1
  have h2 : Indistinguishable P
      (covariation 𝓕 P (stoppedProcess M τ) (stoppedProcess N τ))
      (stoppedProcess (covariation 𝓕 P M N) τ) :=
    isCovariation_unique h𝓕 hMτ hNτ (isCovariation_covariation h𝓕 hMτ hNτ).1 hStp.2
  exact ⟨h1.trans h2.symm, h2⟩

end CovariationStopping

/-! ### Energy identities -/

section EnergyIdentity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The square of a supremum of a monotone sequence in `ℝ≥0∞` is the supremum of the squares. -/
private lemma iSup_sq_eq_iSup_sq {ι : Type*} [LinearOrder ι] {a : ι → ℝ≥0∞} :
    (⨆ i, a i) ^ 2 = ⨆ i, (a i) ^ 2 :=
  ENNReal.iSup_pow_of_ne_zero (by norm_num) a

/-- For a real-valued function, the square of its `L²` seminorm is the integral of the squared
absolute value. -/
private lemma eLpNorm_sq_eq_lintegral_ofReal {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    (eLpNorm f 2 P) ^ 2 = ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hptop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have he := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := P) (f := f) (p := (2 : ℝ≥0∞)) hp0 hptop hf
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at he
  rw [← ENNReal.rpow_natCast (eLpNorm f 2 P) 2, he, ← ENNReal.rpow_mul]
  have h12 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [h12, ENNReal.rpow_one]
  refine lintegral_congr_ae (.of_forall fun ω => ?_)
  beta_reduce
  rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg (f ω)) 2, sq_abs]

/-- For a `ℝ≥0∞`-valued function, the square of its `L²` seminorm is the integral of its square. -/
private lemma eLpNorm_ennreal_sq_eq_lintegral {f : Ω → ℝ≥0∞} (hf : AEStronglyMeasurable f P) :
    (eLpNorm f 2 P) ^ 2 = ∫⁻ ω, f ω ^ 2 ∂P := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hptop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have he := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := P) (f := f) (p := (2 : ℝ≥0∞)) hp0 hptop hf
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at he
  rw [← ENNReal.rpow_natCast (eLpNorm f 2 P) 2, he, ← ENNReal.rpow_mul]
  have h12 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [h12, ENNReal.rpow_one]
  refine lintegral_congr_ae (.of_forall fun ω => ?_)
  beta_reduce
  rw [ENNReal.rpow_two, enorm_eq_self]

/-- Finite `L²` seminorm from a finite integral of the square. -/
private lemma eLpNorm_lt_top_of_lintegral_sq_lt_top {f : Ω → ℝ≥0∞} (hf : AEStronglyMeasurable f P)
    (hfin : ∫⁻ ω, f ω ^ 2 ∂P ≠ ⊤) : eLpNorm f 2 P < ⊤ := by
  have hsq := eLpNorm_ennreal_sq_eq_lintegral hf
  have hsq_ne : (eLpNorm f 2 P) ^ 2 ≠ ⊤ := by rwa [hsq]
  by_contra h
  rw [not_lt] at h
  have htop : eLpNorm f 2 P = ⊤ := top_le_iff.1 h
  rw [htop] at hsq_ne
  simp at hsq_ne

/-- An inequality between real integrals of a square and a nonnegative function gives the same
inequality between the corresponding lower Lebesgue integrals. -/
private lemma lintegral_ofReal_sq_eq_ofReal {X Q : Ω → ℝ} (hX : Integrable (fun ω => X ω ^ 2) P)
    (hQ : Integrable Q P) (hQnn : 0 ≤ᵐ[P] Q) (hint : ∫ ω, X ω ^ 2 ∂P = ∫ ω, Q ω ∂P) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P = ∫⁻ ω, ENNReal.ofReal (Q ω) ∂P := by
  rw [← ofReal_integral_eq_lintegral_ofReal hX (.of_forall fun ω => sq_nonneg (X ω)),
    ← ofReal_integral_eq_lintegral_ofReal hQ hQnn, hint]

/-- The lower Lebesgue integral of the square of a real number is the square of its `ℝ≥0∞` norm. -/
private lemma ofReal_sq_eq_enorm_sq (x : ℝ) : ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ 2 := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x) 2, sq_abs]

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- A covariation of a continuous local martingale with itself is almost surely nonnegative. -/
private lemma ae_nonneg_of_isCovariation_self (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (hQ : IsCovariation 𝓕 P M M Q) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω := by
  have hmono : ∀ᵐ ω ∂P, Monotone fun t => Q t ω :=
    (isCovariation_self_monotone h𝓕 hM).1 Q hQ
  filter_upwards [hmono, hQ.zero] with ω hmonoω hzero t
  have h := hmonoω (show (0 : ℝ≥0) ≤ t from zero_le)
  simpa only [hzero] using h

/-- Localization giving bounded stopped versions of `M` and `Q`, with the stopped `M` a
martingale. -/
private lemma exists_localizing_bounded_covariation (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hQ : IsCovariation 𝓕 P M M Q) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 ρ P ∧
      (∀ n, Martingale (stoppedProcess M (ρ n)) 𝓕 P) ∧
      (∀ᵐ ω ∂P, ∀ n t, |stoppedProcess M (ρ n) t ω| ≤ (n : ℝ) + 1) ∧
      (∀ᵐ ω ∂P, ∀ n t, |stoppedProcess Q (ρ n) t ω| ≤ (n : ℝ) + 1) := by
  obtain ⟨τ, hτ, hτn, hm, hb⟩ :=
    exists_isLocalizingSequence_martingale_bounded h𝓕 (ι := Unit) (M := fun _ => M) fun _ => hM
  obtain ⟨σ, hσ, hσn, hbQ⟩ := exists_isLocalizingSequence_bounded_pair h𝓕 (ι := Unit)
    (X := fun _ => Q)
    (fun _ => stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ)
    (fun _ => hQ.continuous)
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n => τ n ⊓ σ n
  have hρ : IsLocalizingSequence 𝓕 ρ P := hτ.min hσ
  have hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => M t ω :=
    hM.continuous.mono fun ω h => h.isRightContinuous
  have hmart (n : ℕ) : Martingale (stoppedProcess M (ρ n)) 𝓕 P := by
    have h1 : Martingale (fun t ω => stoppedProcess M (ρ n) t ω - M 0 ω) 𝓕 P :=
      martingale_stoppedProcess_sub_initial_of_le h𝓕 hMrc (hm n ()) (hρ.isStoppingTime n)
        fun ω => min_le_left _ _
    refine Martingale.congr_ae h𝓕 h1 fun t => ?_
    filter_upwards [hM0] with ω hω
    rw [hω, sub_zero]
  refine ⟨ρ, hρ, hmart, ?_, ?_⟩
  · filter_upwards [hb, hM0] with ω hbω hM0ω n t
    have h := abs_stoppedProcess_sub_initial_le_of_le (τ := τ n) (ρ := ρ n)
      (min_le_left _ _) (fun s => hbω n () s) t
    simpa only [hM0ω, sub_zero] using h
  · filter_upwards [hbQ, hQ.zero] with ω hbQω hQ0ω n t
    have h := abs_stoppedProcess_sub_initial_le_of_le (τ := σ n) (ρ := ρ n)
      (min_le_right _ _) (fun s => hbQω n () s) t
    simpa only [hQ0ω, sub_zero] using h

/-- The localized formal identity between the second moment of a martingale and the expectation
of its quadratic variation. -/
private lemma localized_integral_sq_eq (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hQ : IsCovariation 𝓕 P M M Q)
    {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : IsLocalizingSequence 𝓕 ρ P)
    (hMart : ∀ n, Martingale (stoppedProcess M (ρ n)) 𝓕 P)
    (hMbound : ∀ᵐ ω ∂P, ∀ n t, |stoppedProcess M (ρ n) t ω| ≤ (n : ℝ) + 1)
    (hQbound : ∀ᵐ ω ∂P, ∀ n t, |stoppedProcess Q (ρ n) t ω| ≤ (n : ℝ) + 1) :
    ∀ n t, ∫ ω, (stoppedProcess M (ρ n) t ω) ^ 2 ∂P = ∫ ω, stoppedProcess Q (ρ n) t ω ∂P := by
  have hQad : StronglyAdapted 𝓕 Q :=
    stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => M t ω * M t ω - Q t ω := by
    filter_upwards [hM.continuous, hQ.continuous] with ω h1 h2
    exact ((h1.mul h1).sub h2).isRightContinuous
  intro n t
  let D : ℝ≥0 → Ω → ℝ := fun t ω => (stoppedProcess M (ρ n) t ω) ^ 2 - stoppedProcess Q (ρ n) t ω
  have hDloc : IsLocalMartingale 𝓕 P D := by
    have h1 := isLocalMartingale_stoppedProcess h𝓕 hQ.isLocalMartingale hrc (hρ.isStoppingTime n)
    have hDeq : stoppedProcess (fun t ω => M t ω * M t ω - Q t ω) (ρ n) = D := by
      funext s ω
      simp only [D, stoppedProcess, pow_two]
    rwa [hDeq] at h1
  have hDbound : ∀ᵐ ω ∂P, ∀ s, |D s ω| ≤ ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) := by
    filter_upwards [hMbound, hQbound] with ω hMb hQb s
    have h1 := hMb n s
    have h2 := hQb n s
    calc |D s ω| = |(stoppedProcess M (ρ n) s ω) ^ 2 - stoppedProcess Q (ρ n) s ω| := rfl
      _ ≤ |(stoppedProcess M (ρ n) s ω) ^ 2| + |stoppedProcess Q (ρ n) s ω| := abs_sub _ _
      _ = |stoppedProcess M (ρ n) s ω| ^ 2 + |stoppedProcess Q (ρ n) s ω| := by rw [abs_pow]
      _ ≤ ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) := by gcongr
  have hDmart : Martingale D 𝓕 P := martingale_of_isLocalMartingale_of_bounded hDloc hDbound
  have hDzero : ∫ ω, D 0 ω ∂P = 0 := by
    have h0ae : D 0 =ᵐ[P] 0 := by
      filter_upwards [hM0, hQ.zero] with ω hM0ω hQ0ω
      simp only [D, stoppedProcess_zero_time, hM0ω, hQ0ω, Pi.zero_apply]
      norm_num
    rw [integral_congr_ae h0ae]
    simp
  have hDint : ∫ ω, D t ω ∂P = 0 := by
    calc ∫ ω, D t ω ∂P = ∫ ω, (P[D t | 𝓕 0]) ω ∂P :=
          (integral_condExp (μ := P) (f := D t) (m := 𝓕 0) (𝓕.le 0)).symm
      _ = ∫ ω, D 0 ω ∂P :=
          integral_congr_ae (hDmart.condExp_ae_eq (show (0 : ℝ≥0) ≤ t from zero_le))
      _ = 0 := hDzero
  have hMsq_int : Integrable (fun ω => (stoppedProcess M (ρ n) t ω) ^ 2) P := by
    refine Integrable.of_bound ?_ (((n : ℝ) + 1) ^ 2) ?_
    · exact ((hMart n).stronglyAdapted t).mono (𝓕.le t) |>.aestronglyMeasurable.pow 2
    · filter_upwards [hMbound] with ω hω
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hω n t) 2
  have hQ_int : Integrable (fun ω => stoppedProcess Q (ρ n) t ω) P := by
    refine Integrable.of_bound ?_ ((n : ℝ) + 1) ?_
    · exact (stronglyAdapted_stoppedProcess_of_rc h𝓕 hQad
        (hQ.continuous.mono fun ω h => h.isRightContinuous) (hρ.isStoppingTime n) t).mono (𝓕.le t)
        |>.aestronglyMeasurable
    · filter_upwards [hQbound] with ω hω
      rw [Real.norm_eq_abs]
      exact hω n t
  rw [show D t = fun ω => (stoppedProcess M (ρ n) t ω) ^ 2 - stoppedProcess Q (ρ n) t ω from rfl] at hDint
  rw [integral_sub hMsq_int hQ_int] at hDint
  exact sub_eq_zero.1 hDint

omit [𝓕.IsRightContinuous] in
/-- The terminal-variable identity for the bounded localization: the `L²` norm squared of the
terminal variable of a stopped martingale equals the integral of the terminal value of the stopped
covariation. -/
private lemma localized_terminalValue_eq (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hQ : IsCovariation 𝓕 P M M Q)
    {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : IsLocalizingSequence 𝓕 ρ P)
    (hMart : ∀ n, Martingale (stoppedProcess M (ρ n)) 𝓕 P)
    (hMbound : ∀ᵐ ω ∂P, ∀ n t, |stoppedProcess M (ρ n) t ω| ≤ (n : ℝ) + 1)
    (hQbound : ∀ᵐ ω ∂P, ∀ n t, |stoppedProcess Q (ρ n) t ω| ≤ (n : ℝ) + 1)
    (hQnn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω)
    (hQmono : ∀ᵐ ω ∂P, Monotone fun t => Q t ω)
    (hMunic : ∀ n t, ∫ ω, (stoppedProcess M (ρ n) t ω) ^ 2 ∂P =
      ∫ ω, stoppedProcess Q (ρ n) t ω ∂P)
    (n : ℕ) :
    ∃ ξ : Ω → ℝ, MemLp ξ 2 P ∧
      (∀ᵐ ω ∂P, Tendsto (fun t => stoppedProcess M (ρ n) t ω) atTop (𝓝 (ξ ω))) ∧
      (eLpNorm ξ 2 P) ^ 2 = ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ∂P ∧
      eLpNorm (totalSup (stoppedProcess M (ρ n))) 2 P ≤ 2 * eLpNorm ξ 2 P := by
  let Mn : ℝ≥0 → Ω → ℝ := stoppedProcess M (ρ n)
  let Qn : ℝ≥0 → Ω → ℝ := stoppedProcess Q (ρ n)
  have hMn_bound : ∀ᵐ ω ∂P, ∀ t, |Mn t ω| ≤ (n : ℝ) + 1 :=
    hMbound.mono fun ω h t => h n t
  have hQn_bound : ∀ᵐ ω ∂P, ∀ t, |Qn t ω| ≤ (n : ℝ) + 1 :=
    hQbound.mono fun ω h t => h n t
  have hMn_L2_bound (t : ℝ≥0) : eLpNorm (Mn t) 2 P ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
    have h1 : eLpNorm (Mn t) 2 P ≤ eLpNorm (fun _ : Ω => ((n : ℝ) + 1)) 2 P :=
      eLpNorm_mono_ae_real (((hMart n).stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
        (hMn_bound.mono fun ω h => by
          rw [Real.norm_eq_abs]
          exact h t)
    have hc : eLpNorm (fun _ : Ω => ((n : ℝ) + 1)) 2 P = ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero P)]
      simp [Real.enorm_eq_ofReal (by positivity : 0 ≤ (n : ℝ) + 1)]
    rwa [hc] at h1
  have hMnL2 : IsL2BoundedContinuousMartingale 𝓕 P Mn := by
    refine ⟨hMart n, ?_, ?_, ?_⟩
    · filter_upwards [hM.continuous] with ω h
      exact continuous_stoppedProcess h (ρ n)
    · filter_upwards [hM0] with ω h
      simp only [Mn, stoppedProcess_zero_time, h]
    · refine lt_of_le_of_lt (iSup_le hMn_L2_bound) ENNReal.ofReal_lt_top
  obtain ⟨ξ, hξ_mem, hξ_ae, -, -, hξ_norm, hξ_max⟩ :=
    exists_terminal_of_isL2BoundedContinuousMartingale hMnL2
  refine ⟨ξ, hξ_mem, hξ_ae, ?_, hξ_max⟩
  have heLp_mono : Monotone fun t : ℝ≥0 => eLpNorm (Mn t) 2 P := by
    intro s t hst
    exact (eLpNorm_congr_ae ((hMart n).condExp_ae_eq hst)).symm.trans_le
      (eLpNorm_condExp_le_eLpNorm (m := 𝓕 s) (μ := P) (Mn t) (by norm_num))
  have hsup_nat : (⨆ t : ℝ≥0, eLpNorm (Mn t) 2 P) =
      ⨆ k : ℕ, eLpNorm (Mn (k : ℝ≥0)) 2 P := by
    apply le_antisymm
    · refine iSup_le fun t => ?_
      obtain ⟨k, hk⟩ := exists_nat_ge t
      exact (heLp_mono hk).trans (le_iSup (fun k : ℕ => eLpNorm (Mn (k : ℝ≥0)) 2 P) k)
    · exact iSup_le fun k => le_iSup (fun t : ℝ≥0 => eLpNorm (Mn t) 2 P) (k : ℝ≥0)
  have hQad : StronglyAdapted 𝓕 Q :=
    stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ
  have hQn_ad : StronglyAdapted 𝓕 Qn :=
    stronglyAdapted_stoppedProcess_of_rc h𝓕 hQad
      (hQ.continuous.mono fun ω h => h.isRightContinuous) (hρ.isStoppingTime n)
  have hQn_nn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Qn t ω := by
    filter_upwards [hQnn] with ω hω t
    exact hω _
  have hQn_mono : ∀ᵐ ω ∂P, Monotone fun t => Qn t ω := by
    filter_upwards [hQmono] with ω hω
    exact monotone_stoppedProcess (V := Q) (τ := ρ n) hω
  have hterm (k : ℕ) : (eLpNorm (Mn (k : ℝ≥0)) 2 P) ^ 2 =
      ∫⁻ ω, ENNReal.ofReal (Qn (k : ℝ≥0) ω) ∂P := by
    have hMsq_int : Integrable (fun ω => (Mn (k : ℝ≥0) ω) ^ 2) P := by
      refine Integrable.of_bound ?_ (((n : ℝ) + 1) ^ 2) ?_
      · exact (((hMart n).stronglyAdapted (k : ℝ≥0)).mono (𝓕.le _)).aestronglyMeasurable.pow 2
      · filter_upwards [hMn_bound] with ω hω
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hω (k : ℝ≥0)) 2
    have hQ_int : Integrable (fun ω => Qn (k : ℝ≥0) ω) P := by
      refine Integrable.of_bound ?_ ((n : ℝ) + 1) ?_
      · exact ((hQn_ad (k : ℝ≥0)).mono (𝓕.le _)).aestronglyMeasurable
      · filter_upwards [hQn_bound] with ω hω
        rw [Real.norm_eq_abs]
        exact hω (k : ℝ≥0)
    rw [eLpNorm_sq_eq_lintegral_ofReal (((hMart n).stronglyAdapted (k : ℝ≥0)).mono (𝓕.le _)).aestronglyMeasurable]
    exact lintegral_ofReal_sq_eq_ofReal hMsq_int hQ_int
      (hQn_nn.mono fun ω h => h (k : ℝ≥0)) (hMunic n (k : ℝ≥0))
  have h_iSup_int : (⨆ k : ℕ, ∫⁻ ω, ENNReal.ofReal (Qn (k : ℝ≥0) ω) ∂P) =
      ∫⁻ ω, terminalValue Qn ω ∂P := by
    have hf_meas (k : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (Qn (k : ℝ≥0) ω)) P :=
      (((hQn_ad (k : ℝ≥0)).mono (𝓕.le _)).aemeasurable).ennreal_ofReal
    have hf_mono : ∀ᵐ ω ∂P, Monotone fun k : ℕ => ENNReal.ofReal (Qn (k : ℝ≥0) ω) := by
      filter_upwards [hQn_mono] with ω hω k l hkl
      exact ENNReal.ofReal_le_ofReal (hω (Nat.cast_le.2 hkl))
    have hcongr : (fun ω => ⨆ k : ℕ, ENNReal.ofReal (Qn (k : ℝ≥0) ω)) =ᵐ[P] terminalValue Qn := by
      filter_upwards [hQn_mono] with ω hω
      exact (Kallenberg.Internal.Compensator.terminalValue_eq_iSup_natCast (fun _ => hω) ω).symm
    calc (⨆ k : ℕ, ∫⁻ ω, ENNReal.ofReal (Qn (k : ℝ≥0) ω) ∂P)
        = ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (Qn (k : ℝ≥0) ω) ∂P :=
          (lintegral_iSup' hf_meas hf_mono).symm
      _ = ∫⁻ ω, terminalValue Qn ω ∂P := lintegral_congr_ae hcongr
  calc (eLpNorm ξ 2 P) ^ 2
      = (⨆ t : ℝ≥0, eLpNorm (Mn t) 2 P) ^ 2 := by rw [hξ_norm]
    _ = (⨆ k : ℕ, eLpNorm (Mn (k : ℝ≥0)) 2 P) ^ 2 := by rw [hsup_nat]
    _ = ⨆ k : ℕ, (eLpNorm (Mn (k : ℝ≥0)) 2 P) ^ 2 :=
        iSup_sq_eq_iSup_sq
    _ = ⨆ k : ℕ, ∫⁻ ω, ENNReal.ofReal (Qn (k : ℝ≥0) ω) ∂P := by simp_rw [hterm]
    _ = ∫⁻ ω, terminalValue Qn ω ∂P := h_iSup_int

/-- Variant of [kallenberg2021], Theorem 18.5, combined with the energy identity: For a continuous
local martingale `M` almost surely starting at `0` and a version `Q` of `[M]`, `E M_t² ≤ E Q_t` for
every `t`, and `E (totalSup M)² ≤ 4 E (terminalValue Q)`. -/
theorem lintegral_sq_le_of_covariation (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hQ : IsCovariation 𝓕 P M M Q) :
    (∀ t : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (M t ω ^ 2) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (Q t ω) ∂P) ∧
      ∫⁻ ω, (totalSup M ω) ^ 2 ∂P ≤ 4 * ∫⁻ ω, terminalValue Q ω ∂P := by
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t => Q t ω :=
    (isCovariation_self_monotone h𝓕 hM).1 Q hQ
  have hQnn := ae_nonneg_of_isCovariation_self h𝓕 hM hQ
  have hQad : StronglyAdapted 𝓕 Q :=
    stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ
  obtain ⟨ρ, hρ, hMart, hMbound, hQbound⟩ :=
    exists_localizing_bounded_covariation h𝓕 hM hM0 hQ
  have hMunic : ∀ n t, ∫ ω, (stoppedProcess M (ρ n) t ω) ^ 2 ∂P =
      ∫ ω, stoppedProcess Q (ρ n) t ω ∂P :=
    localized_integral_sq_eq h𝓕 hM hM0 hQ hρ hMart hMbound hQbound
  have hfirst : ∀ t : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (M t ω ^ 2) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (Q t ω) ∂P := by
    intro t
    have hconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => stoppedProcess M (ρ n) t ω) atTop (𝓝 (M t ω)) := by
      filter_upwards [hρ.tendsto_top] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
      exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
    have hconv_sq : ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ => ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (M t ω ^ 2))) := by
      filter_upwards [hconv] with ω hω
      exact (ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)
    have hmeas_sq (n : ℕ) :
        AEMeasurable (fun ω => ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2)) P :=
      ((((hMart n).stronglyAdapted t).mono (𝓕.le t)).aemeasurable.pow_const 2).ennreal_ofReal
    have hfatou : ∫⁻ ω, ENNReal.ofReal (M t ω ^ 2) ∂P ≤
        liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2) ∂P) atTop := by
      calc ∫⁻ ω, ENNReal.ofReal (M t ω ^ 2) ∂P
          = ∫⁻ ω, liminf (fun n : ℕ => ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2)) atTop ∂P := by
            refine lintegral_congr_ae ?_
            filter_upwards [hconv_sq] with ω hω
            exact hω.liminf_eq.symm
        _ ≤ liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2) ∂P) atTop :=
            lintegral_liminf_le' hmeas_sq
    have hterm : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2) ∂P =
        ∫⁻ ω, ENNReal.ofReal (stoppedProcess Q (ρ n) t ω) ∂P := by
      intro n
      have hMsq_int : Integrable (fun ω => (stoppedProcess M (ρ n) t ω) ^ 2) P := by
        refine Integrable.of_bound ?_ (((n : ℝ) + 1) ^ 2) ?_
        · exact (((hMart n).stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable.pow 2
        · filter_upwards [hMbound] with ω hω
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hω n t) 2
      have hQ_int : Integrable (fun ω => stoppedProcess Q (ρ n) t ω) P := by
        have hQn_ad := stronglyAdapted_stoppedProcess_of_rc h𝓕 hQad
          (hQ.continuous.mono fun ω h => h.isRightContinuous) (hρ.isStoppingTime n)
        refine Integrable.of_bound ?_ ((n : ℝ) + 1) ?_
        · exact ((hQn_ad t).mono (𝓕.le t)).aestronglyMeasurable
        · filter_upwards [hQbound] with ω hω
          rw [Real.norm_eq_abs]
          exact hω n t
      have hQnn_stop : 0 ≤ᵐ[P] fun ω => stoppedProcess Q (ρ n) t ω :=
        hQnn.mono fun ω h => h _
      exact lintegral_ofReal_sq_eq_ofReal hMsq_int hQ_int hQnn_stop (hMunic n t)
    have hQle : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (stoppedProcess Q (ρ n) t ω) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal (Q t ω) ∂P := by
      intro n
      refine lintegral_mono_ae ?_
      filter_upwards [hQmono] with ω hmono
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : (min (t : WithTop ℝ≥0) (ρ n ω)).untopA ≤ t := by
        rw [← WithTop.coe_le_coe, coe_untopA_min]
        exact min_le_left _ _
      exact hmono hle
    calc ∫⁻ ω, ENNReal.ofReal (M t ω ^ 2) ∂P
        ≤ liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2) ∂P) atTop := hfatou
      _ = liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (stoppedProcess Q (ρ n) t ω) ∂P) atTop := by
          simp_rw [hterm]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Q t ω) ∂P :=
          liminf_le_of_frequently_le' (Frequently.of_forall hQle)
  have hbound_n : ∀ n : ℕ, ∫⁻ ω, (totalSup (stoppedProcess M (ρ n)) ω) ^ 2 ∂P ≤
      4 * ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ∂P := by
    intro n
    obtain ⟨ξ, -, -, hξ_sq, hξ_max⟩ :=
      localized_terminalValue_eq h𝓕 hM hM0 hQ hρ hMart hMbound hQbound hQnn hQmono hMunic n
    have htot_meas : AEMeasurable (totalSup (stoppedProcess M (ρ n))) P :=
      aemeasurable_totalSup (stoppedProcess M (ρ n))
        (fun t => (((hMart n).stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
        (hM.continuous.mono fun ω h => (continuous_stoppedProcess h (ρ n)).isRightContinuous)
    calc ∫⁻ ω, (totalSup (stoppedProcess M (ρ n)) ω) ^ 2 ∂P
        = (eLpNorm (totalSup (stoppedProcess M (ρ n))) 2 P) ^ 2 :=
          (eLpNorm_ennreal_sq_eq_lintegral htot_meas.aestronglyMeasurable).symm
      _ ≤ (2 * eLpNorm ξ 2 P) ^ 2 := pow_le_pow_left₀ zero_le hξ_max 2
      _ = 4 * (eLpNorm ξ 2 P) ^ 2 := by rw [mul_pow]; norm_num
      _ = 4 * ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ∂P := by rw [hξ_sq]
  have hMtot_iSup : (⨆ n : ℕ, ∫⁻ ω, (totalSup (stoppedProcess M (ρ n)) ω) ^ 2 ∂P) =
      ∫⁻ ω, (totalSup M ω) ^ 2 ∂P := by
    have hf_meas (n : ℕ) : AEMeasurable (fun ω => (totalSup (stoppedProcess M (ρ n)) ω) ^ 2) P :=
      (aemeasurable_totalSup (stoppedProcess M (ρ n))
        (fun t => (((hMart n).stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
        (hM.continuous.mono fun ω h => (continuous_stoppedProcess h (ρ n)).isRightContinuous)).pow_const 2
    have hf_mono : ∀ᵐ ω ∂P, Monotone fun n : ℕ =>
        (totalSup (stoppedProcess M (ρ n)) ω) ^ 2 := by
      filter_upwards [hρ.mono] with ω hω n m hnm
      exact pow_le_pow_left₀ zero_le (monotone_totalSup_stoppedProcess (M := M) (ρ := ρ) (ω := ω) hω hnm) 2
    have hcongr : (fun ω => ⨆ n : ℕ, (totalSup (stoppedProcess M (ρ n)) ω) ^ 2) =ᵐ[P]
        fun ω => (totalSup M ω) ^ 2 := by
      filter_upwards [hρ.mono, hρ.tendsto_top] with ω hρm hρt
      have hle : ∀ n : ℕ, totalSup (stoppedProcess M (ρ n)) ω ≤ totalSup M ω := by
        intro n
        refine iSup_le fun t => ?_
        exact le_iSup (fun s : ℝ≥0 => ‖M s ω‖ₑ) ((min (t : WithTop ℝ≥0) (ρ n ω)).untopA)
      have hge : totalSup M ω ≤ ⨆ n : ℕ, totalSup (stoppedProcess M (ρ n)) ω := by
        refine iSup_le fun t => ?_
        obtain ⟨N, hN⟩ := (hρt.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
        have hval : stoppedProcess M (ρ N) t ω = M t ω := stoppedProcess_eq_of_le (le_of_lt hN)
        calc ‖M t ω‖ₑ = ‖stoppedProcess M (ρ N) t ω‖ₑ := by rw [hval]
          _ ≤ totalSup (stoppedProcess M (ρ N)) ω :=
              le_iSup (fun s => ‖stoppedProcess M (ρ N) s ω‖ₑ) t
          _ ≤ ⨆ n : ℕ, totalSup (stoppedProcess M (ρ n)) ω :=
              le_iSup (fun n => totalSup (stoppedProcess M (ρ n)) ω) N
      have hsup_eq : (⨆ n : ℕ, totalSup (stoppedProcess M (ρ n)) ω) = totalSup M ω :=
        le_antisymm (iSup_le hle) hge
      rw [← hsup_eq]
      exact (iSup_sq_eq_iSup_sq).symm
    calc (⨆ n : ℕ, ∫⁻ ω, (totalSup (stoppedProcess M (ρ n)) ω) ^ 2 ∂P)
        = ∫⁻ ω, ⨆ n : ℕ, (totalSup (stoppedProcess M (ρ n)) ω) ^ 2 ∂P :=
          (lintegral_iSup' hf_meas hf_mono).symm
      _ = ∫⁻ ω, (totalSup M ω) ^ 2 ∂P := lintegral_congr_ae hcongr
  have hQterm_iSup : (⨆ n : ℕ, ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ∂P) =
      ∫⁻ ω, terminalValue Q ω ∂P := by
    have hQn_ad (n : ℕ) : StronglyAdapted 𝓕 (stoppedProcess Q (ρ n)) :=
      stronglyAdapted_stoppedProcess_of_rc h𝓕 hQad
        (hQ.continuous.mono fun ω h => h.isRightContinuous) (hρ.isStoppingTime n)
    have hf_meas (n : ℕ) : AEMeasurable (terminalValue (stoppedProcess Q (ρ n))) P := by
      have hEq : (fun ω => ⨆ k : ℕ, ENNReal.ofReal (stoppedProcess Q (ρ n) (k : ℝ≥0) ω)) =ᵐ[P]
          terminalValue (stoppedProcess Q (ρ n)) := by
        filter_upwards [hQmono] with ω hω
        exact (Kallenberg.Internal.Compensator.terminalValue_eq_iSup_natCast
          (fun _ => monotone_stoppedProcess (V := Q) (τ := ρ n) hω) ω).symm
      exact (aemeasurable_congr hEq).1 ((Measurable.iSup fun k : ℕ =>
        ENNReal.measurable_ofReal.comp ((hQn_ad n (k : ℝ≥0)).mono (𝓕.le _)).measurable).aemeasurable (μ := P))
    have hf_mono : ∀ᵐ ω ∂P, Monotone fun n : ℕ => terminalValue (stoppedProcess Q (ρ n)) ω := by
      filter_upwards [hρ.mono] with ω hω
      exact monotone_terminalValue_stoppedProcess (Q := Q) (ρ := ρ) (ω := ω) hω
    have hcongr : (fun ω => ⨆ n : ℕ, terminalValue (stoppedProcess Q (ρ n)) ω) =ᵐ[P] terminalValue Q := by
      filter_upwards [hQmono, hρ.mono, hρ.tendsto_top] with ω hQω hρm hρt
      apply le_antisymm
      · refine iSup_le fun n => ?_
        refine iSup_le fun t => ?_
        have hle : (min (t : WithTop ℝ≥0) (ρ n ω)).untopA ≤ t := by
          rw [← WithTop.coe_le_coe, coe_untopA_min]
          exact min_le_left _ _
        calc ENNReal.ofReal (stoppedProcess Q (ρ n) t ω)
            = ENNReal.ofReal (Q ((min (t : WithTop ℝ≥0) (ρ n ω)).untopA) ω) := rfl
          _ ≤ ENNReal.ofReal (Q t ω) := ENNReal.ofReal_le_ofReal (hQω hle)
          _ ≤ terminalValue Q ω := le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (Q s ω)) t
      · refine iSup_le fun t => ?_
        obtain ⟨N, hN⟩ := (hρt.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
        have hval : stoppedProcess Q (ρ N) t ω = Q t ω := stoppedProcess_eq_of_le (le_of_lt hN)
        calc ENNReal.ofReal (Q t ω) = ENNReal.ofReal (stoppedProcess Q (ρ N) t ω) := by rw [hval]
          _ ≤ terminalValue (stoppedProcess Q (ρ N)) ω :=
              le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (stoppedProcess Q (ρ N) s ω)) t
          _ ≤ ⨆ n : ℕ, terminalValue (stoppedProcess Q (ρ n)) ω :=
              le_iSup (fun n => terminalValue (stoppedProcess Q (ρ n)) ω) N
    calc (⨆ n : ℕ, ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ∂P)
        = ∫⁻ ω, ⨆ n : ℕ, terminalValue (stoppedProcess Q (ρ n)) ω ∂P :=
          (lintegral_iSup' hf_meas hf_mono).symm
      _ = ∫⁻ ω, terminalValue Q ω ∂P := lintegral_congr_ae hcongr
  refine ⟨hfirst, ?_⟩
  calc ∫⁻ ω, (totalSup M ω) ^ 2 ∂P
      = (⨆ n : ℕ, ∫⁻ ω, (totalSup (stoppedProcess M (ρ n)) ω) ^ 2 ∂P) := hMtot_iSup.symm
    _ ≤ ⨆ n : ℕ, 4 * ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ∂P :=
        iSup_le fun n => (hbound_n n).trans (le_iSup (fun n =>
          4 * ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ∂P) n)
    _ = 4 * ⨆ n : ℕ, ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ∂P :=
        (ENNReal.mul_iSup 4 (fun n => ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ∂P)).symm
    _ = 4 * ∫⁻ ω, terminalValue Q ω ∂P := by rw [hQterm_iSup]

/-- If a continuous local martingale `M` starts at `0` and has a quadratic variation `Q` with
integrable terminal value, then `M` belongs to `𝓜²`. -/
theorem isL2BoundedContinuousMartingale_of_lintegral_covariation (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hQ : IsCovariation 𝓕 P M M Q)
    (hint : ∫⁻ ω, terminalValue Q ω ∂P < ∞) :
    IsL2BoundedContinuousMartingale 𝓕 P M := by
  have htot_sq_fin : ∫⁻ ω, (totalSup M ω) ^ 2 ∂P < ⊤ :=
    lt_of_le_of_lt (lintegral_sq_le_of_covariation h𝓕 hM hM0 hQ).2
      (ENNReal.mul_lt_top (by simp) hint)
  have hMtot_meas : AEMeasurable (totalSup M) P :=
    aemeasurable_totalSup M
      (fun t => ((hM.stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
      (hM.continuous.mono fun ω h => h.isRightContinuous)
  have hMtot_eLp_fin : eLpNorm (totalSup M) 2 P < ⊤ :=
    eLpNorm_lt_top_of_lintegral_sq_lt_top hMtot_meas.aestronglyMeasurable (ne_of_lt htot_sq_fin)
  have hMt_le (t : ℝ≥0) : eLpNorm (M t) 2 P ≤ eLpNorm (totalSup M) 2 P := by
    refine eLpNorm_mono_enorm (((hM.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable) fun ω => ?_
    have h : ‖M t ω‖ₑ ≤ totalSup M ω :=
      show ‖M t ω‖ₑ ≤ ⨆ s : ℝ≥0, ‖M s ω‖ₑ from le_iSup (fun s : ℝ≥0 => ‖M s ω‖ₑ) t
    simpa only [enorm_eq_self] using h
  have hMt_eLp_fin (t : ℝ≥0) : eLpNorm (M t) 2 P < ⊤ :=
    lt_of_le_of_lt (hMt_le t) hMtot_eLp_fin
  have hMt_int (t : ℝ≥0) : Integrable (M t) P :=
    (show MemLp (M t) 2 P from hMt_eLp_fin t).integrable (by norm_num)
  have htot_lint_fin : ∫⁻ ω, totalSup M ω ∂P < ⊤ := by
    have h1 : eLpNorm (totalSup M) 1 P ≤ eLpNorm (totalSup M) 2 P :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h2 : eLpNorm (totalSup M) 1 P = ∫⁻ ω, totalSup M ω ∂P := by
      rw [eLpNorm_one_eq_lintegral_enorm hMtot_meas.aestronglyMeasurable]
      simp_rw [enorm_eq_self]
    rw [h2] at h1
    exact lt_of_le_of_lt h1 hMtot_eLp_fin
  have hbound_int : Integrable (fun ω => (totalSup M ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hMtot_meas htot_lint_fin.ne
  obtain ⟨τ, hτ, hm⟩ := hM.toIsLocalMartingale.exists_localizing
  have hMτ_mart (n : ℕ) : Martingale (stoppedProcess M (τ n)) 𝓕 P := by
    refine Martingale.congr_ae h𝓕 (hm n) fun t => ?_
    filter_upwards [hM0] with ω hω
    simp only [hω, sub_zero]
  have hconv (t : ℝ≥0) :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => stoppedProcess M (τ n) t ω) atTop (𝓝 (M t ω)) := by
    filter_upwards [hτ.tendsto_top] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
    exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
  have htot_lt_ae : ∀ᵐ ω ∂P, totalSup M ω < ⊤ :=
    ae_lt_top' hMtot_meas htot_lint_fin.ne
  have hbound_stopped : ∀ᵐ ω ∂P, ∀ n t,
      |stoppedProcess M (τ n) t ω| ≤ (totalSup M ω).toReal := by
    filter_upwards [htot_lt_ae] with ω hω n t
    have hle : ‖stoppedProcess M (τ n) t ω‖ₑ ≤ totalSup M ω := by
      have h : ‖M ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω‖ₑ ≤ totalSup M ω :=
        show ‖M ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω‖ₑ ≤ ⨆ s : ℝ≥0, ‖M s ω‖ₑ from
          le_iSup (fun s : ℝ≥0 => ‖M s ω‖ₑ) ((min (t : WithTop ℝ≥0) (τ n ω)).untopA)
      simpa only [stoppedProcess] using h
    have hle' := (ENNReal.toReal_le_toReal (enorm_ne_top) hω.ne).2 hle
    simpa [toReal_enorm, Real.norm_eq_abs] using hle'
  have hmart : Martingale M 𝓕 P := by
    refine ⟨hM.stronglyAdapted, fun s t hst => ?_⟩
    have hfg (n : ℕ) :
        P[stoppedProcess M (τ n) t | 𝓕 s] =ᵐ[P] P[stoppedProcess M (τ n) s | 𝓕 s] := by
      refine ((hMτ_mart n).condExp_ae_eq hst).trans ?_
      exact EventuallyEq.of_eq (l := ae P)
        (condExp_of_stronglyMeasurable (𝓕.le s) ((hMτ_mart n).stronglyAdapted s)
          ((hMτ_mart n).integrable s)).symm
    have key : P[M t | 𝓕 s] =ᵐ[P] P[M s | 𝓕 s] :=
      tendsto_condExp_unique (fun n ω => stoppedProcess M (τ n) t ω)
        (fun n ω => stoppedProcess M (τ n) s ω) (M t) (M s)
        (fun n => (hMτ_mart n).integrable t) (fun n => (hMτ_mart n).integrable s)
        (hconv t) (hconv s) (fun ω => (totalSup M ω).toReal) hbound_int
        (fun ω => (totalSup M ω).toReal) hbound_int
        (fun n => hbound_stopped.mono fun ω h => by rw [Real.norm_eq_abs]; exact h n t)
        (fun n => hbound_stopped.mono fun ω h => by rw [Real.norm_eq_abs]; exact h n s)
        hfg
    filter_upwards [key, EventuallyEq.of_eq (l := ae P)
      (condExp_of_stronglyMeasurable (𝓕.le s) (hM.stronglyAdapted s) (hMt_int s))]
      with ω h1 h2
    rwa [h2] at h1
  exact ⟨hmart, hM.continuous, hM0, lt_of_le_of_lt (iSup_le hMt_le) hMtot_eLp_fin⟩

omit [𝓕.IsRightContinuous] in
/-- Lower Lebesgue integral form of the localized second-moment identity. -/
private lemma localized_lintegral_sq_eq (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hQ : IsCovariation 𝓕 P M M Q) (hQad : StronglyAdapted 𝓕 Q)
    {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : IsLocalizingSequence 𝓕 ρ P)
    (hMart : ∀ n, Martingale (stoppedProcess M (ρ n)) 𝓕 P)
    (hMbound : ∀ᵐ ω ∂P, ∀ n t, |stoppedProcess M (ρ n) t ω| ≤ (n : ℝ) + 1)
    (hQbound : ∀ᵐ ω ∂P, ∀ n t, |stoppedProcess Q (ρ n) t ω| ≤ (n : ℝ) + 1)
    (hQnn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Q t ω)
    (hMunic : ∀ n t, ∫ ω, (stoppedProcess M (ρ n) t ω) ^ 2 ∂P =
      ∫ ω, stoppedProcess Q (ρ n) t ω ∂P) (n : ℕ) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal (stoppedProcess Q (ρ n) t ω) ∂P := by
  have hMsq_int : Integrable (fun ω => (stoppedProcess M (ρ n) t ω) ^ 2) P := by
    refine Integrable.of_bound ?_ (((n : ℝ) + 1) ^ 2) ?_
    · exact (((hMart n).stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable.pow 2
    · filter_upwards [hMbound] with ω hω
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hω n t) 2
  have hQ_int : Integrable (fun ω => stoppedProcess Q (ρ n) t ω) P := by
    have hQn_ad := stronglyAdapted_stoppedProcess_of_rc h𝓕 hQad
      (hQ.continuous.mono fun ω h => h.isRightContinuous) (hρ.isStoppingTime n)
    refine Integrable.of_bound ?_ ((n : ℝ) + 1) ?_
    · exact ((hQn_ad t).mono (𝓕.le t)).aestronglyMeasurable
    · filter_upwards [hQbound] with ω hω
      rw [Real.norm_eq_abs]
      exact hω n t
  have hQnn_stop : 0 ≤ᵐ[P] fun ω => stoppedProcess Q (ρ n) t ω :=
    hQnn.mono fun ω h => h _
  exact lintegral_ofReal_sq_eq_ofReal hMsq_int hQ_int hQnn_stop (hMunic n t)

/-- If `M` is in `𝓜²` with terminal variable `ξ` and `Q` is a version of `[M]`, then
`E (terminalValue Q) = E ξ²`. -/
theorem lintegral_terminalValue_eq (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (hM : IsL2BoundedContinuousMartingale 𝓕 P M) (hQ : IsCovariation 𝓕 P M M Q)
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t => M t ω) atTop (𝓝 (ξ ω))) :
    ∫⁻ ω, terminalValue Q ω ∂P = ∫⁻ ω, ENNReal.ofReal (ξ ω ^ 2) ∂P := by
  have hMloc : IsLocalMartingale 𝓕 P M := by
    refine ⟨hM.martingale.stronglyAdapted, fun _ _ => ⊤, isLocalizingSequence_const_top 𝓕 P, fun n => ?_⟩
    have hconst : Martingale (fun _ : ℝ≥0 => M 0) 𝓕 P :=
      martingale_const_fun 𝓕 P (hM.martingale.stronglyAdapted 0) (hM.martingale.integrable 0)
    have h1 : Martingale (fun t ω => M t ω - M 0 ω) 𝓕 P := hM.martingale.sub hconst
    simpa only [stoppedProcess_const_top] using h1
  have hMc : IsContinuousLocalMartingale 𝓕 P M := ⟨hMloc, hM.continuous⟩
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t => Q t ω :=
    (isCovariation_self_monotone h𝓕 hMc).1 Q hQ
  have hQnn := ae_nonneg_of_isCovariation_self h𝓕 hMc hQ
  have hQad : StronglyAdapted 𝓕 Q :=
    stronglyAdapted_of_isCovariation hM.martingale.stronglyAdapted hM.martingale.stronglyAdapted hQ
  obtain ⟨ρ, hρ, hMart, hMbound, hQbound⟩ :=
    exists_localizing_bounded_covariation h𝓕 hMc hM.zero hQ
  have hMunic : ∀ n t, ∫ ω, (stoppedProcess M (ρ n) t ω) ^ 2 ∂P =
      ∫ ω, stoppedProcess Q (ρ n) t ω ∂P :=
    localized_integral_sq_eq h𝓕 hMc hM.zero hQ hρ hMart hMbound hQbound
  have hterm : ∀ n t, ∫⁻ ω, ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal (stoppedProcess Q (ρ n) t ω) ∂P :=
    fun n t => localized_lintegral_sq_eq h𝓕 hQ hQad hρ hMart hMbound hQbound hQnn hMunic n t
  obtain ⟨η, hη_mem, hη_ae, -, -, hη_norm, hη_max⟩ :=
    exists_terminal_of_isL2BoundedContinuousMartingale hM
  have hη_eLp_fin : eLpNorm η 2 P < ⊤ := hη_mem
  have hMtot_eLp_fin : eLpNorm (totalSup M) 2 P < ⊤ :=
    lt_of_le_of_lt hη_max (ENNReal.mul_lt_top (by simp) hη_eLp_fin)
  have hMtot_meas : AEMeasurable (totalSup M) P :=
    aemeasurable_totalSup M
      (fun t => ((hM.martingale.stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
      (hM.continuous.mono fun ω h => h.isRightContinuous)
  have hMtot_sq_fin : ∫⁻ ω, (totalSup M ω) ^ 2 ∂P ≠ ⊤ := by
    rw [← eLpNorm_ennreal_sq_eq_lintegral hMtot_meas.aestronglyMeasurable]
    exact (ENNReal.pow_lt_top hMtot_eLp_fin (n := 2)).ne
  have h_t (t : ℝ≥0) : ∫⁻ ω, ENNReal.ofReal (Q t ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (M t ω ^ 2) ∂P := by
    have hQmeas (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (stoppedProcess Q (ρ n) t ω)) P := by
      have hQn_ad := stronglyAdapted_stoppedProcess_of_rc h𝓕 hQad
        (hQ.continuous.mono fun ω h => h.isRightContinuous) (hρ.isStoppingTime n)
      exact (((hQn_ad t).mono (𝓕.le t)).aemeasurable).ennreal_ofReal
    have hQmono_stop : ∀ᵐ ω ∂P, Monotone fun n : ℕ => ENNReal.ofReal (stoppedProcess Q (ρ n) t ω) := by
      filter_upwards [hQmono, hρ.mono] with ω hQω hρm m n hmn
      refine ENNReal.ofReal_le_ofReal (hQω ?_)
      rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min]
      exact min_le_min le_rfl (hρm hmn)
    have hQconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ENNReal.ofReal (stoppedProcess Q (ρ n) t ω))
        atTop (𝓝 (ENNReal.ofReal (Q t ω))) := by
      filter_upwards [hρ.tendsto_top] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
      have hval : stoppedProcess Q (ρ n) t ω = Q t ω := stoppedProcess_eq_of_le (le_of_lt hn)
      exact congrArg ENNReal.ofReal hval.symm
    have hQlim : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (stoppedProcess Q (ρ n) t ω) ∂P)
        atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (Q t ω) ∂P)) :=
      lintegral_tendsto_of_tendsto_of_monotone hQmeas hQmono_stop hQconv
    have hMmeas (n : ℕ) :
        AEMeasurable (fun ω => ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2)) P :=
      ((((hMart n).stronglyAdapted t).mono (𝓕.le t)).aemeasurable.pow_const 2).ennreal_ofReal
    have hMbound_total (n : ℕ) : ∀ᵐ ω ∂P,
        ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2) ≤ (totalSup M ω) ^ 2 := by
      filter_upwards [] with ω
      rw [ofReal_sq_eq_enorm_sq]
      have hle : ‖stoppedProcess M (ρ n) t ω‖ₑ ≤ totalSup M ω := by
        have h : ‖M ((min (t : WithTop ℝ≥0) (ρ n ω)).untopA) ω‖ₑ ≤ totalSup M ω :=
          show ‖M ((min (t : WithTop ℝ≥0) (ρ n ω)).untopA) ω‖ₑ ≤ ⨆ s : ℝ≥0, ‖M s ω‖ₑ from
            le_iSup (fun s : ℝ≥0 => ‖M s ω‖ₑ) ((min (t : WithTop ℝ≥0) (ρ n ω)).untopA)
        simpa only [stoppedProcess] using h
      exact pow_le_pow_left₀ zero_le hle 2
    have hMconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2))
        atTop (𝓝 (ENNReal.ofReal (M t ω ^ 2))) := by
      filter_upwards [hρ.tendsto_top] with ω hω
      have hc : Tendsto (fun n : ℕ => stoppedProcess M (ρ n) t ω) atTop (𝓝 (M t ω)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
        exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
      exact (ENNReal.continuous_ofReal.tendsto _).comp (hc.pow 2)
    have hMlim : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2) ∂P)
        atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (M t ω ^ 2) ∂P)) :=
      tendsto_lintegral_of_dominated_convergence' (fun ω => (totalSup M ω) ^ 2)
        hMmeas hMbound_total hMtot_sq_fin hMconv
    have hseq : (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2) ∂P) =
        fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (stoppedProcess Q (ρ n) t ω) ∂P := by
      funext n
      exact hterm n t
    have hQlim' : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2) ∂P)
        atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (Q t ω) ∂P)) := by
      simpa only [hseq] using hQlim
    exact tendsto_nhds_unique hQlim' hMlim
  have hQnat_meas (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (Q (n : ℝ≥0) ω)) P :=
    (((hQad (n : ℝ≥0)).mono (𝓕.le _)).aemeasurable).ennreal_ofReal
  have hQnat_mono : ∀ᵐ ω ∂P, Monotone fun n : ℕ => ENNReal.ofReal (Q (n : ℝ≥0) ω) := by
    filter_upwards [hQmono] with ω hω k l hkl
    exact ENNReal.ofReal_le_ofReal (hω (Nat.cast_le.2 hkl))
  have hQnat_conv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ENNReal.ofReal (Q (n : ℝ≥0) ω)) atTop
      (𝓝 (terminalValue Q ω)) := by
    filter_upwards [hQmono] with ω hω
    have hEq : terminalValue Q ω = ⨆ n : ℕ, ENNReal.ofReal (Q (n : ℝ≥0) ω) :=
      Kallenberg.Internal.Compensator.terminalValue_eq_iSup_natCast (fun _ => hω) ω
    rw [hEq]
    exact tendsto_atTop_iSup fun k l hkl => ENNReal.ofReal_le_ofReal (hω (Nat.cast_le.2 hkl))
  have hQlim_nat : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (Q (n : ℝ≥0) ω) ∂P)
      atTop (𝓝 (∫⁻ ω, terminalValue Q ω ∂P)) :=
    lintegral_tendsto_of_tendsto_of_monotone hQnat_meas hQnat_mono hQnat_conv
  have hMnat_meas (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (M (n : ℝ≥0) ω ^ 2)) P :=
    ((((hM.martingale.stronglyAdapted (n : ℝ≥0)).mono (𝓕.le _)).aemeasurable.pow_const 2).ennreal_ofReal)
  have hMnat_bound (n : ℕ) : ∀ᵐ ω ∂P,
      ENNReal.ofReal (M (n : ℝ≥0) ω ^ 2) ≤ (totalSup M ω) ^ 2 := by
    filter_upwards [] with ω
    rw [ofReal_sq_eq_enorm_sq]
    have hle : ‖M (n : ℝ≥0) ω‖ₑ ≤ totalSup M ω :=
      show ‖M (n : ℝ≥0) ω‖ₑ ≤ ⨆ s : ℝ≥0, ‖M s ω‖ₑ from
        le_iSup (fun s : ℝ≥0 => ‖M s ω‖ₑ) (n : ℝ≥0)
    exact pow_le_pow_left₀ zero_le hle 2
  have hMnat_conv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ENNReal.ofReal (M (n : ℝ≥0) ω ^ 2))
      atTop (𝓝 (ENNReal.ofReal (ξ ω ^ 2))) := by
    filter_upwards [hξ] with ω hω
    have h1 : Tendsto (fun n : ℕ => M (n : ℝ≥0) ω) atTop (𝓝 (ξ ω)) :=
      hω.comp tendsto_natCast_atTop_atTop
    exact (ENNReal.continuous_ofReal.tendsto _).comp (h1.pow 2)
  have hMlim_nat : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (M (n : ℝ≥0) ω ^ 2) ∂P)
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (ξ ω ^ 2) ∂P)) :=
    tendsto_lintegral_of_dominated_convergence' (fun ω => (totalSup M ω) ^ 2)
      hMnat_meas hMnat_bound hMtot_sq_fin hMnat_conv
  have hseq_nat : (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (Q (n : ℝ≥0) ω) ∂P) =
      fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (M (n : ℝ≥0) ω ^ 2) ∂P := by
    funext n
    exact h_t (n : ℝ≥0)
  have hQlim_nat' : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (M (n : ℝ≥0) ω ^ 2) ∂P)
      atTop (𝓝 (∫⁻ ω, terminalValue Q ω ∂P)) := by
    simpa only [hseq_nat] using hQlim_nat
  exact tendsto_nhds_unique hQlim_nat' hMlim_nat

end EnergyIdentity

end Kallenberg.Internal.StochasticCalculus
