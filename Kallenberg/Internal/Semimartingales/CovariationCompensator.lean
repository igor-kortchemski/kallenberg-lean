/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.OptionalCovariationCauchySchwarz
public import Kallenberg.Internal.Semimartingales.LocalMartingaleIntegralClosure
public import Kallenberg.Internal.Semimartingales.CovariationMartingale
public import Kallenberg.Internal.Semimartingales.LocalMartingales
public import Kallenberg.Internal.Semimartingales.LocallyIntegrableVariation
public import Kallenberg.Internal.Semimartingales.PathVariation
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities

/-! # ⟨M, N⟩ is the compensator of [M, N]

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.OptionalCovariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### Basic helpers -/

/-- For nonnegative reals `x` and `y`, `(ofReal x * ofReal y) ^ (1/2) ≤ ofReal x + ofReal y`. -/
private lemma ofReal_mul_rpow_half_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (ENNReal.ofReal x * ENNReal.ofReal y) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal x + ENNReal.ofReal y := by
  rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_add hx hy,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hx hy) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hxy : x * y ≤ (x + y) ^ 2 := by nlinarith [mul_nonneg hx hy, sq_nonneg x, sq_nonneg y]
  calc
    (x * y) ^ (1 / 2 : ℝ) = Real.sqrt (x * y) := by rw [Real.sqrt_eq_rpow]
    _ ≤ Real.sqrt ((x + y) ^ 2) := Real.sqrt_le_sqrt hxy
    _ = x + y := Real.sqrt_sq (add_nonneg hx hy)

/-- The total variation of a monotone path stopped at a time, at `univ`, is the supremum of its
stopped values. -/
private lemma eVariationOn_stoppedPath_univ {f : ℝ≥0 → ℝ} {c : WithTop ℝ≥0}
    (hf : Monotone f) (h0 : f 0 = 0) :
    eVariationOn (fun s : ℝ≥0 => f ((min (s : WithTop ℝ≥0) c).untopA)) Set.univ =
      ⨆ s : ℝ≥0, ENNReal.ofReal (f ((min (s : WithTop ℝ≥0) c).untopA)) := by
  have hmono : Monotone fun s : ℝ≥0 => f ((min (s : WithTop ℝ≥0) c).untopA) := by
    intro a b hab
    refine hf ?_
    rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min]
    exact min_le_min_right _ (WithTop.coe_le_coe.2 hab)
  have hIcc (t : ℝ≥0) :
      eVariationOn (fun s : ℝ≥0 => f ((min (s : WithTop ℝ≥0) c).untopA)) (Set.Icc 0 t) =
        ENNReal.ofReal (f ((min (t : WithTop ℝ≥0) c).untopA)) := by
    have hg0 : f ((min ((0 : ℝ≥0) : WithTop ℝ≥0) c).untopA) = 0 := by simp [h0]
    have h := hmono.monotoneOn (Set.univ : Set ℝ≥0) |>.eVariationOn_eq
      (show (0 : ℝ≥0) ∈ Set.univ from trivial) (show t ∈ Set.univ from trivial)
    rw [Set.univ_inter, hg0, sub_zero] at h
    exact h
  rw [eVariationOn_univ_eq_iSup_Icc]
  apply le_antisymm
  · refine iSup_le fun t => ?_
    rw [hIcc t]
    exact le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (f ((min (s : WithTop ℝ≥0) c).untopA))) t
  · refine iSup_le fun t => ?_
    rw [← hIcc t]
    exact le_iSup (fun s : ℝ≥0 => eVariationOn
      (fun r : ℝ≥0 => f ((min (r : WithTop ℝ≥0) c).untopA)) (Set.Icc 0 s)) t

/-- Pointwise bound on the total variation of a stopped optional covariation by the stopped self
covariations. -/
private lemma eVariationOn_stoppedProcess_le_add {C Q R : ℝ≥0 → ℝ}
    {σM σN : WithTop ℝ≥0} (hQmono : Monotone Q) (hQ0 : Q 0 = 0)
    (hRmono : Monotone R) (hR0 : R 0 = 0)
    (hbound : ∀ t : ℝ≥0, eVariationOn C (Set.Icc 0 t) ≤
      (ENNReal.ofReal (Q t) * ENNReal.ofReal (R t)) ^ (1 / 2 : ℝ)) :
    eVariationOn (fun s : ℝ≥0 => C ((min (s : WithTop ℝ≥0) (min σM σN)).untopA)) Set.univ ≤
      eVariationOn (fun s : ℝ≥0 => Q ((min (s : WithTop ℝ≥0) σM).untopA)) Set.univ +
      eVariationOn (fun s : ℝ≥0 => R ((min (s : WithTop ℝ≥0) σN).untopA)) Set.univ := by
  rw [eVariationOn_univ_eq_iSup_Icc]
  refine iSup_le fun t => ?_
  have hφ0 : (min ((0 : ℝ≥0) : WithTop ℝ≥0) (min σM σN)).untopA = 0 := by simp
  have hφmono : Monotone (fun s : ℝ≥0 => (min (s : WithTop ℝ≥0) (min σM σN)).untopA) := by
    intro a b hab
    rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min]
    exact min_le_min_right _ (WithTop.coe_le_coe.2 hab)
  have hcomp :
      eVariationOn (fun s : ℝ≥0 => C ((min (s : WithTop ℝ≥0) (min σM σN)).untopA))
        (Set.Icc 0 t) ≤
        eVariationOn C (Set.Icc 0 ((min (t : WithTop ℝ≥0) (min σM σN)).untopA)) := by
    have hmaps : Set.MapsTo
        (fun s : ℝ≥0 => (min (s : WithTop ℝ≥0) (min σM σN)).untopA) (Set.Icc 0 t)
        (Set.Icc 0 ((min (t : WithTop ℝ≥0) (min σM σN)).untopA)) := by
      intro s hs
      exact ⟨hφ0 ▸ hφmono hs.1, hφmono hs.2⟩
    have h := eVariationOn.comp_le_of_monotoneOn C
      (fun s : ℝ≥0 => (min (s : WithTop ℝ≥0) (min σM σN)).untopA)
      (hφmono.monotoneOn _) hmaps
    simpa only [Function.comp_def] using h
  have hφ_le_M : (min (t : WithTop ℝ≥0) (min σM σN)).untopA ≤
      (min (t : WithTop ℝ≥0) σM).untopA := by
    rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min]
    exact min_le_min_left (t : WithTop ℝ≥0) (min_le_left σM σN)
  have hφ_le_N : (min (t : WithTop ℝ≥0) (min σM σN)).untopA ≤
      (min (t : WithTop ℝ≥0) σN).untopA := by
    rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min]
    exact min_le_min_left (t : WithTop ℝ≥0) (min_le_right σM σN)
  have hQnonneg : ∀ s, 0 ≤ Q s := fun s => by
    rw [← hQ0]
    exact hQmono (zero_le : (0 : ℝ≥0) ≤ s)
  have hRnonneg : ∀ s, 0 ≤ R s := fun s => by
    rw [← hR0]
    exact hRmono (zero_le : (0 : ℝ≥0) ≤ s)
  have hQle : Q ((min (t : WithTop ℝ≥0) (min σM σN)).untopA) ≤
      Q ((min (t : WithTop ℝ≥0) σM).untopA) := hQmono hφ_le_M
  have hRle : R ((min (t : WithTop ℝ≥0) (min σM σN)).untopA) ≤
      R ((min (t : WithTop ℝ≥0) σN).untopA) := hRmono hφ_le_N
  calc
    eVariationOn (fun s : ℝ≥0 => C ((min (s : WithTop ℝ≥0) (min σM σN)).untopA))
        (Set.Icc 0 t)
        ≤ eVariationOn C (Set.Icc 0 ((min (t : WithTop ℝ≥0) (min σM σN)).untopA)) := hcomp
    _ ≤ (ENNReal.ofReal (Q ((min (t : WithTop ℝ≥0) (min σM σN)).untopA)) *
          ENNReal.ofReal (R ((min (t : WithTop ℝ≥0) (min σM σN)).untopA))) ^ (1 / 2 : ℝ) :=
        hbound _
    _ ≤ (ENNReal.ofReal (Q ((min (t : WithTop ℝ≥0) σM).untopA)) *
          ENNReal.ofReal (R ((min (t : WithTop ℝ≥0) σN).untopA))) ^ (1 / 2 : ℝ) := by
        gcongr
    _ ≤ ENNReal.ofReal (Q ((min (t : WithTop ℝ≥0) σM).untopA)) +
          ENNReal.ofReal (R ((min (t : WithTop ℝ≥0) σN).untopA)) :=
        ofReal_mul_rpow_half_le_add (hQnonneg _) (hRnonneg _)
    _ ≤ eVariationOn (fun s : ℝ≥0 => Q ((min (s : WithTop ℝ≥0) σM).untopA)) Set.univ +
          eVariationOn (fun s : ℝ≥0 => R ((min (s : WithTop ℝ≥0) σN).untopA)) Set.univ := by
        gcongr
        · rw [eVariationOn_stoppedPath_univ hQmono hQ0]
          exact le_iSup (fun s : ℝ≥0 =>
            ENNReal.ofReal (Q ((min (s : WithTop ℝ≥0) σM).untopA))) t
        · rw [eVariationOn_stoppedPath_univ hRmono hR0]
          exact le_iSup (fun s : ℝ≥0 =>
            ENNReal.ofReal (R ((min (s : WithTop ℝ≥0) σN).untopA))) t

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For a complete filtration, an adapted process with paths almost surely càdlàg, monotone and
starting at `0` is indistinguishable from an adapted process with those properties everywhere. -/
private lemma exists_adapted_isCadlag_monotone_zero_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P)
    {A : ℝ≥0 → Ω → ℝ} (hAad : Adapted 𝓕 A) (hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω)
    (hAmono : ∀ᵐ ω ∂P, Monotone fun t ↦ A t ω) (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Adapted 𝓕 Y ∧ (∀ ω, IsCadlag fun t ↦ Y t ω) ∧
      (∀ ω, Monotone fun t ↦ Y t ω) ∧ (∀ ω, Y 0 ω = 0) ∧ Indistinguishable P A Y := by
  classical
  let N1 : Set Ω := {ω | ¬ IsCadlag fun t ↦ A t ω}
  let N2 : Set Ω := {ω | ¬ Monotone fun t ↦ A t ω}
  let N3 : Set Ω := {ω | A 0 ω ≠ 0}
  let N : Set Ω := (N1 ∪ N2) ∪ N3
  have h1 : P N1 = 0 := by
    change P {ω | ¬ IsCadlag fun t ↦ A t ω} = 0
    exact ae_iff.mp hAcad
  have h2 : P N2 = 0 := by
    change P {ω | ¬ Monotone fun t ↦ A t ω} = 0
    exact ae_iff.mp hAmono
  have h3 : P N3 = 0 := by
    change P {ω | ¬ (A 0 ω = 0)} = 0
    exact ae_iff.mp hA0
  have hN : P N = 0 := measure_union_null (measure_union_null h1 h2) h3
  have hNmeas : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else A t ω
  have hYad : Adapted 𝓕 Y := by
    intro t
    exact Measurable.ite (𝓕.mono zero_le N hNmeas) measurable_const (hAad t)
  have hnot : ∀ ω ∉ N, (IsCadlag fun t ↦ A t ω) ∧ (Monotone fun t ↦ A t ω) ∧ (A 0 ω = 0) := by
    intro ω hω
    have h1 : ω ∉ N1 := fun h => hω (Or.inl (Or.inl h))
    have h2 : ω ∉ N2 := fun h => hω (Or.inl (Or.inr h))
    have h3 : ω ∉ N3 := fun h => hω (Or.inr h)
    exact ⟨by simpa [N1] using h1, by simpa [N2] using h2, by simpa [N3] using h3⟩
  have hYcad : ∀ ω, IsCadlag fun t ↦ Y t ω := by
    intro ω
    by_cases hω : ω ∈ N
    · have hfun : (fun t ↦ Y t ω) = fun _ => (0 : ℝ) := by funext t; simp [Y, hω]
      rw [hfun]
      exact IsCadlag.const
    · have hfun : (fun t ↦ Y t ω) = fun t ↦ A t ω := by funext t; simp [Y, hω]
      rw [hfun]
      exact (hnot ω hω).1
  have hYmono : ∀ ω, Monotone fun t ↦ Y t ω := by
    intro ω
    by_cases hω : ω ∈ N
    · have hfun : (fun t ↦ Y t ω) = fun _ => (0 : ℝ) := by funext t; simp [Y, hω]
      rw [hfun]
      exact monotone_const
    · have hfun : (fun t ↦ Y t ω) = fun t ↦ A t ω := by funext t; simp [Y, hω]
      rw [hfun]
      exact (hnot ω hω).2.1
  have hY0 : ∀ ω, Y 0 ω = 0 := by
    intro ω
    by_cases hω : ω ∈ N
    · simp [Y, hω]
    · have hfun : (fun t ↦ Y t ω) = fun t ↦ A t ω := by funext t; simp [Y, hω]
      have h0eq : Y 0 ω = A 0 ω := congrFun hfun 0
      rw [h0eq]
      exact (hnot ω hω).2.2
  have hAY : Indistinguishable P A Y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω hω
    intro t
    simp [Y, hω]
  exact ⟨Y, hYad, hYcad, hYmono, hY0, hAY⟩

/-! ### The equivalence for all regular local martingales -/

section LocalMartingaleCompensator

/-- [kallenberg2021], Theorem 20.6 (vii), for all regular local martingales: `D` is a compensator of
`[M, N]` iff it is a compensator of `M N`. So `IsPredictableCovariation` is also the notion `⟨M, N⟩`
of Theorem 20.9, where `M` and `N` need not be local `L²`-martingales. -/
theorem isPredictableCovariation_iff_isSignedCompensator (h𝓕 : 𝓕.IsCompleteFor P)
    {M N C : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) (hN : IsLocalMartingale 𝓕 P N)
    (hC : IsOptionalCovariation 𝓕 P M N C) (D : ℝ≥0 → Ω → ℝ) :
    IsPredictableCovariation 𝓕 P M N D ↔ IsSignedCompensator 𝓕 P C D := by
  have hM_sem : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hC).1
  have hN_sem : IsSemimartingale 𝓕 P N := (isSemimartingale_of_isOptionalCovariation hC).2
  have hM_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := ae_isCadlag_of_isSemimartingale hM_sem
  have hN_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω := ae_isCadlag_of_isSemimartingale hN_sem
  have hMN_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω * N t ω := by
    filter_upwards [hM_cad, hN_cad] with ω h1 h2
    exact h1.mul h2
  have hC_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ C t ω :=
    ae_isCadlag_of_isOptionalCovariation h𝓕 hC
  have hL : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω * N t ω - C t ω :=
    isLocalMartingale_mul_sub_optionalCovariation h𝓕 hM hN hC
  have hL_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω * N t ω - C t ω := by
    filter_upwards [hMN_cad, hC_cad] with ω h1 h2
    exact h1.isRightContinuous.sub h2.isRightContinuous
  constructor
  · intro hD
    have hD' : IsSignedCompensator 𝓕 P (fun t ω ↦ M t ω * N t ω) D := hD
    have hMD_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω * N t ω - D t ω := by
      filter_upwards [hMN_cad, hD'.isCadlag_compensator] with ω h1 h2
      exact h1.isRightContinuous.sub h2.isRightContinuous
    have hsub : IsLocalMartingale 𝓕 P fun t ω ↦
        (M t ω * N t ω - D t ω) - (M t ω * N t ω - C t ω) :=
      IsLocalMartingale.sub h𝓕 hD'.isLocalMartingale hL hMD_rc hL_rc
    have hCD : IsLocalMartingale 𝓕 P fun t ω ↦ C t ω - D t ω := by
      refine IsLocalMartingale.congr_indistinguishable h𝓕 hsub ?_
      filter_upwards with ω t
      ring
    exact
      { isCadlag := hC_cad
        isPredictableProcess := hD'.isPredictableProcess
        isCadlag_compensator := hD'.isCadlag_compensator
        zero := hD'.zero
        hasLocallyIntegrableVariation := hD'.hasLocallyIntegrableVariation
        isLocalMartingale := hCD }
  · intro hD
    have hCD : IsLocalMartingale 𝓕 P fun t ω ↦ C t ω - D t ω := hD.isLocalMartingale
    have hCD_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ C t ω - D t ω := by
      filter_upwards [hC_cad, hD.isCadlag_compensator] with ω h1 h2
      exact h1.isRightContinuous.sub h2.isRightContinuous
    have hadd : IsLocalMartingale 𝓕 P fun t ω ↦
        (C t ω - D t ω) + (M t ω * N t ω - C t ω) :=
      IsLocalMartingale.add h𝓕 hCD hL hCD_rc hL_rc
    have hMND : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω * N t ω - D t ω := by
      refine IsLocalMartingale.congr_indistinguishable h𝓕 hadd ?_
      filter_upwards with ω t
      ring
    exact
      { isCadlag := hMN_cad
        isPredictableProcess := hD.isPredictableProcess
        isCadlag_compensator := hD.isCadlag_compensator
        zero := hD.zero
        hasLocallyIntegrableVariation := hD.hasLocallyIntegrableVariation
        isLocalMartingale := hMND }

end LocalMartingaleCompensator

/-! ### Local integrability of the quadratic covariation of a local `L²`-martingale -/

section LocalL2MartingaleCompensator

/-- Step for [kallenberg2021], Theorem 20.6 (vii): for a local `L²`-martingale `M`, the quadratic
covariation `[M]` has locally integrable variation. -/
theorem hasLocallyIntegrableVariation_of_isLocalL2Martingale_self (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    (hQ : IsOptionalCovariation 𝓕 P M M Q) :
    HasLocallyIntegrableVariation 𝓕 P Q := by
  have hM_sem : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hQ).1
  obtain ⟨hQad, hQcad, hQ0, _⟩ :=
    ((exists_isOptionalCovariation_and_unique h𝓕 hM_sem hM_sem).2.2 Q hQ)
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω :=
    ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
  obtain ⟨Y, hYad, hYcad, hYmono, hY0, hQY⟩ :=
    exists_adapted_isCadlag_monotone_zero_indistinguishable h𝓕 hQad hQcad hQmono hQ0
  have hYcov : IsOptionalCovariation 𝓕 P M M Y :=
    IsOptionalCovariation.congr h𝓕 hQ (.refl P M) (.refl P M) hQY
  have hYfv : HasLocallyFiniteVariation P Y :=
    ((exists_isOptionalCovariation_and_unique h𝓕 hM_sem hM_sem).2.2 Y hYcov).2.2.2
  have hYliv : HasLocallyIntegrableVariation 𝓕 P Y := by
    obtain ⟨I, J, hI, hJ, hYeq⟩ := hYcov
    let L : ℝ≥0 → Ω → ℝ := fun t ω => M t ω ^ 2 - Y t ω
    have hMlin := isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hM
    have hMloc : IsLocalMartingale 𝓕 P M := hMlin.1.1
    have hM0sq : Integrable (fun ω => M 0 ω ^ 2) P := hMlin.1.2.2.integrable_sq
    have hIlm : IsLocalMartingale 𝓕 P I := isLocalMartingale_predictableIntegral h𝓕 hMloc hI
    have hJlm : IsLocalMartingale 𝓕 P J := isLocalMartingale_predictableIntegral h𝓕 hMloc hJ
    have hIrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ I t ω :=
      ae_isRightContinuous_of_isPredictableIntegral h𝓕 hI
    have hJrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ J t ω :=
      ae_isRightContinuous_of_isPredictableIntegral h𝓕 hJ
    have hconst : IsLocalMartingale 𝓕 P fun t ω ↦ M 0 ω * M 0 ω :=
      isLocalMartingale_const_of_stronglyMeasurable
        ((hMloc.stronglyAdapted 0).mul (hMloc.stronglyAdapted 0))
    have hconst_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M 0 ω * M 0 ω :=
      ae_of_all P fun ω =>
        (IsRightContinuous.const : IsRightContinuous fun _ : ℝ≥0 ↦ M 0 ω * M 0 ω)
    have hsum1 : IsLocalMartingale 𝓕 P fun t ω ↦ M 0 ω * M 0 ω + I t ω :=
      IsLocalMartingale.add h𝓕 hconst hIlm hconst_rc hIrc
    have hsum1_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M 0 ω * M 0 ω + I t ω := by
      filter_upwards [hconst_rc, hIrc] with ω hc hi
      exact hc.add hi
    have hsum : IsLocalMartingale 𝓕 P fun t ω ↦ M 0 ω * M 0 ω + I t ω + J t ω :=
      IsLocalMartingale.add h𝓕 hsum1 hJlm hsum1_rc hJrc
    have hind : Indistinguishable P L
        (fun t ω ↦ M 0 ω * M 0 ω + I t ω + J t ω) := by
      filter_upwards [hYeq] with ω hω t
      simp only [L, hω t]
      ring
    have hLlm : IsLocalMartingale 𝓕 P L :=
      IsLocalMartingale.congr_indistinguishable h𝓕 hsum hind.symm
    have hLrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ L t ω := by
      filter_upwards [hind, hconst_rc, hIrc, hJrc] with ω hω hc hi hj
      rw [show (fun t ↦ L t ω) = fun t ↦ M 0 ω * M 0 ω + I t ω + J t ω from funext hω]
      exact (hc.add hi).add hj
    obtain ⟨σ, hσ, hσL2⟩ := hM.exists_localizing
    obtain ⟨υ, hυ, hLmart⟩ := hLlm.exists_localizing
    let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (σ n ω) (υ n ω)
    have hρ : IsLocalizingSequence 𝓕 ρ P := hσ.min hυ
    refine ⟨hYfv, ⟨ρ, hρ, fun n => ?_⟩⟩
    have hmL2 : IsL2BoundedMartingale 𝓕 P (stoppedProcess M (ρ n)) := by
      have h := isL2BoundedMartingale_stoppedProcess h𝓕 (hσL2 n) (hρ.isStoppingTime n)
      rwa [stoppedProcess_stoppedProcess_of_le_right (fun ω => min_le_left _ _)] at h
    have hLρ_mart0 : Martingale (fun t ω ↦ stoppedProcess L (ρ n) t ω - L 0 ω) 𝓕 P :=
      martingale_stoppedProcess_sub_initial_of_le h𝓕 hLrc (hLmart n)
        (hρ.isStoppingTime n) (fun ω => min_le_right _ _)
    have hLρ_mart : Martingale (fun t ω ↦ stoppedProcess L (ρ n) t ω - M 0 ω ^ 2) 𝓕 P := by
      have hfun : (fun t ω ↦ stoppedProcess L (ρ n) t ω - L 0 ω) =
          (fun t ω ↦ stoppedProcess L (ρ n) t ω - M 0 ω ^ 2) := by
        funext t ω
        simp only [L, hY0 ω, sub_zero]
      rwa [hfun] at hLρ_mart0
    let B : ℝ≥0∞ := ⨆ s : ℝ≥0, eLpNorm (stoppedProcess M (ρ n) s) 2 P
    have hB : B < ∞ := hmL2.bounded
    have hbound_t (t : ℝ≥0) :
        ∫⁻ ω, ENNReal.ofReal (stoppedProcess Y (ρ n) t ω) ∂P ≤ B ^ (2 : ℝ) := by
      have hm_t_L2 : MemLp (stoppedProcess M (ρ n) t) 2 P := by
        rw [memLp_iff]
        exact lt_of_le_of_lt
          (le_iSup (fun s : ℝ≥0 => eLpNorm (stoppedProcess M (ρ n) s) 2 P) t) hB
      have hm_sq_int : Integrable (fun ω => (stoppedProcess M (ρ n) t ω) ^ 2) P :=
        hm_t_L2.integrable_sq
      have hpt : ∀ ω, stoppedProcess Y (ρ n) t ω =
          (stoppedProcess M (ρ n) t ω) ^ 2 - M 0 ω ^ 2 -
            (stoppedProcess L (ρ n) t ω - M 0 ω ^ 2) := by
        intro ω
        simp only [L, stoppedProcess]
        ring
      have hY_t_int : Integrable (stoppedProcess Y (ρ n) t) P := by
        have h := (hm_sq_int.sub hM0sq).sub (hLρ_mart.integrable t)
        refine h.congr (ae_of_all P fun ω => ?_)
        exact (hpt ω).symm
      have hy_nonneg : 0 ≤ᵐ[P] stoppedProcess Y (ρ n) t := by
        apply ae_of_all
        intro ω
        have h0 : stoppedProcess Y (ρ n) 0 ω = 0 := by simp [stoppedProcess, hY0 ω]
        calc 0 = stoppedProcess Y (ρ n) 0 ω := h0.symm
          _ ≤ stoppedProcess Y (ρ n) t ω :=
            monotone_stoppedProcess (hYmono ω) (zero_le : (0 : ℝ≥0) ≤ t)
      have hLρ_int_zero :
          ∫ ω, (stoppedProcess L (ρ n) t ω - M 0 ω ^ 2) ∂P = 0 := by
        have hset := hLρ_mart.setIntegral_eq (i := (0 : ℝ≥0)) (j := t)
          (show (0 : ℝ≥0) ≤ t from zero_le) (s := Set.univ) MeasurableSet.univ
        have h0eq : (fun ω => stoppedProcess L (ρ n) 0 ω - M 0 ω ^ 2) =ᵐ[P] 0 := by
          apply ae_of_all
          intro ω
          have hL0 : L 0 ω = M 0 ω ^ 2 := by simp [L, hY0 ω]
          simp [stoppedProcess, hL0]
        calc
          ∫ ω, (stoppedProcess L (ρ n) t ω - M 0 ω ^ 2) ∂P
              = ∫ ω in Set.univ, (stoppedProcess L (ρ n) t ω - M 0 ω ^ 2) ∂P := by simp
          _ = ∫ ω in Set.univ, (stoppedProcess L (ρ n) 0 ω - M 0 ω ^ 2) ∂P := hset.symm
          _ = ∫ ω, (stoppedProcess L (ρ n) 0 ω - M 0 ω ^ 2) ∂P := by simp
          _ = 0 := by
                rw [integral_congr_ae h0eq]
                simp
      have hY_int_le :
          ∫ ω, stoppedProcess Y (ρ n) t ω ∂P ≤
            ∫ ω, (stoppedProcess M (ρ n) t ω) ^ 2 ∂P := by
        have heq_ae : (fun ω => stoppedProcess Y (ρ n) t ω) =ᵐ[P]
            fun ω => (stoppedProcess M (ρ n) t ω) ^ 2 - M 0 ω ^ 2 -
              (stoppedProcess L (ρ n) t ω - M 0 ω ^ 2) := ae_of_all P hpt
        have h1 : ∫ ω, stoppedProcess Y (ρ n) t ω ∂P =
            ∫ ω, (stoppedProcess M (ρ n) t ω) ^ 2 ∂P - ∫ ω, M 0 ω ^ 2 ∂P -
              ∫ ω, (stoppedProcess L (ρ n) t ω - M 0 ω ^ 2) ∂P := by
          rw [integral_congr_ae heq_ae]
          rw [integral_sub
            (f := fun ω => (stoppedProcess M (ρ n) t ω) ^ 2 - M 0 ω ^ 2)
            (g := fun ω => stoppedProcess L (ρ n) t ω - M 0 ω ^ 2)
            (hm_sq_int.sub hM0sq) (hLρ_mart.integrable t)]
          rw [integral_sub
            (f := fun ω => (stoppedProcess M (ρ n) t ω) ^ 2)
            (g := fun ω => M 0 ω ^ 2) hm_sq_int hM0sq]
        have hM0int_nonneg : 0 ≤ ∫ ω, M 0 ω ^ 2 ∂P :=
          integral_nonneg_of_ae (ae_of_all P fun ω => sq_nonneg (M 0 ω))
        rw [h1, hLρ_int_zero, sub_zero]
        linarith
      calc
        ∫⁻ ω, ENNReal.ofReal (stoppedProcess Y (ρ n) t ω) ∂P
            = ENNReal.ofReal (∫ ω, stoppedProcess Y (ρ n) t ω ∂P) :=
              (ofReal_integral_eq_lintegral_ofReal hY_t_int hy_nonneg).symm
        _ ≤ ENNReal.ofReal (∫ ω, (stoppedProcess M (ρ n) t ω) ^ 2 ∂P) :=
              ENNReal.ofReal_le_ofReal hY_int_le
        _ = ∫⁻ ω, ENNReal.ofReal ((stoppedProcess M (ρ n) t ω) ^ 2) ∂P :=
              ofReal_integral_eq_lintegral_ofReal hm_sq_int
                (ae_of_all P fun ω => sq_nonneg _)
        _ = (eLpNorm (stoppedProcess M (ρ n) t) 2 P) ^ (2 : ℝ) :=
by
              simp only [ENNReal.rpow_two, eLpNorm_two_sq hm_t_L2.aestronglyMeasurable, enorm_sq_eq_ofReal_sq]
        _ ≤ B ^ (2 : ℝ) := by
              apply ENNReal.rpow_le_rpow _ (by norm_num)
              exact le_iSup (fun s : ℝ≥0 => eLpNorm (stoppedProcess M (ρ n) s) 2 P) t
    have hYstopAd : StronglyAdapted 𝓕 (stoppedProcess Y (ρ n)) :=
      stronglyAdapted_stoppedProcess_of_rc h𝓕 (fun t => (hYad t).stronglyMeasurable)
        (ae_of_all P fun ω => (hYcad ω).isRightContinuous) (hρ.isStoppingTime n)
    have hmeas_k (k : ℕ) :
        AEMeasurable (fun ω => ENNReal.ofReal (stoppedProcess Y (ρ n) (k : ℝ≥0) ω)) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((((hYstopAd (k : ℝ≥0)).mono (𝓕.le (k : ℝ≥0))).aestronglyMeasurable (μ := P)).aemeasurable)
    have hmono_k : ∀ ω, Monotone fun k : ℕ =>
        ENNReal.ofReal (stoppedProcess Y (ρ n) (k : ℝ≥0) ω) :=
      fun ω k l hkl => ENNReal.ofReal_le_ofReal
        (monotone_stoppedProcess (hYmono ω) (Nat.cast_le.2 hkl))
    have hterm_all : ∀ ω, eVariationOn (fun t ↦ stoppedProcess Y (ρ n) t ω) Set.univ =
        ⨆ k : ℕ, ENNReal.ofReal (stoppedProcess Y (ρ n) (k : ℝ≥0) ω) := by
      intro ω
      rw [eVariationOn_stoppedProcess_eq_terminalValue (hYmono ω) (hY0 ω) (ρ n)]
      simp only [terminalValue]
      apply le_antisymm
      · refine iSup_le fun t => ?_
        obtain ⟨k, hk⟩ := exists_nat_ge t
        exact (ENNReal.ofReal_le_ofReal (monotone_stoppedProcess (hYmono ω) hk)).trans
          (le_iSup (fun k : ℕ =>
            ENNReal.ofReal (stoppedProcess Y (ρ n) (k : ℝ≥0) ω)) k)
      · refine iSup_le fun k => ?_
        exact le_iSup (fun t : ℝ≥0 =>
          ENNReal.ofReal (stoppedProcess Y (ρ n) t ω)) (k : ℝ≥0)
    have hint_eq :
        ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess Y (ρ n) t ω) Set.univ ∂P =
          ⨆ k : ℕ, ∫⁻ ω, ENNReal.ofReal (stoppedProcess Y (ρ n) (k : ℝ≥0) ω) ∂P := by
      rw [lintegral_congr_ae (ae_of_all P hterm_all)]
      exact lintegral_iSup' hmeas_k (ae_of_all P hmono_k)
    have hle : ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess Y (ρ n) t ω) Set.univ ∂P ≤
        B ^ (2 : ℝ) := by
      rw [hint_eq]
      exact iSup_le fun k => hbound_t (k : ℝ≥0)
    exact lt_of_le_of_lt hle (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB.ne)
  exact hasLocallyIntegrableVariation_congr hYliv hQY.symm

end LocalL2MartingaleCompensator

/-! ### The compensator of the optional covariation of two local `L²`-martingales -/

section LocalL2Compensator

/-- [kallenberg2021], Theorem 20.6 (vii): for local `L²`-martingales `M` and `N`, the variation of
`[M, N]` is locally integrable, and `[M, N]` has compensator `⟨M, N⟩`. -/
theorem isSignedCompensator_optionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {M N C D : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) (hC : IsOptionalCovariation 𝓕 P M N C)
    (hD : IsPredictableCovariation 𝓕 P M N D) :
    HasLocallyIntegrableVariation 𝓕 P C ∧ IsSignedCompensator 𝓕 P C D := by
  have hM_sem : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hC).1
  have hN_sem : IsSemimartingale 𝓕 P N := (isSemimartingale_of_isOptionalCovariation hC).2
  have hCfv : HasLocallyFiniteVariation P C :=
    ((exists_isOptionalCovariation_and_unique h𝓕 hM_sem hN_sem).2.2 C hC).2.2.2
  obtain ⟨Q, hQ⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hM_sem hM_sem).1
  obtain ⟨R, hR⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hN_sem hN_sem).1
  have hQliv : HasLocallyIntegrableVariation 𝓕 P Q :=
    hasLocallyIntegrableVariation_of_isLocalL2Martingale_self h𝓕 hM hQ
  have hRliv : HasLocallyIntegrableVariation 𝓕 P R :=
    hasLocallyIntegrableVariation_of_isLocalL2Martingale_self h𝓕 hN hR
  have hCliv : HasLocallyIntegrableVariation 𝓕 P C := by
    obtain ⟨τM, hτM, hτMint⟩ := hQliv.exists_localizing
    obtain ⟨τN, hτN, hτNint⟩ := hRliv.exists_localizing
    let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (τM n ω) (τN n ω)
    have hρ : IsLocalizingSequence 𝓕 ρ P := hτM.min hτN
    refine ⟨hCfv, ⟨ρ, hρ, fun n => ?_⟩⟩
    have hQgood := ((exists_isOptionalCovariation_and_unique h𝓕 hM_sem hM_sem).2.2 Q hQ)
    have hRgood := ((exists_isOptionalCovariation_and_unique h𝓕 hN_sem hN_sem).2.2 R hR)
    have hQad : Adapted 𝓕 Q := hQgood.1
    have hQcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Q t ω := hQgood.2.1
    have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω :=
      ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
    have hQ0 : ∀ᵐ ω ∂P, Q 0 ω = 0 := hQgood.2.2.1
    have hRmono : ∀ᵐ ω ∂P, Monotone fun t ↦ R t ω :=
      ae_monotone_of_isOptionalCovariation_self h𝓕 hR
    have hR0 : ∀ᵐ ω ∂P, R 0 ω = 0 := hRgood.2.2.1
    have hbound := ae_enorm_optionalCovariation_le h𝓕 hC hQ hR
    have hpoint : ∀ᵐ ω ∂P,
        eVariationOn (fun t ↦ stoppedProcess C (ρ n) t ω) Set.univ ≤
          eVariationOn (fun t ↦ stoppedProcess Q (τM n) t ω) Set.univ +
          eVariationOn (fun t ↦ stoppedProcess R (τN n) t ω) Set.univ := by
      filter_upwards [hQmono, hQ0, hRmono, hR0, hbound] with ω hqm hq0 hrm hr0 hb
      have hb' : ∀ t : ℝ≥0, eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t) ≤
          (ENNReal.ofReal (Q t ω) * ENNReal.ofReal (R t ω)) ^ (1 / 2 : ℝ) :=
        fun t => (hb t).2
      have h := eVariationOn_stoppedProcess_le_add (C := fun s => C s ω)
        (Q := fun s => Q s ω) (R := fun s => R s ω)
        (σM := τM n ω) (σN := τN n ω) hqm hq0 hrm hr0 hb'
      simpa [stoppedProcess, ρ] using h
    have hAmeas : AEMeasurable
        (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess Q (τM n) t ω) Set.univ) P :=
      aemeasurable_eVariationOn_stoppedProcess_of_adapted h𝓕 hQad
        (hQcad.mono fun ω h => h.isRightContinuous) (hτM.isStoppingTime n)
    calc
      ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess C (ρ n) t ω) Set.univ ∂P
          ≤ ∫⁻ ω, (eVariationOn (fun t ↦ stoppedProcess Q (τM n) t ω) Set.univ +
              eVariationOn (fun t ↦ stoppedProcess R (τN n) t ω) Set.univ) ∂P :=
            lintegral_mono_ae hpoint
      _ = ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess Q (τM n) t ω) Set.univ ∂P +
            ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess R (τN n) t ω) Set.univ ∂P :=
            lintegral_add_left' hAmeas _
      _ < ∞ := ENNReal.add_lt_top.2 ⟨hτMint n, hτNint n⟩
  refine ⟨hCliv, ?_⟩
  have hMloc : IsLocalMartingale 𝓕 P M :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hM).1.1
  have hNloc : IsLocalMartingale 𝓕 P N :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hN hN).1.1
  exact (isPredictableCovariation_iff_isSignedCompensator h𝓕 hMloc hNloc hC D).1 hD

end LocalL2Compensator

end Kallenberg.Internal.Semimartingales
