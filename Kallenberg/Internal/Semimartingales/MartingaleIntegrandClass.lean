/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.CovariationLocalIntegrability
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.CovariationIncrementSums
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities
public import Kallenberg.Internal.Semimartingales.IncreasingIntegrals
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.StochasticCalculus.IntegralReduction

/-! # The class L(M), and existence of V · [M, N]

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalMartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-- Check of `IsPredictableMartingaleIntegrand`: the class `L(M)` does not depend on the version of
`[M]`. It contains the locally bounded, predictable processes. For `V` in `L(M)`, almost surely
`(V² · [M])_t < ∞` for all `t`. -/
theorem isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hQ : IsOptionalCovariation 𝓕 P M M Q) (V : ℝ≥0 → Ω → ℝ) :
    (IsPredictableMartingaleIntegrand 𝓕 P M V ↔ IsPredictableProcess 𝓕 P V ∧
      ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ n,
        ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
          increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ) ∂P < ∞) ∧
      (IsLocallyBoundedPredictable 𝓕 P V → IsPredictableMartingaleIntegrand 𝓕 P M V) ∧
      (IsPredictableMartingaleIntegrand 𝓕 P M V →
        ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞) := by
  have hMsemi : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hQ).1
  have hiff : IsPredictableMartingaleIntegrand 𝓕 P M V ↔ IsPredictableProcess 𝓕 P V ∧
      ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ n,
        ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
          increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ) ∂P < ∞ := by
    constructor
    · intro hV
      obtain ⟨hVpred, Q', hQ', τ, hτ, hfin⟩ := hV
      have hQQ' : Indistinguishable P Q Q' :=
        (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hMsemi).2.1 Q Q' hQ hQ'
      have hpm : ∀ᵐ ω ∂P, pathMeasure (fun t ↦ Q t ω) = pathMeasure (fun t ↦ Q' t ω) :=
        (pathMeasure_congr_of_indistinguishable hQQ').1
      refine ⟨hVpred, τ, hτ, fun n ↦ ?_⟩
      have hEq : (fun ω ↦ ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
          increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ)) =ᵐ[P]
          fun ω ↦ ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
            increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q' t ω ^ (1 / 2 : ℝ) := by
        filter_upwards [hpm] with ω hω
        refine iSup_congr fun t => iSup_congr fun ht => ?_
        congr 1
        simp only [increasingIntegral]
        rw [hω]
      rw [lintegral_congr_ae hEq]
      exact hfin n
    · rintro ⟨hVpred, τ, hτ, hfin⟩
      exact ⟨hVpred, Q, hQ, τ, hτ, hfin⟩
  have hlocbounded : IsLocallyBoundedPredictable 𝓕 P V → IsPredictableMartingaleIntegrand 𝓕 P M V := by
    intro hV
    refine ⟨hV.isPredictableProcess, ?_⟩
    obtain ⟨τ, hτ, hfin⟩ := exists_isLocalizingSequence_lintegral_rpow_lt_top h𝓕 hM hQ hV
    exact ⟨Q, hQ, τ, hτ, hfin⟩
  have hthird : IsPredictableMartingaleIntegrand 𝓕 P M V →
      ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞ := by
    intro hV
    obtain ⟨hVpred, Q', hQ', τ, hτ, hfin⟩ := hV
    obtain ⟨hQ'ad, hQ'cad, hQ'zero, -⟩ :=
      (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hMsemi).2.2 Q' hQ'
    have hQ'mono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q' t ω :=
      ae_monotone_of_isOptionalCovariation_self h𝓕 hQ'
    have hQ'rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Q' t ω :=
      hQ'cad.mono fun ω h ↦ h.isRightContinuous
    have hQ'good : ∀ᵐ ω ∂P, Q' 0 ω = 0 ∧ Monotone fun t ↦ Q' t ω := by
      filter_upwards [hQ'zero, hQ'mono] with ω h0 hm
      exact ⟨h0, hm⟩
    obtain ⟨Q'', hQ''inc, hQ'Q''⟩ :=
      (exists_isRightContinuous_indistinguishable h𝓕 hQ'ad hQ'rc).2 hQ'good
    obtain ⟨V', hV'strong, hVV'⟩ := hVpred
    have hQQ' : Indistinguishable P Q Q' :=
      (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hMsemi).2.1 Q Q' hQ hQ'
    have hpmQQ' : ∀ᵐ ω ∂P, pathMeasure (fun t ↦ Q t ω) = pathMeasure (fun t ↦ Q' t ω) :=
      (pathMeasure_congr_of_indistinguishable hQQ').1
    have hV'prog : IsStronglyProgressive 𝓕 V' := hV'strong.isStronglyProgressive
    have hV'm : Measurable (Function.uncurry V') := IsStronglyProgressive.measurable_uncurry hV'prog
    have hfmeas : Measurable (Function.uncurry fun (ω : Ω) (s : ℝ≥0) ↦ ‖V' s ω‖ₑ ^ 2) := by
      change Measurable fun p : Ω × ℝ≥0 ↦ ‖V' p.2 p.1‖ₑ ^ 2
      exact (hV'm.comp measurable_swap).enorm.pow_const 2
    let f : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ ‖V' s ω‖ₑ ^ 2
    let S : ℕ → Ω → ℝ≥0∞ := fun n ω =>
      ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q' t ω ^ (1 / 2 : ℝ)
    have hSfin (n : ℕ) : ∫⁻ ω, S n ω ∂P < ∞ := hfin n
    have hSlt (n : ℕ) : ∀ᵐ ω ∂P, S n ω < ∞ := by
      have hstop : IsIncreasingProcess 𝓕 (stoppedProcess Q'' (τ n)) := by
        have hτn : IsStoppingTime 𝓕 (τ n) := hτ.isStoppingTime n
        have hQ''prog : IsStronglyProgressive 𝓕 Q'' :=
          isStronglyProgressive_of_isRightContinuous
            (fun t ↦ (hQ''inc.adapted t).stronglyMeasurable) hQ''inc.isRightContinuous
        have hstopStrong : StronglyAdapted 𝓕 (stoppedProcess Q'' (τ n)) :=
          hQ''prog.stronglyAdapted_stoppedProcess hτn
        refine
          { adapted := fun t ↦ (hstopStrong t).measurable
            zero := fun ω ↦ ?_
            mono := fun ω ↦ monotone_stoppedProcess (hQ''inc.mono ω)
            isRightContinuous := fun ω ↦ isRightContinuous_stoppedProcess (hQ''inc.isRightContinuous ω) (τ n) }
        rw [stoppedProcess_zero_time, hQ''inc.zero ω]
      let κ : Ω → Measure ℝ≥0 := fun ω => pathMeasure (fun t ↦ stoppedProcess Q'' (τ n) t ω)
      have hκmeas : Measurable κ :=
        ((Kallenberg.Internal.Compensator.isTimeRandomMeasure_pathMeasure_and_massProcess (𝓕 := 𝓕)).1
          (stoppedProcess Q'' (τ n)) hstop).1.measurable
      let κk : ℕ → Ω → Measure ℝ≥0 := fun k ω => (κ ω).restrict (Set.Ioc 0 (k : ℝ≥0))
      have hκkmeas (k : ℕ) : Measurable (κk k) := by
        refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
        have hEq : (fun ω ↦ κk k ω s) = fun ω ↦ κ ω (s ∩ Set.Ioc 0 (k : ℝ≥0)) := by
          funext ω
          rw [Measure.restrict_apply hs]
        rw [hEq]
        exact (Measure.measurable_coe (hs.inter measurableSet_Ioc)).comp hκmeas
      have hκkfin (k : ℕ) : ∀ ω, IsFiniteMeasure (κk k ω) := by
        intro ω
        refine ⟨?_⟩
        change (κ ω).restrict (Set.Ioc 0 (k : ℝ≥0)) Set.univ < ⊤
        rw [Measure.restrict_apply_univ]
        change pathMeasure (fun t ↦ stoppedProcess Q'' (τ n) t ω) (Set.Ioc 0 (k : ℝ≥0)) < ⊤
        have hmono := monotone_stoppedProcess (τ := τ n) (hQ''inc.mono ω)
        have hrc := isRightContinuous_stoppedProcess (hQ''inc.isRightContinuous ω) (τ n)
        rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hmono hrc).1 0 (k : ℝ≥0)]
        exact ENNReal.ofReal_lt_top
      let J : ℕ → Ω → ℝ≥0∞ := fun k ω => increasingIntegral f (stoppedProcess Q'' (τ n)) k ω
      have hJmeas (k : ℕ) : Measurable (J k) := by
        have hEq : J k = fun ω => ∫⁻ s, f s ω ∂κk k ω := by
          funext ω
          simp only [J, f, increasingIntegral, κk, κ]
        rw [hEq]
        exact measurable_lintegral_of_forall_isFiniteMeasure (hκkmeas k) (hκkfin k)
          (f := fun ω s ↦ f s ω) hfmeas
      let S'' : Ω → ℝ≥0∞ := fun ω =>
        ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω), increasingIntegral f Q'' t ω
      have hS''eq : S'' = fun ω => ⨆ k : ℕ, J k ω := by
        funext ω
        have hfmono : ∀ {s t : ℝ≥0}, s ≤ t →
            increasingIntegral f Q'' s ω ≤ increasingIntegral f Q'' t ω :=
          fun hst => increasingIntegral_mono_time hst
        cases hτω : τ n ω with
        | top =>
          have hstop (t : ℝ≥0) : stoppedProcess Q'' (τ n) t ω = Q'' t ω :=
            stoppedProcess_eq_of_le (by rw [hτω]; exact le_top)
          have hJ (k : ℕ) : J k ω = increasingIntegral f Q'' (k : ℝ≥0) ω := by
            simp only [J, increasingIntegral, hstop]
          have hL : (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
              increasingIntegral f Q'' t ω) = ⨆ t : ℝ≥0, increasingIntegral f Q'' t ω := by
            simp only [hτω, le_top, iSup_true]
          rw [show S'' ω = ⨆ t : ℝ≥0, increasingIntegral f Q'' t ω from hL,
            iSup_congr hJ]
          refine le_antisymm ?_ ?_
          · refine iSup_le fun t => ?_
            obtain ⟨k, hk⟩ := exists_nat_ge t
            exact (hfmono hk).trans (le_iSup (fun k : ℕ =>
              increasingIntegral f Q'' (k : ℝ≥0) ω) k)
          · exact iSup_le fun k => le_iSup (fun t : ℝ≥0 =>
              increasingIntegral f Q'' t ω) (k : ℝ≥0)
        | coe c =>
          have hJ (k : ℕ) : J k ω = increasingIntegral f Q'' (min (k : ℝ≥0) c) ω := by
            have h := increasingIntegral_stoppedProcess_eq (f := f) (A := Q'') (ω := ω)
              (τ n) (hQ''inc.mono ω) (hQ''inc.isRightContinuous ω) (hQ''inc.zero ω) (k : ℝ≥0)
            dsimp only [J]
            rw [h]
            simp only [hτω, untopA_min_coe]
          have hL : (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
              increasingIntegral f Q'' t ω) = increasingIntegral f Q'' c ω := by
            rw [hτω]
            refine le_antisymm ?_ ?_
            · refine iSup_le fun t => iSup_le fun ht => ?_
              exact hfmono (WithTop.coe_le_coe.mp ht)
            · exact le_iSup_of_le c (le_iSup_of_le le_rfl le_rfl)
          rw [show S'' ω = increasingIntegral f Q'' c ω from hL, iSup_congr hJ]
          refine le_antisymm ?_ ?_
          · obtain ⟨m, hm⟩ := exists_nat_ge c
            have hmin : min (m : ℝ≥0) c = c := min_eq_right hm
            have hle := le_iSup (fun k : ℕ =>
              increasingIntegral f Q'' (min (k : ℝ≥0) c) ω) m
            rwa [hmin] at hle
          · refine iSup_le fun k => ?_
            exact hfmono (min_le_right _ _)
      have hS''meas : Measurable S'' := by
        rw [hS''eq]
        exact Measurable.iSup hJmeas
      have hrpowmeas : Measurable fun ω => S'' ω ^ (1 / 2 : ℝ) :=
        ENNReal.continuous_rpow_const.measurable.comp hS''meas
      have hSeq : S n =ᵐ[P] fun ω => S'' ω ^ (1 / 2 : ℝ) := by
        filter_upwards [hVV', hQ'Q''] with ω hVω hQω
        have hF : ∀ t : ℝ≥0, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q' t ω =
            increasingIntegral f Q'' t ω := by
          intro t
          simp only [increasingIntegral, f]
          have hpm : pathMeasure (fun s ↦ Q' s ω) = pathMeasure (fun s ↦ Q'' s ω) := by
            congr 1
            funext s
            exact hQω s
          rw [hpm]
          apply lintegral_congr
          intro s
          rw [hVω s]
        dsimp only [S]
        calc
          (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
              increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q' t ω ^ (1 / 2 : ℝ)) =
              ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
                increasingIntegral f Q'' t ω ^ (1 / 2 : ℝ) := by
            refine iSup_congr fun t => iSup_congr fun ht => ?_
            rw [hF t]
          _ = (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
                increasingIntegral f Q'' t ω) ^ (1 / 2 : ℝ) := by
            exact iSup_iSup_rpow_half (P := fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0) ≤ τ n ω)
              (fun t => increasingIntegral f Q'' t ω)
          _ = S'' ω ^ (1 / 2 : ℝ) := rfl
      have hSaemeas : AEMeasurable (S n) P :=
        hrpowmeas.aemeasurable.congr hSeq.symm
      exact ae_lt_top' hSaemeas (ne_of_lt (hSfin n))
    filter_upwards [ae_all_iff.2 hSlt, hτ.tendsto_top, hpmQQ'] with ω hSω hτtop hpmω
    intro t
    obtain ⟨n, hn⟩ := (hτtop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
    have htτ : (t : WithTop ℝ≥0) ≤ τ n ω := le_of_lt hn
    have hle : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q' t ω ^ (1 / 2 : ℝ) ≤ S n ω :=
      le_iSup_of_le t (le_iSup_of_le htτ le_rfl)
    have hlt_sqrt : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q' t ω ^ (1 / 2 : ℝ) < ∞ :=
      hle.trans_lt (hSω n)
    have hlt_Q' : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q' t ω < ∞ :=
      (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 hlt_sqrt
    have hQeq : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω =
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q' t ω := by
      simp only [increasingIntegral]
      rw [hpmω]
    rw [hQeq]
    exact hlt_Q'
  exact ⟨hiff, hlocbounded, hthird⟩

/-- [kallenberg2021], proof of Theorem 20.13: the integral `V · [M, N]` exists: almost surely, for
every `t`, `∫_0^t |V| |d[M, N]| < ∞`. So the Stieltjes integrals in `IsLocalMartingaleIntegral` have
no arbitrary value. -/
theorem ae_lintegral_enorm_optionalCovariation_lt_top {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M N V C : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M)
    (hV : IsPredictableMartingaleIntegrand 𝓕 P M V)
    (hC : IsOptionalCovariation 𝓕 P M N C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ
      ∂pathVariationMeasure (fun s ↦ C s ω) < ∞ := by
  have hVcopy := hV
  obtain ⟨hVpred, Q, hQ, -, -, -⟩ := hV
  have hMsemi : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hQ).1
  have hNsemi : IsSemimartingale 𝓕 P N := (isSemimartingale_of_isOptionalCovariation hC).2
  obtain ⟨hQad, hQcad, hQzero, -⟩ :=
    (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hMsemi).2.2 Q hQ
  obtain ⟨R, hR⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hNsemi hNsemi).1
  obtain ⟨hRad, hRcad, hRzero, -⟩ :=
    (exists_isOptionalCovariation_and_unique h𝓕 hNsemi hNsemi).2.2 R hR
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω :=
    ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
  have hRmono : ∀ᵐ ω ∂P, Monotone fun t ↦ R t ω :=
    ae_monotone_of_isOptionalCovariation_self h𝓕 hR
  have hquad : ∀ q : ℚ × ℚ, ∀ᵐ ω ∂P, Monotone fun t ↦
      (q.1 : ℝ) ^ 2 * Q t ω + 2 * (q.1 : ℝ) * (q.2 : ℝ) * C t ω +
        (q.2 : ℝ) ^ 2 * R t ω := by
    rintro ⟨a, b⟩
    let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ (a : ℝ) * M t ω + (b : ℝ) * N t ω
    have hNC : IsOptionalCovariation 𝓕 P N M C := isOptionalCovariation_comm.mpr hC
    have h1 : IsOptionalCovariation 𝓕 P L M
        (fun t ω ↦ (a : ℝ) * Q t ω + (b : ℝ) * C t ω) :=
      isOptionalCovariation_linear h𝓕 hQ hNC (a : ℝ) (b : ℝ)
    have h2 : IsOptionalCovariation 𝓕 P L N
        (fun t ω ↦ (a : ℝ) * C t ω + (b : ℝ) * R t ω) :=
      isOptionalCovariation_linear h𝓕 hC hR (a : ℝ) (b : ℝ)
    have hML : IsOptionalCovariation 𝓕 P M L
        (fun t ω ↦ (a : ℝ) * Q t ω + (b : ℝ) * C t ω) :=
      isOptionalCovariation_comm.mp h1
    have hNL : IsOptionalCovariation 𝓕 P N L
        (fun t ω ↦ (a : ℝ) * C t ω + (b : ℝ) * R t ω) :=
      isOptionalCovariation_comm.mp h2
    have hVlin : IsOptionalCovariation 𝓕 P L L
        (fun t ω ↦ (a : ℝ) * ((a : ℝ) * Q t ω + (b : ℝ) * C t ω) +
          (b : ℝ) * ((a : ℝ) * C t ω + (b : ℝ) * R t ω)) :=
      isOptionalCovariation_linear h𝓕 hML hNL (a : ℝ) (b : ℝ)
    have hV : IsOptionalCovariation 𝓕 P L L
        (fun t ω ↦ (a : ℝ) ^ 2 * Q t ω + 2 * (a : ℝ) * (b : ℝ) * C t ω +
          (b : ℝ) ^ 2 * R t ω) := by
      refine IsOptionalCovariation.congr h𝓕 hVlin (Indistinguishable.refl P L)
        (Indistinguishable.refl P L) ?_
      exact Filter.Eventually.of_forall fun ω t ↦ by ring
    exact ae_monotone_of_isOptionalCovariation_self h𝓕 hV
  have hPSD : ∀ᵐ ω ∂P, ∀ a b : ℚ, Monotone fun t ↦
      (a : ℝ) ^ 2 * Q t ω + 2 * (a : ℝ) * (b : ℝ) * C t ω + (b : ℝ) ^ 2 * R t ω := by
    filter_upwards [ae_all_iff.2 hquad] with ω hω a b
    exact hω (a, b)
  have hVfin : ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞ :=
    (isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable h𝓕 hM hQ V).2.2 hVcopy
  have hVmeas : ∀ᵐ ω ∂P, Measurable fun s : ℝ≥0 ↦ V s ω :=
    ae_measurable_path_of_isPredictableProcess hVpred
  have hCcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ C t ω :=
    ae_isCadlag_of_isOptionalCovariation h𝓕 hC
  filter_upwards [hVfin, hVmeas, hCcad, hQcad, hQmono, hRcad, hRmono, hRzero, hPSD] with
    ω hVfinω hVmeasω hCcadω hQcadω hQmonoω hRcadω hRmonoω hRzeroω hPSDω
  intro t
  have hCrc : IsRightContinuous fun s ↦ C s ω := hCcadω.isRightContinuous
  have hQrc : IsRightContinuous fun s ↦ Q s ω := hQcadω.isRightContinuous
  have hRrc : IsRightContinuous fun s ↦ R s ω := hRcadω.isRightContinuous
  have hbound := lintegral_enorm_mul_le_of_forall_monotone
    (c := fun s ↦ C s ω) (q := fun s ↦ Q s ω) (r := fun s ↦ R s ω)
    hCrc hQrc hRrc hPSDω (f := fun s : ℝ≥0 ↦ V s ω) (g := fun _ : ℝ≥0 ↦ (1 : ℝ))
    hVmeasω measurable_const t
  have hQint : (∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂pathMeasure (fun s ↦ Q s ω)) =
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω := rfl
  have hRint : (∫⁻ s in Set.Ioc 0 t, ‖(1 : ℝ)‖ₑ ^ 2
      ∂pathMeasure (fun s ↦ R s ω)) = ENNReal.ofReal (R t ω) := by
    rw [show (∫⁻ s in Set.Ioc 0 t, ‖(1 : ℝ)‖ₑ ^ 2 ∂pathMeasure (fun s ↦ R s ω)) =
        pathMeasure (fun s ↦ R s ω) (Set.Ioc 0 t) by
      simp only [enorm_one, one_pow, setLIntegral_const, one_mul]]
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hRmonoω hRrc).1 0 t, hRzeroω, sub_zero]
  have hbound' : ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ
      ∂pathVariationMeasure (fun s ↦ C s ω) ≤
      (increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω *
        ENNReal.ofReal (R t ω)) ^ (1 / 2 : ℝ) := by
    have hleft : (∫⁻ s in Set.Ioc 0 t, ‖V s ω * (1 : ℝ)‖ₑ
        ∂pathVariationMeasure (fun s ↦ C s ω)) =
        ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) := by
      simp only [mul_one]
    rw [hleft, hQint, hRint] at hbound
    exact hbound
  have hprod : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω *
      ENNReal.ofReal (R t ω) < ∞ :=
    ENNReal.mul_lt_top (hVfinω t) ENNReal.ofReal_lt_top
  have hpow : (increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω *
      ENNReal.ofReal (R t ω)) ^ (1 / 2 : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt hprod)
  exact lt_of_le_of_lt hbound' hpow

end Kallenberg.Internal.Semimartingales
