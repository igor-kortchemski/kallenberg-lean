/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.MartingaleIntegrandClass
public import Kallenberg.Internal.Semimartingales.StepProcessIntegral
public import Kallenberg.Internal.Semimartingales.LocalMartingaleIntegralClosure
public import Kallenberg.Internal.Semimartingales.CovariationIntegral
public import Kallenberg.Internal.Semimartingales.SemimartingaleIntegralExistence
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.CovariationIncrementSums
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities
public import Kallenberg.Internal.Semimartingales.IncreasingIntegrals
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths
public import Kallenberg.Internal.StochasticCalculus.IntegralReduction

/-! # The integral of step processes, and bilinearity

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalMartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Elementary inequalities and path measure comparisons -/

/-- The elementary inequality `2 x y ≤ x² + y²` for extended nonnegative reals. -/
private lemma two_mul_le_sq_add (x y : ℝ≥0∞) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  rcases eq_or_ne x ⊤ with hx | hx
  · subst hx; simp
  rcases eq_or_ne y ⊤ with hy | hy
  · subst hy; simp
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  have h : (2 : ℝ) * (x : ℝ) * (y : ℝ) ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((x : ℝ) - (y : ℝ))]
  exact_mod_cast h

/-- The elementary inequality `(x + y)² ≤ 2 x² + 2 y²` for extended nonnegative reals. -/
private lemma add_sq_le_two_mul_sq (x y : ℝ≥0∞) :
    (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  calc (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring
    _ ≤ x ^ 2 + (x ^ 2 + y ^ 2) + y ^ 2 := by
        gcongr
        exact two_mul_le_sq_add x y
    _ = 2 * x ^ 2 + 2 * y ^ 2 := by ring

/-- Twice the square of the infinity norm of a real number. -/
private lemma two_mul_enorm_sq (c : ℝ) :
    (2 : ℝ≥0∞) * ‖c‖ₑ ^ 2 = ENNReal.ofReal (2 * c ^ 2) := by
  rw [enorm_sq_eq_ofReal_sq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]

/-- Multiplying an integrand by a constant preserves integrability for its variation measure. -/
private lemma integrableOn_pathVariationMeasure_const_mul {x : ℝ≥0 → ℝ} {V : ℝ≥0 → ℝ} {c : ℝ} {t : ℝ≥0}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hVmeas : Measurable V)
    (hfin : ∫⁻ s in Set.Ioc 0 t, ‖V s ‖ₑ ∂pathVariationMeasure x < ∞) :
    IntegrableOn V (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ c * x s) := by
  rw [pathVariationMeasure_const_mul c hx hrc]
  refine integrableOn_of_lintegral_lt_top hVmeas ?_
  rw [setLIntegral_smul_measure]
  simpa [smul_eq_mul] using ENNReal.mul_lt_top (enorm_lt_top (x := c)) hfin

/-! ### Measurability of suprema of increasing integrals -/

/-- For a predictable process `V`, an optional covariation `Q`, a stopping time `τ` and `k : ℕ`, the
supremum `ω ↦ ⨆_{t ≤ τ(ω)} ((|V|^k · Q)_t)^{1/2}` is almost everywhere measurable. -/
private lemma aemeasurable_iSup_increasingIntegral_rpow {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ} (hQ : IsOptionalCovariation 𝓕 P M M Q)
    {V : ℝ≥0 → Ω → ℝ} (hVpred : IsPredictableProcess 𝓕 P V) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (k : ℕ) :
    AEMeasurable (fun ω => ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ k) Q t ω ^ (1 / 2 : ℝ)) P := by
  have hMsemi : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hQ).1
  obtain ⟨hQad, hQcad, hQzero, -⟩ :=
    (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hMsemi).2.2 Q hQ
  have hQrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Q t ω :=
    hQcad.mono fun ω h ↦ h.isRightContinuous
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω :=
    ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
  have hQgood : ∀ᵐ ω ∂P, Q 0 ω = 0 ∧ Monotone fun t ↦ Q t ω := by
    filter_upwards [hQzero, hQmono] with ω h0 hm
    exact ⟨h0, hm⟩
  obtain ⟨Q'', hQ''inc, hQQ''⟩ :=
    (exists_isRightContinuous_indistinguishable h𝓕 hQad hQrc).2 hQgood
  obtain ⟨V', hV'strong, hVV'⟩ := hVpred
  have hV'prog : IsStronglyProgressive 𝓕 V' := hV'strong.isStronglyProgressive
  have hV'm : Measurable (Function.uncurry V') := IsStronglyProgressive.measurable_uncurry hV'prog
  have hfmeas : Measurable (Function.uncurry fun (ω : Ω) (s : ℝ≥0) ↦ ‖V' s ω‖ₑ ^ k) := by
    change Measurable fun p : Ω × ℝ≥0 ↦ ‖V' p.2 p.1‖ₑ ^ k
    exact (hV'm.comp measurable_swap).enorm.pow_const k
  let f : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ ‖V' s ω‖ₑ ^ k
  have hstop : IsIncreasingProcess 𝓕 (stoppedProcess Q'' τ) := by
    have hQ''prog : IsStronglyProgressive 𝓕 Q'' :=
      isStronglyProgressive_of_isRightContinuous
        (fun t ↦ (hQ''inc.adapted t).stronglyMeasurable) hQ''inc.isRightContinuous
    have hstopStrong : StronglyAdapted 𝓕 (stoppedProcess Q'' τ) :=
      hQ''prog.stronglyAdapted_stoppedProcess hτ
    refine
      { adapted := fun t ↦ (hstopStrong t).measurable
        zero := fun ω ↦ ?_
        mono := fun ω ↦ monotone_stoppedProcess (hQ''inc.mono ω)
        isRightContinuous := fun ω ↦ isRightContinuous_stoppedProcess (hQ''inc.isRightContinuous ω) τ }
    rw [stoppedProcess_zero_time, hQ''inc.zero ω]
  let κ : Ω → Measure ℝ≥0 := fun ω => pathMeasure (fun t ↦ stoppedProcess Q'' τ t ω)
  have hκmeas : Measurable κ :=
    ((Kallenberg.Internal.Compensator.isTimeRandomMeasure_pathMeasure_and_massProcess (𝓕 := 𝓕)).1
      (stoppedProcess Q'' τ) hstop).1.measurable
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
    change pathMeasure (fun t ↦ stoppedProcess Q'' τ t ω) (Set.Ioc 0 (k : ℝ≥0)) < ⊤
    have hmono := monotone_stoppedProcess (τ := τ) (hQ''inc.mono ω)
    have hrc := isRightContinuous_stoppedProcess (hQ''inc.isRightContinuous ω) τ
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hmono hrc).1 0 (k : ℝ≥0)]
    exact ENNReal.ofReal_lt_top
  let J : ℕ → Ω → ℝ≥0∞ := fun k ω => increasingIntegral f (stoppedProcess Q'' τ) k ω
  have hJmeas (k : ℕ) : Measurable (J k) := by
    have hEq : J k = fun ω => ∫⁻ s, f s ω ∂κk k ω := by
      funext ω
      simp only [J, f, increasingIntegral, κk, κ]
    rw [hEq]
    exact measurable_lintegral_of_forall_isFiniteMeasure (hκkmeas k) (hκkfin k)
      (f := fun ω s ↦ f s ω) hfmeas
  let S'' : Ω → ℝ≥0∞ := fun ω =>
    ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω), increasingIntegral f Q'' t ω
  have hS''eq : S'' = fun ω => ⨆ k : ℕ, J k ω := by
    funext ω
    have hfmono : ∀ {s t : ℝ≥0}, s ≤ t →
        increasingIntegral f Q'' s ω ≤ increasingIntegral f Q'' t ω :=
      fun hst => increasingIntegral_mono_time hst
    cases hτω : τ ω with
    | top =>
      have hstop (t : ℝ≥0) : stoppedProcess Q'' τ t ω = Q'' t ω :=
        stoppedProcess_eq_of_le (by rw [hτω]; exact le_top)
      have hJ (k : ℕ) : J k ω = increasingIntegral f Q'' (k : ℝ≥0) ω := by
        simp only [J, increasingIntegral, hstop]
      have hL : (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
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
          τ (hQ''inc.mono ω) (hQ''inc.isRightContinuous ω) (hQ''inc.zero ω) (k : ℝ≥0)
        dsimp only [J]
        rw [h]
        simp only [hτω, untopA_min_coe]
      have hL : (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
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
  have hSeq : (fun ω => ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ k) Q t ω ^ (1 / 2 : ℝ)) =ᵐ[P]
      fun ω => S'' ω ^ (1 / 2 : ℝ) := by
    filter_upwards [hVV', hQQ''] with ω hVω hQω
    have hF : ∀ t : ℝ≥0, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ k) Q t ω =
        increasingIntegral f Q'' t ω := by
      intro t
      simp only [increasingIntegral, f]
      have hpm : pathMeasure (fun s ↦ Q s ω) = pathMeasure (fun s ↦ Q'' s ω) := by
        congr 1
        funext s
        exact hQω s
      rw [hpm]
      apply lintegral_congr
      intro s
      rw [hVω s]
    calc
      (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
          increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ k) Q t ω ^ (1 / 2 : ℝ)) =
          ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
            increasingIntegral f Q'' t ω ^ (1 / 2 : ℝ) := by
        refine iSup_congr fun t => iSup_congr fun ht => ?_
        rw [hF t]
      _ = (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω),
            increasingIntegral f Q'' t ω) ^ (1 / 2 : ℝ) := by
        exact iSup_iSup_rpow_half (P := fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0) ≤ τ ω)
          (fun t => increasingIntegral f Q'' t ω)
      _ = S'' ω ^ (1 / 2 : ℝ) := rfl
  exact hrpowmeas.aemeasurable.congr hSeq.symm

/-! ### Closure of `L(M)` under linear combinations -/

/-- `L(M)` is closed under linear combinations of integrands. -/
private lemma isPredictableMartingaleIntegrand_linear {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M U V : ℝ≥0 → Ω → ℝ}
    (hU : IsPredictableMartingaleIntegrand 𝓕 P M U)
    (hV : IsPredictableMartingaleIntegrand 𝓕 P M V) (a b : ℝ) :
    IsPredictableMartingaleIntegrand 𝓕 P M (fun t ω ↦ a * U t ω + b * V t ω) := by
  obtain ⟨hUpred, Q, hQ, τU, hτU, hUfin⟩ := hU
  obtain ⟨hVpred, Q', hQ', τV, hτV, hVfin⟩ := hV
  have hMsemi : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hQ).1
  have hQQ' : Indistinguishable P Q Q' :=
    (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hMsemi).2.1 Q Q' hQ hQ'
  have hVfinQ : ∀ n, ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τV n ω),
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ) ∂P < ∞ := by
    intro n
    have hEq : (fun ω ↦ ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τV n ω),
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ)) =ᵐ[P]
        fun ω ↦ ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τV n ω),
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q' t ω ^ (1 / 2 : ℝ) := by
      filter_upwards [(pathMeasure_congr_of_indistinguishable hQQ').1] with ω hω
      refine iSup_congr fun t => iSup_congr fun ht => ?_
      congr 1
      simp only [increasingIntegral]
      rw [hω]
    rw [lintegral_congr_ae hEq]
    exact hVfin n
  have hWpred : IsPredictableProcess 𝓕 P (fun t ω ↦ a * U t ω + b * V t ω) :=
    isPredictableProcess_add (isPredictableProcess_const_mul a hUpred)
      (isPredictableProcess_const_mul b hVpred)
  refine ⟨hWpred, Q, hQ, min τU τV, hτU.min hτV, fun n => ?_⟩
  let fU : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ ‖U s ω‖ₑ ^ 2
  let fV : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ ‖V s ω‖ₑ ^ 2
  let fW : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ ‖a * U s ω + b * V s ω‖ₑ ^ 2
  let dU : ℝ≥0∞ := (ENNReal.ofReal (2 * a ^ 2)) ^ (1 / 2 : ℝ)
  let dV : ℝ≥0∞ := (ENNReal.ofReal (2 * b ^ 2)) ^ (1 / 2 : ℝ)
  let AU : Ω → ℝ≥0∞ := fun ω =>
    ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τU n ω), increasingIntegral fU Q t ω ^ (1 / 2 : ℝ)
  let AV : Ω → ℝ≥0∞ := fun ω =>
    ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τV n ω), increasingIntegral fV Q t ω ^ (1 / 2 : ℝ)
  have hWsq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      increasingIntegral fW Q t ω ≤
        ENNReal.ofReal (2 * a ^ 2) * increasingIntegral fU Q t ω +
          ENNReal.ofReal (2 * b ^ 2) * increasingIntegral fV Q t ω := by
    filter_upwards [ae_measurable_path_of_isPredictableProcess hUpred,
      ae_measurable_path_of_isPredictableProcess hVpred] with ω hUω hVω t
    have hpoint (s : ℝ≥0) :
        ‖a * U s ω + b * V s ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (2 * a ^ 2) * ‖U s ω‖ₑ ^ 2 +
            ENNReal.ofReal (2 * b ^ 2) * ‖V s ω‖ₑ ^ 2 := by
      calc
        ‖a * U s ω + b * V s ω‖ₑ ^ 2
            ≤ (‖a‖ₑ * ‖U s ω‖ₑ + ‖b‖ₑ * ‖V s ω‖ₑ) ^ 2 := by
              gcongr
              calc
                ‖a * U s ω + b * V s ω‖ₑ ≤ ‖a * U s ω‖ₑ + ‖b * V s ω‖ₑ := enorm_add_le _ _
                _ = ‖a‖ₑ * ‖U s ω‖ₑ + ‖b‖ₑ * ‖V s ω‖ₑ := by rw [enorm_mul, enorm_mul]
        _ ≤ 2 * (‖a‖ₑ * ‖U s ω‖ₑ) ^ 2 + 2 * (‖b‖ₑ * ‖V s ω‖ₑ) ^ 2 :=
              add_sq_le_two_mul_sq _ _
        _ = ENNReal.ofReal (2 * a ^ 2) * ‖U s ω‖ₑ ^ 2 +
              ENNReal.ofReal (2 * b ^ 2) * ‖V s ω‖ₑ ^ 2 := by
              have h2a : 2 * (‖a‖ₑ * ‖U s ω‖ₑ) ^ 2 =
                  ENNReal.ofReal (2 * a ^ 2) * ‖U s ω‖ₑ ^ 2 := by
                rw [mul_pow, ← mul_assoc, two_mul_enorm_sq a]
              have h2b : 2 * (‖b‖ₑ * ‖V s ω‖ₑ) ^ 2 =
                  ENNReal.ofReal (2 * b ^ 2) * ‖V s ω‖ₑ ^ 2 := by
                rw [mul_pow, ← mul_assoc, two_mul_enorm_sq b]
              rw [h2a, h2b]
    simp only [increasingIntegral, fW, fU, fV]
    refine (lintegral_mono fun s => hpoint s).trans_eq ?_
    have hmeasU : Measurable fun s : ℝ≥0 => ENNReal.ofReal (2 * a ^ 2) * ‖U s ω‖ₑ ^ 2 :=
      (hUω.enorm.pow_const 2).const_mul _
    rw [lintegral_add_left hmeasU, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsqrt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      increasingIntegral fW Q t ω ^ (1 / 2 : ℝ) ≤
        dU * increasingIntegral fU Q t ω ^ (1 / 2 : ℝ) +
          dV * increasingIntegral fV Q t ω ^ (1 / 2 : ℝ) := by
    filter_upwards [hWsq] with ω hWω t
    have h1 := ENNReal.rpow_le_rpow (hWω t) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := ENNReal.rpow_add_le_add_rpow
      (ENNReal.ofReal (2 * a ^ 2) * increasingIntegral fU Q t ω)
      (ENNReal.ofReal (2 * b ^ 2) * increasingIntegral fV Q t ω)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    refine h1.trans (h2.trans ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsup_bound : ∀ᵐ ω ∂P,
      (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ (min τU τV) n ω),
        increasingIntegral fW Q t ω ^ (1 / 2 : ℝ)) ≤ dU * AU ω + dV * AV ω := by
    filter_upwards [hsqrt] with ω hω
    refine iSup_le fun t => iSup_le fun ht => ?_
    have htU : (t : WithTop ℝ≥0) ≤ τU n ω := ht.trans (min_le_left _ _)
    have htV : (t : WithTop ℝ≥0) ≤ τV n ω := ht.trans (min_le_right _ _)
    refine (hω t).trans ?_
    gcongr
    · exact le_iSup_of_le t (le_iSup_of_le htU le_rfl)
    · exact le_iSup_of_le t (le_iSup_of_le htV le_rfl)
  have hAUmeas : AEMeasurable AU P :=
    aemeasurable_iSup_increasingIntegral_rpow h𝓕 hQ hUpred (hτU.isStoppingTime n) 2
  have hAVmeas : AEMeasurable AV P :=
    aemeasurable_iSup_increasingIntegral_rpow h𝓕 hQ hVpred (hτV.isStoppingTime n) 2
  have hdU_lt : dU < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hdV_lt : dV < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hfinite : ∫⁻ ω, (dU * AU ω + dV * AV ω) ∂P < ∞ := by
    rw [lintegral_add_left' (hAUmeas.const_mul dU),
      lintegral_const_mul' _ _ hdU_lt.ne, lintegral_const_mul' _ _ hdV_lt.ne]
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top hdU_lt (hUfin n), ENNReal.mul_lt_top hdV_lt (hVfinQ n)⟩
  exact lt_of_le_of_lt (lintegral_mono_ae hsup_bound) hfinite

/-- If `V` is in `L(M)` and in `L(N)`, it is in `L(a M + b N)`. -/
private lemma isPredictableMartingaleIntegrand_linear_integrator {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hVM : IsPredictableMartingaleIntegrand 𝓕 P M V)
    (hVN : IsPredictableMartingaleIntegrand 𝓕 P N V) (a b : ℝ) :
    IsPredictableMartingaleIntegrand 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) V := by
  obtain ⟨hVpred, Q, hQ, τQ, hτQ, hQfin⟩ := hVM
  obtain ⟨-, R, hR, τR, hτR, hRfin⟩ := hVN
  have hMsemi : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hQ).1
  have hNsemi : IsSemimartingale 𝓕 P N := (isSemimartingale_of_isOptionalCovariation hR).1
  obtain ⟨C, hC⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hNsemi).1
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ a * M t ω + b * N t ω
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ a * M t ω + (-b) * N t ω
  let S : ℝ≥0 → Ω → ℝ := fun t ω ↦ a * (a * Q t ω + b * C t ω) + b * (a * C t ω + b * R t ω)
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ a * (a * Q t ω + -b * C t ω) + -b * (a * C t ω + -b * R t ω)
  have hS : IsOptionalCovariation 𝓕 P X X S := isOptionalCovariation_self_linear h𝓕 hQ hR hC a b
  have hD : IsOptionalCovariation 𝓕 P Y Y D := isOptionalCovariation_self_linear h𝓕 hQ hR hC a (-b)
  refine ⟨hVpred, S, hS, min τQ τR, hτQ.min hτR, fun n => ?_⟩
  let fV : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ ‖V s ω‖ₑ ^ 2
  let dQ : ℝ≥0∞ := (ENNReal.ofReal (2 * a ^ 2)) ^ (1 / 2 : ℝ)
  let dR : ℝ≥0∞ := (ENNReal.ofReal (2 * b ^ 2)) ^ (1 / 2 : ℝ)
  let AQ : Ω → ℝ≥0∞ := fun ω =>
    ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τQ n ω), increasingIntegral fV Q t ω ^ (1 / 2 : ℝ)
  let AR : Ω → ℝ≥0∞ := fun ω =>
    ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τR n ω), increasingIntegral fV R t ω ^ (1 / 2 : ℝ)
  have hQdata := (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hMsemi).2.2 Q hQ
  have hRdata := (exists_isOptionalCovariation_and_unique h𝓕 hNsemi hNsemi).2.2 R hR
  have hmeasure_le : ∀ᵐ ω ∂P, pathMeasure (fun t ↦ S t ω) ≤
      ENNReal.ofReal (2 * a ^ 2) • pathMeasure (fun t ↦ Q t ω) +
        ENNReal.ofReal (2 * b ^ 2) • pathMeasure (fun t ↦ R t ω) := by
    filter_upwards [ae_monotone_of_isOptionalCovariation_self h𝓕 hQ, hQdata.2.1,
      ae_monotone_of_isOptionalCovariation_self h𝓕 hR, hRdata.2.1,
      ae_monotone_of_isOptionalCovariation_self h𝓕 hS, ae_isCadlag_of_isOptionalCovariation h𝓕 hS,
      ae_monotone_of_isOptionalCovariation_self h𝓕 hD, ae_isCadlag_of_isOptionalCovariation h𝓕 hD]
      with ω hQm hQc hRm hRc hSm hSc hDm hDc
    have hQrc : IsRightContinuous fun t ↦ Q t ω := hQc.isRightContinuous
    have hRrc : IsRightContinuous fun t ↦ R t ω := hRc.isRightContinuous
    have hSrc : IsRightContinuous fun t ↦ S t ω := hSc.isRightContinuous
    have hDrc : IsRightContinuous fun t ↦ D t ω := hDc.isRightContinuous
    have ha : 0 ≤ 2 * a ^ 2 := by positivity
    have hb : 0 ≤ 2 * b ^ 2 := by positivity
    have hAqmono : Monotone fun t ↦ 2 * a ^ 2 * Q t ω :=
      fun s t hst => mul_le_mul_of_nonneg_left (hQm hst) ha
    have hAqrc : IsRightContinuous fun t ↦ 2 * a ^ 2 * Q t ω :=
      hQrc.const_smul (2 * a ^ 2)
    have hArmono : Monotone fun t ↦ 2 * b ^ 2 * R t ω :=
      fun s t hst => mul_le_mul_of_nonneg_left (hRm hst) hb
    have hArrc : IsRightContinuous fun t ↦ 2 * b ^ 2 * R t ω :=
      hRrc.const_smul (2 * b ^ 2)
    have e2 := pathMeasure_add hAqmono hAqrc hArmono hArrc
    rw [pathMeasure_const_mul hQm hQrc ha, pathMeasure_const_mul hRm hRrc hb] at e2
    calc
      pathMeasure (fun t ↦ S t ω) ≤
          pathMeasure (fun t ↦ S t ω) + pathMeasure (fun t ↦ D t ω) := Measure.le_add_right le_rfl
      _ = pathMeasure (fun t ↦ S t ω + D t ω) := (pathMeasure_add hSm hSrc hDm hDrc).symm
      _ = pathMeasure (fun t ↦ 2 * a ^ 2 * Q t ω + 2 * b ^ 2 * R t ω) := by
          congr 1
          funext t
          dsimp only [S, D]
          ring
      _ = ENNReal.ofReal (2 * a ^ 2) • pathMeasure (fun t ↦ Q t ω) +
            ENNReal.ofReal (2 * b ^ 2) • pathMeasure (fun t ↦ R t ω) := e2
  have hInc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      increasingIntegral fV S t ω ≤
        ENNReal.ofReal (2 * a ^ 2) * increasingIntegral fV Q t ω +
          ENNReal.ofReal (2 * b ^ 2) * increasingIntegral fV R t ω := by
    filter_upwards [hmeasure_le] with ω hle t
    simp only [increasingIntegral]
    refine (lintegral_mono' (Measure.restrict_mono_measure hle (Set.Ioc 0 t)) le_rfl).trans_eq ?_
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    simp only [smul_eq_mul]
  have hsqrt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      increasingIntegral fV S t ω ^ (1 / 2 : ℝ) ≤
        dQ * increasingIntegral fV Q t ω ^ (1 / 2 : ℝ) +
          dR * increasingIntegral fV R t ω ^ (1 / 2 : ℝ) := by
    filter_upwards [hInc] with ω hω t
    have h1 := ENNReal.rpow_le_rpow (hω t) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := ENNReal.rpow_add_le_add_rpow
      (ENNReal.ofReal (2 * a ^ 2) * increasingIntegral fV Q t ω)
      (ENNReal.ofReal (2 * b ^ 2) * increasingIntegral fV R t ω)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    refine h1.trans (h2.trans ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsup_bound : ∀ᵐ ω ∂P,
      (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ (min τQ τR) n ω),
        increasingIntegral fV S t ω ^ (1 / 2 : ℝ)) ≤ dQ * AQ ω + dR * AR ω := by
    filter_upwards [hsqrt] with ω hω
    refine iSup_le fun t => iSup_le fun ht => ?_
    have htQ : (t : WithTop ℝ≥0) ≤ τQ n ω := ht.trans (min_le_left _ _)
    have htR : (t : WithTop ℝ≥0) ≤ τR n ω := ht.trans (min_le_right _ _)
    refine (hω t).trans ?_
    gcongr
    · exact le_iSup_of_le t (le_iSup_of_le htQ le_rfl)
    · exact le_iSup_of_le t (le_iSup_of_le htR le_rfl)
  have hAQmeas : AEMeasurable AQ P :=
    aemeasurable_iSup_increasingIntegral_rpow h𝓕 hQ hVpred (hτQ.isStoppingTime n) 2
  have hARmeas : AEMeasurable AR P :=
    aemeasurable_iSup_increasingIntegral_rpow h𝓕 hR hVpred (hτR.isStoppingTime n) 2
  have hdQ_lt : dQ < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hdR_lt : dR < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hfinite : ∫⁻ ω, (dQ * AQ ω + dR * AR ω) ∂P < ∞ := by
    rw [lintegral_add_left' (hAQmeas.const_mul dQ),
      lintegral_const_mul' _ _ hdQ_lt.ne, lintegral_const_mul' _ _ hdR_lt.ne]
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top hdQ_lt (hQfin n), ENNReal.mul_lt_top hdR_lt (hRfin n)⟩
  exact lt_of_le_of_lt (lintegral_mono_ae hsup_bound) hfinite

/-! ### Comparison with the integral of Theorem 20.4 and step processes -/

/-- Step for [kallenberg2021], Theorem 20.13: for a regular local martingale `M`, an integral
`V · M` in the sense of Theorem 20.4 (where `V` is locally bounded and predictable) is an integral
in the sense of Theorem 20.13. -/
theorem isLocalMartingaleIntegral_of_isPredictableIntegral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hI : IsPredictableIntegral 𝓕 P M V I) :
    IsLocalMartingaleIntegral 𝓕 P M V I := by
  have hV := hI.1
  have hIdecomp := hI
  obtain ⟨-, M', A', I', hdec, -, -⟩ := hIdecomp
  have hMsemi : IsSemimartingale 𝓕 P M := ⟨M', A', hdec⟩
  have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := by
    filter_upwards [hdec.indistinguishable, hdec.isCadlag_martingale, hdec.isCadlag_variation] with ω h1 h2 h3
    rw [show (fun t ↦ M t ω) = fun t ↦ M' t ω + A' t ω from funext h1]
    exact h2.add h3
  have hIloc : IsLocalMartingale 𝓕 P I := isLocalMartingale_predictableIntegral h𝓕 hM hI
  have hIsemi : IsSemimartingale 𝓕 P I :=
    ((exists_isPredictableIntegral_and_unique h𝓕 hMsemi hV).2.2 I hI).1
  have hIzero : ∀ᵐ ω ∂P, I 0 ω = 0 :=
    ((exists_isPredictableIntegral_and_unique h𝓕 hMsemi hV).2.2 I hI).2
  obtain ⟨Q, hQ⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hMsemi).1
  have hVint : IsPredictableMartingaleIntegrand 𝓕 P M V :=
    (isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable h𝓕 hM hQ V).2.1 hV
  refine
    { integrator := hM
      isCadlag_integrator := hMcad
      integrand := hVint
      isLocalMartingale := hIloc
      isCadlag := ae_isCadlag_of_isSemimartingale hIsemi
      zero := hIzero
      isOptionalCovariation := fun N C hN _ hC =>
        isOptionalCovariation_predictableIntegral h𝓕 hI hC }

/-- [kallenberg2021], Theorem 20.13: the integral `V · M` extends the elementary integral. This
holds for all step processes, and in particular for those of the class `𝓔`. -/
theorem isLocalMartingaleIntegral_stepProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (V : StepProcess 𝓕) :
    IsLocalMartingaleIntegral 𝓕 P M V.toProcess (V.integral M) := by
  have hMsemi : IsSemimartingale 𝓕 P M :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hM hcad
  exact isLocalMartingaleIntegral_of_isPredictableIntegral h𝓕 hM
    (isPredictableIntegral_stepProcess h𝓕 hMsemi V).2

/-! ### Bilinearity of the martingale integral -/

/-- Linearity of the martingale integral in its integrand. -/
private lemma isLocalMartingaleIntegral_linear_integrand {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M U V I J : ℝ≥0 → Ω → ℝ}
    (hI : IsLocalMartingaleIntegral 𝓕 P M U I) (hJ : IsLocalMartingaleIntegral 𝓕 P M V J)
    (a b : ℝ) :
    IsLocalMartingaleIntegral 𝓕 P M (fun t ω ↦ a * U t ω + b * V t ω)
      (fun t ω ↦ a * I t ω + b * J t ω) := by
  have hrcI : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ a * I t ω := by
    filter_upwards [hI.isCadlag] with ω h
    exact h.isRightContinuous.continuous_comp
      (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ a * z)
  have hrcJ : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ b * J t ω := by
    filter_upwards [hJ.isCadlag] with ω h
    exact h.isRightContinuous.continuous_comp
      (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ b * z)
  have hImart : IsLocalMartingale 𝓕 P (fun t ω ↦ a * I t ω) :=
    IsLocalMartingale.const_mul hI.isLocalMartingale a
  have hJmart : IsLocalMartingale 𝓕 P (fun t ω ↦ b * J t ω) :=
    IsLocalMartingale.const_mul hJ.isLocalMartingale b
  have hsum_mart : IsLocalMartingale 𝓕 P (fun t ω ↦ a * I t ω + b * J t ω) :=
    IsLocalMartingale.add h𝓕 hImart hJmart hrcI hrcJ
  have hsum_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ a * I t ω + b * J t ω := by
    filter_upwards [hI.isCadlag, hJ.isCadlag] with ω h1 h2
    have h1' : IsCadlag fun t : ℝ≥0 ↦ a * I t ω :=
      h1.continuous_comp (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ a * z)
    have h2' : IsCadlag fun t : ℝ≥0 ↦ b * J t ω :=
      h2.continuous_comp (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ b * z)
    exact h1'.fun_add h2'
  have hsum_zero : ∀ᵐ ω ∂P, (fun t ω ↦ a * I t ω + b * J t ω) 0 ω = 0 := by
    filter_upwards [hI.zero, hJ.zero] with ω h1 h2
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  refine
    { integrator := hI.integrator
      isCadlag_integrator := hI.isCadlag_integrator
      integrand := isPredictableMartingaleIntegrand_linear h𝓕 hI.integrand hJ.integrand a b
      isLocalMartingale := hsum_mart
      isCadlag := hsum_cad
      zero := hsum_zero
      isOptionalCovariation := ?_ }
  intro L C hL hLcad hC
  have hMsemi : IsSemimartingale 𝓕 P M :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hI.integrator hI.isCadlag_integrator
  have hLsemi : IsSemimartingale 𝓕 P L :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 L hL hLcad
  have h1 : IsOptionalCovariation 𝓕 P I L (finiteVariationIntegral U C) :=
    hI.isOptionalCovariation L C hL hLcad hC
  have h2 : IsOptionalCovariation 𝓕 P J L (finiteVariationIntegral V C) :=
    hJ.isOptionalCovariation L C hL hLcad hC
  have hlin : IsOptionalCovariation 𝓕 P (fun t ω ↦ a * I t ω + b * J t ω) L
      (fun t ω ↦ a * finiteVariationIntegral U C t ω + b * finiteVariationIntegral V C t ω) :=
    isOptionalCovariation_linear h𝓕 h1 h2 a b
  have hCdata := (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hLsemi).2.2 C hC
  have hind : Indistinguishable P
      (fun t ω ↦ a * finiteVariationIntegral U C t ω + b * finiteVariationIntegral V C t ω)
      (finiteVariationIntegral (fun t ω ↦ a * U t ω + b * V t ω) C) := by
    filter_upwards [hCdata.2.2.2, hCdata.2.1,
      ae_lintegral_enorm_optionalCovariation_lt_top h𝓕 hI.integrator hI.integrand hC,
      ae_lintegral_enorm_optionalCovariation_lt_top h𝓕 hI.integrator hJ.integrand hC,
      ae_measurable_path_of_isPredictableProcess hI.integrand.isPredictableProcess,
      ae_measurable_path_of_isPredictableProcess hJ.integrand.isPredictableProcess]
      with ω hCvar hCcad hUfin hVfin hUmeas hVmeas t
    have hCrc : IsRightContinuous fun s ↦ C s ω := hCcad.isRightContinuous
    have hUint : IntegrableOn (fun s ↦ U s ω) (Set.Ioc 0 t)
        (pathVariationMeasure fun s ↦ C s ω) :=
      integrableOn_of_lintegral_lt_top hUmeas (hUfin t)
    have hVint : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
        (pathVariationMeasure fun s ↦ C s ω) :=
      integrableOn_of_lintegral_lt_top hVmeas (hVfin t)
    simp only [finiteVariationIntegral]
    rw [pathIntegral_add hCvar hCrc (hUint.const_mul a) (hVint.const_mul b),
      pathIntegral_const_mul a (fun s ↦ U s ω) (fun s ↦ C s ω) t,
      pathIntegral_const_mul b (fun s ↦ V s ω) (fun s ↦ C s ω) t]
  exact IsOptionalCovariation.congr h𝓕 hlin (.refl P _) (.refl P L) hind

/-- Linearity of the martingale integral in its integrator. -/
private lemma isLocalMartingaleIntegral_linear_integrator {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M N V J K : ℝ≥0 → Ω → ℝ}
    (hJ : IsLocalMartingaleIntegral 𝓕 P M V J) (hK : IsLocalMartingaleIntegral 𝓕 P N V K)
    (a b : ℝ) :
    IsLocalMartingaleIntegral 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) V
      (fun t ω ↦ a * J t ω + b * K t ω) := by
  have hrc_aM : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ a * M t ω := by
    filter_upwards [hJ.isCadlag_integrator] with ω h
    exact h.isRightContinuous.continuous_comp
      (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ a * z)
  have hrc_bN : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ b * N t ω := by
    filter_upwards [hK.isCadlag_integrator] with ω h
    exact h.isRightContinuous.continuous_comp
      (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ b * z)
  have hXmart : IsLocalMartingale 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) :=
    IsLocalMartingale.add h𝓕 (IsLocalMartingale.const_mul hJ.integrator a)
      (IsLocalMartingale.const_mul hK.integrator b) hrc_aM hrc_bN
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ a * M t ω + b * N t ω := by
    filter_upwards [hJ.isCadlag_integrator, hK.isCadlag_integrator] with ω hM hN
    have h1 : IsCadlag fun t : ℝ≥0 ↦ a * M t ω :=
      hM.continuous_comp (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ a * z)
    have h2 : IsCadlag fun t : ℝ≥0 ↦ b * N t ω :=
      hN.continuous_comp (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ b * z)
    exact h1.fun_add h2
  have hVX : IsPredictableMartingaleIntegrand 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) V :=
    isPredictableMartingaleIntegrand_linear_integrator h𝓕 hJ.integrand hK.integrand a b
  have hrc_aJ : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ a * J t ω := by
    filter_upwards [hJ.isCadlag] with ω h
    exact h.isRightContinuous.continuous_comp
      (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ a * z)
  have hrc_bK : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ b * K t ω := by
    filter_upwards [hK.isCadlag] with ω h
    exact h.isRightContinuous.continuous_comp
      (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ b * z)
  have hImart : IsLocalMartingale 𝓕 P (fun t ω ↦ a * J t ω + b * K t ω) :=
    IsLocalMartingale.add h𝓕 (IsLocalMartingale.const_mul hJ.isLocalMartingale a)
      (IsLocalMartingale.const_mul hK.isLocalMartingale b) hrc_aJ hrc_bK
  have hIcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ a * J t ω + b * K t ω := by
    filter_upwards [hJ.isCadlag, hK.isCadlag] with ω h1 h2
    have h1' : IsCadlag fun t : ℝ≥0 ↦ a * J t ω :=
      h1.continuous_comp (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ a * z)
    have h2' : IsCadlag fun t : ℝ≥0 ↦ b * K t ω :=
      h2.continuous_comp (continuous_const.mul continuous_id : Continuous fun z : ℝ ↦ b * z)
    exact h1'.fun_add h2'
  have hIzero : ∀ᵐ ω ∂P, (fun t ω ↦ a * J t ω + b * K t ω) 0 ω = 0 := by
    filter_upwards [hJ.zero, hK.zero] with ω h1 h2
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  refine
    { integrator := hXmart
      isCadlag_integrator := hXcad
      integrand := hVX
      isLocalMartingale := hImart
      isCadlag := hIcad
      zero := hIzero
      isOptionalCovariation := ?_ }
  intro L C hL hLcad hC
  have hMsem : IsSemimartingale 𝓕 P M :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hJ.integrator hJ.isCadlag_integrator
  have hNsem : IsSemimartingale 𝓕 P N :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 N hK.integrator hK.isCadlag_integrator
  have hLsemi : IsSemimartingale 𝓕 P L :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 L hL hLcad
  have hXsem : IsSemimartingale 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 _ hXmart hXcad
  obtain ⟨C1, hC1⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hMsem hLsemi).1
  obtain ⟨C2, hC2⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hNsem hLsemi).1
  have hJ1 : IsOptionalCovariation 𝓕 P J L (finiteVariationIntegral V C1) :=
    hJ.isOptionalCovariation L C1 hL hLcad hC1
  have hK1 : IsOptionalCovariation 𝓕 P K L (finiteVariationIntegral V C2) :=
    hK.isOptionalCovariation L C2 hL hLcad hC2
  have hlin : IsOptionalCovariation 𝓕 P (fun t ω ↦ a * J t ω + b * K t ω) L
      (fun t ω ↦ a * finiteVariationIntegral V C1 t ω + b * finiteVariationIntegral V C2 t ω) :=
    isOptionalCovariation_linear h𝓕 hJ1 hK1 a b
  have hCsemi : IsOptionalCovariation 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) L
      (fun t ω ↦ a * C1 t ω + b * C2 t ω) :=
    isOptionalCovariation_linear h𝓕 hC1 hC2 a b
  have hCind : Indistinguishable P C (fun t ω ↦ a * C1 t ω + b * C2 t ω) :=
    (exists_isOptionalCovariation_and_unique h𝓕 hXsem hLsemi).2.1 C _ hC hCsemi
  have hC1data := (exists_isOptionalCovariation_and_unique h𝓕 hMsem hLsemi).2.2 C1 hC1
  have hC2data := (exists_isOptionalCovariation_and_unique h𝓕 hNsem hLsemi).2.2 C2 hC2
  have hind : Indistinguishable P (finiteVariationIntegral V C)
      (fun t ω ↦ a * finiteVariationIntegral V C1 t ω + b * finiteVariationIntegral V C2 t ω) := by
    filter_upwards [hCind, hC1data.2.2.2, hC1data.2.1, hC2data.2.2.2, hC2data.2.1,
      ae_lintegral_enorm_optionalCovariation_lt_top h𝓕 hJ.integrator hJ.integrand hC1,
      ae_lintegral_enorm_optionalCovariation_lt_top h𝓕 hK.integrator hK.integrand hC2,
      ae_measurable_path_of_isPredictableProcess hJ.integrand.isPredictableProcess]
      with ω hCindω hC1var hC1cad hC2var hC2cad hVfin1 hVfin2 hVmeas t
    have hC1rc : IsRightContinuous fun s ↦ C1 s ω := hC1cad.isRightContinuous
    have hC2rc : IsRightContinuous fun s ↦ C2 s ω := hC2cad.isRightContinuous
    have hVx : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
        (pathVariationMeasure fun s ↦ a * C1 s ω) :=
      integrableOn_pathVariationMeasure_const_mul hC1var hC1rc hVmeas (hVfin1 t)
    have hVy : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
        (pathVariationMeasure fun s ↦ b * C2 s ω) :=
      integrableOn_pathVariationMeasure_const_mul hC2var hC2rc hVmeas (hVfin2 t)
    simp only [finiteVariationIntegral]
    have hCeq : (fun s ↦ C s ω) = fun s ↦ a * C1 s ω + b * C2 s ω := funext hCindω
    rw [hCeq]
    rw [pathIntegral_add_integrator (locallyBoundedVariationOn_const_mul hC1var a)
        (hC1rc.const_smul a) (locallyBoundedVariationOn_const_mul hC2var b) (hC2rc.const_smul b) hVx hVy,
      pathIntegral_const_mul_integrator a (fun s ↦ V s ω) hC1var hC1rc t,
      pathIntegral_const_mul_integrator b (fun s ↦ V s ω) hC2var hC2rc t]
  exact IsOptionalCovariation.congr h𝓕 hlin (.refl P _) (.refl P L) hind.symm

/-- [kallenberg2021], Theorem 20.13: the integral `V · M` is bilinear. In particular `a U + b V` is
in `L(M)`, and `V` is in `L(a M + b N)`. -/
theorem isLocalMartingaleIntegral_linear {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M N U V I J K : ℝ≥0 → Ω → ℝ}
    (hI : IsLocalMartingaleIntegral 𝓕 P M U I) (hJ : IsLocalMartingaleIntegral 𝓕 P M V J)
    (hK : IsLocalMartingaleIntegral 𝓕 P N V K) (a b : ℝ) :
    IsLocalMartingaleIntegral 𝓕 P M (fun t ω ↦ a * U t ω + b * V t ω) (fun t ω ↦ a * I t ω + b * J t ω) ∧
      IsLocalMartingaleIntegral 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) V fun t ω ↦ a * J t ω + b * K t ω :=
  ⟨isLocalMartingaleIntegral_linear_integrand h𝓕 hI hJ a b,
    isLocalMartingaleIntegral_linear_integrator h𝓕 hJ hK a b⟩

end Kallenberg.Internal.Semimartingales
