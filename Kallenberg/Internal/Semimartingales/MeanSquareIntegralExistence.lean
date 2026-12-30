/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.IntegralFoundations
public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.ElementaryProcessApproximation
public import Kallenberg.Internal.Semimartingales.MartingaleHilbertSpace
public import Kallenberg.Internal.Semimartingales.ElementaryMeanSquareIntegrals
public import Kallenberg.Internal.Semimartingales.SquareIntegrableIntegrands
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities
public import Kallenberg.Internal.Semimartingales.IncreasingIntegrals
public import Kallenberg.Internal.Semimartingales.LocalL2Martingales
public import Kallenberg.Internal.Semimartingales.LocalMartingales
public import Kallenberg.Internal.Semimartingales.MeanSquareIntegralRules

/-! # Existence of the integral of a local L²-martingale (Courrège, Kunita, Watanabe)

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Second moments and the predictable covariation -/

section Isometry

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

variable {𝓕 : Filtration ℝ≥0 m}

private lemma memLp_of_isL2BoundedMartingale {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedMartingale 𝓕 P M) (t : ℝ≥0) :
    MemLp (M t) 2 P :=
  memLp_iff.mpr (lt_of_le_of_lt (le_iSup (fun s ↦ eLpNorm (M s) 2 P) t) hM.bounded)

private lemma aemeasurable_totalSup_of_isL2BoundedMartingale {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedMartingale 𝓕 P M) :
    AEMeasurable (totalSup M) P :=
  aemeasurable_totalSup M (fun t ↦ ((hM.martingale.stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
    (hM.isCadlag.mono fun _ h ↦ h.isRightContinuous)

/-- A process of `𝓜²` is a local `L²`-martingale. -/
theorem isLocalL2Martingale_of_isL2BoundedMartingale {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedMartingale 𝓕 P M) :
    IsLocalL2Martingale 𝓕 P M := by
  refine ⟨hM.martingale.stronglyAdapted, fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun _ ↦ ?_⟩
  rwa [show stoppedProcess M (fun _ ↦ ⊤) = M from funext fun t ↦ funext fun ω ↦ stoppedProcess_eq_of_le le_top]

variable [IsProbabilityMeasure P]

/-- The supremum of a martingale of `𝓜²` is in `L²`. -/
private lemma lintegral_totalSup_sq_lt_top {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedMartingale 𝓕 P M) :
    ∫⁻ ω, totalSup M ω ^ 2 ∂P < ∞ := by
  have h := eLpNorm_two_sq (aemeasurable_totalSup_of_isL2BoundedMartingale hM).aestronglyMeasurable
  simp only [enorm_eq_self] at h
  rw [← h]
  exact ENNReal.pow_lt_top (lt_of_le_of_lt (eLpNorm_totalSup_le_two_mul_of_isL2BoundedMartingale hM)
    (ENNReal.mul_lt_top (by norm_num) hM.bounded))

private lemma lintegral_totalSup_sq_le {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedMartingale 𝓕 P M) {c : ℝ≥0∞}
    (hc : ∀ t, ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P ≤ c) : ∫⁻ ω, totalSup M ω ^ 2 ∂P ≤ 4 * c := by
  have h := eLpNorm_two_sq (aemeasurable_totalSup_of_isL2BoundedMartingale hM).aestronglyMeasurable
  simp only [enorm_eq_self] at h
  rw [← h]
  calc eLpNorm (totalSup M) 2 P ^ 2 ≤ (2 * ⨆ t, eLpNorm (M t) 2 P) ^ 2 :=
        pow_le_pow_left' (eLpNorm_totalSup_le_two_mul_of_isL2BoundedMartingale hM) 2
    _ = 4 * ⨆ t, eLpNorm (M t) 2 P ^ 2 := by
        rw [mul_pow, ENNReal.iSup_pow_of_ne_zero (by norm_num)]
        norm_num
    _ ≤ 4 * c := by
        gcongr
        refine iSup_le fun t ↦ ?_
        rw [eLpNorm_two_sq (memLp_of_isL2BoundedMartingale hM t).aestronglyMeasurable]
        exact hc t

variable [𝓕.IsRightContinuous]

/-- Almost surely `K ≥ 0`, for `K = ⟨X⟩`. -/
private lemma ae_nonneg_of_isPredictableCovariation_self (h𝓕 : 𝓕.IsCompleteFor P) {X K : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalL2Martingale 𝓕 P X) (hK : IsPredictableCovariation 𝓕 P X X K) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ K t ω := by
  filter_upwards [ae_monotone_of_isPredictableCovariation_self h𝓕 hX hK, hK.zero] with ω h1 h2 t
  rw [← h2]
  exact h1 zero_le

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma aemeasurable_of_isPredictableCovariation {X Y K : ℝ≥0 → Ω → ℝ} (h𝓕 : 𝓕.IsCompleteFor P)
    (hK : IsPredictableCovariation 𝓕 P X Y K) (t : ℝ≥0) : AEMeasurable (K t) P := by
  obtain ⟨V, hV, hKV⟩ := hK.isPredictableProcess
  exact ((stronglyAdapted_of_indistinguishable h𝓕 hV.stronglyAdapted hKV.symm t).mono (𝓕.le t)).aemeasurable

/-- Step for [kallenberg2021], Theorem 20.2: `E X_t² = E X_0² + E ⟨X⟩_t` for `X` in `𝓜²`. -/
theorem lintegral_sq_eq_add_of_isPredictableCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X K : ℝ≥0 → Ω → ℝ}
    (hX : IsL2BoundedMartingale 𝓕 P X) (hK : IsPredictableCovariation 𝓕 P X X K) (t : ℝ≥0) :
    ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖X 0 ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ENNReal.ofReal (K t ω) ∂P := by
  have hXl := isLocalL2Martingale_of_isL2BoundedMartingale hX
  obtain ⟨τ, hτ, hmart⟩ := hK.isLocalMartingale.exists_localizing
  have hpos := ae_nonneg_of_isPredictableCovariation_self h𝓕 hXl hK
  have hmono := ae_monotone_of_isPredictableCovariation_self h𝓕 hXl hK
  have hXτ (n : ℕ) := isL2BoundedMartingale_stoppedProcess h𝓕 hX (hτ.isStoppingTime n)
  -- the identity along the localizing times
  have key (n : ℕ) : ∫⁻ ω, ‖stoppedProcess X (τ n) t ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω, ‖X 0 ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ENNReal.ofReal (stoppedProcess K (τ n) t ω) ∂P := by
    have i1 : Integrable (fun ω ↦ stoppedProcess X (τ n) t ω ^ 2) P :=
      (memLp_of_isL2BoundedMartingale (hXτ n) t).integrable_sq
    have i2 : Integrable (fun ω ↦ X 0 ω ^ 2) P := (memLp_of_isL2BoundedMartingale hX 0).integrable_sq
    have i3 := (hmart n).integrable t
    have e1 : (fun ω ↦ stoppedProcess K (τ n) t ω) =ᵐ[P] fun ω ↦ stoppedProcess X (τ n) t ω ^ 2 - X 0 ω ^ 2 -
        (stoppedProcess (fun t ω ↦ X t ω * X t ω - K t ω) (τ n) t ω - (X 0 ω * X 0 ω - K 0 ω)) := by
      filter_upwards [hK.zero] with ω h0
      rw [h0]
      simp only [stoppedProcess]
      ring
    have i4 : Integrable (fun ω ↦ stoppedProcess K (τ n) t ω) P := ((i1.sub i2).sub i3).congr e1.symm
    have h0 : ∫ ω, (stoppedProcess (fun t ω ↦ X t ω * X t ω - K t ω) (τ n) t ω - (X 0 ω * X 0 ω - K 0 ω)) ∂P = 0 := by
      have h := (hmart n).setIntegral_eq (i := 0) (j := t) zero_le (s := Set.univ) MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ] at h
      rw [← h]
      simp only [stoppedProcess_zero_time, sub_self, integral_zero]
    have h1 : ∫ ω, stoppedProcess K (τ n) t ω ∂P = ∫ ω, stoppedProcess X (τ n) t ω ^ 2 ∂P - ∫ ω, X 0 ω ^ 2 ∂P := by
      have h3 := integral_sub (i1.sub i2) i3
      have h4 := integral_sub i1 i2
      simp only [Pi.sub_apply] at h3 h4
      rw [integral_congr_ae e1, h3, h0, sub_zero, h4]
    have h2 : 0 ≤ᵐ[P] fun ω ↦ stoppedProcess K (τ n) t ω := by
      filter_upwards [hpos] with ω h using h _
    simp only [enorm_sq_eq_ofReal_sq]
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal i2 (.of_forall fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal i4 h2,
      ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg_of_ae h2), h1]
    congr 1
    ring
  -- the limits
  have hev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (t : WithTop ℝ≥0) ≤ τ n ω := by
    filter_upwards [hτ.tendsto_top] with ω h
    exact (h.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).mono fun n hn ↦ le_of_lt hn
  have l1 : Tendsto (fun n ↦ ∫⁻ ω, ‖stoppedProcess X (τ n) t ω‖ₑ ^ 2 ∂P) atTop (𝓝 (∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun ω ↦ totalSup X ω ^ 2)
      (fun n ↦ (memLp_of_isL2BoundedMartingale (hXτ n) t).aestronglyMeasurable.enorm.pow_const 2)
      (fun n ↦ .of_forall fun ω ↦ pow_le_pow_left' (le_iSup (fun s ↦ ‖X s ω‖ₑ) _) 2)
      (lintegral_totalSup_sq_lt_top hX).ne ?_
    filter_upwards [hev] with ω h
    refine tendsto_const_nhds.congr' (h.mono fun n hn ↦ ?_)
    dsimp only
    rw [stoppedProcess_eq_of_le hn]
  have l2 : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (stoppedProcess K (τ n) t ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (K t ω) ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ ?_) ?_ ?_
    · have h := (isPredictableCovariation_stoppedProcess h𝓕 hXl hXl hK (hτ.isStoppingTime n)).2.2
      exact (aemeasurable_of_isPredictableCovariation h𝓕 h t).ennreal_ofReal
    · filter_upwards [hmono, hτ.mono] with ω h1 h2 i j hij
      refine ENNReal.ofReal_le_ofReal (h1 ?_)
      rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min]
      exact min_le_min_left _ (h2 hij)
    · filter_upwards [hev] with ω h
      refine tendsto_const_nhds.congr' (h.mono fun n hn ↦ ?_)
      dsimp only
      rw [stoppedProcess_eq_of_le hn]
  exact tendsto_nhds_unique l1 ((tendsto_const_nhds.add l2).congr fun n ↦ (key n).symm)

/-- `E ⟨X⟩_∞` is the supremum of `E ⟨X⟩_t`. -/
private lemma lintegral_terminalValue_eq_iSup (h𝓕 : 𝓕.IsCompleteFor P) {X K : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalL2Martingale 𝓕 P X) (hK : IsPredictableCovariation 𝓕 P X X K) :
    ∫⁻ ω, terminalValue K ω ∂P = ⨆ t, ∫⁻ ω, ENNReal.ofReal (K t ω) ∂P := by
  have hmono := ae_monotone_of_isPredictableCovariation_self h𝓕 hX hK
  refine le_antisymm ?_ (iSup_le fun t ↦ lintegral_mono fun ω ↦ le_iSup (fun t ↦ ENNReal.ofReal (K t ω)) t)
  calc ∫⁻ ω, terminalValue K ω ∂P ≤ ∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal (K (n : ℝ≥0) ω) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hmono] with ω h
        refine iSup_le fun t ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_ge t
        exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (h hn))
    _ = ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (K (n : ℝ≥0) ω) ∂P := by
        refine lintegral_iSup' (fun n ↦ (aemeasurable_of_isPredictableCovariation h𝓕 hK _).ennreal_ofReal) ?_
        filter_upwards [hmono] with ω h i j hij
        exact ENNReal.ofReal_le_ofReal (h (by exact_mod_cast hij))
    _ ≤ _ := iSup_le fun n ↦ le_iSup (fun t ↦ ∫⁻ ω, ENNReal.ofReal (K t ω) ∂P) (n : ℝ≥0)

/-- Step for [kallenberg2021], Theorem 20.2, the isometry: `sup_t E I_t² = E ⟨I⟩_∞` for `I` in `𝓜²`
with `I_0 = 0`. -/
theorem lintegral_sq_eq_of_isPredictableCovariation (h𝓕 : 𝓕.IsCompleteFor P) {I K : ℝ≥0 → Ω → ℝ}
    (hI : IsL2BoundedMartingale 𝓕 P I) (hI0 : ∀ᵐ ω ∂P, I 0 ω = 0) (hK : IsPredictableCovariation 𝓕 P I I K) :
    ⨆ t, ∫⁻ ω, ‖I t ω‖ₑ ^ 2 ∂P = ∫⁻ ω, terminalValue K ω ∂P := by
  have h0 : ∫⁻ ω, ‖I 0 ω‖ₑ ^ 2 ∂P = 0 := by
    rw [lintegral_congr_ae (g := fun _ ↦ 0) (by filter_upwards [hI0] with ω h; simp [h]), lintegral_zero]
  rw [lintegral_terminalValue_eq_iSup h𝓕 (isLocalL2Martingale_of_isL2BoundedMartingale hI) hK]
  exact iSup_congr fun t ↦ by rw [lintegral_sq_eq_add_of_isPredictableCovariation h𝓕 hI hK t, h0, zero_add]

/-- `E ⟨X⟩_∞ < ∞` for `X` in `𝓜²`. -/
theorem lintegral_terminalValue_lt_top_of_isL2BoundedMartingale (h𝓕 : 𝓕.IsCompleteFor P) {X K : ℝ≥0 → Ω → ℝ}
    (hX : IsL2BoundedMartingale 𝓕 P X) (hK : IsPredictableCovariation 𝓕 P X X K) :
    ∫⁻ ω, terminalValue K ω ∂P < ∞ := by
  rw [lintegral_terminalValue_eq_iSup h𝓕 (isLocalL2Martingale_of_isL2BoundedMartingale hX) hK]
  refine lt_of_le_of_lt (iSup_le fun t ↦ ?_) (lintegral_totalSup_sq_lt_top hX)
  refine (le_add_self.trans (lintegral_sq_eq_add_of_isPredictableCovariation h𝓕 hX hK t).ge).trans ?_
  exact lintegral_mono fun ω ↦ pow_le_pow_left' (le_iSup (fun s ↦ ‖X s ω‖ₑ) t) 2

/-- A local `L²`-martingale `X` with `X_0 = 0` and `E ⟨X⟩_∞ < ∞` is in `𝓜²`. -/
theorem isL2BoundedMartingale_of_lintegral_terminalValue_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {X K : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalL2Martingale 𝓕 P X) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hK : IsPredictableCovariation 𝓕 P X X K)
    (hfin : ∫⁻ ω, terminalValue K ω ∂P < ∞) : IsL2BoundedMartingale 𝓕 P X := by
  obtain ⟨τ, hτ, hb⟩ := hX.exists_localizing
  obtain ⟨⟨hXl, hXc, hX0i⟩, -⟩ := isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hX hX
  have hSm : AEMeasurable (totalSup X) P :=
    aemeasurable_totalSup X (fun t ↦ ((hX.stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
      (hXc.mono fun _ h ↦ h.isRightContinuous)
  have h1 (n : ℕ) : ∫⁻ ω, totalSup (stoppedProcess X (τ n)) ω ^ 2 ∂P ≤ 4 * ∫⁻ ω, terminalValue K ω ∂P := by
    refine lintegral_totalSup_sq_le (hb n) fun t ↦ ?_
    have h2 := (isPredictableCovariation_stoppedProcess h𝓕 hX hX hK (hτ.isStoppingTime n)).2.2
    have h0 : ∫⁻ ω, ‖stoppedProcess X (τ n) 0 ω‖ₑ ^ 2 ∂P = 0 := by
      rw [lintegral_congr_ae (g := fun _ ↦ 0) (by
        filter_upwards [hX0] with ω h
        rw [stoppedProcess_zero_time, h]
        simp), lintegral_zero]
    rw [lintegral_sq_eq_add_of_isPredictableCovariation h𝓕 (hb n) h2 t, h0, zero_add]
    exact lintegral_mono fun ω ↦ le_iSup (fun t ↦ ENNReal.ofReal (K t ω)) _
  have h2 : ∫⁻ ω, totalSup X ω ^ 2 ∂P ≤ 4 * ∫⁻ ω, terminalValue K ω ∂P := by
    calc ∫⁻ ω, totalSup X ω ^ 2 ∂P
        ≤ ∫⁻ ω, liminf (fun n ↦ totalSup (stoppedProcess X (τ n)) ω ^ 2) atTop ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hτ.tendsto_top] with ω h
          rw [totalSup, ENNReal.iSup_pow_of_ne_zero (by norm_num)]
          refine iSup_le fun t ↦ le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [h.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
          rw [← stoppedProcess_eq_of_le (u := X) (τ := τ n) (le_of_lt hn)]
          exact pow_le_pow_left' (le_iSup (fun s ↦ ‖stoppedProcess X (τ n) s ω‖ₑ) t) 2
      _ ≤ liminf (fun n ↦ ∫⁻ ω, totalSup (stoppedProcess X (τ n)) ω ^ 2 ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ (aemeasurable_totalSup_of_isL2BoundedMartingale (hb n)).pow_const 2
      _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb' ↦ by
          obtain ⟨n, hn⟩ := hb'.exists
          exact hn.trans (h1 n)
  have h3 : ∫⁻ ω, totalSup X ω ^ 2 ∂P < ∞ := h2.trans_lt (ENNReal.mul_lt_top (by norm_num) hfin)
  have h4 : ∀ᵐ ω ∂P, totalSup X ω < ∞ := by
    filter_upwards [ae_lt_top' (hSm.pow_const 2) h3.ne] with ω h
    by_contra htop
    rw [not_lt_top_iff.1 htop] at h
    simp at h
  have h5 : MemLp (fun ω ↦ (totalSup X ω).toReal) 2 P := by
    refine memLp_iff.mpr ((ENNReal.pow_lt_top_iff (n := 2)).1 ?_ |>.resolve_right two_ne_zero)
    rw [eLpNorm_two_sq hSm.ennreal_toReal.aestronglyMeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ pow_le_pow_left' ?_ 2) h3
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have h6 : ∀ᵐ ω ∂P, ∀ t, |X t ω| ≤ (totalSup X ω).toReal := by
    filter_upwards [h4] with ω h t
    have h := ENNReal.toReal_mono h.ne (le_iSup (fun s ↦ ‖X s ω‖ₑ) t)
    rwa [toReal_enorm, Real.norm_eq_abs] at h
  refine ⟨martingale_of_isLocalMartingale_of_abs_le_integrable hXl (h5.integrable one_le_two)
    (hX0i.integrable one_le_two) ?_, hXc, lt_of_le_of_lt (iSup_le fun t ↦ ?_) h5.eLpNorm_lt_top⟩
  · filter_upwards [h6, hX0] with ω h h0 t
    rw [h0, sub_zero]
    exact h t
  · refine eLpNorm_mono_ae ((hX.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable ?_
    filter_upwards [h6] with ω h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact h t

/-- For `X` and `Y` in `𝓜²`, the process `X Y - ⟨X, Y⟩` is a martingale. -/
theorem martingale_mul_sub_of_isPredictableCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ}
    (hX : IsL2BoundedMartingale 𝓕 P X) (hY : IsL2BoundedMartingale 𝓕 P Y) (hC : IsPredictableCovariation 𝓕 P X Y C) :
    Martingale (fun t ω ↦ X t ω * Y t ω - C t ω) 𝓕 P := by
  have hXl := isLocalL2Martingale_of_isL2BoundedMartingale hX
  have hYl := isLocalL2Martingale_of_isL2BoundedMartingale hY
  obtain ⟨Q, hQ⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hXl hXl).1
  obtain ⟨R, hR⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hYl hYl).1
  let F : Ω → ℝ≥0∞ := fun ω ↦ totalSup X ω ^ 2 + totalSup Y ω ^ 2 +
    ((⨆ n : ℕ, ENNReal.ofReal (Q (n : ℝ≥0) ω)) + ⨆ n : ℕ, ENNReal.ofReal (R (n : ℝ≥0) ω))
  have m1 := (aemeasurable_totalSup_of_isL2BoundedMartingale hX).pow_const 2
  have m2 := (aemeasurable_totalSup_of_isL2BoundedMartingale hY).pow_const 2
  have m3 : AEMeasurable (fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (Q (n : ℝ≥0) ω)) P :=
    AEMeasurable.iSup fun n ↦ (aemeasurable_of_isPredictableCovariation h𝓕 hQ _).ennreal_ofReal
  have m4 : AEMeasurable (fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (R (n : ℝ≥0) ω)) P :=
    AEMeasurable.iSup fun n ↦ (aemeasurable_of_isPredictableCovariation h𝓕 hR _).ennreal_ofReal
  have hF : AEMeasurable F P := (m1.add m2).add (m3.add m4)
  have hFfin : ∫⁻ ω, F ω ∂P < ∞ := by
    have e : ∫⁻ ω, F ω ∂P = _ := lintegral_add_left' (m1.add m2) _
    rw [e]
    refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
    · have e' : ∫⁻ ω, (totalSup X ω ^ 2 + totalSup Y ω ^ 2) ∂P = _ := lintegral_add_left' m1 _
      exact e'.trans_lt (ENNReal.add_lt_top.2 ⟨lintegral_totalSup_sq_lt_top hX, lintegral_totalSup_sq_lt_top hY⟩)
    · rw [lintegral_add_left' m3]
      refine ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (lintegral_mono fun ω ↦ iSup_le fun n ↦ ?_)
        (lintegral_terminalValue_lt_top_of_isL2BoundedMartingale h𝓕 hX hQ), lt_of_le_of_lt (lintegral_mono fun ω ↦
          iSup_le fun n ↦ ?_) (lintegral_terminalValue_lt_top_of_isL2BoundedMartingale h𝓕 hY hR)⟩
      · exact le_iSup (fun t ↦ ENNReal.ofReal (Q t ω)) (n : ℝ≥0)
      · exact le_iSup (fun t ↦ ENNReal.ofReal (R t ω)) (n : ℝ≥0)
  -- the domination
  have hsq (a b : ℝ≥0∞) : (a * b) ^ (1 / 2 : ℝ) ≤ a + b := by
    calc (a * b) ^ (1 / 2 : ℝ) ≤ ((a + b) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [ENNReal.rpow_two, sq]
          exact mul_le_mul' le_self_add le_add_self
      _ = a + b := by rw [← ENNReal.rpow_mul]; norm_num
  have hmul (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
    rcases le_total a b with h | h
    · exact ((mul_le_mul_left h b).trans (sq b).ge).trans le_add_self
    · exact ((mul_le_mul_right h a).trans (sq a).ge).trans le_self_add
  have hdom : ∀ᵐ ω ∂P, ∀ t, ‖X t ω * Y t ω - C t ω‖ₑ ≤ F ω := by
    filter_upwards [ae_enorm_predictableCovariation_le h𝓕 hXl hYl hC hQ hR,
      ae_monotone_of_isPredictableCovariation_self h𝓕 hXl hQ,
      ae_monotone_of_isPredictableCovariation_self h𝓕 hYl hR] with ω h1 h2 h3 t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    refine enorm_sub_le.trans (add_le_add ?_ (((h1 t).1.trans (h1 t).2).trans ((hsq _ _).trans (add_le_add ?_ ?_))))
    · rw [enorm_mul]
      exact (mul_le_mul' (le_iSup (fun s ↦ ‖X s ω‖ₑ) t) (le_iSup (fun s ↦ ‖Y s ω‖ₑ) t)).trans (hmul _ _)
    · exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (h2 hn))
    · exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (h3 hn))
  have hG : Integrable (fun ω ↦ (F ω).toReal) P := integrable_toReal_of_lintegral_ne_top hF hFfin.ne
  have hdom' : ∀ᵐ ω ∂P, ∀ t, |X t ω * Y t ω - C t ω| ≤ (F ω).toReal := by
    filter_upwards [hdom, ae_lt_top' hF hFfin.ne] with ω h1 h2 t
    have h := ENNReal.toReal_mono h2.ne (h1 t)
    rwa [toReal_enorm, Real.norm_eq_abs] at h
  refine martingale_of_isLocalMartingale_of_abs_le_integrable hC.isLocalMartingale (hG.add hG) ?_ ?_
  · exact hG.mono' ((hC.isLocalMartingale.stronglyAdapted 0).mono (𝓕.le 0)).aestronglyMeasurable
      (hdom'.mono fun ω h ↦ h 0)
  · filter_upwards [hdom'] with ω h t
    exact (abs_sub _ _).trans (add_le_add (h t) (h 0))

end Isometry

/-! ### Approximation in `L²` by elementary processes -/

section Approximation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- Step for [kallenberg2021], Theorem 20.2: the elementary processes are dense in the space `L²` of
the measure `P(dω) dQ(ω)`, for an increasing process `Q` with `E Q_∞ < ∞`. The approximating
sequence is a Cauchy sequence, with explicit bounds. -/
theorem exists_isElementary_tendsto_lintegral_lintegral {Q V : ℝ≥0 → Ω → ℝ} (hQ : IsIncreasingProcess 𝓕 Q)
    (hQfin : ∫⁻ ω, terminalValue Q ω ∂P < ∞) (hV : IsPredictableProcess 𝓕 P V)
    (hVfin : ∫⁻ ω, ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ Q t ω) ∂P < ∞) :
    ∃ W : ℕ → StepProcess 𝓕, (∀ k, (W k).IsElementary) ∧
      Tendsto (fun k ↦ ∫⁻ ω, ∫⁻ s, ‖(W k).toProcess s ω - V s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ Q t ω) ∂P) atTop (𝓝 0) ∧
      (∀ k, AEMeasurable (fun ω ↦ ∫⁻ s, ‖(W k).toProcess s ω - V s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ Q t ω)) P) ∧
      ∀ i j, ∫⁻ ω, ∫⁻ s, ‖(W i).toProcess s ω - (W j).toProcess s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ Q t ω) ∂P ≤
        2 * ∫⁻ ω, ∫⁻ s, ‖(W i).toProcess s ω - V s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ Q t ω) ∂P +
          2 * ∫⁻ ω, ∫⁻ s, ‖(W j).toProcess s ω - V s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ Q t ω) ∂P := by
  obtain ⟨V', hV', hVV'⟩ := hV
  let μ : Ω → Measure ℝ≥0 := fun ω ↦ pathMeasure fun t ↦ Q t ω
  have hμ : Measurable μ := ((Kallenberg.Internal.Compensator.isTimeRandomMeasure_pathMeasure_and_massProcess (𝓕 := 𝓕)).1 Q hQ).1.measurable
  let mass : Ω → ℝ≥0∞ := fun ω ↦ μ ω Set.univ
  have hmass : Measurable mass := (Measure.measurable_coe MeasurableSet.univ).comp hμ
  have hmassT (ω : Ω) : mass ω = terminalValue Q ω := by
    simp only [mass, μ, terminalValue]
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec (hQ.mono ω) (hQ.isRightContinuous ω)).2.2]
    simp only [hQ.zero ω, sub_zero]
  have hmassfin : ∀ᵐ ω ∂P, mass ω < ∞ := ae_lt_top hmass (by simpa only [hmassT] using hQfin.ne)
  let κ : Kernel Ω ℝ≥0 :=
    { toFun := fun ω ↦ (mass ω)⁻¹ • μ ω
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
        simp only [Measure.smul_apply, smul_eq_mul]
        exact hmass.inv.mul ((Measure.measurable_coe hB).comp hμ) }
  have hκapp (ω : Ω) : κ ω = (mass ω)⁻¹ • μ ω := rfl
  have hκ : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun ω ↦ by
    rw [hκapp, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _⟩
  have hinner (f : ℝ≥0 → ℝ≥0∞) (ω : Ω) (hω : mass ω < ∞) : mass ω * ∫⁻ s, f s ∂κ ω = ∫⁻ s, f s ∂μ ω := by
    rw [hκapp, lintegral_smul_measure, smul_eq_mul]
    by_cases h0 : mass ω = 0
    · rw [h0, zero_mul, show μ ω = 0 from Measure.measure_univ_eq_zero.1 h0, lintegral_zero_measure]
    · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hω.ne, one_mul]
  let ν : Measure (ℝ≥0 × Ω) := ((P.withDensity mass) ⊗ₘ κ).map Prod.swap
  have hin (g : ℝ≥0 × Ω → ℝ≥0∞) (hg : Measurable g) : Measurable fun ω ↦ mass ω * ∫⁻ s, g (s, ω) ∂κ ω :=
    hmass.mul ((hg.comp measurable_swap).lintegral_kernel_prod_right' (κ := κ))
  have hin' (g : ℝ≥0 × Ω → ℝ≥0∞) (hg : Measurable g) : AEMeasurable (fun ω ↦ ∫⁻ s, g (s, ω) ∂μ ω) P :=
    (hin g hg).aemeasurable.congr (hmassfin.mono fun ω h ↦ hinner _ ω h)
  have hν (g : ℝ≥0 × Ω → ℝ≥0∞) (hg : Measurable g) : ∫⁻ x, g x ∂ν = ∫⁻ ω, ∫⁻ s, g (s, ω) ∂μ ω ∂P := by
    simp only [ν]
    rw [lintegral_map hg measurable_swap]
    have e := Measure.lintegral_compProd (μ := P.withDensity mass) (κ := κ) (hg.comp measurable_swap)
    refine e.trans ?_
    rw [lintegral_withDensity_eq_lintegral_mul P hmass
      ((hg.comp measurable_swap).lintegral_kernel_prod_right' (κ := κ))]
    exact lintegral_congr_ae (hmassfin.mono fun ω h ↦ hinner _ ω h)
  have hνfin : IsFiniteMeasure ν := ⟨by
    rw [← lintegral_one, hν _ measurable_const]
    simp only [lintegral_one]
    change ∫⁻ ω, mass ω ∂P < ∞
    simpa only [hmassT] using hQfin⟩
  have hν0 : ν ({0} ×ˢ Set.univ) = 0 := by
    have hB : MeasurableSet (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := (measurableSet_singleton 0).prod MeasurableSet.univ
    rw [← lintegral_indicator_one hB, hν _ (measurable_one.indicator hB)]
    have h1 (ω : Ω) : ∫⁻ s, (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) (s, ω) ∂μ ω = 0 := by
      have h2 : (fun s : ℝ≥0 ↦ (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) (s, ω)) =
          ({0} : Set ℝ≥0).indicator 1 := by
        funext s
        by_cases hs : s = 0 <;> simp [hs]
      rw [h2, lintegral_indicator_one (measurableSet_singleton 0)]
      exact pathMeasure_singleton_zero (hQ.mono ω) (hQ.isRightContinuous ω)
    simp only [h1, lintegral_zero]
  have hV'm : Measurable (Function.uncurry V') :=
    hV'.measurable.mono (Kallenberg.Internal.Compensator.node_predictable_le_product 𝓕) le_rfl
  have hWm (W : StepProcess 𝓕) : Measurable (Function.uncurry W.toProcess) :=
    (stepProcess_isStronglyPredictable_and_zero W).1.measurable.mono
      (Kallenberg.Internal.Compensator.node_predictable_le_product 𝓕) le_rfl
  have hWVm (W : StepProcess 𝓕) : Measurable fun x : ℝ≥0 × Ω ↦ ‖W.toProcess x.1 x.2 - V' x.1 x.2‖ₑ ^ 2 :=
    ((hWm W).sub hV'm).enorm.pow_const 2
  have hcongr (W : StepProcess 𝓕) : (fun ω ↦ ∫⁻ s, ‖W.toProcess s ω - V s ω‖ₑ ^ 2 ∂μ ω) =ᵐ[P]
      fun ω ↦ ∫⁻ s, ‖W.toProcess s ω - V' s ω‖ₑ ^ 2 ∂μ ω := by
    filter_upwards [hVV'] with ω h
    simp only [h]
  have hW (W : StepProcess 𝓕) : ∫⁻ ω, ∫⁻ s, ‖W.toProcess s ω - V s ω‖ₑ ^ 2 ∂μ ω ∂P =
      ∫⁻ x, ‖W.toProcess x.1 x.2 - V' x.1 x.2‖ₑ ^ 2 ∂ν := by
    rw [lintegral_congr_ae (hcongr W), hν _ (hWVm W)]
  have hV'fin : ∫⁻ x, ‖V' x.1 x.2‖ₑ ^ (2 : ℝ) ∂ν < ∞ := by
    simp only [ENNReal.rpow_two]
    rw [hν (fun x ↦ ‖V' x.1 x.2‖ₑ ^ 2) (hV'm.enorm.pow_const 2)]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) hVfin
    filter_upwards [hVV'] with ω h
    simp only [h, μ]
  have hex (k : ℕ) : ∃ W : StepProcess 𝓕, W.IsElementary ∧
      ∫⁻ x, ‖W.toProcess x.1 x.2 - V' x.1 x.2‖ₑ ^ (2 : ℝ) ∂ν < ((k : ℝ≥0∞) + 1)⁻¹ :=
    exists_isElementary_tendsto_lintegral hν0 one_le_two hV' hV'fin (ENNReal.inv_pos.2 (by finiteness))
  choose W hWe hWlt using hex
  refine ⟨W, hWe, ?_, fun k ↦ (hin' _ (hWVm (W k))).congr (hcongr (W k)).symm, fun i j ↦ ?_⟩
  · have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have h2 := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
      simpa only [Nat.cast_add, Nat.cast_one] using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun k ↦ ?_
    have h2 := (hWlt k).le
    simp only [ENNReal.rpow_two] at h2
    exact (hW (W k)).le.trans h2
  · have h1 : ∫⁻ ω, ∫⁻ s, ‖(W i).toProcess s ω - (W j).toProcess s ω‖ₑ ^ 2 ∂μ ω ∂P =
        ∫⁻ x, ‖(W i).toProcess x.1 x.2 - (W j).toProcess x.1 x.2‖ₑ ^ 2 ∂ν :=
      (hν _ (((hWm (W i)).sub (hWm (W j))).enorm.pow_const 2)).symm
    change ∫⁻ ω, ∫⁻ s, ‖(W i).toProcess s ω - (W j).toProcess s ω‖ₑ ^ 2 ∂μ ω ∂P ≤
      2 * ∫⁻ ω, ∫⁻ s, ‖(W i).toProcess s ω - V s ω‖ₑ ^ 2 ∂μ ω ∂P +
        2 * ∫⁻ ω, ∫⁻ s, ‖(W j).toProcess s ω - V s ω‖ₑ ^ 2 ∂μ ω ∂P
    rw [h1, hW, hW, ← lintegral_const_mul _ (hWVm (W i)), ← lintegral_const_mul _ (hWVm (W j)),
      ← lintegral_add_left ((hWVm (W i)).const_mul 2)]
    exact lintegral_mono fun x ↦ enorm_sub_sq_le _ _ _

end Approximation

/-! ### The integral for an integrable clock -/

section Integrable

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Step for [kallenberg2021], Theorem 20.2: if `J = U · M` and `E (U² · ⟨M⟩)_∞ ≤ c < ∞`, then `J`
is in `𝓜²` and `E J_t² ≤ c` for every `t`. -/
theorem isL2BoundedMartingale_and_lintegral_sq_le (h𝓕 : 𝓕.IsCompleteFor P) {M U J Q : ℝ≥0 → Ω → ℝ} {c : ℝ≥0∞}
    (hJ : IsL2MartingaleIntegral 𝓕 P M U J) (hQ : IsPredictableCovariation 𝓕 P M M Q)
    (hc : ∫⁻ ω, ∫⁻ s, ‖U s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ Q t ω) ∂P ≤ c) (hcfin : c < ∞) :
    IsL2BoundedMartingale 𝓕 P J ∧ ∀ t, ∫⁻ ω, ‖J t ω‖ₑ ^ 2 ∂P ≤ c := by
  have hK := isPredictableCovariation_l2Integral_self h𝓕 hJ hQ
  have h1 : ∫⁻ ω, terminalValue (fun t ω ↦ (increasingIntegral (fun s ω ↦ ‖U s ω‖ₑ ^ 2) Q t ω).toReal) ω ∂P ≤ c := by
    refine (lintegral_mono fun ω ↦ iSup_le fun t ↦ ?_).trans hc
    exact ENNReal.ofReal_toReal_le.trans (setLIntegral_le_lintegral _ _)
  have hJm := isL2BoundedMartingale_of_lintegral_terminalValue_lt_top h𝓕 hJ.isLocalL2Martingale hJ.zero hK
    (h1.trans_lt hcfin)
  exact ⟨hJm, fun t ↦ ((le_iSup (fun t ↦ ∫⁻ ω, ‖J t ω‖ₑ ^ 2 ∂P) t).trans
    (lintegral_sq_eq_of_isPredictableCovariation h𝓕 hJm hJ.zero hK).le).trans h1⟩

omit [𝓕.IsRightContinuous] in
/-- A martingale of `𝓜²` converges almost surely at infinity. -/
private lemma ae_tendsto_limsup {X : ℝ≥0 → Ω → ℝ} (hX : IsL2BoundedMartingale 𝓕 P X) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ X t ω) atTop (𝓝 (limsup (fun n : ℕ ↦ X (n : ℝ≥0) ω) atTop)) := by
  have h1 (t : ℝ≥0) : eLpNorm (X t) 1 P ≤ ((⨆ t, eLpNorm (X t) 2 P).toNNReal : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal hX.bounded.ne]
    exact (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (le_iSup (fun s ↦ eLpNorm (X s) 2 P) t)
  filter_upwards [Kallenberg.Internal.Martingale.submartingale_ae_exists_tendsto_atTop hX.martingale.submartingale
    (hX.isCadlag.mono fun _ h ↦ h.isRightContinuous) h1] with ω ⟨l, hl⟩
  have h2 : limsup (fun n : ℕ ↦ X (n : ℝ≥0) ω) atTop = l := (hl.comp tendsto_natCast_atTop_atTop).limsup_eq
  rwa [h2]

private lemma tendsto_rpow_half_mul {a : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0)) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun k ↦ a k ^ (1 / 2 : ℝ) * c) atTop (𝓝 0) := by
  have h1 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp ha
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
  have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hc)
  rwa [zero_mul] at h2

/-- Step for [kallenberg2021], Theorem 20.2, identity (ii) in the limit: let `J k = U k · M` in
`𝓜²`, with `E ((U k - V)² · ⟨M⟩)_∞ → 0`, and `I` in `𝓜²` with `(J k - I)^* → 0` in `L²`. Then
`⟨I, N⟩ = V · ⟨M, N⟩` for every local `L²`-martingale `N`. -/
theorem isPredictableCovariation_of_tendsto_totalSup (h𝓕 : 𝓕.IsCompleteFor P) {M V Q I : ℝ≥0 → Ω → ℝ} {U J : ℕ → ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hQ : IsPredictableCovariation 𝓕 P M M Q) (hV : IsPredictableL2Integrand 𝓕 P M V)
    (hI : IsL2BoundedMartingale 𝓕 P I) (hJ : ∀ k, IsL2MartingaleIntegral 𝓕 P M (U k) (J k))
    (hJb : ∀ k, IsL2BoundedMartingale 𝓕 P (J k))
    (hlim : Tendsto (fun k ↦ eLpNorm (totalSup fun t ω ↦ J k t ω - I t ω) 2 P) atTop (𝓝 0))
    (hD : Tendsto (fun k ↦ ∫⁻ ω, ∫⁻ s, ‖U k s ω - V s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ Q t ω) ∂P) atTop (𝓝 0))
    (hDm : ∀ k, AEMeasurable (fun ω ↦ ∫⁻ s, ‖U k s ω - V s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ Q t ω)) P)
    {N C : ℝ≥0 → Ω → ℝ} (hN : IsLocalL2Martingale 𝓕 P N) (hC : IsPredictableCovariation 𝓕 P M N C) :
    IsPredictableCovariation 𝓕 P I N (finiteVariationIntegral V C) := by
  obtain ⟨-, hNc, -⟩ := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hN hN).1
  obtain ⟨R, hR⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hN hN).1
  obtain ⟨r1, r2, r3, r4⟩ := finiteVariationIntegral_predictableCovariation_regular h𝓕 hM hN hV hC
  have hINc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ I t ω * N t ω := by
    filter_upwards [hI.isCadlag, hNc] with ω h1 h2
    exact h1.continuous_comp₂ h2 (φ := fun x y ↦ x * y) (by fun_prop)
  obtain ⟨σ, hσ, hNσ⟩ := hN.exists_localizing
  have hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ I t ω * N t ω - finiteVariationIntegral V C t ω := by
    filter_upwards [hINc, r2] with ω h1 h2 using h1.isRightContinuous.fun_sub h2.isRightContinuous
  have hfv : StronglyAdapted 𝓕 (finiteVariationIntegral V C) := by
    obtain ⟨V', hV', h⟩ := r1
    exact stronglyAdapted_of_indistinguishable h𝓕 hV'.stronglyAdapted h.symm
  have hZad : StronglyAdapted 𝓕 fun t ω ↦ I t ω * N t ω - finiteVariationIntegral V C t ω := fun t ↦
    ((hI.martingale.stronglyAdapted t).mul (hN.stronglyAdapted t)).sub (hfv t)
  refine ⟨hINc, r1, r2, r3, r4, (isLocalMartingale_iff_forall_stoppedProcess h𝓕 hZrc hσ).2 fun n ↦
    isLocalMartingale_of_martingale ?_⟩
  have hf (k : ℕ) : Martingale (stoppedProcess (fun t ω ↦ J k t ω * N t ω - finiteVariationIntegral (U k) C t ω) (σ n)) 𝓕 P := by
    have h2 := (isPredictableCovariation_stoppedProcess h𝓕 (hJ k).isLocalL2Martingale hN
      ((hJ k).isPredictableCovariation N C hN hC) (hσ.isStoppingTime n)).2.2
    exact martingale_mul_sub_of_isPredictableCovariation h𝓕
      (isL2BoundedMartingale_stoppedProcess h𝓕 (hJb k) (hσ.isStoppingTime n)) (hNσ n) h2
  refine martingale_of_tendsto_lintegral hf (stronglyAdapted_stoppedProcess_of_rc h𝓕 hZad hZrc (hσ.isStoppingTime n)) fun t ↦ ?_
  have hNt := memLp_of_isL2BoundedMartingale (hNσ n) t
  have hRσ := (isPredictableCovariation_stoppedProcess h𝓕 hN hN hR (hσ.isStoppingTime n)).2.2
  have hAm (k : ℕ) : AEMeasurable (totalSup fun t ω ↦ J k t ω - I t ω) P := by
    refine aemeasurable_totalSup _ (fun t ↦ ?_) ?_
    · exact (memLp_of_isL2BoundedMartingale (hJb k) t).aestronglyMeasurable.aemeasurable.sub
        (memLp_of_isL2BoundedMartingale hI t).aestronglyMeasurable.aemeasurable
    · filter_upwards [(hJb k).isCadlag, hI.isCadlag] with ω h1 h2 using h1.isRightContinuous.fun_sub h2.isRightContinuous
  have hA2 : Tendsto (fun k ↦ ∫⁻ ω, totalSup (fun t ω ↦ J k t ω - I t ω) ω ^ 2 ∂P) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.pow (n := 2) hlim
    rw [zero_pow two_ne_zero] at h1
    refine h1.congr fun k ↦ ?_
    rw [eLpNorm_two_sq (hAm k).aestronglyMeasurable]
    simp only [enorm_eq_self]
  have hB2 : ∫⁻ ω, ‖stoppedProcess N (σ n) t ω‖ₑ ^ 2 ∂P ≠ ∞ := by
    rw [← eLpNorm_two_sq hNt.aestronglyMeasurable]
    exact (ENNReal.pow_lt_top hNt.eLpNorm_lt_top).ne
  have hE2 : ∫⁻ ω, ENNReal.ofReal (stoppedProcess R (σ n) t ω) ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top hB2 ?_
    rw [lintegral_sq_eq_add_of_isPredictableCovariation h𝓕 (hNσ n) hRσ t]
    exact le_add_self
  -- the pointwise bound
  have hpt (k : ℕ) : ∀ᵐ ω ∂P, ‖stoppedProcess (fun t ω ↦ J k t ω * N t ω - finiteVariationIntegral (U k) C t ω) (σ n) t ω -
      stoppedProcess (fun t ω ↦ I t ω * N t ω - finiteVariationIntegral V C t ω) (σ n) t ω‖ₑ ≤
        totalSup (fun t ω ↦ J k t ω - I t ω) ω * ‖stoppedProcess N (σ n) t ω‖ₑ +
          (∫⁻ s, ‖U k s ω - V s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ Q t ω)) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (stoppedProcess R (σ n) t ω) ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_forall_lintegral_enorm_mul_predictableCovariation_le h𝓕 hM hN hC hQ hR,
      ae_measurable_path_of_isPredictableProcess (hJ k).integrand.isPredictableProcess,
      ae_measurable_path_of_isPredictableProcess hV.isPredictableProcess,
      ae_integrableOn_predictableCovariation h𝓕 hM hN (hJ k).integrand hC,
      ae_integrableOn_predictableCovariation h𝓕 hM hN hV hC, hC.isCadlag_compensator,
      hC.hasLocallyIntegrableVariation.hasLocallyFiniteVariation, ae_monotone_of_isPredictableCovariation_self h𝓕 hN hR,
      hR.isCadlag_compensator, hR.zero] with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    simp only [stoppedProcess]
    set u : ℝ≥0 := (min (t : WithTop ℝ≥0) (σ n ω)).untopA
    have e1 : J k u ω * N u ω - finiteVariationIntegral (U k) C u ω - (I u ω * N u ω - finiteVariationIntegral V C u ω) =
        (J k u ω - I u ω) * N u ω - pathIntegral (fun s ↦ U k s ω - V s ω) (fun s ↦ C s ω) u := by
      rw [pathIntegral_sub h7 h6.isRightContinuous (h4 u) (h5 u)]
      simp only [finiteVariationIntegral]
      ring
    rw [e1]
    refine enorm_sub_le.trans (add_le_add ?_ ?_)
    · rw [enorm_mul]
      exact mul_le_mul_left (le_iSup (fun s ↦ ‖J k s ω - I s ω‖ₑ) u) _
    · refine ((pathIntegral_spec h7 h6.isRightContinuous).2.2.1 _ u ((h4 u).sub (h5 u))).trans ?_
      have h := h1 (fun s ↦ U k s ω - V s ω) (fun _ ↦ 1) (h2.sub h3) measurable_const u
      simp only [mul_one, enorm_one, one_pow, setLIntegral_const, one_mul] at h
      refine h.trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      refine mul_le_mul' (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num))
        (ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num))
      rw [(Kallenberg.Internal.Compensator.pathMeasure_spec h8 h9.isRightContinuous).1, h10, sub_zero]
  -- the integrated bound
  have hbd (k : ℕ) : ∫⁻ ω, ‖stoppedProcess (fun t ω ↦ J k t ω * N t ω - finiteVariationIntegral (U k) C t ω) (σ n) t ω -
      stoppedProcess (fun t ω ↦ I t ω * N t ω - finiteVariationIntegral V C t ω) (σ n) t ω‖ₑ ∂P ≤
        (∫⁻ ω, totalSup (fun t ω ↦ J k t ω - I t ω) ω ^ 2 ∂P) ^ (1 / 2 : ℝ) *
          (∫⁻ ω, ‖stoppedProcess N (σ n) t ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) +
        (∫⁻ ω, ∫⁻ s, ‖U k s ω - V s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ Q t ω) ∂P) ^ (1 / 2 : ℝ) *
          (∫⁻ ω, ENNReal.ofReal (stoppedProcess R (σ n) t ω) ∂P) ^ (1 / 2 : ℝ) := by
    have hBm := hNt.aestronglyMeasurable.enorm
    have hEm := (aemeasurable_of_isPredictableCovariation h𝓕 hRσ t).ennreal_ofReal
    refine (lintegral_mono_ae (hpt k)).trans ?_
    refine (lintegral_add_left' ((hAm k).mul hBm) _).le.trans (add_le_add ?_ ?_)
    · have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two (hAm k) hBm
      simpa only [Pi.mul_apply, ENNReal.rpow_two] using h
    · have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two ((hDm k).pow_const (1 / 2 : ℝ))
        (hEm.pow_const (1 / 2 : ℝ))
      have e (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by rw [← ENNReal.rpow_mul]; norm_num
      simpa only [Pi.mul_apply, e] using h
  have h1 := (tendsto_rpow_half_mul hA2 (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hB2)).add
    (tendsto_rpow_half_mul hD (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hE2))
  rw [add_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) hbd

/-- Step for [kallenberg2021], Theorem 20.2: existence of the integral `V · M` if `E ⟨M⟩_∞ < ∞` and
`E (V² · ⟨M⟩)_∞ < ∞`, as a limit of elementary integrals. -/
theorem exists_isL2MartingaleIntegral_of_lintegral_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {M V Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hV : IsPredictableL2Integrand 𝓕 P M V) (hQ : IsPredictableCovariation 𝓕 P M M Q)
    (hQi : IsIncreasingProcess 𝓕 Q) (hQfin : ∫⁻ ω, terminalValue Q ω ∂P < ∞)
    (hVfin : ∫⁻ ω, ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ Q t ω) ∂P < ∞) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsL2MartingaleIntegral 𝓕 P M V I := by
  obtain ⟨W, hWe, hD, hDm, hWW⟩ := exists_isElementary_tendsto_lintegral_lintegral hQi hQfin hV.isPredictableProcess hVfin
  set D : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ ω, ∫⁻ s, ‖(W k).toProcess s ω - V s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ Q t ω) ∂P
  have hJ (k : ℕ) := isL2MartingaleIntegral_of_isElementary h𝓕 hM (hWe k)
  have hJb (k : ℕ) : IsL2BoundedMartingale 𝓕 P ((W k).integral M) := by
    obtain ⟨C, hC⟩ := (hWe k).bounded
    refine (isL2BoundedMartingale_and_lintegral_sq_le h𝓕 (hJ k) hQ le_rfl ?_).1
    calc ∫⁻ ω, ∫⁻ s, ‖(W k).toProcess s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ Q t ω) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal C ^ 2 * terminalValue Q ω ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          have h1 : pathMeasure (fun t ↦ Q t ω) Set.univ = terminalValue Q ω := by
            rw [(Kallenberg.Internal.Compensator.pathMeasure_spec (hQi.mono ω) (hQi.isRightContinuous ω)).2.2]
            simp only [hQi.zero ω, sub_zero, terminalValue]
          rw [← h1, ← lintegral_const]
          refine lintegral_mono fun s ↦ pow_le_pow_left' ?_ 2
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hC s ω)
      _ < ∞ := by
          rw [lintegral_const_mul' _ _ (by finiteness)]
          exact ENNReal.mul_lt_top (by finiteness) hQfin
  have hdiff (i j : ℕ) (h : 2 * D i + 2 * D j < ∞) (t : ℝ≥0) :
      ∫⁻ ω, ‖(W i).integral M t ω - (W j).integral M t ω‖ₑ ^ 2 ∂P ≤ 2 * D i + 2 * D j :=
    (isL2BoundedMartingale_and_lintegral_sq_le h𝓕 (isL2MartingaleIntegral_sub_of_isElementary h𝓕 hM (hWe i) (hWe j)) hQ
      (hWW i j) h).2 t
  let ξ : ℕ → Ω → ℝ := fun k ω ↦ limsup (fun n : ℕ ↦ (W k).integral M (n : ℝ≥0) ω) atTop
  have hξ (k : ℕ) : ∀ᵐ ω ∂P, Tendsto (fun t ↦ (W k).integral M t ω) atTop (𝓝 (ξ k ω)) := ae_tendsto_limsup (hJb k)
  have hJm (k : ℕ) (t : ℝ≥0) : AEStronglyMeasurable ((W k).integral M t) P :=
    (memLp_of_isL2BoundedMartingale (hJb k) t).aestronglyMeasurable
  have hξm (k : ℕ) : AEStronglyMeasurable (ξ k) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ ↦ hJm k (n : ℝ≥0))
      ((hξ k).mono fun ω h ↦ h.comp tendsto_natCast_atTop_atTop)
  have hξd (i j : ℕ) (h : 2 * D i + 2 * D j < ∞) : eLpNorm (fun ω ↦ ξ i ω - ξ j ω) 2 P ^ 2 ≤ 2 * D i + 2 * D j := by
    refine (eLpNorm_two_sq ((hξm i).sub (hξm j))).le.trans ?_
    calc ∫⁻ ω, ‖ξ i ω - ξ j ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, liminf (fun n : ℕ ↦ ‖(W i).integral M (n : ℝ≥0) ω - (W j).integral M (n : ℝ≥0) ω‖ₑ ^ 2) atTop ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hξ i, hξ j] with ω h1 h2
          have h3 : Tendsto (fun n : ℕ ↦ ‖(W i).integral M (n : ℝ≥0) ω - (W j).integral M (n : ℝ≥0) ω‖ₑ ^ 2) atTop
              (𝓝 (‖ξ i ω - ξ j ω‖ₑ ^ 2)) :=
            ENNReal.Tendsto.pow (((h1.comp tendsto_natCast_atTop_atTop).sub (h2.comp tendsto_natCast_atTop_atTop)).enorm)
          exact h3.liminf_eq.ge
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ ω, ‖(W i).integral M (n : ℝ≥0) ω - (W j).integral M (n : ℝ≥0) ω‖ₑ ^ 2 ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ ((hJm i _).sub (hJm j _)).enorm.pow_const 2
      _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
          obtain ⟨n, hn⟩ := hb.exists
          exact hn.trans (hdiff i j h _)
  obtain ⟨I, -, hI, -, -, -, hlim⟩ := exists_isL2BoundedMartingale_of_cauchy h𝓕 hJb hξ fun ε hε ↦ by
    have h1 : Tendsto (fun k ↦ 2 * D k) atTop (𝓝 0) := by
      have h2 := ENNReal.Tendsto.const_mul (a := 2) hD (Or.inr ENNReal.ofNat_ne_top)
      rwa [mul_zero] at h2
    have h3 : 0 < ε ^ 2 / 2 := ENNReal.half_pos (pow_ne_zero 2 hε.ne')
    obtain ⟨K, hK⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds h3))
    refine ⟨K, fun i hi j hj ↦ ?_⟩
    have h4 : 2 * D i + 2 * D j < ε ^ 2 := by
      have h5 := ENNReal.add_lt_add (hK i hi) (hK j hj)
      rwa [ENNReal.add_halves] at h5
    by_contra h5
    exact absurd ((hξd i j (lt_top_of_lt h4)).trans_lt h4) (not_lt.2 (pow_le_pow_left' (not_lt.1 h5) 2))
  refine ⟨I, hM, hV, isLocalL2Martingale_of_isL2BoundedMartingale hI, ?_, fun N C hN hC ↦
    isPredictableCovariation_of_tendsto_totalSup h𝓕 hM hQ hV hI hJ hJb hlim hD hDm hN hC⟩
  -- the initial value
  have h1 (k : ℕ) : eLpNorm (I 0) 2 P ≤ eLpNorm (totalSup fun t ω ↦ (W k).integral M t ω - I t ω) 2 P := by
    refine eLpNorm_mono_enorm_ae (memLp_of_isL2BoundedMartingale hI 0).aestronglyMeasurable ?_
    filter_upwards [(hJ k).zero] with ω h
    have h2 := le_iSup (fun t ↦ ‖(W k).integral M t ω - I t ω‖ₑ) 0
    rw [h, zero_sub, enorm_neg] at h2
    exact h2
  have h2 : eLpNorm (I 0) 2 P = 0 := le_antisymm (ge_of_tendsto' hlim h1) zero_le
  exact (eLpNorm_eq_zero_iff two_ne_zero).1 h2

end Integrable

/-! ### Stopping and localization -/

section Localization

variable {Ω : Type*}

variable {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

variable [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- `V · C^τ = (V · C)^τ` for `C = ⟨M, N⟩`, up to indistinguishability. -/
private lemma indistinguishable_finiteVariationIntegral_stopped {M N V C : ℝ≥0 → Ω → ℝ}
    (hC : IsPredictableCovariation 𝓕 P M N C) (τ : Ω → WithTop ℝ≥0) :
    Indistinguishable P (stoppedProcess (finiteVariationIntegral V C) τ) (finiteVariationIntegral V (stoppedProcess C τ)) := by
  filter_upwards [hC.isCadlag_compensator, hC.hasLocallyIntegrableVariation.hasLocallyFiniteVariation] with ω h1 h2 t
  exact (finiteVariationIntegral_stoppedProcess h2 h1.isRightContinuous V τ t).symm

/-- If `I = V · M`, then `I^τ = V · M^τ`. -/
private lemma isL2MartingaleIntegral_stopped_integrator (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ}
    (hI : IsL2MartingaleIntegral 𝓕 P M V I) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsL2MartingaleIntegral 𝓕 P (stoppedProcess M τ) V (stoppedProcess I τ) := by
  have hM := hI.integrator
  obtain ⟨Q, hQ⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hM hM).1
  obtain ⟨K, hK⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hI.isLocalL2Martingale hI.isLocalL2Martingale).1
  have hMτ := (isPredictableCovariation_stoppedProcess h𝓕 hM hM hQ hτ).1
  refine ⟨hMτ, isPredictableL2Integrand_stoppedProcess h𝓕 hM hI.integrand hτ,
    (isPredictableCovariation_stoppedProcess h𝓕 hI.isLocalL2Martingale hI.isLocalL2Martingale hK hτ).1, ?_, fun N C' hN hC' ↦ ?_⟩
  · filter_upwards [hI.zero] with ω h
    rwa [stoppedProcess_zero_time]
  · obtain ⟨C, hC⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hM hN).1
    have h1 := (isPredictableCovariation_stoppedProcess h𝓕 hM hN hC hτ).2.1
    have h2 := (exists_isPredictableCovariation_and_unique h𝓕 hMτ hN).2 _ _ h1 hC'
    have h3 := (isPredictableCovariation_stoppedProcess h𝓕 hI.isLocalL2Martingale hN (hI.isPredictableCovariation N C hN hC) hτ).2.1
    exact IsPredictableCovariation.congr h𝓕 h3 (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)
      ((indistinguishable_finiteVariationIntegral_stopped hC τ).trans (finiteVariationIntegral_congr_of_indistinguishable h2))

/-- Step for [kallenberg2021], Theorem 20.2, localization: for `Q = ⟨M⟩` and `V` in `L²(M)` there is
a localizing sequence `ρ n` with `E Q_{ρ n} < ∞` and `E (V² · Q)_{ρ n} < ∞`. -/
theorem exists_isLocalizingSequence_lintegral_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {M V Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hV : IsPredictableL2Integrand 𝓕 P M V) (hQ : IsPredictableCovariation 𝓕 P M M Q)
    (hQi : IsIncreasingProcess 𝓕 Q) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 ρ P ∧ ∀ n,
      ∫⁻ ω, terminalValue (stoppedProcess Q (ρ n)) ω ∂P < ∞ ∧
        ∫⁻ ω, ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ stoppedProcess Q (ρ n) t ω) ∂P < ∞ := by
  have hQvar (ω : Ω) : LocallyBoundedVariationOn (fun t ↦ Q t ω) Set.univ := locallyBoundedVariationOn_of_monotone (hQi.mono ω)
  have hfin := ae_increasingIntegral_lt_top_of_isPredictableL2Integrand h𝓕 hM hV hQ
  have hVm := ae_measurable_path_of_isPredictableProcess hV.isPredictableProcess
  have hV2 : IsPredictableProcess 𝓕 P fun s ω ↦ V s ω * V s ω := by
    obtain ⟨V', hV', h⟩ := hV.isPredictableProcess
    refine ⟨fun s ω ↦ V' s ω * V' s ω, StronglyMeasurable.mul hV' hV', ?_⟩
    filter_upwards [h] with ω h1 t
    rw [h1 t]
  have e (s : ℝ≥0) (ω : Ω) : ‖V s ω * V s ω‖ₑ = ‖V s ω‖ₑ ^ 2 := by rw [enorm_mul, sq]
  have hvm (ω : Ω) := (pathIntegral_spec (hQvar ω) (hQi.isRightContinuous ω)).2.2.2 (hQi.mono ω)
  have hint : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ V s ω * V s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ Q s ω) := by
    filter_upwards [hfin, hVm] with ω h1 h2 t
    refine integrableOn_of_lintegral_lt_top (h2.mul h2) ?_
    rw [(hvm ω).1]
    simpa only [e, increasingIntegral] using h1 t
  let K : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun s ω ↦ V s ω * V s ω) Q
  have hKeq : ∀ᵐ ω ∂P, ∀ t, ENNReal.ofReal (K t ω) = increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω := by
    filter_upwards [hint, hVm] with ω h1 h2 t
    have h3 := h1 t
    rw [(hvm ω).1] at h3
    change ENNReal.ofReal (pathIntegral (fun s ↦ V s ω * V s ω) (fun s ↦ Q s ω) t) = _
    rw [(hvm ω).2, ofReal_integral_eq_lintegral_ofReal h3 (.of_forall fun s ↦ mul_self_nonneg _), increasingIntegral]
    refine lintegral_congr fun s ↦ ?_
    rw [← e, Real.enorm_eq_ofReal (mul_self_nonneg _)]
  have hKmono : ∀ᵐ ω ∂P, Monotone fun t ↦ K t ω := by
    filter_upwards [hint] with ω h1 s t hst
    have h3 := h1 t
    rw [(hvm ω).1] at h3
    change pathIntegral (fun s ↦ V s ω * V s ω) (fun s ↦ Q s ω) s ≤ pathIntegral (fun s ↦ V s ω * V s ω) (fun s ↦ Q s ω) t
    rw [(hvm ω).2, (hvm ω).2]
    exact setIntegral_mono_set h3 (.of_forall fun s ↦ mul_self_nonneg _) (Set.Ioc_subset_Ioc_right hst).eventuallyLE
  have hKpred : IsPredictableProcess 𝓕 P K := by
    refine isPredictableProcess_finiteVariationIntegral h𝓕 hQ.isCadlag_compensator (.of_forall hQvar) hQ.isPredictableProcess hV2 ?_
    filter_upwards [hint] with ω h1 t using (h1 t).2
  have hKvar : HasLocallyFiniteVariation P K := hKmono.mono fun ω h ↦ locallyBoundedVariationOn_of_monotone h
  have hKcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ K t ω := by
    filter_upwards [hint, hKmono] with ω h1 h2
    exact ⟨isRightContinuous_pathIntegral (hQvar ω) (hQi.isRightContinuous ω) h1, fun t ↦ ⟨_, h2.tendsto_leftLim t⟩⟩
  obtain ⟨τ, hτ, h1⟩ := hQ.hasLocallyIntegrableVariation.exists_localizing
  obtain ⟨τ', hτ', h2⟩ := (hasLocallyIntegrableVariation_of_isPredictableProcess h𝓕 hKpred hKcad hKvar).exists_localizing
  refine ⟨min τ τ', hτ.min hτ', fun n ↦ ⟨lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (h1 n),
    lt_of_le_of_lt (lintegral_mono_ae ?_) (h2 n)⟩⟩
  · rw [← eVariationOn_stoppedProcess_eq_terminalValue (hQi.mono ω) (hQi.zero ω)]
    exact eVariationOn_stoppedProcess_mono (min_le_left _ _)
  · filter_upwards [hKeq, hKmono] with ω h3 h4
    refine le_trans ?_ (eVariationOn_stoppedProcess_mono (A := K) (σ := (min τ τ') n) (τ := τ' n) (min_le_right _ _))
    rw [eVariationOn_stoppedProcess_eq_terminalValue h4 (pathIntegral_zero_time _ _)]
    have hm := monotone_stoppedProcess (τ := (min τ τ') n) (hQi.mono ω)
    have hr := isRightContinuous_stoppedProcess (hQi.isRightContinuous ω) ((min τ τ') n)
    have h5 : ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂pathMeasure (fun t ↦ stoppedProcess Q ((min τ τ') n) t ω) =
        ⨆ k : ℕ, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (stoppedProcess Q ((min τ τ') n)) (k : ℝ≥0) ω := by
      have h6 : (⋃ k : ℕ, Set.Ioc (0 : ℝ≥0) (k : ℝ≥0)) = {0}ᶜ := by
        ext s
        simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_compl_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨k, h, _⟩ ↦ h.ne', fun h ↦ ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_ge s
        exact ⟨k, pos_iff_ne_zero.2 h, hk⟩
      have h7 : (pathMeasure fun t ↦ stoppedProcess Q ((min τ τ') n) t ω).restrict {0}ᶜ =
          pathMeasure fun t ↦ stoppedProcess Q ((min τ τ') n) t ω :=
        Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 (pathMeasure_singleton_zero hm hr))
      rw [← h7, ← h6]
      refine setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun i j hij ↦ Set.Ioc_subset_Ioc_right ?_)
      exact_mod_cast hij
    rw [h5]
    refine iSup_le fun k ↦ ?_
    rw [increasingIntegral_stoppedProcess_eq _ (hQi.mono ω) (hQi.isRightContinuous ω) (hQi.zero ω), ← h3]
    exact le_iSup (fun t ↦ ENNReal.ofReal (stoppedProcess K ((min τ τ') n) t ω)) (k : ℝ≥0)

/-- [kallenberg2021], Theorem 20.2 (Courrège, Kunita, Watanabe), existence and (ii): for a local
`L²`-martingale `M` and `V` in `L²(M)`, there is a local `L²`-martingale `V · M`, `0` at time `0`,
with `⟨V · M, N⟩ = V · ⟨M, N⟩` for every local `L²`-martingale `N`. -/
theorem exists_isL2MartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    (hV : IsPredictableL2Integrand 𝓕 P M V) : ∃ I : ℝ≥0 → Ω → ℝ, IsL2MartingaleIntegral 𝓕 P M V I := by
  obtain ⟨-, Q, hQc, hiff⟩ := isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale h𝓕 hM
  have hQ : IsPredictableCovariation 𝓕 P M M Q := (hiff Q).2 (.of_forall fun _ _ ↦ rfl)
  have hQi := hQc.isIncreasingProcess
  obtain ⟨ρ, hρ, hfin⟩ := exists_isLocalizingSequence_lintegral_lt_top h𝓕 hM hV hQ hQi
  -- the integrals up to the times `ρ n`
  have hex (n : ℕ) : ∃ I, IsL2MartingaleIntegral 𝓕 P (stoppedProcess M (ρ n)) V I := by
    have h1 := isPredictableCovariation_stoppedProcess h𝓕 hM hM hQ (hρ.isStoppingTime n)
    refine exists_isL2MartingaleIntegral_of_lintegral_lt_top h𝓕 h1.1
      (isPredictableL2Integrand_stoppedProcess h𝓕 hM hV (hρ.isStoppingTime n)) h1.2.2 ⟨fun t ↦ ?_, fun ω ↦ ?_, fun ω ↦
        monotone_stoppedProcess (hQi.mono ω), fun ω ↦ isRightContinuous_stoppedProcess (hQi.isRightContinuous ω) _⟩
      (hfin n).1 (hfin n).2
    · exact (stronglyAdapted_stoppedProcess_of_rc h𝓕 (fun t ↦ (hQi.adapted t).stronglyMeasurable)
        (.of_forall hQi.isRightContinuous) (hρ.isStoppingTime n) t).measurable
    · rw [stoppedProcess_zero_time, hQi.zero]
  choose I hI using hex
  -- they are consistent
  have hcons (n : ℕ) : Indistinguishable P (stoppedProcess (I n) (ρ n)) (stoppedProcess (I (n + 1)) (ρ n)) := by
    have h1 := isL2MartingaleIntegral_stopped_integrator h𝓕 (hI n) (hρ.isStoppingTime (n + 1))
    have h2 := isL2MartingaleIntegral_stopped_integrator h𝓕 (hI (n + 1)) (hρ.isStoppingTime n)
    rw [stoppedProcess_stoppedProcess] at h1 h2
    rw [inf_comm] at h2
    filter_upwards [isL2MartingaleIntegral_unique h𝓕 h1 h2, hρ.mono] with ω h3 h4 t
    have h5 := h3 (min (t : WithTop ℝ≥0) (ρ n ω)).untopA
    have h6 : (((min (t : WithTop ℝ≥0) (ρ n ω)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ ρ n ω := by
      rw [coe_untopA_min]
      exact min_le_right _ _
    rw [stoppedProcess_eq_of_le (h6.trans (h4 n.le_succ)), stoppedProcess_eq_of_le h6] at h5
    exact h5
  obtain ⟨Y, hYstop, hYval, hYad, -, -⟩ := exists_glue h𝓕 hρ hcons
  have hYa : StronglyAdapted 𝓕 Y := hYad fun n ↦ (hI n).isLocalL2Martingale.stronglyAdapted
  have hYn (n : ℕ) : IsLocalL2Martingale 𝓕 P (stoppedProcess Y (ρ n)) :=
    isLocalL2Martingale_congr h𝓕
      (isL2MartingaleIntegral_stopped_integrator h𝓕 (hI n) (hρ.isStoppingTime n)).isLocalL2Martingale (hYstop n).symm
  refine ⟨Y, hM, hV, isLocalL2Martingale_of_localizing h𝓕 hρ hYa hYn, ?_, fun N C hN hC ↦
    isSignedCompensator_of_localizing h𝓕 hρ fun n ↦ ?_⟩
  · filter_upwards [hYval, (hI 0).zero] with ω h1 h2
    rw [h1 0 0 bot_le, h2]
  · have h1 := (isPredictableCovariation_stoppedProcess h𝓕 hM hN hC (hρ.isStoppingTime n)).2.1
    have h2 := (hI n).isPredictableCovariation N _ hN h1
    have h3 := (isPredictableCovariation_stoppedProcess h𝓕 (hI n).isLocalL2Martingale hN h2 (hρ.isStoppingTime n)).2.2
    refine IsPredictableCovariation.congr h𝓕 h3 (hYstop n).symm (.of_forall fun _ _ ↦ rfl) ?_
    filter_upwards [indistinguishable_finiteVariationIntegral_stopped (V := V) hC (ρ n)] with ω h4 t
    have h5 : (((min (t : WithTop ℝ≥0) (ρ n ω)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ ρ n ω := by
      rw [coe_untopA_min]
      exact min_le_right _ _
    have h6 := h4 (min (t : WithTop ℝ≥0) (ρ n ω)).untopA
    rw [stoppedProcess_eq_of_le h5] at h6
    exact h6.symm

end Localization

end Kallenberg.Internal.Semimartingales
