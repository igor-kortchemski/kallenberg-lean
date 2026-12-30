/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.BoundedJumpDecomposition
public import Kallenberg.Internal.Semimartingales.MeanSquareIntegralContinuity
public import Kallenberg.Internal.Semimartingales.IncreasingIntegrals
public import Kallenberg.Internal.Semimartingales.LocalL2Martingales
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.Semimartingales.PathVariation
public import Kallenberg.Internal.Semimartingales.LocalMartingales

/-! # The integral for semimartingales: existence, uniqueness, independence of the decomposition

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SemimartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Paths of a locally bounded, predictable process -/

section Bounds

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Almost every path of a locally bounded process is bounded on every interval `(0, t]`. -/
theorem ae_exists_bound_of_isLocallyBoundedPredictable {V : ℝ≥0 → Ω → ℝ} (hV : IsLocallyBoundedPredictable 𝓕 P V) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ C : ℝ, ∀ s, 0 < s → s ≤ t → |V s ω| ≤ C := by
  obtain ⟨τ, hτ, hb⟩ := hV.exists_localizing
  choose C hC using hb
  filter_upwards [hτ.tendsto_top, ae_all_iff.2 hC] with ω h1 h2 t
  obtain ⟨n, hn⟩ := (h1.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  exact ⟨C n, fun s hs hst ↦ h2 n s hs ((WithTop.coe_le_coe.2 hst).trans (le_of_lt hn))⟩

/-- Used for [kallenberg2021], Theorem 20.4: the Stieltjes integrals of a locally bounded,
predictable process `V` exist. Outside one null set, the path of `V` is integrable on every `(0, t]`
for `|dx|`, for all right-continuous paths `x` of locally finite variation. -/
theorem ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable {V : ℝ≥0 → Ω → ℝ}
    (hV : IsLocallyBoundedPredictable 𝓕 P V) :
    ∀ᵐ ω ∂P, ∀ x : ℝ≥0 → ℝ, LocallyBoundedVariationOn x Set.univ → IsRightContinuous x →
      ∀ t : ℝ≥0, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure x) := by
  filter_upwards [ae_exists_bound_of_isLocallyBoundedPredictable hV,
    ae_measurable_path_of_isPredictableProcess hV.isPredictableProcess] with ω h1 h2 x hx hrc t
  obtain ⟨C, hC⟩ := h1 t
  exact integrableOn_pathVariationMeasure_of_bound hx hrc h2 hC

/-- The relation of being locally bounded and predictable only depends on the values on `(0, ∞)`,
among predictable processes. -/
theorem IsLocallyBoundedPredictable.congr {V V' : ℝ≥0 → Ω → ℝ} (hV : IsLocallyBoundedPredictable 𝓕 P V)
    (hV' : IsPredictableProcess 𝓕 P V') (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → V t ω = V' t ω) :
    IsLocallyBoundedPredictable 𝓕 P V' := by
  obtain ⟨τ, hτ, hb⟩ := hV.exists_localizing
  refine ⟨hV', τ, hτ, fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb n
  refine ⟨C, ?_⟩
  filter_upwards [hC, h] with ω h1 h2 t ht htn
  rw [← h2 t ht]
  exact h1 t ht htn

end Bounds

/-! ### Regularity of the Stieltjes integral -/

section Regularity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The Stieltjes integral only depends on the values of the integrand on `(0, ∞)`. -/
theorem finiteVariationIntegral_congr_of_pos {V V' : ℝ≥0 → Ω → ℝ} (A : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (h : ∀ t : ℝ≥0, 0 < t → V t ω = V' t ω) (t : ℝ≥0) :
    finiteVariationIntegral V A t ω = finiteVariationIntegral V' A t ω :=
  pathIntegral_congr _ fun s hs _ ↦ h s hs

/-- Used for [kallenberg2021], Theorem 20.4: for `A` adapted, regular and of locally finite
variation, and `V` locally bounded and predictable, the Stieltjes integral `V · A` is adapted, with
almost surely regular paths, `0` at time `0`, and of locally finite variation. -/
theorem finiteVariationIntegral_regular_of_isLocallyBoundedPredictable (h𝓕 : 𝓕.IsCompleteFor P) {A V : ℝ≥0 → Ω → ℝ}
    (hA : Adapted 𝓕 A) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) (hvar : HasLocallyFiniteVariation P A)
    (hV : IsLocallyBoundedPredictable 𝓕 P V) :
    Adapted 𝓕 (finiteVariationIntegral V A) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ finiteVariationIntegral V A t ω) ∧
      (∀ ω, finiteVariationIntegral V A 0 ω = 0) ∧ HasLocallyFiniteVariation P (finiteVariationIntegral V A) := by
  have hreg : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ finiteVariationIntegral V A t ω) Set.univ ∧
      IsRightContinuous fun t ↦ finiteVariationIntegral V A t ω := by
    filter_upwards [ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV, hcad, hvar] with ω h1 h2 h3
    have h4 := h1 _ h3 h2.isRightContinuous
    exact ⟨locallyBoundedVariationOn_pathIntegral h3 h2.isRightContinuous h4,
      isRightContinuous_pathIntegral h3 h2.isRightContinuous h4⟩
  refine ⟨?_, hreg.mono fun ω h ↦ isCadlag_of_isRightContinuous_of_locallyBoundedVariationOn h.1 h.2, fun ω ↦ pathIntegral_zero_time _ _, hreg.mono fun ω h ↦ h.1⟩
  obtain ⟨A', hA'a, hA'c, hA'v, hAA'⟩ := exists_isCadlag_indistinguishable_of_ae h𝓕 hA hcad hvar
  obtain ⟨V', hV', hVV'⟩ := hV.isPredictableProcess
  have h1 := adapted_finiteVariationIntegral_of_isCadlag hA'a (fun ω ↦ (hA'c ω).isRightContinuous) hA'v hV'.isStronglyProgressive
  have h2 : Indistinguishable P (finiteVariationIntegral V' A') (finiteVariationIntegral V A) := by
    filter_upwards [hAA', hVV'] with ω h3 h4 t
    simp only [finiteVariationIntegral, h3, h4]
  exact fun t ↦ (stronglyAdapted_of_indistinguishable h𝓕 (fun s ↦ (h1 s).stronglyMeasurable) h2 t).measurable

end Regularity

/-! ### The two integrals agree for a local `L²`-martingale of locally finite variation -/

section Agreement

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The Cauchy-Schwarz inequality on `(0, t]`, for a measure `μ ≤ ν`. -/
private lemma lintegral_enorm_le_rpow_mul_rpow {μ ν : Measure ℝ≥0} (hμν : μ ≤ ν) {v : ℝ≥0 → ℝ} (hv : Measurable v) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ∂μ ≤
      (∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) * μ (Set.Ioc 0 t) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (Set.Ioc 0 t)) Real.HolderConjugate.two_two
    (f := fun s ↦ ‖v s‖ₑ) (g := fun _ ↦ 1) hv.enorm.aemeasurable aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, setLIntegral_const, one_pow, one_mul] at h
  have h2 : ∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ^ 2 ∂μ ≤ ∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ^ 2 ∂ν :=
    lintegral_mono' (Measure.restrict_mono_measure hμν _) le_rfl
  have h3 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine h.trans ?_
  gcongr

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- Step for [kallenberg2021], Theorem 20.4: let `D` be a local `L²`-martingale of locally finite
variation, and `V` locally bounded and predictable. Then the integral `V · D` of Theorem 20.2 is the
Stieltjes integral. -/
theorem l2MartingaleIntegral_eq_finiteVariationIntegral (h𝓕 : 𝓕.IsCompleteFor P) {D V I : ℝ≥0 → Ω → ℝ}
    (hvar : HasLocallyFiniteVariation P D) (hV : IsLocallyBoundedPredictable 𝓕 P V) (hI : IsL2MartingaleIntegral 𝓕 P D V I) :
    Indistinguishable P I (finiteVariationIntegral V D) := by
  have hD := hI.integrator
  have hcad := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hD hD).1.2.1
  obtain ⟨-, Q, hQc, hiff⟩ := isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale h𝓕 hD
  have hQi := hQc.isIncreasingProcess
  have hQ : IsPredictableCovariation 𝓕 P D D Q := (hiff Q).2 (.of_forall fun _ _ ↦ rfl)
  obtain ⟨D', hD'a, hD'c, hD'v, hDD'⟩ :=
    exists_isCadlag_indistinguishable_of_ae h𝓕 (fun t ↦ (hD.stronglyAdapted t).measurable) hcad hvar
  -- the variation process, and the control `A`
  let v : ℝ≥0 → Ω → ℝ := fun t ω ↦ pathVariation (fun s ↦ D' s ω) t
  have hva : Adapted 𝓕 v := adapted_pathVariation hD'a fun ω ↦ (hD'c ω).isRightContinuous
  have hvm (ω : Ω) : Monotone fun t ↦ v t ω := monotone_pathVariation (hD'v ω)
  have hvr (ω : Ω) : IsRightContinuous fun t ↦ v t ω := isRightContinuous_pathVariation (hD'v ω) (hD'c ω).isRightContinuous
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q t ω + v t ω
  have hAm (ω : Ω) : Monotone fun t ↦ A t ω := (hQi.mono ω).add (hvm ω)
  have hAr (ω : Ω) : IsRightContinuous fun t ↦ A t ω := (hQi.isRightContinuous ω).fun_add (hvr ω)
  have hAadd (ω : Ω) : (pathMeasure fun t ↦ A t ω) = (pathMeasure fun t ↦ Q t ω) + pathMeasure fun t ↦ v t ω :=
    pathMeasure_add (hQi.mono ω) (hQi.isRightContinuous ω) (hvm ω) (hvr ω)
  have hQA (ω : Ω) : (pathMeasure fun t ↦ Q t ω) ≤ pathMeasure fun t ↦ A t ω := by
    rw [hAadd]
    exact Measure.le_add_right le_rfl
  have hvA (ω : Ω) : (pathMeasure fun t ↦ v t ω) ≤ pathMeasure fun t ↦ A t ω := by
    rw [hAadd]
    exact Measure.le_add_left le_rfl
  have hfin : ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) A t ω < ∞ := by
    filter_upwards [ae_exists_bound_of_isLocallyBoundedPredictable hV] with ω h1 t
    obtain ⟨C, hC⟩ := h1 t
    refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal C ^ 2) measurableSet_Ioc fun s hs ↦ ?_) ?_
    · refine pow_le_pow_left' ?_ 2
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hC s hs.1 hs.2)
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (pathMeasure_lt_top (hAm ω) (hAr ω) t)
  obtain ⟨W, hW, hWlim⟩ := exists_isElementary_tendsto_increasingIntegral (𝓕 := 𝓕) (P := P) (A := A) (V := V)
    (fun t ↦ ((hQi.adapted t).add (hva t)).mono (𝓕.le t) le_rfl) (.of_forall fun ω ↦ ⟨hAm ω, hAr ω⟩)
    one_le_two hV.isPredictableProcess (by simpa only [ENNReal.rpow_two] using hfin)
  simp only [ENNReal.rpow_two] at hWlim
  have hWI (n : ℕ) := isL2MartingaleIntegral_of_isElementary h𝓕 hD (hW n)
  -- the error `E n = W n - V`, written as a linear combination
  let E : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ 1 * (W n).toProcess t ω + (-1) * V t ω
  have hE (n : ℕ) (s : ℝ≥0) (ω : Ω) : E n s ω = (W n).toProcess s ω - V s ω := by
    simp only [E]
    ring
  have hEI (n : ℕ) : IsL2MartingaleIntegral 𝓕 P D (E n) fun t ω ↦ 1 * (W n).integral D t ω + (-1) * I t ω :=
    (isL2MartingaleIntegral_linear h𝓕 (hWI n) hI hI 1 (-1)).1
  have hElim : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun n ↦ increasingIntegral (fun s ω ↦ ‖E n s ω‖ₑ ^ 2) A t ω) atTop (𝓝 0) := by
    filter_upwards [hWlim] with ω h t
    simpa only [hE] using h t
  -- the part of `⟨D⟩`
  have h1 (k : ℕ) : TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ (W n).integral D s ω - I s ω) (k : ℝ≥0)) atTop (fun _ ↦ 0) := by
    have hlim : TendstoInMeasure P (fun n ↦ increasingIntegral (fun s ω ↦ ‖E n s ω‖ₑ ^ 2) Q ((k : ℝ≥0) + 1)) atTop (fun _ ↦ 0) := by
      refine tendstoInMeasure_zero_of_ae (fun n ↦ aemeasurable_increasingIntegral_pow hQi.adapted hQi.mono hQi.isRightContinuous
        (hEI n).integrand.isPredictableProcess 2 _) ?_
      filter_upwards [hElim] with ω h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ((k : ℝ≥0) + 1)) (fun _ ↦ zero_le)
        fun n ↦ lintegral_mono' (Measure.restrict_mono_measure (hQA ω) _) le_rfl
    refine tendstoInMeasure_zero_of_le (fun n ↦ .of_forall fun ω ↦ ?_)
      (tendstoInMeasure_runningSup_l2MartingaleIntegral h𝓕 (M := fun _ ↦ D) (Q := fun _ ↦ Q) hEI (fun _ ↦ hQ)
        (t := (k : ℝ≥0) + 1) hlim)
    rw [runningSup_congr (M' := fun t ω ↦ 1 * (W n).integral D t ω + (-1) * I t ω) fun s ↦ by ring]
    exact (monotone_runningSup_and_iSup_eq _ ω).1 (le_add_of_nonneg_right zero_le_one)
  -- the part of the variation
  have h2 (k : ℕ) : TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ (W n).integral D s ω - finiteVariationIntegral V D s ω) (k : ℝ≥0)) atTop (fun _ ↦ 0) := by
    have hlim : TendstoInMeasure P (fun n ↦ increasingIntegral (fun s ω ↦ ‖E n s ω‖ₑ ^ 1) v (k : ℝ≥0)) atTop (fun _ ↦ 0) := by
      refine tendstoInMeasure_zero_of_ae (fun n ↦ aemeasurable_increasingIntegral_pow hva hvm hvr
        (hEI n).integrand.isPredictableProcess 1 _) ?_
      filter_upwards [hElim, ae_all_iff.2 fun n ↦ ae_measurable_path_of_isPredictableProcess (hEI n).integrand.isPredictableProcess]
        with ω h h3
      have hc : (pathMeasure fun s ↦ v s ω) (Set.Ioc 0 (k : ℝ≥0)) ^ (1 / 2 : ℝ) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) (pathMeasure_lt_top (hvm ω) (hvr ω) _).ne
      have h4 := ENNReal.Tendsto.mul_const ((h (k : ℝ≥0)).ennrpow_const (1 / 2 : ℝ)) (Or.inr hc)
      rw [ENNReal.zero_rpow_of_pos (by norm_num), zero_mul] at h4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ ↦ zero_le) fun n ↦ ?_
      simp only [increasingIntegral, pow_one]
      exact lintegral_enorm_le_rpow_mul_rpow (hvA ω) (h3 n) _
    refine tendstoInMeasure_zero_of_le (fun n ↦ ?_) hlim
    obtain ⟨C, hC⟩ := (hW n).bounded
    filter_upwards [hDD', ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV,
      ae_measurable_path_of_isPredictableProcess (hWI n).integrand.isPredictableProcess] with ω h3 h4 h5
    have hx := hD'v ω
    have hr := (hD'c ω).isRightContinuous
    have hWi (t : ℝ≥0) : IntegrableOn (fun s ↦ (W n).toProcess s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ D' s ω) :=
      integrableOn_pathVariationMeasure_of_bound hx hr h5 fun s _ _ ↦ hC s ω
    have hVi := h4 _ hx hr
    have hDf : (fun s ↦ D s ω) = fun s ↦ D' s ω := funext h3
    have h6 (s : ℝ≥0) : (W n).integral D s ω - finiteVariationIntegral V D s ω =
        pathIntegral (fun s ↦ E n s ω) (fun s ↦ D' s ω) s := by
      rw [← finiteVariationIntegral_toProcess (W n) D (by rw [hDf]; exact hx) (by rw [hDf]; exact hr) s]
      simp only [finiteVariationIntegral, hDf, hE]
      exact (pathIntegral_sub hx hr (hWi s) (hVi s)).symm
    have h7 : IntegrableOn (fun s ↦ E n s ω) (Set.Ioc 0 (k : ℝ≥0)) (pathVariationMeasure fun s ↦ D' s ω) := by
      simp only [hE]
      exact (hWi _).sub (hVi _)
    simp only [runningSup, h6, increasingIntegral, pow_one]
    exact iSup_enorm_pathIntegral_le hx hr h7
  exact indistinguishable_of_runningSup_tendsto h1 h2

end Agreement

/-! ### Versions of the integrator and the integrand -/

section Versions

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A decomposition of a semi-martingale is a decomposition of every version of it. -/
theorem IsSemimartingaleDecomposition.congr (h𝓕 : 𝓕.IsCompleteFor P) {X X' M A : ℝ≥0 → Ω → ℝ}
    (h : IsSemimartingaleDecomposition 𝓕 P X M A) (hX : Indistinguishable P X X') : IsSemimartingaleDecomposition 𝓕 P X' M A :=
  { h with
    adapted := fun t ↦ (stronglyAdapted_of_indistinguishable h𝓕 (fun s ↦ (h.adapted s).stronglyMeasurable) hX t).measurable
    indistinguishable := hX.symm.trans h.indistinguishable }

/-- Used for [kallenberg2021], Theorem 20.2: the integral `V · M` only depends on the values of `V`
on `(0, ∞)`, among predictable processes. -/
theorem IsL2MartingaleIntegral.congr_integrand (h𝓕 : 𝓕.IsCompleteFor P) {M V V' I : ℝ≥0 → Ω → ℝ}
    (h : IsL2MartingaleIntegral 𝓕 P M V I) (hV' : IsPredictableProcess 𝓕 P V')
    (hVV' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → V t ω = V' t ω) : IsL2MartingaleIntegral 𝓕 P M V' I := by
  refine ⟨h.integrator, isPredictableL2Integrand_of_enorm_le hV' h.integrand (hVV'.mono fun ω h1 t ht ↦ (by rw [h1 t ht])),
    h.isLocalL2Martingale, h.zero, fun N C hN hC ↦ ?_⟩
  refine IsPredictableCovariation.congr h𝓕 (h.isPredictableCovariation N C hN hC) (.of_forall fun _ _ ↦ rfl)
    (.of_forall fun _ _ ↦ rfl) ?_
  filter_upwards [hVV'] with ω h1 t
  exact finiteVariationIntegral_congr_of_pos C h1 t

/-- Used for [kallenberg2021], Theorem 20.4: the relation `Y = V · X` is unchanged if the integrator
and the integral are replaced by indistinguishable processes, and the integrand by a predictable
process with, almost surely, the same values on `(0, ∞)`. -/
theorem IsPredictableIntegral.congr (h𝓕 : 𝓕.IsCompleteFor P) {X V Y X' V' Y' : ℝ≥0 → Ω → ℝ}
    (h : IsPredictableIntegral 𝓕 P X V Y) (hX : Indistinguishable P X X') (hV' : IsPredictableProcess 𝓕 P V')
    (hV : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → V t ω = V' t ω) (hY : Indistinguishable P Y Y') :
    IsPredictableIntegral 𝓕 P X' V' Y' := by
  obtain ⟨hVb, M, A, I, hdec, hI, hYI⟩ := h
  refine ⟨IsLocallyBoundedPredictable.congr hVb hV' hV, M, A, I, IsSemimartingaleDecomposition.congr h𝓕 hdec hX,
    IsL2MartingaleIntegral.congr_integrand h𝓕 hI hV' hV, ?_⟩
  filter_upwards [hY, hYI, hV] with ω h1 h2 h3 t
  rw [← h1 t, h2 t, finiteVariationIntegral_congr_of_pos A h3 t]

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- Used for [kallenberg2021], Theorem 20.2: the integral does not depend on the initial value of
the integrator, `V · (M - M_0) = V · M`. -/
theorem isL2MartingaleIntegral_sub_initial_iff (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M) :
    IsL2MartingaleIntegral 𝓕 P (fun t ω ↦ M t ω - M 0 ω) V I ↔ IsL2MartingaleIntegral 𝓕 P M V I := by
  constructor
  · intro h
    obtain ⟨Q, hQ, hfin⟩ := h.integrand.exists_lt_top
    exact ⟨hM, ⟨h.integrand.isPredictableProcess, Q, (isPredictableCovariation_sub_initial_iff h𝓕 hM hM).2.2 hQ, hfin⟩,
      h.isLocalL2Martingale, h.zero, fun N C hN hC ↦
        h.isPredictableCovariation N C hN ((isPredictableCovariation_sub_initial_iff h𝓕 hM hN).1.1 hC)⟩
  · intro h
    obtain ⟨Q, hQ, hfin⟩ := h.integrand.exists_lt_top
    exact ⟨isLocalL2Martingale_sub_initial h𝓕 hM,
      ⟨h.integrand.isPredictableProcess, Q, (isPredictableCovariation_sub_initial_iff h𝓕 hM hM).2.1 hQ, hfin⟩,
      h.isLocalL2Martingale, h.zero, fun N C hN hC ↦
        h.isPredictableCovariation N C hN ((isPredictableCovariation_sub_initial_iff h𝓕 hM hN).1.2 hC)⟩

end Versions

/-! ### The integral for semi-martingales -/

section Integral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Step for [kallenberg2021], Theorem 20.4, independence of the decomposition: if
`X = M + A = N + B`, where `M - M_0` and `N - N_0` are local `L²`-martingales, then
`V · (M - M_0) + V · A = V · (N - N_0) + V · B`. -/
theorem indistinguishable_l2MartingaleIntegral_add_finiteVariationIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {X M A N B V I J : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingaleDecomposition 𝓕 P X M A) (hX' : IsSemimartingaleDecomposition 𝓕 P X N B)
    (hV : IsLocallyBoundedPredictable 𝓕 P V) (hI : IsL2MartingaleIntegral 𝓕 P (fun t ω ↦ M t ω - M 0 ω) V I)
    (hJ : IsL2MartingaleIntegral 𝓕 P (fun t ω ↦ N t ω - N 0 ω) V J) :
    Indistinguishable P (fun t ω ↦ I t ω + finiteVariationIntegral V A t ω) fun t ω ↦ J t ω + finiteVariationIntegral V B t ω := by
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ 1 * (M t ω - M 0 ω) + (-1) * (N t ω - N 0 ω)
  have hD : IsL2MartingaleIntegral 𝓕 P D V fun t ω ↦ 1 * I t ω + (-1) * J t ω := (isL2MartingaleIntegral_linear h𝓕 hI hI hJ 1 (-1)).2
  have hDBA : ∀ᵐ ω ∂P, (fun t ↦ D t ω) = fun t ↦ B t ω - A t ω := by
    filter_upwards [hX.indistinguishable, hX'.indistinguishable, hX.zero_variation, hX'.zero_variation] with ω h1 h2 h3 h4
    funext t
    have h5 := h1 t
    have h6 := h2 t
    have h7 := h1 0
    have h8 := h2 0
    simp only [D]
    linarith
  have hvar : HasLocallyFiniteVariation P D := by
    filter_upwards [hDBA, hX.hasLocallyFiniteVariation, hX'.hasLocallyFiniteVariation] with ω h1 h2 h3
    rw [h1]
    exact locallyBoundedVariationOn_sub h3 h2
  filter_upwards [l2MartingaleIntegral_eq_finiteVariationIntegral h𝓕 hvar hV hD, hDBA, hX.hasLocallyFiniteVariation,
    hX'.hasLocallyFiniteVariation, hX.isCadlag_variation, hX'.isCadlag_variation,
    ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV] with ω h1 h2 a1 b1 a2 b2 h3 t
  have h4 := h1 t
  have h5 : finiteVariationIntegral V D t ω = finiteVariationIntegral V B t ω - finiteVariationIntegral V A t ω := by
    simp only [finiteVariationIntegral]
    rw [h2]
    exact pathIntegral_sub_integrator b1 b2.isRightContinuous a1 a2.isRightContinuous (h3 _ b1 b2.isRightContinuous t)
      (h3 _ a1 a2.isRightContinuous t)
  rw [h5] at h4
  linarith

/-- [kallenberg2021], proof of Theorem 20.4: the integral does not depend on the decomposition:
`V · X = V · (M - M_0) + V · A` for every decomposition `X = M + A` where `M - M_0` is a local
`L²`-martingale. -/
theorem isPredictableIntegral_iff (h𝓕 : 𝓕.IsCompleteFor P) {X M A V I : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleDecomposition 𝓕 P X M A) (hV : IsLocallyBoundedPredictable 𝓕 P V)
    (hI : IsL2MartingaleIntegral 𝓕 P (fun t ω ↦ M t ω - M 0 ω) V I) (Y : ℝ≥0 → Ω → ℝ) :
    IsPredictableIntegral 𝓕 P X V Y ↔ Indistinguishable P Y fun t ω ↦ I t ω + finiteVariationIntegral V A t ω := by
  constructor
  · rintro ⟨-, N, B, J, hdec, hJ, hY⟩
    exact hY.trans (indistinguishable_l2MartingaleIntegral_add_finiteVariationIntegral h𝓕 hdec hX hV hJ hI)
  · exact fun hY ↦ ⟨hV, M, A, I, hX, hI, hY⟩

/-- [kallenberg2021], Theorem 20.4 (Doléans-Dade, Meyer), existence and uniqueness: for a
semi-martingale `X` and a locally bounded, predictable process `V`, the integral `V · X` exists and
is almost surely unique. It is a semi-martingale, `0` at time `0`. -/
theorem exists_isPredictableIntegral_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X V : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hV : IsLocallyBoundedPredictable 𝓕 P V) :
    (∃ Y : ℝ≥0 → Ω → ℝ, IsPredictableIntegral 𝓕 P X V Y) ∧
      (∀ Y Y' : ℝ≥0 → Ω → ℝ, IsPredictableIntegral 𝓕 P X V Y → IsPredictableIntegral 𝓕 P X V Y' → Indistinguishable P Y Y') ∧
      ∀ Y : ℝ≥0 → Ω → ℝ, IsPredictableIntegral 𝓕 P X V Y → IsSemimartingale 𝓕 P Y ∧ ∀ᵐ ω ∂P, Y 0 ω = 0 := by
  obtain ⟨M, A, hdec, hM⟩ := exists_isSemimartingaleDecomposition_isLocalL2Martingale h𝓕 hX
  obtain ⟨I, hI⟩ := exists_isL2MartingaleIntegral h𝓕 hM (isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 hM hV)
  have hiff := isPredictableIntegral_iff h𝓕 hdec hV hI
  refine ⟨⟨_, (hiff _).2 (.of_forall fun _ _ ↦ rfl)⟩, fun Y Y' hY hY' ↦ ((hiff Y).1 hY).trans ((hiff Y').1 hY').symm, fun Y hY ↦ ?_⟩
  have hYI := (hiff Y).1 hY
  obtain ⟨hIl, hIc, -⟩ := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hI.isLocalL2Martingale hI.isLocalL2Martingale).1
  obtain ⟨h1, h2, h3, h4⟩ := finiteVariationIntegral_regular_of_isLocallyBoundedPredictable h𝓕 hdec.adapted_variation
    hdec.isCadlag_variation hdec.hasLocallyFiniteVariation hV
  constructor
  · have hsum : IsSemimartingaleDecomposition 𝓕 P (fun t ω ↦ I t ω + finiteVariationIntegral V A t ω) I (finiteVariationIntegral V A) :=
      { adapted := fun t ↦ (hIl.stronglyAdapted t).measurable.add (h1 t)
        isLocalMartingale := hIl
        isCadlag_martingale := hIc
        adapted_variation := h1
        isCadlag_variation := h2
        zero_variation := .of_forall h3
        hasLocallyFiniteVariation := h4
        indistinguishable := .of_forall fun _ _ ↦ rfl }
    exact ⟨I, finiteVariationIntegral V A, IsSemimartingaleDecomposition.congr h𝓕 hsum hYI.symm⟩
  · filter_upwards [hYI, hI.zero] with ω h5 h6
    rw [h5 0, h6, h3 ω, add_zero]

/-- The integral of Theorem 20.2 for the integrator `0` is `0`. -/
private lemma isL2MartingaleIntegral_zero (h𝓕 : 𝓕.IsCompleteFor P) {V : ℝ≥0 → Ω → ℝ} (hV : IsLocallyBoundedPredictable 𝓕 P V) :
    IsL2MartingaleIntegral 𝓕 P (fun _ _ ↦ 0) V fun _ _ ↦ 0 := by
  have h0 : IsLocalL2Martingale 𝓕 P fun _ _ ↦ 0 :=
    (isLocalL2Martingale_const_iff (ξ := fun _ : Ω ↦ (0 : ℝ)) measurable_const).2 (memLp_const 0)
  obtain ⟨J, hJ⟩ := exists_isL2MartingaleIntegral h𝓕 h0 (isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 h0 hV)
  refine IsL2MartingaleIntegral.congr h𝓕 hJ (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) ?_
  filter_upwards [l2MartingaleIntegral_eq_finiteVariationIntegral h𝓕 hasLocallyFiniteVariation_zero hV hJ] with ω h t
  exact (h t).trans (finiteVariationIntegral_zero_right V t ω)

/-- [kallenberg2021], Theorem 20.4: the integral extends the integral of Theorem 20.2 and the
Stieltjes integral. In particular the two agree for a local `L²`-martingale of locally finite
variation, when the integrand is predictable. -/
theorem isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {V : ℝ≥0 → Ω → ℝ}
    (hV : IsLocallyBoundedPredictable 𝓕 P V) :
    (∀ M I : ℝ≥0 → Ω → ℝ, IsLocalL2Martingale 𝓕 P M →
      (IsPredictableIntegral 𝓕 P M V I ↔ IsL2MartingaleIntegral 𝓕 P M V I)) ∧
      ∀ A Y : ℝ≥0 → Ω → ℝ, Adapted 𝓕 A → (∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) → HasLocallyFiniteVariation P A →
        (IsPredictableIntegral 𝓕 P A V Y ↔ Indistinguishable P Y (finiteVariationIntegral V A)) := by
  constructor
  · intro M I hM
    obtain ⟨hMl, hMc, -⟩ := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hM).1
    have hdec : IsSemimartingaleDecomposition 𝓕 P M M fun _ _ ↦ 0 :=
      { adapted := fun t ↦ (hM.stronglyAdapted t).measurable
        isLocalMartingale := hMl
        isCadlag_martingale := hMc
        adapted_variation := fun _ ↦ measurable_const
        isCadlag_variation := .of_forall fun _ ↦ IsCadlag.const
        zero_variation := .of_forall fun _ ↦ rfl
        hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
        indistinguishable := .of_forall fun _ _ ↦ (add_zero _).symm }
    obtain ⟨J, hJ⟩ := exists_isL2MartingaleIntegral h𝓕 hM (isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 hM hV)
    rw [isPredictableIntegral_iff h𝓕 hdec hV ((isL2MartingaleIntegral_sub_initial_iff h𝓕 hM).2 hJ)]
    simp only [finiteVariationIntegral_zero_right, add_zero]
    exact ⟨fun h ↦ IsL2MartingaleIntegral.congr h𝓕 hJ (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) h.symm,
      fun h ↦ isL2MartingaleIntegral_unique h𝓕 h hJ⟩
  · intro A Y hA hcad hvar
    have h0 : Measurable[𝓕 0] (A 0) := hA 0
    have hdec : IsSemimartingaleDecomposition 𝓕 P A (fun _ ↦ A 0) fun t ω ↦ A t ω - A 0 ω :=
      { adapted := hA
        isLocalMartingale := isLocalMartingale_const_of_stronglyMeasurable h0.stronglyMeasurable
        isCadlag_martingale := .of_forall fun _ ↦ IsCadlag.const
        adapted_variation := fun t ↦ (hA t).sub (h0.mono (𝓕.mono zero_le) le_rfl)
        isCadlag_variation := hcad.mono fun ω h ↦ h.fun_sub (IsCadlag.const (c := A 0 ω))
        zero_variation := .of_forall fun _ ↦ sub_self _
        hasLocallyFiniteVariation := hvar.mono fun ω h ↦
          locallyBoundedVariationOn_of_abs_sub_le (g := pathVariation fun t ↦ A t ω) fun s t hst ↦ by
            rw [sub_sub_sub_cancel_right]
            exact abs_sub_le_pathVariation_sub h hst
        indistinguishable := .of_forall fun ω t ↦ by ring }
    have hI : IsL2MartingaleIntegral 𝓕 P (fun _ ω ↦ A 0 ω - A 0 ω) V fun _ _ ↦ 0 := by
      simpa only [sub_self] using isL2MartingaleIntegral_zero h𝓕 hV
    rw [isPredictableIntegral_iff h𝓕 hdec hV hI]
    have h1 : Indistinguishable P (fun t ω ↦ 0 + finiteVariationIntegral V (fun t ω ↦ A t ω - A 0 ω) t ω)
        (finiteVariationIntegral V A) := by
      filter_upwards [hvar, hcad, ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV] with ω h2 h3 h4 t
      have h5 : LocallyBoundedVariationOn (fun _ : ℝ≥0 ↦ A 0 ω) Set.univ :=
        locallyBoundedVariationOn_of_abs_sub_le (g := fun _ ↦ 0) fun s t _ ↦ by simp
      have h6 : IsRightContinuous fun _ : ℝ≥0 ↦ A 0 ω := IsRightContinuous.const
      have h7 : pathIntegral (fun s ↦ V s ω) (fun _ ↦ A 0 ω) t = 0 := by
        simp [pathIntegral, pathVariation_const, pathMeasure_const]
      simp only [finiteVariationIntegral]
      rw [pathIntegral_sub_integrator h2 h3.isRightContinuous h5 h6 (h4 _ h2 h3.isRightContinuous t) (h4 _ h5 h6 t), h7]
      ring
    exact ⟨fun h ↦ h.trans h1, fun h ↦ h.trans h1.symm⟩

end Integral

end Kallenberg.Internal.Semimartingales
