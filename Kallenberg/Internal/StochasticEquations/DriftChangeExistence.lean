/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.WeakMartingaleSolutions
public import Kallenberg.BrownianCalculus.Novikov
public import Kallenberg.BrownianCalculus.ChangeOfMeasure
public import Kallenberg.BrownianCalculus.Girsanov

/-! # Change of the drift: weak existence

Used for the statements of `Kallenberg.StochasticEquations.CoefficientTransformations`.

The law of a solution `X` of the equation `(σ, b)` is changed by the density
`Z = exp (∑_j ∫ c_j(s, X) dB^j - ½ ∫ |c(s, X)|² ds)`, at all finite times. On `[0, T]` this is
Girsanov's theorem with a density on the whole space, for the drift `b + σ c 1_{[0, T]}`. The local
martingale problem for `(σ σ', b + σ c)` then follows, since the stopped processes `M^f` at the time
`t` only depend on the drift on `[0, t]`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.StochasticEquations

/-- The integral of `V` cut off after the time `T` is the integral of `V` stopped at `T`. -/
theorem isStochasticIntegral_indicator_const {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ} (hI : IsStochasticIntegral 𝓕 P M V I) (T : ℝ≥0) :
    IsStochasticIntegral 𝓕 P M (fun t ω ↦ if t ≤ T then V t ω else 0) (fun t ω ↦ I (min t T) ω) := by
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ T
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 T
  have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ ↦ 0) :=
    Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hI.integrator
  have hQ : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (Kallenberg.isCovariation_covariation h𝓕 hI.integrator hI.integrator).1
  have hVsm : IsSemimartingaleIntegrand 𝓕 P M V := ⟨M, fun _ _ ↦ 0, hdec, hI.integrand,
    Kallenberg.Internal.BrownianCalculus.isVariationIntegrand_zero_of_stronglyProgressive hI.integrand.isStronglyProgressive⟩
  have hIsm : IsSemimartingaleIntegral 𝓕 P M V I :=
    ((Kallenberg.isSemimartingaleIntegral_special_cases h𝓕).1 M hI.integrator hI.integrand).2 hI
  obtain ⟨-, hVH, hIH⟩ := Kallenberg.isSemimartingaleIntegral_stoppedProcess h𝓕 hVsm hIsm hτ
  have hHprog : IsStronglyProgressive 𝓕 (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) := by
    obtain ⟨N, A, _, hNV, _⟩ := hVH
    exact hNV.isStronglyProgressive
  have hH := (((Kallenberg.isSemimartingaleIntegrand_iff h𝓕 hdec hQ hHprog).1).1 hVH).1
  have h := ((Kallenberg.isSemimartingaleIntegral_special_cases h𝓕).1 M hI.integrator hH).1 hIH
  have h1 : (fun (t : ℝ≥0) (ω : Ω) ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) = fun t ω ↦ if t ≤ T then V t ω else 0 := by
    funext t ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, τ, WithTop.coe_le_coe]
  have h2 : stoppedProcess I τ = fun t ω ↦ I (min t T) ω := by
    funext t ω
    exact Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply I T t ω
  rwa [h1, h2] at h

open Kallenberg.Internal.StochasticCalculus

private lemma isStronglyProgressive_indicator_const {Ω F : Type*} {m : MeasurableSpace Ω}
    [TopologicalSpace F] [Zero F] {𝓕 : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → F}
    (hV : IsStronglyProgressive 𝓕 V) (T : ℝ≥0) :
    IsStronglyProgressive 𝓕 (fun t ω ↦ if t ≤ T then V t ω else 0) := by
  intro t
  have hset0 : MeasurableSet {s : Set.Iic t | (s : ℝ≥0) ≤ T} :=
    measurableSet_le measurable_subtype_coe measurable_const
  have hset : MeasurableSet[@MeasurableSpace.prod (Set.Iic t) Ω _ (𝓕 t)]
      ({s : Set.Iic t | (s : ℝ≥0) ≤ T} ×ˢ (Set.univ : Set Ω)) :=
    hset0.prod MeasurableSet.univ
  have hi := (hV t).indicator hset
  convert hi using 1
  ext ⟨s, ω⟩
  by_cases h : (s : ℝ≥0) ≤ T <;> simp [Set.indicator, h]

private lemma exists_isStochasticIntegral_bounded {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {r : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)}
    (hB : IsFiltrationBrownianVec 𝓕 P B) {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)}
    (hV : IsStronglyProgressive 𝓕 V) {K : ℝ} (hK : ∀ t ω j, |V t ω j| ≤ K) :
    ∃ J : Fin r → ℝ≥0 → Ω → ℝ, ∀ j, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω j) (fun t ω ↦ V t ω j) (J j) := by
  have hiso := (Kallenberg.Internal.BrownianCalculus.isIsotropicWithRate_brownian h𝓕).1 r B hB
  have hBm : ∀ j, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ B t ω j) := fun j ↦
    (Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_euclidean_iff h𝓕).1 hiso.isContinuousLocalMartingale j
  have hVp (j : Fin r) : IsStronglyProgressive 𝓕 (fun t ω ↦ V t ω j) := fun t ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_stronglyMeasurable (hV t)
  have hVI (j : Fin r) : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ B t ω j) (fun t ω ↦ V t ω j) :=
    isMartingaleIntegrand_of_bounded h𝓕 (hBm j) (hVp j) (.of_forall fun ω t ↦
      ⟨|K|, fun s _ ↦ (hK s ω j).trans (le_abs_self K)⟩)
  choose J hJ _ using fun j ↦ exists_isStochasticIntegral h𝓕 (hBm j) (hVI j)
  exact ⟨J, hJ⟩

private lemma enorm_sq_eq_ofReal_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    (x : E) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x)]

private lemma integral_norm_sq_indicator_const {Ω : Type*} {r : ℕ}
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)) (T t : ℝ≥0) (ω : Ω) :
    ∫ s in Set.Ioc 0 t, ‖if s ≤ T then V s ω else 0‖ ^ 2 ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 (min t T), ‖V s ω‖ ^ 2 ∂lebesgueNNReal := by
  have hind : (fun s ↦ ‖if s ≤ T then V s ω else 0‖ ^ 2) =
      (Set.Iic T).indicator (fun s ↦ ‖V s ω‖ ^ 2) := by
    funext s
    by_cases h : s ≤ T <;> simp [Set.indicator, h]
  rw [hind, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic]

private lemma lintegral_enorm_sq_indicator_const_le {Ω : Type*} {r : ℕ}
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)) {K : ℝ} (hK : ∀ t ω j, |V t ω j| ≤ K)
    (T : ℝ≥0) (ω : Ω) :
    ∫⁻ s, ‖if s ≤ T then V s ω else 0‖ₑ ^ 2 ∂lebesgueNNReal ≤
      ENNReal.ofReal ((r : ℝ) * K ^ 2) * (T : ℝ≥0∞) := by
  have hnorm (s : ℝ≥0) : ‖V s ω‖ ^ 2 ≤ (r : ℝ) * K ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ j, (V s ω).ofLp j ^ 2 ≤ ∑ _j : Fin r, K ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [sq_le_sq]
        simpa only [abs_abs] using (hK s ω j).trans (le_abs_self K)
      _ = (r : ℝ) * K ^ 2 := by simp
  have he (s : ℝ≥0) : ‖V s ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((r : ℝ) * K ^ 2) := by
    rw [enorm_sq_eq_ofReal_norm_sq]
    exact ENNReal.ofReal_le_ofReal (hnorm s)
  have hind : (fun s ↦ ‖if s ≤ T then V s ω else 0‖ₑ ^ 2) =
      (Set.Iic T).indicator (fun s ↦ ‖V s ω‖ₑ ^ 2) := by
    funext s
    by_cases h : s ≤ T <;> simp [Set.indicator, h]
  rw [hind]
  have hi := setLIntegral_indicator (μ := lebesgueNNReal) (s := Set.Iic T) (t := Set.univ) measurableSet_Iic
    (fun s ↦ ‖V s ω‖ₑ ^ 2)
  simp only [Measure.restrict_univ, Set.inter_univ] at hi
  rw [hi]
  calc
    (∫⁻ s in Set.Iic T, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal) ≤
        ∫⁻ _s in Set.Iic T, ENNReal.ofReal ((r : ℝ) * K ^ 2) ∂lebesgueNNReal :=
      lintegral_mono fun s ↦ he s
    _ = ENNReal.ofReal ((r : ℝ) * K ^ 2) * (T : ℝ≥0∞) := by
      rw [setLIntegral_const, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]

private theorem exists_girsanov_horizon {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {r : ℕ} {B V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)}
    (hB : IsFiltrationBrownianVec 𝓕 P B) (hV : IsStronglyProgressive 𝓕 V)
    {K : ℝ} (hK : ∀ t ω j, |V t ω j| ≤ K)
    {J : Fin r → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ j, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω j) (fun t ω ↦ V t ω j) (J j))
    (T : ℝ≥0) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧
      IsFiltrationBrownianVec 𝓕 Q (fun t ω ↦ B t ω -
        ∫ s in Set.Ioc 0 t, (if s ≤ T then V s ω else 0) ∂lebesgueNNReal) ∧
      IsLocalDensity 𝓕 P Q (stoppedProcess
        (realExponential (fun t ω ↦ ∑ j, J j t ω)
          (fun t ω ↦ ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal))
        (fun _ ↦ (T : WithTop ℝ≥0))) := by
  let W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r) := fun t ω ↦ if t ≤ T then V t ω else 0
  let JT : Fin r → ℝ≥0 → Ω → ℝ := fun j ↦ stoppedProcess (J j) (fun _ ↦ (T : WithTop ℝ≥0))
  have hW : IsStronglyProgressive 𝓕 W := isStronglyProgressive_indicator_const hV T
  have hJW (j : Fin r) : IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω j) (fun t ω ↦ W t ω j) (JT j) := by
    have h := isStochasticIntegral_indicator_const h𝓕 (hJ j) T
    convert h using 1
    · ext t ω
      by_cases ht : t ≤ T <;> simp [W, ht]
    · ext t ω
      exact Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply (J j) T t ω
  have hint : ∫⁻ ω, halfExp (∫⁻ s, ‖W s ω‖ₑ ^ 2 ∂lebesgueNNReal) ∂P < ∞ := by
    calc
      (∫⁻ ω, halfExp (∫⁻ s, ‖W s ω‖ₑ ^ 2 ∂lebesgueNNReal) ∂P) ≤
          ∫⁻ _ω, halfExp (ENNReal.ofReal ((r : ℝ) * K ^ 2) * (T : ℝ≥0∞)) ∂P := by
        apply lintegral_mono
        intro ω
        exact Kallenberg.Internal.BrownianCalculus.monotone_halfExp
          (lintegral_enorm_sq_indicator_const_le V hK T ω)
      _ = halfExp (ENNReal.ofReal ((r : ℝ) * K ^ 2) * (T : ℝ≥0∞)) := by
        rw [lintegral_const, measure_univ, mul_one]
      _ < ∞ := by
        have hq : ENNReal.ofReal ((r : ℝ) * K ^ 2) * (T : ℝ≥0∞) ≠ ∞ :=
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top).ne
        rw [← ENNReal.coe_toNNReal hq, Kallenberg.Internal.BrownianCalculus.halfExp_top_and_halfExp_coe.2]
        exact ENNReal.ofReal_lt_top
  obtain ⟨-, hmain⟩ := Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_sub_integral_and_isLocalDensity_realExponential
    h𝓕 hB hW hint
  let E : ℝ≥0 → Ω → ℝ := realExponential (fun t ω ↦ ∑ j, JT j t ω)
    (fun t ω ↦ ∫ s in Set.Ioc 0 t, ‖W s ω‖ ^ 2 ∂lebesgueNNReal)
  obtain ⟨ζ, hζ⟩ := (hmain JT hJW E rfl).1
  let Q : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (ζ ω)
  obtain ⟨hQ, hBQ, hden⟩ := (hmain JT hJW E rfl).2 ζ hζ
  refine ⟨Q, hQ, hBQ, ?_⟩
  have hE : E = stoppedProcess
      (realExponential (fun t ω ↦ ∑ j, J j t ω)
        (fun t ω ↦ ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal))
      (fun _ ↦ (T : WithTop ℝ≥0)) := by
    funext t ω
    rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply]
    simp only [E, realExponential]
    have hsum : (∑ j, JT j t ω) = ∑ j, J j (min t T) ω := by
      apply Finset.sum_congr rfl
      intro j _
      exact Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply (J j) T t ω
    rw [hsum, integral_norm_sq_indicator_const V T t ω]
  rw [← hE]
  exact hden

private theorem martingale_realExponential_bounded {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {r : ℕ} {B V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)}
    (hB : IsFiltrationBrownianVec 𝓕 P B) (hV : IsStronglyProgressive 𝓕 V)
    {K : ℝ} (hK : ∀ t ω j, |V t ω j| ≤ K)
    {J : Fin r → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ j, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω j) (fun t ω ↦ V t ω j) (J j)) :
    Martingale (realExponential (fun t ω ↦ ∑ j, J j t ω)
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal)) 𝓕 P := by
  let Z : ℝ≥0 → Ω → ℝ := realExponential (fun t ω ↦ ∑ j, J j t ω)
    (fun t ω ↦ ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal)
  have hmart (T : ℝ≥0) : Martingale (stoppedProcess Z (fun _ ↦ (T : WithTop ℝ≥0))) 𝓕 P := by
    obtain ⟨Q, hQ, -, hden⟩ := exists_girsanov_horizon h𝓕 hB hV hK hJ T
    let _ : IsProbabilityMeasure Q := hQ
    exact Kallenberg.Internal.BrownianCalculus.martingale_of_isLocalDensity hden
  change Martingale Z 𝓕 P
  refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
  · have h := (hmart t).stronglyAdapted t
    have heq : stoppedProcess Z (fun _ ↦ (t : WithTop ℝ≥0)) t = Z t := by
      funext ω
      rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply, min_self]
    rwa [heq] at h
  · have h := (hmart t).2 s t hst
    have heqt : stoppedProcess Z (fun _ ↦ (t : WithTop ℝ≥0)) t = Z t := by
      funext ω
      rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply, min_self]
    have heqs : stoppedProcess Z (fun _ ↦ (t : WithTop ℝ≥0)) s = Z s := by
      funext ω
      rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply, min_eq_left hst]
    rwa [heqt, heqs] at h

private lemma realExponential_zero_bounded {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {r : ℕ}
    {B V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)} {J : Fin r → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ j, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω j) (fun t ω ↦ V t ω j) (J j)) :
    ∀ᵐ ω ∂P, realExponential (fun t ω ↦ ∑ j, J j t ω)
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal) 0 ω = 1 := by
  filter_upwards [ae_all_iff.2 fun j ↦ (hJ j).zero] with ω hω
  simp [realExponential, hω]

private lemma realExponential_nonneg {Ω : Type*} {r : ℕ} (J : Fin r → ℝ≥0 → Ω → ℝ)
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)) (t : ℝ≥0) (ω : Ω) :
    0 ≤ realExponential (fun t ω ↦ ∑ j, J j t ω)
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal) t ω := by
  exact (Real.exp_pos _).le

private noncomputable def pathConditionalDensity {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} (X : Ω → C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) :
    C(ℝ≥0, Fin d → ℝ) → ℝ :=
  Classical.choose (Measurable.exists_eq_measurable_comp
    (mY := evalFiltration (Fin d → ℝ) t)
    (MeasureTheory.stronglyMeasurable_condExp
      (m := MeasurableSpace.comap X (evalFiltration (Fin d → ℝ) t))
      (m₀ := m) (μ := P) (f := Z t)).measurable)

private lemma measurable_pathConditionalDensity {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} (X : Ω → C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) :
    Measurable[evalFiltration (Fin d → ℝ) t] (pathConditionalDensity (P := P) (Z := Z) X t) := by
  exact (Classical.choose_spec (Measurable.exists_eq_measurable_comp
    (mY := evalFiltration (Fin d → ℝ) t)
    (MeasureTheory.stronglyMeasurable_condExp
      (m := MeasurableSpace.comap X (evalFiltration (Fin d → ℝ) t))
      (m₀ := m) (μ := P) (f := Z t)).measurable)).1

private lemma pathConditionalDensity_comp {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} (X : Ω → C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) :
    P[Z t | MeasurableSpace.comap X (evalFiltration (Fin d → ℝ) t)] =
      fun ω ↦ pathConditionalDensity (P := P) (Z := Z) X t (X ω) := by
  exact Classical.choose_spec (Measurable.exists_eq_measurable_comp
    (mY := evalFiltration (Fin d → ℝ) t)
    (MeasureTheory.stronglyMeasurable_condExp
      (m := MeasurableSpace.comap X (evalFiltration (Fin d → ℝ) t))
      (m₀ := m) (μ := P) (f := Z t)).measurable) |>.2

private theorem martingale_pathConditionalDensity {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {Z : ℝ≥0 → Ω → ℝ} (hZ : Martingale Z 𝓕 P)
    {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Adapted 𝓕 fun t ω ↦ X ω t) :
    Martingale (pathConditionalDensity (P := P) (Z := Z) X)
      (evalFiltration (Fin d → ℝ)) (P.map X) := by
  have hXm : Measurable X := measurable_of_adapted_eval hX
  let 𝓗 : Filtration ℝ≥0 m := (evalFiltration (Fin d → ℝ)).comap X hXm
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ pathConditionalDensity (P := P) (Z := Z) X t (X ω)
  have hN (t : ℝ≥0) : N t = P[Z t | 𝓗 t] := (pathConditionalDensity_comp X t).symm
  have hle (t : ℝ≥0) : 𝓗 t ≤ 𝓕 t := (measurable_evalFiltration_of_adapted hX t).comap_le
  have had : StronglyAdapted 𝓗 N := fun t ↦
    ((measurable_pathConditionalDensity X t).comp (comap_measurable X)).stronglyMeasurable
  have hmart : Martingale N 𝓗 P := by
    refine ⟨had, fun s t hst ↦ ?_⟩
    calc
      P[N t | 𝓗 s] =ᵐ[P] P[P[Z t | 𝓗 t] | 𝓗 s] := by rw [← hN t]
      _ =ᵐ[P] P[Z t | 𝓗 s] := condExp_condExp_of_le (𝓗.mono hst) (𝓗.le t)
      _ =ᵐ[P] P[P[Z t | 𝓕 s] | 𝓗 s] := (condExp_condExp_of_le (hle s) (𝓕.le s)).symm
      _ =ᵐ[P] P[Z s | 𝓗 s] := condExp_congr_ae (hZ.2 s t hst)
      _ =ᵐ[P] N s := (hN s).symm.eventuallyEq
  refine martingale_map hXm (fun t ↦ comap_measurable X)
    (fun t ↦ (measurable_pathConditionalDensity X t).stronglyMeasurable) hmart

private lemma ae_nonneg_pathConditionalDensity {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {Z : ℝ≥0 → Ω → ℝ} (hZn : ∀ t, ∀ᵐ ω ∂P, 0 ≤ Z t ω)
    {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Adapted 𝓕 fun t ω ↦ X ω t) (t : ℝ≥0) :
    ∀ᵐ x ∂(P.map X), 0 ≤ pathConditionalDensity (P := P) (Z := Z) X t x := by
  have hXm : Measurable X := measurable_of_adapted_eval hX
  have hm : Measurable (pathConditionalDensity (P := P) (Z := Z) X t) :=
    (measurable_pathConditionalDensity X t).mono ((evalFiltration (Fin d → ℝ)).le t) le_rfl
  refine (ae_map_iff hXm.aemeasurable (measurableSet_le measurable_const hm)).2 ?_
  filter_upwards [condExp_nonneg (hZn t)] with ω hω
  rw [← congrFun (pathConditionalDensity_comp X t) ω]
  exact hω

private lemma ae_pathConditionalDensity_zero {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {Z : ℝ≥0 → Ω → ℝ} (hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Adapted 𝓕 fun t ω ↦ X ω t) :
    ∀ᵐ x ∂(P.map X), pathConditionalDensity (P := P) (Z := Z) X 0 x = 1 := by
  have hXm : Measurable X := measurable_of_adapted_eval hX
  have hm : Measurable (pathConditionalDensity (P := P) (Z := Z) X 0) :=
    (measurable_pathConditionalDensity X 0).mono ((evalFiltration (Fin d → ℝ)).le 0) le_rfl
  refine (ae_map_iff hXm.aemeasurable (measurableSet_eq_fun hm measurable_const)).2 ?_
  have hle : MeasurableSpace.comap X (evalFiltration (Fin d → ℝ) 0) ≤ m :=
    (measurable_evalFiltration_of_adapted hX 0).comap_le.trans (𝓕.le 0)
  filter_upwards [(condExp_congr_ae hZ0).trans
    (ae_of_all _ fun ω ↦ by rw [condExp_const hle])] with ω hω
  rw [← congrFun (pathConditionalDensity_comp X 0) ω]
  exact hω

private lemma measurable_toContinuousPath_filtration {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0) :
    Measurable[evalFiltration E t, Filtration.pathInduced Continuous t]
      (MeasurableEquiv.continuousMapToFun ℝ≥0 E) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (MeasurableEquiv.continuousMapToFun ℝ≥0 E)
    (⨆ s ≤ t, MeasurableSpace.comap (fun x : ContinuousPath E ↦ x.1 s) inferInstance) ≤
      ⨆ s ≤ t, MeasurableSpace.comap (fun x : C(ℝ≥0, E) ↦ x s) inferInstance
  simp only [MeasurableSpace.comap_iSup]
  refine iSup₂_le fun s hs ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact (measurable_iff_comap_le.2 (le_iSup₂
    (f := fun s (_ : s ≤ t) ↦ MeasurableSpace.comap (fun x : C(ℝ≥0, E) ↦ x s) inferInstance) s hs)).comap_le

private lemma measurable_ofContinuousPath_filtration {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0) :
    Measurable[Filtration.pathInduced Continuous t, evalFiltration E t]
      (MeasurableEquiv.continuousMapToFun ℝ≥0 E).symm := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (MeasurableEquiv.continuousMapToFun ℝ≥0 E).symm
    (⨆ s ≤ t, MeasurableSpace.comap (fun x : C(ℝ≥0, E) ↦ x s) inferInstance) ≤
      ⨆ s ≤ t, MeasurableSpace.comap (fun x : ContinuousPath E ↦ x.1 s) inferInstance
  simp only [MeasurableSpace.comap_iSup]
  refine iSup₂_le fun s hs ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact (measurable_iff_comap_le.2 (le_iSup₂
    (f := fun s (_ : s ≤ t) ↦ MeasurableSpace.comap (fun x : ContinuousPath E ↦ x.1 s) inferInstance) s hs)).comap_le

private theorem exists_isLocalDensity_pathConditionalDensity {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {Z : ℝ≥0 → Ω → ℝ} (hZ : Martingale Z 𝓕 P) (hZn : ∀ t, ∀ᵐ ω ∂P, 0 ≤ Z t ω)
    (hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 1) {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Adapted 𝓕 fun t ω ↦ X ω t) :
    ∃ Q : Measure C(ℝ≥0, Fin d → ℝ), IsProbabilityMeasure Q ∧
      IsLocalDensity (evalFiltration (Fin d → ℝ)) (P.map X) Q
        (pathConditionalDensity (P := P) (Z := Z) X) := by
  let e : C(ℝ≥0, Fin d → ℝ) ≃ᵐ ContinuousPath (Fin d → ℝ) :=
    MeasurableEquiv.continuousMapToFun ℝ≥0 (Fin d → ℝ)
  let ρ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ := pathConditionalDensity (P := P) (Z := Z) X
  let ρ' : ℝ≥0 → ContinuousPath (Fin d → ℝ) → ℝ := fun t y ↦ ρ t (e.symm y)
  have hρ : Martingale ρ (evalFiltration (Fin d → ℝ)) (P.map X) := martingale_pathConditionalDensity hZ hX
  have hρ' : Martingale ρ' (Filtration.pathInduced Continuous) ((P.map X).map e) := by
    refine martingale_map e.measurable (fun t ↦ measurable_toContinuousPath_filtration t) (fun t ↦ ?_) hρ
    exact ((hρ.stronglyAdapted t).comp_measurable (measurable_ofContinuousPath_filtration t))
  have hQ0 : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_adapted_eval hX).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (P.map X) := hQ0
  let _ : IsProbabilityMeasure ((P.map X).map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 hQ0
  have h0 (t : ℝ≥0) : ∀ᵐ y ∂((P.map X).map e), 0 ≤ ρ' t y := by
    have hm : Measurable (ρ' t) := ((hρ'.stronglyAdapted t).mono
      ((Filtration.pathInduced Continuous).le t)).measurable
    refine (ae_map_iff e.measurable.aemeasurable (measurableSet_le measurable_const hm)).2 ?_
    filter_upwards [ae_nonneg_pathConditionalDensity hZn hX t] with x hx
    simpa only [ρ', e, MeasurableEquiv.symm_apply_apply] using hx
  have h1 : ∀ᵐ y ∂((P.map X).map e), ρ' 0 y = 1 := by
    have hm : Measurable (ρ' 0) := ((hρ'.stronglyAdapted 0).mono
      ((Filtration.pathInduced Continuous).le 0)).measurable
    refine (ae_map_iff e.measurable.aemeasurable (measurableSet_eq_fun hm measurable_const)).2 ?_
    filter_upwards [ae_pathConditionalDensity_zero hZ0 hX] with x hx
    simpa only [ρ', e, MeasurableEquiv.symm_apply_apply] using hx
  obtain ⟨Q', hQ', hden⟩ := Kallenberg.Internal.BrownianCalculus.exists_isLocalDensity_continuousPath hρ' h0 h1
  let _ : IsProbabilityMeasure Q' := hQ'
  let Q : Measure C(ℝ≥0, Fin d → ℝ) := Q'.map e.symm
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 hQ'
  refine ⟨Q, hQ, ?_⟩
  refine ⟨fun t ↦ by
      have he : Measurable[evalFiltration (Fin d → ℝ) t, Filtration.pathInduced Continuous t] e :=
        measurable_toContinuousPath_filtration (E := Fin d → ℝ) t
      have h := (hden.stronglyAdapted t).comp_measurable he
      change StronglyMeasurable[evalFiltration (Fin d → ℝ) t] (ρ' t ∘ e) at h
      simpa only [Function.comp_def, ρ', e, MeasurableEquiv.symm_apply_apply] using h,
    fun t ↦ ?_, fun t A hA ↦ ?_⟩
  · have hm : Measurable (ρ t) := ((hρ.stronglyAdapted t).mono ((evalFiltration _).le t)).measurable
    have hmap : ((P.map X).map e).map e.symm = P.map X := by
      rw [Measure.map_map e.symm.measurable e.measurable]
      simp only [Function.comp_def, e, MeasurableEquiv.symm_apply_apply]
      exact Measure.map_id
    have hset : MeasurableSet {x | 0 ≤ ρ t x} := measurableSet_le measurable_const hm
    have hnon := hden.nonneg t
    rw [← hmap]
    exact (ae_map_iff e.symm.measurable.aemeasurable hset).2 hnon
  · have hA'f : MeasurableSet[Filtration.pathInduced Continuous t] (e.symm ⁻¹' A) :=
      (measurable_ofContinuousPath_filtration (E := Fin d → ℝ) t) hA
    have hA' : MeasurableSet (e.symm ⁻¹' A) := (Filtration.pathInduced Continuous).le t _ hA'f
    have hmeasA : MeasurableSet A := (evalFiltration _).le t A hA
    have hρmeas : Measurable (ρ t) := ((hρ.stronglyAdapted t).mono ((evalFiltration _).le t)).measurable
    calc
      Q A = Q' (e.symm ⁻¹' A) := Measure.map_apply e.symm.measurable hmeasA
      _ = ∫⁻ y in e.symm ⁻¹' A, ENNReal.ofReal (ρ' t y) ∂((P.map X).map e) := hden.measure_eq t _ hA'f
      _ = ∫⁻ x in e ⁻¹' (e.symm ⁻¹' A), ENNReal.ofReal (ρ t (e.symm (e x))) ∂(P.map X) := by
        apply setLIntegral_map hA'
        exact hρmeas.comp e.symm.measurable |>.ennreal_ofReal
        exact e.measurable
      _ = ∫⁻ x in A, ENNReal.ofReal (ρ t x) ∂(P.map X) := by
        have hset : e ⁻¹' (e.symm ⁻¹' A) = A := by
          ext x
          simp only [Set.mem_preimage, e, MeasurableEquiv.symm_apply_apply]
        rw [hset]
        apply setLIntegral_congr_fun hmeasA
        intro x _
        simp only [e, MeasurableEquiv.symm_apply_apply]

private lemma integrableOn_pathVariationMeasure_density_iff {a : ℝ≥0 → ℝ}
    (ha : ∀ t, IntegrableOn a (Set.Ioc 0 t) lebesgueNNReal) (u : ℝ≥0 → ℝ) (t : ℝ≥0) :
    IntegrableOn u (Set.Ioc 0 t) (pathVariationMeasure fun t ↦ ∫ s in Set.Ioc 0 t, a s ∂lebesgueNNReal) ↔
      IntegrableOn (fun s ↦ u s * a s) (Set.Ioc 0 t) lebesgueNNReal := by
  rw [Kallenberg.Internal.BrownianCalculus.setIntegral_eq_pathIntegral,
    integrableOn_pathVariationMeasure_pathIntegral_iff Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe
      NNReal.continuous_coe.isRightContinuous
      (by simpa only [Kallenberg.Internal.BrownianCalculus.pathVariationMeasure_coe] using ha),
    Kallenberg.Internal.BrownianCalculus.pathVariationMeasure_coe]

private lemma isVariationIntegrand_integral_density {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {w V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyProgressive 𝓕 V)
    (hw : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ w s ω) (Set.Ioc 0 t) lebesgueNNReal)
    (hVw : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ V s ω * w s ω) (Set.Ioc 0 t) lebesgueNNReal) :
    IsVariationIntegrand 𝓕 P (fun t ω ↦ ∫ s in Set.Ioc 0 t, w s ω ∂lebesgueNNReal) V := by
  refine ⟨hV, ?_⟩
  filter_upwards [hw, hVw] with ω hω hVω t
  exact hasFiniteIntegral_iff_enorm.1
    (((integrableOn_pathVariationMeasure_density_iff (fun u ↦ hω u) (fun s ↦ V s ω) t).2 (hVω t)).hasFiniteIntegral)

private lemma isVariationIntegrand_neg_integral_density {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {w V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyProgressive 𝓕 V)
    (hw : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ w s ω) (Set.Ioc 0 t) lebesgueNNReal)
    (hVw : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ V s ω * w s ω) (Set.Ioc 0 t) lebesgueNNReal) :
    IsVariationIntegrand 𝓕 P (fun t ω ↦ -(∫ s in Set.Ioc 0 t, w s ω ∂lebesgueNNReal)) V := by
  have h := isVariationIntegrand_integral_density hV hw hVw
  refine ⟨h.isStronglyProgressive, ?_⟩
  filter_upwards [h.lt_top, hw] with ω hlt hω t
  have heq : (fun u ↦ -(∫ s in Set.Ioc 0 u, w s ω ∂lebesgueNNReal)) =
      fun u ↦ (-1 : ℝ) * (∫ s in Set.Ioc 0 u, w s ω ∂lebesgueNNReal) := by
    funext u
    ring
  rw [heq, pathVariationMeasure_const_mul (-1) (locallyBoundedVariationOn_integral_Ioc hω) (continuous_integral_Ioc hω).isRightContinuous]
  simpa using hlt t

private lemma isSemimartingaleIntegral_sub_integral_density {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M V w I : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsStronglyProgressive 𝓕 V)
    (hI : IsStochasticIntegral 𝓕 P M V I) (hw : IsStronglyProgressive 𝓕 w)
    (hwi : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ w s ω) (Set.Ioc 0 t) lebesgueNNReal)
    (hVw : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ V s ω * w s ω) (Set.Ioc 0 t) lebesgueNNReal) :
    IsSemimartingaleIntegrand 𝓕 P (fun t ω ↦ M t ω - ∫ s in Set.Ioc 0 t, w s ω ∂lebesgueNNReal) V ∧
      IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ M t ω - ∫ s in Set.Ioc 0 t, w s ω ∂lebesgueNNReal) V
        (fun t ω ↦ I t ω - ∫ s in Set.Ioc 0 t, V s ω * w s ω ∂lebesgueNNReal) := by
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s in Set.Ioc 0 t, w s ω ∂lebesgueNNReal
  have hAad : Adapted 𝓕 A := (isStronglyProgressive_integral_Ioc hw).stronglyAdapted.adapted
  have hAc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω := hwi.mono fun ω h ↦ continuous_integral_Ioc h
  have hAv : HasLocallyFiniteVariation P A := hwi.mono fun ω h ↦ locallyBoundedVariationOn_integral_Ioc h
  have hA0 : ∀ᵐ ω ∂P, A 0 ω = 0 := .of_forall fun _ ↦ by simp [A]
  have h0 : IsContinuousLocalMartingale 𝓕 P (fun _ _ ↦ (0 : ℝ)) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).1
  have hAdec : IsContinuousSemimartingaleDecomposition 𝓕 P A (fun _ _ ↦ 0) A :=
    ⟨hAad, h0, hAad, hAc, hA0, hAv, .of_forall fun _ _ ↦ (zero_add _).symm⟩
  have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ M t ω - A t ω) M (fun t ω ↦ -A t ω) := by
    have h := Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingaleDecomposition.sub h𝓕
      (Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hM) hAdec
    convert h using 1
    · ext t ω
      simp
    · ext t ω
      simp
  have hVar : IsVariationIntegrand 𝓕 P (fun t ω ↦ -A t ω) V :=
    isVariationIntegrand_neg_integral_density hV hwi hVw
  have hsem := (Kallenberg.isSemimartingaleIntegral_iff h𝓕 hdec hI hVar).1
  refine ⟨⟨M, fun t ω ↦ -A t ω, hdec, hI.integrand, hVar⟩, ?_⟩
  refine IsSemimartingaleIntegral.congr h𝓕 hsem (Indistinguishable.refl P _) ?_
  filter_upwards [hwi, hVw, hAv] with ω hω hVω hAvω t
  change I t ω + pathIntegral (fun s ↦ V s ω) (fun s ↦ -A s ω) t =
    I t ω - ∫ s in Set.Ioc 0 t, V s ω * w s ω ∂lebesgueNNReal
  rw [show (fun s ↦ -A s ω) = fun s ↦ (-1 : ℝ) * A s ω from funext fun s ↦ by ring,
    pathIntegral_const_mul_integrator (-1) _ (locallyBoundedVariationOn_integral_Ioc hω)
      (continuous_integral_Ioc hω).isRightContinuous,
    Kallenberg.Internal.BrownianCalculus.pathIntegral_density hω (hVω t)]
  ring

private lemma isStochasticIntegral_completed_of_isLocalDensity {Ω : Type*} {m : MeasurableSpace Ω}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {Z N V Y : ℝ≥0 → Ω → ℝ}
    (h𝓕 : 𝓕.IsCompleteFor P) (hden : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω)
    (hQ : (𝓕.completed Q).IsCompleteFor Q.completion)
    (hN : IsContinuousLocalMartingale (𝓕.completed Q) Q.completion N)
    (hVsm : IsSemimartingaleIntegrand 𝓕 P N V)
    (hsem : IsSemimartingaleIntegral 𝓕 P N V Y) :
    IsStochasticIntegral (𝓕.completed Q) Q.completion N V Y := by
  let _ : IsProbabilityMeasure Q.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion Q
  let _ : (𝓕.completed Q).IsRightContinuous :=
    (Kallenberg.Internal.BrownianCalculus.isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)).1
  obtain ⟨hVsmQ, htransfer⟩ :=
    Kallenberg.Internal.BrownianCalculus.isSemimartingaleIntegrand_and_isSemimartingaleIntegral_completed
      h𝓕 hden hZc hVsm
  have hsemQ : IsSemimartingaleIntegral (𝓕.completed Q) Q.completion N V Y :=
    (htransfer Y hsem Y).2 (Indistinguishable.refl Q Y)
  have hdec := Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hN
  have hcov := (isCovariation_covariation hQ hN hN).1
  have hVprog : IsStronglyProgressive (𝓕.completed Q) V := by
    obtain ⟨M, A, -, hV, -⟩ := hVsmQ
    exact hV.isStronglyProgressive
  have hVQ : IsMartingaleIntegrand (𝓕.completed Q) Q.completion N V :=
    (((Kallenberg.isSemimartingaleIntegrand_iff hQ hdec hcov hVprog).1).1 hVsmQ).1
  exact ((Kallenberg.isSemimartingaleIntegral_special_cases hQ).1 N hN hVQ).1 hsemQ

private lemma measure_eq_of_isLocalDensity_pathConditionalDensity {Ω : Type*} {m : MeasurableSpace Ω}
    {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {Z : ℝ≥0 → Ω → ℝ} (hZ : Martingale Z 𝓕 P) (hZn : ∀ t, ∀ᵐ ω ∂P, 0 ≤ Z t ω)
    {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Adapted 𝓕 fun t ω ↦ X ω t)
    {Qc : Measure C(ℝ≥0, Fin d → ℝ)}
    (hden : IsLocalDensity (evalFiltration (Fin d → ℝ)) (P.map X) Qc
      (pathConditionalDensity (P := P) (Z := Z) X))
    (t : ℝ≥0) (A : Set (C(ℝ≥0, Fin d → ℝ))) (hA : MeasurableSet[evalFiltration (Fin d → ℝ) t] A) :
    Qc A = ∫⁻ ω in X ⁻¹' A, ENNReal.ofReal (Z t ω) ∂P := by
  let ρ : C(ℝ≥0, Fin d → ℝ) → ℝ := pathConditionalDensity (P := P) (Z := Z) X t
  have hXm : Measurable X := measurable_of_adapted_eval hX
  have hAamb : MeasurableSet A := (evalFiltration (Fin d → ℝ)).le t A hA
  have hρm : Measurable ρ := (measurable_pathConditionalDensity (P := P) (Z := Z) X t).mono
    ((evalFiltration (Fin d → ℝ)).le t) le_rfl
  have hpre : MeasurableSet (X ⁻¹' A) := hXm hAamb
  have h1 : Qc A = ∫⁻ x in A, ENNReal.ofReal (ρ x) ∂(P.map X) := hden.measure_eq t A hA
  have h2 : (∫⁻ x in A, ENNReal.ofReal (ρ x) ∂(P.map X)) =
      ∫⁻ ω in X ⁻¹' A, ENNReal.ofReal (ρ (X ω)) ∂P := by
    simpa only [Function.comp_def] using
      (MeasureTheory.setLIntegral_map (μ := P) (g := X) (f := fun x ↦ ENNReal.ofReal (ρ x))
        hAamb hρm.ennreal_ofReal hXm)
  have hH : MeasurableSpace.comap X (evalFiltration (Fin d → ℝ) t) ≤ m :=
    (measurable_evalFiltration_of_adapted hX t).comap_le.trans (𝓕.le t)
  have hρcomp : (fun ω ↦ ρ (X ω)) = P[Z t | MeasurableSpace.comap X (evalFiltration (Fin d → ℝ) t)] :=
    (pathConditionalDensity_comp (P := P) (Z := Z) X t).symm
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ ρ (X ω) := by
    filter_upwards [MeasureTheory.condExp_nonneg (m := MeasurableSpace.comap X (evalFiltration (Fin d → ℝ) t)) (hZn t)] with ω hω
    have h := congrFun hρcomp ω
    change (0 : ℝ) ≤ ρ (X ω)
    rw [h]
    exact hω
  have hint : Integrable (fun ω ↦ ρ (X ω)) P :=
    (MeasureTheory.integrable_condExp (μ := P)
      (m := MeasurableSpace.comap X (evalFiltration (Fin d → ℝ) t)) (f := Z t)).congr
      (Filter.EventuallyEq.of_eq hρcomp.symm)
  have hint_set : Integrable (fun ω ↦ ρ (X ω)) (P.restrict (X ⁻¹' A)) :=
    hint.mono_measure Measure.restrict_le_self
  have hnonneg_set : 0 ≤ᵐ[P.restrict (X ⁻¹' A)] fun ω ↦ ρ (X ω) :=
    MeasureTheory.ae_restrict_of_ae hnonneg
  have hpreH : MeasurableSet[MeasurableSpace.comap X (evalFiltration (Fin d → ℝ) t)] (X ⁻¹' A) :=
    ⟨A, hA, rfl⟩
  have hset : (∫ ω in X ⁻¹' A, ρ (X ω) ∂P) = ∫ ω in X ⁻¹' A, Z t ω ∂P := by
    have h := MeasureTheory.setIntegral_condExp (μ := P) (m := MeasurableSpace.comap X (evalFiltration (Fin d → ℝ) t))
      (m₀ := m) hH (f := Z t) (s := X ⁻¹' A) (hZ.integrable t) hpreH
    have h' : ∫ ω in X ⁻¹' A, (P[Z t | MeasurableSpace.comap X (evalFiltration (Fin d → ℝ) t)] ω) ∂P =
        ∫ ω in X ⁻¹' A, Z t ω ∂P := h
    have h2 : (∫ ω in X ⁻¹' A, (P[Z t | MeasurableSpace.comap X (evalFiltration (Fin d → ℝ) t)] ω) ∂P) =
        ∫ ω in X ⁻¹' A, ρ (X ω) ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      exact (congrFun hρcomp ω).symm
    rw [← h2]
    exact h'
  calc
    Qc A = ∫⁻ x in A, ENNReal.ofReal (ρ x) ∂(P.map X) := h1
    _ = ∫⁻ ω in X ⁻¹' A, ENNReal.ofReal (ρ (X ω)) ∂P := h2
    _ = ENNReal.ofReal (∫ ω in X ⁻¹' A, ρ (X ω) ∂P) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_set hnonneg_set]
    _ = ENNReal.ofReal (∫ ω in X ⁻¹' A, Z t ω ∂P) := by rw [hset]
    _ = ∫⁻ ω in X ⁻¹' A, ENNReal.ofReal (Z t ω) ∂P := by
      have hintZ : Integrable (fun ω ↦ Z t ω) (P.restrict (X ⁻¹' A)) :=
        (hZ.integrable t).mono_measure Measure.restrict_le_self
      have hnnZ : 0 ≤ᵐ[P.restrict (X ⁻¹' A)] fun ω ↦ Z t ω :=
        MeasureTheory.ae_restrict_of_ae (hZn t)
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintZ hnnZ

private lemma norm_sq_V_le {r : ℕ} {V : EuclideanSpace ℝ (Fin r)} {K : ℝ}
    (hK : ∀ j, |V j| ≤ K) : ‖V‖ ^ 2 ≤ (r : ℝ) * |K| ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ j, (V.ofLp j) ^ 2 ≤ ∑ _j : Fin r, |K| ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have h1 : |V.ofLp j| ≤ |K| := (hK j).trans (le_abs_self K)
      exact sq_le_sq.mpr (by simpa using h1)
    _ = (r : ℝ) * |K| ^ 2 := by simp

private lemma realExponential_continuous_aE {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {r : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)}
    (hV : IsStronglyProgressive 𝓕 V) {K : ℝ} (hK : ∀ t ω j, |V t ω j| ≤ K)
    {J : Fin r → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ j, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω j) (fun t ω ↦ V t ω j) (J j)) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ realExponential (fun t ω ↦ ∑ j, J j t ω)
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal) t ω := by
  have hN : ∀ᵐ ω ∂P, Continuous fun t ↦ ∑ j, J j t ω :=
    (ae_all_iff.2 fun j ↦ (hJ j).isContinuousLocalMartingale.continuous).mono fun ω hω ↦
      continuous_finsetSum _ fun j _ ↦ hω j
  have hR : ∀ ω, Continuous fun t ↦ ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal := by
    intro ω
    apply continuous_integral_Ioc
    intro t
    have hVmeas : Measurable (fun s : ℝ≥0 ↦ V s ω) :=
      measurable_path_of_isProgressive hV.isProgressive ω
    have hsq : Measurable (fun s : ℝ≥0 ↦ ‖V s ω‖ * ‖V s ω‖) := by
      convert hVmeas.norm.mul hVmeas.norm using 1
    have hmeas : Measurable (fun s : ℝ≥0 ↦ ‖V s ω‖ ^ 2) := by
      convert hsq using 1
      ext s
      ring
    have hfin : lebesgueNNReal (Set.Ioc (0 : ℝ≥0) t) < ⊤ := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact ENNReal.coe_lt_top
    refine IntegrableOn.of_bound hfin hmeas.aestronglyMeasurable.restrict
      ((r : ℝ) * |K| ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_sq_V_le (hK s ω)
  filter_upwards [hN] with ω hω
  exact Real.continuous_exp.comp (hω.sub ((hR ω).div_const 2))

/-! ### Martingale problems whose drifts agree on `[0, T]` -/

section Agreement

variable {d : ℕ} {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b b' : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

private lemma coefficientClock_congr {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)} (h : ∀ s ≤ t, b s x = b' s x) :
    coefficientClock a b t x = coefficientClock a b' t x :=
  setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp only [h s hs.2]

private lemma regularClock_congr {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)} (h : ∀ s ≤ t, b s x = b' s x) :
    regularClock a b t x = regularClock a b' t x :=
  setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    have h1 : coefficientClock a b s x = coefficientClock a b' s x := coefficientClock_congr fun r hr ↦ h r (hr.trans hs.2)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, h1, h s hs.2]

private lemma min_clockTime_le {n : ℕ} {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)} (h : ∀ s ≤ t, b s x = b' s x) :
    min (t : WithTop ℝ≥0) (clockTime a b n x) ≤ min (t : WithTop ℝ≥0) (clockTime a b' n x) := by
  refine le_min (min_le_left _ _) ?_
  rcases le_total (t : WithTop ℝ≥0) (clockTime a b' n x) with h1 | h1
  · exact (min_le_left _ _).trans h1
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (h1.trans_lt (WithTop.coe_lt_top t)).ne
    rw [← hs] at h1 ⊢
    have hst : s ≤ t := WithTop.coe_le_coe.1 h1
    refine (min_le_right _ _).trans (clockTime_le_iff.2 ?_)
    rw [regularClock_congr fun r hr ↦ h r (hr.trans hst)]
    exact clockTime_le_iff.1 hs.ge

/-- The process `M^f`, stopped at the time `τ_n`, depends at the time `t` only on the drift on
`[0, t]`. -/
private lemma stoppedProcess_clockTime_congr (f : (Fin d → ℝ) → ℝ) {n : ℕ} {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)}
    (h : ∀ s ≤ t, b s x = b' s x) :
    stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) t x =
      stoppedProcess (martingaleProblemProcess a b' f) (clockTime a b' n) t x := by
  have h1 : min (t : WithTop ℝ≥0) (clockTime a b n x) = min (t : WithTop ℝ≥0) (clockTime a b' n x) :=
    le_antisymm (min_clockTime_le h) (min_clockTime_le fun s hs ↦ (h s hs).symm)
  obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, u = (min (t : WithTop ℝ≥0) (clockTime a b n x)).untopA := ⟨_, rfl⟩
  have hut : u ≤ t := by
    refine WithTop.coe_le_coe.1 ?_
    rw [hu, Kallenberg.Internal.StochasticCalculus.coe_untopA_min]
    exact min_le_left _ _
  change martingaleProblemProcess a b f (min (t : WithTop ℝ≥0) (clockTime a b n x)).untopA x =
    martingaleProblemProcess a b' f (min (t : WithTop ℝ≥0) (clockTime a b' n x)).untopA x
  rw [← h1, ← hu, martingaleProblemProcess, martingaleProblemProcess]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp only [h s (hs.2.trans hut)]

/-- Let `Q` agree on the σ-field at `T` of the evaluations, for every `T`, with a solution of the
local martingale problem for a drift that agrees with `b` on `[0, T]`. Then `Q` solves the local
martingale problem for `(a, b)`. -/
theorem isLocalMartingaleProblemLaw_of_forall_horizon (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    (h : ∀ T : ℝ≥0, ∃ (R : Measure C(ℝ≥0, Fin d → ℝ)) (b' : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ),
      IsLocalMartingaleProblemLaw a b' R ∧ (∀ s ≤ T, ∀ x, b s x = b' s x) ∧
        ∀ A, MeasurableSet[evalFiltration (Fin d → ℝ) T] A → Q A = R A) :
    IsLocalMartingaleProblemLaw a b Q := by
  refine (isLocalMartingaleProblemLaw_iff_forall_martingale ha hb).2 ⟨fun n ↦ ?_, fun f hf n ↦ ?_⟩
  · obtain ⟨R, b', hR, hbb, hQR⟩ := h n
    have hA : MeasurableSet[evalFiltration (Fin d → ℝ) (n : ℝ≥0)] {x | ¬ coefficientClock a b n x < ∞} :=
      (measurableSet_lt ((isProgressive_coefficientClock ha hb).adapted n) measurable_const).compl
    rw [ae_iff, hQR _ hA, ← ae_iff]
    filter_upwards [hR.isLocalMartingaleProblemSolution.lintegral_lt_top] with x hx
    rw [coefficientClock_congr fun s hs ↦ hbb s hs x]
    exact hx n
  · have hf2 := contDiff_two_of_mem_smoothCompactSupport hf
    have had := (isStronglyProgressive_martingaleProblemProcess ha hb hf2).stronglyAdapted_stoppedProcess (isStoppingTime_clockTime ha hb n)
    let Y := stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n)
    have key (s t : ℝ≥0) (hst : s ≤ t) : Integrable (Y s) Q ∧ Integrable (Y t) Q ∧
        ∀ A, MeasurableSet[evalFiltration (Fin d → ℝ) s] A → ∫ x in A, Y s x ∂Q = ∫ x in A, Y t x ∂Q := by
      obtain ⟨R, b', hR, hbb, hQR⟩ := h t
      have hRp := hR.isProbabilityMeasure
      have hb' := hR.isLocalMartingaleProblemSolution.isProgressiveFunctional_b
      have hM := ((isLocalMartingaleProblemLaw_iff_forall_martingale ha hb').1 hR).2 f hf n
      have hle := (evalFiltration (Fin d → ℝ)).le t
      have htrim : Q.trim hle = R.trim hle := by
        refine @Measure.ext _ (evalFiltration (Fin d → ℝ) t) _ _ fun A hA ↦ ?_
        rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA, hQR A hA]
      have hY (u : ℝ≥0) (hu : u ≤ t) : Y u = stoppedProcess (martingaleProblemProcess a b' f) (clockTime a b' n) u :=
        funext fun x ↦ stoppedProcess_clockTime_congr f fun r hr ↦ hbb r (hr.trans hu) x
      have hYm (u : ℝ≥0) (hu : u ≤ t) : StronglyMeasurable[evalFiltration (Fin d → ℝ) t] (Y u) := (had u).mono ((evalFiltration _).mono hu)
      have hint (u : ℝ≥0) (hu : u ≤ t) : Integrable (Y u) Q := by
        refine integrable_of_integrable_trim hle ?_
        rw [htrim]
        refine Integrable.trim hle ?_ (hYm u hu)
        rw [hY u hu]
        exact hM.integrable u
      have hset (u : ℝ≥0) (hu : u ≤ t) (A : Set C(ℝ≥0, Fin d → ℝ)) (hA : MeasurableSet[evalFiltration (Fin d → ℝ) t] A) :
          ∫ x in A, Y u x ∂Q = ∫ x in A, Y u x ∂R := by
        rw [setIntegral_trim hle (hYm u hu) hA, setIntegral_trim hle (hYm u hu) hA, htrim]
      refine ⟨hint s hst, hint t le_rfl, fun A hA ↦ ?_⟩
      have hAt := (evalFiltration (Fin d → ℝ)).mono hst A hA
      rw [hset s hst A hAt, hset t le_rfl A hAt, hY s hst, hY t le_rfl]
      exact hM.setIntegral_eq hst hA
    refine ⟨had, fun s t hst ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := key s t hst
    exact (ae_eq_condExp_of_forall_setIntegral_eq ((evalFiltration (Fin d → ℝ)).le s) h2 (fun C _ _ ↦ h1.integrableOn)
      (fun C hC _ ↦ h3 C hC) (had s).aestronglyMeasurable).symm

end Agreement

/-! ### The solution on a finite horizon -/

section Horizon

variable {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
  {c : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin r → ℝ}

/-- For progressive `σ`, `b` and `c`, the functional `b + σ c` is progressive. -/
theorem isProgressiveFunctional_add_mulVec (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hc : IsProgressiveFunctional c) : IsProgressiveFunctional fun t x ↦ b t x + (σ t x).mulVec (c t x) := fun t ↦
  (hb t).add ((continuous_fst.matrix_mulVec continuous_snd).comp_stronglyMeasurable ((hσ t).prodMk (hc t)))

private lemma enorm_le_one_add_sq (u : ℝ≥0∞) : u ≤ 1 + u ^ 2 := by
  rcases le_total u 1 with h | h
  · exact h.trans le_self_add
  · calc u = u * 1 := (mul_one u).symm
      _ ≤ u * u := by gcongr
      _ = u ^ 2 := (sq u).symm
      _ ≤ _ := le_add_self

private lemma enorm_entry_mul_le (M : Matrix (Fin d) (Fin r) ℝ) (β : Fin d → ℝ) {γ : Fin r → ℝ} {K : ℝ≥0} (hγ : ∀ k, ‖γ k‖ₑ ≤ K)
    (i : Fin d) (k : Fin r) : ‖M i k * γ k‖ₑ ≤ K * (∑ i, ∑ k, ‖M i k‖ₑ ^ 2 + ∑ i, ‖β i‖ₑ) + K := by
  rw [enorm_mul, mul_comm]
  calc ‖γ k‖ₑ * ‖M i k‖ₑ ≤ K * (1 + (∑ i, ∑ k, ‖M i k‖ₑ ^ 2 + ∑ i, ‖β i‖ₑ)) := by
        refine mul_le_mul' (hγ k) ((enorm_le_one_add_sq _).trans ?_)
        gcongr
        exact (sq_enorm_entry_le M i k).trans le_self_add
    _ = _ := by rw [mul_add, mul_one, add_comm]

private lemma lintegral_mul_add_const_lt_top {G : ℝ≥0 → ℝ≥0∞} {t : ℝ≥0} (h : ∫⁻ s in Set.Ioc 0 t, G s ∂lebesgueNNReal < ∞) (K K' : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, (K * G s + K') ∂lebesgueNNReal < ∞ := by
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.coe_ne_top, setLIntegral_const,
    Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top h,
    ENNReal.mul_lt_top ENNReal.coe_lt_top (tsub_le_self.trans_lt ENNReal.coe_lt_top)⟩

/-- Condition (3) for the drift `b + σ c`, for a bounded `c`. -/
private lemma lintegral_add_mulVec_lt_top {x : C(ℝ≥0, Fin d → ℝ)} {K : ℝ≥0} (hK : ∀ s k, ‖c s x k‖ₑ ≤ K) {t : ℝ≥0}
    (h : ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖σ s x i j‖ₑ ^ 2 + ∑ i, ‖b s x i‖ₑ) ∂lebesgueNNReal < ∞) :
    ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖σ s x i j‖ₑ ^ 2 + ∑ i, ‖(b s x + (σ s x).mulVec (c s x)) i‖ₑ) ∂lebesgueNNReal < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) (lintegral_mul_add_const_lt_top h (1 + d * (r * K)) (d * (r * K)))
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ i, ∑ j, ‖σ s x i j‖ₑ ^ 2 + ∑ i, ‖b s x i‖ₑ := ⟨_, rfl⟩
  have h1 (i : Fin d) : ‖(b s x + (σ s x).mulVec (c s x)) i‖ₑ ≤ ‖b s x i‖ₑ + r * (K * G + K) := by
    refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
    change ‖∑ k, σ s x i k * c s x k‖ₑ ≤ _
    refine (enorm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (K * G + K) fun k _ ↦ ?_).trans ?_)
    · rw [hG]
      exact enorm_entry_mul_le (σ s x) (b s x) (hK s) i k
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ i, ‖(b s x + (σ s x).mulVec (c s x)) i‖ₑ ≤ ∑ i, ‖b s x i‖ₑ + d * (r * (K * G + K)) := by
    refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ ∑ i, ∑ j, ‖σ s x i j‖ₑ ^ 2 + (∑ i, ‖b s x i‖ₑ + d * (r * (K * G + K))) := add_le_add le_rfl h2
    _ = G + d * (r * (K * G + K)) := by rw [hG, add_assoc]
    _ = _ := by
      rw [← hG]
      push_cast
      ring

/-- Girsanov on `[0, T]`: under the density `Z_T` the process `X` solves the equation with the drift
`b + σ c 1_{[0, T]}`. -/
private theorem exists_isLocalMartingaleProblemLaw_horizon {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (hc : IsProgressiveFunctional c)
    {K : ℝ} (hK : ∀ t x j, |c t x j| ≤ K) (h : IsSDESolution σ b 𝓕 P B X) {J : Fin r → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ j, IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ c t (X ω) j) (J j)) (T : ℝ≥0) :
    ∃ R : Measure C(ℝ≥0, Fin d → ℝ),
      IsLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose)
        (fun t x ↦ b t x + (σ t x).mulVec (if t ≤ T then c t x else 0)) R ∧
      ∀ A, MeasurableSet[evalFiltration (Fin d → ℝ) T] A → R A = ∫⁻ ω in X ⁻¹' A,
        ENNReal.ofReal (realExponential (fun t ω ↦ ∑ j, J j t ω)
          (fun t ω ↦ ∫ s in Set.Ioc 0 t, ‖WithLp.toLp 2 (c s (X ω))‖ ^ 2 ∂lebesgueNNReal) T ω) ∂P := by
  obtain ⟨h1, h2, hB, hX, hfin, I, hI, heq⟩ := (isSDESolution_iff hσ hb).1 h
  have hXm : Measurable X := measurable_of_adapted_eval hX
  let V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r) := fun t ω ↦ WithLp.toLp 2 (c t (X ω))
  have hV : IsStronglyProgressive 𝓕 V := fun t ↦
    (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable (isStronglyProgressive_comp_of_isProgressiveFunctional hc hX t)
  have hVK (t : ℝ≥0) (ω : Ω) (j : Fin r) : |V t ω j| ≤ K := hK t (X ω) j
  obtain ⟨Q, hQ, hBQ, hden⟩ := exists_girsanov_horizon h2 hB hV hVK hJ T
  have hZc := (realExponential_continuous_aE hV hVK hJ).mono fun ω hω ↦
    Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess hω fun _ ↦ (T : WithTop ℝ≥0)
  have hQP : Q ≪ P := (Kallenberg.Internal.BrownianCalculus.absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity h2 hden).1
  -- the drift, bounded and equal to `0` after `T`
  let c' : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin r → ℝ := fun t x ↦ if t ≤ T then c t x else 0
  have hc' : IsProgressiveFunctional c' := isStronglyProgressive_indicator_const hc T
  have hK' (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (k : Fin r) : ‖c' t x k‖ₑ ≤ (K.toNNReal : ℝ≥0∞) := by
    rw [Real.enorm_eq_ofReal_abs]
    by_cases ht : t ≤ T
    · simp only [c', ite_eq_left ht]
      exact ENNReal.ofReal_le_ofReal (hK t x k)
    · simp [c', ite_eq_right ht]
  let w : Fin r → ℝ≥0 → Ω → ℝ := fun k t ω ↦ c' t (X ω) k
  have hw (k : Fin r) : IsStronglyProgressive 𝓕 (w k) := fun t ↦
    (continuous_apply k).comp_stronglyMeasurable (isStronglyProgressive_comp_of_isProgressiveFunctional hc' hX t)
  have hwi (k : Fin r) (ω : Ω) (t : ℝ≥0) : IntegrableOn (fun s ↦ w k s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    refine Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top (measurable_path_of_isProgressive (hw k).isProgressive ω)
      ((lintegral_mono fun s ↦ ?_).trans_lt (lintegral_mul_add_const_lt_top (G := fun _ ↦ 0) (t := t) (by simp) 0 K.toNNReal))
    simpa using hK' s (X ω) k
  have hS (i : Fin d) (k : Fin r) : IsStronglyProgressive 𝓕 fun t ω ↦ σ t (X ω) i k := fun t ↦
    (continuous_id.matrix_elem i k).comp_stronglyMeasurable (isStronglyProgressive_comp_of_isProgressiveFunctional hσ hX t)
  have hSw : ∀ᵐ ω ∂P, ∀ i k t, IntegrableOn (fun s ↦ σ s (X ω) i k * w k s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hfin] with ω hω i k t
    exact Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top
      (measurable_path_of_isProgressive ((hS i k).mul (hw k)).isProgressive ω)
      ((lintegral_mono fun s ↦ enorm_entry_mul_le (σ s (X ω)) (b s (X ω)) (hK' s (X ω)) i k).trans_lt
        (lintegral_mul_add_const_lt_top (hω t) _ _))
  -- the new Brownian motion, with continuous paths
  have hVw (ω : Ω) (s : ℝ≥0) (k : Fin r) : (if s ≤ T then V s ω else 0) k = w k s ω := by
    by_cases hs : s ≤ T <;> simp [w, c', V, hs]
  have hVi (ω : Ω) (t : ℝ≥0) (k : Fin r) : (∫ s in Set.Ioc 0 t, (if s ≤ T then V s ω else 0) ∂lebesgueNNReal) k =
      ∫ s in Set.Ioc 0 t, w k s ω ∂lebesgueNNReal := by
    have h3 (k : Fin r) : Integrable (fun s ↦ (if s ≤ T then V s ω else 0) k) (lebesgueNNReal.restrict (Set.Ioc 0 t)) := by
      simp only [hVw]
      exact hwi k ω t
    rw [eval_integral_piLp h3]
    simp only [hVw]
  have hDc (ω : Ω) : Continuous fun t ↦ B ω t - ∫ s in Set.Ioc 0 t, (if s ≤ T then V s ω else 0) ∂lebesgueNNReal := by
    refine (B ω).continuous.sub ?_
    have h3 (t : ℝ≥0) : ∫ s in Set.Ioc 0 t, (if s ≤ T then V s ω else 0) ∂lebesgueNNReal =
        WithLp.toLp 2 fun k ↦ ∫ s in Set.Ioc 0 t, w k s ω ∂lebesgueNNReal := by
      ext k
      exact hVi ω t k
    simp only [h3]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ continuous_integral_Ioc (hwi k ω))
  let D : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)) := fun ω ↦ ⟨_, hDc ω⟩
  have hDk (t : ℝ≥0) (ω : Ω) (k : Fin r) : D ω t k = B ω t k - ∫ s in Set.Ioc 0 t, w k s ω ∂lebesgueNNReal := by
    rw [← hVi ω t k]
    rfl
  -- the completed space for `Q`
  have hQ' : IsProbabilityMeasure Q.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion Q
  obtain ⟨hrc, hcompl⟩ := Kallenberg.Internal.BrownianCalculus.isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)
  have hDQ : IsFiltrationBrownianVec (𝓕.completed Q) Q.completion fun t ω ↦ D ω t := by
    have haug : 𝓕.augmentation Q = 𝓕.completed Q := by
      unfold Filtration.augmentation
      rw [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)]
    rw [← haug]
    exact Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_augmentation hBQ
  have hXQ : Adapted (𝓕.completed Q) fun t ω ↦ X ω t := fun t ↦ (hX t).mono (Q.le_completionWithin (𝓕 t) (𝓕.le t)) le_rfl
  have hBm (k : Fin r) : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ B ω t k :=
    (Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_euclidean_iff h2).1
      ((Kallenberg.Internal.BrownianCalculus.isIsotropicWithRate_brownian h2).1 r _ hB).isContinuousLocalMartingale k
  have hDm (k : Fin r) : IsContinuousLocalMartingale (𝓕.completed Q) Q.completion fun t ω ↦ D ω t k :=
    (Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_euclidean_iff (P := Q.completion) hcompl).1
      ((Kallenberg.Internal.BrownianCalculus.isIsotropicWithRate_brownian (P := Q.completion) hcompl).1 r _ hDQ).isContinuousLocalMartingale k
  have hI' (i : Fin d) (k : Fin r) : IsStochasticIntegral (𝓕.completed Q) Q.completion (fun t ω ↦ D ω t k) (fun t ω ↦ σ t (X ω) i k)
      fun t ω ↦ I i k t ω - ∫ s in Set.Ioc 0 t, σ s (X ω) i k * w k s ω ∂lebesgueNNReal := by
    have h3 := isSemimartingaleIntegral_sub_integral_density h2 (hBm k) (hS i k) (hI i k) (hw k) (.of_forall fun ω ↦ hwi k ω)
      (hSw.mono fun ω hω ↦ hω i k)
    have h4 := Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr (P := Q.completion) hcompl (hDm k)
      (N := fun t ω ↦ B ω t k - ∫ s in Set.Ioc 0 t, w k s ω ∂lebesgueNNReal) (.of_forall fun ω t ↦ hDk t ω k)
    exact Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_congr (P := Q.completion) hcompl
      (isStochasticIntegral_completed_of_isLocalDensity h2 hden hZc hcompl h4 h3.1 h3.2) (.of_forall fun ω t ↦ (hDk t ω k).symm)
      (.of_forall fun _ _ ↦ rfl)
  have hβ := isProgressiveFunctional_add_mulVec hσ hb hc'
  have hsol : IsSDESolution σ (fun t x ↦ b t x + (σ t x).mulVec (c' t x)) (𝓕.completed Q) Q.completion D X := by
    refine (isSDESolution_iff hσ hβ).2 ⟨hrc, hcompl, hDQ, hXQ, ?_, _, hI', ?_⟩
    · have h3 := hQP.ae_le (hfin.mono fun ω hω t ↦ lintegral_add_mulVec_lt_top (hK' · (X ω)) (hω t))
      exact h3
    · have h3 : ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d), X ω t i = X ω 0 i +
          ∑ k, (I i k t ω - ∫ s in Set.Ioc 0 t, σ s (X ω) i k * w k s ω ∂lebesgueNNReal) +
            ∫ s in Set.Ioc 0 t, (b s (X ω) + (σ s (X ω)).mulVec (c' s (X ω))) i ∂lebesgueNNReal := by
        filter_upwards [heq, hfin, hSw] with ω h4 h5 h6 t i
        have h7 : IntegrableOn (fun s ↦ b s (X ω) i) (Set.Ioc 0 t) lebesgueNNReal :=
          integrableOn_coordinate_of_clock hb ((lintegral_sq_lt_top_iff_coefficientClock σ b t (X ω)).1 (h5 t)) i
        have h8 : ∫ s in Set.Ioc 0 t, (b s (X ω) + (σ s (X ω)).mulVec (c' s (X ω))) i ∂lebesgueNNReal =
            ∫ s in Set.Ioc 0 t, b s (X ω) i ∂lebesgueNNReal +
              ∑ k, ∫ s in Set.Ioc 0 t, σ s (X ω) i k * w k s ω ∂lebesgueNNReal := by
          rw [← integral_finsetSum _ fun k _ ↦ h6 i k t, ← integral_add h7 (integrable_finsetSum _ fun k _ ↦ h6 i k t)]
          rfl
        rw [h8, h4 t i, Finset.sum_sub_distrib]
        ring
      exact hQP.ae_le h3
  have hlaw := isLocalMartingaleProblemLaw_map (P := Q.completion) (isLocalMartingaleProblemSolution_of_isSDESolution hσ hβ hsol)
  rw [Kallenberg.Internal.BrownianCalculus.map_completion_eq Q hXm.aemeasurable] at hlaw
  refine ⟨Q.map X, hlaw, fun A hA ↦ ?_⟩
  have hAm : MeasurableSet A := (evalFiltration (Fin d → ℝ)).le T A hA
  rw [Measure.map_apply hXm hAm, hden.measure_eq T _ (measurable_evalFiltration_of_adapted hX T hA)]
  simp only [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply, min_self]
  rfl

end Horizon

/-! ### Change of the drift -/

section Drift

variable {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
  {c : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin r → ℝ}

/-- Step for [kallenberg2021], Proposition 32.12, the change of the law of a solution: let `(X, B)`
solve the equation `(σ, b)`, and let `c` be progressive and bounded. The integrals
`J j = ∫ c_j(s, X) dB^j` exist. For all versions of them, `Z = exp (∑_j J j - ½ ∫ |c(s, X)|² ds)` is
a martingale, and there is a law `Q` on the path space with `Q A = E [Z_t ; X ∈ A]` for every `t`
and every `A` in the σ-field at `t` of the evaluations. It has the same initial law as `X`, and it
solves the local martingale problem for `(σ σ', b + σ c)`. In general `Q` is absolutely continuous
with respect to the law of `X` only on the σ-fields at finite times. -/
theorem exists_girsanov_law {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hσ : IsProgressiveFunctional σ)
    (hb : IsProgressiveFunctional b) (hc : IsProgressiveFunctional c) (hbdd : ∃ K : ℝ, ∀ t x j, |c t x j| ≤ K)
    (h : IsSDESolution σ b 𝓕 P B X) :
    (∃ J : Fin r → ℝ≥0 → Ω → ℝ, ∀ j, IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ c t (X ω) j) (J j)) ∧
      ∀ J : Fin r → ℝ≥0 → Ω → ℝ, (∀ j, IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ c t (X ω) j) (J j)) →
        ∀ Z : ℝ≥0 → Ω → ℝ, Z = realExponential (fun t ω ↦ ∑ j, J j t ω)
            (fun t ω ↦ ∫ s in Set.Ioc 0 t, ‖WithLp.toLp 2 (c s (X ω))‖ ^ 2 ∂lebesgueNNReal) →
          Martingale Z 𝓕 P ∧ ∃ Q : Measure C(ℝ≥0, Fin d → ℝ), IsProbabilityMeasure Q ∧
            (∀ (t : ℝ≥0) (A : Set C(ℝ≥0, Fin d → ℝ)), MeasurableSet[evalFiltration (Fin d → ℝ) t] A →
              Q A = ∫⁻ ω in X ⁻¹' A, ENNReal.ofReal (Z t ω) ∂P) ∧
            Q.map (fun x ↦ x 0) = P.map (fun ω ↦ X ω 0) ∧
            IsLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose) (fun t x ↦ b t x + (σ t x).mulVec (c t x)) Q := by
  obtain ⟨K, hK⟩ := hbdd
  obtain ⟨h1, h2, hB, hX, -⟩ := (isSDESolution_iff hσ hb).1 h
  let V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r) := fun t ω ↦ WithLp.toLp 2 (c t (X ω))
  have hV : IsStronglyProgressive 𝓕 V := fun t ↦
    (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable (isStronglyProgressive_comp_of_isProgressiveFunctional hc hX t)
  have hVK (t : ℝ≥0) (ω : Ω) (j : Fin r) : |V t ω j| ≤ K := hK t (X ω) j
  refine ⟨exists_isStochasticIntegral_bounded h2 hB hV hVK, ?_⟩
  rintro J hJ Z rfl
  have hZ := martingale_realExponential_bounded h2 hB hV hVK hJ
  have hZn (t : ℝ≥0) := ae_of_all P (realExponential_nonneg J V t)
  have hZ0 := realExponential_zero_bounded (V := V) hJ
  obtain ⟨Q, hQ, hden⟩ := exists_isLocalDensity_pathConditionalDensity hZ hZn hZ0 hX
  have hQA := measure_eq_of_isLocalDensity_pathConditionalDensity hZ hZn hX hden
  refine ⟨hZ, Q, hQ, hQA, ?_, ?_⟩
  · refine Measure.ext fun S hS ↦ ?_
    have h3 : MeasurableSet[evalFiltration (Fin d → ℝ) 0] ((fun x : C(ℝ≥0, Fin d → ℝ) ↦ x 0) ⁻¹' S) :=
      measurable_eval_evalFiltration 0 hS
    have h4 : Measurable fun ω ↦ X ω 0 := (hX 0).mono (𝓕.le 0) le_rfl
    rw [Measure.map_apply (measurable_eval 0) hS, hQA 0 _ h3, Measure.map_apply h4 hS]
    have h5 : ∀ᵐ ω ∂P.restrict (X ⁻¹' ((fun x : C(ℝ≥0, Fin d → ℝ) ↦ x 0) ⁻¹' S)), ENNReal.ofReal (realExponential (fun t ω ↦ ∑ j, J j t ω)
        (fun t ω ↦ ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal) 0 ω) = 1 :=
      ae_restrict_of_ae (hZ0.mono fun ω hω ↦ by rw [hω, ENNReal.ofReal_one])
    rw [lintegral_congr_ae h5, setLIntegral_one]
    rfl
  · refine isLocalMartingaleProblemLaw_of_forall_horizon (isProgressiveFunctional_mul_transpose hσ)
      (isProgressiveFunctional_add_mulVec hσ hb hc) fun T ↦ ?_
    obtain ⟨R, hR, hRA⟩ := exists_isLocalMartingaleProblemLaw_horizon hσ hb hc hK h hJ T
    exact ⟨R, _, hR, fun s hs x ↦ by simp only [ite_eq_left hs], fun A hA ↦ (hQA T A hA).trans (hRA A hA).symm⟩

private lemma weakExistence_add_mulVec (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (hc : IsProgressiveFunctional c)
    (hbdd : ∃ K : ℝ, ∀ t x j, |c t x j| ≤ K) {μ : Measure (Fin d → ℝ)} (h : WeakExistence σ b μ) :
    WeakExistence σ (fun t x ↦ b t x + (σ t x).mulVec (c t x)) μ := by
  obtain ⟨_, ⟨Ω, m, P, 𝓕, B, X, hP, hX, rfl⟩, hμ⟩ := h
  obtain ⟨⟨J, hJ⟩, h1⟩ := exists_girsanov_law hσ hb hc hbdd hX
  obtain ⟨-, Q, -, -, h0, hQ⟩ := h1 J hJ _ rfl
  refine ⟨Q, isWeakSolutionLaw_of_isLocalMartingaleProblemLaw hσ (isProgressiveFunctional_add_mulVec hσ hb hc) hQ, ?_⟩
  rw [h0, ← hμ, Measure.map_map (measurable_eval 0) (measurable_of_adapted_eval hX.adapted)]
  rfl

/-- [kallenberg2021], Proposition 32.12 (i): let `σ`, `b` and `c` be progressive, with `c` bounded.
For every initial law, weak existence holds for the equation `(σ, b)` iff it holds for
`(σ, b + σ c)`. -/
theorem weakExistence_add_mulVec_iff {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {c : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin r → ℝ} (hσ : IsProgressiveFunctional σ)
    (hb : IsProgressiveFunctional b) (hc : IsProgressiveFunctional c) (hbdd : ∃ K : ℝ, ∀ t x j, |c t x j| ≤ K)
    (μ : Measure (Fin d → ℝ)) :
    WeakExistence σ b μ ↔ WeakExistence σ (fun t x ↦ b t x + (σ t x).mulVec (c t x)) μ := by
  refine ⟨weakExistence_add_mulVec hσ hb hc hbdd, fun h ↦ ?_⟩
  have hc' : IsProgressiveFunctional fun t x ↦ -c t x := IsProgressiveFunctional.apply hc continuous_neg
  have h1 := weakExistence_add_mulVec hσ (isProgressiveFunctional_add_mulVec hσ hb hc) hc'
    (by simpa only [Pi.neg_apply, abs_neg] using hbdd) h
  simpa only [Matrix.mulVec_neg, add_neg_cancel_right] using h1

end Drift

end Kallenberg.Internal.StochasticEquations
