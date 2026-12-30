/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Kallenberg.Internal.LimitTheorems.LindebergFeller
public import Kallenberg.Internal.LimitTheorems.PoissonConvergence
public import Kallenberg.Internal.Conditioning.ConditionalIndependence
public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.BinomialLaw
public import Kallenberg.Internal.PointProcesses.DissectingSemiring
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.Laplace
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.BinomialProcesses
public import Kallenberg.Internal.PointProcesses.CoxCountCharacterization
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.LaplaceFunctionalUniqueness
public import Kallenberg.Internal.PointProcesses.MixedPoissonBase

/-! Laplace functionals of mixed processes, conditional independence of restrictions, and
recognition of mixed binomial restrictions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] isProbabilityMeasure_binomialProcessLaw isMarkovKernel_binomialProcessLaw

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S]

/-! ### Laplace functionals of mixed processes -/

/-- The composition of `expNeg` with a measurable function is measurable. -/
lemma measurable_expNeg_comp {T : Type*} [MeasurableSpace T] {f : T → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun t ↦ ENNReal.expNeg (f t) :=
  measurable_expNeg.comp hf

/-- The integral `∫ f dξ` is measurable when `ξ` and `f` are measurable. -/
lemma measurable_lintegral_comp {ξ : Ω → Measure S} (hξ : Measurable ξ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ω ↦ ∫⁻ s, f s ∂ξ ω :=
  (Measure.measurable_lintegral hf).comp hξ

omit [IsProbabilityMeasure P] in
/-- The probability measure with density proportional to `V ≥ 0`. -/
private lemma exists_weighted {V : Ω → ℝ} (hV : Measurable V) (hVi : Integrable V P) (hV0 : 0 ≤ᵐ[P] V)
    (hc : 0 < ∫ ω, V ω ∂P) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧
      (∀ F : Ω → ℝ, ∫ ω, F ω ∂Q = (∫ ω, V ω ∂P)⁻¹ * ∫ ω, V ω * F ω ∂P) ∧
      ∀ E, MeasurableSet E → Q E = ENNReal.ofReal ((∫ ω, V ω ∂P)⁻¹ * ∫ ω in E, V ω ∂P) := by
  set c := ∫ ω, V ω ∂P with hcdef
  have hci : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  let d : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (c⁻¹ * V ω)
  have hd : Measurable d := (hV.const_mul _).ennreal_ofReal
  have hset : ∀ E, MeasurableSet E → P.withDensity d E = ENNReal.ofReal (c⁻¹ * ∫ ω in E, V ω ∂P) := by
    intro E hE
    rw [withDensity_apply _ hE, ← integral_const_mul]
    refine (ofReal_integral_eq_lintegral_ofReal (hVi.integrableOn.const_mul _) ?_).symm
    filter_upwards [ae_restrict_of_ae hV0] with ω hω using mul_nonneg hci hω
  refine ⟨P.withDensity d, ⟨?_⟩, withDensity_absolutelyContinuous _ _, ?_, hset⟩
  · rw [hset _ MeasurableSet.univ, setIntegral_univ, ← hcdef, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  · intro F
    rw [integral_withDensity_eq_integral_toReal_smul hd (Eventually.of_forall fun ω ↦ ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hV0] with ω hω
    simp only [d, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (mul_nonneg hci hω), mul_assoc]

omit [IsProbabilityMeasure P] in
/-- Uniqueness of a weighted law by its Laplace functional. -/
lemma setIntegral_preimage_eq_of_forall_expNeg [Bornology S] [LocalizedSpace S] {ζ : Ω → Measure S}
    (hζ : IsRandomMeasure ζ P) {V W : Ω → ℝ} (hV : Measurable V) (hW : Measurable W)
    (hVi : Integrable V P) (hWi : Integrable W P) (hV0 : 0 ≤ᵐ[P] V) (hW0 : 0 ≤ᵐ[P] W)
    (h : ∀ g : S → ℝ≥0, Measurable g → Bornology.IsBounded (Function.support g) → (∀ s, g s ≤ 1) →
      ∫ ω, V ω * ENNReal.expNeg (∫⁻ s, g s ∂ζ ω) ∂P = ∫ ω, W ω * ENNReal.expNeg (∫⁻ s, g s ∂ζ ω) ∂P)
    {A : Set (Measure S)} (hA : MeasurableSet A) :
    ∫ ω in ζ ⁻¹' A, V ω ∂P = ∫ ω in ζ ⁻¹' A, W ω ∂P := by
  have hc : ∫ ω, V ω ∂P = ∫ ω, W ω ∂P := by
    simpa [ENNReal.expNeg] using h (fun _ ↦ 0) measurable_const (by simp) (by simp)
  rcases (integral_nonneg_of_ae hV0).eq_or_lt with h0 | hpos
  · have h1 : V =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hV0 hVi).mp h0.symm
    have h2 : W =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hW0 hWi).mp (hc ▸ h0.symm)
    rw [integral_congr_ae (ae_restrict_of_ae h1), integral_congr_ae (ae_restrict_of_ae h2)]
  · obtain ⟨Q, hQ, hQP, hQi, hQs⟩ := exists_weighted hV hVi hV0 hpos
    obtain ⟨Q', hQ', hQP', hQi', hQs'⟩ := exists_weighted hW hWi hW0 (hc ▸ hpos)
    have hid : IdentDistrib ζ ζ Q Q' := by
      refine identDistrib_of_integral_expNeg_eq_simple_le_one ⟨hζ.measurable, hQP.ae_le hζ.ae_isBoundedlyFinite⟩
        ⟨hζ.measurable, hQP'.ae_le hζ.ae_isBoundedlyFinite⟩ isDissectingSemiring_boundedMeasurable ?_
      intro g hg hg1
      obtain ⟨hgm, -, hgb⟩ := (isSimpleOver_spec isDissectingSemiring_boundedMeasurable).1 g hg
      rw [hQi, hQi', h g hgm hgb hg1, hc]
    have hE : MeasurableSet (ζ ⁻¹' A) := hζ.measurable hA
    have h1 := hid.measure_mem_eq hA
    rw [hQs _ hE, hQs' _ hE, hc] at h1
    have hci : 0 < (∫ ω, W ω ∂P)⁻¹ := inv_pos.mpr (hc ▸ hpos)
    rw [ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg hci.le (integral_nonneg_of_ae (ae_restrict_of_ae hV0)))
      (mul_nonneg hci.le (integral_nonneg_of_ae (ae_restrict_of_ae hW0)))] at h1
    exact mul_left_cancel₀ hci.ne' h1

/-- The Laplace functional of `ξ` depends on `F` only through the integral of `1 - e^{-F}` for the
base `μ`. -/
def LaplaceBase (ξ : Ω → Measure S) (μ : Measure S) (P : Measure Ω) : Prop :=
  ∀ F F' : S → ℝ≥0∞, Measurable F → Measurable F' →
    ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (F s)) ∂μ = ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (F' s)) ∂μ →
      ∫ ω, ENNReal.expNeg (∫⁻ s, F s ∂ξ ω) ∂P = ∫ ω, ENNReal.expNeg (∫⁻ s, F' s ∂ξ ω) ∂P

/-- A mixed Poisson process satisfies the defining property of `LaplaceBase`. -/
lemma laplaceBase_of_isMixedPoissonProcess [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    {μ : Measure S} {α : Ω → ℝ≥0} (hξ : IsMixedPoissonProcess ξ μ α P) : LaplaceBase ξ μ P := by
  intro F F' hF hF' h
  rw [integral_expNeg_of_cox hξ.isCoxProcess hF, integral_expNeg_of_cox hξ.isCoxProcess hF']
  simp_rw [lintegral_smul_measure, h]

private lemma integral_expNeg_eq_one_sub {μ : Measure S} [IsProbabilityMeasure μ] {F : S → ℝ≥0∞}
    (hF : Measurable F) : ∫ s, ENNReal.expNeg (F s) ∂μ =
      1 - (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (F s)) ∂μ).toReal := by
  have hi : Integrable (fun s ↦ ENNReal.expNeg (F s)) μ :=
    Kallenberg.Internal.LimitTheorems.Lind.integrable_expNeg_comp hF
  rw [← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun s ↦ sub_nonneg.mpr (expNeg_le_one _))
    ((measurable_expNeg_comp hF).const_sub 1).aestronglyMeasurable, integral_sub (integrable_const _) hi]
  simp

private lemma integral_expNeg_of_isMixedBinomialProcess {ξ : Ω → Measure S}
    {μ : Measure S} {κ : Ω → ℕ} (hξ : IsMixedBinomialProcess ξ μ κ P) {F : S → ℝ≥0∞} (hF : Measurable F) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, F s ∂ξ ω) ∂P = ∫ ω, (∫ s, ENNReal.expNeg (F s) ∂μ) ^ κ ω ∂P := by
  rw [← integral_condExp hξ.measurable_mixing.comap_le]
  exact integral_congr_ae (condExp_expNeg_of_isMixedBinomialProcess hξ hF)

/-- A mixed binomial process satisfies the defining property of `LaplaceBase`. -/
lemma laplaceBase_of_isMixedBinomialProcess {ξ : Ω → Measure S}
    {μ : Measure S} {κ : Ω → ℕ} (hξ : IsMixedBinomialProcess ξ μ κ P) : LaplaceBase ξ μ P := by
  intro F F' hF hF' h
  have hμ : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  rw [integral_expNeg_of_isMixedBinomialProcess hξ hF, integral_expNeg_of_isMixedBinomialProcess hξ hF',
    integral_expNeg_eq_one_sub hF, integral_expNeg_eq_one_sub hF', h]

/-- The constant `v` with `e^{-v}` equal to the mean of `e^{-f}` on `B`. -/
private lemma exists_mean_exponent (μ : Measure S) {B : Set S} (hBt : μ B ≠ ∞) (f : S → ℝ≥0∞) :
    ∃ v : ℝ≥0∞, ∫⁻ s in B, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ =
      ENNReal.ofReal (1 - ENNReal.expNeg v) * μ B := by
  by_cases hB0 : μ B = 0
  · exact ⟨0, by rw [hB0, mul_zero, Measure.restrict_eq_zero.mpr hB0, lintegral_zero_measure]⟩
  set J := ∫⁻ s in B, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ with hJ
  have hJle : J ≤ μ B := by
    calc J ≤ ∫⁻ _ in B, 1 ∂μ := lintegral_mono fun s ↦ by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith [expNeg_nonneg (f s)])
      _ = μ B := by simp
  have hd1 : J / μ B ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using hJle)
  have hdt : J / μ B ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hd1
  have hy : 1 - (J / μ B).toReal ∈ Set.Icc (0 : ℝ) 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hd1
    simp only [ENNReal.toReal_one] at this
    exact ⟨by linarith, by linarith [ENNReal.toReal_nonneg (a := J / μ B)]⟩
  refine ⟨ENNReal.negLog (1 - (J / μ B).toReal), ?_⟩
  rw [negLog_expNeg_and_expNeg_negLog.2 _ hy, sub_sub_cancel, ENNReal.ofReal_toReal hdt,
    ENNReal.div_mul_cancel hB0 hBt]

private lemma setLIntegral_one_sub_expNeg_add (μ : Measure S) (B : Set S) {f : S → ℝ≥0∞} (hf : Measurable f)
    (t : ℝ≥0∞) :
    ∫⁻ s in B, ENNReal.ofReal (1 - ENNReal.expNeg (f s + t)) ∂μ =
      ENNReal.ofReal (1 - ENNReal.expNeg t) * μ B +
        ENNReal.ofReal (ENNReal.expNeg t) * ∫⁻ s in B, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ := by
  have h0 := expNeg_nonneg
  have h1 := expNeg_le_one
  have hm : Measurable fun s ↦ ENNReal.ofReal (1 - ENNReal.expNeg (f s)) :=
    ((measurable_expNeg_comp hf).const_sub 1).ennreal_ofReal
  have hpt : ∀ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s + t)) = ENNReal.ofReal (1 - ENNReal.expNeg t) +
      ENNReal.ofReal (ENNReal.expNeg t) * ENNReal.ofReal (1 - ENNReal.expNeg (f s)) := by
    intro s
    rw [← ENNReal.ofReal_mul (h0 t), ← ENNReal.ofReal_add (sub_nonneg.mpr (h1 t))
      (mul_nonneg (h0 t) (sub_nonneg.mpr (h1 _))), ENNReal.expNeg_add]
    congr 1
    ring
  simp_rw [hpt]
  rw [lintegral_add_left measurable_const, lintegral_const_mul _ hm, setLIntegral_const]

private lemma lintegral_piecewise_add {B : Set S} [DecidablePred (· ∈ B)] (hB : MeasurableSet B)
    (F G : S → ℝ≥0∞) (ν : Measure S) :
    ∫⁻ s, B.piecewise F G s ∂ν = ∫⁻ s in B, F s ∂ν + ∫⁻ s in Bᶜ, G s ∂ν := by
  rw [← lintegral_add_compl _ hB]
  congr 1
  · exact setLIntegral_congr_fun hB fun s hs ↦ Set.piecewise_eq_of_mem _ _ _ hs
  · exact setLIntegral_congr_fun hB.compl fun s hs ↦ Set.piecewise_eq_of_notMem _ _ _ hs

omit [IsProbabilityMeasure P] in
/-- The key identity: inside `B`, the function `f` can be replaced by the constant `v`. -/
private lemma LaplaceBase.integral_mul_eq {ξ : Ω → Measure S} {μ : Measure S} (hL : LaplaceBase ξ μ P)
    {B : Set S} (hB : MeasurableSet B) {f : S → ℝ≥0∞} (hf : Measurable f) {v : ℝ≥0∞}
    (hv : ∫⁻ s in B, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ = ENNReal.ofReal (1 - ENNReal.expNeg v) * μ B)
    (t : ℝ≥0∞) {g : S → ℝ≥0∞} (hg : Measurable g) :
    ∫ ω, ENNReal.expNeg (∫⁻ s in B, f s ∂ξ ω) * ENNReal.expNeg (t * ξ ω B + ∫⁻ s in Bᶜ, g s ∂ξ ω) ∂P =
      ∫ ω, ENNReal.expNeg (v * ξ ω B) * ENNReal.expNeg (t * ξ ω B + ∫⁻ s in Bᶜ, g s ∂ξ ω) ∂P := by
  classical
  have hvm : Measurable fun _ : S ↦ v := measurable_const
  have h := hL (B.piecewise (fun s ↦ f s + t) g) (B.piecewise (fun _ ↦ v + t) g)
    ((hf.add_const t).piecewise hB hg) (measurable_const.piecewise hB hg) (by
      have hc : ∀ F : S → ℝ≥0∞, (fun s ↦ ENNReal.ofReal (1 - ENNReal.expNeg (B.piecewise F g s))) =
          B.piecewise (fun s ↦ ENNReal.ofReal (1 - ENNReal.expNeg (F s)))
            (fun s ↦ ENNReal.ofReal (1 - ENNReal.expNeg (g s))) := by
        intro F
        funext s
        by_cases hs : s ∈ B <;> simp [hs]
      rw [hc, hc, lintegral_piecewise_add hB, lintegral_piecewise_add hB,
        setLIntegral_one_sub_expNeg_add μ B hf t, setLIntegral_one_sub_expNeg_add μ B hvm t, hv,
        setLIntegral_const])
  simp_rw [lintegral_piecewise_add hB, lintegral_add_left hf, lintegral_add_left hvm, setLIntegral_const,
    add_assoc] at h
  simp_rw [← ENNReal.expNeg_add]
  exact h

/-! ### Conditional independence of the restrictions -/

/-- `expNeg ∘ X` is measurable, integrable and nonnegative for measurable `X`. -/
lemma measurable_integrable_ae_nonneg_expNeg_comp {X : Ω → ℝ≥0∞} (hX : Measurable X) :
    Measurable (fun ω ↦ ENNReal.expNeg (X ω)) ∧ Integrable (fun ω ↦ ENNReal.expNeg (X ω)) P ∧
      0 ≤ᵐ[P] fun ω ↦ ENNReal.expNeg (X ω) :=
  ⟨measurable_expNeg_comp hX, Kallenberg.Internal.LimitTheorems.Lind.integrable_expNeg_comp hX,
    Eventually.of_forall fun _ ↦ expNeg_nonneg _⟩

private lemma measurable_restrict_comp {ξ : Ω → Measure S} (hξ : Measurable ξ) {B : Set S} (hB : MeasurableSet B) :
    Measurable fun ω ↦ (ξ ω).restrict B := (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB).comp hξ

/-- Given `ξ B`, the mean of `e^{-ξ (f 1_B)}` is `e^{-v ξ B}`. -/
private lemma LaplaceBase.condExp_eq {ξ : Ω → Measure S} {μ : Measure S} (hL : LaplaceBase ξ μ P)
    (hξ : Measurable ξ) {B : Set S} (hB : MeasurableSet B) (hfin : ∀ᵐ ω ∂P, ξ ω B < ∞)
    {f : S → ℝ≥0∞} (hf : Measurable f) {v : ℝ≥0∞}
    (hv : ∫⁻ s in B, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ = ENNReal.ofReal (1 - ENNReal.expNeg v) * μ B) :
    P[fun ω ↦ ENNReal.expNeg (∫⁻ s in B, f s ∂ξ ω) | MeasurableSpace.comap (fun ω ↦ ξ ω B) inferInstance] =ᵐ[P]
      fun ω ↦ ENNReal.expNeg (v * ξ ω B) := by
  have hN : Measurable fun ω ↦ ξ ω B := (Measure.measurable_coe hB).comp hξ
  have hVm : Measurable fun ω ↦ ∫⁻ s in B, f s ∂ξ ω :=
    measurable_lintegral_comp (measurable_restrict_comp hξ hB) hf
  obtain ⟨hV1, hV2, hV3⟩ := measurable_integrable_ae_nonneg_expNeg_comp (P := P) hVm
  obtain ⟨hW1, hW2, hW3⟩ := measurable_integrable_ae_nonneg_expNeg_comp (P := P) (hN.const_mul v)
  have hloc := localizedSpace_unit
  let ζ : Ω → Measure Unit := fun ω ↦ ξ ω B • Measure.dirac ()
  have hζ : IsRandomMeasure ζ P := by
    refine ⟨Measure.measurable_of_measurable_coe _ fun A _ ↦ ?_, ?_⟩
    · simp only [ζ, Measure.smul_apply, smul_eq_mul]
      exact hN.mul_const _
    · filter_upwards [hfin] with ω hω
      exact ⟨fun A _ ↦ by
        simp only [ζ, Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top hω (measure_lt_top _ _)⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq hN.comap_le hV2 (fun _ _ _ ↦ hW2.integrableOn) ?_ ?_).symm
  · rintro _ ⟨D, hD, rfl⟩ -
    have hset : (fun ω ↦ ξ ω B) ⁻¹' D = ζ ⁻¹' {ν | ν Set.univ ∈ D} := by
      ext ω
      simp [ζ]
    rw [hset]
    refine (setIntegral_preimage_eq_of_forall_expNeg hζ hV1 hW1 hV2 hW2 hV3 hW3 (fun g _ _ _ ↦ ?_)
      (Measure.measurable_coe MeasurableSet.univ hD)).symm
    have h := hL.integral_mul_eq hB hf hv (g ()) (g := fun _ ↦ 0) measurable_const
    simpa [ζ, lintegral_smul_measure, mul_comm] using h
  · exact ((measurable_expNeg_comp (measurable_id.const_mul v)).comp
      (comap_measurable _)).stronglyMeasurable.aestronglyMeasurable

/-- On the events of the restriction to `Bᶜ`, `e^{-ξ (f 1_B)}` can be replaced by `e^{-v ξ B}`. -/
private lemma LaplaceBase.setIntegral_compl_eq [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S}
    (hL : LaplaceBase ξ μ P) (hξ : IsRandomMeasure ξ P) {B : Set S} (hB : MeasurableSet B)
    {f : S → ℝ≥0∞} (hf : Measurable f) {v : ℝ≥0∞}
    (hv : ∫⁻ s in B, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ = ENNReal.ofReal (1 - ENNReal.expNeg v) * μ B)
    {C : Set (Measure S)} (hC : MeasurableSet C) :
    ∫ ω in (fun ω ↦ (ξ ω).restrict Bᶜ) ⁻¹' C, ENNReal.expNeg (∫⁻ s in B, f s ∂ξ ω) ∂P =
      ∫ ω in (fun ω ↦ (ξ ω).restrict Bᶜ) ⁻¹' C, ENNReal.expNeg (v * ξ ω B) ∂P := by
  have hN : Measurable fun ω ↦ ξ ω B := (Measure.measurable_coe hB).comp hξ.measurable
  have hVm : Measurable fun ω ↦ ∫⁻ s in B, f s ∂ξ ω :=
    measurable_lintegral_comp (measurable_restrict_comp hξ.measurable hB) hf
  obtain ⟨hV1, hV2, hV3⟩ := measurable_integrable_ae_nonneg_expNeg_comp (P := P) hVm
  obtain ⟨hW1, hW2, hW3⟩ := measurable_integrable_ae_nonneg_expNeg_comp (P := P) (hN.const_mul v)
  have hζ : IsRandomMeasure (fun ω ↦ (ξ ω).restrict Bᶜ) P :=
    ⟨measurable_restrict_comp hξ.measurable hB.compl,
      hξ.ae_isBoundedlyFinite.mono fun ω hω ↦ by have := hω; infer_instance⟩
  refine setIntegral_preimage_eq_of_forall_expNeg hζ hV1 hW1 hV2 hW2 hV3 hW3 (fun g hg _ _ ↦ ?_) hC
  simpa using hL.integral_mul_eq hB hf hv 0 (g := fun s ↦ (g s : ℝ≥0∞)) hg.coe_nnreal_ennreal

private lemma LaplaceBase.condIndepField_restrict [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    {μ : Measure S} (hL : LaplaceBase ξ μ P) (hμ : μ.IsBoundedlyFinite) (hξ : IsRandomMeasure ξ P)
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    CondIndepField (MeasurableSpace.comap (fun ω ↦ ξ ω B) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict B) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict Bᶜ) inferInstance) P := by
  have hN : Measurable fun ω ↦ ξ ω B := (Measure.measurable_coe hB).comp hξ.measurable
  have hR : Measurable fun ω ↦ (ξ ω).restrict B := measurable_restrict_comp hξ.measurable hB
  have hR' : Measurable fun ω ↦ (ξ ω).restrict Bᶜ := measurable_restrict_comp hξ.measurable hB.compl
  have hNR : MeasurableSpace.comap (fun ω ↦ ξ ω B) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict B) inferInstance := by
    rintro _ ⟨D, hD, rfl⟩
    exact ⟨{ν | ν Set.univ ∈ D}, Measure.measurable_coe MeasurableSet.univ hD, by ext ω; simp⟩
  rw [Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq hR.comap_le hN.comap_le hR'.comap_le,
    sup_eq_left.2 hNR]
  rintro _ ⟨C, hC, rfl⟩
  set G : Set Ω := (fun ω ↦ (ξ ω).restrict Bᶜ) ⁻¹' C with hGdef
  have hG : MeasurableSet G := hR' hC
  have hGi : Integrable (G.indicator fun _ ↦ (1 : ℝ)) P :=
    Kallenberg.Internal.Conditioning.integrable_indicator_one hG
  have hG0 : 0 ≤ᵐ[P] G.indicator fun _ ↦ (1 : ℝ) :=
    Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hWs : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ ξ ω B) inferInstance]
      (P⟦G | MeasurableSpace.comap (fun ω ↦ ξ ω B) inferInstance⟧) := stronglyMeasurable_condExp
  have hW0 : 0 ≤ᵐ[P] P⟦G | MeasurableSpace.comap (fun ω ↦ ξ ω B) inferInstance⟧ := condExp_nonneg hG0
  have hζ : IsRandomMeasure (fun ω ↦ (ξ ω).restrict B) P :=
    ⟨hR, hξ.ae_isBoundedlyFinite.mono fun ω hω ↦ by have := hω; infer_instance⟩
  have hfin : ∀ᵐ ω ∂P, ξ ω B < ∞ :=
    hξ.ae_isBoundedlyFinite.mono fun ω hω ↦ hω.measure_lt_top_of_isBounded hBb
  refine (ae_eq_condExp_of_forall_setIntegral_eq hR.comap_le hGi
    (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_ (hWs.mono hNR).aestronglyMeasurable).symm
  rintro _ ⟨A, hA, rfl⟩ -
  refine setIntegral_preimage_eq_of_forall_expNeg hζ (hWs.mono hN.comap_le).measurable
    (measurable_const.indicator hG) integrable_condExp hGi hW0 hG0 (fun g hg _ _ ↦ ?_) hA
  have hg' : Measurable fun s ↦ (g s : ℝ≥0∞) := hg.coe_nnreal_ennreal
  obtain ⟨v, hv⟩ := exists_mean_exponent μ (hμ.measure_lt_top_of_isBounded hBb).ne fun s ↦ (g s : ℝ≥0∞)
  have hVm : Measurable fun ω ↦ ∫⁻ s in B, (g s : ℝ≥0∞) ∂ξ ω := measurable_lintegral_comp hR hg'
  have hVi := (measurable_integrable_ae_nonneg_expNeg_comp (P := P) hVm).2.1
  have hUi := (measurable_integrable_ae_nonneg_expNeg_comp (P := P) (hN.const_mul v)).2.1
  have hUs : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ ξ ω B) inferInstance]
      fun ω ↦ ENNReal.expNeg (v * ξ ω B) :=
    ((measurable_expNeg_comp (measurable_id.const_mul v)).comp (comap_measurable _)).stronglyMeasurable
  have hbd : ∀ X : Ω → ℝ≥0∞, ∀ᵐ ω ∂P, ‖ENNReal.expNeg (X ω)‖ ≤ 1 := fun X ↦ Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  have hind : ∀ X : Ω → ℝ, ∫ ω, G.indicator (fun _ ↦ (1 : ℝ)) ω * X ω ∂P = ∫ ω in G, X ω ∂P := fun X ↦ by
    rw [← integral_indicator hG]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases h : ω ∈ G <;> simp [h]
  calc ∫ ω, (P⟦G | MeasurableSpace.comap (fun ω ↦ ξ ω B) inferInstance⟧) ω *
        ENNReal.expNeg (∫⁻ s in B, g s ∂ξ ω) ∂P
      = ∫ ω, ENNReal.expNeg (∫⁻ s in B, g s ∂ξ ω) *
          (P⟦G | MeasurableSpace.comap (fun ω ↦ ξ ω B) inferInstance⟧) ω ∂P := by simp_rw [mul_comm]
    _ = ∫ ω, ENNReal.expNeg (v * ξ ω B) *
          (P⟦G | MeasurableSpace.comap (fun ω ↦ ξ ω B) inferInstance⟧) ω ∂P :=
        integral_mul_of_condExp_eq hN.comap_le hVi
          (integrable_condExp.bdd_mul hVi.aestronglyMeasurable (hbd _)) hWs
          (hL.condExp_eq hξ.measurable hB hfin hg' hv)
    _ = ∫ ω, (P⟦G | MeasurableSpace.comap (fun ω ↦ ξ ω B) inferInstance⟧) ω *
          ENNReal.expNeg (v * ξ ω B) ∂P := by simp_rw [mul_comm]
    _ = ∫ ω, G.indicator (fun _ ↦ (1 : ℝ)) ω * ENNReal.expNeg (v * ξ ω B) ∂P :=
        (integral_mul_of_condExp_eq hN.comap_le hGi
          (hGi.mul_bdd hUi.aestronglyMeasurable (hbd _)) hUs EventuallyEq.rfl).symm
    _ = ∫ ω, G.indicator (fun _ ↦ (1 : ℝ)) ω * ENNReal.expNeg (∫⁻ s in B, g s ∂ξ ω) ∂P := by
        rw [hind, hind]
        exact (hL.setIntegral_compl_eq hξ hB hg' hv hC).symm

/-- A Cox process is almost surely finite on bounded sets. -/
private lemma isRandomMeasure_of_isCoxProcess [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S}
    (hξ : IsCoxProcess ξ η P) : IsRandomMeasure ξ P := by
  have hK := (isPoissonKernel_poissonKernel (S := S)).1
  have hMarkov : IsMarkovKernel (poissonKernel S) := hK.isMarkovKernel
  have hset : MeasurableSet {z : Measure S × Measure S | z.2.IsBoundedlyFinite} :=
    BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.preimage measurable_snd
  have hae : ∀ᵐ z ∂((P.map η) ⊗ₘ poissonKernel S), z.2.IsBoundedlyFinite := by
    rw [Measure.ae_compProd_iff hset]
    refine Eventually.of_forall fun μ ↦ ?_
    by_cases hμ : μ.IsBoundedlyFinite
    · exact ae_isBoundedlyFinite_of_isPoissonProcess (hK.isPoissonProcess μ hμ)
    · rw [hK.eq_dirac_zero μ hμ, ae_dirac_iff BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
      exact inferInstance
  refine ⟨hξ.measurable, ?_⟩
  simpa using (hξ.hasCondDistrib.ae_iff (measurableSet_setOfPred.mp hset)).mpr hae

/-- [kallenberg2021], Theorem 15.4 (iii): for a mixed Poisson or mixed binomial process `ξ` and a
bounded measurable set `B`, the restrictions of `ξ` to `B` and to `Bᶜ` are conditionally independent
given `ξ B`. -/
theorem condIndepField_restrict_of_isMixed [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    (hξ : (∃ (μ : Measure S) (α : Ω → ℝ≥0), IsMixedPoissonProcess ξ μ α P) ∨
      ∃ (μ : Measure S) (κ : Ω → ℕ), IsMixedBinomialProcess ξ μ κ P)
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    CondIndepField (MeasurableSpace.comap (fun ω ↦ ξ ω B) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict B) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict Bᶜ) inferInstance) P := by
  rcases hξ with ⟨μ, α, h⟩ | ⟨μ, κ, h⟩
  · exact (laplaceBase_of_isMixedPoissonProcess h).condIndepField_restrict h.isBoundedlyFinite
      (isRandomMeasure_of_isCoxProcess h.isCoxProcess) hB hBb
  · have hμ : IsProbabilityMeasure μ := h.isProbabilityMeasure
    refine (laplaceBase_of_isMixedBinomialProcess h).condIndepField_restrict inferInstance ⟨h.measurable, ?_⟩ hB hBb
    filter_upwards [(ae_apply_univ_of_isMixedBinomialProcess h).1] with ω hω
    exact ⟨fun A _ ↦ (measure_mono (Set.subset_univ A)).trans_lt (by rw [hω]; exact ENNReal.natCast_lt_top _)⟩

/-! ### Restrictions are mixed binomial processes -/

/-- Laplace criterion for mixed binomial processes. The variable `κ` gives only the law of the
number of points. -/
lemma exists_isMixedBinomialProcess_of_integral_expNeg [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    (hξ : IsRandomMeasure ξ P) {μ : Measure S} [IsProbabilityMeasure μ] {κ : Ω → ℕ} (hκ : Measurable κ)
    (h : ∀ f : S → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) →
      ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) ∂P = ∫ ω, (∫ s, ENNReal.expNeg (f s) ∂μ) ^ κ ω ∂P) :
    ∃ κ' : Ω → ℕ, IsMixedBinomialProcess ξ μ κ' P := by
  let K : Kernel ℕ (Measure S) := Kernel.ofFunOfCountable (binomialProcessLaw μ)
  have hKm : IsMarkovKernel K := ⟨fun n ↦ by
    change IsProbabilityMeasure (binomialProcessLaw μ n)
    infer_instance⟩
  have hQ : IsProbabilityMeasure (P.map κ) :=
    ⟨by rw [Measure.map_apply hκ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let J : Measure (ℕ × Measure S) := P.map κ ⊗ₘ K
  have hJfst : J.map Prod.fst = P.map κ := Measure.fst_compProd (P.map κ) K
  have hJ : IsMixedBinomialProcess (Prod.snd : ℕ × Measure S → Measure S) μ Prod.fst J := by
    refine ⟨measurable_snd, measurable_fst, inferInstance, ⟨measurable_id.aemeasurable, ?_⟩⟩
    rw [hJfst]
    exact Measure.map_id
  have huniv := (ae_apply_univ_of_isMixedBinomialProcess hJ).1
  have hJr : IsRandomMeasure (Prod.snd : ℕ × Measure S → Measure S) J := by
    refine ⟨measurable_snd, ?_⟩
    filter_upwards [huniv] with z hz
    exact ⟨fun A _ ↦ (measure_mono (Set.subset_univ A)).trans_lt (by rw [hz]; exact ENNReal.natCast_lt_top _)⟩
  have hid : IdentDistrib ξ (Prod.snd : ℕ × Measure S → Measure S) P J := by
    refine identDistrib_of_integral_expNeg_eq hξ hJr fun f hf hfb ↦ ?_
    rw [h f hf hfb, integral_expNeg_of_isMixedBinomialProcess hJ hf.coe_nnreal_ennreal]
    have h1 := integral_map (μ := J) measurable_fst.aemeasurable
      (f := fun n : ℕ ↦ (∫ s, ENNReal.expNeg (f s) ∂μ) ^ n) (measurable_of_countable _).aestronglyMeasurable
    have h2 := integral_map (μ := P) hκ.aemeasurable
      (f := fun n : ℕ ↦ (∫ s, ENNReal.expNeg (f s) ∂μ) ^ n) (measurable_of_countable _).aestronglyMeasurable
    rw [← h1, hJfst, h2]
  let c : Measure S → ℕ := fun ν ↦ ⌊(ν Set.univ).toNNReal⌋₊
  have hc : Measurable c :=
    Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe MeasurableSet.univ))
  have hcJ : (fun z : ℕ × Measure S ↦ (c z.2, z.2)) =ᵐ[J] id := by
    filter_upwards [huniv] with z hz
    simp [c, hz]
  have hpair : P.map (fun ω ↦ (c (ξ ω), ξ ω)) = J := by
    have hcm : Measurable fun ν : Measure S ↦ (c ν, ν) := hc.prodMk measurable_id
    have h1 : P.map (fun ω ↦ (c (ξ ω), ξ ω)) = (P.map ξ).map fun ν ↦ (c ν, ν) :=
      (Measure.map_map hcm hξ.measurable).symm
    rw [h1, hid.map_eq, Measure.map_map hcm measurable_snd]
    exact (Measure.map_congr hcJ).trans Measure.map_id
  have hcξ : Measurable fun ω ↦ c (ξ ω) := hc.comp hξ.measurable
  have hfst : P.map (fun ω ↦ c (ξ ω)) = P.map κ := by
    rw [← hJfst, ← hpair, Measure.map_map measurable_fst (hcξ.prodMk hξ.measurable)]
    rfl
  refine ⟨fun ω ↦ c (ξ ω), hξ.measurable, hcξ, inferInstance, ⟨(hcξ.prodMk hξ.measurable).aemeasurable, ?_⟩⟩
  rw [hfst]
  exact hpair

/-- The `expNeg` integral under the conditional measure `μ[· | B]` equals `1` minus the normalized
integral of `ofReal (1 - expNeg f)` over `B`. -/
lemma integral_expNeg_cond {μ : Measure S} {B : Set S} (hB0 : μ B ≠ 0) (hBt : μ B ≠ ∞)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫ s, ENNReal.expNeg (f s) ∂(ProbabilityTheory.cond μ B) =
      1 - (∫⁻ s in B, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ).toReal / (μ B).toReal := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.cond μ B) := cond_isProbabilityMeasure_of_finite hB0 hBt
  rw [integral_expNeg_eq_one_sub hf, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul]

omit [IsProbabilityMeasure P] in
private lemma ae_exists_nat_eq [Bornology S] {ξ : Ω → Measure S} (hξ : IsPointProcess ξ P) {B : Set S}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    ∀ᵐ ω ∂P, ξ ω B = (⌊(ξ ω B).toNNReal⌋₊ : ℕ) := by
  filter_upwards [hξ.ae_isPointMeasure] with ω hω
  obtain ⟨n, hn⟩ := hω B hB hBb
  simp [hn]

/-- The restriction to a set of positive base mass is a mixed binomial process with the conditioned
base. -/
private lemma LaplaceBase.exists_isMixedBinomialProcess_restrict [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    {μ : Measure S} (hL : LaplaceBase ξ μ P) (hξ : IsPointProcess ξ P) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) (hB0 : μ B ≠ 0) (hBt : μ B ≠ ∞) :
    ∃ κ : Ω → ℕ, IsMixedBinomialProcess (fun ω ↦ (ξ ω).restrict B) (ProbabilityTheory.cond μ B) κ P := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.cond μ B) := cond_isProbabilityMeasure_of_finite hB0 hBt
  have hN : Measurable fun ω ↦ ξ ω B := (Measure.measurable_coe hB).comp hξ.measurable
  refine exists_isMixedBinomialProcess_of_integral_expNeg (κ := fun ω ↦ ⌊(ξ ω B).toNNReal⌋₊)
    ⟨measurable_restrict_comp hξ.measurable hB,
      hξ.ae_isBoundedlyFinite.mono fun ω hω ↦ by have := hω; infer_instance⟩
    (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp hN)) fun f hf _ ↦ ?_
  have hf' : Measurable fun s ↦ (f s : ℝ≥0∞) := hf.coe_nnreal_ennreal
  obtain ⟨v, hv⟩ := exists_mean_exponent μ hBt fun s ↦ (f s : ℝ≥0∞)
  have h1 := hL.integral_mul_eq hB hf' hv 0 (g := fun _ ↦ 0) measurable_const
  simp only [zero_mul, lintegral_zero, add_zero, expNeg_zero, mul_one] at h1
  have hBr : (μ B).toReal ≠ 0 := (ENNReal.toReal_pos hB0 hBt).ne'
  have hmean : ∫ s, ENNReal.expNeg (f s) ∂(ProbabilityTheory.cond μ B) = ENNReal.expNeg v := by
    rw [integral_expNeg_cond hB0 hBt hf', hv, ENNReal.toReal_mul, mul_div_assoc, div_self hBr, mul_one,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (expNeg_le_one _)), sub_sub_cancel]
  rw [h1, hmean]
  refine integral_congr_ae ?_
  filter_upwards [ae_exists_nat_eq hξ hB hBb] with ω hω
  rw [← ENNReal.expNeg_nat_mul, ← hω, mul_comm]

private lemma LaplaceBase.ae_restrict_eq_zero {ξ : Ω → Measure S}
    {μ : Measure S} (hL : LaplaceBase ξ μ P) (hξ : Measurable ξ) {B : Set S} (hB : MeasurableSet B)
    (hB0 : μ B = 0) : ∀ᵐ ω ∂P, (ξ ω).restrict B = 0 := by
  have hN : Measurable fun ω ↦ ξ ω B := (Measure.measurable_coe hB).comp hξ
  have h1 := hL.integral_mul_eq hB (f := fun _ ↦ 0) (v := ∞) measurable_const
    (by simp [hB0]) 0 (g := fun _ ↦ 0) measurable_const
  simp only [zero_mul, lintegral_zero, add_zero, expNeg_zero, mul_one,
    integral_const, probReal_univ, smul_eq_mul] at h1
  obtain ⟨-, hi, -⟩ := measurable_integrable_ae_nonneg_expNeg_comp (P := P) (hN.const_mul ∞)
  have h2 : ∫ ω, (1 - ENNReal.expNeg (∞ * ξ ω B)) ∂P = 0 := by
    rw [integral_sub (integrable_const _) hi, ← h1]
    simp
  have h3 := (integral_eq_zero_iff_of_nonneg
    (fun ω ↦ sub_nonneg.mpr (expNeg_le_one _))
    ((integrable_const _).sub hi)).mp h2
  filter_upwards [h3] with ω hω
  rw [Measure.restrict_eq_zero]
  by_contra hne
  rw [ENNReal.top_mul hne] at hω
  simp [ENNReal.expNeg] at hω

/-- Step for the implication (i) ⇒ (ii) of Theorem 15.4. -/
lemma LaplaceBase.exists_restrict [Nonempty S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    {μ : Measure S} (hL : LaplaceBase ξ μ P) (hμ : μ.IsBoundedlyFinite) (hξ : IsPointProcess ξ P) {B : Set S}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    ∃ (μ : Measure S) (κ : Ω → ℕ), IsMixedBinomialProcess (fun ω ↦ (ξ ω).restrict B) μ κ P := by
  by_cases hB0 : μ B = 0
  · exact ⟨Measure.dirac (Classical.arbitrary S), _,
      (isMixed_of_ae_eq_zero (measurable_restrict_comp hξ.measurable hB)
        (hL.ae_restrict_eq_zero hξ.measurable hB hB0)).1 _ inferInstance⟩
  · obtain ⟨κ, hκ⟩ := hL.exists_isMixedBinomialProcess_restrict hξ hB hBb hB0
      (hμ.measure_lt_top_of_isBounded hBb).ne
    exact ⟨_, κ, hκ⟩

/-! ### From the restrictions to the process -/

omit [IsProbabilityMeasure P] in
private lemma isPointProcess_restrict [Bornology S] {ξ : Ω → Measure S} (hξ : IsPointProcess ξ P)
    {B : Set S} (hB : MeasurableSet B) : IsPointProcess (fun ω ↦ (ξ ω).restrict B) P where
  measurable := measurable_restrict_comp hξ.measurable hB
  ae_isBoundedlyFinite := hξ.ae_isBoundedlyFinite.mono fun ω hω ↦ by have := hω; infer_instance
  ae_isPointMeasure := hξ.ae_isPointMeasure.mono fun ω hω A hA hAb ↦ by
    rw [Measure.restrict_apply hA]
    exact hω _ (hA.inter hB) (hAb.subset Set.inter_subset_left)

/-- The bases of the restrictions to the sets `K n` are the conditioned versions of one measure. -/
lemma exists_common_conditional_base [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    (hξ : IsPointProcess ξ P) {K : ℕ → Set S} (hK : Monotone K) (hKm : ∀ n, MeasurableSet (K n))
    (hKb : ∀ n, Bornology.IsBounded (K n)) (hKc : ∀ B, Bornology.IsBounded B → ∃ n, B ⊆ K n)
    (h0 : ¬ ∀ᵐ ω ∂P, (ξ ω).restrict (K 0) = 0)
    (h : ∀ n, ∃ (μ : Measure S) (κ : Ω → ℕ), IsMixedBinomialProcess (fun ω ↦ (ξ ω).restrict (K n)) μ κ P) :
    ∃ μ : Measure S, μ.IsBoundedlyFinite ∧ μ (K 0) = 1 ∧ ∀ n, ∃ κ : Ω → ℕ,
      IsMixedBinomialProcess (fun ω ↦ (ξ ω).restrict (K n)) (ProbabilityTheory.cond μ (K n)) κ P := by
  choose β κ hβ using h
  have hβp : ∀ n, IsProbabilityMeasure (β n) := fun n ↦ (hβ n).isProbabilityMeasure
  have hnz : ∀ n, ¬ ∀ᵐ ω ∂P, (ξ ω).restrict (K n) = 0 := fun n hn ↦ h0 <| by
    filter_upwards [hn] with ω hω
    rw [← Measure.restrict_restrict_of_subset (hK (Nat.zero_le n)), hω, Measure.restrict_zero]
  have hrr : ∀ n m, n ≤ m → (fun ω ↦ ((ξ ω).restrict (K m)).restrict (K n)) = fun ω ↦ (ξ ω).restrict (K n) :=
    fun n m hnm ↦ funext fun ω ↦ Measure.restrict_restrict_of_subset (hK hnm)
  have hpos : ∀ n m, n ≤ m → β m (K n) ≠ 0 := by
    intro n m hnm hz
    have h1 := (laplaceBase_of_isMixedBinomialProcess (hβ m)).ae_restrict_eq_zero (hβ m).measurable (hKm n) hz
    exact hnz n (h1.mono fun ω hω ↦ (congrFun (hrr n m hnm) ω).symm.trans hω)
  have hcons : ∀ n m, n ≤ m → β n = ProbabilityTheory.cond (β m) (K n) := by
    intro n m hnm
    obtain ⟨κ', hκ'⟩ := (laplaceBase_of_isMixedBinomialProcess (hβ m)).exists_isMixedBinomialProcess_restrict
      (isPointProcess_restrict hξ (hKm m)) (hKm n) (hKb n) (hpos n m hnm) (measure_ne_top _ _)
    rw [hrr n m hnm] at hκ'
    exact eq_of_isMixedBinomialProcess (hβ n) hκ' (hnz n)
  let ν : ℕ → Measure S := fun n ↦ (β n (K 0))⁻¹ • β n
  have hν : ∀ n m, n ≤ m → (ν m).restrict (K n) = ν n := by
    intro n m hnm
    have h1 : β n (K 0) = (β m (K n))⁻¹ * β m (K 0) := by
      rw [hcons n m hnm, cond_apply (hKm n), Set.inter_eq_self_of_subset_right (hK (Nat.zero_le n))]
    have ha := hpos n m hnm
    have hb := hpos 0 m (Nat.zero_le m)
    have h2 : (β n (K 0))⁻¹ * (β m (K n))⁻¹ = (β m (K 0))⁻¹ := by
      rw [h1, ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inr hb), inv_inv, mul_right_comm,
        ENNReal.mul_inv_cancel ha (measure_ne_top _ _), one_mul]
    change ((β m (K 0))⁻¹ • β m).restrict (K n) = (β n (K 0))⁻¹ • β n
    rw [Measure.restrict_smul, ← h2, mul_smul]
    congr 1
    exact (hcons n m hnm).symm
  have hUn : ⋃ n, K n = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨n, hn⟩ := hKc {x} Bornology.isBounded_singleton
    exact Set.mem_iUnion.2 ⟨n, hn rfl⟩
  have hDm : ∀ n, MeasurableSet (disjointed K n) := fun n ↦ MeasurableSet.disjointed hKm n
  let μ : Measure S := Measure.sum fun n ↦ (ν n).restrict (disjointed K n)
  have hμ : ∀ k, μ.restrict (K k) = ν k := by
    intro k
    have h1 : ∀ n, ((ν n).restrict (disjointed K n)).restrict (K k) = (ν k).restrict (disjointed K n) := by
      intro n
      rcases le_total n k with hnk | hkn
      · rw [Measure.restrict_restrict (hKm k), Set.inter_eq_self_of_subset_right
          ((disjointed_subset K n).trans (hK hnk)), ← hν n k hnk, Measure.restrict_restrict_of_subset
          (disjointed_subset K n)]
      · rw [Measure.restrict_comm (hKm k), hν k n hkn]
    calc μ.restrict (K k) = Measure.sum fun n ↦ ((ν n).restrict (disjointed K n)).restrict (K k) :=
          Measure.restrict_sum _ (hKm k)
      _ = Measure.sum fun n ↦ (ν k).restrict (disjointed K n) := by simp_rw [h1]
      _ = (ν k).restrict (⋃ n, disjointed K n) :=
          (Measure.restrict_iUnion (disjoint_disjointed K) hDm).symm
      _ = ν k := by rw [iUnion_disjointed, hUn, Measure.restrict_univ]
  have hμK : ∀ n, μ (K n) = (β n (K 0))⁻¹ := by
    intro n
    rw [← Measure.restrict_apply_univ, hμ n]
    simp [ν]
  have hKt : ∀ n, μ (K n) < ∞ := fun n ↦ by
    rw [hμK]
    exact ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (hpos 0 n (Nat.zero_le n)))
  refine ⟨μ, ⟨fun B hB ↦ ?_⟩, ?_, fun n ↦ ⟨κ n, ?_⟩⟩
  · obtain ⟨n, hn⟩ := hKc B hB
    exact (measure_mono hn).trans_lt (hKt n)
  · have h1 : μ (K 0) = ν 0 (K 0) := by rw [← hμ 0, Measure.restrict_apply_self]
    rw [h1]
    exact ENNReal.inv_mul_cancel (hpos 0 0 le_rfl) (measure_ne_top _ _)
  · have h1 : ProbabilityTheory.cond μ (K n) = β n := by
      rw [ProbabilityTheory.cond, hμ n, hμK n, inv_inv]
      change β n (K 0) • (β n (K 0))⁻¹ • β n = β n
      rw [smul_smul, ENNReal.mul_inv_cancel (hpos 0 n (Nat.zero_le n)) (measure_ne_top _ _), one_smul]
    rw [h1]
    exact hβ n

end Kallenberg.Internal.PointProcesses
