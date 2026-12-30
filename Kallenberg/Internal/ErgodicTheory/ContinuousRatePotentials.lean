/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.SupportingMeasureDensities
public import Kallenberg.Internal.ErgodicTheory.CadlagPathShift
public import Kallenberg.Internal.ErgodicTheory.ConservativeFellerMarkov
public import Kallenberg.Internal.ErgodicTheory.ConstantRatePotentials
public import Kallenberg.Internal.ErgodicTheory.ResolventEquation

/-! # Auxiliary results: bounded potentials are continuous

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeightedPotentials`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.ErgodicTheory

section ContinuousRatePotential

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}

/-- For a regular Feller process and a constant positive rate `a`, the potential `U_a F` is
continuous for every bounded measurable function `F : S → ℝ≥0∞`. -/
theorem continuous_ratePotential_const (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ)
    {a : ℝ≥0} (ha : 0 < a) {F : S → ℝ≥0∞} (hF : Measurable F) (hFb : ∃ C : ℝ≥0, ∀ x, F x ≤ C) :
    Continuous (ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun _ ↦ (a : ℝ≥0∞)) F) := by
  let X : ℝ≥0 → CadlagPath S → S := fun t ω ↦ ω.1 t
  have hMarkov : IsMarkovFamily X (Filtration.pathRightCont IsCadlag) CadlagPath.shift P :=
    (isMarkovFamily_of_isConservativeFellerFamily hP).1
  have hκeq : ∀ t, κ t = P.map (X t) := (isMarkovFamily_of_isConservativeFellerFamily hP).2
  have hPM : IsMarkovKernel P := hMarkov.isMarkovKernel
  have hX : Measurable fun p : ℝ≥0 × CadlagPath S ↦ X p.1 p.2 :=
    measurable_eval_and_shift_cadlagPath.1
  have hprob : ∀ t, IsMarkovKernel (κ t) := fun t =>
    hP.isFellerTransitionSemigroup.isTransitionSemigroup.isMarkovKernel t
  have hκfun : (fun t ↦ P.map (X t)) = κ := by
    funext t
    exact (hκeq t).symm
  have hReq : ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) F = semigroupResolvent κ a F := by
    rw [ratePotential_const hX a hF, hκfun]
  rw [hReq]
  obtain ⟨C, hFC⟩ := hFb
  let w : ℝ≥0 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-(a * t)))
  have hw : Measurable w := by
    unfold w
    fun_prop
  have hw_ne_top : ∀ t : ℝ≥0, w t ≠ ∞ := fun t ↦ by
    unfold w
    exact ENNReal.ofReal_ne_top
  have htrans_eq (t : ℝ≥0) (y : S) :
      (κ t).transitionOpENNReal F y = ∫⁻ ω : CadlagPath S, F (ω.1 t) ∂P y := by
    have hXt : Measurable fun ω : CadlagPath S ↦ ω.1 t :=
      (measurable_pi_apply t).comp measurable_subtype_coe
    rw [hκeq t, ProbabilityTheory.Kernel.transitionOpENNReal,
      ProbabilityTheory.Kernel.map_apply P hXt y, lintegral_map hF hXt]
  have htrans_meas (y : S) : Measurable fun t : ℝ≥0 ↦ (κ t).transitionOpENNReal F y := by
    have hu : Measurable fun p : ℝ≥0 × CadlagPath S ↦ F (p.2.1 p.1) := hF.comp hX
    have h := hu.lintegral_prod_right' (ν := P y)
    convert h using 1
    funext t
    exact htrans_eq t y
  have hT_le (t : ℝ≥0) (y : S) : (κ t).transitionOpENNReal F y ≤ (C : ℝ≥0∞) := by
    rw [ProbabilityTheory.Kernel.transitionOpENNReal]
    calc
      ∫⁻ z, F z ∂κ t y ≤ ∫⁻ z, (C : ℝ≥0∞) ∂κ t y := lintegral_mono fun z ↦ hFC z
      _ = (C : ℝ≥0∞) * (κ t y) Set.univ := by rw [lintegral_const]
      _ = (C : ℝ≥0∞) := by
        have hmarkov : IsMarkovKernel (κ t) := hprob t
        rw [measure_univ, mul_one]
  have hw_int_eq : ∫⁻ t : ℝ≥0, w t ∂lebesgueNNReal = ENNReal.ofReal ((a : ℝ)⁻¹) := by
    have hExp_eq : (fun t : ℝ≥0 ↦ Real.exp (-(a * t))) =
        fun t : ℝ≥0 ↦ Real.exp (-(a : ℝ) * (t : ℝ)) := by
      funext t
      congr 1
      rw [neg_mul]
    have hInt : Integrable (fun t : ℝ≥0 ↦ Real.exp (-(a * t))) lebesgueNNReal := by
      rw [hExp_eq]
      exact Kallenberg.Internal.Feller.integrable_exp_weight (NNReal.coe_pos.mpr ha)
    have hnn : 0 ≤ᵐ[lebesgueNNReal] (fun t : ℝ≥0 ↦ Real.exp (-(a * t))) :=
      Eventually.of_forall fun t ↦ (Real.exp_pos _).le
    change ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(a * t))) ∂lebesgueNNReal = _
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn]
    congr 1
    rw [hExp_eq, Kallenberg.Internal.Feller.integral_exp_weight (NNReal.coe_pos.mpr ha)]
  have h_fin : ∫⁻ t : ℝ≥0, w t * (C : ℝ≥0∞) ∂lebesgueNNReal ≠ ∞ := by
    rw [lintegral_mul_const (C : ℝ≥0∞) hw, hw_int_eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  have hcont_t (t : ℝ≥0) (ht : 0 < t) :
      Continuous fun y : S ↦ (κ t).transitionOpENNReal F y := by
    exact (continuousOn_transitionOpENNReal hρ hprob hF ⟨C, hFC⟩).comp_continuous
      (continuous_const.prodMk continuous_id) (fun y ↦ ht)
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rw [ContinuousAt]
  have h_meas : ∀ᶠ y in 𝓝 x, Measurable fun t : ℝ≥0 ↦ w t * (κ t).transitionOpENNReal F y :=
    Eventually.of_forall fun y ↦ hw.mul (htrans_meas y)
  have h_bound : ∀ᶠ y in 𝓝 x, ∀ᵐ t ∂lebesgueNNReal,
      w t * (κ t).transitionOpENNReal F y ≤ w t * (C : ℝ≥0∞) :=
    Eventually.of_forall fun y ↦
      Eventually.of_forall fun t ↦ mul_le_mul_of_nonneg_left (hT_le t y) (zero_le : 0 ≤ w t)
  have h_lim : ∀ᵐ t : ℝ≥0 ∂lebesgueNNReal,
      Tendsto (fun y : S ↦ w t * (κ t).transitionOpENNReal F y) (𝓝 x)
        (𝓝 (w t * (κ t).transitionOpENNReal F x)) := by
    have hne0 : ∀ᵐ t : ℝ≥0 ∂lebesgueNNReal, t ≠ 0 := by
      rw [ae_iff]
      simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
    filter_upwards [hne0] with t ht
    have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hcont : Continuous fun y : S ↦ w t * (κ t).transitionOpENNReal F y :=
      (ENNReal.continuous_const_mul (hw_ne_top t)).comp (hcont_t t htpos)
    exact hcont.tendsto x
  exact tendsto_lintegral_filter_of_dominated_convergence (μ := lebesgueNNReal)
    (F := fun (y : S) (t : ℝ≥0) ↦ w t * (κ t).transitionOpENNReal F y)
    (f := fun t : ℝ≥0 ↦ w t * (κ t).transitionOpENNReal F x)
    (fun t : ℝ≥0 ↦ w t * (C : ℝ≥0∞)) h_meas h_bound h_fin h_lim

/-- [kallenberg2021], Lemma 26.14: for a regular Feller process and bounded, measurable functions
`f, h ≥ 0`, if the potential `U_h f` is bounded, it is continuous. -/
theorem continuous_ratePotential (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ) {f h : S → ℝ≥0∞} (hf : Measurable f)
    (hfb : ∃ C : ℝ≥0, ∀ x, f x ≤ C) (hh : Measurable h) (hhb : ∃ C : ℝ≥0, ∀ x, h x ≤ C)
    (hU : ∃ C : ℝ≥0, ∀ x, ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P h f x ≤ C) :
    Continuous (ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P h f) := by
  let X : ℝ≥0 → CadlagPath S → S := fun t ω ↦ ω.1 t
  have hMarkov : IsMarkovFamily X (Filtration.pathRightCont IsCadlag) CadlagPath.shift P :=
    (isMarkovFamily_of_isConservativeFellerFamily hP).1
  have hX : Measurable fun p : ℝ≥0 × CadlagPath S ↦ X p.1 p.2 :=
    measurable_eval_and_shift_cadlagPath.1
  obtain ⟨Ch, hhC⟩ := hhb
  let a : ℝ≥0 := Ch + 1
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hha : ∀ x, h x ≤ (a : ℝ≥0∞) := fun x ↦ by
    refine le_trans (hhC x) ?_
    exact ENNReal.coe_le_coe.mpr (le_add_right le_rfl)
  have hUf_meas : Measurable fun y ↦ ratePotential X P h f y :=
    measurable_ratePotential hX hh hf
  let G : S → ℝ≥0∞ := fun y ↦ ((a : ℝ≥0∞) - h y) * ratePotential X P h f y
  have hG_meas : Measurable G := (measurable_const.sub hh).mul hUf_meas
  obtain ⟨CU, hUC⟩ := hU
  have hG_bound : ∃ C : ℝ≥0, ∀ y, G y ≤ C := by
    refine ⟨a * CU, fun y ↦ ?_⟩
    calc
      G y = ((a : ℝ≥0∞) - h y) * ratePotential X P h f y := rfl
      _ ≤ (a : ℝ≥0∞) * (CU : ℝ≥0∞) := mul_le_mul' tsub_le_self (hUC y)
      _ = ((a * CU : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_mul]
  have hU_eq (x : S) : ratePotential X P h f x =
      ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) f x +
        ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) G x :=
    (ratePotential_eq_add_ratePotential (X := X) (𝓕 := Filtration.pathRightCont IsCadlag) (θ := CadlagPath.shift) (P := P)
      (f := f) (h := fun _ ↦ (a : ℝ≥0∞)) (k := h) hMarkov hX hf measurable_const hh hha ⟨a, fun _ ↦ le_rfl⟩ x).1
  have hcont1 : Continuous (ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) f) :=
    continuous_ratePotential_const hP hρ ha hf hfb
  have hcont2 : Continuous (ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) G) :=
    continuous_ratePotential_const hP hρ ha hG_meas hG_bound
  have hfun : ratePotential X P h f = fun x ↦
      ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) f x + ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) G x := by
    funext x
    exact hU_eq x
  rw [hfun]
  exact hcont1.add hcont2

end ContinuousRatePotential

end Kallenberg.Internal.ErgodicTheory
