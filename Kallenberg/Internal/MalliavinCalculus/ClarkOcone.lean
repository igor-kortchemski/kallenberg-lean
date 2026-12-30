/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
public import Kallenberg.Internal.MalliavinCalculus.BrownianKernels
public import Kallenberg.Internal.MalliavinCalculus.ClosedChain
public import Kallenberg.Internal.MalliavinCalculus.CoordinateGraph
public import Kallenberg.Internal.MalliavinCalculus.HarmonicEnergy
public import Kallenberg.Internal.MalliavinCalculus.PastProjection
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
public import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
public import Kallenberg.Internal.MalliavinCalculus.TerminalDuality
import Kallenberg.Internal.MalliavinCalculus.TensorSections
public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.StochasticCalculus.ParameterizedStochasticIntegrals
public import Kallenberg.Internal.WienerChaos.FourierTotal
import all Kallenberg.Internal.MalliavinCalculus.TensorSections -- private general section L² lemma
import all Kallenberg.Internal.BrownianCalculus.BrownianFiltration -- private completion and measurability helpers

/-! # Auxiliary results: Saturation of the time-one integral bound

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.BrownianIntegration`.

The derivative of a variable is projected on the past, and the divergence of the projection is
compared with the centered variable. For the sine and the cosine of a Gaussian coordinate the
isometry bound is saturated, by the energy identity, so that the two agree; duality and Fourier
uniqueness extend this to every differentiable variable of the σ-field at time one. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.MalliavinCalculus

/-- Lebesgue measure on the unit interval, as a measure on the half-line. -/
local notation "ν₁" => (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0)))

/-! ### The projection on the past -/

section Projection

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A square-integrable process on the unit interval has a progressive projection on the past, which
vanishes after time one. -/
private theorem exists_pastProjection {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ᵐ ω ∂P, Continuous (B · ω)) {U : ℝ≥0 → Ω → ℝ} (hU : MemLp (Function.uncurry U) 2 ((ν₁).prod P)) :
    ∃ V : ℝ≥0 → Ω → ℝ, IsStronglyProgressive (Filtration.induced B hBm) V ∧
      MemLp (Function.uncurry V) 2 (lebesgueNNReal.prod P) ∧ (∀ t, 1 < t → V t = 0) ∧
      ∀ᵐ t ∂ν₁, V t =ᵐ[P] P[U t | Filtration.induced B hBm t] := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let ρ : Measure Unit := Measure.dirac ()
  have h0 : MeasurePreserving (Prod.mk ()) ν₁ (ρ.prod ν₁) := ⟨measurable_prodMk_left, (Measure.dirac_prod ()).symm⟩
  have h1 : MeasurePreserving (fun p : (Unit × ℝ≥0) × Ω ↦ (p.1.2, p.2)) ((ρ.prod ν₁).prod P) ((ν₁).prod P) :=
    (measurePreserving_snd (μ := ρ) (ν := ν₁)).prod (MeasurePreserving.id P)
  have h2 : MeasurePreserving (fun p : ℝ≥0 × Ω ↦ (((), p.1), p.2)) ((ν₁).prod P) ((ρ.prod ν₁).prod P) :=
    h0.prod (MeasurePreserving.id P)
  obtain ⟨V, hVp, hVm, hVe⟩ := PastProjection.project hBm hBc (X := fun _ : Unit ↦ U) (ρ := ρ) (ν := ν₁)
    (hU.comp_measurePreserving h1)
  have hV := Kallenberg.Internal.StochasticCalculus.IsParamProgressive.isStronglyProgressive hVp ()
  have hV2 : MemLp (Function.uncurry (V ())) 2 ((ν₁).prod P) := hVm.comp_measurePreserving h2
  refine ⟨fun t ω ↦ if t ≤ 1 then V () t ω else 0, fun t ↦ ?_, ?_, ?_, ?_⟩
  · refine StronglyMeasurable.ite ?_ (hV t) stronglyMeasurable_const
    exact (measurable_subtype_coe.comp measurable_fst) measurableSet_Iic
  · have he : Function.uncurry (fun (t : ℝ≥0) (ω : Ω) ↦ if t ≤ 1 then V () t ω else 0) =
        (Set.Iic (1 : ℝ≥0) ×ˢ Set.univ).indicator (Function.uncurry (V ())) := by
      funext p
      simp [Function.uncurry, Set.indicator_apply]
    rw [he, memLp_indicator_iff_restrict (measurableSet_Iic.prod MeasurableSet.univ).nullMeasurableSet,
      ← Measure.restrict_prod_eq_prod_univ]
    exact hV2
  · intro t ht
    funext ω
    simp [not_le.2 ht]
  · filter_upwards [h0.quasiMeasurePreserving.ae hVe, ae_restrict_mem measurableSet_Iic] with t ht ht1
    have ht1' : t ≤ 1 := ht1
    simpa [ht1'] using ht

/-- An integral of a function that vanishes after time one only sees the unit interval. -/
private theorem integral_prod_eq_unit {μ : Measure ℝ≥0} [SFinite μ] (hμ : μ.restrict (Set.Iic 1) = ν₁)
    {g : ℝ≥0 × Ω → ℝ} (hg : ∀ p : ℝ≥0 × Ω, 1 < p.1 → g p = 0) : ∫ p, g p ∂(μ.prod P) = ∫ p, g p ∂((ν₁).prod P) := by
  rw [← hμ, Measure.restrict_prod_eq_prod_univ]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ hg p ?_).symm
  simpa using hp

/-- Duality: the pairing of a differentiable variable with the divergence of a progressive process
that vanishes after time one is the pairing of the process with the projection on the past of the
derivative. -/
private theorem integral_mul_divergence {μ : Measure ℝ≥0} [SigmaFinite μ] (hμ : μ.restrict (Set.Iic 1) = ν₁)
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {F : Filtration ℝ≥0 m} {f : Ω → ℝ} {U V W : ℝ≥0 → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} {γ : Ω → ℝ}
    (hf : HasMalliavinDerivativeProcess ζ P f U) (hV : MemLp (Function.uncurry V) 2 (lebesgueNNReal.prod P))
    (hVU : ∀ᵐ t ∂ν₁, V t =ᵐ[P] P[U t | F t]) (hW : IsStronglyProgressive F W)
    (hW2 : MemLp (Function.uncurry W) 2 (lebesgueNNReal.prod P)) (hW0 : ∀ t, 1 < t → W t = 0)
    (hWY : IsLpProcessVersion ζ P W Y) (hγ : HasDivergence ζ P Y γ) :
    ∫ ω, f ω * γ ω ∂P = ∫ p, V p.1 p.2 * W p.1 p.2 ∂((ν₁).prod P) := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  obtain ⟨D, hD, hUD⟩ := hf
  have hle : (ν₁).prod P ≤ lebesgueNNReal.prod P := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_le_self
  have hleμ : (ν₁).prod P ≤ μ.prod P := by
    rw [← hμ, Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_le_self
  have hU1 : MemLp (Function.uncurry U) 2 ((ν₁).prod P) := hUD.1.mono_measure hleμ
  have hW1 : MemLp (Function.uncurry W) 2 ((ν₁).prod P) := hW2.mono_measure hle
  have hV1 : MemLp (Function.uncurry V) 2 ((ν₁).prod P) := hV.mono_measure hle
  have hi : Integrable (fun p : ℝ≥0 × Ω ↦ U p.1 p.2 * W p.1 p.2) (μ.prod P) := hUD.1.integrable_mul hWY.1
  have hi1 : Integrable (fun p : ℝ≥0 × Ω ↦ U p.1 p.2 * W p.1 p.2) ((ν₁).prod P) := hU1.integrable_mul hW1
  have hi2 : Integrable (fun p : ℝ≥0 × Ω ↦ V p.1 p.2 * W p.1 p.2) ((ν₁).prod P) := hV1.integrable_mul hW1
  calc ∫ ω, f ω * γ ω ∂P = ∫ ω, inner ℝ (D ω) (Y ω) ∂P := (hγ.2.2 f D hD).symm
    _ = ∫ ω, ∫ t, U t ω * W t ω ∂μ ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [ProcessRealization.section hUD, ProcessRealization.section hWY] with ω h1 h2
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h1, h2] with t h3 h4
        rw [h3, h4, Real.inner_apply]
    _ = ∫ p, U p.1 p.2 * W p.1 p.2 ∂(μ.prod P) := (integral_prod_symm _ hi).symm
    _ = ∫ p, U p.1 p.2 * W p.1 p.2 ∂((ν₁).prod P) := integral_prod_eq_unit hμ fun p hp ↦ by simp [hW0 p.1 hp]
    _ = ∫ t, ∫ ω, U t ω * W t ω ∂P ∂ν₁ := integral_prod _ hi1
    _ = ∫ t, ∫ ω, V t ω * W t ω ∂P ∂ν₁ := by
        refine integral_congr_ae ?_
        filter_upwards [hVU, section_memLp_ae hU1, section_memLp_ae hW1] with t h1 h2 h3
        have h2' : MemLp (U t) 2 P := by simpa [Function.uncurry] using h2
        have h3' : MemLp (W t) 2 P := by simpa [Function.uncurry] using h3
        have hWt : AEStronglyMeasurable[F t] (W t) P := (hW.stronglyAdapted t).aestronglyMeasurable
        have h4 := condExp_mul_of_aestronglyMeasurable_right hWt (h2'.integrable_mul h3') (h2'.integrable one_le_two)
        calc ∫ ω, U t ω * W t ω ∂P = ∫ ω, (P[U t * W t | F t]) ω ∂P := (integral_condExp (F.le t)).symm
          _ = ∫ ω, V t ω * W t ω ∂P := by
              refine integral_congr_ae ?_
              filter_upwards [h1, h4] with ω h5 h6
              rw [h6, Pi.mul_apply, h5]
    _ = ∫ p, V p.1 p.2 * W p.1 p.2 ∂((ν₁).prod P) := (integral_prod _ hi2).symm

/-- A divergence is centered. -/
private theorem integral_divergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}
    (hζ : IsIsonormal ζ P) {Y : Ω → H} {γ : Ω → ℝ} (hγ : HasDivergence ζ P Y γ) : ∫ ω, γ ω ∂P = 0 := by
  have h1 : IsSmoothCylinderDerivative ζ (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : H)) :=
    ⟨0, fun i ↦ i.elim0, fun _ ↦ 1, contDiff_const, ⟨0, fun i ↦ i.elim0⟩, rfl, by simp⟩
  have h2 := hγ.2.2 _ _ (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ ENNReal.ofNat_ne_top h1)
  simpa using h2.symm

omit [IsProbabilityMeasure P] in
/-- The square of the `L²` seminorm is the integral of the square. -/
private theorem toReal_eLpNorm_two_sq {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, Real.inner_apply, sq]

end Projection

/-! ### Saturation of the isometry bound -/

section Saturation

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ≥0} [SigmaFinite μ]
  {ζ : Lp ℝ 2 μ → Ω → ℝ} {F : Filtration ℝ≥0 m}

/-- The process `V` is the projection on the past of the derivative `U` of `f`, and `γ` is its
divergence, with the isometry bound. -/
private structure IsProjectedPair (ζ : Lp ℝ 2 μ → Ω → ℝ) (P : Measure Ω) (F : Filtration ℝ≥0 m) (f : Ω → ℝ)
    (U V : ℝ≥0 → Ω → ℝ) (Y : Ω → Lp ℝ 2 μ) (γ : Ω → ℝ) : Prop where
  deriv : HasMalliavinDerivativeProcess ζ P f U
  prog : IsStronglyProgressive F V
  memLp : MemLp (Function.uncurry V) 2 (lebesgueNNReal.prod P)
  zero : ∀ t, 1 < t → V t = 0
  proj : ∀ᵐ t ∂ν₁, V t =ᵐ[P] P[U t | F t]
  version : IsLpProcessVersion ζ P V Y
  div : HasDivergence ζ P Y γ
  norm_le : eLpNorm γ 2 P ≤ eLpNorm (Function.uncurry V) 2 (lebesgueNNReal.prod P)

omit [IsProbabilityMeasure P] [SigmaFinite μ] in
private theorem IsProjectedPair.memLp_left {f γ : Ω → ℝ} {U V : ℝ≥0 → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    (h : IsProjectedPair ζ P F f U V Y γ) : MemLp f 2 P := by
  obtain ⟨D, hD, -⟩ := h.deriv
  exact hD.1.1

/-- The pairing of two projected pairs. -/
private theorem IsProjectedPair.integral_mul (hμ : μ.restrict (Set.Iic 1) = ν₁) {f f' γ γ' : Ω → ℝ}
    {U V U' V' : ℝ≥0 → Ω → ℝ} {Y Y' : Ω → Lp ℝ 2 μ} (h : IsProjectedPair ζ P F f U V Y γ)
    (h' : IsProjectedPair ζ P F f' U' V' Y' γ') :
    ∫ ω, f ω * γ' ω ∂P = ∫ p, V p.1 p.2 * V' p.1 p.2 ∂((ν₁).prod P) :=
  integral_mul_divergence hμ h.deriv h.memLp h.proj h'.prog h'.memLp h'.zero h'.version h'.div

/-- The squared distance from the centered variable to the divergence is at most the variance minus
the energy of the projection. -/
private theorem IsProjectedPair.integral_sq_le (hμ : μ.restrict (Set.Iic 1) = ν₁) (hζ : IsIsonormal ζ P) {f γ : Ω → ℝ}
    {U V : ℝ≥0 → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} (h : IsProjectedPair ζ P F f U V Y γ) :
    ∫ ω, (f ω - (∫ z, f z ∂P) - γ ω) ^ 2 ∂P ≤
      (∫ ω, f ω ^ 2 ∂P) - (∫ z, f z ∂P) ^ 2 - ∫ p, V p.1 p.2 ^ 2 ∂((ν₁).prod P) := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hf2 : MemLp f 2 P := h.memLp_left
  have hγ2 : MemLp γ 2 P := h.div.2.1.1
  have h1 : ∫ ω, f ω * γ ω ∂P = ∫ p, V p.1 p.2 ^ 2 ∂((ν₁).prod P) := by
    rw [h.integral_mul hμ h]
    exact integral_congr_ae (.of_forall fun p ↦ (sq _).symm)
  have h2 : ∫ ω, γ ω ^ 2 ∂P ≤ ∫ p, V p.1 p.2 ^ 2 ∂((ν₁).prod P) := by
    have h3 : ∫ p, V p.1 p.2 ^ 2 ∂(lebesgueNNReal.prod P) = ∫ p, V p.1 p.2 ^ 2 ∂((ν₁).prod P) :=
      integral_prod_eq_unit (μ := lebesgueNNReal) rfl fun p hp ↦ by simp [h.zero p.1 hp]
    have h4 : (eLpNorm (Function.uncurry V) 2 (lebesgueNNReal.prod P)).toReal ^ 2 =
        ∫ p, V p.1 p.2 ^ 2 ∂(lebesgueNNReal.prod P) := toReal_eLpNorm_two_sq h.memLp
    rw [← h3, ← h4, ← toReal_eLpNorm_two_sq hγ2]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono h.memLp.eLpNorm_ne_top h.norm_le) 2
  have h0 : ∫ ω, γ ω ∂P = 0 := integral_divergence hζ h.div
  have hfi : Integrable f P := hf2.integrable one_le_two
  have hγi : Integrable γ P := hγ2.integrable one_le_two
  have hfγ : Integrable (fun ω ↦ f ω * γ ω) P := hf2.integrable_mul hγ2
  generalize hc : ∫ z, f z ∂P = c at *
  have he : ∫ ω, (f ω - c - γ ω) ^ 2 ∂P =
      ∫ ω, ((f ω ^ 2 + γ ω ^ 2) + (c ^ 2 - 2 * c * f ω)) + (2 * c * γ ω - 2 * (f ω * γ ω)) ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by ring)
  have hi1 : Integrable (fun ω ↦ f ω ^ 2 + γ ω ^ 2) P := hf2.integrable_sq.add hγ2.integrable_sq
  have hi2 : Integrable (fun ω ↦ c ^ 2 - 2 * c * f ω) P := (integrable_const _).sub (hfi.const_mul _)
  have hi3 : Integrable (fun ω ↦ 2 * c * γ ω - 2 * (f ω * γ ω)) P := (hγi.const_mul _).sub (hfγ.const_mul _)
  have hi12 : Integrable (fun ω ↦ (f ω ^ 2 + γ ω ^ 2) + (c ^ 2 - 2 * c * f ω)) P := hi1.add hi2
  rw [he, integral_add hi12 hi3, integral_add hi1 hi2, integral_add hf2.integrable_sq hγ2.integrable_sq,
    integral_sub (integrable_const _) (hfi.const_mul _), integral_sub (hγi.const_mul _) (hfγ.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hc, h0, h1]
  simp only [integral_const, probReal_univ, one_smul]
  nlinarith [h2]

/-- The derivative process of a function of a Gaussian coordinate. -/
private theorem hasMalliavinDerivativeProcess_comp (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) (h : Lp ℝ 2 μ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {C : ℝ} (hC : ∀ x, |deriv g x| ≤ C) :
    HasMalliavinDerivativeProcess ζ P (fun ω ↦ g (ζ h ω)) (fun t ω ↦ h t * deriv g (ζ h ω)) := by
  have hcont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  refine ⟨fun ω ↦ deriv g (ζ h ω) • h, ?_, CoordinateGraph.rank h ⟨?_, ?_⟩⟩
  · exact ClosedChain.unary hζ hζm one_le_two ENNReal.ofNat_ne_top hg ⟨C, hC⟩
      (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ ENNReal.ofNat_ne_top
        (isSmoothCylinderDerivative_coordinate ζ h))
  · exact MemLp.of_bound (hcont.measurable.comp (hζm h)).aestronglyMeasurable C (.of_forall fun ω ↦ hC _)
  · have h1 : Measurable[processMeasurableSpace ζ] (ζ h) :=
      Measurable.of_comap_le (le_iSup (fun k ↦ MeasurableSpace.comap (ζ k) inferInstance) h)
    exact (hcont.measurable.comp h1).stronglyMeasurable.aestronglyMeasurable

omit [IsProbabilityMeasure P] [SigmaFinite μ] in
private theorem measure_zero_eq_zero (hμ : μ.restrict (Set.Iic 1) = ν₁) : μ {0} = 0 := by
  have h : ∀ ρ : Measure ℝ≥0, ρ.restrict (Set.Iic 1) {0} = ρ {0} := fun ρ ↦ by
    rw [Measure.restrict_apply (measurableSet_singleton 0), Set.inter_eq_left.2]
    simp
  rw [← h μ, hμ, h, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]

/-- The energy of the projection of a derivative process `h ⊗ s k`, for a sign `s`. -/
private theorem energy_rank {B : ℝ≥0 → Ω → ℝ} (hμ : μ.restrict (Set.Iic 1) = ν₁) (hBm : ∀ t, Measurable (B t))
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    (hBζ : ∀ t, ∃ ht : μ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    (h : Lp ℝ 2 μ) {k : Ω → ℝ} (hk : Integrable k P) {s : ℝ} (hs : s ^ 2 = 1) {V : ℝ≥0 → Ω → ℝ}
    (hV : MemLp (Function.uncurry V) 2 (lebesgueNNReal.prod P))
    (hVU : ∀ᵐ t ∂ν₁, V t =ᵐ[P] P[fun ω ↦ h t * (s * k ω) | Filtration.induced B hBm t]) :
    Integrable (fun t ↦ h t ^ 2 * ∫ ω, (P[k | supportedGaussianMeasurableSpace μ ζ (Set.Iic t)] ω) ^ 2 ∂P) ν₁ ∧
      ∫ p, V p.1 p.2 ^ 2 ∂((ν₁).prod P) =
        ∫ t, h t ^ 2 * ∫ ω, (P[k | supportedGaussianMeasurableSpace μ ζ (Set.Iic t)] ω) ^ 2 ∂P ∂ν₁ := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hle : (ν₁).prod P ≤ lebesgueNNReal.prod P := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_le_self
  have hi : Integrable (fun p : ℝ≥0 × Ω ↦ V p.1 p.2 ^ 2) ((ν₁).prod P) := (hV.mono_measure hle).integrable_sq
  have he : (fun t ↦ ∫ ω, V t ω ^ 2 ∂P) =ᵐ[ν₁]
      fun t ↦ h t ^ 2 * ∫ ω, (P[k | supportedGaussianMeasurableSpace μ ζ (Set.Iic t)] ω) ^ 2 ∂P := by
    filter_upwards [hVU] with t ht
    have h1 := (BrownianKernels.past (measure_zero_eq_zero hμ) hBm hζ hζm hBζ t k).2 hk
    have h2 : P[fun ω ↦ h t * (s * k ω) | Filtration.induced B hBm t] =ᵐ[P]
        (h t * s) • P[k | Filtration.induced B hBm t] := by
      have h3 : (fun ω ↦ h t * (s * k ω)) = (h t * s) • k := by
        funext ω
        simp [mul_assoc]
      rw [h3]
      exact condExp_smul _ _ _
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ht, h1, h2] with ω h4 h5 h6
    rw [h4, h6, Pi.smul_apply, h5, smul_eq_mul, mul_pow, mul_pow, hs, mul_one]
  exact ⟨hi.integral_prod_left.congr he, (integral_prod _ hi).trans (integral_congr_ae he)⟩

/-- For the cosine and the sine of a Gaussian coordinate supported in the unit interval, the
divergence of the projection of the derivative is the centered variable. -/
private theorem exists_saturated {B : ℝ≥0 → Ω → ℝ} (hμ : μ.restrict (Set.Iic 1) = ν₁) (hBm : ∀ t, Measurable (B t))
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    (hBζ : ∀ t, ∃ ht : μ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    (hex : ∀ (f : Ω → ℝ) (U : ℝ≥0 → Ω → ℝ), HasMalliavinDerivativeProcess ζ P f U →
      ∃ V Y γ, IsProjectedPair ζ P (Filtration.induced B hBm) f U V Y γ)
    (h : Lp ℝ 2 μ) (hs : h =ᵐ[μ.restrict (Set.Iic 1)ᶜ] 0) :
    (∃ U V Y γ, IsProjectedPair ζ P (Filtration.induced B hBm) (fun ω ↦ Real.cos (ζ h ω)) U V Y γ ∧
      ∀ᵐ ω ∂P, Real.cos (ζ h ω) - (∫ z, Real.cos (ζ h z) ∂P) = γ ω) ∧
    ∃ U V Y γ, IsProjectedPair ζ P (Filtration.induced B hBm) (fun ω ↦ Real.sin (ζ h ω)) U V Y γ ∧
      ∀ᵐ ω ∂P, Real.sin (ζ h ω) - (∫ z, Real.sin (ζ h z) ∂P) = γ ω := by
  have hdc : HasMalliavinDerivativeProcess ζ P (fun ω ↦ Real.cos (ζ h ω))
      (fun t ω ↦ h t * (-1 * Real.sin (ζ h ω))) := by
    have h1 := hasMalliavinDerivativeProcess_comp hζ hζm h (g := Real.cos) Real.contDiff_cos (C := 1) fun x ↦ by
      simpa using Real.abs_sin_le_one x
    simpa using h1
  have hds : HasMalliavinDerivativeProcess ζ P (fun ω ↦ Real.sin (ζ h ω))
      (fun t ω ↦ h t * (1 * Real.cos (ζ h ω))) := by
    have h1 := hasMalliavinDerivativeProcess_comp hζ hζm h (g := Real.sin) Real.contDiff_sin (C := 1) fun x ↦ by
      simpa using Real.abs_cos_le_one x
    simpa using h1
  obtain ⟨V, Y, γ, hc⟩ := hex _ _ hdc
  obtain ⟨V', Y', γ', hs'⟩ := hex _ _ hds
  have hc2 : MemLp (fun ω ↦ Real.cos (ζ h ω)) 2 P := hc.memLp_left
  have hs2 : MemLp (fun ω ↦ Real.sin (ζ h ω)) 2 P := hs'.memLp_left
  obtain ⟨i1, e1⟩ := energy_rank hμ hBm hζ hζm hBζ h (hs2.integrable one_le_two) (s := -1) (by norm_num) hc.memLp hc.proj
  obtain ⟨i2, e2⟩ := energy_rank hμ hBm hζ hζm hBζ h (hc2.integrable one_le_two) (s := 1) (by norm_num) hs'.memLp hs'.proj
  have hE := HarmonicEnergy.energy hμ hζ hζm h hs
  simp only [mul_add] at hE
  rw [integral_add i2 i1, ← e1, ← e2] at hE
  have hsum : (∫ ω, Real.cos (ζ h ω) ^ 2 ∂P) + ∫ ω, Real.sin (ζ h ω) ^ 2 ∂P = 1 := by
    rw [← integral_add hc2.integrable_sq hs2.integrable_sq]
    simp
  have l1 := hc.integral_sq_le hμ hζ
  have l2 := hs'.integral_sq_le hμ hζ
  have n1 : 0 ≤ ∫ ω, (Real.cos (ζ h ω) - (∫ z, Real.cos (ζ h z) ∂P) - γ ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have n2 : 0 ≤ ∫ ω, (Real.sin (ζ h ω) - (∫ z, Real.sin (ζ h z) ∂P) - γ' ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have aux {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) (c : ℝ) (h0 : ∫ ω, (f ω - c - g ω) ^ 2 ∂P = 0) :
      ∀ᵐ ω ∂P, f ω - c = g ω := by
    have hi : Integrable (fun ω ↦ (f ω - c - g ω) ^ 2) P := ((hf.sub (memLp_const c)).sub hg).integrable_sq
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hi).1 h0] with ω hω
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)
  exact ⟨⟨_, V, Y, γ, hc, aux hc2 hc.div.2.1.1 _ (by linarith)⟩, _, V', Y', γ', hs',
    aux hs2 hs'.div.2.1.1 _ (by linarith)⟩

/-- The residual of a projected pair is orthogonal to every variable for which the bound is
saturated. -/
private theorem integral_residual_mul (hμ : μ.restrict (Set.Iic 1) = ν₁) {ξ γ f γ' : Ω → ℝ} {U V U' V' : ℝ≥0 → Ω → ℝ}
    {Y Y' : Ω → Lp ℝ 2 μ} (h : IsProjectedPair ζ P F ξ U V Y γ) (h' : IsProjectedPair ζ P F f U' V' Y' γ')
    (he : ∀ᵐ ω ∂P, f ω - (∫ z, f z ∂P) = γ' ω) : ∫ ω, (ξ ω - (∫ z, ξ z ∂P) - γ ω) * f ω ∂P = 0 := by
  have hξ2 := h.memLp_left
  have hf2 := h'.memLp_left
  have hγ2 : MemLp γ 2 P := h.div.2.1.1
  have hi1 : Integrable (fun ω ↦ ξ ω * f ω) P := hξ2.integrable_mul hf2
  have hi2 : Integrable (fun ω ↦ f ω * γ ω) P := hf2.integrable_mul hγ2
  have hfi : Integrable f P := hf2.integrable one_le_two
  have hξi : Integrable ξ P := hξ2.integrable one_le_two
  have h1 : ∫ ω, ξ ω * γ' ω ∂P = ∫ ω, f ω * γ ω ∂P := by
    rw [h.integral_mul hμ h', h'.integral_mul hμ h]
    exact integral_congr_ae (.of_forall fun p ↦ mul_comm _ _)
  have h2 : ∫ ω, ξ ω * γ' ω ∂P = (∫ ω, ξ ω * f ω ∂P) - (∫ z, f z ∂P) * ∫ z, ξ z ∂P := by
    rw [← integral_const_mul, ← integral_sub hi1 (hξi.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [he] with ω hω
    rw [← hω]
    ring
  have h3 : ∫ ω, (ξ ω - (∫ z, ξ z ∂P) - γ ω) * f ω ∂P =
      ∫ ω, (ξ ω * f ω - (∫ z, ξ z ∂P) * f ω) - f ω * γ ω ∂P := integral_congr_ae (.of_forall fun ω ↦ by ring)
  have hi3 : Integrable (fun ω ↦ ξ ω * f ω - (∫ z, ξ z ∂P) * f ω) P := hi1.sub (hfi.const_mul _)
  rw [h3, integral_sub hi3 hi2, integral_sub hi1 (hfi.const_mul _), integral_const_mul]
  linarith

end Saturation

/-! ### Identification of the integral -/

section Identification

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- An isonormal process is almost surely linear on finite combinations. -/
private theorem ae_isonormal_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}
    (hζ : IsIsonormal ζ P) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (h : ι → H) :
    ∀ᵐ ω ∂P, ζ (∑ i ∈ s, c i • h i) ω = ∑ i ∈ s, c i * ζ (h i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hζ 0 0 0 0).1
  | insert a s ha ih =>
    have h1 := (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hζ (c a) 1 (h a) (∑ i ∈ s, c i • h i)).1
    filter_upwards [h1, ih] with ω h2 h3
    rw [one_smul] at h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h2, h3, one_mul]

/-- Finite combinations of `L²` functions that vanish off a set vanish off this set. -/
private theorem supported_sum {T : Type*} [MeasurableSpace T] {μ : Measure T} {A : Set T} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (h : ι → Lp ℝ 2 μ) (hh : ∀ i, h i =ᵐ[μ.restrict A] 0) :
    (∑ i ∈ s, c i • h i : Lp ℝ 2 μ) =ᵐ[μ.restrict A] 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 μ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [ih, hh a, ae_restrict_of_ae (Lp.coeFn_add (c a • h a) (∑ i ∈ s, c i • h i)),
      ae_restrict_of_ae (Lp.coeFn_smul (c a) (h a))] with t h1 h2 h3 h4
    rw [h3, Pi.add_apply, h4, Pi.smul_apply, h1, h2]
    simp

/-- A square-integrable variable of the σ-field of the coordinates supported in `A` is zero if it is
orthogonal to the cosine and the sine of every such coordinate. -/
private theorem ae_eq_zero_of_integral_cos_sin {μ : Measure ℝ≥0} {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {A : Set ℝ≥0} {η : Ω → ℝ} (hη : MemLp η 2 P)
    (hηm : AEStronglyMeasurable[supportedGaussianMeasurableSpace μ ζ A] η P)
    (ht : ∀ h : Lp ℝ 2 μ, h =ᵐ[μ.restrict Aᶜ] 0 →
      ∫ ω, η ω * Real.cos (ζ h ω) ∂P = 0 ∧ ∫ ω, η ω * Real.sin (ζ h ω) ∂P = 0) : η =ᵐ[P] 0 := by
  let X : {k : Lp ℝ 2 μ // k =ᵐ[μ.restrict Aᶜ] 0} → Ω → ℝ := fun k ↦ ζ k.1
  have hX : supportedGaussianMeasurableSpace μ ζ A = processMeasurableSpace X :=
    iSup_subtype' (f := fun (k : Lp ℝ 2 μ) (_ : k =ᵐ[μ.restrict Aᶜ] 0) ↦ MeasurableSpace.comap (ζ k) inferInstance)
  rw [hX] at hηm
  let Y : IsonormalL2 X P := ⟨hη.toLp, mem_lpMeas_iff_aestronglyMeasurable.2 (hηm.congr hη.coeFn_toLp.symm)⟩
  have hY : (Y : Lp ℝ 2 P) = 0 := by
    refine Kallenberg.Internal.WienerChaos.FourierTotal.zero (X := X) (fun k ↦ hζm k.1) Y fun I c ↦ ?_
    let h : Lp ℝ 2 μ := ∑ i : I, c i • i.1.1
    obtain ⟨h1, h2⟩ := ht h (supported_sum Finset.univ c (fun i : I ↦ i.1.1) fun i ↦ i.1.2)
    have hc : Integrable (fun ω ↦ η ω * Real.cos (ζ h ω)) P :=
      (hη.integrable one_le_two).mul_bdd (c := 1) (hζm h).cos.aestronglyMeasurable
        (.of_forall fun ω ↦ Real.abs_cos_le_one _)
    have hs : Integrable (fun ω ↦ η ω * Real.sin (ζ h ω)) P :=
      (hη.integrable one_le_two).mul_bdd (c := 1) (hζm h).sin.aestronglyMeasurable
        (.of_forall fun ω ↦ Real.abs_sin_le_one _)
    calc ∫ ω, (((Y : Lp ℝ 2 P) ω : ℝ) : ℂ) * Complex.exp (Complex.I * (↑(∑ i : I, c i * X i.val ω) : ℂ)) ∂P
        = ∫ ω, ((η ω * Real.cos (ζ h ω) : ℝ) : ℂ) + ((η ω * Real.sin (ζ h ω) : ℝ) : ℂ) * Complex.I ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hη.coeFn_toLp, ae_isonormal_sum hζ Finset.univ c (fun i : I ↦ i.1.1)] with ω h3 h4
          have h5 : (∑ i : I, c i * X i.val ω) = ζ h ω := h4.symm
          have h6 : ((Y : Lp ℝ 2 P) ω : ℝ) = η ω := h3
          rw [h5, h6, mul_comm Complex.I, Complex.exp_mul_I]
          push_cast
          ring
      _ = 0 := by
          rw [integral_add hc.ofReal (hs.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal,
            integral_complex_ofReal, h1, h2]
          simp
  have h0 : hη.toLp = 0 := hY
  exact (Lp.eq_zero_iff_ae_eq_zero.1 h0 |> hη.coeFn_toLp.symm.trans)

/-- Clark--Ocone representation for the filtration `F` that `B` generates, without completion, and
for any relation `R'` between processes and variables: suppose that every progressive process of
`L²(λ ⊗ P)` that vanishes after time one is in relation with a divergence which is measurable for
`F 1` and satisfies the isometry bound. Then every differentiable variable of `F 1` is the sum of
its mean and of a variable in relation with the projection on the past of its derivative. The
measure `μ` of the isonormal process is Lebesgue measure up to time one. -/
theorem ClarkOcone.identify {μ : Measure ℝ≥0} [SigmaFinite μ] (hμ : μ.restrict (Set.Iic 1) = ν₁) {B : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ᵐ ω ∂P, Continuous (B · ω)) {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h))
    (hBζ : ∀ t, ∃ ht : μ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    {R' : (ℝ≥0 → Ω → ℝ) → (Ω → ℝ) → Prop}
    (hR : ∀ V : ℝ≥0 → Ω → ℝ, IsStronglyProgressive (Filtration.induced B hBm) V →
      MemLp (Function.uncurry V) 2 (lebesgueNNReal.prod P) → (∀ t, 1 < t → V t = 0) →
      ∃ (Y : Ω → Lp ℝ 2 μ) (γ : Ω → ℝ), IsLpProcessVersion ζ P V Y ∧ HasDivergence ζ P Y γ ∧ R' V γ ∧
        AEStronglyMeasurable[Filtration.induced B hBm 1] γ P ∧
        eLpNorm γ 2 P ≤ eLpNorm (Function.uncurry V) 2 (lebesgueNNReal.prod P))
    {ξ : Ω → ℝ} {U : ℝ≥0 → Ω → ℝ} (hξ1 : AEStronglyMeasurable[Filtration.induced B hBm 1] ξ P)
    (hξ : HasMalliavinDerivativeProcess ζ P ξ U) :
    ∃ (V : ℝ≥0 → Ω → ℝ) (γ : Ω → ℝ), IsStronglyProgressive (Filtration.induced B hBm) V ∧
      MemLp (Function.uncurry V) 2 (lebesgueNNReal.prod P) ∧ R' V γ ∧
      ξ =ᵐ[P] (fun ω ↦ (∫ z, ξ z ∂P) + γ ω) ∧
      (∀ᵐ t ∂ν₁, V t =ᵐ[P] P[U t | Filtration.induced B hBm t]) ∧ ∀ t, 1 < t → V t = 0 := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hex : ∀ (f : Ω → ℝ) (U : ℝ≥0 → Ω → ℝ), HasMalliavinDerivativeProcess ζ P f U →
      ∃ V Y γ, IsProjectedPair ζ P (Filtration.induced B hBm) f U V Y γ ∧ R' V γ ∧
        AEStronglyMeasurable[Filtration.induced B hBm 1] γ P := by
    intro f U hf
    have hU : MemLp (Function.uncurry U) 2 ((ν₁).prod P) := by
      obtain ⟨D, -, hD⟩ := hf
      refine hD.1.mono_measure ?_
      rw [← hμ, Measure.restrict_prod_eq_prod_univ]
      exact Measure.restrict_le_self
    obtain ⟨V, h1, h2, h3, h4⟩ := exists_pastProjection hBm hBc hU
    obtain ⟨Y, γ, h5, h6, h7, h8, h9⟩ := hR V h1 h2 h3
    exact ⟨V, Y, γ, ⟨hf, h1, h2, h3, h4, h5, h6, h9⟩, h7, h8⟩
  obtain ⟨V, Y, γ, h, hRγ, hγ1⟩ := hex ξ U hξ
  refine ⟨V, γ, h.prog, h.memLp, hRγ, ?_, h.proj, h.zero⟩
  have hη : MemLp (fun ω ↦ ξ ω - (∫ z, ξ z ∂P) - γ ω) 2 P := (h.memLp_left.sub (memLp_const _)).sub h.div.2.1.1
  have hηF : AEStronglyMeasurable[Filtration.induced B hBm 1] (fun ω ↦ ξ ω - (∫ z, ξ z ∂P) - γ ω) P :=
    (hξ1.sub aestronglyMeasurable_const).sub hγ1
  have hηm := ((BrownianKernels.past (measure_zero_eq_zero hμ) hBm hζ hζm hBζ 1 _).1).1 hηF
  have h0 := ae_eq_zero_of_integral_cos_sin hζ hζm hη hηm fun k hk ↦ by
    obtain ⟨⟨_, _, _, _, h1, h2⟩, _, _, _, _, h3, h4⟩ := exists_saturated hμ hBm hζ hζm hBζ
      (fun f U hf ↦ let ⟨V, Y, γ, h, _⟩ := hex f U hf; ⟨V, Y, γ, h⟩) k hk
    exact ⟨integral_residual_mul hμ h h1 h2, integral_residual_mul hμ h h3 h4⟩
  filter_upwards [h0] with ω hω
  have hω' : ξ ω - (∫ z, ξ z ∂P) - γ ω = 0 := hω
  linarith

/-- [kallenberg2021], Theorem 21.30 (i), Clark--Ocone representation on `[0,1]`: there is a
progressive process that is, for almost every deterministic time up to one, a version of the
conditional expectation of the derivative given the past, and that vanishes almost everywhere after
time one, whose stochastic integral at time one represents the centered variable. The variable is
measurable for the completed Brownian σ-field at time one. -/
theorem exists_isStochasticIntegral_condExp_of_hasMalliavinDerivativeProcess {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) (hB : IsBrownianReal B P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {ξ : Ω → ℝ} {U : ℝ≥0 → Ω → ℝ}
    (hξ1 : AEStronglyMeasurable[𝓕 1] ξ P) (hξ : HasMalliavinDerivativeProcess ζ P ξ U) :
    ∃ V J : ℝ≥0 → Ω → ℝ, IsStronglyProgressive 𝓕 V ∧
      MemLp (Function.uncurry V) 2 (lebesgueNNReal.prod P) ∧
      IsStochasticIntegral 𝓕 P B V J ∧
      ξ =ᵐ[P] (fun ω ↦ (∫ ω', ξ ω' ∂P) + J 1 ω) ∧
      (∀ᵐ t ∂(lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0))), V t =ᵐ[P] P[U t | 𝓕 t]) ∧
      ∀ᵐ p ∂((lebesgueNNReal.restrict (Set.Ioi (1 : ℝ≥0))).prod P), V p.1 p.2 = 0 := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hBm : ∀ t, Measurable (B t) := Kallenberg.Internal.BrownianCalculus.measurable_of_isCompleteInducedFiltration h𝓕
  have hle (t : ℝ≥0) : Filtration.induced B hBm t ≤ 𝓕 t := by
    rw [h𝓕.eq_sup t]
    exact le_sup_left
  have hcomp (t : ℝ≥0) : 𝓕 t ≤ P.completionWithin (Filtration.induced B hBm t) ((Filtration.induced B hBm).le t) := by
    rw [h𝓕.eq_sup t, Kallenberg.Internal.BrownianCalculus.completionWithin_eq_sup_generateFrom_null]
    exact le_rfl
  have hraw {f : Ω → ℝ} (hf : AEStronglyMeasurable[𝓕 1] f P) : AEStronglyMeasurable[Filtration.induced B hBm 1] f P := by
    obtain ⟨g, hg, hfg⟩ := hf
    obtain ⟨k, hk, hgk⟩ := (Measure.measurable_completionWithin_iff _ ((Filtration.induced B hBm).le 1) P g).1
      (hg.measurable.mono (hcomp 1) le_rfl)
    exact ⟨k, hk.stronglyMeasurable, hfg.trans hgk⟩
  have hprog {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyProgressive (Filtration.induced B hBm) V) : IsStronglyProgressive 𝓕 V :=
    fun t ↦ (hV t).mono (sup_le_sup_left (MeasurableSpace.comap_mono (hle t)) _)
  have hzero {V : ℝ≥0 → Ω → ℝ} (hV : ∀ t, 1 < t → V t = 0) :
      ∀ᵐ p ∂((lebesgueNNReal.restrict (Set.Ioi (1 : ℝ≥0))).prod P), V p.1 p.2 = 0 := by
    rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    rw [hV p.1 hp.1, Pi.zero_apply]
  obtain ⟨V, γ, hVp, hV2, ⟨J, rfl, hVJ⟩, hξV, hproj, hV0⟩ := ClarkOcone.identify (μ := lebesgueNNReal) rfl hBm hB.cont hζ hζm
    (fun t ↦ ⟨_, hBζ t⟩) (R' := fun V γ ↦ ∃ J : ℝ≥0 → Ω → ℝ, J 1 = γ ∧ IsStochasticIntegral 𝓕 P B V J)
    (fun V h1 h2 h3 ↦ by
      obtain ⟨Y, J, h4, h5, h6, h7⟩ := TerminalDuality.exists_hasDivergence_isStochasticIntegral_one hζ hζm hB hBζ h𝓕 h2
        (hprog h1) (hzero h3)
      exact ⟨Y, J 1, h4, h5, ⟨J, rfl, h6⟩,
        hraw (h6.isContinuousLocalMartingale.stronglyAdapted 1).aestronglyMeasurable, h7⟩)
    (hraw hξ1) hξ
  refine ⟨V, J, hprog hVp, hV2, hVJ, hξV, ?_, hzero hV0⟩
  filter_upwards [hproj] with t ht
  refine ht.trans ?_
  by_cases hU : Integrable (U t) P
  · exact (Internal.Exchangeability.condExp_ae_eq_of_le_completionWithin ((Filtration.induced B hBm).le t) (𝓕.le t) (hle t)
      (hcomp t) hU).symm
  · rw [condExp_of_not_integrable hU, condExp_of_not_integrable hU]

end Identification

end Kallenberg.Internal.MalliavinCalculus
