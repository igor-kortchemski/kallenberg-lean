/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Auxiliary results ([kallenberg2021], 17.14: the transition kernels of a Feller semigroup)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Compactification`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty BoundedContinuousFunction CompactlySupported

namespace Kallenberg.Internal.Feller

section KernelConstruction

variable {S : Type*} [TopologicalSpace S] [R1Space S]

/-- Evaluation of the cemetery extension of a positive contraction on a continuous function on
the one-point compactification. -/
private noncomputable def cemeteryLinearFunctional
    (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (x : S) : C_c(OnePoint S, ℝ) →ₗ[ℝ] ℝ where
  toFun g := g OnePoint.infty + U g.toContinuousMap.toZeroAtInfty x
  map_add' g h := by
    change g OnePoint.infty + h OnePoint.infty +
      U (g.toContinuousMap + h.toContinuousMap).toZeroAtInfty x = _
    rw [ContinuousMap.toZeroAtInfty_add, map_add]
    simp only [ZeroAtInftyContinuousMap.coe_add, Pi.add_apply]
    ring
  map_smul' c g := by
    change c * g OnePoint.infty + U (c • g.toContinuousMap).toZeroAtInfty x = _
    rw [ContinuousMap.toZeroAtInfty_smul, map_smul]
    simp only [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

/-- Positivity of the cemetery functional follows from positivity and contractivity: the
negative part of the vanishing-at-infinity component is bounded by the value at infinity. -/
private lemma cemeteryLinearFunctional_nonneg
    (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hU : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) (hUnorm : ‖U‖ ≤ 1)
    (x : S) (g : C_c(OnePoint S, ℝ)) (hg : 0 ≤ g) :
    0 ≤ cemeteryLinearFunctional U x g := by
  let f := g.toContinuousMap.toZeroAtInfty
  let n := zeroAtInftyPosPart (-f)
  have hc : 0 ≤ g OnePoint.infty := hg OnePoint.infty
  have hn_nonneg (y : S) : 0 ≤ n y := zeroAtInftyPosPart_nonneg _ y
  have hn_neg (y : S) : -f y ≤ n y := le_zeroAtInftyPosPart (-f) y
  have hn_le (y : S) : n y ≤ g OnePoint.infty := by
    refine max_le ?_ hc
    change -(g y - g OnePoint.infty) ≤ g OnePoint.infty
    have hgy : 0 ≤ g (y : OnePoint S) := hg _
    linarith
  have hn_norm : ‖n‖ ≤ g OnePoint.infty := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le hc).2 fun y ↦ ?_
    change |n y| ≤ g OnePoint.infty
    rw [abs_of_nonneg (hn_nonneg y)]
    exact hn_le y
  have hUn_le : U n x ≤ g OnePoint.infty := by
    calc
      U n x ≤ |U n x| := le_abs_self _
      _ = ‖U n x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖U n‖ := (U n).toBCF.norm_coe_le_norm x
      _ ≤ ‖U‖ * ‖n‖ := U.le_opNorm n
      _ ≤ 1 * g OnePoint.infty := mul_le_mul hUnorm hn_norm (norm_nonneg _) zero_le_one
      _ = g OnePoint.infty := one_mul _
  have hsum : 0 ≤ U (n + f) x := by
    apply hU
    intro y
    have := hn_neg y
    have := hn_nonneg y
    change 0 ≤ n y + f y
    linarith
  rw [map_add] at hsum
  simp only [ZeroAtInftyContinuousMap.coe_add, Pi.add_apply] at hsum
  change 0 ≤ g OnePoint.infty + U f x
  linarith

/-- The positive linear functional on compactly supported continuous functions used in the Riesz
representation of a positive contraction. -/
private noncomputable def cemeteryPositiveFunctional
    (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hU : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) (hUnorm : ‖U‖ ≤ 1)
    (x : S) : C_c(OnePoint S, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (cemeteryLinearFunctional U x)
    (cemeteryLinearFunctional_nonneg U hU hUnorm x)

@[local simp] private lemma cemeteryPositiveFunctional_apply
    (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hU : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) (hUnorm : ‖U‖ ≤ 1)
    (x : S) (g : C_c(OnePoint S, ℝ)) :
    cemeteryPositiveFunctional U hU hUnorm x g =
      g OnePoint.infty + U g.toContinuousMap.toZeroAtInfty x := rfl

section Riesz

variable [LocallyCompactSpace S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- The Riesz measure of the cemetery functional has mass one. -/
private lemma cemeteryRieszMeasure_univ
    (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hU : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) (hUnorm : ‖U‖ ≤ 1)
    (x : S) :
    RealRMK.rieszMeasure (cemeteryPositiveFunctional U hU hUnorm x) Set.univ = 1 := by
  let g : C_c(OnePoint S, ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv 1
  have hg0 : g.toContinuousMap.toZeroAtInfty = 0 := by
    ext y
    simp [g]
  apply le_antisymm
  · have h := RealRMK.rieszMeasure_le_of_eq_one
      (Λ := cemeteryPositiveFunctional U hU hUnorm x) (f := g)
      (fun y ↦ by simp [g]) isCompact_univ (fun y _ ↦ by simp [g])
    simpa [g, hg0] using h
  · have h := RealRMK.le_rieszMeasure_tsupport_subset
      (Λ := cemeteryPositiveFunctional U hU hUnorm x) (f := g)
      (fun y ↦ by simp [g]) (V := Set.univ) (Set.subset_univ _)
    simpa [g, hg0] using h

/-- The pointwise Riesz measures, extended to the cemetery point by the Dirac mass. -/
private noncomputable def cemeteryMeasure
    (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hU : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) (hUnorm : ‖U‖ ≤ 1) :
    OnePoint S → Measure (OnePoint S) :=
  OnePoint.rec (Measure.dirac OnePoint.infty)
    (fun x ↦ RealRMK.rieszMeasure (cemeteryPositiveFunctional U hU hUnorm x))

@[local simp] private lemma cemeteryMeasure_infty
    (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hU : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) (hUnorm : ‖U‖ ≤ 1) :
    cemeteryMeasure U hU hUnorm OnePoint.infty = Measure.dirac OnePoint.infty := rfl

@[local simp] private lemma cemeteryMeasure_coe
    (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hU : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) (hUnorm : ‖U‖ ≤ 1)
    (x : S) :
    cemeteryMeasure U hU hUnorm x =
      RealRMK.rieszMeasure (cemeteryPositiveFunctional U hU hUnorm x) := rfl

/-- Every measure in the cemetery family is a probability measure. -/
private noncomputable local instance cemeteryMeasure_isProbability
    (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hU : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) (hUnorm : ‖U‖ ≤ 1)
    (z : OnePoint S) : IsProbabilityMeasure (cemeteryMeasure U hU hUnorm z) := by
  induction z using OnePoint.rec with
  | infty => change IsProbabilityMeasure (Measure.dirac OnePoint.infty); infer_instance
  | coe x => exact ⟨cemeteryRieszMeasure_univ U hU hUnorm x⟩

/-- Integrals of continuous functions against the cemetery measures depend continuously on the
starting point. -/
private lemma continuous_integral_cemeteryMeasure
    (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hU : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) (hUnorm : ‖U‖ ≤ 1)
    (g : C(OnePoint S, ℝ)) :
    Continuous (fun z ↦ ∫ y, g y ∂cemeteryMeasure U hU hUnorm z) := by
  let G : C(OnePoint S, ℝ) := ContinuousMap.const _ (g OnePoint.infty) +
    (U g.toZeroAtInfty).toOnePoint
  have h : (fun z ↦ ∫ y, g y ∂cemeteryMeasure U hU hUnorm z) = G := by
    funext z
    induction z using OnePoint.rec with
    | infty => simp [G]
    | coe x =>
        have h := RealRMK.integral_rieszMeasure (cemeteryPositiveFunctional U hU hUnorm x)
          (CompactlySupportedContinuousMap.continuousMapEquiv g)
        have hg : (CompactlySupportedContinuousMap.continuousMapEquiv g).toContinuousMap = g := rfl
        simp only [cemeteryPositiveFunctional_apply] at h
        rw [hg] at h
        simpa [G, CompactlySupportedContinuousMap.continuousMapEquiv] using h
  rw [h]
  exact G.continuous

section Measurability

variable [SecondCountableTopology S]

/-- Coerce a bounded continuous nonnegative real function to a continuous real function. -/
private noncomputable def boundedContinuousNNRealToReal {X : Type*} [TopologicalSpace X]
    (g : X →ᵇ ℝ≥0) : C(X, ℝ) where
  toFun x := g x
  continuous_toFun := NNReal.continuous_coe.comp g.continuous

/-- The cemetery measures form a measurable family, proved on closed sets by approximation of
their indicators and extended with the closed-set π-system. -/
private lemma measurable_cemeteryMeasure
    (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hU : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) (hUnorm : ‖U‖ ≤ 1) :
    Measurable (cemeteryMeasure U hU hUnorm) := by
  let _ : PolishSpace (OnePoint S) := polishSpace_onePoint S
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
  intro F hF
  apply ENNReal.measurable_of_tendsto
    (f := fun n z ↦ ∫⁻ y, hF.apprSeq n y ∂cemeteryMeasure U hU hUnorm z)
  · intro n
    let g := boundedContinuousNNRealToReal (hF.apprSeq n)
    have heq : (fun z ↦ ∫⁻ y, hF.apprSeq n y ∂cemeteryMeasure U hU hUnorm z) =
        (fun z ↦ ENNReal.ofReal (∫ y, g y ∂cemeteryMeasure U hU hUnorm z)) := by
      funext z
      exact lintegral_coe_eq_integral _ (BoundedContinuousFunction.integrable _
        (BoundedContinuousFunction.mkOfCompact g))
    rw [heq]
    exact (continuous_integral_cemeteryMeasure U hU hUnorm g).measurable.ennreal_ofReal
  · rw [tendsto_pi_nhds]
    intro z
    exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (cemeteryMeasure U hU hUnorm z)

/-- The Markov kernel associated to a positive contraction by Riesz representation. -/
private noncomputable def cemeteryKernel
    (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hU : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) (hUnorm : ‖U‖ ≤ 1) :
    Kernel (OnePoint S) (OnePoint S) where
  toFun := cemeteryMeasure U hU hUnorm
  measurable' := measurable_cemeteryMeasure U hU hUnorm

/-- The Riesz kernel is a Markov kernel. -/
private noncomputable local instance cemeteryKernel_isMarkov
    (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hU : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) (hUnorm : ‖U‖ ≤ 1) :
    IsMarkovKernel (cemeteryKernel U hU hUnorm) where
  isProbabilityMeasure z := cemeteryMeasure_isProbability U hU hUnorm z

/-- A positive contraction on continuous functions vanishing at infinity has a unique representing
Markov kernel on the one-point compactification which is absorbing at infinity. -/
theorem existsUnique_kernel_of_positive_contraction
    (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hU : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) (hUnorm : ‖U‖ ≤ 1) :
    ∃! κ : Kernel (OnePoint S) (OnePoint S), IsMarkovKernel κ ∧
      κ OnePoint.infty = Measure.dirac OnePoint.infty ∧
      ∀ (f : C₀(S, ℝ)) (x : S), U f x = ∫ y, f.toOnePoint y ∂κ x := by
  let κ := cemeteryKernel U hU hUnorm
  have hκ_apply (f : C₀(S, ℝ)) (x : S) : U f x = ∫ y, f.toOnePoint y ∂κ x := by
    have hf0 : f.toOnePoint.toZeroAtInfty = f := by
      ext y
      simp
    have h := RealRMK.integral_rieszMeasure (cemeteryPositiveFunctional U hU hUnorm x)
      (CompactlySupportedContinuousMap.continuousMapEquiv f.toOnePoint)
    have heq : (CompactlySupportedContinuousMap.continuousMapEquiv
        f.toOnePoint).toContinuousMap = f.toOnePoint := rfl
    simp only [cemeteryPositiveFunctional_apply] at h
    rw [heq, hf0] at h
    change U f x = ∫ y, f.toOnePoint y ∂cemeteryMeasure U hU hUnorm (x : OnePoint S)
    rw [cemeteryMeasure_coe]
    simpa [CompactlySupportedContinuousMap.continuousMapEquiv] using h.symm
  refine ⟨κ, ⟨inferInstance, rfl, hκ_apply⟩, ?_⟩
  intro η hη
  ext z : 1
  induction z using OnePoint.rec with
  | infty => rw [hη.2.1]; rfl
  | coe x =>
      let _ : IsMarkovKernel η := hη.1
      apply ext_of_forall_integral_toOnePoint
      intro f
      rw [← hη.2.2 f x, ← hκ_apply f x]

end Measurability

end Riesz

end KernelConstruction

section TransitionKernels

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [T2Space S] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- The cemetery extension of an operator represented by Feller kernels is given by integration
against the corresponding kernel at every point, including the cemetery point. -/
theorem toOnePoint_apply_eq_integral {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    (hμ : HasFellerKernels T μ) (t : ℝ≥0) (f : C₀(S, ℝ)) (x : OnePoint S) :
    (T t f).toOnePoint x = ∫ y, f.toOnePoint y ∂μ t x := by
  induction x using OnePoint.rec with
  | infty => simp [hμ.absorbing_infty]
  | coe x => exact hμ.apply_eq t f x

/-- [kallenberg2021], Proposition 17.14: a Feller semigroup has a unique transition semigroup of
probability kernels representing it and making the cemetery point absorbing. -/
theorem existsUnique_hasFellerKernels (hT : IsFellerSemigroup T) :
    ∃! μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S), HasFellerKernels T μ := by
  let μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S) := fun t ↦
    (existsUnique_kernel_of_positive_contraction (T t) (hT.nonneg t) (hT.norm_le_one t)).choose
  have hμ (t : ℝ≥0) : IsMarkovKernel (μ t) ∧
      μ t OnePoint.infty = Measure.dirac OnePoint.infty ∧
      ∀ (f : C₀(S, ℝ)) (x : S), T t f x = ∫ y, f.toOnePoint y ∂μ t x :=
    (existsUnique_kernel_of_positive_contraction (T t) (hT.nonneg t) (hT.norm_le_one t)).choose_spec.1
  have hμ_unique (t : ℝ≥0) (κ : Kernel (OnePoint S) (OnePoint S))
      (hκ : IsMarkovKernel κ ∧ κ OnePoint.infty = Measure.dirac OnePoint.infty ∧
        ∀ (f : C₀(S, ℝ)) (x : S), T t f x = ∫ y, f.toOnePoint y ∂κ x) : κ = μ t :=
    (existsUnique_kernel_of_positive_contraction (T t) (hT.nonneg t)
      (hT.norm_le_one t)).choose_spec.2 κ hκ
  let _ (t : ℝ≥0) : IsMarkovKernel (μ t) := (hμ t).1
  have hμ_toOnePoint (t : ℝ≥0) (f : C₀(S, ℝ)) (x : OnePoint S) :
      (T t f).toOnePoint x = ∫ y, f.toOnePoint y ∂μ t x := by
    induction x using OnePoint.rec with
    | infty => simp [(hμ t).2.1]
    | coe x => exact (hμ t).2.2 f x
  have hμ_zero : μ 0 = Kernel.id := by
    symm
    apply hμ_unique
    refine ⟨inferInstance, Kernel.id_apply _, ?_⟩
    intro f x
    simp [hT.zero, Kernel.id_apply]
  have hμ_add (s t : ℝ≥0) : μ (s + t) = μ t ∘ₖ μ s := by
    symm
    apply hμ_unique
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [Kernel.comp_apply, (hμ s).2.1, Measure.dirac_bind (μ t).measurable]
      exact (hμ t).2.1
    · intro f x
      have hint : Integrable (fun y ↦ f.toOnePoint y) ((μ t ∘ₖ μ s) x) :=
        BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact f.toOnePoint)
      calc
        T (s + t) f x = T s (T t f) x := by rw [hT.add]; rfl
        _ = ∫ y, (T t f).toOnePoint y ∂μ s x := (hμ s).2.2 (T t f) x
        _ = ∫ y, ∫ z, f.toOnePoint z ∂μ t y ∂μ s x := by
          apply integral_congr_ae
          filter_upwards with y
          exact hμ_toOnePoint t f y
        _ = ∫ z, f.toOnePoint z ∂(μ t ∘ₖ μ s) x := (Kernel.integral_comp hint).symm
  have hμF : HasFellerKernels T μ := {
    isTransitionSemigroup := {
      isMarkovKernel := fun t ↦ inferInstance
      zero := hμ_zero
      add := hμ_add }
    apply_eq := fun t f x ↦ (hμ t).2.2 f x
    absorbing_infty := fun t ↦ (hμ t).2.1 }
  refine ⟨μ, hμF, ?_⟩
  intro ν hν
  funext t
  apply hμ_unique
  exact ⟨hν.isTransitionSemigroup.isMarkovKernel t, hν.absorbing_infty t, hν.apply_eq t⟩

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- [kallenberg2021], formula (11) of Chapter 17: Feller kernels represent the cemetery
extension of the semigroup on every continuous function. -/
theorem compactifiedSemigroup_eq_transitionOp {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    (hμ : HasFellerKernels T μ) (t : ℝ≥0) (f : C₀(OnePoint S, ℝ)) (x : OnePoint S) :
    compactifiedSemigroup T t f x = (μ t).transitionOp f x := by
  let _ : IsMarkovKernel (μ t) := hμ.isTransitionSemigroup.isMarkovKernel t
  induction x using OnePoint.rec with
  | infty =>
      rw [(compactifiedSemigroup_apply T t f).1]
      simp [Kernel.transitionOp, hμ.absorbing_infty]
  | coe x =>
      obtain ⟨-, g, hg, hcomp⟩ := compactifiedSemigroup_apply T t f
      rw [hcomp x, hμ.apply_eq]
      have hgint : Integrable (fun y ↦ g.toOnePoint y) (μ t (x : OnePoint S)) :=
        BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact g.toOnePoint)
      change f OnePoint.infty + ∫ y, g.toOnePoint y ∂μ t (x : OnePoint S) =
        ∫ y, f y ∂μ t (x : OnePoint S)
      rw [show (fun y ↦ f y) = (fun y ↦ f OnePoint.infty + g.toOnePoint y) by
        funext y
        induction y using OnePoint.rec with
        | infty => simp
        | coe y =>
            change f (y : OnePoint S) = f OnePoint.infty + g y
            rw [hg y]
            ring]
      rw [integral_add (integrable_const _) hgint]
      simp

end TransitionKernels

end Kallenberg.Internal.Feller
