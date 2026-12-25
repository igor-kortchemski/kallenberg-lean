/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Definitions
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Moments.Covariance
public import Kallenberg.Conditioning.Definitions
public import Kallenberg.Internal.Conditioning.Disintegration
public import Kallenberg.Internal.Conditioning.Extension

/-! # Conditional distributions, transfer and extensions

[kallenberg2021], 8.5 to 8.8, 8.10, 8.16 to 8.20.

An extension of a probability space is a probability space with a surjective measure-preserving map
onto the first one. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg

section Elements

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type v} {T : Type w} {U : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]

/-! ### 8.5 to 8.8 and 8.10 -/

/-- [kallenberg2021], Theorem 8.5: disintegration of `L(ξ, η)`, with uniqueness. -/
theorem exists_disintegration [StandardBorelSpace T] {ξ : Ω → S} {η : Ω → T} (hξ : Measurable ξ)
    (hη : Measurable η) :
    ∃ μ : Kernel S T, IsMarkovKernel μ ∧ P.map (fun ω ↦ (ξ ω, η ω)) = P.map ξ ⊗ₘ μ ∧
      ∀ μ' : Kernel S T, IsMarkovKernel μ' →
        P.map (fun ω ↦ (ξ ω, η ω)) = P.map ξ ⊗ₘ μ' → μ' =ᵐ[P.map ξ] μ := by
  exact Kallenberg.Internal.Conditioning.exists_disintegration hξ hη

/-- [kallenberg2021], Theorem 8.5(i), for any kernel that disintegrates `L(ξ, η)`. -/
theorem condExp_indicator_ae_eq_of_disintegration {ξ : Ω → S} {η : Ω → T} (hξ : Measurable ξ)
    (hη : Measurable η) {μ : Kernel S T} [IsMarkovKernel μ]
    (hμ : P.map (fun ω ↦ (ξ ω, η ω)) = P.map ξ ⊗ₘ μ) {B : Set T} (hB : MeasurableSet B) :
    P⟦η ⁻¹' B | MeasurableSpace.comap ξ inferInstance⟧ =ᵐ[P] fun ω ↦ (μ (ξ ω)).real B := by
  exact Kallenberg.Internal.Conditioning.condExp_indicator_ae_eq_of_disintegration hξ hη hμ hB

/-- [kallenberg2021], Theorem 8.5(ii), for measurable `f ≥ 0`, without integrability. -/
theorem condLExp_ae_eq_lintegral_of_disintegration {ξ : Ω → S} {η : Ω → T} (hξ : Measurable ξ)
    (hη : Measurable η) {μ : Kernel S T} [IsMarkovKernel μ]
    (hμ : P.map (fun ω ↦ (ξ ω, η ω)) = P.map ξ ⊗ₘ μ) {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    P⁻[fun ω ↦ f (ξ ω, η ω) | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
      fun ω ↦ ∫⁻ t, f (ξ ω, t) ∂μ (ξ ω) := by
  exact Kallenberg.Internal.Conditioning.condLExp_ae_eq_lintegral_of_disintegration hξ hη hμ hf

/-- [kallenberg2021], Lemma 8.6(i); the second equivalence is the same with `ξ`, `η` exchanged. -/
theorem indepFun_iff_condDistrib_ae_eq_const [StandardBorelSpace S] [Nonempty S] {ξ : Ω → S}
    {η : Ω → T} (hξ : Measurable ξ) (hη : Measurable η) :
    IndepFun ξ η P ↔ ∀ᵐ ω ∂P, condDistrib ξ η P (η ω) = P.map ξ := by
  exact Kallenberg.Internal.Conditioning.indepFun_iff_condDistrib_ae_eq_const hξ hη

/-- [kallenberg2021], Lemma 8.6(ii). -/
theorem exists_measurable_comp_iff_condExp_ae_eq {ξ : Ω → ℝ} {η : Ω → T} (hξ : Measurable ξ)
    (hη : Measurable η) (hbound : ∀ ω, ξ ω ∈ Set.Icc 0 1) :
    (∃ g : T → ℝ, Measurable g ∧ ξ =ᵐ[P] g ∘ η) ↔
      ξ =ᵐ[P] P[ξ | MeasurableSpace.comap η inferInstance] := by
  exact Kallenberg.Internal.Conditioning.exists_measurable_comp_iff_condExp_ae_eq hξ hη hbound

/-- [kallenberg2021], Lemma 8.7(i). -/
theorem condDistrib_comp_ae_eq_map_of_indepFun [StandardBorelSpace U] [Nonempty U] {ξ : Ω → S}
    {η : Ω → T} (hξ : Measurable ξ) (hη : Measurable η) (hindep : IndepFun ξ η P) {f : S × T → U}
    (hf : Measurable f) :
    ∀ᵐ ω ∂P, condDistrib (fun ω ↦ f (ξ ω, η ω)) ξ P (ξ ω) = P.map fun ω' ↦ f (ξ ω, η ω') := by
  exact Kallenberg.Internal.Conditioning.condDistrib_comp_ae_eq_map_of_indepFun hξ hη hindep hf

/-- [kallenberg2021], Lemma 8.7(ii). -/
theorem exists_measurable_comp_iff_indepFun_prodMk [StandardBorelSpace S] [StandardBorelSpace T]
    [StandardBorelSpace U] {ξ : Ω → S} {η : Ω → T} (hξ : Measurable ξ) (hη : Measurable η)
    (hindep : IndepFun ξ η P) {f : S × T → U} (hf : Measurable f) :
    (∃ g : S → U, Measurable g ∧ (fun ω ↦ f (ξ ω, η ω)) =ᵐ[P] g ∘ ξ) ↔
      IndepFun (fun ω ↦ (f (ξ ω, η ω), ξ ω)) η P := by
  exact Kallenberg.Internal.Conditioning.exists_measurable_comp_iff_indepFun_prodMk hξ hη hindep hf

/-- [kallenberg2021], Lemma 8.8, with `T (ξ, η)` read as `(T ξ, T η)`. -/
theorem identDistrib_condDistrib_of_equiv [StandardBorelSpace S] [Nonempty S] {ξ η : Ω → S}
    (hξ : Measurable ξ) (hη : Measurable η) (e : S ≃ᵐ S)
    (h : IdentDistrib (fun ω ↦ (e (ξ ω), e (η ω))) (fun ω ↦ (ξ ω, η ω)) P P) :
    IdentDistrib (fun ω ↦ (condDistrib (e ∘ ξ) η P (η ω), e (ξ ω)))
      (fun ω ↦ (condDistrib ξ η P (η ω), ξ ω)) P P := by
  exact Kallenberg.Internal.Conditioning.identDistrib_condDistrib_of_equiv hξ hη e h

/-- [kallenberg2021], Corollary 8.10. -/
theorem condIndepField_of_identDistrib_of_comap_le {ξ : Ω → S} {η ζ : Ω → T} (hξ : Measurable ξ)
    (hη : Measurable η) (hζ : Measurable ζ)
    (h : IdentDistrib (fun ω ↦ (ξ ω, η ω)) (fun ω ↦ (ξ ω, ζ ω)) P P)
    (hle : MeasurableSpace.comap η inferInstance ≤ MeasurableSpace.comap ζ inferInstance) :
    CondIndepField (MeasurableSpace.comap η inferInstance) (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap ζ inferInstance) P := by
  exact Kallenberg.Internal.Conditioning.condIndepField_of_identDistrib_of_comap_le hξ hη hζ h hle

/-! ### 8.16 to 8.20 -/

/-- [kallenberg2021], Lemma 8.16: a random element with a given conditional law, on an extension of
the probability space. -/
theorem exists_extension_hasCondDistrib (μ : Kernel S T) [IsMarkovKernel μ] {ξ : Ω → S} {ζ : Ω → U}
    (hξ : Measurable ξ) (hζ : Measurable ζ) :
    ∃ (Ω' : Type (max u w)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η : Ω' → T),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable η ∧
        HasCondDistrib η (fun ω ↦ (ξ (π ω), ζ (π ω))) (μ.prodMkRight U) P' ∧
        CondIndepField (MeasurableSpace.comap (ξ ∘ π) inferInstance)
          (MeasurableSpace.comap η inferInstance) (MeasurableSpace.comap (ζ ∘ π) inferInstance)
          P' := by
  exact Kallenberg.Internal.Conditioning.exists_extension_hasCondDistrib μ hξ hζ

/-- [kallenberg2021], Theorem 8.17, the transfer theorem. The pair `(ξ', ζ)` may live on another
space than `(ξ, η)`, and its space is the one extended. -/
theorem exists_extension_transfer [StandardBorelSpace T] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ : Ω₀ → S} {η : Ω₀ → T} (hξ : Measurable ξ)
    (hη : Measurable η) {ξ' : Ω → S} {ζ : Ω → U} (hξ' : Measurable ξ') (hζ : Measurable ζ)
    (h : IdentDistrib ξ' ξ P P₀) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η' : Ω' → T),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable η' ∧
        IdentDistrib (fun ω ↦ (ξ' (π ω), η' ω)) (fun ω ↦ (ξ ω, η ω)) P' P₀ ∧
        CondIndepField (MeasurableSpace.comap (ξ' ∘ π) inferInstance)
          (MeasurableSpace.comap η' inferInstance) (MeasurableSpace.comap (ζ ∘ π) inferInstance)
          P' := by
  exact Kallenberg.Internal.Conditioning.exists_extension_transfer hξ hη hξ' hζ h

/-- [kallenberg2021], Corollary 8.18, stochastic equations. -/
theorem exists_extension_eq_comp [StandardBorelSpace S] [StandardBorelSpace T] {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ : Ω → S} {η : Ω₀ → T}
    (hξ : Measurable ξ) (hη : Measurable η) {f : T → S} (hf : Measurable f)
    (h : IdentDistrib ξ (f ∘ η) P P₀) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η' : Ω' → T),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable η' ∧
        IdentDistrib η' η P' P₀ ∧ ∀ᵐ ω ∂P', ξ (π ω) = f (η' ω) := by
  exact Kallenberg.Internal.Conditioning.exists_extension_eq_comp hξ hη hf h

/-- [kallenberg2021], Proposition 8.20: conditional independence by randomization, the uniform
variable being defined on an extension of the probability space. -/
theorem condIndepField_iff_exists_extension_uniform [StandardBorelSpace S] {ξ : Ω → S} {η : Ω → T}
    {ζ : Ω → U} (hξ : Measurable ξ) (hη : Measurable η) (hζ : Measurable ζ) :
    CondIndepField (MeasurableSpace.comap η inferInstance) (MeasurableSpace.comap ξ inferInstance)
        (MeasurableSpace.comap ζ inferInstance) P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : T × I → S)
        (ϑ : Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
          Function.Surjective π ∧ Measurable f ∧ Measurable ϑ ∧ HasLaw ϑ volume P' ∧
          IndepFun ϑ (fun ω ↦ (η (π ω), ζ (π ω))) P' ∧
          ∀ᵐ ω ∂P', ξ (π ω) = f (η (π ω), ϑ ω) := by
  exact Kallenberg.Internal.Conditioning.condIndepField_iff_exists_extension_uniform hξ hη hζ

end Elements

/-- [kallenberg2021], Corollary 8.19, extended Skorohod coupling. -/
theorem exists_coupling_comp_tendsto {S T : Type u} [MeasurableSpace S] [StandardBorelSpace S]
    [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ : (n : ℕ) → Ω n → S} {ξ₀ : Ω₀ → S} (hξ : ∀ n, Measurable (ξ n)) (hξ₀ : Measurable ξ₀)
    {f : ℕ → S → T} {f₀ : S → T} (hf : ∀ n, Measurable (f n)) (hf₀ : Measurable f₀)
    (hconv : TendstoInDistribution (fun n ω ↦ f n (ξ n ω)) atTop (fun ω ↦ f₀ (ξ₀ ω)) P P₀) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (ξ' : ℕ → Ω' → S) (ξ₀' : Ω' → S),
      IsProbabilityMeasure P' ∧ (∀ n, Measurable (ξ' n)) ∧ Measurable ξ₀' ∧
        IdentDistrib ξ₀' ξ₀ P' P₀ ∧ (∀ n, IdentDistrib (ξ' n) (ξ n) P' (P n)) ∧
        ∀ᵐ ω ∂P', Tendsto (fun n ↦ f n (ξ' n ω)) atTop (𝓝 (f₀ (ξ₀' ω))) := by
  exact Kallenberg.Internal.Conditioning.exists_coupling_comp_tendsto hξ hξ₀ hf hf₀ hconv

end Kallenberg
