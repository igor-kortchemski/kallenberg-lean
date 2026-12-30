/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.LaplaceFunctionalUniqueness
public import Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms
public import Kallenberg.Internal.PointProcesses.KernelTransformComposition

/-! # Uniqueness, Laplace transforms and transforms of point processes

[kallenberg2021], 15.1 to 15.3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

/-! ### Definitions -/

namespace Kallenberg

/-! ### 15.1: uniqueness -/

section Uniqueness

variable {Ω Ω' S : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
  {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
  {η : Ω' → Measure S}

/-- [kallenberg2021], Lemma 15.1 (i): two random measures have the same law if `ξ f` and `η f` have
the same law for all simple functions `f ≥ 0` over a dissecting semiring. The semiring need not be
countable. -/
theorem identDistrib_of_identDistrib_lintegral_simple (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    {C : Set (Set S)} (hC : IsDissectingSemiring C)
    (h : ∀ f : S → ℝ≥0, IsSimpleOver C f → IdentDistrib (fun ω ↦ ∫⁻ s, f s ∂ξ ω) (fun ω ↦ ∫⁻ s, f s ∂η ω) P P') :
    IdentDistrib ξ η P P' := by
  exact Kallenberg.Internal.PointProcesses.identDistrib_of_identDistrib_lintegral_simple hξ hη hC h

/-- [kallenberg2021], Lemma 15.1 (ii): two random measures have the same law if their Laplace
transforms agree at all measurable functions `f ≥ 0` with bounded support. -/
theorem identDistrib_of_integral_expNeg_eq (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    (h : ∀ f : S → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) →
      ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) ∂P = ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂η ω) ∂P') :
    IdentDistrib ξ η P P' := by
  exact Kallenberg.Internal.PointProcesses.identDistrib_of_integral_expNeg_eq hξ hη h

/-- [kallenberg2021], Lemma 15.1, closing sentence, for (i): it is enough to take `f ≤ 1`. No
topology is needed. -/
theorem identDistrib_of_identDistrib_lintegral_simple_le_one (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    {C : Set (Set S)} (hC : IsDissectingSemiring C)
    (h : ∀ f : S → ℝ≥0, IsSimpleOver C f → (∀ s, f s ≤ 1) →
      IdentDistrib (fun ω ↦ ∫⁻ s, f s ∂ξ ω) (fun ω ↦ ∫⁻ s, f s ∂η ω) P P') :
    IdentDistrib ξ η P P' := by
  exact Kallenberg.Internal.PointProcesses.identDistrib_of_identDistrib_lintegral_simple_le_one hξ hη hC h

/-- [kallenberg2021], Lemma 15.1, closing sentence, for (ii): it is enough to take `f ≤ 1`, and
moreover `f` simple over a dissecting semiring. No topology is needed. -/
theorem identDistrib_of_integral_expNeg_eq_simple_le_one (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    {C : Set (Set S)} (hC : IsDissectingSemiring C)
    (h : ∀ f : S → ℝ≥0, IsSimpleOver C f → (∀ s, f s ≤ 1) →
      ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) ∂P = ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂η ω) ∂P') :
    IdentDistrib ξ η P P' := by
  exact Kallenberg.Internal.PointProcesses.identDistrib_of_integral_expNeg_eq_simple_le_one hξ hη hC h

/-- [kallenberg2021], Lemma 15.1, closing sentence, for (i): on a metrizable space it is enough to
take `f` continuous with bounded support, and moreover `f ≤ 1`. Every bounded set must be contained
in a bounded open set. This holds for the metric bornology (balls), and for the relatively compact
sets of a locally compact space. -/
theorem identDistrib_of_identDistrib_lintegral_continuous [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [BorelSpace S] (hopen : ∀ B : Set S, Bornology.IsBounded B → ∃ G, IsOpen G ∧ Bornology.IsBounded G ∧ B ⊆ G)
    (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    (h : ∀ f : S → ℝ≥0, Continuous f → Bornology.IsBounded (Function.support f) → (∀ s, f s ≤ 1) →
      IdentDistrib (fun ω ↦ ∫⁻ s, f s ∂ξ ω) (fun ω ↦ ∫⁻ s, f s ∂η ω) P P') :
    IdentDistrib ξ η P P' := by
  exact Kallenberg.Internal.PointProcesses.identDistrib_of_identDistrib_lintegral_continuous hopen hξ hη h

/-- [kallenberg2021], Lemma 15.1, closing sentence, for (ii): on a metrizable space it is enough to
take `f` continuous with bounded support, and moreover `f ≤ 1`. The hypothesis on the bounded sets
is that of `identDistrib_of_identDistrib_lintegral_continuous`. -/
theorem identDistrib_of_integral_expNeg_eq_continuous [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [BorelSpace S] (hopen : ∀ B : Set S, Bornology.IsBounded B → ∃ G, IsOpen G ∧ Bornology.IsBounded G ∧ B ⊆ G)
    (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    (h : ∀ f : S → ℝ≥0, Continuous f → Bornology.IsBounded (Function.support f) → (∀ s, f s ≤ 1) →
      ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) ∂P = ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂η ω) ∂P') :
    IdentDistrib ξ η P P' := by
  exact Kallenberg.Internal.PointProcesses.identDistrib_of_integral_expNeg_eq_continuous hopen hξ hη h

end Uniqueness

/-! ### 15.2: Laplace transforms -/

section Laplace

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [MeasurableSpace T]

/-- [kallenberg2021], Lemma 15.2 (i): for a mixed binomial process based on `μ` and `κ`,
`E(e^{-ξ f} | κ) = (μ e^{-f})^κ` almost surely. Here `f` is any measurable function with values in
`[0, ∞]`; its support need not be bounded. For `κ = 0` the right side is `1`. -/
theorem condExp_expNeg_of_isMixedBinomialProcess {ξ : Ω → Measure S} {μ : Measure S} {κ : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ μ κ P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) | MeasurableSpace.comap κ inferInstance] =ᵐ[P]
      fun ω ↦ (∫ s, ENNReal.expNeg (f s) ∂μ) ^ κ ω := by
  exact Kallenberg.Internal.PointProcesses.condExp_expNeg_of_isMixedBinomialProcess hξ hf

/-- [kallenberg2021], Lemma 15.2 (ii): for a Cox process directed by `η`,
`E(e^{-ξ f} | η) = exp (-η (1 - e^{-f}))` almost surely. Here `f` is any measurable function with
values in `[0, ∞]`, and `η (1 - e^{-f})` may be infinite; then the right side is `0`. -/
theorem condExp_expNeg_of_isCoxProcess [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
      fun ω ↦ ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂η ω) := by
  exact Kallenberg.Internal.PointProcesses.condExp_expNeg_of_isCoxProcess hξ hf

/-- [kallenberg2021], Lemma 15.2 (iii): for a `ν`-transform `ξ` of `η`,
`E(e^{-ξ f} | η) = exp (η log (ν e^{-f}))` almost surely. Here `f` is any measurable function with
values in `[0, ∞]`. The right side is written `exp (-η (-log (ν e^{-f})))`, with `-log (ν e^{-f})`
in `[0, ∞]`, infinite where `f = ∞` almost everywhere for `ν s`. -/
theorem condExp_expNeg_of_isKernelTransform [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [Bornology T]
    [LocalizedSpace T] {ν : Kernel S T} [IsMarkovKernel ν] {ξ : Ω → Measure T} {η : Ω → Measure S}
    (hξ : IsKernelTransform ξ η ν P) {f : T → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω ↦ ENNReal.expNeg (∫⁻ t, f t ∂ξ ω) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
      fun ω ↦ ENNReal.expNeg (∫⁻ s, ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂η ω) := by
  exact Kallenberg.Internal.PointProcesses.condExp_expNeg_of_isKernelTransform hξ hf

/-- [kallenberg2021], Lemma 15.2 (iv): for a `p`-thinning `ξ` of `η`,
`E(e^{-ξ f} | η) = exp (η log (1 - p (1 - e^{-f})))` almost surely. Here `p` is a measurable
function and `f` is any measurable function with values in `[0, ∞]`. The right side is written with
`-log` in `[0, ∞]`, as in (iii). -/
theorem condExp_expNeg_of_isThinning [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S}
    {p : S → I} (hξ : IsThinning ξ η p P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
      fun ω ↦ ENNReal.expNeg (∫⁻ s, ENNReal.negLog (1 - (p s : ℝ) * (1 - ENNReal.expNeg (f s))) ∂η ω) := by
  exact Kallenberg.Internal.PointProcesses.condExp_expNeg_of_isThinning hξ hf

/-- [kallenberg2021], Lemma 15.2 (iv), the sign in the exponent. For one fixed point, the retention
probability `1/2` and `f = log 2`, the conditional expectation is `3/4`, and the formula
`exp (-η log (1 - p (1 - e^{-f})))` gives `4/3`. All the integrals are finite. -/
theorem exists_isThinning_condExp_eq_and_exp_neg_integral_log_eq :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : Ω → Measure Unit),
      IsProbabilityMeasure P ∧ IsThinning ξ (fun _ ↦ Measure.dirac ()) (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) P ∧
        (P[fun ω ↦ Real.exp (-∫ _, Real.log 2 ∂ξ ω) |
            MeasurableSpace.comap (fun _ : Ω ↦ (Measure.dirac () : Measure Unit)) inferInstance] =ᵐ[P] fun _ ↦ 3 / 4) ∧
        Real.exp (-∫ _, Real.log (1 - 1 / 2 * (1 - Real.exp (-Real.log 2))) ∂(Measure.dirac () : Measure Unit)) = 4 / 3 := by
  exact Kallenberg.Internal.PointProcesses.exists_isThinning_condExp_eq_and_exp_neg_integral_log_eq

end Laplace

/-! ### 15.3: mapping and marking -/

section Mapping

variable {Ω S T U : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [Bornology T] [LocalizedSpace T]
  [MeasurableSpace U] [Bornology U] [LocalizedSpace U]

/-- [kallenberg2021], Theorem 15.3 (i): let `ξ` be a Cox process on `S` directed by `η`, and `ζ` a
`μ`-transform of `ξ`, conditionally independent of `η` given `ξ`. Then `ζ` is a Cox process on `T`
directed by `η μ`. The book prints `U` for `T`. That `ζ` is finite on bounded sets is part of
`IsKernelTransform`; that `η μ` is so is part of the conclusion. -/
theorem isCoxProcess_of_isKernelTransform {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P) {μ : Kernel S T}
    [IsMarkovKernel μ] {ζ : Ω → Measure T} (hζ : IsKernelTransform ζ ξ μ P)
    (hind : CondIndepField (MeasurableSpace.comap ξ inferInstance) (MeasurableSpace.comap ζ inferInstance)
      (MeasurableSpace.comap η inferInstance) P) :
    IsCoxProcess ζ (fun ω ↦ (η ω).bind μ) P := by
  exact Kallenberg.Internal.PointProcesses.isCoxProcess_of_isKernelTransform hξ hζ hind

/-- [kallenberg2021], Theorem 15.3 (ii): let `ξ` be a `μ`-transform of the point process `η` on `S`,
and `ζ` a `ν`-transform of `ξ`, conditionally independent of `η` given `ξ`. Then `ζ` is a
`μ ν`-transform of `η`. The kernel `μ ν` of the book is `ν ∘ₖ μ`. -/
theorem isKernelTransform_comp [StandardBorelSpace T] {η : Ω → Measure S} {μ : Kernel S T} [IsMarkovKernel μ]
    {ξ : Ω → Measure T} (hξ : IsKernelTransform ξ η μ P) {ν : Kernel T U} [IsMarkovKernel ν] {ζ : Ω → Measure U}
    (hζ : IsKernelTransform ζ ξ ν P)
    (hind : CondIndepField (MeasurableSpace.comap ξ inferInstance) (MeasurableSpace.comap ζ inferInstance)
      (MeasurableSpace.comap η inferInstance) P) :
    IsKernelTransform ζ η (ν ∘ₖ μ) P := by
  exact Kallenberg.Internal.PointProcesses.isKernelTransform_comp hξ hζ hind

/-- [kallenberg2021], Theorem 15.3 (i), for a Poisson process: a `ν`-transform of a Poisson process
with intensity `μ` is a Poisson process with intensity `μ ν`, and `μ ν` is finite on bounded sets.
-/
theorem isPoissonProcess_of_isKernelTransform {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    (hξ : IsPoissonProcess ξ μ P) {ν : Kernel S T} [IsMarkovKernel ν] {ζ : Ω → Measure T} (hζ : IsKernelTransform ζ ξ ν P) :
    (μ.bind ν).IsBoundedlyFinite ∧ IsPoissonProcess ζ (μ.bind ν) P := by
  exact Kallenberg.Internal.PointProcesses.isPoissonProcess_of_isKernelTransform hξ hζ

/-- [kallenberg2021], before Theorem 15.3: randomizations preserve the Poisson property. A
`ρ`-randomization of a Poisson process with intensity `μ` is a Poisson process on `S × T` with
intensity `μ ⊗ ρ`. -/
theorem isPoissonProcess_of_isRandomization {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    (hξ : IsPoissonProcess ξ μ P) {ρ : Kernel S T} [IsMarkovKernel ρ] {ζ : Ω → Measure (S × T)}
    (hζ : IsRandomization ζ ξ ρ P) :
    (μ ⊗ₘ ρ).IsBoundedlyFinite ∧ IsPoissonProcess ζ (μ ⊗ₘ ρ) P := by
  exact Kallenberg.Internal.PointProcesses.isPoissonProcess_of_isRandomization hξ hζ

end Mapping

end Kallenberg

