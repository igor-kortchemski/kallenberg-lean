/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Kallenberg.Internal.PointProcesses.PoissonKernelExistence
public import Kallenberg.Internal.PointProcesses.CoxCountCharacterization
public import Kallenberg.Internal.PointProcesses.BinomialProcesses
public import Kallenberg.Internal.PointProcesses.TransformKernelConstruction
public import Kallenberg.Internal.PointProcesses.KernelTransformChecks

/-! # Poisson and related point processes

[kallenberg2021], 15.1 to 15.3, 15.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [MeasurableSpace T]

/-- Check of `ENNReal.negLog`: on `[0, 1]` it is the inverse of `x ↦ e^{-x}` on `[0, ∞]`. -/
theorem negLog_expNeg_and_expNeg_negLog :
    (∀ x : ℝ≥0∞, ENNReal.negLog (ENNReal.expNeg x) = x) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, ENNReal.expNeg (ENNReal.negLog y) = y := by
  exact Kallenberg.Internal.PointProcesses.negLog_expNeg_and_expNeg_negLog

/-- Check of `IsSimpleOver`: for a dissecting semiring `C`, the functions of the class are
measurable, with finitely many values and bounded support, and the class contains the indicators of
the sets of `C`. -/
theorem isSimpleOver_spec [Bornology S] {C : Set (Set S)} (hC : IsDissectingSemiring C) :
    (∀ f : S → ℝ≥0, IsSimpleOver C f →
      Measurable f ∧ (Set.range f).Finite ∧ Bornology.IsBounded (Function.support f)) ∧
      ∀ B ∈ C, IsSimpleOver C (B.indicator fun _ ↦ 1) := by
  exact Kallenberg.Internal.PointProcesses.isSimpleOver_spec hC

/-- Check of `IsRandomMeasure`: a random measure is, up to a null set, a random element of the space
`BoundedlyFiniteMeasure S`. -/
theorem isRandomMeasure_iff_exists_ae_eq_boundedlyFiniteMeasure [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} :
    IsRandomMeasure ξ P ↔ Measurable ξ ∧ ∃ ξ' : Ω → BoundedlyFiniteMeasure S, Measurable ξ' ∧ ∀ᵐ ω ∂P, ξ ω = (ξ' ω).1 := by
  exact Kallenberg.Internal.PointProcesses.isRandomMeasure_iff_exists_ae_eq_boundedlyFiniteMeasure

/-- Check of `IsPointProcess`: integer values on bounded sets are enough, since they are finite. -/
theorem isPointProcess_iff [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} :
    IsPointProcess ξ P ↔ Measurable ξ ∧ ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure := by
  exact Kallenberg.Internal.PointProcesses.isPointProcess_iff

/-- [kallenberg2021], after Lemma 15.1: for an intensity that is finite on bounded sets,
`IsPoissonProcess` is the definition of the book: Poisson values on the bounded sets, independent on
disjoint bounded sets. -/
theorem isPoissonProcess_iff_isBounded [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S}
    [μ.IsBoundedlyFinite] :
    IsPoissonProcess ξ μ P ↔ Measurable ξ ∧
      (∀ B, MeasurableSet B → Bornology.IsBounded B →
        HasLaw (fun ω ↦ ξ ω B) ((poissonMeasure (μ B).toNNReal).map fun n : ℕ ↦ (n : ℝ≥0∞)) P) ∧
      ∀ (n : ℕ) (B : Fin n → Set S), (∀ i, MeasurableSet (B i)) → (∀ i, Bornology.IsBounded (B i)) →
        Pairwise (Function.onFun Disjoint B) → iIndepFun (fun i ω ↦ ξ ω (B i)) P := by
  exact Kallenberg.Internal.PointProcesses.isPoissonProcess_iff_isBounded

/-- [kallenberg2021], after Lemma 15.1: on a localized Borel space, the values of a Poisson process
are almost surely point measures. -/
theorem isPointProcess_of_isPoissonProcess [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    {μ : Measure S} [μ.IsBoundedlyFinite] (hξ : IsPoissonProcess ξ μ P) : IsPointProcess ξ P := by
  exact Kallenberg.Internal.PointProcesses.isPointProcess_of_isPoissonProcess hξ

/-- [kallenberg2021], after Lemma 15.1: the law of a Poisson process is determined by its intensity.
-/
theorem identDistrib_of_isPoissonProcess {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : Ω → Measure S} {ξ' : Ω' → Measure S} {μ : Measure S} (hξ : IsPoissonProcess ξ μ P)
    (hξ' : IsPoissonProcess ξ' μ P') : IdentDistrib ξ ξ' P P' := by
  exact Kallenberg.Internal.PointProcesses.identDistrib_of_isPoissonProcess hξ hξ'

/-- [kallenberg2021], proof of Theorem 15.5 (i): the Poisson kernel exists and is unique. -/
theorem isPoissonKernel_poissonKernel [Bornology S] [LocalizedSpace S] :
    IsPoissonKernel (poissonKernel S) ∧
      ∀ κ : Kernel (Measure S) (Measure S), IsPoissonKernel κ → κ = poissonKernel S := by
  exact Kallenberg.Internal.PointProcesses.isPoissonKernel_poissonKernel

/-- Check of `IsCoxProcess`: the Cox processes directed by a fixed measure `μ` are the Poisson
processes with intensity `μ`. -/
theorem isCoxProcess_const_iff [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] :
    IsCoxProcess ξ (fun _ ↦ μ) P ↔ IsPoissonProcess ξ μ P := by
  exact Kallenberg.Internal.PointProcesses.isCoxProcess_const_iff

/-- [kallenberg2021], before Lemma 15.2: on a localized Borel space, a Cox process is a point
process. -/
theorem isPointProcess_of_isCoxProcess [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S}
    (hξ : IsCoxProcess ξ η P) : IsPointProcess ξ P := by
  exact Kallenberg.Internal.PointProcesses.isPointProcess_of_isCoxProcess hξ

/-- [kallenberg2021], before Lemma 15.2: a Cox process directed by `η` satisfies `E(ξ | η) = η`
almost surely. -/
theorem condLExp_apply_of_isCoxProcess [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P)
    {B : Set S} (hB : MeasurableSet B) :
    P⁻[fun ω ↦ ξ ω B | MeasurableSpace.comap η inferInstance] =ᵐ[P] fun ω ↦ η ω B := by
  exact Kallenberg.Internal.PointProcesses.condLExp_apply_of_isCoxProcess hξ hB

/-- Check of `IsCoxProcess`: it means that, given `η`, the values of `ξ` on disjoint bounded sets
`B_i` are independent and Poisson distributed with means `η B_i`. -/
theorem isCoxProcess_iff_condExp_counts [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S} (hξ : Measurable ξ)
    (hη : IsRandomMeasure η P) :
    IsCoxProcess ξ η P ↔ ∀ (n : ℕ) (B : Fin n → Set S), (∀ i, MeasurableSet (B i)) → (∀ i, Bornology.IsBounded (B i)) →
      Pairwise (Function.onFun Disjoint B) → ∀ k : Fin n → ℕ,
        P⟦{ω | ∀ i, ξ ω (B i) = k i} | MeasurableSpace.comap η inferInstance⟧ =ᵐ[P]
          fun ω ↦ ∏ i, (poissonMeasure (η ω (B i)).toNNReal).real {k i} := by
  exact Kallenberg.Internal.PointProcesses.isCoxProcess_iff_condExp_counts hξ hη

/-- Check of `IsCoxProcess`: it is characterized by the conditional Laplace transforms of 15.2 (ii).
-/
theorem isCoxProcess_iff_condExp_expNeg [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S} (hξ : Measurable ξ)
    (hη : IsRandomMeasure η P) :
    IsCoxProcess ξ η P ↔ ∀ f : S → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) →
      P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
        fun ω ↦ ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂η ω) := by
  exact Kallenberg.Internal.PointProcesses.isCoxProcess_iff_condExp_expNeg hξ hη

/-- Check of `IsBinomialProcess`: for independent `x_1, …, x_n` with law `μ`, the sum `∑ δ_{x_i}` is
a binomial process. -/
theorem isBinomialProcess_sum_dirac {μ : Measure S} [IsProbabilityMeasure μ] {n : ℕ} {x : Fin n → Ω → S}
    (hx : ∀ i, Measurable (x i)) (hlaw : ∀ i, HasLaw (x i) μ P) (hind : iIndepFun x P) :
    IsBinomialProcess (fun ω ↦ ∑ i, Measure.dirac (x i ω)) μ n P := by
  exact Kallenberg.Internal.PointProcesses.isBinomialProcess_sum_dirac hx hlaw hind

/-- [kallenberg2021], before Lemma 15.2: the values of a binomial process are binomially
distributed. -/
theorem hasLaw_apply_of_isBinomialProcess {ξ : Ω → Measure S} {μ : Measure S} {n : ℕ} (hξ : IsBinomialProcess ξ μ n P)
    {B : Set S} (hB : MeasurableSet B) {p : I} (hp : μ B = ENNReal.ofReal p) :
    HasLaw (fun ω ↦ ξ ω B) ((binomial n p).map fun k : ℕ ↦ (k : ℝ≥0∞)) P := by
  exact Kallenberg.Internal.PointProcesses.hasLaw_apply_of_isBinomialProcess hξ hB hp

/-- Check of `IsMixedBinomialProcess`: for a constant `κ = n` it is a binomial process. -/
theorem isMixedBinomialProcess_const_iff {ξ : Ω → Measure S} {μ : Measure S} {n : ℕ} :
    IsMixedBinomialProcess ξ μ (fun _ ↦ n) P ↔ IsBinomialProcess ξ μ n P := by
  exact Kallenberg.Internal.PointProcesses.isMixedBinomialProcess_const_iff

/-- Check of `IsMixedBinomialProcess`: `κ` is the total mass, and on a Borel space the process is a
point process for every localization. -/
theorem ae_apply_univ_of_isMixedBinomialProcess {ξ : Ω → Measure S} {μ : Measure S} {κ : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ μ κ P) :
    (∀ᵐ ω ∂P, ξ ω Set.univ = κ ω) ∧ ∀ [StandardBorelSpace S] [Bornology S] [LocalizedSpace S], IsPointProcess ξ P := by
  exact Kallenberg.Internal.PointProcesses.ae_apply_univ_of_isMixedBinomialProcess hξ

/-- Check of `IsMixedBinomialProcess`: it is the definition of the book, `ξ = ∑_{i ≤ κ} δ_{x_i}`
with i.i.d. points `x_i` with law `μ`, independent of `κ`, up to an extension of the probability
space. -/
theorem isMixedBinomialProcess_iff_exists_extension {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [StandardBorelSpace S] {ξ : Ω → Measure S} (hξ : Measurable ξ) {κ : Ω → ℕ} (hκ : Measurable κ) {μ : Measure S}
    [IsProbabilityMeasure μ] :
    IsMixedBinomialProcess ξ μ κ P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (x : ℕ → Ω' → S),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ i, Measurable (x i)) ∧
          (∀ i, HasLaw (x i) μ P') ∧ iIndepFun x P' ∧ IndepFun (fun ω ↦ κ (π ω)) (fun ω i ↦ x i ω) P' ∧
          ∀ᵐ ω ∂P', ξ (π ω) = ∑ i ∈ Finset.range (κ (π ω)), Measure.dirac (x i ω) := by
  exact Kallenberg.Internal.PointProcesses.isMixedBinomialProcess_iff_exists_extension hξ hκ

/-- [kallenberg2021], before Lemma 15.2: on a localized Borel space, the kernel of the
`ν`-transforms exists and is unique. -/
theorem isTransformKernel_transformKernel [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] (ν : Kernel S T)
    [IsMarkovKernel ν] :
    IsTransformKernel ν (transformKernel ν) ∧
      ∀ κ : Kernel (Measure S) (Measure T), IsTransformKernel ν κ → κ = transformKernel ν := by
  exact Kallenberg.Internal.PointProcesses.isTransformKernel_transformKernel ν

/-- Check of `IsKernelTransform`: for fixed points `s_i` and independent `τ_i` with laws `ν (s i)`,
the process `∑ δ_{τ_i}` is a `ν`-transform of `∑ δ_{s_i}`, if it is almost surely finite on bounded
sets. -/
theorem isKernelTransform_sum_dirac [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [Bornology T] [LocalizedSpace T]
    {ν : Kernel S T} [IsMarkovKernel ν] {ι : Type} [Countable ι] {s : ι → S}
    (hs : (Measure.sum fun i ↦ Measure.dirac (s i)).IsBoundedlyFinite) {τ : ι → Ω → T} (hτ : ∀ i, Measurable (τ i))
    (hlaw : ∀ i, HasLaw (τ i) (ν (s i)) P) (hind : iIndepFun τ P)
    (hfin : ∀ᵐ ω ∂P, (Measure.sum fun i ↦ Measure.dirac (τ i ω)).IsBoundedlyFinite) :
    IsKernelTransform (fun ω ↦ Measure.sum fun i ↦ Measure.dirac (τ i ω)) (fun _ ↦ Measure.sum fun i ↦ Measure.dirac (s i))
      ν P := by
  exact Kallenberg.Internal.PointProcesses.isKernelTransform_sum_dirac hs hτ hlaw hind hfin

/-- Check of `IsKernelTransform`: for processes that are finite on bounded sets, it is characterized
by the conditional Laplace transforms of 15.2 (iii). -/
theorem isKernelTransform_iff_condExp_expNeg [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [StandardBorelSpace T]
    [Bornology T] [LocalizedSpace T] {ν : Kernel S T} [IsMarkovKernel ν] {ζ : Ω → Measure T} {ξ : Ω → Measure S}
    (hξ : IsPointProcess ξ P) (hζ : IsRandomMeasure ζ P) :
    IsKernelTransform ζ ξ ν P ↔ ∀ f : T → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) →
      P[fun ω ↦ ENNReal.expNeg (∫⁻ t, f t ∂ζ ω) | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
        fun ω ↦ ENNReal.expNeg (∫⁻ s, ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂ξ ω) := by
  exact Kallenberg.Internal.PointProcesses.isKernelTransform_iff_condExp_expNeg hξ hζ

/-- Check of `randomizationKernel`: its value at `s` is the product measure `δ_s ⊗ ρ_s`. -/
theorem randomizationKernel_apply (ρ : Kernel S T) [IsMarkovKernel ρ] (s : S) :
    randomizationKernel ρ s = (Measure.dirac s).prod (ρ s) := by
  exact Kallenberg.Internal.PointProcesses.randomizationKernel_apply ρ s

/-- Check of `IsThinning`: if the events `A i` are independent, with probabilities `p (s i)`, then
keeping the point `s_i` on `A i` only gives a `p`-thinning of `∑ δ_{s_i}`. -/
theorem isThinning_sum_indicator_smul_dirac [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {p : S → I} (hp : Measurable p)
    {ι : Type} [Countable ι] {s : ι → S} (hs : (Measure.sum fun i ↦ Measure.dirac (s i)).IsBoundedlyFinite) {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (hPA : ∀ i, P (A i) = ENNReal.ofReal (p (s i))) (hind : iIndepSet A P) :
    IsThinning (fun ω ↦ Measure.sum fun i ↦ (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω • Measure.dirac (s i))
      (fun _ ↦ Measure.sum fun i ↦ Measure.dirac (s i)) p P := by
  exact Kallenberg.Internal.PointProcesses.isThinning_sum_indicator_smul_dirac hp hs hA hPA hind

/-- Check of `IsThinning`: a thinning of `ξ` is a point process, and almost surely it is at most
`ξ`. -/
theorem isPointProcess_and_ae_le_of_isThinning [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ζ ξ : Ω → Measure S}
    {p : S → I} (hζ : IsThinning ζ ξ p P) : IsPointProcess ζ P ∧ ∀ᵐ ω ∂P, ζ ω ≤ ξ ω := by
  exact Kallenberg.Internal.PointProcesses.isPointProcess_and_ae_le_of_isThinning hζ

end Checks

end Kallenberg

