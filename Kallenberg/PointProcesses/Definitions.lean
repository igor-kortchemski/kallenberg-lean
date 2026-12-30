/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Kallenberg.Measure.LocallyFinite
public import Kallenberg.LimitTheorems.CharacteristicFunctions
public import Kallenberg.InfinitelyDivisible.Definitions
public import Kallenberg.Conditioning.Definitions

/-! # Poisson processes and their transforms

[kallenberg2021], Chapter 15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

/-! ### Definitions -/

namespace ENNReal

/-- [kallenberg2021], Lemma 15.2 (iii), (iv): the number `-log x ∈ [0, ∞]`, for `x ∈ [0, 1]`. It is
`∞` at `x = 0`, unlike `-Real.log 0`. It is the inverse of `ENNReal.expNeg`; outside `[0, 1]` the
value has no meaning. -/
noncomputable def negLog (x : ℝ) : ℝ≥0∞ := if x ≤ 0 then ∞ else ENNReal.ofReal (-Real.log x)

end ENNReal

namespace MeasureTheory

/-- [kallenberg2021], before Lemma 15.1: the class `Î₊` of the simple functions `f ≥ 0` over a class
`C` of sets, that is the finite sums `∑ c_B 1_B` with `B ∈ C` and `c_B ∈ [0, ∞)`. -/
def IsSimpleOver {S : Type*} (C : Set (Set S)) (f : S → ℝ≥0) : Prop :=
  ∃ (F : Finset (Set S)) (c : Set S → ℝ≥0), (↑F : Set (Set S)) ⊆ C ∧ f = fun s ↦ ∑ B ∈ F, B.indicator (fun _ ↦ c B) s

end MeasureTheory

namespace ProbabilityTheory

section Definitions

variable {Ω S T : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSpace T]

/-- [kallenberg2021], start of Chapter 15: a random measure on a localized space, as a measurable
map into `Measure S` whose values are almost surely finite on bounded sets. Its intensity is
`P.bind ξ`. -/
structure IsRandomMeasure [Bornology S] (ξ : Ω → Measure S) (P : Measure Ω) : Prop where
  measurable : Measurable ξ
  ae_isBoundedlyFinite : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite

/-- [kallenberg2021], start of Chapter 15: a point process is a random measure whose values on
bounded sets are almost surely integers. -/
structure IsPointProcess [Bornology S] (ξ : Ω → Measure S) (P : Measure Ω) : Prop extends IsRandomMeasure ξ P where
  ae_isPointMeasure : ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure

/-! #### Poisson kernel and Cox processes -/

/-- [kallenberg2021], proof of Theorem 15.5 (i): the characterization of the Poisson kernel. For `μ`
finite on bounded sets, `κ μ` is the law of a Poisson process with intensity `μ`: under `κ μ`, the
identity of `Measure S` is such a process. Elsewhere `κ μ = δ₀`. -/
structure IsPoissonKernel [Bornology S] (κ : Kernel (Measure S) (Measure S)) : Prop where
  isMarkovKernel : IsMarkovKernel κ
  isPoissonProcess : ∀ μ : Measure S, μ.IsBoundedlyFinite → IsPoissonProcess (fun m : Measure S ↦ m) μ (κ μ)
  eq_dirac_zero : ∀ μ : Measure S, ¬ μ.IsBoundedlyFinite → κ μ = Measure.dirac 0

open Classical in
/-- [kallenberg2021], proof of Theorem 15.5 (i): the Poisson kernel
`μ ↦ law of the Poisson process with intensity μ`. It is the only kernel with `IsPoissonKernel`, see
`isPoissonKernel_poissonKernel`. The definition does not depend on this theorem: if there were no
such kernel, the value would be the constant `δ₀`. -/
noncomputable def poissonKernel (S : Type*) [MeasurableSpace S] [Bornology S] : Kernel (Measure S) (Measure S) :=
  if h : ∃ κ : Kernel (Measure S) (Measure S), IsPoissonKernel κ then h.choose else Kernel.const _ (Measure.dirac 0)

/-- [kallenberg2021], before Lemma 15.2: `ξ` is a Cox process directed by the random measure `η`,
that is, `ξ` is conditionally Poisson with intensity `η`, given `η`. That `ξ` is a point process is
a theorem, `isPointProcess_of_isCoxProcess`. -/
structure IsCoxProcess [Bornology S] (ξ η : Ω → Measure S) (P : Measure Ω) : Prop where
  directing : IsRandomMeasure η P
  measurable : Measurable ξ
  hasCondDistrib : HasCondDistrib ξ η (poissonKernel S) P

/-- [kallenberg2021], before Lemma 15.2: `ξ` is a mixed Poisson process based on the measure `μ` and
the random variable `α ≥ 0`, that is, a Cox process directed by `α μ`. -/
structure IsMixedPoissonProcess [Bornology S] (ξ : Ω → Measure S) (μ : Measure S) (α : Ω → ℝ≥0) (P : Measure Ω) : Prop where
  isBoundedlyFinite : μ.IsBoundedlyFinite
  measurable_mixing : Measurable α
  isCoxProcess : IsCoxProcess ξ (fun ω ↦ (α ω : ℝ≥0∞) • μ) P

/-! #### Binomial processes -/

/-- [kallenberg2021], before Lemma 15.2: the law of the binomial process `∑_{i ≤ n} δ_{σ_i}`, for
`σ_1, …, σ_n` independent with law `μ`. For `n = 0` it is `δ₀`. -/
noncomputable def binomialProcessLaw (μ : Measure S) (n : ℕ) : Measure (Measure S) :=
  (Measure.pi fun _ : Fin n ↦ μ).map fun x ↦ ∑ i, Measure.dirac (x i)

/-- [kallenberg2021], before Lemma 15.2: `ξ` is a binomial process based on the probability measure
`μ` and on `n ∈ ℤ₊`. -/
structure IsBinomialProcess (ξ : Ω → Measure S) (μ : Measure S) (n : ℕ) (P : Measure Ω) : Prop where
  measurable : Measurable ξ
  isProbabilityMeasure : IsProbabilityMeasure μ
  hasLaw : HasLaw ξ (binomialProcessLaw μ n) P

/-- [kallenberg2021], before Lemma 15.2: `ξ` is a mixed binomial process based on the probability
measure `μ` and on the random variable `κ` in `ℤ₊`. Given `κ`, it is a binomial process based on `μ`
and `κ`. The points `σ_i` of the book exist on an extension of the probability space, see
`isMixedBinomialProcess_iff_exists_extension`. -/
structure IsMixedBinomialProcess (ξ : Ω → Measure S) (μ : Measure S) (κ : Ω → ℕ) (P : Measure Ω) : Prop where
  measurable : Measurable ξ
  measurable_mixing : Measurable κ
  isProbabilityMeasure : IsProbabilityMeasure μ
  hasCondDistrib : HasCondDistrib ξ κ (Kernel.ofFunOfCountable (binomialProcessLaw μ)) P

/-! #### Transforms, randomizations, thinnings -/

/-- [kallenberg2021], before Lemma 15.2: the law of `∑_i δ_{τ_i}`, for independent `τ_i` with laws
`ν (s i)`. It is a law on `Measure T`: the sum may have infinite mass on bounded sets. -/
noncomputable def transformLaw {ι : Type*} (s : ι → S) (ν : Kernel S T) : Measure (Measure T) :=
  (Measure.infinitePi fun i ↦ ν (s i)).map fun t : ι → T ↦ Measure.sum fun i ↦ Measure.dirac (t i)

/-- [kallenberg2021], before Lemma 15.2: the characterization of the kernel `μ ↦ P_μ` of the
`ν`-transforms. For a point measure `μ = ∑_i δ_{s_i}`, finite on bounded sets, `κ μ` is the law of
`∑_i δ_{τ_i}`, for independent `τ_i` with laws `ν (s i)`. Elsewhere `κ μ = δ₀`. Nothing is asked on
the masses of the transformed measure. -/
structure IsTransformKernel [Bornology S] (ν : Kernel S T) (κ : Kernel (Measure S) (Measure T)) : Prop where
  isMarkovKernel : IsMarkovKernel κ
  apply_sum_dirac : ∀ (ι : Type) [Countable ι] (s : ι → S), (Measure.sum fun i ↦ Measure.dirac (s i)).IsBoundedlyFinite →
    κ (Measure.sum fun i ↦ Measure.dirac (s i)) = transformLaw s ν
  eq_dirac_zero : ∀ μ : Measure S, ¬ (μ.IsBoundedlyFinite ∧ μ.IsPointMeasure) → κ μ = Measure.dirac 0

open Classical in
/-- [kallenberg2021], before Lemma 15.2: the kernel `μ ↦ P_μ` of the `ν`-transforms. On a localized
Borel space it is the only kernel with `IsTransformKernel ν`, see
`isTransformKernel_transformKernel`. The definition does not depend on this theorem: if there were
no such kernel, the value would be the constant `δ₀`. -/
noncomputable def transformKernel [Bornology S] (ν : Kernel S T) : Kernel (Measure S) (Measure T) :=
  if h : ∃ κ : Kernel (Measure S) (Measure T), IsTransformKernel ν κ then h.choose else Kernel.const _ (Measure.dirac 0)

/-- [kallenberg2021], before Lemma 15.2: `ζ` is a `ν`-transform of the point process `ξ`: each point
`s` of `ξ` is replaced, independently, by a point with law `ν s`. As in the book, `ζ` must be almost
surely finite on bounded sets; this is part of `target`. When this is possible is said in
`exists_extension_isKernelTransform_iff`. The kernel `ν` must be a probability kernel: for other
kernels `transformKernel ν` can be the default value, which has no meaning. -/
structure IsKernelTransform [Bornology S] [Bornology T] (ζ : Ω → Measure T) (ξ : Ω → Measure S) (ν : Kernel S T)
    (P : Measure Ω) : Prop where
  isMarkovKernel : IsMarkovKernel ν
  source : IsPointProcess ξ P
  target : IsPointProcess ζ P
  hasCondDistrib : HasCondDistrib ζ ξ (transformKernel ν) P

/-- [kallenberg2021], before Lemma 15.2: the kernel `s ↦ δ_s ⊗ ρ_s` from `S` to `S × T`, which
attaches to `s` a mark with law `ρ s`. -/
noncomputable def randomizationKernel (ρ : Kernel S T) : Kernel S (S × T) := Kernel.id ×ₖ ρ

/-- [kallenberg2021], before Lemma 15.2: `ζ` is a `ρ`-randomization, or `ρ`-marking, of the point
process `ξ`: a transform for the kernel `s ↦ δ_s ⊗ ρ_s`. The space `S × T` has the product
bornology. -/
abbrev IsRandomization [Bornology S] [Bornology T] (ζ : Ω → Measure (S × T)) (ξ : Ω → Measure S) (ρ : Kernel S T)
    (P : Measure Ω) : Prop :=
  IsKernelTransform ζ ξ (randomizationKernel ρ) P

/-- [kallenberg2021], before Lemma 15.2: a uniform randomization has independent marks with the
uniform law on `[0, 1]`. -/
abbrev IsUniformRandomization [Bornology S] (ζ : Ω → Measure (S × I)) (ξ : Ω → Measure S) (P : Measure Ω) : Prop :=
  IsRandomization ζ ξ (Kernel.const S (volume : Measure I)) P

/-- [kallenberg2021], before Lemma 15.2: the kernel of the `p`-thinnings. The points of a measure
get independent uniform marks in `[0, 1]`; the point `s` is kept if its mark is `< p s`, so with
probability `p s`, and the marks are then forgotten. -/
noncomputable def thinningKernel [Bornology S] (p : S → I) : Kernel (Measure S) (Measure S) :=
  (transformKernel (randomizationKernel (Kernel.const S (volume : Measure I)))).map
    fun μ : Measure (S × I) ↦ (μ.restrict {x | x.2 < p x.1}).map Prod.fst

/-- [kallenberg2021], before Lemma 15.2: `ζ` is a `p`-thinning of the point process `ξ`: each point
`s` of `ξ` is kept with probability `p s`, independently of the others. The book defines this for a
constant `p`, and uses a function `p` in the proof of 15.2 (iv). -/
structure IsThinning [Bornology S] (ζ ξ : Ω → Measure S) (p : S → I) (P : Measure Ω) : Prop where
  source : IsPointProcess ξ P
  measurable_retention : Measurable p
  measurable : Measurable ζ
  hasCondDistrib : HasCondDistrib ζ ξ (thinningKernel p) P

end Definitions

end ProbabilityTheory
