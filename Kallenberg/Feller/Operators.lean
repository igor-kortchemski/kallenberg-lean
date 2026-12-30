/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.TransitionOperatorChecks
public import Kallenberg.Internal.Feller.SemigroupChecks
public import Kallenberg.Internal.Feller.UniformKillingSemigroup
public import Kallenberg.Internal.Feller.TranslationSemigroup
public import Kallenberg.Internal.Feller.ConservativeKernelChecks

/-! # Transition operators and semigroup checks

[kallenberg2021], 17.1 to 17.3, 17.11, 17.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg

/-! ### Checks of the definitions -/

section OperatorChecks

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], before Lemma 17.1: the transition operator of a probability kernel maps
bounded, measurable functions to measurable functions, and `0 ≤ f ≤ 1` implies `0 ≤ T f ≤ 1`. -/
theorem transitionOp_measurable_and_mem_Icc (κ : Kernel S S) [IsMarkovKernel κ] {f : S → ℝ} (hf : Measurable f) :
    ((∃ C, ∀ x, |f x| ≤ C) → Measurable (κ.transitionOp f)) ∧
      ((∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ x, 0 ≤ κ.transitionOp f x ∧ κ.transitionOp f x ≤ 1) := by
  exact Kallenberg.Internal.Feller.transitionOp_measurable_and_mem_Icc κ hf

/-- [kallenberg2021], before Lemma 17.1: for functions with values in `[0, ∞]`, `T f` is measurable.
On bounded, measurable functions `f ≥ 0` the two versions of the transition operator agree. -/
theorem transitionOpENNReal_measurable_and_eq (κ : Kernel S S) [IsMarkovKernel κ] :
    (∀ f : S → ℝ≥0∞, Measurable f → Measurable (κ.transitionOpENNReal f)) ∧
      ∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → (∀ x, 0 ≤ f x) → ∀ x,
        κ.transitionOpENNReal (fun y ↦ ENNReal.ofReal (f y)) x = ENNReal.ofReal (κ.transitionOp f x) := by
  exact Kallenberg.Internal.Feller.transitionOpENNReal_measurable_and_eq κ

/-- [kallenberg2021], before Lemma 17.1: the kernel `μ(x, ·) = δ_x` corresponds to the identity
operator. -/
theorem transitionOp_id {f : S → ℝ} (hf : Measurable f) : (Kernel.id : Kernel S S).transitionOp f = f := by
  exact Kallenberg.Internal.Feller.transitionOp_id hf

/-- Check of `boundedMeasurable`: its elements are the bounded, measurable functions, and the norm
is the least bound of `|f|`. -/
theorem boundedMeasurable_spec :
    (∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → ∃! F : boundedMeasurable S, ∀ x, F.1 x = f x) ∧
      ∀ F : boundedMeasurable S, Measurable (fun x ↦ F.1 x) ∧
        ∀ C : ℝ, 0 ≤ C → (‖F‖ ≤ C ↔ ∀ x, |F.1 x| ≤ C) := by
  exact Kallenberg.Internal.Feller.boundedMeasurable_spec

end OperatorChecks

section FellerChecks

variable {S : Type*} [TopologicalSpace S] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- Check of `IsFellerSemigroup`: for an operator on `C₀(S)`, to be positive and a contraction means
that `0 ≤ f ≤ 1` implies `0 ≤ U f ≤ 1`, which is the book's definition of a positive contraction. -/
theorem positive_contraction_iff (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) :
    ((∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) ∧ ‖U‖ ≤ 1) ↔
      ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ x, 0 ≤ U f x ∧ U f x ≤ 1 := by
  exact Kallenberg.Internal.Feller.positive_contraction_iff U

/-- [kallenberg2021], before Lemma 17.3: if `S` is compact, a Feller semigroup is conservative iff
`T_t 1 = 1` for all `t`. -/
theorem isConservativeSemigroup_iff_map_one [CompactSpace S] (hT : IsFellerSemigroup T) :
    IsConservativeSemigroup T ↔ ∀ t (f : C₀(S, ℝ)), (∀ x, f x = 1) → ∀ x, T t f x = 1 := by
  exact Kallenberg.Internal.Feller.isConservativeSemigroup_iff_map_one hT

/-- Check of `semigroupGenerator`: `f` is in the domain and `A f = g` iff `h⁻¹ (T_h f - f) → g` in
norm as `h ↓ 0`. -/
theorem mem_graph_semigroupGenerator_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : ℝ≥0 → E →L[ℝ] E) (f g : E) :
    (f, g) ∈ (semigroupGenerator U).graph ↔ Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ • (U h f - f)) (𝓝[>] 0) (𝓝 g) := by
  exact Kallenberg.Internal.Feller.mem_graph_semigroupGenerator_iff U f g

/-- Check of `expSemigroup`: on a Banach space, `e^{t A} = ∑_n (t^n / n!) A^n`, with convergence in
the operator norm. -/
theorem hasSum_expSemigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E) (t : ℝ≥0) :
    HasSum (fun n : ℕ ↦ ((t : ℝ) ^ n / n.factorial) • A ^ n) (expSemigroup A t) := by
  exact Kallenberg.Internal.Feller.hasSum_expSemigroup A t

/-- Check: uniform killing `T_t = e^{-c t} I` is a Feller semigroup, with resolvents
`R_λ = (λ + c)⁻¹ I`, and its generator is `-c I` on the whole space. -/
theorem uniformKilling_spec (c : ℝ≥0) :
    IsFellerSemigroup (uniformKilling S c) ∧
      (∀ lam : ℝ, 0 < lam →
        fellerResolvent (uniformKilling S c) lam = (lam + c)⁻¹ • ContinuousLinearMap.id ℝ C₀(S, ℝ)) ∧
      semigroupGenerator (uniformKilling S c) = ((-(c : ℝ)) • LinearMap.id : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤ := by
  exact Kallenberg.Internal.Feller.uniformKilling_spec c

/-- Check: the identity semigroup has generator `0`, with the whole space as domain. -/
theorem semigroupGenerator_id : semigroupGenerator (fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(S, ℝ)) = 0 := by
  exact Kallenberg.Internal.Feller.semigroupGenerator_id

variable [LocallyCompactSpace S] [T2Space S]

/-- Check of `IsConservativeSemigroup`: if `S` is not empty, uniform killing at rate `c` is
conservative iff `c = 0`. -/
theorem isConservativeSemigroup_uniformKilling_iff [Nonempty S] (c : ℝ≥0) :
    IsConservativeSemigroup (uniformKilling S c) ↔ c = 0 := by
  exact Kallenberg.Internal.Feller.isConservativeSemigroup_uniformKilling_iff c

/-- Check of `PositiveMaximumPrinciple`: if `S` is not empty, a multiple `c I` of the identity
satisfies the positive-maximum principle iff `c ≤ 0`. -/
theorem positiveMaximumPrinciple_smul_id_iff [Nonempty S] (c : ℝ) :
    ((c • LinearMap.id : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤).PositiveMaximumPrinciple ↔ c ≤ 0 := by
  exact Kallenberg.Internal.Feller.positiveMaximumPrinciple_smul_id_iff c

variable [SecondCountableTopology S]

/-- Check of `IsConservativeSemigroup`: a Feller semigroup is conservative iff it is given by a
transition semigroup of probability kernels on `S` itself, without an added point. -/
theorem isConservativeSemigroup_iff_exists_kernel [MeasurableSpace S] [BorelSpace S] (hT : IsFellerSemigroup T) :
    IsConservativeSemigroup T ↔ ∃ μ : ℝ≥0 → Kernel S S, Kernel.IsTransitionSemigroup μ ∧
      ∀ t (f : C₀(S, ℝ)) (x : S), T t f x = (μ t).transitionOp f x := by
  exact Kallenberg.Internal.Feller.isConservativeSemigroup_iff_exists_kernel hT

variable [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- Check of `IsConservativeSemigroup`: if `T` has the transition kernels `μ_t` on `S ∪ {∞}`, it is
conservative iff no mass goes from `S` to the added point `∞`. -/
theorem isConservativeSemigroup_iff_measure_infty {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} (hμ : HasFellerKernels T μ) :
    IsConservativeSemigroup T ↔ ∀ t (x : S), μ t x {OnePoint.infty} = 0 := by
  exact Kallenberg.Internal.Feller.isConservativeSemigroup_iff_measure_infty hμ

/-- Check of `HasFellerKernels`: uniform killing at rate `c` has transition kernels on `S ∪ {∞}`,
and they are `μ_t(x, ·) = e^{-c t} δ_x + (1 - e^{-c t}) δ_∞`. -/
theorem hasFellerKernels_uniformKilling_iff (c : ℝ≥0) :
    (∃ μ, HasFellerKernels (uniformKilling S c) μ) ∧
      ∀ μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S), HasFellerKernels (uniformKilling S c) μ ↔
        ∀ t x, μ t x = ENNReal.ofReal (Real.exp (-(c * t))) • Measure.dirac x +
          ENNReal.ofReal (1 - Real.exp (-(c * t))) • Measure.dirac OnePoint.infty := by
  exact Kallenberg.Internal.Feller.hasFellerKernels_uniformKilling_iff c

end FellerChecks

/-- Check of `IsFellerSemigroup` and `semigroupGenerator`: the translations `T_t f (x) = f(x + t)`
of `ℝ` form a conservative Feller semigroup. Its generator is `f ↦ f'`, and the domain is the set of
all differentiable `f ∈ C₀(ℝ)` with `f' ∈ C₀(ℝ)`. -/
theorem exists_translation_semigroup :
    ∃ T : ℝ≥0 → C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ), (∀ t f x, T t f x = f (x + t)) ∧ IsFellerSemigroup T ∧ IsConservativeSemigroup T ∧
      ∀ f g : C₀(ℝ, ℝ), (f, g) ∈ (semigroupGenerator T).graph ↔ ∀ x, HasDerivAt f (g x) x := by
  exact Kallenberg.Internal.Feller.exists_translation_semigroup

end Kallenberg

