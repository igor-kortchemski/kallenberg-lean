/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Internal.FunctionalConvergence.ChainModels
public import Kallenberg.Internal.FunctionalConvergence.ChainPaths
public import Kallenberg.Internal.FunctionalConvergence.ChainStarts
public import Kallenberg.Internal.FunctionalConvergence.EscapingChain
public import Kallenberg.Internal.FunctionalConvergence.KernelEquivalence
public import Kallenberg.Internal.FunctionalConvergence.MeshAverage
public import Kallenberg.Internal.FunctionalConvergence.MeshFlow
public import Kallenberg.Internal.FunctionalConvergence.OperatorEquivalence
public import Kallenberg.Internal.FunctionalConvergence.PoissonClock
public import Kallenberg.Internal.FunctionalConvergence.RationalShift

/-! # Approximation of Feller processes by Markov chains

[kallenberg2021], 17.28. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v w

/-! ### Definitions: convergence of the paths for all convergent initial laws -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)]

/-- Check of `MarkovChainPathsTendstoFrom`: for a measurable set `A`, it is a property of the path
laws of the chains and of the canonical laws of the semigroup. -/
theorem markovChainPathsTendstoFrom_iff_canonical [MeasurableSpace S] [BorelSpace S] {κ : ℕ → Kernel S S} [∀ n, IsMarkovKernel (κ n)]
    {h : ℕ → ℝ≥0} {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)} [IsMarkovKernel Q] (hQ : IsFellerFamily T Q)
    {A : Set (OnePoint S)} (hA : MeasurableSet A) {X : ℕ → (ℕ → S) → CadlagMap ℝ≥0 (OnePoint S)}
    (hX : ∀ n y t, X n y t = (y ⌊t / h n⌋₊ : OnePoint S)) :
    MarkovChainPathsTendstoFrom.{u, v, w} A κ h T ↔
      ∀ (ν : ℕ → Measure S) (ν' : Measure (OnePoint S)) [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ν'],
        (∀ᵐ x ∂ν', x ∈ A) → TendstoInDistribution (fun _ (x : S) ↦ (x : OnePoint S)) atTop (fun x ↦ x) ν ν' →
          TendstoInDistribution X atTop (fun x : FellerPath S ↦ (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint S)))
            (fun n ↦ (ν n).bind (κ n).pathKernel) (ν'.bind Q) := by
  exact Kallenberg.Internal.FunctionalConvergence.markovChainPathsTendstoFrom_iff_canonical hQ hA hX

/-- Check of `MarkovChainPathsTendstoFrom`: for every sequence `y` and every `h ≥ 0`, the path
`t ↦ y [t / h]` is right-continuous with left limits. So the processes `X n` of the definition
exist, for all chains. -/
theorem isCadlag_comp_floor_div {E : Type*} [TopologicalSpace E] (y : ℕ → E) (h : ℝ≥0) : IsCadlag fun t : ℝ≥0 ↦ y ⌊t / h⌋₊ := by
  exact Kallenberg.Internal.FunctionalConvergence.isCadlag_comp_floor_div y h

end Checks

/-! ### 17.28: approximation of Feller processes by Markov chains -/

section MarkovChains

variable {S : Type u} [TopologicalSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {κ : ℕ → Kernel S S} {h : ℕ → ℝ≥0}
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- For [kallenberg2021], Theorem 17.28, let `κ n` be probability kernels on a locally compact space
`S` whose transition operators act on `C₀(S)` as bounded operators `U n`. Let `h n > 0` with
`h n → 0`, let `T` be a Feller semigroup with generator `A`, and let `D` be a core for `A`. Write
`A_n = (h n)⁻¹ (U n - I)` on `C₀(S)`. The following four conditions are equivalent. (i) For every
`f ∈ D` there are `f_n ∈ C₀(S)` with `f_n → f` and `A_n f_n → A f` in norm. (ii) For every
`f ∈ C₀(S)` and `t > 0`, `(U n)^⌊t / h n⌋ f → T t f` in norm. (iii) For every `f ∈ C₀(S)`, the same
norm convergence holds uniformly for `t` in bounded intervals of `ℝ≥0`. (iv) For all Markov chains
`Y n` in `S` with one-step kernels `κ n` and all Feller processes `Z` with semigroup `T` and càdlàg
paths in `S ∪ {∞}`, if `Y n 0 → Z 0` in distribution in `S ∪ {∞}`, then `t ↦ Y n ⌊t / h n⌋`
converges to `Z` in distribution for the Skorohod topology. For bounded measurable approximants, see
`tfae_tendsto_markovChain_of_kernel`. For counterexamples involving continuous approximants without
preservation of `C₀(S)` or restricting the limiting initial law to `S`, see
`exists_tendsto_markovChain_and_not_approximated` and
`exists_markovChainPathsTendstoFrom_range_and_not_tendsto`, respectively. -/
theorem tfae_tendsto_markovChain [LocallyCompactSpace S] [∀ n, IsMarkovKernel (κ n)] {U : ℕ → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hU : ∀ n f x, U n f x = (κ n).transitionOp f x) (hpos : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (hT : IsFellerSemigroup T)
    {D : Submodule ℝ C₀(S, ℝ)} (hD : (semigroupGenerator T).HasCore D) :
    [LinearPMap.ApproximatedOn (fun n ↦ (((h n : ℝ)⁻¹ • (U n - ContinuousLinearMap.id ℝ C₀(S, ℝ)) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) :
        C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤) (semigroupGenerator T) D,
      ∀ t, 0 < t → ∀ f, Tendsto (fun n ↦ (U n ^ ⌊t / h n⌋₊) f) atTop (𝓝 (T t f)),
      ∀ f u, TendstoUniformlyOn (fun n t ↦ (U n ^ ⌊t / h n⌋₊) f) (fun t ↦ T t f) atTop (Set.Iic u),
      MarkovChainPathsTendstoFrom.{u, v, w} Set.univ κ h T].TFAE := by
  exact Kallenberg.Internal.FunctionalConvergence.tfae_tendsto_markovChain hU hpos hh hT hD

/-- For [kallenberg2021], Theorem 17.28, suppose `S` is compact and the transition operators of the
probability kernels `κ n` map `C(S)` into itself. Under the step-size, semigroup and core hypotheses
of `tfae_tendsto_markovChain`, its four conditions are equivalent to the path convergence condition
for limits started almost surely in `S`. Thus either this condition or the one allowing limiting
initial laws on `S ∪ {∞}` can be used in the equivalence. -/
theorem tfae_tendsto_markovChain_of_compactSpace [CompactSpace S] [∀ n, IsMarkovKernel (κ n)] {U : ℕ → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hU : ∀ n f x, U n f x = (κ n).transitionOp f x) (hpos : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (hT : IsFellerSemigroup T)
    {D : Submodule ℝ C₀(S, ℝ)} (hD : (semigroupGenerator T).HasCore D) :
    [LinearPMap.ApproximatedOn (fun n ↦ (((h n : ℝ)⁻¹ • (U n - ContinuousLinearMap.id ℝ C₀(S, ℝ)) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) :
        C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤) (semigroupGenerator T) D,
      ∀ t, 0 < t → ∀ f, Tendsto (fun n ↦ (U n ^ ⌊t / h n⌋₊) f) atTop (𝓝 (T t f)),
      ∀ f u, TendstoUniformlyOn (fun n t ↦ (U n ^ ⌊t / h n⌋₊) f) (fun t ↦ T t f) atTop (Set.Iic u),
      MarkovChainPathsTendstoFrom.{u, v, w} (Set.range ((↑) : S → OnePoint S)) κ h T,
      MarkovChainPathsTendstoFrom.{u, v, w} Set.univ κ h T].TFAE := by
  exact Kallenberg.Internal.FunctionalConvergence.tfae_tendsto_markovChain_of_compactSpace hU hpos hh hT hD

/-- For [kallenberg2021], Theorem 17.28, let `κ n` be probability kernels on a locally compact
second countable Hausdorff space `S`, let `h n > 0` with `h n → 0`, and let `T` be a Feller
semigroup with generator `A` and core `D`. Conditions (i)–(iv) of `tfae_tendsto_markovChain` are
equivalent in the following form. In (i), for each `f ∈ D` the approximants `f_n` are bounded
measurable functions, and both `f_n → f` and `(h n)⁻¹ ((κ n).transitionOp f_n - f_n) → A f` are
uniform on `S`. In (ii) and (iii), use the transition operators of the powers of `κ n` and take
convergence uniformly on `S`, also uniformly for bounded times in (iii). In (iv), the limiting
initial law may charge `∞`. For chains on a subset of `S`, such as a lattice, applying this theorem
requires extending the kernels to all of `S` and establishing the uniform estimates on all of `S`.
-/
theorem tfae_tendsto_markovChain_of_kernel [LocallyCompactSpace S] [∀ n, IsMarkovKernel (κ n)] (hpos : ∀ n, 0 < h n)
    (hh : Tendsto h atTop (𝓝 0)) (hT : IsFellerSemigroup T) {D : Submodule ℝ C₀(S, ℝ)} (hD : (semigroupGenerator T).HasCore D) :
    [∀ f : (semigroupGenerator T).domain, (f : C₀(S, ℝ)) ∈ D → ∃ g : ℕ → S → ℝ, (∀ n, Measurable (g n) ∧ ∃ C, ∀ x, |g n x| ≤ C) ∧
        TendstoUniformly g (f : C₀(S, ℝ)) atTop ∧
          TendstoUniformly (fun n x ↦ (h n : ℝ)⁻¹ * ((κ n).transitionOp (g n) x - g n x)) (semigroupGenerator T f) atTop,
      ∀ t, 0 < t → ∀ f : C₀(S, ℝ), TendstoUniformly (fun n ↦ (κ n ^ ⌊t / h n⌋₊).transitionOp f) (T t f) atTop,
      ∀ (f : C₀(S, ℝ)) (u : ℝ≥0), TendstoUniformlyOn (fun n (p : ℝ≥0 × S) ↦ (κ n ^ ⌊p.1 / h n⌋₊).transitionOp f p.2) (fun p ↦ T p.1 f p.2)
        atTop (Set.Iic u ×ˢ Set.univ),
      MarkovChainPathsTendstoFrom.{u, v, w} Set.univ κ h T].TFAE := by
  exact Kallenberg.Internal.FunctionalConvergence.tfae_tendsto_markovChain_of_kernel hpos hh hT hD

/-- For [kallenberg2021], Theorem 17.28, (ii) ⇒ (iv), let `S` be locally compact and let `h n > 0`
with `h n → 0`. If the transition operators of `κ n ^ ⌊t / h n⌋` converge to `T t` on each
`f ∈ C₀(S)` uniformly on `S` for every `t > 0`, then the path convergence condition holds for limits
started almost surely in any set `A ⊆ S ∪ {∞}`. It is not needed that the transition operators
preserve `C₀(S)`. The requirements that `T` be a Feller semigroup and `κ n` be probability kernels
are part of the conditions on the processes in (iv). -/
theorem markovChainPathsTendstoFrom_of_tendstoUniformly [LocallyCompactSpace S] (hpos : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hconv : ∀ t, 0 < t → ∀ f : C₀(S, ℝ), TendstoUniformly (fun n ↦ (κ n ^ ⌊t / h n⌋₊).transitionOp f) (T t f) atTop) (A : Set (OnePoint S)) :
    MarkovChainPathsTendstoFrom.{u, v, w} A κ h T := by
  exact Kallenberg.Internal.FunctionalConvergence.markovChainPathsTendstoFrom_of_tendstoUniformly hpos hh hconv A

/-- For [kallenberg2021], Theorem 17.28, suppose the path convergence condition (iv) holds for
limits started almost surely in `S`, where `S` is locally compact. For probability kernels `κ n` and
a Feller semigroup `T`, this implies that `(κ n)^[t / h n] f (x) → T t f (x)` uniformly for `(t, x)`
in compact subsets of `ℝ≥0 × S`, for every `f ∈ C₀(S)`. It is not needed that `h n > 0` or that
`h n → 0`. -/
theorem tendstoLocallyUniformly_of_markovChainPathsTendstoFrom [LocallyCompactSpace S] [∀ n, IsMarkovKernel (κ n)]
    (hT : IsFellerSemigroup T) (hconv : MarkovChainPathsTendstoFrom.{u, v, w} (Set.range ((↑) : S → OnePoint S)) κ h T) (f : C₀(S, ℝ)) :
    TendstoLocallyUniformly (fun n (p : ℝ≥0 × S) ↦ (κ n ^ ⌊p.1 / h n⌋₊).transitionOp f p.2) (fun p ↦ T p.1 f p.2) atTop := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoLocallyUniformly_of_markovChainPathsTendstoFrom hT hconv f

end MarkovChains

/-- A counterexample for the reading of [kallenberg2021], Theorem 17.28, in which (iv) for limits
started in `S` implies (ii), even with transition operators preserving `C₀(S)`. On `S = ℕ`, with
`h n = 1 / (n + 1)`, the `n`-th chain jumps from state `n` to `0` with probability `1 / (n + 1)` at
each step from `n` and stays at `n` otherwise. Every other state is absorbing. The limiting
semigroup is the identity, and (iv) holds for limits started almost surely in `ℕ`. For `f = 1_{0}`
and every `t > 0`, the value of `(U n)^⌊t / h n⌋ f` at state `n` tends to `1 - e^{-t}`, whereas `f`
vanishes at those states for `n ≥ 1`. Thus the sampled operators do not converge to the identity in
the uniform norm on this test function. -/
theorem exists_markovChainPathsTendstoFrom_range_and_not_tendsto [MeasurableSpace (OnePoint ℕ)] [BorelSpace (OnePoint ℕ)] :
    ∃ (κ : ℕ → Kernel ℕ ℕ) (U : ℕ → C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ)),
      (∀ n k, κ n k = if k = n then ENNReal.ofReal (1 / (n + 1)) • Measure.dirac 0 + ENNReal.ofReal (n / (n + 1)) • Measure.dirac n
        else Measure.dirac k) ∧
        (∀ n, IsMarkovKernel (κ n)) ∧ (∀ n f k, U n f k = (κ n).transitionOp f k) ∧
          MarkovChainPathsTendstoFrom.{0, v, w} (Set.range ((↑) : ℕ → OnePoint ℕ)) κ (fun n ↦ 1 / (n + 1))
            (fun _ ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) ∧
            ∃ f : C₀(ℕ, ℝ), ∀ t : ℝ≥0, 0 < t → ¬ Tendsto (fun n : ℕ ↦ (U n ^ ⌊t / (1 / (n + 1) : ℝ≥0)⌋₊) f) atTop (𝓝 f) := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_markovChainPathsTendstoFrom_range_and_not_tendsto

open scoped Classical in
/-- A counterexample for the reading of [kallenberg2021], Theorem 17.28, in which (ii) implies (i)
with approximants in `C₀(S)` without preservation of `C₀(S)` by the transition operators. On
`S = ℝ`, with `h n = 1 / (n + 1)²`, let the `n`-th chain go from `x` to `x + √2 / (n + 1)` if `x` is
rational and stay at `x` otherwise. A chain moves at most once, so for each `f ∈ C₀(ℝ)` the sampled
transition operators applied to `f` converge uniformly to `f` at every `t ≥ 0`. The identity
semigroup has generator `0`. If `f_n ∈ C₀(ℝ)`, `f_n → f` and `(h n)⁻¹ (U n f_n - f_n) → 0`
uniformly, where `U n` is the transition operator on bounded measurable functions, then by
continuity `f_n` varies by `o(1 / (n + 1)²)` uniformly over pairs of points at distance
`√2 / (n + 1)`. It follows that `f` is constant, hence `0`. -/
theorem exists_tendsto_markovChain_and_not_approximated :
    ∃ κ : ℕ → Kernel ℝ ℝ, (∀ n x, κ n x = Measure.dirac (if x ∈ Set.range ((↑) : ℚ → ℝ) then x + √2 / (n + 1) else x)) ∧
      (∀ (t : ℝ≥0) (f : C₀(ℝ, ℝ)), TendstoUniformly (fun n : ℕ ↦ (κ n ^ ⌊t / (1 / (n + 1) ^ 2 : ℝ≥0)⌋₊).transitionOp f) f atTop) ∧
        ∀ f : C₀(ℝ, ℝ), f ≠ 0 → ¬ ∃ g : ℕ → C₀(ℝ, ℝ), Tendsto g atTop (𝓝 f) ∧
          TendstoUniformly (fun (n : ℕ) x ↦ ((1 / (n + 1) ^ 2 : ℝ))⁻¹ * ((κ n).transitionOp (g n) x - g n x)) (fun _ ↦ 0) atTop := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_tendsto_markovChain_and_not_approximated

end Kallenberg
