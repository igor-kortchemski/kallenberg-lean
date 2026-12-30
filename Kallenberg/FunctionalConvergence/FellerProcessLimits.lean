/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Internal.FunctionalConvergence.CanonicalPaths
public import Kallenberg.Internal.FunctionalConvergence.CompactProducts
public import Kallenberg.Internal.FunctionalConvergence.CoreFlow
public import Kallenberg.Internal.FunctionalConvergence.EmbeddingLimits
public import Kallenberg.Internal.FunctionalConvergence.EscapingState
public import Kallenberg.Internal.FunctionalConvergence.FellerEquivalence
public import Kallenberg.Internal.FunctionalConvergence.FellerPaths
public import Kallenberg.Internal.FunctionalConvergence.MovingStarts
public import Kallenberg.Internal.FunctionalConvergence.PathLawTransport
public import Kallenberg.Internal.FunctionalConvergence.StoppedDistances
public import Kallenberg.Internal.FunctionalConvergence.TransitionTests

/-! # Convergence of Feller processes

[kallenberg2021], 17.25. -/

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

/-- Check of the two definitions, for `A = S`: for random elements of `S`, convergence in
distribution in `S` and in `S ∪ {∞}` are the same. The limit is in `S`; otherwise only the
convergence in `S ∪ {∞}` makes sense. -/
theorem tendstoInDistribution_coe_onePoint_iff [MeasurableSpace S] [BorelSpace S] {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {Ω' : Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ξ : ∀ i, Ω i → S} {η : Ω' → S} :
    TendstoInDistribution (fun i ω ↦ (ξ i ω : OnePoint S)) l (fun ω ↦ (η ω : OnePoint S)) P P' ↔ TendstoInDistribution ξ l η P P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_coe_onePoint_iff

/-- Check of `FellerPathsTendstoFrom`: it is a property of the canonical laws `P_ν` of the
semigroups. It holds iff `P^n_{ν n} → P_{ν'}` weakly for the Skorohod topology, for all probability
measures `ν n → ν'` on `S ∪ {∞}` carried by the measurable set `A`. In particular it does not depend
on the universes of the sample spaces. -/
theorem fellerPathsTendstoFrom_iff_canonical {Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {Qn : ℕ → Kernel (OnePoint S) (FellerPath S)} {Q : Kernel (OnePoint S) (FellerPath S)} [∀ n, IsMarkovKernel (Qn n)] [IsMarkovKernel Q]
    (hQn : ∀ n, IsFellerFamily (Tn n) (Qn n)) (hQ : IsFellerFamily T Q) {A : Set (OnePoint S)} (hA : MeasurableSet A) :
    FellerPathsTendstoFrom.{u, v, w} A Tn T ↔
      ∀ (ν : ℕ → Measure (OnePoint S)) (ν' : Measure (OnePoint S)) [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ν'],
        (∀ n, ∀ᵐ x ∂ν n, x ∈ A) → (∀ᵐ x ∂ν', x ∈ A) → TendstoInDistribution (fun _ x ↦ x) atTop (fun x ↦ x) ν ν' →
          TendstoInDistribution (fun _ (x : FellerPath S) ↦ (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint S))) atTop
            (fun x : FellerPath S ↦ ⟨x.1, x.2.isCadlag⟩) (fun n ↦ (ν n).bind (Qn n)) (ν'.bind Q) := by
  exact Kallenberg.Internal.FunctionalConvergence.fellerPathsTendstoFrom_iff_canonical hQn hQ hA

end Checks

/-! ### 17.25: convergence of Feller processes -/

section FellerProcesses

variable {S : Type u} [TopologicalSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
  {Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- For [kallenberg2021], Theorem 17.25 (Trotter, Sova, Kurtz, Mackevičius), let `S` be locally
compact, let `T` and `Tn n` be Feller semigroups on `C₀(S)` with generators `A` and `A_n`, and let
`D` be a core for `A`. The following four conditions are equivalent. (i) For every `f ∈ D`, there
are `f_n` in the domain of `A_n` with `f_n → f` and `A_n f_n → A f` in norm. (ii) For every
`f ∈ C₀(S)` and `t > 0`, `Tn n t f → T t f` in norm. (iii) For every `f ∈ C₀(S)`, `Tn n t f → T t f`
in norm uniformly for bounded `t`. (iv) For all Feller processes `X n` and `Z` with semigroups
`Tn n` and `T` and càdlàg paths in `S ∪ {∞}`, convergence `X n 0 → Z 0` in distribution in `S ∪ {∞}`
implies `X n → Z` in distribution for the Skorohod topology. For compact `S`, see
`tfae_tendsto_fellerSemigroup_of_compactSpace`. -/
theorem tfae_tendsto_fellerSemigroup [LocallyCompactSpace S] (hTn : ∀ n, IsFellerSemigroup (Tn n)) (hT : IsFellerSemigroup T)
    {D : Submodule ℝ C₀(S, ℝ)} (hD : (semigroupGenerator T).HasCore D) :
    [LinearPMap.ApproximatedOn (fun n ↦ semigroupGenerator (Tn n)) (semigroupGenerator T) D,
      ∀ t, 0 < t → ∀ f, Tendsto (fun n ↦ Tn n t f) atTop (𝓝 (T t f)),
      ∀ f u, TendstoUniformlyOn (fun n t ↦ Tn n t f) (fun t ↦ T t f) atTop (Set.Iic u),
      FellerPathsTendstoFrom.{u, v, w} Set.univ Tn T].TFAE := by
  exact Kallenberg.Internal.FunctionalConvergence.tfae_tendsto_fellerSemigroup hTn hT hD

/-- For [kallenberg2021], Theorem 17.25, let `S` be compact, let `T` and `Tn n` be Feller semigroups
on `C₀(S)`, and let `D` be a core for the generator of `T`. The generator approximation on `D`, norm
convergence at each positive time, and norm convergence uniformly on bounded time intervals from
`tfae_tendsto_fellerSemigroup` are equivalent to each of two path convergence conditions. One
concerns processes started almost surely in `S`, with initial laws converging in `S`. The other
allows processes started anywhere in `S ∪ {∞}`, with initial laws converging in `S ∪ {∞}`. In both
cases the paths take values in `S ∪ {∞}` and convergence is in distribution for the Skorohod
topology. The semigroups can lose mass. -/
theorem tfae_tendsto_fellerSemigroup_of_compactSpace [CompactSpace S] (hTn : ∀ n, IsFellerSemigroup (Tn n)) (hT : IsFellerSemigroup T)
    {D : Submodule ℝ C₀(S, ℝ)} (hD : (semigroupGenerator T).HasCore D) :
    [LinearPMap.ApproximatedOn (fun n ↦ semigroupGenerator (Tn n)) (semigroupGenerator T) D,
      ∀ t, 0 < t → ∀ f, Tendsto (fun n ↦ Tn n t f) atTop (𝓝 (T t f)),
      ∀ f u, TendstoUniformlyOn (fun n t ↦ Tn n t f) (fun t ↦ T t f) atTop (Set.Iic u),
      FellerPathsTendstoFrom.{u, v, w} (Set.range ((↑) : S → OnePoint S)) Tn T,
      FellerPathsTendstoFrom.{u, v, w} Set.univ Tn T].TFAE := by
  exact Kallenberg.Internal.FunctionalConvergence.tfae_tendsto_fellerSemigroup_of_compactSpace hTn hT hD

/-- For the implication (i) ⇒ (iv) in [kallenberg2021], Theorem 17.25, suppose `S` is locally
compact and the generators of `Tn n` approximate the generator of `T` on a core `D` as in (i). Then
`FellerPathsTendstoFrom A Tn T` holds for every set `A` in `S ∪ {∞}`. In particular, it holds for
processes started in `S`, with initial laws converging in `S`. The Feller semigroup requirements on
`T` and `Tn n` come from the Feller process assumptions in the path convergence condition. Under
those requirements, `tfae_tendsto_fellerSemigroup` also gives the implication from (ii) or (iii). -/
theorem fellerPathsTendstoFrom_of_approximatedOn [LocallyCompactSpace S] {D : Submodule ℝ C₀(S, ℝ)}
    (hD : (semigroupGenerator T).HasCore D)
    (h : LinearPMap.ApproximatedOn (fun n ↦ semigroupGenerator (Tn n)) (semigroupGenerator T) D) (A : Set (OnePoint S)) :
    FellerPathsTendstoFrom.{u, v, w} A Tn T := by
  exact Kallenberg.Internal.FunctionalConvergence.fellerPathsTendstoFrom_of_approximatedOn hD h A

/-- For the path convergence in [kallenberg2021], Theorem 17.25 (iv), let `T` and `Tn n` be Feller
semigroups on `C₀(S)` for locally compact `S`. If the path convergence condition holds for processes
started in `S`, then for every `f ∈ C₀(S)`, `Tn n t f (x) → T t f (x)` uniformly for `(t, x)` in
compact subsets of `ℝ₊ × S`. The convergence need not be uniform on `S`, as illustrated by
`exists_fellerPathsTendstoFrom_range_and_not_tendsto`. -/
theorem tendstoLocallyUniformly_of_fellerPathsTendstoFrom [LocallyCompactSpace S] (hTn : ∀ n, IsFellerSemigroup (Tn n))
    (hT : IsFellerSemigroup T) (h : FellerPathsTendstoFrom.{u, v, w} (Set.range ((↑) : S → OnePoint S)) Tn T) (f : C₀(S, ℝ)) :
    TendstoLocallyUniformly (fun n (p : ℝ≥0 × S) ↦ Tn n p.1 f p.2) (fun p ↦ T p.1 f p.2) atTop := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoLocallyUniformly_of_fellerPathsTendstoFrom hTn hT h f

/-- A counterexample for the reading of [kallenberg2021], Theorem 17.25, in which path convergence
tested on initial laws in `S` implies semigroup convergence in norm. On `S = ℕ`, let the `n`-th
process wait at `n` for an exponential time of rate `1` and then jump to `0`, with every other state
absorbing. The limiting process is constant in time. When the initial laws converge in `ℕ`, the
probability of starting at `n` tends to `0` and the paths converge in distribution for the Skorohod
topology. For `f = 1_{0}` and `n ≥ 1`, `‖Tn n t f - f‖ = 1 - e^{-t}`, so norm convergence fails for
every `t > 0`. -/
theorem exists_fellerPathsTendstoFrom_range_and_not_tendsto [MeasurableSpace (OnePoint ℕ)] [BorelSpace (OnePoint ℕ)] :
    ∃ Tn : ℕ → ℝ≥0 → C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ),
      (∀ n t f k, Tn n t f k = if k = n then Real.exp (-t) * f n + (1 - Real.exp (-t)) * f 0 else f k) ∧
        (∀ n, IsFellerSemigroup (Tn n)) ∧ IsFellerSemigroup (fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) ∧
          FellerPathsTendstoFrom.{0, v, w} (Set.range ((↑) : ℕ → OnePoint ℕ)) Tn (fun _ ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) ∧
            ∃ f : C₀(ℕ, ℝ), ∀ t, 0 < t → ¬ Tendsto (fun n ↦ Tn n t f) atTop (𝓝 f) := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_fellerPathsTendstoFrom_range_and_not_tendsto

end FellerProcesses

end Kallenberg
