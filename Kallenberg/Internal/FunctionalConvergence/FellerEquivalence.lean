/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Internal.FunctionalConvergence.CoreFlow
public import Kallenberg.Internal.FunctionalConvergence.FellerPaths
public import Kallenberg.Internal.FunctionalConvergence.MovingStarts
import Kallenberg.Internal.LimitTheorems.WeakConvergence
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Auxiliary results

The equivalences for Feller processes, on a compact space and on its compactification.

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.FellerProcessLimits`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v w

namespace Kallenberg.Internal.FunctionalConvergence

variable {S : Type u} [TopologicalSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
  {Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- Strong convergence of the semigroups at positive times follows from path convergence for all
convergent initial laws on `S ∪ {∞}`. -/
private lemma tendsto_of_fellerPathsTendstoFrom_univ [LocallyCompactSpace S]
    (hTn : ∀ n, IsFellerSemigroup (Tn n)) (hT : IsFellerSemigroup T)
    (h : FellerPathsTendstoFrom.{u, v, w} Set.univ Tn T) :
    ∀ t, ∀ f, Tendsto (fun n ↦ Tn n t f) atTop (𝓝 (T t f)) := by
  intro t f
  have : SecondCountableTopology (OnePoint S) :=
    Kallenberg.Internal.Measure.secondCountableTopology_onePoint S
  rw [ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly]
  have hloc : TendstoLocallyUniformly
      (fun n (x : OnePoint S) ↦ (Tn n t f).toOnePoint x)
      (fun x : OnePoint S ↦ (T t f).toOnePoint x) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_tendsto]
    intro z
    have hdiag : Tendsto (fun p : ℕ × OnePoint S ↦ (Tn p.1 t f).toOnePoint p.2)
        (atTop ×ˢ 𝓝 z) (𝓝 ((T t f).toOnePoint z)) := by
      refine Kallenberg.Internal.LimitTheorems.tendsto_uncurry_of_diagonal
        (fun n (x : OnePoint S) ↦ (Tn n t f).toOnePoint x) z ((T t f).toOnePoint z) ?_
      intro s hs
      simpa only [ZeroAtInftyContinuousMap.toOnePoint_coe] using
        MovingStarts.diagonal hTn hT MeasurableSet.univ h (x := s) (z := z) hs
          (fun _ ↦ trivial) trivial (r := fun _ ↦ t) tendsto_const_nhds f
    have hcont : Continuous (fun x : OnePoint S ↦ (T t f).toOnePoint x) :=
      (T t f).toOnePoint.continuous
    exact (((hcont.tendsto z).comp tendsto_snd).prodMk_nhds hdiag).mono_right (nhds_le_uniformity _)
  have huni : TendstoUniformly (fun n (x : OnePoint S) ↦ (Tn n t f).toOnePoint x)
      (fun x : OnePoint S ↦ (T t f).toOnePoint x) atTop :=
    tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp hloc
  have huniS := huni.comp ((↑) : S → OnePoint S)
  simpa only [ZeroAtInftyContinuousMap.toOnePoint_coe, Function.comp_def] using huniS

/-- Strong convergence of the semigroups at positive times follows from path convergence for initial
laws converging in a compact space `S`. -/
private lemma tendsto_of_fellerPathsTendstoFrom_range [CompactSpace S]
    (hTn : ∀ n, IsFellerSemigroup (Tn n)) (hT : IsFellerSemigroup T)
    (h : FellerPathsTendstoFrom.{u, v, w} (Set.range ((↑) : S → OnePoint S)) Tn T) :
    ∀ t, ∀ f, Tendsto (fun n ↦ Tn n t f) atTop (𝓝 (T t f)) := by
  intro t f
  rw [ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly]
  have hloc : TendstoLocallyUniformly
      (fun n (x : S) ↦ Tn n t f x)
      (fun x : S ↦ T t f x) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_tendsto]
    intro z
    have hdiag : Tendsto (fun p : ℕ × S ↦ Tn p.1 t f p.2) (atTop ×ˢ 𝓝 z) (𝓝 (T t f z)) := by
      refine Kallenberg.Internal.LimitTheorems.tendsto_uncurry_of_diagonal
        (fun n (x : S) ↦ Tn n t f x) z (T t f z) ?_
      intro s hs
      simpa only [ZeroAtInftyContinuousMap.toOnePoint_coe] using
        MovingStarts.diagonal hTn hT OnePoint.isOpen_range_coe.measurableSet h
          (x := fun n ↦ (s n : OnePoint S)) (z := (z : OnePoint S))
          (OnePoint.continuous_coe.tendsto z |>.comp hs) (fun n ↦ ⟨s n, rfl⟩) ⟨z, rfl⟩
          (r := fun _ ↦ t) tendsto_const_nhds f
    have hcont : Continuous (fun x : S ↦ T t f x) := (T t f).continuous
    exact (((hcont.tendsto z).comp tendsto_snd).prodMk_nhds hdiag).mono_right (nhds_le_uniformity _)
  exact tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp hloc

/-- Path convergence for initial laws in a smaller set follows from path convergence for initial
laws in a larger set. -/
private lemma fellerPathsTendstoFrom_of_subset [LocallyCompactSpace S] {A B : Set (OnePoint S)}
    (hAB : A ⊆ B) (h : FellerPathsTendstoFrom.{u, v, w} B Tn T) :
    FellerPathsTendstoFrom.{u, v, w} A Tn T := by
  intro Ω m P Ω' m' P' _ _ 𝓕 𝓕' X Z hX hZ hXA hZA h0
  exact h Ω m P Ω' m' P' 𝓕 𝓕' X Z hX hZ (fun n ↦ (hXA n).mono fun ω hω ↦ hAB hω)
    (hZA.mono fun ω hω ↦ hAB hω) h0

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
  tfae_have 1 ↔ 2 := List.TFAE.out (CoreFlow.tfae_approximatedOn hT hTn hD) 1 2 rfl rfl
  tfae_have 2 ↔ 3 := List.TFAE.out (CoreFlow.tfae_approximatedOn hT hTn hD) 2 3 rfl rfl
  tfae_have 1 → 4 := fun h ↦ Kallenberg.Internal.FunctionalConvergence.fellerPathsTendstoFrom_of_approximatedOn hD h Set.univ
  tfae_have 4 → 2 := fun h t _ f ↦ tendsto_of_fellerPathsTendstoFrom_univ hTn hT h t f
  tfae_finish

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
  tfae_have 1 ↔ 2 := List.TFAE.out (CoreFlow.tfae_approximatedOn hT hTn hD) 1 2 rfl rfl
  tfae_have 2 ↔ 3 := List.TFAE.out (CoreFlow.tfae_approximatedOn hT hTn hD) 2 3 rfl rfl
  tfae_have 1 → 5 := fun h ↦ Kallenberg.Internal.FunctionalConvergence.fellerPathsTendstoFrom_of_approximatedOn hD h Set.univ
  tfae_have 5 → 4 := fun h ↦ fellerPathsTendstoFrom_of_subset (Set.subset_univ _) h
  tfae_have 4 → 2 := fun h t _ f ↦ tendsto_of_fellerPathsTendstoFrom_range hTn hT h t f
  tfae_finish

end Kallenberg.Internal.FunctionalConvergence
