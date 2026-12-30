/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Internal.FunctionalConvergence.CoreFlow
public import Kallenberg.Internal.FunctionalConvergence.TransitionTests
public import Kallenberg.Internal.FunctionalConvergence.CompactProducts
public import Kallenberg.Internal.FunctionalConvergence.StoppedDistances
import Kallenberg.FunctionalConvergence.PathSpaceChecks
import Kallenberg.Feller.Compactification
import Kallenberg.Feller.Generator
import Kallenberg.Internal.Feller.ZeroAtInfty
import Mathlib.Topology.Metrizable.Uniformity

/-! # Auxiliary results: Compactification, finite vectors and tightness

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.FellerProcessLimits`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v w

namespace Kallenberg.Internal.FunctionalConvergence.FellerPaths

private lemma liftZeroAtInfty_apply {S : Type u} [TopologicalSpace S] (g : C(OnePoint S, ℝ)) (x : OnePoint S) :
    (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (α := OnePoint S) (β := ℝ) g : C₀(OnePoint S, ℝ)) x = g x := rfl

private lemma liftZeroAtInfty_symm_apply {S : Type u} [TopologicalSpace S] (f : C₀(OnePoint S, ℝ)) (x : OnePoint S) :
    (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (α := OnePoint S) (β := ℝ)).symm f x = f x := rfl

private lemma abs_compactifiedSemigroup_sub_le
    {S : Type u} [TopologicalSpace S] [R1Space S]
    (A B : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (t : ℝ≥0) (g : C(OnePoint S, ℝ)) (x : OnePoint S) :
    |compactifiedSemigroup A t (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g) x -
      compactifiedSemigroup B t (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g) x| ≤
      ‖A t g.toZeroAtInfty - B t g.toZeroAtInfty‖ := by
  set F : C₀(OnePoint S, ℝ) := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g
  set f : C₀(S, ℝ) := g.toZeroAtInfty
  obtain ⟨hAinf, gA, hgA, hA⟩ := Kallenberg.Internal.Feller.compactifiedSemigroup_apply A t F
  obtain ⟨hBinf, gB, hgB, hB⟩ := Kallenberg.Internal.Feller.compactifiedSemigroup_apply B t F
  have hgAeq : gA = f := by
    ext y
    rw [hgA y]
    rfl
  have hgBeq : gB = f := by
    ext y
    rw [hgB y]
    rfl
  induction x using OnePoint.rec with
  | infty =>
      rw [hAinf, hBinf, sub_self, abs_zero]
      exact norm_nonneg _
  | coe y =>
      rw [hA y, hB y, hgAeq, hgBeq]
      have hsub : (F OnePoint.infty + A t f y) - (F OnePoint.infty + B t f y) = A t f y - B t f y := by
        rw [add_sub_add_left_eq_sub]
      rw [hsub]
      have h := Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty (A t f - B t f) y
      simpa [Real.norm_eq_abs] using h

private lemma tendsto_apply_sub_self_of_tendsto_zero
    {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hT : IsFellerSemigroup T)
    (hconv : ∀ f u, TendstoUniformlyOn (fun n t ↦ Tn n t f) (fun t ↦ T t f) atTop (Set.Iic u))
    (f : C₀(S, ℝ)) {d : ℕ → ℝ≥0} (hd : Tendsto d atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : S, |Tn n (d n) f x - f x| ≤ ε := by
  have hd_real : Tendsto (fun n ↦ ((d n : ℝ≥0) : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hd
  have hd1 : ∀ᶠ n in atTop, d n ≤ 1 := by
    filter_upwards [(Metric.tendsto_nhds.1 hd_real) 1 one_pos] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at hn
    exact NNReal.coe_le_coe.1 hn.le
  have h1 : ∀ᶠ n in atTop, ∀ x : S, |Tn n (d n) f x - T (d n) f x| < ε / 2 := by
    filter_upwards [hd1, Metric.tendstoUniformlyOn_iff.1 (hconv f 1) (ε / 2) (by positivity)] with n hn1 hn2
    intro x
    have hnorm : ‖Tn n (d n) f - T (d n) f‖ < ε / 2 := by
      have := hn2 (d n) (Set.mem_Iic.2 hn1)
      rwa [dist_eq_norm, norm_sub_rev] at this
    have h : ‖Tn n (d n) f x - T (d n) f x‖ ≤ ‖Tn n (d n) f - T (d n) f‖ :=
      Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty (Tn n (d n) f - T (d n) f) x
    simpa [Real.norm_eq_abs] using h.trans_lt hnorm
  have hTd : Tendsto (fun n ↦ T (d n) f) atTop (𝓝 f) := by
    have hcont : Tendsto (fun t : ℝ≥0 ↦ T t f) (𝓝 0) (𝓝 f) := by
      have h := ((Kallenberg.continuous_and_sub_eq_integral hT).1 f).tendsto 0
      simpa [hT.zero] using h
    exact hcont.comp hd
  have h2 : ∀ᶠ n in atTop, ∀ x : S, |T (d n) f x - f x| < ε / 2 := by
    filter_upwards [(Metric.tendsto_nhds.1 hTd) (ε / 2) (by positivity)] with n hn x
    have hnorm : ‖T (d n) f - f‖ < ε / 2 := by
      rwa [dist_eq_norm] at hn
    have h : ‖T (d n) f x - f x‖ ≤ ‖T (d n) f - f‖ :=
      Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty (T (d n) f - f) x
    simpa [Real.norm_eq_abs] using h.trans_lt hnorm
  filter_upwards [h1, h2] with n hn1 hn2 x
  calc
    |Tn n (d n) f x - f x| = |(Tn n (d n) f x - T (d n) f x) + (T (d n) f x - f x)| := by
      congr 1; ring
    _ ≤ |Tn n (d n) f x - T (d n) f x| + |T (d n) f x - f x| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hn1 x).le (hn2 x).le
    _ = ε := by ring

end Kallenberg.Internal.FunctionalConvergence.FellerPaths

namespace Kallenberg.Internal.FunctionalConvergence

variable {S : Type u} [TopologicalSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
  {Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- For [kallenberg2021], Theorem 17.25, (i) ⇒ (iv), suppose the generators of the Feller semigroups
`Tn n` approximate the generator of `T` on a core `D` of `T`. Let `X n` and `Z` be Feller processes
with semigroups `Tn n` and `T`, respectively. For any set `A ⊆ S ∪ {∞}`, if `Z` starts almost surely
in `A` and the initial laws of `X n` converge to the initial law of `Z` in `S ∪ {∞}`, then the path
laws converge in distribution for the Skorohod topology. -/
theorem fellerPathsTendstoFrom_of_approximatedOn [LocallyCompactSpace S] {D : Submodule ℝ C₀(S, ℝ)}
    (hD : (semigroupGenerator T).HasCore D)
    (h : LinearPMap.ApproximatedOn (fun n ↦ semigroupGenerator (Tn n)) (semigroupGenerator T) D) (A : Set (OnePoint S)) :
    FellerPathsTendstoFrom.{u, v, w} A Tn T := by
  classical
  unfold FellerPathsTendstoFrom
  intro Ω m P Ω' m' P' _ _ 𝓕 𝓕' X Z hXn hZ _ _ h0
  have hTn : ∀ n, IsFellerSemigroup (Tn n) := fun n ↦ (hXn n).isFellerSemigroup
  have hT : IsFellerSemigroup T := hZ.isFellerSemigroup
  have hconv : ∀ f u, TendstoUniformlyOn (fun n t ↦ Tn n t f) (fun t ↦ T t f) atTop (Set.Iic u) :=
    ((CoreFlow.tfae_approximatedOn hT hTn hD).out 1 3 rfl rfl).1 h
  choose μ hμK using fun n ↦ (hXn n).exists_kernels
  have hμ : ∀ n, HasFellerKernels (Tn n) (μ n) := fun n ↦ (hμK n).1
  have hK : ∀ n, HasTransitionKernels (fun t ω ↦ X n ω t) (𝓕 n) (fun s t ↦ μ n (t - s)) (P n) := fun n ↦ (hμK n).2
  obtain ⟨μZ, hμZ, hKZ⟩ := hZ.exists_kernels
  have hXm : ∀ n, Measurable (X n) := fun n ↦
    Kallenberg.measurable_cadlagMap_iff.2 fun t ↦ ((hK n).adapted t).mono ((𝓕 n).le t) le_rfl
  have hZm : Measurable Z :=
    Kallenberg.measurable_cadlagMap_iff.2 fun t ↦ (hKZ.adapted t).mono (𝓕'.le t) le_rfl
  have hXadapted : ∀ n, Adapted (𝓕 n) (fun t ω ↦ X n ω t) := fun n ↦ (hK n).adapted
  have hZadapted : Adapted 𝓕' (fun t ω ↦ Z ω t) := hKZ.adapted
  let fellerPathsMetricSpace : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  have hfinite : TendstoInFiniteDimDistribution (fun n t ω ↦ X n ω t) atTop (fun t ω ↦ Z ω t) Set.univ P P' := by
    refine CompactProducts.tendstoInFiniteDimDistribution_of_condExp hXadapted hZadapted h0 ?_
    intro s t hst g ε hε
    let F : C₀(OnePoint S, ℝ) := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g
    let b : C(OnePoint S, ℝ) :=
      (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (α := OnePoint S) (β := ℝ)).symm
        (compactifiedSemigroup T (t - s) F)
    have hb_apply : ∀ x : OnePoint S, b x = compactifiedSemigroup T (t - s) F x := fun x ↦
      FellerPaths.liftZeroAtInfty_symm_apply (compactifiedSemigroup T (t - s) F) x
    have hg_meas : Measurable (fun x : OnePoint S ↦ g x) := g.continuous.measurable
    have hg_bound : ∃ C, ∀ x : OnePoint S, |g x| ≤ C :=
      ⟨‖g‖, fun x ↦ by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x⟩
    have hFg : (fun x : OnePoint S ↦ F x) = (fun x : OnePoint S ↦ g x) := by
      funext x
      exact FellerPaths.liftZeroAtInfty_apply g x
    refine ⟨b, ?_, ?_⟩
    · have hstep := TransitionTests.condExp_comp_eq_transitionOp hKZ hst hg_meas hg_bound
      filter_upwards [hstep] with ω hω
      have hce : (μZ (t - s)).transitionOp (fun x : OnePoint S ↦ g x) (Z ω s) =
          compactifiedSemigroup T (t - s) F (Z ω s) := by
        rw [← hFg]
        exact (Kallenberg.compactifiedSemigroup_eq_transitionOp hμZ (t - s) F (Z ω s)).symm
      rw [hω, hce, hb_apply, sub_self, abs_zero]
      exact hε.le
    · have hconv' : ∀ᶠ n in atTop, ∀ x : OnePoint S,
          |compactifiedSemigroup (Tn n) (t - s) F x - compactifiedSemigroup T (t - s) F x| ≤ ε := by
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hconv g.toZeroAtInfty (t - s)) ε hε] with n hn
        intro x
        have hnorm : ‖Tn n (t - s) g.toZeroAtInfty - T (t - s) g.toZeroAtInfty‖ < ε := by
          have := hn (t - s) (Set.mem_Iic.2 le_rfl)
          rwa [dist_eq_norm, norm_sub_rev] at this
        exact (FellerPaths.abs_compactifiedSemigroup_sub_le (Tn n) T (t - s) g x).trans hnorm.le
      filter_upwards [hconv'] with n hn
      have hstep := TransitionTests.condExp_comp_eq_transitionOp (hK n) hst hg_meas hg_bound
      filter_upwards [hstep] with ω hω
      have hce : (μ n (t - s)).transitionOp (fun x : OnePoint S ↦ g x) (X n ω s) =
          compactifiedSemigroup (Tn n) (t - s) F (X n ω s) := by
        rw [← hFg]
        exact (Kallenberg.compactifiedSemigroup_eq_transitionOp (hμ n) (t - s) F (X n ω s)).symm
      rw [hω, hce, hb_apply]
      exact hn (X n ω s)
  have haldous : AldousCondition X P fun n ↦
      {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hXm n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite} := by
    refine StoppedDistances.aldous hXm hXadapted ?_
    intro g ε hε d hd
    have hg_meas : Measurable (fun x : OnePoint S ↦ g x) := g.continuous.measurable
    have hg_bound : ∃ C, ∀ x : OnePoint S, |g x| ≤ C :=
      ⟨‖g‖, fun x ↦ by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x⟩
    let F : C₀(OnePoint S, ℝ) := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g
    have hFg : (fun x : OnePoint S ↦ F x) = (fun x : OnePoint S ↦ g x) := by
      funext x
      exact FellerPaths.liftZeroAtInfty_apply g x
    have hpt : ∀ᶠ n in atTop, ∀ x : OnePoint S,
        |compactifiedSemigroup (Tn n) (d n) F x - g x| ≤ ε := by
      filter_upwards [FellerPaths.tendsto_apply_sub_self_of_tendsto_zero hT hconv g.toZeroAtInfty hd hε] with n hn
      intro x
      induction x using OnePoint.rec with
      | infty =>
          obtain ⟨hAinf, -⟩ := Kallenberg.Internal.Feller.compactifiedSemigroup_apply (Tn n) (d n) F
          have hFinf : F OnePoint.infty = g OnePoint.infty := rfl
          rw [hAinf, hFinf, sub_self, abs_zero]
          exact hε.le
      | coe y =>
          obtain ⟨-, gA, hgA, hA⟩ := Kallenberg.Internal.Feller.compactifiedSemigroup_apply (Tn n) (d n) F
          have hgAeq : gA = g.toZeroAtInfty := by
            ext z
            rw [hgA z]
            rfl
          have hFinf : F OnePoint.infty = g OnePoint.infty := rfl
          have hgy : g y = g OnePoint.infty + g.toZeroAtInfty y := by
            rw [ContinuousMap.toZeroAtInfty_apply]
            ring
          rw [hA y, hgAeq, hFinf, hgy]
          have hsub : g OnePoint.infty + Tn n (d n) g.toZeroAtInfty y - (g OnePoint.infty + g.toZeroAtInfty y) =
              Tn n (d n) g.toZeroAtInfty y - g.toZeroAtInfty y := by
            rw [add_sub_add_left_eq_sub]
          rw [hsub]
          exact hn y
    filter_upwards [hpt] with n hn
    intro s
    have hst : s ≤ s + d n := by
      simp
    have hstep := TransitionTests.condExp_comp_eq_transitionOp (hK n) hst hg_meas hg_bound
    filter_upwards [hstep] with ω hω
    simp only [Function.comp_def] at hω
    have hce : (μ n ((s + d n) - s)).transitionOp (fun x : OnePoint S ↦ g x) (X n ω s) =
        compactifiedSemigroup (Tn n) (d n) F (X n ω s) := by
      have hsub : (s + d n) - s = d n := add_tsub_cancel_left s (d n)
      rw [hsub, ← hFg]
      exact (Kallenberg.compactifiedSemigroup_eq_transitionOp (hμ n) (d n) F (X n ω s)).symm
    rw [hω, hce]
    exact hn (X n ω s)
  exact StoppedDistances.tendstoInDistribution_of_aldousCondition hXm hZm hfinite haldous

end Kallenberg.Internal.FunctionalConvergence
