/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Internal.Feller.PseudoPoissonSemigroup
-- `import all` for the private `boundedMeasurable_smul_apply`, `boundedMeasurable_sub_apply`
import all Kallenberg.Internal.Feller.PseudoPoissonSemigroup
import Kallenberg.Internal.FunctionalConvergence.MeshFlow
import Kallenberg.Internal.FunctionalConvergence.TransitionTests
import Kallenberg.Internal.FunctionalConvergence.ChainPaths
import Kallenberg.Internal.FunctionalConvergence.ChainStarts
import Kallenberg.Internal.Feller.BoundedMeasurable
import Kallenberg.Internal.Feller.BoundedRateJumpProcesses
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-! # Auxiliary results: Equivalence for bounded measurable approximants

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.MarkovChainLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v w

namespace Kallenberg.Internal.FunctionalConvergence

namespace KernelEquivalence

section NormBridge

variable {E : Type*} [MeasurableSpace E]

/-- Convergence in the norm of `boundedMeasurable` is equivalent to uniform convergence on the state
space. -/
private lemma tendsto_boundedMeasurable_iff_tendstoUniformly
    (F : ℕ → boundedMeasurable E) (G : boundedMeasurable E) :
    Tendsto F atTop (𝓝 G) ↔
      TendstoUniformly (fun n x ↦ (F n).1 x) (fun x ↦ G.1 x) atTop := by
  constructor
  · intro h
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 h ε hε] with n hn x
    rw [dist_eq_norm] at hn
    rw [Real.dist_eq, abs_sub_comm, ← Kallenberg.Internal.Feller.boundedMeasurable_sub_apply (F n) G x]
    exact lt_of_le_of_lt (Kallenberg.Internal.Feller.abs_apply_le_norm (F n - G) x) hn
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 h (ε / 2) (by positivity)] with n hn
    have hle : ‖(F n - G).1‖ ≤ ε / 2 := by
      apply lp.norm_le_of_forall_le (by positivity : (0 : ℝ) ≤ ε / 2)
      intro x
      have hx := hn x
      rw [Real.dist_eq, abs_sub_comm, ← Kallenberg.Internal.Feller.boundedMeasurable_sub_apply (F n) G x] at hx
      rw [Real.norm_eq_abs]
      exact hx.le
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (by simpa using hle) (half_lt_self hε)

end NormBridge

section Feller

variable {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
  {κ : ℕ → Kernel S S} {h : ℕ → ℝ≥0}
  {J : C₀(S, ℝ) →L[ℝ] boundedMeasurable S}
  {V : ℕ → boundedMeasurable S →L[ℝ] boundedMeasurable S}

/-- The powers of the lifted kernel operators act as the corresponding transition powers. -/
private lemma V_pow_apply_eq
    (hJ : ∀ f x, (J f).1 x = f x)
    (hpow : ∀ n k (f : boundedMeasurable S) x,
      ((V n ^ k) f).1 x = (κ n ^ k).transitionOp (fun y ↦ f.1 y) x)
    (n k : ℕ) (f : C₀(S, ℝ)) (x : S) :
    ((V n ^ k) (J f)).1 x = (κ n ^ k).transitionOp (f : S → ℝ) x := by
  rw [hpow n k (J f) x]
  congr 1
  exact funext (hJ f)

omit [TopologicalSpace S] in
/-- The pointwise formula for the one-step difference of a lifted approximant. -/
private lemma smul_V_sub_apply
    (hpow : ∀ n k (f : boundedMeasurable S) x,
      ((V n ^ k) f).1 x = (κ n ^ k).transitionOp (fun y ↦ f.1 y) x)
    (c : ℝ) (n : ℕ) (g : boundedMeasurable S) (x : S) :
    ((c • (V n g - g) : boundedMeasurable S)).1 x =
      c * ((κ n).transitionOp (fun y ↦ g.1 y) x - g.1 x) := by
  rw [Kallenberg.Internal.Feller.boundedMeasurable_smul_apply, Kallenberg.Internal.Feller.boundedMeasurable_sub_apply]
  have h1 : (V n g).1 x = (κ n).transitionOp (fun y ↦ g.1 y) x := by
    simpa using hpow n 1 g x
  rw [h1]

/-- The approximation condition in the space of bounded measurable functions is equivalent to
the same condition with approximants given as bounded measurable functions on `S`. -/
private lemma approx_iff
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {D : Submodule ℝ C₀(S, ℝ)}
    (hJ : ∀ f x, (J f).1 x = f x)
    (hpow : ∀ n k (f : boundedMeasurable S) x,
      ((V n ^ k) f).1 x = (κ n ^ k).transitionOp (fun y ↦ f.1 y) x) :
    (∀ f : (semigroupGenerator T).domain, (f : C₀(S, ℝ)) ∈ D →
        ∃ g : ℕ → boundedMeasurable S, Tendsto g atTop (𝓝 (J f)) ∧
          Tendsto (fun n ↦ (h n : ℝ)⁻¹ • (V n (g n) - g n)) atTop
            (𝓝 (J (semigroupGenerator T f)))) ↔
      (∀ f : (semigroupGenerator T).domain, (f : C₀(S, ℝ)) ∈ D →
        ∃ g : ℕ → S → ℝ, (∀ n, Measurable (g n) ∧ ∃ C, ∀ x, |g n x| ≤ C) ∧
          TendstoUniformly g (f : C₀(S, ℝ)) atTop ∧
          TendstoUniformly (fun n x ↦ (h n : ℝ)⁻¹ * ((κ n).transitionOp (g n) x - g n x))
            (semigroupGenerator T f) atTop) := by
  constructor
  · intro H f hf
    obtain ⟨g, hglim, hgderiv⟩ := H f hf
    refine ⟨fun n x ↦ (g n).1 x, ?_, ?_, ?_⟩
    · intro n
      exact ⟨(g n).2, ‖g n‖, fun x ↦ Kallenberg.Internal.Feller.abs_apply_le_norm (g n) x⟩
    · have h1 := (tendsto_boundedMeasurable_iff_tendstoUniformly g (J f)).1 hglim
      rw [← tendstoUniformlyOn_univ]
      exact h1.tendstoUniformlyOn.congr_right fun x _ ↦ hJ f x
    · have h2 := (tendsto_boundedMeasurable_iff_tendstoUniformly
        (fun n ↦ (h n : ℝ)⁻¹ • (V n (g n) - g n)) (J (semigroupGenerator T f))).1 hgderiv
      rw [← tendstoUniformlyOn_univ]
      refine (h2.tendstoUniformlyOn.congr ?_).congr_right fun x _ ↦ hJ (semigroupGenerator T f) x
      exact Eventually.of_forall fun n ↦ fun x _ ↦ smul_V_sub_apply hpow (h n : ℝ)⁻¹ n (g n) x
  · intro H f hf
    obtain ⟨g, hgmes, hgunif, hgunif2⟩ := H f hf
    let G : ℕ → boundedMeasurable S := fun n ↦
      Kallenberg.Internal.Feller.mkBoundedMeasurable (g n) (hgmes n).1 (hgmes n).2
    have hG_apply : ∀ n x, (G n).1 x = g n x := fun n x ↦
      Kallenberg.Internal.Feller.mkBoundedMeasurable_apply (g n) (hgmes n).1 (hgmes n).2 x
    refine ⟨G, ?_, ?_⟩
    · apply (tendsto_boundedMeasurable_iff_tendstoUniformly G (J f)).2
      rw [← tendstoUniformlyOn_univ]
      refine (hgunif.tendstoUniformlyOn.congr ?_).congr_right fun x _ ↦ (hJ f x).symm
      exact Eventually.of_forall fun n ↦ fun x _ ↦ (hG_apply n x).symm
    · apply (tendsto_boundedMeasurable_iff_tendstoUniformly
        (fun n ↦ (h n : ℝ)⁻¹ • (V n (G n) - G n)) (J (semigroupGenerator T f))).2
      rw [← tendstoUniformlyOn_univ]
      refine (hgunif2.tendstoUniformlyOn.congr ?_).congr_right fun x _ ↦
        (hJ (semigroupGenerator T f) x).symm
      refine Eventually.of_forall fun n ↦ fun x _ ↦ ?_
      dsimp only
      rw [smul_V_sub_apply hpow]
      have hfun : (fun y ↦ (G n).1 y) = g n := funext fun y ↦ hG_apply n y
      rw [hfun, hG_apply n x]

/-- Convergence in the norm of bounded measurable functions is equivalent to uniform convergence
on `S`. -/
private lemma tendsto_iff
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hJ : ∀ f x, (J f).1 x = f x)
    (hpow : ∀ n k (f : boundedMeasurable S) x,
      ((V n ^ k) f).1 x = (κ n ^ k).transitionOp (fun y ↦ f.1 y) x) :
    (∀ t, 0 < t → ∀ f : C₀(S, ℝ),
        Tendsto (fun n ↦ (V n ^ ⌊t / h n⌋₊) (J f)) atTop (𝓝 (J (T t f)))) ↔
      (∀ t, 0 < t → ∀ f : C₀(S, ℝ),
        TendstoUniformly (fun n ↦ (κ n ^ ⌊t / h n⌋₊).transitionOp f) (T t f) atTop) := by
  constructor
  · intro H t ht f
    have h1 := (tendsto_boundedMeasurable_iff_tendstoUniformly
      (fun n ↦ (V n ^ ⌊t / h n⌋₊) (J f)) (J (T t f))).1 (H t ht f)
    rw [← tendstoUniformlyOn_univ]
    refine (h1.tendstoUniformlyOn.congr ?_).congr_right fun x _ ↦ hJ (T t f) x
    exact Eventually.of_forall fun n ↦ fun x _ ↦ V_pow_apply_eq hJ hpow n ⌊t / h n⌋₊ f x
  · intro H t ht f
    apply (tendsto_boundedMeasurable_iff_tendstoUniformly
      (fun n ↦ (V n ^ ⌊t / h n⌋₊) (J f)) (J (T t f))).2
    rw [← tendstoUniformlyOn_univ]
    refine ((H t ht f).tendstoUniformlyOn.congr ?_).congr_right fun x _ ↦ (hJ (T t f) x).symm
    exact Eventually.of_forall fun n ↦ fun x _ ↦
      (V_pow_apply_eq hJ hpow n ⌊t / h n⌋₊ f x).symm

/-- Uniform convergence of bounded measurable functions on bounded time sets is equivalent to
uniform convergence on bounded time sets and the whole state space. -/
private lemma uniformOn_iff
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hJ : ∀ f x, (J f).1 x = f x)
    (hpow : ∀ n k (f : boundedMeasurable S) x,
      ((V n ^ k) f).1 x = (κ n ^ k).transitionOp (fun y ↦ f.1 y) x) :
    (∀ (f : C₀(S, ℝ)) (u : ℝ≥0), TendstoUniformlyOn
      (fun n (t : ℝ≥0) ↦ (V n ^ ⌊t / h n⌋₊) (J f)) (fun t ↦ J (T t f)) atTop (Set.Iic u)) ↔
      (∀ (f : C₀(S, ℝ)) (u : ℝ≥0), TendstoUniformlyOn
        (fun n (p : ℝ≥0 × S) ↦ (κ n ^ ⌊p.1 / h n⌋₊).transitionOp f p.2)
        (fun p ↦ T p.1 f p.2) atTop (Set.Iic u ×ˢ Set.univ)) := by
  constructor
  · intro H f u
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 := H f u
    rw [Metric.tendstoUniformlyOn_iff] at h1
    filter_upwards [h1 ε hε] with n hn p hp
    have hdist := hn p.1 hp.1
    rw [dist_eq_norm] at hdist
    have hval1 : ((J (T p.1 f)).1 p.2) = T p.1 f p.2 := hJ (T p.1 f) p.2
    have hval2 : (((V n ^ ⌊p.1 / h n⌋₊) (J f)).1 p.2) =
        (κ n ^ ⌊p.1 / h n⌋₊).transitionOp f p.2 := V_pow_apply_eq hJ hpow n ⌊p.1 / h n⌋₊ f p.2
    have hle : |(κ n ^ ⌊p.1 / h n⌋₊).transitionOp f p.2 - T p.1 f p.2| ≤
        ‖J (T p.1 f) - (V n ^ ⌊p.1 / h n⌋₊) (J f)‖ := by
      have h := Kallenberg.Internal.Feller.abs_apply_le_norm
        (J (T p.1 f) - (V n ^ ⌊p.1 / h n⌋₊) (J f)) p.2
      rw [Kallenberg.Internal.Feller.boundedMeasurable_sub_apply, hval1, hval2] at h
      rwa [abs_sub_comm]
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt hle hdist
  · intro H f u
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 := H f u
    rw [Metric.tendstoUniformlyOn_iff] at h1
    filter_upwards [h1 (ε / 2) (by positivity)] with n hn t ht
    have hle : ‖(J (T t f) - (V n ^ ⌊t / h n⌋₊) (J f)).1‖ ≤ ε / 2 := by
      apply lp.norm_le_of_forall_le (by positivity : (0 : ℝ) ≤ ε / 2)
      intro x
      have hx := hn (t, x) ⟨ht, Set.mem_univ x⟩
      rw [Real.dist_eq] at hx
      have hval1 : ((J (T t f)).1 x) = T t f x := hJ (T t f) x
      have hval2 : (((V n ^ ⌊t / h n⌋₊) (J f)).1 x) =
          (κ n ^ ⌊t / h n⌋₊).transitionOp f x := V_pow_apply_eq hJ hpow n ⌊t / h n⌋₊ f x
      rw [Real.norm_eq_abs, Kallenberg.Internal.Feller.boundedMeasurable_sub_apply, hval1, hval2]
      exact hx.le
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (by simpa using hle) (half_lt_self hε)

end Feller

end KernelEquivalence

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
theorem tfae_tendsto_markovChain_of_kernel
    {S : Type u} [TopologicalSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {κ : ℕ → Kernel S S} {h : ℕ → ℝ≥0}
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} [LocallyCompactSpace S] [∀ n, IsMarkovKernel (κ n)]
    (hpos : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (hT : IsFellerSemigroup T)
    {D : Submodule ℝ C₀(S, ℝ)} (hD : (semigroupGenerator T).HasCore D) :
    [∀ f : (semigroupGenerator T).domain, (f : C₀(S, ℝ)) ∈ D → ∃ g : ℕ → S → ℝ, (∀ n, Measurable (g n) ∧ ∃ C, ∀ x, |g n x| ≤ C) ∧
        TendstoUniformly g (f : C₀(S, ℝ)) atTop ∧
          TendstoUniformly (fun n x ↦ (h n : ℝ)⁻¹ * ((κ n).transitionOp (g n) x - g n x)) (semigroupGenerator T f) atTop,
      ∀ t, 0 < t → ∀ f : C₀(S, ℝ), TendstoUniformly (fun n ↦ (κ n ^ ⌊t / h n⌋₊).transitionOp f) (T t f) atTop,
      ∀ (f : C₀(S, ℝ)) (u : ℝ≥0), TendstoUniformlyOn (fun n (p : ℝ≥0 × S) ↦ (κ n ^ ⌊p.1 / h n⌋₊).transitionOp f p.2) (fun p ↦ T p.1 f p.2)
        atTop (Set.Iic u ×ˢ Set.univ),
      MarkovChainPathsTendstoFrom.{u, v, w} Set.univ κ h T].TFAE := by
  obtain ⟨J, V, hJ, hV, hpow⟩ := TransitionTests.exists_boundedMeasurable_embedding_and_contraction κ
  have : CompleteSpace (boundedMeasurable S) := Kallenberg.Internal.Feller.completeSpace_boundedMeasurable
  let A1 : Prop := ∀ f : (semigroupGenerator T).domain, (f : C₀(S, ℝ)) ∈ D →
    ∃ g : ℕ → boundedMeasurable S, Tendsto g atTop (𝓝 (J f)) ∧
      Tendsto (fun n ↦ (h n : ℝ)⁻¹ • (V n (g n) - g n)) atTop
        (𝓝 (J (semigroupGenerator T f)))
  let A2 : Prop := ∀ t, 0 < t → ∀ f : C₀(S, ℝ),
    Tendsto (fun n ↦ (V n ^ ⌊t / h n⌋₊) (J f)) atTop (𝓝 (J (T t f)))
  let A3 : Prop := ∀ (f : C₀(S, ℝ)) (u : ℝ≥0), TendstoUniformlyOn
    (fun n (t : ℝ≥0) ↦ (V n ^ ⌊t / h n⌋₊) (J f)) (fun t ↦ J (T t f)) atTop (Set.Iic u)
  let P1 : Prop := ∀ f : (semigroupGenerator T).domain, (f : C₀(S, ℝ)) ∈ D → ∃ g : ℕ → S → ℝ,
    (∀ n, Measurable (g n) ∧ ∃ C, ∀ x, |g n x| ≤ C) ∧
      TendstoUniformly g (f : C₀(S, ℝ)) atTop ∧
        TendstoUniformly (fun n x ↦ (h n : ℝ)⁻¹ * ((κ n).transitionOp (g n) x - g n x))
          (semigroupGenerator T f) atTop
  let P2 : Prop := ∀ t, 0 < t → ∀ f : C₀(S, ℝ),
    TendstoUniformly (fun n ↦ (κ n ^ ⌊t / h n⌋₊).transitionOp f) (T t f) atTop
  let P3 : Prop := ∀ (f : C₀(S, ℝ)) (u : ℝ≥0), TendstoUniformlyOn
    (fun n (p : ℝ≥0 × S) ↦ (κ n ^ ⌊p.1 / h n⌋₊).transitionOp f p.2)
    (fun p ↦ T p.1 f p.2) atTop (Set.Iic u ×ˢ Set.univ)
  let P4 : Prop := MarkovChainPathsTendstoFrom.{u, v, w} Set.univ κ h T
  have hAn : [A1, A2, A3].TFAE := MeshFlow.tfae_approximatedOn hT J hV hpos hh hD
  have hA1 : A1 ↔ P1 := KernelEquivalence.approx_iff hJ hpow
  have hA2 : A2 ↔ P2 := KernelEquivalence.tendsto_iff hJ hpow
  have hA3 : A3 ↔ P3 := KernelEquivalence.uniformOn_iff hJ hpow
  have hP2P4 : P2 ↔ P4 := by
    constructor
    · intro hc
      exact Kallenberg.Internal.FunctionalConvergence.markovChainPathsTendstoFrom_of_tendstoUniformly
        hpos hh hc Set.univ
    · intro hc t _ f
      exact Kallenberg.Internal.FunctionalConvergence.ChainStarts.tendstoUniformly_transitionOp_pow hT hc t f
  have hA1A2 : A1 ↔ A2 := hAn.out 1 2 rfl rfl
  have hA2A3 : A2 ↔ A3 := hAn.out 2 3 rfl rfl
  have hP1P2 : P1 ↔ P2 := hA1.symm.trans (hA1A2.trans hA2)
  have hP2P3 : P2 ↔ P3 := hA2.symm.trans (hA2A3.trans hA3)
  have hP3P4 : P3 ↔ P4 := hA3.symm.trans (hA2A3.symm.trans (hA2.trans hP2P4))
  change [P1, P2, P3, P4].TFAE
  tfae_have 1 ↔ 2 := hP1P2
  tfae_have 2 ↔ 3 := hP2P3
  tfae_have 3 ↔ 4 := hP3P4
  tfae_finish

end Kallenberg.Internal.FunctionalConvergence
