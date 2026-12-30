/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import Kallenberg.JumpProcess.Definitions

/-! # Definitions of semigroups and generators

[kallenberg2021], Chapter 17.

The state space is locally compact, second countable and Hausdorff. The semigroup acts on
real-valued `C₀(S)`, and may lose mass. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

/-! ### Definitions: transition operators -/

namespace ProbabilityTheory

section TransitionOperators

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], formula (1) of Chapter 17: the transition operator `T f (x) = ∫ f(y) κ(x, dy)`
of a probability kernel `κ`, on real functions. Meant for bounded, measurable functions `f`. -/
noncomputable def Kernel.transitionOp (κ : Kernel S S) (f : S → ℝ) (x : S) : ℝ := ∫ y, f y ∂κ x

/-- [kallenberg2021], formula (1) of Chapter 17: the transition operator `T f (x) = ∫ f(y) κ(x, dy)`
of a probability kernel `κ`, on functions with values in `[0, ∞]`. Meant for measurable functions
`f`; the value can be `∞` even if `f` is finite. -/
noncomputable def Kernel.transitionOpENNReal (κ : Kernel S S) (f : S → ℝ≥0∞) (x : S) : ℝ≥0∞ := ∫⁻ y, f y ∂κ x

/-- [kallenberg2021], Proposition 17.2: the operator `A f (x) = ∫ (f(y) - f(x)) α(x, dy)` of a rate
kernel `α`. Meant for bounded, measurable functions `f` and finite measures `α(x, ·)`. -/
noncomputable def Kernel.jumpGenerator (α : Kernel S S) (f : S → ℝ) (x : S) : ℝ := ∫ y, (f y - f x) ∂α x

variable (S) in
/-- The normed space of bounded, measurable functions `S → ℝ`, with the norm `sup |f|`, as a
subspace of Mathlib's space of all bounded functions. -/
def boundedMeasurable : Submodule ℝ (lp (fun _ : S ↦ ℝ) ∞) where
  carrier := {f | Measurable (f : S → ℝ)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_zero]
    exact measurable_zero
  add_mem' hf hg := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_add] at *
    exact hf.add hg
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_smul] at *
    exact hf.const_smul c

end TransitionOperators

/-! ### Definitions: Feller semigroups, resolvents, generators, Yosida approximations -/

section Generator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- [kallenberg2021], Theorems 17.4 and 17.6: the generator `(A, 𝒟)` of a semigroup of operators.
The domain `𝒟` is the set of all `f` such that `h⁻¹ (T_h f - f)` converges in norm as `h ↓ 0`, and
`A f` is the limit. The book defines `(A, 𝒟)` through the resolvents; for Feller semigroups the two
definitions agree, see `Kallenberg.existsUnique_operator_inverse_resolvent` and
`Kallenberg.mem_graph_semigroupGenerator_iff_resolvent`. -/
noncomputable def semigroupGenerator (T : ℝ≥0 → E →L[ℝ] E) : E →ₗ.[ℝ] E where
  domain :=
    { carrier := {f | ∃ g, Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ • (T h f - f)) (𝓝[>] 0) (𝓝 g)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro f f' ⟨g, hg⟩ ⟨g', hg'⟩
        refine ⟨g + g', (hg.add hg').congr fun h ↦ ?_⟩
        rw [map_add, ← smul_add, add_sub_add_comm]
      smul_mem' := by
        rintro c f ⟨g, hg⟩
        refine ⟨c • g, (hg.const_smul c).congr fun h ↦ ?_⟩
        rw [map_smul, ← smul_sub, smul_comm] }
  toFun :=
    { toFun := fun f ↦ f.2.choose
      map_add' := fun f f' ↦ by
        refine tendsto_nhds_unique (f + f').2.choose_spec ((f.2.choose_spec.add f'.2.choose_spec).congr fun h ↦ ?_)
        rw [Submodule.coe_add, map_add, ← smul_add, add_sub_add_comm]
      map_smul' := fun c f ↦ by
        refine tendsto_nhds_unique (c • f).2.choose_spec ((f.2.choose_spec.const_smul c).congr fun h ↦ ?_)
        rw [Submodule.coe_smul, map_smul, ← smul_sub, smul_comm] }

/-- [kallenberg2021], before Proposition 17.2: the semigroup `T_t = e^{t A}` of a bounded operator
`A`. The exponential is Mathlib's, the sum of the usual series in the operator norm. -/
noncomputable def expSemigroup (A : E →L[ℝ] E) (t : ℝ≥0) : E →L[ℝ] E := NormedSpace.exp ((t : ℝ) • A)

end Generator

section Feller

variable {S : Type*} [TopologicalSpace S]

/-- [kallenberg2021], before Lemma 17.3: a Feller semigroup on `C₀(S)`, that is a semigroup of
positive contractions `T_t` with (F1) `T_t C₀ ⊆ C₀`, contained in the type of `T`, and (F2)
`T_t f (x) → f(x)` as `t → 0`, for all `f` and `x`. The strong continuity (F3) is not part of the
definition: it is Theorem 17.6. Mass can be lost: `T_t f` can stay below `1` for all `f ≤ 1`. -/
structure IsFellerSemigroup (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) : Prop where
  zero : T 0 = ContinuousLinearMap.id ℝ C₀(S, ℝ)
  add : ∀ s t, T (s + t) = T s ∘L T t
  nonneg : ∀ t (f : C₀(S, ℝ)), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T t f x
  norm_le_one : ∀ t, ‖T t‖ ≤ 1
  tendsto_zero : ∀ (f : C₀(S, ℝ)) (x : S), Tendsto (fun t ↦ T t f x) (𝓝 0) (𝓝 (f x))

/-- [kallenberg2021], before Lemma 17.13: the semigroup `T` is conservative if
`sup_{f ≤ 1} T_t f (x) = 1` for all `t` and `x`, where `f` ranges over `C₀(S)`. No mass is lost. If
`S` is compact, it means `T_t 1 = 1`. -/
def IsConservativeSemigroup (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) : Prop :=
  ∀ t x, IsLUB {r | ∃ f : C₀(S, ℝ), (∀ y, f y ≤ 1) ∧ T t f x = r} 1

open scoped Classical in
/-- [kallenberg2021], before Theorem 17.4: the resolvent `R_λ f = ∫_0^∞ e^{-λ t} T_t f dt`, for
`λ > 0`. It is the bounded operator on `C₀(S)` given by this integral at each point `x`, if there is
one, and `0` otherwise. For a Feller semigroup and `λ > 0` there is one, and the integral also
exists in the Banach space `C₀(S)`: see `Kallenberg.fellerResolvent_apply` and
`Kallenberg.fellerResolvent_eq_integral`. -/
noncomputable def fellerResolvent (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (lam : ℝ) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) :=
  if h : ∃ R : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), ∀ f x, R f x = ∫ t : ℝ≥0, Real.exp (-lam * t) * T t f x ∂lebesgueNNReal
  then h.choose else 0

/-- [kallenberg2021], formula (3) of Chapter 17: the Yosida approximation `A^λ = λ (λ R_λ - I)`, for
`λ > 0`. It is a bounded operator, equal to `λ A R_λ`: see
`Kallenberg.yosidaApprox_eq_generator_resolvent`. -/
noncomputable def yosidaApprox (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (lam : ℝ) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) :=
  lam • (lam • fellerResolvent T lam - ContinuousLinearMap.id ℝ C₀(S, ℝ))

/-- [kallenberg2021], before Lemma 17.7: the semigroup `T_t^λ = e^{t A^λ}` of the Yosida
approximation. -/
noncomputable def yosidaSemigroup (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (lam : ℝ) (t : ℝ≥0) :
    C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) :=
  expSemigroup (yosidaApprox T lam) t

/-- [kallenberg2021], formula (10) and Proposition 17.14: the `μ_t` are the transition kernels, on
the space `S ∪ {∞}` with one added point, of the semigroup `T` on `C₀(S)`. They form a transition
semigroup of probability kernels, `T_t f (x)` is the integral of `f` for `μ_t(x, ·)`, where
`f(∞) = 0`, and the point `∞` is absorbing. If `S` is compact, then `∞` is isolated. The σ-field is
the Borel σ-field: otherwise the integral could be the default value `0`. -/
structure HasFellerKernels [R1Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)) : Prop where
  isTransitionSemigroup : Kernel.IsTransitionSemigroup μ
  apply_eq : ∀ t (f : C₀(S, ℝ)) (x : S), T t f x = ∫ y, f.toOnePoint y ∂μ t x
  absorbing_infty : ∀ t, μ t OnePoint.infty = Measure.dirac OnePoint.infty

variable (S) in
/-- Uniform killing at rate `c`: the semigroup `T_t = e^{-c t} I` on `C₀(S)`. For `c = 0` it is the
identity semigroup. It is used as a test of the definitions. -/
noncomputable def uniformKilling (c t : ℝ≥0) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) :=
  Real.exp (-(c * t)) • ContinuousLinearMap.id ℝ C₀(S, ℝ)

end Feller

end ProbabilityTheory

/-- [kallenberg2021], Theorem 17.11 (iii): the positive-maximum principle for an operator `A` on
`C₀(S)`, with a domain. If `f` is in the domain and has a nonnegative maximum at `x`, that is
`f ∨ 0 ≤ f(x)`, then `A f (x) ≤ 0`. -/
def LinearPMap.PositiveMaximumPrinciple {S : Type*} [TopologicalSpace S] (A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)) : Prop :=
  ∀ (f : A.domain) (x : S), 0 ≤ (f : C₀(S, ℝ)) x → (∀ y, (f : C₀(S, ℝ)) y ≤ (f : C₀(S, ℝ)) x) → A f x ≤ 0
