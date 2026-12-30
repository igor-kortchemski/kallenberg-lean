/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Kallenberg.InfinitelyDivisible.Definitions
public import Kallenberg.Brownian.Definitions
public import Kallenberg.Feller.DefinitionsSemigroup

/-! # Definitions of generators and smooth function spaces

[kallenberg2021], Chapter 17.

The state space is locally compact, second countable and Hausdorff. The semigroup acts on
real-valued `C₀(S)`, and may lose mass. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Definitions: smooth functions, Lévy processes and their generators -/

namespace ZeroAtInftyContinuousMap

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- [kallenberg2021], before Theorem 17.10: the space `C₀^∞` of all infinitely differentiable
functions which tend to `0` at infinity together with all their derivatives. The derivative of order
`n` is the multilinear map `iteratedFDeriv ℝ n f x`; for `ℝᵈ` this means that all partial
derivatives are in `C₀`, see `Kallenberg.mem_smoothSubmodule_iff`. -/
noncomputable def smoothSubmodule : Submodule ℝ C₀(E, ℝ) where
  carrier := {f | ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ ∀ n : ℕ, Tendsto (iteratedFDeriv ℝ n f) (cocompact E) (𝓝 0)}
  zero_mem' := by
    refine ⟨contDiff_zero_fun, fun n ↦ ?_⟩
    have h : iteratedFDeriv ℝ n (⇑(0 : C₀(E, ℝ))) = 0 := iteratedFDeriv_zero
    rw [h]
    exact tendsto_const_nhds
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.add hg, fun n ↦ ?_⟩
    have h := (hf' n).add (hg' n)
    rw [add_zero] at h
    refine h.congr fun x ↦ ?_
    exact (iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast le_top)).contDiffAt
      (hg.of_le (by exact_mod_cast le_top)).contDiffAt).symm
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨hf.const_smul c, fun n ↦ ?_⟩
    have h := (hf' n).const_smul c
    rw [smul_zero] at h
    refine h.congr fun x ↦ ?_
    exact (iteratedFDeriv_const_smul_apply (hf.of_le (by exact_mod_cast le_top)).contDiffAt).symm

end ZeroAtInftyContinuousMap

section Smooth

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ContDiff in
/-- [kallenberg2021], before Theorem 17.24: the class `Ĉ^∞` of the infinitely differentiable
functions with bounded support, as a subspace of `C₀(E)`. Meant for `E = ℝ^d`, where a bounded
support is a compact support. -/
def smoothCompactSupport : Submodule ℝ C₀(E, ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨contDiff_const.smul hf.1, hf.2.smul_left (f := fun _ ↦ c)⟩

end Smooth

namespace ProbabilityTheory

/-- [kallenberg2021], Chapter 16 and decision P2: a Lévy process starts at `0`, has stationary,
independent increments, and is continuous in probability. Nothing is assumed on the paths. The
variables `X t` are almost everywhere measurable, and `P` is a probability measure: both follow from
the conditions, see `Kallenberg.IsLevyProcess.isProbabilityMeasure_and_aemeasurable`. -/
structure IsLevyProcess {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E] [MeasurableSpace E] (X : ℝ≥0 → Ω → E)
    (P : Measure Ω) : Prop where
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  hasStationaryIncrements : HasStationaryIncrements X P
  hasIndepIncrements : HasIndepIncrements X P
  tendstoInMeasure : ∀ t, TendstoInMeasure P X (𝓝 t) (X t)

/-- [kallenberg2021], Theorem 17.10 (iii): the operator of the characteristics `(a, b, ν)`,
`A f (x) = ½ ∑ a_ij ∂²_ij f (x) + ∑ b_i ∂_i f (x) + ∫ (f(x + y) - f(x) - 1{|y| ≤ 1} ∑ y_i ∂_i f (x)) ν(dy)`.
The sums `∑ b_i ∂_i f (x)` and `∑ y_i ∂_i f (x)` are the derivative of `f` at `x` in the directions
`b` and `y`. Meant for bounded functions of class `C²`. -/
noncomputable def LevyTriple.levyOperator {d : ℕ} (T : LevyTriple d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / 2 * ∑ i, ∑ j, T.cov i j * iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] +
    fderiv ℝ f x T.drift +
    ∫ y, (f (x + y) - f x - {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ f x y) y) ∂T.levy

end ProbabilityTheory

/-! ### Definitions: dissipative operators, convergence of generators, compactified semigroup -/

namespace LinearPMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- [kallenberg2021], before Lemma 17.12: the operator `A`, with a domain, is dissipative if
`‖(λ - A) f‖ ≥ λ ‖f‖` for all `f` in the domain and all `λ > 0`. -/
def IsDissipative (A : E →ₗ.[ℝ] E) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ f : A.domain, lam * ‖(f : E)‖ ≤ ‖lam • (f : E) - A f‖

/-- [kallenberg2021], Theorem 17.25 (i): for any `f ∈ D` there are `f_n` in the domain of `A_n` with
`f_n → f` and `A_n f_n → A f` in norm. The set `D` is meant to be a core of `A`; the points of `D`
outside the domain of `A` play no role. -/
def ApproximatedOn (A : ℕ → E →ₗ.[ℝ] E) (A₀ : E →ₗ.[ℝ] E) (D : Submodule ℝ E) : Prop :=
  ∀ f : A₀.domain, (f : E) ∈ D → ∃ u : ∀ n, (A n).domain,
    Tendsto (fun n ↦ (u n : E)) atTop (𝓝 f) ∧ Tendsto (fun n ↦ A n (u n)) atTop (𝓝 (A₀ f))

end LinearPMap

namespace ProbabilityTheory

variable {S : Type*} [TopologicalSpace S] [R1Space S]

/-- [kallenberg2021], Lemma 17.13: the extension `T̂_t f = f(Δ) + T_t (f - f(Δ))` of the semigroup
`T` to the functions on `S ∪ {Δ}`. The function `T_t (f - f(Δ))` is in `C₀(S)`, and it has the value
`0` at `Δ`. As `S ∪ {Δ}` is compact, `C₀(OnePoint S, ℝ)` is the space of all continuous functions.
The values are given in `Kallenberg.compactifiedSemigroup_apply`. -/
noncomputable def compactifiedSemigroup (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (t : ℝ≥0) :
    C₀(OnePoint S, ℝ) →L[ℝ] C₀(OnePoint S, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
        (ContinuousMap.const (OnePoint S) (f OnePoint.infty) + (T t f.toContinuousMap.toZeroAtInfty).toOnePoint)
      map_add' := fun f g ↦ by
        have h : (f + g).toContinuousMap.toZeroAtInfty = f.toContinuousMap.toZeroAtInfty + g.toContinuousMap.toZeroAtInfty := by
          ext x
          change f x + g x - (f OnePoint.infty + g OnePoint.infty) = (f x - f OnePoint.infty) + (g x - g OnePoint.infty)
          ring
        ext x
        change (f OnePoint.infty + g OnePoint.infty) + (T t (f + g).toContinuousMap.toZeroAtInfty).toOnePoint x =
          (f OnePoint.infty + (T t f.toContinuousMap.toZeroAtInfty).toOnePoint x) +
            (g OnePoint.infty + (T t g.toContinuousMap.toZeroAtInfty).toOnePoint x)
        rw [h, map_add, ZeroAtInftyContinuousMap.toOnePoint_add, ContinuousMap.add_apply]
        ring
      map_smul' := fun c f ↦ by
        have h : (c • f).toContinuousMap.toZeroAtInfty = c • f.toContinuousMap.toZeroAtInfty := by
          ext x
          change c * f x - c * f OnePoint.infty = c * (f x - f OnePoint.infty)
          ring
        ext x
        change c * f OnePoint.infty + (T t (c • f).toContinuousMap.toZeroAtInfty).toOnePoint x =
          c * (f OnePoint.infty + (T t f.toContinuousMap.toZeroAtInfty).toOnePoint x)
        rw [h, map_smul, ZeroAtInftyContinuousMap.toOnePoint_smul, ContinuousMap.smul_apply, smul_eq_mul]
        ring }
    (1 + ‖T t‖ * 2) fun f ↦ by
      have hle : ∀ x, |f x| ≤ ‖f‖ := fun x ↦ f.toBCF.norm_coe_le_norm x
      have h2 : ‖f.toContinuousMap.toZeroAtInfty‖ ≤ 2 * ‖f‖ := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
        change |f x - f OnePoint.infty| ≤ 2 * ‖f‖
        calc |f x - f OnePoint.infty| ≤ |f x| + |f OnePoint.infty| := abs_sub _ _
          _ ≤ 2 * ‖f‖ := by linarith [hle x, hle OnePoint.infty]
      have h3 : ‖T t f.toContinuousMap.toZeroAtInfty‖ ≤ ‖T t‖ * (2 * ‖f‖) :=
        ((T t).le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
      change |f OnePoint.infty + (T t f.toContinuousMap.toZeroAtInfty).toOnePoint x| ≤ (1 + ‖T t‖ * 2) * ‖f‖
      have h4 : |(T t f.toContinuousMap.toZeroAtInfty).toOnePoint x| ≤ ‖T t‖ * (2 * ‖f‖) := by
        induction x using OnePoint.rec with
        | infty => simpa using by positivity
        | coe x => exact ((T t f.toContinuousMap.toZeroAtInfty).toBCF.norm_coe_le_norm x).trans h3
      calc _ ≤ |f OnePoint.infty| + |(T t f.toContinuousMap.toZeroAtInfty).toOnePoint x| := abs_add_le _ _
        _ ≤ (1 + ‖T t‖ * 2) * ‖f‖ := by linarith [hle OnePoint.infty]

end ProbabilityTheory
