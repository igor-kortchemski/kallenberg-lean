/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.EllipticOperatorChecks
public import Kallenberg.Internal.StochasticEquations.StateCoefficientChecks
public import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
public import Kallenberg.Internal.StochasticEquations.WeakMartingaleSolutions
public import Kallenberg.Internal.StochasticEquations.BrownianEquation
public import Kallenberg.Internal.StochasticEquations.BrownianReconstruction

/-! # Weak solutions and local martingale problems

[kallenberg2021], 32.7, 32.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v

open ContinuousMap

namespace Kallenberg

/-! ### Checks of the definitions: the local martingale problem -/

section MartingaleProblemChecks

variable {d : ℕ} {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- Check of `secondOrderOperator`: up to the identification of `ℝ^d` with its Euclidean version, it
is the elliptic operator of Theorem 17.24 with `c = 0`. -/
theorem ellipticOperator_comp_ofLp_eq (a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : (Fin d → ℝ) → Fin d → ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticOperator (fun y ↦ a (WithLp.ofLp y)) (fun y ↦ b (WithLp.ofLp y)) (fun _ ↦ 0) (fun y ↦ f (WithLp.ofLp y)) x =
      secondOrderOperator (a (WithLp.ofLp x)) (b (WithLp.ofLp x)) f (WithLp.ofLp x) := by
  exact Kallenberg.Internal.StochasticEquations.ellipticOperator_comp_ofLp_eq a b hf x

/-- Check of `IsLocalMartingaleProblemLaw`: `Q` solves the local martingale problem for `(a, b)` iff
it is the law of a process that solves it for some filtration on some probability space. In that
case the canonical process also solves it for the right-continuous and completed filtration. So the
choice of the filtration plays no role. -/
theorem isLocalMartingaleProblemLaw_iff_exists (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} :
    (IsLocalMartingaleProblemLaw a b Q ↔
      ∃ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (X : Ω → C(ℝ≥0, Fin d → ℝ)),
        IsProbabilityMeasure P ∧ IsLocalMartingaleProblemSolution a b 𝓕 P X ∧ P.map X = Q) ∧
      (IsLocalMartingaleProblemLaw a b Q →
        IsLocalMartingaleProblemSolution (Ω := NullMeasurableSpace C(ℝ≥0, Fin d → ℝ) Q) a b
          ((evalFiltration (Fin d → ℝ)).augmentation Q) Q.completion fun x ↦ x) := by
  exact Kallenberg.Internal.StochasticEquations.isLocalMartingaleProblemLaw_iff_exists ha hb

/-- [kallenberg2021], before Theorem 32.7: for bounded `a` and `b`, the law `Q` solves the local
martingale problem iff every `M^f` is a true martingale. Then one speaks of the martingale problem.
-/
theorem isLocalMartingaleProblemLaw_iff_martingale (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients a b) {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q] :
    IsLocalMartingaleProblemLaw a b Q ↔
      ∀ f ∈ smoothCompactSupport (Fin d → ℝ), Martingale (martingaleProblemProcess a b f) (evalFiltration (Fin d → ℝ)) Q := by
  exact Kallenberg.Internal.StochasticEquations.isLocalMartingaleProblemLaw_iff_martingale ha hb hbdd

/-- The integrability condition in `IsLocalMartingaleProblemLaw` and in `IsSDESolution` cannot be
omitted. Take `d = 1`, `σ = 0` and `b(t, x) = 1 / t`. For the constant path `0` every `M^f` is `0`,
in Lean, since an integral that does not exist is `0`. But no process solves the equation, and the
constant path does not solve the local martingale problem. -/
theorem martingale_and_not_isLocalMartingaleProblemLaw_inv_time :
    (∀ f ∈ smoothCompactSupport (Fin 1 → ℝ), Martingale
      (martingaleProblemProcess (fun _ _ ↦ 0) (fun (t : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) _ ↦ (t : ℝ)⁻¹) f) (evalFiltration (Fin 1 → ℝ))
        (Measure.dirac (0 : C(ℝ≥0, Fin 1 → ℝ)))) ∧
      ¬ IsLocalMartingaleProblemLaw (fun _ _ ↦ 0) (fun (t : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) _ ↦ (t : ℝ)⁻¹)
        (Measure.dirac (0 : C(ℝ≥0, Fin 1 → ℝ))) ∧
      ∀ Q, ¬ IsWeakSolutionLaw (r := 1) (fun _ _ ↦ 0) (fun (t : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) _ ↦ (t : ℝ)⁻¹) Q := by
  exact Kallenberg.Internal.StochasticEquations.martingale_and_not_isLocalMartingaleProblemLaw_inv_time

/-- Check of `LinearPMap.ExtendsSecondOrderOperator`: the generator of the constant semigroup
`T_t = 1` extends the operator with coefficients `0`. -/
theorem extendsSecondOrderOperator_semigroupGenerator_id (d : ℕ) :
    (semigroupGenerator fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(Fin d → ℝ, ℝ)).ExtendsSecondOrderOperator (fun _ ↦ 0) fun _ ↦ 0 := by
  exact Kallenberg.Internal.StochasticEquations.extendsSecondOrderOperator_semigroupGenerator_id d

end MartingaleProblemChecks

/-! ### Checks of the definitions: existence, uniqueness, conditions on the coefficients -/

section ExistenceChecks

/-- Check of `IsLipschitzCoefficients` and `HasLinearGrowthCoefficients`: in the diffusion case both
hold if `σ` and `b` are Lipschitz continuous on `ℝ^d`, entry by entry. -/
theorem isLipschitzCoefficients_and_hasLinearGrowthCoefficients_stateFunctional {d r : ℕ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {K : ℝ≥0} (hσ : ∀ i j, LipschitzWith K fun x ↦ σ x i j) (hb : ∀ i, LipschitzWith K fun x ↦ b x i) :
    IsLipschitzCoefficients (stateFunctional σ) (stateFunctional b) ∧ HasLinearGrowthCoefficients (stateFunctional σ) (stateFunctional b) := by
  exact Kallenberg.Internal.StochasticEquations.isLipschitzCoefficients_and_hasLinearGrowthCoefficients_stateFunctional hσ hb

/-- Check of the notions of existence and uniqueness: for the equation `dX = dB` in `ℝ^d`, whose
solutions are `X_0 + B`, all of them hold for every initial law, and the local martingale problem
for the unit matrix and the drift `0` is well posed. -/
theorem existence_and_uniqueness_brownian (d : ℕ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    WeakExistence (d := d) (r := d) (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ ∧ UniquenessInLaw (d := d) (r := d) (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ ∧
      StrongExistence (d := d) (r := d) (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ ∧
        PathwiseUniqueness (d := d) (r := d) (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ ∧ IsWellPosed (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ := by
  exact Kallenberg.Internal.StochasticEquations.existence_and_uniqueness_brownian d μ

/-- Check of `IsUniversallyAdapted`: the map `F(x, w) = x + w`, which gives the solutions of
`dX = dB`, is measurable and universally adapted. -/
theorem exists_isUniversallyAdapted_add (d : ℕ) :
    ∃ F : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → C(ℝ≥0, Fin d → ℝ), (∀ x w t i, F (x, w) t i = x i + w t i) ∧ Measurable F ∧
      IsUniversallyAdapted F := by
  exact Kallenberg.Internal.StochasticEquations.exists_isUniversallyAdapted_add d

end ExistenceChecks

/-! ### 32.7 and 32.8: weak solutions and martingale problems -/

section WeakSolutions

variable {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- [kallenberg2021], Theorem 32.7 (Stroock and Varadhan): for progressive `σ` and `b`, and a
probability measure `Q` on the path space, the equation `(σ, b)` has a weak solution with law `Q`
iff `Q` solves the local martingale problem for `(σ σ', b)`. The local integrability of `σ σ'` and
`b` along the paths is part of both notions. -/
theorem isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (Q : Measure C(ℝ≥0, Fin d → ℝ)) :
    IsWeakSolutionLaw σ b Q ↔ IsLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose) b Q := by
  exact Kallenberg.Internal.StochasticEquations.isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσ hb Q

/-- [kallenberg2021], Lemma 32.8: for progressive `σ` and `b` there is a measurable map `F` with the
following property. Let `X` have a law `Q` that solves the local martingale problem for `(σ σ', b)`,
and let `ϑ` be uniform on `[0, 1]` and independent of `X`. Then (i) `B = F(Q, X, ϑ)` is a Brownian
motion in `ℝ^r`, and (ii) the pair `(X, B)` solves the equation `(σ, b)` for its induced filtration,
made right-continuous and complete. The completed filtration lives on the completed sample space,
which has the same points as `Ω`. -/
theorem exists_measurable_brownian_of_isLocalMartingaleProblemLaw (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) :
    ∃ (F : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, Fin d → ℝ) × unitInterval → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
      (hF : Measurable F), ∀ (Ω : Type u) (_m : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → C(ℝ≥0, Fin d → ℝ)) (ϑ : Ω → unitInterval)
        (Q : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) (hX : Measurable X) (hϑ : Measurable ϑ), IsProbabilityMeasure P →
          IsLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose) b Q → P.map X = Q → HasLaw ϑ volume P → IndepFun X ϑ P →
            IsBrownianVec (fun t ω ↦ F (Q, X ω, ϑ ω) t) P ∧
              IsSDESolution (Ω := NullMeasurableSpace Ω P) σ b
                (((evalFiltration (Fin d → ℝ)).comap X hX ⊔ (evalFiltration (EuclideanSpace ℝ (Fin r))).comap
                  (fun ω ↦ F (Q, X ω, ϑ ω)) (hF.comp (measurable_const.prodMk (hX.prodMk hϑ)))).augmentation P)
                P.completion (fun ω ↦ F (Q, X ω, ϑ ω)) X := by
  exact Kallenberg.Internal.StochasticEquations.exists_measurable_brownian_of_isLocalMartingaleProblemLaw hσ hb

end WeakSolutions

end Kallenberg

