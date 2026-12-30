/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Instances.Matrix
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.FunctionalConvergence.DefinitionsPaths

/-! # Definitions for stochastic equations and martingale problems

[kallenberg2021], Chapters 32 and 33.

Time is nonnegative, and the path space is the space of continuous paths with its locally uniform
topology. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v

/-! ### Definitions: the path space, functionals of paths -/

namespace ContinuousMap

section Paths

variable (E : Type*) [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

/-- [kallenberg2021], start of Chapter 32: the filtration `𝓖_t = σ {x_s ; s ≤ t}` induced by the
evaluations on the space of continuous paths. It is neither completed nor made right-continuous. -/
def evalFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, E)) :=
  Filtration.induced (fun (t : ℝ≥0) (x : C(ℝ≥0, E)) ↦ x t) fun t ↦ measurable_eval t

variable {E}

/-- [kallenberg2021], start of Chapter 32: `g` is a progressive function on `ℝ₊ × C(ℝ₊, E)`, for the
filtration induced by the evaluations. Then `g t x` depends only on the path `x` on `[0, t]`, see
`Kallenberg.eq_of_isProgressiveFunctional`. -/
def IsProgressiveFunctional {F : Type*} [TopologicalSpace F] (g : ℝ≥0 → C(ℝ≥0, E) → F) : Prop :=
  IsStronglyProgressive (evalFiltration E) g

omit [MeasurableSpace E] [BorelSpace E] in
/-- [kallenberg2021], after Lemma 32.1, the diffusion case: the functional `(t, x) ↦ g (x_t)` of a
function `g` of the state. -/
def stateFunctional {F : Type*} (g : E → F) (t : ℝ≥0) (x : C(ℝ≥0, E)) : F := g (x t)

omit [MeasurableSpace E] [BorelSpace E] in
open scoped Classical in
/-- A function `x`, as an element of the path space if it is continuous. Otherwise the value is the
constant path `x 0`, which plays no role. -/
noncomputable def ofPath (x : ℝ≥0 → E) : C(ℝ≥0, E) := if h : Continuous x then ⟨x, h⟩ else const _ (x 0)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The path `t ↦ φ (t, x)` of a jointly continuous flow `φ`. -/
def flowPath (φ : C(ℝ≥0 × E, E)) (x : E) : C(ℝ≥0, E) := φ.comp ((ContinuousMap.id ℝ≥0).prodMk (const ℝ≥0 x))

end Paths

/-- [kallenberg2021], formulas (8) and (12) of Chapter 32: the running supremum
`x*_t = sup_{s ≤ t} |x_s|` of a path, in `[0, ∞]`. It is finite. -/
noncomputable def runningNorm {E : Type*} [NormedAddCommGroup E] (x : C(ℝ≥0, E)) (t : ℝ≥0) : ℝ≥0∞ := ⨆ s ≤ t, ‖x s‖ₑ

end ContinuousMap

open ContinuousMap

namespace MeasureTheory

section Equations

variable {Ω : Type*} {m : MeasurableSpace Ω} {d r : ℕ}

/-! ### Definitions: stochastic equations -/

/-- The process `g(t, X)`, for a progressive functional `g`. It is computed as `g(t, X^t)`, where
`X^t` is `X` stopped at the fixed time `t`. So only the values of `X` on `[0, t]` are used, and the
definition makes sense when `X` is only defined and continuous before a lifetime `ζ`, for `t < ζ`.
For a continuous path the value is `g(t, X)`, see `Kallenberg.functionalAlong_eq`. -/
noncomputable def functionalAlong {E F : Type*} [TopologicalSpace E] (g : ℝ≥0 → C(ℝ≥0, E) → F) (X : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) : F :=
  g t (ofPath fun s ↦ X (min s t) ω)

/-- [kallenberg2021], formulas (2) and (3) of Chapter 32, before a time `ζ`: `S` is a version, on
`[0, ζ)`, of the right-hand side `S^i_t = X^i_0 + ∑_j ∫_0^t σ^i_j(s, X) dB^j_s + ∫_0^t b^i(s, X) ds`
of the equation `(σ, b)`, written `S_X` before Lemma 32.5. The condition
`∫_0^t (|σ(s, X)|² + |b(s, X)|) ds < ∞` for all `t < ζ`, almost surely, is explicit. As `|σ|²` is
the trace of `a = σ σ'`, it is condition (3) of the book. The coefficients are progressive, as
everywhere in the book: for others the integrals could be `0` only because the integrands are not
measurable. -/
structure IsSDEImageBefore (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)) (ζ : Ω → WithTop ℝ≥0)
    (X S : ℝ≥0 → Ω → Fin d → ℝ) : Prop where
  isProgressiveFunctional_sigma : IsProgressiveFunctional σ
  isProgressiveFunctional_b : IsProgressiveFunctional b
  lintegral_lt_top : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
    ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖functionalAlong σ X s ω i j‖ₑ ^ 2 + ∑ i, ‖functionalAlong b X s ω i‖ₑ) ∂lebesgueNNReal < ∞
  exists_integral : ∃ J : Fin d → Fin r → ℝ≥0 → Ω → ℝ,
    (∀ i j, IsSemimartingaleIntegralBefore 𝓕 P ζ (fun t ω ↦ B t ω j) (fun t ω ↦ functionalAlong σ X t ω i j) (J i j)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → ∀ i,
        S t ω i = X 0 ω i + ∑ j, J i j t ω + ∫ s in Set.Ioc 0 t, functionalAlong b X s ω i ∂lebesgueNNReal

/-- [kallenberg2021], formulas (1), (2), (3) and (11) of Chapter 32: `X` solves the equation
`(σ, b)`, `dX^i_t = ∑_j σ^i_j(t, X) dB^j_t + b^i(t, X) dt`, on the interval `[0, ζ)`, for the
filtration `𝓕` and the `𝓕`-Brownian motion `B`. The filtration is right-continuous and complete. The
time `ζ > 0` is predictable, as is the explosion time of the book, the limit of the times
`n ∧ inf {t ; |X_t| ≥ n}`. The process `X` is adapted, and almost surely continuous on `[0, ζ)`; its
values from `ζ` on do not matter. For `ζ = ⊤` the solution is defined for all times. -/
structure IsSDESolutionBefore (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)) (ζ : Ω → WithTop ℝ≥0)
    (X : ℝ≥0 → Ω → Fin d → ℝ) : Prop where
  isRightContinuous : 𝓕.IsRightContinuous
  isCompleteFor : 𝓕.IsCompleteFor P
  isFiltrationBrownianVec : IsFiltrationBrownianVec 𝓕 P B
  isPredictableTime : IsPredictableTime 𝓕 P ζ
  pos : ∀ᵐ ω ∂P, 0 < ζ ω
  adapted : Adapted 𝓕 X
  continuousOn : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) {t | (t : WithTop ℝ≥0) < ζ ω}
  isSDEImageBefore : IsSDEImageBefore σ b 𝓕 P B ζ X X

/-- [kallenberg2021], after formula (11) of Chapter 32: the lifetime `ζ` is an explosion time of
`X`: almost surely, if `ζ < ∞` then `X` is unbounded on `[0, ζ)`. For paths that are continuous on
`[0, ζ)`, this says that `ζ = sup_n inf {t < ζ ; |X_t| ≥ n}` where `ζ < ∞`. The values from `ζ` on
do not matter. -/
def IsExplosionTime {E : Type*} [NormedAddCommGroup E] (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → E) : Prop :=
  ∀ᵐ ω ∂P, ζ ω ≠ ⊤ → ∀ K : ℝ, ∃ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω ∧ K ≤ ‖X t ω‖

/-- [kallenberg2021], before Lemma 32.5: for a random continuous path `X`, the random continuous
path `S` is a version of the right-hand side `S_X` of the equation `(σ, b)`, at all times. -/
def IsSDEImage (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (X S : Ω → C(ℝ≥0, Fin d → ℝ)) : Prop :=
  IsSDEImageBefore σ b 𝓕 P (fun t ω ↦ B ω t) (fun _ ↦ ⊤) (fun t ω ↦ X ω t) fun t ω ↦ S ω t

/-- [kallenberg2021], formulas (1) to (3) of Chapter 32: the pair `(X, B)` of random continuous
paths solves the equation `(σ, b)` for the filtration `𝓕`, at all times. It is the relation
`IsSDESolutionBefore` for `ζ = ⊤`. As `𝓕` is complete, it is no restriction to have continuous paths
for every `ω`. -/
def IsSDESolution (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (X : Ω → C(ℝ≥0, Fin d → ℝ)) : Prop :=
  IsSDESolutionBefore σ b 𝓕 P (fun t ω ↦ B ω t) (fun _ ↦ ⊤) fun t ω ↦ X ω t

/-- [kallenberg2021], before Theorem 32.14: a basic triple `(𝓕, B, ξ)`: a filtration,
right-continuous and complete, an `𝓕`-Brownian motion `B` in `ℝ^r` and an `𝓕 0`-measurable random
vector `ξ`. -/
structure IsBasicTriple (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (ξ : Ω → Fin d → ℝ) :
    Prop where
  isRightContinuous : 𝓕.IsRightContinuous
  isCompleteFor : 𝓕.IsCompleteFor P
  isFiltrationBrownianVec : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t
  measurable_initial : Measurable[𝓕 0] ξ

end Equations

/-! ### Definitions: weak and strong existence, uniqueness -/

section Existence

variable {d r : ℕ}

/-- [kallenberg2021], Theorem 32.7 (i): the equation `(σ, b)` has a weak solution whose law on the
path space is `Q`: on some filtered probability space there is a solution `(X, B)` such that `X` has
the law `Q`. -/
def IsWeakSolutionLaw (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (Q : Measure C(ℝ≥0, Fin d → ℝ)) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
    (X : Ω → C(ℝ≥0, Fin d → ℝ)), IsProbabilityMeasure P ∧ IsSDESolution σ b 𝓕 P B X ∧ P.map X = Q

/-- [kallenberg2021], after Lemma 32.1: weak existence holds for the equation `(σ, b)` and the
initial law `μ`. -/
def WeakExistence (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (μ : Measure (Fin d → ℝ)) : Prop :=
  ∃ Q, IsWeakSolutionLaw σ b Q ∧ Q.map (fun x ↦ x 0) = μ

/-- [kallenberg2021], after Lemma 32.1: uniqueness in law holds for the equation `(σ, b)` and the
initial law `μ`: all weak solutions with this initial law have the same law. It holds if there is no
solution. -/
def UniquenessInLaw (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (μ : Measure (Fin d → ℝ)) : Prop :=
  ∀ Q Q', IsWeakSolutionLaw σ b Q → IsWeakSolutionLaw σ b Q' → Q.map (fun x ↦ x 0) = μ → Q'.map (fun x ↦ x 0) = μ → Q = Q'

/-- [kallenberg2021], after Lemma 32.1: pathwise uniqueness holds for the equation `(σ, b)` and the
initial law `μ`: two solutions on the same filtered probability space, for the same Brownian motion
`B`, with the same initial value almost surely, of law `μ`, are almost surely equal at all times. -/
def PathwiseUniqueness (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (μ : Measure (Fin d → ℝ)) : Prop :=
  ∀ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
    (X Y : Ω → C(ℝ≥0, Fin d → ℝ)), IsProbabilityMeasure P → IsSDESolution σ b 𝓕 P B X → IsSDESolution σ b 𝓕 P B Y →
      (∀ᵐ ω ∂P, X ω 0 = Y ω 0) → P.map (fun ω ↦ X ω 0) = μ → ∀ᵐ ω ∂P, X ω = Y ω

/-- [kallenberg2021], after Lemma 32.1: strong existence holds for the equation `(σ, b)` and the
initial law `μ`: for every basic triple `(𝓕, B, ξ)` such that `ξ` has the law `μ`, there is a strong
solution, that is a solution `X` for `𝓕` and `B` with `X_0 = ξ` almost surely. -/
def StrongExistence (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (μ : Measure (Fin d → ℝ)) : Prop :=
  ∀ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
    (ξ : Ω → Fin d → ℝ), IsProbabilityMeasure P → IsBasicTriple 𝓕 P B ξ → P.map ξ = μ →
      ∃ X : Ω → C(ℝ≥0, Fin d → ℝ), IsSDESolution σ b 𝓕 P B X ∧ ∀ᵐ ω ∂P, X ω 0 = ξ ω

end Existence

/-! ### Definitions: regularity of the coefficients -/

section Coefficients

variable {d r : ℕ}

/-- [kallenberg2021], Theorem 32.3: the coefficients `σ` and `b` are bounded. -/
def IsBoundedCoefficients (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) : Prop :=
  ∃ K : ℝ, ∀ t x, (∀ i j, |σ t x i j| ≤ K) ∧ ∀ i, |b t x i| ≤ K

/-- [kallenberg2021], formula (8) of Chapter 32: the Lipschitz condition
`|σ(t, x) - σ(t, y)| + |b(t, x) - b(t, y)| ≤ C sup_{s ≤ t} |x_s - y_s|`. The constant `C` may depend
on a bound `T` of the times `t`, which is more general than in the book. -/
def IsLipschitzCoefficients (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ t ≤ T, ∀ x y : C(ℝ≥0, Fin d → ℝ),
    (∀ i j, ‖σ t x i j - σ t y i j‖ₑ ≤ C * (x - y).runningNorm t) ∧ ∀ i, ‖b t x i - b t y i‖ₑ ≤ C * (x - y).runningNorm t

/-- [kallenberg2021], formula (12) of Chapter 32: the condition of linear growth
`|σ(t, x)| + |b(t, x)| ≤ C (1 + sup_{s ≤ t} |x_s|)`. The constant `C` may depend on a bound `T` of
the times `t`, which is more general than in the book. -/
def HasLinearGrowthCoefficients (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) :
    Prop :=
  ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ t ≤ T, ∀ x : C(ℝ≥0, Fin d → ℝ),
    (∀ i j, ‖σ t x i j‖ₑ ≤ C * (1 + x.runningNorm t)) ∧ ∀ i, ‖b t x i‖ₑ ≤ C * (1 + x.runningNorm t)

/-- [kallenberg2021], formula (1) of Chapter 33: the coefficient `σ(X_t)` of a real equation, for
one Brownian motion, as a matrix with one entry. -/
def scalarDiffusion (σ : ℝ → ℝ) : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
  stateFunctional fun x ↦ Matrix.of fun _ _ ↦ σ (x 0)

/-- [kallenberg2021], formula (1) of Chapter 33: the coefficient `b(X_t)` of a real equation, as a
vector with one coordinate. -/
def scalarDrift (b : ℝ → ℝ) : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → Fin 1 → ℝ := stateFunctional fun x _ ↦ b (x 0)

/-- [kallenberg2021], formula (9) of Chapter 33: `∫_0^ε w(σ, h)⁻² dh = ∞` for every `ε > 0`, where
`w(σ, ·)` is the modulus of continuity of `σ` on `ℝ`. The inverse is that of `[0, ∞]`: it is `∞`
where `w = 0`, so the condition holds for a constant `σ`. -/
def HasDivergentModulus (σ : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∫⁻ h in Set.Ioc 0 ε, (modulusOfContinuityOn Set.univ σ h)⁻¹ ^ 2 = ∞

end Coefficients

/-! ### Definitions: the local martingale problem -/

section MartingaleProblem

variable {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}

/-- [kallenberg2021], formulas (14) and (15) of Chapter 32: the number
`½ ∑ a^{ij} ∂²_{ij} f(x) + ∑ b^i ∂_i f(x)`, for a matrix `a` and a vector `b`. The operator `A` of
the diffusion case is `x ↦ secondOrderOperator (a x) (b x) f x`. -/
noncomputable def secondOrderOperator (a : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  1 / 2 * ∑ i, ∑ j, a i j * partialDeriv i (partialDeriv j f) x + ∑ i, b i * partialDeriv i f x

/-- [kallenberg2021], formula (13) of Chapter 32: the process
`M^f_t = f(x_t) - f(x_0) - ∫_0^t A_s f(x) ds`, as a function of the path `x`, where
`A_s f(x) = ½ ∑ a^{ij}(s, x) ∂²_{ij} f(x_s) + ∑ b^i(s, x) ∂_i f(x_s)`. The integral is `0` if it
does not exist. -/
noncomputable def martingaleProblemProcess (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) : ℝ :=
  f (x t) - f (x 0) - ∫ s in Set.Ioc 0 t, secondOrderOperator (a s x) (b s x) f (x s) ∂lebesgueNNReal

/-- [kallenberg2021], before Theorem 32.7: the random continuous path `X` solves the local
martingale problem for `(a, b)` and the filtration `𝓕`: it is adapted, and `M^f` is a local
martingale for every infinitely differentiable `f` with compact support. The condition
`∫_0^t (|a(s, X)| + |b(s, X)|) ds < ∞` for all `t`, almost surely, is explicit, and the coefficients
are progressive: otherwise a path could solve the problem only because an integral that does not
exist is `0` in Lean. -/
structure IsLocalMartingaleProblemSolution (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : Ω → C(ℝ≥0, Fin d → ℝ)) : Prop where
  isProgressiveFunctional_a : IsProgressiveFunctional a
  isProgressiveFunctional_b : IsProgressiveFunctional b
  adapted : Adapted 𝓕 fun t ω ↦ X ω t
  lintegral_lt_top : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖a s (X ω) i j‖ₑ + ∑ i, ‖b s (X ω) i‖ₑ) ∂lebesgueNNReal < ∞
  isLocalMartingale : ∀ f ∈ smoothCompactSupport (Fin d → ℝ), IsLocalMartingale 𝓕 P fun t ω ↦ martingaleProblemProcess a b f t (X ω)

/-- [kallenberg2021], before Theorem 32.7: the probability measure `Q` on the path space solves the
local martingale problem for `(a, b)`: the canonical process does, under `Q`, for the filtration of
the evaluations. This filtration is the raw one; the completed or right-continuous ones give the
same notion, see `Kallenberg.isLocalMartingaleProblemLaw_iff_exists`. -/
structure IsLocalMartingaleProblemLaw (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) (Q : Measure C(ℝ≥0, Fin d → ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure Q
  isLocalMartingaleProblemSolution : IsLocalMartingaleProblemSolution a b (evalFiltration (Fin d → ℝ)) Q id

/-- [kallenberg2021], before Theorem 32.7: the local martingale problem for `(a, b)` with initial
law `μ` is well posed, and `Q` is its unique solution, written `P_μ` in the book, and `P_x` if
`μ = δ_x`. -/
structure IsUniqueLocalMartingaleProblemLaw (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) (μ : Measure (Fin d → ℝ)) (Q : Measure C(ℝ≥0, Fin d → ℝ)) : Prop where
  isLocalMartingaleProblemLaw : IsLocalMartingaleProblemLaw a b Q
  map_eval_zero : Q.map (fun x ↦ x 0) = μ
  eq_of_isLocalMartingaleProblemLaw : ∀ Q', IsLocalMartingaleProblemLaw a b Q' → Q'.map (fun x ↦ x 0) = μ → Q' = Q

/-- [kallenberg2021], before Theorem 32.7: the local martingale problem for `(a, b)` with initial
law `μ` is well posed: it has exactly one solution. -/
def IsWellPosed (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (μ : Measure (Fin d → ℝ)) : Prop :=
  ∃ Q, IsUniqueLocalMartingaleProblemLaw a b μ Q

/-- [kallenberg2021], Theorem 32.11 (ii): the operator `G` on `C₀(ℝ^d)`, with a domain, extends the
operator `A f(x) = ½ ∑ a^{ij}(x) ∂²_{ij} f(x) + ∑ b^i(x) ∂_i f(x)` defined for infinitely
differentiable `f` with compact support. -/
def _root_.LinearPMap.ExtendsSecondOrderOperator (G : C₀(Fin d → ℝ, ℝ) →ₗ.[ℝ] C₀(Fin d → ℝ, ℝ))
    (a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  ∃ hD : smoothCompactSupport (Fin d → ℝ) ≤ G.domain, ∀ (f : smoothCompactSupport (Fin d → ℝ)) (x : Fin d → ℝ),
    G ⟨f, hD f.2⟩ x = secondOrderOperator (a x) (b x) f.1 x

end MartingaleProblem

/-! ### Definitions: functional solutions, linear equations -/

section Functional

variable {d r : ℕ}

variable (d r) in
/-- [kallenberg2021], before Theorem 32.14: on the space `ℝ^d × C(ℝ₊, ℝ^r)`, with the identity map
`(ξ, B)`, the filtration `𝓖_t = σ {ξ, B^t}`, where `B^t` is `B` stopped at `t`. It is not completed.
-/
def driverFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace ((Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)))) where
  seq t := MeasurableSpace.comap Prod.fst inferInstance ⊔ MeasurableSpace.comap Prod.snd (evalFiltration (EuclideanSpace ℝ (Fin r)) t)
  mono' _ _ hst := sup_le_sup_left (MeasurableSpace.comap_mono ((evalFiltration _).mono hst)) _
  le' t := sup_le measurable_fst.comap_le ((MeasurableSpace.comap_mono ((evalFiltration _).le t)).trans measurable_snd.comap_le)

/-- [kallenberg2021], before Theorem 32.14: the map `F : ℝ^d × C(ℝ₊, ℝ^r) → C(ℝ₊, ℝ^d)` is
universally adapted: for every `t`, `F_t` is measurable for the universal completion `⋂_μ 𝓖_t^μ`,
where `𝓖_t^μ` is the completion of `𝓖_t` for `μ ⊗ W`, and `W` is the law of Brownian motion in
`ℝ^r`. The law `W` exists and is unique, see `Kallenberg.existsUnique_isBrownianVec_eval`. -/
def IsUniversallyAdapted (F : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) → C(ℝ≥0, Fin d → ℝ)) : Prop :=
  ∀ (μ : Measure (Fin d → ℝ)) (W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin r))), IsProbabilityMeasure μ → IsProbabilityMeasure W →
    IsBrownianVec (fun t w ↦ w t) W → ∀ t : ℝ≥0,
      Measurable[(μ.prod W).completionWithin (driverFiltration d r t) ((driverFiltration d r).le t)] fun p ↦ F p t

/-- [kallenberg2021], Proposition 32.2: `X` solves the linear equation `dX = dU + X dV`, for real
continuous semi-martingales `U` and `V`: it is adapted, and almost surely
`X = X_0 + (U - U_0) + X · V` at all times. -/
structure IsLinearEquationSolution {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (U V X : ℝ≥0 → Ω → ℝ) :
    Prop where
  adapted : Adapted 𝓕 X
  exists_integral : ∃ J : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P V X J ∧
    Indistinguishable P X fun t ω ↦ X 0 ω + (U t ω - U 0 ω) + J t ω

end Functional

end MeasureTheory
