/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.SmoothFunctionSpaceChecks
public import Kallenberg.Internal.Feller.LevyProcessChecks
public import Kallenberg.Internal.Feller.LevyProcessExistence
public import Kallenberg.Internal.Feller.LevyOperatorChecks

/-! # Characteristics of Lévy processes

[kallenberg2021], 17.10.

For a Lévy process, the characteristics are those of the law of `X_1`. The Lévy operator is meant
for bounded functions of class `C^2`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions -/

section LevyChecks

variable {d : ℕ}

/-- Check of `ZeroAtInftyContinuousMap.smoothSubmodule`, on `ℝᵈ`: `f` is in `C₀^∞` iff it is
infinitely differentiable and all its partial derivatives `∂_{i₁} ⋯ ∂_{iₙ} f`, of all orders `n`,
are in `C₀(ℝᵈ)`. -/
theorem mem_smoothSubmodule_iff (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) :
    f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d)) ↔
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ ∀ (n : ℕ) (i : Fin n → Fin d), ∃ g : C₀(EuclideanSpace ℝ (Fin d), ℝ),
        ∀ x, g x = iteratedFDeriv ℝ n f x fun k ↦ EuclideanSpace.single (i k) 1 := by
  exact Kallenberg.Internal.Feller.mem_smoothSubmodule_iff f

/-- Check of `ZeroAtInftyContinuousMap.smoothSubmodule`: on `ℝᵈ` it contains all smooth functions
with compact support, and it is dense in `C₀(ℝᵈ)`. -/
theorem smoothSubmodule_dense_and_hasCompactSupport_mem :
    Dense (ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d)) : Set C₀(EuclideanSpace ℝ (Fin d), ℝ)) ∧
      ∀ f : C₀(EuclideanSpace ℝ (Fin d), ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f →
        f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d)) := by
  exact Kallenberg.Internal.Feller.smoothSubmodule_dense_and_hasCompactSupport_mem

/-- Check of `IsLevyProcess`: the measure is a probability measure and the variables are almost
everywhere measurable, although this is not written in the definition. -/
theorem IsLevyProcess.isProbabilityMeasure_and_aemeasurable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] {X : ℝ≥0 → Ω → E} (hX : IsLevyProcess X P) :
    IsProbabilityMeasure P ∧ ∀ t, AEMeasurable (X t) P := by
  exact Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX

/-- [kallenberg2021], Theorems 7.5 and 16.2: the characteristics `(a, b, ν)` of a Lévy process `X`
in `ℝᵈ` are those of the infinitely divisible law of `X_1`. They exist and are unique. -/
theorem IsLevyProcess.existsUnique_hasCharacteristics {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P) :
    ∃! T : LevyTriple d, HasCharacteristics (P.map (X 1)) T := by
  exact Kallenberg.Internal.Feller.IsLevyProcess_existsUnique_hasCharacteristics hX

/-- [kallenberg2021], Theorem 16.2, last assertion: every triple `(a, b, ν)` is the triple of some
Lévy process in `ℝᵈ`. -/
theorem exists_isLevyProcess_hasCharacteristics (T : LevyTriple d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      (∀ t, Measurable (X t)) ∧ IsLevyProcess X P ∧ HasCharacteristics (P.map (X 1)) T := by
  exact Kallenberg.Internal.Feller.exists_isLevyProcess_hasCharacteristics T

/-- Check of `LevyTriple.levyOperator`: the integrand is integrable for the Lévy measure if `f` is
bounded and of class `C²`. So the integral is not a junk value. -/
theorem integrable_levyOperator (T : LevyTriple d) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hb : ∃ C, ∀ x, |f x| ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ f (x + y) - f x - {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ f x y) y) T.levy := by
  exact Kallenberg.Internal.Feller.integrable_levyOperator T hf hb x

/-- [kallenberg2021], after Theorem 17.10: apart from the compensation of the small jumps, the jump
part of the operator has the form of Proposition 17.2. Precisely, if `ν` is finite, `a = 0`, and the
drift `b = ∫_{|y| ≤ 1} y ν(dy)` cancels the compensation, then the operator of `(a, b, ν)` is
`f ↦ ∫ (f(z) - f(x)) α(x, dz)`, for the rate kernel `α(x, ·)`, the image of `ν` under `y ↦ x + y`.
-/
theorem levyOperator_eq_jumpGenerator (T : LevyTriple d) [IsFiniteMeasure T.levy] (hcov : T.cov = 0)
    (hdrift : T.drift = ∫ y in {y | ‖y‖ ≤ 1}, y ∂T.levy)
    {α : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} (hα : ∀ x, α x = T.levy.map fun y ↦ x + y)
    (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    T.levyOperator f x = α.jumpGenerator f x := by
  exact Kallenberg.Internal.Feller.levyOperator_eq_jumpGenerator T hcov hdrift hα f x

end LevyChecks

end Kallenberg

