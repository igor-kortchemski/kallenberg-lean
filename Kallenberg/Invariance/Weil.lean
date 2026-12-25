/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.Groups
public import Kallenberg.Kernel.Disintegration
public import Kallenberg.Measure.Localized
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.Real
public import Kallenberg.Internal.Measure.Weil

/-! # Weil's lemma for the construction of Haar measure

[kallenberg2021], 3.9. -/

@[expose] public section

open scoped Classical ENNReal NNReal Topology MeasureTheory
open Set Filter Function
open MeasureTheory ProbabilityTheory
open ProbabilityTheory.Kernel

set_option linter.unusedSectionVars false

namespace Kallenberg

/-- Weil's normalized covering ratio, with a fixed nonzero reference function `f₀`, as in the
construction preceding [kallenberg2021], Lemma 3.9. The finite coverings use nonnegative real
coefficients and left translates. -/
noncomputable def weilLambda {G : Type*} [Mul G] (f₀ f g : G → ℝ) : ℝ :=
  (sInf {a : ℝ | ∃ (n : ℕ) (c : Fin n → ℝ≥0) (s : Fin n → G),
      a = ∑ k, (c k : ℝ) ∧ ∀ x, f x ≤ ∑ k, (c k : ℝ) * g (s k * x)}) /
    (sInf {a : ℝ | ∃ (n : ℕ) (c : Fin n → ℝ≥0) (s : Fin n → G),
      a = ∑ k, (c k : ℝ) ∧ ∀ x, f₀ x ≤ ∑ k, (c k : ℝ) * g (s k * x)})

example {G : Type*} [Mul G] (f₀ f g : G → ℝ) :
    weilLambda f₀ f g =
      (sInf {a : ℝ | ∃ (n : ℕ) (c : Fin n → ℝ≥0) (s : Fin n → G),
        a = ∑ k, (c k : ℝ) ∧ ∀ x, f x ≤ ∑ k, (c k : ℝ) * g (s k * x)}) /
      (sInf {a : ℝ | ∃ (n : ℕ) (c : Fin n → ℝ≥0) (s : Fin n → G),
        a = ∑ k, (c k : ℝ) ∧ ∀ x, f₀ x ≤ ∑ k, (c k : ℝ) * g (s k * x)}) := rfl

/-- [kallenberg2021], Lemma 3.9 (Weil), on an lcscH group: near super-additivity of the
normalized covering ratios on arbitrarily small nonempty open support domains. -/
theorem exists_isOpen_add_le_weilLambda_add_add {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    (f₀ : G → ℝ) (hf₀c : Continuous f₀) (hf₀s : HasCompactSupport f₀)
    (hf₀nonneg : ∀ x, 0 ≤ f₀ x) (hf₀ne : f₀ ≠ 0)
    (f f' : G → ℝ) (hfc : Continuous f) (hf'c : Continuous f')
    (hfs : HasCompactSupport f) (hf's : HasCompactSupport f')
    (hfnonneg : ∀ x, 0 ≤ f x) (hf'nonneg : ∀ x, 0 ≤ f' x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ ∀ g : G → ℝ,
      Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) → g ≠ 0 → tsupport g ⊆ U →
      weilLambda f₀ f g + weilLambda f₀ f' g ≤
        weilLambda f₀ (f + f') g + ε := by
  exact Internal.Measure.exists_weil_superadditive f₀ hf₀c hf₀s hf₀nonneg hf₀ne f f' hfc hf'c
    hfs hf's hfnonneg hf'nonneg ε hε

end Kallenberg
