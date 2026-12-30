/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsExchangeableLimits
public import Kallenberg.Internal.Exchangeability.AtomTruncation
public import Kallenberg.Internal.Exchangeability.DirectedLaws
public import Kallenberg.Internal.Exchangeability.GridPaths
public import Kallenberg.Internal.Exchangeability.JumpClosure
public import Kallenberg.Internal.Exchangeability.MassTails
public import Kallenberg.Internal.Exchangeability.PairRecovery
public import Kallenberg.Internal.Exchangeability.PairWeakTests
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Directing pairs of exchangeable processes on the unit interval

[kallenberg2021], 27.10, 27.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

/-- Check of `IsExchangeableProcessDirectedBy`: a process as in formula (11), on its own probability
space, is directed by the pair of formula (12). -/
theorem isExchangeableProcessDirectedBy_of_isBridgeJumpRepresentation {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ}
    {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ} {τ : ℕ → Ω → I} (h : IsBridgeJumpRepresentation X α σ β B τ P) :
    IsExchangeableProcessDirectedBy X α (fun ω ↦ bridgeJumpMeasure (σ ω) fun j ↦ β j ω) P := by
  exact Kallenberg.Internal.Exchangeability.isExchangeableProcessDirectedBy_of_isBridgeJumpRepresentation h

/-- Check of `IsExchangeableProcessDirectedBy`, from Theorem 27.10: a real process on `[0, 1]` is
exchangeable iff it is directed by some pair `(α, ν)`, defined on the same probability space. -/
theorem isExchangeableProcess_iff_exists_isExchangeableProcessDirectedBy {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : I → Ω → ℝ} (hX : ∀ t, AEMeasurable (X t) P) :
    IsExchangeableProcess X P ↔ ∃ (α : Ω → ℝ) (ν : Ω → Measure ℝ), IsExchangeableProcessDirectedBy X α ν P := by
  exact Kallenberg.Internal.Exchangeability.isExchangeableProcess_iff_exists_isExchangeableProcessDirectedBy hX

/-- Check of `IsExchangeableProcessDirectedBy`: a process determines almost surely the pair that
directs it. -/
theorem ae_eq_and_ae_eq_of_isExchangeableProcessDirectedBy {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ} {α α' : Ω → ℝ}
    {ν ν' : Ω → Measure ℝ} (h : IsExchangeableProcessDirectedBy X α ν P) (h' : IsExchangeableProcessDirectedBy X α' ν' P) :
    α =ᵐ[P] α' ∧ ν =ᵐ[P] ν' := by
  exact Kallenberg.Internal.Exchangeability.ae_eq_and_ae_eq_of_isExchangeableProcessDirectedBy h h'

/-- Check of `IsExchangeableProcessDirectedBy`: the directing measure is almost surely of the form
(12), with square summable jumps. In particular it is almost surely finite, so that
`Measure.finiteVersion` does not change it in the theorems below. -/
theorem ae_exists_eq_bridgeJumpMeasure_of_isExchangeableProcessDirectedBy {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ}
    {α : Ω → ℝ} {ν : Ω → Measure ℝ} (h : IsExchangeableProcessDirectedBy X α ν P) :
    ∀ᵐ ω ∂P, IsFiniteMeasure (ν ω) ∧ ∃ (s : ℝ) (b : ℕ → ℝ), Summable (fun j ↦ b j ^ 2) ∧ ν ω = bridgeJumpMeasure s b := by
  exact Kallenberg.Internal.Exchangeability.ae_exists_eq_bridgeJumpMeasure_of_isExchangeableProcessDirectedBy h

/-- Check of `IsExchangeableProcessDirectedBy`: for processes with càdlàg paths, the law of the
process and the law of the directing pair determine each other. The two processes may be on
different probability spaces. -/
theorem identDistrib_iff_of_isExchangeableProcessDirectedBy {Ω Ω₁ : Type*} {m : MeasurableSpace Ω} {m₁ : MeasurableSpace Ω₁} {P : Measure Ω}
    {P₁ : Measure Ω₁} {X : Ω → CadlagMap I ℝ} {X₁ : Ω₁ → CadlagMap I ℝ} {α : Ω → ℝ} {α₁ : Ω₁ → ℝ} {ν : Ω → Measure ℝ} {ν₁ : Ω₁ → Measure ℝ}
    (h : IsExchangeableProcessDirectedBy (fun t ω ↦ X ω t) α ν P) (h₁ : IsExchangeableProcessDirectedBy (fun t ω ↦ X₁ ω t) α₁ ν₁ P₁) :
    IdentDistrib X X₁ P P₁ ↔ IdentDistrib (fun ω ↦ (α ω, ν ω)) (fun ω ↦ (α₁ ω, ν₁ ω)) P P₁ := by
  exact Kallenberg.Internal.Exchangeability.identDistrib_iff_of_isExchangeableProcessDirectedBy h h₁

/-- Check of `TendstoInLawProdWeak`: for constant pairs it is the convergence of the points and the
weak convergence of the finite measures. -/
theorem tendstoInLawProdWeak_const_iff {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {a : ι → ℝ} {b : ℝ}
    {μ : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ} :
    TendstoInLawProdWeak (fun i _ ↦ a i) (fun i _ ↦ (μ i : Measure ℝ)) l (fun _ ↦ b) (fun _ ↦ (ν : Measure ℝ)) P P' ↔
      Tendsto a l (𝓝 b) ∧ Tendsto μ l (𝓝 ν) := by
  exact Kallenberg.Internal.Exchangeability.tendstoInLawProdWeak_const_iff

/-- [kallenberg2021], before Theorem 27.12: the finite measures on `ℝ` with the weak topology form a
subspace of the finite measures on the compact space `[-∞, ∞]` with the weak topology (which agrees
there with the vague topology, since all continuous functions have a compact support), namely those
without mass at `-∞` and `∞`. Thus weak convergence to a finite measure on `ℝ` is weak convergence
of the images in `FiniteMeasure EReal`. -/
theorem tendsto_finiteMeasure_real_iff_tendsto_map_ereal {ι : Type*} {l : Filter ι} {μ : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ} :
    Tendsto μ l (𝓝 ν) ↔ Tendsto (fun i ↦ (μ i).map ((↑) : ℝ → EReal)) l (𝓝 (ν.map ((↑) : ℝ → EReal))) := by
  exact Kallenberg.Internal.Exchangeability.tendsto_finiteMeasure_real_iff_tendsto_map_ereal

/-- In the proof of [kallenberg2021], Theorem 27.12, almost everywhere measurable random measures
that are almost surely of the form (12) with square-summable jumps are weakly tight on `ℝ` if and
only if `sup_i P_i {ν_i ℝ > r} → 0` as `r → ∞`. For probability measures `P_i`, this is tightness of
the total masses. An atom at `x ≠ 0` has mass at least `x²`, so a measure of total mass at most `r`
is supported on `[-√r, √r]`. The family `n² δ_n` is an example where the total masses are unbounded
and weak tightness fails. -/
theorem isWeaklyTight_iff_tendsto_measure_univ_of_eq_bridgeJumpMeasure {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} {ν : ∀ i, Ω i → Measure ℝ} (hν : ∀ i, AEMeasurable (ν i) (P i))
    (h : ∀ i, ∀ᵐ ω ∂P i, ∃ (s : ℝ) (b : ℕ → ℝ), Summable (fun j ↦ b j ^ 2) ∧ ν i ω = bridgeJumpMeasure s b) :
    IsWeaklyTight ν P ↔ Tendsto (fun r : ℝ≥0 ↦ ⨆ i, P i {ω | (r : ℝ≥0∞) < ν i ω Set.univ}) atTop (𝓝 0) := by
  exact Kallenberg.Internal.Exchangeability.isWeaklyTight_iff_tendsto_measure_univ_of_eq_bridgeJumpMeasure hν h

/-- Check of `gridPartialSum`: its paths are right-continuous with left limits, and depend
measurably on the numbers `x_j`; the value at time `1` is the sum of all the `x_j`. So the processes
`X n` of the theorems on sampling processes exist. -/
theorem exists_measurable_cadlagMap_eq_gridPartialSum (m : ℕ) :
    (∃ F : (Fin m → ℝ) → CadlagMap I ℝ, Measurable F ∧ ∀ x t, F x t = gridPartialSum x t) ∧
      ∀ x : Fin m → ℝ, gridPartialSum x 1 = ∑ j, x j := by
  exact Kallenberg.Internal.Exchangeability.exists_measurable_cadlagMap_eq_gridPartialSum m

/-- Check of `squareWeightedAtoms`: it is the measure (12) for `σ = 0` and the jumps `x_j`,
continued by zeros, and its total mass is `∑ x_j²`. -/
theorem squareWeightedAtoms_eq_bridgeJumpMeasure_and_measure_univ {m : ℕ} (x : Fin m → ℝ) :
    squareWeightedAtoms x = bridgeJumpMeasure 0 (fun j ↦ if h : j < m then x ⟨j, h⟩ else 0) ∧
      squareWeightedAtoms x Set.univ = ENNReal.ofReal (∑ j, x j ^ 2) := by
  exact Kallenberg.Internal.Exchangeability.squareWeightedAtoms_eq_bridgeJumpMeasure_and_measure_univ x

end Kallenberg
