/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.VagueConvergence.Definitions

/-! # Definitions: directing pairs, joint weak convergence and sampling sums

[kallenberg2021], 27.12, 27.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

/-! ### Definitions -/

namespace ProbabilityTheory

/-- [kallenberg2021], after Theorem 27.10: the process `X` on `[0, 1]` is exchangeable and directed
by the pair `(α, ν)`. That is, on some extension of the probability space, `X` has a version
`α t + σ B_t + ∑_j β_j (1 {τ_j ≤ t} - t)` as in formula (11), with `ν = σ² δ_0 + ∑_j β_j² δ_{β_j}`
almost surely. The pair is defined on the space of `X` itself. An extension is needed, since the
space of `X` may carry neither a Brownian bridge nor uniform times. When formula (11) holds on the
space of `X`, see `Kallenberg.isExchangeableProcessDirectedBy_of_isBridgeJumpRepresentation`. -/
structure IsExchangeableProcessDirectedBy {Ω : Type u} {m : MeasurableSpace Ω} (X : I → Ω → ℝ) (α : Ω → ℝ) (ν : Ω → Measure ℝ) (P : Measure Ω) :
    Prop where
  aemeasurable : ∀ t, AEMeasurable (X t) P
  aemeasurable_drift : AEMeasurable α P
  aemeasurable_measure : AEMeasurable ν P
  exists_isBridgeJumpRepresentation : ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Z : I → Ω' → ℝ) (α' σ : Ω' → ℝ)
    (β : ℕ → Ω' → ℝ) (B : I → Ω' → ℝ) (τ : ℕ → Ω' → I), MeasurePreserving π P' P ∧ Function.Surjective π ∧
      IsBridgeJumpRepresentation Z α' σ β B τ P' ∧ IsVersion P' (fun t ω ↦ X t (π ω)) Z ∧
        ∀ᵐ ω ∂P', α (π ω) = α' ω ∧ ν (π ω) = bridgeJumpMeasure (σ ω) fun j ↦ β j ω

/-- [kallenberg2021], Theorem 27.12: the joint convergence in distribution `(ξ i, ν i) → (ζ, ν')`
along `l` in `E × FiniteMeasure S`, for the product of the topology of `E` and the weak topology on
the finite measures on `S`. The book has `E = S = ℝ`. The definition is meant for probability
measures `P i` and `P'`, for maps such that `F (ξ i ·, (ν i ·).finiteVersion)` and
`F (ζ ·, (ν' ·).finiteVersion)` are almost everywhere measurable for every bounded continuous `F`,
and for measures `ν i` and `ν'` that are almost surely finite; it does not impose these conditions.
A measure that is not finite is replaced by `0`, as in `TendstoInLawWeak`. -/
def TendstoInLawProdWeak {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {Ω' : Type*} {m' : MeasurableSpace Ω'} {E S : Type*}
    [TopologicalSpace E] [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] (ξ : ∀ i, Ω i → E) (ν : ∀ i, Ω i → Measure S)
    (l : Filter ι) (ζ : Ω' → E) (ν' : Ω' → Measure S) (P : ∀ i, Measure (Ω i)) (P' : Measure Ω') : Prop :=
  TendstoInLaw (fun i ω ↦ (ξ i ω, (ν i ω).finiteVersion)) l (fun ω ↦ (ζ ω, (ν' ω).finiteVersion)) P P'

/-- [kallenberg2021], formula (14) of Chapter 27: the partial sum `∑_{j ≤ m t} x_j` of `m` real
numbers, for `t ∈ [0, 1]`. The number `x_j` of the book, `1 ≤ j ≤ m`, is `x (j - 1)` here, so that
the term `x j` is added at the time `(j + 1) / m`, and the last one at time `1`. -/
noncomputable def gridPartialSum {m : ℕ} (x : Fin m → ℝ) (t : I) : ℝ :=
  ∑ j : Fin m, if ((j : ℕ) : ℝ) + 1 ≤ m * (t : ℝ) then x j else 0

end ProbabilityTheory

namespace MeasureTheory

/-- [kallenberg2021], formula (15) of Chapter 27: the measure `∑_j x_j² δ_{x_j}` on `ℝ`, for
finitely many real numbers `x_j`. -/
noncomputable def squareWeightedAtoms {ι : Type*} [Fintype ι] (x : ι → ℝ) : Measure ℝ :=
  ∑ j, ENNReal.ofReal (x j ^ 2) • Measure.dirac (x j)

end MeasureTheory
