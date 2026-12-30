/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-! # Definitions: last exit times, equilibrium measures, capacities and excursions between two sets

[kallenberg2021], 34.14 to 34.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions: last exit time, quitting kernel -/

namespace MeasureTheory

/-- [kallenberg2021], before Theorem 34.14: the last exit time, or quitting time,
`γ_K^D = sup {t < ζ_D ; ω_t ∈ K}` of a continuous path `ω`, where `ζ_D` is the exit time from `D`.
It is `0` if `K` is not visited before `ζ_D`, or at the time `0` only, and `⊤` if `ζ_D = ⊤` and the
visits to `K` are unbounded. In general it is not a stopping time. Meant for an open set `D` and a
compact set `K ⊆ D`. -/
noncomputable def lastExitTime {E : Type*} [TopologicalSpace E] (D K : Set E) (ω : ContinuousPath E) : WithTop ℝ≥0 :=
  sSup ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | (t : WithTop ℝ≥0) < domainExitTime D ω ∧ ω.1 t ∈ K})

end MeasureTheory

namespace ProbabilityTheory

section Quitting

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

open Classical in
/-- [kallenberg2021], before Theorem 34.14: the quitting kernel
`L_K^D(x, dy) = P_x {γ > 0, X_γ ∈ dy}`, where `γ = γ_K^D` is the last exit time. The event `γ = ∞`,
on which `X_γ` has no meaning, is left out; for a Brownian family it has probability `0` if `D` is
Greenian and `K` compact. Meant for an open set `D` and a compact set `K ⊆ D` of a Euclidean space,
with its Borel σ-field: the event and `X_γ` are then measurable, see `quittingKernel_apply`. It is
`0` if the event or `X_γ` is not measurable. -/
noncomputable def quittingKernel (Q : Kernel E (ContinuousPath E)) (D K : Set E) : Kernel E E :=
  if h : MeasurableSet {ω : ContinuousPath E | 0 < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤} then
    (Q.restrict h).map fun ω ↦ ω.1 ((lastExitTime D K ω).untopD 0) else 0

end Quitting

/-! ### Definitions: equilibrium measure, capacity -/

section Equilibrium

variable {d : ℕ}

/-- [kallenberg2021], Theorem 34.14 (i): `μ` is an equilibrium measure of `K` relative to `D`: a
finite measure on the boundary of `K` such that, for every `x ∈ D`, the quitting kernel is
`L_K^D(x, dy) = g^D(x, y) μ(dy)`. For a Brownian family `Q`, an open Greenian set `D` and a compact
set `K ⊆ D` there is exactly one, see `isEquilibriumMeasure_equilibriumMeasure` and
`eq_equilibriumMeasure_of_quittingKernel_eq`. -/
structure IsEquilibriumMeasure (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D K : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop where
  isFiniteMeasure : IsFiniteMeasure μ
  measure_compl_frontier : μ (frontier K)ᶜ = 0
  quittingKernel_eq : ∀ x ∈ D, quittingKernel Q D K x = μ.withDensity (greenFunction Q D x)

open Classical in
/-- [kallenberg2021], Theorem 34.14: the equilibrium measure `μ_K^D` of `K` relative to `D`, a
measure with the property `IsEquilibriumMeasure`. Meant for a Brownian family, for which there is
only one, an open Greenian set `D` and any compact set `K ⊆ D`, with regular boundary or not. If no
measure has the property, the value is `0`. -/
noncomputable def equilibriumMeasure (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D K : Set (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  if h : ∃ μ, IsEquilibriumMeasure Q D K μ then h.choose else 0

/-- The equilibrium measure is finite, by definition. This makes it an element of `FiniteMeasure`,
the space of the weak convergence. -/
instance isFiniteMeasure_equilibriumMeasure (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D K : Set (EuclideanSpace ℝ (Fin d))) : IsFiniteMeasure (equilibriumMeasure Q D K) := by
  unfold equilibriumMeasure
  split_ifs with h
  · exact h.choose_spec.isFiniteMeasure
  · infer_instance

/-- [kallenberg2021], after Theorem 34.14: the capacity `C_K^D` of `K` in `D`: the total mass of the
equilibrium measure. It is finite. -/
noncomputable def greenCapacity (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D K : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  equilibriumMeasure Q D K Set.univ

end Equilibrium

/-! ### Definitions: closed and compact subsets with regular boundary -/

section Regular

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- [kallenberg2021], before Theorem 34.12: `B` belongs to the class `𝓕_D^r` of the subsets of `D`
that are closed in `D` and have a regular boundary. The boundary is taken in `D`: from each of its
points in `D`, the path hits `B` immediately, `τ_B = 0` almost surely. Nothing is asked at the
boundary points of `D`. Meant for an open set `D`, so that `frontier B ∩ D` is the boundary of `B`
in `D`. In a Hausdorff space, a compact set `B ⊆ D` has the property iff `HasRegularBoundary Q Bᶜ`,
see `mem_regularCompacts_iff`. -/
structure IsRegularClosedIn (Q : Kernel E (ContinuousPath E)) (D B : Set E) : Prop where
  exists_isClosed_inter_eq : ∃ C, IsClosed C ∧ C ∩ D = B
  ae_hittingPos_eq_zero : ∀ a ∈ frontier B ∩ D, ∀ᵐ ω ∂Q a, hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) B ω = 0

/-- [kallenberg2021], before Theorem 34.12: the class `𝓚_D^r` of the compact subsets of `D` with
regular boundary. -/
def regularCompacts (Q : Kernel E (ContinuousPath E)) (D : Set E) : Set (Set E) := {K | IsCompact K ∧ IsRegularClosedIn Q D K}

end Regular

/-! ### Definitions: the condenser problem -/

/-- [kallenberg2021], Corollary 34.17: the signed measure `ν` solves the condenser problem in `D`:
it is carried by `B ∪ K`, and its Green potential is `0` on `B` and `1` on `K`. The potential of the
total variation is asked to be finite on `B ∪ K`, so that the potential of `ν` has a meaning there;
the two equations are written additively, with the positive and the negative part of `ν`. For the
form with integrals, see `isCondenserMeasure_iff_integral`. -/
structure IsCondenserMeasure {d : ℕ} (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D B K : Set (EuclideanSpace ℝ (Fin d))) (ν : SignedMeasure (EuclideanSpace ℝ (Fin d))) : Prop where
  totalVariation_compl : ν.totalVariation (B ∪ K)ᶜ = 0
  greenPotential_lt_top : ∀ x ∈ B ∪ K, greenPotential Q D ν.totalVariation x < ⊤
  eq_zero : ∀ x ∈ B, greenPotential Q D ν.toJordanDecomposition.posPart x = greenPotential Q D ν.toJordanDecomposition.negPart x
  eq_one : ∀ x ∈ K, greenPotential Q D ν.toJordanDecomposition.posPart x = 1 + greenPotential Q D ν.toJordanDecomposition.negPart x

end ProbabilityTheory

/-! ### Definitions: hitting and quitting during the successive excursions in a smaller domain -/

namespace MeasureTheory

section Excursions

variable {E : Type*} [TopologicalSpace E]

open Classical in
/-- [kallenberg2021], before Theorem 34.19: the time `τ_K^{D'}`: the hitting time
`τ_K = inf {t > 0 ; ω_t ∈ K}` if it is smaller than the exit time from `D'`, and `⊤` otherwise. -/
noncomputable def hittingTimeBeforeExit (D' K : Set E) (ω : ContinuousPath E) : WithTop ℝ≥0 :=
  if hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) K ω < domainExitTime D' ω then hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) K ω else ⊤

/-- [kallenberg2021], before Theorem 34.19: the time when `K` is hit in the course of the `j`-th
excursion in `D` that reaches `K`, before the exit from `D'`. The index `j = 0, 1, …` stands for
`j + 1` in the book: this is `τ_{j+1} = γ_j + τ_K^{D'} ∘ θ_{γ_j}`, where `γ_0 = 0` and
`γ_j = τ_j + γ_K^D ∘ θ_{τ_j}`. It is `⊤` if there is no such excursion. Meant for open sets `D ⊆ D'`
and a compact set `K ⊆ D`. -/
noncomputable def excursionHittingTime (D D' K : Set E) : ℕ → ContinuousPath E → WithTop ℝ≥0
  | 0 => hittingTimeBeforeExit D' K
  | j + 1 => iteratedTime ContinuousPath.shift (iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j) (lastExitTime D K))
      (hittingTimeBeforeExit D' K)

/-- In the setting before Theorem 34.19 of [kallenberg2021], this is the last time in `K` during the
indexed excursion in `D` that reaches `K` before the exit from `D'`. The index `j = 0, 1, …`
corresponds to `j + 1` in the book's notation, with `γ_{j+1} = τ_{j+1} + γ_K^D ∘ θ_{τ_{j+1}}`. The
quitting times need not be stopping times. For the stopping-time property of the hitting times, see
`isStoppingTime_excursionHittingTime`. -/
noncomputable def excursionQuittingTime (D D' K : Set E) (j : ℕ) : ContinuousPath E → WithTop ℝ≥0 :=
  iteratedTime ContinuousPath.shift (excursionHittingTime D D' K j) (lastExitTime D K)

end Excursions

end MeasureTheory

namespace ProbabilityTheory

section ExtendedKernels

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

open Classical in
/-- The kernel `P_x {σ < ∞, X_σ ∈ dy}` of a random time `σ` on the space of continuous paths. Meant
for a measurable `σ` and paths in a second countable metrizable space with its Borel σ-field, for
which `X_σ` is measurable; it is `0` if the event `σ < ∞` or `X_σ` is not measurable. -/
noncomputable def valueKernel (Q : Kernel E (ContinuousPath E)) (σ : ContinuousPath E → WithTop ℝ≥0) : Kernel E E :=
  if h : MeasurableSet {ω | σ ω < ⊤} then (Q.restrict h).map fun ω ↦ ω.1 ((σ ω).untopD 0) else 0

/-- [kallenberg2021], before Theorem 34.19: the extended hitting kernel
`H_K^{D,D'}(x, ·) = E_x ∑_j δ_{X(τ_j)}`, where the sum extends over the `j` with `τ_j < ∞`, and
`τ_j` is the hitting time of `K` in the `j`-th excursion in `D` reaching `K`, before the exit from
`D'`. Meant for open sets `D ⊆ D'` and a compact set `K ⊆ D` of a Euclidean space, with its Borel
σ-field; the times and positions are then measurable. -/
noncomputable def extendedHittingKernel (Q : Kernel E (ContinuousPath E)) (D D' K : Set E) : Kernel E E :=
  Kernel.sum fun j ↦ valueKernel Q (excursionHittingTime D D' K j)

/-- [kallenberg2021], before Theorem 34.19: the extended quitting kernel
`L_K^{D,D'}(x, ·) = E_x ∑_j δ_{X(γ_j)}`, where the sum extends over the `j` with `τ_j < ∞`, and
`γ_j` is the quitting time of `K` in the `j`-th excursion in `D` reaching `K`, before the exit from
`D'`. The event `γ_j = ∞` is left out; for a Brownian family and a Greenian set `D'`, `τ_j < ∞`
implies `γ_j < ∞` almost surely. Meant for the same sets as `extendedHittingKernel`. -/
noncomputable def extendedQuittingKernel (Q : Kernel E (ContinuousPath E)) (D D' K : Set E) : Kernel E E :=
  Kernel.sum fun j ↦ valueKernel Q (excursionQuittingTime D D' K j)

end ExtendedKernels

end ProbabilityTheory
