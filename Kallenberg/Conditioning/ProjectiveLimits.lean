/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Definitions
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Moments.Covariance
public import Kallenberg.Conditioning.Definitions
public import Kallenberg.Internal.Conditioning.ProjectiveLimits

/-! # Projective limits: Kolmogorov and Ionescu-Tulcea

[kallenberg2021], 8.21 to 8.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg

/-! ### 8.21 to 8.24 -/

/-- [kallenberg2021], Theorem 8.21 (Daniell): existence of random sequences, with spaces indexed
from `0`; the first space is arbitrary. The random elements are the coordinates. -/
theorem exists_measure_map_frestrictLe_eq {X : ℕ → Type u} [∀ n, MeasurableSpace (X n)]
    [∀ n, StandardBorelSpace (X (n + 1))] (μ : (n : ℕ) → Measure ((i : Iic n) → X i))
    [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ n, (μ (n + 1)).map (Preorder.frestrictLe₂ n.le_succ) = μ n) :
    ∃ ρ : Measure ((n : ℕ) → X n), IsProbabilityMeasure ρ ∧
      ∀ n, ρ.map (Preorder.frestrictLe n) = μ n := by
  exact Kallenberg.Internal.Conditioning.exists_measure_map_frestrictLe_eq μ hμ

/-- [kallenberg2021], Corollary 8.22: projective limits on a given space `S`. -/
theorem exists_measure_map_eq_of_section {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
    {π : (n : ℕ) → S → X n} (hπ : ∀ n, Measurable (π n)) {ρ : ∀ {k n : ℕ}, k ≤ n → X n → X k}
    (hρ : ∀ {k n : ℕ} (hkn : k ≤ n), Measurable (ρ hkn))
    (hcomp : ∀ {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n),
      ρ (hkm.trans hmn) = ρ hkm ∘ ρ hmn)
    {h : {s : (n : ℕ) → X n // ∀ {k n : ℕ} (hkn : k ≤ n), ρ hkn (s n) = s k} → S}
    (hh : Measurable h) (hsection : ∀ s n, π n (h s) = s.1 n) (μ : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (μ n)] (hμ : ∀ {k n : ℕ} (hkn : k ≤ n), (μ n).map (ρ hkn) = μ k) :
    ∃ ν : Measure S, IsProbabilityMeasure ν ∧ ∀ n, ν.map (π n) = μ n := by
  exact Kallenberg.Internal.Conditioning.exists_measure_map_eq_of_section hπ hρ hcomp hh hsection μ hμ

/-- [kallenberg2021], Theorem 8.23 (Kolmogorov): existence of processes with given
finite-dimensional laws in Borel spaces, for any index set. The process is the coordinate process.
-/
theorem exists_isProjectiveLimit {T : Type*} {X : T → Type*} [∀ t, MeasurableSpace (X t)]
    [∀ t, StandardBorelSpace (X t)] (μ : (J : Finset T) → Measure ((t : J) → X t))
    [∀ J, IsProbabilityMeasure (μ J)] (hμ : IsProjectiveMeasureFamily μ) :
    ∃ ρ : Measure ((t : T) → X t), IsProbabilityMeasure ρ ∧ IsProjectiveLimit ρ μ := by
  exact Kallenberg.Internal.Conditioning.exists_isProjectiveLimit μ hμ

/-- [kallenberg2021], Theorem 8.24 (Ionescu Tulcea), with spaces indexed from `0`: the first
coordinate has law `μ₀`, and the law of the first `n + 2` coordinates is the composition of that of
the first `n + 1` with the kernel `κ n`. -/
theorem exists_measure_map_prod_eq_compProd {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel ((i : Iic n) → X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)] :
    ∃ ρ : Measure ((n : ℕ) → X n), IsProbabilityMeasure ρ ∧ ρ.map (fun x ↦ x 0) = μ₀ ∧
      ∀ n, ρ.map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) =
        ρ.map (Preorder.frestrictLe n) ⊗ₘ κ n := by
  exact Kallenberg.Internal.Conditioning.exists_measure_map_prod_eq_compProd μ₀ κ

end Kallenberg
