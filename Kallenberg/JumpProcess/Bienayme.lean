/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.Internal.JumpProcess.BranchingKernel
public import Kallenberg.Internal.JumpProcess.GeneratingFunctions
public import Kallenberg.Internal.JumpProcess.Growth

/-! # Bienaymé processes

[kallenberg2021], 13.14 and 13.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℕ}
  [IsProbabilityMeasure ν]

/-- Check of `bienaymeKernel`: `bienaymeKernel ν j` is the law of the sum of `j` independent
variables of law `ν`. For `j = 0` it is the Dirac mass at `0`, and for `j = 1` it is `ν`. -/
theorem bienaymeKernel_eq_map_sum {ξ : ℕ → Ω → ℕ} (hξ : ∀ k, HasLaw (ξ k) ν P) (hind : iIndepFun ξ P) (j : ℕ) :
    bienaymeKernel ν j = P.map (fun ω ↦ ∑ k ∈ Finset.range j, ξ k ω) ∧
      bienaymeKernel ν 0 = Measure.dirac 0 ∧ bienaymeKernel ν 1 = ν := by
  exact Kallenberg.Internal.JumpProcess.bienaymeKernel_eq_map_sum hξ hind j

/-- [kallenberg2021], before Theorem 13.14, as a check of `bienaymeKernel`: the branching property
characterizes these kernels. A probability kernel `κ` on `ℕ` is `bienaymeKernel` of its offspring
law `κ 1` iff, for every `j`, the chain started at `j` has the law, on the space of sequences, of
the sum of `j` independent copies of the chain started at `1`. -/
theorem eq_bienaymeKernel_iff_branching (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] :
    κ = bienaymeKernel (κ 1) ↔
      ∀ j : ℕ, κ.pathKernel j =
        (Measure.pi fun _ : Fin j ↦ κ.pathKernel 1).map fun (x : Fin j → ℕ → ℕ) (n : ℕ) ↦ ∑ i, x i n := by
  exact Kallenberg.Internal.JumpProcess.eq_bienaymeKernel_iff_branching κ

/-- Check of `IsBienaymeProcess`: for every offspring law there is such a process, the coordinate
process under the path law `P_1` of the chain. -/
theorem isBienaymeProcess_pathKernel (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsBienaymeProcess (fun (n : ℕ) (x : ℕ → ℕ) ↦ x n) ν Filtration.piLE ((bienaymeKernel ν).pathKernel 1) := by
  exact Kallenberg.Internal.JumpProcess.isBienaymeProcess_pathKernel ν

/-- Check of `IsBienaymeProcess`: the law of the whole process is the path law `P_1`, whatever the
probability space and the filtration, and `X 1` has the offspring law. -/
theorem map_path_eq_and_hasLaw_one {X : ℕ → Ω → ℕ} {𝓕 : Filtration ℕ m} (hX : IsBienaymeProcess X ν 𝓕 P) :
    P.map (fun ω n ↦ X n ω) = (bienaymeKernel ν).pathKernel 1 ∧ HasLaw (X 1) ν P := by
  exact Kallenberg.Internal.JumpProcess.map_path_eq_and_hasLaw_one hX

/-- Check of `IsBienaymeProcess`, the concrete construction: if the numbers of children `ξ n k` are
independent with law `ν`, then `X 0 = 1`, `X (n + 1) = ∑_{k < X n} ξ n k` defines a Bienaymé process
with offspring law `ν`, for its induced filtration. -/
theorem isBienaymeProcess_bienaymeOfArray {ξ : ℕ → ℕ → Ω → ℕ} (hξm : ∀ n k, Measurable (ξ n k))
    (hξ : ∀ n k, P.map (ξ n k) = ν) (hind : iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P) :
    ∃ hXm : ∀ n, Measurable (bienaymeOfArray ξ n),
      IsBienaymeProcess (bienaymeOfArray ξ) ν (Filtration.induced (bienaymeOfArray ξ) hXm) P := by
  exact Kallenberg.Internal.JumpProcess.isBienaymeProcess_bienaymeOfArray hξm hξ hind

/-- Check of `pgf`: on `[0, 1]` it is the power series with coefficients `P(X = k)`. Its value at
`0` is `P(X = 0)`, and its value at `1` is `1`. -/
theorem pgf_eq_tsum {X : Ω → ℕ} (hX : AEMeasurable X P) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, HasSum (fun k : ℕ ↦ P.real {ω | X ω = k} * s ^ k) (pgf X P s)) ∧
      pgf X P 0 = P.real {ω | X ω = 0} ∧ pgf X P 1 = 1 := by
  exact Kallenberg.Internal.JumpProcess.pgf_eq_tsum hX

/-- [kallenberg2021], before Theorem 13.14: the book's standing assumption, that no child and more
than one child both have positive probability, implies the two conditions used below. -/
theorem offspring_ne_one_of_standing (h0 : 0 < ν {0}) (h1 : 0 < ν {k | 1 < k}) :
    ν {0} ≠ 1 ∧ ν {1} ≠ 1 := by
  exact Kallenberg.Internal.JumpProcess.offspring_ne_one_of_standing h0 h1

end Checks

section Bienayme

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℕ}
  [IsProbabilityMeasure ν] {X : ℕ → Ω → ℕ} {𝓕 : Filtration ℕ m}

/-! ### 13.15: generating functions and moments -/

/-- [kallenberg2021], Lemma 13.15 (i): the generating functions `f^{(n)}(s) = E s^{X_n}` of a
Bienaymé process satisfy `f^{(k + n)} = f^{(k)} ∘ f^{(n)}` on `[0, 1]`, for all `k, n ≥ 0`. No
assumption on the offspring law is needed. -/
theorem pgf_add_eq_comp (hX : IsBienaymeProcess X ν 𝓕 P) (k n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    pgf (X (k + n)) P s = pgf (X k) P (pgf (X n) P s) := by
  exact Kallenberg.Internal.JumpProcess.pgf_add_eq_comp hX k n hs

/-- [kallenberg2021], Lemma 13.15 (ii), the mean: `E X_n = (E X_1)^n` in `[0, ∞]`, for every
`n ≥ 0`. The mean `E X_1` may be infinite. -/
theorem lintegral_eq_pow (hX : IsBienaymeProcess X ν 𝓕 P) (n : ℕ) :
    ∫⁻ ω, (X n ω : ℝ≥0∞) ∂P = (∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P) ^ n := by
  exact Kallenberg.Internal.JumpProcess.lintegral_eq_pow hX n

/-- [kallenberg2021], Lemma 13.15 (ii), the variance: let `X_1` have mean `μ` and a finite variance
`σ²`. Then every `X_n` is square integrable, and `Var(X_n)` is `n σ²` if `μ = 1` and
`σ² μ^{n-1} (μ^n - 1) / (μ - 1)` if `μ ≠ 1`. For `n = 0`, where the exponent `n - 1` is read as `0`,
both formulas give `0`. -/
theorem variance_eq (hX : IsBienaymeProcess X ν 𝓕 P) (hL2 : MemLp (fun ω ↦ (X 1 ω : ℝ)) 2 P) {μ : ℝ}
    (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = μ) (n : ℕ) :
    MemLp (fun ω ↦ (X n ω : ℝ)) 2 P ∧
      (μ = 1 → Var[fun ω ↦ (X n ω : ℝ); P] = n * Var[fun ω ↦ (X 1 ω : ℝ); P]) ∧
      (μ ≠ 1 → Var[fun ω ↦ (X n ω : ℝ); P] =
        Var[fun ω ↦ (X 1 ω : ℝ); P] * μ ^ (n - 1) * ((μ ^ n - 1) / (μ - 1))) := by
  exact Kallenberg.Internal.JumpProcess.variance_eq hX hL2 hμ n

/-! ### 13.14: extinction and growth -/

/-- [kallenberg2021], Theorem 13.14 (i), first part: the extinction probability `P(X_n → 0)` is the
smallest `s ∈ [0, 1]` with `f(s) = s`, where `f(s) = E s^{X_1}`. The mean may be infinite, and no
assumption on the offspring law is needed. -/
theorem isLeast_measureReal_tendsto_zero (hX : IsBienaymeProcess X ν 𝓕 P) :
    IsLeast {s : ℝ | s ∈ Set.Icc (0 : ℝ) 1 ∧ pgf (X 1) P s = s}
      (P.real {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) := by
  exact Kallenberg.Internal.JumpProcess.isLeast_measureReal_tendsto_zero hX

/-- [kallenberg2021], Theorem 13.14 (i), second part: `X_n → 0` almost surely iff `E X_1 ≤ 1`, where
the mean is taken in `[0, ∞]`. The only offspring law to exclude is the Dirac mass at `1`, for which
`X_n = 1` for all `n`. -/
theorem ae_tendsto_zero_iff (hX : IsBienaymeProcess X ν 𝓕 P) (hν1 : ν {1} ≠ 1) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 0)) ↔ ∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P ≤ 1 := by
  exact Kallenberg.Internal.JumpProcess.ae_tendsto_zero_iff hX hν1

/-- [kallenberg2021], Theorem 13.14 (ii): if `X_1` has a finite mean `μ`, there is a random variable
`γ ≥ 0`, with finite values, such that `μ^{-n} X_n → γ` almost surely. The assumption `ν {0} ≠ 1`
says that `μ > 0`. -/
theorem exists_tendsto_div_pow (hX : IsBienaymeProcess X ν 𝓕 P) (hν0 : ν {0} ≠ 1)
    (hint : Integrable (fun ω ↦ (X 1 ω : ℝ)) P) {μ : ℝ} (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = μ) :
    ∃ γ : Ω → ℝ, Measurable γ ∧ (∀ ω, 0 ≤ γ ω) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (X n ω : ℝ) / μ ^ n) atTop (𝓝 (γ ω)) := by
  exact Kallenberg.Internal.JumpProcess.exists_tendsto_div_pow hX hν0 hint hμ

/-- [kallenberg2021], Theorem 13.14 (iii), first part: let `X_1` have mean `μ` and a finite
variance, and let `γ` be the almost sure limit of `μ^{-n} X_n` from part (ii). Then `γ` is
integrable, and `E γ = 1` iff `μ > 1`. The Dirac masses at `0` and at `1` are excluded: for the
first, `μ = 0`, and for the second, `γ = 1` and `μ = 1`. -/
theorem integral_limit_eq_one_iff (hX : IsBienaymeProcess X ν 𝓕 P) (hν0 : ν {0} ≠ 1) (hν1 : ν {1} ≠ 1)
    (hL2 : MemLp (fun ω ↦ (X 1 ω : ℝ)) 2 P) {μ : ℝ} (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = μ) {γ : Ω → ℝ}
    (hγ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (X n ω : ℝ) / μ ^ n) atTop (𝓝 (γ ω))) :
    Integrable γ P ∧ (∫ ω, γ ω ∂P = 1 ↔ 1 < μ) := by
  exact Kallenberg.Internal.JumpProcess.integral_limit_eq_one_iff hX hν0 hν1 hL2 hμ hγ

/-- [kallenberg2021], Theorem 13.14 (iii), second part: let `X_1` have mean `μ` and a finite
variance, and let `γ` be the almost sure limit of `μ^{-n} X_n` from part (ii). Then the events
`{γ = 0}` and `{X_n → 0}` agree almost surely, for every value of `μ`. -/
theorem ae_limit_eq_zero_iff_tendsto_zero (hX : IsBienaymeProcess X ν 𝓕 P) (hν0 : ν {0} ≠ 1)
    (hL2 : MemLp (fun ω ↦ (X 1 ω : ℝ)) 2 P) {μ : ℝ} (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = μ) {γ : Ω → ℝ}
    (hγ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (X n ω : ℝ) / μ ^ n) atTop (𝓝 (γ ω))) :
    ∀ᵐ ω ∂P, γ ω = 0 ↔ Tendsto (fun n ↦ X n ω) atTop (𝓝 0) := by
  exact Kallenberg.Internal.JumpProcess.ae_limit_eq_zero_iff_tendsto_zero hX hν0 hL2 hμ hγ

end Bienayme

end Kallenberg

