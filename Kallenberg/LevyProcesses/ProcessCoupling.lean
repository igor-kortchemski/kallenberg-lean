/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.BoundedCoupling
public import Kallenberg.Internal.LevyProcesses.ClockPairs
public import Kallenberg.Internal.LevyProcesses.CutDiagonal
public import Kallenberg.Internal.LevyProcesses.CutLaw
public import Kallenberg.Internal.LevyProcesses.FullCoupling
public import Kallenberg.Internal.LevyProcesses.GaussianRows
public import Kallenberg.Internal.LevyProcesses.JumpMesh
public import Kallenberg.Internal.LevyProcesses.PairTransfer
public import Kallenberg.Internal.LevyProcesses.PathBounds
public import Kallenberg.Internal.LevyProcesses.SmallModels
public import Kallenberg.Internal.LevyProcesses.SumLaw
public import Kallenberg.Internal.LevyProcesses.TailLimits
public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Lévy processes that converge in law, on one space

[kallenberg2021], 16.14, 16.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 16.14 and 16.16: coupling of Lévy processes -/

section Coupling

/-- [kallenberg2021], Theorem 16.14 (Skorohod): let `X, X^0, X^1, …` be Lévy processes in `ℝᵈ`, on
any probability spaces, such that `X^n_1 → X_1` in distribution, where almost surely the paths of
`X` are right-continuous with left limits. Then, on an extension of the probability space of `X`,
there are processes `W^n` with the laws of the `X^n` such that `sup_{s ≤ t} |W^n_s - X_s| → 0` in
probability, for every `t`. The `W^n` can be chosen with paths that are almost surely
right-continuous with left limits. For the law on the product space expressed by `IdentDistrib`,
each `X^n` is assumed almost everywhere measurable as a map into the space of all paths. This
follows, in particular, from almost sure right-continuity of its paths. -/
theorem exists_tendstoInMeasure_runningSup_of_isLevyProcess {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Ωn : ℕ → Type v} {mn : ∀ n, MeasurableSpace (Ωn n)} {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {Xn : ∀ n, ℝ≥0 → Ωn n → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXn : ∀ n, IsLevyProcess (Xn n) (Pn n)) (hXnm : ∀ n, AEMeasurable (fun ω t ↦ Xn n t ω) (Pn n))
    (hlim : TendstoInDistribution (fun n ↦ Xn n 1) atTop (X 1) Pn P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ Xn n t ω) P' (Pn n)) ∧
          (∀ n, ∀ᵐ ω ∂P', IsCadlag fun t ↦ W n t ω) ∧
            ∀ t, TendstoInMeasure P' (fun n ω ↦ runningSup (fun s ω ↦ W n s ω - X s (π ω)) t ω) atTop fun _ ↦ 0 := by
  exact Kallenberg.Internal.LevyProcesses.exists_tendstoInMeasure_runningSup_of_isLevyProcess hX hcadlag hXn hXnm hlim

/-- [kallenberg2021], Lemma 16.16: Theorem 16.14 holds for Lévy processes `X^n` with
right-continuous paths with left limits, with mean `0`, whose jumps up to time `1` are almost surely
at most `1` in norm, and such that `sup_{s ≤ 1} |ΔX^n_s| → 0` in probability. The convergence
`X^n_1 → X_1` in distribution is a hypothesis of Theorem 16.14. The jump at time `0` is `0`. The
variables `X^n_t` are integrable, since the jumps are bounded, and `E X^n_1 = 0` gives `E X^n_t = 0`
for all `t`. The convergence in probability is written with the measures `Pn n`, since the processes
may live on different spaces. This is a special case of
`exists_tendstoInMeasure_runningSup_of_isLevyProcess`, and a step of its proof. -/
theorem exists_tendstoInMeasure_runningSup_of_runningSup_pathJump_le {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Ωn : ℕ → Type v} {mn : ∀ n, MeasurableSpace (Ωn n)} {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {Xn : ∀ n, ℝ≥0 → Ωn n → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXn : ∀ n, IsLevyProcess (Xn n) (Pn n)) (hcadlagn : ∀ n, ∀ᵐ ω ∂Pn n, IsCadlag fun t ↦ Xn n t ω)
    (hlim : TendstoInDistribution (fun n ↦ Xn n 1) atTop (X 1) Pn P) (hmean : ∀ n, ∫ ω, Xn n 1 ω ∂Pn n = 0)
    (hjump_le : ∀ n, ∀ᵐ ω ∂Pn n, runningSup (fun s ω ↦ pathJump (fun r ↦ Xn n r ω) s) 1 ω ≤ 1)
    (hjump : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n ↦ Pn n {ω | ε ≤ runningSup (fun s ω ↦ pathJump (fun r ↦ Xn n r ω) s) 1 ω}) atTop (𝓝 0)) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ Xn n t ω) P' (Pn n)) ∧
          (∀ n, ∀ᵐ ω ∂P', IsCadlag fun t ↦ W n t ω) ∧
            ∀ t, TendstoInMeasure P' (fun n ω ↦ runningSup (fun s ω ↦ W n s ω - X s (π ω)) t ω) atTop fun _ ↦ 0 := by
  exact Kallenberg.Internal.LevyProcesses.exists_tendstoInMeasure_runningSup_of_runningSup_pathJump_le hX hcadlag hXn hcadlagn hlim hmean hjump_le hjump

end Coupling

end Kallenberg
