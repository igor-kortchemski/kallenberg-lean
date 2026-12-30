/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Feller.Characteristics
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.FullCoupling
public import Kallenberg.StochasticCalculus.DefinitionsCovariation

/-! # Auxiliary results: Specialization to vanishing bounded jumps

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ProcessCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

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
    (hlim : TendstoInDistribution (fun n ↦ Xn n 1) atTop (X 1) Pn P) (_hmean : ∀ n, ∫ ω, Xn n 1 ω ∂Pn n = 0)
    (_hjump_le : ∀ n, ∀ᵐ ω ∂Pn n, runningSup (fun s ω ↦ pathJump (fun r ↦ Xn n r ω) s) 1 ω ≤ 1)
    (_hjump : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n ↦ Pn n {ω | ε ≤ runningSup (fun s ω ↦ pathJump (fun r ↦ Xn n r ω) s) 1 ω}) atTop (𝓝 0)) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ Xn n t ω) P' (Pn n)) ∧
          (∀ n, ∀ᵐ ω ∂P', IsCadlag fun t ↦ W n t ω) ∧
            ∀ t, TendstoInMeasure P' (fun n ω ↦ runningSup (fun s ω ↦ W n s ω - X s (π ω)) t ω) atTop fun _ ↦ 0 := by
  have hXnm : ∀ n, AEMeasurable (fun ω t ↦ Xn n t ω) (Pn n) := by
    intro n
    obtain ⟨Z, hZm, -, hZX⟩ := exists_measurable_eq_of_aemeasurable_isCadlag
      (IsLevyProcess.isProbabilityMeasure_and_aemeasurable (hXn n)).2 (hcadlagn n)
    refine (measurable_pi_iff.2 hZm).aemeasurable.congr ?_
    filter_upwards [hZX] with ω hω
    funext t
    exact hω t
  exact FullCoupling.exists_tendstoInMeasure_runningSup_of_isLevyProcess hX hcadlag hXn hXnm hlim

end Kallenberg.Internal.LevyProcesses
