/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.LevyProcesses.SemimartingaleIncrements
public import Kallenberg.Internal.LevyProcesses.InducedAugmentation

/-! # Semimartingales with independent increments, for the induced filtration

[kallenberg2021], 16.10. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### Semimartingales with independent increments -/

/-- Independence of increments in the book's sense is mutual independence of the increments (`hi`)
and independence of the initial value from every finite vector of increments (`h0`). For a process
with almost surely right-continuous paths, it passes to the usual augmentation of the filtration
induced by the process: the increments after `s` are independent of the past up to `s`. Without
right-continuity this can fail, as for `X_0 = 0` and `X_t = Z` for `t > 0`, with `Z` not almost
surely constant. -/
theorem hasIndepFutureIncrements_augmentation_induced_of_hasIndepIncrements
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, Measurable (X t))
    (hi : HasIndepIncrements X P)
    (h0 : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t →
      IndepFun (X 0) (fun ω (i : Fin n) ↦ X (t i.succ) ω - X (t i.castSucc) ω) P)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    HasIndepFutureIncrements (Ω := NullMeasurableSpace Ω P) X
      ((Filtration.induced X hm).augmentation P) P.completion := by
  exact Internal.LevyProcesses.hasIndepFutureIncrements_augmentation_induced_of_hasIndepIncrements hm hi h0 hc

/-- [kallenberg2021], Corollary 16.10. An rcll process with independent increments, including
independence of the initial value from every finite increment vector, differs from a vector
semimartingale by a deterministic rcll function. The original process is a semimartingale exactly
when that function has locally finite variation; in that case its expected jump measure satisfies
the displayed local second-moment bound. The only filtration used is the usual augmentation of the
one induced by the process. -/
theorem exists_isVectorSemimartingale_sub_of_hasIndepIncrements
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, Measurable (X t))
    (hi : HasIndepIncrements X P)
    (h0 : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t →
      IndepFun (X 0) (fun ω (i : Fin n) ↦ X (t i.succ) ω - X (t i.castSucc) ω) P)
    (hc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    let F := (Filtration.induced X hm).augmentation P
    let V := fun Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) ↦
      IsVectorSemimartingale (Ω := NullMeasurableSpace Ω P) F P.completion
        (fun t ω i ↦ Z t ω i)
    ∃ b : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCadlag b ∧
      V (fun t ω ↦ X t ω - b t) ∧
      (V X ↔ LocallyBoundedVariationOn b Set.univ) ∧
      (V X → ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ,
        min (‖p.2.val‖ₑ ^ 2) 1 ∂(P.bind (jumpMeasure X)) < ∞) := by
  exact Internal.LevyProcesses.exists_isVectorSemimartingale_sub_of_hasIndepIncrements hm hi h0 hc

end Kallenberg
