/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.LevyFiltration
public import Kallenberg.Internal.LevyProcesses.StrongMarkovProperty
public import Kallenberg.Internal.LevyProcesses.IndependentIncrementSemimartingales
public import Kallenberg.Internal.LevyProcesses.SemimartingaleVariation
public import Kallenberg.Internal.LevyProcesses.LevySemimartingales

/-! # Semimartingales with independent increments

[kallenberg2021], 16.10. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 16.10: semi-martingales with independent increments, and the remarks after it -/

section Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Corollary 16.10 (i) (Jacod): let `X` be a process in `ℝᵈ`, adapted, with
increments after `t` independent of `𝓕 t`, and almost surely right-continuous with left limits. Then
there is a function `b`, right-continuous with left limits, such that `X - b` is a semi-martingale
in `ℝᵈ`: each coordinate is a semi-martingale. By `isVectorSemimartingale_iff_exists_decomposition`,
this means that `X - b` is the sum of a local martingale in `ℝᵈ` and of an adapted process in `ℝᵈ`
of locally finite variation. -/
theorem exists_isVectorSemimartingale_sub (h𝓕 : 𝓕.IsCompleteFor P) (hX : HasIndepFutureIncrements X 𝓕 P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    ∃ b : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCadlag b ∧ IsVectorSemimartingale 𝓕 P fun t ω i ↦ (X t ω - b t) i := by
  exact Kallenberg.Internal.LevyProcesses.exists_isVectorSemimartingale_sub h𝓕 hX hcadlag

/-- [kallenberg2021], Corollary 16.10 (ii): let `b` be a function, right-continuous with left
limits, such that `X - b` is a semi-martingale. Then `X` is a semi-martingale iff `b` has locally
finite variation. This holds for every process `X`, with independent increments or not. -/
theorem isVectorSemimartingale_iff_locallyBoundedVariationOn (h𝓕 : 𝓕.IsCompleteFor P) {b : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hb : IsCadlag b) (hXb : IsVectorSemimartingale 𝓕 P fun t ω i ↦ (X t ω - b t) i) :
    (IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i) ↔ LocallyBoundedVariationOn b Set.univ := by
  exact Kallenberg.Internal.LevyProcesses.isVectorSemimartingale_iff_locallyBoundedVariationOn h𝓕 hb hXb

/-- [kallenberg2021], Corollary 16.10 (iii): if `X`, as in (i), is a semi-martingale, then
`∫_0^t ∫ (|x|² ∧ 1) E η(ds dx) < ∞` for every `t`, where `η` is the jump point process of `X`. Here
the fixed jumps are included without centering. -/
theorem lintegral_min_enorm_sq_one_lt_top_of_isVectorSemimartingale (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : HasIndepFutureIncrements X 𝓕 P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hηX : ∀ᵐ ω ∂P, η ω = jumpMeasure X ω)
    (t : ℝ≥0) :
    ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂P.bind η < ∞ := by
  exact Kallenberg.Internal.LevyProcesses.lintegral_min_enorm_sq_one_lt_top_of_isVectorSemimartingale h𝓕 hX hcadlag hsemi hηX t

omit [𝓕.IsRightContinuous] in
/-- [kallenberg2021], before Theorem 20.4: a real Lévy process for the filtration `𝓕`, with almost
surely right-continuous paths with left limits, is a semi-martingale. It is not enough that `X` is a
Lévy process adapted to `𝓕`: a Brownian motion is not a semi-martingale if all the σ-fields of the
filtration are equal. -/
theorem isSemimartingale_of_isLevyProcess (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsLevyProcess X P)
    (hX𝓕 : HasIndepFutureIncrements X 𝓕 P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) : IsSemimartingale 𝓕 P X := by
  exact Kallenberg.Internal.LevyProcesses.isSemimartingale_of_isLevyProcess h𝓕 hX hX𝓕 hcadlag

/-- [kallenberg2021], before Theorem 20.4: a real Lévy process for the filtration `𝓕`, with almost
surely right-continuous paths with left limits and with Lévy measure `ν`, is a special
semi-martingale iff `∫ (x² ∧ |x|) ν(dx) < ∞`. Since `ν` is a Lévy measure, this means that
`∫_{|x| > 1} |x| ν(dx) < ∞`. -/
theorem isSpecialSemimartingale_iff_of_isLevyProcess (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsLevyProcess X P)
    (hX𝓕 : HasIndepFutureIncrements X 𝓕 P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) {a : ℝ≥0} {b : ℝ} {ν : Measure ℝ}
    (hchar : HasRealCharacteristics (P.map (X 1)) a b ν) :
    (IsSpecialSemimartingale 𝓕 P X ↔ ∫⁻ x, min (‖x‖ₑ ^ 2) ‖x‖ₑ ∂ν < ∞) ∧
      (∫⁻ x, min (‖x‖ₑ ^ 2) ‖x‖ₑ ∂ν < ∞ ↔ ∫⁻ x in {x | 1 < |x|}, ‖x‖ₑ ∂ν < ∞) := by
  exact Kallenberg.Internal.LevyProcesses.isSpecialSemimartingale_iff_of_isLevyProcess h𝓕 hX hX𝓕 hcadlag hchar

omit [𝓕.IsRightContinuous] in
/-- [kallenberg2021], after Corollary 16.10: for a Lévy process with almost surely right-continuous
paths with left limits, the induced filtration, completed, is right-continuous, and `X` is a Lévy
process for it: the increments after `s` are independent of the σ-field at `s`. -/
theorem isRightContinuous_completed_induced_of_isLevyProcess (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    ((Filtration.induced X hXm).completed P).IsRightContinuous ∧
      HasIndepFutureIncrements (Ω := NullMeasurableSpace Ω P) X ((Filtration.induced X hXm).completed P) P.completion := by
  exact Kallenberg.Internal.LevyProcesses.isRightContinuous_completed_induced_of_isLevyProcess hXm hX hcadlag

omit [𝓕.IsRightContinuous] in
/-- [kallenberg2021], after Corollary 16.10, the strong Markov property: let `X` be a Lévy process
for `𝓕`, with almost surely right-continuous paths, and let `τ` be a finite optional time. Then the
process `X_{τ + t} - X_τ` has the law of `X` and is independent of `𝓕_τ`. -/
theorem identDistrib_and_indep_of_isLevyProcess_of_isStoppingTime (hX : IsLevyProcess X P)
    (hX𝓕 : HasIndepFutureIncrements X 𝓕 P) (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    IdentDistrib (fun ω t ↦ X (τ ω + t) ω - X (τ ω) ω) (fun ω t ↦ X t ω) P P ∧
      Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X (τ ω + t) ω - X (τ ω) ω) inferInstance) hτ.ambientSpace P := by
  exact Kallenberg.Internal.LevyProcesses.identDistrib_and_indep_of_isLevyProcess_of_isStoppingTime hX hX𝓕 hright hτ

end Semimartingales

end Kallenberg

