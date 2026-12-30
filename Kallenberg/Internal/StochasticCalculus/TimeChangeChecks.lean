/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral

/-! # Auxiliary results: checks of the time changes and of progressive processes with a parameter

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-- A process is continuous for a monotone time change exactly when, almost surely, its paths are
continuous and constant on the initial interval and on every interval skipped at a positive time.
Every almost surely continuous process is continuous for the identity time change. -/
theorem isTimeChangeContinuous_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {τ : ℝ≥0 → Ω → ℝ≥0} (hτ : ∀ ω, Monotone fun s ↦ τ s ω) (X : ℝ≥0 → Ω → ℝ) :
    (IsTimeChangeContinuous P τ X ↔ ∀ᵐ ω ∂P, (Continuous fun t ↦ X t ω) ∧
      (∀ u ≤ τ 0 ω, X u ω = X 0 ω) ∧
      ∀ s, 0 < s → ∀ u ∈ Set.Icc (Function.leftLim (fun r ↦ τ r ω) s) (τ s ω),
        X u ω = X (τ s ω) ω) ∧
      ((∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) → IsTimeChangeContinuous P (fun s _ ↦ s) X) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      filter_upwards [h] with ω hω
      refine ⟨hω.1, ?_, ?_⟩
      · intro u hu
        have huτ := hω.2 0 u (by simp) hu
        have h0τ := hω.2 0 0 (by simp) (zero_le)
        exact huτ.trans h0τ.symm
      · intro s hs u hu
        apply hω.2 s u
        · intro r hr
          exact ((hτ ω).le_leftLim hr).trans hu.1
        · exact hu.2
    · intro h
      filter_upwards [h] with ω hω
      refine ⟨hω.1, ?_⟩
      intro s u hleft hu
      by_cases hs : s = 0
      · subst s
        exact (hω.2.1 u hu).trans (hω.2.1 (τ 0 ω) le_rfl).symm
      · have hs_pos : 0 < s := pos_iff_ne_zero.mpr hs
        let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs_pos⟩
        apply hω.2.2 s hs_pos u
        refine ⟨?_, hu⟩
        rw [(hτ ω).leftLim_eq_sSup]
        refine csSup_le ⟨τ 0 ω, ⟨0, hs_pos, rfl⟩⟩ ?_
        rintro y ⟨r, hr, rfl⟩
        exact hleft r hr
  · intro h
    filter_upwards [h] with ω hω
    refine ⟨hω, ?_⟩
    intro s u hleft hu
    have hus : u = s := by
      apply le_antisymm hu
      by_contra h
      obtain ⟨r, hur, hrs⟩ := exists_between (lt_of_not_ge h)
      exact (not_le_of_gt hur) (hleft r hrs)
    subst u
    rfl

/-- Every parameter section of a parameter-dependent progressive process is strongly progressive,
and a strongly progressive process independent of the parameter is parameter-dependent progressive.
-/
theorem isParamProgressive_spec {Ω : Type*} {m : MeasurableSpace Ω} {S : Type*} [MeasurableSpace S]
    {𝓕 : Filtration ℝ≥0 m} :
    (∀ V : S → ℝ≥0 → Ω → ℝ, IsParamProgressive 𝓕 V → ∀ s, IsStronglyProgressive 𝓕 (V s)) ∧
      ∀ V : ℝ≥0 → Ω → ℝ, IsStronglyProgressive 𝓕 V → IsParamProgressive 𝓕 fun _ : S ↦ V := by
  constructor
  · intro V hV s t
    exact ((hV t).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  · intro V hV t
    exact (hV t).measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

end Kallenberg.Internal.StochasticCalculus
