/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.WeakErgodicityEquivalences

/-! # Auxiliary results: Weak ergodicity for a Markov family with jointly measurable shifts

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeakErgodicity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- [kallenberg2021], Theorem 26.11, in continuous time, for any Markov family whose shifts are
jointly measurable and whose filtration generates the σ-field of the sample space. The transition
kernels are `P_x(X_t ∈ ·)`. The sample space need not be a space of paths, and the shifts need not
be surjective. -/
theorem isWeaklyErgodic_of_isMarkovFamily_tfae {S : Type*} [MeasurableSpace S] {Ω : Type*} {m : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω} {P : Kernel S Ω}
    (hP : IsMarkovFamily X 𝓕 θ P) (h𝓕 : ⨆ t, 𝓕 t = m) (hθ : IsMeasurableFlow θ) :
    List.TFAE [
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (A : Set Ω),
        MeasurableSet[MeasurableSpace.jointInvariants θ] A → (μ.bind P) A = 0 ∨ (μ.bind P) A = 1,
      ∀ (μ : Measure S) [IsProbabilityMeasure μ], IsWeaklyShiftMixing θ (μ.bind P),
      ∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → (∀ t x, f x = (P.map (X t)).transitionOp f x) → ∃ c, ∀ x, f x = c,
      IsWeaklyErgodic θ P] := by
  let hMarkov : IsMarkovKernel P := hP.isMarkovKernel
  have hX : ∀ a, Measurable (X a) := fun a ↦ (hP.adapted a).mono (𝓕.le a) le_rfl
  have hX0 : ∀ a ω, X 0 (θ a ω) = X a ω := fun a ω ↦ by
    simpa using hP.eval_shift 0 a ω
  have hM : ∀ x a ⦃B : Set Ω⦄, MeasurableSet[𝓕 a] B → ∀ ⦃I : Set Ω⦄,
      MeasurableSet[MeasurableSpace.jointInvariants θ] I →
      P x (B ∩ I) = ∫⁻ ω in B, P (X a ω) I ∂P x := by
    intro x a B hB I hI
    have hIm : MeasurableSet I := jointInvariants_le θ I hI
    have h := measure_inter_preimage_shift_eq (X := X) (θ := θ) (P := P) (𝓕 := 𝓕) (t := a)
      (hX a) (hP.measurable_shift a) (fun x B hB ↦ hP.condProb_shift x a hB) x hB hIm
    rwa [(measurableSet_jointInvariants_iff.1 hI).2 a] at h
  have hcore := isWeaklyErgodic_comp_tfae (T := θ) (π := id) (ρ := id) (X := X) (P := P) (𝓕 := 𝓕)
    hθ measurable_id (fun _ _ ↦ rfl) hX hX0 (fun _ _ h ↦ 𝓕.mono h) h𝓕 hM
  simpa only [id_eq] using hcore

end Kallenberg.Internal.ErgodicTheory
