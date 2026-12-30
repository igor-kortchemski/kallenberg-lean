/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.StationaryProcess

/-! # Auxiliary results ([kallenberg2021], 25.1: stationary sequences and maps that preserve a law)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.StationarySequences`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

/-- [kallenberg2021], before Lemma 25.1: a map `T` preserves the law of `ξ` iff `T ξ` and `ξ` have
the same law. -/
theorem measurePreserving_map_iff_identDistrib {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {S : Type*} [MeasurableSpace S] {ξ : Ω → S} (hξ : AEMeasurable ξ P) {T : S → S} (hT : Measurable T) :
    MeasurePreserving T (P.map ξ) (P.map ξ) ↔ IdentDistrib (T ∘ ξ) ξ P P := by
  constructor
  · intro h
    refine ⟨hT.comp_aemeasurable hξ, hξ, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hξ, h.map_eq]
  · intro h
    refine ⟨hT, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hξ, h.map_eq]

/-- [kallenberg2021], before Lemma 25.1: a sequence `ξ` is stationary iff `(ξ_1, ξ_2, …)` has the
law of `(ξ_0, ξ_1, …)`. -/
theorem isStationaryProcess_iff_identDistrib_succ {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {S : Type*} [MeasurableSpace S] {ξ : ℕ → Ω → S} :
    IsStationaryProcess ξ P ↔ IdentDistrib (fun ω n ↦ ξ (n + 1) ω) (fun ω n ↦ ξ n ω) P P := by
  constructor
  · intro h
    exact h 1
  · intro h t
    have h1 : IdentDistrib (fun ω ↦ shiftPath 1 fun s ↦ ξ s ω) (fun ω s ↦ ξ s ω) P P := h
    induction t with
    | zero =>
        exact IdentDistrib.refl h.aemeasurable_snd
    | succ t ih =>
        have hstep := (ih.comp (measurable_shiftPath 1)).trans h1
        have hshift : (fun ω ↦ shiftPath (t + 1) fun s ↦ ξ s ω) =
            (shiftPath 1) ∘ (fun ω ↦ shiftPath t fun s ↦ ξ s ω) := by
          funext ω
          exact (shiftPath_shiftPath 1 t (fun s ↦ ξ s ω)).symm
        rw [hshift]
        exact hstep

/-- The path of a sequence is stationary iff the unit shift preserves its law, provided the path is
a.e. measurable. -/
theorem IsStationaryProcess.measurePreserving_shiftPath_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {S : Type*} [MeasurableSpace S] {X : ℕ → Ω → S} (hX : AEMeasurable (fun ω n ↦ X n ω) P) :
    MeasurePreserving (shiftPath 1) (P.map fun ω n ↦ X n ω) (P.map fun ω n ↦ X n ω) ↔
      IsStationaryProcess X P := by
  constructor
  · intro hP
    have hmap : Measure.map (fun ω n ↦ X (n + 1) ω) P = Measure.map (fun ω n ↦ X n ω) P := by
      have h := hP.map_eq
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_shiftPath 1).aemeasurable hX] at h
      exact h
    exact (isStationaryProcess_iff_identDistrib_succ).2
      ⟨((measurable_shiftPath 1).comp_aemeasurable hX), hX, hmap⟩
  · exact IsStationaryProcess.measurePreserving_shiftPath

section Iterates

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type v} [MeasurableSpace S]
variable {S' : Type w} [MeasurableSpace S']

/-- [kallenberg2021], Lemma 25.1 (i): `T ξ` has the law of `ξ` iff the sequence `ξ, T ξ, T² ξ, …` is
stationary. -/
theorem identDistrib_comp_iff_isStationaryProcess_iterate {ξ : Ω → S} {T : S → S} (hT : Measurable T) :
    IdentDistrib (T ∘ ξ) ξ P P ↔ IsStationaryProcess (fun n ω ↦ T^[n] (ξ ω)) P := by
  constructor
  · intro h
    let G : S → ℕ → S := fun x n ↦ T^[n] x
    have hG : Measurable G := Measurable.of_eval fun n ↦ hT.iterate n
    have hcomp := h.comp hG
    have hsucc : IdentDistrib (fun ω n ↦ T^[n + 1] (ξ ω)) (fun ω n ↦ T^[n] (ξ ω)) P P := by
      change IdentDistrib (fun ω n ↦ T^[n] (T (ξ ω))) (fun ω n ↦ T^[n] (ξ ω)) P P at hcomp
      exact hcomp
    exact (isStationaryProcess_iff_identDistrib_succ).2 hsucc
  · intro h
    exact (h 1).comp (measurable_pi_apply (0 : ℕ))

/-- [kallenberg2021], Lemma 25.1 (ii): if `T ξ` has the law of `ξ`, then the sequence
`f(ξ), f(T ξ), f(T² ξ), …` is stationary for every measurable function `f`, with values in any
measurable space. -/
theorem isStationaryProcess_comp_iterate {ξ : Ω → S} {T : S → S} (hT : Measurable T)
    (h : IdentDistrib (T ∘ ξ) ξ P P) {f : S → S'} (hf : Measurable f) :
    IsStationaryProcess (fun n ω ↦ f (T^[n] (ξ ω))) P := by
  let G : S → ℕ → S' := fun x n ↦ f (T^[n] x)
  have hG : Measurable G := Measurable.of_eval fun n ↦ hf.comp (hT.iterate n)
  have hcomp := h.comp hG
  have hsucc : IdentDistrib (fun ω n ↦ f (T^[n + 1] (ξ ω)))
      (fun ω n ↦ f (T^[n] (ξ ω))) P P := by
    change IdentDistrib (fun ω n ↦ f (T^[n] (T (ξ ω))))
      (fun ω n ↦ f (T^[n] (ξ ω))) P P at hcomp
    exact hcomp
  exact (isStationaryProcess_iff_identDistrib_succ).2 hsucc

/-- [kallenberg2021], Lemma 25.1 (iii): every stationary sequence `η` in `S` has the form
`η_n = f(T^n ξ)` of the second part, for every `ω`. The random element `ξ` has values in the space
of the sequences in `S`. -/
theorem exists_eq_comp_iterate_of_isStationaryProcess {η : ℕ → Ω → S} (hη : ∀ n, Measurable (η n))
    (h : IsStationaryProcess η P) :
    ∃ (ξ : Ω → ℕ → S) (T : (ℕ → S) → ℕ → S) (f : (ℕ → S) → S), Measurable ξ ∧ Measurable T ∧ Measurable f ∧
      IdentDistrib (T ∘ ξ) ξ P P ∧ ∀ n ω, η n ω = f (T^[n] (ξ ω)) := by
  refine ⟨fun ω n ↦ η n ω, shiftPath 1, fun x ↦ x 0, Measurable.of_eval hη, measurable_shiftPath 1,
    measurable_pi_apply 0, h 1, ?_⟩
  intro n ω
  rw [shiftPath_iterate]
  simp [shiftPath]

/-- [kallenberg2021], after Lemma 25.1: if `ξ_0, ξ_1, …` is stationary, then so is the sequence
`η_n = f(ξ_n, ξ_{n+1}, …)`, for every measurable function `f` of a sequence. -/
theorem isStationaryProcess_comp_future {ξ : ℕ → Ω → S} (h : IsStationaryProcess ξ P)
    {f : (ℕ → S) → S'} (hf : Measurable f) :
    IsStationaryProcess (fun n ω ↦ f fun k ↦ ξ (n + k) ω) P := by
  have hfun : (fun n ω ↦ f (shiftPath n fun k ↦ ξ k ω)) =
      (fun n ω ↦ f fun k ↦ ξ (n + k) ω) := by
    funext n ω
    congr 1
    funext k
    simp only [shiftPath]
    rw [Nat.add_comm]
  rw [← hfun]
  exact IsStationaryProcess.comp_path h hf

end Iterates

end Kallenberg.Internal.ErgodicTheory
