/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.StationaryProcess

/-! # Auxiliary results ([kallenberg2021], 25.5: ergodicity of a random element and of its orbit)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ErgodicMaps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section Invariance

variable {S : Type*} [MeasurableSpace S]

/-- The path of iterates `x ↦ (n ↦ T^[n] x)` is measurable. -/
private theorem measurable_pathIterate {T : S → S} (hT : Measurable T) :
    Measurable fun x (n : ℕ) ↦ T^[n] x :=
  Measurable.of_eval fun n ↦ hT.iterate n

omit [MeasurableSpace S] in
/-- The path of iterates semiconjugates `T` to the shift by `1`. -/
private theorem semiconj_pathIterate {T : S → S} :
    Function.Semiconj (fun x (n : ℕ) ↦ T^[n] x) T (shiftPath 1) := by
  intro x
  funext n
  simp [shiftPath, Function.iterate_succ_apply]

/-- The law of the path of iterates of `ξ` is the image of the law of `ξ` by the path-of-iterates
map. -/
private theorem map_pathIterate_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : Ω → S} {T : S → S} (hξ : Measurable ξ) (hT : Measurable T) :
    (P.map ξ).map (fun x (n : ℕ) ↦ T^[n] x) = P.map (fun ω (n : ℕ) ↦ T^[n] (ξ ω)) := by
  rw [Measure.map_map (measurable_pathIterate hT) hξ]
  rfl

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Lemma 25.5, first part: if `T` preserves the law of `ξ`, then `ξ` is ergodic
for `T` iff the sequence `ξ, T ξ, T² ξ, …` is ergodic for the shift. -/
theorem ergodic_map_iff_ergodic_shiftPath_iterate {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S}
    (hT : MeasurePreserving T (P.map ξ) (P.map ξ)) :
    Ergodic T (P.map ξ) ↔ Ergodic (shiftPath 1) (P.map fun ω (n : ℕ) ↦ T^[n] (ξ ω)) := by
  have hF : Measurable (fun x (n : ℕ) ↦ T^[n] x) := measurable_pathIterate hT.measurable
  have hFmp : MeasurePreserving (fun x (n : ℕ) ↦ T^[n] x) (P.map ξ)
      ((P.map ξ).map fun x (n : ℕ) ↦ T^[n] x) :=
    hF.measurePreserving (P.map ξ)
  have hcomm : Function.Semiconj (fun x (n : ℕ) ↦ T^[n] x) T (shiftPath 1) := semiconj_pathIterate
  have hmap := map_pathIterate_eq (P := P) hξ hT.measurable
  constructor
  · intro h
    have h' := MeasurePreserving.ergodic_of_ergodic_semiconj hFmp h (measurable_shiftPath 1) hcomm
    rwa [← hmap]
  · intro hY
    refine Ergodic.of_preimage_eq hT ?_
    intro s hs hTs
    let A : Set (ℕ → S) := Filter.limsup (fun n ↦ {y : ℕ → S | y n ∈ s}) atTop
    have hAmeas : MeasurableSet A :=
      MeasurableSet.measurableSet_limsup fun n ↦ hs.preimage (measurable_pi_apply n)
    have hAinv : (shiftPath 1 : (ℕ → S) → (ℕ → S)) ⁻¹' A = A := by
      ext y
      simp only [Set.mem_preimage, A, mem_limsup_iff_frequently_mem, Set.mem_ofPred_eq,
        shiftPath]
      rw [← Filter.frequently_map (f := atTop) (m := fun n : ℕ ↦ n + 1)
        (P := fun n : ℕ ↦ y n ∈ s)]
      rw [Filter.map_add_atTop_eq_nat]
    have hFpre : (fun x (n : ℕ) ↦ T^[n] x) ⁻¹' A = s := by
      ext x
      simp only [Set.mem_preimage, A, mem_limsup_iff_frequently_mem, Set.mem_ofPred_eq]
      have hiter : ∀ n : ℕ, (T^[n] x ∈ s ↔ x ∈ s) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          have hz : T (T^[n] x) ∈ s ↔ T^[n] x ∈ s := by
            simpa using Set.ext_iff.mp hTs (T^[n] x)
          rw [hz, ih]
      rw [Filter.frequently_congr (Filter.Eventually.of_forall hiter)]
      exact Filter.frequently_const
    have hYeq : (P.map ξ).map (fun x (n : ℕ) ↦ T^[n] x) = P.map (fun ω (n : ℕ) ↦ T^[n] (ξ ω)) :=
      map_pathIterate_eq hξ hT.measurable
    have hYconst : Filter.EventuallyEmptyOrUniv A (ae (P.map fun ω (n : ℕ) ↦ T^[n] (ξ ω))) :=
      hY.toPreErgodic.aeconst_set hAmeas.nullMeasurableSet (Filter.EventuallyEq.of_eq hAinv)
    rw [← hYeq] at hYconst
    have hcon := (MeasurePreserving.aeconst_preimage hFmp hAmeas.nullMeasurableSet).2 hYconst
    rwa [hFpre] at hcon

/-- [kallenberg2021], Lemma 25.5, second part: if `ξ` is ergodic for `T`, then the sequence
`f(ξ), f(T ξ), f(T² ξ), …` is ergodic for the shift, for every measurable function `f` with values
in any measurable space. -/
theorem ergodic_shiftPath_comp_iterate {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S} (hT : Ergodic T (P.map ξ)) {S' : Type*}
    [MeasurableSpace S'] {f : S → S'} (hf : Measurable f) :
    Ergodic (shiftPath 1) (P.map fun ω (n : ℕ) ↦ f (T^[n] (ξ ω))) := by
  let F : S → (ℕ → S') := fun x n ↦ f (T^[n] x)
  have hF : Measurable F :=
    Measurable.of_eval fun n ↦ hf.comp (hT.toMeasurePreserving.measurable.iterate n)
  have hFmp : MeasurePreserving F (P.map ξ) ((P.map ξ).map F) :=
    hF.measurePreserving (P.map ξ)
  have hcomm : Function.Semiconj F T (shiftPath 1) := by
    intro x
    funext n
    simp [F, shiftPath, Function.iterate_succ_apply]
  have h' := MeasurePreserving.ergodic_of_ergodic_semiconj hFmp hT (measurable_shiftPath 1) hcomm
  have hmap : (P.map ξ).map F = P.map fun ω (n : ℕ) ↦ f (T^[n] (ξ ω)) := by
    rw [Measure.map_map hF hξ]
    rfl
  rwa [← hmap]

end Invariance

end Kallenberg.Internal.ErgodicTheory
