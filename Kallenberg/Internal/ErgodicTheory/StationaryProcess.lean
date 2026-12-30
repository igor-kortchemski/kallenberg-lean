/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base

/-! # Shifts of paths and stationary sequences

* `measurable_shiftPath`, `shiftPath_shiftPath`, `shiftPath_iterate`: the shifts `shiftPath t` of a
  path space.
* `IsStationaryProcess.aemeasurable_path`, `IsStationaryProcess.aemeasurable_apply`,
  `IsStationaryProcess.identDistrib_apply_zero`, `IsStationaryProcess.measurePreserving_shiftPath`:
  the path and the terms of a stationary sequence.
* `IsStationaryProcess.comp_path`, `IsStationaryProcess.comp_measurable`: functions of a stationary
  sequence. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Shifts of paths -/

/-- Shifting a path is measurable, for any index set with an addition. -/
theorem measurable_shiftPath {ι S : Type*} [Add ι] [MeasurableSpace S] (t : ι) :
    Measurable (shiftPath t : (ι → S) → ι → S) :=
  Measurable.of_eval fun s ↦ measurable_pi_apply (s + t)

/-- Two successive shifts compose to the shift by the sum of the times. -/
theorem shiftPath_shiftPath {S : Type*} (m n : ℕ) (x : ℕ → S) :
    shiftPath m (shiftPath n x) = shiftPath (n + m) x := by
  funext s
  simp only [shiftPath]
  rw [Nat.add_assoc, Nat.add_comm m n]

/-- Iterating the unit shift gives the shift by the iteration count. -/
theorem shiftPath_iterate {S : Type*} (n : ℕ) :
    (shiftPath 1)^[n] = (shiftPath n : (ℕ → S) → ℕ → S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [Function.iterate_succ_apply', ih, shiftPath_shiftPath 1 n x]

/-! ### Stationary sequences -/

section Stationarity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S]
variable {S' : Type*} [MeasurableSpace S'] {X : ℕ → Ω → S}

/-- The path of a stationary process is a.e. measurable. -/
theorem IsStationaryProcess.aemeasurable_path (h : IsStationaryProcess X P) :
    AEMeasurable (fun ω n ↦ X n ω) P :=
  (h 0).aemeasurable_snd

/-- The terms of a stationary sequence are a.e. measurable. -/
theorem IsStationaryProcess.aemeasurable_apply (h : IsStationaryProcess X P) (k : ℕ) : AEMeasurable (X k) P :=
  (measurable_pi_apply k).comp_aemeasurable (IsStationaryProcess.aemeasurable_path h)

/-- The terms of a stationary sequence have the law of the first one. -/
theorem IsStationaryProcess.identDistrib_apply_zero (h : IsStationaryProcess X P) (k : ℕ) :
    IdentDistrib (X k) (X 0) P P := by
  simpa [Function.comp_def, shiftPath] using (h k).comp (measurable_pi_apply 0)

/-- A stationary process on `ℕ` has a law invariant under the unit shift of its path. -/
theorem IsStationaryProcess.measurePreserving_shiftPath (h : IsStationaryProcess X P) :
    MeasurePreserving (shiftPath 1) (P.map fun ω n ↦ X n ω) (P.map fun ω n ↦ X n ω) := by
  refine ⟨measurable_shiftPath 1, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_shiftPath 1).aemeasurable
    (IsStationaryProcess.aemeasurable_path h)]
  exact (h 1).map_eq

/-- A measurable function of a stationary path yields a stationary sequence. -/
theorem IsStationaryProcess.comp_path (h : IsStationaryProcess X P) {F : (ℕ → S) → S'} (hF : Measurable F) :
    IsStationaryProcess (fun n ω ↦ F (shiftPath n fun k ↦ X k ω)) P := by
  let path : Ω → ℕ → S := fun ω k ↦ X k ω
  let G : (ℕ → S) → (ℕ → S') := fun x n ↦ F (shiftPath n x)
  have hG : Measurable G := Measurable.of_eval fun n ↦ hF.comp (measurable_shiftPath n)
  intro t
  have hcomp := (h t).comp hG
  have hfirst : (fun ω ↦ shiftPath t fun s ↦ F (shiftPath s (path ω))) =
      fun ω ↦ G (shiftPath t (path ω)) := by
    funext ω s
    change F (shiftPath (s + t) (path ω)) = F (shiftPath s (shiftPath t (path ω)))
    rw [shiftPath_shiftPath s t (path ω), Nat.add_comm t s]
  have hsecond : (fun ω s ↦ F (shiftPath s (path ω))) = fun ω ↦ G (path ω) := rfl
  rw [hfirst, hsecond]
  exact hcomp

/-- A measurable function of the terms of a stationary sequence yields a stationary sequence. -/
theorem IsStationaryProcess.comp_measurable (h : IsStationaryProcess X P) {g : S → S'} (hg : Measurable g) :
    IsStationaryProcess (fun n ω ↦ g (X n ω)) P := fun t ↦
  (h t).comp (Measurable.of_eval fun s ↦ hg.comp (measurable_pi_apply s) : Measurable fun (x : ℕ → S) s ↦ g (x s))

end Stationarity

end Kallenberg.Internal.ErgodicTheory
