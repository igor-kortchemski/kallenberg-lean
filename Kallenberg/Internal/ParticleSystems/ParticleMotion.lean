/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsScattering

/-! # Auxiliary results: Composition, lines and time projections

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.MotionLaws`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Kallenberg.Internal.ParticleSystems

variable {d : ℕ}

/-- Check of `Measure.freeMotion` and `Measure.positionsAt`: the motions form a one-parameter group,
and the positions at time `t` are the first coordinates of the particles at time `t`. -/
theorem freeMotion_spec (ζ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    ζ.freeMotion 0 = ζ ∧ (∀ s t : ℝ, (ζ.freeMotion s).freeMotion t = ζ.freeMotion (s + t)) ∧
      ∀ t : ℝ, ζ.positionsAt t = (ζ.freeMotion t).fst := by
  refine ⟨?_, ?_, ?_⟩
  · have hm : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (p.1 + (0 : ℝ) • p.2, p.2)) = id := by
      funext p
      simp
    rw [Measure.freeMotion, hm, Measure.map_id]
  · intro s t
    have hg : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (p.1 + t • p.2, p.2)) :=
      (measurable_fst.add (measurable_snd.const_smul t)).prodMk measurable_snd
    have hf : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (p.1 + s • p.2, p.2)) :=
      (measurable_fst.add (measurable_snd.const_smul s)).prodMk measurable_snd
    rw [Measure.freeMotion, Measure.freeMotion, Measure.freeMotion, Measure.map_map hg hf]
    congr 1
    funext p
    simp only [Function.comp_apply, add_smul]
    abel_nf
  · intro t
    have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (p.1 + t • p.2, p.2)) :=
      (measurable_fst.add (measurable_snd.const_smul t)).prodMk measurable_snd
    rw [Measure.positionsAt, Measure.freeMotion, Measure.fst, Measure.map_map measurable_fst hm]
    rfl

/-- Check of `IsSpaceTimeStationary`: in space-time `E × ℝ`, the particle `(x, v)` is the line of
the points `(x + r v, r)`. The shift by `(h, -s)` maps it to the line of the particle
`(x + s v + h, v)`. -/
theorem image_spaceTime_shift_line {E : Type*} [AddCommGroup E] [Module ℝ E] (x v h : E) (s : ℝ) :
    (fun q : E × ℝ ↦ (q.1 + h, q.2 - s)) '' {q | q.1 = x + q.2 • v} =
      {q | q.1 = (x + s • v + h) + q.2 • v} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change p.1 + h = (x + s • v + h) + (p.2 - s) • v
    rw [sub_smul, hp]
    abel_nf
  · intro hq
    refine ⟨(q.1 - h, q.2 + s), ?_, ?_⟩
    · change q.1 - h = x + (q.2 + s) • v
      rw [add_smul, hq]
      abel_nf
    · change ((q.1 - h) + h, (q.2 + s) - s) = q
      simp

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Corollary 30.16 (iii), consequence for the positions: if the line process is
space-time stationary, then the family of the positions at all times has a law that is invariant
under the shifts in time and in space. -/
theorem IsSpaceTimeStationary_identDistrib_positionsAt
    {ζ : Ω → Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hζ : IsSpaceTimeStationary ζ P) (h : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    IdentDistrib (fun ω (t : ℝ) ↦ ((ζ ω).positionsAt (s + t)).translate h)
      (fun ω (t : ℝ) ↦ (ζ ω).positionsAt t) P P := by
  have hpt : ∀ t : ℝ, Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 + t • p.2) := fun t ↦
    measurable_fst.add (measurable_snd.const_smul t)
  have htr : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x + h) :=
    measurable_id.add measurable_const
  have hG : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (p.1 + s • p.2 + h, p.2)) :=
    ((hpt s).add measurable_const).prodMk measurable_snd
  have hF : Measurable (fun μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      fun t : ℝ ↦ μ.positionsAt t) := by
    rw [measurable_pi_iff]
    intro t
    exact Measure.measurable_map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 + t • p.2) (hpt t)
  have hcomp := (hζ h s).comp hF
  simp only [Function.comp_def] at hcomp
  change IdentDistrib (fun ω (t : ℝ) ↦
      ((ζ ω).map fun p ↦ (p.1 + s • p.2 + h, p.2)).positionsAt t)
      (fun ω (t : ℝ) ↦ (ζ ω).positionsAt t) P P at hcomp
  have hleft : (fun ω (t : ℝ) ↦
        ((ζ ω).map fun p ↦ (p.1 + s • p.2 + h, p.2)).positionsAt t) =
      fun ω (t : ℝ) ↦ ((ζ ω).positionsAt (s + t)).translate h := by
    funext ω t
    simp only [Measure.positionsAt, Measure.translate]
    rw [Measure.map_map (hpt t) hG, Measure.map_map htr (hpt (s + t))]
    congr 1
    funext p
    simp only [Function.comp_apply, add_smul]
    abel_nf
  rw [hleft] at hcomp
  exact hcomp

end Kallenberg.Internal.ParticleSystems
