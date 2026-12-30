/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.NaturalReturn
import Mathlib.Topology.Order.Compact

/-! # Auxiliary results: Compact and absolute escape

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Recurrence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- [kallenberg2021], Theorem 33.15: on a natural scale, a regular, recurrent diffusion is
null-recurrent if and only if `|X_t|` tends to infinity in probability. -/
theorem isNullRecurrentDiffusion_iff_tendsto (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (hr : IsRecurrentDiffusion I P) :
    IsNullRecurrentDiffusion I P ↔ ∀ x ∈ I, ∀ r : ℝ, Tendsto (fun t : ℝ≥0 ↦ P (x : EReal) {ω | |(ω.1 t).toReal| ≤ r}) atTop (𝓝 0) := by
  constructor
  · intro hN x hx r
    have hclosed : IsClosed I := ((NaturalReturn.classify hP hs).mp hr).1
    let K : Set ℝ := I ∩ Set.Icc (-r) r
    have hKI : K ⊆ I := Set.inter_subset_left
    have hKcompact : IsCompact K := by
      have hKclosed : IsClosed K := hclosed.inter isCompact_Icc.isClosed
      exact (isCompact_Icc (a := -r) (b := r)).of_isClosed_subset hKclosed Set.inter_subset_right
    have htend := hN.tendsto_measure_compact x hx K hKI hKcompact
    have hconf := NaturalReturn.confined hP hr hx
    have hfun : (fun t : ℝ≥0 ↦ P (x : EReal) {ω | |(ω.1 t).toReal| ≤ r}) =
        (fun t : ℝ≥0 ↦ P (x : EReal) {ω | ω.1 t ∈ ((↑) '' K : Set EReal)}) := by
      funext t
      apply measure_congr
      filter_upwards [hconf] with ω hω
      apply propext
      constructor
      · intro h
        rcases hω t with ⟨y, hyI, hy⟩
        have hyt : ω.1 t = (y : EReal) := hy.symm
        rw [hyt, EReal.toReal_coe] at h
        exact ⟨y, ⟨hyI, abs_le.1 h⟩, hy⟩
      · rintro ⟨y, ⟨_, hyr⟩, hy⟩
        have hyt : ω.1 t = (y : EReal) := hy.symm
        rw [hyt, EReal.toReal_coe]
        exact abs_le.2 (Set.mem_Icc.1 hyr)
    rw [hfun]
    exact htend
  · intro H
    refine ⟨hr, fun x hx K hKI hK => ?_⟩
    obtain ⟨a, ha⟩ := hK.bddBelow
    obtain ⟨b, hb⟩ := hK.bddAbove
    let r : ℝ := max |a| |b|
    have hKsub : K ⊆ Set.Icc (-r) r := by
      intro y hy
      have hya : a ≤ y := ha hy
      have hyb : y ≤ b := hb hy
      have h1 : -r ≤ y := by
        calc
          -r = -(max |a| |b|) := rfl
          _ ≤ -|a| := neg_le_neg (le_max_left |a| |b|)
          _ ≤ a := neg_abs_le a
          _ ≤ y := hya
      have h2 : y ≤ r := by
        calc
          y ≤ b := hyb
          _ ≤ |b| := le_abs_self b
          _ ≤ max |a| |b| := le_max_right |a| |b|
      exact ⟨h1, h2⟩
    have hsub : ∀ t : ℝ≥0, P (x : EReal) {ω | ω.1 t ∈ ((↑) '' K : Set EReal)} ≤
        P (x : EReal) {ω | |(ω.1 t).toReal| ≤ r} := by
      intro t
      apply measure_mono
      rintro ω ⟨y, hyK, hy⟩
      simp only [Set.mem_ofPred_eq]
      have hyt : ω.1 t = (y : EReal) := hy.symm
      rw [hyt, EReal.toReal_coe]
      exact abs_le.2 (Set.mem_Icc.1 (hKsub hyK))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H x hx r)
      (fun _ ↦ zero_le) fun t ↦ hsub t
