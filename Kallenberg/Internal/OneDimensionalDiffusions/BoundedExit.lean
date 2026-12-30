/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
public import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
public import Kallenberg.Internal.OneDimensionalDiffusions.UniformTrials
import Kallenberg.Internal.Feller.MeanEscapeTime
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Auxiliary results: Uniform exit means

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

namespace BoundedExit

/-- If a state of the extended line is reached in finite time with positive probability, it is
reached by some fixed finite time with positive probability. -/
theorem exists_measure_firstHitTime_le_ne_zero {x y : EReal}
    (h : P x {w | firstHitTime y w.1 < ⊤} ≠ 0) :
    ∃ r : ℝ≥0, P x {w | firstHitTime y w.1 ≤ r} ≠ 0 := by
  have hfin : ∀ t : WithTop ℝ≥0, t < ⊤ ↔ ∃ n : ℕ, t ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := by
    intro t
    constructor
    · intro ht
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt ht)
      obtain ⟨n, hn⟩ := exists_nat_ge s
      exact ⟨n, by rw [← hs]; exact WithTop.coe_le_coe.2 hn⟩
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (WithTop.coe_lt_top (n : ℝ≥0))
  have hunion : {w : ContinuousPath EReal | firstHitTime y w.1 < ⊤}
      = ⋃ n : ℕ, {w : ContinuousPath EReal | firstHitTime y w.1 ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
    ext w
    simpa only [Set.mem_ofPred_eq, Set.mem_iUnion] using hfin (firstHitTime y w.1)
  by_contra hc
  push Not at hc
  exact h (by rw [hunion]; exact measure_iUnion_null_iff.2 fun n => hc ((n : ℝ≥0)))

/-- A diffusion started at a state has, almost surely, a vanishing first hitting time of this state.
-/
theorem ae_firstHitTime_self_eq_zero (h : IsDiffusion I P) (a : EReal) :
    ∀ᵐ ω ∂P a, firstHitTime a ω.1 = 0 := by
  filter_upwards [h.ae_eval_zero a] with ω hω
  refine le_antisymm ?_ zero_le
  exact sInf_le ⟨0, hω, rfl⟩

/-- A diffusion started at one of two states has, almost surely, a vanishing first hitting time of
the pair. -/
theorem ae_firstHitTimePair_eq_zero_of_left (h : IsDiffusion I P) (a b : EReal) :
    ∀ᵐ ω ∂P a, firstHitTimePair a b ω.1 = 0 := by
  filter_upwards [ae_firstHitTime_self_eq_zero h a] with ω hω
  simp [firstHitTimePair, hω]

end BoundedExit

/-- [kallenberg2021], Lemma 33.8 (ii) and the remark after the lemma: for a regular diffusion and
`a, b ∈ I`, the function `x ↦ E_x τ_{a,b}` is bounded on `[a, b]`. In particular `τ_{a,b} < ∞`
almost surely under `P_x` for every `x ∈ [a, b]`. -/
theorem exists_meanExitTime_le (hP : IsRegularDiffusion I P) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    (∃ C : ℝ≥0, ∀ x ∈ Set.Icc a b, meanExitTime P a b x ≤ C) ∧
      ∀ x ∈ Set.Icc a b, ∀ᵐ ω ∂P (x : EReal), firstHitTimePair (a : EReal) b ω.1 < ⊤ := by
  classical
  rcases le_or_gt b a with hba | hab
  · have hpairs : ∀ᵐ ω ∂P (a : EReal), firstHitTimePair (a : EReal) (b : EReal) ω.1 = 0 :=
      BoundedExit.ae_firstHitTimePair_eq_zero_of_left hP.toIsDiffusion a b
    have hmean : meanExitTime P a b a = 0 := by
      simp only [meanExitTime]
      have hcongr : (fun ω : ContinuousPath EReal => timeToENNReal (firstHitTimePair (a : EReal) (b : EReal) ω.1))
          =ᵐ[P (a : EReal)] fun _ => 0 := hpairs.mono fun ω hω => by
        show timeToENNReal (firstHitTimePair (a : EReal) (b : EReal) ω.1) = 0
        rw [hω, show timeToENNReal (0 : WithTop ℝ≥0) = 0 from rfl]
      rw [lintegral_congr_ae hcongr]
      simp
    refine ⟨⟨0, ?_⟩, ?_⟩
    · intro x hx
      have hxa : x = a := le_antisymm (hx.2.trans hba) hx.1
      rw [hxa, hmean]
      simp
    · intro x hx
      have hxa : x = a := le_antisymm (hx.2.trans hba) hx.1
      rw [hxa]
      filter_upwards [hpairs] with ω hω
      rw [hω]
      exact WithTop.coe_lt_top 0
  · have hI := hP.toIsDiffusion.ordConnected
    obtain ⟨a₀, b₀, -, hcl, hint, -, -⟩ := IntervalEnds.ends hI hP.nonempty_interior
    have ha₀ : a₀ ≤ (a : EReal) := by
      have hmem : (a : EReal) ∈ closure ((↑) '' I : Set EReal) := subset_closure ⟨a, ha, rfl⟩
      rw [hcl] at hmem
      exact hmem.1
    have hb₀ : (b : EReal) ≤ b₀ := by
      have hmem : (b : EReal) ∈ closure ((↑) '' I : Set EReal) := subset_closure ⟨b, hb, rfl⟩
      rw [hcl] at hmem
      exact hmem.2
    set c : ℝ := (a + b) / 2 with hcdef
    have hac : a < c := by rw [hcdef]; linarith
    have hcb : c < b := by rw [hcdef]; linarith
    have hc : c ∈ interior I := by
      have hmem : (c : EReal) ∈ ((↑) '' interior I : Set EReal) := by
        rw [hint]
        exact ⟨lt_of_le_of_lt ha₀ (EReal.coe_lt_coe hac), lt_of_lt_of_le (EReal.coe_lt_coe hcb) hb₀⟩
      obtain ⟨x, hx, hxc⟩ := hmem
      have hxc' : x = c := EReal.coe_injective hxc
      simpa [hxc'] using hx
    have hpa : P (c : EReal) {w | firstHitTime (a : EReal) w.1 < ⊤} ≠ 0 :=
      hP.measure_firstHitTime_ne_zero c hc a ha
    have hpb : P (c : EReal) {w | firstHitTime (b : EReal) w.1 < ⊤} ≠ 0 :=
      hP.measure_firstHitTime_ne_zero c hc b hb
    obtain ⟨r₁, hr₁⟩ := BoundedExit.exists_measure_firstHitTime_le_ne_zero hpa
    obtain ⟨r₂, hr₂⟩ := BoundedExit.exists_measure_firstHitTime_le_ne_zero hpb
    set h : ℝ≥0 := max r₁ r₂ with hh
    set δ : ℝ≥0∞ := min (P (c : EReal) {w | firstHitTime (a : EReal) w.1 ≤ r₁})
      (P (c : EReal) {w | firstHitTime (b : EReal) w.1 ≤ r₂}) with hδdef
    have hδ : 0 < δ := lt_min (pos_iff_ne_zero.2 hr₁) (pos_iff_ne_zero.2 hr₂)
    set D : Set EReal := (↑) '' Set.Icc a b with hDdef
    have hsub₁ : {w : ContinuousPath EReal | firstHitTime (a : EReal) w.1 ≤ r₁}
        ⊆ {w : ContinuousPath EReal | firstHitTime (a : EReal) w.1 ≤ h} := by
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      exact hw.trans (WithTop.coe_le_coe.2 (le_max_left r₁ r₂))
    have hsub₂ : {w : ContinuousPath EReal | firstHitTime (b : EReal) w.1 ≤ r₂}
        ⊆ {w : ContinuousPath EReal | firstHitTime (b : EReal) w.1 ≤ h} := by
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      exact hw.trans (WithTop.coe_le_coe.2 (le_max_right r₁ r₂))
    have hsub₃ : {w : ContinuousPath EReal | firstHitTime (a : EReal) w.1 ≤ h}
        ⊆ {w : ContinuousPath EReal | firstHitTimePair (a : EReal) (b : EReal) w.1 ≤ h} := by
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      exact (min_le_left _ _).trans hw
    have hsub₄ : {w : ContinuousPath EReal | firstHitTime (b : EReal) w.1 ≤ h}
        ⊆ {w : ContinuousPath EReal | firstHitTimePair (a : EReal) (b : EReal) w.1 ≤ h} := by
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      exact (min_le_right _ _).trans hw
    have key : ∀ x ∈ D, δ ≤ P x {w | firstHitTimePair (a : EReal) (b : EReal) w.1 ≤ h} := by
      rintro x ⟨x₀, hx₀, rfl⟩
      rcases le_total x₀ c with hxc | hcx
      · have hy : (x₀ : EReal) ∈ Set.uIcc (c : EReal) (a : EReal) := by
          rw [Set.uIcc_of_ge (EReal.coe_le_coe hac.le), Set.mem_Icc]
          exact ⟨EReal.coe_le_coe hx₀.1, EReal.coe_le_coe hxc⟩
        have hpass := UniformTrials.pass hP.toIsDiffusion (x := (c : EReal)) (y := (x₀ : EReal))
          (z := (a : EReal)) hy h
        exact le_trans (min_le_left _ _) (le_trans (measure_mono hsub₁) (le_trans hpass (measure_mono hsub₃)))
      · have hy : (x₀ : EReal) ∈ Set.uIcc (c : EReal) (b : EReal) := by
          rw [Set.uIcc_of_le (EReal.coe_le_coe hcb.le), Set.mem_Icc]
          exact ⟨EReal.coe_le_coe hcx, EReal.coe_le_coe hx₀.2⟩
        have hpass := UniformTrials.pass hP.toIsDiffusion (x := (c : EReal)) (y := (x₀ : EReal))
          (z := (b : EReal)) hy h
        exact le_trans (min_le_right _ _) (le_trans (measure_mono hsub₂) (le_trans hpass (measure_mono hsub₄)))
    have hs : ∀ x ∈ D, ∀ᵐ w ∂P x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1 →
        w.1 t ∈ D ∧ firstHitTimePair (a : EReal) (b : EReal) w.1 =
          t + firstHitTimePair (a : EReal) (b : EReal) (w.shift t).1 := by
      rintro x ⟨x₀, hx₀, rfl⟩
      filter_upwards [hP.ae_eval_zero (x₀ : EReal)] with w hw t ht
      have hw' : w.1 0 ∈ Set.Icc (a : EReal) (b : EReal) := by
        rw [hw]
        exact ⟨EReal.coe_le_coe hx₀.1, EReal.coe_le_coe hx₀.2⟩
      have hinside := HitEvents.inside w hw' ht
      refine ⟨?_, HitEvents.residual_pair w (a : EReal) (b : EReal) t ht.le⟩
      rw [hDdef, EReal.image_coe_Icc]
      exact ⟨hinside.1.le, hinside.2.le⟩
    obtain ⟨C, hC⟩ := UniformTrials.bound hP.toIsDiffusion
      (τ := fun w => firstHitTimePair (a : EReal) (b : EReal) w.1) (HitEvents.hit_pair a b) hs ⟨h, δ, hδ, key⟩
    refine ⟨⟨C, ?_⟩, ?_⟩
    · intro x hx
      simpa only [meanExitTime] using hC (x : EReal) ⟨x, hx, rfl⟩
    · intro x hx
      have hle := hC (x : EReal) ⟨x, hx, rfl⟩
      have hfin : ∫⁻ w, timeToENNReal (firstHitTimePair (a : EReal) (b : EReal) w.1) ∂P (x : EReal) ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top hle
      have hmeas : Measurable fun w : ContinuousPath EReal =>
          timeToENNReal (firstHitTimePair (a : EReal) (b : EReal) w.1) :=
        Kallenberg.Internal.Feller.measurable_timeToENNReal_comp
          fun t => (HitEvents.hit_pair (a : EReal) (b : EReal)).measurable' measurableSet_Ioi
      filter_upwards [ae_lt_top hmeas hfin] with w hw
      rcases eq_or_ne (firstHitTimePair (a : EReal) (b : EReal) w.1) ⊤ with htop | hne
      · rw [htop] at hw
        exact absurd hw (not_lt.2 (le_refl (∞ : ℝ≥0∞)))
      · exact lt_top_iff_ne_top.2 hne

end Kallenberg.Internal.OneDimensionalDiffusions
