/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.MartingaleJumpTruncation
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.Semimartingales.PathJumps

/-! # Bounded jumps give a local L²-martingale; decomposition with a local L² part

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SemimartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.Semimartingales

/-! ### Paths -/

/-- A path with left limits, bounded by `n` before the time `t` and with a jump at most `c` at `t`,
is bounded by `n + c` at `t`. -/
theorem abs_le_add_of_forall_lt_of_abs_pathJump_le {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {n c : ℝ} (h0 : |x 0| ≤ n) {t : ℝ≥0}
    (h : ∀ s < t, |x s| ≤ n) (hc : |pathJump x t| ≤ c) : |x t| ≤ n + c := by
  rcases eq_or_ne t 0 with rfl | ht
  · linarith [(abs_nonneg _).trans hc]
  · have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
    have h1 : |Function.leftLim x t| ≤ n := by
      refine le_of_tendsto (hx.tendsto_nhdsLT_leftLim t).abs ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using h s hs
    have h2 : x t = Function.leftLim x t + pathJump x t := by
      unfold pathJump
      ring
    rw [h2]
    exact (abs_add_le _ _).trans (add_le_add h1 hc)

/-- A regular path stopped at a time, finite or not, is regular. -/
private lemma isCadlag_stopped {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (T : WithTop ℝ≥0) :
    IsCadlag fun t : ℝ≥0 ↦ x (min (t : WithTop ℝ≥0) T).untopA := by
  cases T with
  | top => simpa only [untopA_min_top] using hx
  | coe c =>
    have hrc := isRightContinuous_stoppedProcess (M := fun t (_ : Unit) ↦ x t) (ω := ()) hx.isRightContinuous (fun _ ↦ (c : WithTop ℝ≥0))
    simp only [stoppedProcess, untopA_min_coe] at hrc ⊢
    refine ⟨hrc, fun t ↦ ?_⟩
    rcases le_or_gt t c with htc | hct
    · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_left ((Set.mem_Iio.1 hs).le.trans htc)]
    · refine ⟨x c, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hct] with s hs
      rw [min_eq_right hs.1.le]

/-- A regular path, stopped at a time `T` before which it is bounded by `n`, is bounded by `n + c`
if its jumps are at most `c`. -/
private lemma abs_stopped_le {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {n c : ℝ} (h0 : |x 0| ≤ n) (hc : ∀ t, |pathJump x t| ≤ c)
    {T : WithTop ℝ≥0} (h : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < T → |x s| ≤ n) (t : ℝ≥0) :
    |x (min (t : WithTop ℝ≥0) T).untopA| ≤ n + c := by
  have key (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) ≤ T) : |x s| ≤ n + c :=
    abs_le_add_of_forall_lt_of_abs_pathJump_le hx h0 (fun r hr ↦ h r ((WithTop.coe_lt_coe.2 hr).trans_le hs)) (hc s)
  cases T with
  | top => simpa only [untopA_min_top] using key t le_top
  | coe b =>
    simp only [untopA_min_coe]
    exact key _ (WithTop.coe_le_coe.2 (min_le_right t b))

section Martingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], proof of Theorem 20.4: if the jumps of a regular local martingale `M` are
bounded, then `M - M_0` is a local `L²`-martingale. -/
theorem isLocalL2Martingale_sub_initial_of_abs_pathJump_le (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) : IsLocalL2Martingale 𝓕 P fun t ω ↦ M t ω - M 0 ω := by
  set N : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω - M 0 ω with hN
  have hNl : IsLocalMartingale 𝓕 P N := IsLocalMartingale.sub_initial hM
  have hNc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω := hcad.mono fun ω h1 ↦ h1.fun_sub (IsCadlag.const (c := M 0 ω))
  have hNj : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ N s ω) t| ≤ c := by
    filter_upwards [hcad, hc] with ω h1 h2 t
    have h3 := pathJump_sub_of_isCadlag h1 (IsCadlag.const (c := M 0 ω)) t
    rw [pathJump_const, sub_zero] at h3
    exact h3 ▸ h2 t
  obtain ⟨σ, hσ, hσm⟩ := hM.exists_localizing
  obtain ⟨hε, hεb⟩ := isLocalizingSequence_firstExit h𝓕 (fun t ↦ (hNl.stronglyAdapted t).measurable) hNc
  set ε : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ debut {p : ℝ≥0 × Ω | (n : ℝ) < ‖N p.1 p.2‖} ω
  refine ⟨hNl.stronglyAdapted, min σ ε, hσ.min hε, fun n ↦ ?_⟩
  have hmart : Martingale (stoppedProcess N (min σ ε n)) 𝓕 P := by
    have h1 : Martingale (stoppedProcess N (σ n)) 𝓕 P := hσm n
    have h2 : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess N (σ n) t ω :=
      hNc.mono fun ω h ↦ (isCadlag_stopped h (σ n ω)).isRightContinuous
    have h3 := martingale_stoppedProcess_of_rc h𝓕 h1 h2 (hε.isStoppingTime n)
    rw [stoppedProcess_stoppedProcess, inf_comm] at h3
    exact h3
  refine ⟨hmart, hNc.mono fun ω h ↦ isCadlag_stopped h (min σ ε n ω), ?_⟩
  have hb : ∀ᵐ ω ∂P, ∀ t, |stoppedProcess N (min σ ε n) t ω| ≤ n + c := by
    filter_upwards [hNc, hNj, hεb n] with ω h1 h2 h3 t
    refine abs_stopped_le h1 (by simp [hN]) h2 (fun s hs ↦ ?_) t
    exact h3 s (hs.trans_le (min_le_right _ _))
  refine (iSup_le fun t ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := n + c))
  have h4 := eLpNorm_le_of_ae_bound (p := 2) (hmart.integrable t).aestronglyMeasurable (hb.mono fun ω h ↦ h t)
  simpa using h4

/-- Step for [kallenberg2021], Theorem 20.4: for every `c > 0`, a semi-martingale has a
decomposition `M + A` where the jumps of `M` are at most `c` in absolute value and `M - M_0` is a
local `L²`-martingale. The book has `c = 1`. -/
theorem exists_isSemimartingaleDecomposition_abs_pathJump_le (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) {c : ℝ} (hc : 0 < c) :
    ∃ M A : ℝ≥0 → Ω → ℝ, IsSemimartingaleDecomposition 𝓕 P X M A ∧
      (∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) ∧ IsLocalL2Martingale 𝓕 P fun t ω ↦ M t ω - M 0 ω := by
  obtain ⟨M, A, h⟩ := hX
  obtain ⟨M', M'', hadd, hM', hM'c, hM'', hM''c, hM'0, hM'v, hj⟩ :=
    exists_isLocalMartingale_add_abs_pathJump_le h𝓕 h.isLocalMartingale h.isCadlag_martingale hc
  refine ⟨M'', fun t ω ↦ M' t ω + A t ω, ?_, hj, isLocalL2Martingale_sub_initial_of_abs_pathJump_le h𝓕 hM'' hM''c hj⟩
  exact
    { adapted := h.adapted
      isLocalMartingale := hM''
      isCadlag_martingale := hM''c
      adapted_variation := fun t ↦ (hM'.stronglyAdapted t).measurable.add (h.adapted_variation t)
      isCadlag_variation := by
        filter_upwards [hM'c, h.isCadlag_variation] with ω h1 h2 using h1.fun_add h2
      zero_variation := by
        filter_upwards [hM'0, h.zero_variation] with ω h1 h2
        rw [h1, h2, add_zero]
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_add hM'v.hasLocallyFiniteVariation h.hasLocallyFiniteVariation
      indistinguishable := by
        filter_upwards [h.indistinguishable] with ω h1 t
        rw [h1 t, hadd t ω]
        ring }

/-- [kallenberg2021], proof of Theorem 20.4: every semi-martingale has a decomposition `M + A` where
`M - M_0` is a local `L²`-martingale. -/
theorem exists_isSemimartingaleDecomposition_isLocalL2Martingale (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) : ∃ M A : ℝ≥0 → Ω → ℝ, IsSemimartingaleDecomposition 𝓕 P X M A ∧
      IsLocalL2Martingale 𝓕 P fun t ω ↦ M t ω - M 0 ω := by
  obtain ⟨M, A, h, -, hL⟩ := exists_isSemimartingaleDecomposition_abs_pathJump_le h𝓕 hX one_pos
  exact ⟨M, A, h, hL⟩

end Martingales

end Kallenberg.Internal.Semimartingales
