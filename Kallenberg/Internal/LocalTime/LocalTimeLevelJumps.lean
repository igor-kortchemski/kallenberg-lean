/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.ProcessCompositionIntegrands
public import Kallenberg.Internal.LocalTime.LevelRegularLocalTimes
public import Kallenberg.Internal.LocalTime.RationalLevels
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.StochasticCalculus.Zero

/-! # Auxiliary results: Jumps in the level, joint continuity, uniqueness

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.LevelRegularity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Check of `IsSemimartingaleLocalTimeField`: the regular version is unique, up to one null set for
all levels and times. -/
theorem ae_forall_eq_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} {L L' : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) (hL' : IsSemimartingaleLocalTimeField 𝓕 P X L') :
    ∀ᵐ ω ∂P, ∀ (a : ℝ) (t : ℝ≥0), L a t ω = L' a t ω := by
  have hX := isContinuousSemimartingale_of_isSemimartingaleLocalTimeField h𝓕 hL
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ t : ℝ≥0, L (q : ℝ) t ω = L' (q : ℝ) t ω :=
    ae_all_iff.2 fun q ↦
      (exists_isSemimartingaleLocalTime_and_unique h𝓕 hX (q : ℝ)).2.1 _ _
        (hL.isSemimartingaleLocalTime _) (hL'.isSemimartingaleLocalTime _)
  filter_upwards [hrat, hL.tendstoUniformlyOn_right, hL'.tendstoUniformlyOn_right] with ω hq hLr hL'r
  intro a t
  have h1 : Tendsto (fun b ↦ L b t ω) (𝓝[>] a) (𝓝 (L a t ω)) :=
    (hLr a t).tendsto_at (Set.mem_Iic.mpr le_rfl)
  have h2 : Tendsto (fun b ↦ L' b t ω) (𝓝[>] a) (𝓝 (L' a t ω)) :=
    (hL'r a t).tendsto_at (Set.mem_Iic.mpr le_rfl)
  exact eq_of_tendsto_nhdsGT_of_eq_rat h1 h2 fun q ↦ hq q t

/-- Check of `IsSemimartingaleLocalTimeField`: a family of local times that is almost surely
right-continuous in the level, at each time separately, is a regular version. So the
"right-continuous local time" of Theorem 29.5 is a field in the sense used here. -/
theorem isSemimartingaleLocalTimeField_of_isRightContinuous (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : ∀ a, IsSemimartingaleLocalTime 𝓕 P X a (L a)) (hr : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IsRightContinuous fun a ↦ L a t ω) :
    IsSemimartingaleLocalTimeField 𝓕 P X L := by
  have hX := isContinuousSemimartingale_of_isSemimartingaleLocalTime h𝓕 (hL 0)
  obtain ⟨L', hL'⟩ := exists_isSemimartingaleLocalTimeField h𝓕 hX
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ t : ℝ≥0, L (q : ℝ) t ω = L' (q : ℝ) t ω :=
    ae_all_iff.2 fun q ↦
      (exists_isSemimartingaleLocalTime_and_unique h𝓕 hX (q : ℝ)).2.1 _ _
        (hL _) (hL'.isSemimartingaleLocalTime _)
  have huniq : ∀ᵐ ω ∂P, ∀ (a : ℝ) (t : ℝ≥0), L a t ω = L' a t ω := by
    filter_upwards [hrat, hr, hL'.tendstoUniformlyOn_right] with ω hq hrω hL'r
    intro a t
    have h1 : Tendsto (fun b ↦ L b t ω) (𝓝[>] a) (𝓝 (L a t ω)) := hrω t a
    have h2 : Tendsto (fun b ↦ L' b t ω) (𝓝[>] a) (𝓝 (L' a t ω)) :=
      (hL'r a t).tendsto_at (Set.mem_Iic.mpr le_rfl)
    exact eq_of_tendsto_nhdsGT_of_eq_rat h1 h2 fun q ↦ hq q t
  refine ⟨hL, ?_, ?_⟩
  · filter_upwards [huniq, hL'.tendstoUniformlyOn_right] with ω hω hL'ω
    intro a T
    have hfun : (fun (b : ℝ) (t : ℝ≥0) ↦ L b t ω) = fun b t ↦ L' b t ω :=
      funext fun b ↦ funext fun t ↦ hω b t
    have hlim : (fun t : ℝ≥0 ↦ L a t ω) = fun t ↦ L' a t ω :=
      funext fun t ↦ hω a t
    rw [hfun, hlim]
    exact hL'ω a T
  · filter_upwards [huniq, hL'.exists_tendstoUniformlyOn_left] with ω hω hL'ω
    intro a
    obtain ⟨l, hl⟩ := hL'ω a
    refine ⟨l, fun T ↦ ?_⟩
    have hfun : (fun (b : ℝ) (t : ℝ≥0) ↦ L b t ω) = fun b t ↦ L' b t ω :=
      funext fun b ↦ funext fun t ↦ hω b t
    rw [hfun]
    exact hl T

/-- [kallenberg2021], Theorem 29.4 (Trotter, Yor), second part: if `X = M + A` is the canonical
decomposition, then `L_t^a - L_t^{a-} = 2 ∫_0^t 1 {X_s = a} dA_s`, almost surely for all levels `a`
and all times `t` together. The left limit in the level exists by the definition of the field. -/
theorem ae_sub_leftLim_eq_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X M A : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) :
    ∀ᵐ ω ∂P, ∀ (a : ℝ) (t : ℝ≥0), L a t ω - Function.leftLim (fun b ↦ L b t ω) a =
      2 * finiteVariationIntegral (fun s ω' ↦ {ω'' | X s ω'' = a}.indicator 1 ω') A t ω := by
  obtain ⟨J, hJc, -, hL₀⟩ := exists_isSemimartingaleLocalTimeField_of_decomposition h𝓕 hX
  filter_upwards [ae_forall_eq_of_isSemimartingaleLocalTimeField h𝓕 hL hL₀, IsContinuousSemimartingaleDecomposition.continuous hX,
    hX.continuous_variation, hX.hasLocallyFiniteVariation] with ω hω hXω hAω hAvω a t
  have hlim := (tendstoUniformlyOn_tanaka_left (J := fun b t ↦ J b t ω) hXω hAvω hAω.isRightContinuous (hJc ω) a t).tendsto_at
    (Set.mem_Iic.2 le_rfl)
  have hleft : Function.leftLim (fun b ↦ L b t ω) a =
      |X t ω - a| - |X 0 ω - a| - J a t ω - pathIntegral (fun s ↦ Real.leftSign (X s ω - a)) (fun s ↦ A s ω) t -
        2 * pathIntegral (fun s ↦ ({a} : Set ℝ).indicator 1 (X s ω)) (fun s ↦ A s ω) t :=
    leftLim_eq_of_tendsto (h := nhdsLT_neBot_of_exists_lt (exists_lt a)) (hlim.congr fun b ↦ (hω b t).symm)
  have hind : finiteVariationIntegral (fun s ω' ↦ {ω'' | X s ω'' = a}.indicator 1 ω') A t ω =
      pathIntegral (fun s ↦ ({a} : Set ℝ).indicator 1 (X s ω)) (fun s ↦ A s ω) t := by
    refine congrArg (fun v : ℝ≥0 → ℝ ↦ pathIntegral v (fun s ↦ A s ω) t) (funext fun s ↦ ?_)
    by_cases h : X s ω = a <;> simp [Set.indicator, h]
  rw [hleft, hω a t, hind]
  simp only [finiteVariationIntegral]
  ring

/-- [kallenberg2021], before Theorem 29.4: for a continuous local martingale the regular version of
the local times is almost surely continuous in the level and the time together. -/
theorem ae_continuous_uncurry_of_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hL : IsSemimartingaleLocalTimeField 𝓕 P M L) :
    ∀ᵐ ω ∂P, Continuous fun p : ℝ × ℝ≥0 ↦ L p.1 p.2 ω := by
  obtain ⟨J, hJc, -, hL₀⟩ := exists_isSemimartingaleLocalTimeField_of_decomposition h𝓕
    (Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hM)
  filter_upwards [ae_forall_eq_of_isSemimartingaleLocalTimeField h𝓕 hL hL₀, hM.continuous] with ω hω hMc
  have hfun : (fun p : ℝ × ℝ≥0 ↦ L p.1 p.2 ω) =
      fun p : ℝ × ℝ≥0 ↦ |M p.2 ω - p.1| - |M 0 ω - p.1| - J p.1 p.2 ω := by
    funext p
    rw [hω p.1 p.2]
    change |M p.2 ω - p.1| - |M 0 ω - p.1| - J p.1 p.2 ω -
      finiteVariationIntegral (fun s ω' ↦ Real.leftSign (M s ω' - p.1)) (fun _ _ ↦ (0 : ℝ)) p.2 ω = _
    rw [finiteVariationIntegral_zero_right]
    ring
  rw [hfun]
  have hMp : Continuous fun p : ℝ × ℝ≥0 ↦ M p.2 ω := hMc.comp continuous_snd
  have hJp : Continuous fun p : ℝ × ℝ≥0 ↦ J p.1 p.2 ω := hJc ω
  fun_prop

end Stochastic

end Kallenberg.Internal.LocalTime
