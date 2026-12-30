/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales
public import Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks

/-! # Auxiliary results ([kallenberg2021], 18.5: symmetry, uniqueness, linearity, centering)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.QuadraticVariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-! ### Sums and multiples of paths of finite variation -/

section Variation

/-- The variation of a sum of two real functions is at most the sum of their variations. -/
theorem eVariationOn_add_le {α : Type*} [LinearOrder α] (x y : α → ℝ) (s : Set α) :
    eVariationOn (fun t ↦ x t + y t) s ≤ eVariationOn x s + eVariationOn y s := by
  refine iSup_le ?_
  rintro ⟨n, u, hu, hs⟩
  calc ∑ i ∈ Finset.range n, edist (x (u (i + 1)) + y (u (i + 1))) (x (u i) + y (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (x (u (i + 1))) (x (u i)) + edist (y (u (i + 1))) (y (u i))) :=
        Finset.sum_le_sum fun i _ ↦ edist_add_add_le _ _ _ _
    _ = ∑ i ∈ Finset.range n, edist (x (u (i + 1))) (x (u i)) +
          ∑ i ∈ Finset.range n, edist (y (u (i + 1))) (y (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn x s + eVariationOn y s :=
        add_le_add (eVariationOn.sum_le hu hs) (eVariationOn.sum_le hu hs)

/-- The sum of two real functions of locally bounded variation has locally bounded variation. -/
theorem locallyBoundedVariationOn_add {α : Type*} [LinearOrder α] {x y : α → ℝ} {s : Set α}
    (hx : LocallyBoundedVariationOn x s) (hy : LocallyBoundedVariationOn y s) :
    LocallyBoundedVariationOn (fun t ↦ x t + y t) s := fun a b ha hb ↦
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx a b ha hb, hy a b ha hb⟩) (eVariationOn_add_le x y _)

/-- A constant multiple of a real function of locally bounded variation has locally bounded
variation. -/
theorem locallyBoundedVariationOn_const_mul {α : Type*} [LinearOrder α] {x : α → ℝ} {s : Set α}
    (hx : LocallyBoundedVariationOn x s) (c : ℝ) : LocallyBoundedVariationOn (fun t ↦ c * x t) s :=
  (lipschitzWith_smul c).comp_locallyBoundedVariationOn hx

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {A B : ℝ≥0 → Ω → ℝ}

/-- The sum of two processes of locally finite variation has locally finite variation. -/
theorem hasLocallyFiniteVariation_add (hA : HasLocallyFiniteVariation P A) (hB : HasLocallyFiniteVariation P B) :
    HasLocallyFiniteVariation P fun t ω ↦ A t ω + B t ω := by
  filter_upwards [hA, hB] with ω h1 h2 using locallyBoundedVariationOn_add h1 h2

/-- A constant multiple of a process of locally finite variation has locally finite variation. -/
theorem hasLocallyFiniteVariation_const_mul (hA : HasLocallyFiniteVariation P A) (c : ℝ) :
    HasLocallyFiniteVariation P fun t ω ↦ c * A t ω := by
  filter_upwards [hA] with ω h1 using locallyBoundedVariationOn_const_mul h1 c

/-- The difference of two processes of locally finite variation has locally finite variation. -/
theorem hasLocallyFiniteVariation_sub (hA : HasLocallyFiniteVariation P A) (hB : HasLocallyFiniteVariation P B) :
    HasLocallyFiniteVariation P fun t ω ↦ A t ω - B t ω := by
  convert hasLocallyFiniteVariation_add hA (hasLocallyFiniteVariation_const_mul hB (-1)) using 3
  ring

end Variation

/-! ### Algebra of continuous local martingales -/

section ContinuousLocalMartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For a complete filtration, a process indistinguishable from a continuous local martingale is a
continuous local martingale. -/
theorem IsContinuousLocalMartingale.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → E}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (h : Indistinguishable P M N) : IsContinuousLocalMartingale 𝓕 P N := by
  refine ⟨IsLocalMartingale.congr_indistinguishable h𝓕 hM.toIsLocalMartingale h, ?_⟩
  filter_upwards [hM.continuous, h] with ω h1 h2
  exact h1.congr h2

/-- A constant multiple of a continuous local martingale is a continuous local martingale. -/
theorem IsContinuousLocalMartingale.const_mul {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (c : ℝ) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ c * M t ω := by
  refine ⟨IsLocalMartingale.const_mul hM.toIsLocalMartingale c, ?_⟩
  filter_upwards [hM.continuous] with ω h1 using continuous_const.mul h1

/-- If `M` is a continuous local martingale, so is the centered process `M - M_0`; the variable
`M_0` need not be integrable. -/
theorem IsContinuousLocalMartingale.sub_initial {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ M t ω - M 0 ω := by
  refine ⟨IsLocalMartingale.sub_initial hM.toIsLocalMartingale, ?_⟩
  filter_upwards [hM.continuous] with ω h1 using h1.sub continuous_const

/-- The sum of two continuous local martingales is a continuous local martingale. -/
theorem IsContinuousLocalMartingale.add [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M N : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ M t ω + N t ω := by
  refine ⟨IsLocalMartingale.add h𝓕 hM.toIsLocalMartingale hN.toIsLocalMartingale
    (hM.continuous.mono fun ω h ↦ h.isRightContinuous) (hN.continuous.mono fun ω h ↦ h.isRightContinuous), ?_⟩
  filter_upwards [hM.continuous, hN.continuous] with ω h1 h2 using h1.add h2

end ContinuousLocalMartingales

/-! ### The covariation relation -/

section Covariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], Theorem 18.5 (ii): `[M, N] = [N, M]`, as an equivalence between the two
relations. -/
theorem isCovariation_comm {M N V : ℝ≥0 → Ω → ℝ} : IsCovariation 𝓕 P M N V ↔ IsCovariation 𝓕 P N M V := by
  have key {M N : ℝ≥0 → Ω → ℝ} (h : IsCovariation 𝓕 P M N V) : IsCovariation 𝓕 P N M V := by
    refine ⟨h.continuous, h.zero, h.hasLocallyFiniteVariation, ?_⟩
    convert h.isLocalMartingale using 3
    ring
  exact ⟨key, key⟩

/-- For a complete filtration, the relation `[M, N] = V` is preserved when `M`, `N` and `V` are
replaced by indistinguishable processes. -/
theorem IsCovariation.congr (h𝓕 : 𝓕.IsCompleteFor P) {M M' N N' V V' : ℝ≥0 → Ω → ℝ} (h : IsCovariation 𝓕 P M N V)
    (hM : Indistinguishable P M M') (hN : Indistinguishable P N N') (hV : Indistinguishable P V V') :
    IsCovariation 𝓕 P M' N' V' := by
  refine ⟨?_, ?_, ?_, IsLocalMartingale.congr_indistinguishable h𝓕 h.isLocalMartingale ?_⟩
  · filter_upwards [h.continuous, hV] with ω h1 h2 using h1.congr h2
  · filter_upwards [h.zero, hV] with ω h1 h2
    rw [← h2 0, h1]
  · filter_upwards [h.hasLocallyFiniteVariation, hV] with ω h1 h2
    rwa [show (fun t ↦ V' t ω) = fun t ↦ V t ω from funext fun t ↦ (h2 t).symm]
  · filter_upwards [hM, hN, hV] with ω h1 h2 h3 t
    rw [h1 t, h2 t, h3 t]

/-- The paths of `M N - V` are almost surely right-continuous. -/
private lemma ae_isRightContinuous_mul_sub {M N V : ℝ≥0 → Ω → ℝ} (hM : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω)
    (hN : ∀ᵐ ω ∂P, Continuous fun t ↦ N t ω) (hV : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) :
    ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω * N t ω - V t ω := by
  filter_upwards [hM, hN, hV] with ω h1 h2 h3 using ((h1.mul h2).sub h3).isRightContinuous

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 18.5, last assertion: the covariation process is almost surely unique.
-/
theorem isCovariation_unique (h𝓕 : 𝓕.IsCompleteFor P) {M N V V' : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) (hV : IsCovariation 𝓕 P M N V)
    (hV' : IsCovariation 𝓕 P M N V') : Indistinguishable P V V' := by
  have h1 : IsLocalMartingale 𝓕 P fun t ω ↦ V t ω - V' t ω := by
    convert IsLocalMartingale.sub h𝓕 hV'.isLocalMartingale hV.isLocalMartingale
      (ae_isRightContinuous_mul_sub hM.continuous hN.continuous hV'.continuous)
      (ae_isRightContinuous_mul_sub hM.continuous hN.continuous hV.continuous) using 3
    ring
  have h2 := ae_eq_zero_of_isLocalMartingale_of_finiteVariation h𝓕 h1 ?_ ?_
    (hasLocallyFiniteVariation_sub hV.hasLocallyFiniteVariation hV'.hasLocallyFiniteVariation)
  · filter_upwards [h2] with ω hω t using sub_eq_zero.1 (hω t)
  · filter_upwards [hV.continuous, hV'.continuous] with ω h3 h4 using h3.sub h4
  · filter_upwards [hV.zero, hV'.zero] with ω h3 h4
    rw [h3, h4, sub_zero]

/-- [kallenberg2021], Theorem 18.5 (iii): `[a M₁ + b M₂, N] = a [M₁, N] + b [M₂, N]`. -/
theorem isCovariation_linear (h𝓕 : 𝓕.IsCompleteFor P) {M₁ M₂ N V₁ V₂ : ℝ≥0 → Ω → ℝ}
    (hM₁ : IsContinuousLocalMartingale 𝓕 P M₁) (hM₂ : IsContinuousLocalMartingale 𝓕 P M₂)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hV₁ : IsCovariation 𝓕 P M₁ N V₁) (hV₂ : IsCovariation 𝓕 P M₂ N V₂)
    (a b : ℝ) :
    IsCovariation 𝓕 P (fun t ω ↦ a * M₁ t ω + b * M₂ t ω) N fun t ω ↦ a * V₁ t ω + b * V₂ t ω := by
  refine ⟨?_, ?_, hasLocallyFiniteVariation_add (hasLocallyFiniteVariation_const_mul hV₁.hasLocallyFiniteVariation a)
    (hasLocallyFiniteVariation_const_mul hV₂.hasLocallyFiniteVariation b), ?_⟩
  · filter_upwards [hV₁.continuous, hV₂.continuous] with ω h1 h2
    exact (continuous_const.mul h1).add (continuous_const.mul h2)
  · filter_upwards [hV₁.zero, hV₂.zero] with ω h1 h2
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  · convert IsLocalMartingale.add h𝓕 (IsLocalMartingale.const_mul hV₁.isLocalMartingale a)
      (IsLocalMartingale.const_mul hV₂.isLocalMartingale b)
      ((ae_isRightContinuous_mul_sub hM₁.continuous hN.continuous hV₁.continuous).mono
        fun ω h ↦ h.fun_continuous_comp (continuous_const_mul a))
      ((ae_isRightContinuous_mul_sub hM₂.continuous hN.continuous hV₂.continuous).mono
        fun ω h ↦ h.fun_continuous_comp (continuous_const_mul b)) using 3
    ring

/-- [kallenberg2021], Theorem 18.5 (ii) and (iii): `[M, a N₁ + b N₂] = a [M, N₁] + b [M, N₂]`. -/
theorem isCovariation_linear_right (h𝓕 : 𝓕.IsCompleteFor P) {M N₁ N₂ V₁ V₂ : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN₁ : IsContinuousLocalMartingale 𝓕 P N₁)
    (hN₂ : IsContinuousLocalMartingale 𝓕 P N₂) (hV₁ : IsCovariation 𝓕 P M N₁ V₁) (hV₂ : IsCovariation 𝓕 P M N₂ V₂)
    (a b : ℝ) :
    IsCovariation 𝓕 P M (fun t ω ↦ a * N₁ t ω + b * N₂ t ω) fun t ω ↦ a * V₁ t ω + b * V₂ t ω :=
  isCovariation_comm.1 (isCovariation_linear h𝓕 hN₁ hN₂ hM (isCovariation_comm.1 hV₁) (isCovariation_comm.1 hV₂) a b)

/-- Adding to `M` a variable `ξ` of `𝓕 0`, integrable or not, does not change the covariation of `M`
and `N`. -/
private lemma isCovariation_add_initial (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) (hV : IsCovariation 𝓕 P M N V)
    {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) : IsCovariation 𝓕 P (fun t ω ↦ M t ω + ξ ω) N V := by
  obtain ⟨h1, -, h2⟩ := isCovariation_const (P := P) hξ
  convert isCovariation_linear h𝓕 hM h1 hN hV (h2 N hN) 1 1 using 3
  · ring
  · ring

/-- `[M, N] = [M - M_0, N]`, as an equivalence. -/
private lemma isCovariation_sub_initial_left_iff (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) :
    IsCovariation 𝓕 P M N V ↔ IsCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) N V := by
  have h0 : Measurable[𝓕 0] (M 0) := (hM.stronglyAdapted 0).measurable
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [sub_eq_add_neg] using isCovariation_add_initial h𝓕 hM hN h (ξ := fun ω ↦ -M 0 ω) h0.neg
  · simpa only [sub_add_cancel] using
      isCovariation_add_initial h𝓕 (IsContinuousLocalMartingale.sub_initial hM) hN h h0

/-- [kallenberg2021], Theorem 18.5 (iv): `[M, N] = [M - M_0, N]`, and also
`[M, N] = [M - M_0, N - N_0]`. The variables `M_0` and `N_0` need not be integrable. -/
theorem isCovariation_sub_initial_iff (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) :
    (IsCovariation 𝓕 P M N V ↔ IsCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) N V) ∧
      (IsCovariation 𝓕 P M N V ↔ IsCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) (fun t ω ↦ N t ω - N 0 ω) V) := by
  have h1 := isCovariation_sub_initial_left_iff (V := V) h𝓕 hM hN
  have h2 := isCovariation_sub_initial_left_iff (V := V) h𝓕 hN (IsContinuousLocalMartingale.sub_initial hM)
  exact ⟨h1, h1.trans (isCovariation_comm.trans (h2.trans isCovariation_comm))⟩

/-- Polarization, as in the proof of [kallenberg2021], Theorem 18.5: if `S` is a covariation of
`M + N` with itself and `D` one of `M - N` with itself, then `(S - D) / 4` is a covariation of `M`
and `N`. -/
theorem isCovariation_polarization (h𝓕 : 𝓕.IsCompleteFor P) {M N S D : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hS : IsCovariation 𝓕 P (fun t ω ↦ M t ω + N t ω) (fun t ω ↦ M t ω + N t ω) S)
    (hD : IsCovariation 𝓕 P (fun t ω ↦ M t ω - N t ω) (fun t ω ↦ M t ω - N t ω) D) :
    IsCovariation 𝓕 P M N fun t ω ↦ (S t ω - D t ω) / 4 := by
  have hs : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω + N t ω := by
    filter_upwards [hM.continuous, hN.continuous] with ω h1 h2 using h1.add h2
  have hd : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω - N t ω := by
    filter_upwards [hM.continuous, hN.continuous] with ω h1 h2 using h1.sub h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hS.continuous, hD.continuous] with ω h1 h2 using (h1.sub h2).div_const 4
  · filter_upwards [hS.zero, hD.zero] with ω h1 h2
    rw [h1, h2, sub_zero, zero_div]
  · convert hasLocallyFiniteVariation_const_mul
      (hasLocallyFiniteVariation_sub hS.hasLocallyFiniteVariation hD.hasLocallyFiniteVariation) (1 / 4) using 3
    ring
  · convert IsLocalMartingale.const_mul (IsLocalMartingale.sub h𝓕 hS.isLocalMartingale hD.isLocalMartingale
      (ae_isRightContinuous_mul_sub hs hs hS.continuous) (ae_isRightContinuous_mul_sub hd hd hD.continuous)) (1 / 4) using 3
    ring

end Covariation

end Kallenberg.Internal.StochasticCalculus
