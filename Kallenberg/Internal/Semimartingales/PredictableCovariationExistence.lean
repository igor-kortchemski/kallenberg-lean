/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.Semimartingales.LocalMeanSquareMartingales
public import Kallenberg.Internal.Semimartingales.LocallyIntegrableVariation

/-! # Existence and uniqueness of the predictable covariation

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableCovariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### Commutativity -/

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- [kallenberg2021], Proposition 20.1 (i), symmetry: `⟨M, N⟩ = ⟨N, M⟩`, as an equivalence between
the two relations. -/
theorem isPredictableCovariation_comm {M N V : ℝ≥0 → Ω → ℝ} :
    IsPredictableCovariation 𝓕 P M N V ↔ IsPredictableCovariation 𝓕 P N M V := by
  unfold IsPredictableCovariation
  exact iff_of_eq (congrArg (fun Z ↦ IsSignedCompensator 𝓕 P Z V)
    (funext fun t ↦ funext fun ω ↦ mul_comm (M t ω) (N t ω)))

/-! ### Variation of stopped processes -/

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A constant multiple of a process of locally integrable variation has locally integrable
variation. -/
private lemma hasLocallyIntegrableVariation_const_mul {A : ℝ≥0 → Ω → ℝ}
    (hA : HasLocallyIntegrableVariation 𝓕 P A) (c : ℝ) :
    HasLocallyIntegrableVariation 𝓕 P fun t ω ↦ c * A t ω := by
  constructor
  · filter_upwards [hA.hasLocallyFiniteVariation] with ω hω
    exact locallyBoundedVariationOn_const_mul hω c
  · obtain ⟨τ, hτ, hint⟩ := hA.exists_localizing
    refine ⟨τ, hτ, fun n ↦ ?_⟩
    calc ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess (fun t ω ↦ c * A t ω) (τ n) t ω) Set.univ ∂P
        = ∫⁻ ω, ‖c‖ₑ * eVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          have hstop : (fun t ↦ stoppedProcess (fun t ω ↦ c * A t ω) (τ n) t ω) =
              fun t ↦ c * stoppedProcess A (τ n) t ω := by
            funext t
            rfl
          rw [hstop, eVariationOn_const_mul]
      _ = ‖c‖ₑ * ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ ∂P :=
          lintegral_const_mul' _ _ (enorm_lt_top.ne)
      _ < ∞ := ENNReal.mul_lt_top (enorm_lt_top) (hint n)

/-! ### Congruence and linearity of signed compensators -/

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A signed compensator is unchanged under replacing the process or the compensator by
indistinguishable ones. -/
theorem IsSignedCompensator.congr (h𝓕 : 𝓕.IsCompleteFor P) {X X' A A' : ℝ≥0 → Ω → ℝ}
    (h : IsSignedCompensator 𝓕 P X A) (hX : Indistinguishable P X X') (hA : Indistinguishable P A A') :
    IsSignedCompensator 𝓕 P X' A' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.isCadlag, hX] with ω h1 h2
    have hfun : (fun t ↦ X' t ω) = fun t ↦ X t ω := funext fun t ↦ (h2 t).symm
    rwa [hfun]
  · obtain ⟨V, hV, hAV⟩ := h.isPredictableProcess
    exact ⟨V, hV, hA.symm.trans hAV⟩
  · filter_upwards [h.isCadlag_compensator, hA] with ω h1 h2
    have hfun : (fun t ↦ A' t ω) = fun t ↦ A t ω := funext fun t ↦ (h2 t).symm
    rwa [hfun]
  · filter_upwards [h.zero, hA] with ω h1 h2
    rw [← h2 0, h1]
  · exact hasLocallyIntegrableVariation_congr h.hasLocallyIntegrableVariation hA
  · have hind : Indistinguishable P (fun t ω ↦ X t ω - A t ω) (fun t ω ↦ X' t ω - A' t ω) := by
      filter_upwards [hX, hA] with ω hXω hAω t
      rw [hXω t, hAω t]
    exact IsLocalMartingale.congr_indistinguishable h𝓕 h.isLocalMartingale hind

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The predictable covariation relation is unchanged under replacing the processes or the
covariation by indistinguishable ones. -/
theorem IsPredictableCovariation.congr (h𝓕 : 𝓕.IsCompleteFor P) {M N M' N' V V' : ℝ≥0 → Ω → ℝ}
    (h : IsPredictableCovariation 𝓕 P M N V) (hM : Indistinguishable P M M') (hN : Indistinguishable P N N')
    (hV : Indistinguishable P V V') : IsPredictableCovariation 𝓕 P M' N' V' := by
  refine IsSignedCompensator.congr h𝓕 h ?_ hV
  filter_upwards [hM, hN] with ω hMω hNω t
  rw [hMω t, hNω t]

/-- A linear combination of signed compensators is a signed compensator of the same linear
combination of the processes. -/
theorem isSignedCompensator_linear (h𝓕 : 𝓕.IsCompleteFor P) {X Y A B : ℝ≥0 → Ω → ℝ}
    (hA : IsSignedCompensator 𝓕 P X A) (hB : IsSignedCompensator 𝓕 P Y B) (a b : ℝ) :
    IsSignedCompensator 𝓕 P (fun t ω ↦ a * X t ω + b * Y t ω)
      (fun t ω ↦ a * A t ω + b * B t ω) := by
  have hAad : Adapted 𝓕 A := by
    obtain ⟨V, hV, hAV⟩ := hA.isPredictableProcess
    exact (stronglyAdapted_of_indistinguishable h𝓕 hV.stronglyAdapted hAV.symm).adapted
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hA.isCadlag, hB.isCadlag] with ω h1 h2
    exact h1.continuous_comp₂ h2 (φ := fun x y ↦ a * x + b * y) (by fun_prop)
  · obtain ⟨V, hV, hAV⟩ := hA.isPredictableProcess
    obtain ⟨W, hW, hBW⟩ := hB.isPredictableProcess
    refine ⟨fun t ω ↦ a * V t ω + b * W t ω, ?_, ?_⟩
    · change StronglyMeasurable[𝓕.predictable]
        (fun p : ℝ≥0 × Ω ↦ a * V p.1 p.2 + b * W p.1 p.2)
      exact (hV.const_mul a).add (hW.const_mul b)
    · filter_upwards [hAV, hBW] with ω h1 h2 t
      rw [h1 t, h2 t]
  · filter_upwards [hA.isCadlag_compensator, hB.isCadlag_compensator] with ω h1 h2
    exact h1.continuous_comp₂ h2 (φ := fun x y ↦ a * x + b * y) (by fun_prop)
  · filter_upwards [hA.zero, hB.zero] with ω h1 h2
    simp [h1, h2]
  · have hvarA : HasLocallyIntegrableVariation 𝓕 P (fun t ω ↦ a * A t ω) :=
      hasLocallyIntegrableVariation_const_mul hA.hasLocallyIntegrableVariation a
    have hvarB : HasLocallyIntegrableVariation 𝓕 P (fun t ω ↦ b * B t ω) :=
      hasLocallyIntegrableVariation_const_mul hB.hasLocallyIntegrableVariation b
    have hA' : Adapted 𝓕 (fun t ω ↦ a * A t ω) := fun t ↦ (hAad t).const_mul a
    have hA'rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ a * A t ω :=
      hA.isCadlag_compensator.mono fun ω hω ↦
        (hω.continuous_comp (continuous_const.mul continuous_id)).isRightContinuous
    exact hasLocallyIntegrableVariation_add_of_adapted h𝓕 hA' hA'rc hvarA hvarB
  · have hrcA : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω - A t ω := by
      filter_upwards [hA.isCadlag, hA.isCadlag_compensator] with ω h1 h2
      exact h1.isRightContinuous.fun_sub h2.isRightContinuous
    have hrcB : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω - B t ω := by
      filter_upwards [hB.isCadlag, hB.isCadlag_compensator] with ω h1 h2
      exact h1.isRightContinuous.fun_sub h2.isRightContinuous
    have h1 := IsLocalMartingale.const_mul hA.isLocalMartingale a
    have h2 := IsLocalMartingale.const_mul hB.isLocalMartingale b
    have h3 := IsLocalMartingale.add h𝓕 h1 h2
      (hrcA.mono fun ω hω ↦ hω.fun_continuous_comp (continuous_const.mul continuous_id))
      (hrcB.mono fun ω hω ↦ hω.fun_continuous_comp (continuous_const.mul continuous_id))
    refine IsLocalMartingale.congr_indistinguishable h𝓕 h3 ?_
    exact .of_forall fun t ω ↦ by ring

/-! ### Squares of local `L²`-martingales -/

omit [𝓕.IsRightContinuous] in
/-- For a uniformly square-integrable martingale, the centered square is a submartingale. -/
private lemma submartingale_sq_sub_const_of_isL2BoundedMartingale {N : ℝ≥0 → Ω → ℝ}
    (hN : IsL2BoundedMartingale 𝓕 P N) :
    Submartingale (fun t ω ↦ N t ω ^ 2 - N 0 ω ^ 2) 𝓕 P := by
  have hL2 : ∀ t, MemLp (N t) 2 P := fun t ↦
    memLp_iff.mpr (lt_of_le_of_lt (le_iSup (fun s : ℝ≥0 ↦ eLpNorm (N s) 2 P) t) hN.bounded)
  have hstrong : StronglyAdapted 𝓕 (fun t ω ↦ N t ω ^ 2 - N 0 ω ^ 2) := fun t ↦
    ((hN.martingale.stronglyAdapted t).pow 2).sub
      (((hN.martingale.stronglyAdapted 0).mono (𝓕.mono zero_le)).pow 2)
  refine submartingale_of_condExp_sub_nonneg hstrong (fun t ↦ ?_) (fun i j hij ↦ ?_)
  · exact ((hL2 t).integrable_sq).sub ((hL2 0).integrable_sq)
  · have hD2 : Integrable (fun ω ↦ (N j ω - N i ω) ^ 2) P :=
      ((hL2 j).sub (hL2 i)).integrable_sq
    have hcross : Integrable (fun ω ↦ (2 * N i ω) * (N j ω - N i ω)) P :=
      (((hL2 i).const_mul 2).integrable_mul ((hL2 j).sub (hL2 i)))
    have hcross0 : P[fun ω ↦ (2 * N i ω) * (N j ω - N i ω) | 𝓕 i] =ᵐ[P] 0 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left
          ((hN.martingale.stronglyAdapted i).const_mul 2) hcross
          (MemLp.integrable one_le_two ((hL2 j).sub (hL2 i))),
        condExp_sub (MemLp.integrable one_le_two (hL2 j))
          (MemLp.integrable one_le_two (hL2 i)) (𝓕 i),
        hN.martingale.condExp_ae_eq hij] with ω h1 h2 h3
      have hform : (fun ω ↦ (2 * N i ω) * (N j ω - N i ω)) =
          (fun x ↦ 2 * N i x) * fun ω ↦ N j ω - N i ω := rfl
      have hform2 : (fun ω ↦ N j ω - N i ω) = N j - N i := rfl
      rw [hform, h1, Pi.mul_apply, hform2, h2, Pi.sub_apply, h3,
        condExp_of_stronglyMeasurable (𝓕.le i) (hN.martingale.stronglyAdapted i)
          (MemLp.integrable one_le_two (hL2 i)),
        sub_self, mul_zero, Pi.zero_apply]
    have hsub : (fun t ω ↦ N t ω ^ 2 - N 0 ω ^ 2) j - (fun t ω ↦ N t ω ^ 2 - N 0 ω ^ 2) i =
        fun ω ↦ N j ω ^ 2 - N i ω ^ 2 := by
      funext ω
      simp only [Pi.sub_apply]
      ring
    have hsplit : (fun ω ↦ N j ω ^ 2 - N i ω ^ 2) =
        (fun ω ↦ (N j ω - N i ω) ^ 2) + fun ω ↦ (2 * N i ω) * (N j ω - N i ω) := by
      funext ω
      simp only [Pi.add_apply]
      ring
    rw [hsub, hsplit]
    filter_upwards [condExp_add hD2 hcross (𝓕 i), hcross0,
        condExp_nonneg (μ := P) (m := 𝓕 i) (f := fun ω ↦ (N j ω - N i ω) ^ 2)
          (Eventually.of_forall fun ω ↦ sq_nonneg _)] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.zero_apply, add_zero]
    exact h3

omit [𝓕.IsRightContinuous] in
/-- For a local `L²`-martingale `M`, the process `M²` is a local submartingale. -/
private lemma isLocalSubmartingale_sq_of_isLocalL2Martingale
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M) :
    IsLocalSubmartingale 𝓕 P (fun t ω ↦ M t ω ^ 2) := by
  obtain ⟨τ, hτ, hτL2⟩ := hM.exists_localizing
  refine ⟨fun t ↦ (hM.stronglyAdapted t).measurable.pow measurable_const, τ, hτ, fun n ↦ ?_⟩
  have hsm := submartingale_sq_sub_const_of_isL2BoundedMartingale (hτL2 n)
  have hfun : (fun t ω ↦ stoppedProcess (fun t ω ↦ M t ω ^ 2) (τ n) t ω -
        (fun t ω ↦ M t ω ^ 2) 0 ω) =
      fun t ω ↦ (stoppedProcess M (τ n) t ω) ^ 2 - (stoppedProcess M (τ n) 0 ω) ^ 2 := by
    funext t ω
    rw [stoppedProcess_comp (u := M) (τ := τ n) (f := fun x : ℝ ↦ x ^ 2)]
    rw [stoppedProcess_zero_time M (τ n)]
  rw [hfun]
  exact hsm

/-- [kallenberg2021], start of Chapter 20: for a local `L²`-martingale `M`, the process `M²` is a
local sub-martingale. The predictable quadratic variation `⟨M⟩ = ⟨M, M⟩` is its compensator, in the
sense of Chapter 10. -/
theorem isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M) :
    IsLocalSubmartingale 𝓕 P (fun t ω ↦ M t ω ^ 2) ∧
      ∃ Q : ℝ≥0 → Ω → ℝ, IsCompensator 𝓕 P (fun t ω ↦ M t ω ^ 2) Q ∧
        ∀ V : ℝ≥0 → Ω → ℝ, IsPredictableCovariation 𝓕 P M M V ↔ Indistinguishable P V Q := by
  have hsub := isLocalSubmartingale_sq_of_isLocalL2Martingale hM
  have hcadM : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hM).1.2.1
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω ^ 2 :=
    hcadM.mono fun ω hω ↦ (hω.continuous_comp (continuous_pow 2)).isRightContinuous
  obtain ⟨⟨Q, hQ⟩, -⟩ := Kallenberg.Internal.Compensator.exists_isCompensator_and_unique h𝓕 hsub hrc
  refine ⟨hsub, Q, hQ, fun V ↦ ?_⟩
  have hQ_signed : IsSignedCompensator 𝓕 P (fun t ω ↦ M t ω ^ 2) Q :=
    (isSignedCompensator_iff_isCompensator h𝓕 hQ.isIncreasingProcess).2 hQ
  have hsq : (fun t ω ↦ M t ω * M t ω) = fun t ω ↦ M t ω ^ 2 := by
    funext t ω
    ring
  rw [IsPredictableCovariation, hsq]
  constructor
  · intro hV
    exact indistinguishable_of_isSignedCompensator h𝓕 hV hQ_signed
  · intro hVQ
    exact IsSignedCompensator.congr h𝓕 hQ_signed (.of_forall fun _ _ ↦ rfl) hVQ.symm

/-- [kallenberg2021], start of Chapter 20, and proof of Proposition 20.1: local `L²`-martingales `M`
and `N` have a predictable covariation `⟨M, N⟩`, and it is almost surely unique. -/
theorem exists_isPredictableCovariation_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) :
    (∃ V : ℝ≥0 → Ω → ℝ, IsPredictableCovariation 𝓕 P M N V) ∧
      ∀ V V' : ℝ≥0 → Ω → ℝ, IsPredictableCovariation 𝓕 P M N V → IsPredictableCovariation 𝓕 P M N V' →
        Indistinguishable P V V' := by
  have hlin := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hN).2
  have hMN : IsLocalL2Martingale 𝓕 P (fun t ω ↦ M t ω + N t ω) := by
    convert hlin 1 1 using 1
    funext t ω
    ring
  have hMsubN : IsLocalL2Martingale 𝓕 P (fun t ω ↦ M t ω - N t ω) := by
    convert hlin 1 (-1) using 1
    funext t ω
    ring
  obtain ⟨-, S, hS, -⟩ := isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale h𝓕 hMN
  obtain ⟨-, D, hD, -⟩ := isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale h𝓕 hMsubN
  have hSsigned : IsSignedCompensator 𝓕 P (fun t ω ↦ (M t ω + N t ω) ^ 2) S :=
    (isSignedCompensator_iff_isCompensator h𝓕 hS.isIncreasingProcess).2 hS
  have hDsigned : IsSignedCompensator 𝓕 P (fun t ω ↦ (M t ω - N t ω) ^ 2) D :=
    (isSignedCompensator_iff_isCompensator h𝓕 hD.isIncreasingProcess).2 hD
  have hlinSC := isSignedCompensator_linear h𝓕 hSsigned hDsigned (1 / 4) (-1 / 4)
  have hV : IsPredictableCovariation 𝓕 P M N (fun t ω ↦ (S t ω - D t ω) / 4) := by
    refine IsSignedCompensator.congr h𝓕 hlinSC ?_ ?_
    · exact .of_forall fun t ω ↦ by ring
    · exact .of_forall fun t ω ↦ by ring
  exact ⟨⟨_, hV⟩, fun V V' hV hV' ↦ indistinguishable_of_isSignedCompensator h𝓕 hV hV'⟩

end Kallenberg.Internal.Semimartingales
