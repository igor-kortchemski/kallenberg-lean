/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsTangential
import Kallenberg.Internal.LevyProcesses.CadlagPaths
import Kallenberg.Internal.Semimartingales.JumpWindows
import Kallenberg.Compensator.RandomMeasures
import Kallenberg.Semimartingales.MartingaleParts
import Kallenberg.StochasticCalculus.QuadraticVariation
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.Semimartingales.LocalMeanSquareMartingales
import Kallenberg.Semimartingales.SemimartingaleIntegral

/-! # Auxiliary results: Existence and pathwise uniqueness

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalCharacteristics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.LevyProcesses

section Canonical

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

omit [𝓕.IsRightContinuous] in
/-- The coordinate processes of an adapted process in `ℝᵈ` are adapted. -/
private lemma adapted_coord {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hY : Adapted 𝓕 Y) (i : Fin d) :
    Adapted 𝓕 fun t ω ↦ Y t ω i := fun t ↦
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hY t)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The sum `jumpSum X 1` of the jumps larger than `1` vanishes at time `0`. -/
private lemma big_one_zero (ω : Ω) : JumpWindows.jumpSum X 1 0 ω = 0 := by
  simp [JumpWindows.jumpSum]

omit [IsProbabilityMeasure P] in
/-- The jumps of the coordinate `i` of the large-jump sum are the jumps of `X` larger than `1` in
that coordinate. -/
private lemma pathJump_big_coord {ω : Ω}
    (hXcad : IsCadlag fun t ↦ X t ω)
    (hbigcad : IsCadlag fun t ↦ JumpWindows.jumpSum X 1 t ω)
    (hbigjump : ∀ t, pathJump (fun s ↦ JumpWindows.jumpSum X 1 s ω) t =
      if 1 < ‖pathJump (fun s ↦ X s ω) t‖ then pathJump (fun s ↦ X s ω) t else 0)
    (t : ℝ≥0) (i : Fin d) :
    pathJump (fun s ↦ JumpWindows.jumpSum X 1 s ω i) t =
      if 1 < ‖pathJump (fun s ↦ X s ω) t‖ then pathJump (fun s ↦ X s ω i) t else 0 := by
  have h1 := pathJump_apply_coord hbigcad t i
  have h2 := pathJump_apply_coord hXcad t i
  rw [← h1, hbigjump t]
  by_cases h : 1 < ‖pathJump (fun s ↦ X s ω) t‖
  · simp only [h, ite_true]
    exact h2
  · simp [h]

omit [IsProbabilityMeasure P] in
/-- For a decomposition `X_i = L + D`, the jumps of `D - jumpSum X 1` are bounded by `1 + |ΔL|`. -/
private lemma abs_pathJump_sub_big_le {ω : Ω} {L D : ℝ≥0 → Ω → ℝ} (i : Fin d)
    (hXcad : IsCadlag fun t ↦ X t ω)
    (hLcad : IsCadlag fun t ↦ L t ω)
    (hDcad : IsCadlag fun t ↦ D t ω)
    (hbigcad : IsCadlag fun t ↦ JumpWindows.jumpSum X 1 t ω)
    (hbigjump : ∀ t, pathJump (fun s ↦ JumpWindows.jumpSum X 1 s ω) t =
      if 1 < ‖pathJump (fun s ↦ X s ω) t‖ then pathJump (fun s ↦ X s ω) t else 0)
    (hXeq : ∀ t, X t ω i = L t ω + D t ω) (t : ℝ≥0) :
    |pathJump (fun s ↦ D s ω - JumpWindows.jumpSum X 1 s ω i) t| ≤ 1 + |pathJump (fun s ↦ L s ω) t| := by
  have hbigicad : IsCadlag (fun s ↦ JumpWindows.jumpSum X 1 s ω i) :=
    hbigcad.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
  have hXeq' : (fun s ↦ X s ω i) = fun s ↦ L s ω + D s ω := funext hXeq
  have hpathD : pathJump (fun s ↦ D s ω) t = pathJump (fun s ↦ X s ω i) t - pathJump (fun s ↦ L s ω) t := by
    have h := pathJump_add_of_isCadlag hLcad hDcad t
    rw [hXeq', h]
    ring
  have hpathDsubB : pathJump (fun s ↦ D s ω - JumpWindows.jumpSum X 1 s ω i) t =
      pathJump (fun s ↦ D s ω) t - pathJump (fun s ↦ JumpWindows.jumpSum X 1 s ω i) t :=
    pathJump_sub_of_isCadlag hDcad hbigicad t
  have hb := pathJump_big_coord hXcad hbigcad hbigjump t i
  have hx_coord : pathJump (fun s ↦ X s ω i) t = (pathJump (fun s ↦ X s ω) t) i :=
    (pathJump_apply_coord hXcad t i).symm
  rw [hpathDsubB, hpathD, hb]
  by_cases h : 1 < ‖pathJump (fun s ↦ X s ω) t‖
  · simp only [h, ite_true]
    rw [hx_coord]
    have : (pathJump (fun s ↦ X s ω) t) i - pathJump (fun s ↦ L s ω) t -
        (pathJump (fun s ↦ X s ω) t) i = -pathJump (fun s ↦ L s ω) t := by ring
    rw [this, abs_neg]
    exact le_add_of_nonneg_left (by norm_num)
  · simp only [h, ite_false, sub_zero]
    have h1 : |pathJump (fun s ↦ X s ω i) t - pathJump (fun s ↦ L s ω) t| ≤
        |pathJump (fun s ↦ X s ω i) t| + |pathJump (fun s ↦ L s ω) t| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (pathJump (fun s ↦ X s ω i) t) (-pathJump (fun s ↦ L s ω) t)
    have h2 : |pathJump (fun s ↦ X s ω i) t| ≤ ‖pathJump (fun s ↦ X s ω) t‖ := by
      rw [hx_coord]
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (pathJump (fun s ↦ X s ω) t) i
    have h3 : ‖pathJump (fun s ↦ X s ω) t‖ ≤ 1 := le_of_not_gt h
    linarith

/-- Check of `IsLocalCharacteristics`: every semi-martingale in `ℝᵈ` has local characteristics, and
they are almost surely unique, for all times together. -/
theorem CanonicalTriple.canonical (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i) :
    ∃ (ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (C : ℝ≥0 → Ω → Fin d → Fin d → ℝ) (A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsLocalCharacteristics 𝓕 P X ν C A ∧
        ∀ (ν' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (C' : ℝ≥0 → Ω → Fin d → Fin d → ℝ)
          (A' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)), IsLocalCharacteristics 𝓕 P X ν' C' A' →
            ∀ᵐ ω ∂P, ν' ω = ν ω ∧ ∀ t, C' t ω = C t ω ∧ A' t ω = A t ω := by
  -- Jump measure window at the level `1`.
  obtain ⟨_, hXcad, ⟨ξ, hξMr, hξAd, hξLi, hξEq⟩, hwin⟩ := JumpWindows.windows h𝓕 hX
  obtain ⟨hbigAd, hbigVar, hbigCad⟩ := hwin 1 one_pos
  -- Compensator of the jumps.
  obtain ⟨ν, hνComp, hνUniq⟩ := exists_isCompensatorMeasure_and_unique h𝓕 hξMr hξAd hξLi
  -- Continuous martingale part and its covariation.
  have hMpart : ∀ i : Fin d, ∃ Y : ℝ≥0 → Ω → ℝ, IsContinuousMartingalePart 𝓕 P (fun t ω ↦ X t ω i) Y := fun i ↦
    (exists_isContinuousMartingalePart_and_unique h𝓕 (hX i)).1
  let Mcoord : Fin d → ℝ≥0 → Ω → ℝ := fun i ↦ Classical.choose (hMpart i)
  have hMcoord : ∀ i, IsContinuousMartingalePart 𝓕 P (fun t ω ↦ X t ω i) (Mcoord i) := fun i ↦
    Classical.choose_spec (hMpart i)
  let M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ WithLp.toLp 2 (fun i ↦ Mcoord i t ω)
  have hM_coord (i : Fin d) : (fun t ω ↦ M t ω i) = Mcoord i := by
    funext t ω
    exact PiLp.toLp_apply 2 (fun _ : Fin d ↦ ℝ) (fun i ↦ Mcoord i t ω) i
  have hMcov : ∀ i j : Fin d, ∃ V : ℝ≥0 → Ω → ℝ, IsCovariation 𝓕 P (Mcoord i) (Mcoord j) V := fun i j ↦ by
    obtain ⟨V, hV, -⟩ := exists_isCovariation h𝓕 (hMcoord i).isContinuousLocalMartingale (hMcoord j).isContinuousLocalMartingale
    exact ⟨V, hV⟩
  let Ccoord : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j ↦ Classical.choose (hMcov i j)
  have hCcoord : ∀ i j, IsCovariation 𝓕 P (Mcoord i) (Mcoord j) (Ccoord i j) := fun i j ↦
    Classical.choose_spec (hMcov i j)
  let C : ℝ≥0 → Ω → Fin d → Fin d → ℝ := fun t ω i j ↦ Ccoord i j t ω
  -- Canonical special semimartingale decomposition of `X_i - X_i(0) - largeJumpSum_i`.
  have hY_special : ∀ i : Fin d, IsSpecialSemimartingale 𝓕 P
      (fun t ω ↦ X t ω i - X 0 ω i - largeJumpSum X t ω i) := by
    intro i
    obtain ⟨L, D, hD⟩ := hX i
    let A_i : ℝ≥0 → Ω → ℝ := fun t ω ↦ D t ω - JumpWindows.jumpSum X 1 t ω i
    have hX0ad : Adapted 𝓕 (fun t ω ↦ X 0 ω i) := fun t ↦
      (hD.adapted 0).mono (𝓕.mono zero_le) le_rfl
    have hLJad : Adapted 𝓕 (fun t ω ↦ largeJumpSum X t ω i) := by
      rw [← JumpWindows.jumpSum_one X]
      exact adapted_coord hbigAd i
    have hY_ad : Adapted 𝓕 (fun t ω ↦ X t ω i - X 0 ω i - largeJumpSum X t ω i) :=
      (hD.adapted.sub hX0ad).sub hLJad
    have hY_eq : Indistinguishable P (fun t ω ↦ X t ω i - X 0 ω i - largeJumpSum X t ω i)
        fun t ω ↦ (L t ω - L 0 ω) + A_i t ω := by
      filter_upwards [hD.indistinguishable, hD.zero_variation] with ω hω h0 t
      have hbig : largeJumpSum X t ω i = JumpWindows.jumpSum X 1 t ω i := by
        rw [← JumpWindows.jumpSum_one X]
      rw [hω t, hω 0, h0, hbig]
      ring
    let M_i : ℝ≥0 → Ω → ℝ := fun t ω ↦ L t ω - L 0 ω
    have hM_i_lm : IsLocalMartingale 𝓕 P M_i := StochasticCalculus.IsLocalMartingale.sub_initial hD.isLocalMartingale
    have hM_i_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M_i t ω := by
      filter_upwards [hD.isCadlag_martingale] with ω hω
      exact hω.sub IsCadlag.const
    have hA_i_ad : Adapted 𝓕 A_i := hD.adapted_variation.sub (adapted_coord hbigAd i)
    have hA_i_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A_i t ω := by
      filter_upwards [hD.isCadlag_variation, hbigCad] with ω hDω hBω
      exact hDω.sub (hBω.1.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i))
    have hA_i_zero : ∀ᵐ ω ∂P, A_i 0 ω = 0 := by
      filter_upwards [hD.zero_variation] with ω hω
      simp [A_i, hω, big_one_zero (X := X) ω]
    have hA_i_var : HasLocallyFiniteVariation P A_i :=
      Internal.StochasticCalculus.hasLocallyFiniteVariation_sub hD.hasLocallyFiniteVariation (hbigVar i)
    have hA_i_int : HasLocallyIntegrableVariation 𝓕 P A_i := by
      refine hasLocallyIntegrableVariation_of_abs_pathJump_le (A := A_i) (L := L) h𝓕 hA_i_ad hA_i_cad hA_i_var
        hD.isLocalMartingale hD.isCadlag_martingale (ρ := fun _ _ ↦ ⊤) (isLocalizingSequence_const_top 𝓕 P)
        (C := fun _ ↦ 1) ?_
      filter_upwards [hD.isCadlag_martingale, hD.isCadlag_variation, hD.indistinguishable, hXcad, hbigCad]
        with ω hLω hDω hω hXω hBω
      intro n t _ _
      have hbd := abs_pathJump_sub_big_le (ω := ω) (L := L) (D := D) i hXω hLω hDω hBω.1 hBω.2 hω t
      simpa [A_i, one_mul] using hbd
    have hdecomp : IsSemimartingaleDecomposition 𝓕 P
        (fun t ω ↦ X t ω i - X 0 ω i - largeJumpSum X t ω i) M_i A_i :=
      { adapted := hY_ad
        isLocalMartingale := hM_i_lm
        isCadlag_martingale := hM_i_cad
        adapted_variation := hA_i_ad
        isCadlag_variation := hA_i_cad
        zero_variation := hA_i_zero
        hasLocallyFiniteVariation := hA_i_var
        indistinguishable := hY_eq }
    exact ((isSpecialSemimartingale_iff_and_unique (X := fun t ω ↦ X t ω i - X 0 ω i - largeJumpSum X t ω i) h𝓕).1).mpr
      ⟨M_i, A_i, hdecomp, hA_i_int⟩
  let Ncoord : Fin d → ℝ≥0 → Ω → ℝ := fun i ↦ Classical.choose (hY_special i)
  let Acoord : Fin d → ℝ≥0 → Ω → ℝ := fun i ↦ Classical.choose (Classical.choose_spec (hY_special i))
  have hAcoord : ∀ i, IsSpecialSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ X t ω i - X 0 ω i - largeJumpSum X t ω i) (Ncoord i) (Acoord i) := fun i ↦
    Classical.choose_spec (Classical.choose_spec (hY_special i))
  let A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ WithLp.toLp 2 (fun i ↦ Acoord i t ω)
  have hA_coord (i : Fin d) : (fun t ω ↦ A t ω i) = Acoord i := by
    funext t ω
    exact PiLp.toLp_apply 2 (fun _ : Fin d ↦ ℝ) (fun i ↦ Acoord i t ω) i
  have hA_special : ∀ i, ∃ N : ℝ≥0 → Ω → ℝ, IsSpecialSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ X t ω i - X 0 ω i - largeJumpSum X t ω i) N fun t ω ↦ A t ω i := fun i ↦ by
    refine ⟨Ncoord i, ?_⟩
    rw [hA_coord i]
    exact hAcoord i
  have hLC : IsLocalCharacteristics 𝓕 P X ν C A := by
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨ξ, hξEq, hνComp⟩
    · refine ⟨M, ?_, ?_⟩
      · intro i
        rw [hM_coord i]
        exact hMcoord i
      · intro i j
        have hi : (fun t ω ↦ M t ω i) = Mcoord i := hM_coord i
        have hj : (fun t ω ↦ M t ω j) = Mcoord j := hM_coord j
        rw [hi, hj]
        exact hCcoord i j
    · exact hA_special
  refine ⟨ν, C, A, hLC, ?_⟩
  intro ν' C' A' hLC'
  obtain ⟨ξ', hξ'eq, hξ'comp⟩ := hLC'.exists_isCompensatorMeasure
  obtain ⟨M', hM'part, hM'cov⟩ := hLC'.exists_isContinuousMartingalePart
  have hA'part := hLC'.exists_isSpecialSemimartingaleDecomposition
  -- Uniqueness of the compensator.
  have hν'compξ : IsCompensatorMeasure 𝓕 P ξ ν' := by
    refine ⟨hξMr, hξ'comp.isMarkedRandomMeasure, fun B hB hBfin ↦ ?_⟩
    have hB' := hξ'comp.isCompensator B hB hBfin
    have hind : Indistinguishable P (markProcess ξ' B) (markProcess ξ B) := by
      filter_upwards [hξ'eq, hξEq] with ω hω' hω
      have heq : ξ' ω = ξ ω := hω'.trans hω.symm
      simp [markProcess, heq]
    refine ⟨hB'.isIncreasingProcess, hB'.hasLocallyIntegrableLimit, hB'.isPredictable, ?_, ?_⟩
    · have hind_sub : Indistinguishable P
          (fun t ω ↦ markProcess ξ' B t ω - markProcess ν' B t ω)
          (fun t ω ↦ markProcess ξ B t ω - markProcess ν' B t ω) := by
        filter_upwards [hind] with ω hω t
        rw [hω t]
      exact StochasticCalculus.IsLocalMartingale.congr_indistinguishable h𝓕 hB'.isLocalMartingale hind_sub
    · filter_upwards [hB'.isRightContinuous, hind] with ω hrc hω
      have heq : (fun t ↦ markProcess ξ B t ω) = fun t ↦ markProcess ξ' B t ω :=
        funext fun t ↦ (hω t).symm
      rwa [heq]
  have hνuniq : ∀ᵐ ω ∂P, ν' ω = ν ω := hνUniq ν' hν'compξ
  -- Uniqueness of the continuous martingale part and of the covariation.
  have hMuniq (i : Fin d) : Indistinguishable P (fun t ω ↦ M t ω i) (fun t ω ↦ M' t ω i) := by
    have h1 := (exists_isContinuousMartingalePart_and_unique h𝓕 (hX i)).2.1 (Mcoord i) (fun t ω ↦ M' t ω i)
      (hMcoord i) (hM'part i)
    rw [hM_coord i]
    exact h1
  have hCuniq (i j : Fin d) : ∀ᵐ ω ∂P, ∀ t, C t ω i j = C' t ω i j := by
    have hC'cov : IsCovariation 𝓕 P (fun t ω ↦ M' t ω i) (fun t ω ↦ M' t ω j) (Ccoord i j) :=
      StochasticCalculus.IsCovariation.congr h𝓕 (hCcoord i j) (hMuniq i) (hMuniq j)
        (Indistinguishable.refl P _)
    have h1 := isCovariation_unique h𝓕 (hM'part i).isContinuousLocalMartingale
      (hM'part j).isContinuousLocalMartingale hC'cov (hM'cov i j)
    filter_upwards [h1] with ω hω t
    exact hω t
  -- Uniqueness of the drift.
  have hAuniq (i : Fin d) : ∀ᵐ ω ∂P, ∀ t, A t ω i = A' t ω i := by
    obtain ⟨N', hN'⟩ := hA'part i
    have h1 : IsSpecialSemimartingaleDecomposition 𝓕 P
        (fun t ω ↦ X t ω i - X 0 ω i - largeJumpSum X t ω i) (Ncoord i) (fun t ω ↦ A t ω i) := by
      rw [hA_coord i]
      exact hAcoord i
    exact ((isSpecialSemimartingale_iff_and_unique
      (X := fun t ω ↦ X t ω i - X 0 ω i - largeJumpSum X t ω i) h𝓕).2
      (Ncoord i) (fun t ω ↦ A t ω i) N' (fun t ω ↦ A' t ω i) h1 hN').2
  have hCall : ∀ᵐ ω ∂P, ∀ p : Fin d × Fin d, ∀ t, C t ω p.1 p.2 = C' t ω p.1 p.2 := by
    filter_upwards [eventually_all.2 fun p : Fin d × Fin d ↦ hCuniq p.1 p.2] with ω hω p t
    exact hω p t
  have hAall : ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ t, A t ω i = A' t ω i :=
    eventually_all.2 hAuniq
  filter_upwards [hνuniq, hCall, hAall] with ω hνω hCω hAω
  refine ⟨hνω, fun t ↦ ⟨?_, ?_⟩⟩
  · funext i j
    exact (hCω (i, j) t).symm
  · apply WithLp.ofLp_injective
    funext i
    exact (hAω i t).symm

/-- Check of `IsLocalCharacteristics`: every semi-martingale in `ℝᵈ` has local characteristics, and
they are almost surely unique, for all times together. -/
theorem exists_isLocalCharacteristics_and_ae_unique (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i) :
    ∃ (ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (C : ℝ≥0 → Ω → Fin d → Fin d → ℝ) (A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsLocalCharacteristics 𝓕 P X ν C A ∧
        ∀ (ν' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (C' : ℝ≥0 → Ω → Fin d → Fin d → ℝ)
          (A' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)), IsLocalCharacteristics 𝓕 P X ν' C' A' →
            ∀ᵐ ω ∂P, ν' ω = ν ω ∧ ∀ t, C' t ω = C t ω ∧ A' t ω = A t ω :=
  CanonicalTriple.canonical h𝓕 hX

end Canonical

end Kallenberg.Internal.Semimartingales
