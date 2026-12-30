/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsTangential
public import Kallenberg.Internal.Semimartingales.JumpWindows
public import Kallenberg.Internal.Semimartingales.EnergyStops
public import Kallenberg.Internal.Semimartingales.JumpLimit
public import Kallenberg.Internal.Semimartingales.DriftJumps
import Kallenberg.Internal.Semimartingales.LocalMeanSquareMartingales
import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
import Kallenberg.Semimartingales.MartingaleParts
import Kallenberg.Internal.LevyProcesses.CadlagPaths
-- `import all` for the private `ae_isCadlag_of_isLocalCharacteristics`, `marksOver_jumpPointMeasure`
import all Kallenberg.Internal.Semimartingales.DriftJumps

/-! # Auxiliary results: Canonical compensated representation

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalCharacteristics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

namespace Representation

variable {d : ℕ}

local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-- The jump of a marked point process at a time `t` is the sum of the integrals of the small and
large marks at `t` for its jump measure. -/
private lemma siteMean_add_largeIntegral_eq_pathJump {x : ℝ≥0 → 𝐄} (t : ℝ≥0) :
    (jumpPointMeasure x).siteMean t +
      (∫ z in {z : JumpVector 𝐄 | 1 < ‖z.val‖}, z.val ∂(jumpPointMeasure x).marksOver {t}) =
    pathJump x t := by
  classical
  simp only [MeasureTheory.Measure.siteMean]
  rw [DriftJumps.marksOver_jumpPointMeasure t]
  by_cases h : 0 < t ∧ pathJump x t ≠ 0
  · rw [dite_eq_left h]
    let v : JumpVector 𝐄 := ⟨pathJump x t, h.2⟩
    change (∫ z in {z : JumpVector 𝐄 | ‖z.val‖ ≤ 1}, z.val
        ∂(Measure.dirac v : Measure (JumpVector 𝐄))) +
      (∫ z in {z : JumpVector 𝐄 | 1 < ‖z.val‖}, z.val
        ∂(Measure.dirac v : Measure (JumpVector 𝐄))) = pathJump x t
    rw [setIntegral_dirac, setIntegral_dirac]
    simp only [Set.mem_ofPred_eq]
    by_cases hv : ‖v.val‖ ≤ 1
    · have hnot : ¬ 1 < ‖v.val‖ := not_lt.2 hv
      rw [ite_eq_left hv, ite_eq_right hnot]
      simp [v, JumpVector.val]
    · have hgt : 1 < ‖v.val‖ := lt_of_not_ge hv
      rw [ite_eq_right hv, ite_eq_left hgt]
      simp [v, JumpVector.val]
  · rw [dite_eq_right h]
    simp [JumpVector.val]
    rcases not_and_or.1 h with hle | hzero
    · have ht : t = 0 := le_antisymm (not_lt.1 hle) zero_le
      subst ht
      simp [Kallenberg.Internal.LevyProcesses.pathJump_zero_eq]
    · simpa using (not_not.1 hzero).symm

end Representation

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}

local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

variable {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
  {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
  {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], before Theorem 16.20: the compensated sum of the jumps of `X` with norm larger
than `r` converges in probability, as `r → 0`, to `X - X_0 - M - A`, for any continuous martingale
part `M` of `X`. -/
theorem Representation.forPart (hf : 𝓕.IsCompleteFor P) (hx : IsLocalCharacteristics 𝓕 P X ν C A) {M : ℝ≥0 → Ω → 𝐄}
    (hm : ∀ i, IsContinuousMartingalePart 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ M t ω i)) :
    ∀ t, TendstoInMeasure P (fun (r : ℝ) ω ↦ compensatedJumpSum (jumpMeasure X ω) (ν ω) (jumpsAbove 𝐄 r) t) (𝓝[>] 0)
      fun ω ↦ X t ω - X 0 ω - M t ω - A t ω := by
  intro t
  obtain ⟨ξ, hξeq, hc⟩ := hx.exists_isCompensatorMeasure
  have hsm : IsVectorSemimartingale 𝓕 P (fun t ω i ↦ X t ω i) := fun i ↦ (hm i).isSemimartingale
  have hwin := JumpWindows.windows hf hsm
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := hwin.2.1
  let L : ℝ≥0 → Ω → 𝐄 := largeJumpSum X
  have hLad_big : Adapted 𝓕 (JumpWindows.jumpSum X 1) := (hwin.2.2.2 1 zero_lt_one).1
  have hLfv_big : ∀ i, HasLocallyFiniteVariation P fun t ω ↦ JumpWindows.jumpSum X 1 t ω i :=
    (hwin.2.2.2 1 zero_lt_one).2.1
  have hLcad_big : ∀ᵐ ω ∂P, IsCadlag fun t ↦ JumpWindows.jumpSum X 1 t ω :=
    (hwin.2.2.2 1 zero_lt_one).2.2.mono fun ω h ↦ h.1
  have hLad : Adapted 𝓕 L := by simpa [L, JumpWindows.jumpSum_one] using hLad_big
  have hLfv : ∀ i, HasLocallyFiniteVariation P fun t ω ↦ L t ω i := by
    intro i
    simpa [L, JumpWindows.jumpSum_one] using hLfv_big i
  have hLcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω := by simpa [L, JumpWindows.jumpSum_one] using hLcad_big
  have hp : IsMarkedPointProcess ξ P := JumpWindows.point hsm hc.source.measurable hξeq
  have henergy := EnergyStops.finite hf hx
  obtain ⟨_, _, _, D, hDspec, hDl2, hDlim⟩ := JumpLimit.limit hf hc hp henergy
  have hdrift : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ A s ω) t = (ν ω).siteMean t :=
    (DriftJumps.drift hf hx).1
  have hAcad_vec : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω := DriftJumps.ae_isCadlag_of_isLocalCharacteristics hx
  choose N hNdec using hx.exists_isSpecialSemimartingaleDecomposition
  let W : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω ↦ N i t ω - D t ω i
  have h_jump_DL_i : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t,
      pathJump (fun s ↦ D s ω i + L s ω i) t =
        pathJump (fun s ↦ X s ω i) t - pathJump (fun s ↦ A s ω i) t := by
    intro i
    filter_upwards [hξeq, hDspec, hdrift, hXcad, hAcad_vec, hLcad] with ω hξ hD hdr hXω hAω hLω
    intro t
    have hDω : IsCadlag fun t ↦ D t ω := hD.2.1
    have hLξω : ∀ s, (fun t ω ↦ ∫ p in largeJumps 𝐄 t, p.2.val ∂ξ ω) s ω = L s ω := by
      intro s
      dsimp [L, largeJumpSum]
      rw [hξ]
    have hfibre : (ξ ω).siteMean t +
        (∫ z in {z : JumpVector 𝐄 | 1 < ‖z.val‖}, z.val ∂(ξ ω).marksOver {t}) =
        pathJump (fun s ↦ X s ω) t := by
      rw [hξ]
      dsimp [jumpMeasure]
      exact Representation.siteMean_add_largeIntegral_eq_pathJump (x := fun s ↦ X s ω) t
    have hvec : pathJump (fun s ↦ D s ω + L s ω) t =
        pathJump (fun s ↦ X s ω) t - pathJump (fun s ↦ A s ω) t := by
      have hfun : (fun s ↦ D s ω + L s ω) =
          (fun s ↦ D s ω + (fun t ω ↦ ∫ p in largeJumps 𝐄 t, p.2.val ∂ξ ω) s ω) := by
        funext s
        rw [hLξω s]
      rw [hfun, hD.2.2 t, hfibre, hdr t]
    have hcoord_DL : (pathJump (fun s : ℝ≥0 ↦ (D s ω + L s ω : EuclideanSpace ℝ (Fin d))) t) i =
        pathJump (fun s : ℝ≥0 ↦ (D s ω i + L s ω i : ℝ)) t := by
      rw [Kallenberg.Internal.LevyProcesses.pathJump_apply_coord (hDω.fun_add hLω) t i]
      simp [PiLp.add_apply]
    have hcoord_X : (pathJump (fun s ↦ X s ω) t) i = pathJump (fun s ↦ X s ω i) t :=
      Kallenberg.Internal.LevyProcesses.pathJump_apply_coord hXω t i
    have hcoord_A : (pathJump (fun s ↦ A s ω) t) i = pathJump (fun s ↦ A s ω i) t :=
      Kallenberg.Internal.LevyProcesses.pathJump_apply_coord hAω t i
    have h := congrArg (fun v : 𝐄 ↦ v i) hvec
    simp only [PiLp.sub_apply] at h
    rw [hcoord_DL, hcoord_X, hcoord_A] at h
    exact h
  have hW_cad : ∀ i : Fin d, ∀ᵐ ω ∂P, IsCadlag fun t ↦ W i t ω := by
    intro i
    filter_upwards [ae_all_iff.2 (fun i ↦ (hNdec i).isCadlag_martingale), hDspec] with ω hNcad hD
    have hDcad_i : IsCadlag fun t ↦ D t ω i :=
      hD.2.1.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
    dsimp [W]
    exact (hNcad i).fun_sub hDcad_i
  have hW_jump_zero : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ W i s ω) t = 0 := by
    intro i
    filter_upwards [(hNdec i).indistinguishable, h_jump_DL_i i, hXcad, hLcad, hAcad_vec,
      hDspec, ae_all_iff.2 (fun i ↦ (hNdec i).isCadlag_martingale)] with ω hNind hDL hXω hLω hAω hD hNcad_all
    have hXcad_i : IsCadlag fun t ↦ X t ω i :=
      hXω.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
    have hLcad_i : IsCadlag fun t ↦ L t ω i :=
      hLω.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
    have hAcad_i : IsCadlag fun t ↦ A t ω i :=
      hAω.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
    have hDcad_i : IsCadlag fun t ↦ D t ω i :=
      hD.2.1.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
    have hNcad_i : IsCadlag fun t ↦ N i t ω := hNcad_all i
    intro t
    dsimp [W]
    have hleft : pathJump (fun s ↦ X s ω i - X 0 ω i - L s ω i) t =
        pathJump (fun s ↦ X s ω i) t - pathJump (fun s ↦ L s ω i) t := by
      have h1 : IsCadlag (fun s ↦ X s ω i - X 0 ω i) := hXcad_i.fun_sub IsCadlag.const
      rw [Kallenberg.Internal.LevyProcesses.pathJump_sub_of_isCadlag h1 hLcad_i t,
        Kallenberg.Internal.Semimartingales.pathJump_sub_const_of_isCadlag hXcad_i (X 0 ω i) t]
    have hright : pathJump (fun s ↦ N i s ω + A s ω i) t =
        pathJump (fun s ↦ N i s ω) t + pathJump (fun s ↦ A s ω i) t :=
      Kallenberg.Internal.LevyProcesses.pathJump_add_of_isCadlag hNcad_i hAcad_i t
    have hfun : (fun s ↦ X s ω i - X 0 ω i - L s ω i) = (fun s ↦ N i s ω + A s ω i) :=
      funext fun s ↦ hNind s
    have hNA : pathJump (fun s ↦ X s ω i) t - pathJump (fun s ↦ L s ω i) t =
        pathJump (fun s ↦ N i s ω) t + pathJump (fun s ↦ A s ω i) t := by
      rw [← hleft, ← hright, hfun]
    have hDadd : pathJump (fun s ↦ D s ω i + L s ω i) t =
        pathJump (fun s ↦ D s ω i) t + pathJump (fun s ↦ L s ω i) t :=
      Kallenberg.Internal.LevyProcesses.pathJump_add_of_isCadlag hDcad_i hLcad_i t
    have hNjump : pathJump (fun s ↦ N i s ω) t =
        pathJump (fun s ↦ X s ω i) t - pathJump (fun s ↦ L s ω i) t - pathJump (fun s ↦ A s ω i) t := by
      linarith [hNA]
    have hDjump : pathJump (fun s ↦ D s ω i) t =
        pathJump (fun s ↦ X s ω i) t - pathJump (fun s ↦ L s ω i) t - pathJump (fun s ↦ A s ω i) t := by
      have h := hDL t
      rw [hDadd] at h
      linarith [h]
    have hsub := Kallenberg.Internal.LevyProcesses.pathJump_sub_of_isCadlag hNcad_i hDcad_i t
    rw [hsub, hNjump, hDjump, sub_self]
  have hW_zero : ∀ i : Fin d, ∀ᵐ ω ∂P, W i 0 ω = 0 := by
    intro i
    filter_upwards [(hNdec i).indistinguishable, (hNdec i).zero_variation, hDspec] with ω hNind hA0 hD
    have hL0 : L 0 ω i = 0 := by
      dsimp [L, largeJumpSum]
      simp [largeJumps]
    have hN0 : N i 0 ω = 0 := by
      have h := hNind 0
      rw [hL0, hA0] at h
      simpa using h.symm
    have hD0 : D 0 ω i = 0 := by
      have h := congrArg (fun v : 𝐄 ↦ v i) hD.1
      simpa using h
    dsimp [W]
    rw [hN0, hD0]
    simp
  have hW_part : ∀ i : Fin d, IsContinuousMartingalePart 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ W i t ω) := by
    intro i
    have hD_lm : IsLocalMartingale 𝓕 P (fun t ω ↦ D t ω i) :=
      ((isLocalMartingale_and_linear_of_isLocalL2Martingale hf (hDl2 i).1 (hDl2 i).1).1).1
    have hD_cad_i : ∀ᵐ ω ∂P, IsCadlag fun t ↦ D t ω i :=
      hDspec.mono fun ω h ↦ h.2.1.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
    have hD_rc_i : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ D t ω i :=
      hD_cad_i.mono fun ω h ↦ h.isRightContinuous
    have hN_rc_i : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N i t ω :=
      (hNdec i).isCadlag_martingale.mono fun ω h ↦ h.isRightContinuous
    have hW_lm : IsLocalMartingale 𝓕 P (fun t ω ↦ W i t ω) := by
      dsimp [W]
      exact Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.sub hf (hNdec i).isLocalMartingale hD_lm hN_rc_i hD_rc_i
    have hW_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ W i t ω := by
      filter_upwards [hW_cad i, hW_jump_zero i] with ω hcad hj
      exact Kallenberg.Internal.LevyProcesses.continuous_of_isCadlag_of_pathJump_eq_zero hcad hj
    refine ⟨(hm i).isSemimartingale, ⟨hW_lm, hW_cont⟩, hW_zero i, ?_⟩
    let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω i - X 0 ω i - W i t ω
    have hind : Indistinguishable P (fun t ω ↦ D t ω i + A t ω i + L t ω i) R := by
      filter_upwards [(hNdec i).indistinguishable] with ω h t
      have h' := h t
      dsimp [R, W]
      linarith
    have hA_pd : IsPurelyDiscontinuousSemimartingale 𝓕 P (fun t ω ↦ A t ω i) :=
      isPurelyDiscontinuousSemimartingale_of_hasLocallyFiniteVariation
        (hNdec i).adapted_variation (hNdec i).isCadlag_variation (hNdec i).hasLocallyFiniteVariation
    have hLad_i : Adapted 𝓕 (fun t ω ↦ L t ω i) :=
      fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hLad t)
    have hL_cad_i : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω i :=
      hLcad.mono fun ω h ↦ h.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
    have hL_pd : IsPurelyDiscontinuousSemimartingale 𝓕 P (fun t ω ↦ L t ω i) :=
      isPurelyDiscontinuousSemimartingale_of_hasLocallyFiniteVariation hLad_i hL_cad_i (hLfv i)
    have hD_pd : IsPurelyDiscontinuousSemimartingale 𝓕 P (fun t ω ↦ D t ω i) := (hDl2 i).2
    have hDAL_pd : IsPurelyDiscontinuousSemimartingale 𝓕 P (fun t ω ↦ D t ω i + A t ω i + L t ω i) := by
      have h1 := isPurelyDiscontinuousSemimartingale_linear hf hD_pd hA_pd 1 1
      have h2 := isPurelyDiscontinuousSemimartingale_linear hf h1 hL_pd 1 1
      convert h2 using 1
      funext t ω
      ring
    exact IsPurelyDiscontinuousSemimartingale.congr hf hDAL_pd hind
  have hMW : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ s, M s ω i = W i s ω := by
    intro i
    exact ((exists_isContinuousMartingalePart_and_unique hf (hm i).isSemimartingale).2.1)
      (fun t ω ↦ M t ω i) (fun t ω ↦ W i t ω) (hm i) (hW_part i)
  have hlim_eq : (fun ω ↦ D t ω + (fun s ω ↦ ∫ p in largeJumps 𝐄 s, p.2.val ∂ξ ω) t ω) =ᵐ[P]
      fun ω ↦ X t ω - X 0 ω - M t ω - A t ω := by
    filter_upwards [hξeq, ae_all_iff.2 hMW, ae_all_iff.2 (fun i ↦ (hNdec i).indistinguishable)]
      with ω hξ hMWω hNindω
    have hLξ : (∫ p in largeJumps 𝐄 t, p.2.val ∂ξ ω) = L t ω := by
      dsimp [L, largeJumpSum]
      rw [hξ]
    ext i
    have hM := hMWω i t
    have hN := hNindω i t
    simp only [PiLp.sub_apply, PiLp.add_apply]
    dsimp [W] at hM
    rw [hLξ, hM]
    linarith
  have hseq : ∀ᶠ (r : ℝ) in 𝓝[>] 0, (fun ω ↦ compensatedJumpSum (ξ ω) (ν ω) (jumpsAbove 𝐄 r) t) =ᵐ[P]
      (fun ω ↦ compensatedJumpSum (jumpMeasure X ω) (ν ω) (jumpsAbove 𝐄 r) t) :=
    Eventually.of_forall fun r ↦ hξeq.mono fun ω h ↦ by simp only [h]
  exact TendstoInMeasure.congr' hseq hlim_eq (hDlim t)

/-- [kallenberg2021], before Theorem 16.20: a semi-martingale with the local characteristics
`(ν, C, A)` admits a continuous martingale part `M` such that the compensated sums of its jumps with
norm larger than `r` converge in probability, as `r → 0`, to `X - X_0 - M - A`. -/
theorem IsLocalCharacteristics_exists_tendstoInMeasure_compensatedJumpSum (hf : 𝓕.IsCompleteFor P)
    (hx : IsLocalCharacteristics 𝓕 P X ν C A) :
    ∃ M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      (∀ i, IsContinuousMartingalePart 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ M t ω i)) ∧
        ∀ t, TendstoInMeasure P
          (fun (r : ℝ) ω ↦ compensatedJumpSum (jumpMeasure X ω) (ν ω) (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t)
          (𝓝[>] 0) fun ω ↦ X t ω - X 0 ω - M t ω - A t ω := by
  obtain ⟨M, hM, -⟩ := hx.exists_isContinuousMartingalePart
  exact ⟨M, hM, Representation.forPart hf hx hM⟩

end Kallenberg.Internal.Semimartingales
