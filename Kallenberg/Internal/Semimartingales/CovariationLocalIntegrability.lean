/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.CovariationJumps
public import Kallenberg.Internal.Semimartingales.LocalMeanSquareMartingales
public import Mathlib.Analysis.MeanInequalitiesPow
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths

/-! # Local integrability of the square root of V²·[M]

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.OptionalCovariation`. The
square root of `V² · [M]` is bounded by a multiple of `[M]^{1/2}` on the support of a localizing
sequence for `V`, and `[M]` is controlled by its values before a level and the squared jumps of `M`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

section Paths

/-- For a path `m` with a left limit at `t > 0`, a path `l` agreeing with `m - c` on `Iio t` has
left limit `leftLim m t - c` at `t`, and converges to it from the left. -/
private lemma leftLim_sub_eq_of_eq_on_Iio {m l : ℝ≥0 → ℝ} {c : ℝ} {t : ℝ≥0}
    (ht : 0 < t) (hcad : IsCadlag m) (hl : ∀ s : ℝ≥0, s < t → l s = m s - c) :
    Function.leftLim l t = Function.leftLim m t - c ∧
      Tendsto l (𝓝[<] t) (𝓝 (Function.leftLim l t)) := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hlim_m : Tendsto m (𝓝[<] t) (𝓝 (Function.leftLim m t)) := hcad.tendsto_nhdsLT_leftLim t
  have hlim_sub : Tendsto (fun s ↦ m s - c) (𝓝[<] t) (𝓝 (Function.leftLim m t - c)) :=
    hlim_m.sub tendsto_const_nhds
  have heq : l =ᶠ[𝓝[<] t] fun s ↦ m s - c :=
    eventually_nhdsWithin_iff.2 (Eventually.of_forall fun s hs ↦ hl s hs)
  have hlim_l : Tendsto l (𝓝[<] t) (𝓝 (Function.leftLim m t - c)) :=
    Tendsto.congr' heq.symm hlim_sub
  have hleft : Function.leftLim l t = Function.leftLim m t - c := leftLim_eq_of_tendsto hlim_l
  exact ⟨hleft, by simpa [hleft] using hlim_l⟩

/-- The jump of a path `m` is controlled by two times the supremum of the norms of a path `l` which
agrees with `m - m 0` up to `t` and at `t`. -/
private lemma enorm_pathJump_le_two_iSup_of_eq_on_Iic {m l : ℝ≥0 → ℝ} {c : ℝ} {t : ℝ≥0}
    (ht : 0 < t) (hcad : IsCadlag m) (hl : ∀ s : ℝ≥0, s < t → l s = m s - c)
    (hlt : l t = m t - c) :
    ‖pathJump m t‖ₑ ≤ 2 * ⨆ s : ℝ≥0, ‖l s‖ₑ := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hleft := leftLim_sub_eq_of_eq_on_Iio ht hcad hl
  have hj : pathJump m t = pathJump l t := by
    rw [pathJump, pathJump, hleft.1, hlt]
    ring
  have h1 : ‖l t‖ₑ ≤ ⨆ s : ℝ≥0, ‖l s‖ₑ := le_iSup (fun s ↦ ‖l s‖ₑ) t
  have h2 : ‖Function.leftLim l t‖ₑ ≤ ⨆ s : ℝ≥0, ‖l s‖ₑ := by
    have hlimE : Tendsto (fun s ↦ ‖l s‖ₑ) (𝓝[<] t) (𝓝 ‖Function.leftLim l t‖ₑ) := hleft.2.enorm
    exact le_of_tendsto hlimE (Eventually.of_forall fun s ↦ le_iSup (fun s ↦ ‖l s‖ₑ) s)
  have htri : ‖l t - Function.leftLim l t‖ₑ ≤ ‖l t‖ₑ + ‖Function.leftLim l t‖ₑ := by
    simpa [sub_eq_add_neg] using enorm_add_le (l t) (-(Function.leftLim l t))
  calc
    ‖pathJump m t‖ₑ = ‖pathJump l t‖ₑ := by rw [hj]
    _ = ‖l t - Function.leftLim l t‖ₑ := rfl
    _ ≤ ‖l t‖ₑ + ‖Function.leftLim l t‖ₑ := htri
    _ ≤ (⨆ s : ℝ≥0, ‖l s‖ₑ) + (⨆ s : ℝ≥0, ‖l s‖ₑ) := add_le_add h1 h2
    _ = 2 * ⨆ s : ℝ≥0, ‖l s‖ₑ := by rw [two_mul]

/-- If a nonnegative monotone right-continuous path `q` is at most `n` at time `0` and before a time
`T`, and is right-continuous with left limits, then `q t ≤ n + (Δm t)²` for every `t ≤ T`. -/
private lemma path_value_le_of_le_debut {m q : ℝ≥0 → ℝ} {n : ℕ} {T : WithTop ℝ≥0}
    (hqmono : Monotone q) (hq0 : q 0 = 0) (hqcad : IsCadlag q)
    (hjump : ∀ t, pathJump q t = (pathJump m t) ^ 2)
    (hbefore : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < T → ‖q s‖ ≤ (n : ℝ))
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ T) :
    q t ≤ (n : ℝ) + (pathJump m t) ^ 2 := by
  by_cases ht0 : t = 0
  · subst t
    rw [hq0]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsq : 0 ≤ (pathJump m 0) ^ 2 := sq_nonneg _
    linarith
  · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
    have hqnonneg : ∀ s : ℝ≥0, 0 ≤ q s := fun s ↦ by
      rw [← hq0]
      exact hqmono zero_le
    by_cases hlt : (t : WithTop ℝ≥0) < T
    · have hle : ‖q t‖ ≤ (n : ℝ) := hbefore t hlt
      rw [Real.norm_eq_abs, abs_of_nonneg (hqnonneg t)] at hle
      have hsq : 0 ≤ (pathJump m t) ^ 2 := sq_nonneg _
      linarith
    · have hteq : (t : WithTop ℝ≥0) = T := le_antisymm ht (le_of_not_gt hlt)
      have hbefore' : ∀ s : ℝ≥0, s < t → q s ≤ (n : ℝ) := by
        intro s hs
        have hsT : (s : WithTop ℝ≥0) < T := by
          rw [← hteq]
          exact WithTop.coe_lt_coe.2 hs
        have hle := hbefore s hsT
        rw [Real.norm_eq_abs, abs_of_nonneg (hqnonneg s)] at hle
        exact hle
      have hleft : Function.leftLim q t ≤ (n : ℝ) := by
        have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
        have hlim := hqcad.tendsto_nhdsLT_leftLim t
        refine le_of_tendsto hlim (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun s hs ↦ ?_))
        exact hbefore' s hs
      have hqeq : q t = Function.leftLim q t + pathJump q t := by
        rw [pathJump]
        ring
      rw [hqeq, hjump t]
      have hsq : 0 ≤ (pathJump m t) ^ 2 := sq_nonneg _
      linarith

end Paths

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], relation to the class of integrands after Theorem 20.12: for a local
martingale `M`, a locally bounded predictable process `V` and a version `Q` of `[M]`, the process
`(V² · Q)^{1/2}` is locally integrable. -/
theorem exists_isLocalizingSequence_lintegral_rpow_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {M V Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hQ : IsOptionalCovariation 𝓕 P M M Q) (hV : IsLocallyBoundedPredictable 𝓕 P V) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ n,
      ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ) ∂P < ∞ := by
  have hMsemi : IsSemimartingale 𝓕 P M := (isSemimartingale_of_isOptionalCovariation hQ).1
  obtain ⟨hQad, hQcad, hQzero, -⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hMsemi).2.2 Q hQ
  have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := ae_isCadlag_of_isSemimartingale hMsemi
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω := ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
  have hQjump : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ Q s ω) t =
      pathJump (fun s ↦ M s ω) t * pathJump (fun s ↦ M s ω) t := ae_pathJump_optionalCovariation h𝓕 hQ
  obtain ⟨σ, hσloc, -, -, hσsup⟩ := exists_isLocalizingSequence_integrable_iSup h𝓕 hM hMcad
  obtain ⟨hTloc, hTbound⟩ := isLocalizingSequence_firstExit h𝓕 hQad hQcad
  let T : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ debut {p : ℝ≥0 × Ω | (n : ℝ) < ‖Q p.1 p.2‖} ω
  have hTloc' : IsLocalizingSequence 𝓕 T P := hTloc
  obtain ⟨κ, hκloc, hκbound⟩ := hV.exists_localizing
  choose C hC using hκbound
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ (σ n ⊓ T n) ⊓ κ n
  refine ⟨τ, (hσloc.min hTloc').min hκloc, fun n ↦ ?_⟩
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess M (σ n) t ω - M 0 ω
  let G : Ω → ℝ≥0∞ := fun ω ↦ totalSup L ω
  let B : Ω → ℝ≥0∞ := fun ω ↦
    ‖C n‖ₑ * (ENNReal.ofReal (Real.sqrt (n : ℝ)) + 2 * G ω)
  have hpoint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω →
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ) ≤ B ω := by
    filter_upwards [hMcad, hQcad, hQmono, hQzero, hQjump, hTbound n, hC n] with
      ω hMcadω hQcadω hQmonoω hQzeroω hQjumpω hTω hCω
    intro t ht
    have htσ : (t : WithTop ℝ≥0) ≤ σ n ω := ht.trans ((inf_le_left.trans inf_le_left) : _)
    have htT : (t : WithTop ℝ≥0) ≤ T n ω := ht.trans ((inf_le_left.trans inf_le_right) : _)
    have htκ : (t : WithTop ℝ≥0) ≤ κ n ω := ht.trans (inf_le_right : _)
    have hVle : ∀ s : ℝ≥0, s ∈ Set.Ioc 0 t → ‖V s ω‖ₑ ^ 2 ≤ ‖C n‖ₑ ^ 2 := by
      intro s hs
      have hVs : |V s ω| ≤ C n := hCω s hs.1 (((WithTop.coe_le_coe.2 hs.2).trans htκ))
      have hVsabs : |V s ω| ≤ |C n| := hVs.trans (le_abs_self _)
      have hVennorm : ‖V s ω‖ₑ ≤ ‖C n‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal hVsabs
      exact pow_le_pow_left₀ (zero_le : (0 : ℝ≥0∞) ≤ ‖V s ω‖ₑ) hVennorm 2
    have hA_le : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ≤
        ‖C n‖ₑ ^ 2 * ENNReal.ofReal (Q t ω) := by
      rw [increasingIntegral]
      calc
        ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂pathMeasure (fun s ↦ Q s ω)
            ≤ ∫⁻ _ in Set.Ioc 0 t, ‖C n‖ₑ ^ 2 ∂pathMeasure (fun s ↦ Q s ω) :=
              setLIntegral_mono' measurableSet_Ioc hVle
        _ = ‖C n‖ₑ ^ 2 * pathMeasure (fun s ↦ Q s ω) (Set.Ioc 0 t) := setLIntegral_const _ _
        _ = ‖C n‖ₑ ^ 2 * ENNReal.ofReal (Q t ω) := by
              rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hQmonoω hQcadω.isRightContinuous).1 0 t,
                hQzeroω, sub_zero]
    have hA_rpow : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ) ≤
        ‖C n‖ₑ * ENNReal.ofReal (Q t ω) ^ (1 / 2 : ℝ) := by
      calc
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ)
            ≤ (‖C n‖ₑ ^ 2 * ENNReal.ofReal (Q t ω)) ^ (1 / 2 : ℝ) :=
              ENNReal.rpow_le_rpow hA_le (by norm_num)
        _ = (‖C n‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal (Q t ω) ^ (1 / 2 : ℝ) :=
              ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ = ‖C n‖ₑ * ENNReal.ofReal (Q t ω) ^ (1 / 2 : ℝ) := by
              congr 1
              rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
              norm_num
    have hQbound : Q t ω ≤ (n : ℝ) + (pathJump (fun s ↦ M s ω) t) ^ 2 := by
      refine path_value_le_of_le_debut hQmonoω hQzeroω hQcadω ?_ ?_ htT
      · intro s
        rw [hQjumpω s, sq]
      · intro s hs
        exact hTω s hs
    have hJbound : ‖pathJump (fun s ↦ M s ω) t‖ₑ ≤ 2 * G ω := by
      by_cases ht0 : t = 0
      · subst t
        rw [Kallenberg.Internal.Compensator.pathJump_zero]
        simp
      · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
        let l : ℝ≥0 → ℝ := fun s ↦ stoppedProcess M (σ n) s ω - M 0 ω
        have hl : ∀ s : ℝ≥0, s < t → l s = M s ω - M 0 ω := by
          intro s hs
          have hsσ : (s : WithTop ℝ≥0) ≤ σ n ω :=
            (WithTop.coe_lt_coe.2 hs).le.trans htσ
          simp [l, stoppedProcess_eq_of_le hsσ]
        have hlt : l t = M t ω - M 0 ω := by
          simp [l, stoppedProcess_eq_of_le htσ]
        have hGω : G ω = ⨆ s : ℝ≥0, ‖l s‖ₑ := rfl
        rw [hGω]
        exact enorm_pathJump_le_two_iSup_of_eq_on_Iic htpos hMcadω hl hlt
    have hsq_nonneg : 0 ≤ (pathJump (fun s ↦ M s ω) t) ^ 2 := sq_nonneg _
    have hsqrtQ_le : ENNReal.ofReal (Q t ω) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt (n : ℝ)) + 2 * G ω := by
      calc
        ENNReal.ofReal (Q t ω) ^ (1 / 2 : ℝ)
            ≤ ENNReal.ofReal ((n : ℝ) + (pathJump (fun s ↦ M s ω) t) ^ 2) ^ (1 / 2 : ℝ) := by
              refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hQbound) (by norm_num)
        _ = (ENNReal.ofReal (n : ℝ) + ENNReal.ofReal ((pathJump (fun s ↦ M s ω) t) ^ 2)) ^ (1 / 2 : ℝ) := by
              rw [ENNReal.ofReal_add (Nat.cast_nonneg n) hsq_nonneg]
        _ ≤ ENNReal.ofReal (n : ℝ) ^ (1 / 2 : ℝ) +
              ENNReal.ofReal ((pathJump (fun s ↦ M s ω) t) ^ 2) ^ (1 / 2 : ℝ) :=
              ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
        _ = ENNReal.ofReal (Real.sqrt (n : ℝ)) + ‖pathJump (fun s ↦ M s ω) t‖ₑ := by
              congr 1
              · rw [ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) (by norm_num),
                  ← Real.sqrt_eq_rpow]
              · rw [ENNReal.ofReal_rpow_of_nonneg hsq_nonneg (by norm_num),
                  ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, Real.enorm_eq_ofReal_abs]
        _ ≤ ENNReal.ofReal (Real.sqrt (n : ℝ)) + 2 * G ω := by
              gcongr
    calc
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ)
          ≤ ‖C n‖ₑ * ENNReal.ofReal (Q t ω) ^ (1 / 2 : ℝ) := hA_rpow
      _ ≤ ‖C n‖ₑ * (ENNReal.ofReal (Real.sqrt (n : ℝ)) + 2 * G ω) := by
            gcongr
  have hBfin : ∫⁻ ω, B ω ∂P < ∞ := by
    dsimp only [B]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    refine ENNReal.mul_lt_top (lt_top_iff_ne_top.2 enorm_ne_top) ?_
    have hconst : ∫⁻ _ : Ω, ENNReal.ofReal (Real.sqrt (n : ℝ)) ∂P =
        ENNReal.ofReal (Real.sqrt (n : ℝ)) := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [lintegral_add_left' (f := fun _ : Ω ↦ ENNReal.ofReal (Real.sqrt (n : ℝ)))
      aemeasurable_const (g := fun ω ↦ 2 * G ω)]
    rw [hconst, lintegral_const_mul' (2 : ℝ≥0∞) G (by norm_num)]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ?_⟩
    exact ENNReal.mul_lt_top (by norm_num) (hσsup n)
  refine lt_of_le_of_lt ?_ hBfin
  refine lintegral_mono_ae ?_
  filter_upwards [hpoint] with ω hω
  exact iSup_le fun t ↦ iSup_le fun ht ↦ hω t ht

end Main

end Kallenberg.Internal.Semimartingales
