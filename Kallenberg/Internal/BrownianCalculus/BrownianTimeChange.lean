/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.BrownianLinear
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.InfiniteClockTimeChange
public import Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
public import Kallenberg.Internal.BrownianCalculus.StandardExtensionProperties

/-! # Auxiliary results: the time-change reduction on a standard extension

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.TimeChange`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

section Restart

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- The part of a process after an optional time: `X - X^τ`, written as a linear combination. -/
private noncomputable def afterProcess (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  1 * X t ω + (-1) * stoppedProcess X τ t ω

/-- The part of a continuous local martingale after an optional time is a continuous local
martingale. -/
private lemma isContinuousLocalMartingale_afterProcess (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousLocalMartingale 𝓕 P X) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsContinuousLocalMartingale 𝓕 P (afterProcess X τ) :=
  IsContinuousLocalMartingale.add h𝓕 (IsContinuousLocalMartingale.const_mul hX 1)
    (IsContinuousLocalMartingale.const_mul (isContinuousLocalMartingale_stoppedProcess h𝓕 hX hτ) (-1))

/-- `[X - X^τ, N] = [X, N] - [X, N]^τ`. -/
private lemma isCovariation_afterProcess_left (h𝓕 : 𝓕.IsCompleteFor P) {X N V : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousLocalMartingale 𝓕 P X) (hN : IsContinuousLocalMartingale 𝓕 P N) (hV : IsCovariation 𝓕 P X N V)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsCovariation 𝓕 P (afterProcess X τ) N (afterProcess V τ) :=
  isCovariation_linear h𝓕 hX (isContinuousLocalMartingale_stoppedProcess h𝓕 hX hτ) hN hV
    (isCovariation_stoppedProcess h𝓕 hX hN hV hτ).1 1 (-1)

/-- `[X - X^τ, Y - Y^τ] = [X, Y] - [X, Y]^τ`. -/
private lemma isCovariation_afterProcess (h𝓕 : 𝓕.IsCompleteFor P) {X Y V : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousLocalMartingale 𝓕 P X) (hY : IsContinuousLocalMartingale 𝓕 P Y) (hV : IsCovariation 𝓕 P X Y V)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsCovariation 𝓕 P (afterProcess X τ) (afterProcess Y τ) (afterProcess V τ) := by
  have hXτ := isContinuousLocalMartingale_stoppedProcess h𝓕 hX hτ
  have hYτ := isContinuousLocalMartingale_stoppedProcess h𝓕 hY hτ
  have h1 := isCovariation_comm.1 (isCovariation_stoppedProcess h𝓕 hY hX (isCovariation_comm.1 hV) hτ).1
  have h2 := isCovariation_linear h𝓕 hX hXτ hYτ h1 (isCovariation_stoppedProcess h𝓕 hX hY hV hτ).2 1 (-1)
  have h3 := isCovariation_linear_right h𝓕 (isContinuousLocalMartingale_afterProcess h𝓕 hX hτ) hY hYτ
    (isCovariation_afterProcess_left h𝓕 hX hY hV hτ) h2 1 (-1)
  refine IsCovariation.congr h𝓕 h3 (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) (.of_forall fun ω t ↦ ?_)
  simp only [afterProcess]
  ring

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The part of a process after `τ` vanishes up to `τ`. -/
private lemma afterProcess_of_le {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω} (h : (t : WithTop ℝ≥0) ≤ τ ω) :
    afterProcess X τ t ω = 0 := by
  rw [afterProcess, stoppedProcess_eq_of_le h]
  ring

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For the clock `t`, the part after the time `T` is `t - min (t, T)`. -/
private lemma min_add_afterProcess_time {T : Ω → ℝ≥0∞} (t : ℝ≥0) (ω : Ω) :
    (min (t : ℝ≥0∞) (T ω)).toReal + afterProcess (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) (T : Ω → WithTop ℝ≥0) t ω = t := by
  rcases le_total (t : ℝ≥0∞) (T ω) with h | h
  · rw [afterProcess_of_le h, min_eq_left h, add_zero, ENNReal.coe_toReal]
  · obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ≥0∞) = T ω :=
      ⟨(T ω).toNNReal, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top h)⟩
    have h1 : stoppedProcess (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) (T : Ω → WithTop ℝ≥0) t ω = a := by
      rw [stoppedProcess_eq_of_ge h]
      have h2 : (T ω : WithTop ℝ≥0) = (a : WithTop ℝ≥0) := ha.symm
      rw [h2, WithTop.untopA_coe_nnreal]
    have h3 : afterProcess (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) (T : Ω → WithTop ℝ≥0) t ω = 1 * (t : ℝ) + (-1) * a :=
      congrArg (fun x : ℝ ↦ 1 * (t : ℝ) + (-1) * x) h1
    rw [h3, min_eq_right h, ← ha, ENNReal.coe_toReal]
    ring

end Restart

/-- [kallenberg2021], Theorem 19.4 (Doeblin, Dambis, Dubins, Schwarz): let `M` be an isotropic
continuous local martingale in `ℝ^d`, `d ≥ 1`, with `M 0 = 0` and rate `C = [M^1]`, and let
`τ_s = inf {t ≥ 0 ; C_t > s}` and `𝓖 s = 𝓕_{τ_s}`. The times `τ_s` are optional. On a standard
extension `(Ω', 𝓖')` of `(Ω, 𝓖)`, there is a `𝓖'`-Brownian motion `B` in `ℝ^d` with, almost surely,
`B_s = M_{τ_s}` for all `s < C_∞` and `M_t = B_{C_t}` for all `t`. The filtration `𝓖'` is
right-continuous and complete. -/
theorem exists_brownian_timeChange {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} [NeZero d]
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → ℝ} (hM : IsIsotropicWithRate 𝓕 P M C)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) :
    ∃ (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω')
      (𝓖' : Filtration ℝ≥0 m') (π : Ω' → Ω) (B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧
        IsStandardExtensionBy (inverseRateFiltration 𝓕 C hτ) P 𝓖' P' π ∧ IsFiltrationBrownianVec 𝓖' P' B ∧
          ∀ᵐ ω ∂P', (∀ s t : ℝ≥0, (s : ℝ≥0∞) < terminalValue C (π ω) → inverseRate C s (π ω) = t → B s ω = M t (π ω)) ∧
            ∀ t, M t (π ω) = B (C t (π ω)).toNNReal ω := by
  obtain ⟨hCad, hCc, hCm, hC0⟩ := IsIsotropicWithRate.rate_regular h𝓕 hM
  have hτ := (isStoppingTime_inverseRate h𝓕 hCad hCc hCm hC0).1
  obtain ⟨W, hW, hW0, hWM⟩ := isIsotropicWithRate_timeChange h𝓕 hM hM0 hτ
  have : (inverseRateFiltration 𝓕 C hτ).IsRightContinuous := isRightContinuous_inverseRateFiltration hτ
  have h𝓖 : (inverseRateFiltration 𝓕 C hτ).IsCompleteFor P := isCompleteFor_inverseRateFiltration h𝓕 hτ
  obtain ⟨Ω', m', P', 𝓖', π, X, hP', hext, hX, hind⟩ := exists_isStandardExtensionBy_brownian (P := P) (𝓕 := inverseRateFiltration 𝓕 C hτ) d
  have : 𝓖'.IsRightContinuous := hext.isRightContinuous
  have h𝓖' : 𝓖'.IsCompleteFor P' := hext.isCompleteFor
  have hae := hext.measurePreserving.quasiMeasurePreserving
  -- the terminal value of the clock is an optional time of the extension
  let ζ : Ω' → WithTop ℝ≥0 := fun ω ↦ terminalValue C (π ω)
  have hζ : IsStoppingTime 𝓖' ζ := fun s ↦ hext.isStandardExtension.le s _
    ⟨_, measurableSet_terminalValue_le_inverseRateFiltration h𝓕 hCad hCc hCm hC0 hτ s, rfl⟩
  -- the two parts of the Brownian motion, and their covariations
  have hWi := (isContinuousLocalMartingale_euclidean_iff h𝓖).1 hW.isContinuousLocalMartingale
  let U : Fin d → ℝ≥0 → Ω' → ℝ := fun i t ω ↦ W t (π ω) i
  let Y : Fin d → ℝ≥0 → Ω' → ℝ := fun i t ω ↦ X t ω i
  let R : ℝ≥0 → Ω → ℝ := fun s ω ↦ (min (s : ℝ≥0∞) (terminalValue C ω)).toReal
  have hU (i) : IsContinuousLocalMartingale 𝓖' P' (U i) :=
    (isContinuousLocalMartingale_comp_of_isStandardExtensionBy (V := R) (C := R) (J := R) h𝓖 hext (hWi i) (hWi i)).1
  have hUU (i j) : IsCovariation 𝓖' P' (U i) (U j) fun t ω ↦ if i = j then R t (π ω) else 0 := by
    by_cases hij : i = j
    · subst hij
      simpa only [ite_true] using (isContinuousLocalMartingale_comp_of_isStandardExtensionBy (V := R) (J := R)
        h𝓖 hext (hWi i) (hWi i)).2.1 (hW.isCovariation_self i)
    · simpa only [hij, ite_false] using (isContinuousLocalMartingale_comp_of_isStandardExtensionBy (V := R) (J := R)
        h𝓖 hext (hWi i) (hWi j)).2.1 (hW.isCovariation_of_ne i j hij)
  have hXiso := (isIsotropicWithRate_brownian h𝓖').1 d X hX
  have hY : ∀ i, IsContinuousLocalMartingale 𝓖' P' (Y i) :=
    (isContinuousLocalMartingale_euclidean_iff h𝓖').1 hXiso.isContinuousLocalMartingale
  have hZ (i) : IsContinuousLocalMartingale 𝓖' P' (afterProcess (Y i) ζ) :=
    isContinuousLocalMartingale_afterProcess h𝓖' (hY i) hζ
  have hYU (i j) : IsCovariation 𝓖' P' (afterProcess (Y i) ζ) (U j) fun _ _ ↦ 0 := by
    have hp : Measurable fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) ↦ y t i :=
      measurable_pi_iff.2 fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (measurable_pi_apply t)
    have h1 := isCovariation_zero_of_indep h𝓖 hext (hWi j) (isFiltrationBrownianReal_coord hX i)
      (hind.comp hp measurable_id)
    refine IsCovariation.congr h𝓖' (isCovariation_afterProcess_left h𝓖' (hY i) (hU j) (isCovariation_comm.1 h1) hζ)
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) (.of_forall fun ω t ↦ ?_)
    simp [afterProcess, stoppedProcess]
  have hZZ (i j) : IsCovariation 𝓖' P' (afterProcess (Y i) ζ) (afterProcess (Y j) ζ)
      fun t ω ↦ if i = j then afterProcess (fun (s : ℝ≥0) (_ : Ω') ↦ (s : ℝ)) ζ t ω else 0 := by
    by_cases hij : i = j
    · subst hij
      simpa only [ite_true] using isCovariation_afterProcess h𝓖' (hY i) (hY i) (hXiso.isCovariation_self i) hζ
    · refine IsCovariation.congr h𝓖' (isCovariation_afterProcess h𝓖' (hY i) (hY j) (hXiso.isCovariation_of_ne i j hij) hζ)
        (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) (.of_forall fun ω t ↦ ?_)
      simp [afterProcess, stoppedProcess, hij]
  -- the Brownian motion
  let B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) := fun t ω ↦ WithLp.toLp 2 fun i ↦ 1 * U i t ω + 1 * afterProcess (Y i) ζ t ω
  have hBi (i) : IsContinuousLocalMartingale 𝓖' P' fun t ω ↦ B t ω i :=
    IsContinuousLocalMartingale.add h𝓖' (IsContinuousLocalMartingale.const_mul (hU i) 1)
      (IsContinuousLocalMartingale.const_mul (hZ i) 1)
  have hBclm : IsContinuousLocalMartingale 𝓖' P' B := (isContinuousLocalMartingale_euclidean_iff h𝓖').2 hBi
  have hBB (i j) : IsCovariation 𝓖' P' (fun t ω ↦ B t ω i) (fun t ω ↦ B t ω j) fun t _ ↦ if i = j then (t : ℝ) else 0 := by
    have h1 := isCovariation_linear h𝓖' (hU i) (hZ i) (hU j) (hUU i j) (hYU i j) 1 1
    have h2 := isCovariation_linear h𝓖' (hU i) (hZ i) (hZ j) (isCovariation_comm.1 (hYU j i)) (hZZ i j) 1 1
    refine IsCovariation.congr h𝓖' (isCovariation_linear_right h𝓖' (hBi i) (hU j) (hZ j) h1 h2 1 1)
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) (.of_forall fun ω t ↦ ?_)
    by_cases hij : i = j
    · have h3 := min_add_afterProcess_time (T := fun ω ↦ terminalValue C (π ω)) t ω
      simp only [hij, ite_true, one_mul, add_zero, zero_add]
      exact h3
    · simp [hij]
  -- up to the terminal value of the clock, the Brownian motion is the time-changed process
  have hBW (s : ℝ≥0) (ω : Ω') (h : (s : ℝ≥0∞) ≤ terminalValue C (π ω)) : B s ω = W s (π ω) := by
    refine PiLp.ext fun i ↦ ?_
    change 1 * U i s ω + 1 * afterProcess (Y i) ζ s ω = W s (π ω) i
    rw [afterProcess_of_le (τ := ζ) h]
    simp [U]
  refine ⟨hτ, Ω', m', P', 𝓖', π, B, hP', hext,
    (isFiltrationBrownianVec_iff_isCovariation h𝓖' hBclm.continuous ?_).2 ⟨hBclm.toIsLocalMartingale, hBB⟩, ?_⟩
  · filter_upwards [hae.ae hW0] with ω h
    rw [hBW 0 ω (by simp), h]
  · filter_upwards [hae.ae hWM] with ω h
    refine ⟨fun s t hs hst ↦ (hBW s ω hs.le).trans (h.1 s t hst), fun t ↦ ?_⟩
    rw [hBW _ ω (le_iSup (fun t ↦ ENNReal.ofReal (C t (π ω))) t)]
    exact h.2.2 t

end Kallenberg.Internal.BrownianCalculus
