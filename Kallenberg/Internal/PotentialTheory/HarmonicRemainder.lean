/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.CommonClock
public import Kallenberg.Internal.PotentialTheory.TerminalMartingale
public import Kallenberg.Internal.PotentialTheory.HarmonicPaths
public import Kallenberg.Internal.PotentialTheory.LiveDifference
public import Kallenberg.Internal.PotentialTheory.LiveSampling
import Kallenberg.Internal.PotentialTheory.PotentialZeroExtension
import Kallenberg.Internal.PotentialTheory.PotentialLaplacian
import Kallenberg.Internal.PotentialTheory.PotentialKilledTransition
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.ExcessiveLowerSemicontinuity
import Kallenberg.PotentialTheory.SuperharmonicFunctions
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Auxiliary results: Local boundedness and harmonic remainder

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.HarmonicMinorants`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Theorem 34.31, (i) ⇔ (ii): let `f ≥ 0` be locally bounded on an open set `D`.
Then `f` is excessive on `D` iff `f = U_A + h` on `D` for a continuous additive functional `A` of
Brownian motion killed at the exit from `D` and a harmonic function `h ≥ 0`. -/
theorem isExcessiveOn_iff_exists_additivePotential_add_harmonic (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hb : ∀ x ∈ D, ∃ C : ℝ≥0, ∀ᶠ y in 𝓝 x, f y ≤ C) :
    IsExcessiveOn Q f D ↔ ∃ (A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ)
      (h : EuclideanSpace ℝ (Fin d) → ℝ),
      IsKilledAdditiveFunctional Q D A ∧ InnerProductSpace.HarmonicOnNhd h D ∧ (∀ x ∈ D, 0 ≤ h x) ∧
        ∀ x ∈ D, f x = additivePotential Q A 0 x + ENNReal.ofReal (h x) := by
  have hfin : ∀ x ∈ D, f x ≠ ∞ := by
    intro x hx
    obtain ⟨C, hC⟩ := hb x hx
    have hfx : f x ≤ (C : ℝ≥0∞) := hC.self_of_nhds
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hfx
  constructor
  · intro hf
    obtain ⟨A, hA, hMf⟩ :=
      exists_isKilledAdditiveFunctional_isContinuousLocalMartingaleBefore hQ hD hf hfin
    let U : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := additivePotential Q A 0
    have hleUf : ∀ x ∈ D, U x ≤ f x := by
      intro x hx
      have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
      have hle : U x ≤ ENNReal.ofReal (f x).toReal := by
        refine LiveSampling.bound hQ hD hA hx (hMf.1 x hx) (c := (f x).toReal) ?_ ?_
        · filter_upwards [hT.ae_eval_zero x, hA.ae_zero ⟨x, hx⟩] with ω hω0 hA0
          simp only [valueInDomain, hω0, Set.indicator_of_mem hx, hA0, add_zero]
        · filter_upwards with ω t ht
          exact le_add_of_nonneg_left ENNReal.toReal_nonneg
      rwa [ENNReal.ofReal_toReal (hfin x hx)] at hle
    have hUfin : ∀ x ∈ D, U x ≠ ∞ := fun x hx =>
      ne_top_of_le_ne_top (hfin x hx) (hleUf x hx)
    have hTM := TerminalMartingale.potential hQ hD hA hUfin
    have hUex : IsExcessiveOn Q U D := hTM.1
    have hMU : ∀ x ∈ D, IsContinuousLocalMartingaleBefore
        (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) (Q x) (domainExitTime D)
        (fun t ω ↦ valueInDomain D U t ω + A t ω) := fun x hx => (hTM.2 x hx).1
    let h : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y => (D.indicator f y).toReal - (D.indicator U y).toReal
    have hh_meas : Measurable h := by
      have hf_ind : Measurable (D.indicator f) :=
        measurable_indicator_of_measurable_domRestrict hD.measurableSet hf.measurable
      have hU_ind : Measurable (D.indicator U) :=
        measurable_indicator_of_measurable_domRestrict hD.measurableSet hUex.measurable
      exact (ENNReal.measurable_toReal.comp hf_ind).sub
        (ENNReal.measurable_toReal.comp hU_ind)
    have hh_val : ∀ y ∈ D, h y = (f y).toReal - (U y).toReal := by
      intro y hy
      simp only [h, Set.indicator_of_mem hy]
    have hh_nonneg : ∀ y ∈ D, 0 ≤ h y := by
      intro y hy
      rw [hh_val y hy, sub_nonneg]
      exact (ENNReal.toReal_le_toReal (hUfin y hy) (hfin y hy)).2 (hleUf y hy)
    have hh_sum : ∀ y ∈ D, f y = U y + ENNReal.ofReal (h y) := by
      intro y hy
      rw [hh_val y hy]
      rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hfin y hy), ENNReal.ofReal_toReal (hUfin y hy)]
      exact (add_tsub_cancel_of_le (hleUf y hy)).symm
    have hh_bound : ∀ x ∈ D, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, |h y| ≤ C := by
      intro x hx
      obtain ⟨C₀, hC₀⟩ := hb x hx
      refine ⟨(C₀ : ℝ), ?_⟩
      filter_upwards [hC₀, hD.mem_nhds hx] with y hyC hyD
      rw [abs_of_nonneg (hh_nonneg y hyD), hh_val y hyD]
      calc
        (f y).toReal - (U y).toReal ≤ (f y).toReal := sub_le_self _ ENNReal.toReal_nonneg
        _ ≤ (C₀ : ℝ) := by
          have h1 : (f y).toReal ≤ ((C₀ : ℝ≥0∞)).toReal :=
            (ENNReal.toReal_le_toReal (hfin y hyD) ENNReal.coe_ne_top).2 hyC
          simpa using h1
    have hp : ∀ x ∈ D, IsContinuousLocalMartingaleBefore
        (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) (Q x) (domainExitTime D)
        (fun t ω => h (ω.1 t)) := by
      intro x hx
      let 𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous
      let instHarmonicRemainderProb : IsProbabilityMeasure (Q x) :=
        (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
      let instHarmonicRemainderRightCont : 𝓕.IsRightContinuous := by
        unfold 𝓕 Filtration.pathRightCont
        infer_instance
      obtain ⟨Z, σ, hann, hZ, hEq⟩ := LiveDifference.sub (hMf.1 x hx) (hMU x hx)
      refine ⟨Z, σ, hann, hZ, ?_⟩
      have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
      filter_upwards [hEq, hT.ae_eval_zero x] with ω hEqω hω0 t ht
      have hmem : ω.1 t ∈ D := (lt_domainExitTime_iff hD (hω0 ▸ hx) t).1 ht t le_rfl
      have hval : (valueInDomain D f t ω + A t ω) - (valueInDomain D U t ω + A t ω) =
          h (ω.1 t) := by
        simp only [valueInDomain, Set.indicator_of_mem hmem, h]
        ring
      rw [← hval]
      exact hEqω t ht
    have hh_harm : InnerProductSpace.HarmonicOnNhd h D :=
      HarmonicPaths.recover hQ hD hh_meas hh_bound hp
    exact ⟨A, h, hA, hh_harm, hh_nonneg, fun x hx => hh_sum x hx⟩
  · rintro ⟨A, h, hA, hh, h0, hf_eq⟩
    let U : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := additivePotential Q A 0
    have hUfin : ∀ x ∈ D, U x ≠ ∞ := by
      intro x hx htop
      apply hfin x hx
      have hfx := hf_eq x hx
      change f x = U x + ENNReal.ofReal (h x) at hfx
      rw [hfx, htop, top_add]
    have hTM := TerminalMartingale.potential hQ hD hA hUfin
    have hUex : IsExcessiveOn Q U D := hTM.1
    have hΔ : ∀ x ∈ D, Laplacian.laplacian h x ≤ 0 := by
      intro x hx
      rw [laplacian_eq_zero_of_harmonicOnNhd hh x hx]
    have hHex : IsExcessiveOn Q (fun y => ENNReal.ofReal (h y)) D :=
      (isSuperharmonicOn_iff_laplacian_nonpos_and_isExcessiveOn hQ hD hh.contDiffOn h0).2 hΔ
    let H : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y => ENNReal.ofReal (h y)
    let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y => D.indicator U y + D.indicator H y
    have hU_ind_meas : Measurable (D.indicator U) :=
      measurable_indicator_of_measurable_domRestrict hD.measurableSet hUex.measurable
    have hH_ind_meas : Measurable (D.indicator H) :=
      measurable_indicator_of_measurable_domRestrict hD.measurableSet hHex.measurable
    have hg_meas : Measurable g := hU_ind_meas.add hH_ind_meas
    have hsplit : ∀ (t : ℝ≥0) {x : EuclideanSpace ℝ (Fin d)}, x ∈ D →
        killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t g x =
          killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t U x +
          killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t H x := by
      intro t x hx
      have hU_t_meas : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
          D.indicator U (ω.1 t) :=
        hU_ind_meas.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t)
      have hlin : killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t g x =
          killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t (D.indicator U) x +
          killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t (D.indicator H) x := by
        unfold killedTransitionENNReal
        simp only [g]
        exact lintegral_add_left hU_t_meas _
      rw [hlin, killedTransitionENNReal_indicator_eq_of_mem hQ hD U hx t,
        killedTransitionENNReal_indicator_eq_of_mem hQ hD H hx t]
    have hgex : IsExcessiveOn Q g D := by
      refine ⟨hg_meas.comp measurable_subtype_coe, ?_, ?_⟩
      · intro t x hx
        rw [hsplit t hx]
        have h1 := hUex.le t x hx
        have h2 := hHex.le t x hx
        have hg_eq : g x = U x + H x := by
          simp only [g, Set.indicator_of_mem hx]
        rw [hg_eq]
        exact add_le_add h1 h2
      · intro x hx
        have hg_eq : g x = U x + H x := by
          simp only [g, Set.indicator_of_mem hx]
        have hS : Tendsto (fun t : ℝ≥0 =>
            killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t U x +
            killedTransitionENNReal Q (fun t ω => ω.1 t) (domainExitTime D) t H x)
            (𝓝[>] 0) (𝓝 (U x + H x)) :=
          (hUex.tendsto x hx).add (hHex.tendsto x hx)
        rw [hg_eq]
        refine hS.congr' ?_
        filter_upwards with t
        exact (hsplit t hx).symm
    have hfg : Set.EqOn f g D := by
      intro x hx
      have hg_eq : g x = U x + H x := by
        simp only [g, Set.indicator_of_mem hx]
      rw [hg_eq]
      exact hf_eq x hx
    exact (isExcessiveOn_congr_of_eqOn hQ hD hfg).mpr hgex

end Kallenberg.Internal.PotentialTheory
