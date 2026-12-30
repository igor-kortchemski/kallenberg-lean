/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.TerminalMartingale
public import Kallenberg.Internal.PotentialTheory.HarmonicPaths
public import Kallenberg.Internal.PotentialTheory.LiveSampling
public import Kallenberg.Internal.PotentialTheory.LiveDifference
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws

/-! # Auxiliary results: Comparison by interior sampling

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.HarmonicMinorants`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

section Killed

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Theorem 34.31 (iv). -/
theorem isGreatestHarmonicMinorant_of_eq_additivePotential_add (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hfin : ∀ x ∈ D, f x ≠ ∞)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : IsKilledAdditiveFunctional Q D A) (hh : InnerProductSpace.HarmonicOnNhd h D)
    (h0 : ∀ x ∈ D, 0 ≤ h x)
    (hf : ∀ x ∈ D, f x = additivePotential Q A 0 x + ENNReal.ofReal (h x)) :
    IsGreatestHarmonicMinorant f h D := by
  classical
  let U : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := additivePotential Q A 0
  have hUfin : ∀ x ∈ D, U x ≠ ∞ := by
    intro x hx
    have hUle : U x ≤ f x := by
      rw [hf x hx]
      dsimp only [U]
      exact le_self_add
    exact ne_top_of_le_ne_top (hfin x hx) hUle
  refine ⟨hh, ?_, ?_⟩
  · intro x hx
    rw [hf x hx]
    exact le_add_self
  · intro k hk hk_le x hx
    have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
    let instQxProb : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
    have h𝓕rc : (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).IsRightContinuous := by
      unfold Filtration.pathRightCont
      infer_instance
    let hrcI : (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).IsRightContinuous :=
      h𝓕rc
    have hcomp : ∀ y ∈ D, k y - h y ≤ (U y).toReal := by
      intro y hy
      have hky := (ENNReal.ofReal_le_iff_le_toReal (hfin y hy)).1 (hk_le y hy)
      rw [hf y hy, ENNReal.toReal_add (hUfin y hy) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (h0 y hy)] at hky
      linarith
    let M : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun t ω ↦ (valueInDomain D U t ω + A t ω) - (k (ω.1 t) - h (ω.1 t))
    have hm_pot : IsContinuousLocalMartingaleBefore
        (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) (Q x)
        (domainExitTime D) (fun t ω ↦ valueInDomain D U t ω + A t ω) :=
      ((TerminalMartingale.potential hQ hD hA hUfin).2 x hx).1
    have hm_harm : IsContinuousLocalMartingaleBefore
        (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) (Q x)
        (domainExitTime D) (fun t ω ↦ k (ω.1 t) - h (ω.1 t)) :=
      LiveDifference.sub (HarmonicPaths.along hQ hD hk hx) (HarmonicPaths.along hQ hD hh hx)
    have hm_M : IsContinuousLocalMartingaleBefore
        (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) (Q x)
        (domainExitTime D) M :=
      LiveDifference.sub hm_pot hm_harm
    let c : ℝ := (U x).toReal - (k x - h x)
    have hM0 : ∀ᵐ ω ∂Q x, M 0 ω = c := by
      filter_upwards [hT.ae_eval_zero x, hA.ae_zero ⟨x, hx⟩] with ω hω0 hA0
      have hval : valueInDomain D U 0 ω = (U x).toReal := by
        simp only [valueInDomain]
        rw [hω0]
        simp [Set.indicator_of_mem hx]
      simp only [M, hval, hA0, hω0]
      ring
    have hb : ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < domainExitTime D ω → A t ω ≤ M t ω := by
      filter_upwards [hT.ae_eval_zero x] with ω hω0 t ht
      have hω0D : ω.1 0 ∈ D := by rw [hω0]; exact hx
      have hmem : ω.1 t ∈ D := (lt_domainExitTime_iff hD hω0D t).1 ht t le_rfl
      have hval : valueInDomain D U t ω = (U (ω.1 t)).toReal := by
        simp only [valueInDomain]
        simp [Set.indicator_of_mem hmem]
      have hcomp_t : k (ω.1 t) - h (ω.1 t) ≤ (U (ω.1 t)).toReal := hcomp _ hmem
      simp only [M, hval]
      linarith
    have hUbound : U x ≤ ENNReal.ofReal c :=
      LiveSampling.bound hQ hD hA hx hm_M hM0 hb
    have hcx : 0 ≤ c := by
      have hcomp_x := hcomp x hx
      simp only [c]
      linarith
    have hUx_le : (U x).toReal ≤ c := by
      have := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := c)) hUbound
      rw [ENNReal.toReal_ofReal hcx] at this
      exact this
    have hcomp_x := hcomp x hx
    simp only [c] at hUx_le
    linarith

end Killed

end Kallenberg.Internal.PotentialTheory
