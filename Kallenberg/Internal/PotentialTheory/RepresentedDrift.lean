/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.TerminalMartingale
public import Kallenberg.Internal.PotentialTheory.HarmonicPaths
public import Kallenberg.Internal.PotentialTheory.LiveDifference
public import Kallenberg.Internal.PotentialTheory.ContinuousDrift
public import Kallenberg.Internal.PotentialTheory.DomainValues
import Kallenberg.PotentialTheory.SuperharmonicFunctions

/-! # Auxiliary results: Compensation for any finite representation

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.HarmonicMinorants`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.RepresentedDrift

/-- If a process equals another one almost surely on `[0, ζ)`, it inherits the property of being a
continuous local martingale on `[0, ζ)`. -/
private lemma isContinuousLocalMartingaleBefore_congr {Ω : Type*} {m : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 m} {P : Measure Ω} {ζ : Ω → WithTop ℝ≥0} {M N : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousLocalMartingaleBefore F P ζ M)
    (hMN : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → M t ω = N t ω) :
    IsContinuousLocalMartingaleBefore F P ζ N := by
  obtain ⟨Z, σ, hann, hZ, hMZ⟩ := h
  refine ⟨Z, σ, hann, hZ, ?_⟩
  filter_upwards [hMZ, hMN] with ω h1 h2 t ht
  exact (h2 t ht).symm.trans (h1 t ht)

/-- On `[0, ζ_D)`, the representation `f = U_A + h` holds for the process `f(X)`. -/
private lemma valueInDomain_eq_add_harmonic {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hD : IsOpen D) (hUfin : ∀ y ∈ D, additivePotential Q A 0 y ≠ ∞)
    (h0 : ∀ y ∈ D, 0 ≤ h y) (hf : ∀ y ∈ D, f y = additivePotential Q A 0 y + ENNReal.ofReal (h y))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))}
    (hω0 : ω.1 0 = x) {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) < domainExitTime D ω) :
    valueInDomain D f t ω =
      valueInDomain D (additivePotential Q A 0) t ω + h (ω.1 t) := by
  have hmem : ω.1 t ∈ D := (lt_domainExitTime_iff hD (hω0 ▸ hx) t).1 ht t le_rfl
  have hval_f : valueInDomain D f t ω = (f (ω.1 t)).toReal := by
    simp only [valueInDomain, Set.indicator_of_mem hmem]
  have hval_U : valueInDomain D (additivePotential Q A 0) t ω =
      (additivePotential Q A 0 (ω.1 t)).toReal := by
    simp only [valueInDomain, Set.indicator_of_mem hmem]
  have hsum : (f (ω.1 t)).toReal = (additivePotential Q A 0 (ω.1 t)).toReal + h (ω.1 t) := by
    rw [hf (ω.1 t) hmem, ENNReal.toReal_add (hUfin (ω.1 t) hmem) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (h0 (ω.1 t) hmem)]
  rw [hval_f, hval_U, hsum]

/-- The measurability of `f` on `D` is inherited from the representation `f = U_A + h`. -/
private lemma measurable_domRestrict_of_eq_additivePotential_add {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : Measurable (D.domRestrict (additivePotential Q A 0)))
    (hh : InnerProductSpace.HarmonicOnNhd h D)
    (hf : ∀ x ∈ D, f x = additivePotential Q A 0 x + ENNReal.ofReal (h x)) :
    Measurable (D.domRestrict f) := by
  have hh_meas : Measurable (D.domRestrict h) :=
    (continuousOn_iff_continuous_domRestrict.mp hh.continuousOn).measurable
  have hEq : D.domRestrict f =
      fun x : D ↦ D.domRestrict (additivePotential Q A 0) x + ENNReal.ofReal (D.domRestrict h x) := by
    funext x
    simpa only [Set.domRestrict] using hf x x.2
  rw [hEq]
  exact hU.add (ENNReal.continuous_ofReal.measurable.comp hh_meas)

end Kallenberg.Internal.PotentialTheory.RepresentedDrift

namespace Kallenberg.Internal.PotentialTheory

section Killed

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Theorem 34.31 (iii): in every decomposition `f = U_A + h` as in (ii), `A` is a
compensator of `-f(X)` on `[0, ζ_D)`, under `P_x` for every `x ∈ D`. -/
theorem isCompensatorBefore_of_eq_additivePotential_add (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hfin : ∀ x ∈ D, f x ≠ ∞) {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : IsKilledAdditiveFunctional Q D A) (hh : InnerProductSpace.HarmonicOnNhd h D) (h0 : ∀ x ∈ D, 0 ≤ h x)
    (hf : ∀ x ∈ D, f x = additivePotential Q A 0 x + ENNReal.ofReal (h x)) :
    ∀ x ∈ D, IsCompensatorBefore (Filtration.pathRightCont Continuous) (Q x) (domainExitTime D) (fun t ω ↦ -valueInDomain D f t ω) A := by
  intro x hx
  let 𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous
  let ζ := domainExitTime D
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let instRepresentedDriftProb : IsProbabilityMeasure (Q x) :=
    hT.isMarkovKernel.isProbabilityMeasure x
  let instRepresentedDriftRightCont : 𝓕.IsRightContinuous := by
    unfold 𝓕 Filtration.pathRightCont
    infer_instance
  have hUfin : ∀ y ∈ D, additivePotential Q A 0 y ≠ ∞ := by
    intro y hy
    have hfy := hf y hy
    intro htop
    apply hfin y hy
    rw [hfy, htop, top_add]
  have hTM := TerminalMartingale.potential hQ hD hA hUfin
  have hcontU : ∀ᵐ ω ∂Q x, ContinuousOn (fun t ↦ additivePotential Q A 0 (ω.1 t))
      {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} :=
    (ae_continuousOn_comp_of_isExcessiveOn hQ hD hTM.1).1 x hx
  have hmeas_f : Measurable (D.domRestrict f) :=
    RepresentedDrift.measurable_domRestrict_of_eq_additivePotential_add hTM.1.measurable hh hf
  have hY_adapted : Adapted 𝓕 (fun t ω ↦ -valueInDomain D f t ω) := by
    have hAd := (adapted_valueInDomain_and_eq hD hmeas_f).1
    intro t
    exact (hAd t).neg
  have hcY : ∀ᵐ ω ∂Q x, ContinuousOn (fun t ↦ -valueInDomain D f t ω)
      {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} := by
    filter_upwards [hT.ae_eval_zero x, hcontU] with ω hω0 hcontUω
    set S : Set ℝ≥0 := {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}
    have hpath_mem : ∀ t ∈ S, ω.1 t ∈ D := by
      intro t ht
      exact (lt_domainExitTime_iff hD (hω0 ▸ hx) t).1 ht t le_rfl
    have hcont_h : ContinuousOn (fun t ↦ h (ω.1 t)) S :=
      hh.continuousOn.comp' ω.2.continuousOn (fun t ht ↦ hpath_mem t ht)
    have hcontU_real : ContinuousOn (fun t ↦ (additivePotential Q A 0 (ω.1 t)).toReal) S :=
      ENNReal.continuousOn_toReal.comp' hcontUω
        (fun t ht ↦ hUfin (ω.1 t) (hpath_mem t ht))
    have hcont_valU : ContinuousOn (fun t ↦ valueInDomain D (additivePotential Q A 0) t ω) S :=
      hcontU_real.congr (fun t ht ↦ by
        simp only [valueInDomain, Set.indicator_of_mem (hpath_mem t ht)])
    have hcont_sum : ContinuousOn
        (fun t ↦ valueInDomain D (additivePotential Q A 0) t ω + h (ω.1 t)) S :=
      hcont_valU.add hcont_h
    refine hcont_sum.neg.congr ?_
    intro t ht
    change -valueInDomain D f t ω = -(valueInDomain D (additivePotential Q A 0) t ω + h (ω.1 t))
    rw [RepresentedDrift.valueInDomain_eq_add_harmonic hD hUfin h0 hf hx hω0 ht]
  have hM_U : IsContinuousLocalMartingaleBefore 𝓕 (Q x) ζ
      (fun t ω ↦ valueInDomain D (additivePotential Q A 0) t ω + A t ω) :=
    (hTM.2 x hx).1
  have hM_h : IsContinuousLocalMartingaleBefore 𝓕 (Q x) ζ (fun t ω ↦ h (ω.1 t)) :=
    HarmonicPaths.along hQ hD hh hx
  have hM_neg : IsContinuousLocalMartingaleBefore 𝓕 (Q x) ζ
      (fun t ω ↦ -((valueInDomain D (additivePotential Q A 0) t ω + A t ω) + h (ω.1 t))) :=
    LiveDifference.neg (LiveDifference.add hM_U hM_h)
  have hM_target : IsContinuousLocalMartingaleBefore 𝓕 (Q x) ζ
      (fun t ω ↦ -valueInDomain D f t ω - A t ω) := by
    refine RepresentedDrift.isContinuousLocalMartingaleBefore_congr hM_neg ?_
    filter_upwards [hT.ae_eval_zero x] with ω hω0 t ht
    rw [RepresentedDrift.valueInDomain_eq_add_harmonic hD hUfin h0 hf hx hω0 ht]
    ring
  have hApath : ∀ᵐ ω ∂Q x, (0 < ζ ω → A 0 ω = 0) ∧
      MonotoneOn (fun t ↦ A t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} ∧
      ContinuousOn (fun t ↦ A t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} := by
    filter_upwards [hA.ae_zero ⟨x, hx⟩, hA.ae_monotone ⟨x, hx⟩, hA.ae_continuous ⟨x, hx⟩] with
      ω hzero hmono hcont
    exact ⟨fun _ ↦ hzero, hmono.monotoneOn _, hcont.continuousOn⟩
  exact (isCompensatorBefore_iff_of_ae_continuousOn (ζ := ζ) hY_adapted hcY).mpr ⟨hApath, hM_target⟩

end Killed

end Kallenberg.Internal.PotentialTheory
