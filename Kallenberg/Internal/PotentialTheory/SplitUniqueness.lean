/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.RepresentedDrift
public import Kallenberg.Internal.PotentialTheory.SameKilledClock
public import Kallenberg.Internal.PotentialTheory.DriftUniqueness

/-! # Auxiliary results: Uniqueness of both summands

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.HarmonicMinorants`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace SplitUniqueness

/-- Indistinguishable additive functionals have the same potential at every exponent. -/
private lemma additivePotential_eq_of_indistinguishable {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] {P : Kernel E Ω} {A B : ℝ≥0 → Ω → ℝ} {α : ℝ≥0} {x : E}
    (h : Indistinguishable (P x) A B) :
    additivePotential P A α x = additivePotential P B α x := by
  unfold additivePotential
  refine lintegral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [funext hω]

end SplitUniqueness

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Theorem 34.31, uniqueness, from its proof: in the decomposition `f = U_A + h`,
the functional `A` is unique up to indistinguishability under `P_x` for every `x ∈ D`, and `h` is
unique on `D`. -/
theorem indistinguishable_and_eqOn_of_additivePotential_add_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hfin : ∀ x ∈ D, f x ≠ ∞) {A B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} {h k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : IsKilledAdditiveFunctional Q D A) (hB : IsKilledAdditiveFunctional Q D B) (hh : InnerProductSpace.HarmonicOnNhd h D)
    (hk : InnerProductSpace.HarmonicOnNhd k D) (h0 : ∀ x ∈ D, 0 ≤ h x) (k0 : ∀ x ∈ D, 0 ≤ k x)
    (hf : ∀ x ∈ D, f x = additivePotential Q A 0 x + ENNReal.ofReal (h x)) (hf' : ∀ x ∈ D, f x = additivePotential Q B 0 x + ENNReal.ofReal (k x)) :
    (∀ x ∈ D, Indistinguishable (Q x) A B) ∧ Set.EqOn h k D := by
  have hcompA : ∀ x ∈ D, IsCompensatorBefore (Filtration.pathRightCont Continuous) (Q x) (domainExitTime D)
      (fun t ω ↦ -valueInDomain D f t ω) A :=
    isCompensatorBefore_of_eq_additivePotential_add hQ hD hfin hA hh h0 hf
  have hcompB : ∀ x ∈ D, IsCompensatorBefore (Filtration.pathRightCont Continuous) (Q x) (domainExitTime D)
      (fun t ω ↦ -valueInDomain D f t ω) B :=
    isCompensatorBefore_of_eq_additivePotential_add hQ hD hfin hB hk k0 hf'
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hind : ∀ x ∈ D, Indistinguishable (Q x) A B := by
    intro x hx
    have instSplitUniquenessProb : IsProbabilityMeasure (Q x) :=
      hT.isMarkovKernel.isProbabilityMeasure x
    have hlive := ae_eq_of_isCompensatorBefore (hA := hcompA x hx) (hB := hcompB x hx)
    filter_upwards [hA.ae_continuous ⟨x, hx⟩, hB.ae_continuous ⟨x, hx⟩,
      hA.ae_zero ⟨x, hx⟩, hB.ae_zero ⟨x, hx⟩, hlive,
      hA.ae_eq_of_lifetime_le ⟨x, hx⟩, hB.ae_eq_of_lifetime_le ⟨x, hx⟩] with
      ω hAc hBc hA0 hB0 hliveω hAs hBs
    have hext : (fun t : ℝ≥0 ↦ A t ω) = fun t ↦ B t ω :=
      SameKilledClock.extend hAc hBc (hA0.trans hB0.symm) hliveω
        (fun s t hzs hst ↦ ⟨hAs s t hzs hst, hBs s t hzs hst⟩)
    exact fun t ↦ congrFun hext t
  refine ⟨hind, ?_⟩
  have hpot : ∀ x ∈ D, additivePotential Q A 0 x = additivePotential Q B 0 x :=
    fun x hx ↦ SplitUniqueness.additivePotential_eq_of_indistinguishable (hind x hx)
  intro x hx
  have hUfin : additivePotential Q A 0 x ≠ ∞ := by
    intro htop
    apply hfin x hx
    rw [hf x hx, htop, top_add]
  have hUfinB : additivePotential Q B 0 x ≠ ∞ := by
    rw [← hpot x hx]
    exact hUfin
  have hAreal : (f x).toReal = (additivePotential Q A 0 x).toReal + h x := by
    rw [hf x hx, ENNReal.toReal_add hUfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (h0 x hx)]
  have hBreal : (f x).toReal = (additivePotential Q B 0 x).toReal + k x := by
    rw [hf' x hx, ENNReal.toReal_add hUfinB ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (k0 x hx)]
  have hUreal : (additivePotential Q A 0 x).toReal = (additivePotential Q B 0 x).toReal := by
    rw [hpot x hx]
  linarith

namespace SplitUniqueness

/-- [kallenberg2021], Theorem 34.31: uniqueness of the additive functional in a decomposition
`f = U_A` with zero harmonic part. -/
theorem same {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} (hA : IsKilledAdditiveFunctional Q D A)
    {B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} (hB : IsKilledAdditiveFunctional Q D B)
    (hf : ∀ x ∈ D, additivePotential Q A 0 x ≠ ∞)
    (he : ∀ x ∈ D, additivePotential Q A 0 x = additivePotential Q B 0 x) :
    ∀ x ∈ D, Indistinguishable (Q x) A B := by
  have hmain := indistinguishable_and_eqOn_of_additivePotential_add_eq (f := additivePotential Q A 0)
    hQ hD hf hA hB (InnerProductSpace.harmonicOnNhd_const (0 : ℝ))
    (InnerProductSpace.harmonicOnNhd_const (0 : ℝ)) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (by intro x hx; simp) (by intro x hx; simp [he x hx])
  exact hmain.1

end SplitUniqueness

end Kallenberg.Internal.PotentialTheory
