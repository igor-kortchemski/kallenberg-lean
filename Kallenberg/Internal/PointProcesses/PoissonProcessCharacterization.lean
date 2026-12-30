/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.SimpleDiffuseUniqueness
public import Kallenberg.Internal.PointProcesses.MarkingFiltrationChecks
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Kallenberg.Internal.PointProcesses.PoissonKernelExistence
public import Kallenberg.Internal.PointProcesses.CoxCountCharacterization
public import Kallenberg.Internal.PointProcesses.CoxProcessIntegrability
public import Kallenberg.Internal.JumpProcess.Points
public import Mathlib.Tactic.TFAE

/-! # Auxiliary results ([kallenberg2021], 15.9)

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-- [kallenberg2021], Corollary 15.9: a random measure without deterministic atoms is a Poisson
process with some boundedly finite intensity iff it is a Poisson process with intensity `E ξ`,
iff its values on a dissecting ring are Poisson distributed. -/
theorem isPoissonProcess_tfae_hasPoissonLaw {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} (hξ : IsRandomMeasure ξ P)
    (h0 : ∀ s, P.bind ξ {s} = 0) {C : Set (Set S)} (hC : IsDissectingRing C) :
    [∃ μ : Measure S, μ.IsBoundedlyFinite ∧ IsPoissonProcess ξ μ P,
      (P.bind ξ).IsBoundedlyFinite ∧ IsPoissonProcess ξ (P.bind ξ) P,
      ∀ U ∈ C, HasPoissonLaw (fun ω ↦ ξ ω U) P].TFAE := by
  have hCiff := isDissectingRing_iff.mp hC
  have hCmb : ∀ U ∈ C, MeasurableSet U ∧ Bornology.IsBounded U := hCiff.2.1
  have hCcov : ∀ B, MeasurableSet B → Bornology.IsBounded B → ∃ U ∈ C, B ⊆ U := hCiff.2.2.2
  tfae_have 2 → 1 := by
    rintro ⟨hbf, hproc⟩
    exact ⟨P.bind ξ, hbf, hproc⟩
  tfae_have 1 → 2 := by
    rintro ⟨μ, hμbf, hproc⟩
    have hEqB : ∀ B, MeasurableSet B → Bornology.IsBounded B → (P.bind ξ) B = μ B := by
      intro B hB hBb
      rw [Measure.bind_apply hB hξ.measurable.aemeasurable]
      exact lintegral_apply_of_isPoissonProcess hproc hB
    have hbf : (P.bind ξ).IsBoundedlyFinite := by
      rw [Measure.isBoundedlyFinite_iff_measurable]
      intro B hB hBb
      rw [hEqB B hB hBb]
      exact hμbf.measure_lt_top_of_isBounded hBb
    have hEq : P.bind ξ = μ := Measure.ext_of_isBounded hEqB
    refine ⟨hbf, ?_⟩
    rw [hEq]
    exact hproc
  tfae_have 1 → 3 := by
    rintro ⟨μ, hμbf, hproc⟩ U hU
    have hUmeas : MeasurableSet U := (hCmb U hU).1
    have hUb : Bornology.IsBounded U := (hCmb U hU).2
    have hμUfin : μ U ≠ ∞ := (hμbf.measure_lt_top_of_isBounded hUb).ne
    exact ⟨(μ U).toNNReal, hproc.hasLaw_apply U hUmeas hμUfin⟩
  tfae_have 3 → 2 := by
    intro h3
    let lam : Measure S := P.bind ξ
    have hlamUfin : ∀ U ∈ C, lam U < ∞ := by
      intro U hU
      have hUmeas : MeasurableSet U := (hCmb U hU).1
      rw [Measure.bind_apply hUmeas hξ.measurable.aemeasurable]
      have hspec := (hasPoissonLaw_spec (Ω := Ω) (P := P)).1 (fun ω => ξ ω U)
      exact lt_top_iff_ne_top.mpr (hspec.mp (h3 U hU)).1
    have hbf : lam.IsBoundedlyFinite := by
      rw [Measure.isBoundedlyFinite_iff_measurable]
      intro B hB hBb
      obtain ⟨U, hUC, hBU⟩ := hCcov B hB hBb
      exact (measure_mono hBU).trans_lt (hlamUfin U hUC)
    let Q : Measure (Measure S) := poissonKernel S lam
    have hPK := (isPoissonKernel_poissonKernel (S := S)).1
    have hQ : IsProbabilityMeasure Q := hPK.isMarkovKernel.isProbabilityMeasure lam
    have hprocPoisson : IsPoissonProcess (fun m : Measure S => m) lam Q :=
      hPK.isPoissonProcess lam hbf
    have hCox : IsCoxProcess (fun m : Measure S => m) (fun _ : Measure S => lam) Q :=
      (isCoxProcess_const_iff (S := S) (P := Q) (ξ := fun m : Measure S => m)
        (μ := lam)).mpr hprocPoisson
    have hηsimple : ∀ᵐ m ∂Q, m.IsSimplePointMeasure := by
      rw [ae_isSimplePointMeasure_iff_of_isCoxProcess (S := S) (P := Q) hCox]
      exact Eventually.of_forall fun _ => ⟨h0⟩
    have hηpt : IsPointProcess (fun m : Measure S => m) Q :=
      isPointProcess_of_isPoissonProcess hprocPoisson
    have hηrand : IsRandomMeasure (fun m : Measure S => m) Q := hηpt.toIsRandomMeasure
    have hIdApply : ∀ U ∈ C, IdentDistrib (fun m : Measure S => m U) (fun ω => ξ ω U) Q P := by
      intro U hU
      have hUmeas : MeasurableSet U := (hCmb U hU).1
      have hUb : Bornology.IsBounded U := (hCmb U hU).2
      have hlamUtop : lam U ≠ ∞ := (hbf.measure_lt_top_of_isBounded hUb).ne
      have hQlaw : HasLaw (fun m : Measure S => m U)
          ((poissonMeasure (lam U).toNNReal).map fun n : ℕ => (n : ℝ≥0∞)) Q :=
        hprocPoisson.hasLaw_apply U hUmeas hlamUtop
      have hPlaw : HasLaw (fun ω => ξ ω U)
          ((poissonMeasure (lam U).toNNReal).map fun n : ℕ => (n : ℝ≥0∞)) P := by
        have hspec := ((hasPoissonLaw_spec (Ω := Ω) (P := P)).1 (fun ω => ξ ω U)).mp (h3 U hU)
        have hbind : lam U = ∫⁻ ω, ξ ω U ∂P :=
          Measure.bind_apply hUmeas hξ.measurable.aemeasurable
        rw [hbind]
        exact hspec.2
      exact ⟨hQlaw.aemeasurable, hPlaw.aemeasurable, hQlaw.map_eq.trans hPlaw.map_eq.symm⟩
    have hId : IdentDistrib (fun m : Measure S => m) ξ Q P :=
      (identDistrib_iff_identDistrib_apply (Ω := Measure S) (Ω' := Ω) (P := Q) (P' := P)
        (ξ := fun m : Measure S => m) (η := ξ) (C := C) hC hηrand (Or.inl hηsimple) hξ).mpr
        hIdApply
    have hprocξ : IsPoissonProcess ξ lam P :=
      Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib hξ.measurable hId.symm hprocPoisson
    exact ⟨hbf, hprocξ⟩
  tfae_finish

end Kallenberg.Internal.PointProcesses
