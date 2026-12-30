/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.PlateIdentity
import Kallenberg.Internal.PotentialTheory.PlatePotentials
-- `import all` for the private `greenPotential_jordan_parts_lt_top`
import all Kallenberg.Internal.PotentialTheory.JordanIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Auxiliary results: Jordan decomposition on disjoint conductors

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Condenser`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Corollary 34.17, the condenser theorem: let `D` be a Greenian open set, `B`
closed in `D` and `K ⊆ D` compact, both with regular boundary, and disjoint. Put `μ = μ_K^{D \ B}`.
Then there is exactly one finite signed measure `ν` on `B ∪ K`, with a potential that is finite
there, such that `G^D ν = 0` on `B` and `G^D ν = 1` on `K`, and it is `ν = μ - μ H_B^D`. -/
theorem exists_isCondenserMeasure_and_unique (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {B K : Set (EuclideanSpace ℝ (Fin d))} (hB : IsRegularClosedIn Q D B) (hK : K ∈ regularCompacts Q D) (hBK : Disjoint B K) :
    IsFiniteMeasure ((equilibriumMeasure Q (D \ B) K).bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B)) ∧
      ∃ ν : SignedMeasure (EuclideanSpace ℝ (Fin d)), IsCondenserMeasure Q D B K ν ∧
        (∀ A, MeasurableSet A → ν A = (equilibriumMeasure Q (D \ B) K).real A -
          ((equilibriumMeasure Q (D \ B) K).bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B)).real A) ∧
        ∀ ν', IsCondenserMeasure Q D B K ν' → ν' = ν := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := equilibriumMeasure Q (D \ B) K
  let H : Kernel E E := hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B
  let η : Measure E := μ.bind H
  have hplates := PlatePotentials.plates hQ hD hG hB hK hBK
  change μ Kᶜ = 0 ∧ η Bᶜ = 0 ∧ IsFiniteMeasure η ∧
    (∀ x ∈ B ∪ K, greenPotential Q D μ x < ⊤ ∧ greenPotential Q D η x < ⊤) ∧
    (∀ x ∈ B, greenPotential Q D μ x = greenPotential Q D η x) ∧
    (∀ x ∈ K, greenPotential Q D μ x = 1 + greenPotential Q D η x) at hplates
  rcases hplates with ⟨hμK, hηB, hηfin, hpotfin, hBeq, hKeq⟩
  let hηfinite : IsFiniteMeasure η := hηfin
  have hKmeas : MeasurableSet K := hK.1.isClosed.measurableSet
  have hηK : η K = 0 := by
    refine measure_mono_null ?_ hηB
    intro x hxK hxB
    exact Set.disjoint_left.mp hBK hxB hxK
  let j : JordanDecomposition E :=
    { posPart := μ
      negPart := η
      negPart_finite := hηfinite
      mutuallySingular := ⟨Kᶜ, hKmeas.compl, hμK, by simpa using hηK⟩ }
  let ν : SignedMeasure E := j.toSignedMeasure
  have hνjord : ν.toJordanDecomposition = j :=
    JordanDecomposition.toJordanDecomposition_toSignedMeasure j
  have hpos : ν.toJordanDecomposition.posPart = μ := by
    rw [hνjord]
  have hneg : ν.toJordanDecomposition.negPart = η := by
    rw [hνjord]
  have hvar : ν.totalVariation = μ + η := by
    rw [SignedMeasure.totalVariation, hνjord]
  have hνcompl : ν.totalVariation (B ∪ K)ᶜ = 0 := by
    rw [hvar, Measure.add_apply]
    have hμcompl : μ (B ∪ K)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right) hμK
    have hηcompl : η (B ∪ K)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left) hηB
    rw [hμcompl, hηcompl, add_zero]
  have hpotvar : ∀ x ∈ B ∪ K, greenPotential Q D ν.totalVariation x < ⊤ := by
    intro x hx
    rw [hvar, greenPotential, lintegral_add_measure]
    exact ENNReal.add_lt_top.mpr ⟨(hpotfin x hx).1, (hpotfin x hx).2⟩
  have hνzero : ∀ x ∈ B,
      greenPotential Q D ν.toJordanDecomposition.posPart x =
        greenPotential Q D ν.toJordanDecomposition.negPart x := by
    intro x hx
    rw [hpos, hneg]
    exact hBeq x hx
  have hνone : ∀ x ∈ K,
      greenPotential Q D ν.toJordanDecomposition.posPart x =
        1 + greenPotential Q D ν.toJordanDecomposition.negPart x := by
    intro x hx
    rw [hpos, hneg]
    exact hKeq x hx
  have hcond : IsCondenserMeasure Q D B K ν :=
    ⟨hνcompl, hpotvar, hνzero, hνone⟩
  have hνapply : ∀ A, MeasurableSet A → ν A = μ.real A - η.real A := by
    intro A hA
    have h := SignedMeasure.apply_eq_posPart_real_sub_negPart_real ν hA
    rw [hpos, hneg] at h
    exact h
  refine ⟨hηfin, ν, hcond, hνapply, ?_⟩
  intro ν' hν'
  let α : Measure E := ν'.toJordanDecomposition.posPart
  let β : Measure E := ν'.toJordanDecomposition.negPart
  have hν'var : ν'.totalVariation = α + β := by
    rw [SignedMeasure.totalVariation]
  have hαcompl : α (B ∪ K)ᶜ = 0 := by
    have h := hν'.totalVariation_compl
    rw [hν'var, Measure.add_apply, add_eq_zero] at h
    exact h.1
  have hβcompl : β (B ∪ K)ᶜ = 0 := by
    have h := hν'.totalVariation_compl
    rw [hν'var, Measure.add_apply, add_eq_zero] at h
    exact h.2
  have hαpot : ∀ x ∈ B ∪ K, greenPotential Q D α x < ⊤ := fun x hx ↦
    (greenPotential_jordan_parts_lt_top (hν'.greenPotential_lt_top x hx)).1
  have hβpot : ∀ x ∈ B ∪ K, greenPotential Q D β x < ⊤ := fun x hx ↦
    (greenPotential_jordan_parts_lt_top (hν'.greenPotential_lt_top x hx)).2
  have hmeasure_eq : α + η = β + μ :=
    add_bind_hittingKernel_eq_add_equilibriumMeasure hQ hD hG hB hK hBK
      hαcompl hβcompl hβpot hν'.eq_zero hν'.eq_one
  ext A hA
  rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real ν' hA, hνapply A hA]
  change α.real A - β.real A = μ.real A - η.real A
  have hηne : ∀ s : Set E, η s ≠ ⊤ :=
    fun s => (measure_mono (Set.subset_univ s)).trans_lt hηfin.measure_univ_lt_top |>.ne
  have hreal : α.real A + η.real A = β.real A + μ.real A := by
    rw [← measureReal_add_apply (μ₁ := α) (μ₂ := η) (measure_ne_top α A) (hηne A),
      ← measureReal_add_apply (μ₁ := β) (μ₂ := μ), hmeasure_eq]
  linarith

end Kallenberg.Internal.PotentialTheory
