/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.ParticleSystems.TransformLaws
public import Kallenberg.ParticleSystems.PoissonSuperpositions
public import Kallenberg.Internal.ParticleSystems.MassTightness
public import Kallenberg.Internal.ParticleSystems.MassComparison
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.VagueConvergence.VagueCompactness
import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: Transfer of compact containment

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.DissipativeTransforms`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.ParticleSystems

private lemma iInf_isCompact_eq_zero_iff_of_le_mul {S : Type*} [TopologicalSpace S]
    {f g : Set S → ℝ≥0∞}
    (hle : ∀ K, IsCompact K → f K ≤ g K)
    (hmul : ∀ K, IsCompact K → g K ≤ 4 * f K) :
    (⨅ (K : Set S) (_ : IsCompact K), f K) = 0 ↔
      (⨅ (K : Set S) (_ : IsCompact K), g K) = 0 := by
  have hinf_f : (⨅ (K : Set S) (_ : IsCompact K), f K) =
      ⨅ K : {K : Set S // IsCompact K}, f K.1 := by
    simp only [iInf_subtype]
  have hinf_g : (⨅ (K : Set S) (_ : IsCompact K), g K) =
      ⨅ K : {K : Set S // IsCompact K}, g K.1 := by
    simp only [iInf_subtype]
  rw [hinf_f, hinf_g]
  constructor
  · intro hf
    have hbound : (⨅ K : {K : Set S // IsCompact K}, g K.1) ≤
        (⨅ K : {K : Set S // IsCompact K}, 4 * f K.1) :=
      iInf_mono fun K ↦ hmul K.1 K.2
    rw [← ENNReal.mul_iInf_of_ne (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num : (4 : ℝ≥0∞) ≠ ∞), hf, mul_zero] at hbound
    exact le_antisymm hbound zero_le
  · intro hg
    have hbound : (⨅ K : {K : Set S // IsCompact K}, f K.1) ≤
        (⨅ K : {K : Set S // IsCompact K}, g K.1) :=
      iInf_mono fun K ↦ hle K.1 K.2
    rw [hg] at hbound
    exact le_antisymm hbound zero_le

private lemma lintegral_min_eq_of_identDistrib {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace S] {P : Measure Ω} {P' : Measure Ω'} {f : Ω' → Measure S} {g : Ω → Measure S}
    (h : IdentDistrib f g P' P) {A : Set S} (hA : MeasurableSet A) :
    ∫⁻ ω, min (f ω A) 1 ∂P' = ∫⁻ ω, min (g ω A) 1 ∂P := by
  let φ : Measure S → ℝ≥0∞ := fun μ ↦ min (μ A) 1
  have hφ : Measurable φ := (Measure.measurable_coe hA).min measurable_const
  exact (h.comp (u := φ) hφ).lintegral_eq

private lemma iInf_isCompact_iSup_lintegral_eq_zero_iff {S : Type*} [TopologicalSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] {ι : Type*} {Ω Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, MeasurableSpace (Ω' i)] {P : ∀ i, Measure (Ω i)} {P' : ∀ i, Measure (Ω' i)}
    {X : ∀ i, Ω' i → Measure S} {Y : ∀ i, Ω i → Measure S}
    (hle : ∀ i (A : Set S), MeasurableSet A →
      ∫⁻ ω, min (X i ω A) 1 ∂P' i ≤ ∫⁻ ω, min (Y i ω A) 1 ∂P i)
    (hmul : ∀ i (A : Set S), MeasurableSet A →
      ∫⁻ ω, min (Y i ω A) 1 ∂P i ≤ 4 * ∫⁻ ω, min (X i ω A) 1 ∂P' i)
    {B : Set S} (hB : MeasurableSet B) :
    (⨅ (K : Set S) (_ : IsCompact K), ⨆ i, ∫⁻ ω, min (X i ω (B \ K)) 1 ∂P' i) = 0 ↔
      (⨅ (K : Set S) (_ : IsCompact K), ⨆ i, ∫⁻ ω, min (Y i ω (B \ K)) 1 ∂P i) = 0 := by
  refine iInf_isCompact_eq_zero_iff_of_le_mul
    (f := fun K ↦ ⨆ i, ∫⁻ ω, min (X i ω (B \ K)) 1 ∂P' i)
    (g := fun K ↦ ⨆ i, ∫⁻ ω, min (Y i ω (B \ K)) 1 ∂P i) ?_ ?_
  · intro K hK
    have hA : MeasurableSet (B \ K) := hB.diff hK.measurableSet
    refine iSup_le fun i ↦ ?_
    exact (hle i (B \ K) hA).trans
      (le_iSup (fun j ↦ ∫⁻ ω, min (Y j ω (B \ K)) 1 ∂P j) i)
  · intro K hK
    have hA : MeasurableSet (B \ K) := hB.diff hK.measurableSet
    refine iSup_le fun i ↦ ?_
    exact (hmul i (B \ K) hA).trans
      (mul_le_mul_right (le_iSup (fun j ↦ ∫⁻ ω, min (X j ω (B \ K)) 1 ∂P' j) i) 4)

/-- [kallenberg2021], Lemma 30.6 (i): under a sub-Markov transform whose directing measures
`η_i ν_i` have the same laws as the directing measures `θ_i` of Cox processes `ζ_i`, vague tightness
of `(ξ_i)`, `(ζ_i)` and `(η_i ν_i)` are equivalent. -/
theorem isVaguelyTight_tfae_of_isSubMarkovTransform {T : Type*} [MeasurableSpace T] [StandardBorelSpace T]
    [Bornology T] [LocalizedSpace T] {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {Ω' : ι → Type*} {m' : ∀ i, MeasurableSpace (Ω' i)} {P' : ∀ i, Measure (Ω' i)}
    [∀ i, IsProbabilityMeasure (P' i)] {ν : ι → Kernel T S} {ξ : ∀ i, Ω i → Measure S} {η : ∀ i, Ω i → Measure T}
    (hξ : ∀ i, IsSubMarkovTransform (ξ i) (η i) (ν i) (P i)) {ζ θ : ∀ i, Ω' i → Measure S}
    (hζ : ∀ i, IsCoxProcess (ζ i) (θ i) (P' i)) (hθ : ∀ i, IdentDistrib (θ i) (fun ω ↦ (η i ω).bind (ν i)) (P' i) (P i)) :
    List.TFAE [
      IsVaguelyTight ξ P,
      IsVaguelyTight ζ P',
      IsVaguelyTight (fun i ω ↦ (η i ω).bind (ν i)) P] := by
  let F : ∀ i, Ω i → Measure S := fun i ω ↦ (η i ω).bind (ν i)
  have hF_rm : ∀ i, IsRandomMeasure (F i) (P i) := fun i ↦ MassTightness.director (hξ i)
  have hξ_rm : ∀ i, IsRandomMeasure (ξ i) (P i) := fun i ↦ (hξ i).target.toIsRandomMeasure
  have hζ_rm : ∀ i, IsRandomMeasure (ζ i) (P' i) :=
    fun i ↦ (Kallenberg.isPointProcess_of_isCoxProcess (hζ i)).toIsRandomMeasure
  have hVξ : IsVaguelyTight ξ P ↔
      HasTightBoundedMasses ξ P ∧
        ∀ B, MeasurableSet B → Bornology.IsBounded B →
          (⨅ (K : Set S) (_ : IsCompact K), ⨆ i, ∫⁻ ω, min (ξ i ω (B \ K)) 1 ∂P i) = 0 := by
    simpa only [HasTightBoundedMasses] using
      isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral hξ_rm
  have hVζ : IsVaguelyTight ζ P' ↔
      HasTightBoundedMasses ζ P' ∧
        ∀ B, MeasurableSet B → Bornology.IsBounded B →
          (⨅ (K : Set S) (_ : IsCompact K), ⨆ i, ∫⁻ ω, min (ζ i ω (B \ K)) 1 ∂P' i) = 0 := by
    simpa only [HasTightBoundedMasses] using
      isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral hζ_rm
  have hVF : IsVaguelyTight F P ↔
      HasTightBoundedMasses F P ∧
        ∀ B, MeasurableSet B → Bornology.IsBounded B →
          (⨅ (K : Set S) (_ : IsCompact K), ⨆ i, ∫⁻ ω, min (F i ω (B \ K)) 1 ∂P i) = 0 := by
    simpa only [HasTightBoundedMasses] using
      isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral hF_rm
  have hle_ξF : ∀ i (A : Set S), MeasurableSet A →
      ∫⁻ ω, min (ξ i ω A) 1 ∂P i ≤ ∫⁻ ω, min (F i ω A) 1 ∂P i := by
    intro i A hA
    simpa only [MassComparison.trunc, one_mul, F] using
      (MassComparison.scatter (hξ i) hA (le_refl (1 : ℝ≥0∞))).1
  have hmul_ξF : ∀ i (A : Set S), MeasurableSet A →
      ∫⁻ ω, min (F i ω A) 1 ∂P i ≤ 4 * ∫⁻ ω, min (ξ i ω A) 1 ∂P i := by
    intro i A hA
    simpa only [MassComparison.trunc, one_mul, F] using
      (MassComparison.scatter (hξ i) hA (le_refl (1 : ℝ≥0∞))).2
  have hle_ζF : ∀ i (A : Set S), MeasurableSet A →
      ∫⁻ ω, min (ζ i ω A) 1 ∂P' i ≤ ∫⁻ ω, min (F i ω A) 1 ∂P i := by
    intro i A hA
    have hcox := (MassComparison.cox (hζ i) hA (le_refl (1 : ℝ≥0∞))).1
    calc ∫⁻ ω, min (ζ i ω A) 1 ∂P' i
        = MassComparison.trunc (P' i) (ζ i) A 1 := by simp [MassComparison.trunc]
      _ ≤ MassComparison.trunc (P' i) (θ i) A 1 := hcox
      _ = ∫⁻ ω, min (θ i ω A) 1 ∂P' i := by simp [MassComparison.trunc]
      _ = ∫⁻ ω, min (F i ω A) 1 ∂P i := lintegral_min_eq_of_identDistrib (hθ i) hA
  have hmul_ζF : ∀ i (A : Set S), MeasurableSet A →
      ∫⁻ ω, min (F i ω A) 1 ∂P i ≤ 4 * ∫⁻ ω, min (ζ i ω A) 1 ∂P' i := by
    intro i A hA
    have hcox := (MassComparison.cox (hζ i) hA (le_refl (1 : ℝ≥0∞))).2
    calc ∫⁻ ω, min (F i ω A) 1 ∂P i
        = ∫⁻ ω, min (θ i ω A) 1 ∂P' i := (lintegral_min_eq_of_identDistrib (hθ i) hA).symm
      _ = MassComparison.trunc (P' i) (θ i) A 1 := by simp [MassComparison.trunc]
      _ ≤ 4 * MassComparison.trunc (P' i) (ζ i) A 1 := hcox
      _ = 4 * ∫⁻ ω, min (ζ i ω A) 1 ∂P' i := by simp [MassComparison.trunc]
  have hTail_ξF :
      (∀ B, MeasurableSet B → Bornology.IsBounded B →
        (⨅ (K : Set S) (_ : IsCompact K), ⨆ i, ∫⁻ ω, min (ξ i ω (B \ K)) 1 ∂P i) = 0) ↔
      (∀ B, MeasurableSet B → Bornology.IsBounded B →
        (⨅ (K : Set S) (_ : IsCompact K), ⨆ i, ∫⁻ ω, min (F i ω (B \ K)) 1 ∂P i) = 0) := by
    refine forall_congr' fun B ↦ ?_
    constructor
    · intro h hB hBb
      exact (iInf_isCompact_iSup_lintegral_eq_zero_iff (X := ξ) (Y := F) (P' := P) (P := P)
        hle_ξF hmul_ξF hB).1 (h hB hBb)
    · intro h hB hBb
      exact (iInf_isCompact_iSup_lintegral_eq_zero_iff (X := ξ) (Y := F) (P' := P) (P := P)
        hle_ξF hmul_ξF hB).2 (h hB hBb)
  have hTail_ζF :
      (∀ B, MeasurableSet B → Bornology.IsBounded B →
        (⨅ (K : Set S) (_ : IsCompact K), ⨆ i, ∫⁻ ω, min (ζ i ω (B \ K)) 1 ∂P' i) = 0) ↔
      (∀ B, MeasurableSet B → Bornology.IsBounded B →
        (⨅ (K : Set S) (_ : IsCompact K), ⨆ i, ∫⁻ ω, min (F i ω (B \ K)) 1 ∂P i) = 0) := by
    refine forall_congr' fun B ↦ ?_
    constructor
    · intro h hB hBb
      exact (iInf_isCompact_iSup_lintegral_eq_zero_iff (X := ζ) (Y := F) (P' := P') (P := P)
        hle_ζF hmul_ζF hB).1 (h hB hBb)
    · intro h hB hBb
      exact (iInf_isCompact_iSup_lintegral_eq_zero_iff (X := ζ) (Y := F) (P' := P') (P := P)
        hle_ζF hmul_ζF hB).2 (h hB hBb)
  have hMass : List.TFAE [
      HasTightBoundedMasses ξ P,
      HasTightBoundedMasses ζ P',
      HasTightBoundedMasses F P] :=
    MassTightness.hasTightBoundedMasses_tfae_of_isSubMarkovTransform hξ hζ hθ
  have hM12 : HasTightBoundedMasses ξ P ↔ HasTightBoundedMasses ζ P' :=
    hMass _ (by simp) _ (by simp)
  have hM23 : HasTightBoundedMasses ζ P' ↔ HasTightBoundedMasses F P :=
    hMass _ (by simp) _ (by simp)
  have h12 : IsVaguelyTight ξ P ↔ IsVaguelyTight ζ P' :=
    hVξ.trans ((and_congr hM12 (hTail_ξF.trans hTail_ζF.symm)).trans hVζ.symm)
  have h23 : IsVaguelyTight ζ P' ↔ IsVaguelyTight F P :=
    hVζ.trans ((and_congr hM23 hTail_ζF).trans hVF.symm)
  have h13 : IsVaguelyTight ξ P ↔ IsVaguelyTight F P := h12.trans h23
  change List.TFAE [IsVaguelyTight ξ P, IsVaguelyTight ζ P', IsVaguelyTight F P]
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12
  · exact h13
  · exact h12.symm
  · exact Iff.rfl
  · exact h23
  · exact h13.symm
  · exact h23.symm
  · exact Iff.rfl

end Kallenberg.Internal.ParticleSystems
