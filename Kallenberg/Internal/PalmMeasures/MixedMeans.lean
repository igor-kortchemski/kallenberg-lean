/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.MixedPoissonPalmMeasures
-- `import all` for the private `bind_eq_intensity_mixedPoissonLaw`
import all Kallenberg.Internal.PalmMeasures.MixedPoissonPalmMeasures
public import Kallenberg.Internal.PalmMeasures.MixedBinomialPalmMeasures
-- `import all` for the private `map_eq_mixedBinomialLaw`
import all Kallenberg.Internal.PalmMeasures.MixedBinomialPalmMeasures
import Kallenberg.PointProcesses.CoxAndThinning

/-! # Auxiliary results: Mean measures of mixed Poisson and mixed binomial processes

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.MixedProcessIntensities`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Kallenberg.Internal.PalmMeasures

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  {ξ : Ω → Measure S} {lam : Measure S}

private lemma absolutelyContinuous_smul_iff {S : Type*} [MeasurableSpace S] {μ : Measure S} {c : ℝ≥0∞} :
    μ ≪ c • μ ↔ μ = 0 ∨ c ≠ 0 := by
  constructor
  · intro h
    by_cases hc : c = 0
    · left
      exact Measure.measure_univ_eq_zero.mp (h (s := Set.univ) (by simp [hc]))
    · exact Or.inr hc
  · rintro (rfl | hc)
    · exact Measure.absolutelyContinuous_of_le bot_le
    · exact Measure.absolutelyContinuous_smul hc

private lemma isSupportingMeasure_iff_of_bind_eq_smul {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] {ξ : Ω → Measure S} {lam : Measure S} (c : ℝ≥0∞) (hσ : SigmaFinite lam)
    (hbind : P.bind ξ = c • lam) :
    IsSupportingMeasure lam ξ P ↔ lam = 0 ∨ c ≠ 0 := by
  have h1 : lam ≪ P.bind ξ ↔ lam = 0 ∨ c ≠ 0 := by
    rw [hbind]; exact absolutelyContinuous_smul_iff
  have h2 : P.bind ξ ≪ lam := by
    rw [hbind]; exact Measure.smul_absolutelyContinuous
  constructor
  · intro h
    exact h1.mp h.absolutelyContinuous
  · intro h
    exact ⟨hσ, h1.mpr h, h2⟩

private lemma bind_binomialProcessLaw {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] (n : ℕ) :
    (binomialProcessLaw μ n).bind id = (n : ℝ≥0∞) • μ := by
  ext B hB
  rw [Measure.bind_apply hB measurable_id.aemeasurable]
  change ∫⁻ (a : Measure S), a B ∂(binomialProcessLaw μ n) = (n : ℝ≥0∞) • μ B
  have hsum : Measurable (fun x : Fin n → S ↦ ∑ i : Fin n, Measure.dirac (x i)) :=
    Kallenberg.Internal.Measure.measurable_sum_dirac n
  rw [binomialProcessLaw, lintegral_map (Measure.measurable_coe hB) hsum]
  have hterm : ∀ i : Fin n, ∫⁻ x : Fin n → S, Measure.dirac (x i) B
      ∂(Measure.pi fun _ : Fin n ↦ μ) = μ B := by
    intro i
    have hmeas : Measurable (fun s : S ↦ Measure.dirac s B) :=
      (Measure.measurable_coe hB).comp Measure.measurable_dirac
    rw [(measurePreserving_eval (fun _ : Fin n ↦ μ) i).lintegral_comp hmeas]
    calc
      ∫⁻ s : S, Measure.dirac s B ∂μ = ∫⁻ s : S, B.indicator (1 : S → ℝ≥0∞) s ∂μ := by
        simp only [Measure.dirac_apply' _ hB]
      _ = μ B := lintegral_indicator_one hB
  calc
    ∫⁻ x : Fin n → S, (∑ i : Fin n, Measure.dirac (x i)) B ∂(Measure.pi fun _ : Fin n ↦ μ)
      = ∫⁻ x : Fin n → S, ∑ i : Fin n, Measure.dirac (x i) B ∂(Measure.pi fun _ : Fin n ↦ μ) := by
        simp_rw [Measure.finsetSum_apply]
    _ = ∑ i : Fin n, ∫⁻ x : Fin n → S, Measure.dirac (x i) B ∂(Measure.pi fun _ : Fin n ↦ μ) := by
        rw [lintegral_finsetSum]
        intro i _
        exact ((Measure.measurable_coe hB).comp Measure.measurable_dirac).comp (measurable_pi_apply i)
    _ = ∑ i : Fin n, μ B := by simp_rw [hterm]
    _ = (n : ℝ≥0∞) • μ B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]

private lemma bind_mixedBinomialLaw {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] (m : Measure ℕ) :
    (mixedBinomialLaw μ m).bind id = (∫⁻ n, (n : ℝ≥0∞) ∂m) • μ := by
  have hmeas : Measurable (fun n : ℕ ↦ binomialProcessLaw μ n) := measurable_of_countable _
  rw [mixedBinomialLaw, Measure.bind_bind hmeas.aemeasurable measurable_id.aemeasurable]
  have hcongr : (fun n : ℕ ↦ (binomialProcessLaw μ n).bind id) = fun n : ℕ ↦ (n : ℝ≥0∞) • μ := by
    funext n
    exact bind_binomialProcessLaw n
  rw [hcongr]
  ext B hB
  rw [Measure.bind_apply hB (measurable_of_countable _).aemeasurable]
  simp_rw [Measure.smul_apply, smul_eq_mul]
  rw [lintegral_mul_const _ (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞)))]

/-- [kallenberg2021], Theorem 31.10: for a mixed Poisson process with base measure `lam` and mixing
variable `α`, the intensity is `E ξ = (E α) • lam`, where `E α` may be infinite. -/
theorem bind_eq_smul_of_isMixedPoissonProcess [Bornology S] [LocalizedSpace S] {α : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ lam α P) :
    P.bind ξ = (∫⁻ ω, (α ω : ℝ≥0∞) ∂P) • lam := by
  rw [bind_eq_intensity_mixedPoissonLaw hξ]
  rw [lintegral_map measurable_coe_nnreal_ennreal hξ.measurable_mixing]

/-- [kallenberg2021], Theorem 31.10: for a mixed Poisson process with base measure `lam` and mixing
variable `α`, the measure `lam` is supporting iff `lam = 0` or `E α > 0`. -/
theorem isSupportingMeasure_iff_of_isMixedPoissonProcess [Bornology S] [LocalizedSpace S] {α : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ lam α P) :
    IsSupportingMeasure lam ξ P ↔ lam = 0 ∨ 0 < ∫⁻ ω, (α ω : ℝ≥0∞) ∂P := by
  have hσ : SigmaFinite lam :=
    @Measure.sigmaFinite_of_isBoundedlyFinite S _ _ _ lam hξ.isBoundedlyFinite
  have h := isSupportingMeasure_iff_of_bind_eq_smul (∫⁻ ω, (α ω : ℝ≥0∞) ∂P) hσ
    (bind_eq_smul_of_isMixedPoissonProcess hξ)
  rw [h, pos_iff_ne_zero]

/-- A check for [kallenberg2021], Theorem 31.10: the base measure of a mixed Poisson process need
not be supporting. On `Unit`, the Dirac base measure with zero mixing variable gives the zero
process. -/
theorem exists_isMixedPoissonProcess_and_not_isSupportingMeasure :
    ∃ (lam : Measure Unit) (ξ : Unit → Measure Unit), IsFiniteMeasure lam ∧ lam ≠ 0 ∧
      IsMixedPoissonProcess ξ lam (fun _ ↦ 0) (Measure.dirac ()) ∧ ¬ IsSupportingMeasure lam ξ (Measure.dirac ()) := by
  refine ⟨Measure.dirac (), fun _ ↦ 0, inferInstance, Measure.dirac_ne_zero, ?_, ?_⟩
  · exact (Kallenberg.Internal.PointProcesses.isMixed_of_ae_eq_zero (P := Measure.dirac ())
      (ξ := fun _ : Unit ↦ 0) measurable_const (ae_of_all _ fun _ ↦ rfl)).2 (Measure.dirac ()) (by infer_instance)
  · intro h
    have h0 : ((Measure.dirac ()).bind (fun _ : Unit ↦ (0 : Measure Unit))) Set.univ = 0 := by simp
    have h1 := h.absolutelyContinuous (s := Set.univ) h0
    simp at h1

/-- [kallenberg2021], Theorem 31.10: for a mixed binomial process based on `lam / ‖lam‖` with number
of points `N`, the intensity is `E ξ = (E N / ‖lam‖) • lam`, where `E N` may be infinite. -/
theorem bind_eq_smul_of_isMixedBinomialProcess {N : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ ((lam Set.univ)⁻¹ • lam) N P) :
    P.bind ξ = ((∫⁻ ω, (N ω : ℝ≥0∞) ∂P) / lam Set.univ) • lam := by
  let μ := (lam Set.univ)⁻¹ • lam
  have hμ : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  calc
    P.bind ξ = (P.map ξ).bind id := by
      rw [Measure.bind_map hξ.measurable.aemeasurable measurable_id.aemeasurable]
      rfl
    _ = (mixedBinomialLaw μ (P.map N)).bind id := by rw [map_eq_mixedBinomialLaw hξ]
    _ = (∫⁻ n, (n : ℝ≥0∞) ∂(P.map N)) • μ := bind_mixedBinomialLaw (P.map N)
    _ = (∫⁻ ω, (N ω : ℝ≥0∞) ∂P) • ((lam Set.univ)⁻¹ • lam) := by
      rw [lintegral_map (measurable_of_countable _) hξ.measurable_mixing]
    _ = ((∫⁻ ω, (N ω : ℝ≥0∞) ∂P) / lam Set.univ) • lam := by
      rw [smul_smul, ENNReal.div_eq_inv_mul, mul_comm]

/-- [kallenberg2021], Theorem 31.10: for a mixed binomial process based on `lam / ‖lam‖` with number
of points `N`, the measure `lam` is supporting iff `E N > 0`. -/
theorem isSupportingMeasure_iff_of_isMixedBinomialProcess {N : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ ((lam Set.univ)⁻¹ • lam) N P) :
    IsSupportingMeasure lam ξ P ↔ 0 < ∫⁻ ω, (N ω : ℝ≥0∞) ∂P := by
  have hprob : (lam Set.univ)⁻¹ * lam Set.univ = 1 := by
    simpa [Measure.smul_apply, smul_eq_mul] using (hξ.isProbabilityMeasure).measure_univ
  have hL_ne_zero : lam Set.univ ≠ 0 := by
    intro hL
    simp [hL] at hprob
  have hL_ne_top : lam Set.univ ≠ ∞ := by
    intro hL
    simp [hL] at hprob
  have hfin : IsFiniteMeasure lam := ⟨by simpa using hL_ne_top.lt_top⟩
  have hσ : SigmaFinite lam := @IsFiniteMeasure.toSigmaFinite S _ lam hfin
  have h := isSupportingMeasure_iff_of_bind_eq_smul ((∫⁻ ω, (N ω : ℝ≥0∞) ∂P) / lam Set.univ) hσ
    (bind_eq_smul_of_isMixedBinomialProcess hξ)
  rw [h]
  have hlam_ne_zero : lam ≠ 0 := fun h0 => hL_ne_zero (by rw [h0]; rfl)
  rw [or_iff_right hlam_ne_zero, ← pos_iff_ne_zero, ENNReal.div_pos_iff]
  constructor
  · intro hd
    exact pos_iff_ne_zero.mpr hd.1
  · intro hd
    exact ⟨hd.ne', hL_ne_top⟩

/-- A check for [kallenberg2021], Theorem 31.10: the base measure of a mixed binomial process
need not be supporting.
On `Unit`, the Dirac base measure with zero number of points gives the zero process. -/
theorem exists_isMixedBinomialProcess_and_not_isSupportingMeasure :
    ∃ (lam : Measure Unit) (ξ : Unit → Measure Unit), IsFiniteMeasure lam ∧ lam ≠ 0 ∧
      IsMixedBinomialProcess ξ ((lam Set.univ)⁻¹ • lam) (fun _ ↦ 0) (Measure.dirac ()) ∧
        ¬ IsSupportingMeasure lam ξ (Measure.dirac ()) := by
  refine ⟨Measure.dirac (), fun _ ↦ 0, inferInstance, Measure.dirac_ne_zero, ?_, ?_⟩
  · have h := (Kallenberg.Internal.PointProcesses.isMixed_of_ae_eq_zero (P := Measure.dirac ())
        (ξ := fun _ : Unit ↦ 0) measurable_const (ae_of_all _ fun _ ↦ rfl)).1 (Measure.dirac ()) (by infer_instance)
    simpa using h
  · intro h
    have h0 : ((Measure.dirac ()).bind (fun _ : Unit ↦ (0 : Measure Unit))) Set.univ = 0 := by simp
    have h1 := h.absolutelyContinuous (s := Set.univ) h0
    simp at h1

end Kallenberg.Internal.PalmMeasures
