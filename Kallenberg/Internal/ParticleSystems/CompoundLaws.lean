/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsNullArrays
public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.PoissonKernelExistence
-- `import all` for the private `isPoissonProcess_id_of_isPoissonProcess`, `poissonProcessLaw`,
-- `isPoissonProcess_poissonProcessLaw`
import all Kallenberg.Internal.PointProcesses.PoissonKernelExistence
-- `import all` for the private `RowLaplace.integral_expNeg_mem_Icc`
import all Kallenberg.Internal.ParticleSystems.RowLaplace
import Kallenberg.Internal.LimitTheorems.PoissonConvergence
import Kallenberg.PointProcesses.DoublePoissonIntegrals
import Kallenberg.Internal.PointProcesses.ExpNeg
import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
import Kallenberg.Internal.PointProcesses.PoissonLaw
import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.HasLaw

/-! # Auxiliary results: Poisson superposition and its Laplace formula

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ArrayLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

/-- The zero measure is measurable in the space of measures. -/
private lemma measurableSet_singleton_zero_measure {S : Type*} [MeasurableSpace S] :
    MeasurableSet ({0} : Set (Measure S)) := by
  have hpre : ({0} : Set (Measure S)) =
      (fun μ : Measure S ↦ μ Set.univ) ⁻¹' ({0} : Set ℝ≥0∞) := by
    ext μ
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro rfl
      simp
    · intro hμ
      ext s hs
      have hle : μ s ≤ μ Set.univ := measure_mono (Set.subset_univ s)
      rw [hμ] at hle
      exact le_antisymm hle zero_le
  rw [hpre]
  exact (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton (0 : ℝ≥0∞))

/-- Restricting the measure on measures to nonzero measures does not change the join. -/
private lemma join_restrict_compl_zero {S : Type*} [MeasurableSpace S] (m : Measure (Measure S)) :
    (m.restrict ({0} : Set (Measure S))ᶜ).join = m.join := by
  ext s hs
  rw [Measure.join_apply hs, Measure.join_apply hs]
  calc
    ∫⁻ μ, μ s ∂(m.restrict ({0} : Set (Measure S))ᶜ)
        = ∫⁻ μ in ({0} : Set (Measure S))ᶜ, μ s ∂m := rfl
    _ = ∫⁻ μ, μ s ∂m := by
      refine setLIntegral_eq_of_support_subset ?_
      intro μ hμ
      simp only [Function.mem_support] at hμ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h0
      subst h0
      simp at hμ

/-- A function of the measure that vanishes at zero has the same integral against a measure and its
restriction to nonzero measures. -/
private lemma lintegral_restrict_compl_zero {S : Type*} [MeasurableSpace S]
    (Λ : Measure (Measure S)) {g : Measure S → ℝ≥0∞} (hg : g 0 = 0) :
    ∫⁻ μ, g μ ∂(Λ.restrict ({0} : Set (Measure S))ᶜ) = ∫⁻ μ, g μ ∂Λ := by
  have hsupp : Function.support g ⊆ ({0} : Set (Measure S))ᶜ := by
    intro μ hμ
    simp only [Function.mem_support] at hμ
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h0
    subst h0
    exact hμ hg
  exact setLIntegral_eq_of_support_subset (μ := Λ) hsupp

namespace CompoundLaws

/-- For a Poisson process `X` with intensity `μ`, the Laplace transform of `X f` is
`exp (-∫ (1 - e^{-f}) dμ)`, for a measurable `f : S → [0, ∞]`. -/
theorem poissonLaplace {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    {X : Ω → Measure S} {μ : Measure S} (h : IsPoissonProcess X μ P) {f : S → ℝ≥0∞}
    (hf : Measurable f) :
    (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂X ω) ∂P) =
      ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by
  have : IsProbabilityMeasure P := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess h
  have hg : Measurable fun ω ↦ ∫⁻ s, f s ∂X ω :=
    (Measure.measurable_lintegral hf).comp h.measurable
  have h1 := Kallenberg.lintegral_oneSubExpNeg_poisson h hf
  have h2 := Kallenberg.Internal.VagueConvergence.lintegral_oneSubExpNeg_eq_ofReal_one_sub_integral
    (P := P) hg
  have h3 : ENNReal.ofReal (1 - ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂X ω) ∂P) =
      ENNReal.oneSubExpNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by
    rw [← h2, h1]
  rw [Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal] at h3
  have hL_mem := RowLaplace.integral_expNeg_mem_Icc (P := P) (fun ω ↦ ∫⁻ s, f s ∂X ω)
  have hA_le : ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) ≤ 1 :=
    Kallenberg.Internal.PointProcesses.expNeg_le_one _
  have h4 : 1 - ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂X ω) ∂P =
      1 - ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) :=
    (ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.mpr hL_mem.2) (sub_nonneg.mpr hA_le)).mp h3
  linarith

end CompoundLaws

/-- Check of `IsCompoundPoissonRandomMeasure`: if `η` is a Poisson process on the space of the
measures on `S`, with intensity `Λ`, then `∫ μ η(dμ)` is a compound Poisson process with
characteristic measure `Λ`. -/
theorem isCompoundPoissonRandomMeasure_join {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] {η : Ω → Measure (Measure S)} {Λ : Measure (Measure S)}
    (hη : IsPoissonProcess η Λ P) :
    IsCompoundPoissonRandomMeasure (fun ω ↦ (η ω).join) Λ P := by
  classical
  have h0meas : MeasurableSet ({0} : Set (Measure S)) := measurableSet_singleton_zero_measure
  have : IsProbabilityMeasure P := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hη
  let Q : Measure (Measure (Measure S)) :=
    P.map (fun ω ↦ (η ω).restrict ({0} : Set (Measure S))ᶜ)
  refine ⟨Measure.measurable_join.comp hη.measurable, ?_⟩
  refine ⟨Q, ?_, ?_, ?_⟩
  · dsimp [Q]
    infer_instance
  · exact Kallenberg.Internal.PointProcesses.isPoissonProcess_id_of_isPoissonProcess
      (Kallenberg.Internal.PointProcesses.isPoissonProcess_restrict hη h0meas.compl)
  · refine ⟨(Measure.measurable_join.comp hη.measurable).aemeasurable, ?_⟩
    dsimp [Q]
    rw [Measure.map_map Measure.measurable_join
      (Kallenberg.Internal.PointProcesses.isPoissonProcess_restrict hη h0meas.compl).measurable]
    exact Measure.map_congr (Eventually.of_forall fun ω ↦ (join_restrict_compl_zero (η ω)).symm)

/-- Check of `IsCompoundPoissonRandomMeasure`: a compound Poisson process with characteristic
measure `Λ` exists, if `Λ` is σ-finite off the zero measure. The mass at the zero measure is
arbitrary. -/
theorem exists_isCompoundPoissonRandomMeasure {S : Type*} [MeasurableSpace S]
    (Λ : Measure (Measure S)) [SigmaFinite (Λ.restrict ({0} : Set (Measure S))ᶜ)] :
    ∃ Q : Measure (Measure S), IsProbabilityMeasure Q ∧
      IsCompoundPoissonRandomMeasure (fun μ : Measure S ↦ μ) Λ Q := by
  classical
  let Q₀ : Measure (Measure (Measure S)) :=
    Kallenberg.Internal.PointProcesses.poissonProcessLaw (Λ.restrict ({0} : Set (Measure S))ᶜ)
  have hQ₀pois : IsPoissonProcess (fun m : Measure (Measure S) ↦ m)
      (Λ.restrict ({0} : Set (Measure S))ᶜ) Q₀ :=
    Kallenberg.Internal.PointProcesses.isPoissonProcess_poissonProcessLaw (Λ.restrict ({0} : Set (Measure S))ᶜ)
  have hQ₀prob : IsProbabilityMeasure Q₀ :=
    Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hQ₀pois
  have : IsProbabilityMeasure Q₀ := hQ₀prob
  let Q : Measure (Measure S) := Q₀.map Measure.join
  have hQprob : IsProbabilityMeasure Q := by
    dsimp [Q]
    infer_instance
  refine ⟨Q, hQprob, measurable_id, ?_⟩
  exact ⟨Q₀, hQ₀prob, hQ₀pois, HasLaw.id⟩

/-- Check of `IsCompoundPoissonRandomMeasure`: its Laplace transform is
`E e^{-ζ f} = exp (-∫ (1 - e^{-μ f}) Λ(dμ))`, for measurable functions `f` with values in `[0, ∞]`.
The integral on the right may be infinite; then both sides are `0`. The zero measure does not
contribute. -/
theorem integral_expNeg_of_isCompoundPoissonRandomMeasure {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace S] {ζ : Ω → Measure S} {Λ : Measure (Measure S)}
    (hζ : IsCompoundPoissonRandomMeasure ζ Λ P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P =
      ENNReal.expNeg (∫⁻ μ, ENNReal.ofReal (1 - ENNReal.expNeg (∫⁻ s, f s ∂μ)) ∂Λ) := by
  classical
  obtain ⟨Q, hQprob, hQpois, hlaw⟩ := hζ.exists_isPoissonProcess
  have : IsProbabilityMeasure Q := hQprob
  have : IsProbabilityMeasure P := hlaw.isProbabilityMeasure
  let h : Measure S → ℝ≥0∞ := fun μ ↦ ∫⁻ s, f s ∂μ
  have hh : Measurable h := Measure.measurable_lintegral hf
  let g : Measure S → ℝ := fun μ ↦ ENNReal.expNeg (h μ)
  have hg : Measurable g := Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hh
  have h1 : ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P =
      ∫ μ, g μ ∂(Q.map Measure.join) := by
    have hcomp := hlaw.integral_comp (f := g) hg.aestronglyMeasurable
    simpa [g, h, Function.comp_def] using hcomp
  have h2 : ∫ μ, g μ ∂(Q.map Measure.join) = ∫ η, g (Measure.join η) ∂Q :=
    integral_map Measure.measurable_join.aemeasurable hg.aestronglyMeasurable
  have h3 : ∫ η, g (Measure.join η) ∂Q =
      ∫ η, ENNReal.expNeg (∫⁻ μ, h μ ∂η) ∂Q := by
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    simp only [g, h]
    rw [Measure.lintegral_join hf.aemeasurable]
  have h4 : ∫ η, ENNReal.expNeg (∫⁻ μ, h μ ∂η) ∂Q =
      ENNReal.expNeg (∫⁻ μ, ENNReal.oneSubExpNeg (h μ) ∂
        (Λ.restrict ({0} : Set (Measure S))ᶜ)) :=
    CompoundLaws.poissonLaplace hQpois hh
  have h5 : ∫⁻ μ, ENNReal.oneSubExpNeg (h μ) ∂(Λ.restrict ({0} : Set (Measure S))ᶜ) =
      ∫⁻ μ, ENNReal.ofReal (1 - ENNReal.expNeg (∫⁻ s, f s ∂μ)) ∂Λ := by
    rw [lintegral_restrict_compl_zero Λ
      (by simp [h, Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero])]
    exact lintegral_congr fun μ ↦ Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal (h μ)
  calc
    ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P
        = ∫ μ, g μ ∂(Q.map Measure.join) := h1
    _ = ∫ η, g (Measure.join η) ∂Q := h2
    _ = ∫ η, ENNReal.expNeg (∫⁻ μ, h μ ∂η) ∂Q := h3
    _ = ENNReal.expNeg (∫⁻ μ, ENNReal.oneSubExpNeg (h μ) ∂
          (Λ.restrict ({0} : Set (Measure S))ᶜ)) := h4
    _ = ENNReal.expNeg (∫⁻ μ, ENNReal.ofReal (1 - ENNReal.expNeg (∫⁻ s, f s ∂μ)) ∂Λ) := by
      rw [h5]

/-- [kallenberg2021], formula (1) of Chapter 30: for a compound Poisson process `ζ` associated with
the random measure `ξ`, `E e^{-ζ f} = exp (E e^{-ξ f} - 1)`. Here `f` is any measurable function
with values in `[0, ∞]`. -/
theorem integral_expNeg_of_isCompoundPoissonRandomMeasure_map {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace S] [IsProbabilityMeasure P] {Ω' : Type*}
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {ξ : Ω → Measure S} (hξ : Measurable ξ)
    {ζ : Ω' → Measure S} (hζ : IsCompoundPoissonRandomMeasure ζ (P.map ξ) P') {f : S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P' =
      Real.exp ((∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) ∂P) - 1) := by
  rw [integral_expNeg_of_isCompoundPoissonRandomMeasure hζ hf]
  let h : Measure S → ℝ≥0∞ := fun μ ↦ ∫⁻ s, f s ∂μ
  have hh : Measurable h := Measure.measurable_lintegral hf
  have hFmeas : Measurable fun μ : Measure S ↦ ENNReal.ofReal (1 - ENNReal.expNeg (h μ)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.sub (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hh))
  have hXmeas : Measurable fun ω ↦ h (ξ ω) := hh.comp hξ
  have hC23 : ∫⁻ ω, ENNReal.oneSubExpNeg (h (ξ ω)) ∂P =
      ENNReal.ofReal (1 - ∫ ω, ENNReal.expNeg (h (ξ ω)) ∂P) :=
    Kallenberg.Internal.VagueConvergence.lintegral_oneSubExpNeg_eq_ofReal_one_sub_integral (P := P) hXmeas
  have hmap : ∫⁻ μ, ENNReal.ofReal (1 - ENNReal.expNeg (h μ)) ∂(P.map ξ) =
      ENNReal.ofReal (1 - ∫ ω, ENNReal.expNeg (h (ξ ω)) ∂P) := by
    rw [lintegral_map hFmeas hξ]
    calc
      ∫⁻ ω, ENNReal.ofReal (1 - ENNReal.expNeg (h (ξ ω))) ∂P
          = ∫⁻ ω, ENNReal.oneSubExpNeg (h (ξ ω)) ∂P := by
            exact lintegral_congr fun ω ↦
              (Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal (h (ξ ω))).symm
      _ = ENNReal.ofReal (1 - ∫ ω, ENNReal.expNeg (h (ξ ω)) ∂P) := hC23
  rw [hmap]
  have hL_le : ∫ ω, ENNReal.expNeg (h (ξ ω)) ∂P ≤ 1 :=
    (RowLaplace.integral_expNeg_mem_Icc (P := P) fun ω ↦ h (ξ ω)).2
  rw [ENNReal.expNeg_ofReal (sub_nonneg.mpr hL_le)]
  congr 1
  ring

namespace CompoundLaws

/-- Check of `IsCompoundPoissonRandomMeasure`: a compound Poisson process with characteristic
measure `Λ` exists, if `Λ` is σ-finite off the zero measure. The mass at the zero measure is
arbitrary. -/
theorem exists_isCompoundPoissonRandomMeasure {S : Type*} [MeasurableSpace S]
    (Λ : Measure (Measure S)) [SigmaFinite (Λ.restrict ({0} : Set (Measure S))ᶜ)] :
    ∃ Q : Measure (Measure S), IsProbabilityMeasure Q ∧
      IsCompoundPoissonRandomMeasure (fun μ : Measure S ↦ μ) Λ Q :=
  _root_.Kallenberg.Internal.ParticleSystems.exists_isCompoundPoissonRandomMeasure Λ

/-- Check of `IsCompoundPoissonRandomMeasure`: its Laplace transform is
`E e^{-ζ f} = exp (-∫ (1 - e^{-μ f}) Λ(dμ))`, for measurable functions `f` with values in `[0, ∞]`.
-/
theorem integral_expNeg_of_isCompoundPoissonRandomMeasure {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace S] {ζ : Ω → Measure S} {Λ : Measure (Measure S)}
    (hζ : IsCompoundPoissonRandomMeasure ζ Λ P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P =
      ENNReal.expNeg (∫⁻ μ, ENNReal.ofReal (1 - ENNReal.expNeg (∫⁻ s, f s ∂μ)) ∂Λ) :=
  _root_.Kallenberg.Internal.ParticleSystems.integral_expNeg_of_isCompoundPoissonRandomMeasure hζ hf

end CompoundLaws

end Kallenberg.Internal.ParticleSystems
