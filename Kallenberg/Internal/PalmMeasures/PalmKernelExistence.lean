/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.PalmKernelBasic
public import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
public import Kallenberg.Internal.Measure.InvariantDisintegration

/-! # Existence and uniqueness of Palm kernels

Proof of Theorem 31.1 (i) and (ii) of [kallenberg2021], stated in
`Kallenberg.PalmMeasures.StationaryDisintegration`, by disintegration of the Campbell measure. The
other lemmas say that a Palm kernel is almost everywhere unique, that it makes the Campbell measure
σ-finite, that its supporting measure dominates the intensity, and that a measurable image of a Palm
kernel is a Palm kernel of the image of the mark. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S] [Bornology S]
  [LocalizedSpace S] [MeasurableSpace T] [StandardBorelSpace T] {ξ : Ω → Measure S} {η : Ω → T}

/-- [kallenberg2021], Theorem 31.1 (i): if the Campbell measure `C_{ξ,η}` is σ-finite, there are a
supporting measure `ν` of `ξ` and a Palm kernel of `η` with respect to `ξ`, for `ν`. Only `T` must
be a Borel space. -/
theorem exists_isSupportingMeasure_and_isPalmKernel (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    [SigmaFinite (campbellMeasure ξ η P)] :
    ∃ (ν : Measure S) (κ : Kernel S T), IsSupportingMeasure ν ξ P ∧ IsPalmKernel κ ν ξ η P := by
  obtain ⟨ν, κ, hνσ, ⟨hνC, hCν⟩, hκs, hκj, hCeq⟩ :=
    Measure.exists_isJointlySigmaFinite_eq_compProd (campbellMeasure ξ η P)
  have hfst : (campbellMeasure ξ η P).fst = P.bind ξ := fst_campbellMeasure hξ hη
  refine ⟨ν, κ, ⟨hνσ, ?_, ?_⟩, ⟨hνσ, hκs, hκj, hCeq⟩⟩
  · rwa [hfst] at hνC
  · rwa [hfst] at hCν

/-- [kallenberg2021], Theorem 31.1 (ii): if the intensity `E ξ` is σ-finite, there is a Palm kernel
of `η` for the measure `E ξ` that is a probability kernel. The Campbell measure is then σ-finite. -/
theorem exists_isMarkovKernel_and_isPalmKernel_intensity [Nonempty T] (hξ : IsRandomMeasure ξ P)
    (hη : Measurable η) [SigmaFinite (P.bind ξ)] :
    ∃ κ : Kernel S T, IsMarkovKernel κ ∧ IsPalmKernel κ (P.bind ξ) ξ η P := by
  have hfst : (campbellMeasure ξ η P).fst = P.bind ξ := fst_campbellMeasure hξ hη
  have : SigmaFinite (campbellMeasure ξ η P).fst := by
    rw [hfst]
    infer_instance
  have : SigmaFinite (campbellMeasure ξ η P) :=
    SigmaFinite.of_map (campbellMeasure ξ η P) measurable_fst.aemeasurable (by
      simpa [Measure.fst] using (inferInstance : SigmaFinite (campbellMeasure ξ η P).fst))
  obtain ⟨κ, hκm, hκC⟩ :=
    Measure.exists_isMarkovKernel_fst_compProd_eq (campbellMeasure ξ η P) (Or.inl ‹Nonempty T›)
  have hκj := isJointlySigmaFinite_of_isMarkovKernel κ
  have hCeq : campbellMeasure ξ η P = P.bind ξ ⊗ₘ κ := by
    simpa [hfst] using hκC.symm
  exact ⟨κ, hκm, ⟨inferInstance, inferInstance, hκj, hCeq⟩⟩

/-- Step for Theorem 31.1 of [kallenberg2021]: if the Campbell measure is σ-finite, there is a Palm
kernel of `η` for every σ-finite measure `ν` that dominates the intensity `E ξ`. The null sets of
`ν` and `E ξ` need not be the same. -/
theorem exists_isPalmKernel_of_absolutelyContinuous (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (ν : Measure S) [SigmaFinite ν] (hν : P.bind ξ ≪ ν) [SigmaFinite (campbellMeasure ξ η P)] :
    ∃ κ : Kernel S T, IsPalmKernel κ ν ξ η P := by
  have hfst : (campbellMeasure ξ η P).fst ≪ ν := by
    rwa [fst_campbellMeasure hξ hη]
  obtain ⟨κ, hκs, hκj, hCeq⟩ :=
    Kallenberg.Internal.Measure.exists_compProd_eq_of_fst_ac (campbellMeasure ξ η P) ν hfst
  exact ⟨κ, ⟨inferInstance, hκs, hκj, hCeq⟩⟩

omit [Bornology S] [LocalizedSpace S] [StandardBorelSpace T] in
/-- The composition product of a σ-finite measure with an s-finite, jointly σ-finite kernel is
σ-finite. Used for the Campbell measure of a Palm kernel. -/
theorem sigmaFinite_compProd_of_isJointlySigmaFinite (ν : Measure S) [SigmaFinite ν]
    (κ : Kernel S T) [IsSFiniteKernel κ] (hκ : Kernel.IsJointlySigmaFinite κ) :
    SigmaFinite (ν ⊗ₘ κ) := by
  obtain ⟨f, hfm, hfpos, hfint⟩ :=
    (Kernel.isJointlySigmaFinite_iff_exists_pos_normalizing_density κ).1 hκ
  obtain ⟨w, hwpos, hwm, hwint⟩ :=
    exists_pos_lintegral_lt_of_sigmaFinite ν one_ne_zero
  let F : S × T → ℝ≥0∞ := fun p => (w p.1 : ℝ≥0∞) * f p
  have hFm : Measurable F :=
    (measurable_coe_nnreal_ennreal.comp (hwm.comp measurable_fst)).mul hfm
  have hFpos : ∀ p, 0 < F p := fun p =>
    ENNReal.mul_pos (by exact_mod_cast (hwpos p.1).ne') (hfpos p).ne'
  refine sigmaFinite_of_exists_pos_lintegral_lt_top (ν ⊗ₘ κ) F hFm hFpos ?_
  rw [Measure.lintegral_compProd hFm]
  refine lt_of_le_of_lt (lintegral_mono fun s => ?_) (hwint.trans ENNReal.one_lt_top)
  calc
    ∫⁻ t, (w s : ℝ≥0∞) * f (s, t) ∂(κ s)
        = (w s : ℝ≥0∞) * ∫⁻ t, f (s, t) ∂(κ s) := by
          have hf_s : Measurable fun t : T => f (s, t) := hfm.comp measurable_prodMk_left
          rw [lintegral_const_mul _ hf_s]
    _ ≤ (w s : ℝ≥0∞) * 1 := by
          gcongr
          rw [hfint s]
          split_ifs <;> simp
    _ = (w s : ℝ≥0∞) := mul_one _

omit [Bornology S] [LocalizedSpace S] [StandardBorelSpace T] in
/-- A Palm kernel makes the Campbell measure σ-finite, by
`sigmaFinite_compProd_of_isJointlySigmaFinite`. -/
theorem sigmaFinite_campbellMeasure_of_isPalmKernel {κ : Kernel S T} {ν : Measure S}
    (hκ : IsPalmKernel κ ν ξ η P) : SigmaFinite (campbellMeasure ξ η P) := by
  have : SigmaFinite ν := hκ.sigmaFinite
  have : IsSFiniteKernel κ := hκ.isSFiniteKernel
  rw [hκ.campbellMeasure_eq]
  exact sigmaFinite_compProd_of_isJointlySigmaFinite ν κ hκ.isJointlySigmaFinite

omit [Bornology S] [LocalizedSpace S] in
/-- Two Palm kernels of the same marked random measure for the same supporting measure agree
almost everywhere, by uniqueness of disintegration (see [kallenberg2021], Theorem 3.4). -/
theorem ae_eq_of_isPalmKernel {κ κ' : Kernel S T} {ν : Measure S}
    (hκ : IsPalmKernel κ ν ξ η P) (hκ' : IsPalmKernel κ' ν ξ η P) :
    ∀ᵐ s ∂ν, κ s = κ' s := by
  have : SigmaFinite ν := hκ.sigmaFinite
  have : IsSFiniteKernel κ := hκ.isSFiniteKernel
  have : IsSFiniteKernel κ' := hκ'.isSFiniteKernel
  have hC : ν ⊗ₘ κ = ν ⊗ₘ κ' := by
    rw [← hκ.campbellMeasure_eq, hκ'.campbellMeasure_eq]
  exact Kallenberg.Internal.Measure.ae_eq_of_compProd_eq_of_isSFiniteKernel hC

omit [StandardBorelSpace T] in
/-- A Palm kernel implies that the intensity of the underlying random measure is absolutely
continuous with respect to its supporting measure. -/
theorem absolutelyContinuous_intensity_of_isPalmKernel (hξ : IsRandomMeasure ξ P)
    (hη : Measurable η) {κ : Kernel S T} {ν : Measure S} (hκ : IsPalmKernel κ ν ξ η P) :
    P.bind ξ ≪ ν := by
  have : SigmaFinite ν := hκ.sigmaFinite
  have : IsSFiniteKernel κ := hκ.isSFiniteKernel
  have hfst : (ν ⊗ₘ κ).fst = ν.withDensity fun s => κ s Set.univ := by
    ext A hA
    rw [Measure.fst, Measure.map_apply measurable_fst hA,
      show Prod.fst ⁻¹' A = A ×ˢ Set.univ by ext x; simp,
      Measure.compProd_apply_prod hA MeasurableSet.univ, withDensity_apply _ hA]
  rw [← fst_campbellMeasure hξ hη, hκ.campbellMeasure_eq, hfst]
  exact withDensity_absolutelyContinuous ν fun s => κ s Set.univ

omit [StandardBorelSpace T] in
/-- A measurable image of a Palm kernel is again a Palm kernel for the image of the mark, when
the image kernel is jointly σ-finite. -/
theorem isPalmKernel_map (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    {κ : Kernel S T} {ν : Measure S} (hκ : IsPalmKernel κ ν ξ η P)
    {U : Type*} [MeasurableSpace U] {g : T → U} (hg : Measurable g)
    (hκmap : Kernel.IsJointlySigmaFinite (κ.map g)) :
    IsPalmKernel (κ.map g) ν ξ (g ∘ η) P := by
  have : SigmaFinite ν := hκ.sigmaFinite
  have : IsSFiniteKernel κ := hκ.isSFiniteKernel
  refine ⟨hκ.sigmaFinite, inferInstance, hκmap, ?_⟩
  rw [← map_campbellMeasure_prodMk hξ hη (g := g) hg, hκ.campbellMeasure_eq]
  exact (Measure.compProd_map (μ := ν) (κ := κ) hg).symm

end Kallenberg.Internal.PalmMeasures
