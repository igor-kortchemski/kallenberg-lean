/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Content
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.PartitionOfUnity
public import Kallenberg.Measure.PositiveFunctional

/-! # Extension and decomposition of measures

[kallenberg2021], Chapter 2.

Statements of Chapter 2 that follow from Mathlib by a short argument. -/

public section

open scoped ENNReal NNReal CompactlySupported
open Set Filter MeasureTheory
open MeasureTheory MeasureTheory.Measure

namespace Kallenberg

/-- [kallenberg2021], Theorem 2.1.
The measurable sets are Mathlib's `m.caratheodory` σ-algebra. -/
theorem caratheodory_restriction {α : Type*} (m : OuterMeasure α) :
    letI : MeasurableSpace α := m.caratheodory
    ∃ μ : Measure α, ∀ s, MeasurableSet s → μ s = m s := by
  let : MeasurableSpace α := m.caratheodory
  exact ⟨m.toMeasure le_rfl, fun _ hs ↦ MeasureTheory.toMeasure_apply m le_rfl hs⟩

/-- [kallenberg2021], Theorem 2.2.
The book's real interval length is coerced to `ℝ≥0∞` by `ENNReal.ofReal`. -/
theorem exists_unique_lebesgue_measure :
    ∃! μ : Measure ℝ, ∀ a b : ℝ, a ≤ b → μ (Icc a b) = ENNReal.ofReal (b - a) := by
  refine ⟨volume, fun _ _ _ ↦ Real.volume_Icc, ?_⟩
  intro μ hμ
  let : IsLocallyFiniteMeasure μ := ⟨fun x ↦ ⟨Icc (x - 1) (x + 1),
    Icc_mem_nhds (by linarith) (by linarith), by
      rw [hμ (x - 1) (x + 1) (by linarith)]
      exact ENNReal.ofReal_lt_top⟩⟩
  exact Measure.ext_of_Icc μ volume fun a b hab ↦ by rw [hμ a b hab, Real.volume_Icc]

/-- [kallenberg2021], Theorem 2.5.
Finite additivity and countable subadditivity on the book's semiring are bundled as
an `AddContent` with `IsSigmaSubadditive`. -/
theorem addContent_extension {α : Type*} {C : Set (Set α)}
    (hC : IsSetSemiring C) (m : AddContent ℝ≥0∞ C) (hm : m.IsSigmaSubadditive) :
    ∃ μ : @Measure α (MeasurableSpace.generateFrom C), ∀ s ∈ C, μ s = m s := by
  let : MeasurableSpace α := MeasurableSpace.generateFrom C
  exact ⟨m.measure hC le_rfl hm, fun s hs ↦ m.measure_eq hC rfl hm hs⟩

/-- [kallenberg2021], Corollary 2.9(i).
Mathlib's complete lattice supplies the book's greatest lower and least upper measures. -/
theorem measure_inf_sup_order {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) :
    μ ⊓ ν ≤ μ ∧ μ ⊓ ν ≤ ν ∧ μ ≤ μ ⊔ ν ∧ ν ≤ μ ⊔ ν ∧
      (∀ ξ : Measure α, ξ ≤ μ → ξ ≤ ν → ξ ≤ μ ⊓ ν) ∧
      (∀ ξ : Measure α, μ ≤ ξ → ν ≤ ξ → μ ⊔ ν ≤ ξ) := by
  exact ⟨inf_le_left, inf_le_right, le_sup_left, le_sup_right,
    fun _ hμ hν ↦ le_inf hμ hν, fun _ hμ hν ↦ sup_le hμ hν⟩

/-- [kallenberg2021], Theorem 2.10.
The book's `f · μ` is `μ.withDensity f` with `f : α → ℝ≥0∞`; nonnegativity is
therefore built into the density type. Uniqueness is stated among all absolutely
continuous/singular decompositions, the canonical density is measurable, and every
measurable density of the absolutely continuous part agrees with it `μ`-a.e. -/
theorem lebesgue_decomposition_unique {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    ν = μ.withDensity (ν.rnDeriv μ) + ν.singularPart μ ∧
      Measurable (ν.rnDeriv μ) ∧ μ.withDensity (ν.rnDeriv μ) ≪ μ ∧ ν.singularPart μ ⟂ₘ μ ∧
      ∀ (νa νs : Measure α), νa ≪ μ → νs ⟂ₘ μ → ν = νa + νs →
        νa = μ.withDensity (ν.rnDeriv μ) ∧ νs = ν.singularPart μ ∧
          νa.rnDeriv μ =ᵐ[μ] ν.rnDeriv μ ∧
          ∀ f : α → ℝ≥0∞, Measurable f → νa = μ.withDensity f → f =ᵐ[μ] ν.rnDeriv μ := by
  refine ⟨(ν.rnDeriv_add_singularPart μ).symm, Measure.measurable_rnDeriv _ _,
    withDensity_absolutelyContinuous μ _, mutuallySingular_singularPart ν μ, ?_⟩
  intro νa νs hac hsing hsum
  have hle : νa ≤ ν := by rw [hsum]; exact Measure.le_add_right le_rfl
  let : SigmaFinite νa := Measure.sigmaFinite_of_le ν hle
  have hwd : μ.withDensity (νa.rnDeriv μ) = νa := Measure.withDensity_rnDeriv_eq νa μ hac
  have hsum' : ν = νs + μ.withDensity (νa.rnDeriv μ) := by
    rw [hwd, hsum, add_comm]
  have hmrn : Measurable (νa.rnDeriv μ) := Measure.measurable_rnDeriv _ _
  have hs := Measure.eq_singularPart hmrn hsing hsum'
  have ha := Measure.eq_withDensity_rnDeriv hmrn hsing hsum'
  have hden := Measure.eq_rnDeriv hmrn hsing hsum'
  refine ⟨hwd.symm.trans ha, hs, hden, fun f hf hfa ↦ ?_⟩
  have hsum'' : ν = νs + μ.withDensity f := by rw [← hfa, hsum, add_comm]
  exact Measure.eq_rnDeriv hf hsing hsum''

/-- [kallenberg2021], Lemma 2.11.
The density functions are `ℝ≥0∞`-valued, and their pointwise supremum is `iSup`. -/
theorem withDensity_le_iff_iSup {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (f : ℕ → α → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    (∀ n, μ.withDensity (f n) ≤ ν) ↔ μ.withDensity (⨆ n, f n) ≤ ν := by
  constructor
  · intro h
    have hle : ∀ n, f n ∈ Measure.LebesgueDecomposition.measurableLE μ ν := by
      intro n
      refine ⟨hf n, fun A hA ↦ ?_⟩
      rw [← MeasureTheory.withDensity_apply _ hA]
      exact (h n) A
    refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [MeasureTheory.withDensity_apply _ hA]
    have heq : (⨆ n, f n) = fun x ↦ ⨆ n, ⨆ (k : ℕ) (_ : k ≤ n), f k x := by
      funext x
      rw [iSup_apply]
      apply le_antisymm
      · exact iSup_le fun n ↦ le_iSup_of_le n <|
          le_iSup_of_le n <| le_iSup_of_le le_rfl (le_refl (f n x))
      · exact iSup_le fun n ↦ iSup_le fun k ↦ iSup_le fun _ ↦ le_iSup (fun k ↦ f k x) k
    rw [heq]
    exact (lintegral_iSup
      (fun n ↦ (Measure.LebesgueDecomposition.iSup_mem_measurableLE f hle n).1)
      (Measure.LebesgueDecomposition.iSup_monotone f)).le.trans <|
        iSup_le fun n ↦ (Measure.LebesgueDecomposition.iSup_mem_measurableLE f hle n).2 A hA
  · intro h n
    rw [show (⨆ n, f n) = (fun x ↦ ⨆ n, f n x) by ext; simp] at h
    apply (withDensity_mono <| ae_of_all _ fun x ↦ le_iSup (fun n ↦ f n x) n).trans
    simpa only [iSup_apply] using h

/-- [kallenberg2021], Lemma 2.12.
The positive multiple of a bounded measure is converted into an `ℝ≥0∞` density. -/
theorem exists_positive_density_of_not_mutuallySingular
    {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ¬ μ ⟂ₘ ν) :
    ∃ f : α → ℝ≥0∞, Measurable f ∧ 0 < ∫⁻ x, f x ∂μ ∧ μ.withDensity f ≤ ν := by
  obtain ⟨ε, hε, E, hE, hμE, hbound⟩ := Measure.exists_positive_of_not_mutuallySingular ν μ (fun hs ↦ h hs.symm)
  refine ⟨E.indicator fun _ ↦ (ε : ℝ≥0∞), measurable_const.indicator hE, ?_, ?_⟩
  · rw [lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_pos (ENNReal.coe_pos.mpr hε).ne' hμE.ne'
  · refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [MeasureTheory.withDensity_apply _ hA, lintegral_indicator hE, lintegral_const]
    calc
      (ε : ℝ≥0∞) * ((μ.restrict A).restrict E) univ = (ε : ℝ≥0∞) * μ (A ∩ E) := by
        simp [Measure.restrict_apply hE, inter_comm]
      _ ≤ ν (A ∩ E) := hbound A hA
      _ ≤ ν A := measure_mono inter_subset_left

/-- [kallenberg2021], Corollary 2.13.
The pushforward `μ ∘ f⁻¹` is `μ.map f`, and `μ'` has density `ν.rnDeriv (μ.map f)`
composed with `f`. -/
theorem exists_submeasure_with_map {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : α → β) (hf : Measurable f)
    (hν : ν ≤ μ.map f) :
    ∃ μ' : Measure α, μ' ≤ μ ∧ μ'.map f = ν := by
  let g := ν.rnDeriv (μ.map f)
  have hg_meas : Measurable g := Measure.measurable_rnDeriv _ _
  have hg : g ∘ f ≤ᵐ[μ] 1 := by
    apply (ae_map_iff hf.aemeasurable (measurableSet_le hg_meas measurable_const)).mp
    exact Measure.rnDeriv_le_one_of_le hν
  refine ⟨μ.withDensity (g ∘ f), ?_, ?_⟩
  · exact (withDensity_mono hg).trans_eq withDensity_one
  · ext A hA
    rw [Measure.map_apply hf hA, MeasureTheory.withDensity_apply _ (hf hA)]
    calc
      (∫⁻ x in f ⁻¹' A, g (f x) ∂μ) = ∫⁻ y in A, g y ∂(μ.map f) := by
        rw [← lintegral_map (by fun_prop) hf, Measure.restrict_map hf hA]
      _ = (μ.map f).withDensity g A := (MeasureTheory.withDensity_apply _ hA).symm
      _ = ν A := by rw [Measure.withDensity_rnDeriv_eq ν (μ.map f) (absolutelyContinuous_of_le hν)]

/-- [kallenberg2021], Theorem 2.25. The book's additive functional is promoted to
an `ℝ≥0`-linear map by `NNRealRMK.exists_linearMap_of_additive`; `NNRealRMK.rieszMeasure`
then supplies the regular representing measure. -/
theorem riesz_representation {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (Λ : C_c(X, ℝ≥0) → ℝ≥0)
    (hΛ : ∀ f g, Λ (f + g) = Λ f + Λ g) :
    ∃ μ : Measure X, μ.Regular ∧
      (∀ f : C_c(X, ℝ≥0), ∫ x, (f x : ℝ) ∂μ = Λ f) ∧
      ∀ ν : Measure X, IsLocallyFiniteMeasure ν →
        (∀ f : C_c(X, ℝ≥0), ∫ x, (f x : ℝ) ∂ν = Λ f) → ν = μ := by
  obtain ⟨L, hL⟩ := NNRealRMK.exists_linearMap_of_additive Λ hΛ
  refine ⟨NNRealRMK.rieszMeasure L, inferInstance, ?_, ?_⟩
  · intro f
    rw [NNRealRMK.integral_rieszMeasure, hL]
  · intro ν hνfin hν
    let := hνfin
    let : ν.Regular := inferInstance
    exact Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f ↦
      (hν f).trans ((by rw [NNRealRMK.integral_rieszMeasure, hL]) :
        (∫ x, (f x : ℝ) ∂(NNRealRMK.rieszMeasure L)) = Λ f).symm

end Kallenberg
