/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

/-! # Auxiliary results: Smooth approximation on process space

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal symmDiff

namespace Kallenberg.Internal.MalliavinCalculus

namespace CylinderDensity

/-- A function on the process space that factors through a finite set of coordinates, with a
strongly measurable factor. -/
private def FinitelyBased {I E : Type*} [TopologicalSpace E] (f : (I → ℝ) → E) : Prop :=
  ∃ (s : Finset I) (φ : (s → ℝ) → E), StronglyMeasurable φ ∧ f = fun z ↦ φ (s.restrict z)

private lemma FinitelyBased.add {I E : Type*} [NormedAddCommGroup E] {f g : (I → ℝ) → E}
    (hf : FinitelyBased f) (hg : FinitelyBased g) : FinitelyBased (f + g) := by
  classical
  obtain ⟨s, φ, hφ, rfl⟩ := hf
  obtain ⟨t, ψ, hψ, rfl⟩ := hg
  refine ⟨s ∪ t, fun x ↦ φ (Finset.restrict₂ (π := fun _ ↦ ℝ) Finset.subset_union_left x) +
    ψ (Finset.restrict₂ (π := fun _ ↦ ℝ) Finset.subset_union_right x), ?_, rfl⟩
  exact (hφ.comp_measurable (Finset.measurable_restrict₂ _)).add
    (hψ.comp_measurable (Finset.measurable_restrict₂ _))

private lemma FinitelyBased.indicator {I E : Type*} [NormedAddCommGroup E] {t : Set (I → ℝ)}
    (ht : t ∈ measurableCylinders (fun _ : I ↦ ℝ)) (c : E) :
    FinitelyBased (t.indicator fun _ ↦ c) := by
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders t).1 ht
  exact ⟨s, S.indicator fun _ ↦ c, stronglyMeasurable_const.indicator hS, rfl⟩

private lemma exists_finitelyBased {I E : Type*} [NormedAddCommGroup E]
    {μ : Measure (I → ℝ)} [IsFiniteMeasure μ] {p : ℝ≥0∞} (ht : p ≠ ∞) {F : (I → ℝ) → E}
    (hF : MemLp F p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : (I → ℝ) → E, eLpNorm (F - g) p μ ≤ ε ∧ FinitelyBased g := by
  refine hF.induction_dense ht FinitelyBased ?_ (fun _ _ hf hg ↦ hf.add hg) hε
  intro c s hs _ δ hδ
  obtain ⟨η, hη, hsmall⟩ := exists_eLpNorm_indicator_le (μ := μ) ht c hδ
  obtain ⟨t, htC, hts⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
    (MeasureTheory.isSetRing_measurableCylinders (α := fun _ : I ↦ ℝ))
    ⟨{univ}, countable_singleton _, 
      singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
    generateFrom_measurableCylinders.symm hs (ENNReal.coe_pos.2 hη)
  refine ⟨t.indicator fun _ ↦ c, ?_, FinitelyBased.indicator htC c⟩
  have htm : MeasurableSet t := .of_mem_measurableCylinders htC
  rw [eLpNorm_indicator_sub_indicator _ htm.nullMeasurableSet hs.nullMeasurableSet]
  exact hsmall _ hts.le (htm.symmDiff hs).nullMeasurableSet

/-- Functions of finitely many coordinates, continuously differentiable with compact support, are
dense in `L^p` of a finite measure on a product of real lines, for `1 ≤ p < ∞`, any index type and
values in any real Banach space. -/
theorem dense {I : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure (I → ℝ)} [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞)
    {F : (I → ℝ) → E} (hF : MemLp F p μ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (n : ℕ) (i : Fin n → I) (g : (Fin n → ℝ) → E), HasCompactSupport g ∧ ContDiff ℝ 1 g ∧
      eLpNorm (fun z ↦ g (fun j ↦ z (i j)) - F z) p μ < ε := by
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr0 : 0 < r := ENNReal.coe_pos.1 hr
  have hr2 : ((r / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (half_pos hr0).ne'
  obtain ⟨_, hG, s, φ, hφ, rfl⟩ := exists_finitelyBased ht hF hr2
  -- enumerate the finite set of coordinates
  let e := s.equivFin
  let i : Fin s.card → I := fun j ↦ (e.symm j : I)
  let T : (I → ℝ) → (Fin s.card → ℝ) := fun z j ↦ z (i j)
  let ψ : (Fin s.card → ℝ) → E := fun x ↦ φ (fun k ↦ x (e k))
  have hT : Measurable T := by fun_prop
  have hψ : StronglyMeasurable ψ := hφ.comp_measurable (by fun_prop)
  have hψT : (fun z ↦ φ (s.restrict z)) = ψ ∘ T := by
    funext z
    simp only [ψ, T, i, Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  rw [hψT] at hG
  have hdiff : MemLp (F - ψ ∘ T) p μ := hG.trans_lt ENNReal.coe_lt_top
  have hψL : MemLp ψ p (μ.map T) := by
    rw [memLp_map_measure_iff hψ.aestronglyMeasurable hT.aemeasurable]
    simpa using hF.sub hdiff
  obtain ⟨g, hgc, hgd, hg⟩ := hψL.exist_eLpNorm_sub_le ht hp (ε := (r / 2 : ℝ≥0))
    (NNReal.coe_pos.2 (half_pos hr0))
  rw [ENNReal.ofReal_coe_nnreal, eLpNorm_map_measure
    (hψ.aestronglyMeasurable.sub hgd.continuous.aestronglyMeasurable) hT.aemeasurable] at hg
  refine ⟨s.card, i, g, hgc, hgd.of_le (by exact_mod_cast le_top), ?_⟩
  calc eLpNorm (fun z ↦ g (fun j ↦ z (i j)) - F z) p μ
      = eLpNorm (g ∘ T - F) p μ := rfl
    _ = eLpNorm (F - g ∘ T) p μ := eLpNorm_sub_comm ..
    _ = eLpNorm ((F - ψ ∘ T) + (ψ - g) ∘ T) p μ := by
      congr 1
      funext z
      simp
    _ ≤ eLpNorm (F - ψ ∘ T) p μ + eLpNorm ((ψ - g) ∘ T) p μ := eLpNorm_add_le hp
    _ ≤ (r / 2 : ℝ≥0) + (r / 2 : ℝ≥0) := add_le_add hG hg
    _ = r := by rw [← ENNReal.coe_add, add_halves]
    _ < ε := hrε

end CylinderDensity

end Kallenberg.Internal.MalliavinCalculus
