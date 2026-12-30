/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.WienerChaos.GramLift
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Product and iterated L²

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianConditioning`.

The space `L²(μ ⊗ ν)` is identified with the iterated space `L²(μ; L²(ν))`: the isometry sends the
indicator of a rectangle `A ×ˢ B` to the function that is the class of the indicator of `B` on `A`
and zero off `A`, and it is given by sections, almost everywhere. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.MalliavinCalculus

variable {S : Type*} {T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- The measurable sets of finite measure. -/
private abbrev FinSet {α : Type*} [MeasurableSpace α] (μ : Measure α) : Type _ :=
  {A : Set α // MeasurableSet A ∧ μ A ≠ ∞}

private theorem prod_ne_top (μ : Measure S) (ν : Measure T) [SigmaFinite ν]
    (i : FinSet μ × FinSet ν) : μ.prod ν (i.1.1 ×ˢ i.2.1) ≠ ∞ := by
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top i.1.2.2 i.2.2.2

/-- The class of the indicator of a rectangle. -/
private noncomputable def rect (μ : Measure S) (ν : Measure T) [SigmaFinite ν]
    (i : FinSet μ × FinSet ν) : Lp ℝ 2 (μ.prod ν) :=
  indicatorConstLp 2 (i.1.2.1.prod i.2.2.1) (prod_ne_top μ ν i) (1 : ℝ)

/-- The outer indicator whose value is the class of the inner indicator. -/
private noncomputable def iter (μ : Measure S) (ν : Measure T)
    (i : FinSet μ × FinSet ν) : Lp (Lp ℝ 2 ν) 2 μ :=
  indicatorConstLp 2 i.1.2.1 i.1.2.2 (indicatorConstLp 2 i.2.2.1 i.2.2.2 (1 : ℝ))

private theorem gram (μ : Measure S) (ν : Measure T) [SigmaFinite ν]
    (i j : FinSet μ × FinSet ν) :
    inner ℝ (iter μ ν i) (iter μ ν j) = inner ℝ (rect μ ν i) (rect μ ν j) := by
  rw [iter, iter, rect, rect,
    L2.inner_indicatorConstLp_indicatorConstLp i.1.2.1 j.1.2.1 i.1.2.2 j.1.2.2,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one i.2.2.1 j.2.2.1 i.2.2.2 j.2.2.2,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (i.1.2.1.prod i.2.2.1)
      (j.1.2.1.prod j.2.2.1) (prod_ne_top μ ν i) (prod_ne_top μ ν j),
    Set.prod_inter_prod, measureReal_prod_prod, smul_eq_mul]

private theorem dense_iter (μ : Measure S) (ν : Measure T) :
    (Submodule.span ℝ (Set.range (iter μ ν))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine Lp.ae_eq_zero_of_forall_setIntegral_eq_zero g two_ne_zero ENNReal.ofNat_ne_top
    (fun A _ hA ↦ integrableOn_Lp_of_measure_ne_top g fact_one_le_two_ennreal.elim hA.ne) fun A hAm hA ↦ ?_
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine Lp.ae_eq_zero_of_forall_setIntegral_eq_zero _ two_ne_zero ENNReal.ofNat_ne_top
    (fun B _ hB ↦ integrableOn_Lp_of_measure_ne_top _ fact_one_le_two_ennreal.elim hB.ne) fun B hBm hB ↦ ?_
  have h := hg _ (Submodule.subset_span ⟨(⟨A, hAm, hA.ne⟩, ⟨B, hBm, hB.ne⟩), rfl⟩)
  rwa [iter, L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ hAm hA.ne,
    L2.inner_indicatorConstLp_one hBm hB.ne] at h

/-- A function integrable for `ρ` with zero integral over every rectangle vanishes almost
everywhere. -/
private theorem ae_eq_zero_of_rectangles {ρ : Measure (S × T)} {f : S × T → ℝ}
    (hf : Integrable f ρ)
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → ∫ p in A ×ˢ B, f p ∂ρ = 0) :
    f =ᵐ[ρ] 0 := by
  refine hf.ae_eq_zero_of_forall_setIntegral_eq_zero fun E hE _ ↦ ?_
  have huniv : ∫ p, f p ∂ρ = 0 := by
    simpa using h Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  refine MeasurableSpace.induction_on_inter (C := fun E _ ↦ ∫ p in E, f p ∂ρ = 0)
    generateFrom_prod.symm isPiSystem_prod (by simp) ?_ ?_ ?_ E hE
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact h A B hA hB
  · intro E hE hE0
    rw [setIntegral_compl hE hf, hE0, huniv, sub_zero]
  · intro F hd hF hF0
    rw [integral_iUnion hF hd hf.integrableOn]
    simp [hF0]

private theorem dense_rect (μ : Measure S) (ν : Measure T) [SigmaFinite μ] [SigmaFinite ν] :
    (Submodule.span ℝ (Set.range (rect μ ν))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hrect (i : FinSet μ × FinSet ν) : ∫ p in i.1.1 ×ˢ i.2.1, g p ∂(μ.prod ν) = 0 := by
    have h := hg _ (Submodule.subset_span ⟨i, rfl⟩)
    rwa [rect, L2.inner_indicatorConstLp_one] at h
  have hbox (n : ℕ) :
      g =ᵐ[(μ.prod ν).restrict (spanningSets μ n ×ˢ spanningSets ν n)] 0 := by
    have hμ := measurableSet_spanningSets μ n
    have hν := measurableSet_spanningSets ν n
    have hμ' := (measure_spanningSets_lt_top μ n).ne
    have hν' := (measure_spanningSets_lt_top ν n).ne
    refine ae_eq_zero_of_rectangles
      (integrableOn_Lp_of_measure_ne_top g fact_one_le_two_ennreal.elim (prod_ne_top μ ν (⟨_, hμ, hμ'⟩, ⟨_, hν, hν'⟩))) fun A B hA hB ↦ ?_
    rw [Measure.restrict_restrict (hA.prod hB), Set.prod_inter_prod]
    exact hrect (⟨_, hA.inter hμ, measure_ne_top_of_subset Set.inter_subset_right hμ'⟩,
      ⟨_, hB.inter hν, measure_ne_top_of_subset Set.inter_subset_right hν'⟩)
  have hall := (ae_restrict_iUnion_iff _ _).2 hbox
  rwa [Set.iUnion_prod_of_monotone (monotone_spanningSets μ) (monotone_spanningSets ν),
    iUnion_spanningSets, iUnion_spanningSets, Set.univ_prod_univ, Measure.restrict_univ] at hall

/-- The section formula for a rectangle. -/
private theorem section_rect (μ : Measure S) (ν : Measure T) [SigmaFinite ν]
    (i : FinSet μ × FinSet ν) :
    ∀ᵐ s ∂μ, (fun t ↦ rect μ ν i (s, t)) =ᵐ[ν] ⇑(iter μ ν i s) := by
  have h1 : rect μ ν i =ᵐ[μ.prod ν] (i.1.1 ×ˢ i.2.1).indicator fun _ ↦ 1 := indicatorConstLp_coeFn
  have h2 : iter μ ν i =ᵐ[μ] i.1.1.indicator fun _ ↦ indicatorConstLp 2 i.2.2.1 i.2.2.2 (1 : ℝ) :=
    indicatorConstLp_coeFn
  filter_upwards [Measure.ae_ae_of_ae_prod h1, h2] with s hs1 hs2
  rw [hs2]
  by_cases hs : s ∈ i.1.1
  · rw [Set.indicator_of_mem hs]
    filter_upwards [hs1, indicatorConstLp_coeFn (p := 2) (hs := i.2.2.1) (hμs := i.2.2.2)
      (c := (1 : ℝ))] with t ht1 ht2
    rw [ht1, ht2]
    by_cases ht : t ∈ i.2.1 <;> simp [hs, ht]
  · rw [Set.indicator_of_notMem hs]
    filter_upwards [hs1, Lp.coeFn_zero ℝ 2 ν] with t ht1 ht2
    rw [ht1, ht2]
    simp [hs]

/-- The section formula is stable under limits in `L²`. -/
private theorem section_limit {μ : Measure S} {ν : Measure T} [SigmaFinite ν]
    {f : ℕ → Lp ℝ 2 (μ.prod ν)} {f' : Lp ℝ 2 (μ.prod ν)} {g : ℕ → Lp (Lp ℝ 2 ν) 2 μ}
    {g' : Lp (Lp ℝ 2 ν) 2 μ} (hf : Tendsto f atTop (𝓝 f')) (hg : Tendsto g atTop (𝓝 g'))
    (h : ∀ n, ∀ᵐ s ∂μ, (fun t ↦ f n (s, t)) =ᵐ[ν] ⇑(g n s)) :
    ∀ᵐ s ∂μ, (fun t ↦ f' (s, t)) =ᵐ[ν] ⇑(g' s) := by
  obtain ⟨a, ha, hfa⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  obtain ⟨b, hb, hgb⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hg.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hfa, hgb, ae_all_iff.2 h] with s hs1 hs2 hs3
  obtain ⟨c, hc, hgc⟩ := (tendstoInMeasure_of_tendsto_Lp hs2).exists_seq_tendsto_ae
  filter_upwards [hs1, hgc, ae_all_iff.2 hs3] with t ht1 ht2 ht3
  refine tendsto_nhds_unique (ht1.comp (hb.comp hc).tendsto_atTop) (ht2.congr fun n ↦ ?_)
  exact (ht3 _).symm

/-- The space `L²(μ ⊗ ν)` is isometric to the iterated space `L²(μ; L²(ν))` by taking sections: for
almost every `s`, the section at `s` of a representative of `f` represents the value at `s` of the
image of `f`. -/
theorem SectionIsometry.sections (μ : Measure S) (ν : Measure T) [SigmaFinite μ] [SigmaFinite ν] :
    ∃ e : Lp ℝ 2 (μ.prod ν) ≃ₗᵢ[ℝ] Lp (Lp ℝ 2 ν) 2 μ,
      ∀ f : Lp ℝ 2 (μ.prod ν), ∀ᵐ s ∂μ, (fun t ↦ f (s, t)) =ᵐ[ν] ⇑(e f s) := by
  obtain ⟨e, he⟩ := WienerChaos.GramLift.equiv (rect μ ν) (iter μ ν) (dense_rect μ ν)
    (dense_iter μ ν) (gram μ ν)
  refine ⟨e, fun f ↦ ?_⟩
  have hspan : ∀ f ∈ Submodule.span ℝ (Set.range (rect μ ν)),
      ∀ᵐ s ∂μ, (fun t ↦ f (s, t)) =ᵐ[ν] ⇑(e f s) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [he]
      exact section_rect μ ν i
    | zero =>
      rw [map_zero]
      filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_zero ℝ 2 (μ.prod ν)),
        Lp.coeFn_zero (Lp ℝ 2 ν) 2 μ] with s h1 h2
      rw [h2]
      filter_upwards [h1, Lp.coeFn_zero ℝ 2 ν] with t h3 h4
      rw [h3]
      exact h4.symm
    | add x y _ _ hx hy =>
      rw [map_add]
      filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_add x y), Lp.coeFn_add (e x) (e y),
        hx, hy] with s h1 h2 h3 h4
      rw [h2]
      filter_upwards [h1, h3, h4, Lp.coeFn_add (e x s) (e y s)] with t k1 k2 k3 k4
      rw [k1, Pi.add_apply, k2, k3]
      exact k4.symm
    | smul c x _ hx =>
      rw [map_smul]
      filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c x), Lp.coeFn_smul c (e x),
        hx] with s h1 h2 h3
      rw [h2]
      filter_upwards [h1, h3, Lp.coeFn_smul c (e x s)] with t k1 k2 k3
      rw [k1, Pi.smul_apply, k2]
      exact k3.symm
  have hmem : f ∈ closure (Submodule.span ℝ (Set.range (rect μ ν)) : Set (Lp ℝ 2 (μ.prod ν))) := by
    rw [← Submodule.topologicalClosure_coe, dense_rect μ ν]
    exact Submodule.mem_top
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  exact section_limit hlim ((e.continuous.tendsto f).comp hlim) fun n ↦ hspan (u n) (hu n)

end Kallenberg.Internal.MalliavinCalculus
