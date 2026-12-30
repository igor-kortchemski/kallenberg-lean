/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Compensator.Discounted
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.PointProcesses.LaplaceTransforms
public import Kallenberg.PointProcesses.IndependentIncrements
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.BrownianCalculus.PoissonCompensatorReduction

/-! # A deterministic compensator gives an extended Poisson process

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.RandomTimeChange`.

The Laplace functional of a marked point process with a deterministic compensator solves a linear
equation, see `laplaceBefore_add_setLIntegral_eq`. The equation has one solution, which gives the
independence of the past, and the product of the solutions for two functions carried by disjoint
sets of times is the solution for the sum, which gives the independence of the masses. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

open Kallenberg.Internal.PointProcesses

/-! ### The pathwise linear equation -/

section Pathwise

private lemma prod_add_sum_eq_one {ι : Type*} (J : Finset ι) (τ : ι → ℝ≥0) (hτ : Set.InjOn τ J) (q : ι → ℝ≥0∞)
    (hq : ∀ i, q i ≤ 1) : ∏ i ∈ J, q i + ∑ j ∈ J, (∏ i ∈ J with τ i < τ j, q i) * (1 - q j) = 1 := by
  classical
  induction J using Finset.induction_on_max_value τ with
  | empty => simp
  | insert a s ha hmax ih =>
    have ih' := ih (hτ.mono (by simp))
    have h1 : ∀ j ∈ s, (insert a s).filter (fun i ↦ τ i < τ j) = s.filter (fun i ↦ τ i < τ j) := fun j hj ↦ by
      rw [Finset.filter_insert, ite_eq_right (not_lt.2 (hmax j hj))]
    have h2 : (insert a s).filter (fun i ↦ τ i < τ a) = s := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl _), Finset.filter_eq_self]
      intro i hi
      refine lt_of_le_of_ne (hmax i hi) fun h ↦ ha ?_
      rwa [← hτ (by simp [hi]) (by simp) h]
    rw [Finset.prod_insert ha, Finset.sum_insert ha, h2, Finset.sum_congr rfl fun j hj ↦ by rw [h1 j hj]]
    calc q a * ∏ i ∈ s, q i + ((∏ i ∈ s, q i) * (1 - q a) + ∑ j ∈ s, (∏ i ∈ s with τ i < τ j, q i) * (1 - q j))
        = (∏ i ∈ s, q i) * (q a + (1 - q a)) + ∑ j ∈ s, (∏ i ∈ s with τ i < τ j, q i) * (1 - q j) := by ring
      _ = 1 := by rw [add_tsub_cancel_of_le (hq a), mul_one, ih']

/-- The linear equation for one path: for a point measure `ν` with at most one point at each time,
and `f ≥ 0` with bounded support, `N_r = exp (-∫_{[0, r) × S} f dν)` satisfies
`N_r + ∫_{[0, r) × S} N_t (1 - e^{-f (t, x)}) ν(dt dx) = 1`. -/
theorem expNegENN_add_setLIntegral_eq_one {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ν : Measure (ℝ≥0 × S)} (hbf : ν.IsBoundedlyFinite) (hpt : ν.IsPointMeasure) (hone : ∀ s, ν ({s} ×ˢ Set.univ) ≤ 1)
    {f : ℝ≥0 × S → ℝ≥0∞} (hf : Measurable f) (hb : Bornology.IsBounded (Function.support f)) (r : ℝ≥0) :
    expNegENN (∫⁻ p in {p | p.1 < r}, f p ∂ν) +
      ∫⁻ p in {p | p.1 < r}, expNegENN (∫⁻ q in {q | q.1 < p.1}, f q ∂ν) * ENNReal.oneSubExpNeg (f p) ∂ν = 1 := by
  classical
  obtain ⟨ι, _, x, rfl⟩ := exists_sum_dirac_of_isPointMeasure hbf hpt
  have hfin : {i | x i ∈ Function.support f}.Finite := by
    rw [← Set.encard_lt_top_iff, ← ENat.toENNReal_lt_top, ← sum_dirac_apply_eq_encard x (measurableSet_support hf)]
    exact hbf.measure_lt_top_of_isBounded hb
  let J : Finset ι := hfin.toFinset
  have hinj : Set.InjOn (fun i ↦ (x i).1) Set.univ := fun i _ j _ hij ↦ by
    have h := hone (x i).1
    rw [sum_dirac_apply_eq_encard x ((measurableSet_singleton _).prod MeasurableSet.univ), ← ENat.toENNReal_one,
      ENat.toENNReal_le, Set.encard_le_one_iff] at h
    exact h i j ⟨rfl, trivial⟩ ⟨hij.symm, trivial⟩
  have key (g : ℝ≥0 × S → ℝ≥0∞) (hg : ∀ p, f p = 0 → g p = 0) (t : ℝ≥0) :
      ∫⁻ p in {p | p.1 < t}, g p ∂(Measure.sum fun i ↦ Measure.dirac (x i)) = ∑ i ∈ J with (x i).1 < t, g (x i) := by
    have ht : MeasurableSet {p : ℝ≥0 × S | p.1 < t} := measurable_fst measurableSet_Iio
    rw [← lintegral_indicator ht, lintegral_sum_measure]
    simp only [lintegral_dirac]
    rw [tsum_eq_sum (s := J), Finset.sum_filter]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : (x i).1 < t <;> simp [Set.indicator, h]
    · intro i hi
      have h0 : f (x i) = 0 := by simpa [J] using hi
      simp [Set.indicator, hg _ h0]
  rw [key f (fun _ h ↦ h) r, key _ (fun p hp ↦ by simp [hp, oneSubExpNeg_zero]) r, expNegENN_sum]
  simp only [key f (fun _ h ↦ h), expNegENN_sum, oneSubExpNeg_eq_expNegENN]
  have h := prod_add_sum_eq_one (J.filter fun i ↦ (x i).1 < r) (fun i ↦ (x i).1) (hinj.mono (Set.subset_univ _))
    (fun i ↦ expNegENN (f (x i))) fun i ↦ expNegENN_le_one _
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  congr 2
  ext i
  simp only [Finset.mem_filter]
  exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans (Finset.mem_filter.1 hj).2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩

end Pathwise

/-! ### The linear equation on the half-line -/

section LinearEquation

variable {a : Measure ℝ≥0} [IsFiniteMeasure a] {F F' : ℝ≥0 → ℝ≥0∞} {c : ℝ≥0∞}

omit [IsFiniteMeasure a] in
private lemma antitone_of_add_setLIntegral_Iio_eq (hc : c ≠ ∞) (h : ∀ r, F r + ∫⁻ t in Set.Iio r, F t ∂a = c) : Antitone F := by
  intro r r' hr
  have hle (r) : ∫⁻ t in Set.Iio r, F t ∂a ≠ ∞ := ne_top_of_le_ne_top hc ((h r).le.trans' le_add_self)
  rw [ENNReal.eq_sub_of_add_eq (hle _) (h r), ENNReal.eq_sub_of_add_eq (hle _) (h r')]
  exact tsub_le_tsub_left (lintegral_mono_set (Set.Iio_subset_Iio hr)) _

private lemma isFiniteMeasure_withDensity_of_eq (hc : c ≠ ∞) (h : ∀ r, F r + ∫⁻ t in Set.Iio r, F t ∂a = c) :
    IsFiniteMeasure (a.withDensity F) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (ENNReal.mul_ne_top hc (measure_ne_top a Set.univ)) ?_)
  rw [← lintegral_const]
  exact lintegral_mono fun r ↦ (h r).le.trans' le_self_add

private lemma isCadlag_toReal_measure_Ioc (κ : Measure ℝ≥0) [IsFiniteMeasure κ] (h0 : κ {0} = 0) :
    IsCadlag (fun t ↦ 1 - (κ (Set.Ioc 0 t)).toReal) ∧
      ∀ t, Function.leftLim (fun t ↦ 1 - (κ (Set.Ioc 0 t)).toReal) t = 1 - (κ (Set.Iio t)).toReal := by
  have hm : Measurable fun t : ℝ≥0 ↦ (t, ()) := by fun_prop
  have e (A : Set ℝ≥0) (hA : MeasurableSet A) : κ.map (fun t ↦ (t, ())) (A ×ˢ Set.univ) = κ A := by
    rw [Measure.map_apply hm (hA.prod MeasurableSet.univ)]
    congr 1
    ext t
    simp
  have h := Kallenberg.isCadlag_survivalProcess (τ := fun _ : Unit ↦ ⊤) (ζ := fun _ : Unit ↦ κ.map fun t ↦ (t, ())) (ω := ())
    (by rw [Measure.map_apply hm MeasurableSet.univ]; exact measure_lt_top _ _)
    (by rw [e _ (measurableSet_singleton _), h0])
  simp only [survivalProcess, markProcess, leftSurvival, e _ measurableSet_Ioc, e _ measurableSet_Iio] at h
  exact ⟨h.1, h.2.1⟩

/-- The linear equation `F r + ∫_{[0, r)} F da = c` on `ℝ₊`, for a finite measure `a` without mass
at `0`, has at most one solution. -/
theorem eq_of_add_setLIntegral_Iio_eq (h0 : a {0} = 0) (hc : c ≠ ∞) (h : ∀ r, F r + ∫⁻ t in Set.Iio r, F t ∂a = c)
    (h' : ∀ r, F' r + ∫⁻ t in Set.Iio r, F' t ∂a = c) : F = F' := by
  have hm := (antitone_of_add_setLIntegral_Iio_eq hc h).measurable
  have hm' := (antitone_of_add_setLIntegral_Iio_eq hc h').measurable
  have hκ := isFiniteMeasure_withDensity_of_eq hc h
  have hκ' := isFiniteMeasure_withDensity_of_eq hc h'
  have hz (G : ℝ≥0 → ℝ≥0∞) : a.withDensity G {0} = 0 := withDensity_absolutelyContinuous _ _ h0
  have hFc (r) : F r ≠ ∞ := ne_top_of_le_ne_top hc ((h r).le.trans' le_self_add)
  have hFc' (r) : F' r ≠ ∞ := ne_top_of_le_ne_top hc ((h' r).le.trans' le_self_add)
  have hval (r) : (F r).toReal + (a.withDensity F (Set.Iio r)).toReal = c.toReal := by
    rw [← ENNReal.toReal_add (hFc r) (measure_ne_top _ _), withDensity_apply _ measurableSet_Iio, h r]
  have hval' (r) : (F' r).toReal + (a.withDensity F' (Set.Iio r)).toReal = c.toReal := by
    rw [← ENNReal.toReal_add (hFc' r) (measure_ne_top _ _), withDensity_apply _ measurableSet_Iio, h' r]
  obtain ⟨hC, hL⟩ := isCadlag_toReal_measure_Ioc (a.withDensity F) (hz F)
  obtain ⟨hC', hL'⟩ := isCadlag_toReal_measure_Ioc (a.withDensity F') (hz F')
  let d : ℝ≥0 → ℝ := fun t ↦ (1 - (a.withDensity F (Set.Ioc 0 t)).toReal) - (1 - (a.withDensity F' (Set.Ioc 0 t)).toReal)
  have hd : IsCadlag d := ⟨fun t ↦ (hC.isRightContinuous t).sub (hC'.isRightContinuous t), fun t ↦
    ⟨_, (hC.tendsto_nhdsLT_leftLim t).sub (hC'.tendsto_nhdsLT_leftLim t)⟩⟩
  have hdl (t : ℝ≥0) (ht : 0 < t) : Function.leftLim d t = (F t).toReal - (F' t).toReal := by
    rw [leftLim_eq_of_tendsto (h := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩)
      ((hC.tendsto_nhdsLT_leftLim t).sub (hC'.tendsto_nhdsLT_leftLim t)), hL, hL']
    linarith [hval t, hval' t]
  have hint (G : ℝ≥0 → ℝ≥0∞) (hG : Measurable G) [IsFiniteMeasure (a.withDensity G)] (t : ℝ≥0) (hGt : ∀ r, G r ≠ ∞) :
      IntegrableOn (fun r ↦ (G r).toReal) (Set.Ioc 0 t) a ∧
        ∫ r in Set.Ioc 0 t, (G r).toReal ∂a = (a.withDensity G (Set.Ioc 0 t)).toReal := by
    have hne : ∫⁻ r in Set.Ioc 0 t, G r ∂a ≠ ∞ := by
      rw [← withDensity_apply _ measurableSet_Ioc]
      exact measure_ne_top _ _
    refine ⟨integrable_toReal_of_lintegral_ne_top hG.aemeasurable hne, ?_⟩
    rw [integral_toReal hG.aemeasurable (ae_of_all _ fun r ↦ (hGt r).lt_top), withDensity_apply _ measurableSet_Ioc]
  have hd0 : d = 0 := by
    refine Kallenberg.Internal.Discounted.eq_zero_of_cadlag_eq_neg_integral_leftLim (a := a) d hd fun t ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ hdl r hr.1,
      integral_sub (hint F hm t hFc).1 (hint F' hm' t hFc').1, (hint F hm t hFc).2, (hint F' hm' t hFc').2]
    simp only [d]
    ring
  funext r
  rcases eq_or_ne r 0 with rfl | hr
  · have := h 0
    have := h' 0
    simp_all
  · have h1 := hdl r (pos_iff_ne_zero.2 hr)
    have h2 : Function.leftLim d r = 0 := by
      rw [hd0]
      exact leftLim_eq_of_tendsto (h := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hr⟩) tendsto_const_nhds
    exact (ENNReal.toReal_eq_toReal_iff' (hFc r) (hFc' r)).1 (by linarith)

private lemma measure_Iio_add_Ico (κ : Measure ℝ≥0) {s r : ℝ≥0} (hs : s ≤ r) :
    κ (Set.Iio s) + κ (Set.Ico s r) = κ (Set.Iio r) := by
  have hd : Disjoint (Set.Iio s) (Set.Ico s r) := Set.disjoint_left.2 fun x hx hx' ↦ not_lt.2 hx'.1 hx
  rw [← measure_union hd measurableSet_Ico, Set.Iio_union_Ico_eq_Iio hs]

private lemma apply_eq_add_measure_Ico (h : ∀ r, F r + ∫⁻ t in Set.Iio r, F t ∂a = 1) {s r : ℝ≥0} (hs : s < r) :
    F s = F r + a.withDensity F (Set.Ico s r) := by
  have hκ := isFiniteMeasure_withDensity_of_eq ENNReal.one_ne_top h
  have e := (measure_Iio_add_Ico (a.withDensity F) hs.le).symm
  have h1 := h r
  rw [← withDensity_apply _ measurableSet_Iio, e, ← h s, ← withDensity_apply _ measurableSet_Iio] at h1
  refine (ENNReal.add_left_inj (measure_ne_top (a.withDensity F) (Set.Iio s))).1 ?_
  rw [← h1]
  ring

/-- The product of the solutions of `F r + ∫_{[0, r)} F da = 1` for two finite measures `a₁` and
`a₂` carried by disjoint sets is the solution for `a₁ + a₂`. -/
theorem mul_add_setLIntegral_Iio_eq_one {a₁ a₂ : Measure ℝ≥0} [IsFiniteMeasure a₁] [IsFiniteMeasure a₂] {F₁ F₂ : ℝ≥0 → ℝ≥0∞}
    (h₁ : ∀ r, F₁ r + ∫⁻ t in Set.Iio r, F₁ t ∂a₁ = 1) (h₂ : ∀ r, F₂ r + ∫⁻ t in Set.Iio r, F₂ t ∂a₂ = 1) {D : Set ℝ≥0}
    (hD₁ : a₁ D = 0) (hD₂ : a₂ Dᶜ = 0) (r : ℝ≥0) :
    F₁ r * F₂ r + ∫⁻ t in Set.Iio r, F₁ t * F₂ t ∂(a₁ + a₂) = 1 := by
  have hm₁ := (antitone_of_add_setLIntegral_Iio_eq ENNReal.one_ne_top h₁).measurable
  have hm₂ := (antitone_of_add_setLIntegral_Iio_eq ENNReal.one_ne_top h₂).measurable
  have hκ₁ := isFiniteMeasure_withDensity_of_eq ENNReal.one_ne_top h₁
  have hκ₂ := isFiniteMeasure_withDensity_of_eq ENNReal.one_ne_top h₂
  have hz₁ : a₁.withDensity F₁ D = 0 := withDensity_absolutelyContinuous _ _ hD₁
  have hz₂ : a₂.withDensity F₂ Dᶜ = 0 := withDensity_absolutelyContinuous _ _ hD₂
  have e₁ : ∫⁻ t in Set.Iio r, F₁ t * F₂ t ∂a₁ = ∫⁻ t in Set.Iio r, F₂ t ∂(a₁.withDensity F₁) :=
    (setLIntegral_withDensity_eq_setLIntegral_mul _ hm₁ hm₂ measurableSet_Iio).symm
  have e₂ : ∫⁻ t in Set.Iio r, F₁ t * F₂ t ∂a₂ = ∫⁻ t in Set.Iio r, F₁ t ∂(a₂.withDensity F₂) := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hm₂ hm₁ measurableSet_Iio]
    simp only [Pi.mul_apply, mul_comm]
  have i₁ : ∫⁻ t in Set.Iio r, F₂ t ∂(a₁.withDensity F₁) = F₂ r * a₁.withDensity F₁ (Set.Iio r) +
      ∫⁻ t in Set.Iio r, a₂.withDensity F₂ (Set.Ico t r) ∂(a₁.withDensity F₁) := by
    rw [setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ apply_eq_add_measure_Ico h₂ ht, lintegral_add_left measurable_const,
      setLIntegral_const]
  have i₂ : ∫⁻ t in Set.Iio r, F₁ t ∂(a₂.withDensity F₂) = F₁ r * a₂.withDensity F₂ (Set.Iio r) +
      ∫⁻ t in Set.Iio r, a₁.withDensity F₁ (Set.Ico t r) ∂(a₂.withDensity F₂) := by
    rw [setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ apply_eq_add_measure_Ico h₁ ht, lintegral_add_left measurable_const,
      setLIntegral_const]
  have hsw : ∫⁻ t in Set.Iio r, a₁.withDensity F₁ (Set.Ico t r) ∂(a₂.withDensity F₂) =
      ∫⁻ t in Set.Iio r, a₂.withDensity F₂ (Set.Iic t) ∂(a₁.withDensity F₁) := by
    have hT : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
    have hp := (Measure.prod_apply (μ := (a₂.withDensity F₂).restrict (Set.Iio r))
      (ν := (a₁.withDensity F₁).restrict (Set.Iio r)) hT).symm.trans (Measure.prod_apply_symm hT)
    refine Eq.trans ?_ (hp.trans ?_)
    · refine lintegral_congr fun t ↦ ?_
      rw [Measure.restrict_apply (measurable_prodMk_left hT)]
      rfl
    · refine setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_
      rw [Measure.restrict_apply (measurable_prodMk_right hT)]
      congr 1
      ext u
      exact ⟨fun hu ↦ hu.1, fun hu ↦ ⟨hu, lt_of_le_of_lt hu ht⟩⟩
  have hsum : ∫⁻ t in Set.Iio r, a₂.withDensity F₂ (Set.Ico t r) ∂(a₁.withDensity F₁) +
      ∫⁻ t in Set.Iio r, a₂.withDensity F₂ (Set.Iic t) ∂(a₁.withDensity F₁) =
        a₂.withDensity F₂ (Set.Iio r) * a₁.withDensity F₁ (Set.Iio r) := by
    have hmon : Monotone fun t ↦ a₂.withDensity F₂ (Set.Iic t) := fun s t hst ↦ measure_mono (Set.Iic_subset_Iic.2 hst)
    rw [← lintegral_add_right _ hmon.measurable, ← setLIntegral_const]
    refine lintegral_congr_ae ?_
    have hae : ∀ᵐ t ∂(a₁.withDensity F₁), t ∉ D := measure_eq_zero_iff_ae_notMem.1 hz₁
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Iio] with t ht htr
    have hnull : a₂.withDensity F₂ {t} = 0 := measure_mono_null (Set.singleton_subset_iff.2 ht) hz₂
    have hIic : a₂.withDensity F₂ (Set.Iic t) = a₂.withDensity F₂ (Set.Iio t) := by
      rw [← Set.Iio_union_right]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero])) (measure_mono Set.subset_union_left)
    rw [hIic, add_comm, measure_Iio_add_Ico _ (le_of_lt htr)]
  have k₁ := h₁ r
  have k₂ := h₂ r
  rw [← withDensity_apply _ measurableSet_Iio] at k₁ k₂
  rw [Measure.restrict_add, lintegral_add_measure, e₁, e₂, i₁, i₂, hsw]
  calc _ = F₁ r * F₂ r + F₂ r * a₁.withDensity F₁ (Set.Iio r) + F₁ r * a₂.withDensity F₂ (Set.Iio r) +
        (∫⁻ t in Set.Iio r, a₂.withDensity F₂ (Set.Ico t r) ∂(a₁.withDensity F₁) +
          ∫⁻ t in Set.Iio r, a₂.withDensity F₂ (Set.Iic t) ∂(a₁.withDensity F₁)) := by ring
    _ = (F₁ r + a₁.withDensity F₁ (Set.Iio r)) * (F₂ r + a₂.withDensity F₂ (Set.Iio r)) := by rw [hsum]; ring
    _ = 1 := by rw [k₁, k₂, one_mul]

end LinearEquation

/-! ### The linear equation for the Laplace functional -/

section TimeWeight

variable {S : Type*} [MeasurableSpace S]

/-- The image on the times of the measure `(1 - e^{-f}) μ`, for a measure `μ` on `ℝ₊ × S`. -/
noncomputable def timeWeight (μ : Measure (ℝ≥0 × S)) (f : ℝ≥0 × S → ℝ≥0∞) : Measure ℝ≥0 :=
  (μ.withDensity fun p ↦ ENNReal.oneSubExpNeg (f p)).map Prod.fst

variable {μ : Measure (ℝ≥0 × S)} {f : ℝ≥0 × S → ℝ≥0∞}

private lemma measurableSet_fst_lt (r : ℝ≥0) : MeasurableSet {p : ℝ≥0 × S | p.1 < r} := measurable_fst measurableSet_Iio

private lemma setLIntegral_timeWeight (hf : Measurable f) {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) (r : ℝ≥0) :
    ∫⁻ t in Set.Iio r, F t ∂timeWeight μ f = ∫⁻ p in {p | p.1 < r}, F p.1 * ENNReal.oneSubExpNeg (f p) ∂μ := by
  rw [timeWeight, setLIntegral_map measurableSet_Iio hF measurable_fst]
  refine (setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_oneSubExpNeg.comp hf) (hF.comp measurable_fst)
    (measurableSet_fst_lt r)).trans ?_
  exact lintegral_congr fun p ↦ mul_comm _ _

private lemma isFiniteMeasure_timeWeight [Bornology S] (hμ : μ.IsBoundedlyFinite) (hf : Measurable f)
    (hb : Bornology.IsBounded (Function.support f)) : IsFiniteMeasure (timeWeight μ f) := by
  have hle : ∫⁻ p, ENNReal.oneSubExpNeg (f p) ∂μ ≤ μ (Function.support f) := by
    rw [← lintegral_indicator_one (measurableSet_support hf)]
    refine lintegral_mono fun p ↦ ?_
    by_cases hp : f p = 0
    · simp [hp, oneSubExpNeg_zero]
    · rw [Set.indicator_of_mem (show p ∈ Function.support f from hp)]
      exact oneSubExpNeg_le_one _
  have h1 : IsFiniteMeasure (μ.withDensity fun p ↦ ENNReal.oneSubExpNeg (f p)) :=
    isFiniteMeasure_withDensity (ne_top_of_le_ne_top (hμ.measure_lt_top_of_isBounded hb).ne hle)
  exact Measure.isFiniteMeasure_map _ _

private lemma timeWeight_eq_zero {A : Set ℝ≥0} (hA : MeasurableSet A) (h : ∀ p : ℝ≥0 × S, p.1 ∈ A → f p = 0) :
    timeWeight μ f A = 0 := by
  rw [timeWeight, Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
    setLIntegral_congr_fun (measurable_fst hA) fun p hp ↦ by rw [h p hp, oneSubExpNeg_zero], lintegral_zero]

private lemma timeWeight_zero (h0 : μ ({0} ×ˢ Set.univ) = 0) : timeWeight μ f {0} = 0 := by
  rw [timeWeight, Measure.map_apply measurable_fst (measurableSet_singleton _)]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [← h0]
  congr 1
  ext p
  simp

private lemma timeWeight_add {f₁ f₂ : ℝ≥0 × S → ℝ≥0∞} (hf₁ : Measurable f₁) (h : ∀ p, f₁ p = 0 ∨ f₂ p = 0) :
    timeWeight μ (fun p ↦ f₁ p + f₂ p) = timeWeight μ f₁ + timeWeight μ f₂ := by
  have e : (fun p ↦ ENNReal.oneSubExpNeg (f₁ p + f₂ p)) =
      (fun p ↦ ENNReal.oneSubExpNeg (f₁ p)) + fun p ↦ ENNReal.oneSubExpNeg (f₂ p) := by
    funext p
    rcases h p with h | h <;> simp [h, oneSubExpNeg_zero]
  have hm : Measurable fun p ↦ ENNReal.oneSubExpNeg (f₁ p) := measurable_oneSubExpNeg.comp hf₁
  rw [timeWeight, e, withDensity_add_left hm, Measure.map_add _ _ measurable_fst]
  rfl

end TimeWeight

section Laplace

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S]
  [LocalizedSpace S] {𝓕 : Filtration ℝ≥0 m} {ξ ξh : Ω → Measure (ℝ≥0 × S)} {μ : Measure (ℝ≥0 × S)}

/-- The truncated Laplace functional `E [exp (-∫_{[0, r) × S} f dξ) ; G]`. -/
noncomputable def laplaceBefore (P : Measure Ω) (ξ : Ω → Measure (ℝ≥0 × S)) (f : ℝ≥0 × S → ℝ≥0∞) (G : Set Ω) (r : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω in G, expNegENN (∫⁻ p in {p | p.1 < r}, f p ∂ξ ω) ∂P

omit [IsProbabilityMeasure P] [Bornology S] [LocalizedSpace S] in
private lemma measurable_laplaceBefore (f : ℝ≥0 × S → ℝ≥0∞) (G : Set Ω) : Measurable (laplaceBefore P ξ f G) := by
  have h : Antitone (laplaceBefore P ξ f G) := fun r r' hr ↦ lintegral_mono fun ω ↦
    expNegENN_antitone (lintegral_mono_set fun p hp ↦ lt_of_lt_of_le hp hr)
  exact h.measurable

omit [IsProbabilityMeasure P] [LocalizedSpace S] in
private lemma isBoundedlyFinite_and_measure_zero (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) [NeZero P] (hμ : ∀ᵐ ω ∂P, ξh ω = μ) :
    μ.IsBoundedlyFinite ∧ μ ({0} ×ˢ Set.univ) = 0 := by
  obtain ⟨ω, rfl⟩ := hμ.exists
  exact ⟨hξh.isMarkedRandomMeasure.isBoundedlyFinite ω, hξh.isMarkedRandomMeasure.measure_zero ω⟩

private lemma lintegral_markedLIntegral_eq [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (hξh : IsCompensatorMeasure 𝓕 P ξ ξh)
    (hμ : ∀ᵐ ω ∂P, ξh ω = μ) {V : ℝ≥0 → Ω → S → ℝ≥0∞} (hV : IsPredictableOnMarks 𝓕 V) :
    ∫⁻ ω, markedLIntegral V ξ ω ∂P = ∫⁻ ω, ∫⁻ p, V p.1 ω p.2 ∂μ ∂P := by
  rw [Kallenberg.Internal.BrownianCalculus.lintegral_markedLIntegral_eq_of_isCompensatorMeasure h𝓕 hξh hV]
  refine lintegral_congr_ae ?_
  filter_upwards [hμ] with ω hω
  rw [markedLIntegral, hω]

omit [Bornology S] [LocalizedSpace S] in
private lemma isPredictableOnMarks_const {g : ℝ≥0 × S → ℝ≥0∞} (hg : Measurable g) :
    IsPredictableOnMarks 𝓕 fun t (_ : Ω) x ↦ g (t, x) := by
  have h1 : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ p.1 := by
    refine measurable_of_Ioi fun a ↦ ?_
    have h := measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := a) (s := Set.univ) MeasurableSet.univ
    convert h using 1
    ext p
    simp
  exact hg.comp ((h1.comp (@measurable_fst _ _ 𝓕.predictable _)).prodMk (@measurable_snd _ _ 𝓕.predictable _))

/-- The intensity of a random measure with the deterministic compensator `μ` is `μ`. -/
theorem bind_eq_of_compensator_ae_eq [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (hξh : IsCompensatorMeasure 𝓕 P ξ ξh)
    (hμ : ∀ᵐ ω ∂P, ξh ω = μ) : P.bind ξ = μ := by
  refine Measure.ext fun C hC ↦ ?_
  have h := lintegral_markedLIntegral_eq h𝓕 hξh hμ
    (isPredictableOnMarks_const (𝓕 := 𝓕) (g := C.indicator 1) (measurable_one.indicator hC))
  simp only [markedLIntegral, Prod.mk.eta, lintegral_indicator_one hC, lintegral_const, measure_univ, mul_one] at h
  rw [Measure.bind_apply hC hξh.source.measurable.aemeasurable, h]

omit [IsProbabilityMeasure P] in
/-- The process `exp (-∫_{[0, t) × S} f dξ)` is predictable. -/
private lemma measurable_predictable_expNegENN (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) {f : ℝ≥0 × S → ℝ≥0∞} (hf : Measurable f) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ expNegENN (∫⁻ q in {q | q.1 < p.1}, f q ∂ξ p.2) :=
  expNegENN_antitone.measurable.comp (Kallenberg.Internal.BrownianCalculus.measurable_predictable_setLIntegral_lt hξh.source
    (Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hξh) (isPredictableOnMarks_const (𝓕 := 𝓕) hf))

/-- The integrand `1_{[0, r)}(t) N_t 1_G h (t, x)`. -/
private noncomputable def cutIntegrand (N : ℝ≥0 → Ω → ℝ≥0∞) (h : ℝ≥0 × S → ℝ≥0∞) (G : Set Ω) (r t : ℝ≥0) (ω : Ω) (x : S) :
    ℝ≥0∞ := (Set.Iio r).indicator 1 t * N t ω * (G.indicator 1 ω * h (t, x))

omit [Bornology S] [LocalizedSpace S] in
private lemma measurable_indicator_fst (r : ℝ≥0) :
    Measurable fun p : ℝ≥0 × S ↦ (Set.Iio r).indicator (1 : ℝ≥0 → ℝ≥0∞) p.1 :=
  (measurable_one.indicator measurableSet_Iio).comp measurable_fst

omit [Bornology S] [LocalizedSpace S] in
private lemma isPredictableOnMarks_cutIntegrand {N : ℝ≥0 → Ω → ℝ≥0∞}
    (hN : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ N p.1 p.2) {h : ℝ≥0 × S → ℝ≥0∞} {G : Set Ω}
    (hpred : IsPredictableOnMarks 𝓕 fun t ω x ↦ G.indicator 1 ω * h (t, x)) (r : ℝ≥0) :
    IsPredictableOnMarks 𝓕 (cutIntegrand N h G r) := by
  have h1 := isPredictableOnMarks_const (𝓕 := 𝓕) (measurable_indicator_fst (S := S) r)
  have h2 : Measurable[𝓕.predictable.prod inferInstance] fun p : (ℝ≥0 × Ω) × S ↦ N p.1.1 p.1.2 :=
    hN.comp (@measurable_fst _ _ 𝓕.predictable _)
  exact (Measurable.mul h1 h2).mul hpred

omit [Bornology S] [LocalizedSpace S] in
private lemma measurable_uncurry_cutIntegrand {N : ℝ≥0 → Ω → ℝ≥0∞} (hNm : Measurable fun p : ℝ≥0 × Ω ↦ N p.1 p.2)
    {h : ℝ≥0 × S → ℝ≥0∞} (hh : Measurable h) {G : Set Ω} (hG : MeasurableSet G) (r : ℝ≥0) :
    Measurable (Function.uncurry fun (ω : Ω) (p : ℝ≥0 × S) ↦ cutIntegrand N h G r p.1 ω p.2) := by
  have h1 : Measurable fun q : Ω × (ℝ≥0 × S) ↦ (Set.Iio r).indicator (1 : ℝ≥0 → ℝ≥0∞) q.2.1 :=
    (measurable_indicator_fst r).comp measurable_snd
  have h2 : Measurable fun q : Ω × (ℝ≥0 × S) ↦ N q.2.1 q.1 :=
    hNm.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  have h3 : Measurable fun q : Ω × (ℝ≥0 × S) ↦ G.indicator (1 : Ω → ℝ≥0∞) q.1 := (measurable_one.indicator hG).comp measurable_fst
  have h4 : Measurable fun q : Ω × (ℝ≥0 × S) ↦ h q.2 := hh.comp measurable_snd
  exact (h1.mul h2).mul (h3.mul h4)

omit m [Bornology S] [LocalizedSpace S] in
private lemma lintegral_cutIntegrand_marks (N : ℝ≥0 → Ω → ℝ≥0∞) (h : ℝ≥0 × S → ℝ≥0∞) (G : Set Ω) (r : ℝ≥0)
    (ν : Measure (ℝ≥0 × S)) (ω : Ω) :
    ∫⁻ p, cutIntegrand N h G r p.1 ω p.2 ∂ν = G.indicator (fun ω ↦ ∫⁻ p in {p | p.1 < r}, N p.1 ω * h p ∂ν) ω := by
  by_cases hω : ω ∈ G
  · rw [Set.indicator_of_mem hω, ← lintegral_indicator (measurableSet_fst_lt r)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p.1 < r <;> simp [cutIntegrand, hω, hp, Set.indicator]
  · simp [cutIntegrand, hω]

omit [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S] [LocalizedSpace S] in
private lemma lintegral_cutIntegrand_event {N : ℝ≥0 → Ω → ℝ≥0∞} (hNr : ∀ t, Measurable (N t)) (h : ℝ≥0 × S → ℝ≥0∞) {G : Set Ω}
    (hG : MeasurableSet G) (r : ℝ≥0) (p : ℝ≥0 × S) : ∫⁻ ω, cutIntegrand N h G r p.1 ω p.2 ∂P =
      {p : ℝ≥0 × S | p.1 < r}.indicator (fun p ↦ (∫⁻ ω in G, N p.1 ω ∂P) * h p) p := by
  by_cases hp : p.1 < r
  · rw [Set.indicator_of_mem (show p ∈ {p : ℝ≥0 × S | p.1 < r} from hp), ← lintegral_indicator hG,
      ← lintegral_mul_const _ ((hNr p.1).indicator hG)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ G <;> simp [cutIntegrand, hω, hp, Set.indicator]
  · simp [cutIntegrand, hp, Set.indicator]

omit [IsProbabilityMeasure P] [Bornology S] [LocalizedSpace S] in
private lemma setLIntegral_eq_lintegral_markedLIntegral (N : ℝ≥0 → Ω → ℝ≥0∞) (h : ℝ≥0 × S → ℝ≥0∞) {G : Set Ω}
    (hG : MeasurableSet G) (r : ℝ≥0) :
    ∫⁻ ω in G, ∫⁻ p in {p | p.1 < r}, N p.1 ω * h p ∂ξ ω ∂P = ∫⁻ ω, markedLIntegral (cutIntegrand N h G r) ξ ω ∂P := by
  have e (ω : Ω) : markedLIntegral (cutIntegrand N h G r) ξ ω =
      G.indicator (fun ω ↦ ∫⁻ p in {p | p.1 < r}, N p.1 ω * h p ∂ξ ω) ω := by
    rw [markedLIntegral, lintegral_cutIntegrand_marks]
    by_cases hω : ω ∈ G <;> simp [hω]
  rw [← lintegral_indicator hG]
  exact lintegral_congr fun ω ↦ (e ω).symm

omit [Bornology S] [LocalizedSpace S] in
private lemma lintegral_cutIntegrand_swap [SFinite μ] {N : ℝ≥0 → Ω → ℝ≥0∞} (hNm : Measurable fun p : ℝ≥0 × Ω ↦ N p.1 p.2)
    {h : ℝ≥0 × S → ℝ≥0∞} (hh : Measurable h) {G : Set Ω} (hG : MeasurableSet G) (r : ℝ≥0) :
    ∫⁻ ω, ∫⁻ p, cutIntegrand N h G r p.1 ω p.2 ∂μ ∂P = ∫⁻ p in {p | p.1 < r}, (∫⁻ ω in G, N p.1 ω ∂P) * h p ∂μ := by
  have hNr (t : ℝ≥0) : Measurable (N t) := hNm.comp measurable_prodMk_left
  rw [lintegral_lintegral_swap (measurable_uncurry_cutIntegrand hNm hh hG r).aemeasurable,
    ← lintegral_indicator (measurableSet_fst_lt r)]
  exact lintegral_congr (lintegral_cutIntegrand_event hNr h hG r)

/-- The compensation formula on an event `G`, for a product `N_t h (t, x)` where `N` and `1_G h` are
predictable. -/
private lemma setLIntegral_setLIntegral_eq [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) (hμ : ∀ᵐ ω ∂P, ξh ω = μ) {N : ℝ≥0 → Ω → ℝ≥0∞}
    (hN : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ N p.1 p.2) {h : ℝ≥0 × S → ℝ≥0∞} (hh : Measurable h) {G : Set Ω}
    (hG : MeasurableSet G) (hpred : IsPredictableOnMarks 𝓕 fun t ω x ↦ G.indicator 1 ω * h (t, x)) (r : ℝ≥0) :
    ∫⁻ ω in G, ∫⁻ p in {p | p.1 < r}, N p.1 ω * h p ∂ξ ω ∂P = ∫⁻ p in {p | p.1 < r}, (∫⁻ ω in G, N p.1 ω ∂P) * h p ∂μ := by
  have hμb := (isBoundedlyFinite_and_measure_zero hξh hμ).1
  have hμs : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
  have hNm : Measurable fun p : ℝ≥0 × Ω ↦ N p.1 p.2 :=
    hN.mono (Kallenberg.Internal.Compensator.node_predictable_le_product 𝓕) le_rfl
  exact (setLIntegral_eq_lintegral_markedLIntegral N h hG r).trans ((lintegral_markedLIntegral_eq h𝓕 hξh hμ
    (isPredictableOnMarks_cutIntegrand hN hpred r)).trans (lintegral_cutIntegrand_swap hNm hh hG r))

/-- The linear equation for the Laplace functional of a marked point process with the deterministic
compensator `μ`, on an event `G` such that `1_G (1 - e^{-f})` is predictable. -/
theorem laplaceBefore_add_setLIntegral_eq [StandardBorelSpace S] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hξ : IsMarkedPointProcess ξ P) (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) (hμ : ∀ᵐ ω ∂P, ξh ω = μ) {f : ℝ≥0 × S → ℝ≥0∞}
    (hf : Measurable f) (hb : Bornology.IsBounded (Function.support f)) {G : Set Ω} (hG : MeasurableSet G)
    (hpred : IsPredictableOnMarks 𝓕 fun t ω x ↦ G.indicator 1 ω * ENNReal.oneSubExpNeg (f (t, x))) (r : ℝ≥0) :
    laplaceBefore P ξ f G r + ∫⁻ t in Set.Iio r, laplaceBefore P ξ f G t ∂timeWeight μ f = P G := by
  have hN := measurable_predictable_expNegENN hξh hf
  have hNr : Measurable fun ω ↦ expNegENN (∫⁻ q in {q | q.1 < r}, f q ∂ξ ω) :=
    (hN.mono (Kallenberg.Internal.Compensator.node_predictable_le_product 𝓕) le_rfl).comp measurable_prodMk_left
  have hpath : ∀ᵐ ω ∂P, expNegENN (∫⁻ q in {q | q.1 < r}, f q ∂ξ ω) + ∫⁻ p in {p | p.1 < r},
      expNegENN (∫⁻ q in {q | q.1 < p.1}, f q ∂ξ ω) * ENNReal.oneSubExpNeg (f p) ∂ξ ω = 1 := by
    filter_upwards [hξ.ae_isPointMeasure, hξ.ae_le_one] with ω h1 h2
    exact expNegENN_add_setLIntegral_eq_one (hξh.source.isBoundedlyFinite ω) h1 h2 hf hb r
  have hh : Measurable fun p ↦ ENNReal.oneSubExpNeg (f p) := measurable_oneSubExpNeg.comp hf
  have hc := setLIntegral_setLIntegral_eq h𝓕 hξh hμ (N := fun t ω ↦ expNegENN (∫⁻ q in {q | q.1 < t}, f q ∂ξ ω)) hN hh hG hpred r
  rw [setLIntegral_timeWeight hf (measurable_laplaceBefore f G)]
  simp only [laplaceBefore]
  rw [← hc, ← lintegral_add_left hNr, setLIntegral_congr_fun_ae hG (g := fun _ ↦ 1), setLIntegral_one]
  filter_upwards [hpath] with ω hω _ using hω

omit m [IsProbabilityMeasure P] [LocalizedSpace S] in
private lemma exists_forall_setLIntegral_eq {f : ℝ≥0 × S → ℝ≥0∞} (hb : Bornology.IsBounded (Function.support f)) :
    ∃ r : ℝ≥0, ∀ ν : Measure (ℝ≥0 × S), ∫⁻ p in {p | p.1 < r}, f p ∂ν = ∫⁻ p, f p ∂ν := by
  obtain ⟨r, hr⟩ := hb.image_fst.bddAbove
  refine ⟨r + 1, fun ν ↦ ?_⟩
  rw [← lintegral_indicator (measurableSet_fst_lt _)]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : f p = 0
  · simp [Set.indicator, hp]
  · have hpr : p ∈ {p : ℝ≥0 × S | p.1 < r + 1} := lt_of_le_of_lt (hr ⟨p, hp, rfl⟩) (lt_add_one r)
    exact Set.indicator_of_mem hpr _

end Laplace

/-! ### Independence -/

section Independence

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S]
  [LocalizedSpace S] {𝓕 : Filtration ℝ≥0 m} {ξ ξh : Ω → Measure (ℝ≥0 × S)} {μ : Measure (ℝ≥0 × S)}

/-- The integral of a function that vanishes at the times `≤ s` is independent of the events of
`𝓕 s`, in terms of Laplace functionals. -/
theorem setLIntegral_expNegENN_eq [StandardBorelSpace S] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hξ : IsMarkedPointProcess ξ P) (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) (hμ : ∀ᵐ ω ∂P, ξh ω = μ) {f : ℝ≥0 × S → ℝ≥0∞}
    (hf : Measurable f) (hb : Bornology.IsBounded (Function.support f)) {s : ℝ≥0} (hs : ∀ p : ℝ≥0 × S, p.1 ≤ s → f p = 0)
    {G : Set Ω} (hG : MeasurableSet[𝓕 s] G) :
    ∫⁻ ω in G, expNegENN (∫⁻ p, f p ∂ξ ω) ∂P = P G * ∫⁻ ω, expNegENN (∫⁻ p, f p ∂ξ ω) ∂P := by
  obtain ⟨hμb, hμ0⟩ := isBoundedlyFinite_and_measure_zero hξh hμ
  have hfin := isFiniteMeasure_timeWeight hμb hf hb
  have hh : Measurable fun p ↦ ENNReal.oneSubExpNeg (f p) := measurable_oneSubExpNeg.comp hf
  have h1 := isPredictableOnMarks_const (𝓕 := 𝓕) (Ω := Ω) hh
  have hpG : IsPredictableOnMarks 𝓕 fun t ω x ↦ G.indicator 1 ω * ENNReal.oneSubExpNeg (f (t, x)) := by
    have h2 : Measurable[𝓕.predictable] ((Set.Ioi s ×ˢ G).indicator fun _ : ℝ≥0 × Ω ↦ (1 : ℝ≥0∞)) :=
      Measurable.indicator measurable_const (measurableSet_predictable_Ioi_prod hG)
    have h3 : Measurable[𝓕.predictable.prod inferInstance] fun p : (ℝ≥0 × Ω) × S ↦
        (Set.Ioi s ×ˢ G).indicator (fun _ : ℝ≥0 × Ω ↦ (1 : ℝ≥0∞)) p.1 := h2.comp (@measurable_fst _ _ 𝓕.predictable _)
    have h4 := Measurable.mul h3 h1
    refine (congrArg (@Measurable _ _ (𝓕.predictable.prod inferInstance) _) (funext fun p ↦ ?_)).mp h4
    rcases le_or_gt p.1.1 s with hp | hp
    · simp [hs (p.1.1, p.2) hp, oneSubExpNeg_zero]
    · by_cases hω : p.1.2 ∈ G <;> simp [Set.indicator, hp, hω]
  have hpu : IsPredictableOnMarks 𝓕 fun t ω x ↦ (Set.univ : Set Ω).indicator 1 ω * ENNReal.oneSubExpNeg (f (t, x)) := by
    simpa using h1
  have eG := laplaceBefore_add_setLIntegral_eq h𝓕 hξ hξh hμ hf hb (𝓕.le s G hG) hpG
  have eu := laplaceBefore_add_setLIntegral_eq h𝓕 hξ hξh hμ hf hb MeasurableSet.univ hpu
  have eu' (r : ℝ≥0) : P G * laplaceBefore P ξ f Set.univ r +
      ∫⁻ t in Set.Iio r, P G * laplaceBefore P ξ f Set.univ t ∂timeWeight μ f = P G := by
    rw [lintegral_const_mul _ (measurable_laplaceBefore f _), ← mul_add, eu r, measure_univ, mul_one]
  have h := eq_of_add_setLIntegral_Iio_eq (timeWeight_zero hμ0) (measure_ne_top P G) eG eu'
  obtain ⟨r, hr⟩ := exists_forall_setLIntegral_eq hb
  have h' := congrFun h r
  simpa only [laplaceBefore, hr, Measure.restrict_univ] using h'

/-- The Laplace functional factorizes for two functions carried by disjoint sets of times. -/
theorem lintegral_expNegENN_add_eq_mul [StandardBorelSpace S] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hξ : IsMarkedPointProcess ξ P) (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) (hμ : ∀ᵐ ω ∂P, ξh ω = μ) {f₁ f₂ : ℝ≥0 × S → ℝ≥0∞}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hb₁ : Bornology.IsBounded (Function.support f₁))
    (hb₂ : Bornology.IsBounded (Function.support f₂)) {D : Set ℝ≥0} (hD : MeasurableSet D)
    (h₁ : ∀ p : ℝ≥0 × S, p.1 ∈ D → f₁ p = 0) (h₂ : ∀ p : ℝ≥0 × S, p.1 ∉ D → f₂ p = 0) :
    ∫⁻ ω, expNegENN (∫⁻ p, f₁ p + f₂ p ∂ξ ω) ∂P =
      (∫⁻ ω, expNegENN (∫⁻ p, f₁ p ∂ξ ω) ∂P) * ∫⁻ ω, expNegENN (∫⁻ p, f₂ p ∂ξ ω) ∂P := by
  obtain ⟨hμb, hμ0⟩ := isBoundedlyFinite_and_measure_zero hξh hμ
  have eq {f : ℝ≥0 × S → ℝ≥0∞} (hf : Measurable f) (hb : Bornology.IsBounded (Function.support f)) (r : ℝ≥0) :
      laplaceBefore P ξ f Set.univ r + ∫⁻ t in Set.Iio r, laplaceBefore P ξ f Set.univ t ∂timeWeight μ f = 1 := by
    have hh : Measurable fun p ↦ ENNReal.oneSubExpNeg (f p) := measurable_oneSubExpNeg.comp hf
    have hpu : IsPredictableOnMarks 𝓕 fun t ω x ↦ (Set.univ : Set Ω).indicator 1 ω * ENNReal.oneSubExpNeg (f (t, x)) := by
      simpa using isPredictableOnMarks_const (𝓕 := 𝓕) (Ω := Ω) hh
    rw [laplaceBefore_add_setLIntegral_eq h𝓕 hξ hξh hμ hf hb MeasurableSet.univ hpu r, measure_univ]
  have hb : Bornology.IsBounded (Function.support fun p ↦ f₁ p + f₂ p) := by
    refine (hb₁.union hb₂).subset fun p hp ↦ ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hp (by simp [h.1, h.2])
  have hor (p : ℝ≥0 × S) : f₁ p = 0 ∨ f₂ p = 0 := (em (p.1 ∈ D)).imp (h₁ p) (h₂ p)
  have hfin₁ := isFiniteMeasure_timeWeight hμb hf₁ hb₁
  have hfin₂ := isFiniteMeasure_timeWeight hμb hf₂ hb₂
  have hmul := mul_add_setLIntegral_Iio_eq_one (eq hf₁ hb₁) (eq hf₂ hb₂) (timeWeight_eq_zero hD h₁)
    (timeWeight_eq_zero hD.compl h₂)
  have hsum := eq (f := fun p ↦ f₁ p + f₂ p) (hf₁.add hf₂) hb
  rw [timeWeight_add hf₁ hor] at hsum
  have h0 : (timeWeight μ f₁ + timeWeight μ f₂) {0} = 0 := by
    rw [Measure.add_apply, timeWeight_zero hμ0, timeWeight_zero hμ0, add_zero]
  have h := eq_of_add_setLIntegral_Iio_eq h0 ENNReal.one_ne_top hsum hmul
  have hmono {f : ℝ≥0 × S → ℝ≥0∞} (hb : Bornology.IsBounded (Function.support f)) :
      ∃ r₀ : ℝ≥0, ∀ r ≥ r₀, ∀ ν : Measure (ℝ≥0 × S), ∫⁻ p in {p | p.1 < r}, f p ∂ν = ∫⁻ p, f p ∂ν := by
    obtain ⟨r₀, hr₀⟩ := exists_forall_setLIntegral_eq hb
    refine ⟨r₀, fun r hr ν ↦ le_antisymm (setLIntegral_le_lintegral _ _) ?_⟩
    rw [← hr₀ ν]
    exact lintegral_mono_set fun p hp ↦ lt_of_lt_of_le hp hr
  obtain ⟨r, hr⟩ := hmono hb
  obtain ⟨s, hs⟩ := hmono hb₁
  obtain ⟨t, ht⟩ := hmono hb₂
  have h' := congrFun h (max r (max s t))
  simpa only [laplaceBefore, hr _ (le_max_left _ _), hs _ ((le_max_left _ _).trans (le_max_right _ _)),
    ht _ ((le_max_right _ _).trans (le_max_right _ _)), Measure.restrict_univ] using h'

omit [MeasurableSpace S] [LocalizedSpace S] in
private lemma isBounded_support_indicator {f : ℝ≥0 × S → ℝ≥0∞} (hb : Bornology.IsBounded (Function.support f))
    (A : Set (ℝ≥0 × S)) : Bornology.IsBounded (Function.support (A.indicator f)) :=
  hb.subset fun p hp hf ↦ hp (by simp [Set.indicator, hf])

/-- The Laplace functional factorizes over finitely many disjoint sets of times. -/
theorem lintegral_expNegENN_sum_eq_prod [StandardBorelSpace S] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hξ : IsMarkedPointProcess ξ P) (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) (hμ : ∀ᵐ ω ∂P, ξh ω = μ) {f : ℝ≥0 × S → ℝ≥0∞}
    (hf : Measurable f) (hb : Bornology.IsBounded (Function.support f)) {ι : Type*} {B : ι → Set ℝ≥0}
    (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Function.onFun Disjoint B)) (J : Finset ι) :
    ∫⁻ ω, expNegENN (∑ i ∈ J, ∫⁻ p in B i ×ˢ Set.univ, f p ∂ξ ω) ∂P =
      ∏ i ∈ J, ∫⁻ ω, expNegENN (∫⁻ p in B i ×ˢ Set.univ, f p ∂ξ ω) ∂P := by
  classical
  have hBm (i : ι) : MeasurableSet (B i ×ˢ (Set.univ : Set S)) := (hB i).prod MeasurableSet.univ
  induction J using Finset.induction_on with
  | empty => simp [expNegENN_zero]
  | insert a J ha ih =>
    have hm (i : ι) : Measurable ((B i ×ˢ (Set.univ : Set S)).indicator f) := hf.indicator (hBm i)
    have hm₁ : Measurable fun p ↦ ∑ i ∈ J, (B i ×ˢ (Set.univ : Set S)).indicator f p := Finset.measurable_sum J fun i _ ↦ hm i
    have hb₁ : Bornology.IsBounded (Function.support fun p ↦ ∑ i ∈ J, (B i ×ˢ (Set.univ : Set S)).indicator f p) :=
      hb.subset fun p hp h0 ↦ hp (Finset.sum_eq_zero fun i _ ↦ by simp [Set.indicator, h0])
    have key := lintegral_expNegENN_add_eq_mul h𝓕 hξ hξh hμ hm₁ (hm a) hb₁ (isBounded_support_indicator hb _) (hB a)
      (fun p hp ↦ Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem
        (fun h ↦ Set.disjoint_left.1 (hd (ne_of_mem_of_not_mem hi ha)) h.1 hp) f)
      (fun p hp ↦ Set.indicator_of_notMem (fun h ↦ hp h.1) f)
    simp only [lintegral_add_left hm₁, lintegral_finsetSum J fun i _ ↦ hm i, lintegral_indicator (hBm _)] at key
    rw [Finset.prod_insert ha, ← ih, mul_comm, ← key]
    refine lintegral_congr fun ω ↦ ?_
    rw [Finset.sum_insert ha, add_comm]

omit [IsProbabilityMeasure P] [Bornology S] [LocalizedSpace S] in
private lemma measurable_setLIntegral_comp (hξ : Measurable ξ) {f : ℝ≥0 × S → ℝ≥0∞} (hf : Measurable f) {A : Set (ℝ≥0 × S)}
    (hA : MeasurableSet A) : Measurable fun ω ↦ ∫⁻ p in A, f p ∂ξ ω := by
  simp only [← lintegral_indicator hA]
  exact (Measure.measurable_lintegral (hf.indicator hA)).comp hξ

omit [Bornology S] [LocalizedSpace S] in
private lemma marksOver_sum_restrict {n : ℕ} {B : Fin n → Set ℝ≥0} (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (Function.onFun Disjoint B)) (ν : Fin n → Measure (ℝ≥0 × S)) (i : Fin n) :
    (∑ j, (ν j).restrict (B j ×ˢ Set.univ)).marksOver (B i) = (ν i).marksOver (B i) := by
  refine Measure.ext fun C hC ↦ ?_
  rw [Kallenberg.Internal.PointProcesses.marksOver_apply _ (hB i) hC, Kallenberg.Internal.PointProcesses.marksOver_apply _ (hB i) hC, Measure.finsetSum_apply,
    Finset.sum_eq_single i]
  · rw [Measure.restrict_apply ((hB i).prod hC), Set.prod_inter_prod, Set.inter_self, Set.inter_univ]
  · intro j _ hj
    rw [Measure.restrict_apply ((hB i).prod hC), Set.prod_inter_prod, (hd hj.symm).inter_eq, Set.empty_prod, measure_empty]
  · simp

/-- Step for [kallenberg2021], Theorem 15.17: for a marked point process `ξ` with a deterministic
compensator, the random measures `ξ (B_i × ·)` are independent if the bounded sets `B_i` of times
are disjoint. -/
theorem hasIndepMarkedMasses_of_compensator_ae_eq [StandardBorelSpace S] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hξ : IsMarkedPointProcess ξ P) (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) (hμ : ∀ᵐ ω ∂P, ξh ω = μ) :
    HasIndepMarkedMasses ξ P := by
  -- The restriction of `ξ` to the union of the sets `B i` has the law of the sum of independent copies of its restrictions.
  intro n B hB _ hd
  have hξm := hξ.measurable
  have hbf (ω : Ω) : (ξ ω).IsBoundedlyFinite := hξh.source.isBoundedlyFinite ω
  have hBm (i : Fin n) : MeasurableSet (B i ×ˢ (Set.univ : Set S)) := (hB i).prod MeasurableSet.univ
  have hU : MeasurableSet (⋃ i, B i) := MeasurableSet.iUnion hB
  have hY (i : Fin n) : Measurable fun ω ↦ (ξ ω).marksOver (B i) := (measurable_marksOver_of_measurableSet (hB i)).comp hξm
  have hζ : IsRandomMeasure (fun ω ↦ (ξ ω).restrict ((⋃ i, B i) ×ˢ Set.univ)) P :=
    ⟨(Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hU.prod MeasurableSet.univ)).comp hξm, ae_of_all _ fun ω ↦ by
      have := hbf ω
      infer_instance⟩
  have hζ' : IsRandomMeasure (fun w : Fin n → Ω ↦ ∑ i, (ξ (w i)).restrict (B i ×ˢ Set.univ)) (Measure.pi fun _ ↦ P) := by
    refine ⟨Finset.measurable_sum _ fun i _ ↦ (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hBm i)).comp
      (hξm.comp (measurable_pi_apply i)), ae_of_all _ fun w ↦ ⟨fun A hA ↦ ?_⟩⟩
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun i _ ↦ (Measure.restrict_le_self A).trans_lt ((hbf (w i)).measure_lt_top_of_isBounded hA)
  have hid := Kallenberg.identDistrib_of_integral_expNeg_eq hζ hζ' fun f hf hb ↦ by
    have hf' : Measurable fun p ↦ (f p : ℝ≥0∞) := hf.coe_nnreal_ennreal
    have hb' : Bornology.IsBounded (Function.support fun p ↦ (f p : ℝ≥0∞)) := by simpa [Function.support] using hb
    have hm (i : Fin n) : Measurable fun ω ↦ ∫⁻ p in B i ×ˢ Set.univ, (f p : ℝ≥0∞) ∂ξ ω := measurable_setLIntegral_comp hξm hf' (hBm i)
    have hdis : Pairwise (Function.onFun Disjoint fun i ↦ B i ×ˢ (Set.univ : Set S)) := fun i j hij ↦
      Set.disjoint_left.2 fun p hp hp' ↦ Set.disjoint_left.1 (hd hij) hp.1 hp'.1
    have e1 (ω : Ω) : ∫⁻ p in (⋃ i, B i) ×ˢ Set.univ, (f p : ℝ≥0∞) ∂ξ ω = ∑ i, ∫⁻ p in B i ×ˢ Set.univ, (f p : ℝ≥0∞) ∂ξ ω := by
      rw [Set.iUnion_prod_const, lintegral_iUnion hBm hdis, tsum_fintype]
    simp only [e1, lintegral_finsetSum_measure, expNeg_sum]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin n ↦ P)
      fun i ω ↦ ENNReal.expNeg (∫⁻ p in B i ×ˢ Set.univ, (f p : ℝ≥0∞) ∂ξ ω)]
    simp only [← expNeg_sum]
    rw [Kallenberg.Internal.BrownianCalculus.integral_expNeg_eq_toReal (Finset.measurable_sum _ fun i _ ↦ hm i),
      lintegral_expNegENN_sum_eq_prod h𝓕 hξ hξh hμ hf' hb' hB hd, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ (Kallenberg.Internal.BrownianCalculus.integral_expNeg_eq_toReal (hm i)).symm
  have hΨ : Measurable fun (ν : Measure (ℝ≥0 × S)) (i : Fin n) ↦ ν.marksOver (B i) :=
    .of_eval fun i ↦ measurable_marksOver_of_measurableSet (hB i)
  have hmap := (hid.comp hΨ).map_eq
  have e2 : (fun (ν : Measure (ℝ≥0 × S)) (i : Fin n) ↦ ν.marksOver (B i)) ∘
      (fun ω ↦ (ξ ω).restrict ((⋃ i, B i) ×ˢ Set.univ)) = fun ω i ↦ (ξ ω).marksOver (B i) := by
    funext ω i
    simp only [Function.comp_apply]
    rw [marksOver_restrict_prod_univ _ hU (hB i), Set.inter_eq_left.2 (Set.subset_iUnion B i)]
  have e3 : (fun (ν : Measure (ℝ≥0 × S)) (i : Fin n) ↦ ν.marksOver (B i)) ∘
      (fun w : Fin n → Ω ↦ ∑ i, (ξ (w i)).restrict (B i ×ˢ Set.univ)) = fun w i ↦ (ξ (w i)).marksOver (B i) := by
    funext w i
    exact marksOver_sum_restrict hB hd (fun j ↦ ξ (w j)) i
  rw [e2, e3] at hmap
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hY i).aemeasurable, hmap]
  exact Measure.pi_map_pi (μ := fun _ : Fin n ↦ P) fun i ↦ (hY i).aemeasurable

/-- Step for [kallenberg2021], Theorem 15.17: for a marked point process with a deterministic
compensator, the restriction to `(t, ∞) × S` is independent of `𝓕 t`. -/
theorem indep_restrict_Ioi_of_compensator_ae_eq [StandardBorelSpace S] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hξ : IsMarkedPointProcess ξ P) (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) (hμ : ∀ᵐ ω ∂P, ξh ω = μ) (t : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict (Set.Ioi t ×ˢ Set.univ)) inferInstance) (𝓕 t) P := by
  have hA : MeasurableSet (Set.Ioi t ×ˢ (Set.univ : Set S)) := measurableSet_Ioi.prod MeasurableSet.univ
  have hY : Measurable fun ω ↦ (ξ ω).restrict (Set.Ioi t ×ˢ Set.univ) :=
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hA).comp hξ.measurable
  have hbf (ω : Ω) : ((ξ ω).restrict (Set.Ioi t ×ˢ Set.univ)).IsBoundedlyFinite := by
    have := hξh.source.isBoundedlyFinite ω
    infer_instance
  rw [Indep_iff]
  rintro _ G ⟨C, hC, rfl⟩ hG
  have hGm : MeasurableSet G := 𝓕.le t G hG
  by_cases h0 : P G = 0
  · rw [h0, mul_zero, measure_mono_null Set.inter_subset_right h0]
  have hQ : IsProbabilityMeasure (cond P G) := cond_isProbabilityMeasure h0
  have hid := Kallenberg.identDistrib_of_integral_expNeg_eq (P := cond P G) (P' := P) ⟨hY, ae_of_all _ hbf⟩ ⟨hY, ae_of_all _ hbf⟩
    fun f hf hb ↦ by
      have hf' : Measurable fun p ↦ (f p : ℝ≥0∞) := hf.coe_nnreal_ennreal
      have hb' : Bornology.IsBounded (Function.support fun p ↦ (f p : ℝ≥0∞)) := by simpa [Function.support] using hb
      have hm := measurable_setLIntegral_comp hξ.measurable hf' hA
      rw [Kallenberg.Internal.BrownianCalculus.integral_expNeg_eq_toReal hm, Kallenberg.Internal.BrownianCalculus.integral_expNeg_eq_toReal hm]
      congr 1
      have key := setLIntegral_expNegENN_eq h𝓕 hξ hξh hμ (hf'.indicator hA) (isBounded_support_indicator hb' _) (s := t)
        (fun p hp ↦ Set.indicator_of_notMem (fun h ↦ not_lt.2 hp h.1) _) hG
      simp only [lintegral_indicator hA] at key
      rw [ProbabilityTheory.cond, lintegral_smul_measure, key, smul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel h0 (measure_ne_top P G), one_mul]
  have h := hid.measure_mem_eq hC
  rw [cond_apply hGm] at h
  rw [Set.inter_comm, mul_comm, ← h, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top P G), one_mul]

end Independence

/-- [kallenberg2021], Theorem 15.17 (Watanabe, Jacod), (i) implies (ii), for any filtration: if the
compensator of an adapted `S`-marked point process `ξ` on `(0, ∞)` is almost surely the fixed
measure `μ`, then `ξ` is an extended Poisson process with `E ξ = μ`, and its restriction to
`(t, ∞) × S` is independent of `𝓕 t`, for every `t`. -/
theorem isExtendedPoissonProcess_of_compensator_ae_eq {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S] [LocalizedSpace S] [StandardBorelSpace S] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedPointProcess ξ P)
    (hξh : IsCompensatorMeasure 𝓕 P ξ ξh) {μ : Measure (ℝ≥0 × S)} (hμ : ∀ᵐ ω ∂P, ξh ω = μ) :
    IsExtendedPoissonProcess ξ P ∧ P.bind ξ = μ ∧
      ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict (Set.Ioi t ×ˢ Set.univ)) inferInstance) (𝓕 t) P :=
  ⟨(Kallenberg.hasIndepMarkedMasses_iff_isExtendedPoissonProcess hξ).1 (hasIndepMarkedMasses_of_compensator_ae_eq h𝓕 hξ hξh hμ),
    bind_eq_of_compensator_ae_eq h𝓕 hξh hμ, indep_restrict_Ioi_of_compensator_ae_eq h𝓕 hξ hξh hμ⟩

end Kallenberg.Internal.LevyProcesses
