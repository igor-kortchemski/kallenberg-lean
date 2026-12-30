/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks

/-! # Auxiliary results: Stieltjes calculus for paths, and the integral of a step process

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.PathsAndSteps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] pathVariation_zero

attribute [local instance] isLocallyFiniteMeasure_pathMeasure
  isLocallyFiniteMeasure_pathVariationMeasure

/-! ### Measures on the half-line and nondecreasing paths -/

section Measures

/-- Two measures without mass at `0` that agree on the intervals `(0, t]`, with finite values, are
equal. -/
private lemma measure_ext_Ioc_zero {μ ν : Measure ℝ≥0} (hμ : μ {0} = 0) (hν : ν {0} = 0)
    (hfin : ∀ t, μ (Set.Ioc 0 t) ≠ ∞) (h : ∀ t, μ (Set.Ioc 0 t) = ν (Set.Ioc 0 t)) : μ = ν := by
  have key (ρ : Measure ℝ≥0) (hρ : ρ {0} = 0) (t : ℝ≥0) : ρ (Set.Iic t) = ρ (Set.Ioc 0 t) := by
    refine le_antisymm ?_ (measure_mono fun s hs ↦ hs.2)
    calc ρ (Set.Iic t) ≤ ρ ({0} ∪ Set.Ioc 0 t) := measure_mono fun s hs ↦ by
          rcases eq_or_ne s 0 with rfl | h0
          · exact Or.inl rfl
          · exact Or.inr ⟨pos_iff_ne_zero.2 h0, hs⟩
      _ ≤ ρ {0} + ρ (Set.Ioc 0 t) := measure_union_le _ _
      _ = ρ (Set.Ioc 0 t) := by rw [hρ, zero_add]
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range Set.Iic) (fun n : ℕ ↦ Set.Iic (n : ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic _)) isPiSystem_Iic ?_
    (fun n ↦ ⟨n, rfl⟩) (fun n ↦ by rw [key μ hμ]; exact hfin n) ?_
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  · rintro _ ⟨t, rfl⟩
    rw [key μ hμ, key ν hν, h]

/-- The measure of a path has no mass at `0`. -/
theorem pathMeasure_singleton_zero {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : IsRightContinuous a) :
    pathMeasure a {0} = 0 := by
  rw [(Kallenberg.Internal.Compensator.pathMeasure_spec ha hac).2.1 0, Kallenberg.Internal.Compensator.pathJump_zero, ENNReal.ofReal_zero]

/-- A measure without mass at `0` and finite on the intervals `(0, t]` is the measure of the
nondecreasing right-continuous path `t ↦ ν (0, t]`. -/
theorem pathMeasure_toReal_measure_Ioc {ν : Measure ℝ≥0} (h0 : ν {0} = 0) (hfin : ∀ t, ν (Set.Ioc 0 t) ≠ ∞) :
    (Monotone fun t ↦ (ν (Set.Ioc 0 t)).toReal) ∧ (IsRightContinuous fun t ↦ (ν (Set.Ioc 0 t)).toReal) ∧
      pathMeasure (fun t ↦ (ν (Set.Ioc 0 t)).toReal) = ν := by
  have hmono : Monotone fun t ↦ (ν (Set.Ioc 0 t)).toReal := fun s t hst ↦
    ENNReal.toReal_mono (hfin t) (measure_mono (Set.Ioc_subset_Ioc_right hst))
  have hrc : IsRightContinuous fun t ↦ (ν (Set.Ioc 0 t)).toReal := by
    intro t
    have hset : ⋂ r > t, Set.Ioc 0 r = Set.Ioc 0 t := by
      ext s
      simp only [Set.mem_iInter, Set.mem_Ioc]
      exact ⟨fun h ↦ ⟨(h (t + 1) (lt_add_one t)).1, le_of_forall_gt_imp_ge_of_dense fun r hr ↦ (h r hr).2⟩,
        fun h r hr ↦ ⟨h.1, h.2.trans hr.le⟩⟩
    have h1 := tendsto_measure_biInter_gt (μ := ν) (s := fun r ↦ Set.Ioc 0 r) (a := t)
      (fun r _ ↦ measurableSet_Ioc.nullMeasurableSet) (fun i j _ hij ↦ Set.Ioc_subset_Ioc_right hij)
      ⟨t + 1, lt_add_one t, hfin _⟩
    rw [hset] at h1
    exact (ENNReal.tendsto_toReal (hfin t)).comp h1
  refine ⟨hmono, hrc, ?_⟩
  have hval (t : ℝ≥0) : pathMeasure (fun t ↦ (ν (Set.Ioc 0 t)).toReal) (Set.Ioc 0 t) = ν (Set.Ioc 0 t) := by
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hmono hrc).1 0 t]
    simp [ENNReal.ofReal_toReal (hfin t)]
  exact measure_ext_Ioc_zero (pathMeasure_singleton_zero hmono hrc) h0 (fun t ↦ by rw [hval]; exact hfin t) hval

/-- A nondecreasing right-continuous path is continuous iff its measure has no atom. -/
theorem continuous_iff_pathMeasure_singleton {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : IsRightContinuous a) :
    Continuous a ↔ ∀ t, pathMeasure a {t} = 0 := by
  have hspec := (Kallenberg.Internal.Compensator.pathMeasure_spec ha hac).2.1
  have hle (t : ℝ≥0) : Function.leftLim a t ≤ a t := ha.leftLim_le le_rfl
  constructor
  · intro hc t
    have h := (ha.continuousWithinAt_Iio_iff_leftLim_eq (x := t)).1 hc.continuousWithinAt
    rw [hspec t, pathJump, h, sub_self, ENNReal.ofReal_zero]
  · intro h
    refine continuous_iff_continuousAt.2 fun t ↦ continuousAt_iff_continuous_left'_right'.2 ⟨?_, hac t⟩
    have h1 := h t
    rw [hspec t, ENNReal.ofReal_eq_zero, pathJump, sub_nonpos] at h1
    exact (ha.continuousWithinAt_Iio_iff_leftLim_eq (x := t)).2 (le_antisymm (hle t) h1)

end Measures

/-! ### Paths with increments controlled by a nondecreasing path -/

section Control

variable {x y g : ℝ≥0 → ℝ}

/-- If the increments of `x` are at most those of `g`, the variation of `x` on `[s, t]` is at most
`g t - g s`. -/
theorem eVariationOn_Icc_le_of_abs_sub_le (h : ∀ s t, s ≤ t → |x t - x s| ≤ g t - g s) (s t : ℝ≥0) :
    eVariationOn x (Set.Icc s t) ≤ ENNReal.ofReal (g t - g s) := by
  have hg : Monotone g := fun a b hab ↦ sub_nonneg.1 ((abs_nonneg _).trans (h a b hab))
  refine iSup_le ?_
  rintro ⟨n, u, hu, hus⟩
  calc ∑ i ∈ Finset.range n, edist (x (u (i + 1))) (x (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (g (u (i + 1)) - g (u i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (h _ _ (hu i.le_succ))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (g (u (i + 1)) - g (u i))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.2 (hg (hu i.le_succ))).symm
    _ ≤ ENNReal.ofReal (g t - g s) := by
        rw [Finset.sum_range_sub fun i ↦ g (u i)]
        exact ENNReal.ofReal_le_ofReal (sub_le_sub (hg (hus n).2) (hg (hus 0).1))

/-- If the increments of `x` are at most those of `g`, then `x` has locally finite variation. -/
theorem locallyBoundedVariationOn_of_abs_sub_le (h : ∀ s t, s ≤ t → |x t - x s| ≤ g t - g s) :
    LocallyBoundedVariationOn x Set.univ := fun s t _ _ ↦ by
  rw [BoundedVariationOn, Set.univ_inter]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_Icc_le_of_abs_sub_le h s t)

/-- If the increments of `x` are at most those of `g`, then `|dx| ≤ dg`, for right-continuous paths.
-/
theorem pathVariationMeasure_le_of_abs_sub_le (hrc : IsRightContinuous x) (hgc : IsRightContinuous g)
    (h : ∀ s t, s ≤ t → |x t - x s| ≤ g t - g s) : pathVariationMeasure x ≤ pathMeasure g := by
  have hx := locallyBoundedVariationOn_of_abs_sub_le h
  have hv := isRightContinuous_pathVariation hx hrc
  have hmono : Monotone fun t ↦ g t - pathVariation x t := fun s t hst ↦ by
    have h1 := pathVariation_add_eVariationOn hx hst
    have h2 : (eVariationOn x (Set.Icc s t)).toReal ≤ g t - g s :=
      ENNReal.toReal_le_of_le_ofReal ((abs_nonneg _).trans (h s t hst)) (eVariationOn_Icc_le_of_abs_sub_le h s t)
    dsimp only
    linarith
  have h3 := pathMeasure_add (monotone_pathVariation hx) hv hmono (hgc.continuous_comp₂ hv continuous_sub)
  have h4 : (fun t ↦ pathVariation x t + (g t - pathVariation x t)) = g := by
    funext t
    ring
  rw [h4] at h3
  rw [h3]
  exact Measure.le_add_right le_rfl

/-- `|d(x + y)| ≤ |dx| + |dy|`. -/
theorem pathVariationMeasure_add_le (hx : LocallyBoundedVariationOn x Set.univ) (hxc : IsRightContinuous x)
    (hy : LocallyBoundedVariationOn y Set.univ) (hyc : IsRightContinuous y) :
    pathVariationMeasure (fun t ↦ x t + y t) ≤ pathVariationMeasure x + pathVariationMeasure y := by
  have h1 := isRightContinuous_pathVariation hx hxc
  have h2 := isRightContinuous_pathVariation hy hyc
  rw [pathVariationMeasure, pathVariationMeasure.eq_def x, pathVariationMeasure.eq_def y,
    ← pathMeasure_add (monotone_pathVariation hx) h1 (monotone_pathVariation hy) h2]
  refine pathVariationMeasure_le_of_abs_sub_le (hxc.continuous_comp₂ hyc continuous_add)
    (h1.continuous_comp₂ h2 continuous_add) fun s t hst ↦ ?_
  have h1 := abs_sub_le_pathVariation_sub hx hst
  have h2 := abs_sub_le_pathVariation_sub hy hst
  have h3 := abs_add_le (x t - x s) (y t - y s)
  rw [show x t + y t - (x s + y s) = x t - x s + (y t - y s) by ring]
  linarith

/-- The variation of `c x` is `|c|` times that of `x`. -/
theorem eVariationOn_const_mul (c : ℝ) (x : ℝ≥0 → ℝ) (s : Set ℝ≥0) :
    eVariationOn (fun t ↦ c * x t) s = ‖c‖ₑ * eVariationOn x s := by
  simp only [eVariationOn, ENNReal.mul_iSup, Finset.mul_sum]
  refine iSup_congr fun p ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [edist_eq_enorm_sub, edist_eq_enorm_sub, ← mul_sub, enorm_mul]

/-- The variation of `c x` on `[0, t]` is `|c|` times that of `x`. -/
theorem pathVariation_const_mul (c : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    pathVariation (fun t ↦ c * x t) t = |c| * pathVariation x t := by
  rw [pathVariation, eVariationOn_const_mul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs, pathVariation]

/-- A difference of paths of locally finite variation has locally finite variation. -/
theorem locallyBoundedVariationOn_sub (hx : LocallyBoundedVariationOn x Set.univ)
    (hy : LocallyBoundedVariationOn y Set.univ) : LocallyBoundedVariationOn (fun t ↦ x t - y t) Set.univ := by
  have h := locallyBoundedVariationOn_add hx (locallyBoundedVariationOn_const_mul hy (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

end Control

/-! ### The two monotone parts of a path -/

section Parts

variable {x : ℝ≥0 → ℝ}

/-- The nondecreasing path `(|x|_t + (x t - x 0)) / 2`. -/
local notation "posP" x:max => fun r : ℝ≥0 ↦ (pathVariation x r + (x r - x 0)) / 2

/-- The nondecreasing path `(|x|_t - (x t - x 0)) / 2`. -/
local notation "negP" x:max => fun r : ℝ≥0 ↦ (pathVariation x r - (x r - x 0)) / 2

private lemma posP_spec (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    Monotone (posP x) ∧ IsRightContinuous (posP x) := by
  refine ⟨fun s t hst ↦ ?_, ?_⟩
  · have h := abs_le.1 (abs_sub_le_pathVariation_sub hx hst)
    dsimp only
    linarith [h.1]
  · exact (isRightContinuous_pathVariation hx hrc).continuous_comp₂ hrc
      (φ := fun a b ↦ (a + (b - x 0)) / 2) (by fun_prop)

private lemma negP_spec (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    Monotone (negP x) ∧ IsRightContinuous (negP x) := by
  refine ⟨fun s t hst ↦ ?_, ?_⟩
  · have h := abs_le.1 (abs_sub_le_pathVariation_sub hx hst)
    dsimp only
    linarith [h.2]
  · exact (isRightContinuous_pathVariation hx hrc).continuous_comp₂ hrc
      (φ := fun a b ↦ (a - (b - x 0)) / 2) (by fun_prop)

private lemma pathMeasure_posP_le (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    pathMeasure (posP x) ≤ pathVariationMeasure x := by
  rw [← pathMeasure_posPart_add_negPart hx hrc]
  exact Measure.le_add_right le_rfl

private lemma pathMeasure_negP_le (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    pathMeasure (negP x) ≤ pathVariationMeasure x := by
  rw [← pathMeasure_posPart_add_negPart hx hrc]
  exact Measure.le_add_left le_rfl

/-- The measure `|dx|` has no mass at `0`. -/
theorem pathVariationMeasure_singleton_zero (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    pathVariationMeasure x {0} = 0 :=
  pathMeasure_singleton_zero (monotone_pathVariation hx) (isRightContinuous_pathVariation hx hrc)

/-- The mass of `(0, t]` for `|dx|` is finite. -/
theorem pathVariationMeasure_Ioc_lt_top (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) (t : ℝ≥0) :
    pathVariationMeasure x (Set.Ioc 0 t) < ∞ :=
  pathMeasure_lt_top (monotone_pathVariation hx) (isRightContinuous_pathVariation hx hrc) t

/-- For a continuous path `x`, the measure `|dx|` has no atom. -/
theorem pathVariationMeasure_singleton (hx : LocallyBoundedVariationOn x Set.univ) (hc : Continuous x) (t : ℝ≥0) :
    pathVariationMeasure x {t} = 0 :=
  (continuous_iff_pathMeasure_singleton (monotone_pathVariation hx)
    (isRightContinuous_pathVariation hx hc.isRightContinuous)).1 (continuous_pathVariation hx hc) t

/-- If the increments of `x` are those of `a - b`, with `a` and `b` nondecreasing, the measures
satisfy `dx⁺ + db = dx⁻ + da`. -/
private lemma pathMeasure_posP_add (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    {a b : ℝ≥0 → ℝ} (ha : Monotone a) (hac : IsRightContinuous a) (hb : Monotone b) (hbc : IsRightContinuous b)
    (h : ∀ t, x t - x 0 = a t - b t) :
    pathMeasure (posP x) + pathMeasure b = pathMeasure (negP x) + pathMeasure a := by
  rw [← pathMeasure_add (posP_spec hx hrc).1 (posP_spec hx hrc).2 hb hbc,
    ← pathMeasure_add (negP_spec hx hrc).1 (negP_spec hx hrc).2 ha hac]
  congr 1
  funext t
  linarith [h t]

/-- If `x - x 0 = a - b`, with `a` and `b` nondecreasing, then `|dx| ≤ da + db`. -/
theorem pathVariationMeasure_le_add (hrc : IsRightContinuous x)
    {a b : ℝ≥0 → ℝ} (ha : Monotone a) (hac : IsRightContinuous a) (hb : Monotone b) (hbc : IsRightContinuous b)
    (h : ∀ t, x t - x 0 = a t - b t) : pathVariationMeasure x ≤ pathMeasure a + pathMeasure b := by
  rw [← pathMeasure_add ha hac hb hbc]
  refine pathVariationMeasure_le_of_abs_sub_le hrc (hac.continuous_comp₂ hbc continuous_add) fun s t hst ↦ ?_
  have h1 := h s
  have h2 := h t
  have h3 := ha hst
  have h4 := hb hst
  rw [abs_le]
  constructor <;> linarith

/-- If `x - x 0 = a - b`, with `a` and `b` nondecreasing, then `∫ v dx = ∫ v da - ∫ v db` for `v`
integrable for `da` and `db`. -/
theorem pathIntegral_eq_sub (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    {a b : ℝ≥0 → ℝ} (ha : Monotone a) (hac : IsRightContinuous a) (hb : Monotone b) (hbc : IsRightContinuous b)
    (h : ∀ t, x t - x 0 = a t - b t) {v : ℝ≥0 → ℝ} {t : ℝ≥0} (hva : IntegrableOn v (Set.Ioc 0 t) (pathMeasure a))
    (hvb : IntegrableOn v (Set.Ioc 0 t) (pathMeasure b)) :
    pathIntegral v x t = (∫ s in Set.Ioc 0 t, v s ∂pathMeasure a) - ∫ s in Set.Ioc 0 t, v s ∂pathMeasure b := by
  have hv : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x) :=
    (hva.add_measure hvb).mono_measure (pathVariationMeasure_le_add hrc ha hac hb hbc h)
  have h1 := congrArg (fun μ : Measure ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, v s ∂μ) (pathMeasure_posP_add hx hrc ha hac hb hbc h)
  simp only [Measure.restrict_add] at h1
  rw [integral_add_measure (hv.mono_measure (pathMeasure_posP_le hx hrc)) hvb,
    integral_add_measure (hv.mono_measure (pathMeasure_negP_le hx hrc)) hva] at h1
  rw [pathIntegral]
  linarith

/-- If `x - x 0 = a - b`, with `a` and `b` nondecreasing and `da`, `db` mutually singular, then
`|dx| = da + db`. -/
private lemma pathVariationMeasure_eq_add (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    {a b : ℝ≥0 → ℝ} (ha : Monotone a) (hac : IsRightContinuous a) (hb : Monotone b) (hbc : IsRightContinuous b)
    (h : ∀ t, x t - x 0 = a t - b t) {E : Set ℝ≥0} (hE : MeasurableSet E) (hEa : pathMeasure a E = 0)
    (hEb : pathMeasure b Eᶜ = 0) : pathVariationMeasure x = pathMeasure a + pathMeasure b := by
  refine le_antisymm (pathVariationMeasure_le_add hrc ha hac hb hbc h) (Measure.le_iff.2 fun S hS ↦ ?_)
  have h1 := pathMeasure_posP_add hx hrc ha hac hb hbc h
  have hA : pathMeasure a S ≤ pathMeasure (posP x) S := by
    calc pathMeasure a S = pathMeasure a (S ∩ Eᶜ) := by
          rw [← measure_inter_add_sdiff S hE, measure_mono_null Set.inter_subset_right hEa, zero_add,
            Set.sdiff_eq_compl_inter, Set.inter_comm]
      _ ≤ pathMeasure (negP x) (S ∩ Eᶜ) + pathMeasure a (S ∩ Eᶜ) := le_add_self
      _ = pathMeasure (posP x) (S ∩ Eᶜ) + pathMeasure b (S ∩ Eᶜ) := by
          rw [← Measure.add_apply, ← Measure.add_apply, h1]
      _ = pathMeasure (posP x) (S ∩ Eᶜ) := by rw [measure_mono_null Set.inter_subset_right hEb, add_zero]
      _ ≤ pathMeasure (posP x) S := measure_mono Set.inter_subset_left
  have hB : pathMeasure b S ≤ pathMeasure (negP x) S := by
    calc pathMeasure b S = pathMeasure b (S ∩ E) := by
          rw [← measure_inter_add_sdiff S hE, Set.sdiff_eq_compl_inter, measure_mono_null Set.inter_subset_left hEb,
            add_zero]
      _ ≤ pathMeasure (posP x) (S ∩ E) + pathMeasure b (S ∩ E) := le_add_self
      _ = pathMeasure (negP x) (S ∩ E) + pathMeasure a (S ∩ E) := by
          rw [← Measure.add_apply, ← Measure.add_apply, h1]
      _ = pathMeasure (negP x) (S ∩ E) := by rw [measure_mono_null Set.inter_subset_right hEa, add_zero]
      _ ≤ pathMeasure (negP x) S := measure_mono Set.inter_subset_left
  rw [← pathMeasure_posPart_add_negPart hx hrc]
  exact add_le_add hA hB

/-! ### Linearity in the integrand -/

variable {v w : ℝ≥0 → ℝ} {t : ℝ≥0}

/-- The integral `∫ v dx` over `(0, t]` depends only on the class of `v` for `|dx|` on `(0, t]`. -/
theorem pathIntegral_congr_ae (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (h : v =ᵐ[(pathVariationMeasure x).restrict (Set.Ioc 0 t)] w) : pathIntegral v x t = pathIntegral w x t := by
  rw [pathIntegral, pathIntegral]
  congr 1
  · exact integral_congr_ae (ae_mono (Measure.restrict_mono_measure (pathMeasure_posP_le hx hrc) _) h)
  · exact integral_congr_ae (ae_mono (Measure.restrict_mono_measure (pathMeasure_negP_le hx hrc) _) h)

/-- The integral `∫ v dx` over `(0, t]` depends only on the values of `v` on `(0, t]`. -/
theorem pathIntegral_congr (x : ℝ≥0 → ℝ) (h : ∀ s, 0 < s → s ≤ t → v s = w s) :
    pathIntegral v x t = pathIntegral w x t := by
  rw [pathIntegral, pathIntegral]
  congr 1 <;> exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ h s hs.1 hs.2

/-- The integral over `(0, 0]` is `0`. -/
theorem pathIntegral_zero_time (v x : ℝ≥0 → ℝ) : pathIntegral v x 0 = 0 := by
  simp [pathIntegral]

attribute [local simp] pathIntegral_zero_time

/-- The integral of a sum of integrable functions. -/
theorem pathIntegral_add (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hv : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x))
    (hw : IntegrableOn w (Set.Ioc 0 t) (pathVariationMeasure x)) :
    pathIntegral (fun s ↦ v s + w s) x t = pathIntegral v x t + pathIntegral w x t := by
  have h1 := pathMeasure_posP_le hx hrc
  have h2 := pathMeasure_negP_le hx hrc
  simp only [pathIntegral]
  rw [integral_add (hv.mono_measure h1) (hw.mono_measure h1), integral_add (hv.mono_measure h2) (hw.mono_measure h2)]
  ring

/-- The integral of a multiple of a function. -/
theorem pathIntegral_const_mul (c : ℝ) (v x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    pathIntegral (fun s ↦ c * v s) x t = c * pathIntegral v x t := by
  simp only [pathIntegral, integral_const_mul]
  ring

/-- The integral of the opposite of a function. -/
theorem pathIntegral_neg (v x : ℝ≥0 → ℝ) (t : ℝ≥0) : pathIntegral (fun s ↦ -v s) x t = -pathIntegral v x t := by
  simpa only [neg_one_mul] using pathIntegral_const_mul (-1) v x t

/-- The integral of a difference of integrable functions. -/
theorem pathIntegral_sub (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hv : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x))
    (hw : IntegrableOn w (Set.Ioc 0 t) (pathVariationMeasure x)) :
    pathIntegral (fun s ↦ v s - w s) x t = pathIntegral v x t - pathIntegral w x t := by
  have h := pathIntegral_add hx hrc hv (w := fun s ↦ -w s) hw.neg
  rw [pathIntegral_neg] at h
  simpa only [← sub_eq_add_neg] using h

/-- The integral of a finite sum of integrable functions. -/
theorem pathIntegral_finset_sum {ι : Type*} (S : Finset ι) {v : ι → ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) (hv : ∀ i ∈ S, IntegrableOn (v i) (Set.Ioc 0 t) (pathVariationMeasure x)) :
    pathIntegral (fun s ↦ ∑ i ∈ S, v i s) x t = ∑ i ∈ S, pathIntegral (v i) x t := by
  simp only [pathIntegral]
  rw [integral_finsetSum S fun i hi ↦ (hv i hi).mono_measure (pathMeasure_posP_le hx hrc),
    integral_finsetSum S fun i hi ↦ (hv i hi).mono_measure (pathMeasure_negP_le hx hrc), Finset.sum_sub_distrib]

/-- The integral of the indicator of `(a, b]`, for `a ≤ b` in `[0, ∞]`, is the increment of the path
over `(a, b] ∩ [0, t]`. -/
theorem pathIntegral_indicator_Ioc (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    {a b : WithTop ℝ≥0} (hab : a ≤ b) (t : ℝ≥0) :
    pathIntegral ({s : ℝ≥0 | a < s ∧ s ≤ b}.indicator fun _ ↦ 1) x t =
      x (min (t : WithTop ℝ≥0) b).untopA - x (min (t : WithTop ℝ≥0) a).untopA := by
  have ha := coe_untopA_min t a
  have hb := coe_untopA_min t b
  set a' := (min (t : WithTop ℝ≥0) a).untopA
  set b' := (min (t : WithTop ℝ≥0) b).untopA
  have hab' : a' ≤ b' := by
    rw [← WithTop.coe_le_coe, ha, hb]
    exact min_le_min_left _ hab
  have hset : Set.Ioc 0 t ∩ {s : ℝ≥0 | a < s ∧ s ≤ b} = Set.Ioc a' b' := by
    ext s
    have e1 : a' < s ↔ t < s ∨ a < s := by rw [← WithTop.coe_lt_coe, ha, min_lt_iff, WithTop.coe_lt_coe]
    have e2 : s ≤ b' ↔ s ≤ t ∧ (s : WithTop ℝ≥0) ≤ b := by rw [← WithTop.coe_le_coe, hb, le_min_iff, WithTop.coe_le_coe]
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, e1, e2]
    constructor
    · rintro ⟨⟨-, h2⟩, h3, h4⟩
      exact ⟨Or.inr h3, h2, h4⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : a < s := h1.resolve_left (not_lt.2 h2)
      exact ⟨⟨WithTop.coe_lt_coe.1 (bot_le.trans_lt h4), h2⟩, h4, h3⟩
  have hS : MeasurableSet {s : ℝ≥0 | a < s ∧ s ≤ b} := by
    have h1 : Set.OrdConnected {s : ℝ≥0 | a < s ∧ s ≤ b} := ⟨fun p hp q hq r hr ↦
      ⟨hp.1.trans_le (WithTop.coe_le_coe.2 hr.1), (WithTop.coe_le_coe.2 hr.2).trans hq.2⟩⟩
    exact h1.measurableSet
  have hint {c : ℝ≥0 → ℝ} (hc : Monotone c) (hcc : IsRightContinuous c) :
      ∫ s in Set.Ioc 0 t, {s : ℝ≥0 | a < s ∧ s ≤ b}.indicator (fun _ ↦ (1 : ℝ)) s ∂pathMeasure c = c b' - c a' := by
    rw [setIntegral_indicator hS, hset, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      (Kallenberg.Internal.Compensator.pathMeasure_spec hc hcc).1, ENNReal.toReal_ofReal (sub_nonneg.2 (hc hab'))]
  rw [pathIntegral, hint (posP_spec hx hrc).1 (posP_spec hx hrc).2, hint (negP_spec hx hrc).1 (negP_spec hx hrc).2]
  ring

/-! ### The sign density -/

/-- The value of a nondecreasing right-continuous path with value `0` at `0`, as a mass. -/
private lemma toReal_pathMeasure_Ioc {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : IsRightContinuous a) (h0 : a 0 = 0) (t : ℝ≥0) :
    (pathMeasure a (Set.Ioc 0 t)).toReal = a t := by
  rw [(Kallenberg.Internal.Compensator.pathMeasure_spec ha hac).1, h0, sub_zero, ENNReal.toReal_ofReal]
  rw [← h0]
  exact ha zero_le

private lemma posP_zero (x : ℝ≥0 → ℝ) : (posP x) 0 = 0 := by
  simp [pathVariation_zero]

private lemma negP_zero (x : ℝ≥0 → ℝ) : (negP x) 0 = 0 := by
  simp [pathVariation_zero]

/-- The measures of the two monotone parts of a path are mutually singular. -/
private lemma exists_null_posP_negP (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    ∃ E, MeasurableSet E ∧ pathMeasure (posP x) E = 0 ∧ pathMeasure (negP x) Eᶜ = 0 := by
  set μ := pathVariationMeasure x with hμ
  set p := pathMeasure (posP x) with hp
  set q := pathMeasure (negP x) with hq
  have hpq : p + q = μ := pathMeasure_posPart_add_negPart hx hrc
  let f := p.rnDeriv μ
  let g := q.rnDeriv μ
  have hf : Measurable f := Measure.measurable_rnDeriv p μ
  have hg : Measurable g := Measure.measurable_rnDeriv q μ
  have hfp : μ.withDensity f = p :=
    Measure.withDensity_rnDeriv_eq p μ (Measure.absolutelyContinuous_of_le (pathMeasure_posP_le hx hrc))
  have hgq : μ.withDensity g = q :=
    Measure.withDensity_rnDeriv_eq q μ (Measure.absolutelyContinuous_of_le (pathMeasure_negP_le hx hrc))
  have hmin : Measurable (f ⊓ g) := hf.inf hg
  let κ := μ.withDensity (f ⊓ g)
  let α := μ.withDensity (f - f ⊓ g)
  let β := μ.withDensity (g - f ⊓ g)
  have hpα : p = κ + α := by
    rw [← withDensity_add_left hmin, show f ⊓ g + (f - f ⊓ g) = f from funext fun s ↦ add_tsub_cancel_of_le inf_le_left, hfp]
  have hqβ : q = κ + β := by
    rw [← withDensity_add_left hmin, show f ⊓ g + (g - f ⊓ g) = g from funext fun s ↦ add_tsub_cancel_of_le inf_le_right, hgq]
  have hp0 : p {0} = 0 := pathMeasure_singleton_zero (posP_spec hx hrc).1 (posP_spec hx hrc).2
  have hq0 : q {0} = 0 := pathMeasure_singleton_zero (negP_spec hx hrc).1 (negP_spec hx hrc).2
  have hpt (t : ℝ≥0) : p (Set.Ioc 0 t) ≠ ∞ := (pathMeasure_lt_top (posP_spec hx hrc).1 (posP_spec hx hrc).2 t).ne
  have hqt (t : ℝ≥0) : q (Set.Ioc 0 t) ≠ ∞ := (pathMeasure_lt_top (negP_spec hx hrc).1 (negP_spec hx hrc).2 t).ne
  have hκp : κ ≤ p := by rw [hpα]; exact Measure.le_add_right le_rfl
  have hαp : α ≤ p := by rw [hpα]; exact Measure.le_add_left le_rfl
  have hβq : β ≤ q := by rw [hqβ]; exact Measure.le_add_left le_rfl
  have hαt (t : ℝ≥0) : α (Set.Ioc 0 t) ≠ ∞ := ne_top_of_le_ne_top (hpt t) (hαp _)
  have hβt (t : ℝ≥0) : β (Set.Ioc 0 t) ≠ ∞ := ne_top_of_le_ne_top (hqt t) (hβq _)
  have hκt (t : ℝ≥0) : κ (Set.Ioc 0 t) ≠ ∞ := ne_top_of_le_ne_top (hpt t) (hκp _)
  obtain ⟨ha, hac, haα⟩ := pathMeasure_toReal_measure_Ioc (Measure.absolutelyContinuous_of_le hαp hp0) hαt
  obtain ⟨hb, hbc, hbβ⟩ := pathMeasure_toReal_measure_Ioc (Measure.absolutelyContinuous_of_le hβq hq0) hβt
  have hle : μ ≤ α + β := by
    have h := pathVariationMeasure_le_add hrc ha hac hb hbc fun t ↦ ?_
    · rwa [haα, hbβ] at h
    · have h1 := toReal_pathMeasure_Ioc (posP_spec hx hrc).1 (posP_spec hx hrc).2 (posP_zero x) t
      have h2 := toReal_pathMeasure_Ioc (negP_spec hx hrc).1 (negP_spec hx hrc).2 (negP_zero x) t
      rw [← hp, hpα, Measure.add_apply, ENNReal.toReal_add (hκt t) (hαt t)] at h1
      rw [← hq, hqβ, Measure.add_apply, ENNReal.toReal_add (hκt t) (hβt t)] at h2
      linarith
  have hκ0 : κ = 0 := by
    refine measure_ext_Ioc_zero (Measure.absolutelyContinuous_of_le hκp hp0) rfl hκt fun t ↦ ?_
    have h1 : κ (Set.Ioc 0 t) + (α + β) (Set.Ioc 0 t) ≤ 0 + (α + β) (Set.Ioc 0 t) := by
      rw [zero_add]
      refine le_trans ?_ (hle _)
      rw [← hpq, hpα, hqβ, Measure.add_apply, Measure.add_apply, Measure.add_apply, Measure.add_apply, ← add_assoc]
      gcongr
      exact le_add_self
    have h2 : (α + β) (Set.Ioc 0 t) ≠ ∞ := by
      rw [Measure.add_apply]
      exact ENNReal.add_ne_top.2 ⟨hαt t, hβt t⟩
    exact le_antisymm ((ENNReal.add_le_add_iff_right h2).1 h1) zero_le
  have hmin0 : f ⊓ g =ᵐ[μ] 0 := (withDensity_eq_zero_iff hmin.aemeasurable).1 hκ0
  refine ⟨{s | f s = 0}, hf (measurableSet_singleton 0), ?_, ?_⟩
  · rw [← hfp, withDensity_apply_eq_zero hf]
    convert measure_empty (μ := μ)
    ext s
    simp
  · rw [← hgq, withDensity_apply_eq_zero hg]
    refine measure_mono_null ?_ (ae_iff.1 hmin0)
    rintro s ⟨h1, h2⟩ h3
    rcases min_choice (f s) (g s) with h4 | h4
    · exact h2 (h4.symm.trans h3)
    · exact h1 (h4.symm.trans h3)

/-- The sign density of a right-continuous path `x` of locally finite variation: `dx = h |dx|`, with
`h` Borel and with values in `{-1, 1}`. -/
theorem exists_sign_density (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    ∃ h : ℝ≥0 → ℝ, Measurable h ∧ (∀ s, h s = 1 ∨ h s = -1) ∧
      ∀ (v : ℝ≥0 → ℝ) (t : ℝ≥0), IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x) →
        pathIntegral v x t = ∫ s in Set.Ioc 0 t, v s * h s ∂pathVariationMeasure x := by
  classical
  obtain ⟨E, hE, hEp, hEq⟩ := exists_null_posP_negP hx hrc
  refine ⟨E.piecewise (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1), measurable_const.piecewise hE measurable_const, fun s ↦ ?_, fun v t hv ↦ ?_⟩
  · by_cases hs : s ∈ E
    · exact Or.inr (Set.piecewise_eq_of_mem _ _ _ hs)
    · exact Or.inl (Set.piecewise_eq_of_notMem _ _ _ hs)
  · have h1 : v =ᵐ[(pathMeasure (posP x)).restrict (Set.Ioc 0 t)]
        fun s ↦ v s * E.piecewise (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1) s := by
      filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hEp)] with s hs
      rw [Set.piecewise_eq_of_notMem _ _ _ hs, mul_one]
    have h2 : (fun s ↦ -v s) =ᵐ[(pathMeasure (negP x)).restrict (Set.Ioc 0 t)]
        fun s ↦ v s * E.piecewise (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1) s := by
      filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hEq)] with s hs
      rw [Set.piecewise_eq_of_mem _ _ _ (not_not.1 hs), mul_neg_one]
    have h3 : IntegrableOn v (Set.Ioc 0 t) (pathMeasure (posP x)) := hv.mono_measure (pathMeasure_posP_le hx hrc)
    have h4 : IntegrableOn v (Set.Ioc 0 t) (pathMeasure (negP x)) := hv.mono_measure (pathMeasure_negP_le hx hrc)
    rw [← pathMeasure_posPart_add_negPart hx hrc, Measure.restrict_add,
      integral_add_measure (h3.congr h1) (h4.neg.congr h2), ← integral_congr_ae h1, ← integral_congr_ae h2, integral_neg,
      pathIntegral, sub_eq_add_neg]

/-! ### The integral as a path -/

/-- A function integrable for `|dx|` on every `(0, t]` is a.e. measurable for `|dx|`. -/
theorem aemeasurable_of_integrableOn_Ioc (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hv : ∀ t, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x)) : AEMeasurable v (pathVariationMeasure x) := by
  have h1 : AEMeasurable v ((pathVariationMeasure x).restrict (⋃ n : ℕ, Set.Ioc 0 (n : ℝ≥0))) :=
    aemeasurable_iUnion_iff.2 fun n ↦ (hv n).aestronglyMeasurable.aemeasurable
  rwa [Measure.restrict_eq_self_of_ae_mem] at h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (pathVariationMeasure_singleton_zero hx hrc)] with s hs
  obtain ⟨n, hn⟩ := exists_nat_ge s
  exact Set.mem_iUnion.2 ⟨n, pos_iff_ne_zero.2 hs, hn⟩

/-- The decomposition of `y = ∫ v dx`: `dy = w |dx|` for a Borel function `w` with `|w| = |v|`, and
`y` is the difference of two nondecreasing paths, with measures `w⁺ |dx|` and `w⁻ |dx|`. -/
private lemma exists_decomposition (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hv : ∀ t, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x)) :
    ∃ (w a b : ℝ≥0 → ℝ), Measurable w ∧ (∀ᵐ s ∂pathVariationMeasure x, |w s| = |v s|) ∧
      (∀ (u : ℝ≥0 → ℝ) (t : ℝ≥0), IntegrableOn (fun s ↦ u s * v s) (Set.Ioc 0 t) (pathVariationMeasure x) →
        IntegrableOn (fun s ↦ u s * w s) (Set.Ioc 0 t) (pathVariationMeasure x) ∧
          pathIntegral (fun s ↦ u s * v s) x t = ∫ s in Set.Ioc 0 t, u s * w s ∂pathVariationMeasure x) ∧
      (Monotone a ∧ IsRightContinuous a ∧
        pathMeasure a = (pathVariationMeasure x).withDensity fun s ↦ ENNReal.ofReal (w s)) ∧
      (Monotone b ∧ IsRightContinuous b ∧
        pathMeasure b = (pathVariationMeasure x).withDensity fun s ↦ ENNReal.ofReal (-w s)) ∧
      ∀ t, pathIntegral v x t = a t - b t := by
  obtain ⟨h, hh, hh1, hh2⟩ := exists_sign_density hx hrc
  have hvm := aemeasurable_of_integrableOn_Ioc hx hrc hv
  set μ := pathVariationMeasure x with hμ
  let w : ℝ≥0 → ℝ := fun s ↦ hvm.mk v s * h s
  have hw : Measurable w := hvm.measurable_mk.mul hh
  have hwv : ∀ᵐ s ∂μ, w s = v s * h s := by
    filter_upwards [hvm.ae_eq_mk] with s hs
    rw [hs]
  have habs : ∀ᵐ s ∂μ, |w s| = |v s| := by
    filter_upwards [hwv] with s hs
    rw [hs, abs_mul]
    rcases hh1 s with h1 | h1 <;> simp [h1]
  have hu (u : ℝ≥0 → ℝ) (t : ℝ≥0) (hi : IntegrableOn (fun s ↦ u s * v s) (Set.Ioc 0 t) μ) :
      IntegrableOn (fun s ↦ u s * w s) (Set.Ioc 0 t) μ ∧
        pathIntegral (fun s ↦ u s * v s) x t = ∫ s in Set.Ioc 0 t, u s * w s ∂μ := by
    have h1 : (fun s ↦ u s * v s * h s) =ᵐ[μ.restrict (Set.Ioc 0 t)] fun s ↦ u s * w s := by
      filter_upwards [ae_restrict_of_ae hwv] with s hs
      rw [hs, mul_assoc]
    refine ⟨(Integrable.mul_bdd (c := 1) hi hh.aestronglyMeasurable (.of_forall fun s ↦ ?_)).congr h1, ?_⟩
    · rcases hh1 s with h1 | h1 <;> simp [h1]
    · rw [hh2 _ t hi, integral_congr_ae h1]
  have h1 (t : ℝ≥0) : IntegrableOn w (Set.Ioc 0 t) μ ∧ pathIntegral v x t = ∫ s in Set.Ioc 0 t, w s ∂μ := by
    simpa only [one_mul] using hu (fun _ ↦ 1) t (by simpa only [one_mul] using hv t)
  have hfin (t : ℝ≥0) : ∫⁻ s in Set.Ioc 0 t, ‖w s‖ₑ ∂μ ≠ ∞ := (h1 t).1.2.ne
  have h0 (f : ℝ≥0 → ℝ≥0∞) : μ.withDensity f {0} = 0 :=
    withDensity_absolutelyContinuous μ f (pathVariationMeasure_singleton_zero hx hrc)
  have hαt (t : ℝ≥0) : μ.withDensity (fun s ↦ ENNReal.ofReal (w s)) (Set.Ioc 0 t) ≠ ∞ := by
    rw [withDensity_apply _ measurableSet_Ioc]
    exact ne_top_of_le_ne_top (hfin t) (lintegral_mono fun s ↦ Real.ofReal_le_enorm _)
  have hβt (t : ℝ≥0) : μ.withDensity (fun s ↦ ENNReal.ofReal (-w s)) (Set.Ioc 0 t) ≠ ∞ := by
    rw [withDensity_apply _ measurableSet_Ioc]
    refine ne_top_of_le_ne_top (hfin t) (lintegral_mono fun s ↦ ?_)
    rw [← enorm_neg]
    exact Real.ofReal_le_enorm _
  refine ⟨w, _, _, hw, habs, hu, pathMeasure_toReal_measure_Ioc (h0 _) hαt, pathMeasure_toReal_measure_Ioc (h0 _) hβt,
    fun t ↦ ?_⟩
  rw [(h1 t).2, integral_eq_lintegral_pos_part_sub_lintegral_neg_part (h1 t).1, withDensity_apply _ measurableSet_Ioc,
    withDensity_apply _ measurableSet_Ioc]

/-- The path `∫ v dx` is right-continuous. -/
theorem isRightContinuous_pathIntegral (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hv : ∀ t, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x)) : IsRightContinuous (pathIntegral v x) := by
  obtain ⟨w, a, b, -, -, -, ⟨-, hac, -⟩, ⟨-, hbc, -⟩, hab⟩ := exists_decomposition hx hrc hv
  rw [show pathIntegral v x = fun t ↦ a t - b t from funext hab]
  exact hac.continuous_comp₂ hbc continuous_sub

/-- The path `∫ v dx` is continuous if `x` is. -/
theorem continuous_pathIntegral (hx : LocallyBoundedVariationOn x Set.univ) (hc : Continuous x)
    (hv : ∀ t, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x)) : Continuous (pathIntegral v x) := by
  obtain ⟨w, a, b, -, -, -, ⟨ha, hac, ha'⟩, ⟨hb, hbc, hb'⟩, hab⟩ := exists_decomposition hx hc.isRightContinuous hv
  rw [show pathIntegral v x = fun t ↦ a t - b t from funext hab]
  refine ((continuous_iff_pathMeasure_singleton ha hac).2 fun t ↦ ?_).sub
    ((continuous_iff_pathMeasure_singleton hb hbc).2 fun t ↦ ?_)
  · rw [ha']
    exact withDensity_absolutelyContinuous _ _ (pathVariationMeasure_singleton hx hc t)
  · rw [hb']
    exact withDensity_absolutelyContinuous _ _ (pathVariationMeasure_singleton hx hc t)

/-- The path `∫ v dx` has locally finite variation. -/
theorem locallyBoundedVariationOn_pathIntegral (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hv : ∀ t, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x)) :
    LocallyBoundedVariationOn (pathIntegral v x) Set.univ := by
  obtain ⟨w, a, b, -, -, -, ⟨ha, -, -⟩, ⟨hb, -, -⟩, hab⟩ := exists_decomposition hx hrc hv
  refine locallyBoundedVariationOn_of_abs_sub_le (g := fun t ↦ a t + b t) fun s t hst ↦ ?_
  have h3 := ha hst
  have h4 := hb hst
  rw [hab, hab, abs_le]
  constructor <;> linarith

/-- For `y = ∫ v dx`, the measure `|dy|` is `|v| |dx|`. -/
theorem pathVariationMeasure_pathIntegral (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hv : ∀ t, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x)) :
    pathVariationMeasure (pathIntegral v x) = (pathVariationMeasure x).withDensity fun s ↦ ‖v s‖ₑ := by
  obtain ⟨w, a, b, hw, habs, -, ⟨ha, hac, ha'⟩, ⟨hb, hbc, hb'⟩, hab⟩ := exists_decomposition hx hrc hv
  rw [pathVariationMeasure_eq_add (locallyBoundedVariationOn_pathIntegral hx hrc hv)
    (isRightContinuous_pathIntegral hx hrc hv) ha hac hb hbc (fun t ↦ by rw [pathIntegral_zero_time, sub_zero, hab])
    (E := {s | w s ≤ 0}) (measurableSet_le hw measurable_const) ?_ ?_, ha', hb', ← withDensity_add_left hw.ennreal_ofReal]
  · refine withDensity_congr_ae ?_
    filter_upwards [habs] with s hs
    rw [Pi.add_apply, Real.enorm_eq_ofReal_abs, ← hs]
    rcases le_total 0 (w s) with h | h
    · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero]
    · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
  · rw [ha', withDensity_apply_eq_zero hw.ennreal_ofReal]
    convert measure_empty (μ := pathVariationMeasure x)
    ext s
    simp
  · rw [hb', withDensity_apply_eq_zero (Measurable.ennreal_ofReal (f := fun s ↦ -w s) hw.neg)]
    convert measure_empty (μ := pathVariationMeasure x)
    ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and, ne_eq,
      ENNReal.ofReal_eq_zero, not_le]
    intro h
    linarith

/-- For `y = ∫ v dx`: `u` is integrable for `|dy|` iff `u v` is integrable for `|dx|`. -/
theorem integrableOn_pathVariationMeasure_pathIntegral_iff (hx : LocallyBoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) (hv : ∀ t, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x)) (u : ℝ≥0 → ℝ) (t : ℝ≥0) :
    IntegrableOn u (Set.Ioc 0 t) (pathVariationMeasure (pathIntegral v x)) ↔
      IntegrableOn (fun s ↦ u s * v s) (Set.Ioc 0 t) (pathVariationMeasure x) := by
  have hvm := aemeasurable_of_integrableOn_Ioc hx hrc hv
  rw [pathVariationMeasure_pathIntegral hx hrc hv, IntegrableOn, restrict_withDensity measurableSet_Ioc,
    integrable_withDensity_iff_integrable_smul₀' hvm.restrict.enorm (.of_forall fun s ↦ enorm_lt_top), IntegrableOn]
  let σ : ℝ≥0 → ℝ := fun s ↦ if 0 ≤ hvm.mk v s then 1 else -1
  have hσ : Measurable σ := measurable_const.ite (measurableSet_le measurable_const hvm.measurable_mk) measurable_const
  have hσ1 (s : ℝ≥0) : ‖σ s‖ ≤ 1 := by
    simp only [σ]
    split_ifs <;> simp
  have hσv : ∀ᵐ s ∂(pathVariationMeasure x).restrict (Set.Ioc 0 t), |v s| = v s * σ s ∧ v s = |v s| * σ s := by
    filter_upwards [ae_restrict_of_ae hvm.ae_eq_mk] with s hs
    simp only [σ, ← hs]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (not_le.1 h)]
  constructor
  · intro h
    refine (Integrable.mul_bdd (c := 1) h hσ.aestronglyMeasurable (.of_forall hσ1)).congr ?_
    filter_upwards [hσv] with s hs
    rw [toReal_enorm, Real.norm_eq_abs, smul_eq_mul, mul_comm |v s|, mul_assoc, ← hs.2]
  · intro h
    refine (Integrable.mul_bdd (c := 1) h hσ.aestronglyMeasurable (.of_forall hσ1)).congr ?_
    filter_upwards [hσv] with s hs
    rw [toReal_enorm, Real.norm_eq_abs, smul_eq_mul, mul_comm |v s|, mul_assoc, ← hs.1]

/-- The associativity of the integral: `∫ u d(∫ v dx) = ∫ u v dx`. -/
theorem pathIntegral_pathIntegral (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hv : ∀ t, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x)) {u : ℝ≥0 → ℝ}
    (hu : IntegrableOn (fun s ↦ u s * v s) (Set.Ioc 0 t) (pathVariationMeasure x)) :
    pathIntegral u (pathIntegral v x) t = pathIntegral (fun s ↦ u s * v s) x t := by
  obtain ⟨w, a, b, hw, -, huw, ⟨ha, hac, ha'⟩, ⟨hb, hbc, hb'⟩, hab⟩ := exists_decomposition hx hrc hv
  obtain ⟨h1, h2⟩ := huw u t hu
  have e1 (s : ℝ≥0) : (ENNReal.ofReal (w s)).toReal • u s = {s | 0 < w s}.indicator (fun s ↦ u s * w s) s := by
    by_cases hs : 0 < w s
    · rw [Set.indicator_of_mem (show s ∈ {s | 0 < w s} from hs), ENNReal.toReal_ofReal hs.le, smul_eq_mul, mul_comm]
    · rw [Set.indicator_of_notMem (show s ∉ {s | 0 < w s} from hs), ENNReal.ofReal_of_nonpos (not_lt.1 hs)]
      simp
  have e2 (s : ℝ≥0) : (ENNReal.ofReal (-w s)).toReal • u s = {s | w s < 0}.indicator (fun s ↦ -(u s * w s)) s := by
    by_cases hs : w s < 0
    · rw [Set.indicator_of_mem (show s ∈ {s | w s < 0} from hs), ENNReal.toReal_ofReal (neg_nonneg.2 hs.le), smul_eq_mul]
      ring
    · rw [Set.indicator_of_notMem (show s ∉ {s | w s < 0} from hs),
        ENNReal.ofReal_of_nonpos (neg_nonpos.2 (not_lt.1 hs))]
      simp
  have i1 : Integrable (fun s ↦ (ENNReal.ofReal (w s)).toReal • u s) ((pathVariationMeasure x).restrict (Set.Ioc 0 t)) := by
    simp only [e1]
    exact h1.integrable.indicator (measurableSet_lt measurable_const hw)
  have i2 : Integrable (fun s ↦ (ENNReal.ofReal (-w s)).toReal • u s) ((pathVariationMeasure x).restrict (Set.Ioc 0 t)) := by
    simp only [e2]
    exact h1.integrable.neg.indicator (measurableSet_lt hw measurable_const)
  rw [pathIntegral_eq_sub (locallyBoundedVariationOn_pathIntegral hx hrc hv) (isRightContinuous_pathIntegral hx hrc hv)
    ha hac hb hbc (fun t ↦ by rw [pathIntegral_zero_time, sub_zero, hab]) ?_ ?_, ha', hb',
    setIntegral_withDensity_eq_setIntegral_toReal_smul hw.ennreal_ofReal (.of_forall fun s ↦ ENNReal.ofReal_lt_top) _
      measurableSet_Ioc,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (Measurable.ennreal_ofReal (f := fun s ↦ -w s) hw.neg)
      (.of_forall fun s ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioc, ← integral_sub i1 i2, h2]
  · refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, ← sub_mul, mul_comm (u s)]
    congr 1
    rcases le_total 0 (w s) with h | h
    · rw [ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), ENNReal.toReal_zero, sub_zero]
    · rw [ENNReal.toReal_ofReal (neg_nonneg.2 h), ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, zero_sub, neg_neg]
  · rw [ha', IntegrableOn, restrict_withDensity measurableSet_Ioc]
    exact (integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
      (.of_forall fun s ↦ ENNReal.ofReal_lt_top)).2 i1
  · rw [hb', IntegrableOn, restrict_withDensity measurableSet_Ioc]
    exact (integrable_withDensity_iff_integrable_smul' (Measurable.ennreal_ofReal (f := fun s ↦ -w s) hw.neg)
      (.of_forall fun s ↦ ENNReal.ofReal_lt_top)).2 i2

/-! ### Linearity in the integrator -/

/-- The integral for a sum of paths, for `v` integrable for both. -/
theorem pathIntegral_add_integrator {y : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ) (hxc : IsRightContinuous x)
    (hy : LocallyBoundedVariationOn y Set.univ) (hyc : IsRightContinuous y)
    (hvx : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x))
    (hvy : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure y)) :
    pathIntegral v (fun s ↦ x s + y s) t = pathIntegral v x t + pathIntegral v y t := by
  obtain ⟨p1, p2⟩ := posP_spec hx hxc
  obtain ⟨q1, q2⟩ := negP_spec hx hxc
  obtain ⟨p3, p4⟩ := posP_spec hy hyc
  obtain ⟨q3, q4⟩ := negP_spec hy hyc
  have i1 := hvx.mono_measure (pathMeasure_posP_le hx hxc)
  have i2 := hvx.mono_measure (pathMeasure_negP_le hx hxc)
  have i3 := hvy.mono_measure (pathMeasure_posP_le hy hyc)
  have i4 := hvy.mono_measure (pathMeasure_negP_le hy hyc)
  have m1 := pathMeasure_add p1 p2 p3 p4
  have m2 := pathMeasure_add q1 q2 q3 q4
  rw [pathIntegral_eq_sub (locallyBoundedVariationOn_add hx hy) (hxc.continuous_comp₂ hyc continuous_add)
    (p1.add p3) (p2.continuous_comp₂ p4 continuous_add) (q1.add q3) (q2.continuous_comp₂ q4 continuous_add)
    (fun s ↦ by ring) ((i1.add_measure i3).mono_measure m1.le)
    ((i2.add_measure i4).mono_measure m2.le)]
  have m1' := congrArg (fun μ : Measure ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, v s ∂μ) m1
  have m2' := congrArg (fun μ : Measure ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, v s ∂μ) m2
  simp only [Measure.restrict_add] at m1' m2'
  rw [integral_add_measure i1 i3] at m1'
  rw [integral_add_measure i2 i4] at m2'
  refine (congrArg₂ (· - ·) m1' m2').trans ?_
  rw [pathIntegral, pathIntegral]
  ring

/-- The measure of a nonnegative multiple of a nondecreasing path. -/
theorem pathMeasure_const_mul {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : IsRightContinuous a) {c : ℝ} (hc : 0 ≤ c) :
    pathMeasure (fun t ↦ c * a t) = ENNReal.ofReal c • pathMeasure a := by
  have h1 : Monotone fun t ↦ c * a t := fun s t hst ↦ mul_le_mul_of_nonneg_left (ha hst) hc
  have h2 : IsRightContinuous fun t ↦ c * a t := hac.const_smul c
  refine measure_ext_Ioc_zero (pathMeasure_singleton_zero h1 h2) ?_ (fun t ↦ ?_) fun t ↦ ?_
  · rw [Measure.smul_apply, pathMeasure_singleton_zero ha hac, smul_zero]
  · exact (pathMeasure_lt_top h1 h2 t).ne
  · rw [Measure.smul_apply, (Kallenberg.Internal.Compensator.pathMeasure_spec h1 h2).1,
      (Kallenberg.Internal.Compensator.pathMeasure_spec ha hac).1, smul_eq_mul, ← ENNReal.ofReal_mul hc, mul_sub]

/-- The measure `|d(c x)|` is `|c| |dx|`. -/
theorem pathVariationMeasure_const_mul (c : ℝ) (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    pathVariationMeasure (fun t ↦ c * x t) = ‖c‖ₑ • pathVariationMeasure x := by
  rw [pathVariationMeasure, show pathVariation (fun t ↦ c * x t) = fun t ↦ |c| * pathVariation x t from
    funext fun t ↦ pathVariation_const_mul c x t, pathMeasure_const_mul (monotone_pathVariation hx)
    (isRightContinuous_pathVariation hx hrc) (abs_nonneg c), Real.enorm_eq_ofReal_abs, pathVariationMeasure]

/-- The integral for a multiple of a path. -/
theorem pathIntegral_const_mul_integrator (c : ℝ) (v : ℝ≥0 → ℝ) (hx : LocallyBoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) (t : ℝ≥0) : pathIntegral v (fun s ↦ c * x s) t = c * pathIntegral v x t := by
  obtain ⟨p1, p2⟩ := posP_spec hx hrc
  obtain ⟨q1, q2⟩ := negP_spec hx hrc
  have key {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : IsRightContinuous a) :
      ∫ s in Set.Ioc 0 t, v s ∂pathMeasure (fun t ↦ |c| * a t) = |c| * ∫ s in Set.Ioc 0 t, v s ∂pathMeasure a := by
    rw [pathMeasure_const_mul ha hac (abs_nonneg c), Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg c), smul_eq_mul]
  simp only [pathIntegral, pathVariation_const_mul]
  rcases le_total 0 c with hc | hc
  · rw [show (fun r ↦ (|c| * pathVariation x r + (c * x r - c * x 0)) / 2) = fun r ↦ |c| * (posP x) r by
        funext r; rw [abs_of_nonneg hc]; ring,
      show (fun r ↦ (|c| * pathVariation x r - (c * x r - c * x 0)) / 2) = fun r ↦ |c| * (negP x) r by
        funext r; rw [abs_of_nonneg hc]; ring, key p1 p2, key q1 q2, abs_of_nonneg hc]
    ring
  · rw [show (fun r ↦ (|c| * pathVariation x r + (c * x r - c * x 0)) / 2) = fun r ↦ |c| * (negP x) r by
        funext r; rw [abs_of_nonpos hc]; ring,
      show (fun r ↦ (|c| * pathVariation x r - (c * x r - c * x 0)) / 2) = fun r ↦ |c| * (posP x) r by
        funext r; rw [abs_of_nonpos hc]; ring, key p1 p2, key q1 q2, abs_of_nonpos hc]
    ring

/-- The integral for a difference of paths, for `v` integrable for both. -/
theorem pathIntegral_sub_integrator {y : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ) (hxc : IsRightContinuous x)
    (hy : LocallyBoundedVariationOn y Set.univ) (hyc : IsRightContinuous y)
    (hvx : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x))
    (hvy : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure y)) :
    pathIntegral v (fun s ↦ x s - y s) t = pathIntegral v x t - pathIntegral v y t := by
  have h1 : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ -1 * y s) := by
    rw [pathVariationMeasure_const_mul (-1) hy hyc, IntegrableOn, Measure.restrict_smul]
    exact hvy.integrable.smul_measure enorm_ne_top
  have h2 := pathIntegral_add_integrator hx hxc (locallyBoundedVariationOn_const_mul hy (-1)) (hyc.const_smul (-1 : ℝ)) hvx h1
  rw [pathIntegral_const_mul_integrator (-1) v hy hyc] at h2
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h2

/-! ### Stopped paths -/

/-- The variation on `[0, t]` of a path stopped at `c`. -/
theorem pathVariation_stop (x : ℝ≥0 → ℝ) (c t : ℝ≥0) : pathVariation (fun s ↦ x (min s c)) t = pathVariation x (min t c) := by
  have h : (fun s ↦ min s c) '' Set.Icc 0 t = Set.Icc 0 (min t c) := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨zero_le, min_le_min_right c hr.2⟩
    · intro hs
      exact ⟨s, ⟨zero_le, hs.2.trans (min_le_left _ _)⟩, min_eq_left (hs.2.trans (min_le_right _ _))⟩
  rw [pathVariation, pathVariation, ← h, ← eVariationOn.comp_eq_of_monotoneOn x (fun s ↦ min s c)
    fun a _ b _ hab ↦ min_le_min_right c hab]
  rfl

/-- The measure of a nondecreasing path stopped at `c`. -/
private lemma pathMeasure_stop {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : IsRightContinuous a) (h0 : a 0 = 0) (c : ℝ≥0) :
    pathMeasure (fun t ↦ a (min t c)) = (pathMeasure a).restrict (Set.Iic c) := by
  have h1 (t : ℝ≥0) : (pathMeasure a).restrict (Set.Iic c) (Set.Ioc 0 t) = pathMeasure a (Set.Ioc 0 (min t c)) := by
    rw [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Iic]
  have h2 := (pathMeasure_toReal_measure_Ioc (ν := (pathMeasure a).restrict (Set.Iic c))
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self (pathMeasure_singleton_zero ha hac))
    fun t ↦ by rw [h1]; exact (pathMeasure_lt_top ha hac _).ne).2.2
  simp only [h1, toReal_pathMeasure_Ioc ha hac h0] at h2
  exact h2

/-- For a path `x` stopped at `c`, the measure of the variation is the restriction of `|dx|` to
`[0, c]`. -/
theorem pathVariationMeasure_stop (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) (c : ℝ≥0) :
    pathVariationMeasure (fun s ↦ x (min s c)) = (pathVariationMeasure x).restrict (Set.Iic c) := by
  rw [pathVariationMeasure, show pathVariation (fun s ↦ x (min s c)) = fun t ↦ pathVariation x (min t c) from
    funext (pathVariation_stop x c)]
  exact pathMeasure_stop (monotone_pathVariation hx) (isRightContinuous_pathVariation hx hrc) (pathVariation_zero x) c

/-- The integral for a path `x` stopped at `c` is the integral for `x`, stopped at `c`. -/
theorem pathIntegral_stop (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) (v : ℝ≥0 → ℝ) (c t : ℝ≥0) :
    pathIntegral v (fun s ↦ x (min s c)) t = pathIntegral v x (min t c) := by
  have h1 := pathMeasure_stop (posP_spec hx hrc).1 (posP_spec hx hrc).2 (posP_zero x) c
  have h2 := pathMeasure_stop (negP_spec hx hrc).1 (negP_spec hx hrc).2 (negP_zero x) c
  have h3 : min 0 c = 0 := min_eq_left zero_le
  simp only [pathIntegral, pathVariation_stop, h3]
  rw [h1, h2, Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Iic]

/-- The integral of `v 1_{[0, c]}` is the integral of `v`, stopped at `c`. -/
theorem pathIntegral_indicator_Iic (v x : ℝ≥0 → ℝ) (c t : ℝ≥0) :
    pathIntegral ((Set.Iic c).indicator v) x t = pathIntegral v x (min t c) := by
  rw [pathIntegral, setIntegral_indicator measurableSet_Iic, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic,
    pathIntegral]

/-! ### Convergence -/

/-- The integrals over `(0, s]`, `s ≤ t`, are at most the integral of `|v|` over `(0, t]` for
`|dx|`. -/
theorem iSup_enorm_pathIntegral_le (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hv : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x)) :
    ⨆ s ≤ t, ‖pathIntegral v x s‖ₑ ≤ ∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ∂pathVariationMeasure x :=
  iSup₂_le fun s hs ↦ ((pathIntegral_spec hx hrc).2.2.1 v s (hv.mono_set (Set.Ioc_subset_Ioc_right hs))).trans
    (lintegral_mono_set (Set.Ioc_subset_Ioc_right hs))

/-- Dominated convergence for `|dx|`: the limit is integrable, and the convergence holds in `L¹`. -/
theorem tendsto_lintegral_enorm_sub_of_dominated {v : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hv : ∀ n, AEStronglyMeasurable (v n) ((pathVariationMeasure x).restrict (Set.Ioc 0 t)))
    (hg : IntegrableOn g (Set.Ioc 0 t) (pathVariationMeasure x))
    (hle : ∀ n, ∀ᵐ s ∂(pathVariationMeasure x).restrict (Set.Ioc 0 t), |v n s| ≤ g s)
    (hlim : ∀ᵐ s ∂(pathVariationMeasure x).restrict (Set.Ioc 0 t), Tendsto (fun n ↦ v n s) atTop (𝓝 (w s))) :
    IntegrableOn w (Set.Ioc 0 t) (pathVariationMeasure x) ∧
      Tendsto (fun n ↦ ∫⁻ s in Set.Ioc 0 t, ‖v n s - w s‖ₑ ∂pathVariationMeasure x) atTop (𝓝 0) := by
  constructor
  · refine Integrable.mono' hg (aestronglyMeasurable_of_tendsto_ae atTop hv hlim) ?_
    filter_upwards [ae_all_iff.2 hle, hlim] with s h1 h2
    exact le_of_tendsto' h2.norm h1
  · simpa only [ofReal_norm] using tendsto_lintegral_norm_of_dominated_convergence hv hg.2 hle hlim

/-- Dominated convergence for the integrals along a path, uniform on `[0, t]`. -/
theorem tendsto_pathIntegral_of_dominated (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    {v : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hv : ∀ n, AEStronglyMeasurable (v n) ((pathVariationMeasure x).restrict (Set.Ioc 0 t)))
    (hg : IntegrableOn g (Set.Ioc 0 t) (pathVariationMeasure x))
    (hle : ∀ n, ∀ᵐ s ∂(pathVariationMeasure x).restrict (Set.Ioc 0 t), |v n s| ≤ g s)
    (hlim : ∀ᵐ s ∂(pathVariationMeasure x).restrict (Set.Ioc 0 t), Tendsto (fun n ↦ v n s) atTop (𝓝 (w s))) :
    Tendsto (fun n ↦ ⨆ s ≤ t, ‖pathIntegral (v n) x s - pathIntegral w x s‖ₑ) atTop (𝓝 0) ∧
      ∀ s ≤ t, Tendsto (fun n ↦ pathIntegral (v n) x s) atTop (𝓝 (pathIntegral w x s)) := by
  obtain ⟨hw, h1⟩ := tendsto_lintegral_enorm_sub_of_dominated hv hg hle hlim
  have hvi (n : ℕ) : IntegrableOn (v n) (Set.Ioc 0 t) (pathVariationMeasure x) := Integrable.mono' hg (hv n) (hle n)
  have h2 : Tendsto (fun n ↦ ⨆ s ≤ t, ‖pathIntegral (v n) x s - pathIntegral w x s‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun n ↦ ?_
    refine le_trans (le_of_eq ?_) (iSup_enorm_pathIntegral_le hx hrc (v := fun s ↦ v n s - w s) ((hvi n).sub hw))
    refine iSup_congr fun s ↦ iSup_congr fun hs ↦ ?_
    rw [pathIntegral_sub hx hrc ((hvi n).mono_set (Set.Ioc_subset_Ioc_right hs)) (hw.mono_set (Set.Ioc_subset_Ioc_right hs))]
  refine ⟨h2, fun s hs ↦ tendsto_iff_edist_tendsto_0.2 ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le) fun n ↦ ?_
  dsimp only
  rw [edist_eq_enorm_sub]
  exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖pathIntegral (v n) x s - pathIntegral w x s‖ₑ) s hs

end Parts

/-! ### Stopped processes -/

section Stopped

variable {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}

/-- A stopped path of locally finite variation has locally finite variation. -/
theorem locallyBoundedVariationOn_stoppedProcess (hA : LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ)
    (τ : Ω → WithTop ℝ≥0) : LocallyBoundedVariationOn (fun t ↦ stoppedProcess A τ t ω) Set.univ := by
  simp only [stoppedProcess]
  cases τ ω with
  | top => simpa only [untopA_min_top] using hA
  | coe c =>
    simp only [untopA_min_coe]
    refine locallyBoundedVariationOn_of_abs_sub_le (g := fun t ↦ pathVariation (fun s ↦ A s ω) (min t c)) fun s t hst ↦ ?_
    exact abs_sub_le_pathVariation_sub hA (min_le_min_right c hst)

/-- The integral for a stopped process is the stopped integral. -/
theorem finiteVariationIntegral_stoppedProcess (hA : LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ)
    (hrc : IsRightContinuous fun t ↦ A t ω) (V : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    finiteVariationIntegral V (stoppedProcess A τ) t ω = stoppedProcess (finiteVariationIntegral V A) τ t ω := by
  simp only [finiteVariationIntegral, stoppedProcess]
  cases τ ω with
  | top => simp only [untopA_min_top]
  | coe c =>
    simp only [untopA_min_coe]
    exact pathIntegral_stop hA hrc _ c t

end Stopped

/-! ### The integral of a step process -/

section Steps

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Check of `finiteVariationIntegral`: for a step process and a right-continuous path of locally
finite variation, it is the elementary integral. -/
theorem finiteVariationIntegral_toProcess (V : StepProcess 𝓕) (A : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (hA : LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ) (hrc : IsRightContinuous fun t ↦ A t ω) (t : ℝ≥0) :
    finiteVariationIntegral V.toProcess A t ω = V.integral A t ω := by
  have h1 : (fun s ↦ V.toProcess s ω) = fun s ↦ ∑ k, V.coeff k ω *
      {s : ℝ≥0 | V.time k.castSucc ω < s ∧ s ≤ V.time k.succ ω}.indicator (fun _ ↦ 1) s := by
    funext s
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hs : V.time k.castSucc ω < s ∧ s ≤ V.time k.succ ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | V.time k.castSucc ω < s ∧ s ≤ V.time k.succ ω} from hs),
        Set.indicator_of_mem (show s ∈ {s : ℝ≥0 | V.time k.castSucc ω < s ∧ s ≤ V.time k.succ ω} from hs), mul_one]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | V.time k.castSucc ω < s ∧ s ≤ V.time k.succ ω} from hs),
        Set.indicator_of_notMem (show s ∉ {s : ℝ≥0 | V.time k.castSucc ω < s ∧ s ≤ V.time k.succ ω} from hs), mul_zero]
  rw [finiteVariationIntegral, h1, pathIntegral_finset_sum _ hA hrc, StepProcess.integral]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pathIntegral_const_mul, pathIntegral_indicator_Ioc hA hrc (V.mono ω k.castSucc_lt_succ.le)]
    rfl
  · intro k _
    have h2 : Set.OrdConnected {s : ℝ≥0 | V.time k.castSucc ω < s ∧ s ≤ V.time k.succ ω} := ⟨fun p hp q hq r hr ↦
      ⟨hp.1.trans_le (WithTop.coe_le_coe.2 hr.1), (WithTop.coe_le_coe.2 hr.2).trans hq.2⟩⟩
    have h3 : IntegrableOn (fun _ : ℝ≥0 ↦ (1 : ℝ)) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ A s ω) :=
      integrableOn_const (pathVariationMeasure_Ioc_lt_top hA hrc t).ne
    exact (h3.indicator h2.measurableSet).const_mul _

end Steps

end Kallenberg.Internal.StochasticCalculus
