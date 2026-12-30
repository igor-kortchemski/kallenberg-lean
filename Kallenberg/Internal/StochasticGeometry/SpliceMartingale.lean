/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.DensityMartingales
public import Kallenberg.Internal.StochasticEquations.SolutionPathSpace
public import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Auxiliary results: Concatenation of stopped martingale laws

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`: paths
stopped when they leave an open set, two paths joined at a time `r`, and the concatenation of the
laws of two stopped martingales. -/

@[expose] public section

open MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal BoundedContinuousFunction

namespace Kallenberg.Internal.StochasticGeometry.SpliceMartingale

/-! ### Definitions -/

section Definitions

variable {Z : Type*} [TopologicalSpace Z]

/-- The first time at which the path `p` is outside `U`, or `h` if it is smaller. -/
noncomputable def cut (U : Set Z) (h : ℝ≥0) (p : C(ℝ≥0, Z)) : ℝ≥0 := sInf (insert h {t | p t ∉ U})

/-- The path `p` stopped at the time `cut U h p`. -/
noncomputable def stop (U : Set Z) (h : ℝ≥0) (p : C(ℝ≥0, Z)) : C(ℝ≥0, Z) := ⟨fun t ↦ p (min t (cut U h p)), by fun_prop⟩

open scoped Classical in
/-- The path that follows `p` up to the time `r`, and then `q`, started at the time `r`. If `q` does
not start from `p r`, the value is `p`. -/
noncomputable def join (r : ℝ≥0) (p q : C(ℝ≥0, Z)) : C(ℝ≥0, Z) :=
  if h : q 0 = p r then
    ⟨fun t ↦ if t ≤ r then p t else q (t - r), by
      refine Continuous.if_le p.continuous (by fun_prop) continuous_id continuous_const ?_
      rintro t rfl
      simp [h]⟩
  else p

/-- The process `f(p_t) - f(p_0) - ∫_0^t g(p_r) dr` on the path space. -/
noncomputable def J (f g : Z →ᵇ ℝ) (t : ℝ≥0) (p : C(ℝ≥0, Z)) : ℝ :=
  f (p t) - f (p 0) - ∫ r in Set.Ioc 0 t, g (p r) ∂lebesgueNNReal

/-- The values of the joined path, if `q` starts from `p r`. -/
theorem join_apply (r t : ℝ≥0) (p q : C(ℝ≥0, Z)) (h : q 0 = p r) : join r p q t = if t ≤ r then p t else q (t - r) := by
  rw [join, dite_eq_left_of_eq_true (eq_true h)]
  rfl

/-- If `q` does not start from `p r`, the joined path is `p`. -/
theorem join_of_ne (r : ℝ≥0) (p q : C(ℝ≥0, Z)) (h : q 0 ≠ p r) : join r p q = p := by
  rw [join, dite_eq_right_of_eq_false (eq_false h)]

/-- The joined path agrees with `p` up to the time `r`. -/
theorem join_apply_of_le {r t : ℝ≥0} (p q : C(ℝ≥0, Z)) (ht : t ≤ r) : join r p q t = p t := by
  by_cases h : q 0 = p r
  · rw [join_apply r t p q h, ite_eq_left ht]
  · rw [join_of_ne r p q h]

/-- The joined path follows `q` after the time `r`, if `q` starts from `p r`. -/
theorem join_apply_add (r t : ℝ≥0) (p q : C(ℝ≥0, Z)) (h : q 0 = p r) : join r p q (r + t) = q t := by
  rw [join_apply r _ p q h]
  split_ifs with ht
  · obtain rfl : t = 0 := by simpa using ht
    rw [add_zero, h]
  · rw [add_tsub_cancel_left]

/-- The values of the joined path in all cases. -/
private lemma join_apply_ite [DecidableEq Z] (r t : ℝ≥0) (p q : C(ℝ≥0, Z)) :
    join r p q t = if q 0 = p r then (if t ≤ r then p t else q (t - r)) else p t := by
  split_ifs with h ht
  · exact join_apply_of_le p q ht
  · rw [join_apply r t p q h, ite_eq_right ht]
  · rw [join_of_ne r p q h]

/-- The time `cut U h p` is at most `h`. -/
theorem cut_le (U : Set Z) (h : ℝ≥0) (p : C(ℝ≥0, Z)) : cut U h p ≤ h := csInf_le (OrderBot.bddBelow _) (Set.mem_insert _ _)

/-- For an open set `U`, the time `cut U h p` is at most `t` if and only if `h ≤ t` or `p` is
outside `U` at some time `s ≤ t`. -/
theorem cut_le_iff {U : Set Z} (hu : IsOpen U) (h t : ℝ≥0) (p : C(ℝ≥0, Z)) : cut U h p ≤ t ↔ h ≤ t ∨ ∃ s ≤ t, p s ∉ U := by
  have hc : IsClosed (insert h {t | p t ∉ U}) := by
    rw [Set.insert_eq]
    exact isClosed_singleton.union (hu.isClosed_compl.preimage p.continuous)
  constructor
  · intro ht
    rcases hc.csInf_mem (Set.insert_nonempty _ _) (OrderBot.bddBelow _) with h1 | h1
    · exact .inl (h1.symm.le.trans ht)
    · exact .inr ⟨_, ht, h1⟩
  · rintro (ht | ⟨s, hs, h1⟩)
    · exact (cut_le U h p).trans ht
    · exact (csInf_le (OrderBot.bddBelow _) (Set.mem_insert_of_mem _ h1)).trans hs

end Definitions

/-! ### Measurability -/

section Measurability

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- The evaluation at `s ≤ t` is measurable for the past at `t`. -/
private lemma measurable_eval_of_le {s t : ℝ≥0} (h : s ≤ t) : Measurable[evalFiltration Z t] fun p : C(ℝ≥0, Z) ↦ p s :=
  measurable_iff_comap_le.2 ((Internal.StochasticEquations.comap_eval_le s).trans ((evalFiltration Z).mono h))

/-- A map into the path space is measurable for the past at `t` as soon as its values up to `t` are.
-/
private lemma comap_past_le {Ω : Type*} {m : MeasurableSpace Ω} {F : Ω → C(ℝ≥0, Z)} {t : ℝ≥0}
    (h : ∀ s ≤ t, Measurable[m] fun ω ↦ F ω s) : (evalFiltration Z t).comap F ≤ m := by
  change (⨆ s ≤ t, MeasurableSpace.comap (fun x : C(ℝ≥0, Z) ↦ x s) inferInstance).comap F ≤ m
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup₂_le fun s hs ↦ (h s hs).comap_le

/-- An event of the past at `t` only depends on the path up to `t`. -/
private lemma mem_iff_of_eqOn {t : ℝ≥0} {A : Set C(ℝ≥0, Z)} (hA : MeasurableSet[evalFiltration Z t] A) {p q : C(ℝ≥0, Z)}
    (h : ∀ s ≤ t, p s = q s) : p ∈ A ↔ q ∈ A := by
  have h1 : (evalFiltration Z t).comap (fun b : Bool ↦ if b then p else q) ≤ ⊥ := by
    refine comap_past_le fun s hs ↦ ?_
    have h2 : (fun b : Bool ↦ (if b then p else q) s) = fun _ ↦ q s := by
      funext b
      cases b
      · rfl
      · exact h s hs
    rw [h2]
    exact measurable_const
  rcases MeasurableSpace.measurableSet_bot_iff.1 (h1 _ ⟨A, hA, rfl⟩) with h3 | h3
  · have h4 (b : Bool) : ¬ (if b then p else q) ∈ A := fun hb ↦ (h3 ▸ (show b ∈ (fun b : Bool ↦ if b then p else q) ⁻¹' A from hb) : b ∈ (∅ : Set Bool))
    exact iff_of_false (h4 true) (h4 false)
  · have h4 (b : Bool) : (if b then p else q) ∈ A := (h3 ▸ Set.mem_univ b : b ∈ (fun b : Bool ↦ if b then p else q) ⁻¹' A)
    exact iff_of_true (h4 true) (h4 false)

variable [PolishSpace Z]

/-- The joined path depends measurably on the time and on the two paths. -/
theorem measurable_join : Measurable (fun x : ℝ≥0 × C(ℝ≥0, Z) × C(ℝ≥0, Z) ↦ join x.1 x.2.1 x.2.2) := by
  classical
  refine measurable_iff_eval.2 fun t ↦ ?_
  simp only [join_apply_ite]
  have h1 : Measurable fun x : ℝ≥0 × C(ℝ≥0, Z) × C(ℝ≥0, Z) ↦ x.2.1 x.1 := by
    refine Continuous.measurable ?_
    fun_prop
  have h2 : Measurable fun x : ℝ≥0 × C(ℝ≥0, Z) × C(ℝ≥0, Z) ↦ x.2.2 (t - x.1) := by
    refine Continuous.measurable ?_
    fun_prop
  have h3 (s : ℝ≥0) : Measurable fun x : ℝ≥0 × C(ℝ≥0, Z) × C(ℝ≥0, Z) ↦ x.2.1 s := by
    refine Continuous.measurable ?_
    fun_prop
  have h4 : Measurable fun x : ℝ≥0 × C(ℝ≥0, Z) × C(ℝ≥0, Z) ↦ x.2.2 0 := by
    refine Continuous.measurable ?_
    fun_prop
  exact Measurable.ite (measurableSet_eq_fun h4 h1) (Measurable.ite (measurableSet_le measurable_const measurable_fst) (h3 t) h2) (h3 t)

/-- For fixed `r` and `p`, the past at `t` of the joined path only depends on the past at `t - r` of
`q`. -/
private lemma comap_join_le (r t : ℝ≥0) (p : C(ℝ≥0, Z)) : (evalFiltration Z t).comap (join r p) ≤ evalFiltration Z (t - r) := by
  classical
  refine comap_past_le fun s hs ↦ ?_
  simp only [join_apply_ite]
  let past : MeasurableSpace C(ℝ≥0, Z) := evalFiltration Z (t - r)
  have h0 : MeasurableSet[evalFiltration Z (t - r)] {q : C(ℝ≥0, Z) | q 0 = p r} :=
    measurable_eval_of_le zero_le (measurableSet_singleton (p r))
  refine Measurable.ite h0 ?_ measurable_const
  split_ifs
  · exact measurable_const
  · exact measurable_eval_of_le (tsub_le_tsub_right hs r)

/-- For an open set `U`, the time `cut U h` is a stopping time of the raw filtration of the
evaluations, and the path stopped at this time depends measurably on the path. -/
theorem cut_stop (U : Set Z) (hu : IsOpen U) (h : ℝ≥0) :
    IsStoppingTime (evalFiltration Z) (fun p ↦ (cut U h p : WithTop ℝ≥0)) ∧ Measurable (stop U h) := by
  have h1 : IsStoppingTime (evalFiltration Z) (fun p ↦ (cut U h p : WithTop ℝ≥0)) := by
    intro t
    have h2 : {p : C(ℝ≥0, Z) | (cut U h p : WithTop ℝ≥0) ≤ t} =
        {_p | h ≤ t} ∪ (Internal.StochasticEquations.stoppedPath t ⁻¹' {p | Set.MapsTo p (Set.Icc 0 t) U})ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, cut_le_iff hu, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, Set.MapsTo,
        Internal.StochasticEquations.stoppedPath_apply, Set.mem_Icc, zero_le, true_and, not_forall]
      refine or_congr_right ⟨fun ⟨s, hs, h3⟩ ↦ ⟨s, hs, by rwa [min_eq_left hs]⟩, fun ⟨s, hs, h3⟩ ↦ ⟨s, hs, by rwa [min_eq_left hs] at h3⟩⟩
    rw [h2]
    exact (MeasurableSet.const _).union
      (Internal.StochasticEquations.measurable_stoppedPath t (isOpen_setOfPred_mapsTo isCompact_Icc hu).measurableSet).compl
  refine ⟨h1, ?_⟩
  have h2 : Measurable (cut U h) := measurable_of_Iic fun t ↦ by
    have h3 := (evalFiltration Z).le t _ (h1 t)
    simp only [WithTop.coe_le_coe] at h3
    exact h3
  exact Internal.StochasticEquations.continuous_stoppedPath.measurable.comp (h2.prodMk measurable_id)

end Measurability

/-! ### The process `J` -/

section Process

variable {Z : Type*} [TopologicalSpace Z]

/-- The function `g` along a continuous path is integrable on bounded intervals. -/
private lemma integrableOn_path (g : Z →ᵇ ℝ) (p : C(ℝ≥0, Z)) (a b : ℝ≥0) :
    IntegrableOn (fun s ↦ g (p s)) (Set.Ioc a b) lebesgueNNReal := by
  have := Internal.StochasticEquations.isFiniteMeasureOnCompacts_lebesgueNNReal
  have h : Continuous fun s ↦ g (p s) := by fun_prop
  exact (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

/-- The process `J` starts from `0`. -/
theorem J_zero (f g : Z →ᵇ ℝ) (p : C(ℝ≥0, Z)) : J f g 0 p = 0 := by simp [J]

/-- The process `J` is continuous in time. -/
theorem continuous_J (f g : Z →ᵇ ℝ) (p : C(ℝ≥0, Z)) : Continuous fun t ↦ J f g t p := by
  have h := Internal.StochasticEquations.continuous_integral_Ioc fun t ↦ integrableOn_path g p 0 t
  have h1 : Continuous fun t ↦ f (p t) := by fun_prop
  exact (h1.sub continuous_const).sub h

/-- The process `J` is bounded on bounded time intervals. -/
theorem norm_J_le (f g : Z →ᵇ ℝ) (t : ℝ≥0) (p : C(ℝ≥0, Z)) : ‖J f g t p‖ ≤ 2 * ‖f‖ + ‖g‖ * t := by
  have h1 : ‖∫ r in Set.Ioc 0 t, g (p r) ∂lebesgueNNReal‖ ≤ ‖g‖ * t := by
    have h2 : lebesgueNNReal (Set.Ioc 0 t) = t := by simp [Internal.JumpProcess.lebesgueNNReal_Ioc]
    have h3 := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal) (s := Set.Ioc 0 t) (f := fun r ↦ g (p r)) (C := ‖g‖)
      (by simp [h2]) fun r _ ↦ g.norm_coe_le_norm (p r)
    simpa [Measure.real, h2] using h3
  have h2 := f.norm_coe_le_norm (p t)
  have h3 := f.norm_coe_le_norm (p 0)
  have h4 := norm_sub_le (f (p t) - f (p 0)) (∫ r in Set.Ioc 0 t, g (p r) ∂lebesgueNNReal)
  have h5 := norm_sub_le (f (p t)) (f (p 0))
  rw [J]
  linarith

/-- The process `J` at `t` only depends on the path up to `t`. -/
private lemma J_congr (f g : Z →ᵇ ℝ) {t : ℝ≥0} {p q : C(ℝ≥0, Z)} (h : ∀ s ≤ t, p s = q s) : J f g t p = J f g t q := by
  rw [J, J, h t le_rfl, h 0 zero_le, setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [h s hs.2]]

/-- The process `J` of a joined path, after the time `r`. -/
theorem J_join_add (f g : Z →ᵇ ℝ) (r t : ℝ≥0) (p q : C(ℝ≥0, Z)) (h : q 0 = p r) :
    J f g (r + t) (join r p q) = J f g r p + J f g t q := by
  have h1 : Set.Ioc 0 (r + t) = Set.Ioc 0 r ∪ Set.Ioc r (r + t) := (Set.Ioc_union_Ioc_eq_Ioc zero_le le_self_add).symm
  have h2 : ∫ s in Set.Ioc r (r + t), g (join r p q s) ∂lebesgueNNReal = ∫ s in Set.Ioc 0 t, g (q s) ∂lebesgueNNReal := by
    have h3 := Internal.StochasticEquations.integral_lebesgueNNReal_Ioc_add (fun s ↦ g (join r p q s)) r 0 t
    simpa only [add_zero, join_apply_add r _ p q h] using h3
  have h4 : ∫ s in Set.Ioc 0 r, g (join r p q s) ∂lebesgueNNReal = ∫ s in Set.Ioc 0 r, g (p s) ∂lebesgueNNReal :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [join_apply_of_le p q hs.2]
  rw [J, J, J, h1, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (integrableOn_path g _ _ _) (integrableOn_path g _ _ _), h2, h4,
    join_apply_add r t p q h, join_apply_of_le p q zero_le, h]
  ring

/-- The stopped process of a joined path splits at the time `r`. -/
private lemma stoppedProcess_join (f g : Z →ᵇ ℝ) (r t : ℝ≥0) (p q : C(ℝ≥0, Z)) (s R : C(ℝ≥0, Z) → WithTop ℝ≥0) (h : q 0 = p r)
    (hR : R (join r p q) = r + s q) :
    stoppedProcess (J f g) R t (join r p q) = J f g (min t r) p + stoppedProcess (J f g) s (t - r) q := by
  simp only [stoppedProcess, hR]
  rcases le_total t r with ht | ht
  · have h1 : min (t : WithTop ℝ≥0) (r + s q) = t := min_eq_left ((WithTop.coe_le_coe.2 ht).trans le_self_add)
    have h2 : min ((0 : ℝ≥0) : WithTop ℝ≥0) (s q) = (0 : ℝ≥0) := min_eq_left zero_le
    rw [h1, tsub_eq_zero_of_le ht, h2, StochasticCalculus.WithTop.untopA_coe_nnreal, StochasticCalculus.WithTop.untopA_coe_nnreal, J_zero, add_zero, min_eq_left ht]
    exact J_congr f g fun u hu ↦ join_apply_of_le p q (hu.trans ht)
  · obtain ⟨v, rfl⟩ := exists_add_of_le ht
    rw [add_tsub_cancel_left, min_eq_right ht]
    cases s q with
    | top => rw [add_top, min_top_right, min_top_right, StochasticCalculus.WithTop.untopA_coe_nnreal, StochasticCalculus.WithTop.untopA_coe_nnreal, J_join_add f g r v p q h]
    | coe a =>
      rw [← WithTop.coe_add, ← WithTop.coe_min, ← WithTop.coe_min, StochasticCalculus.WithTop.untopA_coe_nnreal, StochasticCalculus.WithTop.untopA_coe_nnreal, ← add_min,
        J_join_add f g r _ p q h]

/-- The stopped process is bounded on bounded time intervals. -/
private lemma norm_stoppedProcess_J_le (f g : Z →ᵇ ℝ) (s : C(ℝ≥0, Z) → WithTop ℝ≥0) (t : ℝ≥0) (p : C(ℝ≥0, Z)) :
    ‖stoppedProcess (J f g) s t p‖ ≤ 2 * ‖f‖ + ‖g‖ * t := by
  have h1 : (min (t : WithTop ℝ≥0) (s p)).untopA ≤ t := by
    cases s p with
    | top => rw [min_top_right, StochasticCalculus.WithTop.untopA_coe_nnreal]
    | coe a =>
      rw [← WithTop.coe_min, StochasticCalculus.WithTop.untopA_coe_nnreal]
      exact min_le_left t a
  refine (norm_J_le f g _ p).trans ?_
  gcongr

variable [MeasurableSpace Z] [BorelSpace Z]

/-- The process `J` is adapted to the raw filtration of the evaluations. -/
theorem stronglyAdapted_J (f g : Z →ᵇ ℝ) : StronglyAdapted (evalFiltration Z) (J f g) := by
  have h1 (k : Z →ᵇ ℝ) {s t : ℝ≥0} (h : s ≤ t) : StronglyMeasurable[evalFiltration Z t] fun p : C(ℝ≥0, Z) ↦ k (p s) :=
    (k.continuous.measurable.comp (measurable_eval_of_le h)).stronglyMeasurable
  have h2 : StronglyAdapted (evalFiltration Z) fun s (p : C(ℝ≥0, Z)) ↦ g (p s) := fun s ↦ h1 g le_rfl
  have h3 := h2.isStronglyProgressive_of_continuous fun p ↦ by fun_prop
  intro t
  exact ((h1 f le_rfl).sub (h1 f zero_le)).sub (Internal.StochasticEquations.stronglyMeasurable_integral_Ioc_of_isStronglyProgressive h3 t)

/-! ### Concatenation -/

variable [PolishSpace Z]

/-- Concatenation of the laws of two stopped martingales. Under `P` the process `J f g` stopped at
`r` is a martingale, and for almost every `p` the law `k p` gives the paths that start from
`p (r p)`, under which `J f g` stopped at `s` is a martingale. Then, under the law of the path that
follows `p` up to `r p` and then a path of law `k p`, the process `J f g` stopped at `R = r + s` is
a martingale. -/
theorem splice (f g : Z →ᵇ ℝ) (P : Measure C(ℝ≥0, Z)) [IsProbabilityMeasure P] (r : C(ℝ≥0, Z) → ℝ≥0)
    (hr : IsStoppingTime (evalFiltration Z) (fun p ↦ (r p : WithTop ℝ≥0))) (k : Kernel C(ℝ≥0, Z) C(ℝ≥0, Z)) [IsMarkovKernel k]
    (s R : C(ℝ≥0, Z) → WithTop ℝ≥0) (hR : IsStoppingTime (evalFiltration Z) R)
    (h : Martingale (fun t p ↦ J f g (min t (r p)) p) (evalFiltration Z) P)
    (hk : ∀ᵐ p ∂P, Martingale (stoppedProcess (J f g) s) (evalFiltration Z) (k p) ∧
      ∀ᵐ q ∂k p, q 0 = p (r p) ∧ R (join (r p) p q) = ↑(r p) + s q) :
    Martingale (stoppedProcess (J f g) R) (evalFiltration Z) ((P ⊗ₘ k).map (fun x ↦ join (r x.1) x.1 x.2)) := by
  have hrm : Measurable r := measurable_of_Iic fun t ↦ by
    have h3 := (evalFiltration Z).le t _ (hr t)
    simp only [WithTop.coe_le_coe] at h3
    exact h3
  have hΦ : Measurable fun x : C(ℝ≥0, Z) × C(ℝ≥0, Z) ↦ join (r x.1) x.1 x.2 :=
    measurable_join.comp ((hrm.comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd))
  have hprob : IsProbabilityMeasure ((P ⊗ₘ k).map (fun x ↦ join (r x.1) x.1 x.2)) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hM : StronglyAdapted (evalFiltration Z) (stoppedProcess (J f g) R) :=
    (stronglyAdapted_J f g).stoppedProcess (continuous_J f g) hR
  have hint (t : ℝ≥0) : Integrable (stoppedProcess (J f g) R t) ((P ⊗ₘ k).map (fun x ↦ join (r x.1) x.1 x.2)) :=
    .of_bound ((hM t).mono ((evalFiltration Z).le t)).aestronglyMeasurable _ (.of_forall (norm_stoppedProcess_J_le f g R t))
  refine (Internal.BrownianCalculus.martingale_iff_setIntegral_eq hM hint).2 fun i j hij A hA ↦ ?_
  have hA' : MeasurableSet A := (evalFiltration Z).le i _ hA
  have hD : Integrable (fun p ↦ stoppedProcess (J f g) R j p - stoppedProcess (J f g) R i p)
      ((P ⊗ₘ k).map (fun x ↦ join (r x.1) x.1 x.2)) := (hint j).sub (hint i)
  have hG : Integrable (((fun x : C(ℝ≥0, Z) × C(ℝ≥0, Z) ↦ join (r x.1) x.1 x.2) ⁻¹' A).indicator
      fun x ↦ stoppedProcess (J f g) R j (join (r x.1) x.1 x.2) - stoppedProcess (J f g) R i (join (r x.1) x.1 x.2)) (P ⊗ₘ k) :=
    (hD.comp_measurable hΦ).indicator (hΦ hA')
  symm
  rw [← sub_eq_zero, ← integral_sub (hint j).integrableOn (hint i).integrableOn,
    setIntegral_map hA' hD.aestronglyMeasurable hΦ.aemeasurable, ← integral_indicator (hΦ hA'),
    Measure.integral_compProd hG]
  -- the increment before `r`, which only depends on `p`
  have hE : MeasurableSet[evalFiltration Z i] (A ∩ {p | i < r p}) := by
    refine hA.inter ?_
    have h1 := (hr i).compl
    have h2 : {p | i < r p} = {p | (r p : WithTop ℝ≥0) ≤ i}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, WithTop.coe_le_coe, not_le]
    rwa [h2]
  have hE' := (evalFiltration Z).le i _ hE
  have key : ∀ᵐ p ∂P, ∫ q, ((fun x : C(ℝ≥0, Z) × C(ℝ≥0, Z) ↦ join (r x.1) x.1 x.2) ⁻¹' A).indicator
      (fun x ↦ stoppedProcess (J f g) R j (join (r x.1) x.1 x.2) - stoppedProcess (J f g) R i (join (r x.1) x.1 x.2)) (p, q) ∂k p =
      (A ∩ {p | i < r p}).indicator (fun p ↦ J f g (min j (r p)) p - J f g (min i (r p)) p) p := by
    filter_upwards [hk] with p hp
    obtain ⟨hN, hq⟩ := hp
    have hB : MeasurableSet[evalFiltration Z (i - r p)] (join (r p) p ⁻¹' A) := comap_join_le (r p) i p _ ⟨A, hA, rfl⟩
    have hB' := (evalFiltration Z).le _ _ hB
    have h1 : ∀ᵐ q ∂k p, ((fun x : C(ℝ≥0, Z) × C(ℝ≥0, Z) ↦ join (r x.1) x.1 x.2) ⁻¹' A).indicator
        (fun x ↦ stoppedProcess (J f g) R j (join (r x.1) x.1 x.2) - stoppedProcess (J f g) R i (join (r x.1) x.1 x.2)) (p, q) =
        (A ∩ {p | i < r p}).indicator (fun p ↦ J f g (min j (r p)) p - J f g (min i (r p)) p) p +
          (join (r p) p ⁻¹' A).indicator
            (fun q ↦ stoppedProcess (J f g) s (j - r p) q - stoppedProcess (J f g) s (i - r p) q) q := by
      classical
      filter_upwards [hq] with q hq
      have hj := stoppedProcess_join f g (r p) j p q s R hq.1 hq.2
      have hi := stoppedProcess_join f g (r p) i p q s R hq.1 hq.2
      simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, hi, hj]
      rcases lt_or_ge i (r p) with hir | hir
      · have h2 : join (r p) p q ∈ A ↔ p ∈ A := mem_iff_of_eqOn hA fun u hu ↦ join_apply_of_le p q (hu.trans hir.le)
        simp only [h2, hir, and_true]
        split_ifs <;> ring
      · rw [min_eq_right hir, min_eq_right (hir.trans hij)]
        simp only [hir.not_gt, and_false, ite_false]
        split_ifs <;> ring
    have h2 : Integrable (fun q ↦ (join (r p) p ⁻¹' A).indicator
        (fun q ↦ stoppedProcess (J f g) s (j - r p) q - stoppedProcess (J f g) s (i - r p) q) q) (k p) :=
      ((hN.integrable _).sub (hN.integrable _)).indicator hB'
    rw [integral_congr_ae h1, integral_add (integrable_const _) h2, integral_const,
      integral_indicator hB', integral_sub (hN.integrable _).integrableOn (hN.integrable _).integrableOn,
      hN.setIntegral_eq (tsub_le_tsub_right hij (r p)) hB, sub_self, add_zero]
    simp
  rw [integral_congr_ae key, integral_indicator hE', integral_sub (h.integrable j).integrableOn (h.integrable i).integrableOn,
    h.setIntegral_eq hij hE, sub_self]

end Process

end Kallenberg.Internal.StochasticGeometry.SpliceMartingale
