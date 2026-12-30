/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Integrals in time for stochastic equations

Lebesgue measure on `ℝ≥0`, and the integrals `∫_0^t v_s ds` of functions and of progressive
processes: continuity, local variation, Stieltjes measure, measurability and translation in time. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticEquations

/-! ### Lebesgue measure on `ℝ≥0` -/

/-- Lebesgue measure on `ℝ≥0` is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_lebesgueNNReal : IsFiniteMeasureOnCompacts lebesgueNNReal :=
  IsFiniteMeasureOnCompacts.comap' (μ := (volume : Measure ℝ)) (f := ((↑) : ℝ≥0 → ℝ)) continuous_subtype_val
    (MeasurableEmbedding.subtype_coe measurableSet_Ici)

/-- Integrability on `(0, t]` for `lebesgueNNReal` is integrability on `(0, t]` for Lebesgue measure
on `ℝ`. -/
theorem integrableOn_lebesgueNNReal_Ioc_iff {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ f s) (Set.Ioc 0 t) lebesgueNNReal ↔ IntegrableOn f (Set.Ioc (0 : ℝ) t) volume := by
  have h := (MeasurableEmbedding.subtype_coe measurableSet_Ici).integrable_map_iff (μ := lebesgueNNReal.restrict (Set.Ioc 0 t)) (g := f)
  have hmap := Kallenberg.Internal.BrownianCalculus.map_lebesgueNNReal_restrict_Ioc 0 t
  rw [NNReal.coe_zero] at hmap
  rw [IntegrableOn, IntegrableOn, ← hmap]
  exact h.symm

/-- Translation of Lebesgue measure on `ℝ≥0`: the restriction to `(s + a, s + b]` is the image of
the restriction to `(a, b]` by `r ↦ s + r`. -/
theorem map_add_left_lebesgueNNReal_restrict_Ioc (s a b : ℝ≥0) :
    (lebesgueNNReal.restrict (Set.Ioc a b)).map (s + ·) = lebesgueNNReal.restrict (Set.Ioc (s + a) (s + b)) := by
  have hfin (a b : ℝ≥0) : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc a b)) :=
    isFiniteMeasure_restrict.2 (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; finiteness)
  have hs : Measurable fun r : ℝ≥0 ↦ s + r := measurable_const_add s
  have := Measure.isFiniteMeasure_map (lebesgueNNReal.restrict (Set.Ioc a b)) (s + ·)
  refine Measure.ext_of_Iic _ _ fun c ↦ ?_
  rw [Measure.map_apply hs measurableSet_Iic, Measure.restrict_apply (hs measurableSet_Iic), Measure.restrict_apply measurableSet_Iic,
    Set.inter_comm (Set.Iic c), Set.Ioc_inter_Iic, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  rcases le_or_gt s c with hc | hc
  · obtain ⟨c, rfl⟩ := exists_add_of_le hc
    have h : (fun r ↦ s + r) ⁻¹' Set.Iic (s + c) ∩ Set.Ioc a b = Set.Ioc a (min b c) := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, add_le_add_iff_left, Set.mem_Ioc, le_min_iff]
      tauto
    rw [h, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ← add_min, ENNReal.coe_add, ENNReal.coe_add,
      ENNReal.add_sub_add_eq_sub_left ENNReal.coe_ne_top]
  · have h : (fun r ↦ s + r) ⁻¹' Set.Iic c ∩ Set.Ioc a b = ∅ := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h ↦ absurd (le_self_add.trans h) (not_le.2 hc)
    rw [h, measure_empty, eq_comm, tsub_eq_zero_iff_le, ENNReal.coe_le_coe]
    exact (min_le_right _ _).trans (hc.le.trans le_self_add)

/-- Translation of an integral in time: `∫_{(s + a, s + b]} F = ∫_{(a, b]} F(s + ·)`. -/
theorem integral_lebesgueNNReal_Ioc_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ≥0 → E) (s a b : ℝ≥0) :
    ∫ r in Set.Ioc (s + a) (s + b), F r ∂lebesgueNNReal = ∫ r in Set.Ioc a b, F (s + r) ∂lebesgueNNReal := by
  rw [← map_add_left_lebesgueNNReal_restrict_Ioc]
  exact ((continuous_const_add s).measurableEmbedding (add_right_injective s)).integral_map F

/-- Translation of a lower integral in time: `∫⁻_{(s + a, s + b]} F = ∫⁻_{(a, b]} F(s + ·)`. -/
theorem lintegral_lebesgueNNReal_Ioc_add (F : ℝ≥0 → ℝ≥0∞) (s a b : ℝ≥0) :
    ∫⁻ r in Set.Ioc (s + a) (s + b), F r ∂lebesgueNNReal = ∫⁻ r in Set.Ioc a b, F (s + r) ∂lebesgueNNReal := by
  rw [← map_add_left_lebesgueNNReal_restrict_Ioc]
  exact ((continuous_const_add s).measurableEmbedding (add_right_injective s)).lintegral_map F

/-! ### Primitives of locally integrable functions -/

/-- The primitive of a real function that is integrable on every `(0, t]` is continuous. -/
theorem continuous_integral_Ioc {v : ℝ≥0 → ℝ} (hv : ∀ t, IntegrableOn v (Set.Ioc 0 t) lebesgueNNReal) :
    Continuous fun t ↦ ∫ s in Set.Ioc 0 t, v s ∂lebesgueNNReal := by
  rw [Kallenberg.Internal.BrownianCalculus.setIntegral_eq_pathIntegral]
  exact Kallenberg.Internal.StochasticCalculus.continuous_pathIntegral Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe
    NNReal.continuous_coe (by simpa only [Kallenberg.Internal.BrownianCalculus.pathVariationMeasure_coe] using hv)

/-- The primitive of a real function that is integrable on every `(0, t]` has locally finite
variation. -/
theorem locallyBoundedVariationOn_integral_Ioc {v : ℝ≥0 → ℝ} (hv : ∀ t, IntegrableOn v (Set.Ioc 0 t) lebesgueNNReal) :
    LocallyBoundedVariationOn (fun t ↦ ∫ s in Set.Ioc 0 t, v s ∂lebesgueNNReal) Set.univ := by
  rw [Kallenberg.Internal.BrownianCalculus.setIntegral_eq_pathIntegral]
  exact Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_pathIntegral Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe
    NNReal.continuous_coe.isRightContinuous (by simpa only [Kallenberg.Internal.BrownianCalculus.pathVariationMeasure_coe] using hv)

/-- The Stieltjes measure of the path `t ↦ ∫_0^t g ds`, for `g ≥ 0` locally integrable, has the
density `g`. -/
theorem pathMeasure_integral_Ioc {g : ℝ≥0 → ℝ} (hg : ∀ s, 0 ≤ g s) (hi : ∀ t, IntegrableOn g (Set.Ioc 0 t) lebesgueNNReal) :
    pathMeasure (fun t ↦ ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal) = lebesgueNNReal.withDensity fun s ↦ ENNReal.ofReal (g s) := by
  have h0 : (lebesgueNNReal.withDensity fun s ↦ ENNReal.ofReal (g s)) {0} = 0 :=
    withDensity_absolutelyContinuous _ _ (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
  have he (t : ℝ≥0) : (lebesgueNNReal.withDensity fun s ↦ ENNReal.ofReal (g s)) (Set.Ioc 0 t) =
      ENNReal.ofReal (∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal) := by
    rw [withDensity_apply _ measurableSet_Ioc, ofReal_integral_eq_lintegral_ofReal (hi t) (.of_forall hg)]
  have h := (Kallenberg.Internal.StochasticCalculus.pathMeasure_toReal_measure_Ioc h0 fun t ↦ by
    rw [he t]
    exact ENNReal.ofReal_ne_top).2.2
  rw [← h]
  congr 1
  funext t
  rw [he t, ENNReal.toReal_ofReal (integral_nonneg hg)]

/-! ### Progressive processes -/

section Progressive

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- A progressive process is progressive for every larger filtration. -/
theorem isStronglyProgressive_mono_filtration {β : Type*} [TopologicalSpace β] {𝓕 𝓖 : Filtration ℝ≥0 m} (hle : 𝓕 ≤ 𝓖)
    {u : ℝ≥0 → Ω → β} (h : IsStronglyProgressive 𝓕 u) : IsStronglyProgressive 𝓖 u := fun t ↦
  (h t).mono (sup_le_sup_left (MeasurableSpace.comap_mono (hle t)) _)

/-- The integral `∫_0^t V_s ds` of a progressive process is measurable for the σ-field at the time
`t`. The filtration is arbitrary, and the integral is `0` where it does not exist. -/
theorem stronglyMeasurable_integral_Ioc_of_isStronglyProgressive {𝓕 : Filtration ℝ≥0 m} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : ℝ≥0 → Ω → E} (hV : IsStronglyProgressive 𝓕 V) (t : ℝ≥0) :
    StronglyMeasurable[𝓕 t] fun ω ↦ ∫ s in Set.Ioc 0 t, V s ω ∂lebesgueNNReal := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let _ : MeasurableSpace Ω := 𝓕 t
  have hφ : Measurable fun p : Ω × ℝ≥0 ↦ ((⟨min p.2 t, min_le_right p.2 t⟩ : Set.Iic t), p.1) :=
    ((measurable_snd.min measurable_const).subtype_mk).prodMk measurable_fst
  have h := ((hV t).comp_measurable hφ).integral_prod_right' (ν := lebesgueNNReal.restrict (Set.Ioc 0 t))
  convert h using 2 with ω
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  change V s ω = V (min s t) ω
  rw [min_eq_left hs.2]

end Progressive

end Kallenberg.Internal.StochasticEquations
