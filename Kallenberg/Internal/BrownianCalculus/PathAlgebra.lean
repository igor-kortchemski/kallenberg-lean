/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral

/-! # Pathwise Girsanov algebra -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A real path continuous on every compact interval `[0, n]` is continuous everywhere. -/
theorem continuous_of_forall_nat_continuousOn {x : ℝ≥0 → ℝ} (h : ∀ n : ℕ, ContinuousOn x (Set.Icc 0 (n : ℝ≥0))) :
    Continuous x := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (t + 1)
  exact (h n).continuousAt (mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun s hs ↦ ⟨zero_le, (le_of_lt hs).trans hn⟩)

/-- A path with finite variation on every `[0, n]` has locally bounded variation everywhere. -/
theorem locallyBoundedVariationOn_of_forall_nat_ne_top {x : ℝ≥0 → ℝ}
    (h : ∀ n : ℕ, eVariationOn x (Set.Icc 0 (n : ℝ≥0)) ≠ ∞) : LocallyBoundedVariationOn x Set.univ := by
  intro a b _ _
  obtain ⟨n, hn⟩ := exists_nat_ge b
  exact ne_top_of_le_ne_top (h n) (eVariationOn.mono x fun s hs ↦ ⟨zero_le, hs.2.2.trans hn⟩)

/-- If `z` has a positive infimum on `[0, t]` and `v` is integrable on `(0, t]`, then so is `v z⁻¹`.
-/
theorem integrableOn_mul_inv_of_iInf_pos {v z : ℝ≥0 → ℝ} {μ : Measure ℝ≥0} {t : ℝ≥0} (hz : Measurable z)
    (hpos : 0 < ⨅ s : Set.Iic t, z s) (hv : IntegrableOn v (Set.Ioc 0 t) μ) : IntegrableOn (fun s ↦ v s * (z s)⁻¹) (Set.Ioc 0 t) μ := by
  have hbdd : BddBelow (Set.range fun r : Set.Iic t ↦ z r) := by
    by_contra h
    exact hpos.ne' (Real.iInf_of_not_bddBelow h)
  have h : Integrable (fun s ↦ (z s)⁻¹ * v s) (μ.restrict (Set.Ioc 0 t)) := by
    refine Integrable.bdd_mul (c := (⨅ s : Set.Iic t, z s)⁻¹) hv hz.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hle : (⨅ r : Set.Iic t, z r) ≤ z s := ciInf_le hbdd ⟨s, hs.2⟩
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hpos.le.trans hle))]
    exact inv_anti₀ hpos hle
  simpa only [IntegrableOn, mul_comm] using h

/-- `v · (z · c) = z · (v · c)` for one path, if `v`, `z` and `v z` are integrable for `|dc|`. -/
theorem pathIntegral_pathIntegral_comm {c v z : ℝ≥0 → ℝ} (hc : LocallyBoundedVariationOn c Set.univ) (hcc : IsRightContinuous c)
    (hvc : ∀ t, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure c)) (hzc : ∀ t, IntegrableOn z (Set.Ioc 0 t) (pathVariationMeasure c))
    (t : ℝ≥0) (hvz : IntegrableOn (fun s ↦ v s * z s) (Set.Ioc 0 t) (pathVariationMeasure c)) :
    pathIntegral v (pathIntegral z c) t = pathIntegral z (pathIntegral v c) t := by
  have hzv : IntegrableOn (fun s ↦ z s * v s) (Set.Ioc 0 t) (pathVariationMeasure c) := by simpa only [mul_comm] using hvz
  rw [pathIntegral_pathIntegral hc hcc hzc hvz, pathIntegral_pathIntegral hc hcc hvc hzv]
  exact pathIntegral_congr c fun s _ _ ↦ mul_comm _ _

end Kallenberg.Internal.BrownianCalculus
