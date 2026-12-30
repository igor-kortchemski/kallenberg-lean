/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base

/-! # Monotone paths with infinite terminal value -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A monotone real path whose supremum under `ENNReal.ofReal` is `⊤` tends to infinity. -/
theorem tendsto_atTop_of_iSup_ofReal_eq_top {f : ℝ≥0 → ℝ} (hmono : Monotone f)
    (htop : (⨆ t, ENNReal.ofReal (f t)) = ⊤) : Tendsto f atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone hmono ?_
  intro b
  by_contra hneg
  have hlt : ∀ t, f t < b := fun t => not_le.mp fun hbt => hneg ⟨t, hbt⟩
  have hle : (⨆ t, ENNReal.ofReal (f t)) ≤ ENNReal.ofReal b := by
    refine iSup_le fun t => ?_
    exact ENNReal.ofReal_le_ofReal (hlt t).le
  have htop_lt : (⨆ t, ENNReal.ofReal (f t)) < ⊤ := by
    refine lt_of_le_of_lt hle ?_
    simp
  exact (ne_of_lt htop_lt) htop

/-- If `Z t` is nonnegative almost surely and converges to `ξ` in `L¹` along `atTop`, then `ξ` is
nonnegative almost surely. -/
theorem ae_nonneg_of_tendsto_eLpNorm_one {Z : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (hZ_nonneg : ∀ t, ∀ᵐ ω ∂P, 0 ≤ Z t ω) (hξ : Integrable ξ P)
    (htend : Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => Z t ω - ξ ω) 1 P) atTop (𝓝 0)) :
    0 ≤ᵐ[P] ξ := by
  have hcont : Continuous fun x : ℝ => (-x)⁺ := by fun_prop
  have hmeas : AEStronglyMeasurable (fun ω => (-ξ ω)⁺) P :=
    hcont.comp_aestronglyMeasurable hξ.aestronglyMeasurable
  have hbound : ∀ t : ℝ≥0, eLpNorm (fun ω => (-ξ ω)⁺) 1 P ≤ eLpNorm (fun ω => Z t ω - ξ ω) 1 P := by
    intro t
    refine eLpNorm_mono_ae hmeas ?_
    filter_upwards [hZ_nonneg t] with ω hω
    have h1 : -ξ ω ≤ Z t ω - ξ ω := by linarith
    have h2 : Z t ω - ξ ω ≤ |Z t ω - ξ ω| := le_abs_self _
    have h3 : 0 ≤ |Z t ω - ξ ω| := abs_nonneg _
    have hle : (-ξ ω)⁺ ≤ |Z t ω - ξ ω| := by
      rw [posPart_def]
      exact sup_le (h1.trans h2) h3
    have hle' : |(-ξ ω)⁺| ≤ |Z t ω - ξ ω| := by
      rw [abs_of_nonneg (posPart_nonneg _)]
      exact hle
    change ‖(-ξ ω)⁺‖ ≤ ‖Z t ω - ξ ω‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hle'
  have hzero : eLpNorm (fun ω => (-ξ ω)⁺) 1 P = 0 := by
    have h := le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbound)
    exact le_antisymm h zero_le
  have hpos : (fun ω => (-ξ ω)⁺) =ᵐ[P] 0 := by
    exact (eLpNorm_eq_zero_iff (p := 1) (by norm_num)).mp hzero
  filter_upwards [hpos] with ω hω
  have hω' : (-ξ ω)⁺ = (0 : ℝ) := by simpa using hω
  have hle : -ξ ω ≤ 0 := posPart_eq_zero.mp hω'
  linarith

end Kallenberg.Internal.BrownianCalculus
