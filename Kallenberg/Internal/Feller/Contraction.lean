/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic

/-! # Feller processes: strong convergence of contractions

Continuous linear maps of norm at most `1` on a normed space: a limit on a dense set is a limit
everywhere, and the arguments may move. -/

@[expose] public section

open Filter
open scoped Topology

namespace Kallenberg.Internal.Feller

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear map of norm at most `1` does not increase the norm. -/
theorem norm_apply_le_of_norm_le_one {L : E →L[ℝ] E} (hL : ‖L‖ ≤ 1) (f : E) : ‖L f‖ ≤ ‖f‖ := by
  simpa using L.le_of_opNorm_le hL f

variable {ι : Type*} {l : Filter ι} {L : ι → E →L[ℝ] E}

/-- Used for [kallenberg2021], Theorems 17.11 and 17.25: contractions which converge pointwise on a
dense set to a contraction converge pointwise everywhere. -/
theorem tendsto_apply_of_dense_of_norm_le_one {M : E →L[ℝ] E} (hL : ∀ i, ‖L i‖ ≤ 1) (hM : ‖M‖ ≤ 1) {D : Set E}
    (hD : Dense D) (h : ∀ f ∈ D, Tendsto (fun i ↦ L i f) l (𝓝 (M f))) (g : E) :
    Tendsto (fun i ↦ L i g) l (𝓝 (M g)) := by
  rw [Metric.tendsto_nhds]
  intro eps heps
  obtain ⟨f, hfball, hfmem⟩ := Metric.dense_iff.mp hD g (eps / 3) (by positivity)
  have hfg : ‖f - g‖ < eps / 3 := by simpa [dist_eq_norm] using hfball
  filter_upwards [Metric.tendsto_nhds.mp (h f hfmem) (eps / 3) (by positivity)] with i hi
  rw [dist_eq_norm] at hi ⊢
  have hdecomp : L i g - M g = (L i f - M f) - L i (f - g) + M (f - g) := by
    rw [map_sub, map_sub]
    abel
  rw [hdecomp]
  have h1 := norm_apply_le_of_norm_le_one (hL i) (f - g)
  have h2 := norm_apply_le_of_norm_le_one hM (f - g)
  have h3 := norm_add_le ((L i f - M f) - L i (f - g)) (M (f - g))
  have h4 := norm_sub_le (L i f - M f) (L i (f - g))
  linarith

/-- Used for [kallenberg2021], Theorem 17.11: if the values at `f` of contractions `L i` converge to
`g`, and `u i` converges to `f`, then `L i (u i)` converges to `g`. -/
theorem tendsto_apply_of_tendsto_of_norm_le_one {u : ι → E} {f g : E}
    (hL : ∀ i, ‖L i‖ ≤ 1) (h : Tendsto (fun i ↦ L i f) l (𝓝 g)) (hu : Tendsto u l (𝓝 f)) :
    Tendsto (fun i ↦ L i (u i)) l (𝓝 g) := by
  have h0 : Tendsto (fun i ↦ L i (u i - f)) l (𝓝 0) :=
    squeeze_zero_norm (fun i ↦ norm_apply_le_of_norm_le_one (hL i) (u i - f))
      (tendsto_iff_norm_sub_tendsto_zero.mp hu)
  simpa using h0.add h

end Kallenberg.Internal.Feller
