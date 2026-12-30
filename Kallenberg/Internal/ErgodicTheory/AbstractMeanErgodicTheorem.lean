/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.InvariantSetConditionalExpectations
public import Kallenberg.Internal.ErgodicTheory.BirkhoffPointwiseConvergence
public import Kallenberg.Internal.ErgodicTheory.FixedPointsOfContractions
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! # Auxiliary results

The abstract mean ergodic theorem on ℝ^d, and the invariant σ-field of X_s = f(T_s ξ).

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftInvariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

namespace Kallenberg.Internal.ErgodicTheory

section Averages

variable {E Ω S : Type*} [MeasurableSpace E] [MeasurableSpace S] {m : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {Q : Measure S} {Φ : E → Ω → S}

/-- If every `Φ s` has law `Q` and `Φ` is jointly measurable, then `Φ` has law `Q` under `ν ⊗ P`,
for every probability measure `ν`. -/
theorem measurePreserving_uncurry_prod (hΦ : Measurable fun q : E × Ω ↦ Φ q.1 q.2) (hΦQ : ∀ s, MeasurePreserving (Φ s) P Q)
    (ν : Measure E) [IsProbabilityMeasure ν] : MeasurePreserving (fun q : E × Ω ↦ Φ q.1 q.2) (ν.prod P) Q := by
  refine ⟨hΦ, ?_⟩
  ext B hB
  rw [Measure.map_apply hΦ hB, Measure.prod_apply (hΦ hB)]
  have h (s : E) : P (Prod.mk s ⁻¹' ((fun q : E × Ω ↦ Φ q.1 q.2) ⁻¹' B)) = Q B :=
    (hΦQ s).measure_preimage hB.nullMeasurableSet
  simp [h]

/-- The averages `ω ↦ ∫ g(Φ_s ω) ν(ds)` are integrable, and the integral makes sense for almost
every `ω`, if `g` is integrable for the common law of the `Φ_s`. -/
theorem integrable_integral_and_ae_integrable (hΦ : Measurable fun q : E × Ω ↦ Φ q.1 q.2) (hΦQ : ∀ s, MeasurePreserving (Φ s) P Q)
    (ν : Measure E) [IsProbabilityMeasure ν] {g : S → ℝ} (hg : Integrable g Q) :
    Integrable (fun ω ↦ ∫ s, g (Φ s ω) ∂ν) P ∧ ∀ᵐ ω ∂P, Integrable (fun s ↦ g (Φ s ω)) ν := by
  have h : Integrable (fun q : E × Ω ↦ g (Φ q.1 q.2)) (ν.prod P) :=
    (measurePreserving_uncurry_prod hΦ hΦQ ν).integrable_comp_of_integrable hg
  exact ⟨h.integral_prod_right, h.prod_left_ae⟩

/-- Averaging over a probability measure is a contraction of `L^p`, `1 ≤ p < ∞`: the norm of
`ω ↦ ∫ g(Φ_s ω) ν(ds)` is at most that of `g`, if every `Φ_s` has law `Q`. -/
theorem eLpNorm_integral_comp_le (hΦ : Measurable fun q : E × Ω ↦ Φ q.1 q.2) (hΦQ : ∀ s, MeasurePreserving (Φ s) P Q)
    (ν : Measure E) [IsProbabilityMeasure ν] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {g : S → ℝ} (hg : MemLp g p Q) :
    eLpNorm (fun ω ↦ ∫ s, g (Φ s ω) ∂ν) p P ≤ eLpNorm g p Q := by
  have hmp := measurePreserving_uncurry_prod hΦ hΦQ ν
  have : IsProbabilityMeasure Q := hmp.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hint := integrable_integral_and_ae_integrable hΦ hΦQ ν (hg.integrable hp)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpt : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hG : AEStronglyMeasurable (fun q : E × Ω ↦ g (Φ q.1 q.2)) (ν.prod P) :=
    hg.aestronglyMeasurable.comp_measurePreserving hmp
  have h1 : eLpNorm g p Q = eLpNorm (fun q : E × Ω ↦ g (Φ q.1 q.2)) p (ν.prod P) :=
    (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hmp).symm
  rw [h1, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' hint.1.1, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' hG]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [lintegral_prod_symm _ (hG.enorm.pow_const _)]
  refine lintegral_mono_ae ?_
  filter_upwards [hint.2] with ω hω
  have h2 : ‖∫ s, g (Φ s ω) ∂ν‖ₑ ≤ eLpNorm (fun s ↦ g (Φ s ω)) p ν := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hω.1]
    exact eLpNorm_le_eLpNorm_of_exponent_le hp
  refine (ENNReal.rpow_le_rpow h2 hpt.le).trans_eq ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' hω.1, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hpt.ne', ENNReal.rpow_one]

end Averages

/-- The integrals of a measurable function with `|h| ≤ C` for two probability measures differ by at
most `2 C` times the distance in total variation. -/
theorem enorm_integral_sub_integral_le_mul_etvDist {X : Type*} [MeasurableSpace X] (α β : Measure X) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] {h : X → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    ‖∫ x, h x ∂α - ∫ x, h x ∂β‖ₑ ≤ ENNReal.ofReal (2 * C) * etvDist α β := by
  have key (α β : Measure X) [IsProbabilityMeasure α] [IsProbabilityMeasure β] (hd : etvDist α β ≠ ∞) :
      ∫ x, h x ∂α - ∫ x, h x ∂β ≤ 2 * C * (etvDist α β).toReal := by
    have hi (γ : Measure X) [IsProbabilityMeasure γ] : Integrable h γ :=
      .of_bound hh.aestronglyMeasurable C (.of_forall hC)
    have hs (γ : Measure X) [IsProbabilityMeasure γ] : ∫ x, (h x + C) ∂γ = ∫ x, h x ∂γ + C := by
      rw [integral_add (hi γ) (integrable_const C)]
      simp
    have h0 (x : X) : 0 ≤ h x + C := by linarith [(abs_le.1 (hC x)).1]
    have hl (γ : Measure X) [IsProbabilityMeasure γ] : ∫⁻ x, ENNReal.ofReal (h x + C) ∂γ = ENNReal.ofReal (∫ x, (h x + C) ∂γ) :=
      (ofReal_integral_eq_lintegral_ofReal ((hi γ).add (integrable_const C)) (.of_forall h0)).symm
    have h1 := Kallenberg.Internal.Measure.setLIntegral_le_add_mul_etvDist (α := α) (β := β)
      (h := fun x ↦ ENNReal.ofReal (h x + C)) (M := ENNReal.ofReal (2 * C))
      (fun x ↦ ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hC x)).2])) Set.univ
    simp only [Measure.restrict_univ, hl] at h1
    have hC0 : 0 ≤ C := by
      obtain ⟨x⟩ := α.nonempty_of_neZero
      exact (abs_nonneg _).trans (hC x)
    have hβ : 0 ≤ ∫ x, (h x + C) ∂β := integral_nonneg h0
    have h2 : ENNReal.ofReal (2 * C) * etvDist α β = ENNReal.ofReal (2 * C * (etvDist α β).toReal) := by
      rw [ENNReal.ofReal_mul (p := 2 * C) (by positivity), ENNReal.ofReal_toReal hd]
    rw [h2, ← ENNReal.ofReal_add hβ (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), hs α, hs β] at h1
    linarith
  have hd : etvDist α β ≠ ∞ := ne_top_of_le_ne_top (by simp) (etvDist_le_add (μ := α) (ν := β))
  have hC0 : 0 ≤ C := by
    obtain ⟨x⟩ := α.nonempty_of_neZero
    exact (abs_nonneg _).trans (hC x)
  have h1 := key α β hd
  have h2 := key β α (by rwa [etvDist_comm])
  rw [etvDist_comm] at h2
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hd, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, h1⟩)

section Defect

variable {E Ω S : Type*} [MeasurableSpace E] {m₁ mS : MeasurableSpace S} {m : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q] {Φ : E → Ω → S} {X : Ω → S}
  {ν : Measure E} [IsProbabilityMeasure ν] {p : ℝ≥0∞} {g h : S → ℝ}

/-- The difference between the average `∫ g(Φ_s) ν(ds)` and `Q[g | m₁](X)`. -/
private noncomputable def meanDefect (Φ : E → Ω → S) (X : Ω → S) (Q : Measure S) (m₁ : MeasurableSpace S) (ν : Measure E) (g : S → ℝ)
    (ω : Ω) : ℝ :=
  ∫ s, g (Φ s ω) ∂ν - (Q[g | m₁]) (X ω)

omit [IsProbabilityMeasure Q] in
private theorem integrable_meanDefect(hΦ : Measurable fun q : E × Ω ↦ Φ q.1 q.2) (hΦQ : ∀ s, MeasurePreserving (Φ s) P Q)
    (hX : MeasurePreserving X P Q) (hg : Integrable g Q) : Integrable (meanDefect Φ X Q m₁ ν g) P :=
  (integrable_integral_and_ae_integrable hΦ hΦQ ν hg).1.sub (hX.integrable_comp_of_integrable integrable_condExp)

omit [IsProbabilityMeasure Q] in
private theorem meanDefect_smul_add(hΦ : Measurable fun q : E × Ω ↦ Φ q.1 q.2) (hΦQ : ∀ s, MeasurePreserving (Φ s) P Q)
    (hX : MeasurePreserving X P Q) (c : ℝ) (hg : Integrable g Q) (hh : Integrable h Q) :
    meanDefect Φ X Q m₁ ν (c • g + h) =ᵐ[P] c • meanDefect Φ X Q m₁ ν g + meanDefect Φ X Q m₁ ν h := by
  have h1 : Q[c • g + h | m₁] =ᵐ[Q] c • Q[g | m₁] + Q[h | m₁] :=
    (condExp_add (hg.smul c) hh m₁).trans ((condExp_smul c g m₁).add .rfl)
  filter_upwards [(integrable_integral_and_ae_integrable hΦ hΦQ ν hg).2, (integrable_integral_and_ae_integrable hΦ hΦQ ν hh).2,
    hX.quasiMeasurePreserving.ae h1] with ω h2 h3 h4
  simp only [meanDefect, h4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add (h2.const_mul c) h3, integral_const_mul]
  ring

omit [IsProbabilityMeasure Q] in
private theorem eLpNorm_meanDefect_le(hΦ : Measurable fun q : E × Ω ↦ Φ q.1 q.2) (hΦQ : ∀ s, MeasurePreserving (Φ s) P Q)
    (hX : MeasurePreserving X P Q) (hp : 1 ≤ p) (hp' : p ≠ ∞) (hg : MemLp g p Q) :
    eLpNorm (meanDefect Φ X Q m₁ ν g) p P ≤ 2 * eLpNorm g p Q := by
  have h1 : meanDefect Φ X Q m₁ ν g = (fun ω ↦ ∫ s, g (Φ s ω) ∂ν) - Q[g | m₁] ∘ X := rfl
  rw [h1, two_mul]
  refine (eLpNorm_sub_le hp).trans (add_le_add (eLpNorm_integral_comp_le hΦ hΦQ ν hp hp' hg) ?_)
  rw [eLpNorm_comp_measurePreserving integrable_condExp.aestronglyMeasurable hX]
  exact eLpNorm_condExp_le_eLpNorm g hp

private theorem eLpNorm_meanDefect_le_add (hΦ : Measurable fun q : E × Ω ↦ Φ q.1 q.2) (hΦQ : ∀ s, MeasurePreserving (Φ s) P Q)
    (hX : MeasurePreserving X P Q) (hp : 1 ≤ p) (hp' : p ≠ ∞) (hg : MemLp g p Q) (hh : MemLp h p Q) :
    eLpNorm (meanDefect Φ X Q m₁ ν g) p P ≤ eLpNorm (meanDefect Φ X Q m₁ ν h) p P + 2 * eLpNorm (g - h) p Q := by
  have h1 := meanDefect_smul_add (m₁ := m₁) (ν := ν) hΦ hΦQ hX 1 ((hg.sub hh).integrable hp) (hh.integrable hp)
  rw [one_smul, one_smul, sub_add_cancel] at h1
  rw [eLpNorm_congr_ae h1, add_comm]
  refine (eLpNorm_add_le hp).trans ?_
  gcongr
  exact eLpNorm_meanDefect_le hΦ hΦQ hX hp hp' (hg.sub hh)

variable {ι : Type*} {l : Filter ι} {μ : ι → Measure E} [∀ n, IsProbabilityMeasure (μ n)]

/-- The convergence is stable under limits in `L^p`. -/
private theorem tendsto_meanDefect_of_approx (hΦ : Measurable fun q : E × Ω ↦ Φ q.1 q.2) (hΦQ : ∀ s, MeasurePreserving (Φ s) P Q)
    (hX : MeasurePreserving X P Q) (hp : 1 ≤ p) (hp' : p ≠ ∞) (hg : MemLp g p Q)
    (H : ∀ ε : ℝ≥0∞, 0 < ε → ∃ h : S → ℝ, MemLp h p Q ∧ eLpNorm (g - h) p Q ≤ ε ∧
      Tendsto (fun n ↦ eLpNorm (meanDefect Φ X Q m₁ (μ n) h) p P) l (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (meanDefect Φ X Q m₁ (μ n) g) p P) l (𝓝 0) := by
  refine Kallenberg.Internal.Measure.tendsto_zero_of_forall_le_add fun δ hδ ↦ ?_
  obtain ⟨h, hh, hle, ht⟩ := H (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨_, ht, .of_forall fun n ↦ (eLpNorm_meanDefect_le_add hΦ hΦQ hX hp hp' hg hh).trans ?_⟩
  gcongr
  calc 2 * eLpNorm (g - h) p Q ≤ 2 * (δ / 2) := by gcongr
    _ = δ := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- For functions bounded by a common constant, convergence in `L^2` implies convergence in `L^p`
for `p < ∞`. -/
private theorem tendsto_eLpNorm_of_two_of_bdd {f : ι → Ω → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) P) {C : ℝ}
    (hC : ∀ n, ∀ᵐ ω ∂P, |f n ω| ≤ C) (hp' : p ≠ ∞) (h2 : Tendsto (fun n ↦ eLpNorm (f n) 2 P) l (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (f n) p P) l (𝓝 0) := by
  rcases le_total p 2 with hp2 | hp2
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_le_eLpNorm_of_exponent_le hp2
  have hp0 : p ≠ 0 := (zero_lt_two.trans_le hp2).ne'
  have hp2' : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp2
  have hK : ENNReal.ofReal C ^ (p.toReal - 2) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  have hle (n : ι) : eLpNorm (f n) p P ≤ (ENNReal.ofReal C ^ (p.toReal - 2) * eLpNorm (f n) 2 P ^ (2 : ℝ)) ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' (hf n),
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hf n), ← ENNReal.rpow_mul]
    simp only [ENNReal.toReal_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [← lintegral_const_mul' _ _ hK]
    refine lintegral_mono_ae ?_
    filter_upwards [hC n] with ω hω
    calc ‖f n ω‖ₑ ^ p.toReal = ‖f n ω‖ₑ ^ (p.toReal - 2) * ‖f n ω‖ₑ ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num), sub_add_cancel]
      _ ≤ ENNReal.ofReal C ^ (p.toReal - 2) * ‖f n ω‖ₑ ^ (2 : ℝ) := by
          gcongr
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hle
  have h3 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp h2
  have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C ^ (p.toReal - 2)) h3 (Or.inr hK)
  have h5 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp h4
  have h6 : 0 < 1 / p.toReal := by positivity
  rw [ENNReal.zero_rpow_of_pos zero_lt_two, mul_zero, ENNReal.zero_rpow_of_pos h6] at h5
  exact h5

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
private theorem ae_abs_meanDefect_le(hX : MeasurePreserving X P Q) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∀ᵐ ω ∂P, |meanDefect Φ X Q m₁ ν g ω| ≤ 2 * C := by
  filter_upwards [hX.quasiMeasurePreserving.ae (ae_bdd_abs_condExp_of_ae_bdd_abs (m := m₁) (μ := Q) (.of_forall hC))] with ω hω
  have h1 : |∫ s, g (Φ s ω) ∂ν| ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := fun s ↦ g (Φ s ω)) (.of_forall fun s ↦ hC _)
  have h2 : |(Q[g | m₁]) (X ω)| ≤ C := hω
  exact (abs_sub _ _).trans (by linarith)

private theorem tendsto_meanDefect_congr (hΦ : Measurable fun q : E × Ω ↦ Φ q.1 q.2) (hΦQ : ∀ s, MeasurePreserving (Φ s) P Q)
    (hX : MeasurePreserving X P Q) (hp : 1 ≤ p) (hp' : p ≠ ∞) (hh : MemLp h p Q) (hgh : g =ᵐ[Q] h)
    (ht : Tendsto (fun n ↦ eLpNorm (meanDefect Φ X Q m₁ (μ n) h) p P) l (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (meanDefect Φ X Q m₁ (μ n) g) p P) l (𝓝 0) := by
  refine tendsto_meanDefect_of_approx hΦ hΦQ hX hp hp' (hh.ae_eq hgh.symm) fun ε _ ↦ ⟨h, hh, ?_, ht⟩
  have h1 : g - h =ᵐ[Q] 0 := by filter_upwards [hgh] with x hx using by simp [hx]
  rw [eLpNorm_congr_ae h1, eLpNorm_zero]
  exact zero_le

omit [IsProbabilityMeasure Q] in
private theorem tendsto_meanDefect_smul_add(hΦ : Measurable fun q : E × Ω ↦ Φ q.1 q.2) (hΦQ : ∀ s, MeasurePreserving (Φ s) P Q)
    (hX : MeasurePreserving X P Q) (hp : 1 ≤ p) (c : ℝ) (hg : Integrable g Q) (hh : Integrable h Q)
    (hgt : Tendsto (fun n ↦ eLpNorm (meanDefect Φ X Q m₁ (μ n) g) p P) l (𝓝 0))
    (hht : Tendsto (fun n ↦ eLpNorm (meanDefect Φ X Q m₁ (μ n) h) p P) l (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (meanDefect Φ X Q m₁ (μ n) (c • g + h)) p P) l (𝓝 0) := by
  have h1 := (ENNReal.Tendsto.const_mul hgt (Or.inr (enorm_ne_top (x := c)))).add hht
  rw [mul_zero, add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun n ↦ ?_
  rw [eLpNorm_congr_ae (meanDefect_smul_add hΦ hΦQ hX c hg hh)]
  refine (eLpNorm_add_le hp).trans ?_
  rw [eLpNorm_const_smul]

end Defect

section MeanErgodic

variable {E Ω S : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] {mS : MeasurableSpace S} {m : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q] {V : E → S → S} {X : Ω → S} {p : ℝ≥0∞} {g : S → ℝ}

open MeasurableSpace (measurableJointAEInvariants)

omit [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [IsProbabilityMeasure Q] in
private theorem measurableJointAEInvariants_le : measurableJointAEInvariants V Q ≤ mS := inf_le_left

omit [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] in
/-- If the maps `V t` preserve `Q`, then `g` and `g ∘ V t` have the same conditional expectation
given the almost invariant sets. -/
theorem condExp_comp_measurableJointAEInvariants (hV : ∀ s, MeasurePreserving (V s) Q Q) (t : E) (hg : Integrable g Q) :
    Q[g ∘ V t | measurableJointAEInvariants V Q] =ᵐ[Q] Q[g | measurableJointAEInvariants V Q] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurableJointAEInvariants_le ((hV t).integrable_comp_of_integrable hg)
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_) stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [setIntegral_condExp measurableJointAEInvariants_le hg hA]
  have hA' : V t ⁻¹' A =ᵐ[Q] A := hA.2.2 t
  calc ∫ x in A, g x ∂Q = ∫ x in A, g x ∂(Q.map (V t)) := by rw [(hV t).map_eq]
    _ = ∫ x in V t ⁻¹' A, g (V t x) ∂Q :=
      setIntegral_map hA.1 ((hV t).map_eq.symm ▸ hg.aestronglyMeasurable) (hV t).measurable.aemeasurable
    _ = ∫ x in A, (g ∘ V t) x ∂Q := setIntegral_congr_set hA'

omit [AddCommGroup E] [MeasurableAdd₂ E] in
/-- The defect vanishes for almost invariant functions. -/
private theorem meanDefect_ae_eq_zero (hVX : Measurable fun q : E × Ω ↦ V q.1 (X q.2)) (hX : MeasurePreserving X P Q)
    (ν : Measure E) [IsProbabilityMeasure ν] (hg : Measurable g) (hgi : Integrable g Q) (hfix : ∀ s, g ∘ V s =ᵐ[Q] g) :
    meanDefect (fun s ω ↦ V s (X ω)) X Q (measurableJointAEInvariants V Q) ν g =ᵐ[P] 0 := by
  have h1 : Q[g | measurableJointAEInvariants V Q] = g :=
    condExp_of_stronglyMeasurable measurableJointAEInvariants_le (measurable_measurableJointAEInvariants hg hfix).stronglyMeasurable hgi
  have hm : MeasurableSet {q : E × Ω | g (V q.1 (X q.2)) = g (X q.2)} :=
    measurableSet_eq_fun (hg.comp hVX) (hg.comp (hX.measurable.comp measurable_snd))
  have h2 : ∀ᵐ ω ∂P, ∀ᵐ s ∂ν, g (V s (X ω)) = g (X ω) :=
    (Measure.ae_ae_comm (p := fun s ω ↦ g (V s (X ω)) = g (X ω)) hm).1
      (.of_forall fun s ↦ hX.quasiMeasurePreserving.ae (hfix s))
  filter_upwards [h2] with ω hω
  simp [meanDefect, h1, integral_congr_ae hω]

variable {ι : Type*} {l : Filter ι} {μ : ι → Measure E} [∀ n, IsProbabilityMeasure (μ n)]

/-- The convergence for `g - g ∘ V t`, first for bounded functions. -/
private theorem tendsto_meanDefect_sub_comp_of_bdd (hadd : ∀ s t, V (s + t) = V s ∘ V t)
    (hVX : Measurable fun q : E × Ω ↦ V q.1 (X q.2)) (hV : ∀ s, MeasurePreserving (V s) Q Q) (hX : MeasurePreserving X P Q)
    (hμ : Measure.IsAsymptoticallyInvariant μ l) (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) (t : E) :
    Tendsto (fun n ↦ eLpNorm (meanDefect (fun s ω ↦ V s (X ω)) X Q (measurableJointAEInvariants V Q) (μ n) (g - g ∘ V t)) p P) l
      (𝓝 0) := by
  have hgi : Integrable g Q := .of_bound hg.aestronglyMeasurable C (.of_forall hC)
  have hgi' : Integrable (g ∘ V t) Q := (hV t).integrable_comp_of_integrable hgi
  have h0 : Q[g - g ∘ V t | measurableJointAEInvariants V Q] =ᵐ[Q] 0 := by
    filter_upwards [condExp_sub hgi hgi' (measurableJointAEInvariants V Q), condExp_comp_measurableJointAEInvariants hV t hgi] with x h1 h2
    simp [h1, h2]
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * C)) (hμ.2 t) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) fun n ↦ ?_
  refine (eLpNorm_le_of_ae_enorm_bound (integrable_meanDefect hVX (fun s ↦ (hV s).comp hX) hX (hgi.sub hgi')).aestronglyMeasurable
    (C := ENNReal.ofReal (2 * C) * etvDist (μ n) (μ n ∗ Measure.dirac t)) ?_).trans_eq (by simp)
  filter_upwards [hX.quasiMeasurePreserving.ae h0] with ω hω
  have hs : Measurable fun s ↦ g (V s (X ω)) := hg.comp (hVX.comp (measurable_id.prodMk measurable_const))
  have hs' : Measurable fun s ↦ g (V (s + t) (X ω)) := hs.comp (measurable_add_const t)
  have h1 : meanDefect (fun s ω ↦ V s (X ω)) X Q (measurableJointAEInvariants V Q) (μ n) (g - g ∘ V t) ω =
      ∫ s, g (V s (X ω)) ∂μ n - ∫ s, g (V s (X ω)) ∂(μ n ∗ Measure.dirac t) := by
    rw [Measure.conv_dirac, integral_map (measurable_add_const t).aemeasurable hs.aestronglyMeasurable,
      ← integral_sub (.of_bound hs.aestronglyMeasurable C (.of_forall fun _ ↦ hC _))
        (.of_bound hs'.aestronglyMeasurable C (.of_forall fun _ ↦ hC _)), meanDefect, hω, Pi.zero_apply, sub_zero]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    have h2 : V t (V s (X ω)) = V (s + t) (X ω) := by rw [add_comm, hadd, Function.comp_apply]
    simp [h2]
  exact (congrArg (‖·‖ₑ) h1).trans_le (enorm_integral_sub_integral_le_mul_etvDist _ _ hs fun _ ↦ hC _)

private theorem tendsto_meanDefect_sub_comp (hadd : ∀ s t, V (s + t) = V s ∘ V t)
    (hVX : Measurable fun q : E × Ω ↦ V q.1 (X q.2)) (hV : ∀ s, MeasurePreserving (V s) Q Q) (hX : MeasurePreserving X P Q)
    (hμ : Measure.IsAsymptoticallyInvariant μ l) (hp : 1 ≤ p) (hp' : p ≠ ∞) (hg : MemLp g p Q) (t : E) :
    Tendsto (fun n ↦ eLpNorm (meanDefect (fun s ω ↦ V s (X ω)) X Q (measurableJointAEInvariants V Q) (μ n) (g - g ∘ V t)) p P) l
      (𝓝 0) := by
  refine tendsto_meanDefect_of_approx hVX (fun s ↦ (hV s).comp hX) hX hp hp' (hg.sub (hg.comp_measurePreserving (hV t))) fun ε hε ↦ ?_
  obtain ⟨φ, hφ, hφp⟩ := hg.exists_simpleFunc_eLpNorm_sub_lt hp' (ENNReal.half_pos hε.ne').ne'
  obtain ⟨C, hC⟩ := φ.exists_forall_norm_le
  refine ⟨⇑φ - ⇑φ ∘ V t, hφp.sub (hφp.comp_measurePreserving (hV t)), ?_,
    tendsto_meanDefect_sub_comp_of_bdd hadd hVX hV hX hμ φ.measurable hC t⟩
  have h1 : (g - g ∘ V t) - (⇑φ - ⇑φ ∘ V t) = (g - ⇑φ) - (g - ⇑φ) ∘ V t := by
    ext x
    simp only [Pi.sub_apply, Function.comp_apply]
    ring
  rw [h1]
  refine (eLpNorm_sub_le hp).trans ?_
  rw [eLpNorm_comp_measurePreserving (hg.sub hφp).aestronglyMeasurable (hV t)]
  exact (add_le_add hφ.le hφ.le).trans_eq (ENNReal.add_halves ε)

/-- The mean ergodic theorem in `L^2`: the set where the convergence holds is a closed subspace that
contains the almost invariant functions and the differences `g - g ∘ V t`. -/
private theorem tendsto_meanDefect_two (hadd : ∀ s t, V (s + t) = V s ∘ V t)
    (hVX : Measurable fun q : E × Ω ↦ V q.1 (X q.2)) (hV : ∀ s, MeasurePreserving (V s) Q Q) (hX : MeasurePreserving X P Q)
    (hμ : Measure.IsAsymptoticallyInvariant μ l) (hg : MemLp g 2 Q) :
    Tendsto (fun n ↦ eLpNorm (meanDefect (fun s ω ↦ V s (X ω)) X Q (measurableJointAEInvariants V Q) (μ n) g) 2 P) l (𝓝 0) := by
  have hΦQ (s : E) : MeasurePreserving (fun ω ↦ V s (X ω)) P Q := (hV s).comp hX
  have h12 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  have h2t : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hi (u : Lp ℝ 2 Q) : Integrable u Q := (Lp.memLp u).integrable h12
  let c (u : S → ℝ) : Prop :=
    Tendsto (fun n ↦ eLpNorm (meanDefect (fun s ω ↦ V s (X ω)) X Q (measurableJointAEInvariants V Q) (μ n) u) 2 P) l (𝓝 0)
  have hc0 : c 0 := by
    have h (n : ι) : meanDefect (fun s ω ↦ V s (X ω)) X Q (measurableJointAEInvariants V Q) (μ n) (0 : S → ℝ) = 0 := by
      ext ω
      simp [meanDefect, condExp_zero]
    simp only [c, h, eLpNorm_zero]
    exact tendsto_const_nhds
  let M : Submodule ℝ (Lp ℝ 2 Q) :=
    { carrier := {u | c u}
      zero_mem' := tendsto_meanDefect_congr hVX hΦQ hX h12 h2t MemLp.zero (Lp.coeFn_zero ℝ 2 Q) hc0
      add_mem' := fun {u v} hu hv ↦ by
        refine tendsto_meanDefect_congr hVX hΦQ hX h12 h2t (((Lp.memLp u).const_smul (1 : ℝ)).add (Lp.memLp v)) ?_
          (tendsto_meanDefect_smul_add hVX hΦQ hX h12 1 (hi u) (hi v) hu hv)
        rw [one_smul]
        exact Lp.coeFn_add u v
      smul_mem' := fun a u hu ↦ by
        refine tendsto_meanDefect_congr hVX hΦQ hX h12 h2t (((Lp.memLp u).const_smul a).add MemLp.zero) ?_
          (tendsto_meanDefect_smul_add hVX hΦQ hX h12 a (hi u) (integrable_zero S ℝ Q) hu hc0)
        filter_upwards [Lp.coeFn_smul a u] with x hx
        simp [hx] }
  have hMc : IsClosed (M : Set (Lp ℝ 2 Q)) := by
    refine isClosed_of_closure_subset fun u hu ↦ ?_
    refine tendsto_meanDefect_of_approx hVX hΦQ hX h12 h2t (Lp.memLp u) fun ε hε ↦ ?_
    obtain ⟨v, hv, huv⟩ := EMetric.mem_closure_iff.1 hu ε hε
    exact ⟨v, Lp.memLp v, (Lp.edist_def u v ▸ huv).le, hv⟩
  let 𝓣 : Set (Lp ℝ 2 Q →L[ℝ] Lp ℝ 2 Q) := Set.range fun t ↦ (Lp.compMeasurePreservingₗᵢ ℝ (V t) (hV t)).toContinuousLinearMap
  have h𝓣 : ∀ T ∈ 𝓣, ‖T‖ ≤ 1 := by
    rintro _ ⟨t, rfl⟩
    exact LinearIsometry.norm_toContinuousLinearMap_le _
  have hNM : (⨅ T ∈ 𝓣, T.eqLocus (1 : Lp ℝ 2 Q →L[ℝ] Lp ℝ 2 Q)) ≤ M := by
    intro u hu
    have hfix (t : E) : u ∘ V t =ᵐ[Q] u := by
      have h1 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hu
        (Lp.compMeasurePreservingₗᵢ ℝ (V t) (hV t)).toContinuousLinearMap) ⟨t, rfl⟩
      have h2 : Lp.compMeasurePreserving (V t) (hV t) u = u := h1
      have h3 := Lp.coeFn_compMeasurePreserving u (hV t)
      rw [h2] at h3
      exact h3.symm
    change c u
    simp only [c, eLpNorm_congr_ae (meanDefect_ae_eq_zero hVX hX _ (Lp.stronglyMeasurable u).measurable (hi u) hfix), eLpNorm_zero]
    exact tendsto_const_nhds
  have hNM' : (⨅ T ∈ 𝓣, T.eqLocus (1 : Lp ℝ 2 Q →L[ℝ] Lp ℝ 2 Q))ᗮ ≤ M := by
    refine (orthogonal_iInf_eqLocus_le_topologicalClosure_span h𝓣).trans (Submodule.topologicalClosure_minimal _ ?_ hMc)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, _, ⟨t, rfl⟩, rfl⟩
    refine tendsto_meanDefect_congr hVX hΦQ hX h12 h2t ((Lp.memLp u).sub ((Lp.memLp u).comp_measurePreserving (hV t))) ?_
      (tendsto_meanDefect_sub_comp hadd hVX hV hX hμ h12 h2t (Lp.memLp u) t)
    exact (Lp.coeFn_sub _ _).trans (EventuallyEq.rfl.sub (Lp.coeFn_compMeasurePreserving u (hV t)))
  have : CompleteSpace M := hMc.completeSpace_coe
  have hM : M = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff, ← Submodule.inf_orthogonal_eq_bot M]
    exact le_inf ((Submodule.orthogonal_le hNM).trans hNM') le_rfl
  have hgM : hg.toLp g ∈ M := hM ▸ Submodule.mem_top
  exact tendsto_meanDefect_congr hVX hΦQ hX h12 h2t (Lp.memLp _) hg.coeFn_toLp.symm hgM

omit [IsProbabilityMeasure Q] in
/-- Used for [kallenberg2021], Corollary 25.18: an abstract mean ergodic theorem. Let `V s`, for `s`
in an abelian group such as `ℝ^d`, be maps of `S` with `V (s + t) = V s ∘ V t` that preserve the law
`Q` of `X`, and such that `(s, ω) ↦ V s (X ω)` is measurable. Let the probability measures `μ n` be
asymptotically invariant, and `f` in `L^p(Q)` with `1 ≤ p < ∞`. Then
`∫ f(V_s X) μ_n(ds) → Q[f | 𝓘](X)` in `L^p`, where `𝓘` consists of the measurable sets that are
invariant up to null sets. The map `(s, x) ↦ V s x` itself need not be measurable. -/
theorem tendsto_eLpNorm_integral_sub_condExp_measurableJointAEInvariants (hadd : ∀ s t, V (s + t) = V s ∘ V t)
    (hVX : Measurable fun q : E × Ω ↦ V q.1 (X q.2)) (hV : ∀ s, MeasurePreserving (V s) Q Q) (hX : MeasurePreserving X P Q)
    (hμ : Measure.IsAsymptoticallyInvariant μ l) (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : S → ℝ} (hf : MemLp f p Q) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∫ s, f (V s (X ω)) ∂μ n - (Q[f | measurableJointAEInvariants V Q]) (X ω)) p P) l (𝓝 0) := by
  have : IsProbabilityMeasure Q := hX.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hX.measurable.aemeasurable).2 inferInstance
  have hΦQ (s : E) : MeasurePreserving (fun ω ↦ V s (X ω)) P Q := (hV s).comp hX
  refine tendsto_meanDefect_of_approx (Φ := fun s ω ↦ V s (X ω)) hVX hΦQ hX hp hp' hf fun ε hε ↦ ?_
  obtain ⟨φ, hφ, hφp⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt hp' hε.ne'
  obtain ⟨C, hC⟩ := φ.exists_forall_norm_le
  have hφ2 : MemLp φ 2 Q := .of_bound φ.measurable.aestronglyMeasurable C (.of_forall hC)
  exact ⟨φ, hφp, hφ.le, tendsto_eLpNorm_of_two_of_bdd
    (fun n ↦ (integrable_meanDefect hVX hΦQ hX (hφ2.integrable one_le_two)).aestronglyMeasurable)
    (fun n ↦ ae_abs_meanDefect_le hX hC) hp' (tendsto_meanDefect_two hadd hVX hV hX hμ hφ2)⟩

end MeanErgodic

section Flow

variable {Ω S : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], Corollary 25.18, for a measurable flow `T` on `ℝ^d` that preserves the law `Q`
of `X`: if the probability measures `μ n` are asymptotically invariant and `f` is in `L^p(Q)`,
`1 ≤ p < ∞`, then `∫ f(T_s X) μ_n(ds) → Q[f | 𝓘](X)` in `L^p`, where `𝓘` is the exactly invariant
σ-field of the flow. -/
theorem tendsto_eLpNorm_integral_sub_condExp_jointInvariants {Q : Measure S} {T : EuclideanSpace ℝ (Fin d) → S → S}
    (hT : IsMeasurableFlow T) (hTQ : ∀ s, MeasurePreserving (T s) Q Q) {X : Ω → S} (hX : MeasurePreserving X P Q) {ι : Type*} {l : Filter ι}
    {μ : ι → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μ n)] (hμ : Measure.IsAsymptoticallyInvariant μ l)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : S → ℝ} (hf : MemLp f p Q) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∫ s, f (T s (X ω)) ∂μ n - (Q[f | MeasurableSpace.jointInvariants T]) (X ω)) p P) l (𝓝 0) := by
  have : IsProbabilityMeasure Q := hX.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hX.measurable.aemeasurable).2 inferInstance
  have hTX : Measurable fun q : EuclideanSpace ℝ (Fin d) × Ω ↦ T q.1 (X q.2) :=
    hT.measurable_uncurry.comp ((hX.measurable.comp measurable_snd).prodMk measurable_fst)
  refine (tendsto_eLpNorm_integral_sub_condExp_measurableJointAEInvariants hT.add hTX hTQ hX hμ hp hp' hf).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [hX.quasiMeasurePreserving.ae (condExp_measurableJointAEInvariants_eq_condExp_jointInvariants hT (μ := Q) f)] with ω hω
  rw [hω]

/-- A special case of [kallenberg2021], Theorem 3.19 (i): the uniform laws of the balls of `ℝ^d` of
center `0` and radius `n + 1`, given as the images of the uniform law of the unit ball by
`x ↦ (n + 1) • x`, are asymptotically invariant probability measures. -/
theorem isAsymptoticallyInvariant_map_smul_cond_ball (d : ℕ) :
    (∀ n : ℕ, IsProbabilityMeasure
      ((ProbabilityTheory.cond volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).map (((n : ℝ) + 1) • ·))) ∧
    Measure.IsAsymptoticallyInvariant
      (fun n : ℕ ↦ (ProbabilityTheory.cond volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).map (((n : ℝ) + 1) • ·)) atTop := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
    cond_isProbabilityMeasure_of_finite (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨⟨C, hC, hle⟩, hlim⟩ := (Measure.isStrictlyLocallyInvariant_iff_absolutelyContinuous
    (ProbabilityTheory.cond volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))).2 cond_absolutelyContinuous
  exact ⟨fun n ↦ (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).2 this, ⟨C, hC, fun n ↦ hle _⟩,
    fun x ↦ (hlim x).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)⟩

/-- Asymptotically invariant sequences of probability measures exist on `ℝ^d`. -/
theorem exists_isProbabilityMeasure_isAsymptoticallyInvariant (d : ℕ) :
    ∃ μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)), (∀ n, IsProbabilityMeasure (μ n)) ∧ Measure.IsAsymptoticallyInvariant μ atTop :=
  ⟨_, isAsymptoticallyInvariant_map_smul_cond_ball d⟩

omit [IsProbabilityMeasure P] in
/-- Limits in `L^1` are unique. -/
private theorem ae_eq_of_tendsto_eLpNorm_one {F : ℕ → Ω → ℝ} {a b : Ω → ℝ}
    (ha : Tendsto (fun n ↦ eLpNorm (fun ω ↦ F n ω - a ω) 1 P) atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ eLpNorm (fun ω ↦ F n ω - b ω) 1 P) atTop (𝓝 0)) : a =ᵐ[P] b := by
  have h1 := hb.add ha
  rw [add_zero] at h1
  have h2 : eLpNorm (a - b) 1 P ≤ 0 := by
    refine ge_of_tendsto' h1 fun n ↦ ?_
    have h3 : a - b = (fun ω ↦ F n ω - b ω) - fun ω ↦ F n ω - a ω := by
      ext ω
      simp
    rw [h3]
    exact eLpNorm_sub_le le_rfl
  filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).1 (nonpos_iff_eq_zero.1 h2)] with ω hω
  exact sub_eq_zero.1 hω

end Flow

/-- Check of `processInvariants`: for a process `X_s = f(T_s ξ)`, where the flow `T` preserves the
law of `ξ`, the invariant σ-field of `X` and that of `ξ` give the same conditional expectation of
`X_0`. Both are the limit in `L^1` of the averages of `X`, by the mean ergodic theorem, applied to
the shifts of the paths and to the flow. -/
theorem condExp_processInvariants_flow {S : Type*} [MeasurableSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → S} (hξ : Measurable ξ) {T : EuclideanSpace ℝ (Fin d) → S → S}
    (hT : IsMeasurableFlow T) (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ)) {f : S → ℝ} (hf : Measurable f)
    (hfi : Integrable f (P.map ξ)) :
    P[fun ω ↦ f (T 0 (ξ ω)) | processInvariants (fun s ω ↦ f (T s (ξ ω))) P] =ᵐ[P]
      P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] := by
  have hξQ : MeasurePreserving ξ P (P.map ξ) := hξ.measurePreserving P
  have hQ : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  let path : S → EuclideanSpace ℝ (Fin d) → ℝ := fun x s ↦ f (T s x)
  have hpath : Measurable path := measurable_pi_iff.2 fun s ↦ hf.comp (hTξ s).measurable
  let Y : Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun ω s ↦ f (T s (ξ ω))
  have hY : MeasurePreserving Y P (P.map Y) := (hpath.comp hξ).measurePreserving P
  have hR : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY.measurable.aemeasurable).2 inferInstance
  have hpathQ : MeasurePreserving path (P.map ξ) (P.map Y) := ⟨hpath, Measure.map_map hpath hξ⟩
  have hsh (t : EuclideanSpace ℝ (Fin d)) : MeasurePreserving (shiftPath (S := ℝ) t) (P.map Y) (P.map Y) := by
    have hm : Measurable (shiftPath (S := ℝ) t) := measurable_pi_iff.2 fun s ↦ measurable_pi_apply (s + t)
    have hcomm : shiftPath (S := ℝ) t ∘ path = path ∘ T t := by
      ext x s
      simp only [path, shiftPath, Function.comp_apply, hT.add s t]
    refine ⟨hm, ?_⟩
    calc (P.map Y).map (shiftPath t) = ((P.map ξ).map path).map (shiftPath t) := by rw [hpathQ.map_eq]
      _ = ((P.map ξ).map (T t)).map path := by
        rw [Measure.map_map hm hpath, hcomm, Measure.map_map hpath (hTξ t).measurable]
      _ = P.map Y := by rw [(hTξ t).map_eq, hpathQ.map_eq]
  have hadd (s t : EuclideanSpace ℝ (Fin d)) : shiftPath (S := ℝ) (s + t) = shiftPath s ∘ shiftPath t := by
    ext x r
    simp only [shiftPath, Function.comp_apply, add_assoc]
  have hjoint : Measurable fun q : EuclideanSpace ℝ (Fin d) × Ω ↦ shiftPath (S := ℝ) q.1 (Y q.2) :=
    measurable_pi_iff.2 fun r ↦ hf.comp
      (hT.measurable_uncurry.comp ((hξ.comp measurable_snd).prodMk (measurable_const.add measurable_fst)))
  have hev : Integrable (fun y : EuclideanSpace ℝ (Fin d) → ℝ ↦ y 0) (P.map Y) :=
    (hpathQ.integrable_comp (measurable_pi_apply 0).aestronglyMeasurable).1 ((hTξ 0).integrable_comp_of_integrable hfi)
  obtain ⟨μ, hμ1, hμ⟩ := exists_isProbabilityMeasure_isAsymptoticallyInvariant d
  have h1 := tendsto_eLpNorm_integral_sub_condExp_measurableJointAEInvariants hadd hjoint hsh hY hμ le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 hev)
  have h2 := tendsto_eLpNorm_integral_sub_condExp_jointInvariants hT hTξ hξQ hμ le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 hfi)
  simp only [shiftPath, zero_add] at h1
  have h3 := ae_eq_of_tendsto_eLpNorm_one h1 h2
  exact (condExp_comp_measurePreserving inf_le_left hY hev).trans
    (h3.trans (condExp_comp_measurePreserving inf_le_left hξQ hfi).symm)

end Kallenberg.Internal.ErgodicTheory
