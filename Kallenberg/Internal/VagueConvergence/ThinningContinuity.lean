/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
public import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
public import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
public import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.PointProcesses.LaplaceTransforms
public import Kallenberg.Internal.PointProcesses.MixedPoissonBase

/-! # Auxiliary results: continuity of thinning, with a given limit

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.CoxContinuity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.VagueConvergence

/-! ### The change of variable of a thinning -/

section ThinningTestFunction

variable {S : Type*}

/-- Used for [kallenberg2021], Theorem 23.21: the change of variable `k = -log(1 - p (1 - e^{-f}))`
for a `p`-thinning, with values in `ℝ≥0`. -/
noncomputable def thinningTestFunction (p : I) (f : S → ℝ≥0) (s : S) : ℝ≥0 :=
  Real.toNNReal (-Real.log (1 - (p : ℝ) * (1 - Real.exp (-(f s : ℝ)))))

private lemma thinningTestFunction_arg_pos (p : I) (f : S → ℝ≥0) (s : S) :
    0 < 1 - (p : ℝ) * (1 - Real.exp (-(f s : ℝ))) := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hexp_le : Real.exp (-(f s : ℝ)) ≤ 1 := by simp
  have hexp_pos : 0 < Real.exp (-(f s : ℝ)) := Real.exp_pos _
  have hrew : 1 - (p : ℝ) * (1 - Real.exp (-(f s : ℝ))) =
      (1 - (p : ℝ)) + (p : ℝ) * Real.exp (-(f s : ℝ)) := by ring
  rw [hrew]
  calc 0 < Real.exp (-(f s : ℝ)) := hexp_pos
    _ = (1 - (p : ℝ)) * Real.exp (-(f s : ℝ)) + (p : ℝ) * Real.exp (-(f s : ℝ)) := by ring
    _ ≤ (1 - (p : ℝ)) + (p : ℝ) * Real.exp (-(f s : ℝ)) := by
        have hmul : (1 - (p : ℝ)) * Real.exp (-(f s : ℝ)) ≤ 1 - (p : ℝ) :=
          mul_le_of_le_one_right (a := 1 - (p : ℝ)) (by linarith) hexp_le
        linarith

private lemma thinningTestFunction_arg_le_one (p : I) (f : S → ℝ≥0) (s : S) :
    1 - (p : ℝ) * (1 - Real.exp (-(f s : ℝ))) ≤ 1 := by
  have hexp_le : Real.exp (-(f s : ℝ)) ≤ 1 := by simp
  have hnonneg : 0 ≤ (p : ℝ) * (1 - Real.exp (-(f s : ℝ))) :=
    mul_nonneg p.2.1 (by linarith)
  linarith

private lemma thinningTestFunction_coe (p : I) (f : S → ℝ≥0) (s : S) :
    (thinningTestFunction p f s : ℝ) =
      -Real.log (1 - (p : ℝ) * (1 - Real.exp (-(f s : ℝ)))) := by
  have hpos := thinningTestFunction_arg_pos p f s
  have hle := thinningTestFunction_arg_le_one p f s
  have hnonneg : 0 ≤ -Real.log (1 - (p : ℝ) * (1 - Real.exp (-(f s : ℝ)))) := by
    have hlog := Real.log_nonpos (le_of_lt hpos) hle
    linarith
  exact Real.coe_toNNReal _ hnonneg

/-- The change of variable `k = -log(1 - p (1 - e^{-f}))` is at most `f`. -/
theorem thinningTestFunction_le (p : I) (f : S → ℝ≥0) (s : S) :
    thinningTestFunction p f s ≤ f s := by
  have hpos := thinningTestFunction_arg_pos p f s
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hexp_le : Real.exp (-(f s : ℝ)) ≤ 1 := by simp
  have harg_ge : Real.exp (-(f s : ℝ)) ≤ 1 - (p : ℝ) * (1 - Real.exp (-(f s : ℝ))) := by
    have hrew : 1 - (p : ℝ) * (1 - Real.exp (-(f s : ℝ))) =
        (1 - (p : ℝ)) + (p : ℝ) * Real.exp (-(f s : ℝ)) := by ring
    rw [hrew]
    calc Real.exp (-(f s : ℝ))
        = (1 - (p : ℝ)) * Real.exp (-(f s : ℝ)) + (p : ℝ) * Real.exp (-(f s : ℝ)) := by ring
      _ ≤ (1 - (p : ℝ)) + (p : ℝ) * Real.exp (-(f s : ℝ)) := by
          have hmul : (1 - (p : ℝ)) * Real.exp (-(f s : ℝ)) ≤ 1 - (p : ℝ) :=
            mul_le_of_le_one_right (a := 1 - (p : ℝ)) (by linarith) hexp_le
          linarith
  have hlog := Real.log_le_log (Real.exp_pos (-(f s : ℝ))) harg_ge
  rw [Real.log_exp] at hlog
  rw [← Real.toNNReal_coe (r := f s), thinningTestFunction,
    Real.toNNReal_le_toNNReal_iff (NNReal.coe_nonneg (f s))]
  linarith

/-- The change of variable `k = -log(1 - p (1 - e^{-f}))` vanishes where `f`
vanishes. -/
theorem thinningTestFunction_eq_zero_of_eq_zero (p : I) {f : S → ℝ≥0} {s : S} (h : f s = 0) :
    thinningTestFunction p f s = 0 := by
  simp [thinningTestFunction, h]

/-- The real logarithm in `k = -log(1 - p (1 - e^{-f}))` agrees with
`ENNReal.negLog`. -/
theorem thinningTestFunction_eq_negLog (p : I) (f : S → ℝ≥0) (s : S) :
    (thinningTestFunction p f s : ℝ≥0∞) =
      ENNReal.negLog (1 - (p : ℝ) * (1 - ENNReal.expNeg (f s : ℝ≥0∞))) := by
  have hpos := thinningTestFunction_arg_pos p f s
  rw [ENNReal.expNeg_coe, ← ENNReal.ofReal_coe_nnreal (p := thinningTestFunction p f s),
    thinningTestFunction_coe]
  simp [ENNReal.negLog, not_le.mpr hpos]

/-- The change of variable `k = -log(1 - p (1 - e^{-f}))` of a test function is a
test function. -/
theorem isVagueTestFunction_thinningTestFunction [TopologicalSpace S] [Bornology S] (p : I) {f : S → ℝ≥0}
    (hf : IsVagueTestFunction f) :
    IsVagueTestFunction (thinningTestFunction p f) where
  continuous := by
    have hexp : Continuous fun s : S ↦ Real.exp (-(f s : ℝ)) :=
      Real.continuous_exp.comp (continuous_neg.comp (NNReal.continuous_coe.comp hf.continuous))
    have harg_cont : Continuous fun s : S ↦
        1 - (p : ℝ) * (1 - Real.exp (-(f s : ℝ))) :=
      (continuous_const : Continuous fun _ : S ↦ (1 : ℝ)).sub
        ((continuous_const : Continuous fun _ : S ↦ (p : ℝ)).mul
          ((continuous_const : Continuous fun _ : S ↦ (1 : ℝ)).sub hexp))
    have hlog : Continuous fun s : S ↦
        Real.log (1 - (p : ℝ) * (1 - Real.exp (-(f s : ℝ)))) :=
      harg_cont.log fun s ↦ ne_of_gt (thinningTestFunction_arg_pos p f s)
    exact continuous_real_toNNReal.comp hlog.neg
  exists_le := by
    obtain ⟨C, hC⟩ := hf.exists_le
    exact ⟨C, fun s ↦ (thinningTestFunction_le p f s).trans (hC s)⟩
  isBounded_support := by
    refine hf.isBounded_support.subset ?_
    intro s hs hfzero
    exact hs (thinningTestFunction_eq_zero_of_eq_zero p hfzero)

end ThinningTestFunction

/-! ### The inverse change of variable of a thinning -/

section ThinningInverseTestFunction

variable {S : Type*}

/-- Used for [kallenberg2021], Theorem 23.21: the inverse `f = -log(1 - (1 - e^{-g}) / p)` of the
change of variable of a `p`-thinning, with values in `ℝ≥0`. -/
noncomputable def thinningInverseTestFunction (p : I) (g : S → ℝ≥0) (s : S) : ℝ≥0 :=
  Real.toNNReal (-Real.log (1 - (1 - Real.exp (-(g s : ℝ))) / (p : ℝ)))

private lemma thinningInverseTestFunction_arg_pos {p : I} (hp : 0 < p) {g : S → ℝ≥0}
    (hg_le : ∀ s, (g s : ℝ) ≤ (p : ℝ) / 2) (s : S) :
    0 < 1 - (1 - Real.exp (-(g s : ℝ))) / (p : ℝ) := by
  have hq0 : 0 < (p : ℝ) := hp
  have h1e_le : 1 - Real.exp (-(g s : ℝ)) ≤ (p : ℝ) / 2 := by
    have h := Real.add_one_le_exp (-(g s : ℝ))
    linarith [hg_le s]
  have hu_le : (1 - Real.exp (-(g s : ℝ))) / (p : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hq0]
    linarith
  linarith

private lemma thinningInverseTestFunction_arg_le_one {p : I} (hp : 0 < p) {g : S → ℝ≥0} (s : S) :
    1 - (1 - Real.exp (-(g s : ℝ))) / (p : ℝ) ≤ 1 := by
  have hq0 : 0 < (p : ℝ) := hp
  have hexp_le : Real.exp (-(g s : ℝ)) ≤ 1 := by simp
  have hnonneg : 0 ≤ (1 - Real.exp (-(g s : ℝ))) / (p : ℝ) :=
    div_nonneg (by linarith) hq0.le
  linarith

private lemma thinningInverseTestFunction_coe {p : I} (hp : 0 < p) {g : S → ℝ≥0}
    (hg_le : ∀ s, (g s : ℝ) ≤ (p : ℝ) / 2) (s : S) :
    (thinningInverseTestFunction p g s : ℝ) =
      -Real.log (1 - (1 - Real.exp (-(g s : ℝ))) / (p : ℝ)) := by
  have hpos := thinningInverseTestFunction_arg_pos hp hg_le s
  have hle := thinningInverseTestFunction_arg_le_one hp (g := g) s
  have hnonneg : 0 ≤ -Real.log (1 - (1 - Real.exp (-(g s : ℝ))) / (p : ℝ)) := by
    have hlog := Real.log_nonpos (le_of_lt hpos) hle
    linarith
  exact Real.coe_toNNReal _ hnonneg

private lemma thinningInverseTestFunction_eq_zero_of_eq_zero (p : I) {g : S → ℝ≥0} {s : S}
    (h : g s = 0) : thinningInverseTestFunction p g s = 0 := by
  simp [thinningInverseTestFunction, h]

private lemma thinningInverseTestFunction_le_real {p : I} (hp : 0 < p) {g : S → ℝ≥0}
    (hg_le : ∀ s, (g s : ℝ) ≤ (p : ℝ) / 2) (s : S) :
    (thinningInverseTestFunction p g s : ℝ) ≤ (2 / (p : ℝ)) * (g s : ℝ) := by
  rw [thinningInverseTestFunction_coe hp hg_le s]
  have hq0 : 0 < (p : ℝ) := hp
  have hexp_le : Real.exp (-(g s : ℝ)) ≤ 1 := by simp
  have h1e_nonneg : 0 ≤ 1 - Real.exp (-(g s : ℝ)) := by linarith
  have h1e_le : 1 - Real.exp (-(g s : ℝ)) ≤ (g s : ℝ) := by
    have h := Real.add_one_le_exp (-(g s : ℝ))
    linarith
  let u : ℝ := (1 - Real.exp (-(g s : ℝ))) / (p : ℝ)
  have hu_nonneg : 0 ≤ u := div_nonneg h1e_nonneg hq0.le
  have hu_le_half : u ≤ 1 / 2 := by
    have h1e_le_half : 1 - Real.exp (-(g s : ℝ)) ≤ (p : ℝ) / 2 := by
      have h := Real.add_one_le_exp (-(g s : ℝ))
      linarith [hg_le s]
    have hdiv : (1 - Real.exp (-(g s : ℝ))) / (p : ℝ) ≤ ((p : ℝ) / 2) / (p : ℝ) :=
      div_le_div_of_nonneg_right h1e_le_half hq0.le
    have hhalf : ((p : ℝ) / 2) / (p : ℝ) = 1 / 2 := by
      field_simp [hq0.ne']
    linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have hlog_bound : 1 - (1 - u)⁻¹ ≤ Real.log (1 - u) :=
    Real.one_sub_inv_le_log_of_pos h1u_pos
  have hratio_le : u / (1 - u) ≤ 2 * u := by
    rw [div_le_iff₀ h1u_pos]
    nlinarith
  have hu_bound : u ≤ (g s : ℝ) / (p : ℝ) :=
    div_le_div_of_nonneg_right h1e_le hq0.le
  change -Real.log (1 - u) ≤ (2 / (p : ℝ)) * (g s : ℝ)
  calc -Real.log (1 - u) ≤ (1 - u)⁻¹ - 1 := by linarith
    _ = u / (1 - u) := by field_simp; ring
    _ ≤ 2 * u := hratio_le
    _ ≤ 2 * ((g s : ℝ) / (p : ℝ)) := mul_le_mul_of_nonneg_left hu_bound (by norm_num)
    _ = (2 / (p : ℝ)) * (g s : ℝ) := by ring

/-- Step for [kallenberg2021], Theorem 23.21: for a test function `g ≤ p/2`, the inverse
`f = -log(1 - (1 - e^{-g}) / p)` is a test function, with `-log(1 - p (1 - e^{-f})) = g` and
`f ≤ (2/p) g`. -/
theorem isVagueTestFunction_thinningInverseTestFunction [TopologicalSpace S] [Bornology S]
    {p : I} (hp : 0 < p) {g : S → ℝ≥0}
    (hg : IsVagueTestFunction g) (hg_le : ∀ s, (g s : ℝ) ≤ (p : ℝ) / 2) :
    IsVagueTestFunction (thinningInverseTestFunction p g) ∧
      thinningTestFunction p (thinningInverseTestFunction p g) = g ∧
      ∀ s, (thinningInverseTestFunction p g s : ℝ) ≤ (2 / (p : ℝ)) * (g s : ℝ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, thinningInverseTestFunction_le_real hp hg_le⟩
  · have hexp : Continuous fun s : S ↦ Real.exp (-(g s : ℝ)) :=
      Real.continuous_exp.comp (continuous_neg.comp (NNReal.continuous_coe.comp hg.continuous))
    have harg_cont : Continuous fun s : S ↦
        1 - (1 - Real.exp (-(g s : ℝ))) / (p : ℝ) :=
      (continuous_const : Continuous fun _ : S ↦ (1 : ℝ)).sub
        (((continuous_const : Continuous fun _ : S ↦ (1 : ℝ)).sub hexp).div
          (continuous_const : Continuous fun _ : S ↦ (p : ℝ))
          (fun _ ↦ ne_of_gt (show 0 < (p : ℝ) from hp)))
    have hlog : Continuous fun s : S ↦
        Real.log (1 - (1 - Real.exp (-(g s : ℝ))) / (p : ℝ)) :=
      harg_cont.log fun s ↦ ne_of_gt (thinningInverseTestFunction_arg_pos hp hg_le s)
    exact continuous_real_toNNReal.comp hlog.neg
  · obtain ⟨C, hC⟩ := hg.exists_le
    have h2p_nonneg : 0 ≤ 2 / (p : ℝ) :=
      div_nonneg (by norm_num) (le_of_lt (show 0 < (p : ℝ) from hp))
    refine ⟨Real.toNNReal ((2 / (p : ℝ)) * (C : ℝ)), fun s ↦ ?_⟩
    rw [← NNReal.coe_le_coe]
    rw [Real.coe_toNNReal _ (mul_nonneg h2p_nonneg (NNReal.coe_nonneg C))]
    calc (thinningInverseTestFunction p g s : ℝ)
        ≤ (2 / (p : ℝ)) * (g s : ℝ) := thinningInverseTestFunction_le_real hp hg_le s
      _ ≤ (2 / (p : ℝ)) * (C : ℝ) :=
          mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hC s)) h2p_nonneg
  · refine hg.isBounded_support.subset ?_
    intro s hs hgzero
    exact hs (thinningInverseTestFunction_eq_zero_of_eq_zero p hgzero)
  · funext s
    apply NNReal.eq
    have hq0 : (p : ℝ) ≠ 0 := ne_of_gt (show 0 < (p : ℝ) from hp)
    have h1u_pos := thinningInverseTestFunction_arg_pos hp hg_le s
    have hf : (thinningInverseTestFunction p g s : ℝ) =
        -Real.log (1 - (1 - Real.exp (-(g s : ℝ))) / (p : ℝ)) :=
      thinningInverseTestFunction_coe hp hg_le s
    have hexp_f : Real.exp (-(thinningInverseTestFunction p g s : ℝ)) =
        1 - (1 - Real.exp (-(g s : ℝ))) / (p : ℝ) := by
      rw [hf, neg_neg, Real.exp_log h1u_pos]
    have harg : 1 - (p : ℝ) * (1 - Real.exp (-(thinningInverseTestFunction p g s : ℝ))) =
        Real.exp (-(g s : ℝ)) := by
      rw [hexp_f]
      field_simp [hq0]
      ring
    rw [thinningTestFunction_coe, harg, Real.log_exp]
    ring

/-- The inverse change of variable `f = -log(1 - (1 - e^{-g}) / p)` satisfies
`f ≤ (2/p) g` in `ℝ≥0`. -/
theorem thinningInverseTestFunction_le {p : I} (hp : 0 < p) {g : S → ℝ≥0}
    (hg_le : ∀ s, (g s : ℝ) ≤ (p : ℝ) / 2) (s : S) :
    thinningInverseTestFunction p g s ≤ Real.toNNReal (2 / (p : ℝ)) * g s := by
  rw [← NNReal.coe_le_coe]
  rw [NNReal.coe_mul]
  have h2p : (Real.toNNReal (2 / (p : ℝ)) : ℝ) = 2 / (p : ℝ) := by
    exact Real.coe_toNNReal _ (div_nonneg (by norm_num) (le_of_lt (show 0 < (p : ℝ) from hp)))
  rw [h2p]
  exact thinningInverseTestFunction_le_real hp hg_le s

end ThinningInverseTestFunction

/-! ### The thinning Laplace identity -/

section LaplaceIdentity

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [Bornology S] [LocalizedSpace S]
  [StandardBorelSpace S]

/-- Step for [kallenberg2021], Theorem 23.21, see also Lemma 15.2 (iv): if `ξ` is a `p`-thinning of
`η`, then for test functions `f, g`, `E e^{-ξ f - η g} = E e^{-η (k + g)}`, where
`k = -log(1 - p (1 - e^{-f}))`. -/
theorem integral_expNeg_add_eq_of_isThinning {p : I} {ξ η : Ω → Measure S}
    (hξ : IsThinning ξ η (fun _ ↦ p) P) {f g : S → ℝ≥0}
    (hf : IsVagueTestFunction f) (hg : IsVagueTestFunction g) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω + ∫⁻ s, g s ∂η ω) ∂P =
      ∫ ω, ENNReal.expNeg (∫⁻ s, (thinningTestFunction p f s : ℝ≥0∞) + g s ∂η ω) ∂P := by
  classical
  let F : S → ℝ≥0∞ := fun s ↦ (f s : ℝ≥0∞)
  have hF_meas : Measurable F := hf.continuous.measurable.coe_nnreal_ennreal
  let k : S → ℝ≥0 := thinningTestFunction p f
  have hk_meas : Measurable fun s ↦ (k s : ℝ≥0∞) :=
    (isVagueTestFunction_thinningTestFunction p hf).continuous.measurable.coe_nnreal_ennreal
  have hcond₀ := Kallenberg.condExp_expNeg_of_isThinning hξ hF_meas
  have hcond : P[fun ω ↦ ENNReal.expNeg (∫⁻ s, F s ∂ξ ω) |
      MeasurableSpace.comap η inferInstance] =ᵐ[P]
      fun ω ↦ ENNReal.expNeg (∫⁻ s, (k s : ℝ≥0∞) ∂η ω) := by
    have hfun : (fun s ↦ ENNReal.negLog (1 - ((fun _ ↦ p) s : ℝ) * (1 - ENNReal.expNeg (F s))))
        = fun s ↦ (k s : ℝ≥0∞) := by
      funext s
      exact (thinningTestFunction_eq_negLog p f s).symm
    have h := hcond₀
    rw [hfun] at h
    exact h
  let Y : Ω → ℝ := fun ω ↦ ENNReal.expNeg (∫⁻ s, F s ∂ξ ω)
  let W : Ω → ℝ := fun ω ↦ ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η ω)
  let G : Ω → ℝ := fun ω ↦ ENNReal.expNeg (∫⁻ s, (k s : ℝ≥0∞) ∂η ω)
  have hY_meas : Measurable Y :=
    Kallenberg.Internal.PointProcesses.measurable_expNeg.comp
      ((Measure.measurable_lintegral hF_meas).comp hξ.measurable)
  have hW_meas : Measurable W :=
    Kallenberg.Internal.PointProcesses.measurable_expNeg.comp
      ((Measure.measurable_lintegral hg.continuous.measurable.coe_nnreal_ennreal).comp
        hξ.source.measurable)
  have hY_int : Integrable Y P :=
    Kallenberg.Internal.PointProcesses.integrable_of_abs_le 1 hY_meas fun ω ↦ by
      rw [abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
      exact Kallenberg.Internal.PointProcesses.expNeg_le_one _
  have hYW_int : Integrable (fun ω ↦ Y ω * W ω) P :=
    Kallenberg.Internal.PointProcesses.integrable_of_abs_le 1 (hY_meas.mul hW_meas) fun ω ↦ by
      rw [abs_of_nonneg (mul_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)
        (Kallenberg.Internal.PointProcesses.expNeg_nonneg _))]
      calc Y ω * W ω ≤ 1 * 1 :=
            mul_le_mul (Kallenberg.Internal.PointProcesses.expNeg_le_one _) (Kallenberg.Internal.PointProcesses.expNeg_le_one _)
              (Kallenberg.Internal.PointProcesses.expNeg_nonneg _) (by norm_num)
        _ = 1 := by norm_num
  let Fg : Measure S → ℝ := fun μ ↦ ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂μ)
  have hFg_meas : Measurable Fg :=
    Kallenberg.Internal.PointProcesses.measurable_expNeg.comp
      (Measure.measurable_lintegral hg.continuous.measurable.coe_nnreal_ennreal)
  have hWm : StronglyMeasurable[MeasurableSpace.comap η inferInstance] W :=
    (hFg_meas.comp (comap_measurable η)).stronglyMeasurable
  have hpull := Kallenberg.Internal.PointProcesses.integral_mul_of_condExp_eq
    (𝓜 := MeasurableSpace.comap η inferInstance) hξ.source.measurable.comap_le
    (Y := Y) (W := W) (g := G) hY_int hYW_int hWm hcond
  calc ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω + ∫⁻ s, g s ∂η ω) ∂P
      = ∫ ω, Y ω * W ω ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only [Y, W]
          rw [← ENNReal.expNeg_add]
    _ = ∫ ω, G ω * W ω ∂P := hpull
    _ = ∫ ω, ENNReal.expNeg (∫⁻ s, (thinningTestFunction p f s : ℝ≥0∞) + g s ∂η ω) ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          dsimp only [G, W]
          rw [← ENNReal.expNeg_add]
          congr 1
          exact (lintegral_add_left hk_meas (fun s ↦ (g s : ℝ≥0∞)) (μ := η ω)).symm

/-- Step for [kallenberg2021], Theorem 23.21, see also Lemma 15.2 (iv): if `ξ` is a `p`-thinning of
`η`, then for a test function `f`, `E e^{-ξ f} = E e^{-η k}`, where `k = -log(1 - p (1 - e^{-f}))`.
-/
theorem integral_expNeg_eq_of_isThinning {p : I} {ξ η : Ω → Measure S}
    (hξ : IsThinning ξ η (fun _ ↦ p) P) {f : S → ℝ≥0}
    (hf : IsVagueTestFunction f) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) ∂P =
      ∫ ω, ENNReal.expNeg (∫⁻ s, thinningTestFunction p f s ∂η ω) ∂P := by
  have h := integral_expNeg_add_eq_of_isThinning hξ hf (isVagueTestFunction_zero (S := S))
  simpa [ENNReal.coe_zero] using h

end LaplaceIdentity

/-! ### Sum of test functions -/

section TestFunctionAdd

variable {S : Type*} [TopologicalSpace S] [Bornology S]

private theorem isVagueTestFunction_add {f g : S → ℝ≥0} (hf : IsVagueTestFunction f)
    (hg : IsVagueTestFunction g) :
    IsVagueTestFunction (fun s ↦ f s + g s) where
  continuous := hf.continuous.add hg.continuous
  exists_le := by
    obtain ⟨Cf, hCf⟩ := hf.exists_le
    obtain ⟨Cg, hCg⟩ := hg.exists_le
    exact ⟨Cf + Cg, fun s ↦ add_le_add (hCf s) (hCg s)⟩
  isBounded_support := by
    refine (hf.isBounded_support.union hg.isBounded_support).subset ?_
    intro s hs
    simp only [Function.mem_support, Set.mem_union] at hs ⊢
    by_cases hf0 : f s = 0
    · right
      intro hg0
      exact hs (by simp [hf0, hg0])
    · exact Or.inl hf0

end TestFunctionAdd

/-! ### Continuity of thinning, with a given limit -/

section Continuity

variable {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ η : ∀ n, Ω n → Measure S} {ζ θ : Ω' → Measure S}

/-- [kallenberg2021], Theorem 23.21, for thinnings with a given limit: for a fixed `p` in `(0, 1]`,
let `ξ_n` be a `p`-thinning of the point process `η_n`, and `ζ` a `p`-thinning of the point process
`θ`. Then `ξ_n → ζ` in distribution for the vague topology iff `η_n → θ`, and in that case
`(ξ_n, η_n) → (ζ, θ)` jointly. -/
theorem tendstoInLawVague_iff_and_pair_of_isThinning {p : I} (hp : 0 < p)
    (hξ : ∀ n, IsThinning (ξ n) (η n) (fun _ ↦ p) (P n))
    (hζ : IsThinning ζ θ (fun _ ↦ p) P') :
    (TendstoInLawVague ξ atTop ζ P P' ↔ TendstoInLawVague η atTop θ P P') ∧
      (TendstoInLawVague η atTop θ P P' → TendstoInLawVaguePair ξ η atTop ζ θ P P') := by
  classical
  have : StandardBorelSpace S := inferInstance
  have hη : ∀ n, IsRandomMeasure (η n) (P n) := fun n ↦
    ⟨(hξ n).source.measurable, (hξ n).source.ae_isBoundedlyFinite⟩
  have hθ : IsRandomMeasure θ P' :=
    ⟨hζ.source.measurable, hζ.source.ae_isBoundedlyFinite⟩
  have hξp : ∀ n, IsPointProcess (ξ n) (P n) := fun n ↦
    (Kallenberg.isPointProcess_and_ae_le_of_isThinning (hξ n)).1
  have hζp : IsPointProcess ζ P' := (Kallenberg.isPointProcess_and_ae_le_of_isThinning hζ).1
  have hξr : ∀ n, IsRandomMeasure (ξ n) (P n) := fun n ↦
    ⟨(hξp n).measurable, (hξp n).ae_isBoundedlyFinite⟩
  have hζr : IsRandomMeasure ζ P' := ⟨hζp.measurable, hζp.ae_isBoundedlyFinite⟩
  have hξ_of_pair (hpair : TendstoInLawVaguePair ξ η atTop ζ θ P P') :
      TendstoInLawVague ξ atTop ζ P P' := by
    simpa only [TendstoInLawVague, TendstoInLawVaguePair, Function.comp_def] using
      tendstoInLaw_comp (E := BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S)
        (F := BoundedlyFiniteMeasure S) (g := Prod.fst) continuous_fst hpair
  have hpair_of (hη_conv : TendstoInLawVague η atTop θ P P') :
      TendstoInLawVaguePair ξ η atTop ζ θ P P' := by
    refine tendstoInLawVaguePair_of_laplace hξr hη hζr hθ one_pos ?_
    intro f g hf hg hf1 hg1
    let k : S → ℝ≥0 := thinningTestFunction p f
    let h : S → ℝ≥0 := fun s ↦ k s + g s
    have hh : IsVagueTestFunction h :=
      isVagueTestFunction_add (isVagueTestFunction_thinningTestFunction p hf) hg
    have hTη : ∀ n, ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω + ∫⁻ s, g s ∂η n ω) ∂P n =
        ∫ ω, ENNReal.expNeg (∫⁻ s, h s ∂η n ω) ∂P n := fun n ↦ by
      have hT := integral_expNeg_add_eq_of_isThinning (hξ n) hf hg
      simpa only [h, k, ENNReal.coe_add] using hT
    have hTθ : ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω + ∫⁻ s, g s ∂θ ω) ∂P' =
        ∫ ω, ENNReal.expNeg (∫⁻ s, h s ∂θ ω) ∂P' := by
      have hT := integral_expNeg_add_eq_of_isThinning hζ hf hg
      simpa only [h, k, ENNReal.coe_add] using hT
    have hconv : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, h s ∂η n ω) ∂P n) atTop
        (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, h s ∂θ ω) ∂P')) :=
      tendsto_integral_expNeg_of_tendstoInLaw
        (tendstoInLaw_lintegral_of_tendstoInLawVague hη hθ hη_conv hh)
    simpa only [hTη, hTθ] using hconv
  constructor
  · constructor
    · intro hξ_conv
      let c : ℝ≥0 := ⟨(p : ℝ) / 2, div_nonneg (le_of_lt (show 0 < (p : ℝ) from hp)) (by norm_num)⟩
      have hc : 0 < c := by
        rw [← NNReal.coe_pos]
        show (0 : ℝ) < (p : ℝ) / 2
        have hpR : 0 < (p : ℝ) := hp
        linarith
      refine tendstoInLawVague_of_laplace hη hθ hc ?_
      intro g hg hgc
      have hg_le : ∀ s, (g s : ℝ) ≤ (p : ℝ) / 2 := fun s ↦ by
        have hs : g s ≤ c := hgc s
        exact NNReal.coe_le_coe.mp hs
      have hI := isVagueTestFunction_thinningInverseTestFunction hp hg hg_le
      obtain ⟨hf, hk_eq, -⟩ := hI
      let f : S → ℝ≥0 := thinningInverseTestFunction p g
      have hηE : ∀ n, ∫ ω, ENNReal.expNeg (∫⁻ s, g s ∂η n ω) ∂P n =
          ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω) ∂P n := fun n ↦ by
        have h := integral_expNeg_eq_of_isThinning (hξ n) hf
        rw [show thinningTestFunction p f = g from hk_eq] at h
        exact h.symm
      have hθE : ∫ ω, ENNReal.expNeg (∫⁻ s, g s ∂θ ω) ∂P' =
          ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P' := by
        have h := integral_expNeg_eq_of_isThinning hζ hf
        rw [show thinningTestFunction p f = g from hk_eq] at h
        exact h.symm
      have hconv := tendsto_integral_expNeg_of_tendstoInLaw
        (tendstoInLaw_lintegral_of_tendstoInLawVague hξr hζr hξ_conv hf)
      simpa only [hηE, hθE] using hconv
    · intro hη_conv
      exact hξ_of_pair (hpair_of hη_conv)
  · intro hη_conv
    exact hpair_of hη_conv

end Continuity

end Kallenberg.Internal.VagueConvergence
