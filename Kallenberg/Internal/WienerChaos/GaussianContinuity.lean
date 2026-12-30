/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
import Kallenberg.Internal.BrownianCalculus.BrownianBridgeApproximation

/-! # Auxiliary results: Convergence in probability of Gaussian increments

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal FourierTransform NNReal Topology

universe u v

namespace Kallenberg.Internal.WienerChaos

namespace GaussianContinuity

/-- The squared norm of the `L²` class of a real random variable is the integral of its square. -/
private theorem norm_sq_toLp_eq_integral_sq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ‖hX.toLp X‖ ^ 2 = ∫ ω, (X ω) ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq (hX.toLp X), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hX.coeFn_toLp] with ω hω
  rw [hω]
  simp [sq]

end GaussianContinuity

/-- [kallenberg2021], before Proposition 14.19, where the process is only assumed continuous in
probability: for a centered Gaussian process, continuity in probability and `L²`-continuity are the
same. So `existsUnique_hasSpectralMeasure` applies to a stationary, centered Gaussian process that
is continuous in probability. -/
theorem isL2Continuous_iff_forall_tendstoInMeasure {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {T : Type*} [TopologicalSpace T] {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) :
    IsL2Continuous X P ↔ ∀ t, TendstoInMeasure P X (𝓝 t) (X t) := by
  constructor
  · intro hc t
    exact MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (hc.tendsto_eLpNorm_sub t)
  · intro h
    have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
    refine ⟨fun t ↦ (hX.hasGaussianLaw_eval t).memLp_two, fun t ↦ ?_⟩
    let D : T → Ω → ℝ := fun s => X s - X t
    have hDg (s : T) : HasGaussianLaw (D s) P := hX.hasGaussianLaw_sub (s := s) (t := t)
    have hDmem (s : T) : MemLp (D s) 2 P := (hDg s).memLp_two
    have hD0 (s : T) : ∫ ω, D s ω ∂P = 0 := by
      have h1 : Integrable (X s) P := (hX.hasGaussianLaw_eval s).integrable
      have h2 : Integrable (X t) P := (hX.hasGaussianLaw_eval t).integrable
      simp only [D, Pi.sub_apply]
      rw [MeasureTheory.integral_sub h1 h2, h0 s, h0 t, sub_zero]
    have hVar : Tendsto (fun s => variance (D s) P) (𝓝 t) (𝓝 0) := by
      by_contra hnot
      obtain ⟨U, hU, hfreq⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.mp hnot
      let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
      have hδ_pos (n : ℕ) : 0 < δ n := by
        dsimp [δ]
        positivity
      have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h_tail (ε : ℝ) (hε : 0 < ε) :
          Tendsto (fun s => P.real {ω | ε ≤ ‖D s ω‖}) (𝓝 t) (𝓝 0) := by
        have hX_tail := (tendstoInMeasure_iff_measureReal_norm.mp (h t)) ε hε
        simpa [D] using hX_tail
      have h_spec_exists : ∀ n : ℕ, ∃ s : T,
          variance (D s) P ∉ U ∧ P.real {ω | δ n ≤ ‖D s ω‖} < δ n := by
        intro n
        have hb : Tendsto (fun s => P.real {ω | δ n ≤ ‖D s ω‖}) (𝓝 t) (𝓝 0) :=
          h_tail (δ n) (hδ_pos n)
        have hev : ∀ᶠ s in 𝓝 t, P.real {ω | δ n ≤ ‖D s ω‖} < δ n :=
          hb.eventually_lt_const (hδ_pos n)
        exact (hfreq.and_eventually hev).exists
      choose s hs using h_spec_exists
      have h_squeeze (ε : ℝ) (hε : 0 < ε) :
          Tendsto (fun n => P.real {ω | ε ≤ ‖D (s n) ω‖}) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ_tendsto
          ?_ ?_
        · exact Eventually.of_forall fun n => measureReal_nonneg
        · filter_upwards [hδ_tendsto.eventually (eventually_le_nhds hε)] with n hn
          exact (measureReal_mono (fun ω hω => le_trans hn hω)).trans (hs n).2.le
      have hD_tm : TendstoInMeasure P (fun n => D (s n)) atTop (fun _ => (0 : ℝ)) := by
        refine (tendstoInMeasure_iff_measureReal_norm (μ := P)
          (f := fun n => D (s n)) (g := fun _ => (0 : ℝ)) (l := atTop)).mpr ?_
        intro ε hε
        simpa using h_squeeze ε hε
      have hD_dist : TendstoInDistribution (fun n ω => D (s n) ω) atTop
          (fun _ => (0 : ℝ)) (fun _ => P) P :=
        hD_tm.tendstoInDistribution (X := fun n ω => D (s n) ω) (Z := fun _ => (0 : ℝ))
          (fun n => (hX.hasGaussianLaw_sub (s := s n) (t := t)).aemeasurable)
      have h_char := hD_dist.tendsto_charFun (1 : ℝ)
      have h_limit_one : charFun (Measure.map (fun _ : Ω => (0 : ℝ)) P) (1 : ℝ) = 1 := by
        rw [charFun_apply_real, integral_map aemeasurable_const (by fun_prop)]
        simp [probReal_univ]
      have h_char_exp (n : ℕ) :
          (charFun (Measure.map (D (s n)) P) (1 : ℝ)).re =
            Real.exp (-variance (D (s n)) P / 2) := by
        rw [Kallenberg.Internal.BrownianCalculus.charFun_map_eq_of_hasGaussianLaw (hDg (s n)) (hD0 (s n)) 1,
          Complex.exp_ofReal_re]
        congr 1
        ring
      have h_re : Tendsto (fun n => Real.exp (-variance (D (s n)) P / 2)) atTop (𝓝 (1 : ℝ)) := by
        have h_re' : Tendsto (fun n => (charFun (Measure.map (D (s n)) P) (1 : ℝ)).re) atTop
            (𝓝 (1 : ℝ)) := by
          have h_char' : Tendsto (fun n => charFun (Measure.map (D (s n)) P) (1 : ℝ)) atTop
              (𝓝 (1 : ℂ)) := by
            simpa [h_limit_one] using h_char
          have hcomp := (Complex.continuous_re.tendsto (1 : ℂ)).comp h_char'
          simpa [Function.comp_def] using hcomp
        exact h_re'.congr fun n => h_char_exp n
      have h_log : Tendsto (fun n => Real.log (Real.exp (-variance (D (s n)) P / 2))) atTop
          (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h_re
      have h_neg_half : Tendsto (fun n => -variance (D (s n)) P / 2) atTop (𝓝 0) := by
        simpa [Real.log_exp] using h_log
      have h_var_seq : Tendsto (fun n => variance (D (s n)) P) atTop (𝓝 0) := by
        have h_mul : Tendsto (fun n => (-2 : ℝ) * (-variance (D (s n)) P / 2)) atTop
            (𝓝 ((-2 : ℝ) * 0)) :=
          h_neg_half.const_mul (-2 : ℝ)
        have h_eq : (fun n => (-2 : ℝ) * (-variance (D (s n)) P / 2)) =
            fun n => variance (D (s n)) P := by
          ext n
          ring
        rw [h_eq] at h_mul
        simpa using h_mul
      have h_mem : ∀ᶠ n in atTop, variance (D (s n)) P ∈ U :=
        h_var_seq.eventually_mem hU
      obtain ⟨n, hn⟩ := h_mem.exists
      exact (hs n).1 hn
    have h_toReal (s : T) : (eLpNorm (D s) 2 P).toReal = Real.sqrt (variance (D s) P) := by
      have hsq : ‖(hDmem s).toLp (D s)‖ ^ 2 = variance (D s) P := by
        rw [GaussianContinuity.norm_sq_toLp_eq_integral_sq (hDmem s),
          variance_of_integral_eq_zero (hDmem s).aemeasurable (hD0 s)]
      have hnorm : ‖(hDmem s).toLp (D s)‖ = Real.sqrt (variance (D s) P) := by
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      rw [← Lp.norm_toLp (D s) (hDmem s)]
      exact hnorm
    have h_sqrt : Tendsto (fun s => Real.sqrt (variance (D s) P)) (𝓝 t) (𝓝 0) := by
      simpa using hVar.sqrt
    have h_toReal_tendsto : Tendsto (fun s => (eLpNorm (D s) 2 P).toReal) (𝓝 t) (𝓝 0) :=
      h_sqrt.congr fun s => (h_toReal s).symm
    have h_eLpNorm : Tendsto (fun s => eLpNorm (D s) 2 P) (𝓝 t) (𝓝 0) := by
      refine (ENNReal.tendsto_toReal_zero_iff (f := fun s => eLpNorm (D s) 2 P) ?_).mp
        h_toReal_tendsto
      intro s
      exact (hDmem s).eLpNorm_ne_top
    simpa [D] using h_eLpNorm

end Kallenberg.Internal.WienerChaos
