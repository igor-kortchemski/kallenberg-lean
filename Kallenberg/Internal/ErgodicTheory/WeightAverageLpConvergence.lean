/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.WeightAverageProbabilityConvergence
public import Kallenberg.Internal.ErgodicTheory.ConvexSetLpAverages
public import Kallenberg.Internal.ErgodicTheory.ExtendedValueConvergenceChecks
public import Kallenberg.LimitTheorems.Convergence
public import Kallenberg.LimitTheorems.Series

/-! # Auxiliary results

Averages with weight functions, convergence in L^p and uniform integrability.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SampleAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0}

/-! ### Elementary lemmas -/

/-- A `[0, ∞]`-valued function belongs to `L^q` if the integral of its `q`-th power is finite. -/
private lemma memLp_ennreal_of_lintegral_rpow_lt_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {g : Ω → ℝ≥0∞} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (hg : Measurable g)
    (hfin : ∫⁻ ω, g ω ^ q.toReal ∂P < ∞) : MemLp g q P := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 hqtop hg.aestronglyMeasurable]
  simpa only [enorm_eq_self] using hfin

/-! ### The targets -/

/-- [kallenberg2021], Theorem 30.11 (iii): under the same hypotheses, `ξ f_n` tends to the sample
intensity in `L^p` iff the variables `(ξ f_n)^p` are uniformly integrable. This contains that they
are almost surely finite, which is stated apart since Mathlib's notion is for real variables. The
book takes `p > 1`; the statement also holds for `p = 1`. -/
theorem tendstoInLpENNReal_lintegral_sampleIntensity_iff_uniformIntegrable (hξ : IsStationaryRandomMeasure ξ P)
    (hf : ∀ n, IsWeightFunction (f n)) (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (f n x : ℝ≥0∞)) atTop)
    {p : ℝ} (hp : 1 ≤ p) :
    TendstoInLpENNReal (fun n ω ↦ ∫⁻ x, f n x ∂ξ ω) atTop (sampleIntensity ξ P) (ENNReal.ofReal p) P ↔
      (∀ n, ∀ᵐ ω ∂P, ∫⁻ x, f n x ∂ξ ω < ∞) ∧ UniformIntegrable (fun n ω ↦ (∫⁻ x, f n x ∂ξ ω).toReal ^ p) 1 P := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpq : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hYmeas_enn : ∀ n, Measurable (fun ω ↦ ∫⁻ x, f n x ∂ξ ω) := fun n =>
    (Measure.measurable_lintegral (hf n).measurable.coe_nnreal_ennreal).comp hξ.measurable
  have hYmeas : ∀ n, Measurable (fun ω ↦ (∫⁻ x, f n x ∂ξ ω).toReal) := fun n =>
    ENNReal.measurable_toReal.comp (hYmeas_enn n)
  have hZmeas_enn : Measurable (sampleIntensity ξ P) :=
    (measurable_sampleIntensity ξ P).mono (comap_jointInvariants_translate_le hξ.measurable) le_rfl
  have hZmeas : Measurable (fun ω ↦ (sampleIntensity ξ P ω).toReal) :=
    ENNReal.measurable_toReal.comp hZmeas_enn
  constructor
  · intro h
    obtain ⟨hfin, _hZfin, hymem, _hzmem, hdiff⟩ := (tendstoInLpENNReal_iff_toReal (P := P)
      (X := fun n ω ↦ ∫⁻ x, f n x ∂ξ ω) (Z := sampleIntensity ξ P) (l := atTop)
      (p := ENNReal.ofReal p) hpq).mp h
    have hprob : TendstoInMeasure P (fun n ω ↦ (∫⁻ x, f n x ∂ξ ω).toReal) atTop
        (fun ω ↦ (sampleIntensity ξ P ω).toReal) :=
      tendstoInMeasure_of_tendsto_eLpNorm hpq hdiff
    have hUI_abs : UniformIntegrable
        (fun n ω ↦ |(∫⁻ x, f n x ∂ξ ω).toReal| ^ p) 1 P :=
      (tendsto_eLpNorm_sub_iff_uniformIntegrable_abs_rpow hp0 hYmeas hZmeas hymem hprob).1 hdiff
    refine ⟨hfin, ?_⟩
    refine (uniformIntegrable_congr_ae (f := fun n ω ↦ |(∫⁻ x, f n x ∂ξ ω).toReal| ^ p)
      (g := fun n ω ↦ (∫⁻ x, f n x ∂ξ ω).toReal ^ p) ?_).mp hUI_abs
    intro n
    filter_upwards with ω
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
  · rintro ⟨hfin, hUI⟩
    have hprob_ENN : TendstoInMeasureENNReal (fun n ω ↦ ∫⁻ x, f n x ∂ξ ω) atTop
        (sampleIntensity ξ P) P :=
      tendstoInMeasureENNReal_lintegral_sampleIntensity hξ hf hinv
    obtain ⟨ψ, _hψ, hψ_ae⟩ :=
      (tendstoInMeasureENNReal_iff_forall_exists_subseq (fun n ↦ (hYmeas_enn n).aemeasurable)
        hZmeas_enn.aemeasurable).1 hprob_ENN id strictMono_id
    obtain ⟨C, hC⟩ := hUI.2
    have hbound : ∀ n, ∫⁻ ω, (∫⁻ x, f n x ∂ξ ω) ^ p ∂P ≤ (C : ℝ≥0∞) := by
      intro n
      have hmeas_pow : Measurable (fun ω ↦ (∫⁻ x, f n x ∂ξ ω).toReal ^ p) :=
        (Real.continuous_rpow_const hp0.le).measurable.comp (hYmeas n)
      have hnorm : eLpNorm (fun ω ↦ (∫⁻ x, f n x ∂ξ ω).toReal ^ p) 1 P =
          ∫⁻ ω, ENNReal.ofReal ((∫⁻ x, f n x ∂ξ ω).toReal ^ p) ∂P := by
        rw [eLpNorm_one_eq_lintegral_enorm hmeas_pow.aestronglyMeasurable]
        refine lintegral_congr fun ω => ?_
        rw [Real.enorm_eq_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg p)]
      have hpow_eq : (fun ω ↦ ENNReal.ofReal ((∫⁻ x, f n x ∂ξ ω).toReal ^ p)) =ᵐ[P]
          fun ω ↦ (∫⁻ x, f n x ∂ξ ω) ^ p := by
        filter_upwards [hfin n] with ω hω
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
          ENNReal.ofReal_toReal hω.ne]
      calc ∫⁻ ω, (∫⁻ x, f n x ∂ξ ω) ^ p ∂P
          = ∫⁻ ω, ENNReal.ofReal ((∫⁻ x, f n x ∂ξ ω).toReal ^ p) ∂P :=
            (lintegral_congr_ae hpow_eq).symm
        _ = eLpNorm (fun ω ↦ (∫⁻ x, f n x ∂ξ ω).toReal ^ p) 1 P := hnorm.symm
        _ ≤ (C : ℝ≥0∞) := hC n
    have hZpow_meas : Measurable (fun ω ↦ sampleIntensity ξ P ω ^ p) :=
      (ENNReal.continuous_rpow_const (y := p)).measurable.comp hZmeas_enn
    have hZpow_lintegral_lt_top : ∫⁻ ω, sampleIntensity ξ P ω ^ p ∂P < ∞ := by
      have hcont : ∀ᵐ ω ∂P, Tendsto (fun k ↦ (∫⁻ x, f (ψ k) x ∂ξ ω) ^ p) atTop
          (𝓝 (sampleIntensity ξ P ω ^ p)) :=
        hψ_ae.mono fun ω hω => Filter.Tendsto.ennrpow_const p hω
      have hcongr : (fun ω ↦ sampleIntensity ξ P ω ^ p) =ᵐ[P]
          fun ω ↦ liminf (fun k ↦ (∫⁻ x, f (ψ k) x ∂ξ ω) ^ p) atTop := by
        filter_upwards [hcont] with ω hω
        exact hω.liminf_eq.symm
      have hFatou : ∫⁻ ω, sampleIntensity ξ P ω ^ p ∂P ≤
          liminf (fun k ↦ ∫⁻ ω, (∫⁻ x, f (ψ k) x ∂ξ ω) ^ p ∂P) atTop := by
        rw [lintegral_congr_ae hcongr]
        refine lintegral_liminf_le fun k => ?_
        exact ENNReal.continuous_rpow_const.measurable.comp (hYmeas_enn (ψ k))
      have hliminf_le :
          liminf (fun k ↦ ∫⁻ ω, (∫⁻ x, f (ψ k) x ∂ξ ω) ^ p ∂P) atTop ≤ (C : ℝ≥0∞) := by
        calc liminf (fun k ↦ ∫⁻ ω, (∫⁻ x, f (ψ k) x ∂ξ ω) ^ p ∂P) atTop
            ≤ liminf (fun _ : ℕ ↦ (C : ℝ≥0∞)) atTop :=
              Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ hbound (ψ k))
          _ = (C : ℝ≥0∞) := liminf_const _
      exact lt_of_le_of_lt (hFatou.trans hliminf_le) ENNReal.coe_lt_top
    have hZpow_fin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω ^ p < ∞ :=
      ae_lt_top hZpow_meas hZpow_lintegral_lt_top.ne
    have hZfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞ :=
      hZpow_fin.mono fun ω hω => (ENNReal.rpow_lt_top_iff_of_pos hp0).mp hω
    have hZmem_enn : MemLp (sampleIntensity ξ P) (ENNReal.ofReal p) P := by
      refine memLp_ennreal_of_lintegral_rpow_lt_top hpq ENNReal.ofReal_ne_top hZmeas_enn ?_
      simpa only [ENNReal.toReal_ofReal hp0.le] using hZpow_lintegral_lt_top
    have hzmem : MemLp (fun ω ↦ (sampleIntensity ξ P ω).toReal) (ENNReal.ofReal p) P :=
      (memLp_toReal_iff hZfin).mpr hZmem_enn
    have hymem : ∀ n, MemLp (fun ω ↦ (∫⁻ x, f n x ∂ξ ω).toReal) (ENNReal.ofReal p) P := by
      intro n
      have h1 : MemLp (fun ω ↦ ‖(∫⁻ x, f n x ∂ξ ω).toReal‖ ^ (ENNReal.ofReal p).toReal)
          ((ENNReal.ofReal p) / (ENNReal.ofReal p)) P := by
        rw [ENNReal.div_self hpq ENNReal.ofReal_ne_top]
        simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs,
          abs_of_nonneg ENNReal.toReal_nonneg] using hUI.memLp n
      exact (memLp_norm_rpow_iff (p := ENNReal.ofReal p) (q := ENNReal.ofReal p)
        (hYmeas n).aestronglyMeasurable hpq ENNReal.ofReal_ne_top).mp h1
    have hprob_real : TendstoInMeasure P (fun n ω ↦ (∫⁻ x, f n x ∂ξ ω).toReal) atTop
        (fun ω ↦ (sampleIntensity ξ P ω).toReal) :=
      (tendstoInMeasureENNReal_iff_toReal hZmeas_enn.aemeasurable hfin hZfin).mp hprob_ENN
    have hUI_abs : UniformIntegrable
        (fun n ω ↦ |(∫⁻ x, f n x ∂ξ ω).toReal| ^ p) 1 P := by
      refine (uniformIntegrable_congr_ae (f := fun n ω ↦ (∫⁻ x, f n x ∂ξ ω).toReal ^ p)
        (g := fun n ω ↦ |(∫⁻ x, f n x ∂ξ ω).toReal| ^ p) ?_).mp hUI
      intro n
      filter_upwards with ω
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
    have hdiff : Tendsto (fun n ↦ eLpNorm (fun ω ↦
          (∫⁻ x, f n x ∂ξ ω).toReal - (sampleIntensity ξ P ω).toReal)
          (ENNReal.ofReal p) P) atTop (𝓝 0) :=
      (tendsto_eLpNorm_sub_iff_uniformIntegrable_abs_rpow hp0 hYmeas hZmeas hymem hprob_real).2 hUI_abs
    exact (tendstoInLpENNReal_iff_toReal (P := P)
      (X := fun n ω ↦ ∫⁻ x, f n x ∂ξ ω) (Z := sampleIntensity ξ P) (l := atTop)
      (p := ENNReal.ofReal p) hpq).2 ⟨hfin, hZfin, hymem, hzmem, hdiff⟩

/-- [kallenberg2021], Theorem 30.11, last sentence: the convergence in `L^p` holds if the mass of
the unit cube is in `L^p` and if `f_n ≤ c 1_{B_n} / λ^d B_n` for some constant `c` and some sets
`B_n` as in Theorem 30.10. The book writes the inequality up to a constant factor, which does not
depend on `n`. By the previous theorem, the variables `(ξ f_n)^p` are then uniformly integrable. -/
theorem tendstoInLpENNReal_lintegral_sampleIntensity_of_le_indicator (hξ : IsStationaryRandomMeasure ξ P) (hf : ∀ n, IsWeightFunction (f n))
    (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (f n x : ℝ≥0∞)) atTop) {p : ℝ} (hp : 1 ≤ p)
    (hξp : MemLp (fun ω ↦ ξ ω (euclideanCube 1)) (ENNReal.ofReal p) P) {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsConvexAveragingSequence B) {c : ℝ≥0} (hfB : ∀ n x, (f n x : ℝ≥0∞) ≤ c * ((B n).indicator 1 x / volume (B n))) :
    TendstoInLpENNReal (fun n ω ↦ ∫⁻ x, f n x ∂ξ ω) atTop (sampleIntensity ξ P) (ENNReal.ofReal p) P := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpq : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hvol_pos : ∀ n, volume (B n) ≠ 0 := by
    intro n h0
    have hzero_out : ∀ x ∉ B n, (f n x : ℝ≥0∞) = 0 := by
      intro x hx
      have h := hfB n x
      have hind : (B n).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x = 0 :=
        Set.indicator_of_notMem hx _
      rw [hind, h0, ENNReal.zero_div, mul_zero] at h
      exact le_zero_iff.mp h
    have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), x ∉ B n := by
      rw [ae_iff]
      simp [h0]
    have hle : ∫⁻ x, (f n x : ℝ≥0∞) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) ≤ 0 := by
      have hzero_ae : (fun x ↦ (f n x : ℝ≥0∞)) =ᵐ[volume] fun _ ↦ 0 := by
        filter_upwards [hae] with x hx
        exact hzero_out x hx
      rw [lintegral_congr_ae hzero_ae]
      simp
    have h1 : (1 : ℝ≥0∞) ≤ 0 := by
      rw [← (hf n).lintegral_eq_one]
      exact hle
    exact one_ne_zero (le_antisymm h1 bot_le)
  have hYle : ∀ n ω, ∫⁻ x, f n x ∂ξ ω ≤ (c : ℝ≥0∞) * (ξ ω (B n) / volume (B n)) := by
    intro n ω
    calc ∫⁻ x, (f n x : ℝ≥0∞) ∂ξ ω
        ≤ ∫⁻ x, (c : ℝ≥0∞) * ((B n).indicator 1 x / volume (B n)) ∂ξ ω :=
          lintegral_mono (hfB n)
      _ = (c : ℝ≥0∞) * ∫⁻ x, ((B n).indicator 1 x / volume (B n)) ∂ξ ω :=
          lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ = (c : ℝ≥0∞) * ((volume (B n))⁻¹ * ∫⁻ x, (B n).indicator 1 x ∂ξ ω) := by
          congr 1
          rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hvol_pos n))]
          exact lintegral_congr fun x => by rw [div_eq_mul_inv, mul_comm]
      _ = (c : ℝ≥0∞) * ((volume (B n))⁻¹ * ξ ω (B n)) := by
          rw [lintegral_indicator_one (hB.measurableSet n)]
      _ = (c : ℝ≥0∞) * (ξ ω (B n) / volume (B n)) := by
          rw [div_eq_mul_inv, mul_comm (volume (B n))⁻¹]
  have hXmeas_enn : ∀ n, Measurable (fun ω ↦ ξ ω (B n) / volume (B n)) := by
    intro n
    have h : Measurable (fun ω ↦ ξ ω (B n)) :=
      (Measure.measurable_coe (hB.measurableSet n)).comp hξ.measurable
    have h2 : Measurable (fun ω : Ω ↦ ξ ω (B n) * (volume (B n))⁻¹) :=
      h.mul measurable_const
    simpa only [div_eq_mul_inv] using h2
  have hXmeas : ∀ n, Measurable (fun ω ↦ (ξ ω (B n) / volume (B n)).toReal) := fun n =>
    ENNReal.measurable_toReal.comp (hXmeas_enn n)
  have hXp_meas : ∀ n, Measurable (fun ω ↦ (ξ ω (B n) / volume (B n)).toReal ^ p) := fun n =>
    (Real.continuous_rpow_const hp0.le).measurable.comp (hXmeas n)
  have hZmeas_enn : Measurable (sampleIntensity ξ P) :=
    (measurable_sampleIntensity ξ P).mono (comap_jointInvariants_translate_le hξ.measurable) le_rfl
  have hZmeas : Measurable (fun ω ↦ (sampleIntensity ξ P ω).toReal) :=
    ENNReal.measurable_toReal.comp hZmeas_enn
  have hXlp : TendstoInLpENNReal (fun n ω ↦ ξ ω (B n) / volume (B n)) atTop
      (sampleIntensity ξ P) (ENNReal.ofReal p) P :=
    tendstoInLpENNReal_div_volume_sampleIntensity hξ hB hp1 ENNReal.ofReal_ne_top hξp
  obtain ⟨hXfin, _hZfin, hXmem, _hZmem, hXdiff⟩ :=
    (tendstoInLpENNReal_iff_toReal (P := P) (X := fun n ω ↦ ξ ω (B n) / volume (B n))
      (Z := sampleIntensity ξ P) (l := atTop) (p := ENNReal.ofReal p) hpq).mp hXlp
  have hXprob : TendstoInMeasure P (fun n ω ↦ (ξ ω (B n) / volume (B n)).toReal) atTop
      (fun ω ↦ (sampleIntensity ξ P ω).toReal) :=
    tendstoInMeasure_of_tendsto_eLpNorm hpq hXdiff
  have hXUI_abs : UniformIntegrable
      (fun n ω ↦ |(ξ ω (B n) / volume (B n)).toReal| ^ p) 1 P :=
    (tendsto_eLpNorm_sub_iff_uniformIntegrable_abs_rpow hp0 hXmeas hZmeas hXmem hXprob).1 hXdiff
  have hXUI : UniformIntegrable
      (fun n ω ↦ (ξ ω (B n) / volume (B n)).toReal ^ p) 1 P := by
    refine (uniformIntegrable_congr_ae
      (f := fun n ω ↦ |(ξ ω (B n) / volume (B n)).toReal| ^ p)
      (g := fun n ω ↦ (ξ ω (B n) / volume (B n)).toReal ^ p) ?_).mp hXUI_abs
    intro n
    filter_upwards with ω
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
  have hYfin : ∀ n, ∀ᵐ ω ∂P, ∫⁻ x, f n x ∂ξ ω < ∞ := by
    intro n
    filter_upwards [hXfin n] with ω hω
    exact lt_of_le_of_lt (hYle n ω) (ENNReal.mul_lt_top ENNReal.coe_lt_top hω)
  have hC_nonneg : 0 ≤ (c : ℝ) ^ p := Real.rpow_nonneg c.coe_nonneg p
  have hYle_real : ∀ n, ∀ᵐ ω ∂P,
      (∫⁻ x, f n x ∂ξ ω).toReal ^ p ≤ (c : ℝ) ^ p * (ξ ω (B n) / volume (B n)).toReal ^ p := by
    intro n
    filter_upwards [hYfin n, hXfin n] with ω hYω hXω
    have hle : (∫⁻ x, f n x ∂ξ ω).toReal ≤ (c : ℝ) * (ξ ω (B n) / volume (B n)).toReal := by
      have hfin_mul : ((c : ℝ≥0∞) * (ξ ω (B n) / volume (B n))) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top hXω.ne
      have h1 := ENNReal.toReal_mono hfin_mul (hYle n ω)
      simpa [ENNReal.toReal_mul] using h1
    calc (∫⁻ x, f n x ∂ξ ω).toReal ^ p
        ≤ ((c : ℝ) * (ξ ω (B n) / volume (B n)).toReal) ^ p :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hle hp0.le
      _ = (c : ℝ) ^ p * (ξ ω (B n) / volume (B n)).toReal ^ p :=
          Real.mul_rpow c.coe_nonneg ENNReal.toReal_nonneg
  have hXb := (Kallenberg.uniformIntegrable_iff_bounded_mean_small_sets hXp_meas).1 hXUI
  obtain ⟨hXsup, hXsmall⟩ := hXb
  have hYp_meas : ∀ n, Measurable (fun ω ↦ (∫⁻ x, f n x ∂ξ ω).toReal ^ p) := fun n =>
    (Real.continuous_rpow_const hp0.le).measurable.comp
      (ENNReal.measurable_toReal.comp
        ((Measure.measurable_lintegral (hf n).measurable.coe_nnreal_ennreal).comp hξ.measurable))
  have hYp_bound : (⨆ n, ∫⁻ ω, ENNReal.ofReal |(∫⁻ x, f n x ∂ξ ω).toReal ^ p| ∂P) < ∞ ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ A : Set Ω, MeasurableSet A → P A ≤ ENNReal.ofReal δ →
          ∀ n, (∫⁻ ω in A, ENNReal.ofReal |(∫⁻ x, f n x ∂ξ ω).toReal ^ p| ∂P) ≤
            ENNReal.ofReal ε := by
    have hdom_ae : ∀ n, ∀ᵐ ω ∂P,
        ENNReal.ofReal |(∫⁻ x, f n x ∂ξ ω).toReal ^ p| ≤
          ENNReal.ofReal ((c : ℝ) ^ p) *
            ENNReal.ofReal |(ξ ω (B n) / volume (B n)).toReal ^ p| := by
      intro n
      filter_upwards [hYle_real n] with ω hω
      rw [abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p),
        abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p)]
      calc ENNReal.ofReal ((∫⁻ x, f n x ∂ξ ω).toReal ^ p)
          ≤ ENNReal.ofReal ((c : ℝ) ^ p * (ξ ω (B n) / volume (B n)).toReal ^ p) :=
            ENNReal.ofReal_le_ofReal hω
        _ = ENNReal.ofReal ((c : ℝ) ^ p) *
            ENNReal.ofReal ((ξ ω (B n) / volume (B n)).toReal ^ p) :=
            ENNReal.ofReal_mul hC_nonneg
    have hint_le : ∀ n, ∫⁻ ω, ENNReal.ofReal |(∫⁻ x, f n x ∂ξ ω).toReal ^ p| ∂P ≤
        ENNReal.ofReal ((c : ℝ) ^ p) *
          ∫⁻ ω, ENNReal.ofReal |(ξ ω (B n) / volume (B n)).toReal ^ p| ∂P := by
      intro n
      calc ∫⁻ ω, ENNReal.ofReal |(∫⁻ x, f n x ∂ξ ω).toReal ^ p| ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal ((c : ℝ) ^ p) *
              ENNReal.ofReal |(ξ ω (B n) / volume (B n)).toReal ^ p| ∂P :=
            lintegral_mono_ae (hdom_ae n)
        _ = ENNReal.ofReal ((c : ℝ) ^ p) *
              ∫⁻ ω, ENNReal.ofReal |(ξ ω (B n) / volume (B n)).toReal ^ p| ∂P :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    refine ⟨?_, ?_⟩
    · have hsup_le : (⨆ n, ∫⁻ ω, ENNReal.ofReal |(∫⁻ x, f n x ∂ξ ω).toReal ^ p| ∂P) ≤
          ENNReal.ofReal ((c : ℝ) ^ p) *
            ⨆ n, ∫⁻ ω, ENNReal.ofReal |(ξ ω (B n) / volume (B n)).toReal ^ p| ∂P := by
        refine iSup_le fun n => ?_
        exact (hint_le n).trans (mul_le_mul_right
          (le_iSup (fun k ↦ ∫⁻ ω, ENNReal.ofReal |(ξ ω (B k) / volume (B k)).toReal ^ p| ∂P) n)
          (ENNReal.ofReal ((c : ℝ) ^ p)))
      exact lt_of_le_of_lt hsup_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hXsup)
    · intro ε hε
      let ε' : ℝ := ε / ((c : ℝ) ^ p + 1)
      have hden_pos : 0 < (c : ℝ) ^ p + 1 := by linarith [hC_nonneg]
      have hε' : 0 < ε' := div_pos hε hden_pos
      obtain ⟨δ, hδpos, hδ⟩ := hXsmall ε' hε'
      refine ⟨δ, hδpos, fun A hA hPA n => ?_⟩
      have hdom_A : ∀ᵐ ω ∂P.restrict A,
          ENNReal.ofReal |(∫⁻ x, f n x ∂ξ ω).toReal ^ p| ≤
            ENNReal.ofReal ((c : ℝ) ^ p) *
              ENNReal.ofReal |(ξ ω (B n) / volume (B n)).toReal ^ p| :=
        (hdom_ae n).filter_mono ae_restrict_le
      have h1 : ∫⁻ ω in A, ENNReal.ofReal |(∫⁻ x, f n x ∂ξ ω).toReal ^ p| ∂P ≤
          ∫⁻ ω in A, ENNReal.ofReal ((c : ℝ) ^ p) *
              ENNReal.ofReal |(ξ ω (B n) / volume (B n)).toReal ^ p| ∂P :=
        lintegral_mono_ae hdom_A
      have h2 : ∫⁻ ω in A, ENNReal.ofReal ((c : ℝ) ^ p) *
              ENNReal.ofReal |(ξ ω (B n) / volume (B n)).toReal ^ p| ∂P =
          ENNReal.ofReal ((c : ℝ) ^ p) *
            ∫⁻ ω in A, ENNReal.ofReal |(ξ ω (B n) / volume (B n)).toReal ^ p| ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have hmul_le : (c : ℝ) ^ p * ε' ≤ ε := by
        have h1' : (c : ℝ) ^ p ≤ (c : ℝ) ^ p + 1 := le_add_of_nonneg_right zero_le_one
        have h2' : (c : ℝ) ^ p / ((c : ℝ) ^ p + 1) ≤ 1 := (div_le_one hden_pos).2 h1'
        calc (c : ℝ) ^ p * ε' = ((c : ℝ) ^ p / ((c : ℝ) ^ p + 1)) * ε := by
              dsimp [ε']; ring
          _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h2' hε.le
          _ = ε := one_mul ε
      calc ∫⁻ ω in A, ENNReal.ofReal |(∫⁻ x, f n x ∂ξ ω).toReal ^ p| ∂P
          ≤ ∫⁻ ω in A, ENNReal.ofReal ((c : ℝ) ^ p) *
              ENNReal.ofReal |(ξ ω (B n) / volume (B n)).toReal ^ p| ∂P := h1
        _ = ENNReal.ofReal ((c : ℝ) ^ p) *
              ∫⁻ ω in A, ENNReal.ofReal |(ξ ω (B n) / volume (B n)).toReal ^ p| ∂P := h2
        _ ≤ ENNReal.ofReal ((c : ℝ) ^ p) * ENNReal.ofReal ε' :=
            mul_le_mul_right (hδ A hA hPA n) (ENNReal.ofReal ((c : ℝ) ^ p))
        _ = ENNReal.ofReal ((c : ℝ) ^ p * ε') :=
            (ENNReal.ofReal_mul hC_nonneg).symm
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hmul_le
  have hYUI : UniformIntegrable (fun n ω ↦ (∫⁻ x, f n x ∂ξ ω).toReal ^ p) 1 P :=
    (Kallenberg.uniformIntegrable_iff_bounded_mean_small_sets hYp_meas).2 hYp_bound
  exact (tendstoInLpENNReal_lintegral_sampleIntensity_iff_uniformIntegrable hξ hf hinv hp).2
    ⟨hYfin, hYUI⟩

end Kallenberg.Internal.ErgodicTheory
