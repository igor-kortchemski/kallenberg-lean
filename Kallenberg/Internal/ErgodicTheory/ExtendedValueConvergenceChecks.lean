/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.InformationEntropyLp
public import Kallenberg.Internal.LimitTheorems.LindebergFeller
public import Kallenberg.Internal.LimitTheorems.PoissonConvergence
public import Kallenberg.Internal.Measure.TotalVariation

/-! # Auxiliary results: Convergence in probability and in L^p for values in [0, ∞]

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ExtendedConvergence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

private lemma abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    intro a b ha hab
    have hfac : Real.exp (-a) * Real.exp (-(b - a)) = Real.exp (-b) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hnonneg_step : 0 ≤ 1 - Real.exp (-(b - a)) := by
      have hle : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hle_step : 1 - Real.exp (-(b - a)) ≤ b - a := by
      have h := Real.add_one_le_exp (-(b - a))
      linarith
    have hexp_le_one : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hprod_eq : Real.exp (-a) - Real.exp (-b) =
        Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [← hfac]
      ring
    have hprod_nonneg : 0 ≤ Real.exp (-a) - Real.exp (-b) := by
      rw [hprod_eq]
      exact mul_nonneg (Real.exp_pos _).le hnonneg_step
    rw [abs_of_nonneg hprod_nonneg, abs_of_nonpos (sub_nonpos.mpr hab), hprod_eq]
    calc Real.exp (-a) * (1 - Real.exp (-(b - a)))
        ≤ 1 * (1 - Real.exp (-(b - a))) := by
          gcongr
      _ = 1 - Real.exp (-(b - a)) := one_mul _
      _ ≤ b - a := hle_step
      _ = -(a - b) := by ring
  rcases le_total x y with hxy | hxy
  · exact key hx hxy
  · rw [abs_sub_comm (Real.exp (-x)), abs_sub_comm x y]
    exact key hy hxy

private lemma abs_expNeg_sub_expNeg_le {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    |ENNReal.expNeg a - ENNReal.expNeg b| ≤ |a.toReal - b.toReal| := by
  have ha' : ENNReal.expNeg a = Real.exp (-a.toReal) := by simp [ENNReal.expNeg, ha]
  have hb' : ENNReal.expNeg b = Real.exp (-b.toReal) := by simp [ENNReal.expNeg, hb]
  rw [ha', hb']
  exact abs_exp_neg_sub_exp_neg_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma expNeg_sub_ge_of_le_nat {a b : ℝ≥0∞} {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hb : b ≤ (N : ℝ≥0∞)) (hdist : ε ≤ |a.toReal - b.toReal|) :
    Real.exp (-(N : ℝ)) * (1 - Real.exp (-ε)) ≤
      |ENNReal.expNeg a - ENNReal.expNeg b| := by
  have hb_ne_top : b ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) hb
  have hb_toReal_le : b.toReal ≤ (N : ℝ) := by
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top N) hb
  have hb_expNeg : ENNReal.expNeg b = Real.exp (-b.toReal) := by
    simp [ENNReal.expNeg, hb_ne_top]
  have hz_nonneg_factor : 0 ≤ 1 - Real.exp (-ε) := by
    have hle : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hc_le_exp : Real.exp (-(N : ℝ)) * (1 - Real.exp (-ε)) ≤ Real.exp (-(N : ℝ)) := by
    have h1 : 1 - Real.exp (-ε) ≤ 1 := by
      linarith [Real.exp_pos (-ε)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le h1
  by_cases ha : a = ∞
  · rw [ha, ENNReal.expNeg_top, zero_sub, abs_neg, hb_expNeg, abs_of_pos (Real.exp_pos _)]
    have hz_ge : Real.exp (-(N : ℝ)) ≤ Real.exp (-b.toReal) :=
      Real.exp_le_exp.mpr (by linarith)
    exact hc_le_exp.trans hz_ge
  · have ha_expNeg : ENNReal.expNeg a = Real.exp (-a.toReal) := by
      simp [ENNReal.expNeg, ha]
    rw [ha_expNeg, hb_expNeg]
    by_cases h1 : b.toReal + ε ≤ a.toReal
    · have hlt : Real.exp (-a.toReal) ≤ Real.exp (-(b.toReal + ε)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hstep : Real.exp (-(b.toReal + ε)) =
          Real.exp (-b.toReal) * Real.exp (-ε) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hz_ge : Real.exp (-(N : ℝ)) ≤ Real.exp (-b.toReal) :=
        Real.exp_le_exp.mpr (by linarith)
      have hd : Real.exp (-a.toReal) ≤ Real.exp (-b.toReal) := by
        exact Real.exp_le_exp.mpr (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hd)]
      have hmain : Real.exp (-(N : ℝ)) * (1 - Real.exp (-ε)) ≤
          Real.exp (-b.toReal) - Real.exp (-a.toReal) := by
        have hlt' : Real.exp (-a.toReal) ≤ Real.exp (-b.toReal) * Real.exp (-ε) := by
          calc Real.exp (-a.toReal) ≤ Real.exp (-(b.toReal + ε)) := hlt
            _ = Real.exp (-b.toReal) * Real.exp (-ε) := hstep
        have hle : Real.exp (-(N : ℝ)) * (1 - Real.exp (-ε)) ≤
            Real.exp (-b.toReal) * (1 - Real.exp (-ε)) :=
          mul_le_mul_of_nonneg_right hz_ge hz_nonneg_factor
        nlinarith
      linarith
    · push Not at h1
      have hx_lt_z : a.toReal < b.toReal := by
        by_contra hge
        push Not at hge
        have habs : |a.toReal - b.toReal| = a.toReal - b.toReal :=
          abs_of_nonneg (sub_nonneg.mpr hge)
        linarith
      have hzx : ε ≤ b.toReal - a.toReal := by
        have habs : |a.toReal - b.toReal| = -(a.toReal - b.toReal) :=
          abs_of_nonpos (sub_nonpos.mpr hx_lt_z.le)
        linarith
      have hlt : Real.exp (-(b.toReal - ε)) ≤ Real.exp (-a.toReal) :=
        Real.exp_le_exp.mpr (by linarith)
      have hstep : Real.exp (-(b.toReal - ε)) =
          Real.exp (-b.toReal) * Real.exp ε := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hz_ge : Real.exp (-(N : ℝ)) ≤ Real.exp (-b.toReal) :=
        Real.exp_le_exp.mpr (by linarith)
      have hd : Real.exp (-b.toReal) ≤ Real.exp (-a.toReal) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hd)]
      have hfactor : 1 - Real.exp (-ε) ≤ Real.exp ε - 1 := by
        have h1ε : 1 ≤ Real.exp ε := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr hε.le
        have hmul : Real.exp (-ε) * (Real.exp ε - 1) = 1 - Real.exp (-ε) := by
          have h1' : Real.exp (-ε) * Real.exp ε = 1 := by
            rw [← Real.exp_add]
            have hzero : -ε + ε = 0 := by ring
            rw [hzero, Real.exp_zero]
          rw [mul_sub, h1', mul_one]
        nlinarith [Real.exp_pos (-ε), h1ε]
      have hprod : Real.exp (-(N : ℝ)) * (1 - Real.exp (-ε)) ≤
          Real.exp (-b.toReal) * (Real.exp ε - 1) := by
        have h1 : Real.exp (-(N : ℝ)) * (1 - Real.exp (-ε)) ≤
            Real.exp (-(N : ℝ)) * (Real.exp ε - 1) :=
          mul_le_mul_of_nonneg_left hfactor (Real.exp_pos _).le
        have h2 : Real.exp (-(N : ℝ)) * (Real.exp ε - 1) ≤
            Real.exp (-b.toReal) * (Real.exp ε - 1) :=
          mul_le_mul_of_nonneg_right hz_ge (by linarith [Real.exp_pos ε])
        exact h1.trans h2
      have hmain : Real.exp (-b.toReal) * (Real.exp ε - 1) ≤
          Real.exp (-a.toReal) - Real.exp (-b.toReal) := by
        have hlt' : Real.exp (-b.toReal) * Real.exp ε ≤ Real.exp (-a.toReal) := by
          calc Real.exp (-b.toReal) * Real.exp ε = Real.exp (-(b.toReal - ε)) := hstep.symm
            _ ≤ Real.exp (-a.toReal) := hlt
        nlinarith
      exact hprod.trans hmain

private lemma measure_eq_top_eq_zero_of_ae_lt_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : ∀ᵐ ω ∂P, f ω < ∞) : P {ω | f ω = ∞} = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp hf)
  intro ω hω
  simp [hω]

private lemma exists_nat_measure_lt_top_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P)
    (hZ' : ∀ᵐ ω ∂P, Z ω < ∞) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ N : ℕ, P {ω | (N : ℝ≥0∞) < Z ω} ≤ δ := by
  let Z' := hZ.mk Z
  have hZ'meas : Measurable Z' := hZ.measurable_mk
  have hZ'eq : Z =ᵐ[P] Z' := hZ.ae_eq_mk
  have hZ'fin : ∀ᵐ ω ∂P, Z' ω < ∞ := by
    filter_upwards [hZ'eq, hZ'] with ω hEq hlt
    simpa [hEq] using hlt
  have hZ'inf_null : P {ω | Z' ω = ∞} = 0 :=
    measure_eq_top_eq_zero_of_ae_lt_top hZ'fin
  have hinter : (⋂ n : ℕ, {ω | (n : ℝ≥0∞) < Z' ω}) = {ω | Z' ω = ∞} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
      exact (not_lt_of_ge (le_of_lt hn)) (h n)
    · intro h n
      rw [h]
      exact ENNReal.natCast_lt_top n
  have hlim : Tendsto (fun n : ℕ ↦ P {ω | (n : ℝ≥0∞) < Z' ω}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P)
      (s := fun n : ℕ ↦ {ω | (n : ℝ≥0∞) < Z' ω})
      (fun n ↦ (hZ'meas measurableSet_Ioi).nullMeasurableSet)
      (by
        intro m n hmn ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact lt_of_le_of_lt (by exact_mod_cast hmn) hω)
      ⟨0, measure_ne_top P _⟩
    rwa [hinter, hZ'inf_null] at h
  obtain ⟨N, hN'⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hlim δ hδ)
  have hmeas_eq : P {ω | (N : ℝ≥0∞) < Z ω} = P {ω | (N : ℝ≥0∞) < Z' ω} := by
    apply measure_congr
    filter_upwards [hZ'eq] with ω hEq
    simp [hEq]
  exact ⟨N, by rw [hmeas_eq]; exact hN' N le_rfl⟩

/-- A `[0, ∞]`-valued function in `L^p` is almost everywhere finite, if `p ≠ 0`. -/
theorem ae_lt_top_of_memLp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ≥0∞} {p : ℝ≥0∞} (hp : p ≠ 0) (hf : MemLp f p P) :
    ∀ᵐ ω ∂P, f ω < ∞ := by
  have hae : AEMeasurable f P := hf.aestronglyMeasurable.aemeasurable
  by_cases hp_top : p = ∞
  · subst hp_top
    have hfin : eLpNormEssSup f P < ∞ := by
      rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
      exact hf.eLpNorm_lt_top
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := P)] with ω hω
    simpa using lt_of_le_of_lt hω hfin
  · have hlint : ∫⁻ ω, f ω ^ p.toReal ∂P < ∞ := by
      have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp hp_top hf.eLpNorm_lt_top
      simpa using h
    have hpow_meas : AEMeasurable (fun ω ↦ f ω ^ p.toReal) P :=
      (ENNReal.continuous_rpow_const (y := p.toReal)).measurable.comp_aemeasurable' hae
    have hpow : ∀ᵐ ω ∂P, f ω ^ p.toReal < ∞ :=
      ae_lt_top' hpow_meas hlint.ne
    filter_upwards [hpow] with ω hω
    exact (ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hp hp_top)).mp hω

/-- An almost everywhere finite function with values in `[0, ∞]` is in `L^p` iff its real version
is. -/
theorem memLp_toReal_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ≥0∞} {p : ℝ≥0∞} (hfin : ∀ᵐ ω ∂P, f ω < ∞) :
    MemLp (fun ω ↦ (f ω).toReal) p P ↔ MemLp f p P := by
  have hfin_of : ∀ᵐ ω ∂P, ENNReal.ofReal (f ω).toReal = f ω :=
    hfin.mono fun ω hω => ENNReal.ofReal_toReal hω.ne
  constructor
  · intro h
    have hg_asm : AEStronglyMeasurable (fun ω ↦ (f ω).toReal) P := h.aestronglyMeasurable
    have hf_aemeas : AEMeasurable f P := by
      have hof : AEMeasurable (fun ω ↦ ENNReal.ofReal ((f ω).toReal)) P :=
        ENNReal.measurable_ofReal.comp_aemeasurable' hg_asm.aemeasurable
      exact hof.congr hfin_of
    have hf_asm : AEStronglyMeasurable f P := hf_aemeas.aestronglyMeasurable
    refine (memLp_congr_enorm hf_asm hg_asm ?_).mpr h
    filter_upwards [hfin_of] with ω hω
    rw [enorm_eq_self, Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact hω.symm
  · intro h
    have hf_asm : AEStronglyMeasurable f P := h.aestronglyMeasurable
    have hg_aemeas : AEMeasurable (fun ω ↦ (f ω).toReal) P :=
      ENNReal.measurable_toReal.comp_aemeasurable' hf_asm.aemeasurable
    have hg_asm : AEStronglyMeasurable (fun ω ↦ (f ω).toReal) P := hg_aemeas.aestronglyMeasurable
    refine (memLp_congr_enorm hf_asm hg_asm ?_).mp h
    filter_upwards [hfin_of] with ω hω
    rw [enorm_eq_self, Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact hω.symm

private lemma eLpNorm_ennreal_sub_eq_toReal_sub {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {a b : Ω → ℝ≥0∞} {p : ℝ≥0∞} (ha : ∀ᵐ ω ∂P, a ω < ∞) (hb : ∀ᵐ ω ∂P, b ω < ∞)
    (ha' : AEStronglyMeasurable a P) (hb' : AEStronglyMeasurable b P) :
    eLpNorm (fun ω ↦ (a ω - b ω) + (b ω - a ω)) p P =
      eLpNorm (fun ω ↦ (a ω).toReal - (b ω).toReal) p P := by
  have hae : AEMeasurable a P := ha'.aemeasurable
  have hbe : AEMeasurable b P := hb'.aemeasurable
  have h1 : AEStronglyMeasurable (fun ω ↦ (a ω - b ω) + (b ω - a ω)) P :=
    ((hae.sub hbe).add (hbe.sub hae)).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun ω ↦ (a ω).toReal - (b ω).toReal) P := by
    have ha_real : AEMeasurable (fun ω ↦ (a ω).toReal) P :=
      ENNReal.measurable_toReal.comp_aemeasurable' hae
    have hb_real : AEMeasurable (fun ω ↦ (b ω).toReal) P :=
      ENNReal.measurable_toReal.comp_aemeasurable' hbe
    exact (ha_real.sub hb_real).aestronglyMeasurable
  refine eLpNorm_congr_enorm_ae h1 h2 ?_
  filter_upwards [ha, hb] with ω hωa hωb
  rw [enorm_eq_self, Real.enorm_eq_ofReal_abs]
  exact add_tsub_add_tsub_eq_ofReal_abs_toReal_sub hωa.ne hωb.ne

private lemma lintegral_eq_restrict_support {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : S → ℝ≥0} (hf : MeasurableSet (Function.support f)) :
    ∫⁻ s, (f s : ℝ≥0∞) ∂μ =
      ∫⁻ s, (f s : ℝ≥0∞) ∂(μ.restrict (Function.support f)) := by
  have h := lintegral_indicator (μ := μ) hf (fun s ↦ (f s : ℝ≥0∞))
  rw [← h]
  congr 1
  funext s
  by_cases hs : f s = 0
  · have hnot : s ∉ Function.support f := by simpa [Function.mem_support] using hs
    simp [hnot, hs]
  · have hin : s ∈ Function.support f := by simpa [Function.mem_support] using hs
    simp [hin]

private lemma edist_expNeg_lintegral_le_mul_etvDist {S : Type*} [MeasurableSpace S]
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : S → ℝ≥0} {C : ℝ≥0} (hC : ∀ s, f s ≤ C) :
    edist (ENNReal.expNeg (∫⁻ s, f s ∂μ)) (ENNReal.expNeg (∫⁻ s, f s ∂ν)) ≤
      (C : ℝ≥0∞) * etvDist μ ν := by
  let a : ℝ≥0∞ := ∫⁻ s, (f s : ℝ≥0∞) ∂μ
  let b : ℝ≥0∞ := ∫⁻ s, (f s : ℝ≥0∞) ∂ν
  let δ : ℝ≥0∞ := etvDist μ ν
  have hM : ∀ s, (f s : ℝ≥0∞) ≤ (C : ℝ≥0∞) := fun s => ENNReal.coe_le_coe.mpr (hC s)
  have h_le_ab : a ≤ b + (C : ℝ≥0∞) * δ := by
    simpa [a, b, δ] using
      Kallenberg.Internal.Measure.setLIntegral_le_add_mul_etvDist
        (α := μ) (β := ν) (h := fun s ↦ (f s : ℝ≥0∞)) (M := C) hM Set.univ
  have h_le_ba : b ≤ a + (C : ℝ≥0∞) * δ := by
    have h := Kallenberg.Internal.Measure.setLIntegral_le_add_mul_etvDist
      (α := ν) (β := μ) (h := fun s ↦ (f s : ℝ≥0∞)) (M := C) hM Set.univ
    rw [etvDist_comm] at h
    simpa [a, b, δ] using h
  have ha_lt : a < ∞ := by
    have ha_le : a ≤ (C : ℝ≥0∞) * μ Set.univ := by
      calc a ≤ ∫⁻ s, (C : ℝ≥0∞) ∂μ := lintegral_mono fun s => hM s
        _ = (C : ℝ≥0∞) * μ Set.univ := lintegral_const _
    exact ha_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ _))
  have hb_lt : b < ∞ := by
    have hb_le : b ≤ (C : ℝ≥0∞) * ν Set.univ := by
      calc b ≤ ∫⁻ s, (C : ℝ≥0∞) ∂ν := lintegral_mono fun s => hM s
        _ = (C : ℝ≥0∞) * ν Set.univ := lintegral_const _
    exact hb_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν _))
  have ha_ne : a ≠ ∞ := ha_lt.ne
  have hb_ne : b ≠ ∞ := hb_lt.ne
  have hδ_ne : δ ≠ ∞ := etvDist_ne_top_iff.mpr ⟨‹IsFiniteMeasure μ›, ‹IsFiniteMeasure ν›⟩
  have hCδ_ne : (C : ℝ≥0∞) * δ ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hδ_ne
  have h_abs_le : |a.toReal - b.toReal| ≤ (C : ℝ) * δ.toReal := by
    rcases le_total b a with hba | hab
    · have hsub_le : a - b ≤ (C : ℝ≥0∞) * δ :=
        tsub_le_iff_right.mpr (by rw [add_comm]; exact h_le_ab)
      have hto := ENNReal.toReal_mono hCδ_ne hsub_le
      have hsub_real : (a - b).toReal = a.toReal - b.toReal :=
        ENNReal.toReal_sub_of_le hba ha_ne
      have hba_real : b.toReal ≤ a.toReal := ENNReal.toReal_mono ha_ne hba
      have hCδ_toReal : ((C : ℝ≥0∞) * δ).toReal = (C : ℝ) * δ.toReal := by
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
      rw [abs_of_nonneg (sub_nonneg.mpr hba_real), ← hsub_real]
      exact hto.trans_eq hCδ_toReal
    · have hsub_le : b - a ≤ (C : ℝ≥0∞) * δ :=
        tsub_le_iff_right.mpr (by rw [add_comm]; exact h_le_ba)
      have hto := ENNReal.toReal_mono hCδ_ne hsub_le
      have hsub_real : (b - a).toReal = b.toReal - a.toReal :=
        ENNReal.toReal_sub_of_le hab hb_ne
      have hab_real : a.toReal ≤ b.toReal := ENNReal.toReal_mono hb_ne hab
      have hCδ_toReal : ((C : ℝ≥0∞) * δ).toReal = (C : ℝ) * δ.toReal := by
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab_real), ← hsub_real]
      exact hto.trans_eq hCδ_toReal
  calc edist (ENNReal.expNeg a) (ENNReal.expNeg b)
      = ENNReal.ofReal |ENNReal.expNeg a - ENNReal.expNeg b| := by
        rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal |a.toReal - b.toReal| :=
        ENNReal.ofReal_le_ofReal (abs_expNeg_sub_expNeg_le ha_ne hb_ne)
    _ ≤ ENNReal.ofReal ((C : ℝ) * δ.toReal) := ENNReal.ofReal_le_ofReal h_abs_le
    _ = (C : ℝ≥0∞) * δ := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_toReal hδ_ne]

private lemma tendstoInMeasureENNReal_of_tendstoInMeasure_toReal {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*} {l : Filter ι}
    {X : ι → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    (hX' : ∀ i, ∀ᵐ ω ∂P, X i ω < ∞) (hZ' : ∀ᵐ ω ∂P, Z ω < ∞)
    (h : TendstoInMeasure P (fun i ω ↦ (X i ω).toReal) l fun ω ↦ (Z ω).toReal) :
    TendstoInMeasureENNReal X l Z P := by
  rw [TendstoInMeasureENNReal, tendstoInMeasure_iff_dist]
  rw [tendstoInMeasure_iff_dist] at h
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hε)
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [] with i
  have hN : P ({ω | X i ω = ∞} ∪ {ω | Z ω = ∞}) = 0 :=
    measure_union_null (measure_eq_top_eq_zero_of_ae_lt_top (hX' i))
      (measure_eq_top_eq_zero_of_ae_lt_top hZ')
  have hsub : {ω | ε ≤ dist (ENNReal.expNeg (X i ω)) (ENNReal.expNeg (Z ω))} ⊆
      {ω | ε ≤ dist ((X i ω).toReal) ((Z ω).toReal)} ∪
        ({ω | X i ω = ∞} ∪ {ω | Z ω = ∞}) := by
    intro ω hω
    by_cases hXi : X i ω = ∞
    · exact Or.inr (Or.inl hXi)
    by_cases hZi : Z ω = ∞
    · exact Or.inr (Or.inr hZi)
    left
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.dist_eq] at hω ⊢
    exact hω.trans (abs_expNeg_sub_expNeg_le hXi hZi)
  calc P {ω | ε ≤ dist (ENNReal.expNeg (X i ω)) (ENNReal.expNeg (Z ω))}
      ≤ P ({ω | ε ≤ dist ((X i ω).toReal) ((Z ω).toReal)} ∪
          ({ω | X i ω = ∞} ∪ {ω | Z ω = ∞})) := measure_mono hsub
    _ ≤ P {ω | ε ≤ dist ((X i ω).toReal) ((Z ω).toReal)} +
          P ({ω | X i ω = ∞} ∪ {ω | Z ω = ∞}) := measure_union_le _ _
    _ = P {ω | ε ≤ dist ((X i ω).toReal) ((Z ω).toReal)} := by rw [hN, add_zero]

private lemma expNeg_mul_eq_rpow {c : ℝ≥0∞} (hc : c ≠ ∞) (x : ℝ≥0∞) :
    ENNReal.expNeg (c * x) = (ENNReal.expNeg x) ^ c.toReal := by
  by_cases hc0 : c = 0
  · subst hc0
    simp [ENNReal.expNeg, Real.rpow_zero]
  · have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
    by_cases hx : x = ∞
    · subst hx
      rw [ENNReal.mul_top hc0, ENNReal.expNeg_top, Real.zero_rpow hcpos.ne']
    · have hcx_ne : c * x ≠ ∞ := ENNReal.mul_ne_top hc hx
      have hx_ne : x ≠ ∞ := hx
      rw [show ENNReal.expNeg (c * x) = Real.exp (-(c * x).toReal) by
            simp [ENNReal.expNeg, hcx_ne],
          show ENNReal.expNeg x = Real.exp (-x.toReal) by simp [ENNReal.expNeg, hx_ne],
          ENNReal.toReal_mul, ← Real.exp_mul]
      congr 1
      ring

private lemma tendstoInMeasure_comp_of_uniformContinuousOn {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*} {l : Filter ι}
    {f : ι → Ω → ℝ} {g : Ω → ℝ} (hf : TendstoInMeasure P f l g) {s : Set ℝ}
    (hfs : ∀ i ω, f i ω ∈ s) (hgs : ∀ ω, g ω ∈ s) {φ : ℝ → ℝ}
    (hφ : UniformContinuousOn φ s) :
    TendstoInMeasure P (fun i ω ↦ φ (f i ω)) l (fun ω ↦ φ (g ω)) := by
  rw [tendstoInMeasure_iff_dist] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := Metric.uniformContinuousOn_iff.mp hφ ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hf δ hδ)
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun i ↦ ?_)
  refine measure_mono ?_
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hnot
  push Not at hnot
  exact not_le_of_gt (hbound (f i ω) (hfs i ω) (g ω) (hgs ω) (by simpa [Real.dist_eq] using hnot)) hω

private lemma tendstoInMeasure_expNeg_rpow {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ι : Type*} {l : Filter ι} {X : ι → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    (c : ℝ≥0∞) (h : TendstoInMeasureENNReal X l Z P) :
    TendstoInMeasure P (fun i ω ↦ (ENNReal.expNeg (X i ω)) ^ c.toReal) l
      (fun ω ↦ (ENNReal.expNeg (Z ω)) ^ c.toReal) := by
  rw [TendstoInMeasureENNReal] at h
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ c.toReal) (Set.Icc 0 1) :=
    (Real.continuous_rpow_const (by exact ENNReal.toReal_nonneg)).continuousOn
  have hunif : UniformContinuousOn (fun y : ℝ ↦ y ^ c.toReal) (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont
  exact tendstoInMeasure_comp_of_uniformContinuousOn
    (f := fun i ω ↦ ENNReal.expNeg (X i ω)) (g := fun ω ↦ ENNReal.expNeg (Z ω))
    (s := Set.Icc 0 1) (φ := fun y : ℝ ↦ y ^ c.toReal) h
    (fun i ω ↦ ENNReal.expNeg_mem_Icc _) (fun ω ↦ ENNReal.expNeg_mem_Icc _) hunif

/-- Convergence in probability for variables with values in `[0, ∞]` is preserved by multiplication
by a finite constant. -/
theorem tendstoInMeasureENNReal_const_mul {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ι : Type*} {l : Filter ι} {X : ι → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    {c : ℝ≥0∞} (h : TendstoInMeasureENNReal X l Z P) (hc : c < ∞) :
    TendstoInMeasureENNReal (fun i ω ↦ c * X i ω) l (fun ω ↦ c * Z ω) P := by
  have hc_ne : c ≠ ∞ := hc.ne
  rw [TendstoInMeasureENNReal]
  have h' := tendstoInMeasure_expNeg_rpow c h
  have hleft : ∀ᶠ i in l, (fun ω ↦ (ENNReal.expNeg (X i ω)) ^ c.toReal) =ᵐ[P]
      (fun ω ↦ ENNReal.expNeg (c * X i ω)) := Eventually.of_forall fun i ↦
    Eventually.of_forall fun ω ↦ (expNeg_mul_eq_rpow hc_ne (X i ω)).symm
  have hright : (fun ω ↦ (ENNReal.expNeg (Z ω)) ^ c.toReal) =ᵐ[P]
      (fun ω ↦ ENNReal.expNeg (c * Z ω)) := Eventually.of_forall fun ω ↦
    (expNeg_mul_eq_rpow hc_ne (Z ω)).symm
  exact h'.congr' hleft hright

section ChecksConvergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Check of `TendstoInMeasureENNReal`: a sequence converges in probability iff
every subsequence has a further subsequence that converges almost surely, for the topology of
`[0, ∞]`. -/
theorem tendstoInMeasureENNReal_iff_forall_exists_subseq {X : ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z P) :
    TendstoInMeasureENNReal X atTop Z P ↔ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (φ (ψ n)) ω) atTop (𝓝 (Z ω)) := by
  have _ := hZ
  have hmeas : ∀ n, AEStronglyMeasurable (fun ω ↦ ENNReal.expNeg (X n ω)) P := fun n ↦
    (Kallenberg.Internal.LimitTheorems.Lind.continuous_expNeg.measurable.comp_aemeasurable'
      (hX n)).aestronglyMeasurable
  rw [TendstoInMeasureENNReal, exists_seq_tendstoInMeasure_atTop_iff hmeas]
  simp_rw [ENNReal.tendsto_expNeg_iff]

/-- Check of `TendstoInMeasureENNReal`: for almost surely finite variables it is
the usual convergence in probability. -/
theorem tendstoInMeasureENNReal_iff_toReal {ι : Type*} {l : Filter ι} {X : ι → Ω → ℝ≥0∞}
    {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P) (hX' : ∀ i, ∀ᵐ ω ∂P, X i ω < ∞)
    (hZ' : ∀ᵐ ω ∂P, Z ω < ∞) :
    TendstoInMeasureENNReal X l Z P ↔
      TendstoInMeasure P (fun i ω ↦ (X i ω).toReal) l fun ω ↦ (Z ω).toReal := by
  rw [TendstoInMeasureENNReal, tendstoInMeasure_iff_dist, tendstoInMeasure_iff_dist]
  constructor
  · intro h ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_measure_lt_top_le hZ hZ' (ENNReal.half_pos hδ.ne')
    let c : ℝ := Real.exp (-(N : ℝ)) * (1 - Real.exp (-ε))
    have hc : 0 < c := by
      have h1 : 0 < 1 - Real.exp (-ε) := by
        have hle : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      exact mul_pos (Real.exp_pos _) h1
    have hE := ENNReal.tendsto_nhds_zero.mp (h c hc) (δ / 2) (ENNReal.half_pos hδ.ne')
    filter_upwards [hE] with i hEi
    have hsub : {ω | ε ≤ dist ((X i ω).toReal) ((Z ω).toReal)} ⊆
        {ω | c ≤ dist (ENNReal.expNeg (X i ω)) (ENNReal.expNeg (Z ω))} ∪
          {ω | (N : ℝ≥0∞) < Z ω} := by
      intro ω hω
      by_cases hNz : (N : ℝ≥0∞) < Z ω
      · exact Or.inr hNz
      · left
        have hb : Z ω ≤ (N : ℝ≥0∞) := le_of_not_gt hNz
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [Real.dist_eq] at hω ⊢
        exact expNeg_sub_ge_of_le_nat hε hb hω
    calc P {ω | ε ≤ dist ((X i ω).toReal) ((Z ω).toReal)}
        ≤ P ({ω | c ≤ dist (ENNReal.expNeg (X i ω)) (ENNReal.expNeg (Z ω))} ∪
            {ω | (N : ℝ≥0∞) < Z ω}) := measure_mono hsub
      _ ≤ P {ω | c ≤ dist (ENNReal.expNeg (X i ω)) (ENNReal.expNeg (Z ω))} +
            P {ω | (N : ℝ≥0∞) < Z ω} := measure_union_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hEi hN
      _ = δ := ENNReal.add_halves δ
  · intro h
    have hreal : TendstoInMeasure P (fun i ω ↦ (X i ω).toReal) l fun ω ↦ (Z ω).toReal :=
      tendstoInMeasure_iff_dist.mpr h
    exact tendstoInMeasure_iff_dist.mp
      (tendstoInMeasureENNReal_of_tendstoInMeasure_toReal hX' hZ' hreal)

omit [IsProbabilityMeasure P] in
/-- Check of `TendstoInLpENNReal`: it is the usual convergence in `L^p` of real
variables, together with the almost sure finiteness. -/
theorem tendstoInLpENNReal_iff_toReal {ι : Type*} {l : Filter ι} {X : ι → Ω → ℝ≥0∞}
    {Z : Ω → ℝ≥0∞} {p : ℝ≥0∞} (hp : p ≠ 0) :
    TendstoInLpENNReal X l Z p P ↔
      (∀ i, ∀ᵐ ω ∂P, X i ω < ∞) ∧ (∀ᵐ ω ∂P, Z ω < ∞) ∧
        (∀ i, MemLp (fun ω ↦ (X i ω).toReal) p P) ∧
        MemLp (fun ω ↦ (Z ω).toReal) p P ∧
        Tendsto (fun i ↦ eLpNorm (fun ω ↦ (X i ω).toReal - (Z ω).toReal) p P) l (𝓝 0) := by
  constructor
  · intro h
    have hXfin : ∀ i, ∀ᵐ ω ∂P, X i ω < ∞ := fun i =>
      ae_lt_top_of_memLp hp (h.memLp i)
    have hZfin : ∀ᵐ ω ∂P, Z ω < ∞ := ae_lt_top_of_memLp hp h.memLp_limit
    refine ⟨hXfin, hZfin, ?_, ?_, ?_⟩
    · intro i
      exact (memLp_toReal_iff (hXfin i)).mpr (h.memLp i)
    · exact (memLp_toReal_iff hZfin).mpr h.memLp_limit
    · have heq : ∀ i, eLpNorm (fun ω ↦ (X i ω - Z ω) + (Z ω - X i ω)) p P =
          eLpNorm (fun ω ↦ (X i ω).toReal - (Z ω).toReal) p P := fun i =>
        eLpNorm_ennreal_sub_eq_toReal_sub (hXfin i) hZfin
          (h.memLp i).aestronglyMeasurable h.memLp_limit.aestronglyMeasurable
      exact Filter.Tendsto.congr' (Eventually.of_forall fun i => heq i) h.tendsto
  · rintro ⟨hXfin, hZfin, hXlp, hZlp, hdist⟩
    have hXmem : ∀ i, MemLp (X i) p P := fun i =>
      (memLp_toReal_iff (hXfin i)).mp (hXlp i)
    have hZmem : MemLp Z p P := (memLp_toReal_iff hZfin).mp hZlp
    refine ⟨hp, hXmem, hZmem, ?_⟩
    have heq : ∀ i, eLpNorm (fun ω ↦ (X i ω - Z ω) + (Z ω - X i ω)) p P =
        eLpNorm (fun ω ↦ (X i ω).toReal - (Z ω).toReal) p P := fun i =>
      eLpNorm_ennreal_sub_eq_toReal_sub (hXfin i) hZfin
        (hXmem i).aestronglyMeasurable hZmem.aestronglyMeasurable
    exact Filter.Tendsto.congr' (Eventually.of_forall fun i => (heq i).symm) hdist

/-- Check of `TendstoInLpENNReal`: convergence in `L^p` implies convergence in
probability for variables with values in `[0, ∞]`. -/
theorem tendstoInMeasureENNReal_of_tendstoInLpENNReal {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ι : Type*} {l : Filter ι} {X : ι → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    {p : ℝ≥0∞} (hp : p ≠ 0) (h : TendstoInLpENNReal X l Z p P) :
    TendstoInMeasureENNReal X l Z P := by
  obtain ⟨hXfin, hZfin, _, _, hdist⟩ := (tendstoInLpENNReal_iff_toReal (P := P) hp).mp h
  have hreal : TendstoInMeasure P (fun i ω ↦ (X i ω).toReal) l fun ω ↦ (Z ω).toReal :=
    tendstoInMeasure_of_tendsto_eLpNorm hp hdist
  exact tendstoInMeasureENNReal_of_tendstoInMeasure_toReal hXfin hZfin hreal

omit [IsProbabilityMeasure P] in
/-- Check of `TendstoInMeasureVague`: local convergence in total variation, in
probability, implies vague convergence in probability. -/
theorem tendstoInMeasureVague_of_tendstoInMeasureLocalTotalVariation {ι S : Type*} {l : Filter ι}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] [Bornology S]
    {η : ι → Ω → Measure S} {θ : Ω → Measure S}
    (h : TendstoInMeasureLocalTotalVariation η l θ P) :
    TendstoInMeasureVague η l θ P := by
  intro f hf
  let D : Set S := Function.support f
  have hDmeas : MeasurableSet D := hf.continuous.isOpen_support.measurableSet
  have hDbounded : Bornology.IsBounded D := hf.isBounded_support
  obtain ⟨C, hC⟩ := hf.exists_le
  rw [TendstoInMeasureENNReal, tendstoInMeasure_iff_dist]
  intro ε hε
  have hC1_lt : (C : ℝ≥0∞) + 1 < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.one_lt_top⟩
  have hε' : 0 < ENNReal.ofReal ε / ((C : ℝ≥0∞) + 1) :=
    ENNReal.div_pos (ENNReal.ofReal_pos.mpr hε).ne' hC1_lt.ne
  have hlim := h D hDmeas hDbounded (ENNReal.ofReal ε / ((C : ℝ≥0∞) + 1)) hε'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun i ↦ ?_)
  refine measure_mono ?_
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [Real.dist_eq] at hω
  have ha_eq : ∫⁻ s, (f s : ℝ≥0∞) ∂η i ω =
      ∫⁻ s, (f s : ℝ≥0∞) ∂((η i ω).restrict D) :=
    lintegral_eq_restrict_support (μ := η i ω) hDmeas
  have hb_eq : ∫⁻ s, (f s : ℝ≥0∞) ∂θ ω =
      ∫⁻ s, (f s : ℝ≥0∞) ∂((θ ω).restrict D) :=
    lintegral_eq_restrict_support (μ := θ ω) hDmeas
  rw [ha_eq, hb_eq] at hω
  let μω : Measure S := (η i ω).restrict D
  let νω : Measure S := (θ ω).restrict D
  let δ : ℝ≥0∞ := etvDist μω νω
  change ENNReal.ofReal ε / ((C : ℝ≥0∞) + 1) ≤ δ
  by_cases hfin : δ < ∞
  · have hpair : IsFiniteMeasure μω ∧ IsFiniteMeasure νω :=
      etvDist_ne_top_iff.mp hfin.ne
    have : IsFiniteMeasure μω := hpair.1
    have : IsFiniteMeasure νω := hpair.2
    have hbound := edist_expNeg_lintegral_le_mul_etvDist (μ := μω) (ν := νω)
      (f := f) (C := C) hC
    have hεle : ENNReal.ofReal ε ≤ edist
        (ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂μω))
        (ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂νω)) := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hω
    have hle : ENNReal.ofReal ε ≤ δ * ((C : ℝ≥0∞) + 1) := by
      calc ENNReal.ofReal ε ≤ (C : ℝ≥0∞) * δ := hεle.trans hbound
        _ = δ * (C : ℝ≥0∞) := mul_comm _ _
        _ ≤ δ * ((C : ℝ≥0∞) + 1) := by gcongr; exact le_add_right le_rfl
    exact ENNReal.div_le_of_le_mul hle
  · have hδ : δ = ∞ := le_antisymm le_top (not_lt.mp hfin)
    rw [hδ]
    exact le_top

end ChecksConvergence

end Kallenberg.Internal.ErgodicTheory
