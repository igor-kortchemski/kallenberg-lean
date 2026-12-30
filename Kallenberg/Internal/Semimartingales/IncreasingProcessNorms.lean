/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Semimartingales.LeftLimitProcesses
public import Kallenberg.Internal.Semimartingales.RationalTimes
public import Kallenberg.Compensator.RandomMeasures
public import Kallenberg.Internal.PointProcesses.GoodVersionAndMassProcess
public import Kallenberg.Internal.BrownianCalculus.TerminalCompensator

/-! # The `L^p` norm of the terminal value of an increasing process

If the increments after `t` of an adapted increasing process `A`, and its jumps, are dominated in
conditional mean by a variable `ζ`, then the `L^p` norm of the terminal value of `A` is bounded by
that of `ζ`, for each `p ≥ 1`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-- For a nondecreasing process, the terminal value of the left-limit process is the same. -/
private lemma terminalValue_leftLimProcess_eq {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hA : Monotone fun t => A t ω) :
    terminalValue (leftLimProcess A) ω = terminalValue A ω := by
  unfold terminalValue leftLimProcess
  apply le_antisymm
  · refine iSup_le fun t => ?_
    exact (ENNReal.ofReal_le_ofReal (hA.leftLim_le le_rfl)).trans
      (le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t)
  · refine iSup_le fun t => ?_
    have hle : A t ω ≤ Function.leftLim (fun s => A s ω) (t + 1) :=
      hA.le_leftLim (lt_add_one t)
    exact (ENNReal.ofReal_le_ofReal hle).trans
      (le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (Function.leftLim (fun u => A u ω) s)) (t + 1))

/-- A function almost everywhere equal to a strongly measurable function is strongly measurable
for a complete filtration. -/
private theorem stronglyMeasurable_of_ae_eq_of_complete {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P) {f g : Ω → ℝ} {t : ℝ≥0}
    (hf : StronglyMeasurable[𝓕 t] f) (h : f =ᵐ[P] g) : StronglyMeasurable[𝓕 t] g := by
  refine Measurable.stronglyMeasurable fun B hB => ?_
  have h1 : MeasurableSet[𝓕 t] {ω | f ω ≠ g ω} := h𝓕.measurableSet_of_null t _ (ae_iff.1 h)
  have h2 : MeasurableSet[𝓕 t] (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) :=
    h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right (ae_iff.1 h))
  have h3 : g ⁻¹' B = (f ⁻¹' B \ {ω | f ω ≠ g ω}) ∪ (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    by_cases hω : f ω = g ω <;> simp [hω]
  rw [h3]
  exact ((hf.measurable hB).diff h1).union h2

/-- For a complete filtration, an almost everywhere inequality between two integrable functions
measurable for `𝓕 t` follows from inequalities of their integrals over all `𝓕 t`-measurable sets. -/
private lemma ae_le_of_forall_setIntegral_le_of_complete {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P)
    (t : ℝ≥0) {f g : Ω → ℝ}
    (hf : ∃ f0 : Ω → ℝ, Measurable[𝓕 t] f0 ∧ f =ᵐ[P] f0)
    (hg : ∃ g0 : Ω → ℝ, Measurable[𝓕 t] g0 ∧ g =ᵐ[P] g0)
    (hfi : Integrable f P) (hgi : Integrable g P)
    (h : ∀ s, MeasurableSet[𝓕 t] s → ∫ x in s, f x ∂P ≤ ∫ x in s, g x ∂P) :
    f ≤ᵐ[P] g := by
  obtain ⟨f0, hf0, hff0⟩ := hf
  obtain ⟨g0, hg0, hgg0⟩ := hg
  have hfm : StronglyMeasurable[𝓕 t] f :=
    stronglyMeasurable_of_ae_eq_of_complete h𝓕 hf0.stronglyMeasurable hff0.symm
  have hgm : StronglyMeasurable[𝓕 t] g :=
    stronglyMeasurable_of_ae_eq_of_complete h𝓕 hg0.stronglyMeasurable hgg0.symm
  let s : Set Ω := {ω | g ω < f ω}
  have hs : MeasurableSet[𝓕 t] s := measurableSet_lt hgm.measurable hfm.measurable
  have hle0 : ∫ x in s, (f x - g x) ∂P ≤ 0 := by
    have h1 := h s hs
    rw [integral_sub hfi.integrableOn hgi.integrableOn] at *
    linarith
  have hzero : P s = 0 := by
    by_contra hne
    have hposP : 0 < P s := pos_iff_ne_zero.mpr hne
    have hnn : 0 ≤ᵐ[P.restrict s] fun x => f x - g x := by
      change ∀ᵐ x ∂(P.restrict s), 0 ≤ f x - g x
      rw [ae_restrict_iff' (𝓕.le t _ hs)]
      filter_upwards with x hx using sub_nonneg.2 (le_of_lt hx)
    have hpos : 0 < ∫ x in s, (f x - g x) ∂P := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (hfi.sub hgi).integrableOn]
      have hsub : s ⊆ Function.support (fun x => f x - g x) := fun x hx =>
        sub_ne_zero.2 (ne_of_gt hx)
      exact lt_of_lt_of_le hposP (measure_mono fun x hx => ⟨hsub hx, hx⟩)
    linarith
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with ω hω
  exact not_lt.mp hω

/-- Proposition 10.20 applied to a left-continuous increasing process, with the condition checked
from an integral inequality on `𝓕 t`-measurable sets and a bound on the jumps of the process. -/
theorem eLpNorm_terminalValue_le_of_setIntegral_le {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {c₁ : ℝ≥0} (hc₁pos : 0 < c₁)
    {A : ℝ≥0 → Ω → ℝ} (hAad : Adapted 𝓕 A)
    (hAmono : ∀ ω, Monotone fun t => A t ω)
    (hArc : ∀ ω, IsRightContinuous fun t => A t ω)
    (hA0 : ∀ᵐ ω ∂P, A 0 ω = 0)
    (hAnonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ A t ω)
    (hint : HasIntegrableLimit P A)
    {ζ : Ω → ℝ} (hζnonneg : 0 ≤ᵐ[P] ζ) (hζint : Integrable ζ P)
    {B : ℝ≥0 → Ω → ℝ} (hBad : ∀ t, Measurable[𝓕 t] (B t))
    (hBrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => B t ω)
    (hBnonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ B t ω)
    (hBleζ : ∀ᵐ ω ∂P, ∀ t, B t ω ≤ ζ ω)
    (hjump : ∀ᵐ ω ∂P, ∀ t, A t ω - leftLimProcess A t ω ≤ B t ω)
    (hcond : ∀ t : ℝ≥0, ∀ s : Set Ω, MeasurableSet[𝓕 t] s →
      ∫ x in s, ((terminalValue A x).toReal - A t x) ∂P ≤ (c₁ : ℝ) * ∫ x in s, ζ x ∂P)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (terminalValue A) p P ≤ p * eLpNorm (fun ω => ((c₁ : ℝ) + 1) * ζ ω) p P := by
  classical
  have hTVmeas : Measurable (terminalValue A) :=
    Kallenberg.Internal.BrownianCalculus.measurable_terminalValue hAmono fun t => (hAad t).mono (𝓕.le t) le_rfl
  have hfinTV : ∀ᵐ ω ∂P, terminalValue A ω ≠ ∞ :=
    (ae_lt_top hTVmeas hint.ne).mono fun ω hω => ne_of_lt hω
  let a : Ω → ℝ := fun ω => (terminalValue A ω).toReal
  have ha_int : Integrable a P :=
    integrable_toReal_of_lintegral_ne_top hTVmeas.aemeasurable hint.ne
  have hAt_int (t : ℝ≥0) : Integrable (A t) P := by
    have hAt_meas : Measurable (A t) := (hAad t).mono (𝓕.le t) le_rfl
    refine ha_int.mono' hAt_meas.aestronglyMeasurable ?_
    filter_upwards [hfinTV, hAnonneg] with ω hfin hnn
    have h1 : ENNReal.ofReal (A t ω) ≤ terminalValue A ω :=
      le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
    have h2 : ENNReal.ofReal (A t ω) ≤ ENNReal.ofReal (a ω) := by
      simpa [a, ENNReal.ofReal_toReal hfin] using h1
    have h3 := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn t)]
    exact h3
  have hcond_t (t : ℝ≥0) : ∀ᵐ ω ∂P,
      P[a | 𝓕 t] ω - A t ω ≤ (c₁ : ℝ) * P[ζ | 𝓕 t] ω := by
    let f : Ω → ℝ := fun ω => P[a | 𝓕 t] ω - A t ω
    let g : Ω → ℝ := fun ω => (c₁ : ℝ) * P[ζ | 𝓕 t] ω
    have hfm : StronglyMeasurable[𝓕 t] f :=
      stronglyMeasurable_condExp.sub (hAad t).stronglyMeasurable
    have hgm : StronglyMeasurable[𝓕 t] g :=
      (stronglyMeasurable_const.mul stronglyMeasurable_condExp)
    have hfint : Integrable f P := (integrable_condExp).sub (hAt_int t)
    have hgint : Integrable g P := (integrable_condExp).const_mul (c₁ : ℝ)
    have hset : ∀ s, MeasurableSet[𝓕 t] s → ∫ x in s, f x ∂P ≤ ∫ x in s, g x ∂P := by
      intro s hs
      have h1 : ∫ x in s, P[a | 𝓕 t] x ∂P = ∫ x in s, a x ∂P :=
        setIntegral_condExp (𝓕.le t) ha_int hs
      have h2 : ∫ x in s, P[ζ | 𝓕 t] x ∂P = ∫ x in s, ζ x ∂P :=
        setIntegral_condExp (𝓕.le t) hζint hs
      have h3 : ∫ x in s, f x ∂P = ∫ x in s, a x ∂P - ∫ x in s, A t x ∂P := by
        simp only [f]
        rw [integral_sub integrable_condExp.integrableOn (hAt_int t).integrableOn, h1]
      have h4 : ∫ x in s, g x ∂P = (c₁ : ℝ) * ∫ x in s, ζ x ∂P := by
        simp only [g]
        rw [integral_const_mul, h2]
      rw [h3, h4]
      have h5 := hcond t s hs
      have h6 : ∫ x in s, (a x - A t x) ∂P = ∫ x in s, a x ∂P - ∫ x in s, A t x ∂P :=
        integral_sub ha_int.integrableOn (hAt_int t).integrableOn
      rw [h6] at h5
      exact h5
    exact ae_le_of_forall_setIntegral_le_of_complete h𝓕 t
      ⟨f, hfm.measurable, Filter.Eventually.of_forall fun _ => rfl⟩
      ⟨g, hgm.measurable, Filter.Eventually.of_forall fun _ => rfl⟩ hfint hgint hset
  obtain ⟨M, hM⟩ := (exists_isRightContinuousCondExpProcess_and_unique (P := P) h𝓕 ha_int).1
  obtain ⟨Z, hZ⟩ := (exists_isRightContinuousCondExpProcess_and_unique (P := P) h𝓕 hζint).1
  have hM_le_Z (t : ℝ≥0) : ∀ᵐ ω ∂P, M t ω - A t ω ≤ (c₁ : ℝ) * Z t ω := by
    filter_upwards [hcond_t t, hM.version t, hZ.version t] with ω h1 h2 h3
    rw [h2, h3]
    exact h1
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0,
      M (q : ℝ≥0) ω - A (q : ℝ≥0) ω ≤ (c₁ : ℝ) * Z (q : ℝ≥0) ω :=
    ae_all_iff.2 fun q => hM_le_Z (q : ℝ≥0)
  have hM_le_Z_all : ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ (c₁ : ℝ) * Z t ω := by
    filter_upwards [hrat, hM.isRightContinuous, hZ.isRightContinuous] with ω hq hMrc hZrc
    intro t
    obtain ⟨u, -, -, hu⟩ := exists_antitone_nnrat_tendsto_nhdsGT t
    have hrc : IsRightContinuous fun s => M s ω - A s ω - (c₁ : ℝ) * Z s ω := by
      have hsub := hMrc.fun_sub (hArc ω)
      have hmul : IsRightContinuous fun s => (c₁ : ℝ) * Z s ω := by
        have h0 := hZrc.continuous_comp (g := fun x : ℝ => (c₁ : ℝ) * x)
          (continuous_const.mul continuous_id)
        convert h0 using 1
        funext s
        rfl
      exact hsub.fun_sub hmul
    have hlim' : Tendsto (fun n : ℕ => M (u n : ℝ≥0) ω - A (u n : ℝ≥0) ω -
        (c₁ : ℝ) * Z (u n : ℝ≥0) ω) atTop
        (𝓝 (M t ω - A t ω - (c₁ : ℝ) * Z t ω)) :=
      (hrc t).tendsto.comp hu
    have hnonpos : M t ω - A t ω - (c₁ : ℝ) * Z t ω ≤ 0 :=
      le_of_tendsto hlim' (Filter.Eventually.of_forall fun n => by
        have h := hq (u n)
        linarith)
    linarith
  have hB_int (t : ℝ≥0) : Integrable (B t) P := by
    refine hζint.mono' ((hBad t).mono (𝓕.le t) le_rfl).aestronglyMeasurable ?_
    filter_upwards [hBleζ, hBnonneg] with ω hle hnn
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn t)]
    exact hle t
  have hB_le_Z (t : ℝ≥0) : ∀ᵐ ω ∂P, B t ω ≤ Z t ω := by
    have hself : P[B t | 𝓕 t] = B t :=
      condExp_of_stronglyMeasurable (𝓕.le t) (hBad t).stronglyMeasurable (hB_int t)
    have hmono := condExp_mono (m := 𝓕 t) (hB_int t) hζint
      (hBleζ.mono fun ω h => h t)
    filter_upwards [hmono, hZ.version t] with ω h2 h3
    rw [congrFun hself ω, ← h3] at h2
    exact h2
  have hBrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, B (q : ℝ≥0) ω ≤ Z (q : ℝ≥0) ω :=
    ae_all_iff.2 fun q => hB_le_Z (q : ℝ≥0)
  have hB_le_Z_all : ∀ᵐ ω ∂P, ∀ t, B t ω ≤ Z t ω := by
    filter_upwards [hBrat, hBrc, hZ.isRightContinuous] with ω hq hBrcw hZrc
    intro t
    obtain ⟨u, -, -, hu⟩ := exists_antitone_nnrat_tendsto_nhdsGT t
    have hrc : IsRightContinuous fun s => B s ω - Z s ω := hBrcw.fun_sub hZrc
    have hlim' : Tendsto (fun n : ℕ => B (u n : ℝ≥0) ω - Z (u n : ℝ≥0) ω) atTop
        (𝓝 (B t ω - Z t ω)) := (hrc t).tendsto.comp hu
    have hnonpos : B t ω - Z t ω ≤ 0 :=
      le_of_tendsto hlim' (Filter.Eventually.of_forall fun n => by
        have h := hq (u n)
        linarith)
    linarith
  let Aleft : ℝ≥0 → Ω → ℝ := leftLimProcess A
  have hAcad : ∀ ω, IsCadlag fun t => A t ω := fun ω =>
    Kallenberg.Internal.PointProcesses.isCadlag_of_monotone_isRightContinuous (hAmono ω) (hArc ω)
  have hAleft_ad : Adapted 𝓕 Aleft := (stronglyAdapted_leftLimProcess hAad.stronglyAdapted hAcad).adapted
  have hAleft_pred : IsStronglyPredictable 𝓕 Aleft :=
    (isStronglyPredictable_iff_adapted_of_isLeftContinuous
      (isLeftContinuous_leftLimProcess hAcad)).2 hAleft_ad
  have hAleft_mono : ∀ᵐ ω ∂P, Aleft 0 ω = 0 ∧ Monotone fun t => Aleft t ω := by
    filter_upwards [hA0] with ω h0
    have hzero : Aleft 0 ω = A 0 ω := by
      simp only [Aleft, leftLimProcess]
      exact leftLim_eq_of_isBot (f := fun s => A s ω) (a := (0 : ℝ≥0)) (fun b => bot_le)
    constructor
    · rw [hzero]
      exact h0
    · exact (hAmono ω).leftLim
  have hAleft_reg : (∀ᵐ ω ∂P, IsRightContinuous fun t => Aleft t ω) ∨
      ∀ᵐ ω ∂P, IsLeftContinuous fun t => Aleft t ω :=
    Or.inr (Filter.Eventually.of_forall (isLeftContinuous_leftLimProcess hAcad))
  have hAleft_hint : HasIntegrableLimit P Aleft := by
    have hTV : terminalValue Aleft =ᵐ[P] terminalValue A :=
      .of_forall fun ω => terminalValue_leftLimProcess_eq (hAmono ω)
    rw [HasIntegrableLimit]
    rwa [lintegral_congr_ae hTV]
  have hle_Aleft : ∀ᵐ ω ∂P, ∀ t, M t ω - Aleft t ω ≤ ((c₁ : ℝ) + 1) * Z t ω := by
    filter_upwards [hM_le_Z_all, hjump, hB_le_Z_all] with ω hMZ hJ hBZ
    intro t
    have h1 := hMZ t
    have h2 := hJ t
    have h3 := hBZ t
    linarith
  let ζ' : Ω → ℝ := fun ω => ((c₁ : ℝ) + 1) * ζ ω
  let Z' : ℝ≥0 → Ω → ℝ := fun t ω => ((c₁ : ℝ) + 1) * Z t ω
  have hζ'int : Integrable ζ' P := hζint.const_mul _
  have hζ'0 : 0 ≤ᵐ[P] ζ' := by
    filter_upwards [hζnonneg] with ω hω
    have hc : (0 : ℝ) ≤ (c₁ : ℝ) + 1 := by positivity
    exact mul_nonneg hc hω
  have hZ' : IsRightContinuousCondExpProcess 𝓕 P ζ' Z' := by
    refine ⟨fun t => ?_, ?_⟩
    · have h1 := hZ.version t
      have h2 := condExp_smul (μ := P) (m := 𝓕 t) ((c₁ : ℝ) + 1) ζ
      filter_upwards [h1, h2] with ω hω1 hω2
      calc Z' t ω = ((c₁ : ℝ) + 1) * Z t ω := rfl
        _ = ((c₁ : ℝ) + 1) * P[ζ | 𝓕 t] ω := by rw [hω1]
        _ = P[ζ' | 𝓕 t] ω := by
              have hsm : ((c₁ : ℝ) + 1) • ζ = ζ' := rfl
              rw [← hsm]
              exact hω2.symm
    · filter_upwards [hZ.isRightContinuous] with ω hω
      change IsRightContinuous fun t => ((c₁ : ℝ) + 1) * Z t ω
      have h0 := hω.continuous_comp (g := fun x : ℝ => ((c₁ : ℝ) + 1) * x)
        (continuous_const.mul continuous_id)
      convert h0 using 1
      funext s
      rfl
  have heqTV : terminalValue Aleft = terminalValue A :=
    funext fun ω => terminalValue_leftLimProcess_eq (hAmono ω)
  have hM' : IsRightContinuousCondExpProcess 𝓕 P
      (fun ω => (terminalValue Aleft ω).toReal) M := by
    refine ⟨fun t => (hM.version t).trans ?_, hM.isRightContinuous⟩
    exact condExp_congr_ae (by filter_upwards with ω; simp [a, heqTV])
  have hgoal := Kallenberg.eLpNorm_terminalValue_le (P := P) (𝓕 := 𝓕) h𝓕 hAleft_pred
    hAleft_mono hAleft_reg hAleft_hint hζ'int hζ'0 hM' hZ' hle_Aleft hp
  rwa [heqTV] at hgoal

end Kallenberg.Internal.Semimartingales
