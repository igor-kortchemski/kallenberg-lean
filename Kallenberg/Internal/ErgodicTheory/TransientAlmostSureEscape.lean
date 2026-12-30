/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.EscapeToInfinity
public import Kallenberg.Internal.ErgodicTheory.CadlagPathShift
public import Kallenberg.Internal.ErgodicTheory.ResolventEquation
public import Kallenberg.Martingale.Convergence

/-! # Auxiliary results: escape to infinity almost surely in the transient case

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.RecurrentLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}

/-- The tail occupation integral `∫_t^∞ f(X_s) ds` of a measurable function `f` is measurable in the
path. -/
private lemma measurable_tail_occupation (f : S → ℝ≥0∞) (hf : Measurable f) (t : ℝ≥0) :
    Measurable fun ω : CadlagPath S ↦ ∫⁻ u in Set.Ici t, f (ω.1 u) ∂lebesgueNNReal := by
  have hsetIci : MeasurableSet {p : ℝ≥0 × CadlagPath S | p.1 ∈ Set.Ici t} :=
    (measurableSet_Ici (a := t)).preimage measurable_fst
  have hpair : Measurable fun p : ℝ≥0 × CadlagPath S =>
      ({p : ℝ≥0 × CadlagPath S | p.1 ∈ Set.Ici t}).indicator (fun p => f (p.2.1 p.1)) p :=
    (hf.comp measurable_eval_and_shift_cadlagPath.1).indicator hsetIci
  have h := hpair.lintegral_prod_left' (μ := lebesgueNNReal)
  have hfun : (fun ω : CadlagPath S => ∫⁻ x : ℝ≥0,
      ({p : ℝ≥0 × CadlagPath S | p.1 ∈ Set.Ici t}).indicator (fun p => f (p.2.1 p.1)) (x, ω)
      ∂lebesgueNNReal) = fun ω : CadlagPath S => ∫⁻ u in Set.Ici t, f (ω.1 u) ∂lebesgueNNReal := by
    funext ω
    have h1 : (fun x : ℝ≥0 =>
        ({p : ℝ≥0 × CadlagPath S | p.1 ∈ Set.Ici t}).indicator (fun p => f (p.2.1 p.1)) (x, ω)) =
        (Set.Ici t).indicator (fun x : ℝ≥0 => f (ω.1 x)) := by
      funext x
      by_cases hx : t ≤ x <;> simp [hx, Set.mem_Ici]
    rw [h1, lintegral_indicator measurableSet_Ici]
  rw [hfun] at h
  exact h

/-- [kallenberg2021], Theorem 26.21 (iii): if the regular Feller process is transient, that is
uniformly transient, then `X_t → ∞` as `t → ∞`, almost surely for `P_μ`, for every initial
distribution `μ`. -/
theorem ae_tendsto_cocompact_of_isUniformlyTransient (hP : IsConservativeFellerFamily κ P)
    (hρ : HasContinuousPositiveDensity κ ρ) (h : IsUniformlyTransient P) (μ : Measure S) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ.bind P, Tendsto ω.1 atTop (cocompact S) := by
  classical
  have hS : Nonempty S := nonempty_of_isProbabilityMeasure μ
  obtain ⟨K, V, hK, _, hVeq, _, _, hVcont, hVpos, ⟨C, hVC⟩⟩ :=
    exists_occupation_potential hP hρ h hS
  let X : ℝ≥0 → CadlagPath S → S := fun t ω => ω.1 t
  let f : S → ℝ≥0∞ := K.indicator (fun _ => 1)
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hf_meas : Measurable f := measurable_const.indicator hKmeas
  let Q : Measure (CadlagPath S) := μ.bind P
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (CadlagPath S)) :=
    Filtration.pathRightCont IsCadlag
  have hMarkov : IsMarkovFamily X 𝓕 CadlagPath.shift P :=
    (isMarkovFamily_of_isConservativeFellerFamily hP).1
  have hPM : IsMarkovKernel P := hMarkov.isMarkovKernel
  have hProbBind : IsProbabilityMeasure Q :=
    isProbabilityMeasure_bind P.aemeasurable (Eventually.of_forall fun x => hPM.isProbabilityMeasure x)
  let Vr : S → ℝ := fun x => (V x).toReal
  have hVr_cont : Continuous Vr :=
    ENNReal.continuousOn_toReal.comp_continuous hVcont
      (fun x => ne_top_of_le_ne_top ENNReal.coe_ne_top (hVC x))
  have hVr_nonneg : ∀ x, 0 ≤ Vr x := fun _ => ENNReal.toReal_nonneg
  have hVr_le_C : ∀ x, Vr x ≤ (C : ℝ) := fun x => ENNReal.toReal_le_coe_of_le_coe (hVC x)

  let Z : ℝ≥0 → CadlagPath S → ℝ≥0∞ := fun t ω => ∫⁻ u in Set.Ici t, f (ω.1 u) ∂lebesgueNNReal
  have hZ_meas (t : ℝ≥0) : Measurable (Z t) := measurable_tail_occupation f hf_meas t
  have hZ0_eq (ω : CadlagPath S) : Z 0 ω = ∫⁻ u, f (ω.1 u) ∂lebesgueNNReal := by
    simp [Z]
  have hZ_shift (t : ℝ≥0) (ω : CadlagPath S) : Z t ω = Z 0 (CadlagPath.shift t ω) := by
    have hpath : Measurable fun u : ℝ≥0 => ω.1 u := measurable_cadlagPath_apply ω
    have hF : Measurable fun u : ℝ≥0 => f (ω.1 u) := hf_meas.comp hpath
    have h1 : Z 0 (CadlagPath.shift t ω) = ∫⁻ r, f (ω.1 (r + t)) ∂lebesgueNNReal := by
      rw [hZ0_eq]
      rfl
    rw [h1, lintegral_lebesgueNNReal_add_right hF t]
  have hZ_antitone (t u : ℝ≥0) (htu : t ≤ u) (ω : CadlagPath S) : Z u ω ≤ Z t ω :=
    lintegral_mono_set (Set.Ici_subset_Ici.mpr htu)
  have hZ_le_Z0 (t : ℝ≥0) (ω : CadlagPath S) : Z t ω ≤ Z 0 ω :=
    hZ_antitone 0 t zero_le ω

  have hZ0_integral_le_C : ∫⁻ ω, Z 0 ω ∂Q ≤ (C : ℝ≥0∞) := by
    calc
      ∫⁻ ω, Z 0 ω ∂Q = ∫⁻ x, (∫⁻ ω, Z 0 ω ∂P x) ∂μ := by
        rw [Measure.lintegral_bind P.aemeasurable (hZ_meas 0).aemeasurable]
      _ = ∫⁻ x, V x ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [hVeq x]
        exact lintegral_congr fun ω => hZ0_eq ω
      _ ≤ ∫⁻ x, (C : ℝ≥0∞) ∂μ := lintegral_mono fun x => hVC x
      _ = (C : ℝ≥0∞) := by simp
  have hZ0_fin_ae : ∀ᵐ ω ∂Q, Z 0 ω < ∞ :=
    ae_lt_top (hZ_meas 0) (ne_top_of_le_ne_top ENNReal.coe_ne_top hZ0_integral_le_C)

  let ξ : ℝ≥0 → CadlagPath S → ℝ := fun t ω => (Z t ω).toReal
  have hξ_meas (t : ℝ≥0) : Measurable (ξ t) := (hZ_meas t).ennreal_toReal
  have hξ_int (t : ℝ≥0) : Integrable (ξ t) Q := by
    refine ⟨(hξ_meas t).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => ENNReal.toReal_nonneg)]
    have hle : (∫⁻ ω, ENNReal.ofReal (ξ t ω) ∂Q) ≤ ∫⁻ ω, Z 0 ω ∂Q := by
      refine lintegral_mono fun ω => ?_
      exact ENNReal.ofReal_toReal_le.trans (hZ_le_Z0 t ω)
    exact lt_of_le_of_lt hle (lt_of_le_of_lt hZ0_integral_le_C ENNReal.coe_lt_top)

  have hcond_integral (t : ℝ≥0) {φ : CadlagPath S → ℝ≥0∞} (hφ : Measurable[𝓕 t] φ) :
      ∫⁻ ω, φ ω * Z t ω ∂Q = ∫⁻ ω, φ ω * V (X t ω) ∂Q := by
    calc
      ∫⁻ ω, φ ω * Z t ω ∂Q
          = ∫⁻ ω, φ ω * Z 0 (CadlagPath.shift t ω) ∂Q := by
              refine lintegral_congr fun ω => ?_
              rw [hZ_shift t ω]
      _ = ∫⁻ ω, φ ω * ∫⁻ ω', Z 0 ω' ∂P (X t ω) ∂Q :=
              lintegral_mul_comp_shift_bind hMarkov t hφ (hZ_meas 0) μ
      _ = ∫⁻ ω, φ ω * V (X t ω) ∂Q := by
              refine lintegral_congr fun ω => ?_
              congr 1
              rw [hVeq (X t ω)]
              exact lintegral_congr fun ω' => hZ0_eq ω'

  have hV_cond (t : ℝ≥0) :
      (fun ω => Vr (X t ω)) =ᵐ[Q] Q[ξ t | 𝓕 t] := by
    have hVr_meas : Measurable Vr := hVr_cont.measurable
    have hXt : Measurable[𝓕 t] (X t) := hMarkov.adapted t
    have hgm : AEStronglyMeasurable[𝓕 t] (fun ω => Vr (X t ω)) Q :=
      (hVr_meas.comp hXt).aestronglyMeasurable
    have hgm_amb : AEStronglyMeasurable (fun ω => Vr (X t ω)) Q :=
      (hVr_meas.comp (hXt.mono (𝓕.le t) le_rfl)).aestronglyMeasurable
    have hg_int : Integrable (fun ω => Vr (X t ω)) Q := by
      refine Integrable.of_bound hgm_amb (C : ℝ) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (hVr_nonneg (X t ω))]
      exact hVr_le_C (X t ω)
    refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t) (hξ_int t)
      (fun s _ _ => hg_int.integrableOn) ?_ hgm
    intro s hs _
    have hs_amb : MeasurableSet s := (𝓕.le t) s hs
    have hφ : Measurable[𝓕 t] (s.indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hs
    have hInt := hcond_integral t hφ
    have hZt_fin_ae : ∀ᵐ ω ∂Q, Z t ω ≠ ∞ := by
      filter_upwards [hZ0_fin_ae] with ω hZ0fin
      exact ne_top_of_le_ne_top (ne_of_lt hZ0fin) (hZ_le_Z0 t ω)
    have hZt_eq : Z t =ᵐ[Q] fun ω => ENNReal.ofReal (ξ t ω) := by
      filter_upwards [hZt_fin_ae] with ω hω
      exact (ENNReal.ofReal_toReal hω).symm
    have hL : ∫⁻ ω, s.indicator (fun _ => (1 : ℝ≥0∞)) ω * Z t ω ∂Q =
        ∫⁻ ω in s, ENNReal.ofReal (ξ t ω) ∂Q := by
      have h1 : (fun ω => s.indicator (fun _ => (1 : ℝ≥0∞)) ω * Z t ω) =
          s.indicator (fun ω => Z t ω) := by
        funext ω
        by_cases hω : ω ∈ s <;> simp [Set.indicator, hω]
      rw [h1]
      change (∫⁻ ω, s.indicator (fun ω => Z t ω) ω ∂Q) = _
      rw [lintegral_indicator (μ := Q) hs_amb (fun ω => Z t ω)]
      refine setLIntegral_congr_fun_ae hs_amb ?_
      filter_upwards [hZt_eq] with ω hω _
      exact hω
    have hR : ∫⁻ ω, s.indicator (fun _ => (1 : ℝ≥0∞)) ω * V (X t ω) ∂Q =
        ∫⁻ ω in s, ENNReal.ofReal (Vr (X t ω)) ∂Q := by
      have h1 : (fun ω => s.indicator (fun _ => (1 : ℝ≥0∞)) ω * V (X t ω)) =
          s.indicator (fun ω => V (X t ω)) := by
        funext ω
        by_cases hω : ω ∈ s <;> simp [Set.indicator, hω]
      rw [h1]
      change (∫⁻ ω, s.indicator (fun ω => V (X t ω)) ω ∂Q) = _
      rw [lintegral_indicator (μ := Q) hs_amb (fun ω => V (X t ω))]
      refine setLIntegral_congr_fun hs_amb fun ω _ => ?_
      exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (hVC (X t ω)))).symm
    have hrestrict_eq : ∫⁻ ω in s, ENNReal.ofReal (ξ t ω) ∂Q =
        ∫⁻ ω in s, ENNReal.ofReal (Vr (X t ω)) ∂Q :=
      hL.symm.trans (hInt.trans hR)
    have hξ_nn : 0 ≤ᵐ[Q.restrict s] (ξ t) :=
      Eventually.of_forall fun ω => ENNReal.toReal_nonneg
    have hg_nn : 0 ≤ᵐ[Q.restrict s] (fun ω => Vr (X t ω)) :=
      Eventually.of_forall fun ω => hVr_nonneg _
    have hof_ξ : ENNReal.ofReal (∫ ω in s, ξ t ω ∂Q) =
        ∫⁻ ω in s, ENNReal.ofReal (ξ t ω) ∂Q :=
      ofReal_integral_eq_lintegral_ofReal (μ := Q.restrict s) (hξ_int t).integrableOn hξ_nn
    have hof_g : ENNReal.ofReal (∫ ω in s, Vr (X t ω) ∂Q) =
        ∫⁻ ω in s, ENNReal.ofReal (Vr (X t ω)) ∂Q :=
      ofReal_integral_eq_lintegral_ofReal (μ := Q.restrict s) hg_int.integrableOn hg_nn
    have hen : ENNReal.ofReal (∫ ω in s, Vr (X t ω) ∂Q) =
        ENNReal.ofReal (∫ ω in s, ξ t ω ∂Q) := by
      rw [hof_g, hof_ξ]
      exact hrestrict_eq.symm
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun ω => hVr_nonneg (X t ω))
      (integral_nonneg fun ω => ENNReal.toReal_nonneg)).mp hen

  have hξ_le (n : ℕ) (t : ℝ≥0) (htn : (n : ℝ≥0) ≤ t) : ξ t ≤ᵐ[Q] ξ (n : ℝ≥0) := by
    filter_upwards [hZ0_fin_ae] with ω hZ0fin
    have hZn_fin : Z (n : ℝ≥0) ω ≠ ∞ := by
      have hle : Z (n : ℝ≥0) ω ≤ Z 0 ω := hZ_le_Z0 (n : ℝ≥0) ω
      exact ne_top_of_le_ne_top (ne_of_lt hZ0fin) hle
    exact ENNReal.toReal_mono hZn_fin (hZ_antitone (n : ℝ≥0) t htn ω)

  have hV_le_cond (n : ℕ) (t : ℝ≥0) (htn : (n : ℝ≥0) ≤ t) :
      (fun ω => Vr (X t ω)) ≤ᵐ[Q] Q[ξ (n : ℝ≥0) | 𝓕 t] := by
    have h1 : (fun ω => Vr (X t ω)) =ᵐ[Q] Q[ξ t | 𝓕 t] := hV_cond t
    have h2 : Q[ξ t | 𝓕 t] ≤ᵐ[Q] Q[ξ (n : ℝ≥0) | 𝓕 t] :=
      condExp_mono (hξ_int t) (hξ_int (n : ℝ≥0)) (hξ_le n t htn)
    exact h1.trans_le h2

  have hV_le_cond_all : ∀ᵐ ω ∂Q, ∀ (n : ℕ) (q : ℚ≥0), (n : ℝ≥0) ≤ (q : ℝ≥0) →
      Vr (X (q : ℝ≥0) ω) ≤ (Q[ξ (n : ℝ≥0) | 𝓕 (q : ℝ≥0)]) ω := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro q
    by_cases hq : (n : ℝ≥0) ≤ (q : ℝ≥0)
    · filter_upwards [hV_le_cond n (q : ℝ≥0) hq] with ω hω
      intro _
      exact hω
    · exact Eventually.of_forall fun ω h => absurd h hq

  have hZ_tail_zero : ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ => Z (n : ℝ≥0) ω) atTop (𝓝 0) := by
    filter_upwards [hZ0_fin_ae] with ω hZ0fin
    have hpath : Measurable fun u : ℝ≥0 => ω.1 u := measurable_cadlagPath_apply ω
    have hfω : Measurable fun u : ℝ≥0 => f (ω.1 u) := hf_meas.comp hpath
    let ν : Measure ℝ≥0 := lebesgueNNReal.withDensity (fun u => f (ω.1 u))
    have hν_fin : ν Set.univ ≠ ∞ := by
      rw [withDensity_apply _ MeasurableSet.univ]
      simp only [Measure.restrict_univ]
      rw [← hZ0_eq ω]
      exact ne_of_lt hZ0fin
    have hν_eq (n : ℕ) : ν (Set.Ici (n : ℝ≥0)) = Z (n : ℝ≥0) ω := by
      rw [withDensity_apply _ measurableSet_Ici]
    have hanti : Antitone (fun n : ℕ => Set.Ici (n : ℝ≥0)) := fun a b hab =>
      Set.Ici_subset_Ici.mpr (by exact_mod_cast hab)
    have hinter : (⋂ n : ℕ, Set.Ici (n : ℝ≥0)) = ∅ := by
      ext u
      simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
      intro h
      obtain ⟨n, hn⟩ := exists_nat_gt u
      exact not_le_of_gt hn (h n)
    have hlim_measure : Tendsto (fun n : ℕ => ν (Set.Ici (n : ℝ≥0))) atTop (𝓝 0) := by
      have hlim := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ => Set.Ici (n : ℝ≥0))
        (fun _ => measurableSet_Ici.nullMeasurableSet) hanti
        ⟨0, by rw [hν_eq 0]; simpa using ne_of_lt hZ0fin⟩
      rwa [hinter, measure_empty] at hlim
    exact hlim_measure.congr hν_eq

  have hξ_tendsto_zero_ae : ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ => ξ (n : ℝ≥0) ω) atTop (𝓝 0) := by
    filter_upwards [hZ_tail_zero] with ω hω
    have hlim := (ENNReal.continuousAt_toReal (x := (0 : ℝ≥0∞)) ENNReal.zero_ne_top).tendsto.comp hω
    simpa only [Function.comp_def, ENNReal.toReal_zero, ξ] using hlim

  let 𝓕Q : Filtration ℚ≥0 (inferInstance : MeasurableSpace (CadlagPath S)) :=
    { seq := fun q => 𝓕 (q : ℝ≥0)
      mono' := fun i j hij A hA => 𝓕.mono (NNRat.cast_le.2 hij) A hA
      le' := fun q A hA => 𝓕.le (q : ℝ≥0) A hA }
  have hsup_eq_rat : (⨆ q : ℚ≥0, 𝓕Q q) = ⨆ t : ℝ≥0, 𝓕 t := by
    refine le_antisymm (iSup_le fun q => le_iSup (fun t : ℝ≥0 => 𝓕 t) (q : ℝ≥0)) ?_
    refine iSup_le fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have htq : t ≤ (((n : ℚ≥0) : ℝ≥0)) := le_of_lt (by exact_mod_cast hn)
    exact (𝓕.mono htq).trans (le_iSup (fun q : ℚ≥0 => 𝓕Q q) (n : ℚ≥0))
  have hsup_eq_m : (⨆ q : ℚ≥0, 𝓕Q q) = (inferInstance : MeasurableSpace (CadlagPath S)) := by
    rw [hsup_eq_rat]
    exact measurable_eval_and_shift_cadlagPath.2.2.2

  have h_tendsto_cond (n : ℕ) :
      ∀ᵐ ω ∂Q, Tendsto (fun q : ℚ≥0 => (Q[ξ (n : ℝ≥0) | 𝓕 (q : ℝ≥0)]) ω) atTop (𝓝 (ξ (n : ℝ≥0) ω)) := by
    have hlim := (Kallenberg.tendsto_condExp_atTop (P := Q) 𝓕Q (hξ_int (n : ℝ≥0))).1
    have hle_sup : (⨆ q : ℚ≥0, 𝓕Q q) ≤ (inferInstance : MeasurableSpace (CadlagPath S)) := by
      rw [hsup_eq_m]
    have hξ_sm : StronglyMeasurable[⨆ q : ℚ≥0, 𝓕Q q] (ξ (n : ℝ≥0)) := by
      have hm : Measurable[⨆ q : ℚ≥0, 𝓕Q q] (ξ (n : ℝ≥0)) := by
        rw [hsup_eq_m]
        exact hξ_meas (n : ℝ≥0)
      exact hm.stronglyMeasurable
    have hcondsup : Q[ξ (n : ℝ≥0) | ⨆ q : ℚ≥0, 𝓕Q q] =ᵐ[Q] ξ (n : ℝ≥0) :=
      Eventually.of_forall fun ω =>
        congrFun (condExp_of_stronglyMeasurable hle_sup hξ_sm (hξ_int (n : ℝ≥0))) ω
    filter_upwards [hlim, hcondsup] with ω h1 h2
    rw [h2] at h1
    simpa [𝓕Q] using h1

  have h_tendsto_cond_all : ∀ᵐ ω ∂Q, ∀ n : ℕ,
      Tendsto (fun q : ℚ≥0 => (Q[ξ (n : ℝ≥0) | 𝓕 (q : ℝ≥0)]) ω) atTop (𝓝 (ξ (n : ℝ≥0) ω)) :=
    ae_all_iff.2 h_tendsto_cond

  have hgood : ∀ᵐ ω ∂Q, Tendsto (fun q : ℚ≥0 => Vr (X (q : ℝ≥0) ω)) atTop (𝓝 0) := by
    filter_upwards [hV_le_cond_all, h_tendsto_cond_all, hξ_tendsto_zero_ae] with ω hle hcond hξzero
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hξzero) (ε / 2) hε2)
    have hξN : ξ (N : ℝ≥0) ω < ε / 2 := by
      have hd := hN N le_rfl
      have hnn : 0 ≤ ξ (N : ℝ≥0) ω := ENNReal.toReal_nonneg
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
      exact hd
    have hcondN := (Metric.tendsto_nhds.mp (hcond N)) (ε / 2) hε2
    have hqN : ∀ᶠ q : ℚ≥0 in atTop, (N : ℝ≥0) ≤ (q : ℝ≥0) := by
      refine eventually_atTop.2 ⟨(N : ℚ≥0), fun q hq => ?_⟩
      exact NNRat.cast_le.2 hq
    filter_upwards [hcondN, hqN] with q hqcond hqge
    have hqcond_lt : (Q[ξ (N : ℝ≥0) | 𝓕 (q : ℝ≥0)]) ω < ε := by
      have h1 : (Q[ξ (N : ℝ≥0) | 𝓕 (q : ℝ≥0)]) ω - ξ (N : ℝ≥0) ω < ε / 2 := by
        have := (abs_lt.mp (by simpa [Real.dist_eq] using hqcond)).2
        linarith
      linarith
    have hle_q : Vr (X (q : ℝ≥0) ω) ≤ (Q[ξ (N : ℝ≥0) | 𝓕 (q : ℝ≥0)]) ω := hle N q hqge
    have hnonneg : 0 ≤ Vr (X (q : ℝ≥0) ω) := hVr_nonneg _
    rw [dist_zero_right, Real.norm_of_nonneg hnonneg]
    exact lt_of_le_of_lt hle_q hqcond_lt

  filter_upwards [hgood] with ω hω
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]
  intro L hL
  by_cases hLne : L.Nonempty
  · obtain ⟨x₀, hx₀L, hmin⟩ := hL.exists_isMinOn hLne hVr_cont.continuousOn
    have hvpos : 0 < Vr x₀ :=
      ENNReal.toReal_pos (hVpos x₀).ne' (ne_top_of_le_ne_top ENNReal.coe_ne_top (hVC x₀))
    obtain ⟨Q0, hQ0⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hω (Vr x₀ / 2) (half_pos hvpos)))
    have hQ0_lt : ∀ q : ℚ≥0, Q0 ≤ q → Vr (X (q : ℝ≥0) ω) < Vr x₀ / 2 := by
      intro q hq
      have hd := hQ0 q hq
      simpa [Real.dist_eq, abs_of_nonneg (hVr_nonneg _)] using hd
    have hnotmem : ∀ t : ℝ≥0, (Q0 : ℝ≥0) ≤ t → X t ω ∉ L := by
      intro t ht htL
      have hv_le : Vr x₀ ≤ Vr (X t ω) := hmin htL
      have hv2 : Vr x₀ / 2 < Vr (X t ω) := by linarith
      have hright : Tendsto (fun s : ℝ≥0 => Vr (ω.1 s)) (𝓝[>] t) (𝓝 (Vr (ω.1 t))) :=
        (hVr_cont.tendsto (ω.1 t)).comp (ω.2.isRightContinuous t)
      have hev : {s : ℝ≥0 | Vr x₀ / 2 < Vr (ω.1 s)} ∈ 𝓝[>] t :=
        hright.eventually (isOpen_Ioi.mem_nhds hv2)
      obtain ⟨u, hu_gt, hsub⟩ :=
        (mem_nhdsGT_iff_exists_Ioo_subset' (a := t) (u' := t + 1) (lt_add_of_pos_right t zero_lt_one)).mp hev
      have htu : (t : ℝ) < (u : ℝ) := by exact_mod_cast hu_gt
      obtain ⟨q, hqt, hqu⟩ := exists_rat_btwn htu
      have hq0R : (0 : ℝ) ≤ (q : ℝ) :=
        le_of_lt (lt_of_le_of_lt (NNReal.coe_nonneg t) hqt)
      have hq0 : 0 ≤ q := (Rat.cast_nonneg (K := ℝ)).mp hq0R
      let q' : ℚ≥0 := ⟨q, hq0⟩
      have hq'_coe : ((q' : ℝ≥0) : ℝ) = (q : ℝ) := by norm_cast
      have hqt' : ((t : ℝ≥0) : ℝ) < ((q' : ℝ≥0) : ℝ) := by
        rw [hq'_coe]
        exact hqt
      have hqu' : ((q' : ℝ≥0) : ℝ) < ((u : ℝ≥0) : ℝ) := by
        rw [hq'_coe]
        exact hqu
      have hq'mem : (q' : ℝ≥0) ∈ Set.Ioo t u :=
        ⟨NNReal.coe_lt_coe.mp hqt', NNReal.coe_lt_coe.mp hqu'⟩
      have hq'_gt : t < (q' : ℝ≥0) := hq'mem.1
      have hq'_tail : Q0 ≤ q' := by
        exact NNRat.cast_le.mp (le_of_lt (lt_of_le_of_lt ht hq'_gt))
      have htail_lt : Vr (X (q' : ℝ≥0) ω) < Vr x₀ / 2 := hQ0_lt q' hq'_tail
      have hcont_gt : Vr x₀ / 2 < Vr (X (q' : ℝ≥0) ω) := by
        have := hsub hq'mem
        simpa [X] using this
      exact lt_asymm htail_lt hcont_gt
    have hnotmem_event : ∀ᶠ t : ℝ≥0 in atTop, X t ω ∉ L := by
      filter_upwards [eventually_ge_atTop (Q0 : ℝ≥0)] with t ht
      exact hnotmem t ht
    simpa [X] using hnotmem_event
  · have hLempty : L = ∅ := Set.not_nonempty_iff_eq_empty.mp hLne
    filter_upwards with t
    simp [hLempty]

end Kallenberg.Internal.ErgodicTheory
