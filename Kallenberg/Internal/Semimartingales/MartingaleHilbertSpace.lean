/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Martingale.ContinuousTime
public import Kallenberg.Internal.Martingale.ContinuousTime
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.Feller.GoodPath
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Data.NNRat.Lemmas
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.Analysis.SpecificLimits.Basic
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory

/-! # The Hilbert space of L²-bounded martingales, maximal inequality, completeness

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

section Auxiliary

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-! ### Auxiliary lemmas -/

omit [IsProbabilityMeasure P] in
/-- If a function is almost surely equal to a function strongly measurable with respect to a member
of a complete filtration, then it is itself strongly measurable with respect to that member. -/
private lemma stronglyMeasurable_of_ae_eq_filtration (h𝓕 : 𝓕.IsCompleteFor P)
    {f g : Ω → ℝ} {t : ℝ≥0} (hf : StronglyMeasurable[𝓕 t] f) (h : f =ᵐ[P] g) :
    StronglyMeasurable[𝓕 t] g := by
  refine Measurable.stronglyMeasurable fun B hB ↦ ?_
  have hnull : P {ω | f ω ≠ g ω} = 0 := ae_iff.1 h
  have h1 : MeasurableSet[𝓕 t] {ω | f ω ≠ g ω} := h𝓕.measurableSet_of_null t _ hnull
  have h2 : MeasurableSet[𝓕 t] (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) :=
    h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right hnull)
  have h3 : g ⁻¹' B = (f ⁻¹' B \ {ω | f ω ≠ g ω}) ∪ (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    by_cases hω : f ω = g ω <;> simp [hω]
  rw [h3]
  exact ((hf.measurable hB).diff h1).union h2

omit [IsProbabilityMeasure P] in
/-- Conditional expectations commute with an `L¹` limit of a martingale. -/
private theorem ae_eq_condExp_of_tendsto_eLpNorm {ι : Type*} [LinearOrder ι]
    {𝓕 : Filtration ι m} {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 P) {ξ : Ω → ℝ}
    (hξ : Integrable ξ P) (h : Tendsto (fun t ↦ eLpNorm (M t - ξ) 1 P) atTop (𝓝 0)) (t : ι) :
    M t =ᵐ[P] P[ξ | 𝓕 t] := by
  have hne : Nonempty ι := ⟨t⟩
  rw [← sub_ae_eq_zero, ← eLpNorm_eq_zero_iff one_ne_zero, ← nonpos_iff_eq_zero]
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop t] with u hu
  refine le_trans (eLpNorm_congr_ae ?_).le (eLpNorm_condExp_le_eLpNorm (m := 𝓕 t) _ le_rfl)
  filter_upwards [condExp_sub (hM.integrable u) hξ (𝓕 t), hM.2 t u hu] with ω h1 h2
  rw [h1, Pi.sub_apply, Pi.sub_apply, h2]

omit [IsProbabilityMeasure P] in
/-- Monotone convergence for `eLpNorm` along a monotone sequence of `ℝ≥0∞`-valued functions. -/
private lemma eLpNorm_iSup_le_of_monotone {G : ℕ → Ω → ℝ≥0∞} (hG : ∀ n, Measurable (G n))
    (hmono : Monotone G) {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞}
    (hC : ∀ n, eLpNorm (G n) (ENNReal.ofReal p) P ≤ C) :
    eLpNorm (fun ω ↦ ⨆ n, G n ω) (ENNReal.ofReal p) P ≤ C := by
  let G_inf : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n, G n ω
  have hG_inf_meas : Measurable G_inf := Measurable.iSup hG
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have heLp_n (n : ℕ) : eLpNorm (G n) (ENNReal.ofReal p) P =
      (∫⁻ ω, G n ω ^ p ∂P) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop (hG n).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
    simp only [enorm_eq_self]
  have heLp_inf : eLpNorm G_inf (ENNReal.ofReal p) P =
      (∫⁻ ω, G_inf ω ^ p ∂P) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hG_inf_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
    simp only [enorm_eq_self]
  have hAn_le : ∀ n, ∫⁻ ω, G n ω ^ p ∂P ≤ C ^ p := by
    intro n
    have h := hC n
    rw [heLp_n n] at h
    have hpow := ENNReal.rpow_le_rpow h hp.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hpow_sup : ∀ ω, G_inf ω ^ p = ⨆ n, G n ω ^ p := by
    intro ω
    apply le_antisymm
    · have hG_le : G_inf ω ≤ (⨆ n, G n ω ^ p) ^ p⁻¹ := by
        refine iSup_le fun n ↦ ?_
        rw [ENNReal.le_rpow_inv_iff hp]
        exact le_iSup (fun n ↦ G n ω ^ p) n
      calc G_inf ω ^ p ≤ ((⨆ n, G n ω ^ p) ^ p⁻¹) ^ p :=
            ENNReal.rpow_le_rpow hG_le hp.le
        _ = ⨆ n, G n ω ^ p := by
            rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
    · refine iSup_le fun n ↦ ?_
      exact ENNReal.rpow_le_rpow (le_iSup (fun n ↦ G n ω) n) hp.le
  have hInt_eq : ∫⁻ ω, G_inf ω ^ p ∂P = ⨆ n, ∫⁻ ω, G n ω ^ p ∂P := by
    calc
      ∫⁻ ω, G_inf ω ^ p ∂P = ∫⁻ ω, ⨆ n, G n ω ^ p ∂P :=
        lintegral_congr fun ω ↦ hpow_sup ω
      _ = ⨆ n, ∫⁻ ω, G n ω ^ p ∂P := by
        refine lintegral_iSup ?_ ?_
        · intro n
          fun_prop
        · intro m n hmn ω
          exact ENNReal.rpow_le_rpow (hmono hmn ω) hp.le
  have hInt_le : ∫⁻ ω, G_inf ω ^ p ∂P ≤ C ^ p := by
    rw [hInt_eq]
    exact iSup_le hAn_le
  rw [heLp_inf]
  calc (∫⁻ ω, G_inf ω ^ p ∂P) ^ (1 / p) ≤ (C ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hInt_le (one_div_nonneg.mpr hp.le)
    _ = C := by
        rw [← ENNReal.rpow_mul]
        have hpq : p * (1 / p) = 1 := by field_simp
        rw [hpq, ENNReal.rpow_one]

omit [IsProbabilityMeasure P] in
/-- If a sequence of strongly measurable functions converges almost surely to `g`, then `g` is
almost everywhere strongly measurable for the same σ-field. -/
private lemma aestronglyMeasurable_of_forall_tendsto_ae {m' : MeasurableSpace Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, StronglyMeasurable[m'] (f n))
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    AEStronglyMeasurable[m'] g P := by
  refine ⟨fun ω ↦ limsup (fun n ↦ f n ω) atTop, ?_, ?_⟩
  · have hm : Measurable[m'] (fun ω ↦ limsup (fun n ↦ f n ω) atTop) := by
      let _ : MeasurableSpace Ω := m'
      exact Measurable.limsup fun n ↦ (hf n).measurable
    exact hm.stronglyMeasurable
  · filter_upwards [h] with ω hω
    exact hω.limsup_eq.symm

end Auxiliary

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- Convergence in `L²` along all times together with the existence of an a.s. limit at infinity
identifies the a.s. limit with the `L²` limit. -/
private lemma ae_tendsto_of_tendsto_eLpNorm_and_exists {M : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (hMmeas : ∀ t, AEStronglyMeasurable (M t) P)
    (hL2 : Tendsto (fun t ↦ eLpNorm (M t - ξ) 2 P) atTop (𝓝 0))
    (h_exists : ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun t ↦ M t ω) atTop (𝓝 l)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω)) := by
  classical
  have hξ_nat : TendstoInMeasure P (fun n : ℕ ↦ M (n : ℝ≥0)) atTop ξ :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (hL2.comp tendsto_natCast_atTop_atTop)
  have h_exists_nat : ∀ᵐ ω ∂P,
      ∃ l : ℝ, Tendsto (fun n : ℕ ↦ M (n : ℝ≥0) ω) atTop (𝓝 l) :=
    h_exists.mono fun ω hω ↦ by
      obtain ⟨l, hl⟩ := hω
      exact ⟨l, hl.comp tendsto_natCast_atTop_atTop⟩
  let l : Ω → ℝ := fun ω ↦
    if h : ∃ l : ℝ, Tendsto (fun n : ℕ ↦ M (n : ℝ≥0) ω) atTop (𝓝 l) then h.choose else 0
  have hl : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ M (n : ℝ≥0) ω) atTop (𝓝 (l ω)) := by
    filter_upwards [h_exists_nat] with ω hω
    have hl' : l ω = Classical.choose hω := by simp [l, hω]
    rw [hl']
    exact Classical.choose_spec hω
  have hl_meas : TendstoInMeasure P (fun n : ℕ ↦ M (n : ℝ≥0)) atTop l :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ hMmeas (n : ℝ≥0)) hl
  have hξl : ξ =ᵐ[P] l := tendstoInMeasure_ae_unique hξ_nat hl_meas
  filter_upwards [h_exists, hl, hξl] with ω hω hlω hξlω
  obtain ⟨l', hl'⟩ := hω
  have h_exists_nat_ω : ∃ l : ℝ, Tendsto (fun n : ℕ ↦ M (n : ℝ≥0) ω) atTop (𝓝 l) :=
    ⟨l', hl'.comp tendsto_natCast_atTop_atTop⟩
  have hl_nat_ω : Tendsto (fun n : ℕ ↦ M (n : ℝ≥0) ω) atTop (𝓝 (l ω)) := by
    have hl'eq : l ω = Classical.choose h_exists_nat_ω := by simp [l, h_exists_nat_ω]
    rw [hl'eq]
    exact Classical.choose_spec h_exists_nat_ω
  have hl'_eq : l' = l ω :=
    tendsto_nhds_unique (hl'.comp tendsto_natCast_atTop_atTop) hl_nat_ω
  have : ξ ω = l ω := hξlω
  rw [this, ← hl'_eq]
  exact hl'

/-- The total supremum of an `L²`-bounded martingale has `L²` norm at most `2 sup_t ‖M_t‖₂`. -/
theorem eLpNorm_totalSup_le_two_mul_of_isL2BoundedMartingale {M : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedMartingale 𝓕 P M) :
    eLpNorm (totalSup M) 2 P ≤ 2 * (⨆ t, eLpNorm (M t) 2 P) := by
  classical
  have hM_le (t : ℝ≥0) : eLpNorm (M t) 2 P ≤ ⨆ t, eLpNorm (M t) 2 P :=
    le_iSup (fun t ↦ eLpNorm (M t) 2 P) t
  let 𝓕ℚ : Filtration ℚ≥0 m :=
    { seq := fun r ↦ 𝓕 (r : ℝ≥0)
      mono' := fun a b hab ↦ 𝓕.mono (by exact_mod_cast hab)
      le' := fun r ↦ 𝓕.le (r : ℝ≥0) }
  let Mℚ : ℚ≥0 → Ω → ℝ := fun r ↦ M (r : ℝ≥0)
  have hMℚ : Martingale Mℚ 𝓕ℚ P := by
    refine ⟨fun r ↦ hM.martingale.1 (r : ℝ≥0), fun r s hrs ↦ ?_⟩
    exact hM.martingale.2 (r : ℝ≥0) (s : ℝ≥0) (by exact_mod_cast hrs)
  let G : ℚ≥0 → Ω → ℝ≥0∞ := fun r ω =>
    ⨆ s : ℚ≥0, ⨆ (_ : s ≤ r), ‖Mℚ s ω‖ₑ
  let Gnat : ℕ → Ω → ℝ≥0∞ := fun n ↦ G (n : ℚ≥0)
  let G_all : Ω → ℝ≥0∞ := fun ω ↦ ⨆ s : ℚ≥0, ‖Mℚ s ω‖ₑ
  let C : ℝ≥0∞ := 2 * (⨆ t, eLpNorm (M t) 2 P)
  have hM_meas (t : ℝ≥0) : Measurable (M t) :=
    (hM.martingale.stronglyMeasurable t).measurable.mono (𝓕.le t) le_rfl
  have hGnat_meas : ∀ n : ℕ, Measurable (Gnat n) := by
    intro n
    change Measurable fun ω ↦ ⨆ s : ℚ≥0, ⨆ (_ : s ≤ (n : ℚ≥0)), ‖Mℚ s ω‖ₑ
    refine Measurable.iSup fun s ↦ ?_
    exact Measurable.iSup_Prop _ ((hM_meas (s : ℝ≥0)).enorm)
  have hG_mono (r s : ℚ≥0) (hrs : r ≤ s) : G r ≤ G s := by
    intro ω
    refine iSup_le fun t ↦ iSup_le fun htr ↦ ?_
    exact le_iSup_of_le t (le_iSup_of_le (le_trans htr hrs) le_rfl)
  have hGnat_mono : Monotone Gnat := fun m n hmn ↦
    hG_mono (m : ℚ≥0) (n : ℚ≥0) (by exact_mod_cast hmn)
  have hC_nat : ∀ n : ℕ, eLpNorm (Gnat n) (ENNReal.ofReal (2 : ℝ)) P ≤ C := by
    intro n
    have hcmp := Kallenberg.Internal.Martingale.eLpNorm_iSup_enorm_le (M := Mℚ) (𝓕 := 𝓕ℚ) hMℚ
      (p := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num) (n : ℚ≥0)
    have hcmp' : eLpNorm (Gnat n) 2 P ≤ 2 * eLpNorm (Mℚ (n : ℚ≥0)) 2 P := by
      simpa [Gnat, G, ENNReal.ofReal_ofNat] using hcmp
    calc eLpNorm (Gnat n) (ENNReal.ofReal (2 : ℝ)) P
        = eLpNorm (Gnat n) 2 P := by rw [ENNReal.ofReal_ofNat]
      _ ≤ 2 * eLpNorm (Mℚ (n : ℚ≥0)) 2 P := hcmp'
      _ ≤ 2 * (⨆ t, eLpNorm (M t) 2 P) := by
          gcongr
          exact hM_le (n : ℝ≥0)
  have hInf_le : eLpNorm G_all (ENNReal.ofReal (2 : ℝ)) P ≤ C := by
    have h := eLpNorm_iSup_le_of_monotone (P := P) (G := Gnat) hGnat_meas hGnat_mono
      (p := 2) (by norm_num) (C := C) hC_nat
    have hEq : G_all = fun ω ↦ ⨆ n : ℕ, Gnat n ω := by
      funext ω
      apply le_antisymm
      · refine iSup_le fun s ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_ge s
        have hs : ‖Mℚ s ω‖ₑ ≤ Gnat n ω := by
          change ‖Mℚ s ω‖ₑ ≤ ⨆ t : ℚ≥0, ⨆ (_ : t ≤ (n : ℚ≥0)), ‖Mℚ t ω‖ₑ
          exact le_iSup_of_le s (le_iSup_of_le hn le_rfl)
        exact hs.trans (le_iSup (fun n : ℕ ↦ Gnat n ω) n)
      · refine iSup_le fun n ↦ ?_
        refine iSup_le fun s ↦ iSup_le fun _ ↦ ?_
        exact le_iSup (fun t : ℚ≥0 ↦ ‖Mℚ t ω‖ₑ) s
    rw [← hEq] at h
    exact h
  have hM_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω :=
    hM.isCadlag.mono fun ω hω ↦ hω.isRightContinuous
  have hS_eq : totalSup M =ᵐ[P] G_all := by
    filter_upwards [hM_rc] with ω hrc
    rw [Kallenberg.Internal.StochasticCalculus.totalSup_eq_iSup_rat M ω hrc]
  calc eLpNorm (totalSup M) 2 P
      = eLpNorm G_all 2 P := eLpNorm_congr_ae hS_eq
    _ = eLpNorm G_all (ENNReal.ofReal (2 : ℝ)) P := by rw [ENNReal.ofReal_ofNat]
    _ ≤ C := hInf_le

/-- Conditional expectation at the generated σ-field of a filtration fixes an almost everywhere
strongly measurable integrable function. -/
private lemma condExp_sup_ae_eq_of_aestronglyMeasurable
    {f : Ω → ℝ} (hf : Integrable f P)
    (hmeas : AEStronglyMeasurable[⨆ t : ℝ≥0, 𝓕 t] f P) :
    P[f | ⨆ t : ℝ≥0, 𝓕 t] =ᵐ[P] f := by
  symm
  have hm : (⨆ t : ℝ≥0, 𝓕 t) ≤ m := iSup_le fun t ↦ 𝓕.le t
  refine MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (m := ⨆ t : ℝ≥0, 𝓕 t) hm hf
    (fun s _ _ ↦ hf.integrableOn) (fun s _ _ ↦ rfl) hmeas

/-- An `L²`-bounded martingale with an almost sure limit `ξ` satisfies `M t = E(ξ | 𝓕 t)`. -/
private lemma condExp_eq_of_isL2BoundedMartingale_tendsto
    {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedMartingale 𝓕 P M) {ξ : Ω → ℝ}
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) :
    ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t] := by
  obtain ⟨η, hη_mem, hη_L2⟩ :=
    (Kallenberg.Internal.Martingale.martingale_exists_tendsto_eLpNorm_iff hM.martingale (p := 2)
      (by norm_num) (by norm_num)).2 hM.bounded
  have hM_meas (t : ℝ≥0) : AEStronglyMeasurable (M t) P :=
    ((hM.martingale.stronglyMeasurable t).measurable.mono (𝓕.le t) le_rfl).aestronglyMeasurable
  have hη_tm : TendstoInMeasure P (fun n : ℕ ↦ M (n : ℝ≥0)) atTop η :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (hη_L2.comp tendsto_natCast_atTop_atTop)
  have hξ_tm : TendstoInMeasure P (fun n : ℕ ↦ M (n : ℝ≥0)) atTop ξ :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ hM_meas (n : ℝ≥0))
      (hξ.mono fun ω hω ↦ hω.comp tendsto_natCast_atTop_atTop)
  have hηξ : η =ᵐ[P] ξ := tendstoInMeasure_ae_unique hη_tm hξ_tm
  have hL1 : Tendsto (fun t ↦ eLpNorm (M t - η) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hη_L2 (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  intro t
  exact (ae_eq_condExp_of_tendsto_eLpNorm hM.martingale (hη_mem.integrable (by norm_num)) hL1 t).trans
    (condExp_congr_ae hηξ)

/-- An `L²`-bounded martingale has a terminal variable `ξ` in `L²`, the limit of `M_t` almost surely
and in `L²`, with `M_t = E(ξ | 𝓕 t)`, `‖ξ‖₂ = sup_t ‖M_t‖₂`, and `‖M*‖₂ ≤ 2 ‖ξ‖₂`. -/
private lemma exists_terminal_of_isL2BoundedMartingale
    {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedMartingale 𝓕 P M) :
    ∃ ξ : Ω → ℝ, MemLp ξ 2 P ∧ (∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) ∧
      Tendsto (fun t ↦ eLpNorm (fun ω ↦ M t ω - ξ ω) 2 P) atTop (𝓝 0) ∧
      (∀ t, M t =ᵐ[P] P[ξ | 𝓕 t]) ∧
        eLpNorm ξ 2 P = ⨆ t, eLpNorm (M t) 2 P ∧ eLpNorm (totalSup M) 2 P ≤ 2 * eLpNorm ξ 2 P := by
  obtain ⟨ξ, hξ_mem, hξ_L2⟩ :=
    (Kallenberg.Internal.Martingale.martingale_exists_tendsto_eLpNorm_iff hM.martingale (p := 2)
      (by norm_num) (by norm_num)).2 hM.bounded
  have hM_meas (t : ℝ≥0) : AEStronglyMeasurable (M t) P :=
    ((hM.martingale.stronglyMeasurable t).measurable.mono (𝓕.le t) le_rfl).aestronglyMeasurable
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω :=
    hM.isCadlag.mono fun ω hω ↦ hω.isRightContinuous
  let C : ℝ≥0 := (⨆ t, eLpNorm (M t) 2 P).toNNReal
  have hC : ∀ t, eLpNorm (M t) 1 P ≤ (C : ℝ≥0∞) := by
    intro t
    calc eLpNorm (M t) 1 P ≤ eLpNorm (M t) 2 P :=
          eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ ≤ (C : ℝ≥0∞) := by
          rw [ENNReal.coe_toNNReal hM.bounded.ne]
          exact le_iSup (fun t ↦ eLpNorm (M t) 2 P) t
  have h_exists : ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun t ↦ M t ω) atTop (𝓝 l) :=
    Kallenberg.Internal.Martingale.submartingale_ae_exists_tendsto_atTop hM.martingale.submartingale hrc hC
  have hξ_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω)) :=
    ae_tendsto_of_tendsto_eLpNorm_and_exists hM_meas hξ_L2 h_exists
  have hcond : ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t] :=
    condExp_eq_of_isL2BoundedMartingale_tendsto hM hξ_ae
  have hnorm : eLpNorm ξ 2 P = ⨆ t, eLpNorm (M t) 2 P := by
    refine le_antisymm ?_ ?_
    · have htri (t : ℝ≥0) : eLpNorm ξ 2 P ≤
          eLpNorm (M t) 2 P + eLpNorm (M t - ξ) 2 P := by
        have h := eLpNorm_add_le (p := 2) (μ := P) (f := M t) (g := ξ - M t) (by norm_num)
        have hsum : M t + (ξ - M t) = ξ := by
          funext ω
          simp only [Pi.add_apply, Pi.sub_apply]
          ring
        have hneg : eLpNorm (ξ - M t) 2 P = eLpNorm (M t - ξ) 2 P := by
          have : ξ - M t = -(M t - ξ) := by
            funext ω
            simp only [Pi.sub_apply, Pi.neg_apply]
            ring
          rw [this, eLpNorm_neg]
        rwa [hsum, hneg] at h
      have hbound (t : ℝ≥0) : eLpNorm ξ 2 P ≤
          (⨆ t, eLpNorm (M t) 2 P) + eLpNorm (M t - ξ) 2 P :=
        (htri t).trans (add_le_add (le_iSup (fun t ↦ eLpNorm (M t) 2 P) t) le_rfl)
      have hlim : Tendsto (fun t : ℝ≥0 ↦ (⨆ t, eLpNorm (M t) 2 P) + eLpNorm (M t - ξ) 2 P)
          atTop (𝓝 ((⨆ t, eLpNorm (M t) 2 P) + 0)) :=
        tendsto_const_nhds.add hξ_L2
      simpa using ge_of_tendsto hlim (Eventually.of_forall hbound)
    · refine iSup_le fun t ↦ ?_
      calc eLpNorm (M t) 2 P
          = eLpNorm (P[ξ | 𝓕 t]) 2 P := eLpNorm_congr_ae (hcond t)
        _ ≤ eLpNorm ξ 2 P := eLpNorm_condExp_le_eLpNorm (m := 𝓕 t) (μ := P) ξ (by norm_num)
  have hmax : eLpNorm (totalSup M) 2 P ≤ 2 * eLpNorm ξ 2 P := by
    calc eLpNorm (totalSup M) 2 P
        ≤ 2 * (⨆ t, eLpNorm (M t) 2 P) :=
          eLpNorm_totalSup_le_two_mul_of_isL2BoundedMartingale hM
      _ = 2 * eLpNorm ξ 2 P := by rw [← hnorm]
  exact ⟨ξ, hξ_mem, hξ_ae, hξ_L2, hcond, hnorm, hmax⟩

variable [𝓕.IsRightContinuous]

/-- From a terminal variable of `lpMeas`, construct a right-continuous `L²`-bounded martingale. -/
private lemma exists_isL2BoundedMartingale_of_mem_lpMeas (h𝓕 : 𝓕.IsCompleteFor P)
    {ξ : Lp ℝ 2 P} (hξ : ξ ∈ lpMeas ℝ ℝ (⨆ t, 𝓕 t) 2 P) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsL2BoundedMartingale 𝓕 P M ∧
      ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω)) := by
  let ξfun : Ω → ℝ := (ξ : Ω → ℝ)
  have hξ_mem : MemLp ξfun 2 P := Lp.memLp ξ
  have hξ_int : Integrable ξfun P := hξ_mem.integrable (by norm_num)
  obtain ⟨M, hM_rc⟩ := (Kallenberg.exists_isRightContinuousCondExpProcess_and_unique h𝓕 hξ_int).1
  have hM_mart : Martingale M 𝓕 P := by
    have hadapted : StronglyAdapted 𝓕 M := fun t ↦
      stronglyMeasurable_of_ae_eq_filtration h𝓕 stronglyMeasurable_condExp (hM_rc.version t).symm
    exact (martingale_condExp ξfun 𝓕 P).congr hadapted fun t ↦ (hM_rc.version t).symm
  have hM_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := by
    obtain ⟨Z, -, hZcad, hZver, -⟩ := Kallenberg.martingale_exists_isCadlag_version (P := P) (𝓕 := 𝓕) hM_mart
    have hMZ : Indistinguishable P M Z :=
      indistinguishable_of_forall_ae_eq_of_isRightContinuous hM_rc.isRightContinuous
        (Eventually.of_forall fun ω ↦ (hZcad ω).isRightContinuous) hZver
    filter_upwards [hMZ] with ω hω
    have hfun : (fun t : ℝ≥0 ↦ M t ω) = fun t ↦ Z t ω := funext fun t ↦ hω t
    rw [hfun]
    exact hZcad ω
  have hM_bound (t : ℝ≥0) : eLpNorm (M t) 2 P ≤ eLpNorm ξfun 2 P := by
    calc eLpNorm (M t) 2 P
        = eLpNorm (P[ξfun | 𝓕 t]) 2 P := eLpNorm_congr_ae (hM_rc.version t)
      _ ≤ eLpNorm ξfun 2 P := eLpNorm_condExp_le_eLpNorm ξfun (by norm_num)
  have hM_bounded : ⨆ t, eLpNorm (M t) 2 P < ∞ :=
    lt_of_le_of_lt (iSup_le hM_bound) hξ_mem
  have hM_isL2 : IsL2BoundedMartingale 𝓕 P M := ⟨hM_mart, hM_cad, hM_bounded⟩
  obtain ⟨η, -, hη_ae, hη_L2, -, -, -⟩ := exists_terminal_of_isL2BoundedMartingale hM_isL2
  -- Identify `η` with `ξfun` along integer times, using convergence of conditional expectations
  -- for the countable filtration `n ↦ 𝓕 n`, whose supremum is `⨆ t, 𝓕 t`.
  let 𝓕N : Filtration ℕ m :=
    { seq := fun n ↦ 𝓕 (n : ℝ≥0)
      mono' := fun a b hab ↦ 𝓕.mono (by exact_mod_cast hab)
      le' := fun n ↦ 𝓕.le (n : ℝ≥0) }
  have hsupN : (⨆ n : ℕ, 𝓕N n) = (⨆ t : ℝ≥0, 𝓕 t) := by
    refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun t ↦ ?_)
    · exact le_iSup (fun t : ℝ≥0 ↦ (𝓕 t : MeasurableSpace Ω)) (n : ℝ≥0)
    · obtain ⟨n, hn⟩ := exists_nat_ge t
      exact (𝓕.mono hn).trans (le_iSup (fun n : ℕ ↦ (𝓕N n : MeasurableSpace Ω)) n)
  have hCηL2 : Tendsto (fun n : ℕ ↦ eLpNorm (P[ξfun | 𝓕 n] - η) 2 P) atTop (𝓝 0) := by
    refine (hη_L2.comp tendsto_natCast_atTop_atTop).congr' (Eventually.of_forall fun n ↦ ?_)
    have heq : (fun ω ↦ P[ξfun | 𝓕 n] ω - η ω) =ᵐ[P] (fun ω ↦ M (n : ℝ≥0) ω - η ω) := by
      filter_upwards [hM_rc.version (n : ℝ≥0)] with ω hω
      rw [hω]
    exact (eLpNorm_congr_ae heq).symm
  have hCηL1 : Tendsto (fun n : ℕ ↦ eLpNorm (P[ξfun | 𝓕 n] - η) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCηL2 (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hCsupL1 : Tendsto (fun n : ℕ ↦ eLpNorm (P[ξfun | 𝓕 n] - P[ξfun | ⨆ t, 𝓕 t]) 1 P)
      atTop (𝓝 0) := by
    have h := (Kallenberg.Internal.Martingale.tendsto_condExp_atTop 𝓕N hξ_int).2
    rwa [hsupN] at h
  have hηP1 : eLpNorm (η - P[ξfun | ⨆ t, 𝓕 t]) 1 P = 0 := by
    refine le_antisymm ?_ zero_le
    have hsum : Tendsto (fun n : ℕ ↦ eLpNorm (P[ξfun | 𝓕 n] - η) 1 P +
        eLpNorm (P[ξfun | 𝓕 n] - P[ξfun | ⨆ t, 𝓕 t]) 1 P) atTop (𝓝 0) := by
      simpa using hCηL1.add hCsupL1
    refine ge_of_tendsto hsum (Eventually.of_forall fun n ↦ ?_)
    have hneg : eLpNorm (η - P[ξfun | 𝓕 n]) 1 P = eLpNorm (P[ξfun | 𝓕 n] - η) 1 P := by
      have : η - P[ξfun | 𝓕 n] = -(P[ξfun | 𝓕 n] - η) := by
        funext ω
        simp only [Pi.sub_apply, Pi.neg_apply]
        ring
      rw [this, eLpNorm_neg]
    have h := eLpNorm_add_le (p := 1) (μ := P) (f := η - P[ξfun | 𝓕 n])
      (g := P[ξfun | 𝓕 n] - P[ξfun | ⨆ t, 𝓕 t]) (by norm_num)
    have hsum_eq : (η - P[ξfun | 𝓕 n]) + (P[ξfun | 𝓕 n] - P[ξfun | ⨆ t, 𝓕 t]) =
        η - P[ξfun | ⨆ t, 𝓕 t] := by
      funext ω
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rwa [hsum_eq, hneg] at h
  have hηP : η =ᵐ[P] P[ξfun | ⨆ t, 𝓕 t] := by
    rw [← sub_ae_eq_zero, ← eLpNorm_eq_zero_iff one_ne_zero]
    exact hηP1
  have hPξ : P[ξfun | ⨆ t, 𝓕 t] =ᵐ[P] ξfun :=
    condExp_sup_ae_eq_of_aestronglyMeasurable hξ_int
      (mem_lpMeas_iff_aestronglyMeasurable.1 hξ)
  have hηξ : η =ᵐ[P] ξfun := hηP.trans hPξ
  have hMξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξfun ω)) := by
    filter_upwards [hη_ae, hηξ] with ω h1 h2
    rw [← h2]
    exact h1
  exact ⟨M, hM_isL2, hMξ⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- An almost sure limit of an `L²`-bounded martingale is measurable for the generated σ-field. -/
private lemma mem_lpMeas_of_isL2BoundedMartingale_tendsto
    {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedMartingale 𝓕 P M) {ξ : Lp ℝ 2 P}
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) :
    ξ ∈ lpMeas ℝ ℝ (⨆ t, 𝓕 t) 2 P := by
  refine mem_lpMeas_iff_aestronglyMeasurable.2 ?_
  have hMn : ∀ n : ℕ, StronglyMeasurable[⨆ t : ℝ≥0, 𝓕 t] (M (n : ℝ≥0)) := fun n ↦
    (hM.martingale.stronglyMeasurable (n : ℝ≥0)).mono
      (le_iSup (fun t : ℝ≥0 ↦ (𝓕 t : MeasurableSpace Ω)) (n : ℝ≥0))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ M (n : ℝ≥0) ω) atTop (𝓝 ((ξ : Ω → ℝ) ω)) :=
    hξ.mono fun ω hω ↦ hω.comp tendsto_natCast_atTop_atTop
  exact aestronglyMeasurable_of_forall_tendsto_ae hMn hlim

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Cauchy terminal variables admit a limit in `L²`, along the whole sequence. -/
private lemma exists_limit_of_cauchy_terminal {ξ : ℕ → Ω → ℝ}
    (hξ_mem : ∀ n, MemLp (ξ n) 2 P)
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ i ≥ K, ∀ j ≥ K,
      eLpNorm (fun ω ↦ ξ i ω - ξ j ω) 2 P < ε) :
    ∃ (ζ : Ω → ℝ), MemLp ζ 2 P ∧
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P) atTop (𝓝 0) := by
  let u : ℕ → Lp ℝ 2 P := fun n ↦ (hξ_mem n).toLp (ξ n)
  have hpair : Tendsto (fun p : ℕ × ℕ ↦ eLpNorm ((u p.1 : Ω → ℝ) - (u p.2 : Ω → ℝ)) 2 P)
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨K, hK⟩ := hcauchy ε hε
    refine ⟨(K, K), fun p hp ↦ ?_⟩
    have heq : eLpNorm ((u p.1 : Ω → ℝ) - (u p.2 : Ω → ℝ)) 2 P =
        eLpNorm (fun ω ↦ ξ p.1 ω - ξ p.2 ω) 2 P := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hξ_mem p.1).coeFn_toLp, (hξ_mem p.2).coeFn_toLp] with ω h1 h2
      dsimp only [u]
      simp only [Pi.sub_apply, h1, h2]
    rw [heq]
    exact (hK p.1 hp.1 p.2 hp.2).le
  have hcs : CauchySeq u :=
    (MeasureTheory.Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm u).2 hpair
  obtain ⟨uLim, huLim⟩ := cauchySeq_tendsto_of_complete hcs
  let ζ : Ω → ℝ := (uLim : Ω → ℝ)
  have hζ_mem : MemLp ζ 2 P := Lp.memLp uLim
  have huLp : Tendsto (fun n ↦ eLpNorm ((u n : Ω → ℝ) - ζ) 2 P) atTop (𝓝 0) := by
    have huLim' : Tendsto u atTop (𝓝 ((Lp.memLp uLim).toLp ζ)) := by
      rwa [MeasureTheory.Lp.toLp_coeFn]
    exact (MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm u ζ (Lp.memLp uLim)).1 huLim'
  have hξζ : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P) atTop (𝓝 0) := by
    refine huLp.congr' (Eventually.of_forall fun n ↦ ?_)
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hξ_mem n).coeFn_toLp] with ω h1
    dsimp only [u]
    simp only [Pi.sub_apply, h1]
  exact ⟨ζ, hζ_mem, hξζ⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A sequence of nonnegative `ℝ≥0∞`-valued functions whose `L²` norms are bounded by `4^{-2k-1}`
is eventually bounded by `4^{-k}` almost surely, by Markov's inequality and Borel–Cantelli. -/
private lemma ae_eventually_lt_geometric_inv_four {g : ℕ → Ω → ℝ≥0∞}
    (hbound : ∀ k, eLpNorm (g k) 2 P ≤ (4 : ℝ≥0∞)⁻¹ ^ (2 * k + 1)) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, g k ω < (4 : ℝ≥0∞)⁻¹ ^ k := by
  set r : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹
  have hr0 : r ≠ 0 := by
    rw [ENNReal.inv_ne_zero]
    norm_num
  have hrtop : r ≠ ∞ := by
    rw [ENNReal.inv_ne_top]
    norm_num
  have hrpow0 (n : ℕ) : r ^ n ≠ 0 := ENNReal.pow_ne_zero hr0 n
  have hrpowtop (n : ℕ) : r ^ n ≠ ∞ := ENNReal.pow_ne_top hrtop
  have hmarkov (k : ℕ) : P {ω | r ^ k ≤ g k ω} ≤ r ^ (2 * k + 2) := by
    have h := MeasureTheory.mul_meas_ge_le_pow_eLpNorm' P (p := 2) (by norm_num) (by norm_num)
      (f := g k) (ε := r ^ k)
    have h' : (r ^ k : ℝ≥0∞) ^ (2 : ℕ) * P {ω | r ^ k ≤ g k ω} ≤
        (eLpNorm (g k) 2 P) ^ (2 : ℕ) := by
      simpa only [enorm_eq_self, ENNReal.toReal_ofNat, ENNReal.rpow_two] using h
    have hpow1 : (r ^ k : ℝ≥0∞) ^ (2 : ℕ) = r ^ (2 * k) := by
      rw [← pow_mul]
      congr 1
      ring
    have heLp_sq : (eLpNorm (g k) 2 P) ^ (2 : ℕ) ≤ r ^ (4 * k + 2) := by
      calc (eLpNorm (g k) 2 P) ^ (2 : ℕ)
          ≤ (r ^ (2 * k + 1)) ^ (2 : ℕ) := by
            gcongr
            exact hbound k
        _ = r ^ (4 * k + 2) := by
            rw [← pow_mul]
            congr 1
            ring
    have hkey : r ^ (2 * k) * P {ω | r ^ k ≤ g k ω} ≤ r ^ (4 * k + 2) := by
      calc r ^ (2 * k) * P {ω | r ^ k ≤ g k ω}
          = (r ^ k : ℝ≥0∞) ^ (2 : ℕ) * P {ω | r ^ k ≤ g k ω} := by rw [hpow1]
        _ ≤ (eLpNorm (g k) 2 P) ^ (2 : ℕ) := h'
        _ ≤ r ^ (4 * k + 2) := heLp_sq
    have hdecomp : r ^ (4 * k + 2) = r ^ (2 * k) * r ^ (2 * k + 2) := by
      rw [← pow_add]
      congr 1
      ring
    rw [hdecomp] at hkey
    exact (ENNReal.mul_le_mul_iff_right (hrpow0 (2 * k)) (hrpowtop (2 * k))).1 hkey
  have hsum : ∑' k, P {ω | r ^ k ≤ g k ω} ≠ ∞ := by
    have hle : ∑' k, P {ω | r ^ k ≤ g k ω} ≤ ∑' k, r ^ (2 * k + 2) :=
      ENNReal.tsum_le_tsum hmarkov
    have hrlt : r < 1 := by
      rw [ENNReal.inv_lt_one]
      norm_num
    have hr2lt : r ^ 2 < 1 := by
      calc r ^ 2 ≤ r ^ 1 := pow_le_pow_right_of_le_one' hrlt.le (by norm_num)
        _ = r := pow_one r
        _ < 1 := hrlt
    have hfin : ∑' k, r ^ (2 * k + 2) < ∞ := by
      have hgeom : ∑' k, r ^ (2 * k + 2) = r ^ 2 * ∑' k, (r ^ 2) ^ k := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext k
        rw [show 2 * k + 2 = 2 + 2 * k by ring, pow_add, pow_mul]
      rw [hgeom]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hrtop.lt_top) (tsum_geometric_lt_top.mpr hr2lt)
    exact (lt_of_le_of_lt hle hfin).ne
  have hae := MeasureTheory.ae_eventually_notMem hsum
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with k hk
  exact not_le.1 hk

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The geometric tail `∑_{j} 4^{-(n+j)}` tends to zero. -/
private lemma tendsto_geom_tail_inv_four :
    Tendsto (fun n : ℕ => (4 : ℝ≥0∞)⁻¹ ^ n * (1 - (4 : ℝ≥0∞)⁻¹)⁻¹) atTop (𝓝 0) := by
  set r : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹
  have hrlt : r < 1 := by
    rw [ENNReal.inv_lt_one]
    norm_num
  have hpow := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hrlt
  have hc : (1 - r)⁻¹ ≠ ∞ := by
    rw [ENNReal.inv_ne_top]
    exact ne_of_gt (tsub_pos_of_lt hrlt)
  have h := ENNReal.Tendsto.const_mul hpow (Or.inr hc)
  have hmul : (fun n : ℕ => (1 - r)⁻¹ * r ^ n) = fun n : ℕ => r ^ n * (1 - r)⁻¹ := by
    funext n
    rw [mul_comm]
  simpa [r, hmul] using h

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A finite geometric sum is bounded by the full infinite tail. -/
private lemma finite_geom_tail_le {n m : ℕ} :
    (∑ k ∈ Finset.Ico n m, (4 : ℝ≥0∞)⁻¹ ^ k) ≤
      (4 : ℝ≥0∞)⁻¹ ^ n * (1 - (4 : ℝ≥0∞)⁻¹)⁻¹ := by
  set r : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹
  have h1 : (∑ k ∈ Finset.Ico n m, r ^ k) = ∑ j ∈ Finset.range (m - n), r ^ (n + j) :=
    Finset.sum_Ico_eq_sum_range _ _ _
  rw [h1]
  have h2 : (∑ j ∈ Finset.range (m - n), r ^ (n + j)) ≤ ∑' j : ℕ, r ^ (n + j) :=
    ENNReal.sum_le_tsum _
  have h3 : (∑' j : ℕ, r ^ (n + j)) = r ^ n * (1 - r)⁻¹ := by
    calc (∑' j : ℕ, r ^ (n + j)) = ∑' j : ℕ, r ^ n * r ^ j := by
          congr 1
          funext j
          rw [pow_add]
      _ = r ^ n * ∑' j : ℕ, r ^ j := ENNReal.tsum_mul_left
      _ = r ^ n * (1 - r)⁻¹ := by rw [ENNReal.tsum_geometric]
  rw [h3] at h2
  exact h2

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- If the increments of a sequence of processes are dominated by an eventually geometrically
decaying sequence, then the processes are uniformly Cauchy along the sequence. -/
private lemma eventual_uniform_cauchy_of_lt_geometric {X : ℕ → ℝ≥0 → ℝ}
    {Z : ℕ → Ω → ℝ≥0∞} {ω : Ω}
    (hstep : ∀ k t, ‖X (k + 1) t - X k t‖ₑ ≤ Z k ω)
    (hZlt : ∀ᶠ k in atTop, Z k ω < (4 : ℝ≥0∞)⁻¹ ^ k) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ n ≥ K, ∀ m ≥ K, ∀ t,
      edist (X n t) (X m t) < ε := by
  set r : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹
  have hrlt : r < 1 := by
    rw [ENNReal.inv_lt_one]
    norm_num
  have hrtop_lt : r < ∞ := (show r ≠ ∞ by rw [ENNReal.inv_ne_top]; norm_num).lt_top
  have hrc : (1 - r)⁻¹ ≠ ∞ := by
    rw [ENNReal.inv_ne_top]
    exact ne_of_gt (tsub_pos_of_lt hrlt)
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 hZlt
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hεtop
  · refine ⟨K0, fun n hn m hm t => ?_⟩
    have hfin : edist (X n t) (X m t) < ∞ := by
      rcases le_total n m with hnm | hmn
      · calc edist (X n t) (X m t)
            ≤ ∑ k ∈ Finset.Ico n m, edist (X k t) (X (k + 1) t) :=
              edist_le_Ico_sum_edist (fun k => X k t) hnm
          _ ≤ ∑ k ∈ Finset.Ico n m, Z k ω := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hn.trans (Finset.mem_Ico.1 hk).1
              have h1 : edist (X k t) (X (k + 1) t) = ‖X (k + 1) t - X k t‖ₑ := by
                rw [edist_comm]
                rfl
              rw [h1]
              exact hstep k t
          _ ≤ ∑ k ∈ Finset.Ico n m, r ^ k := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hn.trans (Finset.mem_Ico.1 hk).1
              exact (hK0 k hk0).le
          _ ≤ r ^ n * (1 - r)⁻¹ := finite_geom_tail_le
          _ < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top hrtop_lt) hrc.lt_top
      · rw [edist_comm]
        calc edist (X m t) (X n t)
            ≤ ∑ k ∈ Finset.Ico m n, edist (X k t) (X (k + 1) t) :=
              edist_le_Ico_sum_edist (fun k => X k t) hmn
          _ ≤ ∑ k ∈ Finset.Ico m n, Z k ω := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hm.trans (Finset.mem_Ico.1 hk).1
              have h1 : edist (X k t) (X (k + 1) t) = ‖X (k + 1) t - X k t‖ₑ := by
                rw [edist_comm]
                rfl
              rw [h1]
              exact hstep k t
          _ ≤ ∑ k ∈ Finset.Ico m n, r ^ k := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hm.trans (Finset.mem_Ico.1 hk).1
              exact (hK0 k hk0).le
          _ ≤ r ^ m * (1 - r)⁻¹ := finite_geom_tail_le
          _ < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top hrtop_lt) hrc.lt_top
    exact hfin
  · obtain ⟨K1, hK1⟩ := ENNReal.tendsto_atTop_zero.1 tendsto_geom_tail_inv_four (ε / 2)
      (ENNReal.div_pos hε.ne' (by norm_num))
    refine ⟨max K0 K1, fun n hn m hm t => ?_⟩
    have hn0 : K0 ≤ n := le_of_max_le_left hn
    have hn1 : K1 ≤ n := le_of_max_le_right hn
    have hm0 : K0 ≤ m := le_of_max_le_left hm
    have hm1 : K1 ≤ m := le_of_max_le_right hm
    rcases le_total n m with hnm | hmn
    · have hbound : edist (X n t) (X m t) ≤ r ^ n * (1 - r)⁻¹ := by
        calc edist (X n t) (X m t)
            ≤ ∑ k ∈ Finset.Ico n m, edist (X k t) (X (k + 1) t) :=
              edist_le_Ico_sum_edist (fun k => X k t) hnm
          _ ≤ ∑ k ∈ Finset.Ico n m, Z k ω := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hn0.trans (Finset.mem_Ico.1 hk).1
              have h1 : edist (X k t) (X (k + 1) t) = ‖X (k + 1) t - X k t‖ₑ := by
                rw [edist_comm]
                rfl
              rw [h1]
              exact hstep k t
          _ ≤ ∑ k ∈ Finset.Ico n m, r ^ k := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hn0.trans (Finset.mem_Ico.1 hk).1
              exact (hK0 k hk0).le
          _ ≤ r ^ n * (1 - r)⁻¹ := finite_geom_tail_le
      have hle : r ^ n * (1 - r)⁻¹ ≤ ε / 2 := hK1 n hn1
      exact lt_of_le_of_lt (hbound.trans hle) (ENNReal.half_lt_self hε.ne' hεtop)
    · rw [edist_comm]
      have hbound : edist (X m t) (X n t) ≤ r ^ m * (1 - r)⁻¹ := by
        calc edist (X m t) (X n t)
            ≤ ∑ k ∈ Finset.Ico m n, edist (X k t) (X (k + 1) t) :=
              edist_le_Ico_sum_edist (fun k => X k t) hmn
          _ ≤ ∑ k ∈ Finset.Ico m n, Z k ω := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hm0.trans (Finset.mem_Ico.1 hk).1
              have h1 : edist (X k t) (X (k + 1) t) = ‖X (k + 1) t - X k t‖ₑ := by
                rw [edist_comm]
                rfl
              rw [h1]
              exact hstep k t
          _ ≤ ∑ k ∈ Finset.Ico m n, r ^ k := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : K0 ≤ k := hm0.trans (Finset.mem_Ico.1 hk).1
              exact (hK0 k hk0).le
          _ ≤ r ^ m * (1 - r)⁻¹ := finite_geom_tail_le
      have hle : r ^ m * (1 - r)⁻¹ ≤ ε / 2 := hK1 m hm1
      exact lt_of_le_of_lt (hbound.trans hle) (ENNReal.half_lt_self hε.ne' hεtop)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Pointwise convergence to a limit together with the geometric Cauchy estimate yields uniform
convergence. -/
private lemma tendstoUniformly_of_eventual_lt_geometric {X : ℕ → ℝ≥0 → ℝ}
    {Z : ℕ → Ω → ℝ≥0∞} {ω : Ω} {N : ℝ≥0 → ℝ}
    (hstep : ∀ k t, ‖X (k + 1) t - X k t‖ₑ ≤ Z k ω)
    (hZlt : ∀ᶠ k in atTop, Z k ω < (4 : ℝ≥0∞)⁻¹ ^ k)
    (hN : ∀ t, Tendsto (fun k => X k t) atTop (𝓝 (N t))) :
    TendstoUniformly X N atTop := by
  rw [EMetric.tendstoUniformly_iff]
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hεtop
  · obtain ⟨K, hK⟩ := eventual_uniform_cauchy_of_lt_geometric hstep hZlt 1 zero_lt_one
    filter_upwards [eventually_ge_atTop K] with n hn t
    have hlim : Tendsto (fun m => edist (X m t) (X n t)) atTop (𝓝 (edist (N t) (X n t))) :=
      (hN t).edist tendsto_const_nhds
    have hev : ∀ᶠ m in atTop, edist (X m t) (X n t) < 1 := by
      filter_upwards [eventually_ge_atTop K] with m hm
      rw [edist_comm]
      exact hK n hn m hm t
    have hle : edist (N t) (X n t) ≤ 1 :=
      le_of_tendsto hlim (hev.mono fun _ hm => hm.le)
    exact hle.trans_lt ENNReal.one_lt_top
  · have hhalfpos : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨K, hK⟩ := eventual_uniform_cauchy_of_lt_geometric hstep hZlt (ε / 2) hhalfpos
    filter_upwards [eventually_ge_atTop K] with n hn t
    have hlim : Tendsto (fun m => edist (X m t) (X n t)) atTop (𝓝 (edist (N t) (X n t))) :=
      (hN t).edist tendsto_const_nhds
    have hev : ∀ᶠ m in atTop, edist (X m t) (X n t) < ε / 2 := by
      filter_upwards [eventually_ge_atTop K] with m hm
      rw [edist_comm]
      exact hK n hn m hm t
    have hle : edist (N t) (X n t) ≤ ε / 2 :=
      le_of_tendsto hlim (hev.mono fun _ hm => hm.le)
    exact lt_of_le_of_lt hle (ENNReal.half_lt_self hε.ne' hεtop)

omit [𝓕.IsRightContinuous] in
/-- An almost sure limit of an `L²`-bounded martingale belongs to `L²`. -/
private lemma memLp_of_ae_tendsto_of_isL2BoundedMartingale
    {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedMartingale 𝓕 P M) {ξ : Ω → ℝ}
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) :
    MemLp ξ 2 P := by
  obtain ⟨η, hη_mem, hη_ae, -, -, -, -⟩ := exists_terminal_of_isL2BoundedMartingale hM
  have hξη : ξ =ᵐ[P] η := by
    filter_upwards [hξ, hη_ae] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  exact (memLp_congr_ae hξη).2 hη_mem

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The difference of two `L²`-bounded martingales is again one. -/
private lemma isL2BoundedMartingale_sub {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedMartingale 𝓕 P M)
    (hN : IsL2BoundedMartingale 𝓕 P N) :
    IsL2BoundedMartingale 𝓕 P (fun t ω ↦ M t ω - N t ω) where
  martingale := hM.martingale.sub hN.martingale
  isCadlag := by
    filter_upwards [hM.isCadlag, hN.isCadlag] with ω h1 h2
    exact h1.sub h2
  bounded := by
    refine lt_of_le_of_lt (iSup_le fun t ↦ ?_) (ENNReal.add_lt_top.2 ⟨hM.bounded, hN.bounded⟩)
    have hsub : eLpNorm (fun ω ↦ M t ω - N t ω) 2 P ≤
        eLpNorm (M t) 2 P + eLpNorm (-N t) 2 P := by
      have heq : (fun ω ↦ M t ω - N t ω) = fun ω ↦ M t ω + (-N t) ω := by
        funext ω
        change M t ω - N t ω = M t ω + -(N t ω)
        ring
      rw [heq]
      exact eLpNorm_add_le (by norm_num)
    calc eLpNorm (fun ω ↦ M t ω - N t ω) 2 P
        ≤ eLpNorm (M t) 2 P + eLpNorm (-N t) 2 P := hsub
      _ = eLpNorm (M t) 2 P + eLpNorm (N t) 2 P := by rw [eLpNorm_neg]
      _ ≤ (⨆ t, eLpNorm (M t) 2 P) + (⨆ t, eLpNorm (N t) 2 P) :=
            add_le_add (le_iSup (fun t ↦ eLpNorm (M t) 2 P) t)
              (le_iSup (fun t ↦ eLpNorm (N t) 2 P) t)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A uniform limit of right-continuous paths is right-continuous. -/
private lemma isRightContinuous_of_tendstoUniformly {X : ℕ → ℝ≥0 → ℝ} {N : ℝ≥0 → ℝ}
    (hunif : TendstoUniformly X N atTop)
    (hX : ∀ k, IsRightContinuous fun t ↦ X k t) :
    IsRightContinuous N := by
  intro a
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  have hunif_ev := (EMetric.tendstoUniformly_iff.1 hunif) (ENNReal.ofReal (ε / 4))
    (ENNReal.ofReal_pos.2 hε4)
  obtain ⟨k, hk⟩ := hunif_ev.exists
  have hk' : ∀ t, dist (N t) (X k t) < ε / 4 := by
    intro t
    rw [← ENNReal.ofReal_lt_ofReal_iff hε4, ← edist_dist]
    exact hk t
  have hXca := (Metric.continuousWithinAt_iff.1 (hX k a)) (ε / 4) hε4
  obtain ⟨δ, hδpos, hδ⟩ := hXca
  refine ⟨δ, hδpos, fun x hx hdist => ?_⟩
  have h1 : dist (N x) (X k x) < ε / 4 := hk' x
  have h2 : dist (X k x) (X k a) < ε / 4 := hδ hx hdist
  have h3 : dist (X k a) (N a) < ε / 4 := by
    rw [dist_comm]
    exact hk' a
  calc dist (N x) (N a)
      ≤ dist (N x) (X k x) + dist (X k x) (N a) := dist_triangle _ _ _
    _ ≤ dist (N x) (X k x) + (dist (X k x) (X k a) + dist (X k a) (N a)) := by
        gcongr
        exact dist_triangle _ _ _
    _ < ε / 4 + (ε / 4 + ε / 4) := by
        exact add_lt_add h1 (add_lt_add h2 h3)
    _ < ε := by linarith

/-- Step for [kallenberg2021], Lemma 18.4: if the terminal variables of a sequence of martingales in
`𝓜²` converge in `L²` to `ζ`, then there is a martingale `N` in `𝓜²` with terminal variable `ζ`, and
the maximal functions of `M n - N` converge to `0` in `L²`. -/
private theorem exists_mem_of_eLpNorm_tendsto (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℕ → ℝ≥0 → Ω → ℝ} (hM : ∀ n, IsL2BoundedMartingale 𝓕 P (M n))
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, ∀ᵐ ω ∂P, Tendsto (fun t ↦ M n t ω) atTop (𝓝 (ξ n ω)))
    {ζ : Ω → ℝ} (hζ : MemLp ζ 2 P)
    (hξζ : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P) atTop (𝓝 0)) :
    ∃ (N : ℝ≥0 → Ω → ℝ), IsL2BoundedMartingale 𝓕 P N ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ζ ω))) ∧
        Tendsto (fun n ↦ eLpNorm (totalSup fun t ω ↦ M n t ω - N t ω) 2 P) atTop (𝓝 0) := by
  classical
  set r : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹
  have hrpos : 0 < r := ENNReal.inv_pos.mpr (by norm_num)
  have hrlt : r < 1 := by
    rw [ENNReal.inv_lt_one]
    norm_num
  have hchoose (k : ℕ) : ∃ Nidx : ℕ, ∀ n ≥ Nidx,
      eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P ≤ r ^ (2 * k + 2) :=
    ENNReal.tendsto_atTop_zero.mp hξζ (r ^ (2 * k + 2)) (ENNReal.pow_pos hrpos _)
  choose Nidx hNidx using hchoose
  let φ : ℕ → ℕ := Nat.rec (Nidx 0) (fun k prev ↦ max (prev + 1) (Nidx (k + 1)))
  have hφ_bound (k : ℕ) : eLpNorm (fun ω ↦ ξ (φ k) ω - ζ ω) 2 P ≤ r ^ (2 * k + 2) := by
    cases k with
    | zero => exact hNidx 0 (φ 0) le_rfl
    | succ k => exact hNidx (k + 1) (φ (k + 1)) (le_max_right _ _)
  have hφ_succ (k : ℕ) : φ k < φ (k + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ hφ_succ
  let X : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ M (φ k) t ω
  let D : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ X (k + 1) t ω - X k t ω
  let Z : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ totalSup (D k) ω
  have hstep : ∀ k t ω, ‖X (k + 1) t ω - X k t ω‖ₑ ≤ Z k ω := by
    intro k t ω
    simpa [Z, D, totalSup] using le_iSup (fun s ↦ ‖D k s ω‖ₑ) t
  have hDmart (k : ℕ) : IsL2BoundedMartingale 𝓕 P (D k) := by
    have h := isL2BoundedMartingale_sub (hM (φ (k + 1))) (hM (φ k))
    simpa [D, X] using h
  have hDterm (k : ℕ) : ∀ᵐ ω ∂P, Tendsto (fun t ↦ D k t ω) atTop
      (𝓝 (ξ (φ (k + 1)) ω - ξ (φ k) ω)) := by
    filter_upwards [hξ (φ (k + 1)), hξ (φ k)] with ω h1 h2
    simpa [D, X] using h1.sub h2
  have hgeom_arith (k : ℕ) :
      (2 : ℝ≥0∞) * (r ^ (2 * k + 4) + r ^ (2 * k + 2)) ≤ r ^ (2 * k + 1) := by
    have hr4 : (4 : ℝ≥0∞) * r = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    have hr_le : r ≤ 1 := by
      rw [← hr4]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    have hle : r ^ (2 * k + 4) ≤ r ^ (2 * k + 2) :=
      pow_le_pow_right_of_le_one' hr_le (by omega)
    calc (2 : ℝ≥0∞) * (r ^ (2 * k + 4) + r ^ (2 * k + 2))
        ≤ 2 * (r ^ (2 * k + 2) + r ^ (2 * k + 2)) := by gcongr
      _ = 2 * (2 * r ^ (2 * k + 2)) := by
          congr 1
          exact (two_mul _).symm
      _ = 4 * r ^ (2 * k + 2) := by
          rw [← mul_assoc]
          congr 1
          norm_num
      _ = r ^ (2 * k + 1) := by
          have hpow : r ^ (2 * k + 2) = r * r ^ (2 * k + 1) := by
            have hk : 2 * k + 2 = (2 * k + 1) + 1 := by omega
            rw [hk, pow_succ']
          calc (4 : ℝ≥0∞) * r ^ (2 * k + 2)
              = (4 : ℝ≥0∞) * (r * r ^ (2 * k + 1)) := by rw [hpow]
            _ = (4 : ℝ≥0∞) * r * r ^ (2 * k + 1) := by rw [← mul_assoc]
            _ = r ^ (2 * k + 1) := by rw [hr4, one_mul]
  have hZ_bound (k : ℕ) : eLpNorm (Z k) 2 P ≤ r ^ (2 * k + 1) := by
    obtain ⟨ηk, -, hηk_ae, -, -, hηk_norm, -⟩ :=
      exists_terminal_of_isL2BoundedMartingale (hDmart k)
    have hηk_eq : ηk =ᵐ[P] fun ω ↦ ξ (φ (k + 1)) ω - ξ (φ k) ω := by
      filter_upwards [hηk_ae, hDterm k] with ω h1 h2
      exact tendsto_nhds_unique h1 h2
    have hsup : eLpNorm (Z k) 2 P ≤
        2 * eLpNorm (fun ω ↦ ξ (φ (k + 1)) ω - ξ (φ k) ω) 2 P := by
      have h := eLpNorm_totalSup_le_two_mul_of_isL2BoundedMartingale (hDmart k)
      have hnorm : eLpNorm (fun ω ↦ ξ (φ (k + 1)) ω - ξ (φ k) ω) 2 P =
          ⨆ t, eLpNorm (D k t) 2 P :=
        (eLpNorm_congr_ae hηk_eq).symm.trans hηk_norm
      change eLpNorm (totalSup (D k)) 2 P ≤ _
      rw [hnorm]
      exact h
    have htri : eLpNorm (fun ω ↦ ξ (φ (k + 1)) ω - ξ (φ k) ω) 2 P ≤
        r ^ (2 * (k + 1) + 2) + r ^ (2 * k + 2) := by
      have hadd := eLpNorm_add_le (p := 2) (μ := P)
        (f := fun ω ↦ ξ (φ (k + 1)) ω - ζ ω)
        (g := fun ω ↦ ζ ω - ξ (φ k) ω) (by norm_num)
      have hsum : ((fun ω ↦ ξ (φ (k + 1)) ω - ζ ω) +
          (fun ω ↦ ζ ω - ξ (φ k) ω)) = fun ω ↦ ξ (φ (k + 1)) ω - ξ (φ k) ω := by
        funext ω
        simp only [Pi.add_apply]
        ring
      have hneg : eLpNorm (fun ω ↦ ζ ω - ξ (φ k) ω) 2 P =
          eLpNorm (fun ω ↦ ξ (φ k) ω - ζ ω) 2 P := by
        have hnegfun : (fun ω ↦ ζ ω - ξ (φ k) ω) =
            -(fun ω ↦ ξ (φ k) ω - ζ ω) := by
          funext ω
          simp only [Pi.neg_apply]
          ring
        rw [hnegfun, eLpNorm_neg]
      rw [hsum, hneg] at hadd
      exact hadd.trans (add_le_add (hφ_bound (k + 1)) (hφ_bound k))
    calc eLpNorm (Z k) 2 P
        ≤ 2 * eLpNorm (fun ω ↦ ξ (φ (k + 1)) ω - ξ (φ k) ω) 2 P := hsup
      _ ≤ 2 * (r ^ (2 * (k + 1) + 2) + r ^ (2 * k + 2)) := by gcongr
      _ = 2 * (r ^ (2 * k + 4) + r ^ (2 * k + 2)) := by
          rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring]
      _ ≤ r ^ (2 * k + 1) := hgeom_arith k
  have hZlt_ae : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, Z k ω < r ^ k := by
    refine ae_eventually_lt_geometric_inv_four (P := P) (g := Z) ?_
    intro k
    exact hZ_bound k
  have hξmem (n : ℕ) : MemLp (ξ n) 2 P :=
    memLp_of_ae_tendsto_of_isL2BoundedMartingale (hM n) (hξ n)
  have hξ_enorm_ae : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ‖ξ (φ k) ω - ζ ω‖ₑ < r ^ k := by
    refine ae_eventually_lt_geometric_inv_four (P := P)
      (g := fun k ω ↦ ‖ξ (φ k) ω - ζ ω‖ₑ) ?_
    intro k
    have hle_pow : r ^ (2 * k + 2) ≤ r ^ (2 * k + 1) :=
      pow_le_pow_right_of_le_one' hrlt.le (by omega)
    have hmeas : AEStronglyMeasurable (fun ω ↦ ξ (φ k) ω - ζ ω) P :=
      ((hξmem (φ k)).sub hζ).aestronglyMeasurable
    calc eLpNorm (fun ω ↦ ‖ξ (φ k) ω - ζ ω‖ₑ) 2 P
        = eLpNorm (fun ω ↦ ξ (φ k) ω - ζ ω) 2 P :=
            eLpNorm_enorm (fun ω ↦ ξ (φ k) ω - ζ ω) hmeas
      _ ≤ r ^ (2 * k + 2) := hφ_bound k
      _ ≤ r ^ (2 * k + 1) := hle_pow
  have hξ_phi_conv : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ξ (φ k) ω) atTop (𝓝 (ζ ω)) := by
    filter_upwards [hξ_enorm_ae] with ω hω
    refine EMetric.tendsto_atTop.2 ?_
    intro ε hε
    have hpowsmall : ∀ᶠ k in atTop, r ^ k < ε :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hrlt).eventually (Iio_mem_nhds hε)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hω.and hpowsmall)
    refine ⟨K, fun k hk => ?_⟩
    have hk1 : ‖ξ (φ k) ω - ζ ω‖ₑ < r ^ k := (hK k hk).1
    have hk2 : r ^ k < ε := (hK k hk).2
    have hdist : edist (ξ (φ k) ω) (ζ ω) = ‖ξ (φ k) ω - ζ ω‖ₑ := rfl
    rw [hdist]
    exact lt_trans hk1 hk2
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if h : ∃ l : ℝ, Tendsto (fun k ↦ X k t ω) atTop (𝓝 l) then h.choose else 0
  have hNlim_of_good {ω : Ω} (hω : ∀ᶠ k in atTop, Z k ω < r ^ k) :
      ∀ t, Tendsto (fun k ↦ X k t ω) atTop (𝓝 (N t ω)) := by
    intro t
    have huc := eventual_uniform_cauchy_of_lt_geometric (X := fun k t' ↦ X k t' ω) (Z := Z) (ω := ω)
      (fun k t' ↦ hstep k t' ω) hω
    have hex : ∃ l : ℝ, Tendsto (fun k ↦ X k t ω) atTop (𝓝 l) := by
      refine cauchySeq_tendsto_of_complete ?_
      rw [EMetric.cauchySeq_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := huc ε hε
      exact ⟨K, fun m hm n hn ↦ hK m hm n hn t⟩
    simp only [N]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have hNlim_ae : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k ↦ X k t ω) atTop (𝓝 (N t ω)) := by
    filter_upwards [hZlt_ae] with ω hω
    exact hNlim_of_good hω
  have hpath_cad_ae : ∀ᵐ ω ∂P, ∀ k, IsCadlag fun t ↦ X k t ω :=
    ae_all_iff.2 fun k ↦ by simpa [X] using (hM (φ k)).isCadlag
  have hpath_term_ae : ∀ᵐ ω ∂P, ∀ k, Tendsto (fun t ↦ X k t ω) atTop (𝓝 (ξ (φ k) ω)) :=
    ae_all_iff.2 fun k ↦ by simpa [X] using hξ (φ k)
  have hN_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω := by
    filter_upwards [hZlt_ae, hpath_cad_ae] with ω hZω hcadω
    have hunif : TendstoUniformly (fun k t' ↦ X k t' ω) (fun t ↦ N t ω) atTop :=
      tendstoUniformly_of_eventual_lt_geometric (fun k t' ↦ hstep k t' ω) hZω (hNlim_of_good hZω)
    exact isRightContinuous_of_tendstoUniformly hunif
      (fun k ↦ (hcadω k).isRightContinuous)
  have hN_cond (t : ℝ≥0) : N t =ᵐ[P] P[ζ | 𝓕 t] := by
    have hM_measure : TendstoInMeasure P (fun k ↦ M (φ k) t) atTop (N t) := by
      refine tendstoInMeasure_of_tendsto_ae (fun k ↦ ?_) ?_
      · exact (((hM (φ k)).martingale.stronglyMeasurable t).measurable.mono (𝓕.le t) le_rfl).aestronglyMeasurable
      · filter_upwards [hNlim_ae] with ω hω
        exact hω t
    have hφ_tend : Tendsto φ atTop atTop := hφ_strict.tendsto_atTop
    have hξ_diff_phi : Tendsto (fun k ↦ eLpNorm (fun ω ↦ ξ (φ k) ω - ζ ω) 2 P) atTop (𝓝 0) :=
      hξζ.comp hφ_tend
    have hcond_L1 : Tendsto
        (fun k ↦ eLpNorm (P[ξ (φ k) | 𝓕 t] - P[ζ | 𝓕 t]) 1 P) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hξ_diff_phi
        (fun _ ↦ zero_le) (fun k ↦ ?_)
      calc eLpNorm (P[ξ (φ k) | 𝓕 t] - P[ζ | 𝓕 t]) 1 P
          = eLpNorm (P[fun ω ↦ ξ (φ k) ω - ζ ω | 𝓕 t]) 1 P := by
              refine eLpNorm_congr_ae ?_
              exact (condExp_sub ((hξmem (φ k)).integrable (by norm_num))
                (hζ.integrable (by norm_num)) (𝓕 t)).symm
        _ ≤ eLpNorm (fun ω ↦ ξ (φ k) ω - ζ ω) 1 P :=
              eLpNorm_condExp_le_eLpNorm (m := 𝓕 t) (μ := P) _ le_rfl
        _ ≤ eLpNorm (fun ω ↦ ξ (φ k) ω - ζ ω) 2 P :=
              eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    have hcond_measure : TendstoInMeasure P (fun k ↦ P[ξ (φ k) | 𝓕 t]) atTop (P[ζ | 𝓕 t]) :=
      tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≠ 0) hcond_L1
    have hM_eq_cond (k : ℕ) : M (φ k) t =ᵐ[P] P[ξ (φ k) | 𝓕 t] :=
      condExp_eq_of_isL2BoundedMartingale_tendsto (hM (φ k)) (hξ (φ k)) t
    have hM_measure_cond : TendstoInMeasure P (fun k ↦ M (φ k) t) atTop (P[ζ | 𝓕 t]) :=
      hcond_measure.congr (fun k ↦ (hM_eq_cond k).symm) EventuallyEq.rfl
    exact tendstoInMeasure_ae_unique hM_measure hM_measure_cond
  have hN_strong (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (N t) :=
    stronglyMeasurable_of_ae_eq_filtration h𝓕
      (stronglyMeasurable_condExp (μ := P) (m := 𝓕 t) (f := ζ)) (hN_cond t).symm
  have hN_mart : Martingale N 𝓕 P :=
    (martingale_condExp ζ 𝓕 P).congr hN_strong fun t ↦ (hN_cond t).symm
  have hN_bounded : (⨆ t, eLpNorm (N t) 2 P) < ∞ := by
    have hle (t : ℝ≥0) : eLpNorm (N t) 2 P ≤ eLpNorm ζ 2 P := by
      calc eLpNorm (N t) 2 P
          = eLpNorm (P[ζ | 𝓕 t]) 2 P := eLpNorm_congr_ae (hN_cond t)
        _ ≤ eLpNorm ζ 2 P := eLpNorm_condExp_le_eLpNorm (m := 𝓕 t) (μ := P) ζ (by norm_num)
    exact lt_of_le_of_lt (iSup_le hle) hζ
  have hN_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω := by
    obtain ⟨Z', -, hZ'cad, hZ'ver, -⟩ :=
      Kallenberg.martingale_exists_isCadlag_version (P := P) (𝓕 := 𝓕) hN_mart
    have hNZ : Indistinguishable P N Z' :=
      indistinguishable_of_forall_ae_eq_of_isRightContinuous hN_rc
        (Eventually.of_forall fun ω ↦ (hZ'cad ω).isRightContinuous) hZ'ver
    filter_upwards [hNZ] with ω hω
    have hfun : (fun t : ℝ≥0 ↦ N t ω) = fun t ↦ Z' t ω := funext fun t ↦ hω t
    rw [hfun]
    exact hZ'cad ω
  have hN_isL2 : IsL2BoundedMartingale 𝓕 P N := ⟨hN_mart, hN_cad, hN_bounded⟩
  have hN_terminal : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ζ ω)) := by
    filter_upwards [hZlt_ae, hpath_term_ae, hξ_phi_conv] with ω hZω htermω hξω
    have hunif : TendstoUniformly (fun k t' ↦ X k t' ω) (fun t ↦ N t ω) atTop :=
      tendstoUniformly_of_eventual_lt_geometric (fun k t' ↦ hstep k t' ω) hZω (hNlim_of_good hZω)
    have hfinite : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ∞ →
        ∃ K, ∀ t ≥ K, edist (N t ω) (ζ ω) < ε := by
      intro ε hε hεtop
      have hhalfpos : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
      have hqpos : 0 < (ε / 2) / 2 := ENNReal.div_pos hhalfpos.ne' (by norm_num)
      have hunif_ev : ∀ᶠ k in atTop, ∀ t, edist (N t ω) (X k t ω) < ε / 2 :=
        (EMetric.tendstoUniformly_iff.1 hunif) (ε / 2) hhalfpos
      have hξ_edist : Tendsto (fun k ↦ edist (ξ (φ k) ω) (ζ ω)) atTop (𝓝 0) := by
        have hconst : Tendsto (fun _ : ℕ ↦ ζ ω) atTop (𝓝 (ζ ω)) := tendsto_const_nhds
        simpa using hξω.edist hconst
      have hξ_ev : ∀ᶠ k in atTop, edist (ξ (φ k) ω) (ζ ω) < (ε / 2) / 2 :=
        hξ_edist.eventually (Iio_mem_nhds hqpos)
      obtain ⟨k0, hk0⟩ := (hunif_ev.and hξ_ev).exists
      have hk0u : ∀ t, edist (N t ω) (X k0 t ω) < ε / 2 := hk0.1
      have hk0ξ : edist (ξ (φ k0) ω) (ζ ω) < (ε / 2) / 2 := hk0.2
      have ht_edist : Tendsto (fun t ↦ edist (X k0 t ω) (ξ (φ k0) ω)) atTop (𝓝 0) := by
        have hconst : Tendsto (fun _ : ℝ≥0 ↦ ξ (φ k0) ω) atTop (𝓝 (ξ (φ k0) ω)) :=
          tendsto_const_nhds
        simpa using (htermω k0).edist hconst
      have ht_ev : ∀ᶠ t in atTop, edist (X k0 t ω) (ξ (φ k0) ω) < (ε / 2) / 2 :=
        ht_edist.eventually (Iio_mem_nhds hqpos)
      obtain ⟨K, hK⟩ := eventually_atTop.1 ht_ev
      refine ⟨K, fun t ht ↦ ?_⟩
      have h2 : edist (X k0 t ω) (ξ (φ k0) ω) < (ε / 2) / 2 := hK t ht
      have h23 : edist (X k0 t ω) (ζ ω) < ε / 2 := by
        calc edist (X k0 t ω) (ζ ω)
            ≤ edist (X k0 t ω) (ξ (φ k0) ω) + edist (ξ (φ k0) ω) (ζ ω) :=
              edist_triangle _ _ _
          _ < (ε / 2) / 2 + (ε / 2) / 2 := ENNReal.add_lt_add h2 hk0ξ
          _ = ε / 2 := ENNReal.add_halves (ε / 2)
      calc edist (N t ω) (ζ ω)
          ≤ edist (N t ω) (X k0 t ω) + edist (X k0 t ω) (ζ ω) := edist_triangle _ _ _
        _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hk0u t) h23
        _ = ε := ENNReal.add_halves ε
    refine EMetric.tendsto_atTop.2 ?_
    intro ε hε
    rcases eq_or_ne ε ∞ with rfl | hεtop
    · obtain ⟨K, hK⟩ := hfinite 1 zero_lt_one ENNReal.one_ne_top
      exact ⟨K, fun t ht ↦ lt_trans (hK t ht) ENNReal.one_lt_top⟩
    · obtain ⟨K, hK⟩ := hfinite ε hε hεtop
      exact ⟨K, fun t ht ↦ hK t ht⟩
  have htotal : Tendsto (fun n ↦ eLpNorm (totalSup fun t ω ↦ M n t ω - N t ω) 2 P)
      atTop (𝓝 0) := by
    have hdouble : Tendsto (fun n ↦ (2 : ℝ≥0∞) *
        eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul hξζ
        (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdouble
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    have hDmart : IsL2BoundedMartingale 𝓕 P (fun t ω ↦ M n t ω - N t ω) :=
      isL2BoundedMartingale_sub (hM n) hN_isL2
    have hDterm : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M n t ω - N t ω) atTop
        (𝓝 (ξ n ω - ζ ω)) := by
      filter_upwards [hξ n, hN_terminal] with ω h1 h2
      simpa using h1.sub h2
    have hsup := eLpNorm_totalSup_le_two_mul_of_isL2BoundedMartingale hDmart
    have hDbound (t : ℝ≥0) : eLpNorm (fun ω ↦ M n t ω - N t ω) 2 P ≤
        eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P := by
      calc eLpNorm (fun ω ↦ M n t ω - N t ω) 2 P
          = eLpNorm (P[fun ω ↦ ξ n ω - ζ ω | 𝓕 t]) 2 P :=
              eLpNorm_congr_ae (condExp_eq_of_isL2BoundedMartingale_tendsto hDmart hDterm t)
        _ ≤ eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P :=
              eLpNorm_condExp_le_eLpNorm (m := 𝓕 t) (μ := P) _ (by norm_num)
    calc eLpNorm (totalSup fun t ω ↦ M n t ω - N t ω) 2 P
        ≤ 2 * (⨆ t, eLpNorm (fun ω ↦ M n t ω - N t ω) 2 P) := hsup
      _ ≤ 2 * eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P := by
          gcongr
          exact iSup_le hDbound
  exact ⟨N, hN_isL2, hN_terminal, htotal⟩

/-- Step for [kallenberg2021], Lemma 18.4, for processes: if `M n` is a sequence in `𝓜²` whose
terminal variables `ξ n` form a Cauchy sequence in `L²`, then there is `N` in `𝓜²`, with terminal
variable `ζ`, such that `‖ξ n - ζ‖₂ → 0` and `‖(M n - N)*‖₂ → 0`. -/
theorem exists_isL2BoundedMartingale_of_cauchy (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℕ → ℝ≥0 → Ω → ℝ} (hM : ∀ n, IsL2BoundedMartingale 𝓕 P (M n))
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, ∀ᵐ ω ∂P, Tendsto (fun t ↦ M n t ω) atTop (𝓝 (ξ n ω)))
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ i ≥ K, ∀ j ≥ K,
      eLpNorm (fun ω ↦ ξ i ω - ξ j ω) 2 P < ε) :
    ∃ (N : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ), IsL2BoundedMartingale 𝓕 P N ∧ MemLp ζ 2 P ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ζ ω))) ∧
        Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξ n ω - ζ ω) 2 P) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ eLpNorm (totalSup fun t ω ↦ M n t ω - N t ω) 2 P) atTop (𝓝 0) := by
  have hξmem (n : ℕ) : MemLp (ξ n) 2 P :=
    memLp_of_ae_tendsto_of_isL2BoundedMartingale (hM n) (hξ n)
  obtain ⟨ζ, hζmem, hξζ⟩ := exists_limit_of_cauchy_terminal hξmem hcauchy
  obtain ⟨N, hN, hNterm, htotal⟩ :=
    exists_mem_of_eLpNorm_tendsto h𝓕 hM hξ hζmem hξζ
  exact ⟨N, ζ, hN, hζmem, hNterm, hξζ, htotal⟩

/-- [kallenberg2021], start of Chapter 20: the class `𝓜²` is the Hilbert space of the variables of
`L²` that are measurable for `⋁_t 𝓕 t`. Such a variable `ξ` is the limit `M_∞` of a martingale `M`
of `𝓜²`, almost surely unique, with norm `‖M_∞‖₂ = sup_t ‖M_t‖₂`, and conversely. -/
theorem mem_lpMeas_iff_exists_isL2BoundedMartingale_and_unique (h𝓕 : 𝓕.IsCompleteFor P) (ξ : Lp ℝ 2 P) :
    (ξ ∈ lpMeas ℝ ℝ (⨆ t, 𝓕 t) 2 P ↔ ∃ M : ℝ≥0 → Ω → ℝ, IsL2BoundedMartingale 𝓕 P M ∧
      ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) ∧
      ∀ M M' : ℝ≥0 → Ω → ℝ, IsL2BoundedMartingale 𝓕 P M → IsL2BoundedMartingale 𝓕 P M' →
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) → (∀ᵐ ω ∂P, Tendsto (fun t ↦ M' t ω) atTop (𝓝 (ξ ω))) →
          Indistinguishable P M M' ∧ ‖ξ‖ₑ = ⨆ t, eLpNorm (M t) 2 P := by
  constructor
  · constructor
    · intro hξ
      exact exists_isL2BoundedMartingale_of_mem_lpMeas h𝓕 hξ
    · rintro ⟨M, hM, hξM⟩
      exact mem_lpMeas_of_isL2BoundedMartingale_tendsto hM hξM
  · intro M M' hM hM' hξM hξM'
    constructor
    · have hcondM := condExp_eq_of_isL2BoundedMartingale_tendsto hM hξM
      have hcondM' := condExp_eq_of_isL2BoundedMartingale_tendsto hM' hξM'
      have hrcM : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω :=
        hM.isCadlag.mono fun ω hω ↦ hω.isRightContinuous
      have hrcM' : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M' t ω :=
        hM'.isCadlag.mono fun ω hω ↦ hω.isRightContinuous
      refine indistinguishable_of_forall_ae_eq_of_isRightContinuous hrcM hrcM' fun t ↦ ?_
      exact (hcondM t).trans (hcondM' t).symm
    · obtain ⟨η, -, hη_ae, -, -, hnorm, -⟩ :=
        exists_terminal_of_isL2BoundedMartingale hM
      have hξη : (ξ : Ω → ℝ) =ᵐ[P] η := by
        filter_upwards [hξM, hη_ae] with ω h1 h2
        exact tendsto_nhds_unique h1 h2
      calc ‖ξ‖ₑ = eLpNorm (ξ : Ω → ℝ) 2 P := Lp.enorm_def ξ
        _ = eLpNorm η 2 P := eLpNorm_congr_ae hξη
        _ = ⨆ t, eLpNorm (M t) 2 P := hnorm

/-- [kallenberg2021], start of Chapter 20: `𝓜²` is complete, and `𝓜²_0`, given by the condition
`M_0 = 0`, is a closed subspace. Both are seen here as sets of terminal variables in `L²`. -/
theorem isClosed_terminal_isL2BoundedMartingale (h𝓕 : 𝓕.IsCompleteFor P) :
    IsClosed {ξ : Lp ℝ 2 P | ∃ M : ℝ≥0 → Ω → ℝ, IsL2BoundedMartingale 𝓕 P M ∧
      ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))} ∧
      IsClosed {ξ : Lp ℝ 2 P | ∃ M : ℝ≥0 → Ω → ℝ, IsL2BoundedMartingale 𝓕 P M ∧ (∀ᵐ ω ∂P, M 0 ω = 0) ∧
        ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))} := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hm : (⨆ t : ℝ≥0, 𝓕 t) ≤ m := iSup_le fun t ↦ 𝓕.le t
  have hclosed_lp : IsClosed (lpMeas ℝ ℝ (⨆ t : ℝ≥0, 𝓕 t) 2 P : Set (Lp ℝ 2 P)) := by
    have h := MeasureTheory.isClosed_aestronglyMeasurable (F := ℝ) (p := 2)
      (m := ⨆ t : ℝ≥0, 𝓕 t) (m0 := m) (μ := P) hm
    convert h using 1
    ext ξ
    exact (mem_lpMeas_iff_aestronglyMeasurable (F := ℝ) (𝕜 := ℝ) (p := 2)
      (m := ⨆ t : ℝ≥0, 𝓕 t) (μ := P)).symm
  let S1 : Set (Lp ℝ 2 P) := {ξ : Lp ℝ 2 P | ∃ M : ℝ≥0 → Ω → ℝ, IsL2BoundedMartingale 𝓕 P M ∧
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))}
  have hS1 : S1 = (lpMeas ℝ ℝ (⨆ t : ℝ≥0, 𝓕 t) 2 P : Set (Lp ℝ 2 P)) := by
    ext ξ
    exact ((mem_lpMeas_iff_exists_isL2BoundedMartingale_and_unique (P := P) (𝓕 := 𝓕) h𝓕 ξ).1).symm
  have hclosed1 : IsClosed S1 := by
    rw [hS1]
    exact hclosed_lp
  have hclosed_ce : IsClosed {ξ : Lp ℝ 2 P | condExpL2 ℝ ℝ (𝓕.le 0) ξ = 0} :=
    isClosed_eq (condExpL2 ℝ ℝ (𝓕.le 0)).continuous continuous_const
  have hcondL2_iff (ξ : Lp ℝ 2 P) :
      condExpL2 ℝ ℝ (𝓕.le 0) ξ = 0 ↔ P[(ξ : Ω → ℝ) | 𝓕 0] =ᵐ[P] 0 := by
    have hmem : MemLp (ξ : Ω → ℝ) 2 P := Lp.memLp ξ
    have htoLp : MemLp.toLp (ξ : Ω → ℝ) hmem = ξ := Lp.toLp_coeFn ξ hmem
    have h1 : ((condExpL2 ℝ ℝ (𝓕.le 0) ξ : lpMeas ℝ ℝ (𝓕 0) 2 P) : Ω → ℝ) =ᵐ[P]
        P[(ξ : Ω → ℝ) | 𝓕 0] := by
      have h := hmem.condExpL2_ae_eq_condExp (E := ℝ) (𝕜 := ℝ) (m := 𝓕 0) (m₀ := m)
        (μ := P) (𝓕.le 0)
      rwa [htoLp] at h
    constructor
    · intro hc
      have hval : ((condExpL2 ℝ ℝ (𝓕.le 0) ξ : lpMeas ℝ ℝ (𝓕 0) 2 P) : Lp ℝ 2 P) = 0 := by
        rw [hc]
        rfl
      have hzero : ((condExpL2 ℝ ℝ (𝓕.le 0) ξ : lpMeas ℝ ℝ (𝓕 0) 2 P) : Ω → ℝ) =ᵐ[P] 0 := by
        rw [hval]
        exact Lp.coeFn_zero _ _ _
      exact h1.symm.trans hzero
    · intro hz
      have hzero : ((condExpL2 ℝ ℝ (𝓕.le 0) ξ : lpMeas ℝ ℝ (𝓕 0) 2 P) : Ω → ℝ) =ᵐ[P] 0 :=
        h1.trans hz
      have hLp : ((condExpL2 ℝ ℝ (𝓕.le 0) ξ : lpMeas ℝ ℝ (𝓕 0) 2 P) : Lp ℝ 2 P) = 0 := by
        refine Lp.ext ?_
        filter_upwards [hzero] with ω hω
        simpa using hω
      exact Subtype.ext hLp
  let S0 : Set (Lp ℝ 2 P) := {ξ : Lp ℝ 2 P | ∃ M : ℝ≥0 → Ω → ℝ, IsL2BoundedMartingale 𝓕 P M ∧
    (∀ᵐ ω ∂P, M 0 ω = 0) ∧
      ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))}
  have hS0 : S0 = S1 ∩ {ξ : Lp ℝ 2 P | condExpL2 ℝ ℝ (𝓕.le 0) ξ = 0} := by
    ext ξ
    constructor
    · rintro ⟨M, hM, hM0, hξM⟩
      refine ⟨⟨M, hM, hξM⟩, ?_⟩
      have hcond := condExp_eq_of_isL2BoundedMartingale_tendsto hM hξM 0
      have hz : P[(ξ : Ω → ℝ) | 𝓕 0] =ᵐ[P] 0 := by
        filter_upwards [hcond, hM0] with ω h1 h2
        rw [← h1]
        exact h2
      exact (hcondL2_iff ξ).2 hz
    · rintro ⟨⟨M, hM, hξM⟩, hce⟩
      have hz : P[(ξ : Ω → ℝ) | 𝓕 0] =ᵐ[P] 0 := (hcondL2_iff ξ).1 hce
      have hcond := condExp_eq_of_isL2BoundedMartingale_tendsto hM hξM 0
      have hM0 : ∀ᵐ ω ∂P, M 0 ω = 0 := by
        filter_upwards [hcond, hz] with ω h1 h2
        rw [h1]
        exact h2
      exact ⟨M, hM, hM0, hξM⟩
  exact ⟨hclosed1, by
    change IsClosed S0
    rw [hS0]
    exact hclosed1.inter hclosed_ce⟩

end Main

end Kallenberg.Internal.Semimartingales
