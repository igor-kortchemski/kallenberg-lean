/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Internal.Martingale.ContinuousTime
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Data.NNRat.Lemmas
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Auxiliary results

Terminal variables of the martingales of 𝓜², and the space of these variables.

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.SquareIntegrable`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-! ### Auxiliary lemmas -/

/-- Between two nonnegative reals there is a nonnegative rational. -/
private lemma exists_nnrat_between_of_lt {a b : ℝ≥0} (h : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, hq0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  lift q to ℚ≥0 using hq0
  have hq : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    ext
    have h3 : ((q : ℝ≥0) : ℝ) = (q : ℝ) := map_nnratCast NNReal.toRealHom q
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 q.coe_nonneg), h3]
    simp
  rw [hq] at h1 h2
  exact ⟨q, h1, h2⟩

/-- The nonnegative rationals are dense in the nonnegative reals. -/
private lemma denseRange_nnrat_cast : DenseRange (fun q : ℚ≥0 ↦ (q : ℝ≥0)) :=
  dense_of_exists_between fun a b hab ↦ by
    obtain ⟨q, h1, h2⟩ := exists_nnrat_between_of_lt hab
    exact ⟨(q : ℝ≥0), ⟨q, rfl⟩, h1, h2⟩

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

/-- An `L²`-bounded continuous martingale with an a.s. limit `ξ` satisfies `M t = E(ξ | 𝓕 t)`. -/
private lemma condExp_eq_of_tendsto_eLpNorm {M : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedContinuousMartingale 𝓕 P M) {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P)
    (hL2 : Tendsto (fun t ↦ eLpNorm (M t - ξ) 2 P) atTop (𝓝 0)) :
    ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t] := by
  have hL1 : Tendsto (fun t ↦ eLpNorm (M t - ξ) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL2 (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  intro t
  exact ae_eq_condExp_of_tendsto_eLpNorm hM.martingale (hξ.integrable (by norm_num)) hL1 t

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

/-! ### Terminal variables -/

/-- [kallenberg2021], before Lemma 18.4: if `M` is an `L²`-bounded continuous martingale and `ξ`
is an almost sure limit of `M t` as `t → ∞`, then `M t = E (ξ | 𝓕 t)` almost surely. -/
theorem IsL2BoundedContinuousMartingale.condExp_eq {M : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedContinuousMartingale 𝓕 P M) {ξ : Ω → ℝ}
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) :
    ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t] := by
  obtain ⟨η, hη_mem, hη_L2⟩ :=
    (Kallenberg.martingale_exists_tendsto_eLpNorm_iff hM.martingale (p := 2)
      (by norm_num) (by norm_num)).2 hM.bounded
  have hM_meas (t : ℝ≥0) : Measurable (M t) :=
    (hM.martingale.stronglyMeasurable t).measurable.mono (𝓕.le t) le_rfl
  have hη_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (η ω)) :=
    ae_tendsto_of_tendsto_eLpNorm_and_exists (fun t ↦ (hM_meas t).aestronglyMeasurable) hη_L2
      (hξ.mono fun ω hω ↦ ⟨ξ ω, hω⟩)
  have hξη : ξ =ᵐ[P] η := by
    filter_upwards [hξ, hη_ae] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  intro t
  exact (condExp_eq_of_tendsto_eLpNorm hM hη_mem hη_L2 t).trans
    (condExp_congr_ae hξη).symm

/-- [kallenberg2021], Theorem 9.17 with `p = q = 2`: the total supremum of an `L²`-bounded
continuous martingale with terminal variable `ξ` has `L²` norm at most `2 ‖ξ‖₂`. -/
theorem eLpNorm_totalSup_le_two_mul {M : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (hM : IsL2BoundedContinuousMartingale 𝓕 P M)
    (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) :
    eLpNorm (totalSup M) 2 P ≤ 2 * eLpNorm ξ 2 P := by
  classical
  have hM_cond := IsL2BoundedContinuousMartingale.condExp_eq hM hξ
  have hM_le (t : ℝ≥0) : eLpNorm (M t) 2 P ≤ eLpNorm ξ 2 P := by
    calc eLpNorm (M t) 2 P
        = eLpNorm (P[ξ | 𝓕 t]) 2 P := eLpNorm_congr_ae (hM_cond t)
      _ ≤ eLpNorm ξ 2 P := eLpNorm_condExp_le_eLpNorm (m := 𝓕 t) (μ := P) ξ (by norm_num)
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
  let C : ℝ≥0∞ := 2 * eLpNorm ξ 2 P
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
    have hcmp := Kallenberg.eLpNorm_iSup_enorm_le (M := Mℚ) (𝓕 := 𝓕ℚ) hMℚ
      (p := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num) (n : ℚ≥0)
    have hcmp' : eLpNorm (Gnat n) 2 P ≤ 2 * eLpNorm (Mℚ (n : ℚ≥0)) 2 P := by
      simpa [Gnat, G, ENNReal.ofReal_ofNat] using hcmp
    calc eLpNorm (Gnat n) (ENNReal.ofReal (2 : ℝ)) P
        = eLpNorm (Gnat n) 2 P := by rw [ENNReal.ofReal_ofNat]
      _ ≤ 2 * eLpNorm (Mℚ (n : ℚ≥0)) 2 P := hcmp'
      _ ≤ 2 * eLpNorm ξ 2 P := by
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
  have hS_eq : totalSup M =ᵐ[P] G_all := by
    filter_upwards [hM.continuous] with ω hcont
    have hrc : IsRightContinuous fun t : ℝ≥0 ↦ M t ω := hcont.isRightContinuous
    rw [totalSup_eq_iSup_rat M ω hrc]
  calc eLpNorm (totalSup M) 2 P
      = eLpNorm G_all 2 P := eLpNorm_congr_ae hS_eq
    _ = eLpNorm G_all (ENNReal.ofReal (2 : ℝ)) P := by rw [ENNReal.ofReal_ofNat]
    _ ≤ C := hInf_le

omit [IsProbabilityMeasure P] in
/-- Two processes with almost surely continuous paths, almost surely equal at each time, are
indistinguishable. -/
theorem indistinguishable_of_forall_ae_eq {E : Type*} [TopologicalSpace E] [T2Space E]
    {M N : ℝ≥0 → Ω → E}
    (hM : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω)
    (hN : ∀ᵐ ω ∂P, Continuous fun t ↦ N t ω)
    (h : ∀ t, M t =ᵐ[P] N t) :
    Indistinguishable P M N := by
  classical
  have hq : ∀ q : ℚ≥0, M (q : ℝ≥0) =ᵐ[P] N (q : ℝ≥0) := fun q ↦ h (q : ℝ≥0)
  have hq_all : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, M (q : ℝ≥0) ω = N (q : ℝ≥0) ω :=
    ae_all_iff.2 hq
  filter_upwards [hq_all, hM, hN] with ω hqω hcM hcN
  have hEqOn : Set.EqOn (fun t ↦ M t ω) (fun t ↦ N t ω)
      (Set.range fun q : ℚ≥0 ↦ (q : ℝ≥0)) := by
    rintro x ⟨q, rfl⟩
    exact hqω q
  have hfun : (fun t ↦ M t ω) = fun t ↦ N t ω :=
    Continuous.ext_on denseRange_nnrat_cast hcM hcN hEqOn
  intro t
  exact congr_fun hfun t

/-- [kallenberg2021], before Lemma 18.4: a martingale `M` of `𝓜²` has a terminal variable `M_∞` in
`L²`, the limit of `M_t` almost surely and in `L²`, with `M_t = E (M_∞ | 𝓕 t)`. Its norm is
`sup_t ‖M_t‖₂`, and `‖M*‖₂ ≤ 2 ‖M_∞‖₂`. -/
theorem exists_terminal_of_isL2BoundedContinuousMartingale {M : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedContinuousMartingale 𝓕 P M) :
    ∃ ξ : Ω → ℝ, MemLp ξ 2 P ∧ (∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) ∧
      Tendsto (fun t ↦ eLpNorm (fun ω ↦ M t ω - ξ ω) 2 P) atTop (𝓝 0) ∧
      (∀ t, M t =ᵐ[P] P[ξ | 𝓕 t]) ∧
        eLpNorm ξ 2 P = ⨆ t, eLpNorm (M t) 2 P ∧ eLpNorm (totalSup M) 2 P ≤ 2 * eLpNorm ξ 2 P := by
  obtain ⟨ξ, hξ_mem, hξ_L2⟩ :=
    (Kallenberg.martingale_exists_tendsto_eLpNorm_iff hM.martingale (p := 2)
      (by norm_num) (by norm_num)).2 hM.bounded
  have hM_meas (t : ℝ≥0) : Measurable (M t) :=
    (hM.martingale.stronglyMeasurable t).measurable.mono (𝓕.le t) le_rfl
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω :=
    hM.continuous.mono fun ω hω ↦ hω.isRightContinuous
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
    ae_tendsto_of_tendsto_eLpNorm_and_exists (fun t ↦ (hM_meas t).aestronglyMeasurable)
      hξ_L2 h_exists
  have hcond : ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t] :=
    condExp_eq_of_tendsto_eLpNorm hM hξ_mem hξ_L2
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
  have hmax : eLpNorm (totalSup M) 2 P ≤ 2 * eLpNorm ξ 2 P :=
    eLpNorm_totalSup_le_two_mul hM hξ_ae
  exact ⟨ξ, hξ_mem, hξ_ae, hξ_L2, hcond, hnorm, hmax⟩

/-- Check of `continuousMartingaleL2`: `M ↦ M_∞` is a bijection from `𝓜²`, up to
indistinguishability, onto this space, and the norm is `‖M_∞‖₂`. -/
theorem continuousMartingaleL2_correspondence :
    (∀ M, IsL2BoundedContinuousMartingale 𝓕 P M → ∃! ξ : Lp ℝ 2 P, ξ ∈ continuousMartingaleL2 𝓕 P ∧
      ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) ∧
      (∀ ξ : continuousMartingaleL2 𝓕 P, ∃ M, IsL2BoundedContinuousMartingale 𝓕 P M ∧
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 ((ξ : Lp ℝ 2 P) ω))) ∧ ‖ξ‖ₑ = ⨆ t, eLpNorm (M t) 2 P) ∧
        ∀ M N, IsL2BoundedContinuousMartingale 𝓕 P M → IsL2BoundedContinuousMartingale 𝓕 P N → ∀ ξ : Ω → ℝ,
          (∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))) →
            (∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω))) → Indistinguishable P M N := by
  refine ⟨?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨ξ0, hξ0_mem, hξ0_ae, hξ0_L2, hcond, hnorm, hmax⟩ :=
      exists_terminal_of_isL2BoundedContinuousMartingale hM
    let ξLp : Lp ℝ 2 P := hξ0_mem.toLp ξ0
    have hξLp_coe : (ξLp : Ω → ℝ) =ᵐ[P] ξ0 := hξ0_mem.coeFn_toLp
    have hξLp_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 ((ξLp : Ω → ℝ) ω)) := by
      filter_upwards [hξ0_ae, hξLp_coe] with ω h1 h2
      rwa [← h2] at h1
    refine ⟨ξLp, ⟨?_, hξLp_ae⟩, ?_⟩
    · exact ⟨M, hM, hξLp_ae⟩
    · rintro ζ ⟨_, hζ_ae⟩
      have hζ_eq : (ξLp : Ω → ℝ) =ᵐ[P] (ζ : Ω → ℝ) := by
        filter_upwards [hξLp_ae, hζ_ae] with ω h1 h2
        exact tendsto_nhds_unique h1 h2
      exact (Lp.ext hζ_eq).symm
  · rintro ξ
    obtain ⟨M, hM, hM_ae⟩ := ξ.2
    obtain ⟨ξ0, hξ0_mem, hξ0_ae, hξ0_L2, hcond, hnorm, hmax⟩ :=
      exists_terminal_of_isL2BoundedContinuousMartingale hM
    have hξ0_eq : ξ0 =ᵐ[P] (ξ : Lp ℝ 2 P) := by
      filter_upwards [hξ0_ae, hM_ae] with ω h1 h2
      exact tendsto_nhds_unique h1 h2
    have hnorm_eq : eLpNorm ξ0 2 P = ‖ξ‖ₑ := by
      calc eLpNorm ξ0 2 P = eLpNorm (ξ : Lp ℝ 2 P) 2 P := eLpNorm_congr_ae hξ0_eq
        _ = ‖(ξ : Lp ℝ 2 P)‖ₑ := (Lp.enorm_def _).symm
        _ = ‖ξ‖ₑ := rfl
    exact ⟨M, hM, hM_ae, hnorm_eq.symm.trans hnorm⟩
  · intro M N hM hN ξ hξM hξN
    have hMcond := IsL2BoundedContinuousMartingale.condExp_eq hM hξM
    have hNcond := IsL2BoundedContinuousMartingale.condExp_eq hN hξN
    exact indistinguishable_of_forall_ae_eq hM.continuous hN.continuous fun t ↦
      (hMcond t).trans (hNcond t).symm

end Kallenberg.Internal.StochasticCalculus
