/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsMartingaleEmbedding
public import Mathlib.Probability.Independence.Integration
public import Kallenberg.Internal.LimitTheorems.Convergence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Kallenberg.Brownian.StrongMarkov

/-! # Auxiliary results: Check: a Brownian motion at fixed times is embedded in itself

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.MartingaleEmbedding`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- If `f : Ω → ℝ≥0∞` is measurable and its generated σ-field is independent of `𝓖`, then its
conditional lower Lebesgue expectation given `𝓖` is almost everywhere the constant integral of
`f` against the probability measure `P`. -/
theorem condLExp_eq_lintegral_of_indep {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m)
    {f : Ω → ℝ≥0∞} (hf : Measurable[m] f)
    (hind : Indep (MeasurableSpace.comap f inferInstance) 𝓖 P) :
    P⁻[f | 𝓖] =ᵐ[P] fun _ ↦ ∫⁻ ω, f ω ∂P := by
  let I : ℝ≥0∞ := ∫⁻ ω, f ω ∂P
  refine (ae_eq_condLExp (mΩ := 𝓖) (Y := fun _ : Ω ↦ I) (hm := h𝓖) P f measurable_const ?_).symm
  intro s hs
  have hs_amb : MeasurableSet[m] s := h𝓖 s hs
  let g : Ω → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hg_amb : Measurable[m] g := measurable_const.indicator hs_amb
  have hg_G : Measurable[𝓖] g := measurable_const.indicator hs
  have hind_fg : IndepFun f g P :=
    (IndepFun_iff_Indep f g P).2 (indep_of_indep_of_le_right hind hg_G.comap_le)
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (μ := P) hf hg_amb hind_fg
  calc
    ∫⁻ ω in s, I ∂P = I * P s := setLIntegral_const s I
    _ = I * (∫⁻ ω, g ω ∂P) := by
      have hgint : ∫⁻ ω, g ω ∂P = P s := by
        simpa [g] using lintegral_indicator_const (μ := P) hs_amb (1 : ℝ≥0∞)
      rw [hgint]
    _ = ∫⁻ ω, g ω * f ω ∂P := by
      simpa [I, mul_comm] using hprod.symm
    _ = ∫⁻ ω, s.indicator f ω ∂P := by
      refine lintegral_congr fun ω => ?_
      by_cases h : ω ∈ s <;> simp [g, h]
    _ = ∫⁻ ω in s, f ω ∂P := lintegral_indicator (μ := P) hs_amb f

/-- The second moment of `N(0, v)` as a lower Lebesgue integral is `v`. -/
private theorem lintegral_enorm_sq_gaussianReal (v : ℝ≥0) :
    ∫⁻ x : ℝ, ‖x‖ₑ ^ 2 ∂(gaussianReal 0 v) = (v : ℝ≥0∞) := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) :=
    memLp_id_gaussianReal (μ := 0) (v := v) 2
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := hmem.integrable_sq
  have hvar : (v : ℝ) = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) := by
    have h := variance_eq_integral (μ := gaussianReal 0 v) (X := id) measurable_id.aemeasurable
    rw [variance_id_gaussianReal] at h
    simpa using h
  have hlin : (v : ℝ≥0∞) = ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 v) := by
    rw [← ENNReal.ofReal_coe_nnreal, hvar]
    exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ sq_nonneg x)
  rw [hlin]
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-- The second moment of a real pre-Brownian increment over `[a, b]` is `b - a`. -/
private theorem lintegral_enorm_sq_sub_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫⁻ ω, ‖B b ω - B a ω‖ₑ ^ 2 ∂P = ((b - a : ℝ≥0) : ℝ≥0∞) := by
  have hlaw : HasLaw (fun ω ↦ B b ω - B a ω) (gaussianReal 0 (nndist b.1 a.1)) P :=
    hB.hasLaw_sub b a
  have h := hlaw.lintegral_comp (f := fun x : ℝ ↦ ‖x‖ₑ ^ 2)
    ((measurable_enorm.pow_const 2).aemeasurable)
  rw [lintegral_enorm_sq_gaussianReal] at h
  have hdist : nndist b.1 a.1 = b - a := by
    ext
    rw [coe_nndist, NNReal.coe_sub hab, Real.dist_eq]
    exact abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hab))
  rw [hdist] at h
  exact h

section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Check of `IsSkorohodEmbedding`: the values of a Brownian motion at fixed times
`0 = t 0 ≤ t 1 ≤ ⋯` are embedded in it at these times. -/
theorem isSkorohodEmbedding_const {𝓑 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓑 P B) {t : ℕ → ℝ≥0}
    (h0 : t 0 = 0) (ht : Monotone t) :
    IsSkorohodEmbedding 𝓑 P (fun n ↦ B (t n)) B fun n _ ↦ t n := by
  have : IsProbabilityMeasure P := hB.isBrownianReal.isGaussianProcess.isProbabilityMeasure
  let M : ℕ → Ω → ℝ := fun n ω ↦ B (t n) ω
  let τ : ℕ → Ω → ℝ≥0 := fun n _ ↦ t n
  let X : ℕ → Ω → ℝ := fun n ω ↦ B (t (n + 1)) ω - B (t n) ω
  let h : ℕ → ℝ≥0 := fun n ↦ t (n + 1) - t n
  let 𝓕p : ℕ → MeasurableSpace Ω := fun n ↦
    ⨆ k ≤ n, MeasurableSpace.comap (fun ω ↦ (M k ω, τ k ω)) inferInstance
  let 𝓖 : ℕ → MeasurableSpace Ω := fun n ↦
    ⨆ k ≤ n, MeasurableSpace.comap (M k) inferInstance
  change IsSkorohodEmbedding 𝓑 P M B τ
  have hBmeas (s : ℝ≥0) : Measurable[m] (B s) :=
    (hB.hasIndepFutureIncrements.adapted s).mono (𝓑.le s) le_rfl
  have hMmeas (n : ℕ) : Measurable[m] (M n) := hBmeas (t n)
  have hXmeas (n : ℕ) : Measurable[m] (X n) :=
    (hBmeas (t (n + 1))).sub (hBmeas (t n))
  have h𝓕p_le (n : ℕ) : 𝓕p n ≤ m := by
    refine iSup₂_le fun k _ ↦ ?_
    have hpair : Measurable[m] (fun ω ↦ (M k ω, τ k ω)) :=
      (hMmeas k).prodMk measurable_const
    exact hpair.comap_le
  have h𝓖_le_B (n : ℕ) : 𝓖 n ≤ 𝓑 (t n) := by
    refine iSup₂_le fun k hk ↦ ?_
    exact ((hB.hasIndepFutureIncrements.adapted (t k)).comap_le).trans (𝓑.mono (ht hk))
  have h𝓖_le_m (n : ℕ) : 𝓖 n ≤ m := (h𝓖_le_B n).trans (𝓑.le (t n))
  have hX_ind (n : ℕ) :
      Indep (MeasurableSpace.comap (X n) inferInstance) (𝓑 (t n)) P :=
    (Kallenberg.hasIndepFutureIncrements_iff_forall_le.1
      hB.hasIndepFutureIncrements).2 (t n) (t (n + 1)) (ht (Nat.le_succ n))
  have hpow_meas (n k : ℕ) :
      Measurable[m] (fun ω ↦ ‖X n ω‖ₑ ^ k) :=
    (hXmeas n).enorm.pow_const k
  have hpow_ind (n k : ℕ) :
      Indep (MeasurableSpace.comap (fun ω ↦ ‖X n ω‖ₑ ^ k) inferInstance) (𝓖 n) P := by
    have hcomap :
        MeasurableSpace.comap (fun ω ↦ ‖X n ω‖ₑ ^ k) inferInstance ≤
          MeasurableSpace.comap (X n) inferInstance := by
      rw [show (fun ω ↦ ‖X n ω‖ₑ ^ k) = (fun x : ℝ ↦ ‖x‖ₑ ^ k) ∘ X n from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_enorm.pow_const k).comap_le
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (hX_ind n) hcomap) (h𝓖_le_B n)
  have hlin2 (n : ℕ) :
      ∫⁻ ω, ‖X n ω‖ₑ ^ 2 ∂P = ((h n : ℝ≥0) : ℝ≥0∞) := by
    have hpow2 := lintegral_enorm_sq_sub_eq (P := P)
      hB.isBrownianReal.toIsPreBrownianReal (a := t n) (b := t (n + 1))
      (ht (Nat.le_succ n))
    simpa [X, h] using hpow2
  have hleft_const (n : ℕ) :
      P⁻[fun ω ↦ ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) | 𝓕p n] =
        fun _ ↦ ((h n : ℝ≥0) : ℝ≥0∞) := by
    have hfun : (fun ω ↦ ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞)) =
        fun _ ↦ ((h n : ℝ≥0) : ℝ≥0∞) := by
      funext ω
      rfl
    rw [hfun]
    exact condLExp_const (mΩ := 𝓕p n) (mΩ₀ := m) (hm := h𝓕p_le n) P ((h n : ℝ≥0) : ℝ≥0∞)
  have hleft_sq (n : ℕ) :
      P⁻[fun ω ↦ ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) ^ 2 | 𝓕p n] =
        fun _ ↦ (((h n : ℝ≥0) : ℝ≥0∞) ^ 2) := by
    have hfun : (fun ω ↦ ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) ^ 2) =
        fun _ ↦ (((h n : ℝ≥0) : ℝ≥0∞) ^ 2) := by
      funext ω
      rfl
    rw [hfun]
    exact condLExp_const (mΩ := 𝓕p n) (mΩ₀ := m) (hm := h𝓕p_le n) P
      (((h n : ℝ≥0) : ℝ≥0∞) ^ 2)
  have hright2_ae (n : ℕ) :
      P⁻[fun ω ↦ ‖X n ω‖ₑ ^ 2 | 𝓖 n] =ᵐ[P] fun _ ↦ ((h n : ℝ≥0) : ℝ≥0∞) := by
    have h := condLExp_eq_lintegral_of_indep (Ω := Ω) (m := m) (P := P) (𝓖 := 𝓖 n)
      (h𝓖_le_m n) (hpow_meas n 2) (hpow_ind n 2)
    rw [hlin2 n] at h
    exact h
  have hright4_ae (n : ℕ) :
      P⁻[fun ω ↦ ‖X n ω‖ₑ ^ 4 | 𝓖 n] =ᵐ[P]
        fun _ ↦ ∫⁻ ω, ‖X n ω‖ₑ ^ 4 ∂P :=
    condLExp_eq_lintegral_of_indep (Ω := Ω) (m := m) (P := P) (𝓖 := 𝓖 n)
      (h𝓖_le_m n) (hpow_meas n 4) (hpow_ind n 4)
  have hsq_le_fourth (n : ℕ) :
      (((h n : ℝ≥0) : ℝ≥0∞) ^ 2) ≤ ∫⁻ ω, ‖X n ω‖ₑ ^ 4 ∂P := by
    have hcs := sq_lintegral_le_lintegral_sq_mul_measure (μ := P) (f := fun ω ↦ ‖X n ω‖ₑ ^ 2)
      (hpow_meas n 2).aemeasurable
    rw [hlin2 n, measure_univ, mul_one] at hcs
    refine hcs.trans_eq ?_
    refine lintegral_congr fun ω => ?_
    calc
      (‖X n ω‖ₑ ^ 2) ^ 2 = ‖X n ω‖ₑ ^ (2 * 2) := (pow_mul _ 2 2).symm
      _ = ‖X n ω‖ₑ ^ 4 := by norm_num
  have hcond_eq (n : ℕ) :
      P⁻[fun ω ↦ ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) | 𝓕p n] =ᵐ[P]
        P⁻[fun ω ↦ ‖X n ω‖ₑ ^ 2 | 𝓖 n] := by
    rw [hleft_const n]
    exact (hright2_ae n).symm
  have hcond_sq_le (n : ℕ) :
      P⁻[fun ω ↦ ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) ^ 2 | 𝓕p n] ≤ᵐ[P]
        fun ω ↦ 4 * P⁻[fun ω ↦ ‖X n ω‖ₑ ^ 4 | 𝓖 n] ω := by
    rw [hleft_sq n]
    filter_upwards [hright4_ae n] with ω hω
    rw [hω]
    exact (hsq_le_fourth n).trans
      (le_mul_of_one_le_left zero_le (by norm_num : (1 : ℝ≥0∞) ≤ 4))
  refine
    { isFiltrationBrownianReal := hB
      isStoppingTime := fun n => isStoppingTime_const 𝓑 (t n)
      zero := fun _ => h0
      monotone := fun _ => ht
      measurable := hMmeas
      ae_eq := ?_
      condLExp_eq := hcond_eq
      condLExp_sq_le := hcond_sq_le }
  exact ae_of_all P fun _ _ => rfl

end

end Kallenberg.Internal.FunctionalConvergence
