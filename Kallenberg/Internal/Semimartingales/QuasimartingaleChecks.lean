/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition

/-! # Quasi-martingales: the checks of the definitions

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.Quasimartingales`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Quasi-variation only depends on the almost-everywhere versions of the process at each time. -/
public lemma quasiVariation_congr_ae {X Y : ℝ≥0 → Ω → ℝ} (hXY : ∀ t, X t =ᵐ[P] Y t) :
    quasiVariation 𝓕 P X = quasiVariation 𝓕 P Y := by
  unfold quasiVariation
  congr 1 with n
  congr 1 with t
  congr 1 with ht₀
  congr 1 with ht
  have hterm (k : ℕ) :
      (∫⁻ ω, ‖X (t k) ω - (P[X (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P) =
        ∫⁻ ω, ‖Y (t k) ω - (P[Y (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hXY (t k), condExp_congr_ae (hXY (t (k + 1)))] with ω hX hC
    rw [hX, hC]
  simp_rw [hterm]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hXY (t n)] with ω hω
  rw [hω]

/-- Quasi-variation is unchanged when the process is replaced by its negative. -/
public lemma quasiVariation_neg (X : ℝ≥0 → Ω → ℝ) :
    quasiVariation 𝓕 P (fun t ω ↦ -X t ω) = quasiVariation 𝓕 P X := by
  unfold quasiVariation
  congr 1 with n
  congr 1 with t
  congr 1 with ht₀
  congr 1 with ht
  have hterm (k : ℕ) :
      (∫⁻ ω, ‖-X (t k) ω - (P[fun ω ↦ -X (t (k + 1)) ω | 𝓕 (t k)]) ω‖ₑ ∂P) =
        ∫⁻ ω, ‖X (t k) ω - (P[X (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P := by
    apply lintegral_congr_ae
    filter_upwards [condExp_neg (μ := P) (X (t (k + 1))) (𝓕 (t k))] with ω hω
    change ‖-X (t k) ω - (P[-X (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ = _
    rw [hω]
    simp only [enorm_eq_nnnorm, Pi.neg_apply]
    congr 1
    rw [← nnnorm_neg]
    congr 1
    abel
  simp_rw [hterm]
  simp

/-- Check of `quasiVariation`: the quasi-variation of a martingale is the supremum of
its timewise `L¹` norms. -/
public lemma quasiVariation_of_martingale {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P) :
    quasiVariation 𝓕 P M = ⨆ t, eLpNorm (M t) 1 P := by
  unfold quasiVariation
  apply le_antisymm
  · refine iSup_le fun n ↦ iSup_le fun t ↦ iSup_le fun ht₀ ↦ iSup_le fun ht ↦ ?_
    have hterm (k : ℕ) :
        (∫⁻ ω, ‖M (t k) ω - (P[M (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P) = 0 := by
      rw [← lintegral_zero]
      apply lintegral_congr_ae
      filter_upwards [hM.condExp_ae_eq (ht.monotone (Nat.le_succ k))] with ω hω
      simp [hω]
    simp_rw [hterm]
    simp only [Finset.sum_const_zero, zero_add]
    rw [← eLpNorm_one_eq_lintegral_enorm (hM.integrable (t n)).aestronglyMeasurable]
    exact le_iSup (fun s ↦ eLpNorm (M s) 1 P) (t n)
  · refine iSup_le fun s ↦ ?_
    by_cases hs : s = 0
    · subst s
      refine le_iSup_of_le 0 ?_
      refine le_iSup_of_le (fun k : ℕ ↦ (k : ℝ≥0)) ?_
      refine le_iSup_of_le (by simp) ?_
      refine le_iSup_of_le Nat.strictMono_cast ?_
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero]
      rw [eLpNorm_one_eq_lintegral_enorm (hM.integrable 0).aestronglyMeasurable]
    · let t : ℕ → ℝ≥0
        | 0 => 0
        | k + 1 => s + k
      have ht₀ : t 0 = 0 := rfl
      have ht : StrictMono t := strictMono_nat_of_lt_succ fun k ↦ by
        cases k with
        | zero => simpa [t] using (pos_iff_ne_zero.mpr hs)
        | succ k => simp [t, add_assoc]
      have hzero :
          (∫⁻ ω, ‖M (t 0) ω - (P[M (t (0 + 1)) | 𝓕 (t 0)]) ω‖ₑ ∂P) = 0 := by
        rw [ht₀, show t (0 + 1) = s by simp [t], ← lintegral_zero]
        apply lintegral_congr_ae
        filter_upwards [hM.condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ s)] with ω hω
        simp [hω]
      refine le_iSup_of_le 1 ?_
      refine le_iSup_of_le t ?_
      refine le_iSup_of_le ht₀ ?_
      refine le_iSup_of_le ht ?_
      simp only [Finset.range_one, Finset.sum_singleton, hzero, zero_add]
      rw [show t 1 = s by simp [t],
        eLpNorm_one_eq_lintegral_enorm (hM.integrable s).aestronglyMeasurable]

private lemma quasiVariation_partition_of_supermartingale {Y : ℝ≥0 → Ω → ℝ}
    [IsProbabilityMeasure P] (hY : Supermartingale Y 𝓕 P) (hY₀ : ∀ t, 0 ≤ᵐ[P] Y t)
    (n : ℕ) (t : ℕ → ℝ≥0) (ht₀ : t 0 = 0) (ht : StrictMono t) :
    (∑ k ∈ Finset.range n, ∫⁻ ω, ‖Y (t k) ω - (P[Y (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P) +
        ∫⁻ ω, ‖Y (t n) ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, Y 0 ω ∂P) := by
  have hdiff (k : ℕ) : 0 ≤ᵐ[P] fun ω ↦
      Y (t k) ω - (P[Y (t (k + 1)) | 𝓕 (t k)]) ω := by
    filter_upwards [hY.condExp_ae_le (ht.monotone (Nat.le_succ k))] with ω hω
    exact sub_nonneg.mpr hω
  have hterm (k : ℕ) :
      (∫⁻ ω, ‖Y (t k) ω - (P[Y (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P) =
        ENNReal.ofReal ((∫ ω, Y (t k) ω ∂P) - ∫ ω, Y (t (k + 1)) ω ∂P) := by
    have hint : Integrable (fun ω ↦ Y (t k) ω - (P[Y (t (k + 1)) | 𝓕 (t k)]) ω) P :=
      (hY.integrable (t k)).sub integrable_condExp
    calc
      (∫⁻ ω, ‖Y (t k) ω - (P[Y (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P) =
          ∫⁻ ω, ENNReal.ofReal (Y (t k) ω - (P[Y (t (k + 1)) | 𝓕 (t k)]) ω) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hdiff k] with ω hω
        exact Real.enorm_of_nonneg hω
      _ = ENNReal.ofReal (∫ ω, Y (t k) ω - (P[Y (t (k + 1)) | 𝓕 (t k)]) ω ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint (hdiff k)).symm
      _ = ENNReal.ofReal ((∫ ω, Y (t k) ω ∂P) - ∫ ω, Y (t (k + 1)) ω ∂P) := by
        rw [integral_sub (hY.integrable (t k)) integrable_condExp, integral_condExp (𝓕.le (t k))]
  have hterm_nonneg (k : ℕ) :
      0 ≤ (∫ ω, Y (t k) ω ∂P) - ∫ ω, Y (t (k + 1)) ω ∂P := by
    have hce : (∫ ω, (P[Y (t (k + 1)) | 𝓕 (t k)]) ω ∂P) = ∫ ω, Y (t (k + 1)) ω ∂P :=
      integral_condExp (𝓕.le (t k))
    rw [← hce, ← integral_sub (hY.integrable (t k)) integrable_condExp]
    exact integral_nonneg_of_ae (hdiff k)
  have hlast : (∫⁻ ω, ‖Y (t n) ω‖ₑ ∂P) = ENNReal.ofReal (∫ ω, Y (t n) ω ∂P) := by
    calc
      (∫⁻ ω, ‖Y (t n) ω‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal (Y (t n) ω) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hY₀ (t n)] with ω hω
        exact Real.enorm_of_nonneg hω
      _ = ENNReal.ofReal (∫ ω, Y (t n) ω ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hY.integrable (t n)) (hY₀ (t n))).symm
  simp_rw [hterm]
  rw [hlast, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hterm_nonneg k,
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ ↦ hterm_nonneg k)
      (integral_nonneg_of_ae (hY₀ (t n)))]
  congr 1
  rw [Finset.sum_range_sub' (fun k ↦ ∫ ω, Y (t k) ω ∂P), ht₀, sub_add_cancel]

/-- Check of `quasiVariation`: the quasi-variation of a nonnegative supermartingale
is the expectation of its initial value. -/
public lemma quasiVariation_of_supermartingale {Y : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hY : Supermartingale Y 𝓕 P) (hY₀ : ∀ t, 0 ≤ᵐ[P] Y t) : quasiVariation 𝓕 P Y = ENNReal.ofReal (∫ ω, Y 0 ω ∂P) := by
  apply le_antisymm
  · unfold quasiVariation
    refine iSup_le fun n ↦ iSup_le fun t ↦ iSup_le fun ht₀ ↦ iSup_le fun ht ↦ ?_
    exact (quasiVariation_partition_of_supermartingale hY hY₀ n t ht₀ ht).le
  · unfold quasiVariation
    refine le_iSup_of_le 0 ?_
    refine le_iSup_of_le (fun k : ℕ ↦ (k : ℝ≥0)) ?_
    refine le_iSup_of_le (by simp) ?_
    refine le_iSup_of_le Nat.strictMono_cast ?_
    exact (quasiVariation_partition_of_supermartingale hY hY₀ 0 _ (by simp) Nat.strictMono_cast).ge

/-- Check of `quasiVariation`: for a martingale it is `sup_t E |M_t|`, and for a nonnegative
super-martingale it is `E Y_0`. -/
public theorem quasiVariation_eq_of_martingale_and_of_supermartingale [IsProbabilityMeasure P] :
    (∀ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P → quasiVariation 𝓕 P M = ⨆ t, eLpNorm (M t) 1 P) ∧
      ∀ Y : ℝ≥0 → Ω → ℝ, Supermartingale Y 𝓕 P → (∀ t, 0 ≤ᵐ[P] Y t) →
        quasiVariation 𝓕 P Y = ENNReal.ofReal (∫ ω, Y 0 ω ∂P) := by
  exact ⟨fun _ hM ↦ quasiVariation_of_martingale hM,
    fun _ hY hY₀ ↦ quasiVariation_of_supermartingale hY hY₀⟩

private lemma isQuasimartingale_stopped_iff_sub_initial [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hX₀ : ∀ᵐ ω ∂P, X 0 ω = 0)
    (τ : Ω → WithTop ℝ≥0) :
    IsQuasimartingale 𝓕 P (stoppedProcess X τ) ↔
      IsQuasimartingale 𝓕 P (fun t ω ↦ stoppedProcess X τ t ω - X 0 ω) := by
  have hX₀adapt : Adapted 𝓕 (fun _ ↦ X 0) := fun t ↦
    (hX 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
  have hX₀int : Integrable (X 0) P := (integrable_const 0).congr (hX₀.mono fun _ hω ↦ hω.symm)
  have hqv : quasiVariation 𝓕 P (stoppedProcess X τ) =
      quasiVariation 𝓕 P (fun t ω ↦ stoppedProcess X τ t ω - X 0 ω) := by
    apply quasiVariation_congr_ae
    intro t
    filter_upwards [hX₀] with ω hω
    simp [hω]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Adapted 𝓕 (stoppedProcess X τ - fun _ ↦ X 0)
      exact h.adapted.sub hX₀adapt
    · intro t
      change Integrable (stoppedProcess X τ t - X 0) P
      exact (h.integrable t).sub hX₀int
    · filter_upwards [h.isRightContinuous] with ω hω
      change IsRightContinuous ((fun t ↦ stoppedProcess X τ t ω) - fun _ ↦ X 0 ω)
      exact hω.sub continuous_const.isRightContinuous
    · rw [← hqv]
      exact h.quasiVariation_lt_top
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert h.adapted.add hX₀adapt using 1
      ext t ω
      change stoppedProcess X τ t ω = stoppedProcess X τ t ω - X 0 ω + X 0 ω
      exact (sub_add_cancel _ _).symm
    · intro t
      convert (h.integrable t).add hX₀int using 1
      ext ω
      change stoppedProcess X τ t ω = stoppedProcess X τ t ω - X 0 ω + X 0 ω
      exact (sub_add_cancel _ _).symm
    · filter_upwards [h.isRightContinuous] with ω hω
      convert hω.add (continuous_const (y := X 0 ω)).isRightContinuous using 1
      ext t
      change stoppedProcess X τ t ω = stoppedProcess X τ t ω - X 0 ω + X 0 ω
      exact (sub_add_cancel _ _).symm
    · rw [hqv]
      exact h.quasiVariation_lt_top

/-- Check of `IsLocalQuasimartingale`: if `X_0 = 0`, no centering is needed: the stopped processes
themselves are quasi-martingales. -/
public theorem isLocalQuasimartingale_iff_of_zero [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX₀ : ∀ᵐ ω ∂P, X 0 ω = 0) :
    IsLocalQuasimartingale 𝓕 P X ↔ Adapted 𝓕 X ∧ ∃ τ : ℕ → Ω → WithTop ℝ≥0,
      IsLocalizingSequence 𝓕 τ P ∧ ∀ n, IsQuasimartingale 𝓕 P (stoppedProcess X (τ n)) := by
  constructor
  · intro h
    refine ⟨h.adapted, ?_⟩
    obtain ⟨τ, hτ, hstopped⟩ := h.exists_localizing
    exact ⟨τ, hτ, fun n ↦ (isQuasimartingale_stopped_iff_sub_initial h.adapted hX₀ (τ n)).mpr
      (hstopped n)⟩
  · rintro ⟨hX, τ, hτ, hstopped⟩
    refine ⟨hX, τ, hτ, fun n ↦ ?_⟩
    exact (isQuasimartingale_stopped_iff_sub_initial hX hX₀ (τ n)).mp (hstopped n)

/-- Quasi-variation is subadditive when the first process is adapted and both are integrable. -/
public lemma quasiVariation_add_le {X Y : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hXint : ∀ t, Integrable (X t) P) (hYint : ∀ t, Integrable (Y t) P) :
    quasiVariation 𝓕 P (fun t ω ↦ X t ω + Y t ω) ≤ quasiVariation 𝓕 P X + quasiVariation 𝓕 P Y := by
  unfold quasiVariation
  refine iSup_le fun n ↦ iSup_le fun t ↦ iSup_le fun ht₀ ↦ iSup_le fun ht ↦ ?_
  have hterm (k : ℕ) :
      (∫⁻ ω, ‖(X (t k) ω + Y (t k) ω) -
          (P[fun ω ↦ X (t (k + 1)) ω + Y (t (k + 1)) ω | 𝓕 (t k)]) ω‖ₑ ∂P) ≤
        (∫⁻ ω, ‖X (t k) ω - (P[X (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P) +
          ∫⁻ ω, ‖Y (t k) ω - (P[Y (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P := by
    have hXm : Measurable (X (t k)) := (hX (t k)).mono (𝓕.le (t k)) le_rfl
    have hCm : Measurable (P[X (t (k + 1)) | 𝓕 (t k)]) :=
      (stronglyMeasurable_condExp (m := 𝓕 (t k)) (μ := P)
        (f := X (t (k + 1)))).measurable.mono (𝓕.le (t k)) le_rfl
    have hmeas : Measurable fun ω ↦ ‖X (t k) ω - (P[X (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ :=
      (hXm.sub hCm).enorm
    calc
      (∫⁻ ω, ‖(X (t k) ω + Y (t k) ω) -
          (P[fun ω ↦ X (t (k + 1)) ω + Y (t (k + 1)) ω | 𝓕 (t k)]) ω‖ₑ ∂P) ≤
          ∫⁻ ω, (‖X (t k) ω - (P[X (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ +
            ‖Y (t k) ω - (P[Y (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [condExp_add (hXint (t (k + 1))) (hYint (t (k + 1))) (𝓕 (t k))] with ω hω
        calc
          ‖(X (t k) ω + Y (t k) ω) -
              (P[fun ω ↦ X (t (k + 1)) ω + Y (t (k + 1)) ω | 𝓕 (t k)]) ω‖ₑ =
              ‖(X (t k) ω - (P[X (t (k + 1)) | 𝓕 (t k)]) ω) +
                (Y (t k) ω - (P[Y (t (k + 1)) | 𝓕 (t k)]) ω)‖ₑ := by
            change ‖X (t k) ω + Y (t k) ω -
              (P[X (t (k + 1)) + Y (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ = _
            rw [hω]
            simp only [Pi.add_apply]
            congr 1
            abel
          _ ≤ _ := enorm_add_le _ _
      _ = _ := lintegral_add_left hmeas _
  have hlast : (∫⁻ ω, ‖X (t n) ω + Y (t n) ω‖ₑ ∂P) ≤
      (∫⁻ ω, ‖X (t n) ω‖ₑ ∂P) + ∫⁻ ω, ‖Y (t n) ω‖ₑ ∂P := by
    calc
      (∫⁻ ω, ‖X (t n) ω + Y (t n) ω‖ₑ ∂P) ≤
          ∫⁻ ω, (‖X (t n) ω‖ₑ + ‖Y (t n) ω‖ₑ) ∂P :=
        lintegral_mono_ae (ae_of_all _ fun ω ↦ enorm_add_le _ _)
      _ = _ := lintegral_add_left (((hX (t n)).mono (𝓕.le (t n)) le_rfl).enorm) _
  calc
    (∑ k ∈ Finset.range n, ∫⁻ ω, ‖(X (t k) ω + Y (t k) ω) -
        (P[fun ω ↦ X (t (k + 1)) ω + Y (t (k + 1)) ω | 𝓕 (t k)]) ω‖ₑ ∂P) +
        ∫⁻ ω, ‖X (t n) ω + Y (t n) ω‖ₑ ∂P ≤
      (∑ k ∈ Finset.range n, ((∫⁻ ω, ‖X (t k) ω - (P[X (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P) +
          ∫⁻ ω, ‖Y (t k) ω - (P[Y (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P)) +
        ((∫⁻ ω, ‖X (t n) ω‖ₑ ∂P) + ∫⁻ ω, ‖Y (t n) ω‖ₑ ∂P) :=
      add_le_add (Finset.sum_le_sum fun k _ ↦ hterm k) hlast
    _ = ((∑ k ∈ Finset.range n, ∫⁻ ω, ‖X (t k) ω - (P[X (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P) +
          ∫⁻ ω, ‖X (t n) ω‖ₑ ∂P) +
        ((∑ k ∈ Finset.range n, ∫⁻ ω, ‖Y (t k) ω - (P[Y (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P) +
          ∫⁻ ω, ‖Y (t n) ω‖ₑ ∂P) := by
      rw [Finset.sum_add_distrib]
      ac_rfl
    _ ≤ quasiVariation 𝓕 P X + quasiVariation 𝓕 P Y := by
      apply add_le_add
      · exact le_iSup_of_le n <| le_iSup_of_le t <| le_iSup_of_le ht₀ <| le_iSup_of_le ht le_rfl
      · exact le_iSup_of_le n <| le_iSup_of_le t <| le_iSup_of_le ht₀ <| le_iSup_of_le ht le_rfl

private lemma enorm_le_eVariationOn_of_initial_ae {A : ℝ≥0 → Ω → ℝ}
    (hA₀ : ∀ᵐ ω ∂P, A 0 ω = 0) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ‖A t ω‖ₑ ≤ eVariationOn (fun t ↦ A t ω) Set.univ := by
  filter_upwards [hA₀] with ω hω
  have h := eVariationOn.edist_le (fun t ↦ A t ω) (Set.mem_univ t) (Set.mem_univ 0)
  rwa [edist_eq_enorm_sub, hω, sub_zero] at h

private lemma integrable_of_lintegral_eVariationOn_lt_top
    {A : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A) (hA₀ : ∀ᵐ ω ∂P, A 0 ω = 0)
    (hAvar : ∫⁻ ω, eVariationOn (fun t ↦ A t ω) Set.univ ∂P < ∞) (t : ℝ≥0) :
    Integrable (A t) P := by
  refine ⟨((hA t).mono (𝓕.le t) le_rfl).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  exact (lintegral_mono_ae (enorm_le_eVariationOn_of_initial_ae hA₀ t)).trans_lt hAvar

private lemma quasiVariation_le_two_lintegral_eVariationOn [IsProbabilityMeasure P]
    {A : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A) (hAint : ∀ t, Integrable (A t) P)
    (hA₀ : ∀ᵐ ω ∂P, A 0 ω = 0) :
    quasiVariation 𝓕 P A ≤ 2 * ∫⁻ ω, eVariationOn (fun t ↦ A t ω) Set.univ ∂P := by
  unfold quasiVariation
  refine iSup_le fun n ↦ iSup_le fun t ↦ iSup_le fun ht₀ ↦ iSup_le fun ht ↦ ?_
  have hterm (k : ℕ) :
      (∫⁻ ω, ‖A (t k) ω - (P[A (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P) ≤
        ∫⁻ ω, ‖A (t k) ω - A (t (k + 1)) ω‖ₑ ∂P := by
    have hself : P[A (t k) | 𝓕 (t k)] = A (t k) :=
      condExp_of_stronglyMeasurable (𝓕.le (t k)) (hA (t k)).stronglyMeasurable (hAint (t k))
    have hce : (fun ω ↦ A (t k) ω - (P[A (t (k + 1)) | 𝓕 (t k)]) ω) =ᵐ[P]
        P[fun ω ↦ A (t k) ω - A (t (k + 1)) ω | 𝓕 (t k)] := by
      filter_upwards [condExp_sub (hAint (t k)) (hAint (t (k + 1))) (𝓕 (t k))] with ω hω
      rw [hself] at hω
      exact hω.symm
    have hCm : Measurable (P[A (t (k + 1)) | 𝓕 (t k)]) :=
      (stronglyMeasurable_condExp (m := 𝓕 (t k)) (μ := P)
        (f := A (t (k + 1)))).measurable.mono (𝓕.le (t k)) le_rfl
    have hleft : AEStronglyMeasurable
        (fun ω ↦ A (t k) ω - (P[A (t (k + 1)) | 𝓕 (t k)]) ω) P :=
      (((hA (t k)).mono (𝓕.le (t k)) le_rfl).sub hCm).aestronglyMeasurable
    have hdiff : AEStronglyMeasurable (fun ω ↦ A (t k) ω - A (t (k + 1)) ω) P :=
      (((hA (t k)).mono (𝓕.le (t k)) le_rfl).sub
        ((hA (t (k + 1))).mono (𝓕.le (t (k + 1))) le_rfl)).aestronglyMeasurable
    calc
      (∫⁻ ω, ‖A (t k) ω - (P[A (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P) =
          eLpNorm (fun ω ↦ A (t k) ω - (P[A (t (k + 1)) | 𝓕 (t k)]) ω) 1 P :=
        (eLpNorm_one_eq_lintegral_enorm hleft).symm
      _ = eLpNorm (P[fun ω ↦ A (t k) ω - A (t (k + 1)) ω | 𝓕 (t k)]) 1 P :=
        eLpNorm_congr_ae hce
      _ ≤ eLpNorm (fun ω ↦ A (t k) ω - A (t (k + 1)) ω) 1 P :=
        eLpNorm_condExp_le_eLpNorm _ le_rfl
      _ = ∫⁻ ω, ‖A (t k) ω - A (t (k + 1)) ω‖ₑ ∂P :=
        eLpNorm_one_eq_lintegral_enorm hdiff
  have hpath (ω : Ω) :
      (∑ k ∈ Finset.range n, ‖A (t k) ω - A (t (k + 1)) ω‖ₑ) ≤
        eVariationOn (fun t ↦ A t ω) Set.univ := by
    calc
      (∑ k ∈ Finset.range n, ‖A (t k) ω - A (t (k + 1)) ω‖ₑ) =
          ∑ k ∈ Finset.range n, edist (A (t (k + 1)) ω) (A (t k) ω) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← edist_eq_enorm_sub, edist_comm]
      _ ≤ _ := eVariationOn.sum_le (f := fun t ↦ A t ω) (n := n) (u := t)
        ht.monotone (fun i ↦ Set.mem_univ (t i))
  have hmeas (k : ℕ) : Measurable fun ω ↦ ‖A (t k) ω - A (t (k + 1)) ω‖ₑ :=
    (((hA (t k)).mono (𝓕.le (t k)) le_rfl).sub
      ((hA (t (k + 1))).mono (𝓕.le (t (k + 1))) le_rfl)).enorm
  calc
    (∑ k ∈ Finset.range n, ∫⁻ ω, ‖A (t k) ω - (P[A (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P) +
        ∫⁻ ω, ‖A (t n) ω‖ₑ ∂P ≤
      (∑ k ∈ Finset.range n, ∫⁻ ω, ‖A (t k) ω - A (t (k + 1)) ω‖ₑ ∂P) +
        ∫⁻ ω, ‖A (t n) ω‖ₑ ∂P :=
      add_le_add (Finset.sum_le_sum fun k _ ↦ hterm k) le_rfl
    _ ≤ (∑ k ∈ Finset.range n, ∫⁻ ω, ‖A (t k) ω - A (t (k + 1)) ω‖ₑ ∂P) +
        ∫⁻ ω, eVariationOn (fun t ↦ A t ω) Set.univ ∂P :=
      add_le_add le_rfl (lintegral_mono_ae (enorm_le_eVariationOn_of_initial_ae hA₀ (t n)))
    _ = (∫⁻ ω, ∑ k ∈ Finset.range n, ‖A (t k) ω - A (t (k + 1)) ω‖ₑ ∂P) +
        ∫⁻ ω, eVariationOn (fun t ↦ A t ω) Set.univ ∂P := by
      rw [lintegral_finsetSum _ fun k _ ↦ hmeas k]
    _ ≤ (∫⁻ ω, eVariationOn (fun t ↦ A t ω) Set.univ ∂P) +
        ∫⁻ ω, eVariationOn (fun t ↦ A t ω) Set.univ ∂P :=
      add_le_add (lintegral_mono_ae (ae_of_all _ fun ω ↦ hpath ω)) le_rfl
    _ = 2 * ∫⁻ ω, eVariationOn (fun t ↦ A t ω) Set.univ ∂P := (two_mul _).symm

/-- [kallenberg2021], before Theorem 20.20: the sum of an `L¹`-bounded martingale and an
adapted process of integrable variation is a quasi-martingale. -/
public theorem isQuasimartingale_add [IsProbabilityMeasure P] {M A : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hMb : ⨆ t, eLpNorm (M t) 1 P < ∞) (hA : Adapted 𝓕 A)
    (hArc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω) (hA₀ : ∀ᵐ ω ∂P, A 0 ω = 0)
    (hAvar : ∫⁻ ω, eVariationOn (fun t ↦ A t ω) Set.univ ∂P < ∞) :
    IsQuasimartingale 𝓕 P fun t ω ↦ M t ω + A t ω := by
  have hMint : ∀ t, Integrable (M t) P := hM.integrable
  have hAint : ∀ t, Integrable (A t) P := fun t ↦
    integrable_of_lintegral_eVariationOn_lt_top hA hA₀ hAvar t
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Adapted 𝓕 (M + A)
    exact hM.stronglyAdapted.adapted.add hA
  · intro t
    change Integrable (M t + A t) P
    exact (hMint t).add (hAint t)
  · filter_upwards [hMrc, hArc] with ω hMω hAω
    change IsRightContinuous ((fun t ↦ M t ω) + fun t ↦ A t ω)
    exact hMω.add hAω
  · calc
      quasiVariation 𝓕 P (fun t ω ↦ M t ω + A t ω) ≤
          quasiVariation 𝓕 P M + quasiVariation 𝓕 P A :=
        quasiVariation_add_le hM.stronglyAdapted.adapted hMint hAint
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨by rwa [quasiVariation_of_martingale hM],
        (quasiVariation_le_two_lintegral_eVariationOn hA hAint hA₀).trans_lt
          (ENNReal.mul_lt_top (by norm_num) hAvar)⟩

private lemma stoppedProcess_coe_natCast (n : ℕ) :
    stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) (fun _ ↦ (n : WithTop ℝ≥0)) =
      fun (t : ℝ≥0) (_ : Ω) ↦ ((min t (n : ℝ≥0) : ℝ≥0) : ℝ) := by
  funext t ω
  have hmin : min (t : WithTop ℝ≥0) (n : WithTop ℝ≥0) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  have hval : (min (t : WithTop ℝ≥0) (n : WithTop ℝ≥0)).untop hmin = min t (n : ℝ≥0) := by
    apply WithTop.coe_injective
    rw [WithTop.coe_untop, WithTop.coe_min]
    norm_cast
  simp only [stoppedProcess]
  rw [WithTop.untopA_eq_untop hmin, hval]

private lemma isQuasimartingale_min_natCast [IsProbabilityMeasure P] (n : ℕ) :
    IsQuasimartingale 𝓕 P (fun (t : ℝ≥0) (_ : Ω) ↦ ((min t (n : ℝ≥0) : ℝ≥0) : ℝ)) := by
  let f : ℝ≥0 → ℝ := fun t ↦ ((min t (n : ℝ≥0) : ℝ≥0) : ℝ)
  have hfmono : MonotoneOn f Set.univ := by
    intro a _ b _ hab
    exact_mod_cast min_le_min hab le_rfl
  have hvarpath : eVariationOn f Set.univ ≤ ENNReal.ofReal (n : ℝ) := by
    rw [eVariationOn.eq_biSup_inter_Icc]
    simp only [Set.mem_ofPred_eq, iSup_le_iff, and_imp, Prod.forall]
    intro a b _ _ _
    rw [hfmono.eVariationOn_eq (Set.mem_univ a) (Set.mem_univ b)]
    apply ENNReal.ofReal_mono
    have hfa : 0 ≤ f a := by positivity
    have hfb : f b ≤ (n : ℝ) := by exact_mod_cast min_le_right b (n : ℝ≥0)
    linarith
  have hAvar : ∫⁻ _ : Ω, eVariationOn f Set.univ ∂P < ∞ := by
    calc
      (∫⁻ _ : Ω, eVariationOn f Set.univ ∂P) ≤ ∫⁻ _ : Ω, ENNReal.ofReal (n : ℝ) ∂P :=
        lintegral_mono fun _ ↦ hvarpath
      _ = ENNReal.ofReal (n : ℝ) := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  have h := isQuasimartingale_add (𝓕 := 𝓕) (P := P) (M := fun _ _ ↦ (0 : ℝ))
    (A := fun t _ ↦ f t) (martingale_zero ℝ 𝓕 P)
    (ae_of_all _ fun _ ↦ continuous_const.isRightContinuous) (by simp)
    (fun _ ↦ measurable_const) (ae_of_all _ fun _ ↦ (by fun_prop : Continuous f).isRightContinuous)
    (ae_of_all _ fun _ ↦ by simp [f]) hAvar
  simpa [f] using h

/-- Check of `IsQuasimartingale` and `IsLocalQuasimartingale`: the process `X_t = t` is a local
quasi-martingale, but not a quasi-martingale. -/
public theorem isLocalQuasimartingale_coe_and_not_isQuasimartingale [IsProbabilityMeasure P] :
    IsLocalQuasimartingale 𝓕 P (fun t _ ↦ (t : ℝ)) ∧ ¬ IsQuasimartingale 𝓕 P fun t _ ↦ (t : ℝ) := by
  constructor
  · have hτ : IsLocalizingSequence 𝓕 (fun n (_ : Ω) ↦ (n : WithTop ℝ≥0)) P :=
      { isStoppingTime := fun n ↦ isStoppingTime_const 𝓕 (n : ℝ≥0)
        tendsto_top := ae_of_all _ fun _ ↦ ENNReal.tendsto_nat_nhds_top
        mono := ae_of_all _ fun _ ↦ monotone_nat_of_le_succ fun n ↦ by
          exact_mod_cast Nat.le_succ n }
    refine ⟨fun _ ↦ measurable_const, ⟨_, hτ, fun n ↦ ?_⟩⟩
    rw [stoppedProcess_coe_natCast]
    simpa using isQuasimartingale_min_natCast (𝓕 := 𝓕) (P := P) n
  · intro h
    have hbound (r : ℝ≥0) : (r : ℝ≥0∞) ≤ quasiVariation 𝓕 P (fun t _ ↦ (t : ℝ)) := by
      by_cases hr : r = 0
      · subst r
        exact zero_le
      · let t : ℕ → ℝ≥0
          | 0 => 0
          | k + 1 => r + k
        have ht₀ : t 0 = 0 := rfl
        have ht : StrictMono t := strictMono_nat_of_lt_succ fun k ↦ by
          cases k with
          | zero => simpa [t] using (pos_iff_ne_zero.mpr hr)
          | succ k => simp [t, add_assoc]
        have hpartition :
            (∑ k ∈ Finset.range 1, ∫⁻ ω, ‖(t k : ℝ) -
                (P[fun _ : Ω ↦ (t (k + 1) : ℝ) | 𝓕 (t k)]) ω‖ₑ ∂P) +
              ∫⁻ _ : Ω, ‖(t 1 : ℝ)‖ₑ ∂P ≤ quasiVariation 𝓕 P (fun t _ ↦ (t : ℝ)) := by
          unfold quasiVariation
          exact le_iSup_of_le 1 <| le_iSup_of_le t <| le_iSup_of_le ht₀ <| le_iSup_of_le ht le_rfl
        calc
          (r : ℝ≥0∞) = ∫⁻ _ : Ω, ‖(r : ℝ)‖ₑ ∂P := by
            simp [Real.enorm_of_nonneg (NNReal.coe_nonneg r)]
          _ = ∫⁻ _ : Ω, ‖(t 1 : ℝ)‖ₑ ∂P := by simp [t]
          _ ≤ (∑ k ∈ Finset.range 1, ∫⁻ ω, ‖(t k : ℝ) -
                (P[fun _ : Ω ↦ (t (k + 1) : ℝ) | 𝓕 (t k)]) ω‖ₑ ∂P) +
              ∫⁻ _ : Ω, ‖(t 1 : ℝ)‖ₑ ∂P := by
            have h0 : (0 : ℝ≥0∞) ≤ ∑ k ∈ Finset.range 1, ∫⁻ ω, ‖(t k : ℝ) -
                (P[fun _ : Ω ↦ (t (k + 1) : ℝ) | 𝓕 (t k)]) ω‖ₑ ∂P := zero_le
            simpa only [zero_add] using add_le_add h0 (le_refl (∫⁻ _ : Ω, ‖(t 1 : ℝ)‖ₑ ∂P))
          _ ≤ _ := hpartition
    exact h.quasiVariation_lt_top.ne (ENNReal.eq_top_of_forall_nnreal_le hbound)

end Kallenberg.Internal.Semimartingales
