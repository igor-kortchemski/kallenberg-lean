/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.IntegralDominatedConvergence
public import Kallenberg.Internal.Semimartingales.StepProcessIntegral
public import Kallenberg.Internal.StochasticCalculus.Partitions
public import Kallenberg.Internal.Semimartingales.Predictability
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths
public import Kallenberg.Internal.Semimartingales.StepProcesses

/-! # Sums of products of increments converge to [X, Y]; [X] is nondecreasing

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.OptionalCovariation`. The
integral of `H_-` is a limit of left-endpoint sums, by dominated convergence for the integrals of
the step processes of the partitions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Preliminaries on processes -/

section Preliminaries

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- If `Z*_t → 0` in probability, then `Z_t → 0` in probability. -/
private lemma tendstoInMeasure_apply_of_runningSup {Z : ℕ → ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (h : TendstoInMeasure P (fun n ↦ runningSup (Z n) t) atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ↦ Z n t) atTop (fun _ ↦ 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
  have h1 : ε ≤ ‖Z n t ω‖ₑ := by simpa only [Set.mem_ofPred_eq, edist_eq_enorm_sub, sub_zero] using hω
  have h2 : ‖Z n t ω‖ₑ ≤ runningSup (Z n) t ω := le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖Z n s ω‖ₑ) t le_rfl
  simpa only [Set.mem_ofPred_eq, ENNReal.edist_zero_right] using h1.trans h2

variable {𝓕 : Filtration ℝ≥0 m}

end Preliminaries

/-! ### Left-endpoint sums and sums of products of increments -/

section Sums

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Step for [kallenberg2021], Theorem 20.6 (ii): let `H` be adapted, with almost surely regular
paths, and `Y = H_- · X`. For partitions `0 = s n 0 ≤ s n 1 ≤ ⋯ ≤ s n (κ n) = t` of `[0, t]` with
mesh tending to `0`, the left-endpoint sums of `H` against the increments of `X` tend to `Y_t` in
probability. -/
theorem tendstoInMeasure_riemannSum_predictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X H Y : ℝ≥0 → Ω → ℝ} (hH : Adapted 𝓕 H)
    (hHc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ H t ω) (hY : IsPredictableIntegral 𝓕 P X (leftLimProcess H) Y) {t : ℝ≥0} {κ : ℕ → ℕ}
    {s : ℕ → ℕ → ℝ≥0} (hs0 : ∀ n, s n 0 = 0) (hst : ∀ n, s n (κ n) = t) (hmono : ∀ n, ∀ k < κ n, s n k ≤ s n (k + 1))
    (hmesh : Tendsto (fun n ↦ (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ ∑ k ∈ Finset.range (κ n), H (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω)) atTop (Y t) := by
  have hX := isSemimartingale_of_isPredictableIntegral hY
  have h1 := tendstoInMeasure_apply_of_runningSup (tendstoInMeasure_runningSup_sub_predictableIntegral_of_ae_bounded h𝓕
    (fun n ↦ isPredictableIntegral_sum_indicator_Ioc h𝓕 hX hH (hmono n)) hY (t := t) ?_ ?_)
  · refine tendstoInMeasure_of_sub_zero (h1.congr_left fun n ↦ .of_forall fun ω ↦ ?_)
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.1 hk
    rw [min_eq_right (partition_le_top (hst n) (hmono n) (Nat.succ_le_of_lt hk')), min_eq_right (partition_le_top (hst n) (hmono n) hk'.le)]
  · filter_upwards [hHc] with ω hω
    obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hω (isCompact_Icc (a := 0) (b := t))).exists_norm_le
    refine ⟨C, fun n r hr hrt ↦ ?_⟩
    obtain ⟨k, hk, hkr⟩ := exists_mem_Ioc_of_partition (hs0 n) (hst n) hr hrt
    rw [sum_indicator_Ioc_of_mem (hmono n) (fun k ↦ H (s n k) ω) hk hkr]
    exact hC _ ⟨s n k, ⟨zero_le, partition_le_top (hst n) (hmono n) hk.le⟩, rfl⟩
  · filter_upwards [hHc] with ω hω r hr hrt
    choose k hk hkr using fun n ↦ exists_mem_Ioc_of_partition (hs0 n) (hst n) hr hrt
    refine ((hω.tendsto_nhdsLT_leftLim r).comp (tendsto_nhdsLT_of_partition hmesh hk hkr)).congr fun n ↦ ?_
    exact (sum_indicator_Ioc_of_mem (hmono n) (fun k ↦ H (s n k) ω) (hk n) (hkr n)).symm

/-- [kallenberg2021], proof of Theorem 20.6 (ii), the extension of Proposition 18.17: for partitions
`0 = s n 0 ≤ s n 1 ≤ ⋯ ≤ s n (κ n) = t` of `[0, t]` with mesh tending to `0`, the sums of the
products of the increments of `X` and `Y` tend to `[X, Y]_t` in probability. -/
theorem tendstoInMeasure_sum_increments_of_isOptionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalCovariation 𝓕 P X Y C) {t : ℝ≥0} {κ : ℕ → ℕ} {s : ℕ → ℕ → ℝ≥0} (hs0 : ∀ n, s n 0 = 0)
    (hst : ∀ n, s n (κ n) = t) (hmono : ∀ n, ∀ k < κ n, s n k ≤ s n (k + 1))
    (hmesh : Tendsto (fun n ↦ (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ ∑ k ∈ Finset.range (κ n),
      (X (s n (k + 1)) ω - X (s n k) ω) * (Y (s n (k + 1)) ω - Y (s n k) ω)) atTop (C t) := by
  obtain ⟨I, J, hI, hJ, hCIJ⟩ := hC
  have hY := isSemimartingale_of_isPredictableIntegral hI
  have hX := isSemimartingale_of_isPredictableIntegral hJ
  have hXa : Adapted 𝓕 X := hX.choose_spec.choose_spec.adapted
  have hYa : Adapted 𝓕 Y := hY.choose_spec.choose_spec.adapted
  have h1 := tendstoInMeasure_riemannSum_predictableIntegral h𝓕 hXa (ae_isCadlag_of_isSemimartingale hX) hI hs0 hst hmono hmesh
  have h2 := tendstoInMeasure_riemannSum_predictableIntegral h𝓕 hYa (ae_isCadlag_of_isSemimartingale hY) hJ hs0 hst hmono hmesh
  have hsub {Z : ℕ → Ω → ℝ} {g : Ω → ℝ} (h : TendstoInMeasure P Z atTop g) :
      TendstoInMeasure P (fun n ω ↦ Z n ω - g ω) atTop (fun _ ↦ 0) := fun ε hε ↦ by
    simpa only [sub_zero, edist_eq_enorm_sub] using h ε hε
  refine tendstoInMeasure_of_sub_zero
    ((tendstoInMeasure_zero_neg_real (tendstoInMeasure_zero_add_real (hsub h1) (hsub h2))).congr_left fun n ↦ ?_)
  filter_upwards [hCIJ] with ω hω
  have h3 : ∑ k ∈ Finset.range (κ n), (X (s n (k + 1)) ω - X (s n k) ω) * (Y (s n (k + 1)) ω - Y (s n k) ω) =
      (X t ω * Y t ω - X 0 ω * Y 0 ω) - ∑ k ∈ Finset.range (κ n), X (s n k) ω * (Y (s n (k + 1)) ω - Y (s n k) ω) -
        ∑ k ∈ Finset.range (κ n), Y (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω) := by
    have h4 := Finset.sum_range_sub (fun k ↦ X (s n k) ω * Y (s n k) ω) (κ n)
    rw [hst n, hs0 n] at h4
    rw [← h4, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h3, hω t]
  ring

end Sums

/-! ### The quadratic variation is nondecreasing -/

section Monotone

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Limits in probability keep an inequality. -/
private lemma ae_le_of_tendstoInMeasure {Z Z' : ℕ → Ω → ℝ} {g g' : Ω → ℝ} (hZ : TendstoInMeasure P Z atTop g)
    (hZ' : TendstoInMeasure P Z' atTop g') (h : ∀ n ω, Z n ω ≤ Z' n ω) : ∀ᵐ ω ∂P, g ω ≤ g' ω := by
  obtain ⟨u, hu, h1⟩ := hZ.exists_seq_tendsto_ae
  obtain ⟨v, hv, h2⟩ := (hZ'.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [h1, h2] with ω h3 h4
  exact le_of_tendsto_of_tendsto' (h3.comp hv.tendsto_atTop) h4 fun n ↦ h _ _

/-- A right-continuous path that is nondecreasing along the rational times is nondecreasing. -/
private lemma monotone_of_rat {x : ℝ≥0 → ℝ} (hx : IsRightContinuous x) (h : ∀ p q : ℚ≥0, (p : ℝ≥0) < q → x p ≤ x q) : Monotone x := by
  have key (r : ℝ≥0) : ∃ u : ℕ → ℚ≥0, (∀ n, r < u n) ∧ Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝[>] r) := by
    obtain ⟨v, -, hv, hvr⟩ := exists_seq_strictAnti_tendsto r
    choose u hu1 hu2 using fun n ↦ exists_nnrat_between (hv n)
    exact ⟨u, hu1, tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvr (fun n ↦ (hu1 n).le)
      fun n ↦ (hu2 n).le, .of_forall hu1⟩⟩
  refine monotone_iff_forall_lt.2 fun a b hab ↦ ?_
  obtain ⟨u, -, hu⟩ := key a
  obtain ⟨v, hv1, hv⟩ := key b
  refine le_of_tendsto_of_tendsto ((hx a).tendsto.comp hu) ((hx b).tendsto.comp hv) ?_
  filter_upwards [(tendsto_nhdsWithin_iff.1 hu).1.eventually (gt_mem_nhds hab)] with n hn
  exact h _ _ (hn.trans (hv1 n))

/-- The dyadic partition of `[0, u]` followed by the one of `[u, t]`. -/
private noncomputable def gluedPartition (u t : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  if k ≤ 2 ^ n then dyadicPartition u n k else u + dyadicPartition (t - u) n (k - 2 ^ n)

private lemma gluedPartition_step (u t : ℝ≥0) (n k : ℕ) :
    gluedPartition u t n k ≤ gluedPartition u t n (k + 1) ∧
      gluedPartition u t n (k + 1) - gluedPartition u t n k ≤ u / 2 ^ n + (t - u) / 2 ^ n := by
  rcases lt_trichotomy k (2 ^ n) with hk | hk | hk
  · rw [gluedPartition, gluedPartition, ite_eq_left hk.le, ite_eq_left (Nat.succ_le_of_lt hk), dyadicPartition_sub_succ]
    exact ⟨dyadicPartition_mono u n k.le_succ, le_self_add⟩
  · have h1 : k + 1 - 2 ^ n = 0 + 1 := by omega
    have h2 := dyadicPartition_sub_succ (t - u) n 0
    rw [dyadicPartition_zero, tsub_zero] at h2
    rw [gluedPartition, gluedPartition, ite_eq_left hk.le, ite_eq_right (by omega), h1, h2, hk, dyadicPartition_top, add_tsub_cancel_left]
    exact ⟨le_self_add, le_add_self⟩
  · have h1 : k + 1 - 2 ^ n = k - 2 ^ n + 1 := by omega
    rw [gluedPartition, gluedPartition, ite_eq_right (by omega), ite_eq_right (by omega), h1, add_tsub_add_eq_tsub_left,
      dyadicPartition_sub_succ]
    exact ⟨add_le_add le_rfl (dyadicPartition_mono _ n (Nat.le_succ _)), le_add_self⟩

private lemma tendsto_gluedPartition_mesh (u t : ℝ≥0) (κ : ℕ → ℕ) :
    Tendsto (fun n ↦ (Finset.range (κ n)).sup fun k ↦ gluedPartition u t n (k + 1) - gluedPartition u t n k) atTop (𝓝 0) := by
  have h1 := (tendsto_dyadicPartition_width u).add (tendsto_dyadicPartition_width (t - u))
  rw [add_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun n ↦ Finset.sup_le fun k _ ↦ (gluedPartition_step u t n k).2

variable [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- For fixed times `u ≤ t`, almost surely `[X]_u ≤ [X]_t`. -/
private lemma ae_le_of_isOptionalCovariation_self (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} (hQ : IsOptionalCovariation 𝓕 P X X Q)
    {u t : ℝ≥0} (hut : u ≤ t) : ∀ᵐ ω ∂P, Q u ω ≤ Q t ω := by
  have h0 (n : ℕ) : gluedPartition u t n 0 = 0 := by
    rw [gluedPartition, ite_eq_left (Nat.zero_le _), dyadicPartition_zero]
  have hu (n : ℕ) : gluedPartition u t n (2 ^ n) = u := by
    rw [gluedPartition, ite_eq_left le_rfl, dyadicPartition_top]
  have ht (n : ℕ) : gluedPartition u t n (2 ^ n + 2 ^ n) = t := by
    have h1 : ¬ 2 ^ n + 2 ^ n ≤ 2 ^ n := by
      have := Nat.two_pow_pos n
      omega
    rw [gluedPartition, ite_eq_right h1, Nat.add_sub_cancel, dyadicPartition_top, add_tsub_cancel_of_le hut]
  refine ae_le_of_tendstoInMeasure
    (tendstoInMeasure_sum_increments_of_isOptionalCovariation h𝓕 hQ h0 hu (fun n k _ ↦ (gluedPartition_step u t n k).1)
      (tendsto_gluedPartition_mesh u t _))
    (tendstoInMeasure_sum_increments_of_isOptionalCovariation h𝓕 hQ h0 ht (fun n k _ ↦ (gluedPartition_step u t n k).1)
      (tendsto_gluedPartition_mesh u t _)) fun n ω ↦ ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right _ _)) fun k _ _ ↦ mul_self_nonneg _

/-- Used for [kallenberg2021], formula (1) of Chapter 20: a covariation has almost surely regular
paths. -/
theorem ae_isCadlag_of_isOptionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsOptionalCovariation 𝓕 P X Y C) :
    ∀ᵐ ω ∂P, IsCadlag fun t ↦ C t ω := by
  obtain ⟨I, J, hI, hJ, hCIJ⟩ := hC
  have hY := isSemimartingale_of_isPredictableIntegral hI
  have hX := isSemimartingale_of_isPredictableIntegral hJ
  have hIs := ((exists_isPredictableIntegral_and_unique h𝓕 hY hI.1).2.2 I hI).1
  have hJs := ((exists_isPredictableIntegral_and_unique h𝓕 hX hJ.1).2.2 J hJ).1
  filter_upwards [ae_isCadlag_of_isSemimartingale hX, ae_isCadlag_of_isSemimartingale hY, ae_isCadlag_of_isSemimartingale hIs,
    ae_isCadlag_of_isSemimartingale hJs, hCIJ] with ω h1 h2 h3 h4 h5
  rw [show (fun t ↦ C t ω) = (fun t ↦ X t ω) * (fun t ↦ Y t ω) - (fun _ ↦ X 0 ω * Y 0 ω) - (fun t ↦ I t ω) - fun t ↦ J t ω from funext h5]
  exact (((h1.mul h2).sub IsCadlag.const).sub h3).sub h4

/-- [kallenberg2021], Theorem 20.6 (ii): `[X] = [X, X]` is almost surely nondecreasing. -/
theorem ae_monotone_of_isOptionalCovariation_self (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ}
    (hQ : IsOptionalCovariation 𝓕 P X X Q) : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω := by
  have h1 : ∀ᵐ ω ∂P, ∀ p q : ℚ≥0, (p : ℝ≥0) < q → Q p ω ≤ Q q ω := by
    refine ae_all_iff.2 fun p ↦ ae_all_iff.2 fun q ↦ ?_
    by_cases hpq : (p : ℝ≥0) < q
    · exact (ae_le_of_isOptionalCovariation_self h𝓕 hQ hpq.le).mono fun ω h _ ↦ h
    · exact .of_forall fun ω h ↦ absurd h hpq
  filter_upwards [h1, ae_isCadlag_of_isOptionalCovariation h𝓕 hQ] with ω h2 h3
  exact monotone_of_rat h3.isRightContinuous h2

end Monotone

end Kallenberg.Internal.Semimartingales
