/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Partitions
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationPartitions
public import Kallenberg.Internal.StochasticCalculus.MartingaleTerminalValues

/-! # Auxiliary results

[kallenberg2021], 18.17: approximation of the covariation; it depends on the paths only.

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.IntegrationByParts`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-! ### Helpers for partitions and convergence in measure -/

/-- At the terminal time `t`, the stopped partition times appearing in the Riemann sums are
unchanged. -/
private lemma min_partition_eq {κ : ℕ} {s : ℕ → ℝ≥0} {t : ℝ≥0}
    (hst : s κ = t) (hmono : ∀ k < κ, s k ≤ s (k + 1)) {k : ℕ}
    (hk : k ∈ Finset.range κ) :
    min t (s (k + 1)) = s (k + 1) ∧ min t (s k) = s k := by
  have hklt : k < κ := Finset.mem_range.mp hk
  have hk1 : k + 1 ≤ κ := Nat.succ_le_of_lt hklt
  exact ⟨min_eq_right (partition_le_top hst hmono hk1),
    min_eq_right (partition_le_top hst hmono (Nat.le_of_lt hklt))⟩

/-- A continuous semi-martingale has almost surely continuous paths. -/
private lemma continuous_of_isContinuousSemimartingaleDecomposition {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {X M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
  filter_upwards [h.isContinuousLocalMartingale.continuous, h.continuous_variation,
    h.indistinguishable] with ω hM hA hX
  have hcont : Continuous fun t ↦ M t ω + A t ω := hM.add hA
  have heq : (fun t ↦ M t ω + A t ω) = fun t ↦ X t ω := funext fun t ↦ (hX t).symm
  rwa [heq] at hcont

/-- A semi-martingale covariation has almost surely continuous paths. -/
private lemma continuous_of_isSemimartingaleCovariation {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω := by
  obtain ⟨_, _, _, _, _, _, hCov⟩ := hC
  exact hCov.continuous

/-- Convergence to zero of the running supremum in probability gives convergence to zero of the
value at the terminal time. -/
private lemma tendstoInMeasure_zero_of_runningSup {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {Z : ℕ → ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (h : TendstoInMeasure P (fun n ↦ runningSup (Z n) t) atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ω ↦ Z n t ω) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_enorm]
  intro ε hε hε_top
  have h' := (tendstoInMeasure_zero_iff (fun n ↦ runningSup (Z n) t)).mp h ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ ↦ zero_le) (fun n ↦ ?_)
  refine measure_mono fun ω hω ↦ ?_
  simp only [sub_zero] at hω
  exact hω.trans (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖Z n s ω‖ₑ) t le_rfl)

/-! ### Target 1: approximation of the covariation -/

section Covariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Proposition 18.17 (Fisk): for partitions
`0 = s n 0 ≤ s n 1 ≤ ⋯ ≤ s n (κ n) = t` of `[0, t]` with mesh tending to `0`, the sums of the
products of the increments of `X` and `Y` tend to `[X, Y]_t` in probability. -/
theorem tendstoInMeasure_sum_increments (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) {t : ℝ≥0} {κ : ℕ → ℕ} {s : ℕ → ℕ → ℝ≥0} (hs0 : ∀ n, s n 0 = 0)
    (hst : ∀ n, s n (κ n) = t) (hmono : ∀ n, ∀ k < κ n, s n k ≤ s n (k + 1))
    (hmesh : Tendsto (fun n ↦ (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ ∑ k ∈ Finset.range (κ n),
      (X (s n (k + 1)) ω - X (s n k) ω) * (Y (s n (k + 1)) ω - Y (s n k) ω)) atTop (C t) := by
  classical
  have hC_saved := hC
  obtain ⟨M, A, N, B, hXdec, hYdec, _hCov⟩ := hC
  have hX_sm : IsContinuousSemimartingale 𝓕 P X := ⟨M, A, hXdec⟩
  have hY_sm : IsContinuousSemimartingale 𝓕 P Y := ⟨N, B, hYdec⟩
  have hXad : Adapted 𝓕 X := hXdec.adapted
  have hYad : Adapted 𝓕 Y := hYdec.adapted
  have hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω :=
    continuous_of_isContinuousSemimartingaleDecomposition hXdec
  have hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω :=
    continuous_of_isContinuousSemimartingaleDecomposition hYdec
  obtain ⟨I, hI⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hY_sm hXad).2 hXc
  obtain ⟨J, hJ⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hX_sm hYad).2 hYc
  -- Left-endpoint Riemann sums converge in probability to the respective stochastic integrals.
  have hRA : TendstoInMeasure P (fun n ↦ runningSup (fun r ω ↦
      (∑ k ∈ Finset.range (κ n), X (s n k) ω *
        (Y (min r (s n (k + 1))) ω - Y (min r (s n k)) ω)) - I r ω) t) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_riemann_integral h𝓕 hY_sm hXad hXc hI hs0 hst hmono hmesh
  have hRB : TendstoInMeasure P (fun n ↦ runningSup (fun r ω ↦
      (∑ k ∈ Finset.range (κ n), Y (s n k) ω *
        (X (min r (s n (k + 1))) ω - X (min r (s n k)) ω)) - J r ω) t) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_riemann_integral h𝓕 hX_sm hYad hYc hJ hs0 hst hmono hmesh
  have hA_val : TendstoInMeasure P (fun n ω ↦
      (∑ k ∈ Finset.range (κ n), X (s n k) ω * (Y (s n (k + 1)) ω - Y (s n k) ω)) - I t ω)
      atTop (fun _ ↦ 0) := by
    have h := tendstoInMeasure_zero_of_runningSup (P := P) (t := t) hRA
    refine h.congr_left fun n ↦ EventuallyEq.of_eq (funext fun ω ↦ ?_)
    refine congrArg₂ (· - ·) ?_ rfl
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨h1, h2⟩ := min_partition_eq (hst n) (hmono n) hk
    rw [h1, h2]
  have hB_val : TendstoInMeasure P (fun n ω ↦
      (∑ k ∈ Finset.range (κ n), Y (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω)) - J t ω)
      atTop (fun _ ↦ 0) := by
    have h := tendstoInMeasure_zero_of_runningSup (P := P) (t := t) hRB
    refine h.congr_left fun n ↦ EventuallyEq.of_eq (funext fun ω ↦ ?_)
    refine congrArg₂ (· - ·) ?_ rfl
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨h1, h2⟩ := min_partition_eq (hst n) (hmono n) hk
    rw [h1, h2]
  -- The static remainder vanishes almost surely by integration by parts.
  let D : Ω → ℝ := fun ω ↦ X t ω * Y t ω - X 0 ω * Y 0 ω - I t ω - J t ω - C t ω
  have hD : D =ᵐ[P] (fun _ ↦ 0) := by
    have hparts := (integration_by_parts h𝓕 hI hJ hC_saved).1
    filter_upwards [hparts] with ω hω
    have hωt := hω t
    change X t ω * Y t ω - X 0 ω * Y 0 ω - I t ω - J t ω - C t ω = 0
    linarith [hωt]
  -- Telescoping identity for the sum of products of increments.
  have hidentity : ∀ (n : ℕ) (ω : Ω),
      (∑ k ∈ Finset.range (κ n),
        (X (s n (k + 1)) ω - X (s n k) ω) * (Y (s n (k + 1)) ω - Y (s n k) ω)) =
      X t ω * Y t ω - X 0 ω * Y 0 ω -
        (∑ k ∈ Finset.range (κ n), X (s n k) ω * (Y (s n (k + 1)) ω - Y (s n k) ω)) -
        (∑ k ∈ Finset.range (κ n), Y (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω)) := by
    intro n ω
    have htel := Finset.sum_range_sub (fun k ↦ X (s n k) ω * Y (s n k) ω) (κ n)
    rw [hst n, hs0 n] at htel
    calc
      (∑ k ∈ Finset.range (κ n),
          (X (s n (k + 1)) ω - X (s n k) ω) * (Y (s n (k + 1)) ω - Y (s n k) ω))
          = ∑ k ∈ Finset.range (κ n),
              ((X (s n (k + 1)) ω * Y (s n (k + 1)) ω - X (s n k) ω * Y (s n k) ω) -
                X (s n k) ω * (Y (s n (k + 1)) ω - Y (s n k) ω) -
                Y (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω)) := by
                refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ k ∈ Finset.range (κ n),
              (X (s n (k + 1)) ω * Y (s n (k + 1)) ω - X (s n k) ω * Y (s n k) ω)) -
            (∑ k ∈ Finset.range (κ n), X (s n k) ω * (Y (s n (k + 1)) ω - Y (s n k) ω)) -
            (∑ k ∈ Finset.range (κ n), Y (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = X t ω * Y t ω - X 0 ω * Y 0 ω -
            (∑ k ∈ Finset.range (κ n), X (s n k) ω * (Y (s n (k + 1)) ω - Y (s n k) ω)) -
            (∑ k ∈ Finset.range (κ n), Y (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω)) := by
              rw [htel]
  -- Combine the convergences.
  have hsum_val : TendstoInMeasure P (fun n ω ↦
      (∑ k ∈ Finset.range (κ n), X (s n k) ω * (Y (s n (k + 1)) ω - Y (s n k) ω)) -
        I t ω +
      ((∑ k ∈ Finset.range (κ n), Y (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω)) - J t ω))
      atTop (fun _ ↦ 0) := tendstoInMeasure_zero_add_real hA_val hB_val
  have hneg := tendstoInMeasure_zero_neg_real hsum_val
  have hDadd : TendstoInMeasure P (fun n ω ↦
      D ω + (-((∑ k ∈ Finset.range (κ n), X (s n k) ω * (Y (s n (k + 1)) ω - Y (s n k) ω)) -
        I t ω +
      ((∑ k ∈ Finset.range (κ n), Y (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω)) - J t ω))))
      atTop (fun _ ↦ 0) :=
    hneg.congr (fun n ↦ by
      filter_upwards [hD] with ω hω
      rw [hω, zero_add]) EventuallyEq.rfl
  have hdiff : TendstoInMeasure P (fun n ω ↦
      (∑ k ∈ Finset.range (κ n),
        (X (s n (k + 1)) ω - X (s n k) ω) * (Y (s n (k + 1)) ω - Y (s n k) ω)) - C t ω)
      atTop (fun _ ↦ 0) := by
    refine hDadd.congr_left fun n ↦ EventuallyEq.of_eq (funext fun ω ↦ ?_)
    rw [hidentity n ω]
    dsimp only [D]
    ring
  exact tendstoInMeasure_of_sub_zero hdiff

/-- [kallenberg2021], before Proposition 18.17: `[X, Y]` is almost surely determined by `X` and `Y`,
in a measurable way: `[X, Y]_t` is almost surely equal to a function of the variables `X_s` and
`Y_s`, `s ≤ t`, measurable for the σ-field they generate. -/
theorem exists_measurable_ae_eq_covariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) (t : ℝ≥0) :
    ∃ g : Ω → ℝ, Measurable[⨆ (s : ℝ≥0) (_ : s ≤ t),
      (MeasurableSpace.comap (X s) inferInstance ⊔ MeasurableSpace.comap (Y s) inferInstance)] g ∧ C t =ᵐ[P] g := by
  classical
  let 𝓗 : MeasurableSpace Ω := ⨆ (s : ℝ≥0) (_ : s ≤ t),
    (MeasurableSpace.comap (X s) inferInstance ⊔ MeasurableSpace.comap (Y s) inferInstance)
  let F : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (2 ^ n),
    (X (dyadicPartition t n (k + 1)) ω - X (dyadicPartition t n k) ω) *
      (Y (dyadicPartition t n (k + 1)) ω - Y (dyadicPartition t n k) ω)
  have hconv : TendstoInMeasure P (fun n ↦ F n) atTop (C t) :=
    tendstoInMeasure_sum_increments h𝓕 hC (fun n ↦ dyadicPartition_zero t n)
      (fun n ↦ dyadicPartition_top t n)
      (fun n k _ ↦ dyadicPartition_mono t n (Nat.le_succ k))
      (tendsto_dyadicPartition_mesh t)
  obtain ⟨φ, -, hφlim⟩ := hconv.exists_seq_tendsto_ae
  let g : Ω → ℝ := fun ω ↦ limUnder atTop (fun i ↦ F (φ i) ω)
  have hg_ae : C t =ᵐ[P] g := by
    filter_upwards [hφlim] with ω hω
    exact hω.limUnder_eq.symm
  have hXmeas : ∀ r : ℝ≥0, r ≤ t → Measurable[𝓗] (X r) := by
    intro r hr
    have hle : MeasurableSpace.comap (X r) inferInstance ≤ 𝓗 := by
      refine le_iSup₂_of_le (f := fun s (_ : s ≤ t) ↦
        (MeasurableSpace.comap (X s) inferInstance ⊔
          MeasurableSpace.comap (Y s) inferInstance)) r hr le_sup_left
    exact (comap_measurable (X r)).mono hle le_rfl
  have hYmeas : ∀ r : ℝ≥0, r ≤ t → Measurable[𝓗] (Y r) := by
    intro r hr
    have hle : MeasurableSpace.comap (Y r) inferInstance ≤ 𝓗 := by
      refine le_iSup₂_of_le (f := fun s (_ : s ≤ t) ↦
        (MeasurableSpace.comap (X s) inferInstance ⊔
          MeasurableSpace.comap (Y s) inferInstance)) r hr le_sup_right
    exact (comap_measurable (Y r)).mono hle le_rfl
  have hFmeas : ∀ n : ℕ, Measurable[𝓗] (F n) := by
    intro n
    unfold F
    refine Finset.measurable_sum _ fun k hk ↦ ?_
    have hklt : k < 2 ^ n := Finset.mem_range.mp hk
    have hk1 : k + 1 ≤ 2 ^ n := Nat.succ_le_of_lt hklt
    have hk0 : k ≤ 2 ^ n := Nat.le_of_lt hklt
    exact ((hXmeas _ (dyadicPartition_le_top t n hk1)).sub
      (hXmeas _ (dyadicPartition_le_top t n hk0))).mul
      ((hYmeas _ (dyadicPartition_le_top t n hk1)).sub
        (hYmeas _ (dyadicPartition_le_top t n hk0)))
  have hg_meas : Measurable[𝓗] g := by
    let nodeMeasurableSpace : MeasurableSpace Ω := 𝓗
    have hseq : ∀ i : ℕ, StronglyMeasurable (fun ω ↦ F (φ i) ω) :=
      fun i ↦ (hFmeas (φ i)).stronglyMeasurable
    exact (StronglyMeasurable.limUnder (l := atTop) hseq).measurable
  exact ⟨g, hg_meas, hg_ae⟩

/-- [kallenberg2021], before Proposition 18.17, and its footnote: `[X, Y]` does not depend on the
filtration. If `X` and `Y` are continuous semi-martingales for two filtrations, the two covariations
are almost surely equal. -/
theorem isSemimartingaleCovariation_congr_filtration (h𝓕 : 𝓕.IsCompleteFor P) {𝓖 : Filtration ℝ≥0 m}
    [𝓖.IsRightContinuous] (h𝓖 : 𝓖.IsCompleteFor P) {X Y C C' : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) (hC' : IsSemimartingaleCovariation 𝓖 P X Y C') :
    Indistinguishable P C C' := by
  have hCc : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω :=
    continuous_of_isSemimartingaleCovariation hC
  have hC'c : ∀ᵐ ω ∂P, Continuous fun t ↦ C' t ω :=
    continuous_of_isSemimartingaleCovariation hC'
  refine indistinguishable_of_forall_ae_eq hCc hC'c fun t ↦ ?_
  let F : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (2 ^ n),
    (X (dyadicPartition t n (k + 1)) ω - X (dyadicPartition t n k) ω) *
      (Y (dyadicPartition t n (k + 1)) ω - Y (dyadicPartition t n k) ω)
  have hconv : TendstoInMeasure P F atTop (C t) :=
    tendstoInMeasure_sum_increments h𝓕 hC (fun n ↦ dyadicPartition_zero t n)
      (fun n ↦ dyadicPartition_top t n)
      (fun n k _ ↦ dyadicPartition_mono t n (Nat.le_succ k))
      (tendsto_dyadicPartition_mesh t)
  have hconv' : TendstoInMeasure P F atTop (C' t) :=
    tendstoInMeasure_sum_increments h𝓖 hC' (fun n ↦ dyadicPartition_zero t n)
      (fun n ↦ dyadicPartition_top t n)
      (fun n k _ ↦ dyadicPartition_mono t n (Nat.le_succ k))
      (tendsto_dyadicPartition_mesh t)
  exact tendstoInMeasure_ae_unique hconv hconv'

end Covariation

end Kallenberg.Internal.StochasticCalculus
