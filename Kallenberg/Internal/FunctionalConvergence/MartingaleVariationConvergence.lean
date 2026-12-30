/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.FunctionalConvergence.MartingaleVariations
public import Kallenberg.Martingale.OptionalSampling
public import Mathlib.Probability.Martingale.Convergence

/-! # Auxiliary results

Convergence of a martingale with bounded jumps where one of its variations is bounded.

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.DiscreteVariations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

private lemma enorm_sq_le_of_abs_le {x c : ℝ} (h : |x| ≤ c) : ‖x‖ₑ ^ 2 ≤ ENNReal.ofReal (c ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x)]
  exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (abs_nonneg x) ((abs_nonneg x).trans h)).2 h)

private lemma memLp_centered {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℕ m} {M : ℕ → Ω → ℝ} [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P)
    {c : ℝ} (hc : ∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω - M k ω| ≤ c) (n : ℕ) :
    MemLp (fun ω ↦ M n ω - M 0 ω) 2 P := by
  have hbound : ∀ᵐ ω ∂P, |M n ω - M 0 ω| ≤ n * |c| := by
    have hall : ∀ᵐ ω ∂P, ∀ k, |M (k + 1) ω - M k ω| ≤ c := ae_all_iff.2 hc
    filter_upwards [hall] with ω hω
    have hrepr : M n ω - M 0 ω = ∑ k ∈ Finset.range n, (M (k + 1) ω - M k ω) := by
      simpa using (Finset.sum_range_sub (fun k ↦ M k ω) n).symm
    rw [hrepr]
    calc
      _ ≤ ∑ k ∈ Finset.range n, |M (k + 1) ω - M k ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, |c| := Finset.sum_le_sum fun k _ ↦ (hω k).trans (le_abs_self c)
      _ = n * |c| := by simp
  exact MemLp.of_bound (((hM.stronglyMeasurable n).mono (𝓕.le n)).sub
    ((hM.stronglyMeasurable 0).mono (𝓕.le 0))).aestronglyMeasurable (n * |c|) hbound

private lemma stoppedProcess_clock_le {Ω : Type*} (C : ℕ → Ω → ℝ≥0∞) (d r : ℝ≥0∞)
    (m : ℕ) (ω : Ω) (hC0 : C 0 ω = 0) (hstep : ∀ k, C (k + 1) ω ≤ C k ω + d) :
    stoppedProcess C (hittingAfter C (Set.Ioi r) 0) m ω ≤ r + d := by
  let σ := hittingAfter C (Set.Ioi r) 0
  change stoppedProcess C σ m ω ≤ r + d
  by_cases hσ : σ ω = ⊤
  · have hnot := notMem_of_lt_hittingAfter (u := C) (s := Set.Ioi r) (n := 0) (ω := ω)
      (k := m) (by change (m : WithTop ℕ) < σ ω; simp [hσ]) (Nat.zero_le _)
    have hle : C m ω ≤ r := by simpa only [Set.mem_Ioi, not_lt] using hnot
    rw [stoppedProcess_eq_of_le (by simp [σ, hσ])]
    exact hle.trans (le_add_right le_rfl)
  · lift σ ω to ℕ using hσ with s hs
    by_cases hms : m < s
    · have hnot := notMem_of_lt_hittingAfter (u := C) (s := Set.Ioi r) (n := 0) (ω := ω)
        (k := m) (by change (m : WithTop ℕ) < σ ω; rw [← hs]; exact WithTop.coe_lt_coe.2 hms) (Nat.zero_le _)
      have hle : C m ω ≤ r := by simpa only [Set.mem_Ioi, not_lt] using hnot
      rw [stoppedProcess_eq_of_le (by rw [← hs]; exact WithTop.coe_le_coe.2 hms.le)]
      exact hle.trans (le_add_right le_rfl)
    · have hsm : s ≤ m := le_of_not_gt hms
      rw [stoppedProcess_eq_of_ge (by rw [← hs]; exact WithTop.coe_le_coe.2 hsm)]
      change C (σ ω).untopA ω ≤ r + d
      rw [show (σ ω).untopA = s by rw [← hs]; rfl]
      have hs0 : s ≠ 0 := by
        intro hs0
        have hmem := hittingAfter_mem_set_of_ne_top (u := C) (s := Set.Ioi r) (n := 0) (ω := ω) (by change σ ω ≠ ⊤; rw [← hs]; exact WithTop.coe_ne_top)
        change C (σ ω).untopA ω ∈ Set.Ioi r at hmem
        rw [← hs, hs0] at hmem
        simp [hC0] at hmem
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.pos_of_ne_zero hs0)
      have hprev : (t : WithTop ℕ) < σ ω := by
        rw [← hs]
        simpa using (WithTop.coe_lt_coe.2 (Nat.lt_succ_self t) :
          (t : WithTop ℕ) < ((t + 1 : ℕ) : WithTop ℕ))
      have hnot := notMem_of_lt_hittingAfter (u := C) (s := Set.Ioi r) (n := 0) (ω := ω)
        (k := t) hprev (Nat.zero_le _)
      have hle : C t ω ≤ r := by simpa only [Set.mem_Ioi, not_lt] using hnot
      simpa using (hstep t).trans (add_le_add hle le_rfl)

private lemma ae_exists_tendsto_of_clock_eq_top {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℕ m} {N : ℕ → Ω → ℝ} [IsProbabilityMeasure P]
    (hN : Martingale N 𝓕 P) (hN0 : ∀ ω, N 0 ω = 0) (hN2 : ∀ n, MemLp (N n) 2 P)
    {C : ℕ → Ω → ℝ≥0∞} (hC : Adapted 𝓕 C) (hC0 : ∀ ω, C 0 ω = 0) {d : ℝ≥0∞}
    (hd : d ≠ ∞) (hstep : ∀ k, ∀ᵐ ω ∂P, C (k + 1) ω ≤ C k ω + d)
    (hcomp : Martingale (fun n ω ↦ N n ω ^ 2 - (C n ω).toReal) 𝓕 P) (r : ℕ) :
    ∀ᵐ ω ∂P, hittingAfter C (Set.Ioi (r : ℝ≥0∞)) 0 ω = ⊤ →
      ∃ x, Tendsto (fun n ↦ N n ω) atTop (𝓝 x) := by
  let σ := hittingAfter C (Set.Ioi (r : ℝ≥0∞)) 0
  have hσ : IsStoppingTime 𝓕 σ := hC.isStoppingTime_hittingAfter measurableSet_Ioi
  have hstopN : Martingale (stoppedProcess N σ) 𝓕 P :=
    Kallenberg.martingale_stoppedProcess hN hσ (Set.to_countable _)
  have hstopA : Martingale
      (stoppedProcess (fun n ω ↦ N n ω ^ 2 - (C n ω).toReal) σ) 𝓕 P :=
    Kallenberg.martingale_stoppedProcess hcomp hσ (Set.to_countable _)
  have hA0 : stoppedProcess (fun n ω ↦ N n ω ^ 2 - (C n ω).toReal) σ 0 = 0 := by
    funext ω
    rw [stoppedProcess_eq_of_le (u := fun n ω ↦ N n ω ^ 2 - (C n ω).toReal) (τ := σ)
      (i := (0 : ℕ)) (ω := ω) (by exact bot_le)]
    simp [hN0, hC0]
  have hmeanA (n : ℕ) :
      ∫ ω, stoppedProcess (fun n ω ↦ N n ω ^ 2 - (C n ω).toReal) σ n ω ∂P = 0 := by
    calc
      _ = ∫ ω, P[stoppedProcess (fun n ω ↦ N n ω ^ 2 - (C n ω).toReal) σ n | 𝓕 0] ω ∂P :=
        (integral_condExp (𝓕.le 0)).symm
      _ = ∫ ω, stoppedProcess (fun n ω ↦ N n ω ^ 2 - (C n ω).toReal) σ 0 ω ∂P :=
        integral_congr_ae (hstopA.condExp_ae_eq (Nat.zero_le n))
      _ = 0 := by rw [hA0]; simp
  have hstepall : ∀ᵐ ω ∂P, ∀ k, C (k + 1) ω ≤ C k ω + d := ae_all_iff.2 hstep
  have hsq (n : ℕ) : ∫ ω, (stoppedProcess N σ n ω) ^ 2 ∂P ≤ ((r : ℝ≥0∞) + d).toReal := by
    have hNstop2 : MemLp (stoppedProcess N σ n) 2 P := memLp_stoppedProcess hσ hN2 n
    have hCint : Integrable (fun ω ↦ (stoppedProcess C σ n ω).toReal) P := by
      have hi := hNstop2.integrable_sq.sub (hstopA.integrable n)
      apply hi.congr
      filter_upwards [] with ω
      change (stoppedProcess N σ n ω) ^ 2 -
        ((stoppedProcess N σ n ω) ^ 2 - (stoppedProcess C σ n ω).toReal) =
          (stoppedProcess C σ n ω).toReal
      ring
    have hdiff : (∫ ω, (stoppedProcess N σ n ω) ^ 2 ∂P) -
        ∫ ω, (stoppedProcess C σ n ω).toReal ∂P = 0 := by
      calc
        _ = ∫ ω, ((stoppedProcess N σ n ω) ^ 2 - (stoppedProcess C σ n ω).toReal) ∂P :=
          (integral_sub hNstop2.integrable_sq hCint).symm
        _ = ∫ ω, stoppedProcess (fun n ω ↦ N n ω ^ 2 - (C n ω).toReal) σ n ω ∂P := by
          apply integral_congr_ae
          filter_upwards [] with ω
          rfl
        _ = 0 := hmeanA n
    have hmean : (∫ ω, (stoppedProcess N σ n ω) ^ 2 ∂P) =
        ∫ ω, (stoppedProcess C σ n ω).toReal ∂P := sub_eq_zero.mp hdiff
    have hbound : ∀ᵐ ω ∂P, stoppedProcess C σ n ω ≤ (r : ℝ≥0∞) + d :=
      hstepall.mono fun ω hω ↦ stoppedProcess_clock_le C d r n ω (hC0 ω) hω
    have hreal : ∀ᵐ ω ∂P,
        (stoppedProcess C σ n ω).toReal ≤ ((r : ℝ≥0∞) + d).toReal :=
      hbound.mono fun _ h ↦ ENNReal.toReal_mono (by finiteness) h
    rw [hmean]
    calc
      _ ≤ ∫ _ : Ω, ((r : ℝ≥0∞) + d).toReal ∂P := integral_mono_ae hCint (integrable_const _) hreal
      _ = ((r : ℝ≥0∞) + d).toReal := by simp
  have hbdd (n : ℕ) : eLpNorm (stoppedProcess N σ n) 1 P ≤
      ENNReal.ofReal (1 + ((r : ℝ≥0∞) + d).toReal) := by
    have hNstop2 : MemLp (stoppedProcess N σ n) 2 P := memLp_stoppedProcess hσ hN2 n
    have hNstop1 : Integrable (stoppedProcess N σ n) P := hNstop2.integrable (by norm_num)
    have habs : ∫ ω, ‖stoppedProcess N σ n ω‖ ∂P ≤ 1 + ((r : ℝ≥0∞) + d).toReal := by
      calc
        _ ≤ ∫ ω, (1 + (stoppedProcess N σ n ω) ^ 2) ∂P := by
          apply integral_mono hNstop1.norm ((integrable_const _).add hNstop2.integrable_sq)
          intro ω
          dsimp only [Pi.add_apply, Pi.one_apply]
          rw [Real.norm_eq_abs]
          nlinarith [sq_nonneg (|stoppedProcess N σ n ω| - 1), sq_abs (stoppedProcess N σ n ω)]
        _ = 1 + ∫ ω, (stoppedProcess N σ n ω) ^ 2 ∂P := by
          rw [integral_add (integrable_const _) hNstop2.integrable_sq]
          simp
        _ ≤ 1 + ((r : ℝ≥0∞) + d).toReal := add_le_add le_rfl (hsq n)
    rw [eLpNorm_one_eq_lintegral_enorm hNstop2.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hNstop1]
    exact ENNReal.ofReal_le_ofReal habs
  let R : ℝ≥0 := ⟨1 + ((r : ℝ≥0∞) + d).toReal, by positivity⟩
  have hbdd' (n : ℕ) : eLpNorm (stoppedProcess N σ n) 1 P ≤ R := by
    have hR : (R : ℝ≥0∞) = ENNReal.ofReal (1 + ((r : ℝ≥0∞) + d).toReal) :=
      (ENNReal.ofReal_eq_coe_nnreal (show 0 ≤ 1 + ((r : ℝ≥0∞) + d).toReal by positivity)).symm
    rw [hR]
    exact hbdd n
  have hconv := hstopN.submartingale.exists_ae_tendsto_of_bdd (R := R) hbdd'
  filter_upwards [hconv] with ω hω htop
  change σ ω = ⊤ at htop
  obtain ⟨x, hx⟩ := hω
  refine ⟨x, ?_⟩
  have heq : (fun n ↦ stoppedProcess N σ n ω) = fun n ↦ N n ω := by
    funext n
    apply stoppedProcess_eq_of_le
    change (n : WithTop ℕ) ≤ σ ω
    simp [htop]
  rwa [heq] at hx

/-- Almost surely, a martingale with bounded jumps converges if its quadratic variation or its
predictable variation is bounded. Used for [kallenberg2021], Theorem 22.17: the time-changed paths
have a limit where the clock stops. -/
theorem ae_exists_tendsto_of_discreteQuadraticVariation_or_discretePredictableVariation
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℕ m} {M : ℕ → Ω → ℝ}
    [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P) {c : ℝ}
    (hc : ∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω - M k ω| ≤ c) :
    ∀ᵐ ω ∂P, ((⨆ n, discreteQuadraticVariation M n ω) < ∞ ∨
        (⨆ n, discretePredictableVariation 𝓕 P M n ω) < ∞) →
      ∃ x, Tendsto (fun n ↦ M n ω) atTop (𝓝 x) := by
  let N : ℕ → Ω → ℝ := fun n ω ↦ M n ω - M 0 ω
  have hN : Martingale N 𝓕 P := martingale_sub_initial hM
  have hN0 : ∀ ω, N 0 ω = 0 := fun ω ↦ by simp [N]
  have hN2 : ∀ n, MemLp (N n) 2 P := fun n ↦ memLp_centered hM hc n
  have hQadapt : Adapted 𝓕 (discreteQuadraticVariation M) := adapted_discreteQuadraticVariation hM.stronglyAdapted.adapted
  have hQ0 : ∀ ω, discreteQuadraticVariation M 0 ω = 0 := fun ω ↦ rfl
  have hQstep : ∀ k, ∀ᵐ ω ∂P, discreteQuadraticVariation M (k + 1) ω ≤
      discreteQuadraticVariation M k ω + ENNReal.ofReal (c ^ 2) := by
    intro k
    filter_upwards [hc k] with ω hω
    simp only [discreteQuadraticVariation, Finset.sum_range_succ]
    exact add_le_add le_rfl (enorm_sq_le_of_abs_le hω)
  have hQcomp : Martingale (fun n ω ↦ N n ω ^ 2 - (discreteQuadraticVariation M n ω).toReal) 𝓕 P := by
    simpa only [N, discreteQuadraticVariation_sub_const] using
      (martingale_sq_sub_discreteQuadraticVariation_and_discretePredictableVariation hN hN2).1
  have hPadapt : Adapted 𝓕 (discretePredictableVariation 𝓕 P M) := adapted_discretePredictableVariation 𝓕 P M
  have hP0 : ∀ ω, discretePredictableVariation 𝓕 P M 0 ω = 0 := discretePredictableVariation_zero 𝓕 P M
  have hPstep : ∀ k, ∀ᵐ ω ∂P, discretePredictableVariation 𝓕 P M (k + 1) ω ≤
      discretePredictableVariation 𝓕 P M k ω + ENNReal.ofReal (c ^ 2) := by
    intro k
    have hbound : (fun ω ↦ ‖M (k + 1) ω - M k ω‖ₑ ^ 2) ≤ᵐ[P]
        (fun _ ↦ ENNReal.ofReal (c ^ 2)) := (hc k).mono fun _ h ↦ enorm_sq_le_of_abs_le h
    have hcond := condLExp_mono (mΩ := 𝓕 k) hbound
    rw [condLExp_const (𝓕.le k) P (ENNReal.ofReal (c ^ 2))] at hcond
    filter_upwards [hcond] with ω hω
    simp only [discretePredictableVariation, Finset.sum_range_succ]
    exact add_le_add le_rfl hω
  have hPcomp : Martingale
      (fun n ω ↦ N n ω ^ 2 - (discretePredictableVariation 𝓕 P M n ω).toReal) 𝓕 P := by
    simpa only [N, discretePredictableVariation_sub_const] using
      (martingale_sq_sub_discreteQuadraticVariation_and_discretePredictableVariation hN hN2).2
  have hQall : ∀ᵐ ω ∂P, ∀ r : ℕ,
      hittingAfter (discreteQuadraticVariation M) (Set.Ioi (r : ℝ≥0∞)) 0 ω = ⊤ →
        ∃ x, Tendsto (fun n ↦ N n ω) atTop (𝓝 x) := ae_all_iff.2 fun r ↦
    ae_exists_tendsto_of_clock_eq_top hN hN0 hN2 hQadapt hQ0 ENNReal.ofReal_ne_top hQstep hQcomp r
  have hPall : ∀ᵐ ω ∂P, ∀ r : ℕ,
      hittingAfter (discretePredictableVariation 𝓕 P M) (Set.Ioi (r : ℝ≥0∞)) 0 ω = ⊤ →
        ∃ x, Tendsto (fun n ↦ N n ω) atTop (𝓝 x) := ae_all_iff.2 fun r ↦
    ae_exists_tendsto_of_clock_eq_top hN hN0 hN2 hPadapt hP0 ENNReal.ofReal_ne_top hPstep hPcomp r
  filter_upwards [hQall, hPall] with ω hQω hPω
  intro hvar
  rcases hvar with hfin | hfin
  · obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt hfin.ne
    have hσ : hittingAfter (discreteQuadraticVariation M) (Set.Ioi (r : ℝ≥0∞)) 0 ω = ⊤ := by
      rw [hittingAfter_eq_top_iff]
      intro j _hj
      simp only [Set.mem_Ioi, not_lt]
      exact (le_iSup (fun n ↦ discreteQuadraticVariation M n ω) j).trans hr.le
    obtain ⟨x, hx⟩ := hQω r hσ
    exact ⟨x + M 0 ω, by simpa only [N, sub_add_cancel] using hx.add_const (M 0 ω)⟩
  · obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt hfin.ne
    have hσ : hittingAfter (discretePredictableVariation 𝓕 P M) (Set.Ioi (r : ℝ≥0∞)) 0 ω = ⊤ := by
      rw [hittingAfter_eq_top_iff]
      intro j _hj
      simp only [Set.mem_Ioi, not_lt]
      exact (le_iSup (fun n ↦ discretePredictableVariation 𝓕 P M n ω) j).trans hr.le
    obtain ⟨x, hx⟩ := hPω r hσ
    exact ⟨x + M 0 ω, by simpa only [N, sub_add_cancel] using hx.add_const (M 0 ω)⟩

end Kallenberg.Internal.FunctionalConvergence
