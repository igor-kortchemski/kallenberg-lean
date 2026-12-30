/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.FunctionalConvergence.MartingaleEmbeddingConstruction
public import Kallenberg.Internal.FunctionalConvergence.MartingaleVariations
public import Kallenberg.Internal.FunctionalConvergence.EmbeddingVariationCloseness
public import Kallenberg.Internal.FunctionalConvergence.ClockTimeChangeApproximation
public import Kallenberg.Internal.FunctionalConvergence.SmallJumpConditions

/-! # Auxiliary results: Approximation of martingales with small jumps, each row on its own space

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SmallJumps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.FunctionalConvergence

/-- [kallenberg2021], Theorem 22.17 (i) and (ii), for an array of martingales on separate
probability spaces. -/
theorem exists_isBrownianReal_tendsto_runningSup_clockTimeChange_sub_of_martingale {Ω : ℕ → Type u} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {𝓕 : ∀ n, Filtration ℕ (m n)} {M : ∀ n, ℕ → Ω n → ℝ}
    (hM : ∀ n, Martingale (M n) (𝓕 n) (P n)) (hjump : ∀ n k, ∀ᵐ ω ∂P n, |M n (k + 1) ω - M n k ω| ≤ 1)
    (hsmall : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}) atTop (𝓝 0)) :
    ∃ (Ω' : ℕ → Type u) (_m' : ∀ n, MeasurableSpace (Ω' n)) (P' : ∀ n, Measure (Ω' n)) (π : ∀ n, Ω' n → Ω n) (B : ∀ n, ℝ≥0 → Ω' n → ℝ),
      (∀ n, IsProbabilityMeasure (P' n) ∧ MeasurePreserving (π n) (P' n) (P n) ∧ Function.Surjective (π n) ∧ IsBrownianReal (B n) (P' n)) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P' n {ω | ε ≤
          runningSup (fun t ω ↦ clockTimeChange (discreteQuadraticVariation (M n)) (M n) t (π n ω) - B n t ω)
            (min (⨆ k, discreteQuadraticVariation (M n) k (π n ω)) 1).toNNReal ω}) atTop (𝓝 0)) ∧
          ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P' n {ω | ε ≤
            runningSup (fun t ω ↦ clockTimeChange (discretePredictableVariation (𝓕 n) (P n) (M n)) (M n) t (π n ω) - B n t ω)
              (min (⨆ k, discretePredictableVariation (𝓕 n) (P n) (M n) k (π n ω)) 1).toNNReal ω}) atTop (𝓝 0) := by
  classical
  let N : ∀ n, ℕ → Ω n → ℝ := fun n k ω ↦ M n k ω - M n 0 ω
  have hN (n : ℕ) : Martingale (N n) (𝓕 n) (P n) := martingale_sub_initial (hM n)
  have hN0 (n : ℕ) : N n 0 =ᵐ[P n] 0 := by
    filter_upwards with ω
    simp [N]
  have hex (n : ℕ) := exists_isSkorohodEmbedding_of_martingale (hN n) (hN0 n)
  choose Ω' m' P' π 𝓑 B τ hP' hπ hsurj hE using hex
  let _ (n : ℕ) : MeasurableSpace (Ω' n) := m' n
  let _ (n : ℕ) : IsProbabilityMeasure (P' n) := hP' n
  let M' : ∀ n, ℕ → Ω' n → ℝ := fun n k ω ↦ M n k (π n ω)
  let N' : ∀ n, ℕ → Ω' n → ℝ := fun n k ω ↦ N n k (π n ω)
  let 𝓕' : ∀ n, Filtration ℕ (m' n) := fun n ↦ (𝓕 n).comap (π n) (hπ n).measurable
  let A : ∀ n, ℕ → Ω' n → ℝ≥0∞ := fun n k ω ↦
    discretePredictableVariation (𝓕 n) (P n) (M n) k (π n ω)
  have hMmeas (n k : ℕ) : Measurable (M n k) :=
    ((hM n).stronglyMeasurable k).mono ((𝓕 n).le k) |>.measurable
  have hN'mart (n : ℕ) : Martingale (N' n) (𝓕' n) (P' n) :=
    martingale_comp_measurePreserving (hπ n) (hN n)
  have hjump' (n k : ℕ) : ∀ᵐ ω ∂P' n, |N' n (k + 1) ω - N' n k ω| ≤ 1 := by
    filter_upwards [(hπ n).quasiMeasurePreserving.ae (hjump n k)] with ω hω
    simpa only [N', N, sub_sub_sub_cancel_right] using hω
  have hsmallComp : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto
      (fun n ↦ P' n {ω | ε ≤ ⨆ k, ‖M' n (k + 1) ω - M' n k ω‖ₑ}) atTop (𝓝 0) := by
    intro ε hε
    have hmeas (n : ℕ) : MeasurableSet {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ} :=
      measurableSet_le measurable_const (Measurable.iSup fun k ↦
        ((hMmeas n (k + 1)).sub (hMmeas n k)).enorm)
    have heq : (fun n ↦ P' n {ω | ε ≤ ⨆ k, ‖M' n (k + 1) ω - M' n k ω‖ₑ}) =
        (fun n ↦ P n {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}) := by
      funext n
      change P' n (π n ⁻¹' {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}) = _
      exact (hπ n).measure_preimage (hmeas n).nullMeasurableSet
    rw [heq]
    exact hsmall ε hε
  have hsmall' : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto
      (fun n ↦ P' n {ω | ε ≤ ⨆ k, ‖N' n (k + 1) ω - N' n k ω‖ₑ}) atTop (𝓝 0) := by
    simpa only [N', N, sub_sub_sub_cancel_right] using hsmallComp
  have hBreal (n : ℕ) : IsBrownianReal (B n) (P' n) :=
    (hE n).isFiltrationBrownianReal.isBrownianReal
  have hτ (n : ℕ) : ∀ᵐ ω ∂P' n, Monotone fun k ↦ τ n k ω :=
    Eventually.of_forall (hE n).monotone
  have hemb (n : ℕ) : ∀ᵐ ω ∂P' n, ∀ k, M' n k ω - M' n 0 ω = B n (τ n k ω) ω := by
    simpa only [M', N', N] using (hE n).ae_eq
  have hA_mono (n : ℕ) (ω : Ω' n) : Monotone fun k ↦ A n k ω :=
    monotone_discretePredictableVariation (𝓕 n) (P n) (M n) (π n ω)
  have hA0 (n : ℕ) (ω : Ω' n) : A n 0 ω = 0 := discretePredictableVariation_zero (𝓕 n) (P n) (M n) (π n ω)
  let Dscale : ∀ n, Ω' n → ℝ≥0∞ := fun n ω ↦
    ⨆ (k : ℕ) (_ : (k : WithTop ℕ) ≤ hittingAfter (discreteQuadraticVariation (N' n))
      (Set.Ioi (2 : ℝ≥0∞)) 0 ω),
      max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (N' n) k ω))
        (edist (discreteQuadraticVariation (N' n) k ω)
          (discretePredictableVariation (𝓕' n) (P' n) (N' n) k ω))
  let D : ∀ n, Ω' n → ℝ≥0∞ := fun n ω ↦
    ⨆ (k : ℕ) (_ : ∀ j < k, discreteQuadraticVariation (M' n) j ω ≤ 2),
      max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M' n) k ω))
        (edist (discreteQuadraticVariation (M' n) k ω) (A n k ω))
  have hD_eq (n : ℕ) : Dscale n =ᵐ[P' n] D n := by
    filter_upwards [discretePredictableVariation_comp_ae_eq (hπ n) (hMmeas n)] with ω hω
    have hQ (k : ℕ) : discreteQuadraticVariation (N' n) k ω =
        discreteQuadraticVariation (M' n) k ω := by
      exact discreteQuadraticVariation_sub_const (M' n) (fun ω ↦ M' n 0 ω) k ω
    have hAeq (k : ℕ) : discretePredictableVariation (𝓕' n) (P' n) (N' n) k ω = A n k ω := by
      rw [show N' n = fun k ω ↦ M' n k ω - M' n 0 ω from rfl,
        discretePredictableVariation_sub_const]
      exact hω k
    simp only [Dscale, D, hQ, hAeq, ← forall_lt_le_iff_coe_le_hittingAfter]
  have hD : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P' n {ω | ε ≤ D n ω}) atTop (𝓝 0) := by
    intro ε hε
    have hscale := tendsto_measure_iSup_edist_discreteQuadraticVariation_of_isSkorohodEmbedding
      (𝓕 := 𝓕') (M := N') (𝓑 := 𝓑) (B := B) (τ := τ) hN'mart hjump' hsmall' hE 2 hε
    change Tendsto (fun n ↦ P' n {ω | ε ≤ Dscale n ω}) atTop (𝓝 0) at hscale
    have heq : (fun n ↦ P' n {ω | ε ≤ D n ω}) = (fun n ↦ P' n {ω | ε ≤ Dscale n ω}) := by
      funext n
      apply measure_congr
      filter_upwards [hD_eq n] with ω hω
      simp only [hω]
    rw [heq]
    exact hscale
  have hmod := tendsto_runningSup_clock_of_embedding (M := M') (A := A) (B := B) (τ := τ)
    hA_mono hA0 hBreal hτ hemb hsmallComp hD
  exact ⟨Ω', m', P', π, B, fun n ↦ ⟨hP' n, hπ n, hsurj n, hBreal n⟩, hmod.1, hmod.2⟩

/-- [kallenberg2021], Theorem 22.17 (iii), with the conditional-jump hypothesis. -/
theorem exists_isBrownianReal_tendsto_runningSup_clockTimeChange_sub_of_tsum_condLExp {Ω : ℕ → Type u} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {𝓕 : ∀ n, Filtration ℕ (m n)} {M : ∀ n, ℕ → Ω n → ℝ}
    (hM : ∀ n, Martingale (M n) (𝓕 n) (P n)) (hjump : ∀ n k, ∀ᵐ ω ∂P n, |M n (k + 1) ω - M n k ω| ≤ 1)
    (hcond : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → Tendsto (fun n ↦ P n {ω | δ ≤
      ∑' k, (P n)⁻[{ω | ε < |M n (k + 1) ω - M n k ω|}.indicator 1 | 𝓕 n k] ω}) atTop (𝓝 0)) :
    ∃ (Ω' : ℕ → Type u) (_m' : ∀ n, MeasurableSpace (Ω' n)) (P' : ∀ n, Measure (Ω' n)) (π : ∀ n, Ω' n → Ω n) (B : ∀ n, ℝ≥0 → Ω' n → ℝ),
      (∀ n, IsProbabilityMeasure (P' n) ∧ MeasurePreserving (π n) (P' n) (P n) ∧ Function.Surjective (π n) ∧ IsBrownianReal (B n) (P' n)) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P' n {ω | ε ≤
          runningSup (fun t ω ↦ clockTimeChange (discreteQuadraticVariation (M n)) (M n) t (π n ω) - B n t ω)
            (min (⨆ k, discreteQuadraticVariation (M n) k (π n ω)) 1).toNNReal ω}) atTop (𝓝 0)) ∧
          ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P' n {ω | ε ≤
            runningSup (fun t ω ↦ clockTimeChange (discretePredictableVariation (𝓕 n) (P n) (M n)) (M n) t (π n ω) - B n t ω)
              (min (⨆ k, discretePredictableVariation (𝓕 n) (P n) (M n) k (π n ω)) 1).toNNReal ω}) atTop (𝓝 0) := by
  apply exists_isBrownianReal_tendsto_runningSup_clockTimeChange_sub_of_martingale hM hjump
  exact (tendsto_measure_iSup_enorm_sub_iff_tsum_condLExp
    (fun n ↦ (hM n).stronglyAdapted.adapted)).2 hcond

end Kallenberg.Internal.FunctionalConvergence
