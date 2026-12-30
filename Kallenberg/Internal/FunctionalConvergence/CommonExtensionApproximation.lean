/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
public import Kallenberg.Internal.FunctionalConvergence.MartingaleEmbeddingConstruction
public import Kallenberg.Internal.FunctionalConvergence.EmbeddingVariationCloseness
public import Kallenberg.Internal.FunctionalConvergence.ClockTimeChangeApproximation
public import Kallenberg.Internal.FunctionalConvergence.MartingaleVariations
public import Kallenberg.Internal.Brownian.Reflection

/-! # Auxiliary results: Approximation of martingales with small jumps, all rows on one extension

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SmallJumps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.FunctionalConvergence

/-- [kallenberg2021], Theorem 22.17 (i) and (ii), for martingales `M^n` on one probability space,
with a filtration `𝓕^n` for each: the Brownian motions `B^n` can be defined on one extension of this
space. No relation between the rows is assumed, and none is asserted between the `B^n`. By
`tendsto_measure_iSup_enorm_sub_iff_tsum_condLExp`, the last hypothesis can again be replaced as in
(iii). -/
theorem exists_isBrownianReal_tendstoInMeasure_runningSup_clockTimeChange_sub_of_martingale {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : ℕ → Filtration ℕ m} {M : ℕ → ℕ → Ω → ℝ}
    (hM : ∀ n, Martingale (M n) (𝓕 n) P) (hjump : ∀ n k, ∀ᵐ ω ∂P, |M n (k + 1) ω - M n k ω| ≤ 1)
    (hsmall : TendstoInMeasure P (fun n ω ↦ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ) atTop fun _ ↦ 0) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (B : ℕ → ℝ≥0 → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, IsBrownianReal (B n) P') ∧
        TendstoInMeasure P' (fun n ω ↦
          runningSup (fun t ω ↦ clockTimeChange (discreteQuadraticVariation (M n)) (M n) t (π ω) - B n t ω)
            (min (⨆ k, discreteQuadraticVariation (M n) k (π ω)) 1).toNNReal ω) atTop (fun _ ↦ 0) ∧
          TendstoInMeasure P' (fun n ω ↦
            runningSup (fun t ω ↦ clockTimeChange (discretePredictableVariation (𝓕 n) P (M n)) (M n) t (π ω) - B n t ω)
              (min (⨆ k, discretePredictableVariation (𝓕 n) P (M n) k (π ω)) 1).toNNReal ω) atTop fun _ ↦ 0 := by
  classical
  have hMmeas (n k : ℕ) : Measurable (M n k) :=
    (((hM n).stronglyMeasurable k).mono ((𝓕 n).le k)).measurable
  have hMshift (n : ℕ) : Martingale (fun k ω ↦ M n k ω - M n 0 ω) (𝓕 n) P :=
    martingale_sub_initial (hM n)
  have h0shift (n : ℕ) : (fun k ω ↦ M n k ω - M n 0 ω) 0 =ᵐ[P] 0 := by
    filter_upwards [] with ω
    simp
  choose Ω₀ m₀ P₀ π₀ 𝓑₀ B₀ τ₀ hP₀ hπ₀ hsurj₀ hEmb₀ using fun n ↦
    exists_isSkorohodEmbedding_of_martingale
      (𝓗 := 𝓕 n) (M := fun k ω ↦ M n k ω - M n 0 ω) (hMshift n) (h0shift n)
  let _ : ∀ n, MeasurableSpace (Ω₀ n) := m₀
  have : ∀ n, IsProbabilityMeasure (P₀ n) := hP₀
  have hYexists : ∀ n, ∃ Y : ℝ≥0 → Ω₀ n → ℝ,
      (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧
        (∀ ω, Y 0 ω = 0) ∧ ∀ᵐ ω ∂P₀ n, ∀ t, Y t ω = B₀ n t ω := fun n ↦
    Kallenberg.Internal.Brownian.exists_continuous_modification
      ((hEmb₀ n).isFiltrationBrownianReal.isBrownianReal)
  choose Y hYm hYc hY0 hYB using hYexists
  let W₀ : ∀ n, Ω₀ n → C(ℝ≥0, ℝ) := fun n ω ↦ ⟨fun t ↦ Y n t ω, hYc n ω⟩
  have hW₀m (n : ℕ) : Measurable (W₀ n) := ContinuousMap.measurable_iff_eval.2 (hYm n)
  have hτ₀m (n k : ℕ) : Measurable (τ₀ n k) :=
    ((hEmb₀ n).isStoppingTime k).measurable'.untopD 0
  let η₀ : ∀ n, Ω₀ n → C(ℝ≥0, ℝ) × (ℕ → ℝ≥0) :=
    fun n ω ↦ (W₀ n ω, fun k ↦ τ₀ n k ω)
  have hη₀m (n : ℕ) : Measurable (η₀ n) :=
    (hW₀m n).prodMk (Measurable.of_eval (hτ₀m n))
  let ξ : ℕ → Ω → (ℕ → ℝ) × (ℕ → ℝ≥0∞) :=
    fun n ω ↦ (fun k ↦ M n k ω,
      fun k ↦ discretePredictableVariation (𝓕 n) P (M n) k ω)
  have hξm (n : ℕ) : Measurable (ξ n) :=
    (Measurable.of_eval (hMmeas n)).prodMk
      (Measurable.of_eval (measurable_discretePredictableVariation (𝓕 n) P (M n)))
  let ξ₀ : ∀ n, Ω₀ n → (ℕ → ℝ) × (ℕ → ℝ≥0∞) := fun n ↦ ξ n ∘ π₀ n
  have hξ₀m (n : ℕ) : Measurable (ξ₀ n) := (hξm n).comp (hπ₀ n).measurable
  have hξdist (n : ℕ) : IdentDistrib (ξ n) (ξ₀ n) P (P₀ n) := by
    refine ⟨(hξm n).aemeasurable, (hξ₀m n).aemeasurable, ?_⟩
    change Measure.map (ξ n) P = Measure.map ((ξ n) ∘ π₀ n) (P₀ n)
    rw [← Measure.map_map (hξm n) (hπ₀ n).measurable, (hπ₀ n).map_eq]
  have : StandardBorelSpace C(ℝ≥0, ℝ) := standardBorelSpace_continuousMap
  obtain ⟨Ω', m', P', π, η, hP', hπ, hsurj, hη, hpair⟩ :=
    exists_extension_transfer_seq
      (Ω := Ω) (mΩ := m) (P := P)
      (S := fun _ ↦ (ℕ → ℝ) × (ℕ → ℝ≥0∞))
      (T := fun _ ↦ C(ℝ≥0, ℝ) × (ℕ → ℝ≥0))
      (Ω₀ := Ω₀) (P₀ := P₀)
      hξm hξ₀m hη₀m hξdist
  let _ : MeasurableSpace Ω' := m'
  have : IsProbabilityMeasure P' := hP'
  let B : ℕ → ℝ≥0 → Ω' → ℝ := fun n t ω ↦ (η n ω).1 t
  let τ : ℕ → ℕ → Ω' → ℝ≥0 := fun n k ω ↦ (η n ω).2 k
  have hBreal (n : ℕ) : IsBrownianReal (B n) P' := by
    have hWdist : IdentDistrib (fun ω : Ω' ↦ (η n ω).1) (fun ω : Ω₀ n ↦ (η₀ n ω).1) P' (P₀ n) :=
      (hpair n).comp (measurable_fst.comp measurable_snd)
    have hYpre : IsPreBrownianReal (fun t ω ↦ Y n t ω) (P₀ n) :=
      ((hEmb₀ n).isFiltrationBrownianReal.isBrownianReal).toIsPreBrownianReal.congr fun t ↦ by
        filter_upwards [hYB n] with ω hω
        exact (hω t).symm
    exact isBrownianReal_of_identDistrib hWdist hYpre
  have hMup (n : ℕ) : Measurable fun x : Ω ↦ ⨆ k, ‖M n (k + 1) x - M n k x‖ₑ :=
    Measurable.iSup fun k ↦ ((hMmeas n (k + 1)).sub (hMmeas n k)).enorm
  have hJ : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n ↦ P' {ω | ε ≤ ⨆ k, ‖M n (k + 1) (π ω) - M n k (π ω)‖ₑ}) atTop (𝓝 0) := by
    intro ε hε
    have h' : Tendsto (fun n ↦ P {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}) atTop (𝓝 0) := by
      simpa only [ENNReal.edist_zero_right] using hsmall ε hε
    have hfun : (fun n ↦ P' {ω | ε ≤ ⨆ k, ‖M n (k + 1) (π ω) - M n k (π ω)‖ₑ}) =
        fun n ↦ P {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ} := by
      funext n
      have hset : MeasurableSet {ω : Ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ} :=
        measurableSet_le measurable_const (hMup n)
      exact hπ.measure_preimage hset.nullMeasurableSet
    rw [hfun]
    exact h'
  let α := ((ℕ → ℝ) × (ℕ → ℝ≥0∞)) × (C(ℝ≥0, ℝ) × (ℕ → ℝ≥0))
  have hαcoord (k : ℕ) : Measurable fun p : α ↦ p.2.2 k :=
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  have hmono_meas : MeasurableSet {p : α | ∀ k, p.2.2 k ≤ p.2.2 (k + 1)} := by
    have heq : {p : α | ∀ k, p.2.2 k ≤ p.2.2 (k + 1)} =
        ⋂ k, {p : α | p.2.2 k ≤ p.2.2 (k + 1)} := by
      ext p
      simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ measurableSet_le (hαcoord k) (hαcoord (k + 1))
  have hmono₀ (n : ℕ) : ∀ᵐ ω ∂P₀ n, ∀ k, (η₀ n ω).2 k ≤ (η₀ n ω).2 (k + 1) :=
    ae_of_all _ fun ω k ↦ (hEmb₀ n).monotone ω k.le_succ
  have hmono (n : ℕ) : ∀ᵐ ω ∂P', ∀ k, (η n ω).2 k ≤ (η n ω).2 (k + 1) :=
    (hpair n).symm.ae_snd hmono_meas (hmono₀ n)
  have hτ (n : ℕ) : ∀ᵐ ω ∂P', Monotone fun k ↦ τ n k ω := by
    filter_upwards [hmono n] with ω hω
    exact monotone_nat_of_le_succ hω
  have hαx (k : ℕ) : Measurable fun p : α ↦ p.1.1 k :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)
  have hαval (k : ℕ) : Measurable fun p : α ↦ p.2.1 (p.2.2 k) :=
    measurable_eval_path (measurable_fst.comp measurable_snd) (hαcoord k)
  have hemb_meas : MeasurableSet {p : α | ∀ k, p.1.1 k - p.1.1 0 = p.2.1 (p.2.2 k)} := by
    have heq : {p : α | ∀ k, p.1.1 k - p.1.1 0 = p.2.1 (p.2.2 k)} =
        ⋂ k, {p : α | p.1.1 k - p.1.1 0 = p.2.1 (p.2.2 k)} := by
      ext p
      simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ measurableSet_eq_fun ((hαx k).sub (hαx 0)) (hαval k)
  have hemb₀ (n : ℕ) : ∀ᵐ ω ∂P₀ n, ∀ k,
      (ξ₀ n ω).1 k - (ξ₀ n ω).1 0 = (η₀ n ω).1 ((η₀ n ω).2 k) := by
    filter_upwards [(hEmb₀ n).ae_eq, hYB n] with ω he hy
    intro k
    change M n k (π₀ n ω) - M n 0 (π₀ n ω) = Y n (τ₀ n k ω) ω
    rw [he k, hy (τ₀ n k ω)]
  have hemb (n : ℕ) : ∀ᵐ ω ∂P', ∀ k,
      M n k (π ω) - M n 0 (π ω) = B n (τ n k ω) ω := by
    have h := (hpair n).symm.ae_snd hemb_meas (hemb₀ n)
    filter_upwards [h] with ω hω k
    exact hω k
  let 𝓕₀ : ∀ n, Filtration ℕ (m₀ n) :=
    fun n ↦ (𝓕 n).comap (π₀ n) (hπ₀ n).measurable
  let Mshift : ∀ n, ℕ → Ω₀ n → ℝ :=
    fun n k ω ↦ M n k (π₀ n ω) - M n 0 (π₀ n ω)
  have hMshift₀ (n : ℕ) : Martingale (Mshift n) (𝓕₀ n) (P₀ n) :=
    martingale_comp_measurePreserving (hπ₀ n) (hMshift n)
  have hrowjump (n k : ℕ) : ∀ᵐ ω ∂P₀ n, |Mshift n (k + 1) ω - Mshift n k ω| ≤ 1 := by
    have h := (hπ₀ n).quasiMeasurePreserving.ae (hjump n k)
    filter_upwards [h] with ω hω
    simpa [Mshift, sub_sub_sub_cancel_right] using hω
  have hsmall₀ : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n ↦ P₀ n {ω | ε ≤ ⨆ k, ‖Mshift n (k + 1) ω - Mshift n k ω‖ₑ}) atTop (𝓝 0) := by
    intro ε hε
    have h' : Tendsto (fun n ↦ P {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}) atTop (𝓝 0) := by
      simpa only [ENNReal.edist_zero_right] using hsmall ε hε
    have hfun : (fun n ↦ P₀ n {ω | ε ≤ ⨆ k, ‖Mshift n (k + 1) ω - Mshift n k ω‖ₑ}) =
        fun n ↦ P {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ} := by
      funext n
      have hset : MeasurableSet {ω : Ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ} :=
        measurableSet_le measurable_const (hMup n)
      have hseteq : {ω : Ω₀ n | ε ≤ ⨆ k, ‖Mshift n (k + 1) ω - Mshift n k ω‖ₑ} =
          π₀ n ⁻¹' {ω : Ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ} := by
        ext ω
        simp [Mshift, sub_sub_sub_cancel_right]
      rw [hseteq, (hπ₀ n).measure_preimage hset.nullMeasurableSet]
    rw [hfun]
    exact h'
  let F : ∀ n, Ω₀ n → ℝ≥0∞ := fun n ω ↦
    ⨆ (k : ℕ) (_ : (k : WithTop ℕ) ≤ hittingAfter
        (discreteQuadraticVariation (Mshift n)) (Set.Ioi (2 : ℝ≥0∞)) 0 ω),
      max (edist (τ₀ n k ω : ℝ≥0∞) (discreteQuadraticVariation (Mshift n) k ω))
        (edist (discreteQuadraticVariation (Mshift n) k ω)
          (discretePredictableVariation (𝓕₀ n) (P₀ n) (Mshift n) k ω))
  have hScale : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n ↦ P₀ n {ω | ε ≤ F n ω}) atTop (𝓝 0) := by
    intro ε hε
    exact tendsto_measure_iSup_edist_discreteQuadraticVariation_of_isSkorohodEmbedding
      (Ω := Ω₀) (m := m₀) (P := P₀) (𝓕 := 𝓕₀) (M := Mshift) (𝓑 := 𝓑₀) (B := B₀) (τ := τ₀)
      hMshift₀ hrowjump hsmall₀ hEmb₀ (t := 2) hε
  let Dfun : α → ℝ≥0∞ := fun p ↦
    ⨆ (k : ℕ) (_ : ∀ j < k, pathQuadraticVariation p.1.1 j ≤ 2),
      max (edist (p.2.2 k : ℝ≥0∞) (pathQuadraticVariation p.1.1 k))
        (edist (pathQuadraticVariation p.1.1 k) (p.1.2 k))
  have hQp (k : ℕ) : Measurable fun p : α ↦ pathQuadraticVariation p.1.1 k :=
    (measurable_pathQuadraticVariation k).comp (measurable_fst.comp measurable_fst)
  have hAp (k : ℕ) : Measurable fun p : α ↦ p.1.2 k :=
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)
  have hUp (k : ℕ) : Measurable fun p : α ↦ ((p.2.2 k : ℝ≥0) : ℝ≥0∞) :=
    (hαcoord k).coe_nnreal_ennreal
  have hVp (k : ℕ) : Measurable fun p : α ↦
      max (edist ((p.2.2 k : ℝ≥0) : ℝ≥0∞) (pathQuadraticVariation p.1.1 k))
        (edist (pathQuadraticVariation p.1.1 k) (p.1.2 k)) :=
    (measurable_edist_ennreal (hUp k) (hQp k)).max (measurable_edist_ennreal (hQp k) (hAp k))
  have hDfun_meas : Measurable Dfun :=
    measurable_iSup_of_forall_lt_mem hVp fun k ↦ measurableSet_le (hQp k) measurable_const
  have hQshift (n k : ℕ) (ω : Ω₀ n) :
      discreteQuadraticVariation (Mshift n) k ω =
        discreteQuadraticVariation (M n) k (π₀ n ω) :=
    discreteQuadraticVariation_sub_const (fun k ω ↦ M n k (π₀ n ω)) (fun ω ↦ M n 0 (π₀ n ω)) k ω
  have hPredShift (n : ℕ) : ∀ᵐ ω ∂P₀ n, ∀ k,
      discretePredictableVariation (𝓕₀ n) (P₀ n) (Mshift n) k ω =
        discretePredictableVariation (𝓕 n) P (M n) k (π₀ n ω) := by
    have hcomp := discretePredictableVariation_comp_ae_eq
      (𝓕 := 𝓕 n) (M := M n) (hπ₀ n) (hMmeas n)
    filter_upwards [hcomp] with ω hω k
    have hsub := discretePredictableVariation_sub_const
      (𝓕 := 𝓕₀ n) (P := P₀ n) (M := fun k ω => M n k (π₀ n ω))
      (c := fun ω => M n 0 (π₀ n ω)) k ω
    simpa [Mshift] using hsub.trans (hω k)
  have hD₀F_val (n : ℕ) (ω : Ω₀ n)
      (hA : ∀ k, discretePredictableVariation (𝓕₀ n) (P₀ n) (Mshift n) k ω =
        discretePredictableVariation (𝓕 n) P (M n) k (π₀ n ω)) :
      Dfun (ξ₀ n ω, η₀ n ω) = F n ω := by
    have hQeq (j : ℕ) : pathQuadraticVariation (ξ₀ n ω).1 j = discreteQuadraticVariation (Mshift n) j ω :=
      (hQshift n j ω).symm
    have hAeq (k : ℕ) : (ξ₀ n ω).2 k = discretePredictableVariation (𝓕₀ n) (P₀ n) (Mshift n) k ω := (hA k).symm
    refine iSup_congr fun k ↦ iSup_congr_Prop ?_ fun _ ↦ ?_
    · simp only [hQeq]
      exact forall_lt_le_iff_coe_le_hittingAfter _ _ _ _
    · exact congrArg₂ max (congrArg (edist (τ₀ n k ω : ℝ≥0∞)) (hQeq k)) (congrArg₂ edist (hQeq k) (hAeq k))
  let D' : ∀ n, Ω' → ℝ≥0∞ := fun n ω => Dfun (ξ n (π ω), η n ω)
  have hD : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n ↦ P' {ω | ε ≤ D' n ω}) atTop (𝓝 0) := by
    intro ε hε
    have hD₀eq (n : ℕ) :
        P' {ω | ε ≤ D' n ω} = P₀ n {ω | ε ≤ Dfun (ξ₀ n ω, η₀ n ω)} :=
      (hpair n).measure_mem_eq (measurableSet_le measurable_const hDfun_meas)
    have hD₀F (n : ℕ) :
        P₀ n {ω | ε ≤ Dfun (ξ₀ n ω, η₀ n ω)} = P₀ n {ω | ε ≤ F n ω} := by
      apply measure_congr
      filter_upwards [hPredShift n] with ω hA
      rw [hD₀F_val n ω hA]
    have hfun : (fun n ↦ P' {ω | ε ≤ D' n ω}) =
        fun n ↦ P₀ n {ω | ε ≤ F n ω} := by
      funext n
      rw [hD₀eq n, hD₀F n]
    rw [hfun]
    exact hScale ε hε
  have hMod := tendsto_runningSup_clock_of_embedding
    (Ω := fun _ ↦ Ω') (m := fun _ ↦ m') (P := fun _ ↦ P')
    (M := fun n k ω ↦ M n k (π ω))
    (A := fun n k ω ↦ discretePredictableVariation (𝓕 n) P (M n) k (π ω))
    (B := B) (τ := τ)
    (fun n ω ↦ monotone_discretePredictableVariation (𝓕 n) P (M n) (π ω))
    (fun n ω ↦ discretePredictableVariation_zero (𝓕 n) P (M n) (π ω))
    hBreal hτ hemb hJ hD
  refine ⟨Ω', m', P', π, B, hP', hπ, hsurj, hBreal, ?_, ?_⟩
  · rw [TendstoInMeasure]
    intro ε hε
    simp_rw [ENNReal.edist_zero_right]
    exact hMod.1 ε hε
  · rw [TendstoInMeasure]
    intro ε hε
    simp_rw [ENNReal.edist_zero_right]
    exact hMod.2 ε hε

end Kallenberg.Internal.FunctionalConvergence
