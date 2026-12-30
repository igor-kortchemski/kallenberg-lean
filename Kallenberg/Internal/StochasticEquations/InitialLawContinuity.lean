/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LimitTheorems.Convergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Kallenberg.Internal.StochasticEquations.SolutionMartingaleProblemBounds
public import Kallenberg.Internal.StochasticEquations.SolutionTightness
public import Kallenberg.Internal.StochasticEquations.SolutionMartingaleLimits

/-! # Continuous dependence on the initial law

Used for the statements of `Kallenberg.StochasticEquations.WellPosedness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty BoundedContinuousFunction

universe u v

namespace Kallenberg.Internal.StochasticEquations

/-- [kallenberg2021], Theorem 32.9 (ii): continuity for the weak topologies of the unique solution
of the martingale problem, as a function of its initial law. -/
theorem continuous_of_isUniqueLocalMartingaleProblemLaw {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients σ b) (hσc : ∀ t, Continuous (σ t)) (hbc : ∀ t, Continuous (b t))
    {Φ : ProbabilityMeasure (Fin d → ℝ) → ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)}
    (hΦ : ∀ μ : ProbabilityMeasure (Fin d → ℝ),
      IsUniqueLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose) b μ (Φ μ)) :
    Continuous Φ := by
  classical
  obtain ⟨K, hK⟩ := hbdd
  let K' : ℝ := max K 0
  have hK'0 : 0 ≤ K' := le_max_right K 0
  have hσK (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (i : Fin d) (j : Fin r) :
      |σ t x i j| ≤ K' := ((hK t x).1 i j).trans (le_max_left K 0)
  have hbK (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (i : Fin d) : |b t x i| ≤ K' :=
    ((hK t x).2 i).trans (le_max_left K 0)
  let a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun t x =>
    σ t x * (σ t x).transpose
  have ha : IsProgressiveFunctional a := isProgressiveFunctional_mul_transpose hσ
  have hprod_bound (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (i j : Fin d) :
      |a t x i j| ≤ (r : ℝ) * K' ^ 2 := by
    simp only [a, Matrix.mul_apply, Matrix.transpose_apply]
    calc
      |∑ k, σ t x i k * σ t x j k| ≤ ∑ k, |σ t x i k * σ t x j k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |σ t x i k| * |σ t x j k| := by simp only [abs_mul]
      _ ≤ ∑ _k : Fin r, K' * K' := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul (hσK t x i k) (hσK t x j k) (abs_nonneg _) hK'0
      _ = (r : ℝ) * K' ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, pow_two]
  let L : ℝ := max ((r : ℝ) * K' ^ 2) K'
  have hL0 : 0 ≤ L := (le_max_right _ _).trans' hK'0
  have habound (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) :
      (∀ i j, |a t x i j| ≤ L) ∧ ∀ i, |b t x i| ≤ L :=
    ⟨fun i j => (hprod_bound t x i j).trans (le_max_left _ _),
      fun i => (hbK t x i).trans (le_max_right _ _)⟩
  have habdd : IsBoundedCoefficients a b := ⟨L, habound⟩
  rw [continuous_iff_seqContinuous]
  intro μn μ hμ
  apply tendsto_of_subseq_tendsto
  intro ns hns
  let ν : ℕ → ProbabilityMeasure (Fin d → ℝ) := fun n => μn (ns n)
  have hν : Tendsto ν atTop (𝓝 μ) := hμ.comp hns
  have hweak (n : ℕ) : IsWeakSolutionLaw σ b (Φ (ν n) : Measure C(ℝ≥0, Fin d → ℝ)) :=
    (isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσ hb _).2
      (hΦ (ν n)).isLocalMartingaleProblemLaw
  choose Ω m P 𝓕 B X hP hSol hlaw using hweak
  let instProbabilityMeasure : ∀ n, IsProbabilityMeasure (P n) := hP
  have hXmeas (n : ℕ) : Measurable (X n) := measurable_of_adapted_eval (hSol n).adapted
  have hinit (n : ℕ) : (P n).map (fun ω => X n ω 0) = (ν n : Measure (Fin d → ℝ)) := by
    change (P n).map ((fun x : C(ℝ≥0, Fin d → ℝ) => x 0) ∘ X n) = (ν n : Measure (Fin d → ℝ))
    rw [← Measure.map_map (measurable_eval 0) (hXmeas n), hlaw]
    exact (hΦ (ν n)).map_eval_zero
  have hνdist : TendstoInDistribution (fun (_ : ℕ) (y : Fin d → ℝ) => y) atTop
      (fun y : Fin d → ℝ => y) (fun n => (ν n : Measure (Fin d → ℝ))) (μ : Measure (Fin d → ℝ)) := by
    refine ⟨fun _ => aemeasurable_id, aemeasurable_id, ?_⟩
    have heq (n : ℕ) :
        (⟨(ν n : Measure (Fin d → ℝ)).map (fun y => y), inferInstance⟩ :
          ProbabilityMeasure (Fin d → ℝ)) = ν n := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_id'
    have heqμ : (⟨(μ : Measure (Fin d → ℝ)).map (fun y => y), inferInstance⟩ :
        ProbabilityMeasure (Fin d → ℝ)) = μ := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_id'
    simpa only [heq, heqμ] using hν
  have htightInitial : IsTightMeasureSet (Set.range fun n => (P n).map fun ω => X n ω 0) := by
    have htight := isTightMeasureSet_range_map_of_tendstoInDistribution hνdist
    simpa only [hinit, Measure.map_id', id_eq] using htight
  have htight : IsTightMeasureSet (Set.range fun n => (P n).map (X n)) := by
    exact isTightMeasureSet_solutions (P := P) (σ := fun _ => σ) (b := fun _ => b)
      (𝓕 := 𝓕) (B := B) (X := X) (fun _ => hσ) (fun _ => hb) hK'0
      (fun _ t x => ⟨fun i j => hσK t x i j, fun i => hbK t x i⟩) hSol htightInitial
  have hrel : IsRelativelyCompactInDistribution X P :=
    isRelativelyCompactInDistribution_of_isTightMeasureSet
      (fun n => (hXmeas n).aemeasurable) htight
  obtain ⟨ms, hms, R, hR, hconv⟩ := hrel id
  let instLimitProbabilityMeasure : IsProbabilityMeasure R := hR
  have hconv' : TendstoInDistribution (fun (_ : ℕ) (x : C(ℝ≥0, Fin d → ℝ)) => x) atTop
      (fun x : C(ℝ≥0, Fin d → ℝ) => x) (fun n => (P (ms n)).map (X (ms n))) R := by
    refine ⟨fun _ => aemeasurable_id, aemeasurable_id, ?_⟩
    simpa only [Measure.map_id, Measure.map_id', id_eq, Subtype.coe_eta] using hconv.tendsto
  have hconvLaw : Tendsto (fun n => Φ (ν (ms n))) atTop
      (𝓝 (⟨R, hR⟩ : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ))) := by
    have heq (n : ℕ) :
        (⟨((P (ms n)).map (X (ms n))).map (fun x => x), inferInstance⟩ :
          ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) = Φ (ν (ms n)) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.coe_mk, Measure.map_id', hlaw]
    have heqR : (⟨R.map (fun x => x), inferInstance⟩ :
        ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) = ⟨R, hR⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_id'
    simpa only [heq, heqR] using hconv'.tendsto
  have hMlim : ∀ f ∈ smoothCompactSupport (Fin d → ℝ), ∀ t : ℝ≥0,
      ∀ (xn : ℕ → C(ℝ≥0, Fin d → ℝ)) (x : C(ℝ≥0, Fin d → ℝ)),
        Tendsto xn atTop (𝓝 x) →
          Tendsto (fun n => martingaleProblemProcess a b f t (xn n)) atTop
            (𝓝 (martingaleProblemProcess a b f t x)) := by
    intro f hf t xn x hx
    apply tendsto_martingaleProblemProcess (a := fun _ => a) (b := fun _ => b)
      (fun _ => ha) (fun _ => hb) hL0 (fun _ => habound) hf hx
    intro s
    have hσlim := (hσc s).continuousAt.tendsto.comp hx
    have hblim := (hbc s).continuousAt.tendsto.comp hx
    have hcont : Continuous fun M : Matrix (Fin d) (Fin r) ℝ => M * M.transpose :=
      continuous_id.matrix_mul continuous_id.matrix_transpose
    exact ⟨hcont.continuousAt.tendsto.comp hσlim, hblim⟩
  have hMbound : ∀ f ∈ smoothCompactSupport (Fin d → ℝ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)),
        |martingaleProblemProcess a b f t x| ≤ C * (1 + (t : ℝ)) ∧
          |martingaleProblemProcess a b f t x| ≤ C * (1 + (t : ℝ)) := by
    intro f hf
    have hf2 : ContDiff ℝ 2 (f : (Fin d → ℝ) → ℝ) := contDiff_two_of_mem_smoothCompactSupport hf
    obtain ⟨F, hF⟩ := f.continuous.bounded_above_of_compact_support hf.2
    obtain ⟨D, hD0, hD⟩ := abs_secondOrderOperator_le_of_bound hf2 hf.2 hL0
    refine ⟨2 * max F 0 + D, by positivity, fun n t x => ⟨?_, ?_⟩⟩
    · exact abs_martingaleProblemProcess_le_of_bound habound hF hD0 hD t x
    · exact abs_martingaleProblemProcess_le_of_bound habound hF hD0 hD t x
  have hmart : ∀ f ∈ smoothCompactSupport (Fin d → ℝ),
      Martingale (martingaleProblemProcess a b f) (evalFiltration (Fin d → ℝ)) R := by
    apply martingale_of_tendsto (a := fun _ => a) (b := fun _ => b) ha hb
      (fun _ => ha) (fun _ => hb) hconv' _ hMlim hMbound
    intro n f hf
    rw [hlaw]
    exact (isLocalMartingaleProblemLaw_iff_martingale ha hb habdd).1
      (hΦ (ν (ms n))).isLocalMartingaleProblemLaw f hf
  have hRLaw : IsLocalMartingaleProblemLaw a b R :=
    (isLocalMartingaleProblemLaw_iff_martingale ha hb habdd).2 hmart
  have heval : Continuous fun x : C(ℝ≥0, Fin d → ℝ) => x 0 := continuous_eval_const 0
  have hmaplim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hconvLaw heval
  have hmapeq (n : ℕ) : (Φ (ν (ms n))).map (fun x => x 0) = ν (ms n) := by
    apply Subtype.ext
    exact (hΦ (ν (ms n))).map_eval_zero
  have hmapμ : Tendsto (fun n => (Φ (ν (ms n))).map (fun x => x 0)) atTop (𝓝 μ) := by
    simpa only [hmapeq, Function.comp_def] using hν.comp hms.tendsto_atTop
  have hRmap : ProbabilityMeasure.map (⟨R, hR⟩ : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ))
      (fun x : C(ℝ≥0, Fin d → ℝ) => x 0) = μ :=
    tendsto_nhds_unique hmaplim hmapμ
  have hRinit : R.map (fun x => x 0) = (μ : Measure (Fin d → ℝ)) := congrArg Subtype.val hRmap
  have hReq : R = (Φ μ : Measure C(ℝ≥0, Fin d → ℝ)) :=
    (hΦ μ).eq_of_isLocalMartingaleProblemLaw R hRLaw hRinit
  have hRPM : (⟨R, hR⟩ : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) = Φ μ := Subtype.ext hReq
  refine ⟨ms, ?_⟩
  simpa only [Function.comp_apply, ν, hRPM] using hconvLaw

end Kallenberg.Internal.StochasticEquations
