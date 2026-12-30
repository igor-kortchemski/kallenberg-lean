/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.SpliceMartingale
public import Kallenberg.Internal.StochasticGeometry.EuclideanLaws
import Kallenberg.StochasticEquations.StochasticEquations
import Kallenberg.StochasticEquations.MartingaleProblems
import Kallenberg.Internal.StochasticEquations.SolutionSecondOrderOperator
import Kallenberg.Internal.StochasticEquations.SolutionMartingaleProblemBounds

/-! # Auxiliary results: Uniqueness up to a chart exit

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`: a law
on the path space that solves the martingale problem up to the exit from an open set agrees, up to
that exit, with the solution of the global problem. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace StoppedUniqueness

open SpliceMartingale

/-! ### Stopping a joined path -/

section Paths

variable {Z : Type*} [TopologicalSpace Z]

/-- Two paths that agree up to the time `cut U h p` have the same value of `cut U h`. -/
theorem cut_congr {U : Set Z} (hu : IsOpen U) (h : ℝ≥0) {p q : C(ℝ≥0, Z)} (hpq : ∀ s ≤ cut U h p, q s = p s) :
    cut U h q = cut U h p := by
  have h1 : cut U h q ≤ cut U h p := by
    rw [cut_le_iff hu]
    rcases (cut_le_iff hu h _ p).1 le_rfl with h2 | ⟨s, hs, h2⟩
    · exact .inl h2
    · exact .inr ⟨s, hs, by rwa [hpq s hs]⟩
  refine h1.antisymm ?_
  rw [cut_le_iff hu]
  rcases (cut_le_iff hu h _ q).1 le_rfl with h2 | ⟨s, hs, h2⟩
  · exact .inl h2
  · exact .inr ⟨s, hs, by rwa [← hpq s (hs.trans h1)]⟩

/-- If `p` is continued by any path from the time `cut U h p` on, the path stopped at the time
`cut U h` does not change. -/
theorem stop_join {U : Set Z} (hu : IsOpen U) (h : ℝ≥0) (p q : C(ℝ≥0, Z)) : stop U h (join (cut U h p) p q) = stop U h p := by
  have h1 : cut U h (join (cut U h p) p q) = cut U h p := cut_congr hu h fun s hs ↦ join_apply_of_le p q hs
  ext1 t
  change join (cut U h p) p q (min t (cut U h (join (cut U h p) p q))) = p (min t (cut U h p))
  rw [h1, join_apply_of_le p q (min_le_right _ _)]

end Paths

/-! ### The operator as a bounded continuous function -/

/-- A continuous matrix function with compact support and a continuous vector function with compact
support are bounded coefficients. -/
private lemma isBoundedCoefficients_state {d : ℕ} {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (ha : ∀ i j, Continuous fun x ↦ A x i j)
    (hk : HasCompactSupport A) {b : (Fin d → ℝ) → Fin d → ℝ} (hb : Continuous b) (hb' : HasCompactSupport b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, (∀ i j, |A x i j| ≤ K) ∧ ∀ i, |b x i| ≤ K := by
  have h1 (i j : Fin d) : ∃ M : ℝ, ∀ x, |A x i j| ≤ M :=
    (ha i j).bounded_above_of_compact_support (hk.comp_left (g := fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) rfl)
  choose M hM using h1
  obtain ⟨C, hC⟩ := hb.bounded_above_of_compact_support hb'
  have hs : 0 ≤ ∑ i, ∑ j, |M i j| := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  refine ⟨∑ i, ∑ j, |M i j| + |C|, by positivity, fun x ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
  · have h2 : |M i j| ≤ ∑ j', |M i j'| := Finset.single_le_sum (f := fun j' ↦ |M i j'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ j', |M i j'| ≤ ∑ i', ∑ j', |M i' j'| :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j', |M i' j'|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith [hM i j x, le_abs_self (M i j), abs_nonneg C]
  · have h2 : |b x i| ≤ ‖b x‖ := norm_le_pi_norm (b x) i
    linarith [hC x, le_abs_self C]

/-- For a test function `f`, the process of the martingale problem is a process `J`, for two bounded
continuous functions. -/
private lemma exists_J {d : ℕ} {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (ha : Continuous A) (hk : HasCompactSupport A)
    {b : (Fin d → ℝ) → Fin d → ℝ} (hb : Continuous b) (hb' : HasCompactSupport b) {f : ZeroAtInftyContinuousMap (Fin d → ℝ) ℝ}
    (hf : f ∈ smoothCompactSupport (Fin d → ℝ)) :
    ∃ F G : (Fin d → ℝ) →ᵇ ℝ, (∀ x, F x = f x) ∧ (∀ x, G x = secondOrderOperator (A x) (b x) f x) ∧
      martingaleProblemProcess (stateFunctional A) (stateFunctional b) f = J F G := by
  obtain ⟨K, hK0, hK⟩ := isBoundedCoefficients_state
    (fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp ha)) hk hb hb'
  have hf2 := Internal.StochasticEquations.contDiff_two_of_mem_smoothCompactSupport hf
  obtain ⟨B, -, hB⟩ := Internal.StochasticEquations.abs_secondOrderOperator_le_of_bound hf2 hf.2 hK0
  have hc : Continuous fun x ↦ secondOrderOperator (A x) (b x) f x :=
    (Internal.StochasticEquations.continuous_secondOrderOperator hf2).comp (ha.prodMk (hb.prodMk continuous_id))
  exact ⟨f.toBCF, .ofNormedAddCommGroup _ hc B fun x ↦ hB _ _ _ (hK x).1 (hK x).2,
    fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

/-! ### Uniqueness -/

/-- Uniqueness up to the exit from an open set. Let the kernel `k` solve the local martingale
problem for `(A, b)`, uniquely for every initial law, and let the law `P` on the path space solve
the martingale problem for `(A, b)` up to the time `cut U h`, the exit from the open set `U` or `h`
if it is smaller. Then the path stopped at this time has the same law under `P` as under the
solution with the same initial law. -/
theorem unique {d : ℕ} (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (ha : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j) (hk : HasCompactSupport A)
    (b : (Fin d → ℝ) → Fin d → ℝ) (hb : ContDiff ℝ ∞ b) (hb' : HasCompactSupport b) (U : Set (Fin d → ℝ))
    (hu : IsOpen U) (h : ℝ≥0) (P : Measure C(ℝ≥0, Fin d → ℝ)) [IsProbabilityMeasure P] (k : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ))
    [IsMarkovKernel k]
    (hkernel : ∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ →
      IsUniqueLocalMartingaleProblemLaw (stateFunctional A) (stateFunctional b) μ (μ.bind k))
    (hm : ∀ f ∈ smoothCompactSupport (Fin d → ℝ),
      Martingale (fun t p ↦ martingaleProblemProcess (stateFunctional A) (stateFunctional b) f (min t (cut U h p)) p)
        (evalFiltration (Fin d → ℝ)) P) :
    P.map (stop U h) = ((P.map (fun p ↦ p 0)).bind k).map (stop U h) := by
  have hAc : Continuous A := continuous_matrix fun i j ↦ (ha i j).continuous
  have hbc : Continuous b := hb.continuous
  have matrixPseudoMetrizable : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hAp : IsProgressiveFunctional (stateFunctional A) :=isProgressiveFunctional_stateFunctional hAc.stronglyMeasurable
  have hbp : IsProgressiveFunctional (stateFunctional b) := isProgressiveFunctional_stateFunctional hbc.stronglyMeasurable
  obtain ⟨K, hK0, hK⟩ := isBoundedCoefficients_state (fun i j ↦ (ha i j).continuous) hk hbc hb'
  have hbdd : IsBoundedCoefficients (stateFunctional A) (stateFunctional b) := ⟨K, fun t x ↦ hK (x t)⟩
  obtain ⟨hr, hstop⟩ := cut_stop U hu h
  have hrm : Measurable (cut U h) := measurable_of_Iic fun t ↦ by
    have h1 := (evalFiltration (Fin d → ℝ)).le t _ (hr t)
    simp only [WithTop.coe_le_coe] at h1
    exact h1
  -- the law of the continuation, started from the endpoint of the stopped path
  have hend : Measurable fun p : C(ℝ≥0, Fin d → ℝ) ↦ p (cut U h p) := by
    have h1 : Continuous fun x : C(ℝ≥0, Fin d → ℝ) × ℝ≥0 ↦ x.1 x.2 := by fun_prop
    exact h1.measurable.comp (measurable_id.prodMk hrm)
  let κ : Kernel C(ℝ≥0, Fin d → ℝ) C(ℝ≥0, Fin d → ℝ) := k.comap _ hend
  have hκ : IsMarkovKernel κ := Kernel.IsMarkovKernel.comap k hend
  have hpoint (x : Fin d → ℝ) : IsUniqueLocalMartingaleProblemLaw (stateFunctional A) (stateFunctional b) (Measure.dirac x) (k x) := by
    have h1 := hkernel (Measure.dirac x) inferInstance
    rwa [Measure.dirac_bind k.measurable x] at h1
  have hstart (x : Fin d → ℝ) : ∀ᵐ q ∂k x, q 0 = x := by
    have h1 : ∀ᵐ y ∂(k x).map (fun q ↦ q 0), y = x := by
      rw [(hpoint x).map_eval_zero]
      exact (ae_dirac_iff (p := fun y ↦ y = x) (measurableSet_singleton x)).2 rfl
    exact ae_of_ae_map (measurable_eval 0).aemeasurable h1
  have hjoin : Measurable fun x : C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, Fin d → ℝ) ↦ join (cut U h x.1) x.1 x.2 :=
    measurable_join.comp ((hrm.comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd))
  let Q : Measure C(ℝ≥0, Fin d → ℝ) := (P ⊗ₘ κ).map fun x ↦ join (cut U h x.1) x.1 x.2
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hjoin.aemeasurable).2 inferInstance
  have hfst : (P ⊗ₘ κ).map Prod.fst = P := Measure.fst_compProd P κ
  -- the joined law solves the global problem
  have hQlaw : IsLocalMartingaleProblemLaw (stateFunctional A) (stateFunctional b) Q := by
    refine (isLocalMartingaleProblemLaw_iff_martingale hAp hbp hbdd).2 fun f hf ↦ ?_
    obtain ⟨F, G, -, -, hFG⟩ := exists_J hAc hk hbc hb' hf
    have h1 := hm f hf
    rw [hFG] at h1 ⊢
    have htop : IsStoppingTime (evalFiltration (Fin d → ℝ)) fun _ ↦ ⊤ := fun t ↦ by simp
    have h2 := splice F G P (cut U h) hr κ (fun _ ↦ ⊤) (fun _ ↦ ⊤) htop h1 (ae_of_all _ fun p ↦ ⟨?_, ?_⟩)
    · rwa [stoppedProcess_const_top] at h2
    · rw [stoppedProcess_const_top, ← hFG]
      exact (isLocalMartingaleProblemLaw_iff_martingale hAp hbp hbdd).1 (hpoint (p (cut U h p))).isLocalMartingaleProblemLaw f hf
    · filter_upwards [hstart (p (cut U h p))] with q hq
      exact ⟨hq, (add_top _).symm⟩
  have hQ0 : Q.map (fun p ↦ p 0) = P.map fun p ↦ p 0 := by
    rw [Measure.map_map (measurable_eval 0) hjoin]
    have h1 : (fun p : C(ℝ≥0, Fin d → ℝ) ↦ p 0) ∘ (fun x : C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, Fin d → ℝ) ↦ join (cut U h x.1) x.1 x.2) =
        (fun p ↦ p 0) ∘ Prod.fst := by
      funext x
      exact join_apply_of_le x.1 x.2 zero_le
    rw [h1, ← Measure.map_map (measurable_eval 0) measurable_fst, hfst]
  have hinit : IsProbabilityMeasure (P.map fun p ↦ p 0) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_eval 0).aemeasurable).2 inferInstance
  rw [← (hkernel _ hinit).eq_of_isLocalMartingaleProblemLaw Q hQlaw hQ0, Measure.map_map hstop hjoin]
  have h1 : stop U h ∘ (fun x : C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, Fin d → ℝ) ↦ join (cut U h x.1) x.1 x.2) = stop U h ∘ Prod.fst := by
    funext x
    exact stop_join hu h x.1 x.2
  rw [h1, ← Measure.map_map hstop measurable_fst, hfst]

end StoppedUniqueness

end Kallenberg.Internal.StochasticGeometry
