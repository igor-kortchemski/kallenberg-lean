/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.SpectralRoot
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Kallenberg.StochasticEquations.StochasticEquations
import Kallenberg.StochasticEquations.MartingaleProblems
import Kallenberg.StochasticEquations.WellPosedness
import Kallenberg.StochasticEquations.StrongSolutions
import Kallenberg.StochasticEquations.FunctionalSolutions

/-! # Auxiliary results: Well-posed cutoff equations and continuous laws

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace EuclideanLaws

/-- If a random variable with measurable map to a measurable singleton space has law a Dirac mass,
then it equals the point almost surely. -/
private lemma ae_eq_of_map_eq_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure α} [IsProbabilityMeasure P] {f : α → β} {x : β}
    (hf : Measurable f) (h : P.map f = Measure.dirac x) : ∀ᵐ a ∂P, f a = x := by
  rw [ae_iff]
  have hpre : P (f ⁻¹' {x}) = 1 := by
    have h1 := congrArg (fun ν : Measure β ↦ ν {x}) h
    rw [Measure.map_apply hf (measurableSet_singleton x)] at h1
    simpa using h1
  have hset : {a | ¬ f a = x} = (f ⁻¹' {x})ᶜ := by
    ext a
    simp
  rw [hset, measure_compl (hf (measurableSet_singleton x)) (by rw [hpre]; simp), hpre,
    measure_univ]
  simp

/-- For smooth, compactly supported coefficients `A` and `b` in `ℝ^d`, with `A` positive
semidefinite, the local martingale problem for `(A, b)` has a unique solution for every initial law,
the solution laws form a Markov kernel, and the kernel is continuous in the weak topology. -/
theorem kernel {d : ℕ} (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ fun x ↦ A x i j) (hk : HasCompactSupport A)
    (hp : ∀ x, (A x).PosSemidef) (b : (Fin d → ℝ) → Fin d → ℝ) (hb : ContDiff ℝ ∞ b)
    (hb' : HasCompactSupport b) :
    ∃ k : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ), IsMarkovKernel k ∧
      (∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ →
        IsUniqueLocalMartingaleProblemLaw (stateFunctional A) (stateFunctional b) μ (μ.bind k)) ∧
      ∀ F : C(ℝ≥0, Fin d → ℝ) →ᵇ ℝ, Continuous fun x ↦ ∫ p, F p ∂k x := by
  let matrixPseudoMetricSpace : PseudoMetricSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetricSpace (Fin d → Fin d → ℝ))
  obtain ⟨R, K_R, hRA, hRcomp, hRlip⟩ := SpectralRoot.root A ha hk hp
  have hRcont : Continuous R := continuous_matrix fun i j ↦ (hRlip i j).continuous
  have hRprog : IsProgressiveFunctional (stateFunctional R) :=
    isProgressiveFunctional_stateFunctional hRcont.stronglyMeasurable
  have hbcont : Continuous b := hb.continuous
  have hbprog : IsProgressiveFunctional (stateFunctional b) :=
    isProgressiveFunctional_stateFunctional hbcont.stronglyMeasurable
  let σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := stateFunctional R
  let drift : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ := stateFunctional b
  have hσprog : IsProgressiveFunctional σ := hRprog
  have hdriftprog : IsProgressiveFunctional drift := hbprog
  have hA_eq : (fun t x ↦ σ t x * (σ t x).transpose) = stateFunctional A := by
    funext t x
    simpa [σ, stateFunctional] using hRA (x t)
  obtain ⟨Cb, hCb⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hb' hb (by simp)
  let K : ℝ≥0 := max K_R Cb
  have hRlipK : ∀ i j, LipschitzWith K fun x ↦ R x i j := fun i j ↦
    (hRlip i j).weaken (le_max_left _ _)
  have hblipK : ∀ i, LipschitzWith K fun x ↦ b x i := fun i ↦
    ((LipschitzWith.eval i).comp hCb).weaken (by rw [one_mul]; exact le_max_right K_R Cb)
  have hLip : IsLipschitzCoefficients σ drift := by
    simpa [σ, drift] using
      (isLipschitzCoefficients_and_hasLinearGrowthCoefficients_stateFunctional
        (σ := R) (b := b) (K := K) hRlipK hblipK).1
  have hRentry : ∀ i j, ∃ M : ℝ, ∀ x, |R x i j| ≤ M := by
    intro i j
    obtain ⟨C, hC⟩ := (hRlip i j).continuous.bounded_above_of_compact_support
      (hRcomp.comp_left (g := fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) (by simp))
    exact ⟨C, fun x ↦ by simpa [Real.norm_eq_abs] using hC x⟩
  choose MR hMR using hRentry
  let K_Rbdd : ℝ := ∑ i, ∑ j, |MR i j|
  have hK_Rbdd_nonneg : 0 ≤ K_Rbdd :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (MR i j)
  have hRbound : ∀ x i j, |R x i j| ≤ K_Rbdd := by
    intro x i j
    have h1 : |R x i j| ≤ MR i j := hMR i j x
    have h2 : MR i j ≤ |MR i j| := le_abs_self _
    have hinner : |MR i j| ≤ ∑ j', |MR i j'| := by
      simpa using Finset.single_le_sum (s := Finset.univ) (f := fun j' ↦ |MR i j'|)
        (fun j' _ ↦ abs_nonneg (MR i j')) (Finset.mem_univ j)
    have houter : ∑ j', |MR i j'| ≤ ∑ i', ∑ j', |MR i' j'| := by
      simpa using Finset.single_le_sum (s := Finset.univ)
        (f := fun i' ↦ ∑ j', |MR i' j'|)
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (MR i' j'))
        (Finset.mem_univ i)
    exact h1.trans (h2.trans (hinner.trans houter))
  obtain ⟨Mb, hMb⟩ := hbcont.bounded_above_of_compact_support hb'
  have hbbound : ∀ x i, |b x i| ≤ |Mb| := by
    intro x i
    calc
      |b x i| = ‖b x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖b x‖ := norm_le_pi_norm (b x) i
      _ ≤ Mb := hMb x
      _ ≤ |Mb| := le_abs_self _
  have hBdd : IsBoundedCoefficients σ drift := by
    refine ⟨K_Rbdd + |Mb|, fun t x ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
    · have h1 : |R (x t) i j| ≤ K_Rbdd := hRbound (x t) i j
      have h2 : K_Rbdd ≤ K_Rbdd + |Mb| := le_add_of_nonneg_right (abs_nonneg Mb)
      simpa [σ, drift, stateFunctional] using h1.trans h2
    · have h1 : |b (x t) i| ≤ |Mb| := hbbound (x t) i
      have h2 : |Mb| ≤ K_Rbdd + |Mb| := le_add_of_nonneg_left hK_Rbdd_nonneg
      simpa [σ, drift, stateFunctional] using h1.trans h2
  have hσc : ∀ t, Continuous (σ t) := fun t ↦ hRcont.comp (continuous_eval_const t)
  have hbc : ∀ t, Continuous (drift t) := fun t ↦ hbcont.comp (continuous_eval_const t)
  have hex_dirac : ∀ x : Fin d → ℝ, WeakExistence σ drift (Measure.dirac x) := by
    intro x
    obtain ⟨Q, hQ, hQ0, -⟩ :=
      exists_isLocalMartingaleProblemLaw_of_continuous hσprog hdriftprog hBdd hσc hbc
        (Measure.dirac x)
    refine ⟨Q, ?_, hQ0⟩
    exact (isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσprog hdriftprog Q).2 hQ
  have huniq_dirac : ∀ x : Fin d → ℝ, PathwiseUniqueness σ drift (Measure.dirac x) := by
    intro x Ω m P 𝓕 B X Y hP hX hY hX0Y0 hPX0
    have hPprob : IsProbabilityMeasure P := hP
    have hX0_meas : Measurable fun ω ↦ X ω 0 :=
      (hX.adapted 0).mono (𝓕.le 0) le_rfl
    have hX0_ae : ∀ᵐ ω ∂P, X ω 0 = x := ae_eq_of_map_eq_dirac hX0_meas hPX0
    have h𝓕_eq : 𝓕.rightCont = 𝓕 := hX.isRightContinuous.eq
    obtain ⟨Φ, hΦ⟩ := exists_stochastic_flow (P := P) (𝓕 := 𝓕)
      hX.isCompleteFor hX.isFiltrationBrownianVec hσprog hdriftprog hBdd hLip
    let ξ : Ω → Fin d → ℝ := fun _ ↦ x
    have hξ : Measurable[𝓕 0] ξ := measurable_const
    obtain ⟨-, -, -, hflow_unique⟩ := hΦ ξ hξ
    have hX_flow : IsSDESolution σ drift 𝓕.rightCont P B X := by
      simpa [h𝓕_eq] using hX
    have hY_flow : IsSDESolution σ drift 𝓕.rightCont P B Y := by
      simpa [h𝓕_eq] using hY
    have hX_eq_flow : ∀ᵐ ω ∂P, X ω = flowPath (Φ ω) (ξ ω) :=
      hflow_unique X hX_flow (by simpa [ξ] using hX0_ae)
    have hY0_ae : ∀ᵐ ω ∂P, Y ω 0 = ξ ω := by
      filter_upwards [hX0_ae, hX0Y0] with ω hX0 hEq
      show Y ω 0 = x
      rw [← hEq, hX0]
    have hY_eq_flow : ∀ᵐ ω ∂P, Y ω = flowPath (Φ ω) (ξ ω) :=
      hflow_unique Y hY_flow hY0_ae
    filter_upwards [hX_eq_flow, hY_eq_flow] with ω hXω hYω
    rw [hXω, hYω]
  have hweak_law_any : ∀ (μ : Measure (Fin d → ℝ)), IsProbabilityMeasure μ →
      ∃ Q : Measure C(ℝ≥0, Fin d → ℝ), IsLocalMartingaleProblemLaw (stateFunctional A) drift Q ∧
        Q.map (fun x ↦ x 0) = μ := by
    intro μ hμ
    have hμprob : IsProbabilityMeasure μ := hμ
    obtain ⟨Q, hQ, hQ0, -⟩ :=
      exists_isLocalMartingaleProblemLaw_of_continuous hσprog hdriftprog hBdd hσc hbc μ
    refine ⟨Q, ?_, hQ0⟩
    simpa [hA_eq] using hQ
  have hstronguniq : ∀ (μ : Measure (Fin d → ℝ)), IsProbabilityMeasure μ →
      StrongExistence σ drift μ ∧ UniquenessInLaw σ drift μ := by
    intro μ hμ
    have hμprob : IsProbabilityMeasure μ := hμ
    exact strongExistence_and_uniquenessInLaw_of_pathwiseUniqueness hσprog hdriftprog
      hex_dirac huniq_dirac μ
  have hunique_all : ∀ (μ : Measure (Fin d → ℝ)), IsProbabilityMeasure μ →
      ∃ Q : Measure C(ℝ≥0, Fin d → ℝ),
        IsUniqueLocalMartingaleProblemLaw (stateFunctional A) drift μ Q := by
    intro μ hμ
    obtain ⟨Q, hQlaw, hQ0⟩ := hweak_law_any μ hμ
    refine ⟨Q, ⟨hQlaw, hQ0, ?_⟩⟩
    intro Q' hQ'law hQ'0
    have hQweak : IsWeakSolutionLaw σ drift Q :=
      (isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσprog hdriftprog Q).2
        (by simpa [← hA_eq] using hQlaw)
    have hQ'weak : IsWeakSolutionLaw σ drift Q' :=
      (isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσprog hdriftprog Q').2
        (by simpa [← hA_eq] using hQ'law)
    exact (hstronguniq μ hμ).2 Q' Q hQ'weak hQweak hQ'0 hQ0
  have hwell_dirac : ∀ x : Fin d → ℝ,
      IsWellPosed (stateFunctional A) drift (Measure.dirac x) :=
    fun x ↦ hunique_all (Measure.dirac x) (Measure.dirac.isProbabilityMeasure)
  have hAcont : Continuous A := continuous_matrix fun i j ↦ (ha i j).continuous
  have hAprog : IsProgressiveFunctional (stateFunctional A) :=
    isProgressiveFunctional_stateFunctional hAcont.stronglyMeasurable
  obtain ⟨k, hk_point, hk_mix⟩ :=
    exists_kernel_isUniqueLocalMartingaleProblemLaw (a := stateFunctional A) (b := drift)
      hAprog hdriftprog hwell_dirac
  have hmarkov : IsMarkovKernel k :=
    ⟨fun x ↦ (hk_point x).isLocalMartingaleProblemLaw.isProbabilityMeasure⟩
  have hmix : ∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ →
      IsUniqueLocalMartingaleProblemLaw (stateFunctional A) (stateFunctional b) μ (μ.bind k) := by
    intro μ hμ
    simpa [drift] using hk_mix μ hμ
  have hbind_prob : ∀ μ : ProbabilityMeasure (Fin d → ℝ),
      IsProbabilityMeasure ((μ : Measure (Fin d → ℝ)).bind k) := fun μ ↦
    isProbabilityMeasure_bind (f := fun x ↦ k x) (Kernel.measurable k).aemeasurable
      (Filter.Eventually.of_forall fun x ↦ hmarkov.isProbabilityMeasure x)
  let Φ : ProbabilityMeasure (Fin d → ℝ) → ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) :=
    fun μ ↦ ⟨(μ : Measure (Fin d → ℝ)).bind k, hbind_prob μ⟩
  have hΦ_unique : ∀ μ : ProbabilityMeasure (Fin d → ℝ),
      IsUniqueLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose) drift
        (μ : Measure (Fin d → ℝ)) (Φ μ : Measure C(ℝ≥0, Fin d → ℝ)) := by
    intro μ
    rw [hA_eq]
    simpa [Φ, drift] using hk_mix (μ : Measure (Fin d → ℝ)) μ.property
  have hcontΦ : Continuous Φ :=
    continuous_of_isUniqueLocalMartingaleProblemLaw hσprog hdriftprog hBdd hσc hbc hΦ_unique
  have hdirac_cont : Continuous fun x : Fin d → ℝ ↦
      (Measure.dirac x).toProbabilityMeasure := by
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    intro F
    simpa [integral_dirac] using F.continuous
  have hcont_int : ∀ F : C(ℝ≥0, Fin d → ℝ) →ᵇ ℝ,
      Continuous fun μ : ProbabilityMeasure (Fin d → ℝ) ↦
        ∫ p, F p ∂(Φ μ : Measure C(ℝ≥0, Fin d → ℝ)) :=
    (ProbabilityMeasure.continuous_iff_forall_continuous_integral).1 hcontΦ
  refine ⟨k, hmarkov, hmix, fun F ↦ ?_⟩
  have hcomp : Continuous fun x : Fin d → ℝ ↦
      ∫ p, F p ∂(Φ (Measure.dirac x).toProbabilityMeasure :
        Measure C(ℝ≥0, Fin d → ℝ)) :=
    (hcont_int F).comp hdirac_cont
  have hfun : (fun x : Fin d → ℝ ↦
      ∫ p, F p ∂(Φ (Measure.dirac x).toProbabilityMeasure :
        Measure C(ℝ≥0, Fin d → ℝ))) =
      (fun x : Fin d → ℝ ↦ ∫ p, F p ∂k x) := by
    funext x
    change ∫ p, F p ∂((Measure.dirac x).bind k) = ∫ p, F p ∂k x
    rw [Measure.dirac_bind (Kernel.measurable k) x]
  rw [hfun] at hcomp
  exact hcomp

end EuclideanLaws

end Kallenberg.Internal.StochasticGeometry
