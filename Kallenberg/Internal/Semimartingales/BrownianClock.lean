/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
import Kallenberg.Martingale.Convergence
import Kallenberg.StochasticCalculus.CovariationChecks
import Kallenberg.StochasticCalculus.QuadraticVariation
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness
-- `import all` for the private `indep_comap_congr_ae`
import all Kallenberg.Internal.LevyProcesses.MonotonePathJumps
-- `import all` for the private `untopA_min_mono`
import all Kallenberg.Internal.Compensator.Meyer
import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
import Kallenberg.Internal.InfinitelyDivisible.LevyIto
import Kallenberg.Internal.FunctionalConvergence.PathMeasurability
import Kallenberg.Internal.FunctionalConvergence.EmbeddingBrownianPaths
import Kallenberg.Internal.Conditioning.ConditionalIndependence
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration

/-! # Auxiliary results: Conditional clock martingale and square

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`. -/

@[expose] public section

set_option linter.style.longFile 0

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

/-! ### Right-continuous extension of martingales -/

/-- A martingale with almost surely right-continuous paths is a martingale for the right-continuous
filtration. -/
theorem BrownianClock.martingale_rightCont {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} (hz : Martingale Z 𝓕 P)
    (hr : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) : Martingale Z 𝓕.rightCont P := by
  refine ⟨fun t ↦ (hz.stronglyAdapted t).mono (𝓕.le_rightCont t), fun s t hst ↦ ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact Filter.EventuallyEq.of_eq <| condExp_of_stronglyMeasurable ((𝓕.rightCont).le s)
      ((hz.stronglyAdapted s).mono (𝓕.le_rightCont s)) (hz.integrable s)
  obtain ⟨u₀, hu₀anti, hu₀gt, hu₀tend⟩ := exists_seq_strictAnti_tendsto_nhdsWithin s
  let u : ℕ → ℝ≥0 := fun n ↦ min (u₀ n) t
  have huanti : Antitone u := fun m n hmn ↦ min_le_min (hu₀anti.antitone hmn) le_rfl
  have hugt : ∀ n, s < u n := fun n ↦ lt_min (hu₀gt n) hlt
  have hule : ∀ n, u n ≤ t := fun n ↦ min_le_right _ _
  have hutend : Tendsto u atTop (𝓝 s) := by
    have h₀ : Tendsto u₀ atTop (𝓝 s) := hu₀tend.mono_right nhdsWithin_le_nhds
    have hmin : Tendsto (fun n ↦ min (u₀ n) t) atTop (𝓝 (min s t)) :=
      h₀.min tendsto_const_nhds
    simpa [u, min_eq_left hlt.le] using hmin
  have hutendGT : Tendsto u atTop (𝓝[>] s) :=
    tendsto_nhdsWithin_iff.2 ⟨hutend, Eventually.of_forall hugt⟩
  let 𝓚 : Filtration ℕᵒᵈ m :=
    { seq := fun n ↦ 𝓕 (u (OrderDual.ofDual n))
      mono' := fun a b hab ↦ 𝓕.mono (huanti hab)
      le' := fun _ ↦ 𝓕.le _ }
  have hinf : (⨅ n : ℕᵒᵈ, (𝓚 n : MeasurableSpace Ω)) = 𝓕.rightCont s := by
    refine le_antisymm ?_ ?_
    · rw [Filtration.rightCont_eq]
      refine le_iInf₂ fun v hv ↦ ?_
      obtain ⟨n, hn⟩ := (hutend.eventually (gt_mem_nhds hv)).exists
      exact (iInf_le (fun n : ℕᵒᵈ ↦ (𝓚 n : MeasurableSpace Ω)) (OrderDual.toDual n)).trans
        (𝓕.mono hn.le)
    · rw [Filtration.rightCont_eq]
      exact le_iInf fun n ↦ iInf₂_le (u n) (hugt n)
  have hconv := (Kallenberg.tendsto_condExp_atBot 𝓚 (hz.integrable t)).1
  rw [hinf] at hconv
  have heq : ∀ᵐ ω ∂P, ∀ n : ℕ, (P[Z t | 𝓕 (u n)]) ω = Z (u n) ω :=
    ae_all_iff.2 fun n ↦ hz.condExp_ae_eq (hule n)
  have hright : ∀ᵐ ω ∂P, Tendsto (fun n : ℕᵒᵈ ↦ Z (u (OrderDual.ofDual n)) ω) atBot (𝓝 (Z s ω)) := by
    filter_upwards [hr] with ω hω
    have h₁ : Tendsto (fun n : ℕ ↦ Z (u n) ω) atTop (𝓝 (Z s ω)) :=
      (show Tendsto (fun t ↦ Z t ω) (𝓝[>] s) (𝓝 (Z s ω)) from hω s).comp hutendGT
    have hofDual : Tendsto (OrderDual.ofDual : ℕᵒᵈ → ℕ) atBot atTop := by
      rw [tendsto_atTop]
      intro b
      refine mem_of_superset (Iic_mem_atBot (OrderDual.toDual b)) ?_
      intro x hx
      exact hx
    exact h₁.comp hofDual
  filter_upwards [hconv, heq, hright] with ω hconvω heqω hrightω
  have h₂ : Tendsto (fun n : ℕᵒᵈ ↦ (P[Z t | 𝓚 n]) ω) atBot (𝓝 (Z s ω)) :=
    hrightω.congr fun n ↦ (heqω (OrderDual.ofDual n)).symm
  exact tendsto_nhds_unique hconvω h₂

namespace BrownianClock

/-! ### Deterministic-time Brownian identities -/

/-- The deterministic second moment of a Brownian increment at ordered times. -/
private lemma integral_sq_sub_eval {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ ω, (B b ω - B a ω) ^ 2 ∂P = (b : ℝ) - (a : ℝ) := by
  have hpre := hB.toIsPreBrownianReal
  have hBb : MemLp (fun ω ↦ B b ω) 2 P :=
    (hpre.isGaussianProcess.hasGaussianLaw_eval b).memLp_two
  have hBa : MemLp (fun ω ↦ B a ω) 2 P :=
    (hpre.isGaussianProcess.hasGaussianLaw_eval a).memLp_two
  have hΔ : MemLp (fun ω ↦ B b ω - B a ω) 2 P := hBb.sub hBa
  have hint : ∫ ω, (B b ω - B a ω) ∂P = 0 := by
    rw [integral_sub (hpre.integrable_eval b) (hpre.integrable_eval a),
      hpre.integral_eval b, hpre.integral_eval a, sub_self]
  have hcov : cov[fun ω ↦ B b ω - B a ω, fun ω ↦ B b ω - B a ω; P] = (b : ℝ) - (a : ℝ) := by
    change cov[(fun ω ↦ B b ω) - (fun ω ↦ B a ω), (fun ω ↦ B b ω) - (fun ω ↦ B a ω); P] = _
    rw [covariance_sub_sub hBb hBa hBb hBa]
    change cov[B b, B b; P] - cov[B b, B a; P] - cov[B a, B b; P] + cov[B a, B a; P] = _
    rw [hpre.covariance_eval b b, hpre.covariance_eval b a, hpre.covariance_eval a b,
      hpre.covariance_eval a a, min_self, min_eq_right hab, min_eq_left hab]
    push_cast
    rw [min_self]
    ring
  have hae : AEMeasurable (fun ω ↦ B b ω - B a ω) P :=
    (hpre.aemeasurable b).sub (hpre.aemeasurable a)
  rw [← hcov, covariance_self hae, variance_of_integral_eq_zero hae hint]

/-- The deterministic second moment of a Brownian motion at a fixed time. -/
private lemma integral_sq_eval {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (t : ℝ≥0) :
    ∫ ω, (B t ω) ^ 2 ∂P = (t : ℝ) := by
  have hpre := hB.toIsPreBrownianReal
  have hBt : MemLp (fun ω ↦ B t ω) 2 P :=
    (hpre.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hint : ∫ ω, B t ω ∂P = 0 := hpre.integral_eval t
  have hcov : cov[fun ω ↦ B t ω, fun ω ↦ B t ω; P] = (t : ℝ) := by
    rw [hpre.covariance_eval t t, min_self]
  have hae : AEMeasurable (fun ω ↦ B t ω) P := hpre.aemeasurable t
  rw [← hcov, covariance_self hae, variance_of_integral_eq_zero hae hint]

/-- The deterministic first moment of a Brownian increment at ordered times. -/
private lemma integral_sub_eval {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (a b : ℝ≥0) :
    ∫ ω, (B b ω - B a ω) ∂P = 0 := by
  have hpre := hB.toIsPreBrownianReal
  rw [integral_sub (hpre.integrable_eval b) (hpre.integrable_eval a),
    hpre.integral_eval b, hpre.integral_eval a, sub_self]

/-- A finite product of indicators of measurable sets evaluated at fixed times is almost everywhere
measurable. -/
private lemma aemeasurable_indicator_prod {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {k : ℕ} {r : Fin k → ℝ≥0}
    {I : Fin k → Set ℝ} (hI : ∀ i, MeasurableSet (I i)) :
    AEMeasurable (fun ω ↦ ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i) ω)) P := by
  refine Finset.aemeasurable_fun_prod Finset.univ (fun i _ ↦ ?_)
  exact (measurable_const.indicator (hI i)).comp_aemeasurable
    (hB.toIsPreBrownianReal.aemeasurable (r i))

/-- The increment `B b - B a` is independent of any finite product of indicators of the path up to
time `a`, when `a ≤ b`. -/
private lemma indepFun_sub_indicator_prod {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {a b : ℝ≥0} (hab : a ≤ b)
    {k : ℕ} {r : Fin k → ℝ≥0} (hr : ∀ i, r i ≤ a) {I : Fin k → Set ℝ} (hI : ∀ i, MeasurableSet (I i)) :
    IndepFun (fun ω ↦ B b ω - B a ω)
      (fun ω ↦ ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i) ω)) P := by
  have hshift := hB.toIsPreBrownianReal.indepFun_shift a
  let φ : (ℝ≥0 → ℝ) → ℝ := fun f ↦ f (b - a)
  have hφ : Measurable φ := measurable_pi_apply (b - a)
  let ψ : (Set.Iic a → ℝ) → ℝ :=
    fun f ↦ ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (f (⟨r i, hr i⟩ : Set.Iic a))
  have hψ : Measurable ψ := by
    refine Finset.measurable_fun_prod Finset.univ (fun i _ ↦ ?_)
    exact measurable_const.indicator (hI i) |>.comp (measurable_pi_apply (⟨r i, hr i⟩ : Set.Iic a))
  have hcomp := hshift.comp hφ hψ
  convert hcomp using 1
  · funext ω
    simp only [Function.comp, φ]
    congr 2
    rw [add_tsub_cancel_of_le hab]
  · rfl

/-- The deterministic Brownian increment has zero integral against past indicators. -/
private lemma integral_sub_mul_indicator_prod_eq_zero {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {a b : ℝ≥0} (hab : a ≤ b) {k : ℕ} {r : Fin k → ℝ≥0} (hr : ∀ i, r i ≤ a)
    {I : Fin k → Set ℝ} (hI : ∀ i, MeasurableSet (I i)) :
    ∫ ω, (B b ω - B a ω) *
      (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i) ω)) ∂P = 0 := by
  have hIndep := indepFun_sub_indicator_prod hB hab hr hI
  have hmeas1 : AEStronglyMeasurable (fun ω ↦ B b ω - B a ω) P :=
    ((hB.toIsPreBrownianReal.aemeasurable b).sub
      (hB.toIsPreBrownianReal.aemeasurable a)).aestronglyMeasurable
  have hmeas2 : AEStronglyMeasurable
      (fun ω ↦ ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i) ω)) P :=
    (aemeasurable_indicator_prod hB hI).aestronglyMeasurable
  have h := hIndep.integral_mul_eq_mul_integral hmeas1 hmeas2
  rw [integral_sub_eval hB a b, zero_mul] at h
  simpa only [Pi.mul_apply] using h

/-- The deterministic centered squared Brownian increment has zero integral against past indicators.
-/
private lemma integral_sq_sub_mul_indicator_prod_eq_zero {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {a b : ℝ≥0} (hab : a ≤ b) {k : ℕ} {r : Fin k → ℝ≥0} (hr : ∀ i, r i ≤ a)
    {I : Fin k → Set ℝ} (hI : ∀ i, MeasurableSet (I i)) :
    ∫ ω, ((B b ω) ^ 2 - (B a ω) ^ 2 - ((b : ℝ) - (a : ℝ))) *
      (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i) ω)) ∂P = 0 := by
  let D : Ω → ℝ := fun ω ↦ ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i) ω)
  let Δ : Ω → ℝ := fun ω ↦ B b ω - B a ω
  let M : Ω → ℝ := fun ω ↦ B a ω
  have hshift := hB.toIsPreBrownianReal.indepFun_shift a
  let φ₁ : (ℝ≥0 → ℝ) → ℝ := fun f ↦ f (b - a)
  have hφ₁ : Measurable φ₁ := measurable_pi_apply (b - a)
  let φ₂ : (ℝ≥0 → ℝ) → ℝ := fun f ↦ (f (b - a)) ^ 2
  have hφ₂ : Measurable φ₂ := (measurable_pi_apply (b - a)).pow_const 2
  let ψ₁ : (Set.Iic a → ℝ) → ℝ :=
    fun f ↦ ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (f (⟨r i, hr i⟩ : Set.Iic a))
  have hψ₁ : Measurable ψ₁ := by
    refine Finset.measurable_fun_prod Finset.univ (fun i _ ↦ ?_)
    exact measurable_const.indicator (hI i) |>.comp (measurable_pi_apply (⟨r i, hr i⟩ : Set.Iic a))
  let ψ₂ : (Set.Iic a → ℝ) → ℝ :=
    fun f ↦ f (⟨a, le_rfl⟩ : Set.Iic a) * ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (f (⟨r i, hr i⟩ : Set.Iic a))
  have hψ₂ : Measurable ψ₂ :=
    (measurable_pi_apply (⟨a, le_rfl⟩ : Set.Iic a)).mul hψ₁
  have hDeltaSqD : IndepFun (fun ω ↦ (Δ ω) ^ 2) D P := by
    have h := hshift.comp hφ₂ hψ₁
    convert h using 1
    · funext ω
      simp only [Function.comp, φ₂, Δ]
      congr 2
      rw [add_tsub_cancel_of_le hab]
    · rfl
  have hDeltaMD : IndepFun Δ (fun ω ↦ M ω * D ω) P := by
    have h := hshift.comp hφ₁ hψ₂
    convert h using 1
    · funext ω
      simp only [Function.comp, φ₁, Δ]
      congr 2
      rw [add_tsub_cancel_of_le hab]
    · rfl
  have hD_meas : AEStronglyMeasurable D P := (aemeasurable_indicator_prod hB hI).aestronglyMeasurable
  have hΔ_meas : AEStronglyMeasurable Δ P :=
    ((hB.toIsPreBrownianReal.aemeasurable b).sub
      (hB.toIsPreBrownianReal.aemeasurable a)).aestronglyMeasurable
  have hM_meas : AEStronglyMeasurable M P :=
    (hB.toIsPreBrownianReal.aemeasurable a).aestronglyMeasurable
  have hDeltaSq_meas : AEStronglyMeasurable (fun ω ↦ (Δ ω) ^ 2) P := hΔ_meas.pow 2
  have hMD_meas : AEStronglyMeasurable (fun ω ↦ M ω * D ω) P := hM_meas.mul hD_meas
  have hDbdd : ∀ ω, |D ω| ≤ 1 := by
    intro ω
    by_cases h : ∃ i : Fin k, B (r i) ω ∉ I i
    · obtain ⟨i, hi⟩ := h
      have hzero : D ω = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [Set.indicator_of_notMem hi]
      simp [hzero]
    · push Not at h
      have hone : D ω = 1 := by
        refine Finset.prod_eq_one (fun i _ ↦ ?_)
        simp [Set.indicator_of_mem (h i)]
      simp [hone]
  have h1 : ∫ ω, (Δ ω) ^ 2 * D ω ∂P = ((b : ℝ) - (a : ℝ)) * ∫ ω, D ω ∂P := by
    have h := hDeltaSqD.integral_mul_eq_mul_integral hDeltaSq_meas hD_meas
    rw [integral_sq_sub_eval hB hab] at h
    simpa only [Pi.mul_apply] using h
  have h2 : ∫ ω, (M ω * D ω) * Δ ω ∂P = 0 := by
    have h := hDeltaMD.symm.integral_mul_eq_mul_integral hMD_meas hΔ_meas
    rw [integral_sub_eval hB a b, mul_zero] at h
    simpa only [Pi.mul_apply] using h
  have h3 : ∫ ω, ((b : ℝ) - (a : ℝ)) * D ω ∂P = ((b : ℝ) - (a : ℝ)) * ∫ ω, D ω ∂P :=
    integral_const_mul _ _
  have hDint : Integrable D P :=
    (integrable_const (1 : ℝ)).mono' hD_meas
      (Eventually.of_forall fun ω ↦ by simpa using hDbdd ω)
  have hMemΔ : MemLp Δ 2 P :=
    ((hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval b).memLp_two).sub
      ((hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval a).memLp_two)
  have hMemM : MemLp M 2 P :=
    (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval a).memLp_two
  have hDeltaSq_int : Integrable (fun ω ↦ (Δ ω) ^ 2 * D ω) P :=
    (hMemΔ.integrable_sq).mul_bdd hD_meas (Eventually.of_forall fun ω ↦ by simpa using hDbdd ω)
  have hMDΔ_int : Integrable (fun ω ↦ (M ω * D ω) * Δ ω) P := by
    have hMΔ : Integrable (fun ω ↦ M ω * Δ ω) P := hMemM.integrable_mul hMemΔ
    refine (hMΔ.mul_bdd hD_meas (Eventually.of_forall fun ω ↦ by simpa using hDbdd ω)).congr
      (Eventually.of_forall fun ω ↦ ?_)
    ring
  have hDint' : Integrable (fun ω ↦ ((b : ℝ) - (a : ℝ)) * D ω) P :=
    hDint.const_mul _
  have hDeltaSq_int : Integrable (fun ω ↦ (Δ ω) ^ 2 * D ω) P := hDeltaSq_int
  have hMDΔ2_int : Integrable (fun ω ↦ 2 * ((M ω * D ω) * Δ ω)) P := hMDΔ_int.const_mul 2
  change ∫ ω, ((B b ω) ^ 2 - (B a ω) ^ 2 - ((b : ℝ) - (a : ℝ))) * D ω ∂P = 0
  let f₁ : Ω → ℝ := fun ω ↦ (Δ ω) ^ 2 * D ω
  let f₂ : Ω → ℝ := fun ω ↦ 2 * ((M ω * D ω) * Δ ω)
  let f₃ : Ω → ℝ := fun ω ↦ ((b : ℝ) - (a : ℝ)) * D ω
  have hf₁ : Integrable f₁ P := hDeltaSq_int
  have hf₂ : Integrable f₂ P := hMDΔ2_int
  have hf₃ : Integrable f₃ P := hDint'
  have hf12 : Integrable (f₁ + f₂) P := hf₁.add hf₂
  calc
    ∫ ω, ((B b ω) ^ 2 - (B a ω) ^ 2 - ((b : ℝ) - (a : ℝ))) * D ω ∂P
        = ∫ ω, (f₁ ω + f₂ ω - f₃ ω) ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ by simp only [f₁, f₂, f₃, Δ, M]; ring)
    _ = (∫ ω, f₁ ω ∂P + ∫ ω, f₂ ω ∂P) - ∫ ω, f₃ ω ∂P := by
          have hsub : ∫ ω, (f₁ + f₂) ω - f₃ ω ∂P =
              (∫ ω, (f₁ + f₂) ω ∂P) - ∫ ω, f₃ ω ∂P := integral_sub hf12 hf₃
          have hsub' : ∫ ω, f₁ ω + f₂ ω - f₃ ω ∂P =
              (∫ ω, f₁ ω + f₂ ω ∂P) - ∫ ω, f₃ ω ∂P := by
            simpa only [Pi.add_apply] using hsub
          rw [hsub', integral_add hf₁ hf₂]
    _ = ((b : ℝ) - (a : ℝ)) * ∫ ω, D ω ∂P + 2 * (∫ ω, (M ω * D ω) * Δ ω ∂P) -
          ((b : ℝ) - (a : ℝ)) * ∫ ω, D ω ∂P := by
          have hf₁_eq : ∫ ω, f₁ ω ∂P = ((b : ℝ) - (a : ℝ)) * ∫ ω, D ω ∂P := h1
          have hf₂_eq : ∫ ω, f₂ ω ∂P = 2 * (∫ ω, (M ω * D ω) * Δ ω ∂P) := integral_const_mul _ _
          have hf₃_eq : ∫ ω, f₃ ω ∂P = ((b : ℝ) - (a : ℝ)) * ∫ ω, D ω ∂P := h3
          rw [hf₁_eq, hf₂_eq, hf₃_eq]
    _ = 0 := by
          rw [h2]
          ring

/-! ### Continuous paths of Brownian motions and independence transfer -/

/-- The continuous-path version of a process, equal to the process outside the exceptional set
where its path is not continuous, and to the zero path on that set. -/
private noncomputable def contPath {Ω : Type u} (B : ℝ≥0 → Ω → ℝ) : Ω → C(ℝ≥0, ℝ) := by
  classical
  exact fun ω ↦ if h : Continuous (fun t ↦ B t ω) ∧ B 0 ω = 0 then ⟨fun t ↦ B t ω, h.1⟩ else 0

/-- The continuous-path version agrees with the process at all times, almost surely. -/
private lemma ae_eq_contPath_eval {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ t, contPath B ω t = B t ω := by
  filter_upwards [hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc h0 t
  simp [contPath, hc, h0]

/-- The continuous-path version of a Brownian motion is almost everywhere measurable. -/
private lemma aemeasurable_contPath {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    AEMeasurable (contPath B) P := by
  refine Kallenberg.Internal.FunctionalConvergence.aemeasurable_continuousMap_of_eval fun t ↦ ?_
  have hEq := ae_eq_contPath_eval hB
  exact (hB.toIsPreBrownianReal.aemeasurable t).congr
    (hEq.mono fun ω hω ↦ (hω t).symm)

/-- The σ-field generated by a random element of `C(ℝ≥0, ℝ)` is generated by its evaluations. -/
private lemma comap_contPath {Ω : Type u} (B : ℝ≥0 → Ω → ℝ) :
    MeasurableSpace.comap (contPath B) inferInstance =
      MeasurableSpace.comap (fun ω t ↦ contPath B ω t) inferInstance := by
  have h := MeasurableSpace.comap_comp (m := (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
    (f := fun (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ w t) (g := contPath B)
  rw [Kallenberg.Internal.FunctionalConvergence.comap_continuousMap_eval] at h
  exact h

/-- A Brownian motion is independent of an initial σ-field, after replacing it by its
continuous-path version. -/
private lemma indep_contPath {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓗 : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hind : Indep (MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance) 𝓗 P) :
    Indep (MeasurableSpace.comap (contPath B) inferInstance) 𝓗 P := by
  rw [comap_contPath B]
  refine Kallenberg.Internal.LevyProcesses.indep_comap_congr_ae hind ?_
  filter_upwards [ae_eq_contPath_eval hB] with ω hω
  funext t
  exact (hω t).symm

set_option linter.style.haveILetI false in
/-- Tonelli and independence: the second moment of a Brownian motion at an independent random time
is the expectation of that time. -/
private lemma lintegral_sq_eval_contPath {Ω : Type u} {𝓗 : MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h𝓗 : 𝓗 ≤ m) {P : @Measure Ω m} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hind : Indep (MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance) 𝓗 P)
    {g : Ω → ℝ≥0} (hg : Measurable[𝓗] g) :
    ∫⁻ ω, ENNReal.ofReal ((contPath B ω (g ω)) ^ 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal (g ω : ℝ) ∂P := by
  letI : MeasurableSpace Ω := m
  let W := contPath B
  have hW_meas : AEMeasurable W P := aemeasurable_contPath hB
  have hg_meas : Measurable g := hg.mono h𝓗 le_rfl
  have hg_aem : AEMeasurable g P := hg_meas.aemeasurable
  have hW_indep : Indep (MeasurableSpace.comap W inferInstance) 𝓗 P := indep_contPath hB hind
  have hIndepFun : IndepFun W g P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right hW_indep (measurable_iff_comap_le.1 hg)
  have hmap : P.map (fun ω ↦ (W ω, g ω)) = (P.map W).prod (P.map g) :=
    (indepFun_iff_map_prod_eq_prod_map_map hW_meas hg_aem).mp hIndepFun
  let F : C(ℝ≥0, ℝ) × ℝ≥0 → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((p.1 p.2) ^ 2)
  have hF_meas : Measurable F := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst measurable_snd).pow_const 2
  have hF_prod : AEMeasurable F ((P.map W).prod (P.map g)) := by
    have h1 : Measurable F := hF_meas
    exact h1.aemeasurable
  have hpair_meas : AEMeasurable (fun ω ↦ (W ω, g ω)) P := hW_meas.prodMk hg_aem
  have hF_map : AEMeasurable F (P.map (fun ω ↦ (W ω, g ω))) := by
    rw [hmap]
    exact hF_prod
  have h_one : ∫⁻ ω, ENNReal.ofReal ((W ω (g ω)) ^ 2) ∂P =
      ∫⁻ p : C(ℝ≥0, ℝ) × ℝ≥0, F p ∂(P.map (fun ω ↦ (W ω, g ω))) := by
    rw [lintegral_map' hF_map hpair_meas]
  have h_two : ∫⁻ p : C(ℝ≥0, ℝ) × ℝ≥0, F p ∂(P.map (fun ω ↦ (W ω, g ω))) =
      ∫⁻ t : ℝ≥0, ∫⁻ w : C(ℝ≥0, ℝ), F (w, t) ∂(P.map W) ∂(P.map g) := by
    rw [hmap, lintegral_prod_symm F hF_prod]
  have hinner (t : ℝ≥0) :
      ∫⁻ w : C(ℝ≥0, ℝ), F (w, t) ∂(P.map W) = ENNReal.ofReal (t : ℝ) := by
    have hm1 : Measurable (fun w : C(ℝ≥0, ℝ) ↦ F (w, t)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      exact ((ContinuousMap.measurable_eval t) : Measurable fun w : C(ℝ≥0, ℝ) ↦ w t).pow_const 2
    have hm1' : AEMeasurable (fun w : C(ℝ≥0, ℝ) ↦ F (w, t)) (P.map W) := hm1.aemeasurable
    have hstep1 : ∫⁻ w : C(ℝ≥0, ℝ), F (w, t) ∂(P.map W) =
        ∫⁻ ω, ENNReal.ofReal ((W ω t) ^ 2) ∂P := by
      rw [lintegral_map' hm1' hW_meas]
    have hstep2 : ∫⁻ ω, ENNReal.ofReal ((W ω t) ^ 2) ∂P =
        ∫⁻ ω, ENNReal.ofReal ((B t ω) ^ 2) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [(ae_eq_contPath_eval hB)] with ω hω
      rw [hω t]
    have hBt_sq : Integrable (fun ω ↦ (B t ω) ^ 2) P :=
      ((hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two).integrable_sq
    have hstep3 : ∫⁻ ω, ENNReal.ofReal ((B t ω) ^ 2) ∂P =
        ENNReal.ofReal (∫ ω, (B t ω) ^ 2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hBt_sq (Eventually.of_forall fun ω ↦ sq_nonneg _)).symm
    rw [hstep1, hstep2, hstep3, integral_sq_eval hB t]
  calc
    ∫⁻ ω, ENNReal.ofReal ((W ω (g ω)) ^ 2) ∂P
        = ∫⁻ p : C(ℝ≥0, ℝ) × ℝ≥0, F p ∂(P.map (fun ω ↦ (W ω, g ω))) := h_one
    _ = ∫⁻ t : ℝ≥0, ∫⁻ w : C(ℝ≥0, ℝ), F (w, t) ∂(P.map W) ∂(P.map g) := h_two
    _ = ∫⁻ t : ℝ≥0, ENNReal.ofReal (t : ℝ) ∂(P.map g) := by
          refine lintegral_congr fun t ↦ hinner t
    _ = ∫⁻ ω, ENNReal.ofReal (g ω : ℝ) ∂P := by
          have hm2 : Measurable (fun t : ℝ≥0 ↦ ENNReal.ofReal (t : ℝ)) :=
            ENNReal.measurable_ofReal.comp measurable_coe_nnreal_real
          rw [lintegral_map' (hm2.aemeasurable) hg_aem]

set_option linter.style.haveILetI false in
/-- The square of a Brownian motion at a bounded independent random time is integrable, with
integral equal to the expectation of the time. -/
private lemma integrable_sq_eval_comp_of_bounded {Ω : Type u} {𝓗 : MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h𝓗 : 𝓗 ≤ m) {P : @Measure Ω m} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hind : Indep (MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance) 𝓗 P)
    {g : Ω → ℝ≥0} (hg : Measurable[𝓗] g) {C : ℝ≥0} (hgC : ∀ ω, g ω ≤ C) :
    Integrable (fun ω ↦ (B (g ω) ω) ^ 2) P ∧
      ∫ ω, (B (g ω) ω) ^ 2 ∂P = ∫ ω, (g ω : ℝ) ∂P := by
  letI : MeasurableSpace Ω := m
  have hlin := lintegral_sq_eval_contPath h𝓗 hB hind hg
  have hW_eq : (fun ω ↦ (contPath B ω (g ω)) ^ 2) =ᵐ[P] fun ω ↦ (B (g ω) ω) ^ 2 := by
    filter_upwards [ae_eq_contPath_eval hB] with ω hω
    rw [hω (g ω)]
  have hlinB : ∫⁻ ω, ENNReal.ofReal ((B (g ω) ω) ^ 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal (g ω : ℝ) ∂P := by
    rw [← hlin]
    refine lintegral_congr_ae ?_
    filter_upwards [hW_eq] with ω hω
    rw [hω]
  have hW_meas : AEMeasurable (fun ω ↦ contPath B ω (g ω)) P := by
    have heval : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ p.1 p.2) :=
      Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst measurable_snd
    have hpair : AEMeasurable (fun ω ↦ (contPath B ω, g ω)) P :=
      (aemeasurable_contPath hB).prodMk (hg.mono h𝓗 le_rfl).aemeasurable
    exact heval.comp_aemeasurable hpair
  have hB_meas : AEStronglyMeasurable (fun ω ↦ (B (g ω) ω) ^ 2) P := by
    have h1 : AEStronglyMeasurable (fun ω ↦ (contPath B ω (g ω)) ^ 2) P := hW_meas.aestronglyMeasurable.pow 2
    exact h1.congr hW_eq
  have hfinite : ∫⁻ ω, ENNReal.ofReal ((B (g ω) ω) ^ 2) ∂P ≠ ∞ := by
    rw [hlinB]
    have hle : ∫⁻ ω, ENNReal.ofReal (g ω : ℝ) ∂P ≤
        ∫⁻ _ : Ω, ENNReal.ofReal (C : ℝ) ∂P :=
      lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (by exact_mod_cast hgC ω)
    have hlt : ∫⁻ _ : Ω, ENNReal.ofReal (C : ℝ) ∂P = ENNReal.ofReal (C : ℝ) := by
      simp [lintegral_const]
    exact ne_of_lt (lt_of_le_of_lt hle (by rw [hlt]; exact ENNReal.ofReal_lt_top))
  have hint : Integrable (fun ω ↦ (B (g ω) ω) ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable hB_meas (Eventually.of_forall fun ω ↦ sq_nonneg _)).mp hfinite
  have hEq_ofReal : ENNReal.ofReal (∫ ω, (B (g ω) ω) ^ 2 ∂P) =
      ENNReal.ofReal (∫ ω, (g ω : ℝ) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω ↦ sq_nonneg _), hlinB]
    have hg_int : Integrable (fun ω ↦ (g ω : ℝ)) P :=
      (integrable_const (C : ℝ)).mono' (measurable_coe_nnreal_real.comp (hg.mono h𝓗 le_rfl)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast hgC ω)
    exact (ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun ω ↦ NNReal.coe_nonneg _)).symm
  refine ⟨hint, ?_⟩
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun ω ↦ sq_nonneg (B (g ω) ω))
    (integral_nonneg fun ω ↦ NNReal.coe_nonneg (g ω))).mp hEq_ofReal

set_option linter.style.haveILetI false in
/-- Fubini with an independent continuous Brownian path: if the conditional integral of `Φ` given
the time data `g` vanishes, then its integral vanishes. -/
private lemma integral_comp_contPath_eq_zero {Ω : Type u} {𝓗 : MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h𝓗 : 𝓗 ≤ m) {P : @Measure Ω m} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hind : Indep (MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance) 𝓗 P)
    {α : Type*} [MeasurableSpace α] {g : Ω → α} (hg : Measurable[𝓗] g)
    {Φ : C(ℝ≥0, ℝ) × α → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ ((P.map (contPath B)).prod (P.map g)))
    (hzero : ∀ ω, ∫ w : C(ℝ≥0, ℝ), Φ (w, g ω) ∂(P.map (contPath B)) = 0) :
    ∫ ω, Φ (contPath B ω, g ω) ∂P = 0 := by
  letI : MeasurableSpace Ω := m
  let W := contPath B
  have hW_meas : AEMeasurable W P := aemeasurable_contPath hB
  have hg_meas : Measurable g := hg.mono h𝓗 le_rfl
  have hg_aem : AEMeasurable g P := hg_meas.aemeasurable
  have hW_indep : Indep (MeasurableSpace.comap W inferInstance) 𝓗 P := indep_contPath hB hind
  have hIndepFun : IndepFun W g P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right hW_indep (measurable_iff_comap_le.1 hg)
  have hmap : P.map (fun ω ↦ (W ω, g ω)) = (P.map W).prod (P.map g) :=
    (indepFun_iff_map_prod_eq_prod_map_map hW_meas hg_aem).mp hIndepFun
  have hpair_meas : AEMeasurable (fun ω ↦ (W ω, g ω)) P := hW_meas.prodMk hg_aem
  have hΦ_map : AEStronglyMeasurable Φ (P.map (fun ω ↦ (W ω, g ω))) := by
    rw [hmap]
    exact hΦ_meas.aestronglyMeasurable
  have hinner_sm : StronglyMeasurable (fun x : α ↦
      ∫ w : C(ℝ≥0, ℝ), Φ (w, x) ∂(P.map W)) :=
    hΦ_meas.stronglyMeasurable.integral_prod_left'
  have hinner_meas : Measurable (fun x : α ↦
      ∫ w : C(ℝ≥0, ℝ), Φ (w, x) ∂(P.map W)) := hinner_sm.measurable
  have hae : ∀ᵐ x ∂(P.map g), (∫ w : C(ℝ≥0, ℝ), Φ (w, x) ∂(P.map W)) = 0 := by
    refine (ae_map_iff hg_aem ?_).mpr (Eventually.of_forall hzero)
    exact measurableSet_eq_fun hinner_meas measurable_const
  calc
    ∫ ω, Φ (W ω, g ω) ∂P
        = ∫ p : C(ℝ≥0, ℝ) × α, Φ p ∂(P.map (fun ω ↦ (W ω, g ω))) := by
          rw [integral_map hpair_meas hΦ_map]
    _ = ∫ p : C(ℝ≥0, ℝ) × α, Φ p ∂((P.map W).prod (P.map g)) := by rw [hmap]
    _ = ∫ x : α, ∫ w : C(ℝ≥0, ℝ), Φ (w, x) ∂(P.map W) ∂(P.map g) :=
          integral_prod_symm Φ hΦ_int
    _ = 0 := by
          rw [integral_congr_ae hae, integral_zero]

/-- Integrability of a deterministic evaluation of the continuous Brownian path under its law. -/
private lemma integrable_eval_map_contPath {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (t : ℝ≥0) :
    Integrable (fun w : C(ℝ≥0, ℝ) ↦ w t) (P.map (contPath B)) := by
  have hW_meas : AEMeasurable (contPath B) P := aemeasurable_contPath hB
  have hmeas_eval : Measurable (fun w : C(ℝ≥0, ℝ) ↦ w t) := ContinuousMap.measurable_eval t
  have hcomp : Integrable (fun ω ↦ contPath B ω t) P :=
    (hB.toIsPreBrownianReal.integrable_eval t).congr
      ((ae_eq_contPath_eval hB).mono fun ω hω ↦ (hω t).symm)
  exact (integrable_map_measure hmeas_eval.aestronglyMeasurable hW_meas).mpr hcomp

/-- Integrability of a deterministic squared evaluation of the continuous Brownian path under its
law. -/
private lemma integrable_sq_eval_map_contPath {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (t : ℝ≥0) :
    Integrable (fun w : C(ℝ≥0, ℝ) ↦ (w t) ^ 2) (P.map (contPath B)) := by
  have hW_meas : AEMeasurable (contPath B) P := aemeasurable_contPath hB
  have hmeas_eval : Measurable (fun w : C(ℝ≥0, ℝ) ↦ (w t) ^ 2) :=
    (ContinuousMap.measurable_eval t).pow_const 2
  have hmem : MemLp (fun ω ↦ (contPath B ω) t) 2 P :=
    ((hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two).ae_eq
      ((ae_eq_contPath_eval hB).mono fun ω hω ↦ (hω t).symm)
  have hcomp : Integrable (fun ω ↦ (contPath B ω t) ^ 2) P := hmem.integrable_sq
  exact (integrable_map_measure hmeas_eval.aestronglyMeasurable hW_meas).mpr hcomp

/-- The time data of a finite family of past clock values, a starting clock value, an ending clock
value, and a marker. -/
private abbrev timeData (k : ℕ) : Type := ℝ≥0 × ℝ≥0 × (Fin k → ℝ≥0) × ℝ

/-- The linear Brownian increment functional. -/
private noncomputable def phiLinear (k : ℕ) (I : Fin k → Set ℝ) (p : C(ℝ≥0, ℝ) × timeData k) : ℝ :=
  p.2.2.2.2 * (p.1 p.2.2.1 - p.1 p.2.1) *
    ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (p.1 (p.2.2.2.1 i))

/-- The squared Brownian increment functional. -/
private noncomputable def phiQuad (k : ℕ) (I : Fin k → Set ℝ) (p : C(ℝ≥0, ℝ) × timeData k) : ℝ :=
  p.2.2.2.2 * ((p.1 p.2.2.1) ^ 2 - (p.1 p.2.1) ^ 2 -
    ((p.2.2.1 : ℝ) - (p.2.1 : ℝ))) *
    ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (p.1 (p.2.2.2.1 i))

private lemma measurable_phiLinear (k : ℕ) {I : Fin k → Set ℝ} (hI : ∀ i, MeasurableSet (I i)) :
    Measurable (phiLinear k I) := by
  have ha : Measurable (fun p : C(ℝ≥0, ℝ) × timeData k ↦ p.1 p.2.1) :=
    Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst
      (measurable_fst.comp measurable_snd)
  have hb : Measurable (fun p : C(ℝ≥0, ℝ) × timeData k ↦ p.1 p.2.2.1) :=
    Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst
      ((measurable_fst.comp measurable_snd).comp measurable_snd)
  have hc : Measurable (fun p : C(ℝ≥0, ℝ) × timeData k ↦ p.2.2.2.2) :=
    (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp measurable_snd
  have hprod : Measurable (fun p : C(ℝ≥0, ℝ) × timeData k ↦
      ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (p.1 (p.2.2.2.1 i))) := by
    refine Finset.measurable_fun_prod Finset.univ (fun i _ ↦ ?_)
    have hri : Measurable (fun p : C(ℝ≥0, ℝ) × timeData k ↦ p.2.2.2.1 i) :=
      (measurable_pi_apply i).comp ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp measurable_snd)
    exact (measurable_const.indicator (hI i)).comp
      (Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst hri)
  exact (hc.mul (hb.sub ha)).mul hprod

private lemma measurable_phiQuad (k : ℕ) {I : Fin k → Set ℝ} (hI : ∀ i, MeasurableSet (I i)) :
    Measurable (phiQuad k I) := by
  have ha : Measurable (fun p : C(ℝ≥0, ℝ) × timeData k ↦ p.1 p.2.1) :=
    Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst
      (measurable_fst.comp measurable_snd)
  have hb : Measurable (fun p : C(ℝ≥0, ℝ) × timeData k ↦ p.1 p.2.2.1) :=
    Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst
      ((measurable_fst.comp measurable_snd).comp measurable_snd)
  have haR : Measurable (fun p : C(ℝ≥0, ℝ) × timeData k ↦ (p.2.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd)
  have hbR : Measurable (fun p : C(ℝ≥0, ℝ) × timeData k ↦ (p.2.2.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp ((measurable_fst.comp measurable_snd).comp measurable_snd)
  have hc : Measurable (fun p : C(ℝ≥0, ℝ) × timeData k ↦ p.2.2.2.2) :=
    (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp measurable_snd
  have hprod : Measurable (fun p : C(ℝ≥0, ℝ) × timeData k ↦
      ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (p.1 (p.2.2.2.1 i))) := by
    refine Finset.measurable_fun_prod Finset.univ (fun i _ ↦ ?_)
    have hri : Measurable (fun p : C(ℝ≥0, ℝ) × timeData k ↦ p.2.2.2.1 i) :=
      (measurable_pi_apply i).comp ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp measurable_snd)
    exact (measurable_const.indicator (hI i)).comp
      (Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst hri)
  have h1 : Measurable (fun p : C(ℝ≥0, ℝ) × timeData k ↦
      (p.1 p.2.2.1) ^ 2 - (p.1 p.2.1) ^ 2) := (hb.pow_const 2).sub (ha.pow_const 2)
  have h2 : Measurable (fun p : C(ℝ≥0, ℝ) × timeData k ↦
      ((p.1 p.2.2.1) ^ 2 - (p.1 p.2.1) ^ 2) - ((p.2.2.1 : ℝ) - (p.2.1 : ℝ))) :=
    h1.sub (hbR.sub haR)
  exact (hc.mul h2).mul hprod

/-- The time-data map generated by two clock values, past clock values along a finite family of
times, and the indicator of an event. -/
private noncomputable def gTimeData {Ω : Type u} {k : ℕ} (a b : Ω → ℝ≥0) (r : Fin k → Ω → ℝ≥0)
    (F : Set Ω) : Ω → timeData k :=
  fun ω ↦ (a ω, b ω, fun i ↦ r i ω, F.indicator (fun _ ↦ (1 : ℝ)) ω)

set_option linter.style.haveILetI false in
/-- The linear increment of the clocked Brownian motion has zero conditional integral against any
finite past indicator against which the increment is independent, up to the localizing bound. -/
private lemma integral_sub_indicator_prod_eq_zero {Ω : Type u} {𝓗 : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (h𝓗 : 𝓗 ≤ m) {P : @Measure Ω m} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hind : Indep (MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance) 𝓗 P)
    {a b : Ω → ℝ≥0} (ha : Measurable[𝓗] a) (hb : Measurable[𝓗] b)
    {k : ℕ} {r : Fin k → Ω → ℝ≥0} (hr : ∀ i, Measurable[𝓗] (r i))
    {I : Fin k → Set ℝ} (hI : ∀ i, MeasurableSet (I i))
    {F : Set Ω} (hF : MeasurableSet[𝓗] F)
    {C : ℝ≥0} (hC : ∀ ω, a ω ≤ C ∧ b ω ≤ C)
    (hgood : ∀ ω, a ω ≤ b ω ∧ (a ω = b ω ∨ ∀ i, r i ω ≤ a ω)) :
    ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω *
      ((B (b ω) ω - B (a ω) ω) * ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)) ∂P = 0 := by
  letI : MeasurableSpace Ω := m
  let W := contPath B
  have hW_meas : AEMeasurable W P := aemeasurable_contPath hB
  let g : Ω → timeData k := gTimeData a b r F
  have hgH : Measurable[𝓗] g := by
    letI : MeasurableSpace Ω := 𝓗
    refine ha.prodMk (hb.prodMk ((measurable_pi_iff.2 hr).prodMk ?_))
    exact measurable_const.indicator hF
  have hg_meas : Measurable g := hgH.mono h𝓗 le_rfl
  have hg_aem : AEMeasurable g P := hg_meas.aemeasurable
  have hIndepFun : IndepFun W g P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_contPath hB hind) (measurable_iff_comap_le.1 hgH)
  have hmap : P.map (fun ω ↦ (W ω, g ω)) = (P.map W).prod (P.map g) :=
    (indepFun_iff_map_prod_eq_prod_map_map hW_meas hg_aem).mp hIndepFun
  -- measurability and boundedness of the past indicator product
  have hB_r_meas : ∀ i : Fin k, AEMeasurable (fun ω ↦ B (r i ω) ω) P := by
    intro i
    have heval : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ p.1 p.2) :=
      Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst measurable_snd
    have hp : AEMeasurable (fun ω ↦ (W ω, r i ω)) P :=
      hW_meas.prodMk ((hr i).mono h𝓗 le_rfl).aemeasurable
    exact (heval.comp_aemeasurable hp).congr
      ((ae_eq_contPath_eval hB).mono fun ω hω ↦ hω (r i ω))
  have hprod_meas : AEMeasurable
      (fun ω ↦ ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)) P := by
    refine Finset.aemeasurable_fun_prod Finset.univ (fun i _ ↦ ?_)
    exact (measurable_const.indicator (hI i)).comp_aemeasurable (hB_r_meas i)
  have hprod_bdd : ∀ ω, |∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)| ≤ 1 := by
    intro ω
    by_cases h : ∃ i : Fin k, B (r i ω) ω ∉ I i
    · obtain ⟨i, hi⟩ := h
      have hzero : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [Set.indicator_of_notMem hi]
      simp [hzero]
    · push Not at h
      have hone : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)) = 1 := by
        refine Finset.prod_eq_one (fun i _ ↦ ?_)
        simp [Set.indicator_of_mem (h i)]
      simp [hone]
  -- integrability of `B (a ω) ω` and `B (b ω) ω`
  have hBa_sq : Integrable (fun ω ↦ (B (a ω) ω) ^ 2) P :=
    (integrable_sq_eval_comp_of_bounded h𝓗 hB hind ha (fun ω ↦ (hC ω).1)).1
  have hBb_sq : Integrable (fun ω ↦ (B (b ω) ω) ^ 2) P :=
    (integrable_sq_eval_comp_of_bounded h𝓗 hB hind hb (fun ω ↦ (hC ω).2)).1
  have hBa_ae : AEStronglyMeasurable (fun ω ↦ B (a ω) ω) P := by
    have heval : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ p.1 p.2) :=
      Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst measurable_snd
    have hWcomp : AEMeasurable (fun ω ↦ W ω (a ω)) P :=
      heval.comp_aemeasurable (hW_meas.prodMk (ha.mono h𝓗 le_rfl).aemeasurable)
    exact (hWcomp.congr ((ae_eq_contPath_eval hB).mono fun ω hω ↦ hω (a ω))).aestronglyMeasurable
  have hBb_ae : AEStronglyMeasurable (fun ω ↦ B (b ω) ω) P := by
    have heval : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ p.1 p.2) :=
      Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst measurable_snd
    have hWcomp : AEMeasurable (fun ω ↦ W ω (b ω)) P :=
      heval.comp_aemeasurable (hW_meas.prodMk (hb.mono h𝓗 le_rfl).aemeasurable)
    exact (hWcomp.congr ((ae_eq_contPath_eval hB).mono fun ω hω ↦ hω (b ω))).aestronglyMeasurable
  have hBa_mem : MemLp (fun ω ↦ B (a ω) ω) 2 P :=
    (memLp_two_iff_integrable_sq hBa_ae).mpr (by simpa using hBa_sq)
  have hBb_mem : MemLp (fun ω ↦ B (b ω) ω) 2 P :=
    (memLp_two_iff_integrable_sq hBb_ae).mpr (by simpa using hBb_sq)
  have hBa_int : Integrable (fun ω ↦ B (a ω) ω) P := hBa_mem.integrable (by norm_num)
  have hBb_int : Integrable (fun ω ↦ B (b ω) ω) P := hBb_mem.integrable (by norm_num)
  -- bounded combined indicator
  have hc_meas : AEMeasurable (fun ω ↦ F.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    (measurable_const.indicator (h𝓗 F hF)).aemeasurable
  have hcProd_meas : AEStronglyMeasurable (fun ω ↦
      F.indicator (fun _ ↦ (1 : ℝ)) ω *
        ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)) P :=
    hc_meas.aestronglyMeasurable.mul hprod_meas.aestronglyMeasurable
  have hcProd_bdd : ∀ ω, |F.indicator (fun _ ↦ (1 : ℝ)) ω *
      ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)| ≤ 1 := by
    intro ω
    have h1 : |F.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
      by_cases hmem : ω ∈ F <;> simp [hmem]
    calc |F.indicator (fun _ ↦ (1 : ℝ)) ω *
          ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)|
        = |F.indicator (fun _ ↦ (1 : ℝ)) ω| *
          |∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul h1 (hprod_bdd ω) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hint_diff : Integrable (fun ω ↦ (B (b ω) ω - B (a ω) ω) *
      (F.indicator (fun _ ↦ (1 : ℝ)) ω *
        ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω))) P :=
    (hBb_int.sub hBa_int).mul_bdd hcProd_meas (Eventually.of_forall hcProd_bdd)
  have hint_comp : Integrable (fun ω ↦ phiLinear k I (W ω, g ω)) P := by
    refine hint_diff.congr ?_
    filter_upwards [ae_eq_contPath_eval hB] with ω hω
    simp only [phiLinear, g, gTimeData]
    rw [hω (b ω), hω (a ω)]
    have hprod_eq : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)) =
        ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (W ω (r i ω)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hω (r i ω)]
    rw [hprod_eq]
    ring
  -- product integrability for `phiLinear`
  have hΦ_int : Integrable (phiLinear k I) ((P.map W).prod (P.map g)) := by
    rw [← hmap]
    have hpair_meas : AEMeasurable (fun ω ↦ (W ω, g ω)) P := hW_meas.prodMk hg_aem
    exact (integrable_map_measure (measurable_phiLinear k hI).aestronglyMeasurable hpair_meas).mpr hint_comp
  -- pointwise conditional integral
  have hzero : ∀ ω, ∫ w : C(ℝ≥0, ℝ), phiLinear k I (w, g ω) ∂(P.map W) = 0 := by
    intro ω
    by_cases hlin : a ω = b ω
    · have hzero' : ∀ w : C(ℝ≥0, ℝ), phiLinear k I (w, g ω) = 0 := by
        intro w
        simp only [phiLinear, g, gTimeData, hlin, sub_self, mul_zero, zero_mul]
      rw [integral_congr_ae (Eventually.of_forall hzero'), integral_zero]
    · have hgoodω := hgood ω
      have hab : a ω ≤ b ω := hgoodω.1
      have hrω : ∀ i, r i ω ≤ a ω := hgoodω.2.resolve_left hlin
      let Fw : C(ℝ≥0, ℝ) → ℝ := fun w ↦
        (w (b ω) - w (a ω)) * ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (w (r i ω))
      have hprodC_meas : Measurable (fun w : C(ℝ≥0, ℝ) ↦
          ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (w (r i ω))) := by
        refine Finset.measurable_fun_prod Finset.univ (fun i _ ↦ ?_)
        exact (measurable_const.indicator (hI i)).comp (ContinuousMap.measurable_eval (r i ω))
      have hprodC_bdd : ∀ w : C(ℝ≥0, ℝ),
          |∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (w (r i ω))| ≤ 1 := by
        intro w
        by_cases h : ∃ i : Fin k, w (r i ω) ∉ I i
        · obtain ⟨i, hi⟩ := h
          have hzero' : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (w (r i ω))) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            simp [Set.indicator_of_notMem hi]
          simp [hzero']
        · push Not at h
          have hone : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (w (r i ω))) = 1 := by
            refine Finset.prod_eq_one (fun i _ ↦ ?_)
            simp [Set.indicator_of_mem (h i)]
          simp [hone]
      have hint_Fw : Integrable Fw (P.map W) := by
        have hdiff : Integrable (fun w : C(ℝ≥0, ℝ) ↦ w (b ω) - w (a ω)) (P.map W) :=
          (integrable_eval_map_contPath hB (b ω)).sub (integrable_eval_map_contPath hB (a ω))
        exact hdiff.mul_bdd hprodC_meas.aestronglyMeasurable (Eventually.of_forall hprodC_bdd)
      have hFw_int : ∫ w : C(ℝ≥0, ℝ), Fw w ∂(P.map W) = 0 := by
        rw [integral_map hW_meas hint_Fw.aestronglyMeasurable]
        have hEq : (fun ω' ↦ Fw (W ω')) =ᵐ[P]
            fun ω' ↦ (B (b ω) ω' - B (a ω) ω') *
              ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω') := by
          filter_upwards [ae_eq_contPath_eval hB] with ω' hω'
          simp only [Fw]
          rw [hω' (b ω), hω' (a ω)]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hω' (r i ω)]
        rw [integral_congr_ae hEq]
        exact integral_sub_mul_indicator_prod_eq_zero hB hab hrω hI
      have hfactor : ∀ w : C(ℝ≥0, ℝ), phiLinear k I (w, g ω) =
          F.indicator (fun _ ↦ (1 : ℝ)) ω * Fw w := by
        intro w
        simp only [phiLinear, g, gTimeData, Fw]
        ring
      rw [integral_congr_ae (Eventually.of_forall hfactor), integral_const_mul, hFw_int, mul_zero]
  have hcomp_zero : ∫ ω, phiLinear k I (W ω, g ω) ∂P = 0 :=
    integral_comp_contPath_eq_zero h𝓗 hB hind hgH (measurable_phiLinear k hI) hΦ_int hzero
  rw [← hcomp_zero]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_contPath_eval hB] with ω hω
  simp only [phiLinear, g, gTimeData]
  rw [hω (b ω), hω (a ω)]
  have hprod_eq : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (W ω (r i ω))) =
      ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hω (r i ω)]
  rw [hprod_eq]
  ring

set_option linter.style.haveILetI false in
/-- The centered squared increment of the clocked Brownian motion has zero conditional integral
against any finite past indicator against which the increment is independent, up to the
localizing bound. -/
private lemma integral_sq_sub_indicator_prod_eq_zero {Ω : Type u} {𝓗 : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (h𝓗 : 𝓗 ≤ m) {P : @Measure Ω m} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hind : Indep (MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance) 𝓗 P)
    {a b : Ω → ℝ≥0} (ha : Measurable[𝓗] a) (hb : Measurable[𝓗] b)
    {k : ℕ} {r : Fin k → Ω → ℝ≥0} (hr : ∀ i, Measurable[𝓗] (r i))
    {I : Fin k → Set ℝ} (hI : ∀ i, MeasurableSet (I i))
    {F : Set Ω} (hF : MeasurableSet[𝓗] F)
    {C : ℝ≥0} (hC : ∀ ω, a ω ≤ C ∧ b ω ≤ C)
    (hgood : ∀ ω, a ω ≤ b ω ∧ (a ω = b ω ∨ ∀ i, r i ω ≤ a ω)) :
    ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω *
      (((B (b ω) ω) ^ 2 - (B (a ω) ω) ^ 2 - ((b ω : ℝ) - (a ω : ℝ))) *
        ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)) ∂P = 0 := by
  letI : MeasurableSpace Ω := m
  let W := contPath B
  have hW_meas : AEMeasurable W P := aemeasurable_contPath hB
  let g : Ω → timeData k := gTimeData a b r F
  have hgH : Measurable[𝓗] g := by
    letI : MeasurableSpace Ω := 𝓗
    refine ha.prodMk (hb.prodMk ((measurable_pi_iff.2 hr).prodMk ?_))
    exact measurable_const.indicator hF
  have hg_meas : Measurable g := hgH.mono h𝓗 le_rfl
  have hg_aem : AEMeasurable g P := hg_meas.aemeasurable
  have hIndepFun : IndepFun W g P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_contPath hB hind) (measurable_iff_comap_le.1 hgH)
  have hmap : P.map (fun ω ↦ (W ω, g ω)) = (P.map W).prod (P.map g) :=
    (indepFun_iff_map_prod_eq_prod_map_map hW_meas hg_aem).mp hIndepFun
  -- measurability and boundedness of the past indicator product
  have hB_r_meas : ∀ i : Fin k, AEMeasurable (fun ω ↦ B (r i ω) ω) P := by
    intro i
    have heval : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ p.1 p.2) :=
      Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst measurable_snd
    have hp : AEMeasurable (fun ω ↦ (W ω, r i ω)) P :=
      hW_meas.prodMk ((hr i).mono h𝓗 le_rfl).aemeasurable
    exact (heval.comp_aemeasurable hp).congr
      ((ae_eq_contPath_eval hB).mono fun ω hω ↦ hω (r i ω))
  have hprod_meas : AEMeasurable
      (fun ω ↦ ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)) P := by
    refine Finset.aemeasurable_fun_prod Finset.univ (fun i _ ↦ ?_)
    exact (measurable_const.indicator (hI i)).comp_aemeasurable (hB_r_meas i)
  have hprod_bdd : ∀ ω, |∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)| ≤ 1 := by
    intro ω
    by_cases h : ∃ i : Fin k, B (r i ω) ω ∉ I i
    · obtain ⟨i, hi⟩ := h
      have hzero : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [Set.indicator_of_notMem hi]
      simp [hzero]
    · push Not at h
      have hone : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)) = 1 := by
        refine Finset.prod_eq_one (fun i _ ↦ ?_)
        simp [Set.indicator_of_mem (h i)]
      simp [hone]
  -- integrability of `B (a ω) ω` and `B (b ω) ω`
  have hBa_sq : Integrable (fun ω ↦ (B (a ω) ω) ^ 2) P :=
    (integrable_sq_eval_comp_of_bounded h𝓗 hB hind ha (fun ω ↦ (hC ω).1)).1
  have hBb_sq : Integrable (fun ω ↦ (B (b ω) ω) ^ 2) P :=
    (integrable_sq_eval_comp_of_bounded h𝓗 hB hind hb (fun ω ↦ (hC ω).2)).1
  have hBa_ae : AEStronglyMeasurable (fun ω ↦ B (a ω) ω) P := by
    have heval : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ p.1 p.2) :=
      Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst measurable_snd
    have hWcomp : AEMeasurable (fun ω ↦ W ω (a ω)) P :=
      heval.comp_aemeasurable (hW_meas.prodMk (ha.mono h𝓗 le_rfl).aemeasurable)
    exact (hWcomp.congr ((ae_eq_contPath_eval hB).mono fun ω hω ↦ hω (a ω))).aestronglyMeasurable
  have hBb_ae : AEStronglyMeasurable (fun ω ↦ B (b ω) ω) P := by
    have heval : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ p.1 p.2) :=
      Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst measurable_snd
    have hWcomp : AEMeasurable (fun ω ↦ W ω (b ω)) P :=
      heval.comp_aemeasurable (hW_meas.prodMk (hb.mono h𝓗 le_rfl).aemeasurable)
    exact (hWcomp.congr ((ae_eq_contPath_eval hB).mono fun ω hω ↦ hω (b ω))).aestronglyMeasurable
  have hBa_int : Integrable (fun ω ↦ B (a ω) ω) P :=
    ((memLp_two_iff_integrable_sq hBa_ae).mpr (by simpa using hBa_sq)).integrable (by norm_num)
  have hBb_int : Integrable (fun ω ↦ B (b ω) ω) P :=
    ((memLp_two_iff_integrable_sq hBb_ae).mpr (by simpa using hBb_sq)).integrable (by norm_num)
  have haR_int : Integrable (fun ω ↦ (a ω : ℝ)) P :=
    (integrable_const (C : ℝ)).mono' (measurable_coe_nnreal_real.comp (ha.mono h𝓗 le_rfl)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast (hC ω).1)
  have hbR_int : Integrable (fun ω ↦ (b ω : ℝ)) P :=
    (integrable_const (C : ℝ)).mono' (measurable_coe_nnreal_real.comp (hb.mono h𝓗 le_rfl)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast (hC ω).2)
  -- bounded combined indicator
  have hc_meas : AEMeasurable (fun ω ↦ F.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    (measurable_const.indicator (h𝓗 F hF)).aemeasurable
  have hcProd_meas : AEStronglyMeasurable (fun ω ↦
      F.indicator (fun _ ↦ (1 : ℝ)) ω *
        ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)) P :=
    hc_meas.aestronglyMeasurable.mul hprod_meas.aestronglyMeasurable
  have hcProd_bdd : ∀ ω, |F.indicator (fun _ ↦ (1 : ℝ)) ω *
      ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)| ≤ 1 := by
    intro ω
    have h1 : |F.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
      by_cases hmem : ω ∈ F <;> simp [hmem]
    calc |F.indicator (fun _ ↦ (1 : ℝ)) ω *
          ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)|
        = |F.indicator (fun _ ↦ (1 : ℝ)) ω| *
          |∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul h1 (hprod_bdd ω) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hint_val : Integrable (fun ω ↦
      (B (b ω) ω) ^ 2 - (B (a ω) ω) ^ 2 - ((b ω : ℝ) - (a ω : ℝ))) P :=
    (hBb_sq.sub hBa_sq).sub (hbR_int.sub haR_int)
  have hint_diff : Integrable (fun ω ↦
      ((B (b ω) ω) ^ 2 - (B (a ω) ω) ^ 2 - ((b ω : ℝ) - (a ω : ℝ))) *
        (F.indicator (fun _ ↦ (1 : ℝ)) ω *
          ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω))) P :=
    hint_val.mul_bdd hcProd_meas (Eventually.of_forall hcProd_bdd)
  have hint_comp : Integrable (fun ω ↦ phiQuad k I (W ω, g ω)) P := by
    refine hint_diff.congr ?_
    filter_upwards [ae_eq_contPath_eval hB] with ω hω
    simp only [phiQuad, g, gTimeData]
    rw [hω (b ω), hω (a ω)]
    have hprod_eq : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω)) =
        ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (W ω (r i ω)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hω (r i ω)]
    rw [hprod_eq]
    ring
  -- product integrability for `phiQuad`
  have hΦ_int : Integrable (phiQuad k I) ((P.map W).prod (P.map g)) := by
    rw [← hmap]
    have hpair_meas : AEMeasurable (fun ω ↦ (W ω, g ω)) P := hW_meas.prodMk hg_aem
    exact (integrable_map_measure (measurable_phiQuad k hI).aestronglyMeasurable hpair_meas).mpr hint_comp
  -- pointwise conditional integral
  have hzero : ∀ ω, ∫ w : C(ℝ≥0, ℝ), phiQuad k I (w, g ω) ∂(P.map W) = 0 := by
    intro ω
    by_cases hlin : a ω = b ω
    · have hzero' : ∀ w : C(ℝ≥0, ℝ), phiQuad k I (w, g ω) = 0 := by
        intro w
        simp only [phiQuad, g, gTimeData, hlin, sub_self, mul_zero, zero_mul]
      rw [integral_congr_ae (Eventually.of_forall hzero'), integral_zero]
    · have hgoodω := hgood ω
      have hab : a ω ≤ b ω := hgoodω.1
      have hrω : ∀ i, r i ω ≤ a ω := hgoodω.2.resolve_left hlin
      let Fw : C(ℝ≥0, ℝ) → ℝ := fun w ↦
        ((w (b ω)) ^ 2 - (w (a ω)) ^ 2 - ((b ω : ℝ) - (a ω : ℝ))) *
          ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (w (r i ω))
      have hprodC_meas : Measurable (fun w : C(ℝ≥0, ℝ) ↦
          ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (w (r i ω))) := by
        refine Finset.measurable_fun_prod Finset.univ (fun i _ ↦ ?_)
        exact (measurable_const.indicator (hI i)).comp (ContinuousMap.measurable_eval (r i ω))
      have hprodC_bdd : ∀ w : C(ℝ≥0, ℝ),
          |∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (w (r i ω))| ≤ 1 := by
        intro w
        by_cases h : ∃ i : Fin k, w (r i ω) ∉ I i
        · obtain ⟨i, hi⟩ := h
          have hzero' : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (w (r i ω))) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            simp [Set.indicator_of_notMem hi]
          simp [hzero']
        · push Not at h
          have hone : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (w (r i ω))) = 1 := by
            refine Finset.prod_eq_one (fun i _ ↦ ?_)
            simp [Set.indicator_of_mem (h i)]
          simp [hone]
      have hint_Fw : Integrable Fw (P.map W) := by
        have hval : Integrable (fun w : C(ℝ≥0, ℝ) ↦
            (w (b ω)) ^ 2 - (w (a ω)) ^ 2 - ((b ω : ℝ) - (a ω : ℝ))) (P.map W) :=
          ((integrable_sq_eval_map_contPath hB (b ω)).sub
            (integrable_sq_eval_map_contPath hB (a ω))).sub
            (integrable_const ((b ω : ℝ) - (a ω : ℝ)))
        exact hval.mul_bdd hprodC_meas.aestronglyMeasurable (Eventually.of_forall hprodC_bdd)
      have hFw_int : ∫ w : C(ℝ≥0, ℝ), Fw w ∂(P.map W) = 0 := by
        rw [integral_map hW_meas hint_Fw.aestronglyMeasurable]
        have hEq : (fun ω' ↦ Fw (W ω')) =ᵐ[P]
            fun ω' ↦ ((B (b ω) ω') ^ 2 - (B (a ω) ω') ^ 2 - ((b ω : ℝ) - (a ω : ℝ))) *
              ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω') := by
          filter_upwards [ae_eq_contPath_eval hB] with ω' hω'
          simp only [Fw]
          rw [hω' (b ω), hω' (a ω)]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hω' (r i ω)]
        rw [integral_congr_ae hEq]
        exact integral_sq_sub_mul_indicator_prod_eq_zero hB hab hrω hI
      have hfactor : ∀ w : C(ℝ≥0, ℝ), phiQuad k I (w, g ω) =
          F.indicator (fun _ ↦ (1 : ℝ)) ω * Fw w := by
        intro w
        simp only [phiQuad, g, gTimeData, Fw]
        ring
      rw [integral_congr_ae (Eventually.of_forall hfactor), integral_const_mul, hFw_int, mul_zero]
  have hcomp_zero : ∫ ω, phiQuad k I (W ω, g ω) ∂P = 0 :=
    integral_comp_contPath_eq_zero h𝓗 hB hind hgH (measurable_phiQuad k hI) hΦ_int hzero
  rw [← hcomp_zero]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_contPath_eval hB] with ω hω
  simp only [phiQuad, g, gTimeData]
  rw [hω (b ω), hω (a ω)]
  have hprod_eq : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (W ω (r i ω))) =
      ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (r i ω) ω) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hω (r i ω)]
  rw [hprod_eq]
  ring

/-- For a continuous, nondecreasing process starting at `0`, the stopped value at the level debut
of `c > 0` is at most `c`. -/
private lemma stopped_le_of_debut_level {Ω : Type u} {S : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t ↦ S t ω) (hcont : ∀ ω, Continuous fun t ↦ S t ω)
    (h0 : ∀ ω, S 0 ω = 0) {c : ℝ} (hc : 0 < c) (ω : Ω) (T : ℝ≥0) :
    S ((min (T : WithTop ℝ≥0) (debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω)).untopA) ω ≤ c := by
  let τ : WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω
  let m : ℝ≥0 := (min (T : WithTop ℝ≥0) τ).untopA
  have hnotmem : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ → S s ω < c := by
    intro s hs
    by_contra h
    push Not at h
    have hle := (debut_level_le_iff (hmono ω) (hcont ω).isRightContinuous c s).2 h
    exact absurd hle (not_le.2 hs)
  by_cases hτT : τ ≤ (T : WithTop ℝ≥0)
  · have hm_eq : m = τ.untopA := by simp only [m, min_eq_right hτT]
    by_cases htop : τ = ⊤
    · exfalso
      exact (WithTop.not_top_le_coe (T : ℝ≥0)) (by simpa [htop] using hτT)
    · obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp htop
      have h_untop : (↑t₀ : WithTop ℝ≥0).untopA = t₀ :=
        le_antisymm ((WithTop.untopA_le_iff (WithTop.coe_ne_top)).2 le_rfl)
          ((WithTop.le_untopA_iff (WithTop.coe_ne_top)).2 le_rfl)
      have hm_eq' : m = t₀ := by
        rw [hm_eq, ← ht₀]
        exact h_untop
      change S m ω ≤ c
      rw [hm_eq']
      have hpos : (0 : ℝ≥0) < t₀ := by
        by_contra h
        have hz : t₀ = 0 := le_antisymm (not_lt.1 h) zero_le
        have hle : (t₀ : WithTop ℝ≥0) ≤ (0 : WithTop ℝ≥0) := by simp [hz]
        have hle' : τ ≤ (0 : WithTop ℝ≥0) := ht₀ ▸ hle
        have h1 := (debut_level_le_iff (hmono ω) (hcont ω).isRightContinuous c 0).1 hle'
        rw [h0] at h1
        linarith
      have hne : (𝓝[<] t₀).NeBot :=
        nhdsLT_neBot_of_exists_lt (by obtain ⟨b, _, hb⟩ := exists_between hpos; exact ⟨b, hb⟩)
      have htend : Tendsto (fun s : ℝ≥0 ↦ S s ω) (𝓝[<] t₀) (𝓝 (S t₀ ω)) :=
        (hcont ω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ s in 𝓝[<] t₀, S s ω ≤ c := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hnotmem s (by rw [← ht₀]; exact WithTop.coe_lt_coe.2 hs)).le
      exact le_of_tendsto htend hev
  · have hτT' : (T : WithTop ℝ≥0) < τ := lt_of_not_ge hτT
    have h_untop : ((T : WithTop ℝ≥0)).untopA = T :=
      le_antisymm ((WithTop.untopA_le_iff (WithTop.coe_ne_top)).2 le_rfl)
        ((WithTop.le_untopA_iff (WithTop.coe_ne_top)).2 le_rfl)
    have hm_eq : m = T := by
      simp only [m, min_eq_left hτT'.le]
      exact h_untop
    change S m ω ≤ c
    rw [hm_eq]
    exact (hnotmem T hτT').le

/-- A continuous, nondecreasing process starting at `0` stays nonnegative. -/
private lemma nonneg_of_monotone_zero {Ω : Type u} {S : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t ↦ S t ω) (h0 : ∀ ω, S 0 ω = 0) (t : ℝ≥0) (ω : Ω) :
    0 ≤ S t ω := by
  simpa [h0 ω] using hmono ω (show (0 : ℝ≥0) ≤ t from zero_le)

set_option linter.style.haveILetI false in
/-- A π-λ argument on the σ-field generated by finitely many evaluations of a process: if the
integral of `Y` vanishes on every finite intersection of past evaluations and an event of `𝓗`,
then it vanishes on every event of `𝓗 ⊔ ⨆_{u ≤ s} σ(N u)`. -/
private lemma integral_inter_comap_iSup_eq_zero {Ω : Type u} {𝓗 : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (h𝓗 : 𝓗 ≤ m) {P : @Measure Ω m} {N : ℝ≥0 → Ω → ℝ}
    (hN_meas : ∀ u, Measurable (N u))
    {s : ℝ≥0} {Y : Ω → ℝ} (hY : Integrable Y P)
    (hzero : ∀ (k : ℕ) (u : Fin k → ℝ≥0), (∀ i, u i ≤ s) → ∀ (I : Fin k → Set ℝ),
      (∀ i, MeasurableSet (I i)) → ∀ F : Set Ω, MeasurableSet[𝓗] F →
        ∫ ω in F ∩ (⋂ i, (N (u i)) ⁻¹' I i), Y ω ∂P = 0)
    {F : Set Ω} (hF : MeasurableSet[𝓗] F) :
    ∀ G : Set Ω, MeasurableSet[⨆ (u : ℝ≥0) (_ : u ≤ s), MeasurableSpace.comap (N u) inferInstance] G →
      ∫ ω in F ∩ G, Y ω ∂P = 0 := by
  letI : MeasurableSpace Ω := m
  let 𝓑 : MeasurableSpace Ω := ⨆ (u : ℝ≥0) (_ : u ≤ s), MeasurableSpace.comap (N u) inferInstance
  letI : MeasurableSpace Ω := m
  let p : Set (Set Ω) := {G | ∃ (k : ℕ) (u : Fin k → ℝ≥0) (I : Fin k → Set ℝ),
    (∀ i, u i ≤ s) ∧ (∀ i, MeasurableSet (I i)) ∧ G = ⋂ i, (N (u i)) ⁻¹' I i}
  have h𝓑_le : 𝓑 ≤ m := by
    refine iSup₂_le fun u _ ↦ ?_
    exact (hN_meas u).comap_le
  have hgen : 𝓑 = MeasurableSpace.generateFrom p := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun u hu ↦ ?_
      intro A hA
      obtain ⟨I, hI, rfl⟩ := hA
      refine MeasurableSpace.measurableSet_generateFrom ⟨1, fun _ ↦ u, fun _ ↦ I, ?_, ?_, ?_⟩
      · intro i; exact hu
      · intro i; exact hI
      · ext ω; simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro G ⟨k, u, I, hu, hI, rfl⟩
      refine MeasurableSet.iInter fun i ↦ ?_
      have hle : MeasurableSpace.comap (N (u i)) inferInstance ≤ 𝓑 :=
        le_iSup_of_le (u i) (le_iSup_of_le (hu i) le_rfl)
      exact hle _ ((comap_measurable (N (u i))) (hI i))
  have hpi : IsPiSystem p := by
    rintro _ ⟨k₁, u₁, I₁, hu₁, hI₁, rfl⟩ _ ⟨k₂, u₂, I₂, hu₂, hI₂, rfl⟩ _
    refine ⟨k₁ + k₂, Fin.append u₁ u₂, Fin.append I₁ I₂, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simpa [Fin.append_left] using hu₁ j
      · simpa [Fin.append_right] using hu₂ j
    · intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simpa [Fin.append_left] using hI₁ j
      · simpa [Fin.append_right] using hI₂ j
    · ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩ i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simpa [Fin.append_left] using h1 j
        · simpa [Fin.append_right] using h2 j
      · intro h
        constructor
        · intro j
          simpa [Fin.append_left] using h (Fin.castAdd k₂ j)
        · intro j
          simpa [Fin.append_right] using h (Fin.natAdd k₁ j)
  have hF_meas : MeasurableSet[m] F := h𝓗 F hF
  have hFuniv : ∫ ω in F, Y ω ∂P = 0 := by
    have h0 := hzero 0 (fun i : Fin 0 ↦ 0) (fun i ↦ i.elim0) (fun i : Fin 0 ↦ ∅)
      (fun i ↦ i.elim0) F hF
    simpa using h0
  intro G hG
  induction G, hG using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic G hG =>
      obtain ⟨k, u, I, hu, hI, rfl⟩ := hG
      exact hzero k u hu I hI F hF
  | compl G hG ih =>
      have hG_meas : MeasurableSet[m] G := h𝓑_le G hG
      have hFG_meas : MeasurableSet[m] (F ∩ G) := hF_meas.inter hG_meas
      have hEq : F ∩ Gᶜ = F \ (F ∩ G) := by ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
      rw [hEq, setIntegral_sdiff hFG_meas hY.integrableOn Set.inter_subset_left, hFuniv, ih]
      simp
  | iUnion G hd hG ih =>
      have hset : F ∩ (⋃ i, G i) = ⋃ i, (F ∩ G i) := Set.inter_iUnion F G
      rw [hset]
      have hmeas : ∀ i, MeasurableSet[m] (F ∩ G i) := fun i ↦ hF_meas.inter (h𝓑_le _ (hG i))
      have hdisj : Pairwise fun i j ↦ Disjoint (F ∩ G i) (F ∩ G j) := by
        intro i j hij
        exact (hd hij).mono Set.inter_subset_right Set.inter_subset_right
      rw [integral_iUnion hmeas hdisj hY.integrableOn]
      simp [ih]

/-- The past of a random measure is increasing in time. -/
private lemma timePast_mono {Ω S : Type*} [MeasurableSpace S]
    (ζ : Ω → Measure (ℝ≥0 × S)) {s t : ℝ≥0} (hst : s ≤ t) :
    timePast ζ s ≤ timePast ζ t := by
  have hres : Measurable (fun ρ : Measure (ℝ≥0 × S) ↦ ρ.restrict (Set.Iic s ×ˢ Set.univ)) :=
    Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)
  have hcomp : (fun ω ↦ (ζ ω).restrict (Set.Iic s ×ˢ Set.univ)) =
      (fun ρ : Measure (ℝ≥0 × S) ↦ ρ.restrict (Set.Iic s ×ˢ Set.univ)) ∘
        (fun ω ↦ (ζ ω).restrict (Set.Iic t ×ˢ Set.univ)) := by
    funext ω
    simp only [Function.comp_apply]
    have hsub : Set.Iic s ×ˢ (Set.univ : Set S) ⊆ Set.Iic t ×ˢ Set.univ :=
      Set.prod_mono (Set.Iic_subset_Iic.mpr hst) le_rfl
    exact (Measure.restrict_restrict_of_subset hsub).symm
  change MeasurableSpace.comap (fun ω ↦ (ζ ω).restrict (Set.Iic s ×ˢ Set.univ)) inferInstance ≤
    MeasurableSpace.comap (fun ω ↦ (ζ ω).restrict (Set.Iic t ×ˢ Set.univ)) inferInstance
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hres.comap_le

/-- The raw joint-past filtration is increasing in time. -/
private lemma jointPast_mono {Ω S : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    [MeasurableSpace S] (ζ : Ω → Measure (ℝ≥0 × S)) (N : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    jointPast 𝓕 ζ N s ≤ jointPast 𝓕 ζ N t := by
  refine sup_le ?_ ?_
  · have h1 : 𝓕 s ⊔ timePast ζ s ≤ 𝓕 t ⊔ timePast ζ t :=
      sup_le ((𝓕.mono hst).trans le_sup_left) ((timePast_mono ζ hst).trans le_sup_right)
    exact h1.trans le_sup_left
  · refine iSup₂_le fun u hu ↦ ?_
    have hle : MeasurableSpace.comap (N u) inferInstance ≤
        ⨆ (v : ℝ≥0) (_ : v ≤ t), MeasurableSpace.comap (N v) inferInstance :=
      le_iSup₂_of_le (f := fun v (_ : v ≤ t) ↦ MeasurableSpace.comap (N v) inferInstance)
        u (le_trans hu hst) le_rfl
    exact le_trans hle le_sup_right

/-- The raw joint-past σ-fields form a filtration. -/
private noncomputable def jointPastFiltration {Ω S : Type*} {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) [MeasurableSpace S] (ζ : Ω → Measure (ℝ≥0 × S)) (N : ℝ≥0 → Ω → ℝ)
    (hζ : Measurable ζ) (hN : ∀ u, Measurable (N u)) : Filtration ℝ≥0 m where
  seq t := jointPast 𝓕 ζ N t
  mono' _ _ hst := jointPast_mono ζ N hst
  le' t := by
    refine sup_le (sup_le (𝓕.le t) ?_) ?_
    · have hres : Measurable (fun ρ : Measure (ℝ≥0 × S) ↦
          ρ.restrict (Set.Iic t ×ˢ Set.univ)) :=
        Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)
      exact (hres.comp hζ).comap_le
    · exact iSup₂_le fun u _ ↦ (hN u).comap_le

set_option linter.style.haveILetI false in
/-- The clocked process is measurable when the clock and the Brownian path have measurable
versions. -/
private lemma measurable_clockedProcess {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    (hP : P.IsComplete) {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {V V' : ℝ≥0 → Ω → ℝ} (hVV : ∀ᵐ ω ∂P, ∀ t, V t ω = V' t ω)
    (hV' : ∀ t, StronglyMeasurable[m] (V' t))
    (hV'nonneg : ∀ ω t, 0 ≤ V' t ω) :
    ∀ t, Measurable[m] (clockedProcess B V t) := by
  haveI : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let W := contPath B
  have hW_meas : AEMeasurable W P := aemeasurable_contPath hB
  have hnn : ∀ (ω : Ω) (t : ℝ≥0), (V' t ω).toNNReal = ⟨V' t ω, hV'nonneg ω t⟩ := by
    intro ω t
    exact Real.toNNReal_of_nonneg (hV'nonneg ω t)
  have h_eq : ∀ t, clockedProcess B V t =ᵐ[P] fun ω ↦ W ω ⟨V' t ω, hV'nonneg ω t⟩ := by
    intro t
    filter_upwards [hVV, ae_eq_contPath_eval hB] with ω hω hWω
    simp only [clockedProcess]
    rw [hω t, hnn ω t]
    exact (hWω ⟨V' t ω, hV'nonneg ω t⟩).symm
  have h_ae : ∀ t, AEMeasurable (clockedProcess B V t) P := by
    intro t
    have heval : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ p.1 p.2) :=
      Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst measurable_snd
    have hgV : Measurable[m] (fun ω ↦ (⟨V' t ω, hV'nonneg ω t⟩ : ℝ≥0)) :=
      (hV' t).measurable.subtype_mk
    have hpair : AEMeasurable (fun ω ↦ (W ω, (⟨V' t ω, hV'nonneg ω t⟩ : ℝ≥0))) P :=
      hW_meas.prodMk hgV.aemeasurable
    exact (heval.comp_aemeasurable hpair).congr (h_eq t).symm
  intro t
  exact aemeasurable_iff_measurable.mp (h_ae t)

set_option linter.style.haveILetI false in
/-- A conditional expectation given a raw joint-past σ-field vanishes if its integral vanishes
against all finite intersections of past evaluations and events of the initial σ-field. -/
private lemma condExp_eq_zero_of_jointPast {Ω : Type u} {𝓗₀ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (h𝓗₀ : 𝓗₀ ≤ m) {P : @Measure Ω m} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℝ} (hN : ∀ u, Measurable (N u)) {s : ℝ≥0} {Y : Ω → ℝ}
    (hY : Integrable Y P)
    (hzero : ∀ F : Set Ω, MeasurableSet[𝓗₀] F →
      ∀ G : Set Ω, MeasurableSet[⨆ (u : ℝ≥0) (_ : u ≤ s), MeasurableSpace.comap (N u) inferInstance] G →
        ∫ ω in F ∩ G, Y ω ∂P = 0)
    {𝓙s : MeasurableSpace Ω}
    (hsub : 𝓙s ≤ 𝓗₀ ⊔ ⨆ (u : ℝ≥0) (_ : u ≤ s), MeasurableSpace.comap (N u) inferInstance) :
    P[Y | 𝓙s] =ᵐ[P] 0 := by
  letI : MeasurableSpace Ω := m
  let 𝓑 : MeasurableSpace Ω := ⨆ (u : ℝ≥0) (_ : u ≤ s), MeasurableSpace.comap (N u) inferInstance
  letI : MeasurableSpace Ω := m
  have h𝓑_le : 𝓑 ≤ m := iSup₂_le fun u _ ↦ (hN u).comap_le
  have h𝓗𝓑_le : 𝓗₀ ⊔ 𝓑 ≤ m := sup_le h𝓗₀ h𝓑_le
  have hint_zero : ∀ A : Set Ω, MeasurableSet[𝓗₀ ⊔ 𝓑] A → ∫ ω in A, Y ω ∂P = 0 := by
    intro A hA
    have h1 := Kallenberg.Internal.Conditioning.setIntegral_eq_of_forall_inter h𝓗₀ h𝓑_le hY (integrable_zero Ω ℝ P)
      (fun F G hF hG ↦ by simp [hzero F hF G hG]) hA
    simpa using h1
  have h0 : (0 : Ω → ℝ) =ᵐ[P] P[Y | 𝓗₀ ⊔ 𝓑] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq h𝓗𝓑_le hY
      (fun _ _ _ ↦ integrable_zero Ω ℝ (P.restrict _))
      (fun A hAmeas _ ↦ ?_) aestronglyMeasurable_zero
    simp [hint_zero A hAmeas]
  have hcomp : P[P[Y | 𝓗₀ ⊔ 𝓑] | 𝓙s] =ᵐ[P] P[(0 : Ω → ℝ) | 𝓙s] := condExp_congr_ae h0.symm
  have hzero_cond : P[(0 : Ω → ℝ) | 𝓙s] =ᵐ[P] (0 : Ω → ℝ) := by
    simp
  have hle2 : 𝓗₀ ⊔ 𝓑 ≤ m := h𝓗𝓑_le
  have h := (condExp_condExp_of_le (μ := P) hsub hle2 (f := Y)).symm
  exact h.trans (hcomp.trans hzero_cond)

/-- Stopping a continuous path at an optional time preserves continuity. -/
private lemma continuous_stoppedProcess_path {f : ℝ≥0 → ℝ} (hf : Continuous f) (τ : WithTop ℝ≥0) :
    Continuous fun t : ℝ≥0 ↦ f ((min (t : WithTop ℝ≥0) τ).untopA) := by
  cases τ with
  | top =>
      have hcont : Continuous fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) ⊤).untopA := by
        have h : (fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) ⊤).untopA) = id := by
          funext t
          rw [min_eq_left le_top]
          exact Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal t
        rw [h]
        exact continuous_id
      exact hf.comp hcont
  | coe a =>
      have hcont : Continuous fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) (a : WithTop ℝ≥0)).untopA := by
        have h : (fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) (a : WithTop ℝ≥0)).untopA) = fun t ↦ min t a := by
          funext t
          have hmin : (min (t : WithTop ℝ≥0) (a : WithTop ℝ≥0)) = ((min t a : ℝ≥0) : WithTop ℝ≥0) := by
            rcases le_total t a with hta | hta
            · rw [min_eq_left (WithTop.coe_le_coe.2 hta), min_eq_left hta]
            · rw [min_eq_right (WithTop.coe_le_coe.2 hta), min_eq_right hta]
          rw [hmin, Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal]
        rw [h]
        exact continuous_id.min continuous_const
      exact hf.comp hcont

set_option linter.style.haveILetI false in
/-- Integrability of a Brownian motion at a bounded independent random time. -/
private lemma integrable_eval_comp_of_bounded {Ω : Type u} {𝓗 : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (h𝓗 : 𝓗 ≤ m) {P : @Measure Ω m} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hind : Indep (MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance) 𝓗 P)
    {g : Ω → ℝ≥0} (hg : Measurable[𝓗] g) {C : ℝ≥0} (hgC : ∀ ω, g ω ≤ C) :
    Integrable (fun ω ↦ B (g ω) ω) P := by
  letI : MeasurableSpace Ω := m
  have hsq := (integrable_sq_eval_comp_of_bounded h𝓗 hB hind hg hgC).1
  have hW_meas : AEMeasurable (contPath B) P := aemeasurable_contPath hB
  have heval : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ p.1 p.2) :=
    Kallenberg.Internal.FunctionalConvergence.measurable_eval_path measurable_fst measurable_snd
  have hpair : AEMeasurable (fun ω ↦ (contPath B ω, g ω)) P :=
    hW_meas.prodMk (hg.mono h𝓗 le_rfl).aemeasurable
  have hW_ae : AEMeasurable (fun ω ↦ contPath B ω (g ω)) P :=
    heval.comp_aemeasurable hpair
  have hae : AEStronglyMeasurable (fun ω ↦ B (g ω) ω) P :=
    (hW_ae.congr ((ae_eq_contPath_eval hB).mono fun ω hω ↦ hω (g ω))).aestronglyMeasurable
  have hmem : MemLp (fun ω ↦ B (g ω) ω) 2 P :=
    (memLp_two_iff_integrable_sq hae).mpr (by simpa using hsq)
  exact hmem.integrable (by norm_num)

set_option linter.style.haveILetI false in
/-- A process with integrable values and zero conditional expectation of its increments is a
martingale. -/
private lemma martingale_of_condExp_sub_eq_zero {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓙 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM_strong : StronglyAdapted 𝓙 M)
    (hM_int : ∀ t, Integrable (M t) P)
    (hzero : ∀ s t : ℝ≥0, s ≤ t → P[fun ω ↦ M t ω - M s ω | 𝓙 s] =ᵐ[P] 0) :
    Martingale M 𝓙 P := by
  refine ⟨hM_strong, fun s t hst ↦ ?_⟩
  letI : MeasurableSpace Ω := m
  have hY_int : Integrable (fun ω ↦ M t ω - M s ω) P := (hM_int t).sub (hM_int s)
  have hset : ∀ A : Set Ω, MeasurableSet[𝓙 s] A →
      ∫ ω in A, M t ω ∂P = ∫ ω in A, M s ω ∂P := by
    intro A hA
    have hz : ∫ ω in A, (M t ω - M s ω) ∂P = 0 := by
      rw [← setIntegral_condExp (𝓙.le s) hY_int hA]
      have hzero_A : ∀ᵐ x ∂P, x ∈ A →
          P[fun ω ↦ M t ω - M s ω | 𝓙 s] x = (0 : Ω → ℝ) x :=
        (hzero s t hst).mono fun x hx _ ↦ hx
      rw [setIntegral_congr_ae (𝓙.le s A hA) hzero_A]
      simp
    have hz' : ∫ ω, (M t ω - M s ω) ∂(P.restrict A) = 0 := hz
    rw [integral_sub (hM_int t).integrableOn (hM_int s).integrableOn] at hz'
    linarith
  exact (ae_eq_condExp_of_forall_setIntegral_eq (𝓙.le s) (hM_int t)
    (fun _ _ _ ↦ (hM_int s).integrableOn)
    (fun A hA _ ↦ (hset A hA).symm)
    ((hM_strong s).aestronglyMeasurable)).symm

set_option linter.style.haveILetI false in
/-- A martingale for a bigger filtration is a martingale for a smaller one, if it is adapted to the
smaller one. -/
private lemma martingale_mono {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 𝓖 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (hle : ∀ t, 𝓖 t ≤ 𝓕 t) (hG : StronglyAdapted 𝓖 M) :
    Martingale M 𝓖 P := by
  letI : MeasurableSpace Ω := m
  refine ⟨hG, fun s t hst ↦ ?_⟩
  have h1 : P[M t | 𝓕 s] =ᵐ[P] M s := hM.condExp_ae_eq hst
  have h2 : P[M t | 𝓖 s] =ᵐ[P] P[P[M t | 𝓕 s] | 𝓖 s] :=
    (condExp_condExp_of_le (μ := P) (hle s) (𝓕.le s) (f := M t)).symm
  have h3 : P[P[M t | 𝓕 s] | 𝓖 s] =ᵐ[P] P[M s | 𝓖 s] := condExp_congr_ae h1
  have h4 : P[M s | 𝓖 s] =ᵐ[P] M s :=
    Filter.EventuallyEq.of_eq <| condExp_of_stronglyMeasurable (μ := P) ((hle s).trans (𝓕.le s)) (hG s) (hM.integrable s)
  exact h2.trans (h3.trans h4)

set_option linter.style.haveILetI false in
/-- A continuous local martingale for a filtration remains a local martingale for its
right-continuous continuation. -/
private lemma isLocalMartingale_rightCont {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) :
    IsLocalMartingale 𝓕.rightCont P M := by
  letI : MeasurableSpace Ω := m
  obtain ⟨τ, hτ, hmart⟩ := hM.exists_localizing
  have hτ' : IsLocalizingSequence 𝓕.rightCont τ P :=
    { isStoppingTime := fun n t ↦ (𝓕.le_rightCont t) _ (hτ.isStoppingTime n t)
      tendsto_top := hτ.tendsto_top
      mono := hτ.mono }
  refine ⟨fun t ↦ (hM.stronglyAdapted t).mono (𝓕.le_rightCont t), τ, hτ', fun n ↦ ?_⟩
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess M (τ n) t ω - M 0 ω := by
    filter_upwards [hcont] with ω hω
    have hstop : Continuous fun t ↦ stoppedProcess M (τ n) t ω :=
      continuous_stoppedProcess_path hω (τ n ω)
    exact (hstop.sub continuous_const).isRightContinuous
  exact BrownianClock.martingale_rightCont (hmart n) hrc

/-- The indicator of a finite intersection of preimages is the product of the indicators of the
preimages. -/
private lemma indicator_iInter_preimage {Ω β : Type*} {k : ℕ}
    {N : Fin k → Ω → β} {I : Fin k → Set β} (ω : Ω) :
    ((⋂ i, N i ⁻¹' I i).indicator (fun _ ↦ (1 : ℝ)) ω) =
      ∏ i, (I i).indicator (fun _ ↦ (1 : ℝ)) (N i ω) := by
  by_cases h : ω ∈ ⋂ i, N i ⁻¹' I i
  · have hall : ∀ i, N i ω ∈ I i := fun i ↦ by simpa using Set.mem_iInter.1 h i
    rw [Set.indicator_of_mem h]
    exact (Finset.prod_eq_one fun i _ ↦ by simp [hall i]).symm
  · have hnotall : ¬ ∀ i, N i ω ∈ I i := by simpa [Set.mem_iInter] using h
    push Not at hnotall
    obtain ⟨i, hi⟩ := hnotall
    rw [Set.indicator_of_notMem h, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]

/-- The indicator of an intersection factors as the product of the indicators. -/
private lemma indicator_inter_eq_mul {Ω : Type*} (F G : Set Ω) (ω : Ω) :
    (F ∩ G).indicator (fun _ ↦ (1 : ℝ)) ω =
      F.indicator (fun _ ↦ (1 : ℝ)) ω * G.indicator (fun _ ↦ (1 : ℝ)) ω :=
  congrFun (Kallenberg.Internal.Conditioning.indicator_inter_one F G) ω

end BrownianClock

set_option linter.style.haveILetI false in
/-- [kallenberg2021], Lemma 16.21 (ii): the process `B ∘ [M]` is a continuous local `𝓖`-martingale,
with the same quadratic variation as `M`. -/
theorem IsCoxBrownianConstruction_isContinuousLocalMartingale_clockedProcess {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 𝓖 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {M V B : ℝ≥0 → Ω → ℝ} {ξ η ζ : Ω → Measure (ℝ≥0 × S)}
    (h𝓕 : 𝓕.IsCompleteFor P)
    (h : IsCoxBrownianConstruction 𝓕 𝓖 P M V ξ η ζ B) :
    IsContinuousLocalMartingale 𝓖 P (clockedProcess B V) ∧ IsCovariation 𝓖 P (clockedProcess B V) (clockedProcess B V) V := by
  haveI hP : IsProbabilityMeasure P := h.isBrownianReal.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  letI : MeasurableSpace Ω := m
  let N : ℝ≥0 → Ω → ℝ := clockedProcess B V
  have hF_le_G : ∀ t, 𝓕 t ≤ 𝓖 t := fun t ↦ by
    have h1 : 𝓕 t ≤ jointPast 𝓕 ζ N t := le_sup_left.trans le_sup_left
    exact h1.trans (h.jointPast_le t)
  have hG_comp : 𝓖.IsCompleteFor P :=
    ⟨h𝓕.isComplete, fun t A hA ↦ hF_le_G t A (h𝓕.measurableSet_of_null t A hA)⟩
  have hζ_meas : Measurable ζ := h.isCoxProcess.measurable
  -- clean the clock
  have hV_ad : StronglyAdapted 𝓕 V := Kallenberg.stronglyAdapted_of_isCovariation
    h.isContinuousLocalMartingale.stronglyAdapted h.isContinuousLocalMartingale.stronglyAdapted h.isCovariation
  have hFrc_comp : 𝓕.rightCont.IsCompleteFor P :=
    ⟨h𝓕.isComplete, fun t A hA ↦ 𝓕.le_rightCont t A (h𝓕.measurableSet_of_null t A hA)⟩
  have hM_rc : IsContinuousLocalMartingale 𝓕.rightCont P M :=
    ⟨BrownianClock.isLocalMartingale_rightCont h.isContinuousLocalMartingale.toIsLocalMartingale
        h.isContinuousLocalMartingale.continuous,
      h.isContinuousLocalMartingale.continuous⟩
  have hV_cov_rc : IsCovariation 𝓕.rightCont P M M V :=
    { continuous := h.isCovariation.continuous
      zero := h.isCovariation.zero
      hasLocallyFiniteVariation := h.isCovariation.hasLocallyFiniteVariation
      isLocalMartingale := BrownianClock.isLocalMartingale_rightCont h.isCovariation.isLocalMartingale
        (by
          filter_upwards [h.isContinuousLocalMartingale.continuous, h.isCovariation.continuous] with ω hω hvω
          exact ((hω.mul hω).sub hvω)) }
  have hV_mono : ∀ᵐ ω ∂P, Monotone fun t ↦ V t ω :=
    (isCovariation_self_monotone hFrc_comp hM_rc).1 V hV_cov_rc
  obtain ⟨V', hV'_ad, hV'_reg, hVV'⟩ := Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable_of_ae h𝓕 hV_ad
    h.isCovariation.continuous (p := fun x ↦ Monotone x ∧ x 0 = 0) ⟨monotone_const, rfl⟩
    (hV_mono.and h.isCovariation.zero)
  have hV'_cont : ∀ ω, Continuous fun t ↦ V' t ω := fun ω ↦ (hV'_reg ω).1
  have hV'_mono : ∀ ω, Monotone fun t ↦ V' t ω := fun ω ↦ (hV'_reg ω).2.1
  have hV'_zero : ∀ ω, V' 0 ω = 0 := fun ω ↦ (hV'_reg ω).2.2
  have hV'_nonneg : ∀ ω t, 0 ≤ V' t ω := fun ω t ↦ BrownianClock.nonneg_of_monotone_zero hV'_mono hV'_zero t ω
  -- stopping times
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ debut {p : ℝ≥0 × Ω | ((n : ℝ) + 1) ≤ V' p.1 p.2}
  have hτ_stop_F : ∀ n, IsStoppingTime 𝓕 (τ n) := by
    intro n t
    have hset : {ω | τ n ω ≤ t} = {ω | ((n : ℝ) + 1) ≤ V' t ω} := by
      ext ω
      exact debut_level_le_iff (hV'_mono ω) (hV'_cont ω).isRightContinuous ((n : ℝ) + 1) t
    rw [hset]
    exact (hV'_ad t).measurable measurableSet_Ici
  have hτ_mono : ∀ ω, Monotone fun n ↦ τ n ω := by
    intro ω n m hnm
    refine sInf_le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨t, ?_, rfl⟩
    have ht' : ((m : ℝ) + 1) ≤ V' t ω := ht
    have hle : ((n : ℝ) + 1) ≤ ((m : ℝ) + 1) := by
      exact_mod_cast Nat.succ_le_succ hnm
    exact hle.trans ht'
  have hτ_tendsto : ∀ ω, Tendsto (τ · ω) atTop (𝓝 ⊤) := by
    intro ω
    rw [WithTop.tendsto_nhds_top_iff]
    intro T
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (V' T ω)
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hlt : V' T ω < (n : ℝ) + 1 := by
      have hcast : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    by_contra h
    have hle_τ : τ n ω ≤ (T : WithTop ℝ≥0) := le_of_not_gt h
    have hle := (debut_level_le_iff (hV'_mono ω) (hV'_cont ω).isRightContinuous ((n : ℝ) + 1) T).1 hle_τ
    linarith
  have hτ_loc_F : IsLocalizingSequence 𝓕 (fun n ↦ τ n) P :=
    { isStoppingTime := hτ_stop_F, tendsto_top := Eventually.of_forall hτ_tendsto,
      mono := Eventually.of_forall hτ_mono }
  -- measurability and continuity of N
  have hN_meas : ∀ t, Measurable (N t) := by
    exact BrownianClock.measurable_clockedProcess h𝓕.isComplete h.isBrownianReal hVV'
      (fun t ↦ (hV'_ad t).mono (𝓕.le t)) hV'_nonneg
  have hN_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ N t ω := by
    filter_upwards [hVV', h.isBrownianReal.cont] with ω hVVω hBω
    have hfun : (fun t ↦ N t ω) =
        (fun s ↦ B s ω) ∘ (fun t ↦ (⟨V' t ω, hV'_nonneg ω t⟩ : ℝ≥0)) := by
      funext t
      simp only [N, clockedProcess]
      have hnn : (V' t ω).toNNReal = (⟨V' t ω, hV'_nonneg ω t⟩ : ℝ≥0) := by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (hV'_nonneg ω t)]
        rfl
      rw [hVVω t, hnn]
      rfl
    rw [hfun]
    exact hBω.comp ((hV'_cont ω).subtype_mk fun t ↦ hV'_nonneg ω t)
  have hN_cont_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω :=
    hN_cont.mono fun _ h ↦ h.isRightContinuous
  -- raw joint-past filtration
  let 𝓙 : Filtration ℝ≥0 m := BrownianClock.jointPastFiltration 𝓕 ζ N hζ_meas hN_meas
  have hF_le_J : ∀ t, 𝓕 t ≤ 𝓙 t := fun t ↦ by
    change 𝓕 t ≤ jointPast 𝓕 ζ N t
    exact le_sup_left.trans le_sup_left
  have hJ_le_G : ∀ t, 𝓙 t ≤ 𝓖 t := fun t ↦ by
    change jointPast 𝓕 ζ N t ≤ 𝓖 t
    exact h.jointPast_le t
  have hJ_comp : 𝓙.IsCompleteFor P :=
    ⟨h𝓕.isComplete, fun t A hA ↦ hF_le_J t A (h𝓕.measurableSet_of_null t A hA)⟩
  have hτ_stop_J : ∀ n, IsStoppingTime 𝓙 (τ n) := fun n t ↦ hF_le_J t _ (hτ_stop_F n t)
  have hτ_stop_G : ∀ n, IsStoppingTime 𝓖 (τ n) := fun n t ↦ hF_le_G t _ (hτ_stop_F n t)
  have hτ_loc_J : IsLocalizingSequence 𝓙 (fun n ↦ τ n) P :=
    { isStoppingTime := hτ_stop_J, tendsto_top := Eventually.of_forall hτ_tendsto,
      mono := Eventually.of_forall hτ_mono }
  have hτ_loc_G : IsLocalizingSequence 𝓖 (fun n ↦ τ n) P :=
    { isStoppingTime := hτ_stop_G, tendsto_top := Eventually.of_forall hτ_tendsto,
      mono := Eventually.of_forall hτ_mono }
  -- initial sigma-field
  let 𝓗₀ : MeasurableSpace Ω := MeasurableSpace.comap ζ inferInstance ⊔ ⨆ t, 𝓕 t
  have h𝓗₀_le : 𝓗₀ ≤ m := sup_le hζ_meas.comap_le (iSup_le fun t ↦ 𝓕.le t)
  have hind : Indep (MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance) 𝓗₀ P := h.indep
  have hJ_le_H₀ : ∀ s, 𝓙 s ≤ 𝓗₀ ⊔
      ⨆ (u : ℝ≥0) (_ : u ≤ s), MeasurableSpace.comap (N u) inferInstance := by
    intro s
    change jointPast 𝓕 ζ N s ≤ _
    refine sup_le (sup_le ?_ ?_) le_sup_right
    · have h1 : 𝓕 s ≤ 𝓗₀ :=
        (le_iSup (fun t : ℝ≥0 ↦ (𝓕 t : MeasurableSpace Ω)) s).trans le_sup_right
      exact h1.trans le_sup_left
    · have hres : Measurable (fun ρ : Measure (ℝ≥0 × S) ↦ ρ.restrict (Set.Iic s ×ˢ Set.univ)) :=
        Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)
      have htime : timePast ζ s ≤ MeasurableSpace.comap ζ inferInstance := by
        change MeasurableSpace.comap ((fun ρ : Measure (ℝ≥0 × S) ↦
          ρ.restrict (Set.Iic s ×ˢ Set.univ)) ∘ ζ) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hres.comap_le
      have hcomap : MeasurableSpace.comap ζ inferInstance ≤ 𝓗₀ := le_sup_left
      exact (htime.trans hcomap).trans le_sup_left
  have hN_strong_J : StronglyAdapted 𝓙 N := by
    intro t
    have hle : MeasurableSpace.comap (N t) inferInstance ≤ 𝓙 t := by
      change MeasurableSpace.comap (N t) inferInstance ≤ jointPast 𝓕 ζ N t
      have h1 : MeasurableSpace.comap (N t) inferInstance ≤
          ⨆ (u : ℝ≥0) (_ : u ≤ t), MeasurableSpace.comap (N u) inferInstance :=
        le_iSup₂_of_le (f := fun u (_ : u ≤ t) ↦ MeasurableSpace.comap (N u) inferInstance)
          t le_rfl le_rfl
      exact h1.trans le_sup_right
    exact ((comap_measurable (N t)).mono hle le_rfl).stronglyMeasurable
  have hV'_strong_J : StronglyAdapted 𝓙 V' := fun t ↦
    (hV'_ad t).mono (hF_le_J t)
  -- bounds and good event for the stopped clock values
  let aFun : ℕ → ℝ≥0 → Ω → ℝ≥0 := fun n s ω ↦
    ⟨V' ((min (s : WithTop ℝ≥0) (τ n ω)).untopA) ω,
      hV'_nonneg ω ((min (s : WithTop ℝ≥0) (τ n ω)).untopA)⟩
  have hV'_stop_ad : ∀ n s, StronglyMeasurable[𝓕 s] (stoppedProcess V' (τ n) s) := by
    intro n s
    have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ V' t ω :=
      Eventually.of_forall fun ω ↦ (hV'_cont ω).isRightContinuous
    exact Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc h𝓕 hV'_ad hrc (hτ_stop_F n) s
  have hF_le_H₀ : ∀ s, 𝓕 s ≤ 𝓗₀ := fun s ↦
    (le_iSup (fun t : ℝ≥0 ↦ (𝓕 t : MeasurableSpace Ω)) s).trans le_sup_right
  have hFun_meas : ∀ n s, Measurable[𝓗₀] (aFun n s) := by
    intro n s
    have hreal : Measurable[𝓗₀] (fun ω ↦ stoppedProcess V' (τ n) s ω) :=
      (hV'_stop_ad n s).measurable.mono (hF_le_H₀ s) le_rfl
    have hreal' : Measurable[𝓗₀] (fun ω ↦ V' ((min (s : WithTop ℝ≥0) (τ n ω)).untopA) ω) := hreal
    exact hreal'.subtype_mk
  let C : ℕ → ℝ≥0 := fun n ↦ ⟨(n : ℝ) + 1, by positivity⟩
  have hC_coe : ∀ n, (C n : ℝ) = (n : ℝ) + 1 := fun n ↦ rfl
  have hFun_bound : ∀ n s ω, aFun n s ω ≤ C n := by
    intro n s ω
    refine NNReal.coe_le_coe.mp ?_
    simp only [aFun, C, hC_coe]
    exact BrownianClock.stopped_le_of_debut_level hV'_mono hV'_cont hV'_zero (by positivity) ω s
  -- monotonicity of the stopped clock value in the time variable
  have hFun_u_le : ∀ n s u ω, u ≤ s → aFun n u ω ≤ aFun n s ω := by
    intro n s u ω hus
    by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ n ω
    · have huτ : (u : WithTop ℝ≥0) ≤ τ n ω := (WithTop.coe_le_coe.2 hus).trans hsτ
      have hmin_u : min (u : WithTop ℝ≥0) (τ n ω) = (u : WithTop ℝ≥0) := min_eq_left huτ
      have hmin_s : min (s : WithTop ℝ≥0) (τ n ω) = (s : WithTop ℝ≥0) := min_eq_left hsτ
      have h_untop_u : (min (u : WithTop ℝ≥0) (τ n ω)).untopA = u := by
        rw [hmin_u, Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal]
      have h_untop_s : (min (s : WithTop ℝ≥0) (τ n ω)).untopA = s := by
        rw [hmin_s, Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal]
      apply NNReal.coe_le_coe.mp
      simp only [aFun, h_untop_u, h_untop_s]
      exact hV'_mono ω hus
    · have hτs : τ n ω < (s : WithTop ℝ≥0) := lt_of_not_ge hsτ
      have hmin_s : min (s : WithTop ℝ≥0) (τ n ω) = τ n ω := min_eq_right hτs.le
      have hmin_u_le : min (u : WithTop ℝ≥0) (τ n ω) ≤ τ n ω := min_le_right _ _
      have hne_u : min (u : WithTop ℝ≥0) (τ n ω) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top u))
      have hne_τ : τ n ω ≠ ⊤ := ne_of_lt (hτs.trans_le le_top)
      have hτ_eq : τ n ω = (((τ n ω).untopA : ℝ≥0) : WithTop ℝ≥0) := by
        obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hne_τ
        rw [← ha, Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal a]
      have h_eq_untop : (min (u : WithTop ℝ≥0) (τ n ω)).untopA ≤ (τ n ω).untopA := by
        rw [WithTop.untopA_le_iff hne_u]
        have h2 : min (u : WithTop ℝ≥0) (τ n ω) ≤ (((τ n ω).untopA : ℝ≥0) : WithTop ℝ≥0) := by
          rw [← hτ_eq]
          exact hmin_u_le
        exact h2
      have hmin_s_untop : (min (s : WithTop ℝ≥0) (τ n ω)).untopA = (τ n ω).untopA := by
        rw [hmin_s]
      apply NNReal.coe_le_coe.mp
      simp only [aFun, hmin_s_untop]
      exact hV'_mono ω h_eq_untop
  -- unstopped and modified past clock values
  let rUnstop : ℝ≥0 → Ω → ℝ≥0 := fun u ω ↦ ⟨V' u ω, hV'_nonneg ω u⟩
  have hR_meas : ∀ u, Measurable[𝓗₀] (rUnstop u) := by
    intro u
    have hreal : Measurable[𝓗₀] (V' u) := (hV'_ad u).measurable.mono (hF_le_H₀ u) le_rfl
    exact hreal.subtype_mk
  let E : ℕ → ℝ≥0 → Set Ω := fun n s ↦ {ω | (s : WithTop ℝ≥0) < τ n ω}
  have hE_meas : ∀ n s, MeasurableSet[𝓗₀] (E n s) := by
    intro n s
    have h1 : MeasurableSet[𝓕 s] {ω | τ n ω ≤ s} := hτ_stop_F n s
    have h2 : MeasurableSet[𝓗₀] {ω | τ n ω ≤ s} := (hF_le_H₀ s) _ h1
    have hcomp : E n s = {ω | τ n ω ≤ s}ᶜ := by
      ext ω
      change ((s : WithTop ℝ≥0) < τ n ω) ↔ ¬ (τ n ω ≤ (s : WithTop ℝ≥0))
      rw [not_le]
    rw [hcomp]
    exact h2.compl
  let rMod : ℕ → ℝ≥0 → ℝ≥0 → Ω → ℝ≥0 := fun n s u ω ↦
    if ω ∈ E n s then rUnstop u ω else 0
  have hRMod_meas : ∀ n s u, Measurable[𝓗₀] (rMod n s u) := by
    intro n s u
    exact Measurable.ite (hE_meas n s) (hR_meas u) measurable_const
  have hRMod_le : ∀ n s u ω, u ≤ s → rMod n s u ω ≤ aFun n s ω := by
    intro n s u ω hus
    by_cases hE : ω ∈ E n s
    · have hs_le_τ : (s : WithTop ℝ≥0) ≤ τ n ω := le_of_lt hE
      have hmin_u : min (u : WithTop ℝ≥0) (τ n ω) = (u : WithTop ℝ≥0) :=
        min_eq_left ((WithTop.coe_le_coe.2 hus).trans hs_le_τ)
      have hmin_s : min (s : WithTop ℝ≥0) (τ n ω) = (s : WithTop ℝ≥0) := min_eq_left hs_le_τ
      have h_untop_u : (min (u : WithTop ℝ≥0) (τ n ω)).untopA = u := by
        rw [hmin_u, Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal]
      have h_untop_s : (min (s : WithTop ℝ≥0) (τ n ω)).untopA = s := by
        rw [hmin_s, Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal]
      have h1 : rMod n s u ω = rUnstop u ω := by
        rw [show rMod n s u ω = (if ω ∈ E n s then rUnstop u ω else 0) from rfl, ite_eq_left hE]
      rw [h1]
      apply NNReal.coe_le_coe.mp
      change V' u ω ≤ V' ((min (s : WithTop ℝ≥0) (τ n ω)).untopA) ω
      rw [h_untop_s]
      exact hV'_mono ω hus
    · have h1 : rMod n s u ω = 0 := by
        rw [show rMod n s u ω = (if ω ∈ E n s then rUnstop u ω else 0) from rfl, ite_eq_right hE]
      rw [h1]
      exact bot_le
  -- equality of N u with the Brownian path at the unstopped clock value on the good set
  have hN_eq_unstop : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, N u ω = B (rUnstop u ω) ω := by
    filter_upwards [hVV'] with ω hVVω u
    simp only [N, clockedProcess, rUnstop]
    rw [hVVω u]
    have hnn : (V' u ω).toNNReal = (⟨V' u ω, hV'_nonneg ω u⟩ : ℝ≥0) := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (hV'_nonneg ω u)]
      rfl
    rw [hnn]
  -- The key conditional expectation for stopped N
  have hN_cond : ∀ (n : ℕ) (s t : ℝ≥0), s ≤ t →
      P[fun ω ↦ stoppedProcess N (τ n) t ω - stoppedProcess N (τ n) s ω | 𝓙 s] =ᵐ[P] 0 := by
    intro n s t hst
    let Y : Ω → ℝ := fun ω ↦ stoppedProcess N (τ n) t ω - stoppedProcess N (τ n) s ω
    have hY_eq : Y =ᵐ[P] fun ω ↦ B (aFun n t ω) ω - B (aFun n s ω) ω := by
      filter_upwards [hVV'] with ω hVVω
      simp only [Y, stoppedProcess, N, clockedProcess]
      have h1 : (V' ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω).toNNReal = aFun n t ω :=
        Real.toNNReal_of_nonneg (hV'_nonneg ω _)
      have h2 : (V' ((min (s : WithTop ℝ≥0) (τ n ω)).untopA) ω).toNNReal = aFun n s ω :=
        Real.toNNReal_of_nonneg (hV'_nonneg ω _)
      have hv1 : (V ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω).toNNReal = aFun n t ω := by
        rw [hVVω]; exact h1
      have hv2 : (V ((min (s : WithTop ℝ≥0) (τ n ω)).untopA) ω).toNNReal = aFun n s ω := by
        rw [hVVω]; exact h2
      simp only [hv1, hv2]
    have hY_int : Integrable Y P := by
      have hint_t := BrownianClock.integrable_eval_comp_of_bounded h𝓗₀_le h.isBrownianReal hind
        (hFun_meas n t) (hFun_bound n t)
      have hint_s := BrownianClock.integrable_eval_comp_of_bounded h𝓗₀_le h.isBrownianReal hind
        (hFun_meas n s) (hFun_bound n s)
      exact (hint_t.sub hint_s).congr hY_eq.symm
    have hY_zero_E : ∀ ω, ω ∉ E n s → Y ω = 0 := by
      intro ω hω
      have hτs : τ n ω ≤ (s : WithTop ℝ≥0) := le_of_not_gt hω
      have hτt : τ n ω ≤ (t : WithTop ℝ≥0) := hτs.trans (WithTop.coe_le_coe.2 hst)
      have hmins : min (s : WithTop ℝ≥0) (τ n ω) = τ n ω := min_eq_right hτs
      have hmint : min (t : WithTop ℝ≥0) (τ n ω) = τ n ω := min_eq_right hτt
      simp only [Y, stoppedProcess, hmins, hmint, sub_self]
    have hY_E : ∀ᵐ ω ∂P, ω ∈ E n s → Y ω = B (aFun n t ω) ω - B (aFun n s ω) ω :=
      hY_eq.mono fun _ h _ ↦ h
    refine BrownianClock.condExp_eq_zero_of_jointPast h𝓗₀_le hN_meas hY_int ?_ (hJ_le_H₀ s)
    intro F hF G hG
    refine BrownianClock.integral_inter_comap_iSup_eq_zero h𝓗₀_le hN_meas hY_int ?_ hF G hG
    intro k u hu I hI F0 hF0
    let G0 : Set Ω := ⋂ i, (N (u i)) ⁻¹' I i
    have hG0_meas : MeasurableSet[m] G0 := MeasurableSet.iInter fun i ↦ (hN_meas (u i)) (hI i)
    have hFG_meas : MeasurableSet[m] (F0 ∩ G0) := (h𝓗₀_le F0 hF0).inter hG0_meas
    let F' : Set Ω := F0 ∩ E n s
    have hF'_meas : MeasurableSet[𝓗₀] F' := hF0.inter (hE_meas n s)
    have hgood_lin : ∀ ω, aFun n s ω ≤ aFun n t ω ∧
        (aFun n s ω = aFun n t ω ∨ ∀ i : Fin k, rMod n s (u i) ω ≤ aFun n s ω) := by
      intro ω
      refine ⟨NNReal.coe_le_coe.mp ?_, Or.inr fun i ↦ hRMod_le n s (u i) ω (hu i)⟩
      exact hV'_mono ω (Kallenberg.Internal.Compensator.untopA_min_mono hst _)
    have hlin := BrownianClock.integral_sub_indicator_prod_eq_zero h𝓗₀_le h.isBrownianReal hind
      (hFun_meas n s) (hFun_meas n t) (r := fun i : Fin k ↦ rMod n s (u i))
      (fun i ↦ hRMod_meas n s (u i)) hI hF'_meas (C := C n)
      (fun ω ↦ ⟨hFun_bound n s ω, hFun_bound n t ω⟩) hgood_lin
    rw [← integral_indicator hFG_meas]
    rw [← hlin]
    refine integral_congr_ae ?_
    filter_upwards [hVV', hN_eq_unstop, hY_E] with ω hVVω hNω hYEω
    by_cases hE : ω ∈ E n s
    · have hrmod : ∀ i : Fin k, rMod n s (u i) ω = rUnstop (u i) ω := fun i ↦ by simp [rMod, hE]
      have hprod_eq : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (rMod n s (u i) ω) ω)) =
          G0.indicator (fun _ ↦ (1 : ℝ)) ω := by
        have hprod_N : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (rMod n s (u i) ω) ω)) =
            ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (N (u i) ω) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hrmod i, ← hNω (u i)]
        rw [hprod_N, ← BrownianClock.indicator_iInter_preimage (N := fun i : Fin k ↦ N (u i)) (I := I) ω]
      have hFE_ind : F'.indicator (fun _ ↦ (1 : ℝ)) ω = F0.indicator (fun _ ↦ (1 : ℝ)) ω := by
        have hEind : (E n s).indicator (fun _ ↦ (1 : ℝ)) ω = 1 := Set.indicator_of_mem hE _
        rw [show F' = F0 ∩ E n s from rfl, BrownianClock.indicator_inter_eq_mul F0 (E n s) ω, hEind, mul_one]
      have hFG_ind : (F0 ∩ G0).indicator (fun _ ↦ (1 : ℝ)) ω =
          F0.indicator (fun _ ↦ (1 : ℝ)) ω * G0.indicator (fun _ ↦ (1 : ℝ)) ω :=
        BrownianClock.indicator_inter_eq_mul F0 G0 ω
      have hYval : (F0 ∩ G0).indicator Y ω =
          (F0 ∩ G0).indicator (fun _ ↦ (1 : ℝ)) ω * Y ω := by
        by_cases hmem : ω ∈ F0 ∩ G0 <;> simp [hmem]
      rw [hYval, hFG_ind, hFE_ind, hprod_eq]
      have hYeq := hYEω hE
      rw [hYeq]
      ring
    · have hFE_ind : F'.indicator (fun _ ↦ (1 : ℝ)) ω = 0 := by
        simp [F', hE]
      have hY0 : (F0 ∩ G0).indicator Y ω = 0 := by
        rw [show (F0 ∩ G0).indicator Y ω = (F0 ∩ G0).indicator (fun _ ↦ (1 : ℝ)) ω * Y ω by
          by_cases hmem : ω ∈ F0 ∩ G0 <;> simp [hmem]]
        rw [hY_zero_E ω hE, mul_zero]
      rw [hY0, hFE_ind]
      ring
  -- The key conditional expectation for stopped N² - V'
  have hNV_cond : ∀ (n : ℕ) (s t : ℝ≥0), s ≤ t →
      P[fun ω ↦ stoppedProcess (fun t ω ↦ N t ω * N t ω - V' t ω) (τ n) t ω -
          stoppedProcess (fun t ω ↦ N t ω * N t ω - V' t ω) (τ n) s ω | 𝓙 s] =ᵐ[P] 0 := by
    intro n s t hst
    let Y : Ω → ℝ := fun ω ↦
      stoppedProcess (fun t ω ↦ N t ω * N t ω - V' t ω) (τ n) t ω -
        stoppedProcess (fun t ω ↦ N t ω * N t ω - V' t ω) (τ n) s ω
    have hY_eq : Y =ᵐ[P] fun ω ↦
        ((B (aFun n t ω) ω) ^ 2 - (B (aFun n s ω) ω) ^ 2 -
          ((aFun n t ω : ℝ) - (aFun n s ω : ℝ))) := by
      filter_upwards [hVV'] with ω hVVω
      simp only [Y, stoppedProcess, N, clockedProcess]
      have h1 : (V ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω).toNNReal = aFun n t ω := by
        rw [hVVω]
        exact Real.toNNReal_of_nonneg (hV'_nonneg ω _)
      have h2 : (V ((min (s : WithTop ℝ≥0) (τ n ω)).untopA) ω).toNNReal = aFun n s ω := by
        rw [hVVω]
        exact Real.toNNReal_of_nonneg (hV'_nonneg ω _)
      have hv1 : V' ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω = (aFun n t ω : ℝ) := rfl
      have hv2 : V' ((min (s : WithTop ℝ≥0) (τ n ω)).untopA) ω = (aFun n s ω : ℝ) := rfl
      simp only [h1, h2, hv1, hv2]
      ring
    have hY_int : Integrable Y P := by
      have hBe := BrownianClock.integrable_sq_eval_comp_of_bounded h𝓗₀_le h.isBrownianReal hind
        (hFun_meas n t) (hFun_bound n t)
      have hBs := BrownianClock.integrable_sq_eval_comp_of_bounded h𝓗₀_le h.isBrownianReal hind
        (hFun_meas n s) (hFun_bound n s)
      have hBt := BrownianClock.integrable_eval_comp_of_bounded h𝓗₀_le h.isBrownianReal hind
        (hFun_meas n t) (hFun_bound n t)
      have hBs' := BrownianClock.integrable_eval_comp_of_bounded h𝓗₀_le h.isBrownianReal hind
        (hFun_meas n s) (hFun_bound n s)
      have haR : Integrable (fun ω ↦ (aFun n s ω : ℝ)) P :=
        (integrable_const (C n : ℝ)).mono'
          (measurable_coe_nnreal_real.comp ((hFun_meas n s).mono h𝓗₀_le le_rfl)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
            exact_mod_cast hFun_bound n s ω)
      have hbR : Integrable (fun ω ↦ (aFun n t ω : ℝ)) P :=
        (integrable_const (C n : ℝ)).mono'
          (measurable_coe_nnreal_real.comp ((hFun_meas n t).mono h𝓗₀_le le_rfl)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
            exact_mod_cast hFun_bound n t ω)
      have hint_val : Integrable (fun ω ↦
          (B (aFun n t ω) ω) ^ 2 - (B (aFun n s ω) ω) ^ 2 -
            ((aFun n t ω : ℝ) - (aFun n s ω : ℝ))) P :=
        (hBe.1.sub hBs.1).sub (hbR.sub haR)
      exact hint_val.congr hY_eq.symm
    have hY_zero_E : ∀ ω, ω ∉ E n s → Y ω = 0 := by
      intro ω hω
      have hτs : τ n ω ≤ (s : WithTop ℝ≥0) := le_of_not_gt hω
      have hτt : τ n ω ≤ (t : WithTop ℝ≥0) := hτs.trans (WithTop.coe_le_coe.2 hst)
      have hmins : min (s : WithTop ℝ≥0) (τ n ω) = τ n ω := min_eq_right hτs
      have hmint : min (t : WithTop ℝ≥0) (τ n ω) = τ n ω := min_eq_right hτt
      simp only [Y, stoppedProcess, hmins, hmint, sub_self]
    have hY_E : ∀ᵐ ω ∂P, ω ∈ E n s → Y ω =
        ((B (aFun n t ω) ω) ^ 2 - (B (aFun n s ω) ω) ^ 2 -
          ((aFun n t ω : ℝ) - (aFun n s ω : ℝ))) :=
      hY_eq.mono fun _ h _ ↦ h
    refine BrownianClock.condExp_eq_zero_of_jointPast h𝓗₀_le hN_meas hY_int ?_ (hJ_le_H₀ s)
    intro F hF G hG
    refine BrownianClock.integral_inter_comap_iSup_eq_zero h𝓗₀_le hN_meas hY_int ?_ hF G hG
    intro k u hu I hI F0 hF0
    let G0 : Set Ω := ⋂ i, (N (u i)) ⁻¹' I i
    have hG0_meas : MeasurableSet[m] G0 := MeasurableSet.iInter fun i ↦ (hN_meas (u i)) (hI i)
    have hFG_meas : MeasurableSet[m] (F0 ∩ G0) := (h𝓗₀_le F0 hF0).inter hG0_meas
    let F' : Set Ω := F0 ∩ E n s
    have hF'_meas : MeasurableSet[𝓗₀] F' := hF0.inter (hE_meas n s)
    have hgood_quad : ∀ ω, aFun n s ω ≤ aFun n t ω ∧
        (aFun n s ω = aFun n t ω ∨ ∀ i : Fin k, rMod n s (u i) ω ≤ aFun n s ω) := by
      intro ω
      refine ⟨NNReal.coe_le_coe.mp ?_, Or.inr fun i ↦ hRMod_le n s (u i) ω (hu i)⟩
      exact hV'_mono ω (Kallenberg.Internal.Compensator.untopA_min_mono hst _)
    have hlin := BrownianClock.integral_sq_sub_indicator_prod_eq_zero h𝓗₀_le h.isBrownianReal hind
      (hFun_meas n s) (hFun_meas n t) (r := fun i : Fin k ↦ rMod n s (u i))
      (fun i ↦ hRMod_meas n s (u i)) hI hF'_meas (C := C n)
      (fun ω ↦ ⟨hFun_bound n s ω, hFun_bound n t ω⟩) hgood_quad
    rw [← integral_indicator hFG_meas]
    rw [← hlin]
    refine integral_congr_ae ?_
    filter_upwards [hVV', hN_eq_unstop, hY_E] with ω hVVω hNω hYEω
    by_cases hE : ω ∈ E n s
    · have hrmod : ∀ i : Fin k, rMod n s (u i) ω = rUnstop (u i) ω := fun i ↦ by simp [rMod, hE]
      have hprod_eq : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (rMod n s (u i) ω) ω)) =
          G0.indicator (fun _ ↦ (1 : ℝ)) ω := by
        have hprod_N : (∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (B (rMod n s (u i) ω) ω)) =
            ∏ i : Fin k, (I i).indicator (fun _ ↦ (1 : ℝ)) (N (u i) ω) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hrmod i, ← hNω (u i)]
        rw [hprod_N, ← BrownianClock.indicator_iInter_preimage (N := fun i : Fin k ↦ N (u i)) (I := I) ω]
      have hFE_ind : F'.indicator (fun _ ↦ (1 : ℝ)) ω = F0.indicator (fun _ ↦ (1 : ℝ)) ω := by
        have hEind : (E n s).indicator (fun _ ↦ (1 : ℝ)) ω = 1 := Set.indicator_of_mem hE _
        rw [show F' = F0 ∩ E n s from rfl, BrownianClock.indicator_inter_eq_mul F0 (E n s) ω, hEind, mul_one]
      have hFG_ind : (F0 ∩ G0).indicator (fun _ ↦ (1 : ℝ)) ω =
          F0.indicator (fun _ ↦ (1 : ℝ)) ω * G0.indicator (fun _ ↦ (1 : ℝ)) ω :=
        BrownianClock.indicator_inter_eq_mul F0 G0 ω
      have hYval : (F0 ∩ G0).indicator Y ω =
          (F0 ∩ G0).indicator (fun _ ↦ (1 : ℝ)) ω * Y ω := by
        by_cases hmem : ω ∈ F0 ∩ G0 <;> simp [hmem]
      rw [hYval, hFG_ind, hFE_ind, hprod_eq]
      have hYeq := hYEω hE
      rw [hYeq]
      ring
    · have hFE_ind : F'.indicator (fun _ ↦ (1 : ℝ)) ω = 0 := by
        simp [F', hE]
      have hY0 : (F0 ∩ G0).indicator Y ω = 0 := by
        rw [show (F0 ∩ G0).indicator Y ω = (F0 ∩ G0).indicator (fun _ ↦ (1 : ℝ)) ω * Y ω by
          by_cases hmem : ω ∈ F0 ∩ G0 <;> simp [hmem]]
        rw [hY_zero_E ω hE, mul_zero]
      rw [hY0, hFE_ind]
      ring
  -- Integrability of the stopped processes
  have hN0_zero : N 0 =ᵐ[P] (0 : Ω → ℝ) := by
    filter_upwards [h.isCovariation.zero, h.isBrownianReal.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hV0 hB0
    simp only [N, clockedProcess]
    rw [hV0, Real.toNNReal_zero]
    exact hB0
  have hstopN_int : ∀ n t, Integrable (stoppedProcess N (τ n) t) P := by
    intro n t
    have hint := BrownianClock.integrable_eval_comp_of_bounded h𝓗₀_le h.isBrownianReal hind
      (hFun_meas n t) (hFun_bound n t)
    refine hint.congr ?_
    filter_upwards [hVV'] with ω hVVω
    simp only [stoppedProcess, N, clockedProcess, aFun]
    have hv : V ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω =
        V' ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω := hVVω _
    rw [hv]
    have hnn : (V' ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω).toNNReal =
        (⟨V' ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω, hV'_nonneg ω _⟩ : ℝ≥0) := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (hV'_nonneg ω _)]
      rfl
    rw [hnn]
  let Q : ℝ≥0 → Ω → ℝ := N * N - V'
  have hstopQ_int : ∀ n t, Integrable (stoppedProcess Q (τ n) t) P := by
    intro n t
    have hBe := BrownianClock.integrable_sq_eval_comp_of_bounded h𝓗₀_le h.isBrownianReal hind
      (hFun_meas n t) (hFun_bound n t)
    have hBt := BrownianClock.integrable_eval_comp_of_bounded h𝓗₀_le h.isBrownianReal hind
      (hFun_meas n t) (hFun_bound n t)
    let g : Ω → ℝ := fun ω ↦ (B (aFun n t ω) ω) ^ 2 - (aFun n t ω : ℝ)
    have hg_int : Integrable g P := by
      have haR : Integrable (fun ω ↦ (aFun n t ω : ℝ)) P :=
        (integrable_const (C n : ℝ)).mono'
          (measurable_coe_nnreal_real.comp ((hFun_meas n t).mono h𝓗₀_le le_rfl)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
            exact_mod_cast hFun_bound n t ω)
      exact hBe.1.sub haR
    refine hg_int.congr ?_
    filter_upwards [hVV'] with ω hVVω
    simp only [g, Q, Pi.mul_apply, Pi.sub_apply, stoppedProcess, N, clockedProcess, aFun]
    have hv : V ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω =
        V' ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω := hVVω _
    rw [hv]
    have hnn : (V' ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω).toNNReal =
        (⟨V' ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω, hV'_nonneg ω _⟩ : ℝ≥0) := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (hV'_nonneg ω _)]
      rfl
    rw [hnn]
    congr 1
    ring
  have hQ0_zero : Q 0 =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hVV', h.isCovariation.zero, h.isBrownianReal.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hVVω hV0 hB0
    have hV'0 : V' 0 ω = 0 := by rw [← hVVω 0]; exact hV0
    simp only [Q, Pi.mul_apply, Pi.sub_apply, N, clockedProcess]
    rw [hVVω 0, hV'0, Real.toNNReal_zero, hB0]
    norm_num
  -- Build the stopped martingales in the raw filtration
  have hN_strong_G : StronglyAdapted 𝓖 N := fun t ↦
    (hN_strong_J t).mono (hJ_le_G t)
  have hV'_strong_G : StronglyAdapted 𝓖 V' := fun t ↦
    (hV'_ad t).mono (hF_le_G t)
  have hV_strong_G : StronglyAdapted 𝓖 V := fun t ↦
    (hV_ad t).mono (hF_le_G t)
  have hQ_strong_J : StronglyAdapted 𝓙 Q := by
    simpa [Q, Pi.mul_apply, Pi.sub_apply] using (hN_strong_J.mul hN_strong_J).sub hV'_strong_J
  have hQ_strong_G : StronglyAdapted 𝓖 Q := by
    simpa [Q, Pi.mul_apply, Pi.sub_apply] using (hN_strong_G.mul hN_strong_G).sub hV'_strong_G
  have hQ_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ Q t ω := by
    filter_upwards [hN_cont] with ω hNω
    change Continuous fun t ↦ N t ω * N t ω - V' t ω
    exact (hNω.mul hNω).sub (hV'_cont ω)
  have hQ_cont_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Q t ω :=
    hQ_cont.mono fun _ h ↦ h.isRightContinuous
  -- martingales in the raw filtration
  have hN0_int : Integrable (N 0) P := (integrable_zero Ω ℝ P).congr hN0_zero.symm
  have hM_N_mart_J : ∀ n : ℕ, Martingale
      (fun t ω ↦ stoppedProcess N (τ n) t ω - N 0 ω) 𝓙 P := by
    intro n
    have hstop : StronglyAdapted 𝓙 (stoppedProcess N (τ n)) :=
      Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc hJ_comp hN_strong_J
        hN_cont_rc (hτ_stop_J n)
    have hconst : StronglyAdapted 𝓙 (fun _ : ℝ≥0 ↦ N 0) := fun t ↦
      (hN_strong_J 0).mono (𝓙.mono (zero_le : (0 : ℝ≥0) ≤ t))
    have hstrong : StronglyAdapted 𝓙 (fun t ω ↦ stoppedProcess N (τ n) t ω - N 0 ω) :=
      hstop.sub hconst
    have hint : ∀ t, Integrable (fun ω ↦ stoppedProcess N (τ n) t ω - N 0 ω) P := by
      intro t
      exact (hstopN_int n t).sub hN0_int
    refine BrownianClock.martingale_of_condExp_sub_eq_zero hstrong hint ?_
    intro s t hst
    have hzero := hN_cond n s t hst
    have hfun : (fun ω ↦ (stoppedProcess N (τ n) t ω - N 0 ω) -
        (stoppedProcess N (τ n) s ω - N 0 ω)) =
        fun ω ↦ stoppedProcess N (τ n) t ω - stoppedProcess N (τ n) s ω := by
      funext ω
      ring
    rwa [hfun]
  have hM_Q_mart_J : ∀ n : ℕ, Martingale
      (fun t ω ↦ stoppedProcess Q (τ n) t ω - Q 0 ω) 𝓙 P := by
    intro n
    have hstop : StronglyAdapted 𝓙 (stoppedProcess Q (τ n)) :=
      Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc hJ_comp hQ_strong_J
        hQ_cont_rc (hτ_stop_J n)
    have hconst : StronglyAdapted 𝓙 (fun _ : ℝ≥0 ↦ Q 0) := fun t ↦
      (hQ_strong_J 0).mono (𝓙.mono (zero_le : (0 : ℝ≥0) ≤ t))
    have hstrong : StronglyAdapted 𝓙 (fun t ω ↦ stoppedProcess Q (τ n) t ω - Q 0 ω) :=
      hstop.sub hconst
    have hint : ∀ t, Integrable (fun ω ↦ stoppedProcess Q (τ n) t ω - Q 0 ω) P := by
      intro t
      have hQ0_int : Integrable (Q 0) P :=
        (integrable_zero Ω ℝ P).congr hQ0_zero.symm
      exact (hstopQ_int n t).sub hQ0_int
    refine BrownianClock.martingale_of_condExp_sub_eq_zero hstrong hint ?_
    intro s t hst
    have hzero := hNV_cond n s t hst
    have hfun : (fun ω ↦ (stoppedProcess Q (τ n) t ω - Q 0 ω) -
        (stoppedProcess Q (τ n) s ω - Q 0 ω)) =
        fun ω ↦ stoppedProcess Q (τ n) t ω - stoppedProcess Q (τ n) s ω := by
      funext ω
      ring
    rwa [hfun]
  -- right-continuity and transfer to the right-continuous raw filtration
  have hM_N_rc : ∀ n : ℕ, ∀ᵐ ω ∂P, IsRightContinuous fun t ↦
      stoppedProcess N (τ n) t ω - N 0 ω := by
    intro n
    filter_upwards [hN_cont] with ω hω
    exact ((BrownianClock.continuous_stoppedProcess_path hω (τ n ω)).sub
      continuous_const).isRightContinuous
  have hM_Q_rc : ∀ n : ℕ, ∀ᵐ ω ∂P, IsRightContinuous fun t ↦
      stoppedProcess Q (τ n) t ω - Q 0 ω := by
    intro n
    filter_upwards [hQ_cont] with ω hω
    exact ((BrownianClock.continuous_stoppedProcess_path hω (τ n ω)).sub
      continuous_const).isRightContinuous
  have hM_N_mart_Jrc : ∀ n : ℕ, Martingale
      (fun t ω ↦ stoppedProcess N (τ n) t ω - N 0 ω) 𝓙.rightCont P := fun n ↦
    BrownianClock.martingale_rightCont (hM_N_mart_J n) (hM_N_rc n)
  have hM_Q_mart_Jrc : ∀ n : ℕ, Martingale
      (fun t ω ↦ stoppedProcess Q (τ n) t ω - Q 0 ω) 𝓙.rightCont P := fun n ↦
    BrownianClock.martingale_rightCont (hM_Q_mart_J n) (hM_Q_rc n)
  -- shrink to the given filtration
  have hG_le_Jrc : ∀ s, 𝓖 s ≤ 𝓙.rightCont s := by
    intro s
    rw [Filtration.rightCont_eq]
    exact le_iInf₂ fun t ht ↦ h.le_jointPast s t ht
  have hM_N_mart_G : ∀ n : ℕ, Martingale
      (fun t ω ↦ stoppedProcess N (τ n) t ω - N 0 ω) 𝓖 P := by
    intro n
    have hstop : StronglyAdapted 𝓖 (stoppedProcess N (τ n)) :=
      Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc hG_comp hN_strong_G
        hN_cont_rc (hτ_stop_G n)
    have hconst : StronglyAdapted 𝓖 (fun _ : ℝ≥0 ↦ N 0) := fun t ↦
      (hN_strong_G 0).mono (𝓖.mono (zero_le : (0 : ℝ≥0) ≤ t))
    exact BrownianClock.martingale_mono (hM_N_mart_Jrc n) hG_le_Jrc (hstop.sub hconst)
  have hM_Q_mart_G : ∀ n : ℕ, Martingale
      (fun t ω ↦ stoppedProcess Q (τ n) t ω - Q 0 ω) 𝓖 P := by
    intro n
    have hstop : StronglyAdapted 𝓖 (stoppedProcess Q (τ n)) :=
      Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc hG_comp hQ_strong_G
        hQ_cont_rc (hτ_stop_G n)
    have hconst : StronglyAdapted 𝓖 (fun _ : ℝ≥0 ↦ Q 0) := fun t ↦
      (hQ_strong_G 0).mono (𝓖.mono (zero_le : (0 : ℝ≥0) ≤ t))
    exact BrownianClock.martingale_mono (hM_Q_mart_Jrc n) hG_le_Jrc (hstop.sub hconst)
  -- the local martingale properties
  have hLocalN : IsLocalMartingale 𝓖 P N :=
    ⟨hN_strong_G, ⟨fun n ↦ τ n, hτ_loc_G, hM_N_mart_G⟩⟩
  have hLocalNV : IsLocalMartingale 𝓖 P (fun t ω ↦ N t ω * N t ω - V t ω) := by
    refine ⟨(hN_strong_G.mul hN_strong_G).sub hV_strong_G, ⟨fun n ↦ τ n, hτ_loc_G, ?_⟩⟩
    intro n
    have hQ_mart_G := hM_Q_mart_G n
    have hEq : ∀ t : ℝ≥0, (fun ω ↦ stoppedProcess Q (τ n) t ω - Q 0 ω) =ᵐ[P]
        fun ω ↦ stoppedProcess (fun t ω ↦ N t ω * N t ω - V t ω) (τ n) t ω -
          (N 0 ω * N 0 ω - V 0 ω) := by
      intro t
      filter_upwards [hVV'] with ω hVVω
      simp only [Q, Pi.mul_apply, Pi.sub_apply, stoppedProcess]
      rw [← hVVω ((min (t : WithTop ℝ≥0) (τ n ω)).untopA)]
      have h0 : V' 0 ω = V 0 ω := (hVVω 0).symm
      rw [h0]
    exact Kallenberg.Internal.StochasticCalculus.Martingale.congr_ae hG_comp hQ_mart_G hEq
  exact ⟨⟨hLocalN, hN_cont⟩,
    { continuous := h.isCovariation.continuous
      zero := h.isCovariation.zero
      hasLocallyFiniteVariation := h.isCovariation.hasLocallyFiniteVariation
      isLocalMartingale := hLocalNV }⟩

end Kallenberg.Internal.Semimartingales
