/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
public import Kallenberg.StochasticCalculus.Approximation
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.IntegralQuadraticVariation
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.BrownianCalculus.ZeroIntegrator
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Internal.Brownian.StrongMarkov
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals

/-! # Being a solution depends only on the joint law; weak solutions on a canonical space

Used for the statements of `Kallenberg.StochasticEquations.StochasticEquations`.

* `IsStochasticIntegral.comp_of_map`: a stochastic integral with respect to a Brownian motion is
  preserved by a measure preserving map.
* `isFiltrationBrownianVec_map`: the image of an `𝓕`-Brownian motion on another space.
* `map_initial_brownian_eq_prod`: the initial value and the Brownian motion are independent.
* `isSDESolution_iff_pathPair`: a pair of processes solves an equation iff the coordinate processes
  do, on the space of pairs of paths, under the law of the pair.
* `IsSDESolution.of_map_eq`: being a solution depends only on the joint law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticEquations

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-! ### Stochastic integrals and measure preserving maps -/

section Pullback

variable {Ω₀ Ω' : Type*} {m₀ : MeasurableSpace Ω₀} {m' : MeasurableSpace Ω'} {𝓕₀ : Filtration ℝ≥0 m₀} {𝓕' : Filtration ℝ≥0 m'}
  {π : Ω' → Ω₀}

/-- A progressive process composed with a map that is measurable for the filtrations is progressive.
-/
theorem isStronglyProgressive_comp_of_comap_le (hle : ∀ t, (𝓕₀ t).comap π ≤ 𝓕' t) {V : ℝ≥0 → Ω₀ → ℝ}
    (hV : IsStronglyProgressive 𝓕₀ V) : IsStronglyProgressive 𝓕' fun t ω ↦ V t (π ω) := by
  intro i
  have hπi : Measurable[𝓕' i, 𝓕₀ i] π := Measurable.of_comap_le (hle i)
  have hsnd : Measurable[Subtype.instMeasurableSpace.prod (𝓕' i), 𝓕₀ i] (fun p : Set.Iic i × Ω' ↦ π p.2) :=
    hπi.comp measurable_snd
  have hfst : Measurable[Subtype.instMeasurableSpace.prod (𝓕' i), Subtype.instMeasurableSpace] (fun p : Set.Iic i × Ω' ↦ p.1) :=
    measurable_fst
  have hmap : Measurable[Subtype.instMeasurableSpace.prod (𝓕' i), Subtype.instMeasurableSpace.prod (𝓕₀ i)]
      (fun p : Set.Iic i × Ω' ↦ (p.1, π p.2)) := hfst.prodMk hsnd
  exact (hV i).comp_measurable hmap

/-- The step process `V ∘ π`, for a map `π` that is measurable for the filtrations. -/
private noncomputable def stepProcessComp (hπ : Measurable π) (hle : ∀ t, (𝓕₀ t).comap π ≤ 𝓕' t) (V : StepProcess 𝓕₀) :
    StepProcess 𝓕' where
  length := V.length
  time k ω := V.time k (π ω)
  coeff k ω := V.coeff k (π ω)
  isStoppingTime k t := hle t _ ⟨_, V.isStoppingTime k t, rfl⟩
  mono ω := V.mono (π ω)
  measurable_coeff k A hA := by
    have h := V.measurable_coeff k hA
    exact ⟨hπ h.1, fun t ↦ hle t _ ⟨_, h.2 t, rfl⟩⟩

/-- For an integrator with bracket `t`, the integral of `U²` for the bracket is the Lebesgue
integral. -/
theorem increasingIntegral_coe_eq {Ω : Type*} (U : ℝ≥0 → Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) :
    increasingIntegral U (fun t _ ↦ (t : ℝ)) t ω = ∫⁻ s in Set.Ioc 0 t, U s ω ∂lebesgueNNReal := by
  rw [increasingIntegral, Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal]

/-- For a continuous local martingale `W` with bracket `t`, the class `L(W)` consists of the
progressive processes `V` such that almost surely `∫_0^t V² ds < ∞` for every `t`. -/
theorem isMartingaleIntegrand_iff_of_isCovariation_coe {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {W V : ℝ≥0 → Ω → ℝ} (hW : IsContinuousLocalMartingale 𝓕 P W)
    (hWc : IsCovariation 𝓕 P W W fun t _ ↦ (t : ℝ)) :
    IsMartingaleIntegrand 𝓕 P W V ↔
      IsStronglyProgressive 𝓕 V ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by
  have hind : Indistinguishable P (fun (t : ℝ≥0) _ ↦ (t : ℝ)) (covariation 𝓕 P W W) := (isCovariation_covariation h𝓕 hW hW).2 _ hWc
  have key : ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (covariation 𝓕 P W W) t ω =
      ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal := by
    filter_upwards [hind] with ω hω t
    have h : (fun s ↦ covariation 𝓕 P W W s ω) = fun s : ℝ≥0 ↦ (s : ℝ) := funext fun s ↦ (hω s).symm
    rw [increasingIntegral, h, Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal]
  constructor
  · intro h
    refine ⟨h.isStronglyProgressive, ?_⟩
    filter_upwards [h.lt_top, key] with ω h1 h2 t
    exact h2 t ▸ h1 t
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    filter_upwards [h2, key] with ω h3 h4 t
    exact (h4 t).symm ▸ h3 t

/-- Convergence in measure to `0` is preserved by a measure preserving map. No measurability of the
variables is needed. -/
private lemma tendstoInMeasure_comp {P₀ : Measure Ω₀} {P' : Measure Ω'} (hπ : MeasurePreserving π P' P₀) {Z : ℕ → Ω₀ → ℝ≥0∞}
    (h : TendstoInMeasure P₀ Z atTop fun _ ↦ 0) : TendstoInMeasure P' (fun n ω ↦ Z n (π ω)) atTop fun _ ↦ 0 := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ ↦ zero_le) fun n ↦ ?_
  have h1 := Measure.le_map_apply (μ := P') hπ.measurable.aemeasurable {x | ε ≤ edist (Z n x) 0}
  rw [hπ.map_eq] at h1
  exact h1

/-- On a filtered space where `W` is a continuous local martingale with bracket `t`: if
`∫_0^t (U n - V)² ds → 0` almost surely, for every `t`, then the integrals of the processes `U n`
converge to that of `V`, in probability, uniformly on bounded intervals. -/
theorem tendstoInMeasure_integral_sub {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {W V J : ℝ≥0 → Ω → ℝ} {U I : ℕ → ℝ≥0 → Ω → ℝ}
    (hWc : IsCovariation 𝓕 P W W fun t _ ↦ (t : ℝ)) (hJ : IsStochasticIntegral 𝓕 P W V J)
    (hI : ∀ n, IsStochasticIntegral 𝓕 P W (U n) (I n))
    (hlim : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun n ↦ ∫⁻ s in Set.Ioc 0 t, ‖U n s ω - V s ω‖ₑ ^ 2 ∂lebesgueNNReal) atTop (𝓝 0)) (t : ℝ≥0) :
    TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ I n s ω - J s ω) t) atTop fun _ ↦ 0 := by
  have hD (n : ℕ) : IsStochasticIntegral 𝓕 P W (fun s ω ↦ U n s ω - V s ω) fun s ω ↦ I n s ω - J s ω := by
    have h := Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_linear_integrand h𝓕 (hI n) hJ 1 (-1)
    simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using h
  refine (Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_runningSup_integral_martingale_iff h𝓕 (M := fun _ ↦ W) hD
    (Q := fun _ t _ ↦ (t : ℝ)) (fun _ ↦ hWc) t).2 ?_
  refine Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_of_ae (fun n ↦ ?_) ?_
  · have hm : Measurable fun p : Ω × ℝ≥0 ↦ ‖U n p.2 p.1 - V p.2 p.1‖ₑ ^ 2 :=
      ((IsStronglyProgressive.measurable_uncurry (hD n).integrand.isStronglyProgressive).comp measurable_swap).enorm.pow_const 2
    have h : increasingIntegral (fun s ω ↦ ‖U n s ω - V s ω‖ₑ ^ 2) (fun t _ ↦ (t : ℝ)) t =
        fun ω ↦ ∫⁻ s in Set.Ioc 0 t, ‖U n s ω - V s ω‖ₑ ^ 2 ∂lebesgueNNReal := funext fun ω ↦ increasingIntegral_coe_eq _ t ω
    rw [h]
    exact (Measurable.lintegral_prod_right' hm).aemeasurable
  · filter_upwards [hlim] with ω hω
    simpa only [increasingIntegral_coe_eq] using hω t

/-- A stochastic integral `J₀ = ∫ V dW`, for a continuous local martingale `W` with bracket `t`, is
preserved by a measure preserving map `π` such that `π⁻¹ (𝓕₀ t) ⊆ 𝓕' t`, as soon as `W ∘ π` is a
continuous local martingale with bracket `t` for the filtration `𝓕'`: then
`J₀ ∘ π = ∫ (V ∘ π) d(W ∘ π)`. The map `π` need not be surjective, and `𝓕'` need not be a standard
extension. -/
theorem IsStochasticIntegral.comp_of_map {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [𝓕₀.IsRightContinuous] [𝓕'.IsRightContinuous] (h₀ : 𝓕₀.IsCompleteFor P₀) (h' : 𝓕'.IsCompleteFor P')
    (hπ : MeasurePreserving π P' P₀) (hle : ∀ t, (𝓕₀ t).comap π ≤ 𝓕' t) {W V J₀ : ℝ≥0 → Ω₀ → ℝ}
    (hWc : IsCovariation 𝓕₀ P₀ W W fun t _ ↦ (t : ℝ)) (hW' : IsContinuousLocalMartingale 𝓕' P' fun t ω ↦ W t (π ω))
    (hWc' : IsCovariation 𝓕' P' (fun t ω ↦ W t (π ω)) (fun t ω ↦ W t (π ω)) fun t _ ↦ (t : ℝ))
    (hJ : IsStochasticIntegral 𝓕₀ P₀ W V J₀) :
    IsStochasticIntegral 𝓕' P' (fun t ω ↦ W t (π ω)) (fun t ω ↦ V t (π ω)) fun t ω ↦ J₀ t (π ω) := by
  have hae {p : Ω₀ → Prop} (h : ∀ᵐ y ∂P₀, p y) : ∀ᵐ ω ∂P', p (π ω) := hπ.quasiMeasurePreserving.ae h
  have hVi := (isMartingaleIntegrand_iff_of_isCovariation_coe h₀ hJ.integrator hWc).1 hJ.integrand
  have hV' : IsMartingaleIntegrand 𝓕' P' (fun t ω ↦ W t (π ω)) fun t ω ↦ V t (π ω) :=
    (isMartingaleIntegrand_iff_of_isCovariation_coe h' hW' hWc').2
      ⟨isStronglyProgressive_comp_of_comap_le hle hVi.1, hae hVi.2⟩
  obtain ⟨K, hK, -⟩ := Kallenberg.exists_isStochasticIntegral h' hW' hV'
  obtain ⟨S, -, hS⟩ := Kallenberg.exists_isElementary_tendsto h₀
    (Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hJ.integrator) hWc
    ⟨W, fun _ _ ↦ 0, Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hJ.integrator, hJ.integrand,
      Kallenberg.Internal.BrownianCalculus.isVariationIntegrand_zero_of_stronglyProgressive hVi.1⟩
  have hS0 : ∀ᵐ ω ∂P₀, ∀ t : ℝ≥0,
      Tendsto (fun n ↦ ∫⁻ s in Set.Ioc 0 t, ‖(S n).toProcess s ω - V s ω‖ₑ ^ 2 ∂lebesgueNNReal) atTop (𝓝 0) := by
    filter_upwards [hS] with ω hω t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω t).1 (fun _ ↦ zero_le) fun n ↦ ?_
    rw [← increasingIntegral_coe_eq]
    exact le_self_add
  have h1 (t : ℝ≥0) := tendstoInMeasure_comp hπ (tendstoInMeasure_integral_sub h₀ hWc hJ
    (fun n ↦ Kallenberg.isStochasticIntegral_stepProcess h₀ hJ.integrator (S n)) hS0 t)
  have h2 (t : ℝ≥0) := tendstoInMeasure_integral_sub h' hWc' hK
    (fun n ↦ Kallenberg.isStochasticIntegral_stepProcess h' hW' (stepProcessComp hπ.measurable hle (S n))) (hae hS0) t
  have hind : Indistinguishable P' K fun t ω ↦ J₀ t (π ω) :=
    Kallenberg.Internal.StochasticCalculus.indistinguishable_of_runningSup_tendsto
      (Z := fun n t ω ↦ (S n).integral W t (π ω)) (fun k ↦ h2 k) (fun k ↦ h1 k)
  exact Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_congr h' hK (Indistinguishable.refl P' _) hind

end Pullback

/-! ### Images of Brownian motions -/

section Brownian

/-- Let `π : Ω → T` be measurable, `𝓡` a filtration on `T` with `π⁻¹ (𝓡 t) ⊆ 𝓕 t`, and `W` a process
on `T`, adapted to `𝓡`, such that `W ∘ π` is an `𝓕`-Brownian motion. Then `W` is a Brownian motion
for `𝓡` under the law of `π`, and also for the augmentation of `𝓡`, on the completed space. The
continuity of `W` is an assumption: it does not follow from that of `W ∘ π`, since the set of
continuous paths need not be measurable. -/
theorem isFiltrationBrownianVec_map {Ω T : Type*} {m : MeasurableSpace Ω} {mT : MeasurableSpace T} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {𝓡 : Filtration ℝ≥0 mT} {r : ℕ} {π : Ω → T} (hπ : Measurable π) (hle : ∀ t, (𝓡 t).comap π ≤ 𝓕 t)
    {W : ℝ≥0 → T → EuclideanSpace ℝ (Fin r)} (hW : Adapted 𝓡 W) (hc : ∀ᵐ y ∂P.map π, Continuous fun t ↦ W t y)
    (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ W t (π ω)) :
    IsFiltrationBrownianVec 𝓡 (P.map π) W ∧ IsFiltrationBrownianVec (𝓡.augmentation (P.map π)) (P.map π).completion W := by
  have hprob : IsProbabilityMeasure (P.map π) := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  have hWm (t : ℝ≥0) : Measurable (W t) := (hW t).mono (𝓡.le t) le_rfl
  have hWi (i : Fin r) (t : ℝ≥0) : Measurable fun y ↦ W t y i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).continuous.measurable.comp (hWm t)
  have h1 : IsFiltrationBrownianVec 𝓡 (P.map π) W := by
    refine ⟨⟨fun i ↦ ⟨⟨fun I ↦ ?_⟩, ?_⟩, ?_⟩, hW, fun s ↦ ?_⟩
    · have h := (hB.isBrownianVec.isBrownianReal i).toIsPreBrownianReal.hasLaw I
      have hm : Measurable fun y ↦ I.restrict (fun t ↦ W t y i) := measurable_pi_iff.2 fun t ↦ hWi i t
      refine ⟨hm.aemeasurable, ?_⟩
      rw [Measure.map_map hm hπ]
      exact h.map_eq
    · filter_upwards [hc] with y hy
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).continuous.comp hy
    · have hm (i : Fin r) : Measurable fun y (t : ℝ≥0) ↦ W t y i := measurable_pi_iff.2 fun t ↦ hWi i t
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S A hA
      have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hB.isBrownianVec.iIndepFun) S hA
      rw [Measure.map_apply hπ (Finset.measurableSet_biInter S fun i hi ↦ hm i (hA i hi))]
      rw [Finset.prod_congr rfl fun i hi ↦ Measure.map_apply hπ (hm i (hA i hi))]
      rw [Set.preimage_iInter₂]
      exact h
    · rw [Indep_iff]
      rintro _ A ⟨S, hS, rfl⟩ hA
      have hm : Measurable fun y (t : ℝ≥0) ↦ W (s + t) y - W s y := measurable_pi_iff.2 fun t ↦ (hWm _).sub (hWm _)
      rw [Measure.map_apply hπ ((hm hS).inter (𝓡.le s _ hA)), Measure.map_apply hπ (hm hS), Measure.map_apply hπ (𝓡.le s _ hA)]
      exact (Indep_iff _ _ _).1 (hB.hasIndepFutureIncrements.indep s) _ _ ⟨S, hS, rfl⟩ (hle s _ ⟨A, hA, rfl⟩)
  exact ⟨h1, Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_augmentation h1⟩

/-- A measurable map from a complete space is measure preserving for the completion of its law. -/
theorem measurePreserving_completion_map {Ω T : Type*} {m : MeasurableSpace Ω} {mT : MeasurableSpace T} {P : Measure Ω} (hP : P.IsComplete)
    {π : Ω → T} (hπ : Measurable π) :
    @MeasurePreserving Ω (NullMeasurableSpace T (P.map π)) m NullMeasurableSpace.instMeasurableSpace π P (P.map π).completion := by
  have hq : QuasiMeasurePreserving π P (P.map π) := ⟨hπ, Measure.AbsolutelyContinuous.rfl⟩
  have hm : @Measurable Ω (NullMeasurableSpace T (P.map π)) m NullMeasurableSpace.instMeasurableSpace π := fun A hA ↦
    (NullMeasurableSet.preimage (show @NullMeasurableSet T mT A (P.map π) from hA) hq).measurable_of_complete
  refine ⟨hm, Measure.ext fun A hA ↦ ?_⟩
  refine (Measure.map_apply hm hA).trans ?_
  exact (Measure.map_apply₀ hπ.aemeasurable (show @NullMeasurableSet T mT A (P.map π) from hA)).symm.trans
    (Measure.completion_apply (P.map π) A).symm

/-- If `𝓕` is right-continuous and complete and `π⁻¹ (𝓡 t) ⊆ 𝓕 t` for every `t`, then the same holds
for the augmentation of `𝓡` under the law of `π`. -/
theorem comap_augmentation_le {Ω T : Type*} {m : MeasurableSpace Ω} {mT : MeasurableSpace T} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} (hRC : 𝓕.IsRightContinuous) (h𝓕 : 𝓕.IsCompleteFor P) {𝓡 : Filtration ℝ≥0 mT} {π : Ω → T} (hπ : Measurable π)
    (hle : ∀ t, (𝓡 t).comap π ≤ 𝓕 t) (t : ℝ≥0) :
    MeasurableSpace.comap π (𝓡.augmentation (P.map π) t : MeasurableSpace T) ≤ 𝓕 t := by
  have hprob : IsProbabilityMeasure (P.map π) := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨S, hS, hAS⟩ := ((Kallenberg.augmentation_eq 𝓡 (P.map π) t).1 A).1 hA
  have h1 : MeasurableSet[𝓕 t] (π ⁻¹' S) := by
    have h2 : MeasurableSet[𝓕.rightCont t] (π ⁻¹' S) := by
      rw [Filtration.rightCont_eq]
      simp only [MeasurableSpace.measurableSet_iInf]
      exact fun u hu ↦ hle u _ ⟨S, hS u hu, rfl⟩
    exact hRC.RC t _ h2
  have h3 : π ⁻¹' A =ᵐ[P] π ⁻¹' S := (Measure.tendsto_ae_map hπ.aemeasurable).eventually hAS
  have h4 : π ⁻¹' A = (π ⁻¹' S \ (π ⁻¹' S \ π ⁻¹' A)) ∪ (π ⁻¹' A \ π ⁻¹' S) := by
    ext ω
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  rw [h4]
  exact (h1.diff (h𝓕.measurableSet_of_null t _ (ae_le_set.1 h3.symm.le))).union
    (h𝓕.measurableSet_of_null t _ (ae_le_set.1 h3.le))

/-- All Brownian motions in `ℝ^r` with continuous paths have the same law on the space of continuous
paths. -/
theorem map_brownian_path_eq {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {r : ℕ} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    {B' : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} (hBm : Measurable B) (hB : IsBrownianVec (fun t ω ↦ B ω t) P) (hBm' : Measurable B')
    (hB' : IsBrownianVec (fun t ω ↦ B' ω t) P') : P.map B = P'.map B' := by
  have h := Kallenberg.Internal.Brownian.map_path_eq_of_isBrownianVec (fun t ↦ (measurable_eval t).comp hBm) hB
    (fun t ↦ (measurable_eval t).comp hBm') hB'
  have hι : Measurable fun (x : C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (t : ℝ≥0) ↦ x t := measurable_pi_iff.2 fun t ↦ measurable_eval t
  refine Measure.ext fun A hA ↦ ?_
  have hA' : MeasurableSet[MeasurableSpace.comap (fun (x : C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (t : ℝ≥0) ↦ x t) inferInstance] A := by
    have h1 : (inferInstance : MeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin r))) ≤
        MeasurableSpace.comap (fun (x : C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (t : ℝ≥0) ↦ x t) inferInstance := by
      have h2 : @Measurable _ _ (MeasurableSpace.comap (fun (x : C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (t : ℝ≥0) ↦ x t) inferInstance)
          inferInstance (id : C(ℝ≥0, EuclideanSpace ℝ (Fin r)) → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) :=
        measurable_of_measurable_eval fun t ↦
          (measurable_pi_apply t).comp (comap_measurable _)
      exact fun S hS ↦ h2 hS
    exact h1 A hA
  obtain ⟨S, hS, rfl⟩ := hA'
  have h3 := congrArg (fun μ ↦ μ S) h
  simp only [Measure.map_apply (measurable_pi_iff.2 fun t ↦ (measurable_eval t).comp hBm') hS,
    Measure.map_apply (measurable_pi_iff.2 fun t ↦ (measurable_eval t).comp hBm) hS] at h3
  rw [Measure.map_apply hBm (hι hS), Measure.map_apply hBm' (hι hS)]
  exact h3.symm

/-- For an `𝓕`-Brownian motion `B` with continuous paths and a random element `ξ` measurable for
`𝓕 0`, the law of `(ξ, B)` is the product of the law of `ξ` and the law of `B`. -/
theorem map_initial_brownian_eq_prod {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {r : ℕ} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t)
    {ξ : Ω → S} (hξ : Measurable[𝓕 0] ξ) : P.map (fun ω ↦ (ξ ω, B ω)) = (P.map ξ).prod (P.map B) := by
  have hBm : Measurable B := ContinuousMap.measurable_iff_eval.2 fun t ↦ (hB.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl
  have hξm : Measurable ξ := hξ.mono (𝓕.le 0) le_rfl
  refine (indepFun_iff_map_prod_eq_prod_map_map hξm.aemeasurable hBm.aemeasurable).1 ?_
  let B₁ : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)) := fun ω ↦ B ω - ContinuousMap.const _ (B ω 0)
  have h0 : B₁ =ᵐ[P] B := by
    have h : ∀ᵐ ω ∂P, ∀ i, B ω 0 i = 0 := ae_all_iff.2 fun i ↦
      (Kallenberg.isBrownianReal_iff.1 (hB.isBrownianVec.isBrownianReal i)).1
    filter_upwards [h] with ω hω
    ext t i
    simp [B₁, hω i]
  have h1 : IndepFun B₁ ξ P := by
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (hB.hasIndepFutureIncrements.indep 0) hξ.comap_le) ?_
    refine Measurable.comap_le ?_
    refine measurable_of_measurable_eval fun t ↦ ?_
    have h2 := (measurable_pi_apply t).comp
      (comap_measurable fun ω (t : ℝ≥0) ↦ B ω (0 + t) - B ω 0)
    have h3 : (fun ω ↦ B₁ ω t) = fun ω ↦ B ω (0 + t) - B ω 0 := by
      funext ω
      simp [B₁]
    rw [h3]
    exact h2
  exact (h1.symm).congr EventuallyEq.rfl h0

end Brownian

/-! ### Solutions on the space of pairs of paths -/

section Canonical

/-- The filtration on the space `C(ℝ₊, ℝ^d) × C(ℝ₊, ℝ^r)` of the pairs `(x, w)` of paths, generated
by the evaluations of `x` and of `w` up to the time `t`. It is neither completed nor made
right-continuous. -/
def pathPairFiltration (d r : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)))) where
  seq t := MeasurableSpace.comap Prod.fst (evalFiltration (Fin d → ℝ) t) ⊔
    MeasurableSpace.comap Prod.snd (evalFiltration (EuclideanSpace ℝ (Fin r)) t)
  mono' _ _ hst := sup_le_sup (MeasurableSpace.comap_mono ((evalFiltration _).mono hst)) (MeasurableSpace.comap_mono ((evalFiltration _).mono hst))
  le' t := sup_le ((MeasurableSpace.comap_mono ((evalFiltration _).le t)).trans measurable_fst.comap_le)
    ((MeasurableSpace.comap_mono ((evalFiltration _).le t)).trans measurable_snd.comap_le)

/-- The two coordinate processes on the space of pairs of paths are adapted to `pathPairFiltration`.
-/
theorem adapted_pathPairFiltration (d r : ℕ) :
    Adapted (pathPairFiltration d r) (fun t y ↦ y.1 t) ∧ Adapted (pathPairFiltration d r) fun t y ↦ y.2 t := by
  refine ⟨fun t ↦ measurable_iff_comap_le.2 ?_, fun t ↦ measurable_iff_comap_le.2 ?_⟩
  · refine le_trans (le_of_eq ?_) ((MeasurableSpace.comap_mono (comap_eval_le t)).trans le_sup_left)
    rw [MeasurableSpace.comap_comp]
    rfl
  · refine le_trans (le_of_eq ?_) ((MeasurableSpace.comap_mono (comap_eval_le t)).trans le_sup_right)
    rw [MeasurableSpace.comap_comp]
    rfl

/-- If `X` and `B` are adapted to `𝓕`, the map `(X, B)` into the space of pairs of paths is
measurable from `𝓕 t` to the σ-field at `t` of `pathPairFiltration`. -/
theorem comap_pathPairFiltration_le {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {d r : ℕ} {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} (hX : Adapted 𝓕 fun t ω ↦ X ω t) (hB : Adapted 𝓕 fun t ω ↦ B ω t) (t : ℝ≥0) :
    (pathPairFiltration d r t).comap (fun ω ↦ (X ω, B ω)) ≤ 𝓕 t := by
  change (MeasurableSpace.comap Prod.fst (evalFiltration (Fin d → ℝ) t) ⊔
    MeasurableSpace.comap Prod.snd (evalFiltration (EuclideanSpace ℝ (Fin r)) t)).comap (fun ω ↦ (X ω, B ω)) ≤ 𝓕 t
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  exact sup_le (comap_evalFiltration_le hX t) (comap_evalFiltration_le hB t)

variable {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

private lemma isProgressiveFunctional_entry (hσ : IsProgressiveFunctional σ) (i : Fin d) (j : Fin r) :
    IsProgressiveFunctional fun t x ↦ σ t x i j :=
  hσ.apply (f := fun M : Matrix (Fin d) (Fin r) ℝ ↦ M i j) ((continuous_apply j).comp (continuous_apply i))

private lemma isProgressiveFunctional_coordinate (hb : IsProgressiveFunctional b) (i : Fin d) : IsProgressiveFunctional fun t x ↦ b t x i :=
  hb.apply (f := fun v : Fin d → ℝ ↦ v i) (continuous_apply i)

private lemma enorm_le_sum (s : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (i : Fin d) :
    ‖b s x i‖ₑ ≤ ∑ i, ∑ j, ‖σ s x i j‖ₑ ^ 2 + ∑ i, ‖b s x i‖ₑ :=
  (Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ ‖b s x i‖ₑ) (Finset.mem_univ i)).trans le_add_self

/-- The integral in condition (3) of [kallenberg2021], Chapter 32, is a measurable function of the
path. -/
private lemma measurable_lintegral_coefficients (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (t : ℝ≥0) :
    Measurable fun x : C(ℝ≥0, Fin d → ℝ) ↦
      ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖σ s x i j‖ₑ ^ 2 + ∑ i, ‖b s x i‖ₑ) ∂lebesgueNNReal := by
  have h1 (i : Fin d) (j : Fin r) : Measurable fun p : C(ℝ≥0, Fin d → ℝ) × ℝ≥0 ↦ σ p.2 p.1 i j :=
    (isProgressiveFunctional_entry hσ i j).stronglyMeasurable_uncurry.measurable.comp measurable_swap
  have h2 (i : Fin d) : Measurable fun p : C(ℝ≥0, Fin d → ℝ) × ℝ≥0 ↦ b p.2 p.1 i :=
    (isProgressiveFunctional_coordinate hb i).stronglyMeasurable_uncurry.measurable.comp measurable_swap
  have h3 : Measurable fun p : C(ℝ≥0, Fin d → ℝ) × ℝ≥0 ↦ ∑ i, ∑ j, ‖σ p.2 p.1 i j‖ₑ ^ 2 + ∑ i, ‖b p.2 p.1 i‖ₑ :=
    (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ (h1 i j).enorm.pow_const 2).add
      (Finset.measurable_sum _ fun i _ ↦ (h2 i).enorm)
  exact Measurable.lintegral_prod_right' h3

/-- The integral `∫_0^t b^i(s, x) ds` is a measurable function of the path `x`. -/
private lemma measurable_integral_coordinate (hb : IsProgressiveFunctional b) (i : Fin d) (t : ℝ≥0) :
    Measurable fun x : C(ℝ≥0, Fin d → ℝ) ↦ ∫ s in Set.Ioc 0 t, b s x i ∂lebesgueNNReal := by
  have h : StronglyMeasurable fun p : C(ℝ≥0, Fin d → ℝ) × ℝ≥0 ↦ b p.2 p.1 i :=
    (isProgressiveFunctional_coordinate hb i).stronglyMeasurable_uncurry.comp_measurable measurable_swap
  exact h.integral_prod_right'.measurable

/-- Step for [kallenberg2021], Chapter 32: whether `(X, B)` solves the equation `(σ, b)` depends
only on the law of `(X, B)`. Precisely, for a right-continuous and complete filtration `𝓕`, an
`𝓕`-Brownian motion `B` and an adapted continuous process `X`, the pair `(X, B)` is a solution iff
the pair of the coordinate processes is one on the space of pairs of paths, with the completed law
of `(X, B)` and the augmentation of the filtration of the evaluations. -/
theorem isSDESolution_iff_pathPair {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (hRC : 𝓕.IsRightContinuous) (h𝓕 : 𝓕.IsCompleteFor P)
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t)
    (hX : Adapted 𝓕 fun t ω ↦ X ω t) :
    IsSDESolution σ b 𝓕 P B X ↔
      IsSDESolution (Ω := NullMeasurableSpace (C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (P.map fun ω ↦ (X ω, B ω))) σ b
        ((pathPairFiltration d r).augmentation (P.map fun ω ↦ (X ω, B ω))) (P.map fun ω ↦ (X ω, B ω)).completion Prod.snd Prod.fst := by
  let T := C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))
  let π : Ω → T := fun ω ↦ (X ω, B ω)
  have hBa := hB.hasIndepFutureIncrements.adapted
  have hπ : Measurable π := (ContinuousMap.measurable_iff_eval.2 fun t ↦ (hX t).mono (𝓕.le t) le_rfl).prodMk
    (ContinuousMap.measurable_iff_eval.2 fun t ↦ (hBa t).mono (𝓕.le t) le_rfl)
  let Q : Measure T := P.map π
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  have hQc : IsProbabilityMeasure Q.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion Q
  let 𝓖 := (pathPairFiltration d r).augmentation Q
  obtain ⟨⟨hRC𝓖, h𝓖, hle𝓖⟩, -⟩ := Kallenberg.augmentation_isLeast (pathPairFiltration d r) Q
  have hle := comap_pathPairFiltration_le hX hBa
  have hW : IsFiltrationBrownianVec 𝓖 Q.completion fun t (y : T) ↦ y.2 t :=
    (isFiltrationBrownianVec_map hπ hle (W := fun t (y : T) ↦ y.2 t) (adapted_pathPairFiltration d r).2
      (ae_of_all _ fun y ↦ y.2.continuous) hB).2
  have hXT : Adapted 𝓖 fun t (y : T) ↦ y.1 t := fun t A hA ↦ hle𝓖 t _ ((adapted_pathPairFiltration d r).1 t hA)
  have hmp := measurePreserving_completion_map h𝓕.isComplete hπ
  have hle' := comap_augmentation_le hRC h𝓕 hπ hle
  have hc := Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hB
  have hcT := Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓖 hW
  have hc2 (j : Fin r) : IsCovariation 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ B ω t j) fun t _ ↦ (t : ℝ) := by
    simpa only [ite_true] using hc.2 j j
  have hcT2 (j : Fin r) : IsCovariation 𝓖 Q.completion (fun t (y : T) ↦ y.2 t j) (fun t (y : T) ↦ y.2 t j) fun t _ ↦ (t : ℝ) := by
    have h := hcT.2 j j
    simp only [ite_true] at h
    exact h
  have pull (i : Fin d) (j : Fin r) {J₀ : ℝ≥0 → T → ℝ}
      (h : IsStochasticIntegral 𝓖 Q.completion (fun t (y : T) ↦ y.2 t j) (fun t (y : T) ↦ σ t y.1 i j) J₀) :
      IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ σ t (X ω) i j) fun t ω ↦ J₀ t (π ω) :=
    IsStochasticIntegral.comp_of_map h𝓖 h𝓕 hmp hle' (hcT2 j) (hc.1 j) (hc2 j) h
  refine (isSDESolution_iff hσ hb).trans (Iff.trans ?_ (@isSDESolution_iff _ _ Q.completion hQc 𝓖 _ _ _ _ _ hσ hb _).symm)
  constructor
  · rintro ⟨-, -, -, -, hInt, J, hJ, hEq⟩
    have hIntQ : ∀ᵐ y : T ∂Q.completion, ∀ t : ℝ≥0,
        ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖σ s y.1 i j‖ₑ ^ 2 + ∑ i, ‖b s y.1 i‖ₑ) ∂lebesgueNNReal < ∞ := by
      have h1 : ∀ᵐ y : T ∂Q, ∀ n : ℕ,
          ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), (∑ i, ∑ j, ‖σ s y.1 i j‖ₑ ^ 2 + ∑ i, ‖b s y.1 i‖ₑ) ∂lebesgueNNReal < ∞ := by
        refine ae_all_iff.2 fun n ↦ (ae_map_iff hπ.aemeasurable (measurableSet_lt
          ((measurable_lintegral_coefficients hσ hb n).comp measurable_fst) measurable_const)).2 ?_
        filter_upwards [hInt] with ω hω using hω n
      have h2 : ∀ᵐ y : T ∂Q, ∀ t : ℝ≥0,
          ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖σ s y.1 i j‖ₑ ^ 2 + ∑ i, ‖b s y.1 i‖ₑ) ∂lebesgueNNReal < ∞ := by
        filter_upwards [h1] with y hy t
        obtain ⟨n, hn⟩ := exists_nat_ge t
        exact (lintegral_mono_set (Set.Ioc_subset_Ioc_right hn)).trans_lt (hy n)
      exact h2
    have hJ₀ (i : Fin d) (j : Fin r) : ∃ J₀ : ℝ≥0 → T → ℝ,
        IsStochasticIntegral 𝓖 Q.completion (fun t (y : T) ↦ y.2 t j) (fun t (y : T) ↦ σ t y.1 i j) J₀ ∧
          ∀ y, (Continuous fun t ↦ J₀ t y) ∧ J₀ 0 y = 0 := by
      refine Kallenberg.exists_isStochasticIntegral h𝓖 (hcT.1 j)
        ((isMartingaleIntegrand_iff_of_isCovariation_coe h𝓖 (hcT.1 j) (hcT2 j)).2 ⟨?_, ?_⟩)
      · exact isStronglyProgressive_comp_of_isProgressiveFunctional (isProgressiveFunctional_entry hσ i j) hXT
      · filter_upwards [hIntQ] with y hy t
        exact (lintegral_mono fun s ↦ enorm_sq_entry_le_sum σ b s _ i j).trans_lt (hy t)
    choose J₀ hJ₀ hJ₀c using hJ₀
    refine ⟨hRC𝓖, h𝓖, hW, hXT, hIntQ, J₀, hJ₀, ?_⟩
    have huniq : ∀ᵐ ω ∂P, ∀ i j t, J i j t ω = J₀ i j t (π ω) :=
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ Kallenberg.isStochasticIntegral_unique h𝓕 (hJ i j) (pull i j (hJ₀ i j))
    have hfix (t : ℝ≥0) (i : Fin d) : ∀ᵐ y : T ∂Q.completion,
        y.1 t i = y.1 0 i + ∑ j, J₀ i j t y + ∫ s in Set.Ioc 0 t, b s y.1 i ∂lebesgueNNReal := by
      have hfst : @Measurable (NullMeasurableSpace T Q) C(ℝ≥0, Fin d → ℝ) NullMeasurableSpace.instMeasurableSpace _ Prod.fst :=
        ContinuousMap.measurable_iff_eval.2 fun s ↦ (hXT s).mono (𝓖.le s) le_rfl
      have hev (s : ℝ≥0) : Measurable fun x : C(ℝ≥0, Fin d → ℝ) ↦ x s i := (measurable_pi_apply i).comp (measurable_eval s)
      have hJm (j : Fin r) : @Measurable (NullMeasurableSpace T Q) ℝ NullMeasurableSpace.instMeasurableSpace _ (J₀ i j t) :=
        ((hJ₀ i j).isContinuousLocalMartingale.stronglyAdapted t).measurable.mono (𝓖.le t) le_rfl
      have hset : @MeasurableSet (NullMeasurableSpace T Q) NullMeasurableSpace.instMeasurableSpace
          {y : T | y.1 t i = y.1 0 i + ∑ j, J₀ i j t y + ∫ s in Set.Ioc 0 t, b s y.1 i ∂lebesgueNNReal} :=
        measurableSet_eq_fun ((hev t).comp hfst) ((((hev 0).comp hfst).add (Finset.measurable_sum _ fun j _ ↦ hJm j)).add
          ((measurable_integral_coordinate hb i t).comp hfst))
      have h1 : ∀ᵐ y ∂(@Measure.map Ω (NullMeasurableSpace T Q) m NullMeasurableSpace.instMeasurableSpace π P),
          y ∈ {y : T | y.1 t i = y.1 0 i + ∑ j, J₀ i j t y + ∫ s in Set.Ioc 0 t, b s y.1 i ∂lebesgueNNReal} := by
        refine (ae_map_iff hmp.measurable.aemeasurable hset).2 ?_
        filter_upwards [hEq, huniq] with ω h2 h3
        have h4 := h2 t i
        simp only [h3] at h4
        exact h4
      rw [hmp.map_eq] at h1
      exact h1
    obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    have hall : ∀ᵐ y : T ∂Q.completion, ∀ i, ∀ t ∈ D,
        y.1 t i = y.1 0 i + ∑ j, J₀ i j t y + ∫ s in Set.Ioc 0 t, b s y.1 i ∂lebesgueNNReal :=
      ae_all_iff.2 fun i ↦ (ae_ball_iff hDc).2 fun t _ ↦ hfix t i
    filter_upwards [hall, hIntQ] with y h1 h2 t i
    have hbm : Measurable fun s ↦ b s (Prod.fst y) i :=
      (isProgressiveFunctional_coordinate hb i).stronglyMeasurable_uncurry.measurable.comp (measurable_id.prodMk measurable_const)
    have hbi (t : ℝ≥0) : IntegrableOn (fun s ↦ b s (Prod.fst y) i) (Set.Ioc 0 t) lebesgueNNReal :=
      ⟨hbm.aestronglyMeasurable, (lintegral_mono fun s ↦ enorm_le_sum (σ := σ) (b := b) s _ i).trans_lt (h2 t)⟩
    have hl : Continuous fun t ↦ (Prod.fst y : C(ℝ≥0, Fin d → ℝ)) t i := (continuous_apply i).comp (ContinuousMap.continuous _)
    have hr : Continuous fun t ↦ (Prod.fst y : C(ℝ≥0, Fin d → ℝ)) 0 i + ∑ j, J₀ i j t y +
        ∫ s in Set.Ioc 0 t, b s (Prod.fst y) i ∂lebesgueNNReal :=
      (continuous_const.add (continuous_finsetSum _ fun j _ ↦ (hJ₀c i j y).1)).add (continuous_integral_Ioc hbi)
    exact congrFun (hl.ext_on hD hr fun t ht ↦ h1 i t ht) t
  · rintro ⟨-, -, -, -, hInt, J, hJ, hEq⟩
    exact ⟨hRC, h𝓕, hB, hX, hmp.quasiMeasurePreserving.ae hInt, fun i j t ω ↦ J i j t (π ω), fun i j ↦ pull i j (hJ i j),
      hmp.quasiMeasurePreserving.ae hEq⟩

/-- Step for [kallenberg2021], Chapter 32: being a solution depends only on the joint law. If
`(X, B)` solves the equation `(σ, b)` and `(X', B')` has the same law, where `B'` is a Brownian
motion for a right-continuous and complete filtration `𝓕'` and `X'` is adapted to `𝓕'`, then
`(X', B')` solves the equation for `𝓕'`. -/
theorem IsSDESolution.of_map_eq {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓕 : Filtration ℝ≥0 m} {𝓕' : Filtration ℝ≥0 m'} (hσ : IsProgressiveFunctional σ)
    (hb : IsProgressiveFunctional b) {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    {B' : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X' : Ω' → C(ℝ≥0, Fin d → ℝ)} (h : IsSDESolution σ b 𝓕 P B X)
    (hRC' : 𝓕'.IsRightContinuous) (h𝓕' : 𝓕'.IsCompleteFor P') (hB' : IsFiltrationBrownianVec 𝓕' P' fun t ω ↦ B' ω t)
    (hX' : Adapted 𝓕' fun t ω ↦ X' ω t) (hlaw : P'.map (fun ω ↦ (X' ω, B' ω)) = P.map fun ω ↦ (X ω, B ω)) :
    IsSDESolution σ b 𝓕' P' B' X' := by
  have h1 := (isSDESolution_iff_pathPair hσ hb h.isRightContinuous h.isCompleteFor h.isFiltrationBrownianVec h.adapted).1 h
  refine (isSDESolution_iff_pathPair hσ hb hRC' h𝓕' hB' hX').2 ?_
  rw [hlaw]
  exact h1

/-- Check of `IsWeakSolutionLaw`: the sample space of a weak solution may be taken in `Type`. The
law of a solution on any sample space is the law of a solution on such a space. -/
theorem isWeakSolutionLaw_of_isSDESolution {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : IsSDESolution σ b 𝓕 P B X) : IsWeakSolutionLaw σ b (P.map X) := by
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 fun t ↦ (hX.adapted t).mono (𝓕.le t) le_rfl
  have hBm : Measurable B := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (hX.isFiltrationBrownianVec.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl
  have hQ : IsProbabilityMeasure (P.map fun ω ↦ (X ω, B ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hXm.prodMk hBm).aemeasurable).2 inferInstance
  refine ⟨_, _, _, _, _, _, Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion _,
    (isSDESolution_iff_pathPair hσ hb hX.isRightContinuous hX.isCompleteFor hX.isFiltrationBrownianVec hX.adapted).1 hX, ?_⟩
  refine (Kallenberg.Internal.BrownianCalculus.map_completion_eq _ measurable_fst.aemeasurable).trans ?_
  rw [Measure.map_map measurable_fst (hXm.prodMk hBm)]
  rfl

end Canonical

end Kallenberg.Internal.StochasticEquations
