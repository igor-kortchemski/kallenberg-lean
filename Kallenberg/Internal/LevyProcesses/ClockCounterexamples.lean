/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.Discounted.Examples
public import Kallenberg.Internal.Compensator.TimeProcesses
public import Kallenberg.Internal.Compensator.JumpDecomposition
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
public import Kallenberg.Internal.PointProcesses.CompensatorFromIncrements
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.Renewal.FutureMeasures
public import Kallenberg.Internal.LevyProcesses.LebesgueTime
public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.LevyProcesses.PathProcessChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.LevyProcesses.CompensatorClock

/-! # Two counterexamples: a bounded clock, and the inverse clock

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.RandomTimeChange`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- Reassembling the time coordinate and the unique mark recovers a marked measure. -/
private lemma map_unit_fst (μ : Measure (ℝ≥0 × Unit)) :
    (μ.fst).map (fun t : ℝ≥0 ↦ (t, ())) = μ := by
  let g : ℝ≥0 → ℝ≥0 × Unit := fun t ↦ (t, ())
  have hg : Measurable g := measurable_id.prodMk measurable_const
  change (μ.map Prod.fst).map g = μ
  rw [Measure.map_map hg measurable_fst]
  have hfun : g ∘ Prod.fst = id := by
    funext p
    rcases p with ⟨t, u⟩
    cases u
    rfl
  rw [hfun, Measure.map_id]

/-- The mass of an interval for the time projection of a marked measure. -/
private lemma fst_apply_Ioc {μ : Measure (ℝ≥0 × Unit)} (t : ℝ≥0) :
    μ.fst (Set.Ioc 0 t) = μ (Set.Ioc 0 t ×ˢ Set.univ) := by
  change (μ.map Prod.fst) (Set.Ioc 0 t) = _
  rw [Measure.map_apply measurable_fst measurableSet_Ioc]
  congr 1
  ext p
  simp

/-- The total mass of a measure without an atom at zero is the supremum of its masses on `(0, t]`.
-/
private lemma measure_univ_eq_iSup_Ioc {μ : Measure ℝ≥0} (h0 : μ {0} = 0) :
    μ Set.univ = ⨆ t : ℝ≥0, μ (Set.Ioc 0 t) := by
  have hmono : Monotone (fun t : ℝ≥0 ↦ Set.Ioc 0 t) := fun _ _ hst ↦
    Set.Ioc_subset_Ioc_right hst
  have hUnion : (⋃ t : ℝ≥0, Set.Ioc 0 t) = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨t, hxt, -⟩
      exact hxt
    · intro hx
      exact ⟨x, hx, le_rfl⟩
  have hm := hmono.measure_iUnion (μ := μ)
  rw [hUnion] at hm
  have huniv : (Set.univ : Set ℝ≥0) = {0} ∪ Set.Ioi 0 := by
    ext x
    by_cases hx : x = 0
    · subst x
      simp
    · simp only [Set.mem_univ, true_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
      exact Or.inr (pos_iff_ne_zero.mpr hx)
  have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioi 0) :=
    Set.disjoint_left.2 fun x hx0 hxI ↦ by
      rw [Set.mem_singleton_iff] at hx0
      subst x
      exact (lt_irrefl 0 hxI)
  rw [huniv, measure_union hdisj measurableSet_Ioi, h0, zero_add]
  exact hm

/-- The positive-time modification of the identity on the exponential probability space. -/
private noncomputable def exponentialTime (x : ℝ) : ℝ≥0 :=
  if 0 < x then x.toNNReal else 1

/-- The modified exponential time is measurable and everywhere positive. -/
private lemma measurable_exponentialTime : Measurable exponentialTime := by
  classical
  exact Measurable.ite measurableSet_Ioi measurable_real_toNNReal measurable_const

/-- Positivity of the modified exponential time. -/
private lemma exponentialTime_pos (x : ℝ) : 0 < exponentialTime x := by
  unfold exponentialTime
  split_ifs with hx
  · exact Real.toNNReal_pos.mpr hx
  · exact zero_lt_one

/-- The modified exponential time has the standard exponential law. -/
private lemma map_exponentialTime :
    (expMeasure 1).map (fun x ↦ (exponentialTime x : ℝ)) = expMeasure 1 := by
  have hzero : expMeasure 1 (Set.Iic 0) = 0 := by
    rw [← ofReal_cdf (expMeasure 1) 0, cdf_expMeasure_eq one_pos 0]
    simp
  have hpos : ∀ᵐ x ∂(expMeasure 1), 0 < x := by
    apply ae_iff.2
    have hset : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by
      ext x
      simp
    rwa [hset]
  have heq : (fun x ↦ (exponentialTime x : ℝ)) =ᵐ[expMeasure 1] id := by
    filter_upwards [hpos] with x hx
    simp [exponentialTime, hx, Real.toNNReal_of_nonneg hx.le]
  calc
    (expMeasure 1).map (fun x ↦ (exponentialTime x : ℝ)) =
        (expMeasure 1).map id := Measure.map_congr heq
    _ = expMeasure 1 := Measure.map_id

/-- A nonnegative multiple of half-line Lebesgue measure is finite on bounded sets. -/
private lemma isBoundedlyFinite_smul_lebesgue (c : ℝ≥0) :
    (c • lebesgueNNReal).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hB hBb
  rw [Metric.isBounded_iff_subset_ball (0 : ℝ≥0)] at hBb
  obtain ⟨r, hr⟩ := hBb
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have hBsub : B ⊆ Set.Iic (n : ℝ≥0) := by
    intro x hx
    have hxr : (x : ℝ) < r := by
      have h := hr hx
      rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
        abs_of_nonneg x.coe_nonneg] at h
      exact h
    exact NNReal.coe_le_coe.mp (le_of_lt (lt_of_lt_of_le hxr hn))
  have hIic : lebesgueNNReal (Set.Iic (n : ℝ≥0)) < ∞ :=
    (Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic _).trans_lt ENNReal.coe_lt_top
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact lt_of_le_of_lt (by
      have hmono : lebesgueNNReal B ≤ lebesgueNNReal (Set.Iic (n : ℝ≥0)) := measure_mono hBsub
      exact mul_le_mul_right hmono (c : ℝ≥0∞)) (ENNReal.mul_lt_top ENNReal.coe_lt_top hIic)

/-- The path measure of a linear increasing path is a multiple of Lebesgue measure. -/
private lemma pathMeasure_const_mul (c : ℝ≥0) :
    pathMeasure (fun t : ℝ≥0 ↦ (c : ℝ) * (t : ℝ)) = c • lebesgueNNReal := by
  rw [Kallenberg.Internal.StochasticCalculus.pathMeasure_const_mul NNReal.coe_mono
    (fun _ ↦ NNReal.continuous_coe.continuousWithinAt) c.coe_nonneg,
    Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal, ENNReal.ofReal_coe_nnreal]
  rfl

/-- A law persists under completion of the underlying probability space. -/
private lemma hasLaw_completion {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {μ : Measure β} {f : Ω → β} (h : HasLaw f μ P) :
    @HasLaw (NullMeasurableSpace Ω P) β NullMeasurableSpace.instMeasurableSpace _ f μ
      P.completion := by
  exact ⟨Kallenberg.Internal.BrownianCalculus.aemeasurable_completion h.aemeasurable, (Kallenberg.Internal.BrownianCalculus.map_completion_eq P h.aemeasurable).trans h.map_eq⟩

/-- The real image of a multiple of half-line Lebesgue measure. -/
private lemma map_coe_smul_lebesgue (c : ℝ≥0) :
    (c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ) =
      (c : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ)) := by
  rw [Measure.map_smul _ measurable_coe_nnreal_real.aemeasurable, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_map_coe,
    ENNReal.smul_def]

/-- Shifting a multiple of Lebesgue measure on `[0, ∞)` by a nonnegative time. -/
private lemma futureFrom_smul_lebesgue {c : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t) :
    (c • volume.restrict (Set.Ici (0 : ℝ))).futureFrom t = c • lebesgueNNReal := by
  apply Measure.ext
  intro B hB
  have hBimg : MeasurableSet ((fun x : ℝ≥0 ↦ (x : ℝ) + t) '' B) :=
    (Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_add_const t).measurableSet_image.mpr hB
  rw [(Kallenberg.Internal.Renewal.futureFrom_apply _ t hB).1, Measure.smul_apply, smul_eq_mul,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hBimg]
  have hsub : (fun x : ℝ≥0 ↦ (x : ℝ) + t) '' B ⊆ Set.Ici (0 : ℝ) := by
    rintro y ⟨x, -, rfl⟩
    exact Set.mem_Ici.mpr (by have := x.coe_nonneg; linarith)
  rw [Set.inter_eq_left.mpr hsub]
  congr 1
  calc
    volume ((fun x : ℝ≥0 ↦ (x : ℝ) + t) '' B) =
        (volume : Measure ℝ).futureFrom t B :=
      (Kallenberg.Internal.Renewal.futureFrom_apply volume t hB).1.symm
    _ = lebesgueNNReal B := by rw [Kallenberg.Internal.Renewal.futureFrom_volume t]

/-- The real image of a multiple of half-line Lebesgue measure is stationary. -/
private lemma futureFrom_map_coe_smul (c t : ℝ≥0) :
    (((c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ)).futureFrom (t : ℝ)) =
      c • lebesgueNNReal := by
  rw [map_coe_smul_lebesgue, futureFrom_smul_lebesgue t.coe_nonneg, ← ENNReal.smul_def]

/-- A time shift of a half-line Poisson process is Poisson with the same intensity. -/
private lemma isPoissonProcess_futureFrom {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : Ω → Measure ℝ≥0} {c : ℝ≥0}
    (hpois : IsPoissonProcess ξ (c • lebesgueNNReal) P) (t : ℝ≥0) :
    IsPoissonProcess (fun ω ↦ ((ξ ω).map ((↑) : ℝ≥0 → ℝ)).futureFrom (t : ℝ))
      (c • lebesgueNNReal) P := by
  have mapSigmaFinite : SigmaFinite ((c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ)) :=
    Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real.sigmaFinite_map
  have hreal : IsPoissonProcess (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ))
      ((c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ)) P :=
    Kallenberg.Internal.PointProcesses.isPoissonProcess_map_of_measurable measurable_coe_nnreal_real hpois
  refine ⟨(Kallenberg.Internal.Renewal.measurable_futureFrom (t : ℝ)).comp hreal.measurable,
    inferInstance, ?_, ?_⟩
  · intro B hB hfin
    let A : Set ℝ := (fun x : ℝ≥0 ↦ (x : ℝ) + (t : ℝ)) '' B
    have hA : MeasurableSet A :=
      (Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_add_const (t : ℝ)).measurableSet_image.mpr hB
    have hμA : ((c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ)) A =
        (c • lebesgueNNReal) B := by
      rw [← (Kallenberg.Internal.Renewal.futureFrom_apply _ (t : ℝ) hB).1,
        futureFrom_map_coe_smul]
    have hfinA : ((c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ)) A ≠ ∞ := by
      rw [hμA]
      exact hfin
    have hl := hreal.hasLaw_apply A hA hfinA
    simpa only [Kallenberg.Internal.Renewal.futureFrom_apply_eq_image, hμA] using hl
  · intro n B hB hfin hdisj
    let A : Fin n → Set ℝ := fun i ↦ (fun x : ℝ≥0 ↦ (x : ℝ) + (t : ℝ)) '' B i
    have hA : ∀ i, MeasurableSet (A i) := fun i ↦
      (Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_add_const (t : ℝ)).measurableSet_image.mpr
        (hB i)
    have hμA : ∀ i, ((c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ)) (A i) =
        (c • lebesgueNNReal) (B i) := by
      intro i
      rw [← (Kallenberg.Internal.Renewal.futureFrom_apply _ (t : ℝ) (hB i)).1,
        futureFrom_map_coe_smul]
    have hfinA : ∀ i, ((c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ)) (A i) ≠ ∞ := by
      intro i
      rw [hμA]
      exact hfin i
    have hdA : Pairwise (Function.onFun Disjoint A) := by
      intro i j hij
      exact Set.disjoint_image_of_injective
        (Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_add_const (t : ℝ)).injective
        (hdisj hij)
    simpa only [Kallenberg.Internal.Renewal.futureFrom_apply_eq_image] using
      hreal.iIndepFun_apply n A hA hfinA hdA

/-- A half-line Poisson process is stationary on the half-line. -/
private lemma isStationaryOnHalfLine_of_isPoissonProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} {c : ℝ≥0}
    (hpois : IsPoissonProcess ξ (c • lebesgueNNReal) P) :
    IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P := by
  intro t
  exact Kallenberg.Internal.PointProcesses.identDistrib_of_isPoissonProcess
    (isPoissonProcess_futureFrom hpois t) (isPoissonProcess_futureFrom hpois 0)

/-- [kallenberg2021], after Theorem 15.15, the claim can fail for a compensator of finite total
mass. There is a simple, quasi-left-continuous point process, with a compensator of finite total
mass, whose image under the clock of the compensator is not a unit rate Poisson process. An example
is one point at an exponential time. -/
theorem exists_not_isPoissonProcess_map_clock :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (ξ ξh : Ω → Measure ℝ≥0),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsTimeCompensator 𝓕 P ξ ξh ∧
        (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ∧ IsQuasiLeftContinuousMeasure 𝓕 P ξ ∧ (∀ᵐ ω ∂P, ξh ω Set.univ < ∞) ∧
          ¬ IsPoissonProcess (fun ω ↦ (ξ ω).map (Measure.clock (ξh ω))) lebesgueNNReal P := by
  classical
  let P : Measure ℝ := expMeasure 1
  have exponentialProbability : IsProbabilityMeasure P := isProbabilityMeasure_expMeasure one_pos
  have exponentialCompletionProbability : IsProbabilityMeasure P.completion :=
    ⟨by change P Set.univ = 1; simp⟩
  let instCompletionSpace : MeasurableSpace (NullMeasurableSpace ℝ P) :=
    NullMeasurableSpace.instMeasurableSpace
  let T : ℝ → ℝ≥0 := exponentialTime
  have hT : Measurable T := measurable_exponentialTime
  have hTpos : ∀ ω, 0 < T ω := exponentialTime_pos
  have hTlaw : P.map (fun ω ↦ (T ω : ℝ)) = expMeasure 1 := map_exponentialTime
  let ξM : ℝ → Measure (ℝ≥0 × Unit) :=
    singlePointMeasure (fun ω ↦ (T ω : WithTop ℝ≥0)) (fun _ ↦ ())
  let 𝓕₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) :=
    Filtration.ofRandomMeasure ξM (measurable_singlePointMeasure hT.withTop_coe measurable_const)
  obtain ⟨η, ζ, hcomp, hζ, hformula⟩ :=
    Kallenberg.Internal.Discounted.exists_isDiscountedCompensator_exponential hT hTpos hTlaw
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace ℝ P)) := 𝓕₀.augmentation P
  let ξ : NullMeasurableSpace ℝ P → Measure ℝ≥0 := fun ω ↦ (ξM ω).fst
  let ξh : NullMeasurableSpace ℝ P → Measure ℝ≥0 := fun ω ↦ (η ω).fst
  have hξmap : (fun ω ↦ (ξ ω).map (fun t : ℝ≥0 ↦ (t, ()))) = ξM := by
    funext ω
    exact map_unit_fst (ξM ω)
  have hηmap : (fun ω ↦ (ξh ω).map (fun t : ℝ≥0 ↦ (t, ()))) = η := by
    funext ω
    exact map_unit_fst (η ω)
  have htriple : IsTimeRandomMeasure ξ ∧ IsTimeRandomMeasure ξh ∧
      IsCompensator 𝓕 P.completion (massProcess ξ) (massProcess ξh) := by
    apply (Kallenberg.Internal.Compensator.isTimeRandomMeasure_iff_unit ξ ξh).2.2.mpr
    rw [hξmap, hηmap]
    dsimp only [𝓕, 𝓕₀, ξM, instCompletionSpace]
    exact hcomp
  have htc : IsTimeCompensator 𝓕 P.completion ξ ξh := ⟨htriple.1, htriple.2.1, htriple.2.2⟩
  have hright : 𝓕.IsRightContinuous := (Kallenberg.Internal.Martingale.augmentation_isLeast 𝓕₀ P).1.1
  have hcomplete : 𝓕.IsCompleteFor P.completion := (Kallenberg.Internal.Martingale.augmentation_isLeast 𝓕₀ P).1.2.1
  have hadaptM : Adapted 𝓕 (markProcess ξM Set.univ) :=
    Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hcomp Set.univ
      MeasurableSet.univ Set.finite_univ.isBounded
  have hmass : massProcess ξ = markProcess ξM Set.univ :=
    (Kallenberg.Internal.Compensator.isTimeRandomMeasure_iff_unit (𝓕 := 𝓕) (P := P.completion) ξ ξh).2.1.trans
      (congrArg (fun ν ↦ markProcess ν Set.univ) hξmap)
  have hadapt : Adapted 𝓕 (massProcess ξ) := by
    rw [hmass]
    exact hadaptM
  have hξhformula : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ξh ω (Set.Ioc 0 t) = (min t (T ω) : ℝ≥0) := by
    filter_upwards [hformula] with ω hω
    intro t
    rw [fst_apply_Ioc, (hω t).1]
  have hcont : ∀ᵐ ω ∂P.completion, Continuous fun t ↦ massProcess ξh t ω := by
    filter_upwards [hξhformula] with ω hω
    have heq : (fun t ↦ massProcess ξh t ω) = fun t ↦ ((min t (T ω) : ℝ≥0) : ℝ) := by
      funext t
      rw [massProcess, hω t]
      rfl
    rw [heq]
    exact NNReal.continuous_coe.comp (continuous_id.min continuous_const)
  have hql : IsQuasiLeftContinuousMeasure 𝓕 P.completion ξ :=
    (Kallenberg.Internal.Compensator.isCompensator_diffuse_part_and_iff hcomplete htc.source hadapt
      htc.isTimeRandomMeasure htc.isCompensator).2.mpr hcont
  have hmass_univ : ∀ᵐ ω ∂P.completion, ξh ω Set.univ = (T ω : ℝ≥0∞) := by
    filter_upwards [hξhformula] with ω hω
    rw [measure_univ_eq_iSup_Ioc (htc.isTimeRandomMeasure.measure_zero ω)]
    simp_rw [hω]
    apply le_antisymm
    · exact iSup_le fun t ↦ ENNReal.coe_le_coe.mpr (min_le_right t (T ω))
    · exact le_iSup_of_le (T ω) (by simp)
  have hfinite : ∀ᵐ ω ∂P.completion, ξh ω Set.univ < ∞ := by
    filter_upwards [hmass_univ] with ω hω
    rw [hω]
    exact ENNReal.coe_lt_top
  have hsimple : ∀ᵐ ω ∂P.completion, (ξ ω).IsSimplePointMeasure := by
    apply ae_of_all
    intro ω
    have hξdirac : ξ ω = Measure.dirac (T ω) := by
      change (ξM ω).map Prod.fst = _
      unfold ξM singlePointMeasure
      rw [ite_eq_right WithTop.coe_ne_top]
      simp only [WithTop.untopD_coe, Measure.map_dirac]
    rw [hξdirac]
    refine ⟨?_, ?_⟩
    · intro B hB _
      refine ⟨if T ω ∈ B then 1 else 0, ?_⟩
      rw [Measure.dirac_apply' _ hB]
      by_cases h : T ω ∈ B <;> simp [Set.indicator, h]
    · intro s
      rw [Measure.dirac_apply' _ (measurableSet_singleton s)]
      by_cases h : T ω = s
      · subst s
        simp
      · simp [Set.indicator, h]
  have htotal : ∀ᵐ ω ∂P.completion,
      ((ξ ω).map (Measure.clock (ξh ω))) Set.univ = 1 := by
    apply ae_of_all
    intro ω
    have hclock : Measurable (Measure.clock (ξh ω)) :=
      measurable_clock (htc.isTimeRandomMeasure.isBoundedlyFinite ω)
    rw [Measure.map_apply hclock MeasurableSet.univ]
    have hξdirac : ξ ω = Measure.dirac (T ω) := by
      change (ξM ω).map Prod.fst = _
      unfold ξM singlePointMeasure
      rw [ite_eq_right WithTop.coe_ne_top]
      simp only [WithTop.untopD_coe, Measure.map_dirac]
    rw [hξdirac]
    simp
  have hnot : ¬ IsPoissonProcess (fun ω ↦ (ξ ω).map (Measure.clock (ξh ω)))
      lebesgueNNReal P.completion := by
    intro hpois
    have hpois' : IsPoissonProcess (fun ω ↦ (ξ ω).map (Measure.clock (ξh ω)))
        ((1 : ℝ≥0) • lebesgueNNReal) P.completion := by simpa using hpois
    have hlaw := Kallenberg.Internal.JumpProcess.hasLaw_Ico_of_isPoissonProcess (c := (1 : ℝ≥0)) hpois' 0 1
    have htwo : P.completion {ω | ((ξ ω).map (Measure.clock (ξh ω))) (Set.Ico 0 1) = 2} =
        ((poissonMeasure (1 * (1 - 0))).map fun n : ℕ ↦ (n : ℝ≥0∞)) {2} :=
      hlaw.measure_eq (p := fun x ↦ x = 2) (by simp)
    have hzero : P.completion {ω | ((ξ ω).map (Measure.clock (ξh ω))) (Set.Ico 0 1) = 2} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [htotal] with ω hω
      intro heq
      have hle : ((ξ ω).map (Measure.clock (ξh ω))) (Set.Ico 0 1) ≤ 1 := by
        calc
          _ ≤ ((ξ ω).map (Measure.clock (ξh ω))) Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := hω
      rw [heq] at hle
      norm_num at hle
    have hpre : (fun n : ℕ ↦ (n : ℝ≥0∞)) ⁻¹' ({2} : Set ℝ≥0∞) = {2} := by
      ext n
      change (n : ℝ≥0∞) = 2 ↔ n = 2
      constructor
      · intro h
        exact_mod_cast h
      · intro h
        subst n
        rfl
    have hpos : 0 < ((poissonMeasure (1 * (1 - 0))).map fun n : ℕ ↦ (n : ℝ≥0∞)) {2} := by
      rw [Measure.map_apply measurable_from_nat (measurableSet_singleton 2), hpre,
        poissonMeasure_singleton]
      apply ENNReal.ofReal_pos.mpr
      norm_num
      positivity
    rw [← htwo, hzero] at hpos
    exact (lt_irrefl 0 hpos)
  exact ⟨NullMeasurableSpace ℝ P, inferInstance, P.completion, 𝓕, ξ, ξh,
    inferInstance, hright, hcomplete, htc, hsimple, hql, hfinite, hnot⟩

/-- [kallenberg2021], Corollary 15.16, the reading with the inverse clocks does not hold, already
for one process: there is a simple, quasi-left-continuous point process, with a compensator of
infinite total mass, whose image under the inverse clock is not a unit rate Poisson process. For a
Poisson process of rate `2` the inverse clock is `t / 2`, and the image has rate `4`. -/
theorem exists_not_isPoissonProcess_map_inverseClock :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (ξ ξh : Ω → Measure ℝ≥0),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsTimeCompensator 𝓕 P ξ ξh ∧
        (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ∧ IsQuasiLeftContinuousMeasure 𝓕 P ξ ∧ (∀ᵐ ω ∂P, ξh ω Set.univ = ∞) ∧
          ¬ IsPoissonProcess (fun ω ↦ (ξ ω).map (Measure.inverseClock (ξh ω))) lebesgueNNReal P := by
  classical
  obtain ⟨Ω, mΩ, P, ξ₀, hP, hpois⟩ :=
    Kallenberg.Internal.InfinitelyDivisible.exists_isPoissonProcess ((2 : ℝ≥0) • lebesgueNNReal)
  have poissonProbability : IsProbabilityMeasure P := hP
  have poissonCompletionProbability : IsProbabilityMeasure P.completion :=
    ⟨by change P Set.univ = 1; simp⟩
  let instCompletionSpace : MeasurableSpace (NullMeasurableSpace Ω P) :=
    NullMeasurableSpace.instMeasurableSpace
  have intensityBounded : ((2 : ℝ≥0) • lebesgueNNReal).IsBoundedlyFinite :=
    isBoundedlyFinite_smul_lebesgue 2
  have hpoint : IsPointProcess ξ₀ P := Kallenberg.Internal.PointProcesses.isPointProcess_of_isPoissonProcess hpois
  have hsimple₀ : ∀ᵐ ω ∂P, (ξ₀ ω).IsSimplePointMeasure :=
    Kallenberg.Internal.JumpProcess.ae_isSimplePointMeasure_of_isPoissonProcess hpois
  have hst : IsStationaryOnHalfLine (fun ω ↦ (ξ₀ ω).map ((↑) : ℝ≥0 → ℝ)) P :=
    isStationaryOnHalfLine_of_isPoissonProcess hpois
  obtain ⟨c, hcomp₀⟩ := Kallenberg.Internal.PointProcesses.isCompensator_of_isPoissonProcess
    hpoint hsimple₀ hst ⟨2, hpois⟩
  let ξ : Ω → Measure ℝ≥0 := Kallenberg.Internal.PointProcesses.goodVersion ξ₀
  let ξ' : NullMeasurableSpace Ω P → Measure ℝ≥0 := ξ
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) :=
    (Filtration.ofTimeMeasure ξ₀ hpoint.measurable).augmentation P
  let ξh : NullMeasurableSpace Ω P → Measure ℝ≥0 :=
    fun _ ↦ pathMeasure (fun t : ℝ≥0 ↦ (c : ℝ) * (t : ℝ))
  have hright : 𝓕.IsRightContinuous := (Kallenberg.Internal.Martingale.augmentation_isLeast _ P).1.1
  have hcomplete : 𝓕.IsCompleteFor P.completion := (Kallenberg.Internal.Martingale.augmentation_isLeast _ P).1.2.1
  have h0 : ∀ᵐ ω ∂P, ξ₀ ω {0} = 0 :=
    Kallenberg.Internal.PointProcesses.ae_measure_singleton_zero_of_bind hpoint.measurable 0
      (Kallenberg.Internal.PointProcesses.bind_singleton_eq_zero_of_isStationaryOnHalfLine
        hpoint.toIsRandomMeasure hst 0)
  have hξξ₀ : ∀ᵐ ω ∂P, ξ ω = ξ₀ ω :=
    Kallenberg.Internal.PointProcesses.goodVersion_eq_ae hpoint hsimple₀ h0
  have hξξ₀' : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ξ' ω = ξ₀ ω := hξξ₀
  have hξmeas' : Measurable ξ' :=
    (Kallenberg.Internal.PointProcesses.goodVersion_measurable hpoint.measurable).nullMeasurable.measurable'
  have hξtime : IsTimeRandomMeasure ξ' := {
    measurable := hξmeas'
    measure_zero := Kallenberg.Internal.PointProcesses.goodVersion_zero_at_zero ξ₀
    isBoundedlyFinite := fun ω ↦
      (Kallenberg.Internal.PointProcesses.goodVersion_isTimeRandomMeasure hpoint.measurable).isBoundedlyFinite ω }
  have hadapt : Adapted 𝓕 (massProcess ξ') :=
    Kallenberg.Internal.PointProcesses.massProcess_adapted_of_ae_eq hpoint.measurable hξξ₀
  have hXeq : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t : ℝ≥0,
      massProcess ξ' t ω = massProcess ξ₀ t ω := by
    filter_upwards [hξξ₀'] with ω hω t
    simp [massProcess, hω]
  have hXrc : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      IsRightContinuous fun t ↦ massProcess ξ' t ω :=
    ae_of_all _ fun ω ↦ Kallenberg.Internal.PointProcesses.rightContinuous_Ioc_toReal_of_isBoundedlyFinite
      (hξtime.isBoundedlyFinite ω)
  have hcomp : IsCompensator 𝓕 P.completion (massProcess ξ')
      (fun t (_ : NullMeasurableSpace Ω P) ↦ (c : ℝ) * (t : ℝ)) :=
    Kallenberg.Internal.PointProcesses.isCompensator_of_ae_eq hcomplete hcomp₀ hXeq hXrc
  have hAinc : IsIncreasingProcess 𝓕 (fun t (_ : NullMeasurableSpace Ω P) ↦ (c : ℝ) * (t : ℝ)) :=
    Kallenberg.Internal.PointProcesses.isIncreasingProcess_const_mul_time 𝓕 c
  have hξhtime_mass : IsTimeRandomMeasure ξh ∧ massProcess ξh =
      (fun (t : ℝ≥0) (_ : NullMeasurableSpace Ω P) ↦ (c : ℝ) * (t : ℝ)) := by
    exact (Kallenberg.Internal.Compensator.isTimeRandomMeasure_pathMeasure_and_massProcess).1 _ hAinc
  have htc : IsTimeCompensator 𝓕 P.completion ξ' ξh :=
    ⟨hξtime, hξhtime_mass.1, by
      rw [hξhtime_mass.2]
      exact hcomp⟩
  have hmean_comp : ∫ ω : NullMeasurableSpace Ω P, massProcess ξ' 1 ω ∂P.completion = (c : ℝ) := by
    have hmean := Kallenberg.Internal.PointProcesses.integral_exp_leftLim_eq_of_isCompensator
      hright hcomplete hξtime hadapt c hcomp 0 le_rfl 0 1 zero_le Set.univ MeasurableSet.univ
    simpa [massProcess, measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc] using hmean
  have hlaw_one : HasLaw (fun ω : NullMeasurableSpace Ω P ↦ ξ' ω (Set.Ioc 0 1))
      ((poissonMeasure (2 * (1 - 0))).map fun n : ℕ ↦ (n : ℝ≥0∞)) P.completion := by
    have hl := hasLaw_completion
      (Kallenberg.Internal.JumpProcess.hasLaw_Ioc_of_isPoissonProcess (c := (2 : ℝ≥0)) hpois 0 1)
    exact hl.congr (hξξ₀'.mono fun ω hω ↦ by simp [hω])
  have hlin_one : ∫⁻ ω : NullMeasurableSpace Ω P, ξ' ω (Set.Ioc 0 1) ∂P.completion =
      (2 : ℝ≥0∞) := by
    have hl := hlaw_one.lintegral_comp aemeasurable_id
    simpa using hl.trans (Kallenberg.Internal.PointProcesses.lintegral_map_poissonMeasure (2 * (1 - 0)))
  have hmean_pois : ∫ ω : NullMeasurableSpace Ω P, massProcess ξ' 1 ω ∂P.completion = (2 : ℝ) := by
    have hmeas : Measurable (massProcess ξ' 1) :=
      ENNReal.measurable_toReal.comp ((Measure.measurable_coe measurableSet_Ioc).comp hξmeas')
    change (∫ ω : NullMeasurableSpace Ω P, (ξ' ω (Set.Ioc 0 1)).toReal ∂P.completion) = 2
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω ↦ ENNReal.toReal_nonneg) hmeas.aestronglyMeasurable]
    have hof : ∀ ω : NullMeasurableSpace Ω P,
        ENNReal.ofReal ((ξ' ω (Set.Ioc 0 1)).toReal) = ξ' ω (Set.Ioc 0 1) := by
      intro ω
      exact ENNReal.ofReal_toReal
        ((hξtime.isBoundedlyFinite ω).measure_lt_top_of_isBounded
          (Metric.isBounded_Ioc 0 1)).ne
    rw [lintegral_congr hof]
    simpa using congrArg ENNReal.toReal hlin_one
  have hc : c = 2 := by
    have hreal : (c : ℝ) = (2 : ℝ) := by rw [← hmean_comp, hmean_pois]
    exact_mod_cast hreal
  subst c
  have hsimple : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, (ξ' ω).IsSimplePointMeasure :=
    ae_of_all _ fun ω ↦ Kallenberg.Internal.PointProcesses.goodVersion_isSimplePointMeasure ξ₀ ω
  have hcont : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      Continuous fun t ↦ massProcess ξh t ω := by
    apply ae_of_all
    intro ω
    rw [show (fun t ↦ massProcess ξh t ω) =
      (fun t : ℝ≥0 ↦ (2 : ℝ) * (t : ℝ)) from by
        funext t
        exact congrFun (congrFun hξhtime_mass.2 t) ω]
    exact continuous_const.mul NNReal.continuous_coe
  have hql : IsQuasiLeftContinuousMeasure 𝓕 P.completion ξ' :=
    (Kallenberg.Internal.Compensator.isCompensator_diffuse_part_and_iff hcomplete htc.source hadapt
      htc.isTimeRandomMeasure htc.isCompensator).2.mpr hcont
  have pathMeasure_two : pathMeasure (fun t : ℝ≥0 ↦ (2 : ℝ) * (t : ℝ)) =
      (2 : ℝ≥0) • lebesgueNNReal := pathMeasure_const_mul 2
  have hunbounded : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ξh ω Set.univ = ∞ := by
    apply ae_of_all
    intro ω
    change pathMeasure (fun t : ℝ≥0 ↦ (2 : ℝ) * (t : ℝ)) Set.univ = ∞
    rw [pathMeasure_two, Measure.smul_apply, lebesgueNNReal_univ, ENNReal.smul_def,
      smul_eq_mul]
    simp
  have hlaw_two : HasLaw (fun ω : NullMeasurableSpace Ω P ↦ ξ' ω (Set.Ico 0 2))
      ((poissonMeasure (2 * (2 - 0))).map fun n : ℕ ↦ (n : ℝ≥0∞)) P.completion := by
    have hl := hasLaw_completion
      (Kallenberg.Internal.JumpProcess.hasLaw_Ico_of_isPoissonProcess (c := (2 : ℝ≥0)) hpois 0 2)
    exact hl.congr (hξξ₀'.mono fun ω hω ↦ by simp [hω])
  have hmapCount : ∀ ω : NullMeasurableSpace Ω P,
      ((ξ' ω).map (Measure.inverseClock (ξh ω))) (Set.Ico 0 1) = ξ' ω (Set.Ico 0 2) := by
    intro ω
    have hinv : Measure.inverseClock (ξh ω) = fun t : ℝ≥0 ↦ t / 2 := by
      funext t
      change Measure.inverseClock (pathMeasure (fun t : ℝ≥0 ↦ (2 : ℝ) * (t : ℝ))) t = t / 2
      rw [pathMeasure_two]
      exact (clock_and_inverseClock_smul_lebesgue (by norm_num) t).2
    have hmeasdiv : Measurable (fun t : ℝ≥0 ↦ t / 2) := measurable_id.div_const 2
    rw [hinv, Measure.map_apply hmeasdiv measurableSet_Ico]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Ico, zero_le, true_and]
    constructor
    · intro hx
      have hx' := (div_lt_iff₀ (show 0 < (2 : ℝ≥0) by norm_num)).1 hx
      simpa using hx'
    · intro hx
      exact (div_lt_iff₀ (show 0 < (2 : ℝ≥0) by norm_num)).2 (by simpa using hx)
  have hmappedLaw : HasLaw (fun ω : NullMeasurableSpace Ω P ↦
      ((ξ' ω).map (Measure.inverseClock (ξh ω))) (Set.Ico 0 1))
      ((poissonMeasure (2 * (2 - 0))).map fun n : ℕ ↦ (n : ℝ≥0∞)) P.completion :=
    hlaw_two.congr (ae_of_all _ hmapCount)
  have hnot : ¬ IsPoissonProcess (fun ω ↦ (ξ' ω).map (Measure.inverseClock (ξh ω)))
      lebesgueNNReal P.completion := by
    intro hp
    have hp' : IsPoissonProcess (fun ω ↦ (ξ' ω).map (Measure.inverseClock (ξh ω)))
        ((1 : ℝ≥0) • lebesgueNNReal) P.completion := by simpa using hp
    have hunitLaw := Kallenberg.Internal.JumpProcess.hasLaw_Ico_of_isPoissonProcess (c := (1 : ℝ≥0)) hp' 0 1
    have heq := hmappedLaw.map_eq.symm.trans hunitLaw.map_eq
    have heq0 := congrArg (fun μ : Measure ℝ≥0∞ ↦ μ {0}) heq
    have hpre0 : (fun n : ℕ ↦ (n : ℝ≥0∞)) ⁻¹' ({0} : Set ℝ≥0∞) = {0} := by
      ext n
      change (n : ℝ≥0∞) = 0 ↔ n = 0
      constructor
      · intro h
        exact_mod_cast h
      · intro h
        subst n
        norm_num
    rw [Measure.map_apply measurable_from_nat (measurableSet_singleton 0),
      Measure.map_apply measurable_from_nat (measurableSet_singleton 0)] at heq0
    simp only [hpre0, poissonMeasure_singleton] at heq0
    have hexp : Real.exp (-(4 : ℝ)) = Real.exp (-(1 : ℝ)) := by
      apply (ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _) (Real.exp_nonneg _)).1
      norm_num at heq0 ⊢
      exact heq0
    have harg := Real.exp_injective hexp
    norm_num at harg
  exact ⟨NullMeasurableSpace Ω P, inferInstance, P.completion, 𝓕, ξ', ξh,
    inferInstance, hright, hcomplete, htc, hsimple, hql, hunbounded, hnot⟩

end Kallenberg.Internal.LevyProcesses
