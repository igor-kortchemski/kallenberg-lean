/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.DynkinPath
public import Kallenberg.Internal.Feller.GoodPath
public import Kallenberg.Internal.Feller.DynkinFormula
public import Kallenberg.Internal.Feller.MartingaleJumps
public import Kallenberg.Internal.Feller.SemigroupUniqueness
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Compensator.JumpDecomposition
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Martingale.ContinuousTime
public import Kallenberg.Internal.Measure.Groups
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Auxiliary results ([kallenberg2021], 17.29: predictable times and continuity)

Lemmas for the proofs of the statements of `Kallenberg.Feller.QuasiLeft`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace (OnePoint S)] in
/-- The completed Feller filtration is the usual augmentation of the right-continuous Feller
filtration. -/
private lemma completedFellerFiltration_eq_augmentation (P : Measure (FellerPath S)) :
    completedFellerFiltration (S := S) P = (fellerFiltration S).augmentation P := by
  have : (fellerFiltration S).IsRightContinuous := by
    unfold fellerFiltration Filtration.pathRightCont
    infer_instance
  rw [completedFellerFiltration, Filtration.augmentation,
    Filtration.IsRightContinuous.eq (𝓕 := fellerFiltration S)]

/-- The completed Feller filtration is right-continuous. -/
private local instance instIsRightContinuousCompletedFellerFiltration (P : Measure (FellerPath S))
    [IsProbabilityMeasure P] : (completedFellerFiltration (S := S) P).IsRightContinuous := by
  rw [completedFellerFiltration_eq_augmentation]
  exact (augmentation_isLeast (fellerFiltration S) P).1.1

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace (OnePoint S)] in
/-- The completed Feller filtration is complete for the completed measure. -/
private lemma completedFellerFiltration_isCompleteFor (P : Measure (FellerPath S))
    [IsProbabilityMeasure P] :
    (completedFellerFiltration (S := S) P).IsCompleteFor P.completion := by
  rw [completedFellerFiltration_eq_augmentation]
  exact (augmentation_isLeast (fellerFiltration S) P).1.2.1

/-- The completion of a probability measure is a probability measure. -/
private local instance instIsProbabilityMeasureCompletion (P : Measure (FellerPath S))
    [IsProbabilityMeasure P] : IsProbabilityMeasure P.completion :=
  ⟨by change P Set.univ = 1; exact measure_univ⟩

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- Evaluations of a continuous compactly supported function along the left limit of a canonical
Feller path are measurable for the completed Feller filtration. -/
private lemma measurable_completedFellerFiltration_leftLim_comp (P : Measure (FellerPath S))
    (f : C₀(S, ℝ)) (t : ℝ≥0) :
    Measurable[completedFellerFiltration (S := S) P t]
      fun x : FellerPath S ↦ f.toOnePoint (Function.leftLim x.1 t) := by
  let u : ℕ → ℝ≥0 := fun n ↦ t * ((n : ℝ≥0) / ((n : ℝ≥0) + 1))
  have hu_le (n : ℕ) : u n ≤ t := by
    have hratio : (n : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_right (by positivity)
    simpa [u] using mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ≥0) ≤ t)
  have hu_lt {n : ℕ} (ht : 0 < t) : u n < t := by
    have hratio : (n : ℝ≥0) / ((n : ℝ≥0) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      exact lt_add_one _
    simpa [u] using mul_lt_mul_of_pos_left hratio ht
  have hu_tend : Tendsto u atTop (𝓝 t) := by
    have h := (tendsto_natCast_div_add_atTop (1 : ℝ≥0)).const_mul t
    simpa [u, mul_one] using h
  have hmeas (n : ℕ) :
      Measurable[completedFellerFiltration (S := S) P t]
        fun x : FellerPath S ↦ f.toOnePoint (x.1 (u n)) := by
    have h1 : Measurable[fellerFiltration S t] fun x : FellerPath S ↦ x.1 (u n) :=
      (adapted_eval (S := S)).measurable_le (hu_le n)
    have h2 : Measurable[fellerFiltration S t]
        fun x : FellerPath S ↦ f.toOnePoint (x.1 (u n)) :=
      f.toOnePoint.continuous.measurable.comp h1
    exact h2.mono (P.le_completionWithin (fellerFiltration S t) ((fellerFiltration S).le t)) le_rfl
  refine @measurable_of_tendsto_metrizable (NullMeasurableSpace (FellerPath S) P) ℝ
    (completedFellerFiltration (S := S) P t) inferInstance inferInstance inferInstance inferInstance
    (fun n x => f.toOnePoint (x.1 (u n)))
    (fun x => f.toOnePoint (Function.leftLim x.1 t)) hmeas (tendsto_pi_nhds.2 fun x => ?_)
  by_cases ht : t = 0
  · subst ht
    have hleft : Function.leftLim x.1 0 = x.1 0 :=
      leftLim_eq_of_isBot (by intro b; exact bot_le)
    have hconst : (fun n : ℕ ↦ f.toOnePoint (x.1 (u n))) =
        fun _ ↦ f.toOnePoint (x.1 0) := by
      funext n
      simp [u]
    rw [hconst, hleft]
    exact tendsto_const_nhds
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    have hxt : Tendsto (fun n : ℕ ↦ x.1 (u n)) atTop (𝓝 (Function.leftLim x.1 t)) :=
      (x.2.isCadlag.tendsto_nhdsLT_leftLim t).comp
        (tendsto_nhdsWithin_iff.2 ⟨hu_tend, Filter.Eventually.of_forall fun n => hu_lt htpos⟩)
    exact (f.toOnePoint.continuous.tendsto _).comp hxt

omit [SecondCountableTopology S] in
/-- The process obtained by evaluating `f` at the left limit of a canonical Feller path is
strongly predictable for the completed filtration. -/
private lemma isStronglyPredictable_leftLim_comp (P : Measure (FellerPath S))
    (f : C₀(S, ℝ)) :
    IsStronglyPredictable (completedFellerFiltration (S := S) P)
      (fun t x ↦ f.toOnePoint (Function.leftLim x.1 t)) := by
  refine isStronglyPredictable_of_isLeftContinuous ?_ ?_
  · intro t
    exact (measurable_completedFellerFiltration_leftLim_comp P f t).stronglyMeasurable
  · intro x t
    have hcont : ContinuousWithinAt (fun s : ℝ≥0 ↦ Function.leftLim x.1 s) (Set.Iic t) t :=
      continuousWithinAt_leftLim_Iic (x.2.isCadlag.tendsto_nhdsLT_leftLim t)
    have hcont' : ContinuousWithinAt (fun s : ℝ≥0 ↦ Function.leftLim x.1 s) (Set.Iio t) t :=
      hcont.mono Set.Iio_subset_Iic_self
    change Tendsto (fun s : ℝ≥0 ↦ f.toOnePoint (Function.leftLim x.1 s)) (𝓝[Set.Iio t] t)
      (𝓝 (f.toOnePoint (Function.leftLim x.1 t)))
    exact (f.toOnePoint.continuous.tendsto (Function.leftLim x.1 t)).comp hcont'

/-- A product of measurable spaces is monotone in both factors. -/
private lemma measurableSpace_prod_mono {α β : Type*} {m₁ m₁' : MeasurableSpace α}
    {m₂ m₂' : MeasurableSpace β} (h₁ : m₁ ≤ m₁') (h₂ : m₂ ≤ m₂') :
    m₁.prod m₂ ≤ m₁'.prod m₂' := by
  rw [MeasurableSpace.prod, MeasurableSpace.prod]
  exact sup_le_sup (MeasurableSpace.comap_mono h₁) (MeasurableSpace.comap_mono h₂)

/-- For an optional time of the completed Feller filtration, `f(X_τ)`, with value `0` at infinity,
is measurable for the completed ambient σ-field. -/
private lemma measurable_stoppedValueWithTop_toOnePoint_completed (P : Measure (FellerPath S))
    (f : C₀(S, ℝ)) {τ : NullMeasurableSpace (FellerPath S) P → WithTop ℝ≥0}
    (hτ : IsStoppingTime (completedFellerFiltration (S := S) P) τ) :
    Measurable (α := NullMeasurableSpace (FellerPath S) P)
      (stoppedValueWithTop
        (fun t (y : NullMeasurableSpace (FellerPath S) P) ↦ f.toOnePoint (y.1 t))
        (fun _ ↦ 0) τ) := by
  classical
  have hfin : Measurable (α := NullMeasurableSpace (FellerPath S) P)
      fun y : NullMeasurableSpace (FellerPath S) P ↦ (τ y).untopD 0 :=
    measurable_untopD_of_isStoppingTime hτ
  have hm_le : (inferInstance : MeasurableSpace (FellerPath S)) ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace (FellerPath S) P)) := by
    intro A hA
    exact hA.nullMeasurableSet
  have hprod_le :
      (MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0)
          (inferInstance : MeasurableSpace (FellerPath S))) ≤
        MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0)
          (inferInstance : MeasurableSpace (NullMeasurableSpace (FellerPath S) P)) :=
    measurableSpace_prod_mono le_rfl hm_le
  have heval_orig : Measurable fun p : ℝ≥0 × FellerPath S ↦ f.toOnePoint (p.2.1 p.1) :=
    f.toOnePoint.continuous.measurable.comp measurable_eval_and_fellerShift.1
  have heval :
      Measurable fun p : ℝ≥0 × NullMeasurableSpace (FellerPath S) P ↦ f.toOnePoint (p.2.1 p.1) :=
    heval_orig.mono hprod_le le_rfl
  have hpair : Measurable (α := NullMeasurableSpace (FellerPath S) P)
      fun y : NullMeasurableSpace (FellerPath S) P ↦ ((τ y).untopD 0, y) :=
    hfin.prodMk measurable_id
  have hfinite : Measurable (α := NullMeasurableSpace (FellerPath S) P)
      fun y : NullMeasurableSpace (FellerPath S) P ↦
        f.toOnePoint (y.1 ((τ y).untopD 0)) :=
    heval.comp hpair
  have htop : MeasurableSet[(inferInstance : MeasurableSpace (NullMeasurableSpace (FellerPath S) P))]
      {y : NullMeasurableSpace (FellerPath S) P | τ y = ⊤} := by
    have hset : {y : NullMeasurableSpace (FellerPath S) P | τ y = ⊤} =
        Set.iInter (fun n : ℕ => {y : NullMeasurableSpace (FellerPath S) P |
          (((n : ℝ≥0) : WithTop ℝ≥0)) < τ y}) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h n
        rw [show τ y = ⊤ from h]
        exact WithTop.coe_lt_top _
      · intro h
        by_contra hne
        cases hτy : τ y with
        | top => exact hne hτy
        | coe t =>
          obtain ⟨n, hn⟩ := exists_nat_ge t
          have hnlt := h n
          rw [hτy] at hnlt
          exact (not_lt_of_ge (WithTop.coe_le_coe.2 hn)) hnlt
    rw [hset]
    refine MeasurableSet.iInter fun n => ?_
    have hset' : {y : NullMeasurableSpace (FellerPath S) P |
          (((n : ℝ≥0) : WithTop ℝ≥0)) < τ y} =
        {y : NullMeasurableSpace (FellerPath S) P |
          τ y ≤ (((n : ℝ≥0) : WithTop ℝ≥0))}ᶜ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      exact lt_iff_not_ge
    rw [hset']
    exact ((completedFellerFiltration (S := S) P).le (n : ℝ≥0) _
      (hτ (n : ℝ≥0))).compl
  have hEq : stoppedValueWithTop
        (fun t (y : NullMeasurableSpace (FellerPath S) P) ↦ f.toOnePoint (y.1 t))
        (fun _ ↦ 0) τ =
      fun y : NullMeasurableSpace (FellerPath S) P ↦
        if τ y = ⊤ then (0 : ℝ) else f.toOnePoint (y.1 ((τ y).untopD 0)) := by
    funext y
    unfold stoppedValueWithTop
    cases hτy : τ y with
    | top => simp
    | coe t =>
      simp only [WithTop.map_coe, WithTop.untopD_coe, WithTop.coe_ne_top, ite_false]
  rw [hEq]
  exact Measurable.ite htop measurable_const hfinite

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The stopped value `f(X_τ)` is bounded by the norm of `f`. -/
private lemma abs_stoppedValueWithTop_toOnePoint_le (f : C₀(S, ℝ))
    (τ : FellerPath S → WithTop ℝ≥0) (y : FellerPath S) :
    |stoppedValueWithTop (fun t (y : FellerPath S) ↦ f.toOnePoint (y.1 t)) (fun _ ↦ 0) τ y| ≤ ‖f‖ := by
  unfold stoppedValueWithTop
  cases τ y with
  | top => simp
  | coe v => exact abs_toOnePoint_le f _

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- A stopped value of a bounded real process is bounded by the same constant. -/
private lemma abs_stoppedValueWithTop_le {X : ℝ≥0 → FellerPath S → ℝ} {C : ℝ}
    (hX : ∀ t y, |X t y| ≤ C) (τ : FellerPath S → WithTop ℝ≥0) (y : FellerPath S) :
    |stoppedValueWithTop X (fun _ ↦ 0) τ y| ≤ C := by
  unfold stoppedValueWithTop
  cases τ y with
  | top => simpa [stoppedValueWithTop] using le_trans (abs_nonneg (X 0 y)) (hX 0 y)
  | coe v => exact hX v y

/-- For an optional time of the completed Feller filtration and a probability measure, `f(X_τ)` is
integrable. -/
private lemma integrable_stoppedValueWithTop_toOnePoint_completed (P : Measure (FellerPath S))
    [IsProbabilityMeasure P] (f : C₀(S, ℝ)) {τ : NullMeasurableSpace (FellerPath S) P → WithTop ℝ≥0}
    (hτ : IsStoppingTime (completedFellerFiltration (S := S) P) τ) :
    Integrable (α := NullMeasurableSpace (FellerPath S) P)
      (stoppedValueWithTop
        (fun t (y : NullMeasurableSpace (FellerPath S) P) ↦ f.toOnePoint (y.1 t))
        (fun _ ↦ 0) τ) P.completion :=
  Integrable.of_bound
    (measurable_stoppedValueWithTop_toOnePoint_completed P f hτ).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun y ↦ abs_stoppedValueWithTop_toOnePoint_le f τ y)

/-- A Dynkin martingale stopped at a deterministic time `n` is a martingale for the completed Feller
filtration. -/
private lemma martingale_dynkinProcess_min_completed (hQ : IsFellerFamily T Q)
    (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    (f : (semigroupGenerator T).domain) (n : ℕ) :
    Martingale (m0 := (inferInstance : MeasurableSpace (NullMeasurableSpace (FellerPath S) (ν.bind Q))))
      (fun t (x : FellerPath S) ↦ dynkinProcess T f x.1 (min t (n : ℝ≥0)))
      (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion := by
  let P : Measure (FellerPath S) := ν.bind Q
  have hP : IsProbabilityMeasure P := (isFellerProcess_canonical hQ ν).1
  have hX : IsFellerProcess T (fun t (x : FellerPath S) ↦ x.1 t) (fellerFiltration S) P :=
    (isFellerProcess_canonical hQ ν).2.2
  let M : ℝ≥0 → FellerPath S → ℝ := fun t x ↦ dynkinProcess T f x.1 t
  have hM : Martingale M (fellerFiltration S) P :=
    martingale_dynkinProcess hX (fun x ↦ x.2.isCadlag.isRightContinuous) f
  let τc : FellerPath S → WithTop ℝ≥0 := fun _ ↦ (n : ℝ≥0)
  have hτc : IsStoppingTime (fellerFiltration S) τc := isStoppingTime_const _ _
  have hcount : (Set.range τc).Countable := by
    refine Set.Subsingleton.countable ?_
    rintro z₁ ⟨x₁, rfl⟩ z₂ ⟨x₂, rfl⟩
    rfl
  have hMstop : Martingale (stoppedProcess M τc) (fellerFiltration S) P :=
    Kallenberg.martingale_stoppedProcess hM hτc hcount
  have hstop_eq : stoppedProcess M τc =
      fun t (x : FellerPath S) ↦ M (min t (n : ℝ≥0)) x := by
    funext t x
    simp only [stoppedProcess, τc]
    rw [← WithTop.coe_min]
    rfl
  rw [hstop_eq] at hMstop
  let N : ℝ≥0 → FellerPath S → ℝ := fun t x ↦ M (min t (n : ℝ≥0)) x
  have hN : Martingale N (fellerFiltration S) P := by
    simpa [N] using hMstop
  have hrc : ∀ᵐ x ∂P, IsRightContinuous fun t : ℝ≥0 ↦ N t x :=
    ae_of_all _ fun x ↦
      (isCadlag_min_const (isCadlag_dynkinProcess f x.2.isCadlag) (n : ℝ≥0)).isRightContinuous
  have hsubPos : Submartingale (Ω := NullMeasurableSpace (FellerPath S) P) N
      ((fellerFiltration S).augmentation P) P.completion :=
    Kallenberg.Internal.Martingale.submartingale_augmentation hN.submartingale hrc
  have hsubNeg : Submartingale (Ω := NullMeasurableSpace (FellerPath S) P) (-N)
      ((fellerFiltration S).augmentation P) P.completion :=
    Kallenberg.Internal.Martingale.submartingale_augmentation hN.neg.submartingale (hrc.mono fun _ hω ↦ hω.neg)
  have hMAug : Martingale (m0 := (inferInstance : MeasurableSpace (NullMeasurableSpace (FellerPath S) P)))
      N ((fellerFiltration S).augmentation P) P.completion :=
    martingale_iff.2 ⟨hsubNeg.neg.congr hsubPos.1 fun t ↦ .of_forall fun x ↦ neg_neg (N t x), hsubPos⟩
  rw [← completedFellerFiltration_eq_augmentation P] at hMAug
  simpa [N, M] using hMAug

/-- A Dynkin martingale stopped at a deterministic time `n` is a bounded càdlàg martingale for the
completed Feller filtration. -/
private lemma isBoundedCadlagMartingale_dynkinProcess_min (hQ : IsFellerFamily T Q)
    (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    (f : (semigroupGenerator T).domain) (n : ℕ) :
    IsBoundedCadlagMartingale (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion
      (fun t (x : FellerPath S) ↦ dynkinProcess T f x.1 (min t (n : ℝ≥0))) := by
  let P : Measure (FellerPath S) := ν.bind Q
  have hP : IsProbabilityMeasure P := (isFellerProcess_canonical hQ ν).1
  have hM : Martingale (m0 := (inferInstance : MeasurableSpace (NullMeasurableSpace (FellerPath S) P)))
      (fun t (x : FellerPath S) ↦ dynkinProcess T f x.1 (min t (n : ℝ≥0)))
      (completedFellerFiltration P) P.completion :=
    martingale_dynkinProcess_min_completed hQ ν f n
  have hcad : ∀ᵐ x ∂P, IsCadlag fun t : ℝ≥0 ↦ dynkinProcess T f x.1 (min t (n : ℝ≥0)) :=
    ae_of_all _ fun x ↦ isCadlag_min_const (isCadlag_dynkinProcess f x.2.isCadlag) (n : ℝ≥0)
  let C : ℝ := 2 * ‖(f : C₀(S, ℝ))‖ +
    ‖(semigroupGenerator T f : C₀(S, ℝ))‖ * lebesgueNNReal.real (Set.Iic (n : ℝ≥0))
  have hbdd : ∀ᵐ x ∂P, ∀ t : ℝ≥0, |dynkinProcess T f x.1 (min t (n : ℝ≥0))| ≤ C := by
    refine ae_of_all _ fun x t ↦ ?_
    refine (abs_dynkinProcess_le_measure f (min t (n : ℝ≥0))).trans ?_
    have hle : lebesgueNNReal.real (Set.Iic (min t (n : ℝ≥0))) ≤
        lebesgueNNReal.real (Set.Iic (n : ℝ≥0)) :=
      measureReal_mono (Set.Iic_subset_Iic.mpr (min_le_right _ _))
        (lebesgueNNReal_Iic_lt_top (n : ℝ≥0)).ne
    dsimp [C]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
  refine ⟨hM, hcad, ⟨C, hbdd⟩⟩

/-- The strict past of an optional time is contained in the ambient σ-field. -/
private lemma strictPast_le_ambient {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    𝓕.strictPast τ ≤ m := by
  rw [Filtration.strictPast]
  refine sup_le ?_ ?_
  · intro A hA
    exact 𝓕.le (⊥ : ℝ≥0) A hA
  · refine MeasurableSpace.generateFrom_le ?_
    rintro B ⟨s, A, hA, rfl⟩
    have hA' : MeasurableSet[m] A := 𝓕.le s A hA
    have hlt : MeasurableSet[m] {ω | (s : WithTop ℝ≥0) < τ ω} := by
      have hle' : MeasurableSet[m] {ω | τ ω ≤ (s : WithTop ℝ≥0)} :=
        𝓕.le s _ (hτ s)
      have hset : {ω | (s : WithTop ℝ≥0) < τ ω} =
          {ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      rw [hset]
      exact hle'.compl
    exact hA'.inter hlt

/-- For a predictable time and a fixed generator-domain function, the expected jump of the Dynkin
martingale stopped at a deterministic time is zero on every event of the strict past. -/
private lemma integral_jump_dynkinProcess_min_eq_zero (hQ : IsFellerFamily T Q)
    (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    (f : (semigroupGenerator T).domain) (n : ℕ)
    {σ : FellerPath S → WithTop ℝ≥0}
    (hσpred : IsPredictableTime (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion σ)
    (B : Set (FellerPath S))
    (hB : MeasurableSet[(completedFellerFiltration (ν.bind Q)).strictPast σ] B) :
    ∫ x in B, {x : FellerPath S | σ x ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}.indicator
      (fun x ↦
        stoppedValueWithTop
            (fun t (x : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (x.1 t))
            (fun _ ↦ 0) σ x -
          stoppedValueWithTop
            (fun t (x : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (Function.leftLim x.1 t))
            (fun _ ↦ 0) σ x) x ∂(ν.bind Q).completion = 0 := by
  classical
  let P : Measure (FellerPath S) := ν.bind Q
  let 𝓕 := completedFellerFiltration P
  have hP : IsProbabilityMeasure P := (isFellerProcess_canonical hQ ν).1
  have hcomp : 𝓕.IsCompleteFor P.completion := completedFellerFiltration_isCompleteFor P
  have hσopt : IsStoppingTime 𝓕 σ := isStoppingTime_of_isPredictableTime hcomp hσpred
  have hρpred : IsPredictableTime 𝓕 P.completion (restrictTime σ B) :=
    isPredictableTime_restrictTime hcomp hσpred hB
  have hρopt : IsStoppingTime 𝓕 (restrictTime σ B) :=
    isStoppingTime_of_isPredictableTime hcomp hρpred
  let N : ℝ≥0 → FellerPath S → ℝ :=
    fun t x ↦ dynkinProcess T f x.1 (min t (n : ℝ≥0))
  have hN : IsBoundedCadlagMartingale 𝓕 P.completion N :=
    isBoundedCadlagMartingale_dynkinProcess_min hQ ν f n
  have hzeroAll : ∀ M : ℝ≥0 → FellerPath S → ℝ,
      IsBoundedCadlagMartingale 𝓕 P.completion M →
      ∫ x, stoppedValueWithTop (fun t x ↦ pathJump (fun s ↦ M s x) t) (fun _ ↦ 0)
        (restrictTime σ B) x ∂P.completion = 0 :=
    ((isPredictableTime_tfae hcomp hρopt).out 1 3).mp hρpred
  have hcrit := hzeroAll N hN
  let JumpN : ℝ≥0 → FellerPath S → ℝ := fun t x ↦
    pathJump (fun s : ℝ≥0 ↦ dynkinProcess T f x.1 (min s (n : ℝ≥0))) t
  have hzero : ∫ x, stoppedValueWithTop JumpN (fun _ ↦ 0) (restrictTime σ B) x
      ∂P.completion = 0 := by
    simpa [JumpN, N] using hcrit
  have h_indB : stoppedValueWithTop JumpN (fun _ ↦ 0) (restrictTime σ B) =
      B.indicator (stoppedValueWithTop JumpN (fun _ ↦ 0) σ) := by
    funext x
    unfold stoppedValueWithTop
    by_cases hx : x ∈ B
    · simp [restrictTime, hx]
    · simp [restrictTime, hx]
  let ι := NullMeasurableSpace (FellerPath S) P
  let Bι : Set ι := B
  let Gρ : ι → ℝ := stoppedValueWithTop JumpN (fun _ ↦ 0) (restrictTime σ B)
  let Gι : ι → ℝ := stoppedValueWithTop JumpN (fun _ ↦ 0) σ
  have hBamb : MeasurableSet[(inferInstance : MeasurableSpace ι)] B :=
    strictPast_le_ambient hσopt B hB
  have hBambι : MeasurableSet[(inferInstance : MeasurableSpace ι)] Bι := hBamb
  have h_indBι : Gρ = Bι.indicator Gι := h_indB
  have hzero1 : ∫ x, Bι.indicator Gι x ∂P.completion = 0 := by
    change ∫ x, Gρ x ∂P.completion = 0 at hzero
    rwa [h_indBι] at hzero
  rw [integral_indicator hBambι] at hzero1
  have hJump_eq : (fun x ↦ stoppedValueWithTop JumpN (fun _ ↦ 0) σ x) =
      {x : FellerPath S | σ x ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}.indicator
        (fun x ↦
          stoppedValueWithTop
              (fun t (x : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (x.1 t))
              (fun _ ↦ 0) σ x -
            stoppedValueWithTop
              (fun t (x : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (Function.leftLim x.1 t))
              (fun _ ↦ 0) σ x) := by
    funext x
    cases hσx : σ x with
    | top =>
      rw [Set.indicator_apply]
      simp [stoppedValueWithTop, hσx]
    | coe t =>
      rw [Set.indicator_apply]
      have hpath := pathJump_dynkinProcess_min f x.2.isCadlag n t
      by_cases htn : t ≤ (n : ℝ≥0)
      · simpa only [stoppedValueWithTop, Set.mem_ofPred_eq, hσx, htn, ↓reduceIte,
          WithTop.map_coe, WithTop.untopD_coe, WithTop.coe_le_coe] using hpath
      · simpa only [stoppedValueWithTop, Set.mem_ofPred_eq, hσx, htn, ↓reduceIte,
          WithTop.map_coe, WithTop.untopD_coe, WithTop.coe_le_coe] using hpath
  have hzero_eq : ∫ x in Bι, Gι x ∂P.completion =
      ∫ x in Bι, ({y : FellerPath S |
        σ y ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}.indicator
        (fun y ↦
          stoppedValueWithTop
              (fun t (x : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (x.1 t))
              (fun _ ↦ 0) σ y -
            stoppedValueWithTop
              (fun t (x : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (Function.leftLim x.1 t))
              (fun _ ↦ 0) σ y)) x ∂P.completion :=
    setIntegral_congr_fun hBambι (fun x _ ↦ congrFun hJump_eq x)
  have hzero_goal : ∫ x in Bι, ({y : FellerPath S |
        σ y ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}.indicator
        (fun y ↦
          stoppedValueWithTop
              (fun t (x : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (x.1 t))
              (fun _ ↦ 0) σ y -
            stoppedValueWithTop
              (fun t (x : FellerPath S) ↦ (f : C₀(S, ℝ)).toOnePoint (Function.leftLim x.1 t))
              (fun _ ↦ 0) σ y)) x ∂P.completion = 0 := by
    rw [← hzero_eq]
    exact hzero1
  simpa [P, ι, Bι] using hzero_goal

omit [SecondCountableTopology S] in
/-- The left-limit process of a compactly supported function is strongly predictable for the
completed filtration. -/
private lemma isStronglyPredictable_leftLim_comp_completed (P : Measure (FellerPath S))
    (f : C₀(S, ℝ)) :
    IsStronglyPredictable (completedFellerFiltration (S := S) P)
      (fun t (x : NullMeasurableSpace (FellerPath S) P) ↦
        f.toOnePoint (Function.leftLim ((x : FellerPath S).1) t)) := by
  simpa using isStronglyPredictable_leftLim_comp P f

omit [SecondCountableTopology S] in
/-- The stopped left-limit process of a compactly supported function is integrable for the completed
filtration. -/
private lemma integrable_stoppedValueWithTop_leftLim_completed (P : Measure (FellerPath S))
    [IsProbabilityMeasure P] (f : C₀(S, ℝ))
    {σ : NullMeasurableSpace (FellerPath S) P → WithTop ℝ≥0}
    (hσ : IsStoppingTime (completedFellerFiltration (S := S) P) σ) :
    Integrable (α := NullMeasurableSpace (FellerPath S) P)
      (stoppedValueWithTop
        (fun t (x : NullMeasurableSpace (FellerPath S) P) ↦
          f.toOnePoint (Function.leftLim ((x : FellerPath S).1) t))
        (fun _ ↦ 0) σ) P.completion := by
  have hpred := isStronglyPredictable_leftLim_comp_completed P f
  have hmeas_strict : Measurable[(completedFellerFiltration (S := S) P).strictPast σ]
      (stoppedValueWithTop
        (fun t (x : NullMeasurableSpace (FellerPath S) P) ↦
          f.toOnePoint (Function.leftLim ((x : FellerPath S).1) t))
        (fun _ ↦ 0) σ) :=
    measurable_strictPast_stoppedValueWithTop hpred.measurable hσ (0 : ℝ)
  have hle := strictPast_le_ambient hσ
  have hmeas : Measurable[(inferInstance : MeasurableSpace
      (NullMeasurableSpace (FellerPath S) P))]
      (stoppedValueWithTop
        (fun t (x : NullMeasurableSpace (FellerPath S) P) ↦
          f.toOnePoint (Function.leftLim ((x : FellerPath S).1) t))
        (fun _ ↦ 0) σ) :=
    hmeas_strict.mono hle le_rfl
  refine Integrable.of_bound hmeas.aestronglyMeasurable ‖f‖ (ae_of_all _ fun x ↦ ?_)
  unfold stoppedValueWithTop
  cases σ x with
  | top => simp
  | coe t => exact abs_toOnePoint_le f _

/-- The stopped jump variable of a compactly supported function is integrable at an optional time of
the completed filtration. -/
private lemma integrable_jumpStopped_completed (P : Measure (FellerPath S))
    [IsProbabilityMeasure P] (f : C₀(S, ℝ))
    {σ : NullMeasurableSpace (FellerPath S) P → WithTop ℝ≥0}
    (hσ : IsStoppingTime (completedFellerFiltration (S := S) P) σ) :
    Integrable (α := NullMeasurableSpace (FellerPath S) P)
      (fun x ↦
        stoppedValueWithTop
            (fun t (y : NullMeasurableSpace (FellerPath S) P) ↦
              f.toOnePoint ((y : FellerPath S).1 t))
            (fun _ ↦ 0) σ x -
          stoppedValueWithTop
            (fun t (y : NullMeasurableSpace (FellerPath S) P) ↦
              f.toOnePoint (Function.leftLim ((y : FellerPath S).1) t))
            (fun _ ↦ 0) σ x) P.completion :=
  (integrable_stoppedValueWithTop_toOnePoint_completed P f hσ).sub
    (integrable_stoppedValueWithTop_leftLim_completed P f hσ)

/-- The stopped jump of `f` along a canonical path at a random time. -/
private noncomputable def jumpStopped (f : C₀(S, ℝ)) (σ : FellerPath S → WithTop ℝ≥0) :
    FellerPath S → ℝ :=
  fun x ↦
    stoppedValueWithTop (fun t (y : FellerPath S) ↦ f.toOnePoint (y.1 t)) (fun _ ↦ 0) σ x -
      stoppedValueWithTop
        (fun t (y : FellerPath S) ↦ f.toOnePoint (Function.leftLim y.1 t)) (fun _ ↦ 0) σ x

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The stopped jump of `f` is bounded by twice the norm of `f`. -/
private lemma abs_jumpStopped_le (f : C₀(S, ℝ)) (σ : FellerPath S → WithTop ℝ≥0)
    (x : FellerPath S) : |jumpStopped f σ x| ≤ 2 * ‖f‖ := by
  have h1 : |stoppedValueWithTop (fun t (y : FellerPath S) ↦ f.toOnePoint (y.1 t))
      (fun _ ↦ 0) σ x| ≤ ‖f‖ :=
    abs_stoppedValueWithTop_toOnePoint_le f σ x
  have h2 : |stoppedValueWithTop
      (fun t (y : FellerPath S) ↦ f.toOnePoint (Function.leftLim y.1 t))
      (fun _ ↦ 0) σ x| ≤ ‖f‖ := by
    unfold stoppedValueWithTop
    cases σ x with
    | top => simp
    | coe t => exact abs_toOnePoint_le f _
  calc
    |jumpStopped f σ x|
        ≤ |stoppedValueWithTop (fun t (y : FellerPath S) ↦ f.toOnePoint (y.1 t))
              (fun _ ↦ 0) σ x| +
            |stoppedValueWithTop
              (fun t (y : FellerPath S) ↦ f.toOnePoint (Function.leftLim y.1 t))
              (fun _ ↦ 0) σ x| := abs_sub _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add h1 h2
    _ = 2 * ‖f‖ := (two_mul _).symm

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The stopped jump is additive in the compactly supported function. -/
private lemma jumpStopped_sub (f g : C₀(S, ℝ)) (σ : FellerPath S → WithTop ℝ≥0)
    (x : FellerPath S) :
    jumpStopped f σ x - jumpStopped g σ x = jumpStopped (f - g) σ x := by
  unfold jumpStopped stoppedValueWithTop
  cases σ x with
  | top => simp
  | coe t =>
    simp only [WithTop.map_coe, WithTop.untopD_coe]
    rw [ZeroAtInftyContinuousMap.toOnePoint_sub]
    simp only [ContinuousMap.sub_apply]
    ring

/-- The expected stopped jump at a fixed deterministic truncation vanishes on every strict-past
event for every compactly supported function, by density of the generator domain. -/
private lemma integral_jumpStopped_zeroAtInfty_eq_zero (hQ : IsFellerFamily T Q)
    (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    (f : C₀(S, ℝ)) (n : ℕ) {σ : FellerPath S → WithTop ℝ≥0}
    (hσpred : IsPredictableTime (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion σ)
    (B : Set (FellerPath S))
    (hB : MeasurableSet[(completedFellerFiltration (ν.bind Q)).strictPast σ] B) :
    ∫ x in B, {x : FellerPath S | σ x ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}.indicator
      (jumpStopped f σ) x ∂(ν.bind Q).completion = 0 := by
  classical
  let P : Measure (FellerPath S) := ν.bind Q
  let 𝓕 := completedFellerFiltration P
  let ι := NullMeasurableSpace (FellerPath S) P
  let Bι : Set ι := B
  let An : Set ι := {x | σ x ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
  have hP : IsProbabilityMeasure P := (isFellerProcess_canonical hQ ν).1
  have hcomp : 𝓕.IsCompleteFor P.completion := completedFellerFiltration_isCompleteFor P
  have hσopt : IsStoppingTime 𝓕 σ := isStoppingTime_of_isPredictableTime hcomp hσpred
  have hAn : MeasurableSet[(inferInstance : MeasurableSpace ι)] An := by
    change MeasurableSet[(inferInstance : MeasurableSpace ι)]
      {x : NullMeasurableSpace (FellerPath S) P | σ x ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
    exact (𝓕.le (n : ℝ≥0) _ (hσopt (n : ℝ≥0)))
  have hBamb : MeasurableSet[(inferInstance : MeasurableSpace ι)] Bι :=
    strictPast_le_ambient hσopt B hB
  let J : C₀(S, ℝ) → ι → ℝ := fun h ↦ jumpStopped h σ
  change ∫ x in Bι, An.indicator (J f) x ∂P.completion = 0
  let c : ℝ := ∫ x in Bι, An.indicator (J f) x ∂P.completion
  have hJ_int : ∀ h : C₀(S, ℝ), Integrable (α := ι) (J h) P.completion := by
    intro h
    dsimp only [J, jumpStopped]
    exact integrable_jumpStopped_completed P h hσopt
  have hT_int : ∀ h : C₀(S, ℝ),
      Integrable (α := ι) (An.indicator (J h)) P.completion := fun h ↦
    (hJ_int h).indicator hAn
  have hgen_domain : ∀ g : (semigroupGenerator T).domain,
      ∫ x in Bι, An.indicator (J (g : C₀(S, ℝ))) x ∂P.completion = 0 := by
    intro g
    have h := integral_jump_dynkinProcess_min_eq_zero hQ ν g n hσpred B hB
    dsimp only [P, 𝓕, ι, Bι, An, J, jumpStopped]
    exact h
  have hc_bound : ∀ ε : ℝ, 0 < ε → |c| < ε := by
    intro ε hε
    have hD : Dense ((semigroupGenerator T).domain : Set C₀(S, ℝ)) :=
      dense_domain_semigroupGenerator hQ.isFellerSemigroup
    obtain ⟨g, hgD, hgdist⟩ := hD.exists_dist_lt f (by positivity : 0 < ε / 4)
    let gc : C₀(S, ℝ) := g
    have hgen : ∫ x in Bι, An.indicator (J gc) x ∂P.completion = 0 :=
      hgen_domain ⟨g, hgD⟩
    have hsubint : ∫ x in Bι, (An.indicator (J f) x - An.indicator (J gc) x)
        ∂P.completion = c := by
      have h := integral_sub (μ := P.completion.restrict Bι)
        (hT_int f).integrableOn (hT_int gc).integrableOn
      have h' : ∫ x in Bι, An.indicator (J f) x ∂P.completion -
          ∫ x in Bι, An.indicator (J gc) x ∂P.completion =
          ∫ x in Bι, (An.indicator (J f) x - An.indicator (J gc) x) ∂P.completion :=
        h.symm
      simp only [hgen, sub_zero] at h'
      simpa [c] using h'.symm
    have hdiff_bound : ∀ x ∈ Bι,
        ‖An.indicator (J f) x - An.indicator (J gc) x‖ ≤ 2 * ‖f - gc‖ := by
      intro x _
      by_cases hx : x ∈ An
      · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs]
        have hsub : J f x - J gc x = jumpStopped (f - gc) σ x := by
          simpa [J] using jumpStopped_sub f gc σ x
        rw [hsub]
        exact abs_jumpStopped_le (f - gc) σ x
      · simp only [Set.indicator_of_notMem hx, sub_self, norm_zero]
        positivity
    have hdiff_abs : |∫ x in Bι, (An.indicator (J f) x - An.indicator (J gc) x)
        ∂P.completion| ≤ 2 * ‖f - gc‖ := by
      have hnorm := norm_setIntegral_le_of_norm_le_const
        (μ := P.completion) (s := Bι)
        (f := fun x ↦ An.indicator (J f) x - An.indicator (J gc) x)
        (C := 2 * ‖f - gc‖) (measure_lt_top P.completion Bι) hdiff_bound
      have hμle : P.completion.real Bι ≤ 1 := measureReal_le_one
      have hCnonneg : 0 ≤ 2 * ‖f - gc‖ := by positivity
      calc
        |∫ x in Bι, (An.indicator (J f) x - An.indicator (J gc) x) ∂P.completion|
            ≤ 2 * ‖f - gc‖ * P.completion.real Bι := by
              simpa [Real.norm_eq_abs] using hnorm
        _ ≤ 2 * ‖f - gc‖ * 1 := mul_le_mul_of_nonneg_left hμle hCnonneg
        _ = 2 * ‖f - gc‖ := mul_one _
    have hdist_norm : ‖f - gc‖ = dist f gc := by
      simpa [gc] using (dist_eq_norm f gc).symm
    have hlt : |c| < ε := by
      rw [← hsubint]
      refine hdiff_abs.trans_lt ?_
      rw [hdist_norm]
      nlinarith
    exact hlt
  by_contra hcne
  have hpos : 0 < |c| := abs_pos.mpr hcne
  have h := hc_bound (|c| / 2) (by positivity)
  linarith

/-- For a predictable time and an event of the strict past, the expected stopped jump of `f` is
zero, for every compactly supported `f`. -/
private lemma integral_jumpStopped_eq_zero (hQ : IsFellerFamily T Q)
    (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    (f : C₀(S, ℝ)) {σ : FellerPath S → WithTop ℝ≥0}
    (hσpred : IsPredictableTime (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion σ)
    (B : Set (FellerPath S))
    (hB : MeasurableSet[(completedFellerFiltration (ν.bind Q)).strictPast σ] B) :
    ∫ x in B, jumpStopped f σ x ∂(ν.bind Q).completion = 0 := by
  classical
  let P : Measure (FellerPath S) := ν.bind Q
  let 𝓕 := completedFellerFiltration P
  let ι := NullMeasurableSpace (FellerPath S) P
  let Bι : Set ι := B
  let J : ι → ℝ := jumpStopped f σ
  let F : ℕ → ι → ℝ := fun n x ↦
    {y : ι | σ y ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}.indicator J x
  have hP : IsProbabilityMeasure P := (isFellerProcess_canonical hQ ν).1
  have hcomp : 𝓕.IsCompleteFor P.completion := completedFellerFiltration_isCompleteFor P
  have hσopt : IsStoppingTime 𝓕 σ := isStoppingTime_of_isPredictableTime hcomp hσpred
  have hAn (n : ℕ) : MeasurableSet[(inferInstance : MeasurableSpace ι)]
      {y : ι | σ y ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
    change MeasurableSet[(inferInstance : MeasurableSpace ι)]
      {y : NullMeasurableSpace (FellerPath S) P | σ y ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
    exact (𝓕.le (n : ℝ≥0) _ (hσopt (n : ℝ≥0)))
  have hJint : Integrable (α := ι) J P.completion := by
    dsimp only [J, jumpStopped]
    exact integrable_jumpStopped_completed P f hσopt
  have hFint (n : ℕ) : Integrable (α := ι) (F n) P.completion := by
    exact hJint.indicator (hAn n)
  have hgen (n : ℕ) : ∫ x in Bι, F n x ∂P.completion = 0 := by
    have h := integral_jumpStopped_zeroAtInfty_eq_zero hQ ν f n hσpred B hB
    dsimp only [P, 𝓕, ι, Bι, F, J]
    exact h
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n) (P.completion.restrict Bι) :=
    (hFint n).integrableOn.aestronglyMeasurable
  have hbound_int : Integrable (fun _ : ι ↦ 2 * ‖f‖) (P.completion.restrict Bι) :=
    integrable_const _
  have hbound (n : ℕ) : ∀ᵐ x ∂(P.completion.restrict Bι), ‖F n x‖ ≤ 2 * ‖f‖ := by
    refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ {y : ι | σ y ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
    · have hval : F n x = J x := by
        dsimp only [F]
        rw [Set.indicator_of_mem hx]
      rw [hval, Real.norm_eq_abs]
      exact abs_jumpStopped_le f σ x
    · have hval : F n x = 0 := by
        dsimp only [F]
        rw [Set.indicator_of_notMem hx]
      rw [hval, norm_zero]
      positivity
  have hlim : ∀ᵐ x ∂(P.completion.restrict Bι), Tendsto (fun n ↦ F n x) atTop (𝓝 (J x)) := by
    refine ae_of_all _ fun x ↦ ?_
    cases hσx : σ x with
    | top =>
      have hJzero : J x = 0 := by
        dsimp only [J, jumpStopped]
        simp [stoppedValueWithTop, hσx]
      rw [hJzero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards with n
      dsimp only [F]
      have hnot : x ∉ {y : ι | σ y ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
        simp [hσx]
      rw [Set.indicator_of_notMem hnot]
    | coe t =>
      obtain ⟨N, hN⟩ := exists_nat_ge t
      have heq : ∀ᶠ n : ℕ in atTop, F n x = J x := by
        filter_upwards [Ici_mem_atTop N] with n hn
        have htn : t ≤ (n : ℝ≥0) := hN.trans (by exact_mod_cast hn)
        have hmem : x ∈ {y : ι | σ y ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
          simp only [Set.mem_ofPred_eq, hσx, WithTop.coe_le_coe]
          exact htn
        simp only [F, Set.indicator_of_mem hmem]
      exact tendsto_const_nhds.congr' (heq.mono fun n hn ↦ hn.symm)
  have hconv := tendsto_integral_of_dominated_convergence
    (μ := P.completion.restrict Bι) (F := F) (f := J) (bound := fun _ : ι ↦ 2 * ‖f‖)
    hFmeas hbound_int hbound hlim
  have hzero_seq : Tendsto (fun n ↦ ∫ x, F n x ∂(P.completion.restrict Bι)) atTop (𝓝 0) := by
    have hconst : (fun n ↦ ∫ x, F n x ∂(P.completion.restrict Bι)) = fun _ ↦ 0 := by
      funext n
      simpa [F, ι, Bι] using hgen n
    rw [hconst]
    exact tendsto_const_nhds
  have hlim0 : ∫ x, J x ∂(P.completion.restrict Bι) = 0 :=
    tendsto_nhds_unique hconv hzero_seq
  simpa [P, ι, Bι, J] using hlim0

/-- If an integrable function has zero integral on every set of a sub-σ-field, then it is
orthogonal to every bounded measurable function of that sub-σ-field. -/
private lemma integral_mul_eq_zero_of_forall_setIntegral_eq_zero
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) {h : Ω → ℝ} (hh : Integrable h P)
    (hzero : ∀ s, MeasurableSet[m] s → ∫ x in s, h x ∂P = 0)
    {w : Ω → ℝ} (hw : AEStronglyMeasurable[m] w P) {C : ℝ}
    (hw_bound : ∀ᵐ x ∂P, ‖w x‖ ≤ C) :
    ∫ x, w x * h x ∂P = 0 := by
  have hcond_zero : P[h | m] =ᵐ[P] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm hh ?_ ?_ aestronglyMeasurable_const).symm
    · intro s _ _
      exact integrable_zero _ _ _
    · intro s hs _
      change ∫ x in s, (0 : ℝ) ∂P = ∫ x in s, h x ∂P
      have h0 : ∫ x in s, (0 : ℝ) ∂P = 0 := by
        simpa only using (integral_zero (μ := P.restrict s) (G := ℝ))
      rw [h0, hzero s hs]
  have hwh : Integrable (fun x ↦ w x * h x) P :=
    hh.bdd_mul (hw.mono hm) hw_bound
  have hpull := condExp_mul_of_aestronglyMeasurable_left (μ := P) (m := m)
    hw hwh hh
  have hcond_prod_zero : P[w * h | m] =ᵐ[P] 0 := by
    filter_upwards [hpull, hcond_zero] with x hx hz
    have hx' : P[w * h | m] x = w x * P[h | m] x := by
      simpa only [Pi.mul_apply] using hx
    simp [hx', hz]
  have hfun : (fun x ↦ w x * h x) = w * h := by
    funext x
    simp only [Pi.mul_apply]
  calc
    ∫ x, w x * h x ∂P = ∫ x, (w * h) x ∂P := by rw [hfun]
    _ = ∫ x, P[w * h | m] x ∂P := (integral_condExp hm).symm
    _ = ∫ x, (0 : ℝ) ∂P := integral_congr_ae hcond_prod_zero
    _ = 0 := integral_zero _ _

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The square of the stopped jump of `f` is the stopped jump of `f * f` minus twice the product of
the left limit and the jump. -/
private lemma jumpStopped_sq_eq (f : C₀(S, ℝ)) (σ : FellerPath S → WithTop ℝ≥0)
    (x : FellerPath S) :
    (jumpStopped f σ x) ^ 2 =
      jumpStopped (f * f) σ x -
        2 * (stoppedValueWithTop
          (fun t (y : FellerPath S) ↦ f.toOnePoint (Function.leftLim y.1 t))
          (fun _ ↦ 0) σ x * jumpStopped f σ x) := by
  unfold jumpStopped stoppedValueWithTop
  cases σ x with
  | top => simp
  | coe t =>
    simp only [WithTop.map_coe, WithTop.untopD_coe]
    rw [ZeroAtInftyContinuousMap.toOnePoint_mul]
    simp only [ContinuousMap.mul_apply]
    ring

/-- For a predictable time, the stopped jump of a compactly supported function vanishes almost
surely. -/
private lemma jumpStopped_eq_zero_of_predictable (hQ : IsFellerFamily T Q)
    (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    (f : C₀(S, ℝ)) {σ : FellerPath S → WithTop ℝ≥0}
    (hσpred : IsPredictableTime (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion σ) :
    ∀ᵐ x ∂ν.bind Q, jumpStopped f σ x = 0 := by
  classical
  let P : Measure (FellerPath S) := ν.bind Q
  let 𝓕 := completedFellerFiltration P
  let ι := NullMeasurableSpace (FellerPath S) P
  let Jf : ι → ℝ := jumpStopped f σ
  let Jsq : ι → ℝ := jumpStopped (f * f) σ
  let Lf : ι → ℝ := stoppedValueWithTop
    (fun t (y : NullMeasurableSpace (FellerPath S) P) ↦
      f.toOnePoint (Function.leftLim ((y : FellerPath S).1) t))
    (fun _ ↦ 0) σ
  have hP : IsProbabilityMeasure P := (isFellerProcess_canonical hQ ν).1
  have hcomp : 𝓕.IsCompleteFor P.completion := completedFellerFiltration_isCompleteFor P
  have hσopt : IsStoppingTime 𝓕 σ := isStoppingTime_of_isPredictableTime hcomp hσpred
  have hm_le : (𝓕.strictPast σ) ≤ (inferInstance : MeasurableSpace ι) :=
    strictPast_le_ambient hσopt
  have hJf_int : Integrable (α := ι) Jf P.completion := by
    dsimp only [Jf, jumpStopped]
    exact integrable_jumpStopped_completed P f hσopt
  have hJsq_int : Integrable (α := ι) Jsq P.completion := by
    dsimp only [Jsq, jumpStopped]
    exact integrable_jumpStopped_completed P (f * f) hσopt
  have hsetzero : ∀ B : Set ι, MeasurableSet[𝓕.strictPast σ] B →
      ∫ x in B, Jf x ∂P.completion = 0 := by
    intro B hB
    have h := integral_jumpStopped_eq_zero hQ ν f hσpred B hB
    dsimp only [P, 𝓕, ι, Jf]
    exact h
  have hInt_f : ∫ x, Jf x ∂P.completion = 0 := by
    simpa only [setIntegral_univ] using hsetzero Set.univ MeasurableSet.univ
  have hInt_fsq : ∫ x, Jsq x ∂P.completion = 0 := by
    have h := integral_jumpStopped_eq_zero hQ ν (f * f) hσpred Set.univ MeasurableSet.univ
    have h' : ∫ x in (Set.univ : Set ι), Jsq x ∂P.completion = 0 := h
    rw [setIntegral_univ] at h'
    exact h' 
  have hLmeas_strict : Measurable[𝓕.strictPast σ] Lf := by
    have hpred := isStronglyPredictable_leftLim_comp_completed P f
    exact measurable_strictPast_stoppedValueWithTop hpred.measurable hσopt (0 : ℝ)
  have hLmeas : AEStronglyMeasurable (α := ι) Lf P.completion :=
    (hLmeas_strict.mono hm_le le_rfl).aestronglyMeasurable
  have hL_bdd : ∀ᵐ x ∂P.completion, ‖Lf x‖ ≤ ‖f‖ := by
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp only [Lf]
    unfold stoppedValueWithTop
    cases σ x with
    | top => simp
    | coe t => exact abs_toOnePoint_le f _
  have hWeighted : ∫ x, Lf x * Jf x ∂P.completion = 0 :=
    integral_mul_eq_zero_of_forall_setIntegral_eq_zero hm_le hJf_int hsetzero
      hLmeas_strict.aestronglyMeasurable hL_bdd
  have hW_int : Integrable (α := ι) (fun x ↦ Lf x * Jf x) P.completion :=
    hJf_int.bdd_mul hLmeas hL_bdd
  have hJ_bdd : ∀ᵐ x ∂P.completion, ‖Jf x‖ ≤ 2 * ‖f‖ := by
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp only [Jf]
    exact abs_jumpStopped_le f σ x
  have hSq_int : Integrable (α := ι) (fun x ↦ (Jf x) ^ 2) P.completion := by
    have hprod : Integrable (α := ι) (fun x ↦ Jf x * Jf x) P.completion :=
      hJf_int.bdd_mul hJf_int.aestronglyMeasurable hJ_bdd
    simpa only [sq] using hprod
  have hEq_fun : (fun x ↦ (Jf x) ^ 2) =
      fun x ↦ Jsq x - 2 * (Lf x * Jf x) := by
    funext x
    dsimp only [Jf, Jsq, Lf]
    exact jumpStopped_sq_eq f σ x
  have hInt_sq : ∫ x, (Jf x) ^ 2 ∂P.completion = 0 := by
    rw [hEq_fun]
    rw [integral_sub hJsq_int (hW_int.const_mul 2)]
    rw [integral_const_mul, hWeighted, hInt_fsq]
    ring
  have hSq_ae : (fun x ↦ (Jf x) ^ 2) =ᵐ[P.completion] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (Jf x)) hSq_int).mp hInt_sq
  have hJ_ae : Jf =ᵐ[P.completion] 0 := by
    filter_upwards [hSq_ae] with x hx
    exact sq_eq_zero_iff.mp hx
  have hJ_ae_pbar : ∀ᵐ x ∂P.completion, Jf x = 0 := by
    filter_upwards [hJ_ae] with x hx
    exact hx
  rw [Measure.ae_completion] at hJ_ae_pbar
  have hJ_ae_p : ∀ᵐ x : FellerPath S ∂P, jumpStopped f σ x = 0 := by
    change @Filter.Eventually (NullMeasurableSpace (FellerPath S) P)
      (fun x ↦ jumpStopped f σ x = 0) (ae P)
    exact hJ_ae_pbar
  simpa only [P] using hJ_ae_p

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The one-point extension of `g.toZeroAtInfty` is `g` minus its value at infinity. -/
private lemma toZeroAtInfty_toOnePoint_apply (g : C(OnePoint S, ℝ)) (p : OnePoint S) :
    g.toZeroAtInfty.toOnePoint p = g p - g OnePoint.infty := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe x => simp [ContinuousMap.toZeroAtInfty_apply]

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- Distinct points of the compactified space are separated by a compactly supported continuous
function. -/
private lemma exists_separating_zeroAtInfty (p q : OnePoint S) (hpq : p ≠ q) :
    ∃ f : C₀(S, ℝ), f.toOnePoint p ≠ f.toOnePoint q := by
  classical
  have hcompact : ∀ x : S, IsCompact ({x} : Set S) := fun x => isCompact_singleton
  have hclosed : ∀ x : S, IsClosed ({x} : Set S) := fun x => isClosed_singleton
  cases p using OnePoint.rec with
  | infty =>
    cases q using OnePoint.rec with
    | infty => exact absurd rfl hpq
    | coe b =>
      obtain ⟨g, hg1, -, hgsupp, -⟩ := exists_continuous_one_zero_of_isCompact
        (s := ({b} : Set S)) (t := (∅ : Set S)) (hcompact b) isClosed_empty (by simp)
      let fc : CompactlySupportedContinuousMap S ℝ := ⟨g, hgsupp⟩
      let f : C₀(S, ℝ) := fc
      refine ⟨f, ?_⟩
      have hb : f.toOnePoint ((b : OnePoint S)) = 1 := by
        change f b = 1
        exact hg1 (by simp)
      have hi : f.toOnePoint OnePoint.infty = 0 := f.toOnePoint_infty
      simp [hb, hi]
  | coe a =>
    cases q using OnePoint.rec with
    | infty =>
      obtain ⟨g, hg1, -, hgsupp, -⟩ := exists_continuous_one_zero_of_isCompact
        (s := ({a} : Set S)) (t := (∅ : Set S)) (hcompact a) isClosed_empty (by simp)
      let fc : CompactlySupportedContinuousMap S ℝ := ⟨g, hgsupp⟩
      let f : C₀(S, ℝ) := fc
      refine ⟨f, ?_⟩
      have ha : f.toOnePoint ((a : OnePoint S)) = 1 := by
        change f a = 1
        exact hg1 (by simp)
      have hi : f.toOnePoint OnePoint.infty = 0 := f.toOnePoint_infty
      simp [ha, hi]
    | coe b =>
      have hab : a ≠ b := by
        intro h
        subst h
        exact hpq rfl
      obtain ⟨g, hg1, hg0, hgsupp, -⟩ := exists_continuous_one_zero_of_isCompact
        (s := ({a} : Set S)) (t := ({b} : Set S)) (hcompact a) (hclosed b)
        (by simp [hab])
      let fc : CompactlySupportedContinuousMap S ℝ := ⟨g, hgsupp⟩
      let f : C₀(S, ℝ) := fc
      refine ⟨f, ?_⟩
      have ha : f.toOnePoint ((a : OnePoint S)) = 1 := by
        change f a = 1
        exact hg1 (by simp)
      have hb : f.toOnePoint ((b : OnePoint S)) = 0 := by
        change f b = 0
        exact hg0 (by simp)
      simp [ha, hb]

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- There is a countable family of compactly supported continuous functions separating the points
of the compactified space. -/
private lemma exists_countable_separating_zeroAtInfty :
    ∃ φ : ℕ → C₀(S, ℝ), ∀ p q : OnePoint S, p ≠ q →
      ∃ n, (φ n).toOnePoint p ≠ (φ n).toOnePoint q := by
  classical
  let : SecondCountableTopology (OnePoint S) :=
    Kallenberg.Internal.Measure.secondCountableTopology_onePoint S
  let : Nonempty (C(OnePoint S, ℝ)) := ⟨0⟩
  let g : ℕ → C(OnePoint S, ℝ) := fun n ↦ TopologicalSpace.denseSeq (C(OnePoint S, ℝ)) n
  have hg_dense : DenseRange g := TopologicalSpace.denseRange_denseSeq _
  refine ⟨fun n ↦ (g n).toZeroAtInfty, fun p q hpq ↦ ?_⟩
  obtain ⟨h, hh⟩ := exists_separating_zeroAtInfty p q hpq
  let H : C(OnePoint S, ℝ) := h.toOnePoint
  have hHne : H p ≠ H q := hh
  have hdiff : 0 < |H p - H q| := abs_pos.mpr (sub_ne_zero.mpr hHne)
  obtain ⟨n, hn⟩ := hg_dense.exists_dist_lt H (ε := |H p - H q| / 4) (by positivity)
  refine ⟨n, ?_⟩
  by_contra hne
  let a : C(OnePoint S, ℝ) := g n
  let f : C₀(S, ℝ) := a.toZeroAtInfty
  have hfeq : f.toOnePoint p = f.toOnePoint q := hne
  have hHinfty : H OnePoint.infty = 0 := h.toOnePoint_infty
  have hn' : dist a H < |H p - H q| / 4 := by
    simpa [a, dist_comm] using hn
  have hdist_bound (r : OnePoint S) :
      |H r - f.toOnePoint r| ≤ 2 * dist a H := by
    dsimp only [f]
    rw [toZeroAtInfty_toOnePoint_apply]
    have hHr : |a r - H r| ≤ dist a H := by
      simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := a) (g := H) r
    have hHinf : |a OnePoint.infty - H OnePoint.infty| ≤ dist a H := by
      simpa [Real.dist_eq, hHinfty] using
        ContinuousMap.dist_apply_le_dist (f := a) (g := H) OnePoint.infty
    calc
      |H r - (a r - a OnePoint.infty)|
          = |(a r - H r) - (a OnePoint.infty - H OnePoint.infty)| := by
            have harg : H r - (a r - a OnePoint.infty) =
                -((a r - H r) - (a OnePoint.infty - H OnePoint.infty)) := by
              rw [hHinfty]
              ring
            rw [harg, abs_neg]
      _ ≤ |a r - H r| + |a OnePoint.infty - H OnePoint.infty| := abs_sub _ _
      _ ≤ 2 * dist a H := by linarith
  have hp_bound : |H p - f.toOnePoint p| ≤ 2 * dist a H := hdist_bound p
  have hq_bound : |f.toOnePoint q - H q| ≤ 2 * dist a H := by
    simpa [abs_sub_comm] using hdist_bound q
  have h1 : |H p - H q| ≤ |H p - f.toOnePoint p| + |f.toOnePoint p - H q| :=
    abs_sub_le _ _ _
  have h2 : |f.toOnePoint p - H q| ≤ |f.toOnePoint p - f.toOnePoint q| + |f.toOnePoint q - H q| :=
    abs_sub_le _ _ _
  have hzero : |f.toOnePoint p - f.toOnePoint q| = 0 := by simp [hfeq]
  have hcontra : |H p - H q| < |H p - H q| := by linarith
  exact (lt_irrefl _) hcontra

/-- For a predictable time, the canonical process has no jump at that time almost surely. -/
private lemma predictable_leftLim_eq (hQ : IsFellerFamily T Q)
    (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {σ : FellerPath S → WithTop ℝ≥0}
    (hσpred : IsPredictableTime (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion σ) :
    ∀ᵐ x ∂ν.bind Q, ∀ t : ℝ≥0, σ x = t → Function.leftLim x.1 t = x.1 t := by
  classical
  obtain ⟨φ, hφ⟩ := exists_countable_separating_zeroAtInfty (S := S)
  have hall : ∀ᵐ x ∂ν.bind Q, ∀ n : ℕ, jumpStopped (φ n) σ x = 0 :=
    ae_all_iff.2 fun n ↦ jumpStopped_eq_zero_of_predictable hQ ν (φ n) hσpred
  filter_upwards [hall] with x hx t ht
  by_contra hne
  obtain ⟨n, hn⟩ := hφ (x.1 t) (Function.leftLim x.1 t) (Ne.symm hne)
  have hval := hx n
  dsimp only [jumpStopped] at hval
  simp only [stoppedValueWithTop, ht, WithTop.map_coe, WithTop.untopD_coe] at hval
  exact hn (sub_eq_zero.mp hval)

/-- If an optional time of the completed Feller filtration is almost surely not a jump time of the
canonical process, then it is predictable. -/
private lemma isPredictableTime_of_leftLim_eq (hQ : IsFellerFamily T Q)
    (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q))
      (completedFellerFiltration (ν.bind Q)) τ)
    (hC : ∀ᵐ x ∂ν.bind Q, ∀ t : ℝ≥0, τ x = t → Function.leftLim x.1 t = x.1 t) :
    IsPredictableTime (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion τ := by
  classical
  let P : Measure (FellerPath S) := ν.bind Q
  let 𝓕 := completedFellerFiltration P
  have hP : IsProbabilityMeasure P := (isFellerProcess_canonical hQ ν).1
  have hcomp : 𝓕.IsCompleteFor P.completion := completedFellerFiltration_isCompleteFor P
  have hthird : ∀ M : ℝ≥0 → FellerPath S → ℝ,
      IsBoundedCadlagMartingale 𝓕 P.completion M →
      ∫ x, stoppedValueWithTop (fun t x ↦ pathJump (fun s ↦ M s x) t) (fun _ ↦ 0)
        τ x ∂P.completion = 0 := by
    intro M hM
    have hMloc : IsLocalMartingale (Ω := NullMeasurableSpace (FellerPath S) P)
        𝓕 P.completion M :=
      (Kallenberg.isLocalMartingale_examples (𝓕 := 𝓕) (P := P.completion)).1 M hM.martingale
    have hrcN : ∀ᵐ x : NullMeasurableSpace (FellerPath S) P ∂P.completion,
        IsRightContinuous fun t ↦ M t x :=
      hM.isCadlag.mono fun _ hx ↦ hx.isRightContinuous
    have hrc : ∀ᵐ x ∂ν.bind Q, IsRightContinuous fun t ↦ M t x := by
      have hrcF : ∀ᵐ x : FellerPath S ∂P, IsRightContinuous fun t ↦ M t x := by
        change @Filter.Eventually (NullMeasurableSpace (FellerPath S) P)
          (fun x ↦ IsRightContinuous fun t ↦ M t x) (ae P)
        exact hrcN
      simpa only [P] using hrcF
    have hgood := ae_leftLim_ne_of_pathJump_ne_zero hQ ν hMloc hrc
    have hzero_ae : ∀ᵐ x ∂ν.bind Q,
        stoppedValueWithTop (fun t x ↦ pathJump (fun s ↦ M s x) t) (fun _ ↦ 0) τ x = 0 := by
      filter_upwards [hgood, hC] with x hg hc
      unfold stoppedValueWithTop
      cases hτx : τ x with
      | top => simp
      | coe t =>
        simp only [WithTop.map_coe, WithTop.untopD_coe]
        by_contra hne
        have hlim := hg.2 t hne
        exact hlim (hc t hτx)
    have hzero_pbarN : ∀ᵐ x : NullMeasurableSpace (FellerPath S) P ∂P.completion,
        stoppedValueWithTop (fun t x ↦ pathJump (fun s ↦ M s x) t) (fun _ ↦ 0) τ x = 0 := by
      rw [Measure.ae_completion]
      change @Filter.Eventually (FellerPath S)
        (fun x ↦ stoppedValueWithTop (fun t x ↦ pathJump (fun s ↦ M s x) t) (fun _ ↦ 0) τ x = 0)
        (ae P)
      simpa only [P] using hzero_ae
    have hintN : ∫ x : NullMeasurableSpace (FellerPath S) P,
        stoppedValueWithTop (fun t x ↦ pathJump (fun s ↦ M s x) t) (fun _ ↦ 0) τ x
          ∂P.completion = 0 :=
      integral_eq_zero_of_ae hzero_pbarN
    change ∫ x : NullMeasurableSpace (FellerPath S) P,
      stoppedValueWithTop (fun t x ↦ pathJump (fun s ↦ M s x) t) (fun _ ↦ 0) τ x
        ∂P.completion = 0
    exact hintN
  exact ((isPredictableTime_tfae (𝓕 := 𝓕) (P := P.completion) hcomp hτ).out 1 3).mpr hthird

/-- At an accessible time of the completed Feller filtration, the canonical process has no jump
almost surely. -/
private lemma accessible_leftLim_eq (hQ : IsFellerFamily T Q)
    (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q))
      (completedFellerFiltration (ν.bind Q)) τ)
    (hAcc : IsAccessibleTime (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion τ) :
    ∀ᵐ x ∂ν.bind Q, ∀ t : ℝ≥0, τ x = t → Function.leftLim x.1 t = x.1 t := by
  classical
  let P : Measure (FellerPath S) := ν.bind Q
  let 𝓕 := completedFellerFiltration P
  have hP : IsProbabilityMeasure P := (isFellerProcess_canonical hQ ν).1
  have hcomp : 𝓕.IsCompleteFor P.completion := completedFellerFiltration_isCompleteFor P
  obtain ⟨A, hAmeas, hAle, hAacc, hAtot⟩ :=
    exists_isAccessibleTime_restrictTime hcomp hτ
  obtain ⟨σ, hσpred, hcover⟩ :=
    exists_isPredictableTime_timeGraph_subset hcomp hτ hAmeas hAle hAacc hAtot
  have hσall : ∀ᵐ x ∂ν.bind Q, ∀ n : ℕ, ∀ t : ℝ≥0,
      σ n x = t → Function.leftLim x.1 t = x.1 t :=
    ae_all_iff.2 fun n ↦ predictable_leftLim_eq hQ ν (hσpred n)
  have hAccNull_compl : P.completion {x : FellerPath S | x ∉ A ∧ τ x < ⊤} = 0 := by
    refine measure_mono_null ?_ (hAcc.measure_eq_zero (restrictTime τ Aᶜ) hAtot)
    intro x hx
    have hxAcomp : x ∈ Aᶜ := hx.1
    exact ⟨by simp [restrictTime, hxAcomp], hx.2⟩
  have hAccNull : P {x : FellerPath S | x ∉ A ∧ τ x < ⊤} = 0 := by
    rw [← Measure.completion_apply P]
    exact hAccNull_compl
  have hAccAe : ∀ᵐ x ∂P, τ x < ⊤ → x ∈ A := by
    have h := measure_eq_zero_iff_ae_notMem.1 hAccNull
    filter_upwards [h] with x hx htfin
    by_contra hxA
    exact hx ⟨hxA, htfin⟩
  have hcoverP : ∀ᵐ x : FellerPath S ∂P, ∀ t : ℝ≥0,
      (t, x) ∈ timeGraph (restrictTime τ A) →
        (t, x) ∈ ⋃ n : ℕ, timeGraph (σ n) := by
    have hcovN : ∀ᵐ x : NullMeasurableSpace (FellerPath S) P ∂P.completion, ∀ t : ℝ≥0,
        (t, x) ∈ timeGraph (restrictTime τ A) →
          (t, x) ∈ ⋃ n : ℕ, timeGraph (σ n) := hcover
    rw [Measure.ae_completion] at hcovN
    change @Filter.Eventually (FellerPath S)
      (fun x ↦ ∀ t : ℝ≥0, (t, x) ∈ timeGraph (restrictTime τ A) →
        (t, x) ∈ ⋃ n : ℕ, timeGraph (σ n)) (ae P)
    exact hcovN
  filter_upwards [hσall, hcoverP, hAccAe] with x hσx hcovx hAx t ht
  have hτfin : τ x < ⊤ := by rw [ht]; exact WithTop.coe_lt_top t
  have hxA : x ∈ A := hAx hτfin
  let AF : Set (FellerPath S) := A
  have hres : restrictTime τ AF x = ↑t := by
    have hxAF : x ∈ AF := hxA
    unfold restrictTime
    rw [ite_eq_left hxAF, ht]
  have hgraph : (t, x) ∈ timeGraph (restrictTime τ A) := by
    simpa [timeGraph, AF] using hres
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hcovx t hgraph)
  have hσnt : σ n x = t := hn
  exact hσx n t hσnt

/-- [kallenberg2021], Proposition 17.29 (Blumenthal, Meyer): let `X` be the canonical Feller process
with initial law `ν`, and `τ` an optional time for its filtration completed for `P_ν`; every
optional time of the uncompleted filtration is one. Equivalent are: (i) `τ` is predictable; (ii) `τ`
is accessible; (iii) `X_{τ-} = X_τ` almost surely on `{τ < ∞}`. Predictable and accessible are the
notions of Chapter 10, for the completed filtration. Where `τ = 0`, `X_{τ-} = X_0`. -/
theorem isPredictableTime_tfae_leftLim_eq (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q))
      (completedFellerFiltration (ν.bind Q)) τ) :
    [IsPredictableTime (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q))
        (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion τ,
      IsAccessibleTime (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q))
        (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion τ,
      ∀ᵐ x ∂ν.bind Q, ∀ t : ℝ≥0, τ x = t → Function.leftLim x.1 t = x.1 t].TFAE := by
  have hP : IsProbabilityMeasure (ν.bind Q) := (isFellerProcess_canonical hQ ν).1
  have hcomp : (completedFellerFiltration (ν.bind Q)).IsCompleteFor (ν.bind Q).completion :=
    completedFellerFiltration_isCompleteFor (ν.bind Q)
  tfae_have 1 → 2 := fun h ↦ isAccessibleTime_of_isPredictableTime hcomp h
  tfae_have 2 → 3 := fun h ↦ accessible_leftLim_eq hQ ν hτ h
  tfae_have 3 → 1 := fun h ↦ isPredictableTime_of_leftLim_eq hQ ν hτ h
  tfae_finish

/-- [kallenberg2021], after Proposition 17.29: if `X` is almost surely continuous under `P_ν`, as a
process in `S ∪ {∞}`, then every optional time is predictable. -/
theorem isPredictableTime_of_ae_continuous (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    (hc : ∀ᵐ x ∂ν.bind Q, Continuous x.1) {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q))
      (completedFellerFiltration (ν.bind Q)) τ) :
    IsPredictableTime (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q))
      (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion τ := by
  have hC : ∀ᵐ x ∂ν.bind Q, ∀ t : ℝ≥0, τ x = t → Function.leftLim x.1 t = x.1 t := by
    filter_upwards [hc] with x hx t ht
    by_cases ht0 : t = 0
    · subst ht0
      exact leftLim_eq_of_isBot (by intro b; exact bot_le)
    · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
      have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
      refine leftLim_eq_of_tendsto (h := hne) ?_
      exact hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htf := isPredictableTime_tfae_leftLim_eq hQ ν hτ
  exact ((htf.out 1 3).mpr hC)

/-- [kallenberg2021], before Proposition 17.29: the filtration of the canonical Feller process,
completed for `P_ν`, is quasi-left-continuous. -/
theorem isQuasiLeftContinuous_completedFellerFiltration (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S))
    [IsProbabilityMeasure ν] :
    Filtration.IsQuasiLeftContinuous (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q))
      (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion := by
  have hP : IsProbabilityMeasure (ν.bind Q) := (isFellerProcess_canonical hQ ν).1
  have hcomp : (completedFellerFiltration (ν.bind Q)).IsCompleteFor (ν.bind Q).completion :=
    completedFellerFiltration_isCompleteFor (ν.bind Q)
  refine ((isQuasiLeftContinuous_filtration_tfae (𝓕 := completedFellerFiltration (ν.bind Q))
    (P := (ν.bind Q).completion) hcomp).out 1 2).mp ?_
  intro τ hAcc
  have hτ : IsStoppingTime (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q))
      (completedFellerFiltration (ν.bind Q)) τ := hAcc.isStoppingTime
  have hC := accessible_leftLim_eq hQ ν hτ hAcc
  exact isPredictableTime_of_leftLim_eq hQ ν hτ hC

end Kallenberg.Internal.Feller
