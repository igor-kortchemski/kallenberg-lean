/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.WeakMartingaleSolutions
public import Kallenberg.Measure.Localized
public import Kallenberg.Internal.Measure.Topology
public import Kallenberg.Internal.Measure.OrbitMeasures
public import Kallenberg.VagueConvergence.VagueTopology
public import Kallenberg.Appendix.Basic
public import Kallenberg.Internal.FunctionalConvergence.PathMeasurability
public import Kallenberg.Internal.Semimartingales.RationalTimes
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # The solutions form a kernel; mixtures

Used for the statements of `Kallenberg.StochasticEquations.WellPosedness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.StochasticEquations

private noncomputable def probabilityMeasureEquivUnitMass {S : Type*} [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] :
    ProbabilityMeasure S ≃ᵐ {ν : BoundedlyFiniteMeasure S // (ν : Measure S) Set.univ = 1} where
  toFun μ := ⟨(μ : Measure S).boundedlyFiniteVersion, by
    rw [Kallenberg.measurable_boundedlyFiniteVersion_and_coe_eq.2 _ inferInstance]
    exact μ.2.measure_univ⟩
  invFun ν := ⟨(ν : BoundedlyFiniteMeasure S), isProbabilityMeasure_iff.2 ν.2⟩
  left_inv μ := Subtype.ext (Kallenberg.measurable_boundedlyFiniteVersion_and_coe_eq.2 _ inferInstance)
  right_inv ν := Subtype.ext (Subtype.ext
    (Kallenberg.measurable_boundedlyFiniteVersion_and_coe_eq.2
      (μ := ((ν.1 : BoundedlyFiniteMeasure S) : Measure S)) inferInstance))
  measurable_toFun := Measurable.subtype_mk
    (Kallenberg.measurable_boundedlyFiniteVersion_and_coe_eq.1.comp measurable_subtype_coe)
  measurable_invFun := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk

/-- On a standard Borel space, probability measures with the evaluation σ-field form a standard
Borel space. -/
theorem standardBorelSpace_probabilityMeasure {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] :
    StandardBorelSpace (ProbabilityMeasure S) := by
  let _ := upgradeStandardBorel S
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable S
  let _ : PolishSpace (BoundedlyFiniteMeasure S) :=
    Kallenberg.polishSpace_boundedlyFiniteMeasure
  let _ : BorelSpace (BoundedlyFiniteMeasure S) :=
    Kallenberg.borelSpace_boundedlyFiniteMeasure
  let _ : StandardBorelSpace (BoundedlyFiniteMeasure S) := inferInstance
  have hset : MeasurableSet {ν : BoundedlyFiniteMeasure S | (ν : Measure S) Set.univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp
      BoundedlyFiniteMeasure.measurableEmbedding_val.measurable) (measurableSet_singleton 1)
  let _ : StandardBorelSpace {ν : BoundedlyFiniteMeasure S // (ν : Measure S) Set.univ = 1} :=
    hset.standardBorel
  exact probabilityMeasureEquivUnitMass.standardBorelSpace

private noncomputable def pastPathRestriction {E : Type*} [TopologicalSpace E] (s : ℝ≥0) :
    C(ℝ≥0, E) → C(Set.Iic s, E) := fun x ↦
  ⟨fun u ↦ x u, x.continuous.comp continuous_subtype_val⟩

private local instance locallyCompactSpace_Iic (s : ℝ≥0) : LocallyCompactSpace (Set.Iic s) :=
  isClosed_Iic.locallyCompactSpace

private local instance compactSpace_Iic (s : ℝ≥0) : CompactSpace (Set.Iic s) := by
  rw [show Set.Iic s = Set.Icc 0 s by ext; simp]
  infer_instance

private lemma comap_pastPathRestriction {d : ℕ} (s : ℝ≥0) :
    MeasurableSpace.comap (pastPathRestriction (E := Fin d → ℝ) s) inferInstance =
      evalFiltration (Fin d → ℝ) s := by
  apply le_antisymm
  · rw [← measurable_iff_comap_le]
    have hm : Measurable[evalFiltration (Fin d → ℝ) s] (pastPathRestriction (E := Fin d → ℝ) s) := by
      apply (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _
        (evalFiltration (Fin d → ℝ) s) (pastPathRestriction (E := Fin d → ℝ) s)).2
      intro u
      have he : Measurable[evalFiltration (Fin d → ℝ) (u : ℝ≥0)]
          (fun x : C(ℝ≥0, Fin d → ℝ) ↦ x (u : ℝ≥0)) := measurable_eval_evalFiltration _
      exact he.mono ((evalFiltration (Fin d → ℝ)).mono u.2) le_rfl
    exact hm
  · exact iSup₂_le fun t ht ↦ MeasurableSpace.comap_le_comap_of_eq_comp
      (fun y : C(Set.Iic s, Fin d → ℝ) ↦ y ⟨t, ht⟩) (measurable_eval _) rfl

private lemma exists_countable_pastPiSystem {d : ℕ} (s : ℝ≥0) :
    ∃ P : Set (Set C(ℝ≥0, Fin d → ℝ)), P.Countable ∧ IsPiSystem P ∧
      Set.univ ∈ P ∧ evalFiltration (Fin d → ℝ) s = MeasurableSpace.generateFrom P := by
  let instPastCountablyGenerated :
      @MeasurableSpace.CountablyGenerated C(ℝ≥0, Fin d → ℝ) (evalFiltration (Fin d → ℝ) s) := by
    rw [← comap_pastPathRestriction (d := d) s]
    exact MeasurableSpace.CountablyGenerated.comap (pastPathRestriction (E := Fin d → ℝ) s)
  obtain ⟨P, hPc, hPpi, hPgen⟩ := @Kallenberg.Internal.Measure.exists_countable_isPiSystem_generateFrom
    C(ℝ≥0, Fin d → ℝ) (evalFiltration (Fin d → ℝ) s) instPastCountablyGenerated
  refine ⟨insert Set.univ P, hPc.insert _, hPpi.insert_univ, Set.mem_insert _ _, ?_⟩
  rw [hPgen]
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_mono (Set.subset_insert _ _)
  · exact MeasurableSpace.generateFrom_le fun A hA ↦ hA.elim (fun h ↦ h ▸ MeasurableSet.univ)
      (fun h ↦ MeasurableSpace.measurableSet_generateFrom h)

private lemma setIntegral_eq_zero_of_generateFrom {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : @Measure Ω m₀} {F : Ω → ℝ} (hF : Integrable F μ) {P : Set (Set Ω)}
    (hgen : m = MeasurableSpace.generateFrom P) (hpi : IsPiSystem P) (huniv : Set.univ ∈ P)
    (hzero : ∀ A ∈ P, ∫ x in A, F x ∂μ = 0) {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫ x in A, F x ∂μ = 0 := by
  induction A, hA using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic A hA => exact hzero A hA
  | compl A hAm ih =>
      have hadd := @integral_add_compl Ω ℝ m₀ _ _ F A μ (hm A hAm) hF
      have hu : ∫ x, F x ∂μ = 0 := by simpa using hzero Set.univ huniv
      rw [ih, hu] at hadd
      linarith
  | iUnion A hdis hAm ih =>
      rw [@integral_iUnion Ω ℝ m₀ _ _ F μ ℕ _ A (fun i ↦ hm _ (hAm i)) hdis hF.integrableOn]
      simp [ih]

private lemma integrable_probabilityMeasure_of_bound {S : Type*} [MeasurableSpace S]
    {F : S → ℝ} (hF : Measurable F) {K : ℝ} (hK : ∀ x, ‖F x‖ ≤ K)
    (μ : ProbabilityMeasure S) : Integrable F (μ : Measure S) :=
  Integrable.of_bound hF.aestronglyMeasurable K (ae_of_all _ hK)

private lemma measurable_integral_probabilityMeasure {S : Type*} [MeasurableSpace S]
    {F : S → ℝ} (hF : Measurable F) {K : ℝ} (hK : ∀ x, ‖F x‖ ≤ K) :
    Measurable fun μ : ProbabilityMeasure S ↦ ∫ x, F x ∂(μ : Measure S) := by
  have hpos : Measurable fun μ : ProbabilityMeasure S ↦
      (∫⁻ x, ENNReal.ofReal (F x) ∂(μ : Measure S)).toReal :=
    ((Measure.measurable_lintegral hF.ennreal_ofReal).comp measurable_subtype_coe).ennreal_toReal
  have hneg : Measurable fun μ : ProbabilityMeasure S ↦
      (∫⁻ x, ENNReal.ofReal (-F x) ∂(μ : Measure S)).toReal :=
    ((Measure.measurable_lintegral hF.neg.ennreal_ofReal).comp measurable_subtype_coe).ennreal_toReal
  rw [show (fun μ : ProbabilityMeasure S ↦ ∫ x, F x ∂(μ : Measure S)) =
      fun μ : ProbabilityMeasure S ↦ (∫⁻ x, ENNReal.ofReal (F x) ∂(μ : Measure S)).toReal -
        (∫⁻ x, ENNReal.ofReal (-F x) ∂(μ : Measure S)).toReal by
    funext μ
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (integrable_probabilityMeasure_of_bound hF hK μ)]
  exact hpos.sub hneg

open scoped Classical in
private noncomputable def regularStoppedMartingaleProblemProcess {d : ℕ}
    (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (n : ℕ) (t : ℝ≥0)
    (x : C(ℝ≥0, Fin d → ℝ)) : ℝ :=
  if (∀ k : ℕ, coefficientClock a b k x < ∞) then
    stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) t x else 0

private lemma measurableSet_forall_coefficientClock_lt_top {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b) :
    MeasurableSet {x | ∀ k : ℕ, coefficientClock a b k x < ∞} := by
  have h (k : ℕ) : MeasurableSet {x | coefficientClock a b k x < ∞} :=
    measurableSet_lt (((isProgressive_coefficientClock ha hb).adapted k).mono
      ((evalFiltration _).le k) le_rfl) measurable_const
  rw [show {x | ∀ k : ℕ, coefficientClock a b k x < ∞} =
    ⋂ k : ℕ, {x | coefficientClock a b k x < ∞} by ext; simp]
  exact MeasurableSet.iInter h

private lemma measurable_regularStoppedMartingaleProblemProcess {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (n : ℕ) (t : ℝ≥0) :
    Measurable (regularStoppedMartingaleProblemProcess a b f n t) := by
  unfold regularStoppedMartingaleProblemProcess
  apply Measurable.ite (measurableSet_forall_coefficientClock_lt_top ha hb)
  · exact ((isStronglyProgressive_martingaleProblemProcess ha hb hf).stronglyAdapted_stoppedProcess
      (isStoppingTime_clockTime ha hb n) t).measurable.mono ((evalFiltration _).le t) le_rfl
  · exact measurable_const

private lemma exists_abs_regularStoppedMartingaleProblemProcess_le {d : ℕ}
    (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)),
      |regularStoppedMartingaleProblemProcess a b f n t x| ≤ K * (n + 1) := by
  obtain ⟨K, hK⟩ := exists_abs_stoppedProcess_clockTime_le hf hc a b
  refine ⟨max K 0, le_max_right _ _, fun n t x ↦ ?_⟩
  by_cases hx : ∀ k : ℕ, coefficientClock a b k x < ∞
  · have hx' : ∀ u : ℝ≥0, coefficientClock a b u x < ∞ := fun u ↦ by
      obtain ⟨k, hk⟩ := exists_nat_ge u
      exact (coefficientClock_mono x hk).trans_lt (hx k)
    rw [regularStoppedMartingaleProblemProcess, ite_eq_left hx]
    exact (hK n x hx' t).trans
      (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity))
  · rw [regularStoppedMartingaleProblemProcess, ite_eq_right hx, abs_zero]
    positivity

private noncomputable def pastPiSystem (d : ℕ) (s : ℚ≥0) : Set (Set C(ℝ≥0, Fin d → ℝ)) :=
  (exists_countable_pastPiSystem (d := d) (s : ℝ≥0)).choose

private lemma countable_pastPiSystem (d : ℕ) (s : ℚ≥0) : (pastPiSystem d s).Countable :=
  (exists_countable_pastPiSystem (d := d) (s : ℝ≥0)).choose_spec.1

private lemma isPiSystem_pastPiSystem (d : ℕ) (s : ℚ≥0) : IsPiSystem (pastPiSystem d s) :=
  (exists_countable_pastPiSystem (d := d) (s : ℝ≥0)).choose_spec.2.1

private lemma univ_mem_pastPiSystem (d : ℕ) (s : ℚ≥0) : Set.univ ∈ pastPiSystem d s :=
  (exists_countable_pastPiSystem (d := d) (s : ℝ≥0)).choose_spec.2.2.1

private lemma generateFrom_pastPiSystem (d : ℕ) (s : ℚ≥0) :
    evalFiltration (Fin d → ℝ) (s : ℝ≥0) = MeasurableSpace.generateFrom (pastPiSystem d s) :=
  (exists_countable_pastPiSystem (d := d) (s : ℝ≥0)).choose_spec.2.2.2

private lemma measurableSet_of_mem_pastPiSystem {d : ℕ} {s : ℚ≥0} {A : Set C(ℝ≥0, Fin d → ℝ)}
    (hA : A ∈ pastPiSystem d s) : MeasurableSet[evalFiltration (Fin d → ℝ) (s : ℝ≥0)] A := by
  rw [generateFrom_pastPiSystem d s]
  exact MeasurableSpace.measurableSet_generateFrom hA

private lemma ae_regularStoppedMartingaleProblemProcess_eq {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {Q : Measure C(ℝ≥0, Fin d → ℝ)}
    (hfin : ∀ n : ℕ, ∀ᵐ x ∂Q, coefficientClock a b n x < ∞)
    (f : (Fin d → ℝ) → ℝ) (n : ℕ) (t : ℝ≥0) :
    regularStoppedMartingaleProblemProcess a b f n t =ᵐ[Q]
      stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) t := by
  filter_upwards [ae_all_iff.2 hfin] with x hx
  exact ite_eq_left hx

private lemma integrable_regularStoppedMartingaleProblemProcess {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (n : ℕ) (t : ℝ≥0) :
    Integrable (regularStoppedMartingaleProblemProcess a b f n t) Q := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_regularStoppedMartingaleProblemProcess_le a b hf hc
  exact Integrable.of_bound (measurable_regularStoppedMartingaleProblemProcess ha hb hf n t).aestronglyMeasurable
    (K * (n + 1)) (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hK n t x)

private lemma integrable_stoppedMartingaleProblemProcess {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (hfin : ∀ n : ℕ, ∀ᵐ x ∂Q, coefficientClock a b n x < ∞)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (n : ℕ) (t : ℝ≥0) :
    Integrable (stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) t) Q := by
  obtain ⟨K, hK⟩ := exists_abs_stoppedProcess_clockTime_le hf hc a b
  apply Integrable.of_bound
    (((isStronglyProgressive_martingaleProblemProcess ha hb hf).stronglyAdapted_stoppedProcess
      (isStoppingTime_clockTime ha hb n) t).measurable.mono ((evalFiltration _).le t) le_rfl).aestronglyMeasurable
    (K * (n + 1))
  filter_upwards [ae_all_iff.2 hfin] with x hx
  have hx' : ∀ u : ℝ≥0, coefficientClock a b u x < ∞ := fun u ↦ by
    obtain ⟨k, hk⟩ := exists_nat_ge u
    exact (coefficientClock_mono x hk).trans_lt (hx k)
  simpa [Real.norm_eq_abs] using hK n x hx' t

private lemma continuous_regularStoppedMartingaleProblemProcess {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    {x : C(ℝ≥0, Fin d → ℝ)} (hx : ∀ k : ℕ, coefficientClock a b k x < ∞) (n : ℕ) :
    Continuous fun t ↦ regularStoppedMartingaleProblemProcess a b f n t x := by
  have hx' : ∀ u : ℝ≥0, coefficientClock a b u x < ∞ := fun u ↦ by
    obtain ⟨k, hk⟩ := exists_nat_ge u
    exact (coefficientClock_mono x hk).trans_lt (hx k)
  have hcont := Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess
    (M := martingaleProblemProcess a b f) (continuous_martingaleProblemProcess ha hb hf hc hx') (clockTime a b n)
  have heq : (fun t ↦ regularStoppedMartingaleProblemProcess a b f n t x) =
      fun t ↦ stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) t x := by
    funext t
    exact ite_eq_left hx
  rw [heq]
  exact hcont

private lemma setIntegral_regularStopped_sub_eq_zero_iff {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (hfin : ∀ n : ℕ, ∀ᵐ x ∂Q, coefficientClock a b n x < ∞)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (n : ℕ) (s t : ℝ≥0) {A : Set C(ℝ≥0, Fin d → ℝ)} (hA : MeasurableSet A) :
    (∫ x in A, (regularStoppedMartingaleProblemProcess a b f n s x -
      regularStoppedMartingaleProblemProcess a b f n t x) ∂Q = 0) ↔
    (∫ x in A, stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) s x ∂Q) =
      ∫ x in A, stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) t x ∂Q := by
  have heq : (∫ x in A, (regularStoppedMartingaleProblemProcess a b f n s x -
      regularStoppedMartingaleProblemProcess a b f n t x) ∂Q) =
      ∫ x in A, (stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) s x -
        stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) t x) ∂Q := by
    apply setIntegral_congr_ae hA
    filter_upwards [ae_regularStoppedMartingaleProblemProcess_eq hfin f n s,
      ae_regularStoppedMartingaleProblemProcess_eq hfin f n t] with x hxs hxt hxA
    rw [hxs, hxt]
  rw [heq, integral_sub (integrable_stoppedMartingaleProblemProcess ha hb hfin hf hc n s).integrableOn
    (integrable_stoppedMartingaleProblemProcess ha hb hfin hf hc n t).integrableOn, sub_eq_zero]

private lemma tendsto_setIntegral_regularStopped_sub {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (hfin : ∀ n : ℕ, ∀ᵐ x ∂Q, coefficientClock a b n x < ∞)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (n : ℕ)
    {A : Set C(ℝ≥0, Fin d → ℝ)} (hA : MeasurableSet A)
    {u v : ℕ → ℝ≥0} {s t : ℝ≥0} (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun k ↦ ∫ x in A, (regularStoppedMartingaleProblemProcess a b f n (u k) x -
      regularStoppedMartingaleProblemProcess a b f n (v k) x) ∂Q) atTop
      (𝓝 (∫ x in A, (regularStoppedMartingaleProblemProcess a b f n s x -
        regularStoppedMartingaleProblemProcess a b f n t x) ∂Q)) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_regularStoppedMartingaleProblemProcess_le a b hf hc
  simp only [← integral_indicator hA]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * (K * (n + 1)))
  · intro k
    exact (((measurable_regularStoppedMartingaleProblemProcess ha hb hf n (u k)).sub
      (measurable_regularStoppedMartingaleProblemProcess ha hb hf n (v k))).indicator hA).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    apply ae_of_all
    intro x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs]
      calc |regularStoppedMartingaleProblemProcess a b f n (u k) x -
          regularStoppedMartingaleProblemProcess a b f n (v k) x|
          ≤ |regularStoppedMartingaleProblemProcess a b f n (u k) x| +
            |regularStoppedMartingaleProblemProcess a b f n (v k) x| := abs_sub _ _
        _ ≤ K * (n + 1) + K * (n + 1) := add_le_add (hK n (u k) x) (hK n (v k) x)
        _ = 2 * (K * (n + 1)) := by ring
    · simp [hx, mul_nonneg hK0 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  · filter_upwards [ae_all_iff.2 hfin] with x hx
    by_cases hxA : x ∈ A
    · simp only [Set.indicator_of_mem hxA]
      exact ((continuous_regularStoppedMartingaleProblemProcess ha hb hf hc hx n).continuousAt.tendsto.comp hu).sub
        ((continuous_regularStoppedMartingaleProblemProcess ha hb hf hc hx n).continuousAt.tendsto.comp hv)
    · simp [hxA]

private lemma setIntegral_regularStopped_sub_eq_zero_of_martingale {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (hfin : ∀ n : ℕ, ∀ᵐ x ∂Q, coefficientClock a b n x < ∞)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (n : ℕ)
    (hM : Martingale (stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n))
      (evalFiltration (Fin d → ℝ)) Q)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set C(ℝ≥0, Fin d → ℝ)}
    (hA : MeasurableSet[evalFiltration (Fin d → ℝ) s] A) :
    ∫ x in A, (regularStoppedMartingaleProblemProcess a b f n s x -
      regularStoppedMartingaleProblemProcess a b f n t x) ∂Q = 0 :=
  (setIntegral_regularStopped_sub_eq_zero_iff ha hb hfin hf hc n s t
    ((evalFiltration _).le s A hA)).2 (hM.setIntegral_eq hst hA)

private lemma setIntegral_regularStopped_sub_eq_zero_rat {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (n : ℕ)
    (htest : ∀ q r : ℚ≥0, q < r → ∀ A ∈ pastPiSystem d q,
      ∫ x in A, (regularStoppedMartingaleProblemProcess a b f n (q : ℝ≥0) x -
        regularStoppedMartingaleProblemProcess a b f n (r : ℝ≥0) x) ∂Q = 0)
    (q r : ℚ≥0) (hqr : q < r) {A : Set C(ℝ≥0, Fin d → ℝ)}
    (hA : MeasurableSet[evalFiltration (Fin d → ℝ) (q : ℝ≥0)] A) :
    ∫ x in A, (regularStoppedMartingaleProblemProcess a b f n (q : ℝ≥0) x -
      regularStoppedMartingaleProblemProcess a b f n (r : ℝ≥0) x) ∂Q = 0 := by
  exact setIntegral_eq_zero_of_generateFrom (m₀ := inferInstance)
    (m := evalFiltration (Fin d → ℝ) (q : ℝ≥0)) ((evalFiltration _).le (q : ℝ≥0)) (μ := Q)
    (F := fun x ↦ regularStoppedMartingaleProblemProcess a b f n (q : ℝ≥0) x -
      regularStoppedMartingaleProblemProcess a b f n (r : ℝ≥0) x)
    ((integrable_regularStoppedMartingaleProblemProcess ha hb hf hc n (q : ℝ≥0)).sub
      (integrable_regularStoppedMartingaleProblemProcess ha hb hf hc n (r : ℝ≥0)))
    (generateFrom_pastPiSystem d q) (isPiSystem_pastPiSystem d q) (univ_mem_pastPiSystem d q)
    (htest q r hqr) hA

private lemma setIntegral_regularStopped_sub_eq_zero_rat_left {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (hfin : ∀ n : ℕ, ∀ᵐ x ∂Q, coefficientClock a b n x < ∞)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (n : ℕ)
    (htest : ∀ q r : ℚ≥0, q < r → ∀ A ∈ pastPiSystem d q,
      ∫ x in A, (regularStoppedMartingaleProblemProcess a b f n (q : ℝ≥0) x -
        regularStoppedMartingaleProblemProcess a b f n (r : ℝ≥0) x) ∂Q = 0)
    (q : ℚ≥0) (t : ℝ≥0) (hqt : (q : ℝ≥0) < t) {A : Set C(ℝ≥0, Fin d → ℝ)}
    (hA : MeasurableSet[evalFiltration (Fin d → ℝ) (q : ℝ≥0)] A) :
    ∫ x in A, (regularStoppedMartingaleProblemProcess a b f n (q : ℝ≥0) x -
      regularStoppedMartingaleProblemProcess a b f n t x) ∂Q = 0 := by
  obtain ⟨v, hvanti, hvt, hvlim⟩ := Kallenberg.Internal.Semimartingales.exists_antitone_nnrat_tendsto_nhdsGT t
  have hv : Tendsto (fun k ↦ (v k : ℝ≥0)) atTop (𝓝 t) := (tendsto_nhdsWithin_iff.1 hvlim).1
  have hev : ∀ᶠ k in atTop, q < v k := by
    have h := (tendsto_order.1 hv).1 (q : ℝ≥0) hqt
    exact h.mono fun k hk ↦ by exact_mod_cast hk
  have hlim := tendsto_setIntegral_regularStopped_sub (u := fun _ ↦ (q : ℝ≥0))
    (v := fun k ↦ (v k : ℝ≥0)) (s := (q : ℝ≥0)) (t := t) ha hb hfin hf hc n
    ((evalFiltration _).le (q : ℝ≥0) A hA) tendsto_const_nhds hv
  have hzero : (fun k ↦ ∫ x in A, (regularStoppedMartingaleProblemProcess a b f n (q : ℝ≥0) x -
      regularStoppedMartingaleProblemProcess a b f n (v k : ℝ≥0) x) ∂Q) =ᶠ[atTop] fun _ ↦ 0 :=
    hev.mono fun k hk ↦ setIntegral_regularStopped_sub_eq_zero_rat ha hb hf hc n htest q (v k) hk hA
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm)

private lemma setIntegral_regularStopped_sub_eq_zero_real {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (hfin : ∀ n : ℕ, ∀ᵐ x ∂Q, coefficientClock a b n x < ∞)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (n : ℕ)
    (htest : ∀ q r : ℚ≥0, q < r → ∀ A ∈ pastPiSystem d q,
      ∫ x in A, (regularStoppedMartingaleProblemProcess a b f n (q : ℝ≥0) x -
        regularStoppedMartingaleProblemProcess a b f n (r : ℝ≥0) x) ∂Q = 0)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set C(ℝ≥0, Fin d → ℝ)}
    (hA : MeasurableSet[evalFiltration (Fin d → ℝ) s] A) :
    ∫ x in A, (regularStoppedMartingaleProblemProcess a b f n s x -
      regularStoppedMartingaleProblemProcess a b f n t x) ∂Q = 0 := by
  by_cases hse : s = t
  · subst t
    simp
  have hlt : s < t := lt_of_le_of_ne hst hse
  obtain ⟨u, huanti, hus, hulim⟩ := Kallenberg.Internal.Semimartingales.exists_antitone_nnrat_tendsto_nhdsGT s
  have hu : Tendsto (fun k ↦ (u k : ℝ≥0)) atTop (𝓝 s) := (tendsto_nhdsWithin_iff.1 hulim).1
  have hev : ∀ᶠ k in atTop, (u k : ℝ≥0) < t := (tendsto_order.1 hu).2 t hlt
  have hlim := tendsto_setIntegral_regularStopped_sub (u := fun k ↦ (u k : ℝ≥0))
    (v := fun _ ↦ t) (s := s) (t := t) ha hb hfin hf hc n
    ((evalFiltration _).le s A hA) hu tendsto_const_nhds
  have hzero : (fun k ↦ ∫ x in A, (regularStoppedMartingaleProblemProcess a b f n (u k : ℝ≥0) x -
      regularStoppedMartingaleProblemProcess a b f n t x) ∂Q) =ᶠ[atTop] fun _ ↦ 0 :=
    hev.mono fun k hk ↦ setIntegral_regularStopped_sub_eq_zero_rat_left ha hb hfin hf hc n htest (u k) t hk
      (((evalFiltration _).mono (hus k).le) A hA)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm)

private lemma martingale_stopped_iff_rat_test {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (hfin : ∀ n : ℕ, ∀ᵐ x ∂Q, coefficientClock a b n x < ∞)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (n : ℕ) :
    Martingale (stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n))
      (evalFiltration (Fin d → ℝ)) Q ↔
    ∀ q r : ℚ≥0, q < r → ∀ A ∈ pastPiSystem d q,
      ∫ x in A, (regularStoppedMartingaleProblemProcess a b f n (q : ℝ≥0) x -
        regularStoppedMartingaleProblemProcess a b f n (r : ℝ≥0) x) ∂Q = 0 := by
  constructor
  · intro hM q r hqr A hA
    exact setIntegral_regularStopped_sub_eq_zero_of_martingale ha hb hfin hf hc n hM
      (by exact_mod_cast hqr.le) (measurableSet_of_mem_pastPiSystem hA)
  · intro htest
    refine ⟨(isStronglyProgressive_martingaleProblemProcess ha hb hf).stronglyAdapted_stoppedProcess
      (isStoppingTime_clockTime ha hb n), fun s t hst ↦ ?_⟩
    symm
    apply ae_eq_condExp_of_forall_setIntegral_eq ((evalFiltration _).le s)
      (integrable_stoppedMartingaleProblemProcess ha hb hfin hf hc n t)
      (fun A _ _ ↦ (integrable_stoppedMartingaleProblemProcess ha hb hfin hf hc n s).integrableOn)
    · intro A hA _
      exact (setIntegral_regularStopped_sub_eq_zero_iff ha hb hfin hf hc n s t
        ((evalFiltration _).le s A hA)).1
        (setIntegral_regularStopped_sub_eq_zero_real ha hb hfin hf hc n htest hst hA)
    · exact ((isStronglyProgressive_martingaleProblemProcess ha hb hf).stronglyAdapted_stoppedProcess
        (isStoppingTime_clockTime ha hb n) s).aestronglyMeasurable

private lemma isLocalMartingaleProblemLaw_iff_countable_test {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (Q : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) :
    IsLocalMartingaleProblemLaw a b (Q : Measure C(ℝ≥0, Fin d → ℝ)) ↔
      (∀ n : ℕ, (Q : Measure C(ℝ≥0, Fin d → ℝ)) {x | ¬ coefficientClock a b n x < ∞} = 0) ∧
      ∀ f ∈ cutoffFamily d, ∀ n : ℕ, ∀ q r : ℚ≥0, q < r → ∀ A ∈ pastPiSystem d q,
        ∫ x in A, (regularStoppedMartingaleProblemProcess a b f n (q : ℝ≥0) x -
          regularStoppedMartingaleProblemProcess a b f n (r : ℝ≥0) x) ∂(Q : Measure C(ℝ≥0, Fin d → ℝ)) = 0 := by
  constructor
  · intro hQ
    obtain ⟨hfin, hM⟩ := (isLocalMartingaleProblemLaw_iff_forall_martingale ha hb).1 hQ
    refine ⟨fun n ↦ ae_iff.1 (hfin n), fun f hf n ↦ ?_⟩
    exact (martingale_stopped_iff_rat_test ha hb hfin (contDiff_two_of_mem_smoothCompactSupport
      (cutoffFamily_subset_smoothCompactSupport d hf)) (cutoffFamily_subset_smoothCompactSupport d hf).2 n).1
      (hM f (cutoffFamily_subset_smoothCompactSupport d hf) n)
  · rintro ⟨hfin, htest⟩
    have hfin' : ∀ n : ℕ, ∀ᵐ x ∂(Q : Measure C(ℝ≥0, Fin d → ℝ)), coefficientClock a b n x < ∞ :=
      fun n ↦ ae_iff.2 (hfin n)
    exact isLocalMartingaleProblemLaw_of_cutoffFamily ha hb hfin' fun f hf n ↦
      (martingale_stopped_iff_rat_test ha hb hfin' (contDiff_two_of_mem_smoothCompactSupport
        (cutoffFamily_subset_smoothCompactSupport d hf)) (cutoffFamily_subset_smoothCompactSupport d hf).2 n).2
        (htest f hf n)

private local instance countable_coe_cutoffFamily (d : ℕ) : Countable (cutoffFamily d) :=
  (countable_cutoffFamily d).to_subtype

private local instance countable_coe_pastPiSystem (d : ℕ) (q : ℚ≥0) : Countable (pastPiSystem d q) :=
  (countable_pastPiSystem d q).to_subtype

private lemma measurableSet_not_coefficientClock_lt_top {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b) (n : ℕ) :
    MeasurableSet {x : C(ℝ≥0, Fin d → ℝ) | ¬ coefficientClock a b n x < ∞} := by
  have hlt : MeasurableSet {x | coefficientClock a b n x < ∞} :=
    measurableSet_lt (((isProgressive_coefficientClock ha hb).adapted n).mono
      ((evalFiltration _).le n) le_rfl) measurable_const
  exact hlt.compl

private lemma exists_abs_regularStopped_sub_le {d : ℕ}
    (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (q r : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)),
      |regularStoppedMartingaleProblemProcess a b f n q x -
        regularStoppedMartingaleProblemProcess a b f n r x| ≤ 2 * (K * (n + 1)) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_regularStoppedMartingaleProblemProcess_le a b hf hc
  refine ⟨K, hK0, fun n q r x ↦ ?_⟩
  calc |regularStoppedMartingaleProblemProcess a b f n q x -
        regularStoppedMartingaleProblemProcess a b f n r x|
      ≤ |regularStoppedMartingaleProblemProcess a b f n q x| +
        |regularStoppedMartingaleProblemProcess a b f n r x| := abs_sub _ _
    _ ≤ K * (n + 1) + K * (n + 1) := add_le_add (hK n q x) (hK n r x)
    _ = 2 * (K * (n + 1)) := by ring

private lemma integral_bind_eq_of_bounded {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {κ : Kernel α β} [IsMarkovKernel κ]
    {F : β → ℝ} (hF : Measurable F) {K : ℝ} (hK : ∀ x, ‖F x‖ ≤ K) :
    ∫ x, F x ∂(μ.bind κ) = ∫ a, ∫ x, F x ∂(κ a) ∂μ := by
  let G : α × β → ℝ := fun p ↦ F p.2
  have hGm : Measurable G := hF.comp measurable_snd
  have hGb : ∀ p, ‖G p‖ ≤ K := fun p ↦ hK p.2
  have hInt : Integrable G (μ ⊗ₘ κ) :=
    Integrable.of_bound hGm.aestronglyMeasurable K (ae_of_all _ hGb)
  have hmap : ∫ z, F z ∂((μ ⊗ₘ κ).snd) = ∫ p, G p ∂(μ ⊗ₘ κ) := by
    rw [Measure.snd]
    exact integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable
  calc ∫ x, F x ∂(μ.bind κ) = ∫ x, F x ∂(κ ∘ₘ μ) := rfl
    _ = ∫ x, F x ∂((μ ⊗ₘ κ).snd) := by rw [Measure.snd_compProd]
    _ = ∫ p, G p ∂(μ ⊗ₘ κ) := hmap
    _ = ∫ a, ∫ x, G (a, x) ∂(κ a) ∂μ := Measure.integral_compProd hInt
    _ = ∫ a, ∫ x, F x ∂(κ a) ∂μ := rfl

private lemma isLocalMartingaleProblemLaw_bind_of_forall {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, IsLocalMartingaleProblemLaw a b (κ x))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    IsLocalMartingaleProblemLaw a b (μ.bind κ) := by
  have : IsProbabilityMeasure (μ.bind κ) := by
    show IsProbabilityMeasure (κ ∘ₘ μ)
    infer_instance
  let Q : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) := ⟨μ.bind κ, inferInstance⟩
  change IsLocalMartingaleProblemLaw a b (Q : Measure C(ℝ≥0, Fin d → ℝ))
  rw [isLocalMartingaleProblemLaw_iff_countable_test ha hb Q]
  constructor
  · intro n
    have hzero : ∀ x, κ x {γ | ¬ coefficientClock a b n γ < ∞} = 0 := fun x ↦ by
      let Qx : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) := ⟨κ x, inferInstance⟩
      exact ((isLocalMartingaleProblemLaw_iff_countable_test ha hb Qx).1 (hκ x)).1 n
    change (μ.bind κ) {γ | ¬ coefficientClock a b n γ < ∞} = 0
    rw [Measure.bind_apply (measurableSet_not_coefficientClock_lt_top ha hb n)
      (Kernel.aemeasurable κ)]
    have hset : {γ : C(ℝ≥0, Fin d → ℝ) | ¬ coefficientClock a b n γ < ∞} =
        {γ | coefficientClock a b n γ = ∞} := by
      ext γ; simp [lt_top_iff_ne_top]
    have hzero' : ∀ x, κ x {γ | coefficientClock a b n γ = ∞} = 0 := fun x ↦ by
      rw [← hset]; exact hzero x
    simp [hzero']
  · intro f hf n q r hqr A hA
    let Δ : C(ℝ≥0, Fin d → ℝ) → ℝ := fun γ ↦
      regularStoppedMartingaleProblemProcess a b f n (q : ℝ≥0) γ -
        regularStoppedMartingaleProblemProcess a b f n (r : ℝ≥0) γ
    have hAm : MeasurableSet A := (evalFiltration _).le _ A (measurableSet_of_mem_pastPiSystem hA)
    have hfs := cutoffFamily_subset_smoothCompactSupport d hf
    have hf' : ContDiff ℝ 2 (f : (Fin d → ℝ) → ℝ) := contDiff_two_of_mem_smoothCompactSupport hfs
    have hc : HasCompactSupport (f : (Fin d → ℝ) → ℝ) := hfs.2
    have hΔm : Measurable Δ :=
      (measurable_regularStoppedMartingaleProblemProcess ha hb hf' n (q : ℝ≥0)).sub
        (measurable_regularStoppedMartingaleProblemProcess ha hb hf' n (r : ℝ≥0))
    have hGm : Measurable (Set.indicator A Δ) := hΔm.indicator hAm
    obtain ⟨K, hK0, hK⟩ := exists_abs_regularStopped_sub_le a b hf' hc
    have hGbound : ∀ γ, ‖Set.indicator A Δ γ‖ ≤ 2 * (K * (n + 1)) := fun γ ↦ by
      by_cases hγ : γ ∈ A
      · rw [Set.indicator_of_mem hγ, Real.norm_eq_abs]
        exact hK n (q : ℝ≥0) (r : ℝ≥0) γ
      · rw [Set.indicator_of_notMem hγ, norm_zero]
        have : 0 ≤ K * (n + 1) := mul_nonneg hK0 (by positivity)
        positivity
    have hzero_x : ∀ x, ∫ γ, Set.indicator A Δ γ ∂κ x = 0 := by
      intro x
      rw [integral_indicator hAm]
      let Qx : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) := ⟨κ x, inferInstance⟩
      exact ((isLocalMartingaleProblemLaw_iff_countable_test ha hb Qx).1 (hκ x)).2 f hf n q r hqr A hA
    calc ∫ γ in A, Δ γ ∂(μ.bind κ)
        = ∫ γ, Set.indicator A Δ γ ∂(μ.bind κ) := (integral_indicator hAm).symm
      _ = ∫ x, ∫ γ, Set.indicator A Δ γ ∂κ x ∂μ :=
            integral_bind_eq_of_bounded hGm hGbound
      _ = 0 := by simp [hzero_x]

private lemma ae_condDistrib_coefficientClock {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    (hμ : Q.map (fun γ ↦ γ 0) = μ)
    (hQ : IsLocalMartingaleProblemLaw a b Q) :
    ∀ᵐ x ∂μ, ∀ n : ℕ,
      condDistrib (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ)) (fun γ ↦ γ 0) Q x
        {γ | ¬ coefficientClock a b n γ < ∞} = 0 := by
  let K : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ) :=
    condDistrib (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ)) (fun γ ↦ γ 0) Q
  have hXm : Measurable (fun γ : C(ℝ≥0, Fin d → ℝ) ↦ γ 0) := measurable_eval 0
  have hdis : μ ⊗ₘ K = Q.map (fun γ ↦ ((fun γ : C(ℝ≥0, Fin d → ℝ) ↦ γ 0) γ, γ)) := by
    have h := compProd_map_condDistrib (μ := Q) (X := fun γ : C(ℝ≥0, Fin d → ℝ) ↦ γ 0)
      (Y := (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ))) hXm.aemeasurable measurable_id.aemeasurable
    rwa [hμ] at h
  have hbind : K ∘ₘ μ = Q := by
    rw [← Measure.snd_compProd μ K, hdis]
    simpa using Measure.snd_map_prodMk (μ := Q) (X := fun γ : C(ℝ≥0, Fin d → ℝ) ↦ γ 0)
      (Y := (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ))) hXm measurable_id
  have hQfin : ∀ n : ℕ, Q {γ | ¬ coefficientClock a b n γ < ∞} = 0 := by
    let Qp : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) := ⟨Q, inferInstance⟩
    intro n
    exact ((isLocalMartingaleProblemLaw_iff_countable_test ha hb Qp).1 hQ).1 n
  rw [ae_all_iff]
  intro n
  have hBm := measurableSet_not_coefficientClock_lt_top ha hb n
  have hKm : Measurable fun x : Fin d → ℝ ↦ K x {γ | ¬ coefficientClock a b n γ < ∞} :=
    Kernel.measurable_coe K hBm
  have hlin : ∫⁻ x, K x {γ | ¬ coefficientClock a b n γ < ∞} ∂μ = 0 := by
    calc ∫⁻ x, K x {γ | ¬ coefficientClock a b n γ < ∞} ∂μ
        = (μ.bind K) {γ | ¬ coefficientClock a b n γ < ∞} :=
            (Measure.bind_apply hBm (Kernel.aemeasurable K)).symm
      _ = Q {γ | ¬ coefficientClock a b n γ < ∞} := by rw [← hbind]
      _ = 0 := hQfin n
  filter_upwards [(lintegral_eq_zero_iff hKm).1 hlin] with x hx
  exact hx

private lemma ae_condDistrib_map_eval_zero {d : ℕ}
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    {μ : Measure (Fin d → ℝ)} (hμ : Q.map (fun γ ↦ γ 0) = μ) :
    ∀ᵐ x ∂μ,
      (condDistrib (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ)) (fun γ ↦ γ 0) Q x).map
        (fun γ ↦ γ 0) = Measure.dirac x := by
  let X : C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ := fun γ ↦ γ 0
  let K : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ) :=
    condDistrib (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ)) X Q
  have hXm : Measurable X := measurable_eval 0
  have hself := condDistrib_self (μ := Q) (Y := X) hXm.aemeasurable
  have hcomp := condDistrib_comp (μ := Q) (X := X)
    (Y := (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ))) hXm.aemeasurable
    measurable_id.aemeasurable (f := X) hXm
  have hKmap : K.map X =ᵐ[μ] Kernel.id := by
    rw [hμ] at hself hcomp
    have hcomp' : condDistrib X X Q =ᵐ[μ] K.map X := by
      simpa [K, Function.comp_def] using hcomp
    exact hcomp'.symm.trans hself
  filter_upwards [hKmap] with x hx
  rw [Kernel.map_apply K hXm x, Kernel.id_apply x] at hx
  exact hx

private lemma ae_condDistrib_setIntegral_regularStopped_sub_eq_zero {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    (hμ : Q.map (fun γ ↦ γ 0) = μ)
    (hQ : IsLocalMartingaleProblemLaw a b Q) :
    ∀ᵐ x ∂μ, ∀ (f : cutoffFamily d) (n : ℕ) (q r : ℚ≥0) (_ : q < r) (A : pastPiSystem d q),
      ∫ γ in (A : Set C(ℝ≥0, Fin d → ℝ)),
        (regularStoppedMartingaleProblemProcess a b (f : C₀(Fin d → ℝ, ℝ)) n (q : ℝ≥0) γ -
          regularStoppedMartingaleProblemProcess a b (f : C₀(Fin d → ℝ, ℝ)) n (r : ℝ≥0) γ) ∂
        (condDistrib (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ)) (fun γ ↦ γ 0) Q x) = 0 := by
  let X : C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ := fun γ ↦ γ 0
  let K : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ) :=
    condDistrib (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ)) X Q
  have hXm : Measurable X := measurable_eval 0
  have hdis : μ ⊗ₘ K = Q.map (fun γ ↦ (X γ, γ)) := by
    have h := compProd_map_condDistrib (μ := Q) (X := X)
      (Y := (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ))) hXm.aemeasurable measurable_id.aemeasurable
    rwa [hμ] at h
  have hbind : K ∘ₘ μ = Q := by
    rw [← Measure.snd_compProd μ K, hdis]
    simpa using Measure.snd_map_prodMk (μ := Q) (X := X)
      (Y := (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ))) hXm measurable_id
  let Qp : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) := ⟨Q, inferInstance⟩
  have hQc := (isLocalMartingaleProblemLaw_iff_countable_test ha hb Qp).1 hQ
  have hQfin : ∀ n : ℕ, ∀ᵐ γ ∂Q, coefficientClock a b n γ < ∞ :=
    fun n ↦ ae_iff.2 (hQc.1 n)
  rw [ae_all_iff]
  intro f
  rw [ae_all_iff]
  intro n
  rw [ae_all_iff]
  intro q
  rw [ae_all_iff]
  intro r
  rw [ae_all_iff]
  intro hqr
  rw [ae_all_iff]
  intro A
  let fη : (Fin d → ℝ) → ℝ := (f : C₀(Fin d → ℝ, ℝ))
  have hfs := cutoffFamily_subset_smoothCompactSupport d f.2
  have hf' : ContDiff ℝ 2 fη := contDiff_two_of_mem_smoothCompactSupport hfs
  have hc : HasCompactSupport fη := hfs.2
  let Δ : C(ℝ≥0, Fin d → ℝ) → ℝ := fun γ ↦
    regularStoppedMartingaleProblemProcess a b fη n (q : ℝ≥0) γ -
      regularStoppedMartingaleProblemProcess a b fη n (r : ℝ≥0) γ
  have hAm : MeasurableSet (A : Set C(ℝ≥0, Fin d → ℝ)) :=
    (evalFiltration _).le _ _ (measurableSet_of_mem_pastPiSystem A.2)
  have hΔm : Measurable Δ :=
    (measurable_regularStoppedMartingaleProblemProcess ha hb hf' n (q : ℝ≥0)).sub
      (measurable_regularStoppedMartingaleProblemProcess ha hb hf' n (r : ℝ≥0))
  let G : C(ℝ≥0, Fin d → ℝ) → ℝ := Set.indicator (A : Set C(ℝ≥0, Fin d → ℝ)) Δ
  have hGm : Measurable G := hΔm.indicator hAm
  obtain ⟨K₀, hK₀, hK⟩ := exists_abs_regularStopped_sub_le a b hf' hc
  have hGbound : ∀ γ, ‖G γ‖ ≤ 2 * (K₀ * (n + 1)) := fun γ ↦ by
    by_cases hγ : γ ∈ (A : Set C(ℝ≥0, Fin d → ℝ))
    · dsimp [G]
      rw [Set.indicator_of_mem hγ]
      exact hK n (q : ℝ≥0) (r : ℝ≥0) γ
    · dsimp [G]
      rw [Set.indicator_of_notMem hγ]
      have : 0 ≤ 2 * (K₀ * (n + 1)) := by
        have : 0 ≤ K₀ * (n + 1) := mul_nonneg hK₀ (by positivity)
        positivity
      simpa using this
  let g : (Fin d → ℝ) → ℝ := fun x ↦ ∫ γ, G γ ∂K x
  have hgm : StronglyMeasurable g := by
    dsimp [g]
    exact hGm.stronglyMeasurable.integral_kernel
  have hgi : ∀ x, Integrable G (K x) := fun x ↦
    Integrable.of_bound hGm.aestronglyMeasurable _ (ae_of_all _ hGbound)
  have hgbound : ∀ x, ‖g x‖ ≤ 2 * (K₀ * (n + 1)) := fun x ↦ by
    calc ‖g x‖ = ‖∫ γ, G γ ∂K x‖ := rfl
      _ ≤ ∫ γ, ‖G γ‖ ∂K x := norm_integral_le_integral_norm (μ := K x) G
      _ ≤ ∫ γ, (2 * (K₀ * (n + 1))) ∂K x :=
            integral_mono (hgi x).norm (integrable_const _) hGbound
      _ = 2 * (K₀ * (n + 1)) := by simp
  have hgInt : Integrable g μ :=
    Integrable.of_bound hgm.measurable.aestronglyMeasurable _ (ae_of_all _ hgbound)
  have hDI : ∀ D : Set (Fin d → ℝ), MeasurableSet D → ∫ x in D, g x ∂μ = 0 := by
    intro D hD
    let χ : (Fin d → ℝ) → ℝ := Set.indicator D (fun _ ↦ (1 : ℝ))
    let H : (Fin d → ℝ) × C(ℝ≥0, Fin d → ℝ) → ℝ := fun p ↦ χ p.1 * G p.2
    have hχm : Measurable χ := measurable_const.indicator hD
    have hHm : Measurable H := (hχm.comp measurable_fst).mul (hGm.comp measurable_snd)
    have hHbound : ∀ p, ‖H p‖ ≤ 2 * (K₀ * (n + 1)) := fun p ↦ by
      by_cases hp : p.1 ∈ D
      · simp only [H, χ, Set.indicator_of_mem hp, one_mul]
        exact hGbound p.2
      · simp only [H, χ, Set.indicator_of_notMem hp, zero_mul, norm_zero]
        have : 0 ≤ K₀ * (n + 1) := mul_nonneg hK₀ (by positivity)
        positivity
    have hHInt : Integrable H (μ ⊗ₘ K) :=
      Integrable.of_bound hHm.aestronglyMeasurable _ (ae_of_all _ hHbound)
    have hXD : MeasurableSet[evalFiltration (Fin d → ℝ) (0 : ℝ≥0)] (X ⁻¹' D) :=
      (measurable_eval_evalFiltration (d := d) (0 : ℝ≥0)) hD
    have hXD' : MeasurableSet[evalFiltration (Fin d → ℝ) (q : ℝ≥0)] (X ⁻¹' D) :=
      ((evalFiltration (Fin d → ℝ)).mono (by positivity)) _ hXD
    have hBm : MeasurableSet[evalFiltration (Fin d → ℝ) (q : ℝ≥0)]
        ((X ⁻¹' D) ∩ (A : Set C(ℝ≥0, Fin d → ℝ))) :=
      hXD'.inter (measurableSet_of_mem_pastPiSystem A.2)
    have hHgraph : ∀ γ : C(ℝ≥0, Fin d → ℝ),
        H (X γ, γ) = ((X ⁻¹' D) ∩ (A : Set C(ℝ≥0, Fin d → ℝ))).indicator Δ γ := by
      intro γ
      by_cases hDγ : X γ ∈ D <;> by_cases hAγ : γ ∈ (A : Set C(ℝ≥0, Fin d → ℝ)) <;>
        simp [H, χ, G, Set.indicator, Set.mem_preimage, hDγ, hAγ]
    calc ∫ x in D, g x ∂μ
        = ∫ x, χ x * g x ∂μ := by
            rw [← integral_indicator hD]
            apply integral_congr_ae
            exact ae_of_all _ fun x ↦ by
              by_cases hx : x ∈ D <;> simp [χ, Set.indicator, hx]
      _ = ∫ x, ∫ γ, H (x, γ) ∂K x ∂μ := by
            apply integral_congr_ae
            exact ae_of_all _ fun x ↦ by
              dsimp [H, g]
              rw [integral_const_mul]
      _ = ∫ p, H p ∂(μ ⊗ₘ K) := (Measure.integral_compProd hHInt).symm
      _ = ∫ γ, H (X γ, γ) ∂Q := by
            rw [hdis]
            exact integral_map ((measurable_eval 0).prodMk measurable_id).aemeasurable
              hHm.aestronglyMeasurable
      _ = ∫ γ, ((X ⁻¹' D) ∩ (A : Set C(ℝ≥0, Fin d → ℝ))).indicator Δ γ ∂Q :=
            integral_congr_ae (ae_of_all _ hHgraph)
      _ = ∫ γ in (X ⁻¹' D) ∩ (A : Set C(ℝ≥0, Fin d → ℝ)), Δ γ ∂Q :=
            integral_indicator ((evalFiltration (Fin d → ℝ)).le (q : ℝ≥0) _ hBm)
      _ = 0 :=
            setIntegral_regularStopped_sub_eq_zero_real ha hb hQfin hf' hc n
              (hQc.2 (f : C₀(Fin d → ℝ, ℝ)) f.2 n) (by exact_mod_cast hqr.le) hBm
  have hgaezero : g =ᵐ[μ] 0 :=
    hgInt.ae_eq_zero_of_forall_setIntegral_eq_zero (fun D hD _ ↦ hDI D hD)
  filter_upwards [hgaezero] with x hx
  have hEq : ∫ γ in (A : Set C(ℝ≥0, Fin d → ℝ)), Δ γ ∂K x = g x := by
    dsimp [g, G]
    rw [← integral_indicator hAm]
  rw [hEq]
  simpa using hx

/-- Step for [kallenberg2021], Theorem 32.10: if a probability measure `Q` solves the local
martingale problem with initial law `μ`, then `μ`-almost every conditional law of the path given its
initial value solves the local martingale problem. -/
theorem ae_isLocalMartingaleProblemLaw_condDistrib {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    (hQ : IsLocalMartingaleProblemLaw a b Q)
    (hμ : Q.map (fun γ ↦ γ 0) = μ) :
    ∀ᵐ x ∂μ,
      IsLocalMartingaleProblemLaw a b
        (condDistrib (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ)) (fun γ ↦ γ 0) Q x) := by
  have hclock := ae_condDistrib_coefficientClock ha hb hμ hQ
  have htest := ae_condDistrib_setIntegral_regularStopped_sub_eq_zero ha hb hμ hQ
  filter_upwards [hclock, htest] with x hxclock hxtest
  let Qx : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) :=
    ⟨condDistrib (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ)) (fun γ ↦ γ 0) Q x,
      inferInstance⟩
  have hcond :
      (∀ n : ℕ, (Qx : Measure C(ℝ≥0, Fin d → ℝ)) {γ | ¬ coefficientClock a b n γ < ∞} = 0) ∧
        ∀ f ∈ cutoffFamily d, ∀ (n : ℕ) (q r : ℚ≥0), q < r → ∀ A ∈ pastPiSystem d q,
          ∫ γ in A,
            (regularStoppedMartingaleProblemProcess a b (f : C₀(Fin d → ℝ, ℝ)) n (q : ℝ≥0) γ -
              regularStoppedMartingaleProblemProcess a b (f : C₀(Fin d → ℝ, ℝ)) n (r : ℝ≥0) γ) ∂
            (Qx : Measure C(ℝ≥0, Fin d → ℝ)) = 0 := by
    refine ⟨hxclock, ?_⟩
    intro f hf n q r hqr A hA
    exact hxtest ⟨f, hf⟩ n q r hqr ⟨A, hA⟩
  have hlaw := (isLocalMartingaleProblemLaw_iff_countable_test ha hb Qx).2 hcond
  exact hlaw

private lemma map_eval_zero_bind_of_map_eval_zero_dirac {d : ℕ}
    {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ x, (κ x).map (fun γ ↦ γ 0) = Measure.dirac x)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    (μ.bind κ).map (fun γ : C(ℝ≥0, Fin d → ℝ) ↦ γ 0) = μ := by
  let X : C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ := fun γ ↦ γ 0
  have hXm : Measurable X := measurable_eval 0
  have hmap := Measure.map_bind (m := μ) (f := fun x : Fin d → ℝ ↦ κ x) (g := X)
    (Kernel.aemeasurable κ) hXm.aemeasurable
  calc (μ.bind κ).map X = μ.bind (fun x ↦ (κ x).map X) := hmap
    _ = μ.bind (fun x ↦ Measure.dirac x) := by
        apply Measure.bind_congr_right
        exact ae_of_all _ hκ
    _ = μ.map id := Measure.bind_dirac_eq_map μ measurable_id
    _ = μ := Measure.map_id

private lemma measurable_regularStopped_test {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (n : ℕ) (q r : ℚ≥0) {A : Set C(ℝ≥0, Fin d → ℝ)} (hA : A ∈ pastPiSystem d q) :
    Measurable fun Q : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) ↦
      ∫ x in A, (regularStoppedMartingaleProblemProcess a b f n (q : ℝ≥0) x -
        regularStoppedMartingaleProblemProcess a b f n (r : ℝ≥0) x) ∂(Q : Measure C(ℝ≥0, Fin d → ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_regularStoppedMartingaleProblemProcess_le a b hf hc
  have hAm : MeasurableSet A := (evalFiltration _).le _ A (measurableSet_of_mem_pastPiSystem hA)
  simp only [← integral_indicator hAm]
  apply measurable_integral_probabilityMeasure
    (((measurable_regularStoppedMartingaleProblemProcess ha hb hf n (q : ℝ≥0)).sub
      (measurable_regularStoppedMartingaleProblemProcess ha hb hf n (r : ℝ≥0))).indicator hAm)
    (K := 2 * (K * (n + 1)))
  intro x
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs]
    calc |regularStoppedMartingaleProblemProcess a b f n (q : ℝ≥0) x -
        regularStoppedMartingaleProblemProcess a b f n (r : ℝ≥0) x|
        ≤ |regularStoppedMartingaleProblemProcess a b f n (q : ℝ≥0) x| +
          |regularStoppedMartingaleProblemProcess a b f n (r : ℝ≥0) x| := abs_sub _ _
      _ ≤ K * (n + 1) + K * (n + 1) := add_le_add (hK n (q : ℝ≥0) x) (hK n (r : ℝ≥0) x)
      _ = 2 * (K * (n + 1)) := by ring
  · simp [hx, mul_nonneg hK0 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]

private lemma measurableSet_isLocalMartingaleProblemLaw {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b) :
    MeasurableSet {Q : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) |
      IsLocalMartingaleProblemLaw a b (Q : Measure C(ℝ≥0, Fin d → ℝ))} := by
  let S : Set (ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) :=
    (⋂ n : ℕ, {Q | (Q : Measure C(ℝ≥0, Fin d → ℝ)) {x | ¬ coefficientClock a b n x < ∞} = 0}) ∩
      ⋂ f : cutoffFamily d, ⋂ n : ℕ, ⋂ q : ℚ≥0, ⋂ r : ℚ≥0, ⋂ (_ : q < r), ⋂ A : pastPiSystem d q,
        {Q | ∫ x in (A : Set C(ℝ≥0, Fin d → ℝ)),
          (regularStoppedMartingaleProblemProcess a b f n (q : ℝ≥0) x -
            regularStoppedMartingaleProblemProcess a b f n (r : ℝ≥0) x) ∂
            (Q : Measure C(ℝ≥0, Fin d → ℝ)) = 0}
  have hS : MeasurableSet S := by
    apply MeasurableSet.inter
    · exact MeasurableSet.iInter fun n ↦ by
        have hclock : MeasurableSet {x | ¬ coefficientClock a b n x < ∞} := by
          have hlt : MeasurableSet {x | coefficientClock a b n x < ∞} :=
            measurableSet_lt (((isProgressive_coefficientClock ha hb).adapted n).mono
              ((evalFiltration _).le n) le_rfl) measurable_const
          exact hlt.compl
        exact ((Measure.measurable_coe hclock).comp measurable_subtype_coe) (measurableSet_singleton 0)
    · exact MeasurableSet.iInter fun f ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun q ↦
        MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun A ↦
          measurable_regularStopped_test ha hb (contDiff_two_of_mem_smoothCompactSupport
            (cutoffFamily_subset_smoothCompactSupport d f.2))
            (cutoffFamily_subset_smoothCompactSupport d f.2).2 n q r A.2 (measurableSet_singleton 0)
  convert hS using 1
  ext Q
  simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
  exact isLocalMartingaleProblemLaw_iff_countable_test ha hb Q

private noncomputable def initialLaw (d : ℕ) (Q : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) :
    ProbabilityMeasure (Fin d → ℝ) :=
  ⟨(Q : Measure C(ℝ≥0, Fin d → ℝ)).map (fun x ↦ x 0),
    (Measure.isProbabilityMeasure_map_iff (measurable_eval 0).aemeasurable).2 Q.2⟩

private lemma measurable_initialLaw (d : ℕ) : Measurable (initialLaw d) :=
  ((Measure.measurable_map _ (measurable_eval 0)).comp measurable_subtype_coe).subtype_mk

private noncomputable def diracProbabilityMeasure (d : ℕ) (x : Fin d → ℝ) : ProbabilityMeasure (Fin d → ℝ) :=
  ⟨Measure.dirac x, inferInstance⟩

private lemma measurable_diracProbabilityMeasure (d : ℕ) : Measurable (diracProbabilityMeasure d) :=
  Measure.measurable_dirac.subtype_mk

private lemma measurableEmbedding_diracProbabilityMeasure (d : ℕ) :
    MeasurableEmbedding (diracProbabilityMeasure d) := by
  let _ := standardBorelSpace_probabilityMeasure (S := Fin d → ℝ)
  exact (measurable_diracProbabilityMeasure d).measurableEmbedding fun _ _ h ↦
    injective_dirac (congrArg Subtype.val h)

private def deterministicSolutionSet {d : ℕ}
    (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) : Set (ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) :=
  {Q | IsLocalMartingaleProblemLaw a b (Q : Measure C(ℝ≥0, Fin d → ℝ))} ∩
    initialLaw d ⁻¹' Set.range (diracProbabilityMeasure d)

private lemma measurableSet_deterministicSolutionSet {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b) :
    MeasurableSet (deterministicSolutionSet a b) := by
  let _ := standardBorelSpace_probabilityMeasure (S := Fin d → ℝ)
  exact (measurableSet_isLocalMartingaleProblemLaw ha hb).inter
    ((measurable_initialLaw d) (measurableEmbedding_diracProbabilityMeasure d).measurableSet_range)

private noncomputable def deterministicPoint {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (Q : deterministicSolutionSet a b) : Fin d → ℝ :=
  (measurableEmbedding_diracProbabilityMeasure d).equivRange.symm ⟨initialLaw d Q.1, Q.2.2⟩

private lemma measurable_deterministicPoint {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} : Measurable (deterministicPoint (a := a) (b := b)) := by
  let _ := standardBorelSpace_probabilityMeasure (S := Fin d → ℝ)
  exact (measurableEmbedding_diracProbabilityMeasure d).equivRange.symm.measurable.comp
    ((measurable_initialLaw d).comp measurable_subtype_coe).subtype_mk

private lemma initialLaw_eq_dirac_deterministicPoint {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (Q : deterministicSolutionSet a b) : initialLaw d Q.1 = diracProbabilityMeasure d (deterministicPoint Q) := by
  let _ := standardBorelSpace_probabilityMeasure (S := Fin d → ℝ)
  apply ProbabilityMeasure.toMeasure_injective
  have he := congrArg (fun z : Set.range (diracProbabilityMeasure d) ↦
    ((z.1 : ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)))
    ((measurableEmbedding_diracProbabilityMeasure d).equivRange.apply_symm_apply
      ⟨initialLaw d Q.1, Q.2.2⟩).symm
  simpa only [deterministicPoint, MeasurableEmbedding.equivRange_apply] using he

private lemma deterministicPoint_bijective {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (h : ∀ x, IsWellPosed a b (Measure.dirac x)) : Function.Bijective (deterministicPoint (a := a) (b := b)) := by
  constructor
  · intro Q R hQR
    have hmapQ : (Q.1 : Measure C(ℝ≥0, Fin d → ℝ)).map (fun y ↦ y 0) =
        Measure.dirac (deterministicPoint Q) := congrArg Subtype.val (initialLaw_eq_dirac_deterministicPoint Q)
    have hmapR : (R.1 : Measure C(ℝ≥0, Fin d → ℝ)).map (fun y ↦ y 0) =
        Measure.dirac (deterministicPoint Q) := by
      have hR : (R.1 : Measure C(ℝ≥0, Fin d → ℝ)).map (fun y ↦ y 0) =
          Measure.dirac (deterministicPoint R) := congrArg Subtype.val (initialLaw_eq_dirac_deterministicPoint R)
      rwa [hQR.symm] at hR
    obtain ⟨Qx, hQx⟩ := h (deterministicPoint Q)
    apply Subtype.ext
    apply Subtype.ext
    calc (Q.1 : Measure C(ℝ≥0, Fin d → ℝ)) = Qx :=
          hQx.eq_of_isLocalMartingaleProblemLaw Q.1 Q.2.1 hmapQ
      _ = (R.1 : Measure C(ℝ≥0, Fin d → ℝ)) :=
          (hQx.eq_of_isLocalMartingaleProblemLaw R.1 R.2.1 hmapR).symm
  · intro x
    obtain ⟨Q, hQ⟩ := h x
    let QP : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) := ⟨Q, hQ.isLocalMartingaleProblemLaw.isProbabilityMeasure⟩
    have hmem : QP ∈ deterministicSolutionSet a b := by
      refine ⟨hQ.isLocalMartingaleProblemLaw, ⟨x, ?_⟩⟩
      apply Subtype.ext
      exact hQ.map_eval_zero.symm
    refine ⟨⟨QP, hmem⟩, ?_⟩
    apply (measurableEmbedding_diracProbabilityMeasure d).injective
    rw [← initialLaw_eq_dirac_deterministicPoint (⟨QP, hmem⟩ : deterministicSolutionSet a b)]
    exact Subtype.ext hQ.map_eval_zero

private noncomputable def deterministicPointEquiv {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (h : ∀ x, IsWellPosed a b (Measure.dirac x)) : deterministicSolutionSet a b ≃ (Fin d → ℝ) :=
  Equiv.ofBijective deterministicPoint (deterministicPoint_bijective h)

private lemma measurable_deterministicPointEquiv_symm {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (h : ∀ x, IsWellPosed a b (Measure.dirac x)) : Measurable (deterministicPointEquiv h).symm := by
  let _ := standardBorelSpace_probabilityMeasure (S := C(ℝ≥0, Fin d → ℝ))
  let _ : StandardBorelSpace (deterministicSolutionSet a b) := (measurableSet_deterministicSolutionSet ha hb).standardBorel
  exact Kallenberg.measurable_inverse_of_bijective_standardBorel deterministicPoint
    (measurable_deterministicPoint) (deterministicPoint_bijective h)

private noncomputable def solutionKernel {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (h : ∀ x, IsWellPosed a b (Measure.dirac x)) : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ) :=
  ⟨fun x ↦ (((deterministicPointEquiv h).symm x : deterministicSolutionSet a b) :
      ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)),
    Measure.measurable_of_measurable_coe _ fun _A hA ↦ (Measure.measurable_coe hA).comp
      (measurable_subtype_coe.comp (measurable_subtype_coe.comp (measurable_deterministicPointEquiv_symm ha hb h)))⟩

private lemma solutionKernel_isUnique {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (h : ∀ x, IsWellPosed a b (Measure.dirac x)) (x : Fin d → ℝ) :
    IsUniqueLocalMartingaleProblemLaw a b (Measure.dirac x) (solutionKernel ha hb h x) := by
  let Q := (deterministicPointEquiv h).symm x
  have hpoint : deterministicPoint Q = x := (deterministicPointEquiv h).apply_symm_apply x
  have hlocal : IsLocalMartingaleProblemLaw a b (solutionKernel ha hb h x) := Q.2.1
  have hmap : (solutionKernel ha hb h x).map (fun y ↦ y 0) = Measure.dirac x := by
    have hi := initialLaw_eq_dirac_deterministicPoint Q
    rw [hpoint] at hi
    exact congrArg Subtype.val hi
  obtain ⟨Qx, hQx⟩ := h x
  have heq : solutionKernel ha hb h x = Qx := hQx.eq_of_isLocalMartingaleProblemLaw _ hlocal hmap
  rw [heq]
  exact hQx

/-- [kallenberg2021], Theorem 32.10 (Stroock and Varadhan): if the local martingale problem has a
unique solution for every Dirac initial law, the solutions form a kernel, and for every initial law
the unique solution is the mixture of these solutions. -/
theorem exists_kernel_isUniqueLocalMartingaleProblemLaw {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (h : ∀ x, IsWellPosed a b (Measure.dirac x)) :
    ∃ κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ), (∀ x, IsUniqueLocalMartingaleProblemLaw a b (Measure.dirac x) (κ x)) ∧
      ∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ → IsUniqueLocalMartingaleProblemLaw a b μ (μ.bind κ) := by
  let κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ) := solutionKernel ha hb h
  have hκunique : ∀ x, IsUniqueLocalMartingaleProblemLaw a b (Measure.dirac x) (κ x) :=
    fun x ↦ solutionKernel_isUnique ha hb h x
  have : IsMarkovKernel κ :=
    ⟨fun x ↦ (hκunique x).isLocalMartingaleProblemLaw.isProbabilityMeasure⟩
  refine ⟨κ, hκunique, ?_⟩
  intro μ hμ
  have hκlaw : ∀ x, IsLocalMartingaleProblemLaw a b (κ x) :=
    fun x ↦ (hκunique x).isLocalMartingaleProblemLaw
  have hκdirac : ∀ x, (κ x).map (fun γ ↦ γ 0) = Measure.dirac x :=
    fun x ↦ (hκunique x).map_eval_zero
  refine ⟨?_, ?_, ?_⟩
  · exact isLocalMartingaleProblemLaw_bind_of_forall ha hb hκlaw μ
  · exact map_eval_zero_bind_of_map_eval_zero_dirac hκdirac μ
  · intro Q' hQ' hQ'μ
    have hQ'prob : IsProbabilityMeasure Q' := hQ'.isProbabilityMeasure
    let X : C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ := fun γ ↦ γ 0
    let K : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ) :=
      condDistrib (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ)) X Q'
    have hXm : Measurable X := measurable_eval 0
    have hKdis : μ ⊗ₘ K = Q'.map (fun γ ↦ (X γ, γ)) := by
      have had := compProd_map_condDistrib (μ := Q') (X := X)
        (Y := (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ))) hXm.aemeasurable
        measurable_id.aemeasurable
      rwa [hQ'μ] at had
    have hKbind : K ∘ₘ μ = Q' := by
      rw [← Measure.snd_compProd μ K, hKdis]
      simpa using Measure.snd_map_prodMk (μ := Q') (X := X)
        (Y := (id : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ))) hXm measurable_id
    have hKlaw := ae_isLocalMartingaleProblemLaw_condDistrib ha hb hQ' hQ'μ
    have hKdirac := ae_condDistrib_map_eval_zero hQ'μ
    have hKκ : K =ᵐ[μ] κ := by
      filter_upwards [hKlaw, hKdirac] with x hxlaw hxdirac
      exact (hκunique x).eq_of_isLocalMartingaleProblemLaw (K x) hxlaw hxdirac
    calc Q' = K ∘ₘ μ := hKbind.symm
      _ = κ ∘ₘ μ := Measure.comp_congr hKκ
      _ = μ.bind κ := rfl

end Kallenberg.Internal.StochasticEquations
