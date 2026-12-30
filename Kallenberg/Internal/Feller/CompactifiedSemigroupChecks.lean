/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Measure.Groups
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Auxiliary results: checks of the compactified semigroup; the space with one added point

Lemmas for the proofs of the statements of `Kallenberg.Feller.Dissipative`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty BoundedContinuousFunction

namespace Kallenberg.Internal.Feller

section CompactificationChecks

variable {S : Type*} [TopologicalSpace S] [R1Space S]

/-- The cemetery extension fixes the value at infinity and applies the original operator to the
canonical vanishing-at-infinity part of a continuous function. -/
theorem compactifiedSemigroup_apply (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (t : ℝ≥0)
    (f : C₀(OnePoint S, ℝ)) :
    compactifiedSemigroup T t f OnePoint.infty = f OnePoint.infty ∧
      ∃ g : C₀(S, ℝ), (∀ y : S, g y = f y - f OnePoint.infty) ∧
        ∀ x : S, compactifiedSemigroup T t f x = f OnePoint.infty + T t g x := by
  refine ⟨?_, f.toContinuousMap.toZeroAtInfty, fun _ ↦ rfl, fun x ↦ ?_⟩
  · change f OnePoint.infty +
      (T t f.toContinuousMap.toZeroAtInfty).toOnePoint OnePoint.infty = f OnePoint.infty
    simp
  · change f OnePoint.infty +
      (T t f.toContinuousMap.toZeroAtInfty).toOnePoint (x : OnePoint S) = _
    rfl

/-- For scalar exponential killing, the cemetery extension is the corresponding convex combination
of the original value and the value at the cemetery point. -/
theorem compactifiedSemigroup_uniformKilling (c t : ℝ≥0) (f : C₀(OnePoint S, ℝ)) (x : OnePoint S) :
    compactifiedSemigroup (uniformKilling S c) t f x =
      Real.exp (-(c * t)) * f x + (1 - Real.exp (-(c * t))) * f OnePoint.infty := by
  induction x using OnePoint.rec with
  | infty =>
      rw [(compactifiedSemigroup_apply (uniformKilling S c) t f).1]
      ring
  | coe x =>
      obtain ⟨_, g, hg, hT⟩ := compactifiedSemigroup_apply (uniformKilling S c) t f
      rw [hT x]
      simp only [uniformKilling, smul_apply, ContinuousLinearMap.id_apply,
        ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, hg]
      ring

end CompactificationChecks

/-- A Markov kernel is Dirac at infinity precisely when its singleton mass at infinity is one. -/
theorem kernel_infty_eq_dirac_iff {S : Type*} [TopologicalSpace S] [T1Space S]
    [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (κ : Kernel (OnePoint S) (OnePoint S)) [IsMarkovKernel κ] :
    κ OnePoint.infty = Measure.dirac OnePoint.infty ↔ κ OnePoint.infty {OnePoint.infty} = 1 := by
  constructor
  · intro h
    rw [h]
    exact Measure.dirac_apply_of_mem (Set.mem_singleton OnePoint.infty)
  · intro h
    ext B hB
    by_cases hΔ : OnePoint.infty ∈ B
    · rw [Measure.dirac_apply_of_mem hΔ]
      apply le_antisymm prob_le_one
      rw [← h]
      exact measure_mono (Set.singleton_subset_iff.mpr hΔ)
    · rw [Measure.dirac_apply' OnePoint.infty hB, Set.indicator_of_notMem hΔ]
      apply measure_mono_null ?_ ((prob_compl_eq_zero_iff isClosed_singleton.measurableSet).2 h)
      intro y hy
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hyΔ
      exact hΔ (hyΔ ▸ hy)

section OnePointTopology

variable (S : Type*) [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [T2Space S]

/-- The one-point compactification of a locally compact second-countable Hausdorff space is
Polish. -/
theorem polishSpace_onePoint : PolishSpace (OnePoint S) := by
  have : SecondCountableTopology (OnePoint S) :=
    Kallenberg.Internal.Measure.secondCountableTopology_onePoint S
  have : TopologicalSpace.MetrizableSpace (OnePoint S) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  let := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  infer_instance

/-- With its Borel σ-field, the one-point compactification above is a standard Borel space. -/
theorem standardBorelSpace_onePoint [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] :
    StandardBorelSpace (OnePoint S) := by
  let _ : PolishSpace (OnePoint S) := polishSpace_onePoint S
  infer_instance

end OnePointTopology

/-- Package a compactly supported continuous real function as a function vanishing at infinity. -/
private noncomputable def ofHasCompactSupport {S : Type*} [TopologicalSpace S]
    (f : C(S, ℝ)) (hf : HasCompactSupport f) : C₀(S, ℝ) where
  toContinuousMap := f
  zero_at_infty' := hf.is_zero_at_infty

/-- Pointwise maximum of two continuous real functions vanishing at infinity. -/
private noncomputable def maxZeroAtInfty {S : Type*} [TopologicalSpace S]
    (f g : C₀(S, ℝ)) : C₀(S, ℝ) where
  toContinuousMap := f.toContinuousMap ⊔ g.toContinuousMap
  zero_at_infty' := by
    change Tendsto (fun x ↦ max (f x) (g x)) (cocompact S) (𝓝 0)
    simpa using (zero_at_infty f).max (zero_at_infty g)

/-- A compact exhaustion gives a nondecreasing sequence of `[0,1]`-valued functions vanishing at
infinity which is eventually equal to one at each point. -/
theorem exists_seq_tendsto_one (S : Type*) [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] :
    ∃ u : ℕ → C₀(S, ℝ), (∀ n x, u n x ∈ Set.Icc (0 : ℝ) 1) ∧
      Monotone (fun n ↦ (u n : S → ℝ)) ∧ ∀ x, ∃ N, ∀ n ≥ N, u n x = 1 := by
  let K := CompactExhaustion.choice S
  have H (n : ℕ) : ∃ v : C₀(S, ℝ), Set.EqOn v 1 (K n) ∧ ∀ x, v x ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨f, hfK, -, hfc, hf⟩ := exists_continuous_one_zero_of_isCompact (K.isCompact n)
      isOpen_interior.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (K.subset_interior_succ n))
    exact ⟨ofHasCompactSupport f hfc, hfK, hf⟩
  choose v hvK hv using H
  let u : ℕ → C₀(S, ℝ) := Nat.rec (v 0) fun n un ↦ maxZeroAtInfty un (v (n + 1))
  have hv_le_u : ∀ n x, v n x ≤ u n x := by
    intro n
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n _ =>
        intro x
        change v (n + 1) x ≤ max (u n x) (v (n + 1) x)
        exact le_max_right _ _
  have hu (n : ℕ) : ∀ x, u n x ∈ Set.Icc (0 : ℝ) 1 := by
    induction n with
    | zero => exact hv 0
    | succ n ih =>
        intro x
        change max (u n x) (v (n + 1) x) ∈ Set.Icc (0 : ℝ) 1
        exact ⟨(ih x).1.trans (le_max_left _ _), max_le (ih x).2 (hv (n + 1) x).2⟩
  have hu_mono : Monotone (fun n ↦ (u n : S → ℝ)) := by
    apply monotone_nat_of_le_succ
    intro n x
    change u n x ≤ max (u n x) (v (n + 1) x)
    exact le_max_left _ _
  refine ⟨u, hu, hu_mono, fun x ↦ ?_⟩
  obtain ⟨N, hN⟩ := K.exists_mem x
  refine ⟨N, fun n hn ↦ le_antisymm (hu n x).2 ?_⟩
  have hvn : v n x = 1 := by simpa using hvK n (K.subset hn hN)
  rw [← hvn]
  exact hv_le_u n x

/-- There is a strictly positive, everywhere-at-most-one continuous real function vanishing at
infinity on a locally compact second-countable Hausdorff space. -/
theorem exists_forall_pos (S : Type*) [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] :
    ∃ f : C₀(S, ℝ), (∀ x, 0 < f x) ∧ ∀ x, f x ≤ 1 := by
  obtain ⟨u, hu, -, hev⟩ := exists_seq_tendsto_one S
  let w : ℕ → ℝ := fun n ↦ 1 / 2 / 2 ^ n
  have hw_pos (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have hw : Summable w := by simpa [w] using (summable_geometric_two' 1)
  have hw_sum : ∑' n, w n = 1 := by simpa [w] using (tsum_geometric_two' 1)
  have hu_norm (n : ℕ) : ‖u n‖ ≤ 1 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by norm_num)).2 fun x ↦ ?_
    change ‖u n x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hu n x).1]
    exact (hu n x).2
  have hF : Summable (fun n ↦ w n • u n) := by
    apply Summable.of_norm_bounded hw
    intro n
    calc
      ‖w n • u n‖ = ‖w n‖ * ‖u n‖ := norm_smul _ _
      _ = w n * ‖u n‖ := by rw [Real.norm_eq_abs, abs_of_pos (hw_pos n)]
      _ ≤ w n * 1 := mul_le_mul_of_nonneg_left (hu_norm n) (hw_pos n).le
      _ = w n := mul_one _
  let eval (x : S) : C₀(S, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1 fun f ↦ by
        simpa using f.toBCF.norm_coe_le_norm x
  have hF_apply (x : S) : (∑' n, w n • u n) x = ∑' n, w n * u n x := by
    change eval x (∑' n, w n • u n) = ∑' n, eval x (w n • u n)
    exact (eval x).map_tsum hF
  have hpoint (x : S) : Summable (fun n ↦ w n * u n x) := by
    change Summable (fun n ↦ eval x (w n • u n))
    exact (eval x).summable hF
  refine ⟨∑' n, w n • u n, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hF_apply x]
    obtain ⟨N, hN⟩ := hev x
    apply (hpoint x).tsum_pos (fun n ↦ ?_) N
    · change 0 < w N * u N x
      rw [hN N le_rfl, mul_one]
      exact hw_pos N
    · change 0 ≤ w n * u n x
      exact mul_nonneg (hw_pos n).le (hu n x).1
  · rw [hF_apply x]
    calc
      (∑' n, w n * u n x) ≤ ∑' n, w n := by
        apply (hpoint x).tsum_le_tsum (fun n ↦ ?_) hw
        change w n * u n x ≤ w n
        exact mul_le_of_le_one_right (hw_pos n).le (hu n x).2
      _ = 1 := hw_sum

/-- Extended vanishing-at-infinity functions separate the points of the one-point
compactification. -/
theorem eq_of_forall_toOnePoint {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] (z w : OnePoint S)
    (h : ∀ f : C₀(S, ℝ), f.toOnePoint z = f.toOnePoint w) : z = w := by
  by_contra hzw
  obtain ⟨g, hgz, hgw, -, -⟩ := exists_continuous_one_zero_of_isCompact
    (X := OnePoint S) (s := {z}) (t := {w}) isCompact_singleton isClosed_singleton
    (Set.disjoint_singleton.mpr hzw)
  have hgz' : g z = 1 := by simpa using hgz (Set.mem_singleton z)
  have hgw' : g w = 0 := by simpa using hgw (Set.mem_singleton w)
  have hval (a : OnePoint S) : g.toZeroAtInfty.toOnePoint a = g a - g OnePoint.infty := by
    induction a using OnePoint.rec with
    | infty => simp
    | coe x => rfl
  have heq := h g.toZeroAtInfty
  rw [hval z, hval w, hgz', hgw'] at heq
  linarith

section MeasureExtensionality

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- Split integration of a bounded continuous function into its constant term and its canonical
vanishing-at-infinity part. -/
private lemma integral_eq_integral_const_add_integral_toOnePoint
    (μ : Measure (OnePoint S)) [IsFiniteMeasure μ] (g : OnePoint S →ᵇ ℝ) :
    ∫ z, g z ∂μ = (∫ _, g OnePoint.infty ∂μ) +
      ∫ z, g.toContinuousMap.toZeroAtInfty.toOnePoint z ∂μ := by
  have hi : Integrable (fun z ↦ g.toContinuousMap.toZeroAtInfty.toOnePoint z) μ :=
    BoundedContinuousFunction.integrable μ
      (BoundedContinuousFunction.mkOfCompact g.toContinuousMap.toZeroAtInfty.toOnePoint)
  rw [← integral_add (integrable_const _) hi]
  apply integral_congr_ae
  filter_upwards with z
  induction z using OnePoint.rec <;> simp

/-- Finite measures on the one-point compactification with equal total masses are determined by
integrals of extensions of functions vanishing at infinity. -/
theorem ext_of_forall_integral_toOnePoint_of_isFiniteMeasure
    {μ ν : Measure (OnePoint S)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ)
    (h : ∀ f : C₀(S, ℝ), (∫ z, f.toOnePoint z ∂μ) = ∫ z, f.toOnePoint z ∂ν) : μ = ν := by
  let _ : SecondCountableTopology (OnePoint S) :=
    Kallenberg.Internal.Measure.secondCountableTopology_onePoint S
  let _ : TopologicalSpace.MetrizableSpace (OnePoint S) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  calc
    ∫ z, g z ∂μ = (∫ _, g OnePoint.infty ∂μ) +
        ∫ z, g.toContinuousMap.toZeroAtInfty.toOnePoint z ∂μ :=
      integral_eq_integral_const_add_integral_toOnePoint μ g
    _ = (∫ _, g OnePoint.infty ∂ν) +
        ∫ z, g.toContinuousMap.toZeroAtInfty.toOnePoint z ∂ν := by
      rw [h g.toContinuousMap.toZeroAtInfty, integral_const, integral_const, Measure.real_def,
        Measure.real_def, hmass]
    _ = ∫ z, g z ∂ν := (integral_eq_integral_const_add_integral_toOnePoint ν g).symm

/-- Probability measures on the one-point compactification are determined by integrals of
extensions of functions vanishing at infinity. -/
theorem ext_of_forall_integral_toOnePoint
    {μ ν : Measure (OnePoint S)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : C₀(S, ℝ), (∫ z, f.toOnePoint z ∂μ) = ∫ z, f.toOnePoint z ∂ν) : μ = ν :=
  ext_of_forall_integral_toOnePoint_of_isFiniteMeasure (by simp) h

end MeasureExtensionality

end Kallenberg.Internal.Feller
