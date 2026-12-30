/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.Internal.StochasticGeometry.StoppedTests
public import Kallenberg.Internal.StochasticEquations.SolutionKernelMixtures
-- `import all` for the private `setIntegral_eq_zero_of_generateFrom`
import all Kallenberg.Internal.StochasticEquations.SolutionKernelMixtures

/-! # Auxiliary results: Countably many expectation identities

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RateProblemLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticGeometry.RationalPast

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-! ### Past σ-fields as countably generated spaces -/

private local instance rationalPastLocallyCompactSpaceIic (s : ℝ≥0) : LocallyCompactSpace (Set.Iic s) :=
  isClosed_Iic.locallyCompactSpace

private local instance rationalPastCompactSpaceIic (s : ℝ≥0) : CompactSpace (Set.Iic s) := by
  rw [show Set.Iic s = Set.Icc 0 s by ext; simp]
  infer_instance

private noncomputable def pastPathRestriction (s : ℝ≥0) :
    C(ℝ≥0, Z) → C(Set.Iic s, Z) := fun x ↦
  ⟨fun u ↦ x u, x.continuous.comp continuous_subtype_val⟩

private lemma comap_pastPathRestriction (s : ℝ≥0) :
    MeasurableSpace.comap (pastPathRestriction (Z := Z) s) inferInstance =
      evalFiltration Z s := by
  apply le_antisymm
  · rw [← measurable_iff_comap_le]
    have hm : Measurable[evalFiltration Z s] (pastPathRestriction (Z := Z) s) := by
      apply (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _
        (evalFiltration Z s) (pastPathRestriction (Z := Z) s)).2
      intro u
      have he : Measurable[evalFiltration Z (u : ℝ≥0)]
          (fun x : C(ℝ≥0, Z) ↦ x (u : ℝ≥0)) :=
        measurable_iff_comap_le.2 (Kallenberg.Internal.StochasticEquations.comap_eval_le (u : ℝ≥0))
      exact he.mono ((evalFiltration Z).mono u.2) le_rfl
    exact hm
  · exact iSup₂_le fun t ht ↦ MeasurableSpace.comap_le_comap_of_eq_comp
      (fun y : C(Set.Iic s, Z) ↦ y ⟨t, ht⟩) (measurable_eval _) rfl

private lemma exists_countable_pastPiSystem (s : ℝ≥0) :
    ∃ P : Set (Set C(ℝ≥0, Z)), P.Countable ∧ IsPiSystem P ∧
      Set.univ ∈ P ∧ evalFiltration Z s = MeasurableSpace.generateFrom P := by
  let instPastCountablyGenerated :
      @MeasurableSpace.CountablyGenerated C(ℝ≥0, Z) (evalFiltration Z s) := by
    rw [← comap_pastPathRestriction (Z := Z) s]
    exact MeasurableSpace.CountablyGenerated.comap (pastPathRestriction (Z := Z) s)
  obtain ⟨P, hPc, hPpi, hPgen⟩ := @Kallenberg.Internal.Measure.exists_countable_isPiSystem_generateFrom
    C(ℝ≥0, Z) (evalFiltration Z s) instPastCountablyGenerated
  refine ⟨insert Set.univ P, hPc.insert _, hPpi.insert_univ, Set.mem_insert _ _, ?_⟩
  rw [hPgen]
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_mono (Set.subset_insert _ _)
  · exact MeasurableSpace.generateFrom_le fun A hA ↦ hA.elim (fun h ↦ h ▸ MeasurableSet.univ)
      (fun h ↦ MeasurableSpace.measurableSet_generateFrom h)

/-- A countable π-system generating the raw past σ-field at a rational time. -/
private noncomputable def pastPiSystem (s : ℚ≥0) : Set (Set C(ℝ≥0, Z)) :=
  (exists_countable_pastPiSystem (Z := Z) (s : ℝ≥0)).choose

private lemma countable_pastPiSystem (s : ℚ≥0) : (pastPiSystem (Z := Z) s).Countable :=
  (exists_countable_pastPiSystem (Z := Z) (s : ℝ≥0)).choose_spec.1

private lemma isPiSystem_pastPiSystem (s : ℚ≥0) : IsPiSystem (pastPiSystem (Z := Z) s) :=
  (exists_countable_pastPiSystem (Z := Z) (s : ℝ≥0)).choose_spec.2.1

private lemma univ_mem_pastPiSystem (s : ℚ≥0) : Set.univ ∈ pastPiSystem (Z := Z) s :=
  (exists_countable_pastPiSystem (Z := Z) (s : ℝ≥0)).choose_spec.2.2.1

private lemma generateFrom_pastPiSystem (s : ℚ≥0) :
    evalFiltration Z (s : ℝ≥0) = MeasurableSpace.generateFrom (pastPiSystem (Z := Z) s) :=
  (exists_countable_pastPiSystem (Z := Z) (s : ℝ≥0)).choose_spec.2.2.2

private lemma measurableSet_of_mem_pastPiSystem {s : ℚ≥0} {A : Set C(ℝ≥0, Z)}
    (hA : A ∈ pastPiSystem (Z := Z) s) :
    MeasurableSet[evalFiltration Z (s : ℝ≥0)] A := by
  rw [generateFrom_pastPiSystem (Z := Z) s]
  exact MeasurableSpace.measurableSet_generateFrom hA

/-! ### Clipped stopped test processes -/

/-- Clipping a real number to `[-n, n]`. -/
private noncomputable def clipAt (n : ℕ) (x : ℝ) : ℝ :=
  max (-(n : ℝ)) (min (n : ℝ) x)

private lemma abs_clipAt_le (n : ℕ) (x : ℝ) : |clipAt n x| ≤ (n : ℝ) := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · have h : (-(n : ℝ)) ≤ (n : ℝ) := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact max_le h (min_le_left _ _)

private lemma clipAt_eq_of_abs_le (n : ℕ) {x : ℝ} (h : |x| ≤ (n : ℝ)) : clipAt n x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [clipAt, min_eq_right h2, max_eq_right h1]

private lemma continuous_clipAt (n : ℕ) : Continuous (clipAt n) := by
  unfold clipAt
  exact continuous_const.max (continuous_const.min continuous_id)

/-- The stopped test process of the probe `j` at the level `n`, clipped to `[-n, n]` on every path.
-/
private noncomputable def clippedProcess (D : StoppedTests.Spec Z) (j n : ℕ) :
    ℝ≥0 → C(ℝ≥0, Z) → ℝ :=
  fun t p ↦ clipAt n (stoppedProcess (StoppedTests.val D j) (StoppedTests.hit D j n) t p)

omit [PolishSpace Z] [BorelSpace Z] in
private lemma abs_clippedProcess_le (D : StoppedTests.Spec Z) (j n : ℕ) (t : ℝ≥0) (p : C(ℝ≥0, Z)) :
    |clippedProcess D j n t p| ≤ (n : ℝ) :=
  abs_clipAt_le n _

omit [PolishSpace Z] [BorelSpace Z] in
private lemma clippedProcess_eq_of_ok {D : StoppedTests.Spec Z} {j n : ℕ} {t : ℝ≥0} {p : C(ℝ≥0, Z)}
    (h : StoppedTests.IsOK D p) :
    clippedProcess D j n t p =
      stoppedProcess (StoppedTests.val D j) (StoppedTests.hit D j n) t p :=
  clipAt_eq_of_abs_le n (StoppedTests.abs_stoppedProcess_le h j n t)

private lemma stronglyAdapted_clippedProcess (D : StoppedTests.Spec Z) (j n : ℕ) :
    StronglyAdapted (evalFiltration Z) (clippedProcess D j n) := fun t ↦
  (continuous_clipAt n).comp_stronglyMeasurable (StoppedTests.stronglyAdapted_stoppedProcess D j n t)

private lemma measurable_clippedProcess (D : StoppedTests.Spec Z) (j n : ℕ) (t : ℝ≥0) :
    Measurable (clippedProcess D j n t) :=
  (stronglyAdapted_clippedProcess D j n t).measurable.mono ((evalFiltration Z).le t) le_rfl

omit [PolishSpace Z] [BorelSpace Z] in
private lemma continuous_clippedProcess_of_ok {D : StoppedTests.Spec Z} {j n : ℕ} {p : C(ℝ≥0, Z)}
    (h : StoppedTests.IsOK D p) : Continuous fun t ↦ clippedProcess D j n t p :=
  (continuous_clipAt n).comp
    (Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess (M := StoppedTests.val D j)
      (StoppedTests.continuous_val h j) (StoppedTests.hit D j n))

private lemma integrable_clippedProcess (D : StoppedTests.Spec Z) (j n : ℕ) (t : ℝ≥0)
    (Q : Measure C(ℝ≥0, Z)) [IsProbabilityMeasure Q] :
    Integrable (clippedProcess D j n t) Q :=
  Integrable.of_bound (measurable_clippedProcess D j n t).aestronglyMeasurable (n : ℝ)
    (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using abs_clippedProcess_le D j n t p)

/-! ### Enumeration of the rational past tests -/

/-- The indices of the rational past tests: a probe, a clipping bound, two rational times, and a set
of a countable π-system generating the past σ-field at the first time. -/
private structure TestIdx (Z : Type*) [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] where
  /-- The first time. -/
  s : ℚ≥0
  /-- The index of the probe. -/
  probe : ℕ
  /-- The clipping bound. -/
  bound : ℕ
  /-- The second time. -/
  t : ℚ≥0
  /-- The past set. -/
  past : Set C(ℝ≥0, Z)
  /-- Membership of the past set in the π-system. -/
  past_mem : past ∈ pastPiSystem (Z := Z) s

private def testIdxEquiv (Z : Type*) [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] :
    TestIdx Z ≃
      Σ s : ℚ≥0, ℕ × ℕ × ℚ≥0 × {A : Set C(ℝ≥0, Z) // A ∈ pastPiSystem (Z := Z) s} where
  toFun x := ⟨x.s, x.probe, x.bound, x.t, ⟨x.past, x.past_mem⟩⟩
  invFun y :=
    ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩
  left_inv x := by cases x; rfl
  right_inv y := by
    rcases y with ⟨s, j, n, t, A, hA⟩
    rfl

private instance rationalPastCountablePastPiSystemSubtype (s : ℚ≥0) :
    Countable {A : Set C(ℝ≥0, Z) // A ∈ pastPiSystem (Z := Z) s} :=
  countable_pastPiSystem (Z := Z) s

private instance rationalPastCountableTestIdx : Countable (TestIdx Z) :=
  (testIdxEquiv Z).countable_iff.2 inferInstance

private instance rationalPastNonemptyTestIdx : Nonempty (TestIdx Z) :=
  ⟨⟨(0 : ℚ≥0), 0, 0, (0 : ℚ≥0), Set.univ, univ_mem_pastPiSystem (Z := Z) (0 : ℚ≥0)⟩⟩

private noncomputable def testEnumeration : ℕ → TestIdx Z :=
  Classical.choose (exists_surjective_nat (TestIdx Z))

private lemma testEnumeration_surjective : Function.Surjective (testEnumeration (Z := Z)) :=
  Classical.choose_spec (exists_surjective_nat (TestIdx Z))

/-- The function of a rational test: a clipped stopped increment multiplied by a past indicator, or
`0` when the two times are not ordered. -/
private noncomputable def probeAt (D : StoppedTests.Spec Z) (x : TestIdx Z) :
    C(ℝ≥0, Z) → ℝ :=
  if (x.s : ℝ≥0) ≤ (x.t : ℝ≥0) then
    Set.indicator x.past (fun p ↦
      (clippedProcess D x.probe x.bound (x.t : ℝ≥0) p -
        clippedProcess D x.probe x.bound (x.s : ℝ≥0) p) /
        (2 * ((x.bound : ℝ) + 1)))
  else fun _ ↦ 0

/-- The `i`-th rational test. -/
private noncomputable def probeFunction (D : StoppedTests.Spec Z) (i : ℕ) :
    C(ℝ≥0, Z) → ℝ :=
  probeAt D (testEnumeration (Z := Z) i)

private lemma measurable_probeAt (D : StoppedTests.Spec Z) (x : TestIdx Z) :
    Measurable (probeAt D x) := by
  unfold probeAt
  split_ifs with hst
  · have hAm : MeasurableSet x.past :=
      (evalFiltration Z).le (x.s : ℝ≥0) x.past
        (measurableSet_of_mem_pastPiSystem (s := x.s) x.past_mem)
    have hF : Measurable fun p : C(ℝ≥0, Z) ↦
        (clippedProcess D x.probe x.bound (x.t : ℝ≥0) p -
          clippedProcess D x.probe x.bound (x.s : ℝ≥0) p) /
          (2 * ((x.bound : ℝ) + 1)) :=
      ((measurable_clippedProcess D x.probe x.bound (x.t : ℝ≥0)).sub
        (measurable_clippedProcess D x.probe x.bound (x.s : ℝ≥0))).div measurable_const
    exact hF.indicator hAm
  · exact measurable_const

private lemma measurable_probeFunction (D : StoppedTests.Spec Z) (i : ℕ) :
    Measurable (probeFunction D i) :=
  measurable_probeAt D (testEnumeration (Z := Z) i)

private lemma abs_probeAt_le (D : StoppedTests.Spec Z) (x : TestIdx Z) (p : C(ℝ≥0, Z)) :
    |probeAt D x p| ≤ 1 := by
  unfold probeAt
  split_ifs with hst
  · have hden : (0 : ℝ) < 2 * ((x.bound : ℝ) + 1) := by positivity
    have hdiff : |clippedProcess D x.probe x.bound (x.t : ℝ≥0) p -
        clippedProcess D x.probe x.bound (x.s : ℝ≥0) p| ≤ 2 * (x.bound : ℝ) := by
      calc |clippedProcess D x.probe x.bound (x.t : ℝ≥0) p -
            clippedProcess D x.probe x.bound (x.s : ℝ≥0) p|
          ≤ |clippedProcess D x.probe x.bound (x.t : ℝ≥0) p| +
            |clippedProcess D x.probe x.bound (x.s : ℝ≥0) p| := abs_sub _ _
        _ ≤ (x.bound : ℝ) + (x.bound : ℝ) :=
          add_le_add (abs_clippedProcess_le D x.probe x.bound (x.t : ℝ≥0) p)
            (abs_clippedProcess_le D x.probe x.bound (x.s : ℝ≥0) p)
        _ = 2 * (x.bound : ℝ) := by ring
    have hratio : |(clippedProcess D x.probe x.bound (x.t : ℝ≥0) p -
        clippedProcess D x.probe x.bound (x.s : ℝ≥0) p) /
        (2 * ((x.bound : ℝ) + 1))| ≤ 1 := by
      rw [abs_div, abs_of_pos hden, div_le_one hden]
      calc |clippedProcess D x.probe x.bound (x.t : ℝ≥0) p -
            clippedProcess D x.probe x.bound (x.s : ℝ≥0) p|
          ≤ 2 * (x.bound : ℝ) := hdiff
        _ ≤ 2 * ((x.bound : ℝ) + 1) := by
          have hn : (0 : ℝ) ≤ x.bound := Nat.cast_nonneg x.bound
          linarith
    by_cases hp : p ∈ x.past
    · rw [Set.indicator_of_mem hp]
      exact hratio
    · rw [Set.indicator_of_notMem hp]
      simp
  · simp

private lemma abs_probeFunction_le (D : StoppedTests.Spec Z) (i : ℕ) (p : C(ℝ≥0, Z)) :
    |probeFunction D i p| ≤ 1 :=
  abs_probeAt_le D (testEnumeration (Z := Z) i) p

/-! ### Integral conditions and bounded convergence -/

private lemma integral_clipped_sub_eq_zero_of_piSystem
    (D : StoppedTests.Spec Z) {Q : Measure C(ℝ≥0, Z)} [IsProbabilityMeasure Q]
    (htest : ∀ i (A : Set Z), MeasurableSet A →
      ∫ p in {p : C(ℝ≥0, Z) | p 0 ∈ A}, probeFunction D i p ∂Q = 0)
    (j n : ℕ) {q r : ℚ≥0} (hqr : q < r) {B : Set C(ℝ≥0, Z)}
    (hB : B ∈ pastPiSystem (Z := Z) q) :
    ∫ p in B, (clippedProcess D j n (r : ℝ≥0) p -
      clippedProcess D j n (q : ℝ≥0) p) ∂Q = 0 := by
  let x : TestIdx Z := ⟨q, j, n, r, B, hB⟩
  obtain ⟨i, hi⟩ := testEnumeration_surjective (Z := Z) x
  have htest_i := htest i Set.univ MeasurableSet.univ
  have hS : {p : C(ℝ≥0, Z) | p 0 ∈ (Set.univ : Set Z)} = Set.univ := by
    ext p
    simp
  rw [hS, setIntegral_univ] at htest_i
  have hfun : probeFunction D i = probeAt D x := by
    unfold probeFunction
    rw [hi]
  rw [hfun] at htest_i
  have hxst : (x.s : ℝ≥0) ≤ (x.t : ℝ≥0) := by
    change (q : ℝ≥0) ≤ (r : ℝ≥0)
    exact_mod_cast hqr.le
  have hBm : MeasurableSet B :=
    (evalFiltration Z).le (q : ℝ≥0) B (measurableSet_of_mem_pastPiSystem hB)
  have hEq : ∀ p : C(ℝ≥0, Z), probeAt D x p =
      Set.indicator B (fun p ↦ (clippedProcess D j n (r : ℝ≥0) p -
        clippedProcess D j n (q : ℝ≥0) p) / (2 * ((n : ℝ) + 1))) p := by
    intro p
    unfold probeAt
    simp [hxst, x]
  have hInt : (∫ p, probeAt D x p ∂Q) = ∫ p in B,
      (clippedProcess D j n (r : ℝ≥0) p -
        clippedProcess D j n (q : ℝ≥0) p) / (2 * ((n : ℝ) + 1)) ∂Q := by
    rw [integral_congr_ae (ae_of_all _ hEq), integral_indicator hBm]
  rw [hInt] at htest_i
  have hconst : (∫ p in B, (clippedProcess D j n (r : ℝ≥0) p -
        clippedProcess D j n (q : ℝ≥0) p) / (2 * ((n : ℝ) + 1)) ∂Q) =
      ((2 * ((n : ℝ) + 1))⁻¹) * ∫ p in B,
        (clippedProcess D j n (r : ℝ≥0) p - clippedProcess D j n (q : ℝ≥0) p) ∂Q := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hBm fun p _ ↦ ?_
    rw [div_eq_inv_mul]
  rw [hconst] at htest_i
  have hne : ((2 * ((n : ℝ) + 1))⁻¹ : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.1 htest_i).resolve_left hne

private lemma setIntegral_clipped_sub_eq_zero_rat
    (D : StoppedTests.Spec Z) {Q : Measure C(ℝ≥0, Z)} [IsProbabilityMeasure Q]
    (j n : ℕ)
    (htest : ∀ q r : ℚ≥0, q < r → ∀ B ∈ pastPiSystem (Z := Z) q,
      ∫ p in B, (clippedProcess D j n (r : ℝ≥0) p -
        clippedProcess D j n (q : ℝ≥0) p) ∂Q = 0)
    {q r : ℚ≥0} (hqr : q < r) {A : Set C(ℝ≥0, Z)}
    (hA : MeasurableSet[evalFiltration Z (q : ℝ≥0)] A) :
    ∫ p in A, (clippedProcess D j n (r : ℝ≥0) p -
      clippedProcess D j n (q : ℝ≥0) p) ∂Q = 0 :=
  Kallenberg.Internal.StochasticEquations.setIntegral_eq_zero_of_generateFrom (m₀ := inferInstance)
    (m := evalFiltration Z (q : ℝ≥0)) ((evalFiltration Z).le (q : ℝ≥0)) (μ := Q)
    (F := fun p ↦ clippedProcess D j n (r : ℝ≥0) p - clippedProcess D j n (q : ℝ≥0) p)
    ((integrable_clippedProcess D j n (r : ℝ≥0) Q).sub
      (integrable_clippedProcess D j n (q : ℝ≥0) Q))
    (generateFrom_pastPiSystem (Z := Z) q) (isPiSystem_pastPiSystem (Z := Z) q)
    (univ_mem_pastPiSystem (Z := Z) q) (htest q r hqr) hA

private lemma tendsto_setIntegral_clipped_sub
    (D : StoppedTests.Spec Z) {Q : Measure C(ℝ≥0, Z)} [IsProbabilityMeasure Q]
    (ho : ∀ᵐ p ∂Q, StoppedTests.IsOK D p) (j n : ℕ)
    {A : Set C(ℝ≥0, Z)} (hA : MeasurableSet A)
    {u v : ℕ → ℝ≥0} {s t : ℝ≥0} (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun k ↦ ∫ p in A, (clippedProcess D j n (v k) p -
        clippedProcess D j n (u k) p) ∂Q) atTop
      (𝓝 (∫ p in A, (clippedProcess D j n t p - clippedProcess D j n s p) ∂Q)) := by
  have hseq : ∀ k, (∫ p in A, (clippedProcess D j n (v k) p -
        clippedProcess D j n (u k) p) ∂Q) =
      ∫ p, A.indicator (fun p ↦ clippedProcess D j n (v k) p -
        clippedProcess D j n (u k) p) p ∂Q := fun k ↦ (integral_indicator hA).symm
  have hlimEq : (∫ p in A, (clippedProcess D j n t p - clippedProcess D j n s p) ∂Q) =
      ∫ p, A.indicator (fun p ↦ clippedProcess D j n t p - clippedProcess D j n s p) p ∂Q :=
    (integral_indicator hA).symm
  simp_rw [hseq]
  rw [hlimEq]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * (n : ℝ)) (fun k ↦ ?_)
    (integrable_const (2 * (n : ℝ))) (fun k ↦ ?_) ?_
  · exact (((measurable_clippedProcess D j n (v k)).sub
      (measurable_clippedProcess D j n (u k))).indicator hA).aestronglyMeasurable
  · refine ae_of_all _ fun p ↦ ?_
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_mem hp, Real.norm_eq_abs]
      calc |clippedProcess D j n (v k) p - clippedProcess D j n (u k) p|
          ≤ |clippedProcess D j n (v k) p| + |clippedProcess D j n (u k) p| := abs_sub _ _
        _ ≤ (n : ℝ) + (n : ℝ) :=
          add_le_add (abs_clippedProcess_le D j n (v k) p)
            (abs_clippedProcess_le D j n (u k) p)
        _ = 2 * (n : ℝ) := by ring
    · rw [Set.indicator_of_notMem hp]
      simp
  · filter_upwards [ho] with p hp
    by_cases hpA : p ∈ A
    · simp only [Set.indicator_of_mem hpA]
      have hcont := continuous_clippedProcess_of_ok (D := D) (j := j) (n := n) hp
      exact (hcont.continuousAt.tendsto.comp hv).sub (hcont.continuousAt.tendsto.comp hu)
    · simp only [Set.indicator_of_notMem hpA]
      exact tendsto_const_nhds

private lemma setIntegral_clipped_sub_eq_zero_rat_left
    (D : StoppedTests.Spec Z) {Q : Measure C(ℝ≥0, Z)} [IsProbabilityMeasure Q]
    (ho : ∀ᵐ p ∂Q, StoppedTests.IsOK D p) (j n : ℕ)
    (htest : ∀ q r : ℚ≥0, q < r → ∀ B ∈ pastPiSystem (Z := Z) q,
      ∫ p in B, (clippedProcess D j n (r : ℝ≥0) p -
        clippedProcess D j n (q : ℝ≥0) p) ∂Q = 0)
    (q : ℚ≥0) (t : ℝ≥0) (hqt : (q : ℝ≥0) < t)
    {A : Set C(ℝ≥0, Z)} (hA : MeasurableSet[evalFiltration Z (q : ℝ≥0)] A) :
    ∫ p in A, (clippedProcess D j n t p - clippedProcess D j n (q : ℝ≥0) p) ∂Q = 0 := by
  obtain ⟨v, -, hvt, hvlim⟩ := Kallenberg.Internal.Semimartingales.exists_antitone_nnrat_tendsto_nhdsGT t
  have hv : Tendsto (fun k ↦ (v k : ℝ≥0)) atTop (𝓝 t) := (tendsto_nhdsWithin_iff.1 hvlim).1
  have hqk : ∀ k, q < v k := fun k ↦ by
    have h1 : (q : ℝ≥0) < (v k : ℝ≥0) := hqt.trans (hvt k)
    exact_mod_cast h1
  have hA_amb : MeasurableSet A := (evalFiltration Z).le (q : ℝ≥0) A hA
  have hlim := tendsto_setIntegral_clipped_sub (D := D) (Q := Q) ho j n (A := A) hA_amb
    (u := fun _ ↦ (q : ℝ≥0)) (v := fun k ↦ (v k : ℝ≥0)) (s := (q : ℝ≥0)) (t := t)
    tendsto_const_nhds hv
  have hzero : (fun k ↦ ∫ p in A, (clippedProcess D j n (v k : ℝ≥0) p -
      clippedProcess D j n (q : ℝ≥0) p) ∂Q) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards with k
    exact setIntegral_clipped_sub_eq_zero_rat D j n htest (hqk k) hA
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm)

private lemma setIntegral_clipped_sub_eq_zero_real
    (D : StoppedTests.Spec Z) {Q : Measure C(ℝ≥0, Z)} [IsProbabilityMeasure Q]
    (ho : ∀ᵐ p ∂Q, StoppedTests.IsOK D p) (j n : ℕ)
    (htest : ∀ q r : ℚ≥0, q < r → ∀ B ∈ pastPiSystem (Z := Z) q,
      ∫ p in B, (clippedProcess D j n (r : ℝ≥0) p -
        clippedProcess D j n (q : ℝ≥0) p) ∂Q = 0)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set C(ℝ≥0, Z)}
    (hA : MeasurableSet[evalFiltration Z s] A) :
    ∫ p in A, (clippedProcess D j n t p - clippedProcess D j n s p) ∂Q = 0 := by
  by_cases hse : s = t
  · subst t
    simp
  have hlt : s < t := lt_of_le_of_ne hst hse
  obtain ⟨u, -, hus, hulim⟩ := Kallenberg.Internal.Semimartingales.exists_antitone_nnrat_tendsto_nhdsGT s
  have hu : Tendsto (fun k ↦ (u k : ℝ≥0)) atTop (𝓝 s) := (tendsto_nhdsWithin_iff.1 hulim).1
  have hev : ∀ᶠ k in atTop, (u k : ℝ≥0) < t := (tendsto_order.1 hu).2 t hlt
  have hA_amb : MeasurableSet A := (evalFiltration Z).le s A hA
  have hlim := tendsto_setIntegral_clipped_sub (D := D) (Q := Q) ho j n (A := A) hA_amb
    (u := fun k ↦ (u k : ℝ≥0)) (v := fun _ ↦ t) (s := s) (t := t) hu tendsto_const_nhds
  have hzero : (fun k ↦ ∫ p in A, (clippedProcess D j n t p -
      clippedProcess D j n (u k : ℝ≥0) p) ∂Q) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [hev] with k hk
    have hsu : s ≤ (u k : ℝ≥0) := (hus k).le
    exact setIntegral_clipped_sub_eq_zero_rat_left D ho j n htest (u k) t hk
      ((evalFiltration Z).mono hsu A hA)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm)

private lemma martingale_clippedProcess
    (D : StoppedTests.Spec Z) {Q : Measure C(ℝ≥0, Z)} [IsProbabilityMeasure Q]
    (ho : ∀ᵐ p ∂Q, StoppedTests.IsOK D p) (j n : ℕ)
    (htest : ∀ q r : ℚ≥0, q < r → ∀ B ∈ pastPiSystem (Z := Z) q,
      ∫ p in B, (clippedProcess D j n (r : ℝ≥0) p -
        clippedProcess D j n (q : ℝ≥0) p) ∂Q = 0) :
    Martingale (clippedProcess D j n) (evalFiltration Z) Q := by
  refine ⟨stronglyAdapted_clippedProcess D j n, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((evalFiltration Z).le s)
    (integrable_clippedProcess D j n t Q)
    (fun A _ _ ↦ (integrable_clippedProcess D j n s Q).integrableOn)
    (fun A hA _ ↦ ?_)
    ((stronglyAdapted_clippedProcess D j n s).aestronglyMeasurable)).symm
  have hreal := setIntegral_clipped_sub_eq_zero_real D ho j n htest hst hA
  rw [integral_sub ((integrable_clippedProcess D j n t Q).integrableOn)
    ((integrable_clippedProcess D j n s Q).integrableOn)] at hreal
  linarith

private lemma martingale_stoppedProcess_of_probeTests
    (D : StoppedTests.Spec Z) {Q : Measure C(ℝ≥0, Z)} [IsProbabilityMeasure Q]
    (ho : ∀ᵐ p ∂Q, StoppedTests.IsOK D p)
    (htest : ∀ i (A : Set Z), MeasurableSet A →
      ∫ p in {p : C(ℝ≥0, Z) | p 0 ∈ A}, probeFunction D i p ∂Q = 0)
    (j n : ℕ) :
    Martingale (stoppedProcess (StoppedTests.val D j) (StoppedTests.hit D j n))
      (evalFiltration Z) Q := by
  have hpi : ∀ q r : ℚ≥0, q < r → ∀ B ∈ pastPiSystem (Z := Z) q,
      ∫ p in B, (clippedProcess D j n (r : ℝ≥0) p -
        clippedProcess D j n (q : ℝ≥0) p) ∂Q = 0 :=
    fun q r hqr B hB ↦ integral_clipped_sub_eq_zero_of_piSystem D htest j n hqr hB
  have hclipped := martingale_clippedProcess D ho j n hpi
  refine Martingale.congr hclipped (StoppedTests.stronglyAdapted_stoppedProcess D j n) fun t ↦ ?_
  filter_upwards [ho] with p hp
  exact clippedProcess_eq_of_ok hp

private lemma law_of_tests
    (D : StoppedTests.Spec Z) {Q : Measure C(ℝ≥0, Z)} [IsProbabilityMeasure Q]
    (ho : ∀ᵐ p ∂Q, StoppedTests.IsOK D p)
    (htest : ∀ i (A : Set Z), MeasurableSet A →
      ∫ p in {p : C(ℝ≥0, Z) | p 0 ∈ A}, probeFunction D i p ∂Q = 0) :
    StoppedTests.IsLaw D Q :=
  (StoppedTests.bounded D Q ho).2 fun j n ↦
    martingale_stoppedProcess_of_probeTests D ho htest j n

private lemma indicator_probeAt_eq_of_ok
    (D : StoppedTests.Spec Z) (x : TestIdx Z) (p : C(ℝ≥0, Z)) (hp : StoppedTests.IsOK D p)
    (A : Set Z) (hst : (x.s : ℝ≥0) ≤ (x.t : ℝ≥0)) :
    Set.indicator {q : C(ℝ≥0, Z) | q 0 ∈ A} (probeAt D x) p =
      (2 * ((x.bound : ℝ) + 1))⁻¹ *
        Set.indicator (x.past ∩ {q : C(ℝ≥0, Z) | q 0 ∈ A})
          (fun q ↦ stoppedProcess (StoppedTests.val D x.probe)
              (StoppedTests.hit D x.probe x.bound) (x.t : ℝ≥0) q -
            stoppedProcess (StoppedTests.val D x.probe)
              (StoppedTests.hit D x.probe x.bound) (x.s : ℝ≥0) q) p := by
  unfold probeAt
  rw [ite_eq_left hst]
  by_cases hpA : p 0 ∈ A
  · by_cases hpx : p ∈ x.past
    · have hpS : p ∈ {q : C(ℝ≥0, Z) | q 0 ∈ A} := hpA
      have hpC : p ∈ x.past ∩ {q : C(ℝ≥0, Z) | q 0 ∈ A} := ⟨hpx, hpS⟩
      rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hpx, Set.indicator_of_mem hpC,
        clippedProcess_eq_of_ok hp, clippedProcess_eq_of_ok hp, div_eq_inv_mul]
    · have hpS : p ∈ {q : C(ℝ≥0, Z) | q 0 ∈ A} := hpA
      have hpC : p ∉ x.past ∩ {q : C(ℝ≥0, Z) | q 0 ∈ A} := fun h ↦ hpx h.1
      rw [Set.indicator_of_mem hpS, Set.indicator_of_notMem hpx, Set.indicator_of_notMem hpC]
      simp
  · have hpS : p ∉ {q : C(ℝ≥0, Z) | q 0 ∈ A} := hpA
    have hpC : p ∉ x.past ∩ {q : C(ℝ≥0, Z) | q 0 ∈ A} := fun h ↦ hpS h.2
    rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hpC]
    simp

private lemma setIntegral_probeAt_eq_zero_of_martingale
    (D : StoppedTests.Spec Z) {Q : Measure C(ℝ≥0, Z)} [IsProbabilityMeasure Q]
    (ho : ∀ᵐ p ∂Q, StoppedTests.IsOK D p)
    (hM : ∀ j n, Martingale (stoppedProcess (StoppedTests.val D j) (StoppedTests.hit D j n))
      (evalFiltration Z) Q)
    (x : TestIdx Z) {A : Set Z} (hA : MeasurableSet A) :
    ∫ p in {p : C(ℝ≥0, Z) | p 0 ∈ A}, probeAt D x p ∂Q = 0 := by
  by_cases hst : (x.s : ℝ≥0) ≤ (x.t : ℝ≥0)
  · let S : Set C(ℝ≥0, Z) := {p | p 0 ∈ A}
    let C : Set C(ℝ≥0, Z) := x.past ∩ S
    have hS : MeasurableSet S :=
      (ContinuousMap.measurable_eval (X := ℝ≥0) (Y := Z) (0 : ℝ≥0)) hA
    have hS0 : MeasurableSet[evalFiltration Z (0 : ℝ≥0)] S :=
      (Kallenberg.Internal.StochasticEquations.comap_eval_le (E := Z) 0) S ⟨A, hA, rfl⟩
    have hSs : MeasurableSet[evalFiltration Z (x.s : ℝ≥0)] S :=
      (evalFiltration Z).mono (zero_le : (0 : ℝ≥0) ≤ (x.s : ℝ≥0)) S hS0
    have hAm : MeasurableSet[evalFiltration Z (x.s : ℝ≥0)] x.past :=
      measurableSet_of_mem_pastPiSystem x.past_mem
    have hC : MeasurableSet[evalFiltration Z (x.s : ℝ≥0)] C := hAm.inter hSs
    have hC_amb : MeasurableSet C := (evalFiltration Z).le (x.s : ℝ≥0) C hC
    have hMart := (hM x.probe x.bound).setIntegral_eq hst hC
    have hIntC : ∫ p in C, (stoppedProcess (StoppedTests.val D x.probe)
        (StoppedTests.hit D x.probe x.bound) (x.t : ℝ≥0) p -
          stoppedProcess (StoppedTests.val D x.probe)
            (StoppedTests.hit D x.probe x.bound) (x.s : ℝ≥0) p) ∂Q = 0 := by
      rw [integral_sub
        ((hM x.probe x.bound).integrable (x.t : ℝ≥0)).integrableOn
        ((hM x.probe x.bound).integrable (x.s : ℝ≥0)).integrableOn, sub_eq_zero]
      exact hMart.symm
    have hEq : (∫ p in S, probeAt D x p ∂Q) =
        (2 * ((x.bound : ℝ) + 1))⁻¹ *
          ∫ p in C, (stoppedProcess (StoppedTests.val D x.probe)
            (StoppedTests.hit D x.probe x.bound) (x.t : ℝ≥0) p -
              stoppedProcess (StoppedTests.val D x.probe)
                (StoppedTests.hit D x.probe x.bound) (x.s : ℝ≥0) p) ∂Q := by
      rw [← integral_indicator hS]
      rw [show (∫ p in C, (stoppedProcess (StoppedTests.val D x.probe)
            (StoppedTests.hit D x.probe x.bound) (x.t : ℝ≥0) p -
              stoppedProcess (StoppedTests.val D x.probe)
                (StoppedTests.hit D x.probe x.bound) (x.s : ℝ≥0) p) ∂Q) =
          ∫ p, C.indicator (fun q ↦ stoppedProcess (StoppedTests.val D x.probe)
              (StoppedTests.hit D x.probe x.bound) (x.t : ℝ≥0) q -
            stoppedProcess (StoppedTests.val D x.probe)
              (StoppedTests.hit D x.probe x.bound) (x.s : ℝ≥0) q) p ∂Q from
        (integral_indicator hC_amb).symm]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ho] with p hp
      exact indicator_probeAt_eq_of_ok D x p hp A hst
    change (∫ p in S, probeAt D x p ∂Q) = 0
    rw [hEq, hIntC, mul_zero]
  · unfold probeAt
    rw [ite_eq_right hst]
    simp

private lemma tests_of_law
    (D : StoppedTests.Spec Z) {Q : Measure C(ℝ≥0, Z)} [IsProbabilityMeasure Q]
    (hLaw : StoppedTests.IsLaw D Q) :
    (∀ᵐ p ∂Q, StoppedTests.IsOK D p) ∧
      ∀ i (A : Set Z), MeasurableSet A →
        ∫ p in {p : C(ℝ≥0, Z) | p 0 ∈ A}, probeFunction D i p ∂Q = 0 := by
  have ho : ∀ᵐ p ∂Q, StoppedTests.IsOK D p := hLaw.2.2.1
  refine ⟨ho, fun i A hA ↦ ?_⟩
  have hM := (StoppedTests.bounded D Q ho).1 hLaw
  exact setIntegral_probeAt_eq_zero_of_martingale D ho hM (testEnumeration (Z := Z) i) hA

end Kallenberg.Internal.StochasticGeometry.RationalPast

namespace Kallenberg.Internal.StochasticGeometry

open StoppedTests

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- The local martingale problem `D` is characterized by a countable family of bounded measurable
expectation identities: almost every path is admissible, and each test function has zero integral
on every event determined by the initial state. -/
theorem exists_isLaw_iff_countable_rationalPast_tests (D : StoppedTests.Spec Z) :
    ∃ H : ℕ → C(ℝ≥0, Z) → ℝ,
      (∀ i, Measurable (H i) ∧ ∀ p, |H i p| ≤ 1) ∧
        ∀ Q : Measure C(ℝ≥0, Z), IsProbabilityMeasure Q →
          (StoppedTests.IsLaw D Q ↔
            (∀ᵐ p ∂Q, StoppedTests.IsOK D p) ∧
              ∀ i (A : Set Z), MeasurableSet A →
                ∫ p in {p : C(ℝ≥0, Z) | p 0 ∈ A}, H i p ∂Q = 0) := by
  refine ⟨RationalPast.probeFunction D, fun i ↦
    ⟨RationalPast.measurable_probeFunction D i, RationalPast.abs_probeFunction_le D i⟩,
      fun Q _ ↦ ⟨fun hLaw ↦ RationalPast.tests_of_law D hLaw,
        fun ⟨ho, htest⟩ ↦ RationalPast.law_of_tests D ho htest⟩⟩

end Kallenberg.Internal.StochasticGeometry
