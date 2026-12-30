/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.Internal.ParticleSystems.CountConverse
public import Kallenberg.Internal.ParticleSystems.SingleHits
public import Kallenberg.Internal.ParticleSystems.RowLaplace
public import Kallenberg.Internal.ParticleSystems.CompoundLaws
public import Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
-- `import all` for the private `measurable_measure_sum`
import all Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.PointProcesses.DoublePoissonIntegrals
import Kallenberg.Internal.LimitTheorems.PoissonConvergence
import Kallenberg.Internal.VagueConvergence.LaplaceSemiringCriterion
import Kallenberg.Internal.VagueConvergence.VoidProbabilityConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Order.SupClosed

/-! # Auxiliary results: Poisson convergence on a dissecting semiring

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PoissonSuperpositions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

/-- The sum of a row of an array of point processes is measurable. -/
private lemma measurable_rowSum {Ω S ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S]
    [Bornology S] [Countable ι] {ξ : ι → Ω → Measure S} (hξ : ∀ j, IsPointProcess (ξ j) P) :
    Measurable (fun ω ↦ Measure.sum fun j ↦ ξ j ω) :=
  Kallenberg.Internal.PointProcesses.measurable_measure_sum (fun j ↦ (hξ j).measurable)

/-- The sum of a row of an array of point processes is a random measure when it is almost surely
finite on bounded sets. -/
private lemma isRandomMeasure_rowSum {Ω S ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [Bornology S] [Countable ι] {ξ : ι → Ω → Measure S} (hξ : ∀ j, IsPointProcess (ξ j) P)
    (hfin : ∀ᵐ ω ∂P, (Measure.sum fun j ↦ ξ j ω).IsBoundedlyFinite) :
    IsRandomMeasure (fun ω ↦ Measure.sum fun j ↦ ξ j ω) P :=
  ⟨measurable_rowSum hξ, hfin⟩

/-- The sets of a topologically dissecting semiring with zero `lam`-boundary are almost sure
continuity sets of a Poisson process with intensity `lam`. -/
private lemma subset_boundedContinuitySets_of_isTopologicallyDissecting {Ω' S : Type*}
    {m' : MeasurableSpace Ω'} [MeasurableSpace S]
    {P' : Measure Ω'} {lam : Measure S}
    [TopologicalSpace S] [BorelSpace S] [Bornology S]
    {ζ : Ω' → Measure S} (hζ : IsPoissonProcess ζ lam P') {C : Set (Set S)}
    (hdis : IsTopologicallyDissecting C) (hClam : ∀ J ∈ C, lam (frontier J) = 0) :
    C ⊆ boundedContinuitySets ζ P' := by
  intro J hJ
  refine ⟨(hdis.measurableSet_and_isBounded J hJ).1, (hdis.measurableSet_and_isBounded J hJ).2, ?_⟩
  have hfront : MeasurableSet (frontier J) := measurableSet_frontier
  have hpos : P' {ω | 0 < ζ ω (frontier J)} = 0 := by
    rw [Kallenberg.measure_poisson_pos hζ hfront, hClam J hJ]
    exact Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero
  have hall : ∀ᵐ ω ∂P', ζ ω (frontier J) = 0 := by
    rw [ae_iff]
    have hne : {ω | ζ ω (frontier J) ≠ 0} = {ω | 0 < ζ ω (frontier J)} := by
      ext ω
      exact (bot_lt_iff_ne_bot).symm
    rw [hne]
    exact hpos
  filter_upwards [hall] with ω hω
  exact hω

/-- For a point measure `μ` whose single-hit transform `hit U μ` is a zero-one measure and agrees
with restriction when `μ U ≤ 1`, the mass of `hit U μ` on `J ⊆ U` is bounded above by the indicator
of `μ J = 1`, and the latter is bounded above by that mass plus the indicator of `1 < μ U`. -/
private lemma hit_apply_bounds {S : Type*} [MeasurableSpace S] {U J : Set S}
    (hJ : MeasurableSet J) (hJU : J ⊆ U) {μ : Measure S}
    (h01 : ∀ A, MeasurableSet A → SingleHits.hit U μ A = 0 ∨ SingleHits.hit U μ A = 1)
    (hres : μ U ≤ 1 → SingleHits.hit U μ = μ.restrict U) :
    SingleHits.hit U μ J ≤ (if μ J = 1 then (1 : ℝ≥0∞) else 0) ∧
      (if μ J = 1 then (1 : ℝ≥0∞) else 0) ≤
        SingleHits.hit U μ J + (if 1 < μ U then (1 : ℝ≥0∞) else 0) := by
  constructor
  · rcases h01 J hJ with h | h
    · rw [h]
      exact zero_le
    · rw [h]
      have hJ1 : μ J = 1 := by
        have hU1 : μ U = 1 := by
          by_contra hne
          rw [SingleHits.hit, ite_eq_right hne] at h
          simp at h
        rw [SingleHits.hit, ite_eq_left hU1, Measure.restrict_apply hJ, Set.inter_eq_left.2 hJU] at h
        exact h
      simp [hJ1]
  · by_cases hJ1 : μ J = 1
    · rw [ite_eq_left hJ1]
      by_cases hUle : μ U ≤ 1
      · have hU1 : μ U = 1 := le_antisymm hUle (hJ1 ▸ measure_mono hJU)
        rw [hres hUle, Measure.restrict_apply hJ, Set.inter_eq_left.2 hJU, hJ1]
        exact le_add_right le_rfl
      · have hgt : 1 < μ U := lt_of_not_ge hUle
        rw [ite_eq_left hgt]
        exact le_add_left le_rfl
    · rw [ite_eq_right hJ1]
      exact zero_le

/-- For an array of point processes `ξ_j`, the mass on `J` of the sum of their single-hit measures
on `U` is bounded above by the sum of the single-hit probabilities on `J`, and the latter is
bounded above by that mass plus the sum of the probabilities of multiple hits on `U`. -/
private lemma bind_hit_bounds {Ω S ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [Bornology S] [Countable ι] {ξ : ι → Ω → Measure S}
    (hξ : ∀ j, IsPointProcess (ξ j) P) {U J : Set S} (hU : MeasurableSet U)
    (hUbdd : Bornology.IsBounded U) (hJ : MeasurableSet J) (hJU : J ⊆ U) :
    (Measure.sum fun j ↦ P.bind (SingleHits.hit U ∘ ξ j)) J ≤
        ∑' j, P {ω | ξ j ω J = 1} ∧
      (∑' j, P {ω | ξ j ω J = 1}) ≤
        (Measure.sum fun j ↦ P.bind (SingleHits.hit U ∘ ξ j)) J +
          ∑' j, P {ω | 1 < ξ j ω U} := by
  classical
  have hbind_apply : ∀ j, (P.bind (SingleHits.hit U ∘ ξ j)) J =
      ∫⁻ ω, (SingleHits.hit U (ξ j ω)) J ∂P := by
    intro j
    exact Measure.bind_apply hJ ((SingleHits.measurable_hit hU).comp (hξ j).measurable).aemeasurable
  have hsetJ : ∀ j, MeasurableSet {ω | ξ j ω J = 1} := fun j ↦
    ((Measure.measurable_coe hJ).comp (hξ j).measurable) (measurableSet_singleton 1)
  have hifJ : ∀ j, (fun ω ↦ if ξ j ω J = 1 then (1 : ℝ≥0∞) else 0) =
      {ω | ξ j ω J = 1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    intro j
    funext ω
    by_cases h : ξ j ω J = 1 <;> simp [h]
  have hsetU : ∀ j, MeasurableSet {ω | 1 < ξ j ω U} := fun j ↦
    (measurableSet_Ioi (a := (1 : ℝ≥0∞))).preimage
      ((Measure.measurable_coe hU).comp (hξ j).measurable)
  have hifU : ∀ j, (fun ω ↦ if 1 < ξ j ω U then (1 : ℝ≥0∞) else 0) =
      {ω | 1 < ξ j ω U}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    intro j
    funext ω
    by_cases h : 1 < ξ j ω U <;> simp [h]
  constructor
  · rw [Measure.sum_apply _ hJ]
    refine ENNReal.tsum_le_tsum fun j ↦ ?_
    rw [hbind_apply j]
    have hae : ∀ᵐ ω ∂P, (SingleHits.hit U (ξ j ω)) J ≤
        (if ξ j ω J = 1 then (1 : ℝ≥0∞) else 0) := by
      filter_upwards [(SingleHits.spec (hξ j) hU hUbdd).1] with ω hω
      exact (hit_apply_bounds hJ hJU hω.1 hω.2).1
    refine le_trans (lintegral_mono_ae hae) (le_of_eq ?_)
    rw [hifJ j]
    exact lintegral_indicator_one (hsetJ j)
  · calc
      (∑' j, P {ω | ξ j ω J = 1})
          ≤ ∑' j, ((P.bind (SingleHits.hit U ∘ ξ j)) J + P {ω | 1 < ξ j ω U}) := by
            refine ENNReal.tsum_le_tsum fun j ↦ ?_
            have hae : ∀ᵐ ω ∂P, (if ξ j ω J = 1 then (1 : ℝ≥0∞) else 0) ≤
                (SingleHits.hit U (ξ j ω)) J + (if 1 < ξ j ω U then (1 : ℝ≥0∞) else 0) := by
              filter_upwards [(SingleHits.spec (hξ j) hU hUbdd).1] with ω hω
              exact (hit_apply_bounds hJ hJU hω.1 hω.2).2
            have hEq : (∫⁻ ω, ((SingleHits.hit U (ξ j ω)) J +
                  (if 1 < ξ j ω U then (1 : ℝ≥0∞) else 0)) ∂P) =
                (P.bind (SingleHits.hit U ∘ ξ j)) J + P {ω | 1 < ξ j ω U} := by
              calc
                (∫⁻ ω, ((SingleHits.hit U (ξ j ω)) J +
                    (if 1 < ξ j ω U then (1 : ℝ≥0∞) else 0)) ∂P)
                    = (∫⁻ ω, (SingleHits.hit U (ξ j ω)) J ∂P) +
                        ∫⁻ ω, (if 1 < ξ j ω U then (1 : ℝ≥0∞) else 0) ∂P := by
                        rw [lintegral_add_left]
                        exact (Measure.measurable_coe hJ).comp
                          ((SingleHits.measurable_hit hU).comp (hξ j).measurable)
                _ = (∫⁻ ω, (SingleHits.hit U (ξ j ω)) J ∂P) +
                        P {ω | 1 < ξ j ω U} := by
                        congr 1
                        rw [hifU j]
                        exact lintegral_indicator_one (hsetU j)
                _ = (P.bind (SingleHits.hit U ∘ ξ j)) J + P {ω | 1 < ξ j ω U} := by
                        rw [hbind_apply j]
            have hleft : P {ω | ξ j ω J = 1} =
                ∫⁻ ω, (if ξ j ω J = 1 then (1 : ℝ≥0∞) else 0) ∂P := by
              rw [hifJ j]
              exact (lintegral_indicator_one (hsetJ j)).symm
            rw [hleft, ← hEq]
            exact lintegral_mono_ae hae
      _ = (Measure.sum fun j ↦ P.bind (SingleHits.hit U ∘ ξ j)) J +
            ∑' j, P {ω | 1 < ξ j ω U} := by
            rw [ENNReal.tsum_add, ← Measure.sum_apply _ hJ]

open Classical in
/-- On a set `J` of a refined finite family, the value of the simple sum `∑ c_B 1_B` is the sum
of the coefficients `c_B` over the sets `B` containing `J`. -/
private lemma eval_refinement_eq_sum {S : Type*} {F G : Finset (Set S)} {c : Set S → ℝ≥0}
    (hsep : ∀ J ∈ G, ∀ B ∈ F, J ⊆ B ∨ Disjoint J B) {J : Set S} (hJ : J ∈ G) {s : S} (hs : s ∈ J) :
    (∑ B ∈ F, B.indicator (fun _ ↦ c B) s) = ∑ B ∈ F, if J ⊆ B then c B else 0 := by
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  rcases hsep J hJ B hB with hsub | hdisj
  · rw [ite_eq_left hsub, Set.indicator_of_mem (hsub hs)]
  · have hnot : s ∉ B := Set.disjoint_left.1 hdisj hs
    have hns : ¬ J ⊆ B := fun h ↦ hnot (h hs)
    rw [ite_eq_right hns, Set.indicator_of_notMem hnot]

open Classical in
/-- A simple sum `∑ c_B 1_B` whose support is contained in a union of disjoint sets `G` equals the
sum over `G` of the indicators of these sets weighted by the coefficient sums. -/
private lemma eq_sum_indicators_of_refinement {S : Type*} {U : Set S} {F G : Finset (Set S)}
    {c : Set S → ℝ≥0} (hdisj : (↑G : Set (Set S)).PairwiseDisjoint id)
    (hsep : ∀ J ∈ G, ∀ B ∈ F, J ⊆ B ∨ Disjoint J B) (hU : U = ⋃₀ (↑G : Set (Set S)))
    (hsupp : Function.support (fun s ↦ ∑ B ∈ F, B.indicator (fun _ ↦ c B) s) ⊆ U) :
    (fun s ↦ ∑ B ∈ F, B.indicator (fun _ ↦ c B) s) =
      fun s ↦ ∑ J ∈ G, J.indicator (fun _ ↦ ∑ B ∈ F, if J ⊆ B then c B else 0) s := by
  funext s
  by_cases hs : s ∈ U
  · have hs' : s ∈ ⋃₀ (↑G : Set (Set S)) := by rwa [← hU]
    obtain ⟨J0, hJ0, hsJ0⟩ := Set.mem_sUnion.mp hs'
    have huniq : ∀ J ∈ G, s ∈ J → J = J0 := by
      intro J hJ hsJ
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hJ hJ0 hne) hsJ hsJ0
    rw [Finset.sum_eq_single_of_mem J0 hJ0]
    · rw [Set.indicator_of_mem hsJ0]
      exact eval_refinement_eq_sum hsep hJ0 hsJ0
    · intro J hJ hne
      exact Set.indicator_of_notMem (fun hsJ ↦ hne (huniq J hJ hsJ)) _
  · have hnot : ∀ J ∈ G, s ∉ J := fun J hJ hsJ ↦
      hs (hU ▸ Set.mem_sUnion.mpr ⟨J, Finset.mem_coe.mpr hJ, hsJ⟩)
    rw [Finset.sum_eq_zero (fun J hJ ↦ Set.indicator_of_notMem (hnot J hJ) _)]
    exact Function.notMem_support.mp (fun h ↦ hs (hsupp h))

open Classical in
/-- The one-minus-exponential of a simple sum `∑ c_B 1_B` supported in a union of disjoint sets
`G` equals the sum over `G` of the indicators weighted by the one-minus-exponential of the
coefficient sums. -/
private lemma oneSubExpNeg_comp_eq_sum_indicators {S : Type*} {U : Set S} {F G : Finset (Set S)}
    {c : Set S → ℝ≥0} (hdisj : (↑G : Set (Set S)).PairwiseDisjoint id)
    (hsep : ∀ J ∈ G, ∀ B ∈ F, J ⊆ B ∨ Disjoint J B) (hU : U = ⋃₀ (↑G : Set (Set S)))
    (hsupp : Function.support (fun s ↦ ∑ B ∈ F, B.indicator (fun _ ↦ c B) s) ⊆ U) :
    (fun s ↦ ENNReal.oneSubExpNeg (((∑ B ∈ F, B.indicator (fun _ ↦ c B) s : ℝ≥0) : ℝ≥0∞))) =
      fun s ↦ ∑ J ∈ G, J.indicator
        (fun _ ↦ ENNReal.oneSubExpNeg (((∑ B ∈ F, if J ⊆ B then c B else 0 : ℝ≥0) : ℝ≥0∞))) s := by
  funext s
  by_cases hs : s ∈ U
  · have hs' : s ∈ ⋃₀ (↑G : Set (Set S)) := by rwa [← hU]
    obtain ⟨J0, hJ0, hsJ0⟩ := Set.mem_sUnion.mp hs'
    have huniq : ∀ J ∈ G, s ∈ J → J = J0 := by
      intro J hJ hsJ
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hJ hJ0 hne) hsJ hsJ0
    rw [Finset.sum_eq_single_of_mem J0 hJ0]
    · rw [Set.indicator_of_mem hsJ0]
      rw [eval_refinement_eq_sum hsep hJ0 hsJ0]
    · intro J hJ hne
      exact Set.indicator_of_notMem (fun hsJ ↦ hne (huniq J hJ hsJ)) _
  · have hnot : ∀ J ∈ G, s ∉ J := fun J hJ hsJ ↦
      hs (hU ▸ Set.mem_sUnion.mpr ⟨J, Finset.mem_coe.mpr hJ, hsJ⟩)
    rw [Finset.sum_eq_zero (fun J hJ ↦ Set.indicator_of_notMem (hnot J hJ) _)]
    have hzero : (∑ B ∈ F, B.indicator (fun _ ↦ c B) s : ℝ≥0) = 0 := by
      by_contra hne
      exact hs (hsupp (Function.mem_support.mpr hne))
    rw [hzero]
    exact Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero

section SemiringLimitMain

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {ι : ℕ → Type*} [∀ n, Countable (ι n)] {ξ : (n : ℕ) → ι n → Ω → Measure S}

/-- Under the hypotheses of the convergence criterion, for any set `U` in the ring generated by
the semiring `C`, the sums of single-hit and multiple-hit probabilities on `U` have the stated
Poisson limits. -/
private lemma counts_of_tendstoInLawVague_of_mem_supClosure
    (hnull : IsNullRandomMeasureArray ξ P) (hξ : ∀ n j, IsPointProcess (ξ n j) P)
    (hfin : ∀ n, ∀ᵐ ω ∂P, (Measure.sum fun j ↦ ξ n j ω).IsBoundedlyFinite) {lam : Measure S}
    [lam.IsBoundedlyFinite] {ζ : Ω' → Measure S} (hζ : IsPoissonProcess ζ lam P') {C : Set (Set S)}
    (hC : IsSetSemiring C) (hdis : IsTopologicallyDissecting C) (hClam : ∀ J ∈ C, lam (frontier J) = 0)
    (h : TendstoInLawVague (fun n ω ↦ Measure.sum fun j ↦ ξ n j ω) atTop ζ (fun _ ↦ P) P')
    {U : Set S} (hU : U ∈ supClosure C) :
    Tendsto (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω U}) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∑' j, P {ω | ξ n j ω U = 1}) atTop (𝓝 (lam U)) := by
  classical
  have hCζ := subset_boundedContinuitySets_of_isTopologicallyDissecting hζ hdis hClam
  have hdis' := Kallenberg.Internal.VagueConvergence.isTopologicallyDissecting_supClosure hC hdis
  have hUmeas : MeasurableSet U := (hdis'.measurableSet_and_isBounded U hU).1
  have hUbdd : Bornology.IsBounded U := (hdis'.measurableSet_and_isBounded U hU).2
  have hX_rm : ∀ n, IsRandomMeasure (fun ω ↦ Measure.sum fun j ↦ ξ n j ω) P := fun n ↦
    isRandomMeasure_rowSum (ξ := ξ n) (hξ n) (hfin n)
  have hζ_pt : IsPointProcess ζ P' := Kallenberg.isPointProcess_of_isPoissonProcess hζ
  have hζ_rm : IsRandomMeasure ζ P' := hζ_pt.toIsRandomMeasure
  have hsimple : IsSimpleOver C (U.indicator fun _ ↦ (1 : ℝ≥0)) :=
    Kallenberg.Internal.VagueConvergence.isSimpleOver_indicator_of_mem_supClosure hC hU (1 : ℝ≥0)
  have h1 := Kallenberg.Internal.VagueConvergence.tendstoInDistribution_lintegral_of_isSimpleOver
    hX_rm hζ_rm h hCζ hsimple
  have h2 : ∀ μ : Measure S,
      (∫⁻ s, (U.indicator (fun _ ↦ (1 : ℝ≥0)) s : ℝ≥0) ∂μ) = μ U := by
    intro μ
    rw [Kallenberg.Internal.VagueConvergence.lintegral_indicator_const_nnreal hUmeas (1 : ℝ≥0)]
    simp
  have hdist : TendstoInDistribution (fun n ω ↦ (Measure.sum fun j ↦ ξ n j ω) U) atTop
      (fun ω ↦ ζ ω U) (fun _ ↦ P) P' := by
    simpa only [h2] using h1
  exact Kallenberg.Internal.ParticleSystems.CountConverse.counts hnull hξ hζ hUmeas hUbdd hdist

/-- The forward implication of the convergence criterion. -/
private lemma necessity_of_tendstoInLawVague_sum
    (hnull : IsNullRandomMeasureArray ξ P) (hξ : ∀ n j, IsPointProcess (ξ n j) P)
    (hfin : ∀ n, ∀ᵐ ω ∂P, (Measure.sum fun j ↦ ξ n j ω).IsBoundedlyFinite) {lam : Measure S}
    [lam.IsBoundedlyFinite] {ζ : Ω' → Measure S} (hζ : IsPoissonProcess ζ lam P') {C : Set (Set S)}
    (hC : IsSetSemiring C) (hdis : IsTopologicallyDissecting C) (hClam : ∀ J ∈ C, lam (frontier J) = 0)
    (h : TendstoInLawVague (fun n ω ↦ Measure.sum fun j ↦ ξ n j ω) atTop ζ (fun _ ↦ P) P') :
    (∀ J ∈ C, Tendsto (fun n ↦ ∑' j, P {ω | ξ n j ω J = 1}) atTop (𝓝 (lam J))) ∧
      ∀ B, MeasurableSet B → Bornology.IsBounded B →
        Tendsto (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω B}) atTop (𝓝 0) := by
  classical
  have hJ : ∀ J ∈ C, Tendsto (fun n ↦ ∑' j, P {ω | ξ n j ω J = 1}) atTop (𝓝 (lam J)) := by
    intro J hJ
    exact (counts_of_tendstoInLawVague_of_mem_supClosure hnull hξ hfin hζ hC hdis hClam h
      (subset_supClosure hJ)).2
  refine ⟨hJ, ?_⟩
  intro B hBmeas hBbdd
  obtain ⟨U, hU, hBU⟩ :=
    Kallenberg.Internal.VagueConvergence.exists_mem_supClosure_superset hC hdis hBmeas hBbdd
  have hUcounts := counts_of_tendstoInLawVague_of_mem_supClosure hnull hξ hfin hζ hC hdis hClam h hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUcounts.1
    (fun n ↦ zero_le) fun n ↦ ?_
  refine ENNReal.tsum_le_tsum fun j ↦ ?_
  refine measure_mono fun ω hω ↦ ?_
  exact lt_of_lt_of_le hω (measure_mono hBU)

/-- The reverse implication of the convergence criterion. -/
private lemma sufficiency_of_tendsto_counts
    (hnull : IsNullRandomMeasureArray ξ P) (hξ : ∀ n j, IsPointProcess (ξ n j) P)
    (hfin : ∀ n, ∀ᵐ ω ∂P, (Measure.sum fun j ↦ ξ n j ω).IsBoundedlyFinite) {lam : Measure S}
    [lam.IsBoundedlyFinite] {ζ : Ω' → Measure S} (hζ : IsPoissonProcess ζ lam P') {C : Set (Set S)}
    (hC : IsSetSemiring C) (hdis : IsTopologicallyDissecting C) (hClam : ∀ J ∈ C, lam (frontier J) = 0)
    (h1 : ∀ J ∈ C, Tendsto (fun n ↦ ∑' j, P {ω | ξ n j ω J = 1}) atTop (𝓝 (lam J)))
    (h2 : ∀ B, MeasurableSet B → Bornology.IsBounded B →
      Tendsto (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω B}) atTop (𝓝 0)) :
    TendstoInLawVague (fun n ω ↦ Measure.sum fun j ↦ ξ n j ω) atTop ζ (fun _ ↦ P) P' := by
  classical
  let X : (n : ℕ) → Ω → Measure S := fun n ω ↦ Measure.sum fun j ↦ ξ n j ω
  change TendstoInLawVague X atTop ζ (fun _ ↦ P) P'
  have hX_rm : ∀ n, IsRandomMeasure (X n) P := fun n ↦
    isRandomMeasure_rowSum (ξ := ξ n) (hξ n) (hfin n)
  have hζ_pt : IsPointProcess ζ P' := Kallenberg.isPointProcess_of_isPoissonProcess hζ
  have hζ_rm : IsRandomMeasure ζ P' := hζ_pt.toIsRandomMeasure
  have hCζ : C ⊆ boundedContinuitySets ζ P' :=
    subset_boundedContinuitySets_of_isTopologicallyDissecting hζ hdis hClam
  refine Kallenberg.Internal.VagueConvergence.tendstoInLawVague_of_laplace_isSimpleOver
    hX_rm hζ_rm hC hdis hCζ ?_
  intro f hf hf1
  obtain ⟨F, c, hF, hfeq⟩ := hf
  set g : S → ℝ≥0 := fun s ↦ ∑ B ∈ F, B.indicator (fun _ ↦ c B) s with hgdef
  have hfg : f = g := hfeq.trans hgdef.symm
  have hg_simple : IsSimpleOver C g := ⟨F, c, hF, hgdef⟩
  rw [hfg] at hf1 ⊢
  have hIsDis : IsDissectingSemiring C :=
    Kallenberg.Internal.VagueConvergence.isDissectingSemiring_of_isTopologicallyDissecting hC hdis
  obtain ⟨hg_meas, _, hg_supp_bdd⟩ :=
    (Kallenberg.Internal.PointProcesses.isSimpleOver_spec (C := C) hIsDis).1 g hg_simple
  have hg_meas_enn : Measurable (fun s : S => (g s : ℝ≥0∞)) := hg_meas.coe_nnreal_ennreal
  obtain ⟨G, hGC, hGdisj, hGsep, hGunion⟩ :=
    Kallenberg.Internal.VagueConvergence.exists_finset_refinement hC hF
  let U : Set S := ⋃₀ (↑G : Set (Set S))
  have hUmeas : MeasurableSet U := by
    change MeasurableSet (⋃₀ (↑G : Set (Set S)))
    exact MeasurableSet.sUnion G.countable_toSet fun J hJ =>
      (hdis.measurableSet_and_isBounded J (hGC hJ)).1
  have hUbdd : Bornology.IsBounded U := by
    change Bornology.IsBounded (⋃₀ (↑G : Set (Set S)))
    exact (Bornology.isBounded_sUnion G.finite_toSet).2 fun J hJ =>
      (hdis.measurableSet_and_isBounded J (hGC hJ)).2
  have hgsupp : Function.support g ⊆ U := by
    intro s hs
    rw [hgdef] at hs
    change s ∈ ⋃₀ (↑G : Set (Set S))
    rw [hGunion]
    by_contra hnot
    exact hs (Finset.sum_eq_zero fun B hB =>
      Set.indicator_of_notMem (fun hsB => hnot ⟨B, Finset.mem_coe.mpr hB, hsB⟩) _)
  have hgsupp_enn : Function.support (fun s : S => (g s : ℝ≥0∞)) ⊆ U := by
    intro s hs
    refine hgsupp ?_
    intro h0
    exact hs (by simp [h0])
  let d : Set S → ℝ≥0 := fun J ↦ ∑ B ∈ F, if J ⊆ B then c B else 0
  have hg_sum : g = fun s ↦ ∑ J ∈ G, J.indicator (fun _ ↦ d J) s := by
    simpa only [d, hgdef] using eq_sum_indicators_of_refinement hGdisj hGsep rfl hgsupp
  have hpsi_sum : (fun s ↦ ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞)) =
      fun s ↦ ∑ J ∈ G, J.indicator
        (fun _ ↦ ENNReal.oneSubExpNeg ((d J : ℝ≥0) : ℝ≥0∞)) s := by
    simpa only [d, hgdef] using oneSubExpNeg_comp_eq_sum_indicators hGdisj hGsep rfl hgsupp
  let ν : ℕ → Measure S := fun n ↦ Measure.sum fun j ↦ P.bind (SingleHits.hit U ∘ ξ n j)
  have hν_apply : ∀ (n : ℕ) (J : Set S), MeasurableSet J →
      ν n J = ∑' j, (P.bind (SingleHits.hit U ∘ ξ n j)) J := fun n J hJ =>
    Measure.sum_apply _ hJ
  have hνJ : ∀ J ∈ G, Tendsto (fun n ↦ ν n J) atTop (𝓝 (lam J)) := by
    intro J hJ
    have hJmeas : MeasurableSet J := (hdis.measurableSet_and_isBounded J (hGC hJ)).1
    have hJbdd : Bornology.IsBounded J := (hdis.measurableSet_and_isBounded J (hGC hJ)).2
    have hJU : J ⊆ U := by
      change J ⊆ ⋃₀ (↑G : Set (Set S))
      exact Set.subset_sUnion_of_mem (Finset.mem_coe.mpr hJ)
    have hA : Tendsto (fun n ↦ ∑' j, P {ω | ξ n j ω J = 1}) atTop (𝓝 (lam J)) := h1 J (hGC hJ)
    have ht : Tendsto (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω U}) atTop (𝓝 0) := h2 U hUmeas hUbdd
    have hlam_lt_top : lam J ≠ ∞ :=
      ne_of_lt (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (μ := lam) hJbdd)
    have hlim : Tendsto (fun n ↦ ν n J) atTop (𝓝 (lam J / 1)) := by
      refine ENNReal.tendsto_intensity_of_deficit_bounds (a := 1) (v := lam J)
        (A := fun n ↦ ∑' j, P {ω | ξ n j ω J = 1}) (p := fun n ↦ ν n J)
        (t := fun n ↦ ∑' j, P {ω | 1 < ξ n j ω U})
        one_ne_zero ENNReal.one_ne_top hlam_lt_top ?_ ?_ hA ht
      · intro n
        have hb := bind_hit_bounds (ξ := ξ n) (hξ n) hUmeas hUbdd hJmeas hJU
        simpa using hb.1
      · intro n
        have hb := bind_hit_bounds (ξ := ξ n) (hξ n) hUmeas hUbdd hJmeas hJU
        simpa using hb.2
    simpa using hlim
  have hν_laplace (n : ℕ) :
      (∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂ν n) =
        ∑ J ∈ G, ENNReal.oneSubExpNeg ((d J : ℝ≥0) : ℝ≥0∞) * ν n J := by
    rw [hpsi_sum, lintegral_finsetSum G (fun J hJ ↦ by
      have hJmeas : MeasurableSet J := (hdis.measurableSet_and_isBounded J (hGC hJ)).1
      exact measurable_const.indicator hJmeas)]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hJmeas : MeasurableSet J := (hdis.measurableSet_and_isBounded J (hGC hJ)).1
    rw [lintegral_indicator_const hJmeas]
  have hlam_laplace :
      (∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂lam) =
        ∑ J ∈ G, ENNReal.oneSubExpNeg ((d J : ℝ≥0) : ℝ≥0∞) * lam J := by
    rw [hpsi_sum, lintegral_finsetSum G (fun J hJ ↦ by
      have hJmeas : MeasurableSet J := (hdis.measurableSet_and_isBounded J (hGC hJ)).1
      exact measurable_const.indicator hJmeas)]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hJmeas : MeasurableSet J := (hdis.measurableSet_and_isBounded J (hGC hJ)).1
    rw [lintegral_indicator_const hJmeas]
  have hν_laplace_tendsto :
      Tendsto (fun n ↦ ∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂ν n) atTop
        (𝓝 (∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂lam)) := by
    simp_rw [hν_laplace, hlam_laplace]
    refine tendsto_finsetSum G fun J hJ ↦ ?_
    have hne_top : ENNReal.oneSubExpNeg ((d J : ℝ≥0) : ℝ≥0∞) ≠ ∞ := by
      exact ne_of_lt (lt_of_le_of_lt (Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one _) ENNReal.one_lt_top)
    exact ENNReal.Tendsto.const_mul (hνJ J hJ) (Or.inr hne_top)
  have hν_laplace_alt (n : ℕ) :
      (∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂ν n) =
        ∑' j, ∫⁻ ω, ENNReal.oneSubExpNeg
          (∫⁻ s, (g s : ℝ≥0∞) ∂(SingleHits.hit U (ξ n j ω))) ∂P := by
    have hνn : ν n = Measure.sum fun j ↦ P.bind (SingleHits.hit U ∘ ξ n j) := rfl
    rw [hνn, lintegral_sum_measure]
    refine tsum_congr fun j ↦ ?_
    have hhit_meas : Measurable (fun ω ↦ SingleHits.hit U (ξ n j ω)) :=
      (SingleHits.measurable_hit hUmeas).comp (hξ n j).measurable
    have hg_psi_meas : Measurable (fun s : S ↦ ENNReal.oneSubExpNeg ((g s : ℝ≥0∞))) :=
      Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp hg_meas_enn
    rw [Measure.lintegral_bind (μ := SingleHits.hit U ∘ ξ n j)
      hhit_meas.aemeasurable hg_psi_meas.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [(SingleHits.spec (hξ n j) hUmeas hUbdd).1] with ω hω
    exact (SingleHits.linear hω.1 hg_meas_enn).symm
  have hlower (n : ℕ) :
      (∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂ν n) ≤
        ∑' j, ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(ξ n j ω)) ∂P := by
    rw [hν_laplace_alt n]
    refine ENNReal.tsum_le_tsum fun j ↦ ?_
    refine lintegral_mono_ae ?_
    filter_upwards [(SingleHits.spec (hξ n j) hUmeas hUbdd).1] with ω hω
    by_cases hUle : ξ n j ω U ≤ 1
    · rw [hω.2 hUle, setLIntegral_eq_of_support_subset (μ := ξ n j ω) hgsupp_enn]
    · have hgt : 1 < ξ n j ω U := lt_of_not_ge hUle
      have hne : ξ n j ω U ≠ 1 := ne_of_gt hgt
      have hzero : SingleHits.hit U (ξ n j ω) = 0 := by
        simp [SingleHits.hit, hne]
      rw [hzero]
      simp [Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero]
  have hupper (n : ℕ) :
      (∑' j, ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(ξ n j ω)) ∂P) ≤
        (∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂ν n) +
          ∑' j, P {ω | 1 < ξ n j ω U} := by
    rw [hν_laplace_alt n]
    calc
      (∑' j, ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(ξ n j ω)) ∂P)
          ≤ ∑' j, (∫⁻ ω, ENNReal.oneSubExpNeg
                (∫⁻ s, (g s : ℝ≥0∞) ∂(SingleHits.hit U (ξ n j ω))) ∂P +
                P {ω | 1 < ξ n j ω U}) := by
            refine ENNReal.tsum_le_tsum fun j ↦ ?_
            have hpt : ∀ᵐ ω ∂P,
                ENNReal.oneSubExpNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(ξ n j ω)) ≤
                  ENNReal.oneSubExpNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(SingleHits.hit U (ξ n j ω))) +
                    (if 1 < ξ n j ω U then (1 : ℝ≥0∞) else 0) := by
              filter_upwards [(SingleHits.spec (hξ n j) hUmeas hUbdd).1] with ω hω
              by_cases hUle : ξ n j ω U ≤ 1
              · rw [hω.2 hUle]
                have hif : (if (1 : ℝ≥0∞) < ξ n j ω U then (1 : ℝ≥0∞) else 0) = 0 := by
                  rw [ite_eq_right (not_lt.mpr hUle)]
                rw [hif, add_zero, setLIntegral_eq_of_support_subset (μ := ξ n j ω) hgsupp_enn]
              · have hgt : 1 < ξ n j ω U := lt_of_not_ge hUle
                rw [ite_eq_left hgt]
                exact (Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one _).trans (le_add_left le_rfl)
            have hmeas1 : Measurable fun ω ↦
                ENNReal.oneSubExpNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(SingleHits.hit U (ξ n j ω))) :=
              Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp
                ((Measure.measurable_lintegral hg_meas_enn).comp
                  ((SingleHits.measurable_hit hUmeas).comp (hξ n j).measurable))
            have hsetU : MeasurableSet {ω | 1 < ξ n j ω U} :=
              (measurableSet_Ioi (a := (1 : ℝ≥0∞))).preimage
                ((Measure.measurable_coe hUmeas).comp (hξ n j).measurable)
            have hifU : (fun ω ↦ if 1 < ξ n j ω U then (1 : ℝ≥0∞) else 0) =
                {ω | 1 < ξ n j ω U}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
              funext ω
              by_cases h : 1 < ξ n j ω U <;> simp [h]
            calc
              (∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(ξ n j ω)) ∂P)
                  ≤ ∫⁻ ω, (ENNReal.oneSubExpNeg
                        (∫⁻ s, (g s : ℝ≥0∞) ∂(SingleHits.hit U (ξ n j ω))) +
                        (if 1 < ξ n j ω U then (1 : ℝ≥0∞) else 0)) ∂P :=
                        lintegral_mono_ae hpt
              _ = (∫⁻ ω, ENNReal.oneSubExpNeg
                        (∫⁻ s, (g s : ℝ≥0∞) ∂(SingleHits.hit U (ξ n j ω))) ∂P) +
                    ∫⁻ ω, (if 1 < ξ n j ω U then (1 : ℝ≥0∞) else 0) ∂P := by
                        rw [lintegral_add_left hmeas1]
              _ = (∫⁻ ω, ENNReal.oneSubExpNeg
                        (∫⁻ s, (g s : ℝ≥0∞) ∂(SingleHits.hit U (ξ n j ω))) ∂P) +
                    P {ω | 1 < ξ n j ω U} := by
                        congr 1
                        rw [hifU]
                        exact lintegral_indicator_one hsetU
      _ = (∑' j, ∫⁻ ω, ENNReal.oneSubExpNeg
              (∫⁻ s, (g s : ℝ≥0∞) ∂(SingleHits.hit U (ξ n j ω))) ∂P) +
            ∑' j, P {ω | 1 < ξ n j ω U} := by
            rw [ENNReal.tsum_add]
  have hr_tendsto : Tendsto (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω U}) atTop (𝓝 0) := h2 U hUmeas hUbdd
  have hupper_tendsto :
      Tendsto (fun n ↦ (∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂ν n) +
          ∑' j, P {ω | 1 < ξ n j ω U}) atTop
        (𝓝 ((∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂lam) + 0)) :=
    hν_laplace_tendsto.add hr_tendsto
  have hS_tendsto :
      Tendsto (fun n ↦ ∑' j, ∫⁻ ω, ENNReal.oneSubExpNeg
          (∫⁻ s, (g s : ℝ≥0∞) ∂(ξ n j ω)) ∂P) atTop
        (𝓝 (∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂lam)) := by
    have hupper_tendsto' :
        Tendsto (fun n ↦ (∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂ν n) +
            ∑' j, P {ω | 1 < ξ n j ω U}) atTop
          (𝓝 (∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂lam)) := by
      simpa using hupper_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hν_laplace_tendsto hupper_tendsto' hlower hupper
  have hrow : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, g s ∂X n ω) ∂P) atTop
      (𝓝 (ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂lam))) := by
    have hcrit := (Kallenberg.Internal.ParticleSystems.RowLaplace.criterion hnull hg_meas hg_supp_bdd hf1
      (∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂lam)).mpr hS_tendsto
    simpa [X] using hcrit
  have hζ_laplace : (∫ ω, ENNReal.expNeg (∫⁻ s, g s ∂ζ ω) ∂P') =
      ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg ((g s : ℝ≥0) : ℝ≥0∞) ∂lam) := by
    simpa using Kallenberg.Internal.ParticleSystems.CompoundLaws.poissonLaplace hζ hg_meas_enn
  rw [hζ_laplace]
  exact hrow

/-- [kallenberg2021], Theorem 30.1 (Grigelionis): let `(ξ_{nj})` be a null array of point processes,
`ζ` a Poisson process with intensity `lam`, and `C` a dissecting semiring of bounded sets `J` with
`lam ∂J = 0`. Then `∑_j ξ_{nj} → ζ` in distribution for the vague topology iff
`∑_j P {ξ_{nj} J = 1} → lam J` for all `J` in `C`, and `∑_j P {ξ_{nj} B > 1} → 0` for all bounded
measurable sets `B`. The word "dissecting" has its topological sense, as in Chapter 23. The row sums
are assumed almost surely finite on bounded sets, so that they are random measures; for finite rows
this holds, and for infinite rows it does not follow from the other hypotheses, see
`exists_isNullRandomMeasureArray_ae_not_isBoundedlyFinite_sum`. -/
theorem tendstoInLawVague_sum_iff_of_isPoissonProcess (hnull : IsNullRandomMeasureArray ξ P)
    (hξ : ∀ n j, IsPointProcess (ξ n j) P) (hfin : ∀ n, ∀ᵐ ω ∂P, (Measure.sum fun j ↦ ξ n j ω).IsBoundedlyFinite) {lam : Measure S}
    [lam.IsBoundedlyFinite] {ζ : Ω' → Measure S} (hζ : IsPoissonProcess ζ lam P') {C : Set (Set S)} (hC : IsSetSemiring C)
    (hdis : IsTopologicallyDissecting C) (hClam : ∀ J ∈ C, lam (frontier J) = 0) :
    TendstoInLawVague (fun n ω ↦ Measure.sum fun j ↦ ξ n j ω) atTop ζ (fun _ ↦ P) P' ↔
      (∀ J ∈ C, Tendsto (fun n ↦ ∑' j, P {ω | ξ n j ω J = 1}) atTop (𝓝 (lam J))) ∧
        ∀ B, MeasurableSet B → Bornology.IsBounded B → Tendsto (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω B}) atTop (𝓝 0) := by
  constructor
  · intro h
    exact necessity_of_tendstoInLawVague_sum hnull hξ hfin hζ hC hdis hClam h
  · rintro ⟨h1, h2⟩
    exact sufficiency_of_tendsto_counts hnull hξ hfin hζ hC hdis hClam h1 h2

end SemiringLimitMain

end Kallenberg.Internal.ParticleSystems
