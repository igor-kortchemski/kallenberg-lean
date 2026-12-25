/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.InfinitelyDivisible.CountableDefinitions
public import Kallenberg.Internal.InfinitelyDivisible.CountableRows
public import Kallenberg.Internal.InfinitelyDivisible.Summable
public import Kallenberg.Internal.InfinitelyDivisible.NullArrays
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Metrizable.Real

/-! # Countable rows: sums in probability, 7.11 to 7.13 -/

@[expose] public section

set_option linter.style.haveILetI false

namespace Kallenberg.Internal.InfinitelyDivisible.Countable

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Topology ENNReal NNReal

variable {d : ℕ}

private theorem isProbabilityMeasure_map_countSum {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}
    (hX : AEMeasurable X P) : IsProbabilityMeasure (P.map X) := by
  constructor
  rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ]
  simp

private theorem tendstoInDistribution_extVec_iff_tendsto_countSum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ n, HasLaw (X n) (μ n) P) (ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    TendstoInDistribution X atTop id (fun _ ↦ P) (ρ : Measure (EuclideanSpace ℝ (Fin d))) ↔
      Tendsto μ atTop (𝓝 ρ) := by
  have heq : (fun n ↦ (⟨P.map (X n), isProbabilityMeasure_map_countSum (hμ n).aemeasurable⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) = μ := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    exact (hμ n).map_eq
  have hρ : (⟨(ρ : Measure (EuclideanSpace ℝ (Fin d))), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) = ρ :=
    ProbabilityMeasure.toMeasure_injective rfl
  constructor
  · intro h
    rw [← heq, ← hρ]
    simpa only [Measure.map_id, ProbabilityMeasure.coe_mk] using h.tendsto
  · intro h
    refine ⟨fun n ↦ (hμ n).aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [← heq] at h
    simpa only [Measure.map_id, ProbabilityMeasure.coe_mk, hρ] using h

/-- [kallenberg2021], Proposition 7.11, countable rows: the row sums of a null array in the
nonnegative orthant are equivalent along subsequences to those of the compound Poisson array
associated with the centered terms, recentered and summed in probability. -/
theorem extSubseqEquiv_compoundPoisson
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ' : (n : ℕ) → ι n → Ω' → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d) {h : ℝ} (hh : 0 < h)
    (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j)
      (P.map fun ω ↦ ξ n j ω - truncMeanOf (ξ n j) P h).compoundPoisson P')
    {R : ℕ → Ω' → Fin d → EReal}
    (hR : ∀ n, IsExtSumInProbability (fun j ω ↦ ξ' n j ω + truncMeanOf (ξ n j) P h) (R n) P') :
    ExtSubseqEquiv (fun n ω ↦ extSum fun j ↦ ξ n j ω) P R P' := by
  classical
  have hX : ∀ n j, AEMeasurable (ξ n j) P := fun n j ↦ (hnull.measurable n j).aemeasurable
  have hS : ∀ n, IsExtSumInProbability (ξ n) (fun ω ↦ extSum fun j ↦ ξ n j ω) P := fun n ↦
    isExtSumInProbability_extSum (hX n) (hpos n)
  obtain ⟨t, ht⟩ := exists_finset_extSubseqEquiv hX hS
  have hX' : ∀ n j, AEMeasurable (fun ω ↦ ξ' n j ω + truncMeanOf (ξ n j) P h) P' :=
    fun n j ↦ (hlaw n j).aemeasurable.add_const _
  obtain ⟨u, hu⟩ := exists_finset_extSubseqEquiv hX' hR
  let s : ∀ n, Finset (ι n) := fun n ↦ t n ∪ u n
  have hst : ∀ n, t n ⊆ s n := fun _ ↦ Finset.subset_union_left
  have hsu : ∀ n, u n ⊆ s n := fun _ ↦ Finset.subset_union_right
  let Y : (n : ℕ) → Fin (s n).card → Ω → EuclideanSpace ℝ (Fin d) :=
    fun n j ω ↦ ξ n (s n |>.equivFin.symm j) ω
  let Y' : (n : ℕ) → Fin (s n).card → Ω' → EuclideanSpace ℝ (Fin d) :=
    fun n j ω ↦ ξ' n (s n |>.equivFin.symm j) ω
  have hYnull : IsNullArray Y P := isNullArray_finset hnull s
  have hY'indep : ∀ n, iIndepFun (Y' n) P' := by
    intro n
    exact iIndepFun.precomp (f := fun j : ι n ↦ ξ' n j) (μ := P')
      (g := fun j : Fin (s n).card ↦ ((s n).equivFin.symm j : ι n))
      (Subtype.coe_injective.comp (s n).equivFin.symm.injective) (hindep n)
  have hYlaw : ∀ n j, HasLaw (Y' n j)
      (P.map fun ω ↦ Y n j ω - truncMean Y P h n j).compoundPoisson P' := fun n j ↦ hlaw n _
  have hYsum : ∀ n, AEMeasurable (fun ω ↦ ∑ j, Y n j ω) P := fun n ↦ by
    apply Finset.aemeasurable_fun_sum
    intro j _
    exact (hnull.measurable n _).aemeasurable
  have hY'sum : ∀ n, AEMeasurable (fun ω ↦ ∑ j, (Y' n j ω + truncMean Y P h n j)) P' := by
    intro n
    apply Finset.aemeasurable_fun_sum
    intro j _
    exact (hlaw n _).aemeasurable.add_const _
  let μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⟨P.map (fun ω ↦ ∑ j, Y n j ω), isProbabilityMeasure_map_countSum (hYsum n)⟩
  let μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⟨P'.map (fun ω ↦ ∑ j, (Y' n j ω + truncMean Y P h n j)),
      isProbabilityMeasure_map_countSum (hY'sum n)⟩
  have hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, Y n j ω) (μ n) P := fun n ↦ hasLaw_map (hYsum n)
  have hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, (Y' n j ω + truncMean Y P h n j)) (μ' n) P' :=
    fun n ↦ hasLaw_map (hY'sum n)
  have hfin := Kallenberg.Internal.InfinitelyDivisible.IsNullArray.subseqEquiv_compoundPoisson
    hYnull hh hY'indep hYlaw hμ hμ'
  intro k hk ρ
  rw [ht s (fun n ↦ hst n) k hk ρ]
  rw [hu s (fun n ↦ hsu n) k hk ρ]
  have hleft := tendstoInDistribution_extVec_iff (l := atTop)
    (P := fun _ : ℕ ↦ P) (P' := (ρ : Measure (EuclideanSpace ℝ (Fin d))))
    (X := fun n ω ↦ ∑ j, Y (k n) j ω) (Z := fun ω ↦ ω)
  have hright := tendstoInDistribution_extVec_iff (l := atTop)
    (P := fun _ : ℕ ↦ P') (P' := (ρ : Measure (EuclideanSpace ℝ (Fin d))))
    (X := fun n ω ↦ ∑ j, (Y' (k n) j ω + truncMean Y P h (k n) j)) (Z := fun ω ↦ ω)
  have heqL : (fun n ω ↦ extVec (∑ j ∈ s (k n), ξ (k n) j ω)) =
      (fun n ω ↦ extVec (∑ j, Y (k n) j ω)) := by
    funext n ω
    simp only [Y]
    exact congrArg extVec (sum_equivFin_symm (s (k n)) (fun j ↦ ξ (k n) j ω)).symm
  have heqR : (fun n ω ↦ extVec (∑ j ∈ s (k n),
      (ξ' (k n) j ω + truncMeanOf (ξ (k n) j) P h))) =
      (fun n ω ↦ extVec (∑ j, (Y' (k n) j ω + truncMean Y P h (k n) j))) := by
    funext n ω
    simp only [Y', Y, truncMean, truncMeanOf]
    exact congrArg extVec (sum_equivFin_symm (s (k n))
      (fun j ↦ ξ' (k n) j ω + truncMeanOf (ξ (k n) j) P h)).symm
  rw [heqL, heqR, hleft, hright]
  have hl := tendstoInDistribution_extVec_iff_tendsto_countSum
    (X := fun n ω ↦ ∑ j, Y (k n) j ω) (μ := μ ∘ k) (fun n ↦ hμ (k n)) ρ
  have hr := tendstoInDistribution_extVec_iff_tendsto_countSum
    (X := fun n ω ↦ ∑ j, (Y' (k n) j ω + truncMean Y P h (k n) j))
    (μ := μ' ∘ k) (fun n ↦ hμ' (k n)) ρ
  change TendstoInDistribution (fun n ω ↦ ∑ j, Y (k n) j ω) atTop id
      (fun _ ↦ P) (ρ : Measure (EuclideanSpace ℝ (Fin d))) ↔
    TendstoInDistribution (fun n ω ↦ ∑ j, (Y' (k n) j ω + truncMean Y P h (k n) j)) atTop id
      (fun _ ↦ P') (ρ : Measure (EuclideanSpace ℝ (Fin d)))
  rw [hl, hr]
  exact hfin k hk ρ

private theorem exists_finset_sum_approx_countSum {ι : Type*} (a : ι → ℝ≥0∞) (n : ℕ) :
    ∃ s : Finset ι, (∑' j, a j) ≤ ∑ j ∈ s, a j + 1 ∨ (n : ℝ≥0∞) ≤ ∑ j ∈ s, a j := by
  classical
  by_cases htop : ∑' j, a j = ∞
  · rw [ENNReal.tsum_eq_iSup_sum] at htop
    have hn : (n : ℝ≥0∞) < ⨆ s : Finset ι, ∑ j ∈ s, a j := by
      rw [htop]
      exact ENNReal.natCast_lt_top n
    obtain ⟨s, hs⟩ := lt_iSup_iff.mp hn
    exact ⟨s, Or.inr hs.le⟩
  · by_cases hzero : ∑' j, a j = 0
    · exact ⟨∅, Or.inl (by simp [hzero])⟩
    · have hsub : (∑' j, a j) - 1 < ∑' j, a j :=
        ENNReal.sub_lt_self htop hzero one_ne_zero
      rw [ENNReal.tsum_eq_iSup_sum] at hsub
      obtain ⟨s, hs⟩ := lt_iSup_iff.mp hsub
      refine ⟨s, Or.inl ?_⟩
      rw [ENNReal.tsum_eq_iSup_sum, ← tsub_le_iff_right]
      exact hs.le

/-- [kallenberg2021], Lemma 7.12, countable rows: if either sequence of Proposition 7.11 converges
in distribution to a law on `ℝ^d`, the sums `∑_j |1 - φ_{nj}(u)|` in `[0, ∞]`, `φ_{nj}` the
characteristic function of the centered term, stay bounded as `n → ∞`, for every `u`. -/
theorem exists_eventually_tsum_enorm_one_sub_charFun_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ' : (n : ℕ) → ι n → Ω' → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d) {h : ℝ} (hh : 0 < h)
    (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j)
      (P.map fun ω ↦ ξ n j ω - truncMeanOf (ξ n j) P h).compoundPoisson P')
    {R : ℕ → Ω' → Fin d → EReal}
    (hR : ∀ n, IsExtSumInProbability (fun j ω ↦ ξ' n j ω + truncMeanOf (ξ n j) P h) (R n) P')
    (hconv : ∃ ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      TendstoInDistribution (fun n ω ↦ extSum fun j ↦ ξ n j ω) atTop extVec (fun _ ↦ P)
          (ρ : Measure (EuclideanSpace ℝ (Fin d))) ∨
        TendstoInDistribution R atTop extVec (fun _ ↦ P')
          (ρ : Measure (EuclideanSpace ℝ (Fin d))))
    (u : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ≥0, ∀ᶠ n in atTop,
      ∑' j, ‖1 - charFun (P.map fun ω ↦ ξ n j ω - truncMeanOf (ξ n j) P h) u‖ₑ ≤ C := by
  classical
  have hX : ∀ n j, AEMeasurable (ξ n j) P := fun n j ↦ (hnull.measurable n j).aemeasurable
  have hS : ∀ n, IsExtSumInProbability (ξ n) (fun ω ↦ extSum fun j ↦ ξ n j ω) P := fun n ↦
    isExtSumInProbability_extSum (hX n) (hpos n)
  obtain ⟨t, ht⟩ := exists_finset_extSubseqEquiv hX hS
  have hX' : ∀ n j, AEMeasurable (fun ω ↦ ξ' n j ω + truncMeanOf (ξ n j) P h) P' :=
    fun n j ↦ (hlaw n j).aemeasurable.add_const _
  obtain ⟨v, hv⟩ := exists_finset_extSubseqEquiv hX' hR
  let a : (n : ℕ) → ι n → ℝ≥0∞ := fun n j ↦
    ‖1 - charFun (P.map fun ω ↦ ξ n j ω - truncMeanOf (ξ n j) P h) u‖ₑ
  choose w hw using fun n ↦ exists_finset_sum_approx_countSum (a n) n
  let s : ∀ n, Finset (ι n) := fun n ↦ (t n ∪ v n) ∪ w n
  have hst : ∀ n, t n ⊆ s n := fun _ ↦ Finset.subset_union_left.trans Finset.subset_union_left
  have hsv : ∀ n, v n ⊆ s n := fun _ ↦ Finset.subset_union_right.trans Finset.subset_union_left
  have hsw : ∀ n, w n ⊆ s n := fun _ ↦ Finset.subset_union_right
  let Y : (n : ℕ) → Fin (s n).card → Ω → EuclideanSpace ℝ (Fin d) :=
    fun n j ω ↦ ξ n (s n |>.equivFin.symm j) ω
  let Y' : (n : ℕ) → Fin (s n).card → Ω' → EuclideanSpace ℝ (Fin d) :=
    fun n j ω ↦ ξ' n (s n |>.equivFin.symm j) ω
  have hYnull : IsNullArray Y P := isNullArray_finset hnull s
  have hY'indep : ∀ n, iIndepFun (Y' n) P' := by
    intro n
    exact iIndepFun.precomp (f := fun j : ι n ↦ ξ' n j) (μ := P')
      (g := fun j : Fin (s n).card ↦ ((s n).equivFin.symm j : ι n))
      (Subtype.coe_injective.comp (s n).equivFin.symm.injective) (hindep n)
  have hYlaw : ∀ n j, HasLaw (Y' n j)
      (P.map fun ω ↦ Y n j ω - truncMean Y P h n j).compoundPoisson P' := fun n j ↦ hlaw n _
  have hYsum : ∀ n, AEMeasurable (fun ω ↦ ∑ j, Y n j ω) P := fun n ↦ by
    apply Finset.aemeasurable_fun_sum
    intro j _
    exact (hnull.measurable n _).aemeasurable
  have hY'sum : ∀ n, AEMeasurable (fun ω ↦ ∑ j, (Y' n j ω + truncMean Y P h n j)) P' := by
    intro n
    apply Finset.aemeasurable_fun_sum
    intro j _
    exact (hlaw n _).aemeasurable.add_const _
  let μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⟨P.map (fun ω ↦ ∑ j, Y n j ω), isProbabilityMeasure_map_countSum (hYsum n)⟩
  let μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⟨P'.map (fun ω ↦ ∑ j, (Y' n j ω + truncMean Y P h n j)),
      isProbabilityMeasure_map_countSum (hY'sum n)⟩
  have hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, Y n j ω) (μ n) P := fun n ↦ hasLaw_map (hYsum n)
  have hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, (Y' n j ω + truncMean Y P h n j)) (μ' n) P' :=
    fun n ↦ hasLaw_map (hY'sum n)
  have hconvfin : (∃ ρ, Tendsto μ atTop (𝓝 ρ)) ∨ ∃ ρ, Tendsto μ' atTop (𝓝 ρ) := by
    obtain ⟨ρ, hρ | hρ⟩ := hconv
    · left
      refine ⟨ρ, ?_⟩
      have he := (ht s hst id strictMono_id ρ).mp (by simpa [Function.comp_def] using hρ)
      have heq : (fun n ω ↦ extVec (∑ j ∈ s n, ξ n j ω)) =
          (fun n ω ↦ extVec (∑ j, Y n j ω)) := by
        funext n ω
        exact congrArg extVec (sum_equivFin_symm (s n) (fun j ↦ ξ n j ω)).symm
      simp only [id_eq] at he
      rw [heq] at he
      have he' := (tendstoInDistribution_extVec_iff (l := atTop)
        (P := fun _ : ℕ ↦ P) (P' := (ρ : Measure (EuclideanSpace ℝ (Fin d))))
        (X := fun n ω ↦ ∑ j, Y n j ω) (Z := fun ω ↦ ω)).mp (by simpa using he)
      exact (tendstoInDistribution_extVec_iff_tendsto_countSum hμ ρ).mp he'
    · right
      refine ⟨ρ, ?_⟩
      have he := (hv s hsv id strictMono_id ρ).mp (by simpa [Function.comp_def] using hρ)
      have heq : (fun n ω ↦ extVec (∑ j ∈ s n,
          (ξ' n j ω + truncMeanOf (ξ n j) P h))) =
          (fun n ω ↦ extVec (∑ j, (Y' n j ω + truncMean Y P h n j))) := by
        funext n ω
        simp only [Y, Y', truncMean, truncMeanOf]
        exact congrArg extVec (sum_equivFin_symm (s n)
          (fun j ↦ ξ' n j ω + truncMeanOf (ξ n j) P h)).symm
      simp only [id_eq] at he
      rw [heq] at he
      have he' := (tendstoInDistribution_extVec_iff (l := atTop)
        (P := fun _ : ℕ ↦ P') (P' := (ρ : Measure (EuclideanSpace ℝ (Fin d))))
        (X := fun n ω ↦ ∑ j, (Y' n j ω + truncMean Y P h n j)) (Z := fun ω ↦ ω)).mp (by
          simpa using he)
      exact (tendstoInDistribution_extVec_iff_tendsto_countSum hμ' ρ).mp he'
  obtain ⟨C, hC⟩ := Kallenberg.Internal.InfinitelyDivisible.IsNullArray.exists_eventually_sum_norm_one_sub_charFun_le
    hYnull hh hY'indep hYlaw hμ hμ' hconvfin u
  let C₀ : ℝ := max C 0
  have hC₀ : ∀ᶠ n in atTop, ∑ j, ‖1 - charFun
      (P.map fun ω ↦ Y n j ω - truncMean Y P h n j) u‖ ≤ C₀ := by
    filter_upwards [hC] with n hn
    exact hn.trans (le_max_left C 0)
  obtain ⟨N, hN⟩ := exists_nat_gt C₀
  let D : ℝ≥0 := Real.toNNReal (C₀ + 1)
  refine ⟨D, ?_⟩
  filter_upwards [hC₀, eventually_ge_atTop N] with n hn hnN
  have hreal_nonneg : ∀ j : Fin (s n).card, 0 ≤ ‖1 - charFun
      (P.map fun ω ↦ Y n j ω - truncMean Y P h n j) u‖ := fun _ ↦ norm_nonneg _
  have hfin : (∑ j : Fin (s n).card, ‖1 - charFun
      (P.map fun ω ↦ Y n j ω - truncMean Y P h n j) u‖ₑ) ≤ ENNReal.ofReal C₀ := by
    calc
      (∑ j : Fin (s n).card, ‖1 - charFun
          (P.map fun ω ↦ Y n j ω - truncMean Y P h n j) u‖ₑ) =
          ENNReal.ofReal (∑ j : Fin (s n).card, ‖1 - charFun
            (P.map fun ω ↦ Y n j ω - truncMean Y P h n j) u‖) := by
        simpa only [ofReal_norm] using (ENNReal.ofReal_sum_of_nonneg
          (s := Finset.univ) (fun j _ ↦ hreal_nonneg j)).symm
      _ ≤ ENNReal.ofReal C₀ := ENNReal.ofReal_le_ofReal hn
  have hsum : ∑ j ∈ s n, a n j ≤ ENNReal.ofReal C₀ := by
    rw [← sum_equivFin_symm (s n) (a n)]
    simpa only [a, Y, truncMean, truncMeanOf] using hfin
  have hsum' : ∑ j ∈ w n, a n j ≤ ENNReal.ofReal C₀ :=
    (Finset.sum_le_sum_of_subset (hsw n)).trans hsum
  rcases hw n with happrox | happrox
  · calc
      (∑' j, ‖1 - charFun (P.map fun ω ↦ ξ n j ω - truncMeanOf (ξ n j) P h) u‖ₑ) =
          ∑' j, a n j := rfl
      _ ≤ ∑ j ∈ w n, a n j + 1 := happrox
      _ ≤ ENNReal.ofReal C₀ + 1 := add_le_add hsum' le_rfl
      _ = (D : ℝ≥0∞) := by
        rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (add_nonneg (le_max_right C 0) zero_le_one),
          ENNReal.ofReal_add (le_max_right C 0) zero_le_one, ENNReal.ofReal_one]
  · have hle : (n : ℝ) ≤ C₀ := by
      apply (ENNReal.ofReal_le_ofReal_iff (le_max_right C 0)).mp
      simpa only [ENNReal.ofReal_natCast] using happrox.trans hsum'
    have hlt : C₀ < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hnN)
    exact (not_le_of_gt hlt hle).elim

/-- [kallenberg2021], Corollary 7.13, countable rows: a limit in distribution, with values in `ℝ^d`,
of the row sums of a null array in the nonnegative orthant is infinitely divisible. -/
theorem isInfinitelyDivisible_of_tendstoInDistribution_extSum
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d)
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (h : TendstoInDistribution (fun n ω ↦ extSum fun j ↦ ξ n j ω) atTop (fun ω ↦ extVec (Z ω))
      (fun _ ↦ P) P') :
    (P'.map Z).IsInfinitelyDivisible := by
  classical
  have hZ : AEMeasurable Z P' := by
    simpa only [Function.comp_def, extVecLeftInv_extVec] using
      measurable_extVecLeftInv.comp_aemeasurable h.aemeasurable_limit
  let ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨P'.map Z, isProbabilityMeasure_map_countSum hZ⟩
  have hρ : TendstoInDistribution (fun n ω ↦ extSum fun j ↦ ξ n j ω) atTop extVec
      (fun _ ↦ P) (ρ : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨h.forall_aemeasurable, measurable_extVec.aemeasurable, ?_⟩
    convert h.tendsto using 1
    congr 1
    apply ProbabilityMeasure.toMeasure_injective
    exact AEMeasurable.map_map_of_aemeasurable measurable_extVec.aemeasurable hZ
  have hX : ∀ n j, AEMeasurable (ξ n j) P := fun n j ↦ (hnull.measurable n j).aemeasurable
  have hS : ∀ n, IsExtSumInProbability (ξ n) (fun ω ↦ extSum fun j ↦ ξ n j ω) P := fun n ↦
    isExtSumInProbability_extSum (hX n) (hpos n)
  obtain ⟨s, hs⟩ := exists_finset_extSubseqEquiv hX hS
  let Y : (n : ℕ) → Fin (s n).card → Ω → EuclideanSpace ℝ (Fin d) :=
    fun n j ω ↦ ξ n (s n |>.equivFin.symm j) ω
  have hYnull : IsNullArray Y P := isNullArray_finset hnull s
  have he := (hs s (fun _ ↦ subset_rfl) id strictMono_id ρ).mp hρ
  simp only [id_eq] at he
  have heq : (fun n ω ↦ extVec (∑ j ∈ s n, ξ n j ω)) =
      (fun n ω ↦ extVec (∑ j, Y n j ω)) := by
    funext n ω
    exact congrArg extVec (sum_equivFin_symm (s n) (fun j ↦ ξ n j ω)).symm
  rw [heq] at he
  have hfin : TendstoInDistribution (fun n ω ↦ ∑ j, Y n j ω) atTop Z (fun _ ↦ P) P' := by
    have hf := (tendstoInDistribution_extVec_iff (l := atTop)
      (P := fun _ : ℕ ↦ P) (P' := (ρ : Measure (EuclideanSpace ℝ (Fin d))))
      (X := fun n ω ↦ ∑ j, Y n j ω) (Z := fun ω ↦ ω)).mp (by simpa using he)
    refine ⟨hf.forall_aemeasurable, hZ, ?_⟩
    convert hf.tendsto using 1
    congr 1
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ρ, ProbabilityMeasure.coe_mk]
    rw [show (fun ω : EuclideanSpace ℝ (Fin d) ↦ ω) = id from rfl, Measure.map_id]
  exact Kallenberg.Internal.InfinitelyDivisible.IsNullArray.isInfinitelyDivisible_of_tendstoInDistribution_of
    hYnull hfin
    (fun hT hμ ↦ Kallenberg.Internal.InfinitelyDivisible.exists_levyTriple_of_tendsto hT hμ)
    (fun hn hh hi hl hμ hμ' ↦
      Kallenberg.Internal.InfinitelyDivisible.IsNullArray.subseqEquiv_compoundPoisson hn hh hi hl hμ hμ')

private theorem convPower_map_sub_countSum {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] [MeasurableConstSMul ℕ E]
    (μ : Measure E) [SFinite μ] (b : E) (n : ℕ) :
    (μ.map fun x ↦ x - b).convPower n = (μ.convPower n).map (fun x ↦ x - n • b) := by
  induction n with
  | zero => simp [Measure.convPower]
  | succ n ih =>
      rw [Measure.convPower, Measure.convPower, ih]
      simp only [Measure.conv]
      rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
      rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext p
      change (p.1 - n • b) + (p.2 - b) = p.1 + p.2 - (n + 1) • b
      rw [succ_nsmul]
      abel

private theorem nonnegOrthant_add_mem_countSum {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ nonnegOrthant d) (hy : y ∈ nonnegOrthant d) : x + y ∈ nonnegOrthant d := by
  intro i
  exact add_nonneg (hx i) (hy i)

private theorem zero_mem_nonnegOrthant_countSum : (0 : EuclideanSpace ℝ (Fin d)) ∈ nonnegOrthant d := by
  intro i
  simp

private theorem measurableSet_nonnegOrthant_countSum : MeasurableSet (nonnegOrthant d) :=
  Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant.measurableSet

private theorem convPower_ae_nonneg_countSum {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ nonnegOrthant d) (n : ℕ) :
    ∀ᵐ x ∂(μ.convPower n), x ∈ nonnegOrthant d := by
  induction n with
  | zero =>
      rw [Measure.convPower]
      simp [zero_mem_nonnegOrthant_countSum]
  | succ n ih =>
      letI := Kallenberg.Internal.InfinitelyDivisible.isFiniteMeasure_convPower μ n
      rw [Measure.convPower, Measure.conv]
      rw [ae_map_iff (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2)
        (μ := (μ.convPower n).prod μ) (by fun_prop)
        (by simpa using measurableSet_nonnegOrthant_countSum)]
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_nonnegOrthant_countSum.preimage
        (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.1 + p.2))]
      filter_upwards [ih] with x hx
      filter_upwards [hμ] with y hy
      exact nonnegOrthant_add_mem_countSum hx hy

private theorem lintegral_neg_add_convPower_le_countSum
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {b : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hμ : ∀ᵐ x ∂μ, x ∈ nonnegOrthant d) (hb : 0 ≤ b i) (n : ℕ) :
    ∫⁻ y, ENNReal.ofReal (-(y i + b i)) ∂((μ.map fun x ↦ x - b).convPower n) ≤
      ENNReal.ofReal ((n : ℝ) * b i) := by
  letI : IsProbabilityMeasure (μ.convPower n) := by
    constructor
    rw [Kallenberg.Internal.InfinitelyDivisible.convPower_univ]
    simp
  rw [convPower_map_sub_countSum]
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  calc
    (∫⁻ x, ENNReal.ofReal (-((x - n • b) i + b i)) ∂(μ.convPower n)) ≤
        ∫⁻ _x, ENNReal.ofReal ((n : ℝ) * b i) ∂(μ.convPower n) := by
      apply lintegral_mono_ae
      filter_upwards [convPower_ae_nonneg_countSum hμ n] with x hx
      apply ENNReal.ofReal_le_ofReal
      have hxi := hx i
      cases n with
      | zero => simp only [Nat.cast_zero, zero_mul, zero_nsmul, sub_zero]; linarith
      | succ n =>
          simp only [succ_nsmul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply,
            Pi.sub_apply, WithLp.ofLp_smul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          change -(x i - ((n : ℝ) * b i + b i) + b i) ≤ ((n : ℝ) + 1) * b i
          nlinarith
    _ = ENNReal.ofReal ((n : ℝ) * b i) := by simp

private theorem lintegral_neg_add_compoundPoisson_le_countSum
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {b : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hμ : ∀ᵐ x ∂μ, x ∈ nonnegOrthant d) (hb : 0 ≤ b i) :
    ∫⁻ y, ENNReal.ofReal (-(y i + b i)) ∂((μ.map fun x ↦ x - b).compoundPoisson) ≤
      ENNReal.ofReal (b i) := by
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := μ.map fun x ↦ x - b
  letI : IsProbabilityMeasure ν := by
    constructor
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  have hser : HasSum (fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ * ((n : ℝ) * b i))
      (Real.exp 1 * b i) := by
    convert (Kallenberg.Internal.InfinitelyDivisible.hasSum_factorial_mul_pow_pred 1).mul_right (b i) using 1
    ext n
    ring
  have hνreal : ν.real Set.univ = 1 := by simp [measureReal_def]
  change ∫⁻ y, ENNReal.ofReal (-(y i + b i)) ∂ν.compoundPoisson ≤ _
  rw [Measure.compoundPoisson, lintegral_smul_measure, lintegral_sum_measure, hνreal]
  calc
    ENNReal.ofReal (Real.exp (-1)) *
        ∑' n : ℕ, ∫⁻ y, ENNReal.ofReal (-(y i + b i)) ∂
          (((Nat.factorial n : ℝ≥0∞)⁻¹) • ν.convPower n) =
        ENNReal.ofReal (Real.exp (-1)) * ∑' n : ℕ, (Nat.factorial n : ℝ≥0∞)⁻¹ *
          ∫⁻ y, ENNReal.ofReal (-(y i + b i)) ∂(ν.convPower n) := by
      congr 1
      apply tsum_congr
      intro n
      rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-1)) * ∑' n : ℕ, (Nat.factorial n : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal ((n : ℝ) * b i) := by
      exact mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum fun n ↦
        mul_le_mul_of_nonneg_left
          (by simpa [ν] using lintegral_neg_add_convPower_le_countSum hμ hb n) bot_le) bot_le
    _ = ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal
          (∑' n : ℕ, (Nat.factorial n : ℝ)⁻¹ * ((n : ℝ) * b i)) := by
      congr 1
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hser.summable]
      apply tsum_congr
      intro n
      rw [show (Nat.factorial n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((Nat.factorial n : ℝ)⁻¹) by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity)]]
      rw [← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal (Real.exp 1 * b i) := by rw [hser.tsum_eq]
    _ = ENNReal.ofReal (b i) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      calc
        Real.exp (-1) * (Real.exp 1 * b i) = (Real.exp (-1) * Real.exp 1) * b i := by ring
        _ = b i := by rw [← Real.exp_add]; simp

private theorem toNNReal_sub_toNNReal_neg_countSum (y : ℝ) :
    (Real.toNNReal y : ℝ) - (Real.toNNReal (-y) : ℝ) = y := by
  rcases le_total 0 y with hy | hy
  · rw [Real.coe_toNNReal y hy, Real.toNNReal_of_nonpos (neg_nonpos.mpr hy)]
    simp
  · rw [Real.toNNReal_of_nonpos hy, Real.coe_toNNReal (-y) (neg_nonneg.mpr hy)]
    simp

private theorem ae_tendsto_sum_pos_neg_countSum {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ι → Ω → ℝ}
    (hN : ∀ᵐ ω ∂P, Summable fun j ↦ Real.toNNReal (-Y j ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun s : Finset ι ↦ ((∑ j ∈ s, Y j ω : ℝ) : EReal)) atTop
      (𝓝 (((∑' j, ENNReal.ofReal (Y j ω) : ℝ≥0∞) : EReal) +
        ((-∑' j, (Real.toNNReal (-Y j ω) : ℝ) : ℝ) : EReal))) := by
  filter_upwards [hN] with ω hω
  have hωr : Summable fun j ↦ (Real.toNNReal (-Y j ω) : ℝ) := NNReal.summable_coe.mpr hω
  have hP : Tendsto (fun s : Finset ι ↦
      (((∑ j ∈ s, ENNReal.ofReal (Y j ω) : ℝ≥0∞) : EReal))) atTop
      (𝓝 (((∑' j, ENNReal.ofReal (Y j ω) : ℝ≥0∞) : EReal))) := by
    exact (continuous_coe_ennreal_ereal.tendsto _).comp ENNReal.summable.hasSum
  have hN0 : Tendsto (fun s : Finset ι ↦ ((-∑ j ∈ s, (Real.toNNReal (-Y j ω) : ℝ) : ℝ) : EReal))
      atTop (𝓝 (((-∑' j, (Real.toNNReal (-Y j ω) : ℝ) : ℝ) : EReal))) := by
    have hh := (continuous_neg.comp continuous_coe_real_ereal).tendsto
      (∑' j, (Real.toNNReal (-Y j ω) : ℝ))
    have hsum := hωr.hasSum
    simpa only [SummationFilter.unconditional_filter, Function.comp_def, EReal.coe_neg] using
      hh.comp hsum
  have hadd := (EReal.continuousAt_add (p :=
      (((∑' j, ENNReal.ofReal (Y j ω) : ℝ≥0∞) : EReal),
        (((-∑' j, (Real.toNNReal (-Y j ω) : ℝ) : ℝ) : EReal))))
      (Or.inr (by simp)) (Or.inl (by simp))).tendsto.comp (hP.prodMk_nhds hN0)
  convert hadd using 1
  ext s
  simp only [Function.comp_def]
  have hsum : (∑ j ∈ s, Y j ω) = ∑ j ∈ s,
      ((Real.toNNReal (Y j ω) : ℝ) - (Real.toNNReal (-Y j ω) : ℝ)) :=
    Finset.sum_congr rfl fun j _ ↦ (toNNReal_sub_toNNReal_neg_countSum (Y j ω)).symm
  rw [hsum, Finset.sum_sub_distrib]
  simp only [EReal.coe_sub, EReal.coe_neg]
  congr 1
  calc
    ((∑ x ∈ s, (Real.toNNReal (Y x ω) : ℝ) : ℝ) : EReal) =
        ((ENNReal.ofReal (∑ x ∈ s, (Real.toNNReal (Y x ω) : ℝ)) : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    _ = ((∑ j ∈ s, ENNReal.ofReal (Y j ω) : ℝ≥0∞) : EReal) := by
      congr 1
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity)]
      apply Finset.sum_congr rfl
      intro j hj
      rcases le_total 0 (Y j ω) with hy | hy
      · rw [Real.coe_toNNReal _ hy]
      · rw [Real.toNNReal_of_nonpos hy]
        simp [ENNReal.ofReal_eq_zero.mpr hy]

private theorem aemeasurable_pos_neg_tsum_countSum {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ι → Ω → ℝ} (hY : ∀ j, AEMeasurable (Y j) P) :
    AEMeasurable (fun ω ↦ (((∑' j, ENNReal.ofReal (Y j ω) : ℝ≥0∞) : EReal) +
      ((-∑' j, (Real.toNNReal (-Y j ω) : ℝ) : ℝ) : EReal))) P := by
  apply AEMeasurable.add
  · exact (AEMeasurable.tsum fun j ↦ (hY j).ennreal_ofReal).coe_ereal_ennreal
  · exact (AEMeasurable.tsum fun j ↦
      (measurable_real_toNNReal.comp_aemeasurable (hY j).neg).coe_nnreal_real).neg.coe_real_ereal

private theorem tendstoInMeasure_finset_of_tendsto_ae_countSum {κ Ω E : Type*} [Countable κ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [PseudoEMetricSpace E]
    {u : Finset κ → Ω → E} {v : Ω → E}
    (hu : ∀ s, AEStronglyMeasurable (u s) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun s : Finset κ ↦ u s ω) atTop (𝓝 (v ω))) :
    TendstoInMeasure P u atTop v := by
  intro ε hε
  apply tendsto_of_seq_tendsto
  intro s hs
  apply (tendstoInMeasure_of_tendsto_ae (fun n ↦ hu (s n)) ?_) ε hε
  filter_upwards [h] with ω hω
  exact hω.comp hs

private theorem tendstoInMeasure_pi_countSum {κ Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter κ}
    {u : κ → Ω → Fin d → EReal} {v : Ω → Fin d → EReal}
    (h : ∀ i, TendstoInMeasure P (fun n ω ↦ u n ω i) l (fun ω ↦ v ω i)) :
    TendstoInMeasure P u l v := by
  intro ε hε
  have hs : Tendsto (fun n ↦ ∑ i : Fin d,
      P {ω | ε ≤ edist (u n ω i) (v ω i)}) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ ↦ h i ε hε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : κ => (0 : ℝ≥0∞))
    tendsto_const_nhds hs (Eventually.of_forall fun _ ↦ bot_le) ?_
  apply Eventually.of_forall
  intro n
  calc
    P {ω | ε ≤ edist (u n ω) (v ω)} ≤
        P (⋃ i, {ω | ε ≤ edist (u n ω i) (v ω i)}) := by
      apply measure_mono
      intro ω hω
      simp only [Set.mem_iUnion]
      by_contra hn
      push Not at hn
      have hn' : ∀ b ∈ Finset.univ, edist (u n ω b) (v ω b) < ε := by
        intro b hb
        exact not_le.mp (hn b)
      have hlt : edist (u n ω) (v ω) < ε := by
        rw [edist_pi_def]
        exact Finset.sup_lt_iff hε |>.mpr hn'
      exact (not_le_of_gt hlt) hω
    _ ≤ ∑ i : Fin d, P {ω | ε ≤ edist (u n ω i) (v ω i)} := by
      simpa using measure_biUnion_finset_le Finset.univ
        (fun i ↦ {ω | ε ≤ edist (u n ω i) (v ω i)})

private theorem tendstoInMeasure_pi_metric_countSum {κ Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [PseudoMetricSpace E] {l : Filter κ}
    {u : κ → Ω → Fin d → E} {v : Ω → Fin d → E}
    (h : ∀ i, TendstoInMeasure P (fun n ω ↦ u n ω i) l (fun ω ↦ v ω i)) :
    TendstoInMeasure P u l v := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hs : Tendsto (fun n ↦ ∑ i : Fin d,
      P.real {ω | ε ≤ dist (u n ω i) (v ω i)}) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun i _ ↦ (tendstoInMeasure_iff_measureReal_dist.mp (h i)) ε hε)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hs
  apply Eventually.of_forall
  intro n
  calc
    P.real {ω | ε ≤ dist (u n ω) (v ω)} ≤
        P.real (⋃ i, {ω | ε ≤ dist (u n ω i) (v ω i)}) := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro ω hω
      simp only [Set.mem_iUnion]
      by_contra hn
      push Not at hn
      have hn' : ∀ b, dist (u n ω b) (v ω b) < ε := by
        intro b
        exact not_le.mp (hn b)
      have hlt := (dist_pi_lt_iff hε).mpr hn'
      exact (not_le_of_gt hlt) hω
    _ ≤ ∑ i : Fin d, P.real {ω | ε ≤ dist (u n ω i) (v ω i)} :=
      measureReal_iUnion_fintype_le _

private theorem tendstoInMeasure_continuous_compact_countSum {κ Ω K : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [PseudoEMetricSpace K] [CompactSpace K]
    {l : Filter κ} {u : κ → Ω → K} {v : Ω → K} {f : K → ℝ} (hf : Continuous f)
    (h : TendstoInMeasure P u l v) :
    TendstoInMeasure P (fun n ω ↦ f (u n ω)) l (fun ω ↦ f (v ω)) := by
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := EMetric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : κ => (0 : ℝ≥0∞))
    tendsto_const_nhds (h δ hδ) (Eventually.of_forall fun _ ↦ bot_le) ?_
  apply Eventually.of_forall
  intro n
  apply measure_mono
  intro ω hω
  have hnot : ¬ edist (u n ω) (v ω) < δ := by
    intro hlt
    exact (not_le_of_gt (hδf hlt)) hω
  exact le_of_not_gt hnot

private theorem integral_exp_conv_coord_countSum
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (t : ℝ) (i : Fin d) :
    ∫ x, Real.exp (-t * x i) ∂(μ₁.conv μ₂) =
      (∫ x, Real.exp (-t * x i) ∂μ₁) * ∫ x, Real.exp (-t * x i) ∂μ₂ := by
  rw [Measure.conv, integral_map
    (by fun_prop : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 + p.2) (μ₁.prod μ₂))
    (by fun_prop : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t * x i))
      (Measure.map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2)
        (μ₁.prod μ₂)))]
  have hfactor : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Real.exp (-t * (p.1 + p.2) i) = Real.exp (-t * p.1 i) * Real.exp (-t * p.2 i) := by
    intro p
    simp only [WithLp.ofLp_add, Pi.add_apply]
    rw [show -t * (p.1 i + p.2 i) = -t * p.1 i + -t * p.2 i by ring, Real.exp_add]
  simp_rw [hfactor]
  exact integral_prod_mul (μ := μ₁) (ν := μ₂)
    (f := fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t * x i))
    (g := fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t * y i))

private theorem integral_exp_convPower_coord_countSum
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν] (t : ℝ) (i : Fin d) (n : ℕ) :
    ∫ x, Real.exp (-t * x i) ∂(ν.convPower n) = (∫ x, Real.exp (-t * x i) ∂ν) ^ n := by
  induction n with
  | zero => rw [Measure.convPower, integral_dirac, pow_zero]; simp
  | succ n ih =>
      letI := Kallenberg.Internal.InfinitelyDivisible.isFiniteMeasure_convPower ν n
      rw [Measure.convPower, integral_exp_conv_coord_countSum, ih, pow_succ]

private theorem ae_neg_nsmul_le_convPower_countSum
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {b : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hμ : ∀ᵐ x ∂μ, x ∈ nonnegOrthant d) (n : ℕ) :
    ∀ᵐ y ∂((μ.map fun x ↦ x - b).convPower n), -(n : ℝ) * b i ≤ y i := by
  rw [convPower_map_sub_countSum]
  rw [ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop) : MeasurableSet
    {y : EuclideanSpace ℝ (Fin d) | -(n : ℝ) * b i ≤ y i})]
  filter_upwards [convPower_ae_nonneg_countSum hμ n] with x hx
  have hxi := hx i
  simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  linarith

private theorem integrable_exp_neg_compoundPoisson_countSum
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {b : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hμ : ∀ᵐ x ∂μ, x ∈ nonnegOrthant d) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y ↦ Real.exp (-t * y i)) ((μ.map fun x ↦ x - b).compoundPoisson) := by
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := μ.map fun x ↦ x - b
  let A : ℝ := ∫ y, Real.exp (-t * y i) ∂ν
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-t * y i)
  letI : IsProbabilityMeasure ν := by
    constructor
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  have hint (n : ℕ) : Integrable f (ν.convPower n) := by
    letI := Kallenberg.Internal.InfinitelyDivisible.isFiniteMeasure_convPower ν n
    apply Integrable.of_bound (by fun_prop) (Real.exp (t * ((n : ℝ) * b i)))
    filter_upwards [ae_neg_nsmul_le_convPower_countSum hμ n] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      -t * y i ≤ -t * (-(n : ℝ) * b i) := by
        simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hy ht)
      _ = t * ((n : ℝ) * b i) := by ring
  have hnorm (n : ℕ) : ∫ y, ‖f y‖ ∂(ν.convPower n) = A ^ n := by
    simp only [f, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), A]
    exact integral_exp_convPower_coord_countSum t i n
  have hscaled (n : ℕ) : Integrable f (((Nat.factorial n : ℝ≥0∞)⁻¹) • ν.convPower n) :=
    (integrable_smul_measure (by simp) (by simp [Nat.factorial_ne_zero])).mpr (hint n)
  have hsum : Summable fun n : ℕ ↦ ∫ y, ‖f y‖ ∂(((Nat.factorial n : ℝ≥0∞)⁻¹) • ν.convPower n) := by
    have hs := Real.summable_pow_div_factorial A
    simpa only [integral_smul_measure, smul_eq_mul, hnorm, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_inv_mul, mul_comm] using hs
  have hsumInt : Integrable f (Measure.sum fun n : ℕ ↦
      ((Nat.factorial n : ℝ≥0∞)⁻¹) • ν.convPower n) := integrable_sum_measure hscaled hsum
  change Integrable f ν.compoundPoisson
  rw [Measure.compoundPoisson]
  exact (integrable_smul_measure (by simp [Real.exp_pos]) (by simp)).mpr hsumInt

private theorem integral_exp_neg_compoundPoisson_countSum
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {b : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hμ : ∀ᵐ x ∂μ, x ∈ nonnegOrthant d) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y, Real.exp (-t * y i) ∂((μ.map fun x ↦ x - b).compoundPoisson) =
      Real.exp (∫ x, (Real.exp (-t * (x i - b i)) - 1) ∂μ) := by
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := μ.map fun x ↦ x - b
  let A : ℝ := ∫ y, Real.exp (-t * y i) ∂ν
  have hμexp : Integrable (fun x ↦ Real.exp (-t * (x i - b i))) μ := by
    apply Integrable.of_bound (by fun_prop) (Real.exp (t * b i))
    filter_upwards [hμ] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hxi := hx i
    nlinarith
  have hA : A = ∫ x, Real.exp (-t * (x i - b i)) ∂μ := by
    dsimp only [A, ν]
    exact integral_map (by fun_prop) (by fun_prop)
  have hser : ∑' n : ℕ, (Nat.factorial n : ℝ)⁻¹ * A ^ n = Real.exp A := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    apply tsum_congr
    intro n
    rw [mul_comm, div_eq_mul_inv]
  change ∫ y, Real.exp (-t * y i) ∂ν.compoundPoisson = _
  rw [Kallenberg.Internal.InfinitelyDivisible.integral_compoundPoisson_eq
    (integrable_exp_neg_compoundPoisson_countSum hμ ht)]
  have hterm (n : ℕ) : ∫ y, Real.exp (-t * y i) ∂(ν.convPower n) = A ^ n := by
    exact integral_exp_convPower_coord_countSum t i n
  rw [tsum_congr fun n ↦ congrArg ((Nat.factorial n : ℝ)⁻¹ * ·) (hterm n), hser]
  have hνreal : ν.real Set.univ = 1 := by
    haveI : IsProbabilityMeasure ν := by
      constructor
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
      simp
    simp [measureReal_def]
  rw [hνreal, hA, integral_sub hμexp (integrable_const 1), integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  rw [← Real.exp_add]
  congr 1
  ring

private theorem exp_sub_one_le_mul_exp_countSum (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := Real.add_one_le_exp (-u)
  rw [Real.exp_neg] at h
  have he : 0 < Real.exp u := Real.exp_pos u
  have hm : (1 - u) * Real.exp u ≤ 1 := by
    have hi := mul_le_mul_of_nonneg_right h he.le
    rw [inv_mul_cancel₀ he.ne'] at hi
    nlinarith [hi]
  nlinarith

private theorem mgf_shift_compoundPoisson_le_countSum
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {X' : Ω' → EuclideanSpace ℝ (Fin d)} {b : EuclideanSpace ℝ (Fin d)} {h : ℝ}
    (hX : Measurable X) (hpos : ∀ᵐ ω ∂P, X ω ∈ nonnegOrthant d)
    (hb : b = truncMeanOf X P h)
    (hlaw : HasLaw X' (P.map fun ω ↦ X ω - b).compoundPoisson P')
    {i : Fin d} {t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (hth : t * h ≤ 1) (htb : t * b i ≤ 1) (hsmall : 2 * t * h * Real.exp 1 ≤ 1) :
    mgf (fun ω ↦ X' ω i + b i) P' (-t) ≤ Real.exp (-t * b i / 2) := by
  let A : Set Ω := {ω | ‖X ω‖ ≤ h}
  have hA : MeasurableSet A := measurableSet_le hX.norm measurable_const
  have hXint : IntegrableOn X A P := by
    apply Integrable.of_bound hX.aemeasurable.aestronglyMeasurable.restrict h
    filter_upwards [ae_restrict_mem hA] with ω hω
    exact hω
  have hbi : (∫ ω in A, X ω ∂P).ofLp i = ∫ ω in A, X ω i ∂P := by
    exact (EuclideanSpace.proj i).integral_comp_comm hXint |>.symm
  let T : Ω → EuclideanSpace ℝ (Fin d) := A.indicator X
  have hT : AEMeasurable T P := (hX.indicator hA).aemeasurable
  have hTpos : ∀ᵐ ω ∂P, 0 ≤ T ω i ∧ T ω i ≤ h := by
    filter_upwards [hpos] with ω hω
    by_cases hωA : ω ∈ A
    · have hnorm : ‖X ω i‖ ≤ h := (PiLp.norm_apply_le (X ω) i).trans hωA
      simp only [T, Set.indicator_of_mem hωA]
      exact ⟨hω i, by simpa [Real.norm_eq_abs, abs_of_nonneg (hω i)] using hnorm⟩
    · simp [T, Set.indicator_of_notMem hωA, hh.le]
  have hb0 : 0 ≤ b i := by
    rw [hb, truncMeanOf, hbi]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae hpos] with ω hω
    exact hω i
  have hb_le : b i ≤ h := by
    have hcoord : IntegrableOn (fun ω ↦ X ω i) A P := by
      apply Integrable.of_bound
        (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp_aemeasurable
          hX.aemeasurable).aestronglyMeasurable.restrict h
      filter_upwards [ae_restrict_mem hA] with ω hω
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (X ω) i).trans hω
    have hconst : IntegrableOn (fun _ : Ω ↦ h) A P := integrableOn_const
    rw [hb, truncMeanOf, hbi]
    calc
      (∫ ω in A, X ω i ∂P) ≤ ∫ _ω in A, h ∂P := by
        apply setIntegral_mono_on₀ hcoord hconst hA.nullMeasurableSet
        intro ω hω
        exact (le_abs_self (X ω i)).trans ((PiLp.norm_apply_le (X ω) i).trans hω)
      _ = h * P.real A := by simp [mul_comm]
      _ ≤ h * 1 := mul_le_mul_of_nonneg_left measureReal_le_one hh.le
      _ = h := mul_one h
  have hTint : Integrable (fun ω ↦ T ω i) P := by
    apply Integrable.of_bound (by fun_prop) h
    filter_upwards [hTpos] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2
  have hTsq : Integrable (fun ω ↦ (T ω i) ^ 2) P := by
    apply Integrable.of_bound (by fun_prop) (h ^ 2)
    filter_upwards [hTpos] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hω.1, hω.2, hh.le]
  have hTb : ∫ ω, T ω i ∂P = b i := by
    rw [hb, truncMeanOf, hbi]
    change (∫ ω, (A.indicator X ω).ofLp i ∂P) = ∫ ω in A, X ω i ∂P
    rw [show (fun ω ↦ (A.indicator X ω).ofLp i) = A.indicator (fun ω ↦ X ω i) by
      funext ω
      by_cases hω : ω ∈ A <;> simp [hω]]
    exact integral_indicator hA
  have hQ : ∫ ω, (T ω i) ^ 2 ∂P ≤ h * b i := by
    calc
      (∫ ω, (T ω i) ^ 2 ∂P) ≤ ∫ ω, h * T ω i ∂P := by
        apply integral_mono_ae hTsq (hTint.const_mul h)
        filter_upwards [hTpos] with ω hω
        nlinarith
      _ = h * b i := by rw [integral_const_mul, hTb]
  have hXexp : Integrable (fun ω ↦ Real.exp (-t * (X ω i - b i))) P := by
    apply Integrable.of_bound (by fun_prop) (Real.exp (t * b i))
    filter_upwards [hpos] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hxi := hω i
    nlinarith
  have hTexp : Integrable (fun ω ↦ Real.exp (-t * (T ω i - b i))) P := by
    apply Integrable.of_bound (by fun_prop) (Real.exp (t * b i))
    filter_upwards [hTpos] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    nlinarith [hω.1]
  have hcompare : (∫ ω, (Real.exp (-t * (X ω i - b i)) - 1) ∂P) ≤
      ∫ ω, (Real.exp (-t * (T ω i - b i)) - 1) ∂P := by
    apply integral_mono_ae (hXexp.sub (integrable_const 1)) (hTexp.sub (integrable_const 1))
    filter_upwards [hpos] with ω hω
    have hTX : T ω i ≤ X ω i := by
      by_cases hωA : ω ∈ A
      · simp [T, Set.indicator_of_mem hωA]
      · simp [T, Set.indicator_of_notMem hωA, hω i]
    apply sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
    nlinarith [mul_le_mul_of_nonneg_left hTX ht.le]
  have htaylor : ∀ᵐ ω ∂P, Real.exp (-t * (T ω i - b i)) - 1 ≤
      Real.exp (t * b i) * (1 - t * T ω i + t ^ 2 * (T ω i) ^ 2) - 1 := by
    filter_upwards [hTpos] with ω hω
    have htx : t * T ω i ≤ 1 := (mul_le_mul_of_nonneg_left hω.2 ht.le).trans hth
    have hnorm : ‖-t * T ω i‖ ≤ 1 := by
      simp only [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos ht, abs_of_nonneg hω.1]
      exact htx
    have hT0 := Real.norm_exp_sub_one_sub_id_le hnorm
    have hT1 : Real.exp (-t * T ω i) ≤ 1 - t * T ω i + (t * T ω i) ^ 2 := by
      have hle := (le_abs_self (Real.exp (-t * T ω i) - 1 - (-t * T ω i))).trans hT0
      rw [Real.norm_eq_abs, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg ht.le hω.1)] at hle
      rw [show -t * T ω i = -(t * T ω i) by ring]
      nlinarith
    rw [show -t * (T ω i - b i) = t * b i + -t * T ω i by ring, Real.exp_add]
    apply sub_le_sub_right
    convert mul_le_mul_of_nonneg_left hT1 (Real.exp_pos (t * b i)).le using 1; ring
  have hgint : Integrable (fun ω ↦
      Real.exp (t * b i) * (1 - t * T ω i + t ^ 2 * (T ω i) ^ 2) - 1) P := by
    exact (((integrable_const 1).sub (hTint.const_mul t)).add
      (hTsq.const_mul (t ^ 2))).const_mul _ |>.sub (integrable_const 1)
  have htaylorInt : (∫ ω, (Real.exp (-t * (T ω i - b i)) - 1) ∂P) ≤
      ∫ ω, (Real.exp (t * b i) * (1 - t * T ω i + t ^ 2 * (T ω i) ^ 2) - 1) ∂P :=
    integral_mono_ae (hTexp.sub (integrable_const 1)) hgint htaylor
  have hgeval : (∫ ω, (Real.exp (t * b i) *
      (1 - t * T ω i + t ^ 2 * (T ω i) ^ 2) - 1) ∂P) =
      Real.exp (t * b i) * (1 - t * b i + t ^ 2 * (∫ ω, (T ω i) ^ 2 ∂P)) - 1 := by
    have hp : Integrable (fun ω ↦ 1 - t * T ω i + t ^ 2 * (T ω i) ^ 2) P :=
      ((integrable_const 1).sub (hTint.const_mul t)).add (hTsq.const_mul (t ^ 2))
    have h1 : Integrable (fun ω ↦ 1 - t * T ω i) P :=
      (integrable_const 1).sub (hTint.const_mul t)
    have h2 : Integrable (fun ω ↦ t ^ 2 * (T ω i) ^ 2) P := hTsq.const_mul (t ^ 2)
    have hc : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const 1
    have hm : Integrable (fun ω ↦ t * T ω i) P := hTint.const_mul t
    rw [integral_sub (hp.const_mul _) (integrable_const 1), integral_const_mul,
      integral_add h1 h2, integral_sub hc hm, integral_const,
      integral_const_mul, integral_const_mul, hTb]
    simp
  have hqT : -t * b i + (∫ ω, (Real.exp (-t * (T ω i - b i)) - 1) ∂P) ≤
      -t * b i + t ^ 2 * (h * b i) * Real.exp 1 := by
    calc
      -t * b i + (∫ ω, (Real.exp (-t * (T ω i - b i)) - 1) ∂P) ≤
          -t * b i + (Real.exp (t * b i) *
            (1 - t * b i + t ^ 2 * (∫ ω, (T ω i) ^ 2 ∂P)) - 1) := by
        rw [← hgeval]
        exact add_le_add_right htaylorInt _
      _ ≤ -t * b i + (Real.exp (t * b i) * (1 - t * b i + t ^ 2 * (h * b i)) - 1) := by
        have hm := mul_le_mul_of_nonneg_left hQ
          (mul_nonneg (sq_nonneg t) (Real.exp_pos (t * b i)).le)
        nlinarith
      _ ≤ -t * b i + t ^ 2 * (h * b i) * Real.exp (t * b i) := by
        have he := exp_sub_one_le_mul_exp_countSum (t * b i)
        nlinarith
      _ ≤ -t * b i + t ^ 2 * (h * b i) * Real.exp 1 := by
        exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htb)
          (mul_nonneg (sq_nonneg t) (mul_nonneg hh.le hb0))) _
  have hq : -t * b i + (∫ ω, (Real.exp (-t * (X ω i - b i)) - 1) ∂P) ≤ -t * b i / 2 := by
    have hle0 : -t * b i + (∫ ω, (Real.exp (-t * (X ω i - b i)) - 1) ∂P) ≤
        -t * b i + (∫ ω, (Real.exp (-t * (T ω i - b i)) - 1) ∂P) :=
      add_le_add_right hcompare _
    have hle := hle0.trans hqT
    have hnonneg : 0 ≤ t ^ 2 * (h * b i) * Real.exp 1 := by positivity
    have hm := mul_le_mul_of_nonneg_right hsmall (mul_nonneg ht.le hb0)
    nlinarith
  have hμpos : ∀ᵐ x ∂(P.map X), x ∈ nonnegOrthant d := by
    rw [ae_map_iff hX.aemeasurable (by simpa using measurableSet_nonnegOrthant_countSum)]
    exact hpos
  letI : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_countSum hX.aemeasurable
  have hcp := integral_exp_neg_compoundPoisson_countSum (μ := P.map X) (b := b) (i := i) hμpos ht.le
  have hmapcenter : (P.map X).map (fun x : EuclideanSpace ℝ (Fin d) ↦ x - b) =
      P.map (fun ω ↦ X ω - b) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable]
    rfl
  have hmgf : mgf (fun ω ↦ X' ω i + b i) P' (-t) =
      Real.exp (-t * b i + (∫ x, (Real.exp (-t * (x i - b i)) - 1) ∂(P.map X))) := by
    rw [mgf]
    calc
      (∫ ω, Real.exp (-t * (X' ω i + b i)) ∂P') =
          Real.exp (-t * b i) * ∫ y, Real.exp (-t * y i) ∂(P'.map X') := by
        rw [integral_map hlaw.aemeasurable (by fun_prop), ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with ω
        rw [show -t * (X' ω i + b i) = -t * b i + -t * X' ω i by ring, Real.exp_add]
      _ = Real.exp (-t * b i) * ∫ y, Real.exp (-t * y i) ∂
          ((P.map X).map (fun x : EuclideanSpace ℝ (Fin d) ↦ x - b)).compoundPoisson := by
        rw [hmapcenter, hlaw.map_eq]
      _ = Real.exp (-t * b i + (∫ x, (Real.exp (-t * (x i - b i)) - 1) ∂(P.map X))) := by
        rw [hcp, ← Real.exp_add, integral_map (by fun_prop) (by fun_prop)]
  rw [hmgf]
  apply Real.exp_le_exp.mpr
  have hmap : (∫ x, (Real.exp (-t * (x i - b i)) - 1) ∂(P.map X)) =
      ∫ ω, (Real.exp (-t * (X ω i - b i)) - 1) ∂P := by
    rw [integral_map hX.aemeasurable (by fun_prop)]
  rw [hmap]
  exact hq

private theorem truncMeanOf_coord_nonneg_le_countSum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} {h : ℝ} (hX : Measurable X)
    (hpos : ∀ᵐ ω ∂P, X ω ∈ nonnegOrthant d) (hh : 0 < h) (i : Fin d) :
    0 ≤ truncMeanOf X P h i ∧ truncMeanOf X P h i ≤ h := by
  let A : Set Ω := {ω | ‖X ω‖ ≤ h}
  have hA : MeasurableSet A := measurableSet_le hX.norm measurable_const
  have hXint : IntegrableOn X A P := by
    apply Integrable.of_bound hX.aemeasurable.aestronglyMeasurable.restrict h
    filter_upwards [ae_restrict_mem hA] with ω hω
    exact hω
  have hbi : (∫ ω in A, X ω ∂P).ofLp i = ∫ ω in A, X ω i ∂P :=
    (EuclideanSpace.proj i).integral_comp_comm hXint |>.symm
  have hcoord : IntegrableOn (fun ω ↦ X ω i) A P := by
    apply Integrable.of_bound
      (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp_aemeasurable
        hX.aemeasurable).aestronglyMeasurable.restrict h
    filter_upwards [ae_restrict_mem hA] with ω hω
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (X ω) i).trans hω
  constructor
  · rw [truncMeanOf, hbi]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae hpos] with ω hω
    exact hω i
  · rw [truncMeanOf, hbi]
    calc
      (∫ ω in A, X ω i ∂P) ≤ ∫ _ω in A, h ∂P := by
        apply setIntegral_mono_on₀ hcoord integrableOn_const hA.nullMeasurableSet
        intro ω hω
        exact (le_abs_self (X ω i)).trans ((PiLp.norm_apply_le (X ω) i).trans hω)
      _ = h * P.real A := by simp [mul_comm]
      _ ≤ h * 1 := mul_le_mul_of_nonneg_left measureReal_le_one hh.le
      _ = h := mul_one h

private theorem integrable_exp_mul_sum₀_countSum {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℝ} {t : ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P)
    {s : Finset ι} (h_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * X i ω)) P) :
    Integrable (fun ω ↦ Real.exp (t * (∑ i ∈ s, X i) ω)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_apply, Finset.sum_empty, mul_zero, Real.exp_zero]; exact integrable_const _
  | insert i s hi hrec =>
      have hint : ∀ i : ι, i ∈ s → Integrable (fun ω ↦ Real.exp (t * X i ω)) P := fun i hi ↦
        h_int i (Finset.mem_insert_of_mem hi)
      specialize hrec hint
      rw [Finset.sum_insert hi]
      refine IndepFun.integrable_exp_mul_add ?_ (h_int i (Finset.mem_insert_self _ _)) hrec
      exact (h_indep.indepFun_finsetSum_of_notMem₀ h_meas hi).symm

private theorem tendsto_sum_atTop_of_tsum_ofReal_eq_top_countSum {ι : Type*}
    {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) (hB : ∑' j, ENNReal.ofReal (b j) = ∞) :
    Tendsto (fun s : Finset ι ↦ ∑ j ∈ s, b j) atTop atTop := by
  have htop : (⨆ s : Finset ι, ∑ j ∈ s, ENNReal.ofReal (b j)) = ∞ := by
    rw [← ENNReal.tsum_eq_iSup_sum]
    exact hB
  rw [tendsto_atTop_atTop]
  intro M
  have hq : ENNReal.ofReal (M + 1) < ⨆ s : Finset ι, ∑ j ∈ s, ENNReal.ofReal (b j) := by
    rw [htop]
    exact ENNReal.ofReal_lt_top
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hq
  refine ⟨s, fun t hst ↦ ?_⟩
  have hs' := hs
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hb j)] at hs'
  have hspos : 0 < ∑ j ∈ s, b j := by
    by_contra hn
    have hz : (∑ j ∈ s, b j) = 0 :=
      le_antisymm (le_of_not_gt hn) (Finset.sum_nonneg fun j _ ↦ hb j)
    rw [hz, ENNReal.ofReal_zero] at hs'
    have hq0 : 0 ≤ ENNReal.ofReal (M + 1) := bot_le
    exact (not_lt_of_ge hq0) hs'
  have hsreal : M + 1 < ∑ j ∈ s, b j := by
    exact (ENNReal.ofReal_lt_ofReal_iff hspos).mp hs'
  have hle : (∑ j ∈ s, b j) ≤ ∑ j ∈ t, b j :=
    Finset.sum_le_sum_of_subset_of_nonneg hst (fun j _ _ ↦ hb j)
  exact (by linarith : M ≤ ∑ j ∈ s, b j).trans hle

private theorem tendsto_measureReal_sum_le_of_tsum_eq_top_countSum
    {ι Ω Ω' : Type*} [Countable ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ι → Ω → EuclideanSpace ℝ (Fin d)} {X' : ι → Ω' → EuclideanSpace ℝ (Fin d)}
    {b : ι → EuclideanSpace ℝ (Fin d)} {h : ℝ}
    (hX : ∀ j, Measurable (X j)) (hpos : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ nonnegOrthant d)
    (hb : ∀ j, b j = truncMeanOf (X j) P h) (hindep : iIndepFun X' P')
    (hlaw : ∀ j, HasLaw (X' j) (P.map fun ω ↦ X j ω - b j).compoundPoisson P')
    {i : Fin d} (hB : ∑' j, ENNReal.ofReal (b j i) = ∞) (M : ℝ) :
    Tendsto (fun s : Finset ι ↦ P'.real {ω | (∑ j ∈ s, (X' j ω i + b j i)) ≤ M})
      atTop (𝓝 0) := by
  let t : ℝ := (2 * h * Real.exp 1 + 1)⁻¹
  have he : 1 ≤ 2 * Real.exp 1 := by nlinarith [Real.add_one_le_exp 1]
  have hh : 0 < h := by
    by_contra hn
    have hle : h ≤ 0 := le_of_not_gt hn
    have hbzero : ∀ j, b j = 0 := by
      intro j
      rw [hb j, truncMeanOf]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (measurableSet_le (hX j).norm measurable_const)] with ω hω
      exact norm_eq_zero.mp (le_antisymm (hω.trans hle) (norm_nonneg _))
    have hzero : (∑' j, ENNReal.ofReal (b j i)) = 0 := by simp [hbzero]
    rw [hzero] at hB
    exact ENNReal.zero_ne_top hB
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall : 2 * t * h * Real.exp 1 ≤ 1 := by
    have hD : 0 < 2 * h * Real.exp 1 + 1 := by positivity
    have heq : 2 * t * h * Real.exp 1 = (2 * h * Real.exp 1) / (2 * h * Real.exp 1 + 1) := by
      dsimp [t]
      field_simp
    rw [heq, div_le_one hD]
    exact le_add_of_nonneg_right zero_le_one
  have hth : t * h ≤ 1 := by
    have hle : t * h ≤ 2 * t * h * Real.exp 1 := by
      have hm := mul_le_mul_of_nonneg_left he (mul_nonneg ht.le hh.le)
      nlinarith
    exact hle.trans hsmall
  have hb0 : ∀ j, 0 ≤ b j i := fun j ↦ by
    rw [hb j]
    exact (truncMeanOf_coord_nonneg_le_countSum (hX j) (hpos j) hh i).1
  have hble : ∀ j, b j i ≤ h := fun j ↦ by
    rw [hb j]
    exact (truncMeanOf_coord_nonneg_le_countSum (hX j) (hpos j) hh i).2
  have hYindep : iIndepFun (fun j ω ↦ X' j ω i + b j i) P' := by
    exact hindep.comp (fun j x ↦ x i + b j i)
      (fun j ↦ ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).add_const _)
  have hY : ∀ j, AEMeasurable (fun ω ↦ X' j ω i + b j i) P' := fun j ↦
    (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp_aemeasurable
      (hlaw j).aemeasurable).add_const _
  have hInt : ∀ j, Integrable (fun ω ↦ Real.exp (-t * (X' j ω i + b j i))) P' := by
    intro j
    have hμpos : ∀ᵐ x ∂(P.map (X j)), x ∈ nonnegOrthant d := by
      rw [ae_map_iff (hX j).aemeasurable (by simpa using measurableSet_nonnegOrthant_countSum)]
      exact hpos j
    letI : IsProbabilityMeasure (P.map (X j)) :=
      isProbabilityMeasure_map_countSum (hX j).aemeasurable
    have hcp := integrable_exp_neg_compoundPoisson_countSum
      (μ := P.map (X j)) (b := b j) (i := i) hμpos ht.le
    have hmapcenter : (P.map (X j)).map (fun x : EuclideanSpace ℝ (Fin d) ↦ x - b j) =
        P.map (fun ω ↦ X j ω - b j) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX j).aemeasurable]
      rfl
    rw [hmapcenter] at hcp
    have hi := (hlaw j).integrable_comp hcp
    have hm := hi.const_mul (Real.exp (-t * b j i))
    convert hm using 1
    ext ω
    simp only [Function.comp_def]
    rw [← Real.exp_add]
    congr 1
    ring
  have hbound : ∀ j, mgf (fun ω ↦ X' j ω i + b j i) P' (-t) ≤
      Real.exp (-t * b j i / 2) := by
    intro j
    exact mgf_shift_compoundPoisson_le_countSum (hX j) (hpos j) (hb j) (hlaw j) hh ht hth
      ((mul_le_mul_of_nonneg_left (hble j) ht.le).trans hth) hsmall
  have hBreal : Tendsto (fun s : Finset ι ↦ ∑ j ∈ s, b j i) atTop atTop :=
    tendsto_sum_atTop_of_tsum_ofReal_eq_top_countSum hb0 hB
  have hlin : Tendsto (fun s : Finset ι ↦ t * M - (t / 2) * ∑ j ∈ s, b j i) atTop atBot := by
    have hm := hBreal.const_mul_atTop (show 0 < t / 2 by positivity)
    have hn := tendsto_neg_atTop_atBot.comp hm
    simpa only [sub_eq_add_neg, Function.comp_def] using
      tendsto_atBot_add_const_left atTop (t * M) hn
  have hzero : Tendsto (fun s : Finset ι ↦ Real.exp (t * M - (t / 2) * ∑ j ∈ s, b j i))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hlin
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hzero
  apply Eventually.of_forall
  intro s
  have hIntSum : Integrable (fun ω ↦ Real.exp ((-t) * (∑ j ∈ s, (X' j ω i + b j i)))) P' :=
    by simpa only [Finset.sum_apply] using
      integrable_exp_mul_sum₀_countSum hYindep hY (s := s) (fun j _ ↦ hInt j)
  have hfun : (fun ω ↦ ∑ j ∈ s, (X' j ω i + b j i)) =
      (∑ j ∈ s, fun ω ↦ X' j ω i + b j i) := by
    funext ω
    simp
  have hprod : mgf (fun ω ↦ ∑ j ∈ s, (X' j ω i + b j i)) P' (-t) ≤
      Real.exp (∑ j ∈ s, -t * b j i / 2) := by
    rw [hfun, hYindep.mgf_sum₀ hY]
    calc
      (∏ j ∈ s, mgf (fun ω ↦ X' j ω i + b j i) P' (-t)) ≤
          ∏ j ∈ s, Real.exp (-t * b j i / 2) := Finset.prod_le_prod₀ (fun j _ ↦ mgf_nonneg) (fun j _ ↦ hbound j)
      _ = Real.exp (∑ j ∈ s, -t * b j i / 2) := by rw [Real.exp_sum]
  calc
    P'.real {ω | (∑ j ∈ s, (X' j ω i + b j i)) ≤ M} ≤
        Real.exp (t * M) * mgf (fun ω ↦ ∑ j ∈ s, (X' j ω i + b j i)) P' (-t) := by
      simpa only [Finset.sum_apply, neg_mul, neg_neg] using
        measure_le_le_exp_mul_mgf M (neg_nonpos.mpr ht.le) hIntSum
    _ ≤ Real.exp (t * M) * Real.exp (∑ j ∈ s, -t * b j i / 2) :=
      mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (t * M - (t / 2) * ∑ j ∈ s, b j i) := by
      rw [← Real.exp_add]
      congr 1
      calc
        t * M + ∑ j ∈ s, -t * b j i / 2 =
            t * M + ∑ j ∈ s, (t * b j i) * (-1 / 2) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = t * M + (t * ∑ j ∈ s, b j i) * (-1 / 2) := by rw [← Finset.sum_mul, Finset.mul_sum]
        _ = t * M - t / 2 * ∑ j ∈ s, b j i := by ring

private theorem ofReal_toNNReal_countSum (y : ℝ) :
    ENNReal.ofReal (Real.toNNReal y : ℝ) = ENNReal.ofReal y := by
  rcases le_total 0 y with hy | hy
  · rw [Real.coe_toNNReal y hy]
  · rw [Real.toNNReal_of_nonpos hy]
    simp [ENNReal.ofReal_eq_zero.mpr hy]

private theorem ae_summable_neg_shift_countSum
    {ι Ω Ω' : Type*} [Countable ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ι → Ω → EuclideanSpace ℝ (Fin d)} {X' : ι → Ω' → EuclideanSpace ℝ (Fin d)}
    {b : ι → EuclideanSpace ℝ (Fin d)} {h : ℝ}
    (hX : ∀ j, Measurable (X j)) (hpos : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ nonnegOrthant d)
    (hb : ∀ j, b j = truncMeanOf (X j) P h) (hlaw : ∀ j,
      HasLaw (X' j) (P.map fun ω ↦ X j ω - b j).compoundPoisson P')
    {i : Fin d} (hh : 0 < h) (hB : ∑' j, ENNReal.ofReal (b j i) ≠ ∞) :
    ∀ᵐ ω ∂P', Summable fun j ↦ Real.toNNReal (-(X' j ω i + b j i)) := by
  have hb0 : ∀ j, 0 ≤ b j i := fun j ↦ by
    rw [hb j]
    exact (truncMeanOf_coord_nonneg_le_countSum (hX j) (hpos j) hh i).1
  have hbound : ∀ j, (∫⁻ ω, ENNReal.ofReal (-(X' j ω i + b j i)) ∂P') ≤
      ENNReal.ofReal (b j i) := by
    intro j
    have hμpos : ∀ᵐ x ∂(P.map (X j)), x ∈ nonnegOrthant d := by
      rw [ae_map_iff (hX j).aemeasurable (by simpa using measurableSet_nonnegOrthant_countSum)]
      exact hpos j
    letI : IsProbabilityMeasure (P.map (X j)) :=
      isProbabilityMeasure_map_countSum (hX j).aemeasurable
    have hcp := lintegral_neg_add_compoundPoisson_le_countSum
      (μ := P.map (X j)) (b := b j) (i := i) hμpos (hb0 j)
    have hmapcenter : (P.map (X j)).map (fun x : EuclideanSpace ℝ (Fin d) ↦ x - b j) =
        P.map (fun ω ↦ X j ω - b j) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX j).aemeasurable]
      rfl
    rw [hmapcenter] at hcp
    calc
      (∫⁻ ω, ENNReal.ofReal (-(X' j ω i + b j i)) ∂P') =
          ∫⁻ y, ENNReal.ofReal (-(y i + b j i)) ∂
            (P.map fun ω ↦ X j ω - b j).compoundPoisson := by
        rw [← (hlaw j).map_eq]
        simpa only [Function.comp_def, Pi.neg_apply] using (lintegral_map'
          (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).add_const
            (b j i) |>.neg.ennreal_ofReal.aemeasurable) (hlaw j).aemeasurable).symm
      _ ≤ ENNReal.ofReal (b j i) := hcp
  have htot : (∑' j, ∫⁻ ω, ENNReal.ofReal (-(X' j ω i + b j i)) ∂P') < ∞ :=
    lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound) (lt_top_iff_ne_top.mpr hB)
  have hmeas : ∀ j, AEMeasurable (fun ω ↦ ENNReal.ofReal (-(X' j ω i + b j i))) P' := by
    intro j
    exact (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp_aemeasurable
      (hlaw j).aemeasurable).add_const _ |>.neg.ennreal_ofReal
  rw [← lintegral_tsum hmeas] at htot
  have hae := ae_lt_top' (AEMeasurable.tsum hmeas) (ne_of_lt htot)
  filter_upwards [hae] with ω hω
  apply ENNReal.tsum_coe_ne_top_iff_summable.mp
  have heq : (∑' j, ((Real.toNNReal (-(X' j ω i + b j i)) : ℝ≥0) : ℝ≥0∞)) =
      ∑' j, ENNReal.ofReal (-(X' j ω i + b j i)) := by
    apply tsum_congr
    intro j
    rw [ENNReal.coe_nnreal_eq]
    exact ofReal_toNNReal_countSum _
  rw [heq]
  exact ne_of_lt hω

/-- A pseudometric on `EReal` inducing its topology, used in this file for convergence in measure.
-/
noncomputable local instance (priority := high) countSumERealMetric : PseudoMetricSpace EReal :=
  TopologicalSpace.pseudoMetrizableSpacePseudoMetric EReal

/-- The extended distance on `EReal` given by `countSumERealMetric`. -/
noncomputable local instance (priority := high) countSumERealEDist : EDist EReal :=
  (PseudoEMetricSpace.toWeakPseudoEMetricSpace (α := EReal)).toEDist

private theorem exists_tendstoInMeasure_shift_countSum
    {ι Ω Ω' : Type*} [Countable ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ι → Ω → EuclideanSpace ℝ (Fin d)} {X' : ι → Ω' → EuclideanSpace ℝ (Fin d)}
    {b : ι → EuclideanSpace ℝ (Fin d)} {h : ℝ}
    (hX : ∀ j, Measurable (X j)) (hpos : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ nonnegOrthant d)
    (hb : ∀ j, b j = truncMeanOf (X j) P h) (hindep : iIndepFun X' P')
    (hlaw : ∀ j, HasLaw (X' j) (P.map fun ω ↦ X j ω - b j).compoundPoisson P')
    {i : Fin d} (hh : 0 < h) :
    ∃ r : Ω' → EReal, AEMeasurable r P' ∧ TendstoInMeasure P'
      (fun (s : Finset ι) ω ↦ ((∑ j ∈ s, (X' j ω i + b j i) : ℝ) : EReal)) atTop r := by
  have hY : ∀ j, AEMeasurable (fun ω ↦ X' j ω i + b j i) P' := fun j ↦
    (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp_aemeasurable
      (hlaw j).aemeasurable).add_const _
  by_cases hB : ∑' j, ENNReal.ofReal (b j i) = ∞
  · let r : Ω' → EReal := fun _ ↦ ∞
    refine ⟨r, measurable_const.aemeasurable, ?_⟩
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    have hδf := Metric.tendsto_nhds.mp EReal.tendsto_coe_atTop ε hε
    obtain ⟨M, _, hM⟩ := atTop_basis_Ioi.mem_iff.mp hδf
    have htail := tendsto_measureReal_sum_le_of_tsum_eq_top_countSum
      hX hpos hb hindep hlaw hB M
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htail
    apply Eventually.of_forall
    intro s
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    have hle : (∑ j ∈ s, (X' j ω i + b j i)) ≤ M := by
      by_contra hn
      have hlt : M < ∑ j ∈ s, (X' j ω i + b j i) := lt_of_not_ge hn
      change ε ≤ dist ((∑ j ∈ s, (X' j ω i + b j i) : ℝ) : EReal) (r ω) at hω
      exact (not_le_of_gt (hM hlt)) hω
    exact hle
  · have hN := ae_summable_neg_shift_countSum hX hpos hb hlaw hh hB
    let r : Ω' → EReal := fun ω ↦ (((∑' j, ENNReal.ofReal (X' j ω i + b j i) : ℝ≥0∞) : EReal) +
      ((-∑' j, (Real.toNNReal (-(X' j ω i + b j i)) : ℝ) : ℝ) : EReal))
    refine ⟨r, aemeasurable_pos_neg_tsum_countSum hY, ?_⟩
    apply tendstoInMeasure_finset_of_tendsto_ae_countSum
    · intro s
      exact (s.aemeasurable_fun_sum fun j _ ↦ hY j).coe_real_ereal.aestronglyMeasurable
    · exact ae_tendsto_sum_pos_neg_countSum hN

/-- [kallenberg2021], Proposition 7.11, countable rows, existence of the recentered sums: they are
limits in probability in `[-∞, ∞]^d` of the finite sums. -/
theorem exists_isExtSumInProbability_compoundPoisson
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ' : (n : ℕ) → ι n → Ω' → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d) {h : ℝ} (hh : 0 < h)
    (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j)
      (P.map fun ω ↦ ξ n j ω - truncMeanOf (ξ n j) P h).compoundPoisson P') :
    ∃ R : ℕ → Ω' → Fin d → EReal,
      ∀ n, IsExtSumInProbability (fun j ω ↦ ξ' n j ω + truncMeanOf (ξ n j) P h) (R n) P' := by
  classical
  choose r hr hrt using fun n i ↦ exists_tendstoInMeasure_shift_countSum
    (X := ξ n) (X' := ξ' n) (b := fun j ↦ truncMeanOf (ξ n j) P h)
    (fun j ↦ hnull.measurable n j) (hpos n) (fun _ ↦ rfl) (hindep n) (hlaw n) (i := i) hh
  let R : ℕ → Ω' → Fin d → EReal := fun n ω i ↦ r n i ω
  refine ⟨R, fun n ↦ ⟨AEMeasurable.of_eval (hr n), fun f ↦ ?_⟩⟩
  have hnative : TendstoInMeasure P' (fun (s : Finset (ι n)) ω ↦
      extVec (∑ j ∈ s, (ξ' n j ω + truncMeanOf (ξ n j) P h))) atTop (R n) := by
    apply tendstoInMeasure_pi_metric_countSum
    intro i
    have hi := hrt n i
    rw [show countSumERealEDist =
      (PseudoEMetricSpace.toWeakPseudoEMetricSpace (α := EReal)).toEDist from rfl] at hi
    simpa only [R, extVec, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_add, Pi.add_apply] using hi
  simpa only [Function.comp_def] using
    tendstoInMeasure_continuous_compact_countSum f.continuous hnative

end Kallenberg.Internal.InfinitelyDivisible.Countable
