/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.LocalTime.TanakaFormula
public import Kallenberg.LocalTime.FiveTypes
public import Kallenberg.LocalTime.LevelRegularity
public import Kallenberg.LocalTime.SpatialApproximation
public import Kallenberg.StochasticCalculus.IntegrationByParts
public import Kallenberg.Internal.StochasticCalculus.Partitions
public import Kallenberg.Internal.LevyProcesses.RationalTimes

/-! # Auxiliary results: Exclude isolated and holding visits

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.TanakaClocks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LocalTime

section VisitTypes

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {a : ℝ} {X : Ω → CadlagPath ℝ} {R : Measure (ℝ≥0 → ℝ)} {L : ℝ≥0 → Ω → ℝ}

/-- A finite subset of `ℝ≥0` on which every singleton has measure zero has measure zero for
`pathMeasure`. -/
private lemma pathMeasure_eq_zero_of_finite {f : ℝ≥0 → ℝ} {s : Set ℝ≥0} (hfin : s.Finite)
    (hsing : ∀ t ∈ s, pathMeasure f {t} = 0) : pathMeasure f s = 0 := by
  revert hsing
  induction s, hfin using Set.Finite.induction_on with
  | empty => intro _; simp
  | @insert a s ha _ ih =>
      intro hsing
      rw [Set.insert_eq, measure_union' (Set.disjoint_singleton_left.mpr ha) (measurableSet_singleton a),
        hsing a (Set.mem_insert a s), ih (fun t ht => hsing t (Set.mem_insert_of_mem a ht)), add_zero]

/-- [kallenberg2021], Proposition 29.14 (i): for a continuous semi-martingale `X` started at `a` and
regenerative at `a`, whose local time `L` at `a` is not almost surely `0`, the set of visits
`{t ; X_t = a}` is almost surely perfect and nowhere dense. -/
theorem ae_perfect_and_isNowhereDense_timesAt (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) a L)
    (hpos : ¬ ∀ᵐ ω ∂P, terminalValue L ω = 0) :
    ∀ᵐ ω ∂P, Perfect ((X ω).timesAt a) ∧ IsNowhereDense ((X ω).timesAt a) := by
  let Xproc : ℝ≥0 → Ω → ℝ := fun t ω ↦ (X ω).1 t
  have hcs : IsContinuousSemimartingale 𝓕 P Xproc :=
    isContinuousSemimartingale_of_isSemimartingaleLocalTime h𝓕 hL
  have hXcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Xproc t ω :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingale.continuous hcs
  have hclosed : ∀ᵐ ω ∂P, IsClosed ((X ω).timesAt a) := by
    filter_upwards [hXcont] with ω hω
    show IsClosed ((fun t : ℝ≥0 ↦ Xproc t ω) ⁻¹' {a})
    exact isClosed_singleton.preimage hω
  obtain ⟨⟨i, hi, -⟩, hnotExpClosed⟩ := existsUnique_regenerativeSetCase_of_isRegenerativeAt h𝓕 hX h0
  have hi' : RegenerativeSetCase (fun ω ↦ (X ω).timesAt a) P i := hi
  have hnotExp : ¬ HasExponentialIntervals (fun ω ↦ (X ω).timesAt a) P := hnotExpClosed hclosed
  -- The local time is almost surely monotone, continuous, and carried by the visits to `a`.
  have hLprop : ∀ᵐ ω ∂P, Monotone (fun t ↦ L t ω) ∧ Continuous (fun t ↦ L t ω) ∧
      pathMeasure (fun t ↦ L t ω) {t | Xproc t ω = a}ᶜ = 0 :=
    ae_monotone_continuous_pathMeasure_eq_zero_of_isSemimartingaleLocalTime h𝓕 hL
  have hL0data : ∀ᵐ ω ∂P, Continuous (fun t ↦ L t ω) ∧ L 0 ω = 0 :=
    ((exists_isSemimartingaleLocalTime_and_unique h𝓕 hcs a).2.2 L hL).2
  -- Case (i): the visits are locally finite. Then `dL` vanishes everywhere, so `L = 0`.
  have hcase0 : ¬ RegenerativeSetCase (fun ω ↦ (X ω).timesAt a) P 0 := by
    intro hcase
    apply hpos
    filter_upwards [hLprop, hL0data, hcase] with ω hLω hL0ω hfinω
    have hmono : Monotone (fun t ↦ L t ω) := hLω.1
    have hcont : Continuous (fun t ↦ L t ω) := hLω.2.1
    have hcompl : pathMeasure (fun t ↦ L t ω) {t | Xproc t ω = a}ᶜ = 0 := hLω.2.2
    have hsing : ∀ t, pathMeasure (fun s ↦ L s ω) {t} = 0 :=
      (Kallenberg.Internal.StochasticCalculus.continuous_iff_pathMeasure_singleton hmono
        hcont.isRightContinuous).1 hcont
    have hfin_zero : ∀ t : ℝ≥0,
        pathMeasure (fun s ↦ L s ω) ({s | Xproc s ω = a} ∩ Set.Iic t) = 0 := by
      intro t
      exact pathMeasure_eq_zero_of_finite (hfinω t) fun s _ ↦ hsing s
    have hIoc_zero : ∀ t : ℝ≥0, pathMeasure (fun s ↦ L s ω) (Set.Ioc 0 t) = 0 := by
      intro t
      refine le_antisymm ?_ zero_le
      calc pathMeasure (fun s ↦ L s ω) (Set.Ioc 0 t)
          ≤ pathMeasure (fun s ↦ L s ω) (Set.Iic t) := measure_mono fun s hs ↦ hs.2
        _ ≤ pathMeasure (fun s ↦ L s ω)
              ({s | Xproc s ω = a}ᶜ ∪ ({s | Xproc s ω = a} ∩ Set.Iic t)) := by
            refine measure_mono fun s hs ↦ ?_
            by_cases hsa : Xproc s ω = a
            · exact Or.inr ⟨hsa, hs⟩
            · exact Or.inl hsa
        _ ≤ pathMeasure (fun s ↦ L s ω) {s | Xproc s ω = a}ᶜ +
              pathMeasure (fun s ↦ L s ω) ({s | Xproc s ω = a} ∩ Set.Iic t) :=
            measure_union_le _ _
        _ = 0 := by rw [hcompl, hfin_zero t, add_zero]
    have hLeq : ∀ t : ℝ≥0, L t ω = L 0 ω := by
      intro t
      have hspec := (pathMeasure_spec hmono hcont.isRightContinuous).1 0 t
      have hzero := hIoc_zero t
      have h0 : ENNReal.ofReal (L t ω - L 0 ω) = 0 := by
        rw [← hspec]
        exact hzero
      have hdiff_le : L t ω - L 0 ω ≤ 0 := ENNReal.ofReal_eq_zero.1 h0
      have hdiff_ge : 0 ≤ L t ω - L 0 ω := sub_nonneg.mpr (hmono zero_le)
      have hdiff : L t ω - L 0 ω = 0 := le_antisymm hdiff_le hdiff_ge
      linarith
    have hLzero : ∀ t : ℝ≥0, L t ω = 0 := by
      intro t
      rw [hLeq t, hL0ω.2]
    simp only [terminalValue]
    simp_rw [hLzero]
    simp
  -- Case (ii): the visits are all of `ℝ≥0`. Then the quadratic variation vanishes, and so does `L`.
  have hcase1 : ¬ RegenerativeSetCase (fun ω ↦ (X ω).timesAt a) P 1 := by
    intro hcase
    have hXconst : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Xproc t ω = a := by
      filter_upwards [hcase] with ω hω t
      have hmem : t ∈ (X ω).timesAt a := by
        rw [hω]
        exact Set.mem_univ t
      exact hmem
    obtain ⟨⟨Q, hQ⟩, -⟩ := exists_isSemimartingaleCovariation_and_unique h𝓕 hcs hcs
    have hQcont : ∀ᵐ ω ∂P, Monotone (fun t ↦ Q t ω) ∧ Continuous (fun t ↦ Q t ω) :=
      ae_monotone_continuous_of_isSemimartingaleCovariation_self h𝓕 hQ
    have hQ_t_zero : ∀ t : ℝ≥0, Q t =ᵐ[P] 0 := by
      intro t
      have hsum_tendsto : TendstoInMeasure P
          (fun n ω ↦ ∑ k ∈ Finset.range (2 ^ n),
            (Xproc (Kallenberg.Internal.StochasticCalculus.dyadicPartition t n (k + 1)) ω -
                Xproc (Kallenberg.Internal.StochasticCalculus.dyadicPartition t n k) ω) *
              (Xproc (Kallenberg.Internal.StochasticCalculus.dyadicPartition t n (k + 1)) ω -
                Xproc (Kallenberg.Internal.StochasticCalculus.dyadicPartition t n k) ω))
          atTop (Q t) := by
        refine tendstoInMeasure_sum_increments (κ := fun n ↦ 2 ^ n)
          (s := fun n k ↦ Kallenberg.Internal.StochasticCalculus.dyadicPartition t n k) h𝓕 hQ ?_ ?_ ?_ ?_
        · intro n
          exact Kallenberg.Internal.StochasticCalculus.dyadicPartition_zero t n
        · intro n
          exact Kallenberg.Internal.StochasticCalculus.dyadicPartition_top t n
        · intro n k _
          exact Kallenberg.Internal.StochasticCalculus.dyadicPartition_mono t n (Nat.le_succ k)
        · exact Kallenberg.Internal.StochasticCalculus.tendsto_dyadicPartition_mesh t
      have hsum_zero (n : ℕ) :
          (fun ω ↦ ∑ k ∈ Finset.range (2 ^ n),
            (Xproc (Kallenberg.Internal.StochasticCalculus.dyadicPartition t n (k + 1)) ω -
                Xproc (Kallenberg.Internal.StochasticCalculus.dyadicPartition t n k) ω) *
              (Xproc (Kallenberg.Internal.StochasticCalculus.dyadicPartition t n (k + 1)) ω -
                Xproc (Kallenberg.Internal.StochasticCalculus.dyadicPartition t n k) ω)) =ᵐ[P] 0 := by
        filter_upwards [hXconst] with ω hω
        simp [hω]
      have hZ0 : TendstoInMeasure P
          (fun n ω ↦ ∑ k ∈ Finset.range (2 ^ n),
            (Xproc (Kallenberg.Internal.StochasticCalculus.dyadicPartition t n (k + 1)) ω -
                Xproc (Kallenberg.Internal.StochasticCalculus.dyadicPartition t n k) ω) *
              (Xproc (Kallenberg.Internal.StochasticCalculus.dyadicPartition t n (k + 1)) ω -
                Xproc (Kallenberg.Internal.StochasticCalculus.dyadicPartition t n k) ω))
          atTop (fun _ ↦ 0) := by
        have hconst : TendstoInMeasure P (fun _ : ℕ ↦ (fun _ : Ω ↦ (0 : ℝ))) atTop (fun _ ↦ 0) := by
          intro ε hε
          have hset : {x : Ω | ε ≤ edist (0 : ℝ) 0} = ∅ := by
            ext x
            simp [edist_self, not_le_of_gt hε]
          rw [show (fun _ : ℕ ↦ P {x : Ω | ε ≤ edist (0 : ℝ) 0}) = fun _ ↦ (0 : ℝ≥0∞) by
            funext n
            rw [hset]
            simp]
          exact tendsto_const_nhds
        exact hconst.congr_left fun n ↦ (hsum_zero n).symm
      exact (tendstoInMeasure_ae_unique hZ0 hsum_tendsto).symm
    have hQq_all : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, Q (q : ℝ≥0) ω = 0 := by
      rw [ae_all_iff]
      intro q
      exact hQ_t_zero (q : ℝ≥0)
    obtain ⟨Lf, hLf⟩ := exists_isSemimartingaleLocalTimeField h𝓕 hcs
    have hLind : Indistinguishable P L (Lf a) :=
      (exists_isSemimartingaleLocalTime_and_unique h𝓕 hcs a).2.1 L (Lf a) hL (hLf.isSemimartingaleLocalTime a)
    have hApx := ae_tendstoUniformlyOn_clockOccupationMeasure_Ico_nhdsGT h𝓕 hLf hQ
    apply hpos
    filter_upwards [hQcont, hQq_all, hApx, hLind] with ω hQm hQq hApxω hLindω
    have hQzero : ∀ t : ℝ≥0, Q t ω = 0 := by
      have hfun : (fun t : ℝ≥0 ↦ Q t ω) = fun _ ↦ 0 := by
        refine Kallenberg.Internal.LevyProcesses.denseRange_nnratCast.equalizer hQm.2 continuous_const ?_
        ext q
        exact hQq q
      intro t
      exact congr_fun hfun t
    have hpath_zero : pathMeasure (fun s ↦ Q s ω) = 0 := by
      rw [← Measure.measure_univ_eq_zero,
        (pathMeasure_spec hQm.1 hQm.2.isRightContinuous).2.2]
      simp_rw [hQzero]
      simp
    have hclock : ∀ t : ℝ≥0, clockOccupationMeasure Xproc Q t ω = 0 := by
      intro t
      unfold clockOccupationMeasure
      rw [hpath_zero]
      simp
    have hLf_zero : ∀ t : ℝ≥0, Lf a t ω = 0 := by
      intro t
      have hlim := (hApxω a t).tendsto_at (Set.mem_Iic.mpr le_rfl)
      have hfun_zero : (fun h : ℝ ↦ h⁻¹ * (clockOccupationMeasure Xproc Q t ω).real (Set.Ico a (a + h))) =
          fun _ ↦ 0 := by
        funext h
        rw [hclock t]
        simp
      rw [hfun_zero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hLzero : ∀ t : ℝ≥0, L t ω = 0 := by
      intro t
      rw [hLindω t, hLf_zero t]
    simp only [terminalValue]
    simp_rw [hLzero]
    simp
  -- Cases (iii), (iv), (v): case (iii) is excluded by closedness, and cases (iv), (v) give the result.
  match i with
  | 0 => exact (hcase0 hi').elim
  | 1 => exact (hcase1 hi').elim
  | 2 => exact (hnotExp hi').elim
  | 3 =>
      filter_upwards [hi', hclosed] with ω hcase hcl
      exact ⟨⟨hcl, hcase.2.1⟩, hcase.1⟩
  | 4 =>
      filter_upwards [hi', hclosed] with ω hcase hcl
      exact ⟨⟨hcl, hcase.2.1⟩, hcase.1⟩

end VisitTypes

end Kallenberg.Internal.LocalTime
