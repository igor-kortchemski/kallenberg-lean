/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.Markov.Visits
public import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.PoissonLaplaceMoments
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! # Auxiliary results: Poisson processes: total variation of the laws and of the intensities

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.StrongCoxContinuity`.

* `etvDist_map_add_le`: adding `Y` to a random measure `X` moves its law by at most `2 P(Y ≠ 0)`.
* `etvDist_poissonKernel_le`: the distance of two Poisson laws is at most twice the distance of
  their finite intensities.
* `tvDist_le_of_isPoissonProcess`: conversely, the distance of the intensities is controlled by the
  distance of the laws. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

/-! ### Total variation and couplings -/

/-- For two probability measures, each difference `|P A - Q A|` is at most their total variation
distance. -/
theorem abs_measureReal_sub_le_tvDist {E : Type*} [MeasurableSpace E] (P Q : Measure E) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {A : Set E} (hA : MeasurableSet A) : |P.real A - Q.real A| ≤ tvDist P Q := by
  rw [← ENNReal.ofReal_le_ofReal_iff tvDist_nonneg, ofReal_tvDist, Kallenberg.Internal.Markov.etvDist_eq_two_mul_iSup, two_mul]
  exact (le_iSup₂ (f := fun (A : Set E) (_ : MeasurableSet A) ↦ ENNReal.ofReal |P.real A - Q.real A|) A hA).trans
    le_self_add

/-- Adding a random measure `Y` to a random measure `X` changes the law, in total variation, by at
most `2 P(Y ≠ 0)`. -/
theorem etvDist_map_add_le {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → Measure S} (hX : Measurable X) (hY : Measurable Y) :
    etvDist (P.map fun ω ↦ X ω + Y ω) (P.map X) ≤ 2 * P {ω | Y ω ≠ 0} := by
  have hXY : Measurable fun ω ↦ X ω + Y ω := hX.add hY
  rw [Kallenberg.Internal.Markov.etvDist_eq_two_mul_iSup]
  gcongr
  refine iSup₂_le fun A hA ↦ ?_
  rw [← ofReal_measureReal (μ := P) (s := {ω | Y ω ≠ 0})]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [map_measureReal_apply hXY hA, map_measureReal_apply hX hA]
  have h1 : P.real ((fun ω ↦ X ω + Y ω) ⁻¹' A) ≤ P.real (X ⁻¹' A) + P.real {ω | Y ω ≠ 0} := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    by_cases h : Y ω = 0
    · exact Or.inl (by simpa [h] using hω)
    · exact Or.inr h
  have h2 : P.real (X ⁻¹' A) ≤ P.real ((fun ω ↦ X ω + Y ω) ⁻¹' A) + P.real {ω | Y ω ≠ 0} := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    by_cases h : Y ω = 0
    · exact Or.inl (by simpa [h] using hω)
    · exact Or.inr h
  rw [abs_le]
  constructor <;> linarith

/-! ### From the intensities to the laws -/

section Kernel

variable {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- The law of a Poisson process, whose intensity `μ` is finite on bounded sets, is the value at `μ`
of the Poisson kernel. -/
theorem map_eq_poissonKernel_of_isPoissonProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure S} {μ : Measure S} [hμ : μ.IsBoundedlyFinite] (hξ : IsPoissonProcess ξ μ P) :
    P.map ξ = poissonKernel S μ := by
  have hκ := (isPoissonKernel_poissonKernel (S := S)).1
  have := hκ.isMarkovKernel
  have h := (identDistrib_of_isPoissonProcess hξ (hκ.isPoissonProcess μ hμ)).map_eq
  rwa [Measure.map_id'] at h

/-- Adding a finite measure `ρ` to the finite intensity `μ` moves the Poisson law by at most
`2 ρ(S)`. -/
private lemma etvDist_poissonKernel_add_le (μ ρ : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ρ] :
    etvDist (poissonKernel S (μ + ρ)) (poissonKernel S μ) ≤ 2 * ρ Set.univ := by
  have hκ := (isPoissonKernel_poissonKernel (S := S)).1
  have := hκ.isMarkovKernel
  have h1 := hκ.isPoissonProcess μ inferInstance
  have h2 := hκ.isPoissonProcess ρ inferInstance
  let Q := (poissonKernel S μ).prod (poissonKernel S ρ)
  have hX : IsPoissonProcess (fun p : Measure S × Measure S ↦ p.1) μ Q :=
    Kallenberg.Internal.InfinitelyDivisible.IsPoissonProcess.comp_measurePreserving (η := fun ρ : Measure S ↦ ρ) (f := Prod.fst)
      measurePreserving_fst h1
  have hY : IsPoissonProcess (fun p : Measure S × Measure S ↦ p.2) ρ Q :=
    Kallenberg.Internal.InfinitelyDivisible.IsPoissonProcess.comp_measurePreserving (η := fun ρ : Measure S ↦ ρ) (f := Prod.snd)
      measurePreserving_snd h2
  have hind : IndepFun (fun p : Measure S × Measure S ↦ p.1) (fun p ↦ p.2) Q :=
    indepFun_prod measurable_id measurable_id
  rw [← map_eq_poissonKernel_of_isPoissonProcess (Kallenberg.Internal.PointProcesses.isPoissonProcess_add hX hY hind),
    ← map_eq_poissonKernel_of_isPoissonProcess hX]
  refine (etvDist_map_add_le measurable_fst measurable_snd).trans ?_
  gcongr
  calc Q {p | p.2 ≠ 0} = Q {p | 0 < p.2 Set.univ} := by simp [pos_iff_ne_zero]
    _ = ENNReal.oneSubExpNeg (ρ Set.univ) := Kallenberg.Internal.PointProcesses.measure_poisson_pos hY .univ
    _ ≤ ρ Set.univ := Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_self _

/-- Step for [kallenberg2021], Theorem 23.22: for finite intensities, the total variation distance
of two Poisson laws is at most twice the distance of the intensities. -/
theorem etvDist_poissonKernel_le (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    etvDist (poissonKernel S μ) (poissonKernel S ν) ≤ 2 * etvDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hsm := hs.measurableSet
  have hμ : μ.restrict s + ν.restrict sᶜ + (μ.restrict sᶜ - ν.restrict sᶜ) = μ := by
    rw [add_assoc, add_comm (ν.restrict sᶜ), Measure.sub_add_cancel_of_le hs.ge_on_compl, Measure.restrict_add_restrict_compl hsm]
  have hν : μ.restrict s + ν.restrict sᶜ + (ν.restrict s - μ.restrict s) = ν := by
    rw [add_right_comm, add_comm (μ.restrict s), Measure.sub_add_cancel_of_le hs.le_on, Measure.restrict_add_restrict_compl hsm]
  have h1 := etvDist_poissonKernel_add_le (μ.restrict s + ν.restrict sᶜ) (μ.restrict sᶜ - ν.restrict sᶜ)
  have h2 := etvDist_poissonKernel_add_le (μ.restrict s + ν.restrict sᶜ) (ν.restrict s - μ.restrict s)
  rw [hμ, Measure.sub_apply .univ hs.ge_on_compl, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h1
  rw [hν, Measure.sub_apply .univ hs.le_on, Measure.restrict_apply_univ, Measure.restrict_apply_univ, etvDist_comm] at h2
  rw [hs.etvDist_eq, mul_add, add_comm]
  exact (etvDist_triangle _ _ _).trans (add_le_add h1 h2)

end Kernel

/-! ### From the laws to the intensities -/

/-- The void probability `P(ξ B = 0) = e^{-μ B}` of a Poisson process, for `μ B < ∞`. -/
theorem measureReal_eq_zero_of_isPoissonProcess {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {P : Measure Ω}
    {ξ : Ω → Measure S} {μ : Measure S} (hξ : IsPoissonProcess ξ μ P) {B : Set S} (hB : MeasurableSet B) (hfin : μ B ≠ ∞) :
    P.real {ω | ξ ω B = 0} = Real.exp (-μ.real B) := by
  have h := hξ.hasLaw_apply B hB hfin
  have h0 : P.real ((fun ω ↦ ξ ω B) ⁻¹' {0}) = _ := (map_measureReal_apply_of_aemeasurable h.aemeasurable (measurableSet_singleton 0)).symm
  rw [h.map_eq, map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton 0)] at h0
  have h1 : (fun n : ℕ ↦ (n : ℝ≥0∞)) ⁻¹' {0} = {0} := by ext n; simp
  rw [h1] at h0
  refine h0.trans ?_
  rw [Measure.real, poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]
  simp [Measure.real, ENNReal.coe_toNNReal_eq_toReal]

/-- The logarithm is Lipschitz away from `0`: a bound on `|x - y|` from one on `|e^{-x} - e^{-y}|`.
-/
private lemma abs_sub_le_of_abs_exp_sub_le {x y c d : ℝ} (hc : 0 < c) (hy : c ≤ Real.exp (-y))
    (h : |Real.exp (-x) - Real.exp (-y)| ≤ d) (hd : d ≤ c / 2) : |x - y| ≤ 2 / c * d := by
  have hx : c / 2 ≤ Real.exp (-x) := by linarith [(abs_le.1 h).1]
  have key : ∀ u v : ℝ, c / 2 ≤ Real.exp (-u) → Real.exp (-v) - Real.exp (-u) ≤ d → 0 ≤ d → u - v ≤ 2 / c * d := by
    intro u v hu huv hd0
    rcases le_total (u - v) 0 with h0 | h0
    · exact h0.trans (by positivity)
    have h1 : (u - v + 1) * Real.exp (-u) ≤ Real.exp (-v) := by
      calc (u - v + 1) * Real.exp (-u) ≤ Real.exp (u - v) * Real.exp (-u) := by gcongr; exact Real.add_one_le_exp _
        _ = Real.exp (-v) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : (u - v) * (c / 2) ≤ d := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hd0 : 0 ≤ d := (abs_nonneg _).trans h
  rw [abs_le] at h ⊢
  have h1 := key x y hx (by linarith) hd0
  have h2 := key y x (by linarith) (by linarith) hd0
  constructor <;> linarith

/-- Step for [kallenberg2021], Theorem 23.22: if the laws of two Poisson processes with finite
intensities `μ`, `ν` are at a distance `d ≤ e^{-ν(S)} / 2`, then the intensities are at a distance
at most `4 e^{ν(S)} d`. -/
theorem tvDist_le_of_isPoissonProcess {Ω Ω' S : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} [MeasurableSpace S]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ : Ω → Measure S} {ζ : Ω' → Measure S}
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hξ : IsPoissonProcess ξ μ P) (hζ : IsPoissonProcess ζ ν P')
    (hd : tvDist (P.map ξ) (P'.map ζ) ≤ Real.exp (-ν.real Set.univ) / 2) :
    tvDist μ ν ≤ 4 / Real.exp (-ν.real Set.univ) * tvDist (P.map ξ) (P'.map ζ) := by
  have key : ∀ C, MeasurableSet C →
      |μ.real C - ν.real C| ≤ 2 / Real.exp (-ν.real Set.univ) * tvDist (P.map ξ) (P'.map ζ) := by
    intro C hC
    refine abs_sub_le_of_abs_exp_sub_le (Real.exp_pos _) ?_ ?_ hd
    · exact Real.exp_le_exp.2 (neg_le_neg (measureReal_mono (Set.subset_univ C)))
    · have hA : MeasurableSet {ρ : Measure S | ρ C = 0} := Measure.measurable_coe hC (measurableSet_singleton 0)
      have h := abs_measureReal_sub_le_tvDist (P.map ξ) (P'.map ζ) hA
      rw [map_measureReal_apply hξ.measurable hA, map_measureReal_apply hζ.measurable hA] at h
      rw [← measureReal_eq_zero_of_isPoissonProcess hξ hC (measure_ne_top _ _),
        ← measureReal_eq_zero_of_isPoissonProcess hζ hC (measure_ne_top _ _)]
      exact h
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have h1 := (abs_le.1 (key s hs.measurableSet)).1
  have h2 := (abs_le.1 (key sᶜ hs.measurableSet.compl)).2
  have h3 : 4 / Real.exp (-ν.real Set.univ) * tvDist (P.map ξ) (P'.map ζ) =
      2 * (2 / Real.exp (-ν.real Set.univ) * tvDist (P.map ξ) (P'.map ζ)) := by ring
  rw [hs.tvDist_eq, h3]
  linarith

/-! ### The equivalence -/

section Equivalence

variable {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- A Cox process directed by a constant measure is a Poisson process, and the measure is finite on
bounded sets. -/
theorem isBoundedlyFinite_and_isPoissonProcess_of_isCoxProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure S} {μ : Measure S} (hξ : IsCoxProcess ξ (fun _ ↦ μ) P) :
    μ.IsBoundedlyFinite ∧ IsPoissonProcess ξ μ P := by
  obtain ⟨_, hμ⟩ := hξ.directing.ae_isBoundedlyFinite.exists
  exact ⟨hμ, isCoxProcess_const_iff.1 hξ⟩

/-- [kallenberg2021], Theorem 23.22, second part: if the directing measures `ν, μ_1, μ_2, …` are not
random, that is, for Poisson processes, the local convergence in total variation of the intensities
is equivalent to that of the laws. -/
theorem tendstoLocallyInTotalVariation_iff_tendstoInLawLocalTotalVariation_of_isCoxProcess {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S} {μ : ℕ → Measure S} {ν : Measure S}
    (hξ : ∀ n, IsCoxProcess (ξ n) (fun _ ↦ μ n) (P n)) (hζ : IsCoxProcess ζ (fun _ ↦ ν) P') :
    Measure.TendstoLocallyInTotalVariation μ atTop ν ↔ TendstoInLawLocalTotalVariation ξ atTop ζ P P' := by
  refine forall₃_congr fun B hB hBb ↦ ?_
  have hfin : ∀ {ρ : Measure S}, ρ.IsBoundedlyFinite → IsFiniteMeasure (ρ.restrict B) := fun h ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact h.measure_lt_top_of_isBounded hBb⟩
  have hμf : ∀ n, IsFiniteMeasure ((μ n).restrict B) := fun n ↦
    hfin (isBoundedlyFinite_and_isPoissonProcess_of_isCoxProcess (hξ n)).1
  have hνf : IsFiniteMeasure (ν.restrict B) := hfin (isBoundedlyFinite_and_isPoissonProcess_of_isCoxProcess hζ).1
  have hX : ∀ n, IsPoissonProcess (fun ω ↦ (ξ n ω).restrict B) ((μ n).restrict B) (P n) := fun n ↦
    Kallenberg.Internal.PointProcesses.isPoissonProcess_restrict (isBoundedlyFinite_and_isPoissonProcess_of_isCoxProcess (hξ n)).2 hB
  have hZ : IsPoissonProcess (fun ω ↦ (ζ ω).restrict B) (ν.restrict B) P' :=
    Kallenberg.Internal.PointProcesses.isPoissonProcess_restrict (isBoundedlyFinite_and_isPoissonProcess_of_isCoxProcess hζ).2 hB
  unfold TendstoInLawTotalVariation
  constructor
  · intro h
    have h2 : Tendsto (fun n ↦ 2 * etvDist ((μ n).restrict B) (ν.restrict B)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ∞))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le) fun n ↦ ?_
    dsimp only
    rw [map_eq_poissonKernel_of_isPoissonProcess (hX n), map_eq_poissonKernel_of_isPoissonProcess hZ]
    exact etvDist_poissonKernel_le _ _
  · intro h
    have hd : Tendsto (fun n ↦ tvDist ((P n).map fun ω ↦ (ξ n ω).restrict B) (P'.map fun ω ↦ (ζ ω).restrict B)) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    have hb := hd.const_mul (4 / Real.exp (-(ν.restrict B).real Set.univ))
    rw [mul_zero] at hb
    have hev := hd.eventually_le_const (half_pos (Real.exp_pos (-(ν.restrict B).real Set.univ)))
    have ht : Tendsto (fun n ↦ tvDist ((μ n).restrict B) (ν.restrict B)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb (Eventually.of_forall fun _ ↦ tvDist_nonneg)
        (hev.mono fun n hn ↦ tvDist_le_of_isPoissonProcess (hX n) hZ hn)
    simpa only [ofReal_tvDist, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht

end Equivalence

end Kallenberg.Internal.VagueConvergence
