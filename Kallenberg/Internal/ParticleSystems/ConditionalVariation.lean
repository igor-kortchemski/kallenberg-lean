/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.ParticleSystems.TransformLaws
public import Kallenberg.ParticleSystems.PoissonSuperpositions
public import Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
public import Kallenberg.Internal.ParticleSystems.CemeteryMarks
public import Kallenberg.Internal.ParticleSystems.MassTightness
public import Kallenberg.Internal.ParticleSystems.RowVariation
public import Kallenberg.Internal.ParticleSystems.SingleHits
public import Kallenberg.Internal.VagueConvergence.LocalTotalVariation
import Kallenberg.Internal.Measure.TotalVariation
import Kallenberg.Internal.InfinitelyDivisible.LevyIto
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.Internal.PointProcesses.FixedSiteLaw
import Kallenberg.Internal.PointProcesses.PointMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.Instances.ENNReal.Lemmas
-- `import all` for the private `measurable_measure_sum`
import all Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
-- `import all` for the private `map_eq_comp_of_hasCondDistrib` and `map_restrict_poissonKernel_eq`
import all Kallenberg.Internal.VagueConvergence.LocalTotalVariation

/-! # Auxiliary results: Conditional Poisson approximation and averaging

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.DissipativeTransforms`.

On a bounded set `B`, the transform of a fixed point measure `μ` by a kernel `ν` with masses at most
`1` is compared in total variation with the Poisson process of intensity `μ ν`
(`ConditionalVariation.fixed`). The bound is then averaged over the law of the source, on the event
that the mass `μ ν B` is at most a constant (`ConditionalVariation.averaged`). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.ParticleSystems

variable {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
  {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- Poisson approximation for a fixed source: let `μ` be a point measure finite on bounded sets, and
`ν` a kernel with masses at most `1`. On a bounded measurable set `B` with `μ ν B < ∞`, the distance
in total variation between the law of the `ν`-transform of `μ` and the law of the Poisson process
with intensity `μ ν` is at most `2 (sup_t ν t B) (μ ν B)`. -/
theorem ConditionalVariation.fixed {ν : Kernel T S} (hν : ∀ t, ν t Set.univ ≤ 1) {μ : Measure T} (hf : μ.IsBoundedlyFinite)
    (hp : μ.IsPointMeasure) {B : Set S} (hm : MeasurableSet B) (hb : Bornology.IsBounded B) (ht : μ.bind ν B < ∞) :
    etvDist ((subMarkovTransformKernel ν μ).map fun ρ : Measure S ↦ ρ.restrict B) (poissonKernel S ((μ.bind ν).restrict B)) ≤
      2 * ((⨆ t, ν t B) * μ.bind ν B) := by
  obtain ⟨J, hJ, s, rfl⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hf hp
  obtain ⟨hQ, hX, hi, hmean, h01⟩ := CemeteryMarks.row hν s
  have hres := Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hm
  have hsum : Measurable fun y : J → S ⊕ Unit ↦ Measure.sum fun j ↦ CemeteryMarks.live (y j) :=
    Kallenberg.Internal.PointProcesses.measurable_measure_sum fun j ↦ CemeteryMarks.measurable_live.comp (measurable_pi_apply j)
  have hκ := (Kallenberg.isPoissonKernel_poissonKernel (S := S)).1
  have : IsMarkovKernel (poissonKernel S) := hκ.isMarkovKernel
  have hfin : IsFiniteMeasure (((Measure.sum fun j ↦ Measure.dirac (s j)).bind ν).restrict B) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  -- each mark has mass at most `1` on `B`, so that its single hit is its restriction to `B`
  have hhit (j : J) : (Measure.infinitePi fun j ↦ ν.withCemetery (s j)).bind
      (SingleHits.hit B ∘ fun y : J → S ⊕ Unit ↦ CemeteryMarks.live (y j)) = (ν (s j)).restrict B := by
    rw [← hmean j, Kallenberg.Internal.PointProcesses.restrict_bind_eq_bind_restrict (hX j).measurable hm]
    refine Measure.bind_congr_right ?_
    filter_upwards [(SingleHits.spec (hX j) hm hb).1] with y hy
    refine hy.2 ?_
    rcases h01 j y B hm with h | h <;> simp [h]
  have he : ((Measure.sum fun j ↦ Measure.dirac (s j)).bind ν).restrict B =
      Measure.sum fun j ↦ (Measure.infinitePi fun j ↦ ν.withCemetery (s j)).bind
        (SingleHits.hit B ∘ fun y : J → S ⊕ Unit ↦ CemeteryMarks.live (y j)) := by
    simp_rw [hhit]
    rw [Measure.bind_sum _ _ ν.measurable.aemeasurable, Measure.restrict_sum _ hm]
    simp_rw [Measure.dirac_bind ν.measurable]
  have hw := RowVariation.window hX hi hm hb he (hκ.isPoissonProcess _ inferInstance) (e := ⨆ t, ν t B) fun j ↦ by
    rw [← (SingleHits.spec (hX j) hm hb).2.2, hhit j, Measure.restrict_apply_univ]
    exact le_iSup (fun t ↦ ν t B) (s j)
  have h0 (j : J) : (Measure.infinitePi fun j ↦ ν.withCemetery (s j))
      {y : J → S ⊕ Unit | 1 < CemeteryMarks.live (y j) B} = 0 := by
    rw [show {y : J → S ⊕ Unit | 1 < CemeteryMarks.live (y j) B} = ∅ from ?_, measure_empty]
    refine Set.eq_empty_of_forall_notMem fun y hy ↦ ?_
    rcases h01 j y B hm with h | h
    · exact absurd (h ▸ hy : (1 : ℝ≥0∞) < 0) (by simp)
    · exact absurd (h ▸ hy : (1 : ℝ≥0∞) < 1) (lt_irrefl _)
  simp_rw [h0, tsum_zero, mul_zero, zero_add, Measure.map_id', Measure.restrict_apply_univ] at hw
  rw [CemeteryMarks.law hν s hf, Measure.map_map hres hsum]
  exact hw

/-- An inequality `f ≤ g + c` outside of an event `A`, for a function `f ≤ 1`, gives after
integration the error `c + P A`. -/
private lemma lintegral_le_add_of_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → ℝ≥0∞} {c : ℝ≥0∞} {A : Set Ω} (hA : MeasurableSet A) (hf : ∀ ω, f ω ≤ 1)
    (h : ∀ᵐ ω ∂P, ω ∉ A → f ω ≤ g ω + c) : ∫⁻ ω, f ω ∂P ≤ ∫⁻ ω, g ω ∂P + (c + P A) := by
  have hind : Measurable (A.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hA
  have hadd : Measurable fun ω ↦ c + A.indicator (1 : Ω → ℝ≥0∞) ω := measurable_const.add hind
  calc ∫⁻ ω, f ω ∂P ≤ ∫⁻ ω, g ω + (c + A.indicator 1 ω) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [h] with ω hω
        by_cases hωA : ω ∈ A
        · rw [Set.indicator_of_mem hωA]
          exact (hf ω).trans (le_add_left (le_add_left le_rfl))
        · rw [Set.indicator_of_notMem hωA, add_zero]
          exact hω hωA
    _ = ∫⁻ ω, g ω ∂P + (c + P A) := by
        rw [lintegral_add_right _ hadd,lintegral_add_right _ hind, lintegral_const,
          measure_univ, mul_one, lintegral_indicator_one hA]

/-- Poisson approximation for a random source: let `ξ` be a `ν`-transform of the point process `η`,
and `ζ` a Cox process directed by a random measure `θ` with the law of `η ν`. On a bounded
measurable set `B`, the distance in total variation between the laws of `ξ` and `ζ` is at most
`2 (2 (sup_t ν t B) R + P {η ν B > R})`, for every `R`. -/
theorem ConditionalVariation.averaged {Ω Ω' : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : Kernel T S} {ξ : Ω → Measure S} {η : Ω → Measure T}
    (hξ : IsSubMarkovTransform ξ η ν P) {ζ θ : Ω' → Measure S} (hζ : IsCoxProcess ζ θ P')
    (hθ : IdentDistrib θ (fun ω ↦ (η ω).bind ν) P' P) {B : Set S} (hm : MeasurableSet B) (hb : Bornology.IsBounded B) (R : ℝ≥0∞) :
    etvDist (P.map fun ω ↦ (ξ ω).restrict B) (P'.map fun ω ↦ (ζ ω).restrict B) ≤
      2 * (2 * ((⨆ t, ν t B) * R) + P {ω | R < (η ω).bind ν B}) := by
  have hres := Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hm
  have hD := MassTightness.director hξ
  have : IsMarkovKernel (subMarkovTransformKernel ν) := CemeteryMarks.markov hξ.apply_univ_le_one
  have : IsMarkovKernel (poissonKernel S) := (Kallenberg.isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  have : IsProbabilityMeasure (P.map fun ω ↦ (ξ ω).restrict B) :=
    (Measure.isProbabilityMeasure_map_iff (hres.comp hξ.target.measurable).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P'.map fun ω ↦ (ζ ω).restrict B) :=
    (Measure.isProbabilityMeasure_map_iff (hres.comp hζ.measurable).aemeasurable).2 inferInstance
  -- both laws are mixtures over the law of `η`
  have hlawξ {F : Set (Measure S)} (hF : MeasurableSet F) : P.map (fun ω ↦ (ξ ω).restrict B) F =
      ∫⁻ ω, (subMarkovTransformKernel ν (η ω)).map (fun ρ : Measure S ↦ ρ.restrict B) F ∂P := by
    rw [show (fun ω ↦ (ξ ω).restrict B) = (fun ρ : Measure S ↦ ρ.restrict B) ∘ ξ from rfl,
      ← Measure.map_map hres hξ.target.measurable, Measure.map_apply hres hF,
      Kallenberg.Internal.VagueConvergence.map_eq_comp_of_hasCondDistrib hξ.hasCondDistrib,
      Measure.bind_apply (hres hF) (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ (hres hF)) hξ.source.measurable]
    simp_rw [Measure.map_apply hres hF]
  have hlawζ {F : Set (Measure S)} (hF : MeasurableSet F) : P'.map (fun ω ↦ (ζ ω).restrict B) F =
      ∫⁻ ω, poissonKernel S (((η ω).bind ν).restrict B) F ∂P := by
    rw [show (fun ω ↦ (ζ ω).restrict B) = (fun ρ : Measure S ↦ ρ.restrict B) ∘ ζ from rfl,
      ← Measure.map_map hres hζ.measurable, Measure.map_apply hres hF,
      Kallenberg.Internal.VagueConvergence.map_eq_comp_of_hasCondDistrib hζ.hasCondDistrib, hθ.map_eq,
      Measure.bind_apply (hres hF) (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ (hres hF)) hD.measurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hD.ae_isBoundedlyFinite] with ω hω
    rw [← Kallenberg.Internal.VagueConvergence.map_restrict_poissonKernel_eq hm hω, Measure.map_apply hres hF]
  have hA : MeasurableSet {ω | R < (η ω).bind ν B} :=
    measurableSet_lt measurable_const ((Measure.measurable_coe hm).comp hD.measurable)
  have hprob (ω : Ω) : IsProbabilityMeasure
      ((subMarkovTransformKernel ν (η ω)).map fun ρ : Measure S ↦ ρ.restrict B) :=
    (Measure.isProbabilityMeasure_map_iff hres.aemeasurable).2 inferInstance
  have hdist : ∀ᵐ ω ∂P, ω ∉ {ω | R < (η ω).bind ν B} →
      etvDist ((subMarkovTransformKernel ν (η ω)).map fun ρ : Measure S ↦ ρ.restrict B)
        (poissonKernel S (((η ω).bind ν).restrict B)) ≤ 2 * ((⨆ t, ν t B) * R) := by
    filter_upwards [hξ.source.ae_isBoundedlyFinite, hξ.source.ae_isPointMeasure, hD.ae_isBoundedlyFinite] with ω h1 h2 h3 h4
    refine (ConditionalVariation.fixed hξ.apply_univ_le_one h1 h2 hm hb (h3.measure_lt_top_of_isBounded hb)).trans ?_
    gcongr
    exact not_lt.1 h4
  refine Kallenberg.Internal.Measure.etvDist_le_two_mul_of_forall_le (fun F hF ↦ ?_) fun F hF ↦ ?_
  · rw [hlawξ hF, hlawζ hF]
    refine lintegral_le_add_of_le hA (fun ω ↦ prob_le_one) ?_
    filter_upwards [hdist] with ω hω h
    exact (Kallenberg.Internal.Measure.apply_le_add_etvDist hF).trans (by gcongr; exact hω h)
  · rw [hlawξ hF, hlawζ hF]
    refine lintegral_le_add_of_le hA (fun ω ↦ prob_le_one) ?_
    filter_upwards [hdist] with ω hω h
    have hle := Kallenberg.Internal.Measure.apply_le_add_etvDist (μ := poissonKernel S (((η ω).bind ν).restrict B))
      (ν := (subMarkovTransformKernel ν (η ω)).map fun ρ : Measure S ↦ ρ.restrict B) hF
    rw [etvDist_comm] at hle
    exact hle.trans (by gcongr; exact hω h)

/-- [kallenberg2021], Lemma 30.6 (ii): let `ξ_n` be a `ν_n`-transform of the point process `η_n`,
for dissipative kernels `ν_n`, and `ζ_n` a Cox process directed by a random measure `θ_n` with the
law of `η_n ν_n`. If the masses of `(ξ_n)`, or those of `(ζ_n)`, are tight on the bounded measurable
sets, then for every such set `B` the distance in total variation between the laws of the
restrictions of `ξ_n` and `ζ_n` to `B` tends to `0`. Vague tightness implies this condition. -/
theorem ConditionalVariation.equivInLawLocalTotalVariation_of_isDissipativeAlong {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)}
    {P' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)] {ν : ℕ → Kernel T S} (hν : Kernel.IsDissipativeAlong ν atTop)
    {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω n → Measure T} (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) (P n))
    {ζ θ : ∀ n, Ω' n → Measure S} (hζ : ∀ n, IsCoxProcess (ζ n) (θ n) (P' n))
    (hθ : ∀ n, IdentDistrib (θ n) (fun ω ↦ (η n ω).bind (ν n)) (P' n) (P n))
    (htight : HasTightBoundedMasses ξ P ∨ HasTightBoundedMasses ζ P') : EquivInLawLocalTotalVariation ξ ζ atTop P P' := by
  have htfae := hasTightBoundedMasses_tfae_of_isSubMarkovTransform hξ hζ hθ
  have hD : HasTightBoundedMasses (fun n ω ↦ (η n ω).bind (ν n)) P :=
    htight.elim (htfae.out 1 3).1 (htfae.out 2 3).1
  intro B hm hb
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by simp)
  -- the level `R` is chosen first, by tightness, and then `n`, by dissipativity
  obtain ⟨R, hR⟩ := ((ENNReal.tendsto_nhds_zero.1 (hD B hm hb)) (ε / 4) hε4).exists
  have hlim : Tendsto (fun n ↦ 2 * ((⨆ t, ν n t B) * (R : ℝ≥0∞))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := 2)
      (ENNReal.Tendsto.mul_const (b := (R : ℝ≥0∞)) (hν B hm hb) (Or.inr ENNReal.coe_ne_top)) (Or.inr ENNReal.ofNat_ne_top)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hlim) (ε / 4) hε4] with n hn
  calc etvDist ((P n).map fun ω ↦ (ξ n ω).restrict B) ((P' n).map fun ω ↦ (ζ n ω).restrict B)
      ≤ 2 * (2 * ((⨆ t, ν n t B) * R) + P n {ω | (R : ℝ≥0∞) < (η n ω).bind (ν n) B}) :=
        ConditionalVariation.averaged (hξ n) (hζ n) (hθ n) hm hb R
    _ ≤ 2 * (ε / 4 + ε / 4) := by
        gcongr
        exact (le_iSup (fun i ↦ P i {ω | (R : ℝ≥0∞) < (η i ω).bind (ν i) B}) n).trans hR
    _ = ε := by
        rw [← two_mul, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
        exact ENNReal.mul_div_cancel (by simp) (by simp)

/-- [kallenberg2021], Lemma 30.6 (ii): let `ξ_n` be a `ν_n`-transform of the point process `η_n`,
for dissipative kernels `ν_n`, and `ζ_n` a Cox process directed by a random measure `θ_n` with the
law of `η_n ν_n`. If the masses of `(ξ_n)`, or those of `(ζ_n)`, are tight on the bounded measurable
sets, then for every such set `B` the distance in total variation between the laws of the
restrictions of `ξ_n` and `ζ_n` to `B` tends to `0`. Vague tightness implies this condition. -/
theorem equivInLawLocalTotalVariation_of_isDissipativeAlong {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)}
    {P' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)] {ν : ℕ → Kernel T S} (hν : Kernel.IsDissipativeAlong ν atTop)
    {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω n → Measure T} (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) (P n))
    {ζ θ : ∀ n, Ω' n → Measure S} (hζ : ∀ n, IsCoxProcess (ζ n) (θ n) (P' n))
    (hθ : ∀ n, IdentDistrib (θ n) (fun ω ↦ (η n ω).bind (ν n)) (P' n) (P n))
    (htight : HasTightBoundedMasses ξ P ∨ HasTightBoundedMasses ζ P') : EquivInLawLocalTotalVariation ξ ζ atTop P P' :=
  ConditionalVariation.equivInLawLocalTotalVariation_of_isDissipativeAlong hν hξ hζ hθ htight

end Kallenberg.Internal.ParticleSystems
