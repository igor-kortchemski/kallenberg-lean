/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
public import Kallenberg.Internal.ParticleSystems.CompoundLaws
public import Kallenberg.Internal.ParticleSystems.CompoundSum
public import Kallenberg.Internal.ParticleSystems.JumpCoupling
public import Kallenberg.Internal.ParticleSystems.LaplaceOrder
public import Kallenberg.Internal.ParticleSystems.ProductCoupling
public import Kallenberg.Internal.ParticleSystems.SingleHits
import Kallenberg.Internal.InfinitelyDivisible.LevyIto
import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
-- `import all` for the private `measurable_measure_sum`
import all Kallenberg.Internal.PointProcesses.AtomicMarkMeasure

/-! # Auxiliary results: Countable Poisson approximation in variation

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PoissonSuperpositions`.

On a bounded set `B`, the law of a countable sum of independent point processes is compared in total
variation with the law of a Poisson process (`RowVariation.window`). The terms with several points
in `B` are first removed, each remaining term is then coupled with the associated compound Poisson
process, and the sum of the latter is a Poisson process. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

open Kallenberg.Internal.PointProcesses

/-- A random measure whose Laplace functional is that of a Poisson process with finite intensity has
the law of this process. No bornology is needed. -/
private lemma map_eq_of_poissonLaplace {S Ω Ω' : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q] {Z : Ω → Measure S}
    {Y : Ω' → Measure S} {lam : Measure S} [IsFiniteMeasure lam] (hZ : Measurable Z) (hY : IsPoissonProcess Y lam Q)
    (h : ∀ f : S → ℝ≥0∞, Measurable f →
      (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂Z ω) ∂P) = ENNReal.expNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂lam)) :
    P.map Z = Q.map Y := by
  let bS : Bornology S := { cobounded := ⊥, le_cofinite := bot_le }
  have hbd (B : Set S) : Bornology.IsBounded B := by
    change Bᶜ ∈ (⊥ : Filter S)
    exact mem_bot
  have hloc : LocalizedSpace S := ⟨fun _ ↦ Set.univ, monotone_const, fun _ ↦ MeasurableSet.univ, fun _ ↦ hbd _,
    fun B _ ↦ ⟨0, Set.subset_univ B⟩⟩
  have hlam : lam.IsBoundedlyFinite := ⟨fun B _ ↦ measure_lt_top lam B⟩
  have hYr : IsRandomMeasure Y Q := ⟨hY.measurable, Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_of_isPoissonProcess hY⟩
  have hL (f : S → ℝ≥0) (hf : Measurable f) :
      (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂Y ω) ∂Q) = ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂Z ω) ∂P := by
    rw [CompoundLaws.poissonLaplace hY hf.coe_nnreal_ennreal, h _ hf.coe_nnreal_ennreal]
  have hZr : IsRandomMeasure Z P := LaplaceOrder.finite hYr hZ fun f hf _ ↦ (hL f hf).le
  exact (Kallenberg.Internal.PointProcesses.identDistrib_of_integral_expNeg_eq hYr hZr fun f hf _ ↦ hL f hf).map_eq.symm

/-- Let `X_j` be independent point processes, for `j` in a countable set, let `B` be a bounded
measurable set, and let `Y` be a Poisson process whose intensity `lam` is the sum of the mean
measures of the restrictions of `X_j` to `B` on `{X_j B = 1}`. If `lam` is finite and
`P {X_j B = 1} ≤ e` for all `j`, then the distance in total variation between the laws of the
restriction of `∑_j X_j` to `B` and of `Y` is at most `2 ∑_j P {X_j B > 1} + 2 e lam S`. -/
theorem RowVariation.window {S Ω Ω' J : Type*} [MeasurableSpace S] [Bornology S] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Countable J] {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q] {X : J → Ω → Measure S}
    (hx : ∀ j, IsPointProcess (X j) P) (hi : iIndepFun X P) {B : Set S} (hm : MeasurableSet B) (hb : Bornology.IsBounded B)
    {lam : Measure S} [IsFiniteMeasure lam]
    (he : lam = Measure.sum fun j ↦ P.bind (Kallenberg.Internal.ParticleSystems.SingleHits.hit B ∘ X j)) {Y : Ω' → Measure S}
    (hy : IsPoissonProcess Y lam Q) {e : ℝ≥0∞} (he' : ∀ j, P {ω | X j ω B = 1} ≤ e) :
    etvDist (P.map fun ω ↦ (Measure.sum fun j ↦ X j ω).restrict B) (Q.map Y) ≤
      2 * (∑' j, P {ω | 1 < X j ω B}) + 2 * (e * lam Set.univ) := by
  have hH (j : J) : Measurable (SingleHits.hit B ∘ X j) := (SingleHits.measurable_hit hm).comp (hx j).measurable
  have hsum : Measurable (fun x : J → Measure S ↦ Measure.sum x) :=
    measurable_measure_sum fun j ↦ measurable_pi_apply j
  -- first step: only the terms with one point in `B` are kept
  have h1 : etvDist (P.map fun ω ↦ (Measure.sum fun j ↦ X j ω).restrict B)
      (P.map fun ω ↦ Measure.sum fun j ↦ (SingleHits.hit B ∘ X j) ω) ≤ 2 * ∑' j, P {ω | 1 < X j ω B} := by
    simp_rw [Measure.restrict_sum _ hm]
    refine ProductCoupling.change (X := fun j ω ↦ (X j ω).restrict B) (Y := fun j ↦ SingleHits.hit B ∘ X j)
      (fun j ↦ (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hm).comp (hx j).measurable) hH
      (fun j ↦ {ω | 1 < X j ω B}) fun j ↦ ?_
    filter_upwards [(SingleHits.spec (hx j) hm hb).1] with ω hω hn
    exact (hω.2 (not_lt.1 hn)).symm
  -- second step: each term is coupled with the associated compound Poisson process
  have hL (j : J) : IsProbabilityMeasure (P.map (SingleHits.hit B ∘ X j)) :=
    (Measure.isProbabilityMeasure_map_iff (hH j).aemeasurable).2 inferInstance
  choose K R hK hKc hRL hRK hR using fun j ↦ JumpCoupling.common (P.map (SingleHits.hit B ∘ X j))
  have hiH : iIndepFun (fun j ↦ SingleHits.hit B ∘ X j) P := hi.comp _ fun _ ↦ SingleHits.measurable_hit hm
  have hlaw : (P.map fun ω ↦ Measure.sum fun j ↦ (SingleHits.hit B ∘ X j) ω) =
      (Measure.infinitePi fun j ↦ P.map (SingleHits.hit B ∘ X j)).map Measure.sum := by
    rw [← hiH.map_fun_eq_infinitePi_map hH, Measure.map_map hsum (measurable_pi_iff.2 hH)]
    rfl
  have hq : lam Set.univ = ∑' j, P {ω | X j ω B = 1} := by
    rw [he, Measure.sum_apply _ MeasurableSet.univ]
    exact tsum_congr fun j ↦ (SingleHits.spec (hx j) hm hb).2.2
  have h2 : etvDist (P.map fun ω ↦ Measure.sum fun j ↦ (SingleHits.hit B ∘ X j) ω)
      ((Measure.infinitePi K).map Measure.sum) ≤ 2 * (e * lam Set.univ) := by
    rw [hlaw]
    refine (ProductCoupling.bound _ K R hRL hRK).trans ?_
    rw [hq, ← ENNReal.tsum_mul_left (a := e)]
    gcongr with j
    refine (hR j).trans ?_
    rw [(SingleHits.chance (hx j) hm).1]
    gcongr
    exact he' j
  -- third step: the sum of the compound Poisson processes is a Poisson process with intensity `lam`
  have hc (j : J) : IsCompoundPoissonRandomMeasure (fun x : J → Measure S ↦ x j) (P.map (SingleHits.hit B ∘ X j))
      (Measure.infinitePi K) := by
    obtain ⟨Q₀, hQ₀, hpois, hmap⟩ := (hKc j).exists_isPoissonProcess
    refine ⟨measurable_pi_apply j, Q₀, hQ₀, hpois, (measurable_pi_apply j).aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_eval, ← hmap.map_eq, Measure.map_id']
  have hind : iIndepFun (fun (j : J) (x : J → Measure S) ↦ x j) (Measure.infinitePi K) :=
    iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  have h3 : (Measure.infinitePi K).map Measure.sum = Q.map Y := by
    refine map_eq_of_poissonLaplace hsum hy fun f hf ↦ ?_
    refine (CompoundSum.companion hH hc hind hf).trans (congrArg _ ?_)
    rw [he, lintegral_sum_measure]
    refine tsum_congr fun j ↦ ?_
    rw [Measure.lintegral_bind (f := fun s ↦ ENNReal.oneSubExpNeg (f s)) (hH j).aemeasurable
      (measurable_oneSubExpNeg.comp hf).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [(SingleHits.spec (hx j) hm hb).1] with ω hω
    exact SingleHits.linear hω.1 hf
  rw [← h3]
  exact (etvDist_triangle _ _ _).trans (add_le_add h1 h2)

section StrongPoisson

variable {S Ω : Type*} [MeasurableSpace S] [Bornology S] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : ℕ → Type*} [∀ n, Countable (ι n)] {ξ : (n : ℕ) → ι n → Ω → Measure S}

/-- [kallenberg2021], Lemma 30.4: here the space `S` is itself bounded, the point processes `ξ_{nj}`
form a null array on `S`, and each `η_n` is a Poisson process with intensity
`lam_n = ∑_j E (ξ_{nj}; ξ_{nj} S = 1)`. Suppose that `∑_j P {ξ_{nj} S > 1} → 0` and
`limsup_n lam_n S < ∞`. Then the laws of `∑_j ξ_{nj}` and `η_n` become close: their distance in
total variation tends to `0`. Each `η_n` may have its own probability space. -/
theorem equivInLawTotalVariation_sum_of_isPoissonProcess [BoundedSpace S] (hnull : IsNullRandomMeasureArray ξ P)
    (hξ : ∀ n j, IsPointProcess (ξ n j) P) {lam : ℕ → Measure S}
    (hlam : ∀ n, lam n = Measure.sum fun j ↦ (P.restrict {ω | ξ n j ω Set.univ = 1}).bind (ξ n j)) {Ω' : ℕ → Type*}
    {m' : ∀ n, MeasurableSpace (Ω' n)} {P' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)] {η : ∀ n, Ω' n → Measure S}
    (hη : ∀ n, IsPoissonProcess (η n) (lam n) (P' n)) (hmult : Tendsto (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω Set.univ}) atTop (𝓝 0))
    (hbdd : limsup (fun n ↦ lam n Set.univ) atTop < ∞) :
    EquivInLawTotalVariation (fun n ω ↦ Measure.sum fun j ↦ ξ n j ω) η atTop (fun _ ↦ P) P' := by
  have hb : Bornology.IsBounded (Set.univ : Set S) := Bornology.IsBounded.all _
  obtain ⟨M, hM, hMtop⟩ := exists_between hbdd
  have hlim : Tendsto (fun n ↦ 2 * (∑' j, P {ω | 1 < ξ n j ω Set.univ}) +
      2 * ((⨆ j, ∫⁻ ω, min (ξ n j ω Set.univ) 1 ∂P) * M)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := 2) hmult (Or.inr ENNReal.ofNat_ne_top)
    have h2 := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.mul_const (b := M)
      (hnull.tendsto_iSup_lintegral _ MeasurableSet.univ hb) (Or.inr hMtop.ne)) (Or.inr ENNReal.ofNat_ne_top)
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_lt_of_limsup_lt hM] with n hn
  have hfin : IsFiniteMeasure (lam n) := ⟨hn.trans hMtop⟩
  have he : lam n = Measure.sum fun j ↦ P.bind (SingleHits.hit Set.univ ∘ ξ n j) := by
    rw [hlam n]
    congr 1
    funext j
    rw [(SingleHits.spec (hξ n j) MeasurableSet.univ hb).2.1, Measure.restrict_univ]
  have hw := RowVariation.window (hξ n) (hnull.iIndepFun_row n) MeasurableSet.univ hb he (hη n)
    (e := ⨆ j, ∫⁻ ω, min (ξ n j ω Set.univ) 1 ∂P) fun j ↦
      (SingleHits.chance (hξ n j) MeasurableSet.univ).2.trans (le_iSup (fun j ↦ ∫⁻ ω, min (ξ n j ω Set.univ) 1 ∂P) j)
  simp_rw [Measure.restrict_univ] at hw
  refine hw.trans ?_
  gcongr

end StrongPoisson

end Kallenberg.Internal.ParticleSystems
