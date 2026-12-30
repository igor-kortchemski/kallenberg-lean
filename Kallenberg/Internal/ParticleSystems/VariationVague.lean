/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsNullArrays
import Kallenberg.Internal.PointProcesses.ExpNeg
import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
import Kallenberg.Internal.InfinitelyDivisible.LevyIto
import Kallenberg.Internal.ErgodicTheory.AbstractMeanErgodicTheorem
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-! # Auxiliary results: Local variation transfers vague limits

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ArrayLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.ParticleSystems

namespace VariationVague

/-- The Laplace functional of a random measure at a test function supported in `B` depends only on
the restriction of the random measure to `B`. -/
private lemma integral_expNeg_lintegral_eq_integral_map {S : Type*} [MeasurableSpace S]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → Measure S}
    (hξ : Measurable ξ) {B : Set S} (hB : MeasurableSet B) {f : S → ℝ≥0}
    (hf_meas : Measurable fun s : S ↦ (f s : ℝ≥0∞)) (hf_supp : Function.support f ⊆ B) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ μ, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂μ) ∂(P.map fun ω ↦ (ξ ω).restrict B) := by
  have hrestrict : ∀ ω, (∫⁻ s, (f s : ℝ≥0∞) ∂(ξ ω).restrict B) = ∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω := fun ω ↦ by
    refine setLIntegral_eq_of_support_subset ?_
    intro x hx
    exact hf_supp fun hfx ↦ hx (by simp [hfx])
  have h1 : ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂(ξ ω).restrict B) ∂P := by
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [hrestrict ω])
  have hΦ_meas : Measurable fun μ : Measure S ↦ ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂μ) :=
    Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral hf_meas)
  have hφ : AEMeasurable (fun ω ↦ (ξ ω).restrict B) P :=
    ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB).comp hξ).aemeasurable
  exact h1.trans (integral_map hφ hΦ_meas.aestronglyMeasurable).symm

/-- The difference of the Laplace functionals of `ξ` and `η` at a test function tends to zero along
a subsequence, under local convergence in total variation. -/
private lemma tendsto_integral_expNeg_sub_of_equivInLawLocalTotalVariation
    {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)}
    {P' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)]
    {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω' n → Measure S}
    (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hη : ∀ n, IsRandomMeasure (η n) (P' n))
    (h : EquivInLawLocalTotalVariation ξ η atTop P P')
    {k : ℕ → ℕ} (hk : StrictMono k) {f : S → ℝ≥0} (hf : IsVagueTestFunction f) :
    Tendsto (fun n ↦
      (∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ (k n) ω) ∂P (k n)) -
        (∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η (k n) ω) ∂P' (k n)))
      atTop (𝓝 0) := by
  let B : Set S := Function.support f
  let A : ℕ → ℝ := fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ (k n) ω) ∂P (k n)
  let Bn : ℕ → ℝ := fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η (k n) ω) ∂P' (k n)
  let α : ℕ → Measure (Measure S) := fun n ↦ (P (k n)).map fun ω ↦ (ξ (k n) ω).restrict B
  let β : ℕ → Measure (Measure S) := fun n ↦ (P' (k n)).map fun ω ↦ (η (k n) ω).restrict B
  let Φ : Measure S → ℝ := fun μ ↦ ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂μ)
  have hB_meas : MeasurableSet B := by
    have hopen : IsOpen B := by
      have hpre : B = f ⁻¹' ({0}ᶜ : Set ℝ≥0) := by
        ext x
        simp [B, Function.mem_support]
      rw [hpre]
      exact isOpen_compl_singleton.preimage hf.continuous
    exact hopen.measurableSet
  have hf_meas : Measurable fun s : S ↦ (f s : ℝ≥0∞) :=
    hf.continuous.measurable.coe_nnreal_ennreal
  have hΦ_meas : Measurable Φ :=
    Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral hf_meas)
  have hΦ_bound : ∀ μ : Measure S, |Φ μ| ≤ 1 := fun μ ↦ by
    rw [abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
    exact Kallenberg.Internal.PointProcesses.expNeg_le_one _
  have hle : ∀ n, ‖A n - Bn n‖ₑ ≤ (2 : ℝ≥0∞) * etvDist (α n) (β n) := by
    intro n
    have hA : A n = ∫ μ, Φ μ ∂(α n) :=
      integral_expNeg_lintegral_eq_integral_map (hξ (k n)).measurable hB_meas hf_meas subset_rfl
    have hBn : Bn n = ∫ μ, Φ μ ∂(β n) :=
      integral_expNeg_lintegral_eq_integral_map (hη (k n)).measurable hB_meas hf_meas subset_rfl
    rw [hA, hBn]
    have h := Kallenberg.Internal.ErgodicTheory.enorm_integral_sub_integral_le_mul_etvDist (α n) (β n) hΦ_meas hΦ_bound
    simpa using h
  have hTV : Tendsto (fun n ↦ etvDist (α n) (β n)) atTop (𝓝 0) :=
    (h B hB_meas hf.isBounded_support).comp hk.tendsto_atTop
  have hbound_lim : Tendsto (fun n ↦ (2 : ℝ≥0∞) * etvDist (α n) (β n)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hTV (a := (2 : ℝ≥0∞)) (Or.inr (by simp))
    simpa using h
  have h_enorm : Tendsto (fun n ↦ ‖A n - Bn n‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_lim
      (fun _ ↦ bot_le) hle
  have h_toReal : Tendsto (fun n ↦ (‖A n - Bn n‖ₑ).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (f := fun n ↦ ‖A n - Bn n‖ₑ) (fun _ ↦ enorm_ne_top)).2 h_enorm
  have h_dist : Tendsto (fun n ↦ dist (A n) (Bn n)) atTop (𝓝 0) := by
    simpa only [toReal_enorm, Real.norm_eq_abs, Real.dist_eq] using h_toReal
  exact (tendsto_iff_dist_tendsto_zero.2 (by simpa [Real.dist_eq] using h_dist))

/-- A direction of the equivalence `∼` for the vague topology from local convergence in total
variation: if `ξ` converges vaguely in law to `ρ`, then so does `η`. -/
private lemma tendstoInLawVague_of_equivInLawLocalTotalVariation_aux
    {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)}
    {P' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)]
    {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω' n → Measure S}
    (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hη : ∀ n, IsRandomMeasure (η n) (P' n))
    (h : EquivInLawLocalTotalVariation ξ η atTop P P')
    {k : ℕ → ℕ} (hk : StrictMono k) {ρ : Measure (Measure S)} (hρ : IsProbabilityMeasure ρ)
    (hρfin : ∀ᵐ μ ∂ρ, μ.IsBoundedlyFinite)
    (hξlim : TendstoInLawVague (fun n ↦ ξ (k n)) atTop (fun μ : Measure S ↦ μ) (fun n ↦ P (k n)) ρ) :
    TendstoInLawVague (fun n ↦ η (k n)) atTop (fun μ : Measure S ↦ μ) (fun n ↦ P' (k n)) ρ := by
  have : IsProbabilityMeasure ρ := hρ
  have hρ_rm : IsRandomMeasure (fun μ : Measure S ↦ μ) ρ := ⟨measurable_id, hρfin⟩
  refine Kallenberg.Internal.VagueConvergence.tendstoInLawVague_of_laplace (fun n ↦ hη (k n)) hρ_rm (c := 1) one_pos ?_
  intro f hf _
  have hdiff := tendsto_integral_expNeg_sub_of_equivInLawLocalTotalVariation hξ hη h hk hf
  have hA : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ (k n) ω) ∂P (k n)) atTop
      (𝓝 (∫ μ, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂μ) ∂ρ)) := by
    have hlin : TendstoInLaw (fun n ω ↦ ∫⁻ s, (f s : ℝ≥0∞) ∂ξ (k n) ω) atTop
        (fun μ : Measure S ↦ ∫⁻ s, (f s : ℝ≥0∞) ∂μ) (fun n ↦ P (k n)) ρ :=
      Kallenberg.Internal.VagueConvergence.tendstoInLaw_lintegral_of_tendstoInLawVague (fun n ↦ hξ (k n)) hρ_rm hξlim hf
    exact Kallenberg.Internal.VagueConvergence.tendsto_integral_expNeg_of_tendstoInLaw hlin
  have hsub := hA.sub hdiff
  simpa [sub_sub_cancel] using hsub

/-- Check of `EquivInLawLocalTotalVariation`: for random measures, it implies the relation `∼` for
the vague topology. -/
theorem subseqEquivInLawVague_of_equivInLawLocalTotalVariation {S : Type*} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)}
    {P' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)] {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω' n → Measure S}
    (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hη : ∀ n, IsRandomMeasure (η n) (P' n))
    (h : EquivInLawLocalTotalVariation ξ η atTop P P') : SubseqEquivInLawVague ξ η P P' := by
  intro k hk ρ hρ hρfin
  have hsymm : EquivInLawLocalTotalVariation η ξ atTop P' P := fun B hB hBb ↦ by
    have hB' : Tendsto (fun i ↦ etvDist ((P i).map fun ω ↦ (ξ i ω).restrict B)
        ((P' i).map fun ω ↦ (η i ω).restrict B)) atTop (𝓝 0) := h B hB hBb
    change Tendsto (fun i ↦ etvDist ((P' i).map fun ω ↦ (η i ω).restrict B)
        ((P i).map fun ω ↦ (ξ i ω).restrict B)) atTop (𝓝 0)
    have hEq : (fun i ↦ etvDist ((P' i).map fun ω ↦ (η i ω).restrict B)
        ((P i).map fun ω ↦ (ξ i ω).restrict B)) =
        fun i ↦ etvDist ((P i).map fun ω ↦ (ξ i ω).restrict B)
        ((P' i).map fun ω ↦ (η i ω).restrict B) := by
      funext i
      exact etvDist_comm _ _
    rw [hEq]
    exact hB'
  constructor
  · intro hξlim
    exact tendstoInLawVague_of_equivInLawLocalTotalVariation_aux hξ hη h hk hρ hρfin hξlim
  · intro hηlim
    exact tendstoInLawVague_of_equivInLawLocalTotalVariation_aux hη hξ hsymm hk hρ hρfin hηlim

end VariationVague

/-- Check of `EquivInLawLocalTotalVariation`: for random measures, it implies the relation `∼` for
the vague topology. -/
theorem subseqEquivInLawVague_of_equivInLawLocalTotalVariation {S : Type*} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)}
    {P' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (P' n)] {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω' n → Measure S}
    (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hη : ∀ n, IsRandomMeasure (η n) (P' n))
    (h : EquivInLawLocalTotalVariation ξ η atTop P P') : SubseqEquivInLawVague ξ η P P' :=
  VariationVague.subseqEquivInLawVague_of_equivInLawLocalTotalVariation hξ hη h

end Kallenberg.Internal.ParticleSystems
