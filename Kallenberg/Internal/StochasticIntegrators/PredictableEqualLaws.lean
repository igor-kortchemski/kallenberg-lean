/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Equality of laws: exchangeable families and limits

These general lemmas are used for the increments of exchangeable processes and for the integrals of
predictable sets: an exchangeable family is exchangeable after an injective change of the indices,
convergence in probability of finite families, and equality of the laws of limits. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

open Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A family extracted from an exchangeable family by an injective map of the indices is
exchangeable. -/
theorem isExchangeable_comp_of_injective {Ω S ι κ : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace S] {X : ι → Ω → S} (h : IsExchangeable X P) {j : κ → ι}
    (hj : Function.Injective j) : IsExchangeable (fun i ↦ X (j i)) P := by
  classical
  rw [isExchangeable_iff_forall_perm] at h ⊢
  intro π
  have hσ (i : κ) : π.extendDomain (Equiv.ofInjective j hj) (j i) = j (π i) :=
    π.extendDomain_apply_image (Equiv.ofInjective j hj) i
  have hcomp := (h (π.extendDomain (Equiv.ofInjective j hj))).comp
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (j i) : Measurable fun (x : ι → S) (i : κ) ↦ x (j i))
  simpa only [Function.comp_def, hσ] using hcomp

/-- A finite family of random variables converges in probability if every coordinate converges. -/
theorem tendstoInMeasure_pi {Ω E ι κ : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [EDist E] [Fintype ι] {l : Filter κ}
    {F : κ → Ω → ι → E} {G : Ω → ι → E}
    (h : ∀ i, TendstoInMeasure P (fun k ω ↦ F k ω i) l (fun ω ↦ G ω i)) :
    TendstoInMeasure P F l G := by
  classical
  intro ε hε
  have hbad : ∀ k, P {ω | ε ≤ edist (F k ω) (G ω)} ≤
      ∑ i : ι, P {ω | ε ≤ edist (F k ω i) (G ω i)} := by
    intro k
    have hsub : {ω | ε ≤ edist (F k ω) (G ω)} ⊆
        ⋃ i : ι, {ω | ε ≤ edist (F k ω i) (G ω i)} := by
      intro ω hω
      rw [Set.mem_iUnion]
      have hmem : ε ≤ Finset.univ.sup (fun i : ι ↦ edist (F k ω i) (G ω i)) := by
        simpa [edist_pi_def] using hω
      obtain ⟨i, -, hi⟩ := (Finset.le_sup_iff (by simpa using hε)).mp hmem
      exact ⟨i, hi⟩
    calc
      P {ω | ε ≤ edist (F k ω) (G ω)} ≤ P (⋃ i : ι, {ω | ε ≤ edist (F k ω i) (G ω i)}) :=
        measure_mono hsub
      _ ≤ ∑ i : ι, P {ω | ε ≤ edist (F k ω i) (G ω i)} := measure_iUnion_fintype_le P _
  have hsum : Tendsto (fun k ↦ ∑ i : ι, P {ω | ε ≤ edist (F k ω i) (G ω i)}) l (𝓝 0) := by
    have ht := tendsto_finsetSum Finset.univ (fun i _ ↦ h i ε hε)
    simpa using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) hbad

/-- Two random variables with the same expectations of all bounded continuous real functions have
the same law. -/
theorem identDistrib_of_forall_boundedContinuous_integral_eq
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [HasOuterApproxClosed E] [BorelSpace E]
    [IsProbabilityMeasure P] {F G : Ω → E} (hF : AEMeasurable F P) (hG : AEMeasurable G P)
    (h : ∀ f : BoundedContinuousFunction E ℝ, (∫ ω, f (F ω) ∂P) = ∫ ω, f (G ω) ∂P) :
    IdentDistrib F G P P := by
  refine ⟨hF, hG, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map hF f.continuous.measurable.aestronglyMeasurable,
    integral_map hG f.continuous.measurable.aestronglyMeasurable]
  exact h f

/-- The limits in probability of two sequences with the same laws have the same law. -/
theorem identDistrib_of_tendstoInMeasure {Ω E : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [PseudoEMetricSpace E] [MeasurableSpace E]
    [HasOuterApproxClosed E] [BorelSpace E] {X Y : ℕ → Ω → E} {Z W : Ω → E}
    (hident : ∀ k, IdentDistrib (X k) (Y k) P P)
    (hX : TendstoInMeasure P X atTop Z) (hY : TendstoInMeasure P Y atTop W) :
    IdentDistrib Z W P P := by
  have hZm : AEMeasurable Z P := hX.aemeasurable fun k ↦ (hident k).aemeasurable_fst
  have hWm : AEMeasurable W P := hY.aemeasurable fun k ↦ (hident k).aemeasurable_snd
  have hXd : TendstoInDistribution X atTop Z (fun _ ↦ P) P :=
    hX.tendstoInDistribution fun k ↦ (hident k).aemeasurable_fst
  have hYd : TendstoInDistribution Y atTop W (fun _ ↦ P) P :=
    hY.tendstoInDistribution fun k ↦ (hident k).aemeasurable_snd
  refine identDistrib_of_forall_boundedContinuous_integral_eq hZm hWm fun f ↦ ?_
  have hXt := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun k ↦ (hident k).aemeasurable_fst) hZm).1 hXd f
  have hYt := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun k ↦ (hident k).aemeasurable_snd) hWm).1 hYd f
  have heq : (fun k ↦ ∫ ω, f (X k ω) ∂P) = (fun k ↦ ∫ ω, f (Y k ω) ∂P) := by
    funext k
    rw [← integral_map (hident k).aemeasurable_fst f.continuous.measurable.aestronglyMeasurable,
      ← integral_map (hident k).aemeasurable_snd f.continuous.measurable.aestronglyMeasurable,
      (hident k).map_eq]
  rw [← heq] at hYt
  exact tendsto_nhds_unique hXt hYt

/-- If `Z n` tends to `Zlim` almost surely and in law to `W`, then `Zlim` and `W` have the same law.
-/
theorem identDistrib_of_ae_tendsto_and_integral_tendsto
    [IsProbabilityMeasure P] {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [HasOuterApproxClosed E] [BorelSpace E]
    {Z : ℕ → Ω → E} {W Zlim : Ω → E}
    (hZ : ∀ n, Measurable (Z n)) (hW : Measurable W) (hZlim : Measurable Zlim)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (Zlim ω)))
    (hint : ∀ f : BoundedContinuousFunction E ℝ,
      Tendsto (fun n ↦ ∫ ω, f (Z n ω) ∂P) atTop (𝓝 (∫ ω, f (W ω) ∂P))) :
    IdentDistrib Zlim W P P := by
  have hdistZ := tendstoInDistribution_of_ae_tendsto
    (fun n ↦ (hZ n).aemeasurable) hZlim.aemeasurable hae
  have hdistW : TendstoInDistribution Z atTop W (fun _ ↦ P) P :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (hZ n).aemeasurable) hW.aemeasurable).2 hint
  have heq := tendsto_nhds_unique hdistZ.tendsto hdistW.tendsto
  exact ⟨hZlim.aemeasurable, hW.aemeasurable, congrArg Subtype.val heq⟩

end Kallenberg.Internal.StochasticIntegrators
