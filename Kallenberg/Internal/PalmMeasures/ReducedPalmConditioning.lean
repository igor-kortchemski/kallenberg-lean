/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.StandardBorelMeasureSpace
public import Kallenberg.Internal.PalmMeasures.PalmCompleteDeletion
public import Kallenberg.Internal.Measure.InvariantDisintegration
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-! # Inner conditioning by reduced Palm kernels

Proof of Corollary 31.20 of [kallenberg2021], stated in `Kallenberg.PalmMeasures.GibbsKernels`.

* `ae_eq_cond_of_restrict_compProd_eq`: the disintegration of a restricted composition product is
  obtained by conditioning the kernel.
* `ae_condDistrib_eq_cond_reducedPalmKernel`: inner conditioning. The first point is applied to the
  complete deletion of the points in a bounded set. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### Disintegration of a restricted composition product -/

section Disintegration

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- If the restriction of `ν ⊗ Q` to a rectangle `D × E` is `L ⊗ K`, with a finite measure `L` and a
Markov kernel `K`, then for `L`-almost every `a` the mass `Q a E` is finite and not `0`, and `K a`
is the conditional measure `Q a (· | E)`. -/
theorem ae_eq_cond_of_restrict_compProd_eq [MeasurableSpace.CountableOrCountablyGenerated α β] {ν L : Measure α} [SigmaFinite ν]
    [IsFiniteMeasure L] {Q K : Kernel α β} [IsSFiniteKernel Q] [IsMarkovKernel K] {D : Set α} {E : Set β} (hD : MeasurableSet D)
    (hE : MeasurableSet E) (h : (ν ⊗ₘ Q).restrict (D ×ˢ E) = L ⊗ₘ K) :
    ∀ᵐ a ∂L, Q a E ≠ 0 ∧ Q a E ≠ ∞ ∧ K a = (Q a)[|E] := by
  have hc : Measurable fun a ↦ Q a E := Q.measurable_coe hE
  have hprod : ν.restrict D ⊗ₘ Q.restrict hE = L ⊗ₘ K := (restrict_prod_compProd hD hE).symm.trans h
  have hL : L = (ν.restrict D).withDensity fun a ↦ Q a E := by
    ext A hA
    have h₁ : (L ⊗ₘ K) (A ×ˢ Set.univ) = L A := by
      rw [Measure.compProd_apply_prod hA MeasurableSet.univ]
      simp
    rw [← h₁, ← hprod, Measure.compProd_apply_prod hA MeasurableSet.univ, withDensity_apply _ hA]
    simp [Kernel.restrict_apply]
  have htop : ∀ᵐ a ∂(ν.restrict D), Q a E < ∞ := by
    refine ae_lt_top hc ?_
    have h₁ : L Set.univ = ∫⁻ a, Q a E ∂(ν.restrict D) := by
      conv_lhs => rw [hL]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← h₁]
    exact measure_ne_top L _
  let c : α → ℝ≥0 := fun a ↦ (Q a E).toNNReal
  have hcm : Measurable c := hc.ennreal_toNNReal
  have hcu : Measurable (Function.uncurry fun (a : α) (_ : β) ↦ (c a : ℝ≥0∞)) := (measurable_coe_nnreal_ennreal.comp hcm).comp measurable_fst
  have hL' : L = (ν.restrict D).withDensity fun a ↦ (c a : ℝ≥0∞) := by
    rw [hL]
    exact withDensity_congr_ae (htop.mono fun a ha ↦ (ENNReal.coe_toNNReal ha.ne).symm)
  have hs : IsSFiniteKernel (K.withDensity fun a _ ↦ (c a : ℝ≥0∞)) := Kernel.IsSFiniteKernel.withDensity K fun _ _ ↦ ENNReal.coe_ne_top
  have heq : ν.restrict D ⊗ₘ (K.withDensity fun a _ ↦ (c a : ℝ≥0∞)) = ν.restrict D ⊗ₘ Q.restrict hE := by
    rw [hprod, Measure.compProd_withDensity hcu, hL']
    exact (Measure.withDensity_compProd (measurable_coe_nnreal_ennreal.comp hcm)).symm
  have hae := Internal.Measure.ae_eq_of_compProd_eq_of_isSFiniteKernel heq
  rw [hL, ae_withDensity_iff hc]
  filter_upwards [hae, htop] with a ha hat h0
  refine ⟨h0, hat.ne, ?_⟩
  rw [Kernel.withDensity_apply _ hcu, withDensity_const, Kernel.restrict_apply, ENNReal.coe_toNNReal hat.ne] at ha
  rw [ProbabilityTheory.cond, ← ha, smul_smul, ENNReal.inv_mul_cancel h0 hat.ne, one_smul]

end Disintegration

/-! ### Inner conditioning -/

section Inner

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
  [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}

/-- [kallenberg2021], Corollary 31.20, inner conditioning: for a point process `ξ` with reduced Palm
kernel `Q`, and a bounded measurable set `B`, almost surely `0 < Q_{1_B ξ}{μ B = 0} < ∞`, and the
conditional law of `1_{Bᶜ} ξ` given `1_B ξ` is `Q_{1_B ξ}(· | μ B = 0)`. The kernel `κ` is any
version of this conditional law. -/
theorem ae_condDistrib_eq_cond_reducedPalmKernel (hξ : IsPointProcess ξ P)
    {Q : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)} {ν : Measure (BoundedlyFiniteMeasure S)}
    (hQ : IsReducedPalmKernel Q ν ξ P) {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict Bᶜ).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict B) κ P) :
    ∀ᵐ ω ∂P, Q ((ξ ω).restrict B).boundedlyFiniteVersion {μ | (μ : Measure S) B = 0} ≠ 0 ∧
      Q ((ξ ω).restrict B).boundedlyFiniteVersion {μ | (μ : Measure S) B = 0} ≠ ∞ ∧
      κ ((ξ ω).restrict B) = (Q ((ξ ω).restrict B).boundedlyFiniteVersion)[|{μ | (μ : Measure S) B = 0}] := by
  have := hQ.sigmaFinite
  have := hQ.isSFiniteKernel
  have hborel : StandardBorelSpace (BoundedlyFiniteMeasure S) := standardBorelSpace_boundedlyFiniteMeasure
  have hcoe : ∀ᵐ ω ∂P, (((ξ ω).restrict B).boundedlyFiniteVersion : Measure S) = (ξ ω).restrict B := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    exact Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite inferInstance
  have hrect := restrict_compoundCampbellMeasure_eq_map_restrict_restrict_compl hξ hB hBb
  rw [hQ.compoundCampbellMeasure_eq, map_restrict_prodMk_eq_compProd hξ.toIsRandomMeasure hB hB.compl hκ] at hrect
  have hae := ae_of_ae_map (measurable_boundedlyFiniteVersion_restrict hξ.measurable hB).aemeasurable
    (ae_eq_cond_of_restrict_compProd_eq (measurableSet_apply_eq_zero hB.compl) (measurableSet_apply_eq_zero hB) hrect)
  filter_upwards [hae, hcoe] with ω hω hc
  refine ⟨hω.1, hω.2.1, ?_⟩
  rw [← hω.2.2, Kernel.comap_apply, hc]

end Inner

end Kallenberg.Internal.PalmMeasures
