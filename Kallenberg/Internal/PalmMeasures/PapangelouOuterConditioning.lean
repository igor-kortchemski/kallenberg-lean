/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Measure.InvariantDisintegration
public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.GibbsKernelExistence
public import Kallenberg.Internal.PalmMeasures.GibbsKernelConditioning
public import Kallenberg.Internal.PalmMeasures.PapangelouGibbsRelation
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-! # The Papangelou kernel by outer conditioning

Proof of Corollary 31.16 (i) and (ii) of [kallenberg2021], stated in
`Kallenberg.PalmMeasures.GibbsKernels`.

The Papangelou kernel is the part of the Gibbs kernel on the measures of mass `1`, seen through the
embedding `s ↦ δ_s`. So the formula for the Gibbs kernel on a bounded set `B` gives the one for the
Papangelou kernel, and the division by the mass of `B` gives the conditional law of the only point
of `ξ` in `B`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
  [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {g : Kernel (BoundedlyFiniteMeasure S) S}

/-- Step for Corollary 31.16 of [kallenberg2021]: almost surely on `{ξ B = 0}`, the probability
`p = P(ξ B = 0 | 1_{Bᶜ} ξ)` is not `0` nor `∞`, and the image under `s ↦ δ_s` of the restriction to
`B` of the Papangelou kernel is the part on the measures of mass `1` of the conditional law of
`1_B ξ` given `1_{Bᶜ} ξ`, divided by `p`. -/
theorem ae_condVoidProb_ne_zero_and_map_restrict_papangelouKernel_eq (hξ : IsPointProcess ξ P) (hg : IsPapangelouKernel g ξ P) {B : Set S}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) κ P) :
    ∀ᵐ ω ∂P, ξ ω B = 0 → condVoidProb ξ B P ω ≠ 0 ∧ condVoidProb ξ B P ω ≠ ∞ ∧
      ((g (ξ ω).boundedlyFiniteVersion).restrict B).map (fun s ↦ (Measure.dirac s).boundedlyFiniteVersion) =
        (condVoidProb ξ B P ω)⁻¹ • (κ ((ξ ω).restrict Bᶜ)).restrict {μ | (μ : Measure S) Set.univ = 1} := by
  obtain ⟨G, hG⟩ := (exists_isGibbsKernel_and_ae_eq hξ).1
  have hD : MeasurableSet {μ : BoundedlyFiniteMeasure S | (μ : Measure S) Bᶜ = 0} := measurableSet_apply_eq_zero hB.compl
  have hpre : (fun s : S ↦ (Measure.dirac s).boundedlyFiniteVersion) ⁻¹' {μ | (μ : Measure S) Bᶜ = 0} = B := by
    ext s
    simp [Internal.VagueConvergence.coe_boundedlyFiniteVersion_dirac, Measure.dirac_apply' _ hB.compl]
  filter_upwards [(exists_isPapangelouKernel_and_restrict_gibbsKernel hξ).2 G g hG hg,
    ae_condVoidProb_ne_zero_and_restrict_gibbsKernel_eq hξ hG hB hBb hκ] with ω h1 h2 h0
  obtain ⟨hp0, hptop, h2⟩ := h2 h0
  refine ⟨hp0, hptop, ?_⟩
  have h3 := Measure.restrict_map (μ := g (ξ ω).boundedlyFiniteVersion) (measurable_boundedlyFiniteVersion_dirac (S := S)) hD
  rw [hpre] at h3
  rw [← h3, ← h1, Measure.restrict_comm hD, h2, Measure.restrict_smul]

/-- [kallenberg2021], Corollary 31.16 (i): almost surely on `{ξ B = 0}`, the restriction to `B` of
the Papangelou kernel is `E(1_B ξ; ξ B = 1 | 1_{Bᶜ} ξ) / P(ξ B = 0 | 1_{Bᶜ} ξ)`. The kernel `κ` is
any version of the conditional law of `1_B ξ` given `1_{Bᶜ} ξ`. -/
theorem ae_restrict_papangelouKernel_eq (hξ : IsPointProcess ξ P) (hg : IsPapangelouKernel g ξ P) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) κ P) :
    ∀ᵐ ω ∂P, ξ ω B = 0 → (g (ξ ω).boundedlyFiniteVersion).restrict B =
      (condVoidProb ξ B P ω)⁻¹ •
        ((κ ((ξ ω).restrict Bᶜ)).restrict {μ | (μ : Measure S) Set.univ = 1}).bind fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) := by
  have hc : Measurable fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) := measurable_toMeasure
  filter_upwards [ae_condVoidProb_ne_zero_and_map_restrict_papangelouKernel_eq hξ hg hB hBb hκ] with ω h h0
  rw [← Measure.bind_smul _ _ hc.aemeasurable, ← (h h0).2.2, Measure.bind_map measurable_boundedlyFiniteVersion_dirac.aemeasurable hc.aemeasurable]
  simp only [Internal.VagueConvergence.coe_boundedlyFiniteVersion_dirac]
  exact Measure.bind_dirac.symm

omit [IsProbabilityMeasure P] in
/-- Step for Corollary 31.16 of [kallenberg2021]: the joint law of `1_{Bᶜ} ξ` and of the only point
`τ` of `ξ` in `B`, on `{ξ B = 1}`, disintegrated by the part on the Dirac masses of a conditional
law `κ` of `1_B ξ` given `1_{Bᶜ} ξ`. -/
theorem map_restrict_prodMk_point_eq_compProd [IsFiniteMeasure P] (hξ : IsRandomMeasure ξ P) {B : Set S} (hB : MeasurableSet B) {τ : Ω → S}
    (hτ : Measurable τ) (hτB : ∀ᵐ ω ∂P, ξ ω B = 1 → (ξ ω).restrict B = Measure.dirac (τ ω))
    {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) κ P) :
    (P.restrict {ω | ξ ω B = 1}).map (fun ω ↦ ((ξ ω).restrict Bᶜ, τ ω)) =
      (P.map fun ω ↦ (ξ ω).restrict Bᶜ) ⊗ₘ κ.comapRight (measurableEmbedding_boundedlyFiniteVersion_dirac (S := S)) := by
  have hι := measurableEmbedding_boundedlyFiniteVersion_dirac (S := S)
  have hX : Measurable fun ω ↦ (ξ ω).restrict Bᶜ := (Internal.InfinitelyDivisible.measurable_restrict_measure hB.compl).comp hξ.measurable
  have hY := measurable_boundedlyFiniteVersion_restrict hξ.measurable hB
  have hidι := (MeasurableEmbedding.id : MeasurableEmbedding (id : Measure S → Measure S)).prodMap hι
  ext A hA
  have hA' := hidι.measurableSet_image' hA
  have h1 : ((P.map fun ω ↦ (ξ ω).restrict Bᶜ) ⊗ₘ κ.comapRight hι) A =
      ((P.map fun ω ↦ (ξ ω).restrict Bᶜ) ⊗ₘ κ) (Prod.map id (fun s ↦ (Measure.dirac s).boundedlyFiniteVersion) '' A) := by
    rw [Measure.compProd_apply hA, Measure.compProd_apply hA']
    refine lintegral_congr fun ν ↦ ?_
    rw [Kernel.comapRight_apply' _ _ _ (measurable_prodMk_left hA)]
    congr 1
    ext μ
    simp [Prod.ext_iff]
  rw [h1, ← hκ.map_eq, Measure.map_apply (hX.prodMk hY) hA', Measure.map_apply (hX.prodMk hτ) hA,
    Measure.restrict_apply ((hX.prodMk hτ) hA)]
  refine measure_congr ?_
  filter_upwards [hξ.ae_isBoundedlyFinite, hτB] with ω hω hτω
  have hc := Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite (μ := (ξ ω).restrict B) inferInstance
  refine propext ⟨?_, ?_⟩
  · rintro ⟨h, h'⟩
    exact ⟨_, h, Prod.ext rfl (congrArg Measure.boundedlyFiniteVersion (hτω h').symm)⟩
  · rintro ⟨⟨ν, s⟩, h, h'⟩
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h'
    have h3 : Measure.dirac s = (ξ ω).restrict B := by
      rw [← hc, ← Internal.VagueConvergence.coe_boundedlyFiniteVersion_dirac s]
      exact congrArg BoundedlyFiniteMeasure.toMeasure h2
    have h4 : ξ ω B = 1 := by rw [← Measure.restrict_apply_univ, ← h3, measure_univ]
    have h5 : s = τ ω := dirac_eq_dirac_iff.1 (h3.trans (hτω h4))
    subst h5
    exact ⟨h, h4⟩

omit [IsProbabilityMeasure P] in
/-- Step for Corollary 31.16 of [kallenberg2021]: for a conditional law `l` of the only point `τ` of
`ξ` in `B` given `1_{Bᶜ} ξ`, under `P(· | ξ B = 1)`, the part on the Dirac masses of a conditional
law `κ` of `1_B ξ` given `1_{Bᶜ} ξ` is almost surely a multiple of `l`. If `P{ξ B = 1} = 0`, both
sides are almost surely `0`. -/
theorem ae_comap_dirac_condDistrib_eq_smul [IsFiniteMeasure P] (hξ : IsRandomMeasure ξ P) {B : Set S} (hB : MeasurableSet B) {τ : Ω → S}
    (hτ : Measurable τ) (hτB : ∀ᵐ ω ∂P, ξ ω B = 1 → (ξ ω).restrict B = Measure.dirac (τ ω))
    {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) κ P)
    {l : Kernel (Measure S) S} [IsMarkovKernel l] (hl : HasCondDistrib τ (fun ω ↦ (ξ ω).restrict Bᶜ) l P[|{ω | ξ ω B = 1}]) :
    ∀ᵐ ω ∂P, κ.comapRight (measurableEmbedding_boundedlyFiniteVersion_dirac (S := S)) ((ξ ω).restrict Bᶜ) =
      κ.comapRight (measurableEmbedding_boundedlyFiniteVersion_dirac (S := S)) ((ξ ω).restrict Bᶜ) Set.univ • l ((ξ ω).restrict Bᶜ) := by
  have hjoint := map_restrict_prodMk_point_eq_compProd hξ hB hτ hτB hκ
  set q := κ.comapRight (measurableEmbedding_boundedlyFiniteVersion_dirac (S := S)) with hq
  have hqfin : IsFiniteKernel q := by rw [hq]; infer_instance
  have hX : Measurable fun ω ↦ (ξ ω).restrict Bᶜ := (Internal.InfinitelyDivisible.measurable_restrict_measure hB.compl).comp hξ.measurable
  have ha : Measurable fun ν ↦ q ν Set.univ := q.measurable_coe MeasurableSet.univ
  -- the law of the pair on `{ξ B = 1}`, without the normalization
  have h1 : (P.restrict {ω | ξ ω B = 1}).map (fun ω ↦ ((ξ ω).restrict Bᶜ, τ ω)) =
      ((P.restrict {ω | ξ ω B = 1}).map fun ω ↦ (ξ ω).restrict Bᶜ) ⊗ₘ l := by
    by_cases hr : P {ω | ξ ω B = 1} = 0
    · rw [Measure.restrict_eq_zero.2 hr]
      simp
    · have h := hl.map_eq
      rw [ProbabilityTheory.cond, Measure.map_smul _ (hX.prodMk hτ).aemeasurable, Measure.map_smul _ hX.aemeasurable,
        Measure.compProd_smul_left] at h
      have h' := congrArg (P {ω | ξ ω B = 1} • ·) h
      simpa only [smul_smul, ENNReal.mul_inv_cancel hr (measure_ne_top _ _), one_smul] using h'
  -- the first marginal has the density `q(·, S)`
  have h2 : ((P.restrict {ω | ξ ω B = 1}).map fun ω ↦ (ξ ω).restrict Bᶜ) =
      (P.map fun ω ↦ (ξ ω).restrict Bᶜ).withDensity fun ν ↦ q ν Set.univ := by
    ext A hA
    have h := congrArg (fun ρ ↦ ρ (A ×ˢ Set.univ)) (h1.symm.trans hjoint)
    simp only [Measure.compProd_apply_prod hA MeasurableSet.univ, measure_univ, setLIntegral_one] at h
    rw [h, withDensity_apply _ hA]
  have hsf : IsSFiniteKernel (l.withDensity fun ν _ ↦ q ν Set.univ) := Kernel.IsSFiniteKernel.withDensity _ fun ν _ ↦ measure_ne_top _ _
  have hau : Measurable (Function.uncurry fun (ν : Measure S) (_ : S) ↦ q ν Set.univ) := ha.comp measurable_fst
  have h3 : (P.map fun ω ↦ (ξ ω).restrict Bᶜ) ⊗ₘ q = (P.map fun ω ↦ (ξ ω).restrict Bᶜ) ⊗ₘ l.withDensity fun ν _ ↦ q ν Set.univ := by
    rw [← hjoint, h1, h2, Measure.withDensity_compProd ha, Measure.compProd_withDensity hau]
  filter_upwards [ae_of_ae_map hX.aemeasurable (Internal.Measure.ae_eq_of_compProd_eq_of_isSFiniteKernel h3)] with ω hω
  rwa [Kernel.withDensity_apply _ hau, withDensity_const] at hω

/-- [kallenberg2021], Corollary 31.16 (ii): let `τ` be the only point of `ξ` in `B` when `ξ B = 1`,
and let `l` be a conditional law of `τ` given `1_{Bᶜ} ξ`, under `P(· | ξ B = 1)`. Almost surely on
`{ξ B = 0, η B > 0}`, where `η` is the Papangelou kernel, this law is `1_B η / η B`. -/
theorem ae_condDistrib_eq_cond_papangelouKernel (hξ : IsPointProcess ξ P) (hg : IsPapangelouKernel g ξ P) {B : Set S}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) {τ : Ω → S} (hτ : Measurable τ)
    (hτB : ∀ᵐ ω ∂P, ξ ω B = 1 → (ξ ω).restrict B = Measure.dirac (τ ω)) {l : Kernel (Measure S) S} [IsMarkovKernel l]
    (hl : HasCondDistrib τ (fun ω ↦ (ξ ω).restrict Bᶜ) l P[|{ω | ξ ω B = 1}]) :
    ∀ᵐ ω ∂P, ξ ω B = 0 → 0 < g (ξ ω).boundedlyFiniteVersion B →
      l ((ξ ω).restrict Bᶜ) = (g (ξ ω).boundedlyFiniteVersion)[|B] := by
  have hborel : StandardBorelSpace (BoundedlyFiniteMeasure S) := standardBorelSpace_boundedlyFiniteMeasure
  have hne : Nonempty (BoundedlyFiniteMeasure S) := ⟨⟨0, inferInstance⟩⟩
  have hι := measurableEmbedding_boundedlyFiniteVersion_dirac (S := S)
  have hX : Measurable fun ω ↦ (ξ ω).restrict Bᶜ := (Internal.InfinitelyDivisible.measurable_restrict_measure hB.compl).comp hξ.measurable
  have hY := measurable_boundedlyFiniteVersion_restrict hξ.measurable hB
  have hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ)
      (condDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) P) P :=
    ⟨(hX.prodMk hY).aemeasurable, (compProd_map_condDistrib hX.aemeasurable hY.aemeasurable).symm⟩
  have hpre : (fun s : S ↦ (Measure.dirac s).boundedlyFiniteVersion) ⁻¹' {μ | (μ : Measure S) Set.univ = 1} = Set.univ :=
    Set.eq_univ_of_forall coe_boundedlyFiniteVersion_dirac_univ
  filter_upwards [ae_condVoidProb_ne_zero_and_map_restrict_papangelouKernel_eq hξ hg hB hBb hκ,
    ae_comap_dirac_condDistrib_eq_smul hξ.toIsRandomMeasure hB hτ hτB hκ hl] with ω h1 h2 h0 hpos
  obtain ⟨hp0, -, h1⟩ := h1 h0
  -- the kernel on `B` is a finite multiple of `l`
  have h3 := congrArg (Measure.comap fun s : S ↦ (Measure.dirac s).boundedlyFiniteVersion) h1
  rw [hι.comap_map, Measure.comap_smul, hι.comap_restrict, hpre, Measure.restrict_univ, ← Kernel.comapRight_apply _ hι, h2, smul_smul] at h3
  have hmass := congrArg (fun ρ ↦ ρ Set.univ) h3
  simp only [Measure.restrict_apply_univ, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at hmass
  have htop : g (ξ ω).boundedlyFiniteVersion B ≠ ∞ := by
    rw [hmass]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hp0) (measure_ne_top _ _)
  rw [ProbabilityTheory.cond, h3, ← hmass, smul_smul, ENNReal.inv_mul_cancel hpos.ne' htop, one_smul]

end Kallenberg.Internal.PalmMeasures
