/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.StandardBorelMeasureSpace
public import Kallenberg.Internal.PalmMeasures.PalmCompleteDeletion
public import Kallenberg.Internal.Measure.Kernels

/-! # The Gibbs kernel on a bounded set, and outer conditioning

Proof of Theorem 31.15 (ii) and (iii) of [kallenberg2021], stated in
`Kallenberg.PalmMeasures.GibbsKernels`.

Fix a bounded measurable set `B`. The only deletion of points of `ξ` that removes no point outside
`B` and leaves no point in `B` is the complete deletion of the points in `B`. So, on the set of
pairs `(ν, μ)` with `ν B = 0` and `μ Bᶜ = 0`, the swapped compound Campbell measure is the joint law
of `1_{Bᶜ} ξ` and `1_B ξ`. The Gibbs kernel on this set is then found by its maximality. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### Maximal partial disintegrations on a product set -/

section Maximal

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {L L' : Measure α} {ρ : Measure (α × β)} {κ G : Kernel α β}
  {p : α → ℝ≥0∞} {U : Set α} {D : Set β}

/-- The inverse of `p` where `p` is not `0`, and `0` elsewhere. -/
private noncomputable def invDensity (p : α → ℝ≥0∞) : α → ℝ≥0∞ := {a | p a ≠ 0}.indicator fun a ↦ (p a)⁻¹

private theorem measurableSet_ne_zero (hp : Measurable p) : MeasurableSet {a | p a ≠ 0} :=
  hp (measurableSet_singleton 0).compl

private theorem measurable_invDensity (hp : Measurable p) : Measurable (invDensity p) :=
  hp.inv.indicator (measurableSet_ne_zero hp)

private theorem invDensity_ne_top (a : α) : invDensity p a ≠ ∞ := by
  by_cases h : p a = 0 <;> simp [invDensity, h]

private theorem invDensity_of_ne_zero {a : α} (h : p a ≠ 0) : invDensity p a = (p a)⁻¹ :=
  Set.indicator_of_mem (s := {a | p a ≠ 0}) h _

private theorem withDensity_mul_invDensity (hp : Measurable p) (hp' : ∀ a, p a ≠ ∞) :
    (L'.withDensity p).withDensity (invDensity p) = L'.restrict {a | p a ≠ 0} := by
  rw [← withDensity_mul _ hp (measurable_invDensity hp), ← withDensity_indicator_one (measurableSet_ne_zero hp)]
  congr 1
  funext a
  by_cases h : p a = 0
  · simp [h]
  · rw [Pi.mul_apply, invDensity_of_ne_zero h, ENNReal.mul_inv_cancel h (hp' a), Set.indicator_of_mem (by exact h)]
    rfl

/-- A maximal kernel `G` such that `L ⊗ G ≤ ρ`, on a product set `U × D` where `ρ` is `L' ⊗ κ` and
where `L` has the density `p` with respect to `L'`: almost everywhere on `U`, the density `p` is not
`0`, and `G` restricted to `D` is `κ / p`. -/
theorem ae_restrict_eq_of_isMaximalPartialDisintegration [MeasurableSpace.CountableOrCountablyGenerated α β] [IsFiniteMeasure L']
    [IsFiniteKernel κ] (hG : G.IsMaximalPartialDisintegration L ρ) (hU : MeasurableSet U) (hD : MeasurableSet D) (hp : Measurable p)
    (hp' : ∀ a, p a ≠ ∞) (hL : L.restrict U = L'.withDensity p) (hρ : ρ.restrict (U ×ˢ D) = L' ⊗ₘ κ) :
    ∀ᵐ a ∂L, a ∈ U → p a ≠ 0 ∧ (G a).restrict D = (p a)⁻¹ • κ a := by
  have := hG.sFinite
  have := hG.isSFiniteKernel
  have hpk : Measurable (Function.uncurry fun (a : α) (_ : β) ↦ p a) := hp.comp measurable_fst
  have hrk : Measurable (Function.uncurry fun (a : α) (_ : β) ↦ U.indicator (invDensity p) a) :=
    ((measurable_invDensity hp).indicator hU).comp measurable_fst
  have hrtop : ∀ a, U.indicator (invDensity p) a ≠ ∞ := fun a ↦ by
    by_cases ha : a ∈ U
    · rw [Set.indicator_of_mem ha]; exact invDensity_ne_top a
    · rw [Set.indicator_of_notMem ha]; exact ENNReal.zero_ne_top
  -- the upper bound
  have hsf : IsSFiniteKernel ((G.restrict hD).withDensity fun a _ ↦ p a) := Kernel.IsSFiniteKernel.withDensity _ fun a _ ↦ hp' a
  have hle : L' ⊗ₘ ((G.restrict hD).withDensity fun a _ ↦ p a) ≤ L' ⊗ₘ κ := by
    rw [Measure.compProd_withDensity hpk, ← Measure.withDensity_compProd hp, ← hL, ← restrict_prod_compProd hU hD, ← hρ]
    exact Measure.restrict_mono_measure hG.compProd_le _
  have hupper : ∀ᵐ a ∂L', p a • (G a).restrict D ≤ κ a := by
    filter_upwards [Internal.Measure.ae_le_of_compProd_le_of_density (fun _ ↦ 1) measurable_const (fun _ ↦ one_pos)
      (fun a ↦ by rw [lintegral_one]; exact measure_lt_top _ _) hle] with a ha
    rwa [Kernel.withDensity_apply _ hpk, withDensity_const, Kernel.restrict_apply] at ha
  -- the kernel `κ` is carried by `D`
  have hcarrier : ∀ᵐ a ∂L', ∀ᵐ b ∂κ a, b ∈ D := by
    refine Measure.ae_ae_of_ae_compProd (p := fun z ↦ z.2 ∈ D) ?_
    rw [← hρ]
    exact (ae_restrict_mem (hU.prod hD)).mono fun z hz ↦ hz.2
  -- the lower bound
  have hsf' : IsSFiniteKernel (κ.withDensity fun a _ ↦ U.indicator (invDensity p) a) :=
    Kernel.IsSFiniteKernel.withDensity _ fun a _ ↦ hrtop a
  have hle' : L ⊗ₘ (κ.withDensity fun a _ ↦ U.indicator (invDensity p) a) ≤ ρ := by
    rw [Measure.compProd_withDensity hrk, ← Measure.withDensity_compProd ((measurable_invDensity hp).indicator hU),
      withDensity_indicator hU, hL, withDensity_mul_invDensity hp hp']
    have h : L'.restrict {a | p a ≠ 0} ⊗ₘ κ = (L' ⊗ₘ κ).restrict ({a | p a ≠ 0} ×ˢ Set.univ) := by
      rw [restrict_prod_compProd (measurableSet_ne_zero hp) MeasurableSet.univ, Kernel.restrict_univ]
    rw [h, ← hρ]
    exact Measure.restrict_le_self.trans Measure.restrict_le_self
  have hlower := hG.ae_le_of_compProd_le _ hsf' hle'
  -- transfer from `L'` to `L`
  have hne : ∀ᵐ a ∂(L'.withDensity p), p a ≠ 0 := by
    rw [ae_withDensity_iff hp]
    exact ae_of_all _ fun a ha ↦ ha
  have hac : L'.withDensity p ≪ L' := withDensity_absolutelyContinuous _ _
  have hall : ∀ᵐ a ∂(L'.withDensity p), p a ≠ 0 ∧ p a • (G a).restrict D ≤ κ a ∧ ∀ᵐ b ∂κ a, b ∈ D := by
    filter_upwards [hne, hac.ae_le hupper, hac.ae_le hcarrier] with a h1 h2 h3 using ⟨h1, h2, h3⟩
  rw [← hL, ae_restrict_iff' hU] at hall
  filter_upwards [hall, hlower] with a ha hla haU
  obtain ⟨h0, hu, hc⟩ := ha haU
  refine ⟨h0, le_antisymm ?_ ?_⟩
  · refine Measure.le_iff.2 fun A _ ↦ ?_
    have h := Measure.le_iff'.1 hu A
    rw [Measure.smul_apply, smul_eq_mul] at h ⊢
    calc (G a).restrict D A = (p a)⁻¹ * (p a * (G a).restrict D A) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0 (hp' a), one_mul]
      _ ≤ (p a)⁻¹ * κ a A := by gcongr
  · rw [Kernel.withDensity_apply _ hrk, withDensity_const, Set.indicator_of_mem haU, invDensity_of_ne_zero h0] at hla
    calc (p a)⁻¹ • κ a = ((p a)⁻¹ • κ a).restrict D := by rw [Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem hc]
      _ ≤ (G a).restrict D := Measure.restrict_mono_measure hla _

/-- A maximal kernel `G` such that `L ⊗ G ≤ ρ`, on a product set `U × D` where `ρ` is `L' ⊗ κ` and
where `L` has the density `p` with respect to `L'`: the restriction of `L ⊗ G` to `U × D` is
`1{p ≠ 0} L' ⊗ κ`. -/
theorem restrict_compProd_eq_of_isMaximalPartialDisintegration [MeasurableSpace.CountableOrCountablyGenerated α β] [IsFiniteMeasure L']
    [IsFiniteKernel κ] (hG : G.IsMaximalPartialDisintegration L ρ) (hU : MeasurableSet U) (hD : MeasurableSet D) (hp : Measurable p)
    (hp' : ∀ a, p a ≠ ∞) (hL : L.restrict U = L'.withDensity p) (hρ : ρ.restrict (U ×ˢ D) = L' ⊗ₘ κ) :
    (L ⊗ₘ G).restrict (U ×ˢ D) = L'.restrict {a | p a ≠ 0} ⊗ₘ κ := by
  have := hG.sFinite
  have := hG.isSFiniteKernel
  have hrk : Measurable (Function.uncurry fun (a : α) (_ : β) ↦ invDensity p a) := (measurable_invDensity hp).comp measurable_fst
  have hsf : IsSFiniteKernel (κ.withDensity fun a _ ↦ invDensity p a) := Kernel.IsSFiniteKernel.withDensity _ fun a _ ↦ invDensity_ne_top a
  have hae : G.restrict hD =ᵐ[L.restrict U] κ.withDensity fun a _ ↦ invDensity p a := by
    rw [EventuallyEq, ae_restrict_iff' hU]
    filter_upwards [ae_restrict_eq_of_isMaximalPartialDisintegration hG hU hD hp hp' hL hρ] with a ha haU
    obtain ⟨h0, h⟩ := ha haU
    rw [Kernel.restrict_apply, h, Kernel.withDensity_apply _ hrk, withDensity_const, invDensity_of_ne_zero h0]
  rw [restrict_prod_compProd hU hD, Measure.compProd_congr hae, Measure.compProd_withDensity hrk,
    ← Measure.withDensity_compProd (measurable_invDensity hp), hL, withDensity_mul_invDensity hp hp']

end Maximal

/-! ### The conditional probability that there is no point in a bounded set -/

section Conditional

variable {Ω S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → Measure S}
  {B : Set S} {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)}

/-- Step for Theorem 31.15 of [kallenberg2021]: the conditional probability `P(ξ B = 0 | 1_{Bᶜ} ξ)`
is the mass of `{0}` for a version `κ` of the conditional law of `1_B ξ` given `1_{Bᶜ} ξ`. -/
theorem ae_condDistrib_apply_eq_condVoidProb [IsFiniteMeasure P] [IsMarkovKernel κ] (hξ : IsRandomMeasure ξ P) (hB : MeasurableSet B)
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) κ P) :
    (fun ω ↦ κ ((ξ ω).restrict Bᶜ) {μ | (μ : Measure S) Set.univ = 0}) =ᵐ[P] condVoidProb ξ B P := by
  have hX : Measurable fun ω ↦ (ξ ω).restrict Bᶜ := (Internal.InfinitelyDivisible.measurable_restrict_measure hB.compl).comp hξ.measurable
  have hY := measurable_boundedlyFiniteVersion_restrict hξ.measurable hB
  have hZ := measurableSet_apply_eq_zero (S := S) MeasurableSet.univ
  have hE : MeasurableSet {ω | ξ ω B = 0} := ((Measure.measurable_coe hB).comp hξ.measurable) (measurableSet_singleton 0)
  refine ae_eq_condLExp hX.comap_le P _ ((Kernel.measurable_coe κ hZ).comp (comap_measurable _)) ?_
  intro s hs
  obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  have h1 := Measure.compProd_apply_prod (μ := P.map fun ω ↦ (ξ ω).restrict Bᶜ) (κ := κ) hC hZ
  rw [← hκ.map_eq, Measure.map_apply (hX.prodMk hY) (hC.prod hZ), setLIntegral_map hC (Kernel.measurable_coe κ hZ) hX] at h1
  refine h1.symm.trans ?_
  rw [setLIntegral_indicator hE, Pi.one_def, setLIntegral_one]
  refine measure_congr ?_
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  have hc := Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite (μ := (ξ ω).restrict B) inferInstance
  refine propext ?_
  change ((ξ ω).restrict Bᶜ ∈ C ∧ (((ξ ω).restrict B).boundedlyFiniteVersion : Measure S) Set.univ = 0) ↔ (ξ ω B = 0 ∧ (ξ ω).restrict Bᶜ ∈ C)
  rw [hc, Measure.restrict_apply_univ, and_comm]

/-- Step for Theorem 31.15 of [kallenberg2021]: on the set `{ν B = 0}`, the law of `ξ` has a density
with respect to the law of `1_{Bᶜ} ξ`: the conditional probability that there is no point in `B`,
written with a version `κ` of the conditional law of `1_B ξ` given `1_{Bᶜ} ξ`. -/
theorem restrict_map_eq_withDensity_condDistrib [IsFiniteMeasure P] [IsMarkovKernel κ] (hξ : IsRandomMeasure ξ P) (hB : MeasurableSet B)
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) κ P) :
    (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion).restrict {ν | (ν : Measure S) B = 0} =
      (P.map fun ω ↦ ((ξ ω).restrict Bᶜ).boundedlyFiniteVersion).withDensity
        fun ν ↦ κ (ν : Measure S) {μ | (μ : Measure S) Set.univ = 0} := by
  have hV : Measurable fun ω ↦ (ξ ω).boundedlyFiniteVersion := Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  have hX' := measurable_boundedlyFiniteVersion_restrict hξ.measurable hB.compl
  have hY := measurable_boundedlyFiniteVersion_restrict hξ.measurable hB
  have hZ := measurableSet_apply_eq_zero (S := S) MeasurableSet.univ
  have hU := measurableSet_apply_eq_zero hB
  ext A hA
  have h1 := Measure.compProd_apply_prod (μ := P.map fun ω ↦ ((ξ ω).restrict Bᶜ).boundedlyFiniteVersion)
    (κ := κ.comap BoundedlyFiniteMeasure.toMeasure measurable_toMeasure) hA hZ
  rw [← map_restrict_prodMk_eq_compProd hξ hB.compl hB hκ, Measure.map_apply (hX'.prodMk hY) (hA.prod hZ)] at h1
  rw [withDensity_apply _ hA]
  refine Eq.trans ?_ h1
  rw [Measure.restrict_apply hA, Measure.map_apply hV (hA.inter hU)]
  refine measure_congr ?_
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  have hc := Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite (μ := (ξ ω).restrict B) inferInstance
  have hc' := Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
  refine propext ?_
  change ((ξ ω).boundedlyFiniteVersion ∈ A ∧ ((ξ ω).boundedlyFiniteVersion : Measure S) B = 0) ↔
    (((ξ ω).restrict Bᶜ).boundedlyFiniteVersion ∈ A ∧ (((ξ ω).restrict B).boundedlyFiniteVersion : Measure S) Set.univ = 0)
  rw [hc, hc', Measure.restrict_apply_univ]
  refine and_congr_left fun h0 ↦ ?_
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ s ∂ξ ω, s ∈ Bᶜ by rw [ae_iff]; simpa using h0)]

end Conditional

/-! ### The Gibbs kernel on a bounded set -/

section Gibbs

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
  [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {G : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)}

/-- Step for Theorem 31.15 of [kallenberg2021]: on the set of the pairs `(ν, μ)` with `ν B = 0` and
`μ Bᶜ = 0`, the swapped compound Campbell measure of a point process `ξ` is the law of `1_{Bᶜ} ξ`
composed with a version `κ` of the conditional law of `1_B ξ` given `1_{Bᶜ} ξ`. -/
theorem restrict_map_swap_compoundCampbellMeasure_eq_compProd (hξ : IsPointProcess ξ P) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) κ P) :
    ((compoundCampbellMeasure ξ P).map Prod.swap).restrict
        ({ν : BoundedlyFiniteMeasure S | (ν : Measure S) B = 0} ×ˢ {μ : BoundedlyFiniteMeasure S | (μ : Measure S) Bᶜ = 0}) =
      (P.map fun ω ↦ ((ξ ω).restrict Bᶜ).boundedlyFiniteVersion) ⊗ₘ κ.comap BoundedlyFiniteMeasure.toMeasure measurable_toMeasure :=
  (restrict_map_swap_compoundCampbellMeasure hξ hB hBb).trans (map_restrict_prodMk_eq_compProd hξ.toIsRandomMeasure hB.compl hB hκ)

/-- Step for Theorem 31.15 of [kallenberg2021]: for a Gibbs kernel `G` of `ξ`, the measure
`𝓛(ξ) ⊗ G` on the set of the pairs `(ν, μ)` with `ν B = 0` and `μ Bᶜ = 0` is
`1{p > 0} 𝓛(1_{Bᶜ} ξ) ⊗ κ`, where `κ` is a version of the conditional law of `1_B ξ` given
`1_{Bᶜ} ξ`, and `p(ν) = κ_ν {0}`. -/
theorem restrict_compProd_gibbsKernel_eq (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) κ P) :
    ((P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⊗ₘ G).restrict
        ({ν : BoundedlyFiniteMeasure S | (ν : Measure S) B = 0} ×ˢ {μ : BoundedlyFiniteMeasure S | (μ : Measure S) Bᶜ = 0}) =
      ((P.map fun ω ↦ ((ξ ω).restrict Bᶜ).boundedlyFiniteVersion).restrict
        {ν | κ (ν : Measure S) {μ | (μ : Measure S) Set.univ = 0} ≠ 0}) ⊗ₘ
          κ.comap BoundedlyFiniteMeasure.toMeasure measurable_toMeasure := by
  have := standardBorelSpace_boundedlyFiniteMeasure (S := S)
  exact restrict_compProd_eq_of_isMaximalPartialDisintegration hG (measurableSet_apply_eq_zero hB) (measurableSet_apply_eq_zero hB.compl)
    ((Kernel.measurable_coe κ (measurableSet_apply_eq_zero MeasurableSet.univ)).comp measurable_toMeasure) (fun _ ↦ measure_ne_top _ _)
    (restrict_map_eq_withDensity_condDistrib hξ.toIsRandomMeasure hB hκ) (restrict_map_swap_compoundCampbellMeasure_eq_compProd hξ hB hBb hκ)

/-- Step for Theorem 31.15 (ii) and (iii) of [kallenberg2021], with the positivity of the
conditional probability: almost surely on `{ξ B = 0}`, the probability `p = P(ξ B = 0 | 1_{Bᶜ} ξ)`
is not `0` nor `∞`, and the restriction of the Gibbs kernel to `{μ Bᶜ = 0}` is the conditional law
of `1_B ξ` given `1_{Bᶜ} ξ`, divided by `p`. -/
theorem ae_condVoidProb_ne_zero_and_restrict_gibbsKernel_eq (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P) {B : Set S}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) κ P) :
    ∀ᵐ ω ∂P, ξ ω B = 0 → condVoidProb ξ B P ω ≠ 0 ∧ condVoidProb ξ B P ω ≠ ∞ ∧
      (G (ξ ω).boundedlyFiniteVersion).restrict {μ | (μ : Measure S) Bᶜ = 0} = (condVoidProb ξ B P ω)⁻¹ • κ ((ξ ω).restrict Bᶜ) := by
  have := standardBorelSpace_boundedlyFiniteMeasure (S := S)
  have hV : Measurable fun ω ↦ (ξ ω).boundedlyFiniteVersion := Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  have h := ae_restrict_eq_of_isMaximalPartialDisintegration hG (measurableSet_apply_eq_zero hB) (measurableSet_apply_eq_zero hB.compl)
    ((Kernel.measurable_coe κ (measurableSet_apply_eq_zero MeasurableSet.univ)).comp measurable_toMeasure) (fun _ ↦ measure_ne_top _ _)
    (restrict_map_eq_withDensity_condDistrib hξ.toIsRandomMeasure hB hκ) (restrict_map_swap_compoundCampbellMeasure_eq_compProd hξ hB hBb hκ)
  filter_upwards [ae_of_ae_map hV.aemeasurable h, hξ.ae_isBoundedlyFinite,
    ae_condDistrib_apply_eq_condVoidProb hξ.toIsRandomMeasure hB hκ] with ω hω hb hp h0
  have hc := Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hb
  have hr : (ξ ω).restrict Bᶜ = ξ ω :=
    Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ s ∂ξ ω, s ∈ Bᶜ by rw [ae_iff]; simpa using h0)
  rw [← hp, hr]
  have h' := hω (by rw [hc]; exact h0)
  simp only [Function.comp_apply, Kernel.comap_apply, hc] at h'
  exact ⟨h'.1, measure_ne_top _ _, h'.2⟩

/-- [kallenberg2021], Theorem 31.15 (ii): almost surely on `{ξ B = 0}`, the restriction of the Gibbs
kernel to `{μ Bᶜ = 0}` is the conditional law of `1_B ξ` given `1_{Bᶜ} ξ`, divided by
`P(ξ B = 0 | 1_{Bᶜ} ξ)`. The kernel `κ` is any version of this conditional law. -/
theorem ae_restrict_gibbsKernel_eq (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) κ P) :
    ∀ᵐ ω ∂P, ξ ω B = 0 → (G (ξ ω).boundedlyFiniteVersion).restrict {μ | (μ : Measure S) Bᶜ = 0} =
      (condVoidProb ξ B P ω)⁻¹ • κ ((ξ ω).restrict Bᶜ) :=
  (ae_condVoidProb_ne_zero_and_restrict_gibbsKernel_eq hξ hG hB hBb hκ).mono fun _ h h0 ↦ (h h0).2.2

/-- [kallenberg2021], Theorem 31.15 (iii), outer conditioning: almost surely on `{ξ B = 0}`, the
conditional law of `1_B ξ` given `1_{Bᶜ} ξ` is `Γ(· | μ Bᶜ = 0)`. The mass of the condition is
finite and not `0`. -/
theorem ae_condDistrib_eq_cond_gibbsKernel (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {κ : Kernel (Measure S) (BoundedlyFiniteMeasure S)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion) (fun ω ↦ (ξ ω).restrict Bᶜ) κ P) :
    ∀ᵐ ω ∂P, ξ ω B = 0 → G (ξ ω).boundedlyFiniteVersion {μ | (μ : Measure S) Bᶜ = 0} ≠ 0 ∧
      G (ξ ω).boundedlyFiniteVersion {μ | (μ : Measure S) Bᶜ = 0} ≠ ∞ ∧
      κ ((ξ ω).restrict Bᶜ) = (G (ξ ω).boundedlyFiniteVersion)[|{μ | (μ : Measure S) Bᶜ = 0}] := by
  filter_upwards [ae_condVoidProb_ne_zero_and_restrict_gibbsKernel_eq hξ hG hB hBb hκ] with ω h h0
  obtain ⟨hp0, hptop, hr⟩ := h h0
  have hmass : G (ξ ω).boundedlyFiniteVersion {μ | (μ : Measure S) Bᶜ = 0} = (condVoidProb ξ B P ω)⁻¹ := by
    rw [← Measure.restrict_apply_univ, hr, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ProbabilityTheory.cond, hmass, hr, inv_inv, smul_smul, ENNReal.mul_inv_cancel hp0 hptop, one_smul]
  exact ⟨ENNReal.inv_ne_zero.2 hptop, ENNReal.inv_ne_top.2 hp0, rfl⟩

end Gibbs

end Kallenberg.Internal.PalmMeasures
