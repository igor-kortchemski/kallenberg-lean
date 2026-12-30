/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PalmMeasures.PalmDiracShift
public import Kallenberg.Internal.PalmMeasures.PalmMeasureVersion
public import Kallenberg.Internal.PalmMeasures.StandardBorelMeasureSpace
public import Kallenberg.Internal.PalmMeasures.MeckeCriterion
public import Kallenberg.Internal.Measure.InvariantDisintegration

/-! # The Poisson criterion by Palm measures

Proof of Corollary 31.11 of [kallenberg2021], stated in `Kallenberg.PalmMeasures.PalmCriteria`: the
Mecke equation is written with the kernel `s ↦ law of ξ + δ_s`, and the disintegration of the
Campbell measure is unique. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

section Helpers

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S] [Bornology S]
  [LocalizedSpace S] {ξ : Ω → Measure S}

/-- The integral identity for the Palm kernel pushed forward to all measures: for every measurable
`f ≥ 0`, its integral against `ν ⊗ₘ κ'` equals the Campbell integral of `ξ`. -/
private lemma lintegral_map_coe_palmKernel {ν : Measure S} {κ : Kernel S (BoundedlyFiniteMeasure S)}
    (hξ : IsRandomMeasure ξ P)
    (hκ : IsPalmKernel κ ν ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P)
    {f : S × Measure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, ∫⁻ m, f (s, m) ∂((κ.map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S)) s) ∂ν =
      ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂(ξ ω) ∂P := by
  have : SigmaFinite ν := hκ.sigmaFinite
  have : IsSFiniteKernel κ := hκ.isSFiniteKernel
  have hcoe : Measurable fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) :=
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
  have hbfv : Measurable fun ω : Ω ↦ (ξ ω).boundedlyFiniteVersion :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  let κ' : Kernel S (Measure S) := κ.map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S)
  calc
    ∫⁻ s, ∫⁻ m, f (s, m) ∂(κ' s) ∂ν
        = ∫⁻ s, ∫⁻ μ : BoundedlyFiniteMeasure S, f (s, (μ : Measure S)) ∂(κ s) ∂ν := by
          refine lintegral_congr fun s ↦ ?_
          rw [show κ' s = (κ s).map (fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S)) from
            Kernel.map_apply κ hcoe s]
          exact lintegral_map (f := fun m : Measure S ↦ f (s, m))
            (g := fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S))
            (hf.comp (measurable_const.prodMk measurable_id)) hcoe
    _ = ∫⁻ z : S × BoundedlyFiniteMeasure S, f (z.1, (z.2 : Measure S)) ∂(ν ⊗ₘ κ) := by
          refine (Measure.lintegral_compProd (μ := ν) (κ := κ)
            (f := fun z : S × BoundedlyFiniteMeasure S ↦ f (z.1, (z.2 : Measure S))) ?_).symm
          exact hf.comp (measurable_fst.prodMk (hcoe.comp measurable_snd))
    _ = ∫⁻ z : S × BoundedlyFiniteMeasure S, f (z.1, (z.2 : Measure S)) ∂
          campbellMeasure ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P := by
          rw [hκ.campbellMeasure_eq]
    _ = ∫⁻ ω, ∫⁻ s, f (s, ((ξ ω).boundedlyFiniteVersion : Measure S)) ∂(ξ ω) ∂P := by
          rw [lintegral_campbellMeasure
            (f := fun z : S × BoundedlyFiniteMeasure S ↦ f (z.1, (z.2 : Measure S)))
            hξ hbfv (hf.comp (measurable_fst.prodMk (hcoe.comp measurable_snd)))]
    _ = ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂(ξ ω) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
          refine lintegral_congr fun s ↦ ?_
          rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω]

/-- Two composition products are equal when all double integrals against measurable functions are.
-/
private lemma compProd_eq_of_forall_lintegral_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {κ η : Kernel α β} [SFinite μ] [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (h : ∀ f : α × β → ℝ≥0∞, Measurable f →
      ∫⁻ a, ∫⁻ b, f (a, b) ∂(κ a) ∂μ = ∫⁻ a, ∫⁻ b, f (a, b) ∂(η a) ∂μ) :
    μ ⊗ₘ κ = μ ⊗ₘ η := by
  refine (Measure.ext_iff_lintegral _).2 fun f hf ↦ ?_
  rw [Measure.lintegral_compProd hf, Measure.lintegral_compProd hf]
  exact h f hf

/-- Step for Corollary 31.11 of [kallenberg2021], uniqueness of the disintegration of the Campbell
measure: if an s-finite kernel `L` into measures, concentrated on boundedly finite measures,
satisfies the Mecke integral identity for `ξ` with respect to a σ-finite measure `ν`, then it agrees
`ν`-almost everywhere with the image of the Palm kernel under the inclusion of `𝓜_S` in the space of
measures. -/
theorem ae_eq_map_coe_of_forall_lintegral_eq [StandardBorelSpace S] {ν : Measure S} [SigmaFinite ν]
    {κ : Kernel S (BoundedlyFiniteMeasure S)} (hξ : IsRandomMeasure ξ P)
    (hκ : IsPalmKernel κ ν ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P)
    {L : Kernel S (Measure S)} [IsSFiniteKernel L]
    (hL : ∀ᵐ s ∂ν, L s {m | ¬ m.IsBoundedlyFinite} = 0)
    (hmecke : ∀ f : S × Measure S → ℝ≥0∞, Measurable f →
      ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂(ξ ω) ∂P = ∫⁻ s, ∫⁻ m, f (s, m) ∂(L s) ∂ν) :
    ∀ᵐ s ∂ν, (κ s).map (fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S)) = L s := by
  have : IsSFiniteKernel κ := hκ.isSFiniteKernel
  have hcoe : Measurable fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) :=
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
  have hbfv : Measurable (Measure.boundedlyFiniteVersion (S := S)) :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion
  let κ' : Kernel S (Measure S) := κ.map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S)
  have : IsSFiniteKernel κ' := Kernel.IsSFiniteKernel.map κ _
  have hcomp : ν ⊗ₘ κ' = ν ⊗ₘ L := by
    refine compProd_eq_of_forall_lintegral_eq fun f hf ↦ ?_
    rw [lintegral_map_coe_palmKernel hξ hκ hf, hmecke f hf]
  have hκ'bfv : κ'.map (Measure.boundedlyFiniteVersion (S := S)) = κ := by
    refine Kernel.ext fun s ↦ ?_
    rw [Kernel.map_apply _ hbfv s, show κ' s = (κ s).map (fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S)) from
      Kernel.map_apply κ hcoe s, Measure.map_map hbfv hcoe]
    rw [show (Measure.boundedlyFiniteVersion (S := S)) ∘ (fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S)) = id from
      funext boundedlyFiniteVersion_coe, Measure.map_id]
  have : IsSFiniteKernel (L.map (Measure.boundedlyFiniteVersion (S := S))) :=
    Kernel.IsSFiniteKernel.map L _
  have hpush : ν ⊗ₘ κ = ν ⊗ₘ (L.map (Measure.boundedlyFiniteVersion (S := S))) := by
    have h := congrArg (Measure.map (Prod.map id (Measure.boundedlyFiniteVersion (S := S)))) hcomp
    rw [← Measure.compProd_map hbfv, ← Measure.compProd_map hbfv] at h
    rw [hκ'bfv] at h
    exact h
  have : StandardBorelSpace (BoundedlyFiniteMeasure S) :=
    standardBorelSpace_boundedlyFiniteMeasure
  have hae := Kallenberg.Internal.Measure.ae_eq_of_compProd_eq_of_isSFiniteKernel hpush
  filter_upwards [hae, hL] with s hs hLs
  rw [hs, Kernel.map_apply L hbfv s, Measure.map_map hcoe hbfv]
  have hsupp : ((fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S)) ∘
      Measure.boundedlyFiniteVersion (S := S)) =ᵐ[L s] id := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun m hm ↦ ?_) hLs
    intro hbf
    exact hm (Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbf)
  rw [Measure.map_congr hsupp, Measure.map_id]

end Helpers

section Main

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}

/-- [kallenberg2021], Corollary 31.11: a random measure `ξ` with σ-finite intensity is a Poisson
process iff, for almost every `s` for `E ξ`, the law of `ξ` under the Palm measure at `s` is the
law of `ξ + δ_s`. -/
theorem isPoissonProcess_iff_ae_palmKernel_eq_map_add_dirac [StandardBorelSpace S]
    (hξ : IsRandomMeasure ξ P) [SigmaFinite (P.bind ξ)]
    {κ : Kernel S (BoundedlyFiniteMeasure S)}
    (hκ : IsPalmKernel κ (P.bind ξ) ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) :
    IsPoissonProcess ξ (P.bind ξ) P ↔
      ∀ᵐ s ∂(P.bind ξ), ((κ s).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S)) =
        P.map fun ω ↦ ξ ω + Measure.dirac s := by
  have := isSFiniteKernel_addDiracKernel (P.map ξ)
  have hint : ∀ f : S × Measure S → ℝ≥0∞, Measurable f → ∫⁻ s, ∫⁻ m, f (s, m) ∂(addDiracKernel (P.map ξ) s) ∂(P.bind ξ) =
      ∫⁻ s, ∫⁻ ω, f (s, ξ ω + Measure.dirac s) ∂P ∂(P.bind ξ) := fun f hf ↦ by
    refine lintegral_congr fun s ↦ ?_
    have hfs : Measurable fun m ↦ f (s, m) := hf.comp measurable_prodMk_left
    have hadd : Measurable fun ω ↦ ξ ω + Measure.dirac s := hξ.measurable.add measurable_const
    rw [addDiracKernel_map_apply hξ.measurable, lintegral_map hfs hadd]
  constructor
  · intro hPois
    have hae := ae_eq_map_coe_of_forall_lintegral_eq hξ hκ (L := addDiracKernel (P.map ξ))
      (ae_of_all _ (addDiracKernel_not_isBoundedlyFinite ((ae_map_iff hξ.measurable.aemeasurable
        BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite).2 hξ.ae_isBoundedlyFinite)))
      (fun f hf ↦ ((isPoissonProcess_iff_mecke hξ).mp hPois f hf).trans (hint f hf).symm)
    exact hae.mono fun s hs ↦ hs.trans (addDiracKernel_map_apply hξ.measurable s)
  · intro hae
    refine (isPoissonProcess_iff_mecke hξ).mpr fun f hf ↦ ?_
    rw [← hint f hf, ← lintegral_map_coe_palmKernel hξ hκ hf]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with s hs
    rw [addDiracKernel_map_apply hξ.measurable, ← hs]
    exact congrArg (lintegral · fun m ↦ f (s, m)) (Kernel.map_apply κ measurable_toMeasure s)

/-- For a Poisson process with a σ-finite intensity, the reduced Palm law at almost every point is
the law of the process. -/
theorem ae_map_sub_dirac_eq_map_of_isPoissonProcess [StandardBorelSpace S] (hξ : IsRandomMeasure ξ P) {lam : Measure S} [SigmaFinite lam]
    (hPois : IsPoissonProcess ξ lam P) {κ : Kernel S (BoundedlyFiniteMeasure S)}
    (hκ : IsPalmKernel κ lam ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) :
    ∀ᵐ s ∂lam, ((κ s).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) - Measure.dirac s) = P.map ξ := by
  obtain rfl : P.bind ξ = lam := Internal.PointProcesses.bind_eq_of_isPoissonProcess hPois
  filter_upwards [(isPoissonProcess_iff_ae_palmKernel_eq_map_add_dirac hξ hκ).1 hPois] with s hs
  refine map_coe_sub_dirac_eq_of_map_coe_eq (hs.trans ?_)
  rw [Measure.map_map (measurable_add_dirac_const s) hξ.measurable]
  rfl

end Main

end Kallenberg.Internal.PalmMeasures
