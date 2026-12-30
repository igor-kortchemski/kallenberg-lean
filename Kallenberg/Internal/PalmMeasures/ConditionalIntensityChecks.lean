/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.PalmKernelBasic
public import Kallenberg.Internal.PalmMeasures.StandardBorelMeasureSpace
public import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals

/-! # Conditional distributions and conditional intensities

Proofs of the checks of `IsPalmKernel` and `IsConditionalIntensity` stated in
`Kallenberg.PalmMeasures.CampbellMeasures`: Palm kernels for a random point are conditional
distributions, and conditional intensities are given by conditional expectations and exist on
localized Borel spaces. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
  {ξ : Ω → Measure S} {η : Ω → T}

omit [Bornology S] [LocalizedSpace S] in
/-- Check of `IsPalmKernel`, [kallenberg2021], after Theorem 31.1: for `ξ = δ_τ`, with the
supporting measure `𝓛(τ)`, the probability kernels that are Palm kernels of `η` are the conditional
distributions of `η` given `τ`. -/
theorem isPalmKernel_dirac_iff_hasCondDistrib [IsProbabilityMeasure P] {τ : Ω → S}
    (hτ : Measurable τ) (hη : Measurable η) (κ : Kernel S T) [IsMarkovKernel κ] :
    IsPalmKernel κ (P.map τ) (fun ω ↦ Measure.dirac (τ ω)) η P ↔ HasCondDistrib η τ κ P := by
  have hcamp := campbellMeasure_dirac hτ hη P
  have hjoint := isJointlySigmaFinite_of_isMarkovKernel κ
  constructor
  · intro h
    refine ⟨(hτ.prodMk hη).aemeasurable, ?_⟩
    rw [← hcamp, h.campbellMeasure_eq]
  · intro h
    refine ⟨inferInstance, inferInstance, hjoint, ?_⟩
    rw [hcamp]
    exact h.map_eq

/-- Check of `IsConditionalIntensity`, [kallenberg2021], before Theorem 31.13: for each measurable
`B`, almost surely `ρ_η B = E(ξ B | η)`. -/
theorem ae_condIntensity_apply_eq_condLExp [IsProbabilityMeasure P] {ρ : Kernel T S}
    (hρ : IsConditionalIntensity ρ ξ η P) (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    {B : Set S} (hB : MeasurableSet B) :
    (fun ω ↦ ρ (η ω) B) =ᵐ[P]
      P⁻[fun ω ↦ ξ ω B | MeasurableSpace.comap η inferInstance] := by
  have : SFinite (P.map η) := hρ.sFinite_map
  have : IsSFiniteKernel ρ := hρ.isSFiniteKernel
  have hm : MeasurableSpace.comap η inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hη.comap_le
  have hY : Measurable[MeasurableSpace.comap η inferInstance] (fun ω ↦ ρ (η ω) B) :=
    (Kernel.measurable_coe ρ hB).comp (comap_measurable η)
  refine MeasureTheory.ae_eq_condLExp hm P (fun ω ↦ ξ ω B) hY ?_
  intro s hs
  rw [MeasurableSpace.measurableSet_comap] at hs
  obtain ⟨A, hA, rfl⟩ := hs
  have hηA : MeasurableSet (η ⁻¹' A) := hA.preimage hη
  have hcamp_prod : (campbellMeasure ξ η P) (B ×ˢ A) = ∫⁻ ω in η ⁻¹' A, ξ ω B ∂P := by
    let f : S × T → ℝ≥0∞ := (B ×ˢ A).indicator 1
    have hf : Measurable f :=
      (measurable_const : Measurable fun _ : S × T ↦ (1 : ℝ≥0∞)).indicator (hB.prod hA)
    have hpoint : ∀ (s : S) (t : T), f (s, t) =
        B.indicator (1 : S → ℝ≥0∞) s * A.indicator (1 : T → ℝ≥0∞) t := by
      intro s t
      by_cases hs' : s ∈ B <;> by_cases ht : t ∈ A <;> simp [f, hs', ht]
    have hinner : ∀ ω : Ω, ∫⁻ s, f (s, η ω) ∂(ξ ω) =
        (η ⁻¹' A).indicator (fun ω ↦ ξ ω B) ω := by
      intro ω
      calc
        ∫⁻ s, f (s, η ω) ∂(ξ ω)
            = ∫⁻ s, B.indicator (1 : S → ℝ≥0∞) s *
                A.indicator (1 : T → ℝ≥0∞) (η ω) ∂(ξ ω) := by
              refine lintegral_congr fun s ↦ ?_
              exact hpoint s (η ω)
        _ = (∫⁻ s, B.indicator (1 : S → ℝ≥0∞) s ∂(ξ ω)) *
              A.indicator (1 : T → ℝ≥0∞) (η ω) := by
              have hBind : Measurable (B.indicator (1 : S → ℝ≥0∞)) :=
                measurable_const.indicator hB
              exact lintegral_mul_const (A.indicator (1 : T → ℝ≥0∞) (η ω)) hBind
        _ = ξ ω B * A.indicator (1 : T → ℝ≥0∞) (η ω) := by
              rw [lintegral_indicator_one hB]
        _ = (η ⁻¹' A).indicator (fun ω ↦ ξ ω B) ω := by
              by_cases hω : η ω ∈ A <;> simp [hω]
    calc
      (campbellMeasure ξ η P) (B ×ˢ A)
          = ∫⁻ z, f z ∂(campbellMeasure ξ η P) := (lintegral_indicator_one (hB.prod hA)).symm
      _ = ∫⁻ ω, ∫⁻ s, f (s, η ω) ∂(ξ ω) ∂P :=
            lintegral_campbellMeasure hξ hη hf
      _ = ∫⁻ ω, (η ⁻¹' A).indicator (fun ω ↦ ξ ω B) ω ∂P := by
            simp_rw [hinner]
      _ = ∫⁻ ω in η ⁻¹' A, ξ ω B ∂P := by
            rw [lintegral_indicator hηA]
  rw [← setLIntegral_map hA (Kernel.measurable_coe ρ hB) hη]
  calc
    ∫⁻ t in A, ρ t B ∂(P.map η)
        = (P.map η ⊗ₘ ρ) (A ×ˢ B) := by
          rw [Measure.compProd_apply_prod hA hB]
    _ = ((campbellMeasure ξ η P).map Prod.swap) (A ×ˢ B) := by
          rw [hρ.map_swap_campbellMeasure_eq]
    _ = (campbellMeasure ξ η P) (Prod.swap ⁻¹' (A ×ˢ B)) := by
          rw [Measure.map_apply measurable_swap (hA.prod hB)]
    _ = (campbellMeasure ξ η P) (B ×ˢ A) := by
          rw [Set.preimage_swap_prod]
    _ = ∫⁻ ω in η ⁻¹' A, ξ ω B ∂P := hcamp_prod

/-- Check of `IsConditionalIntensity`: on a localized Borel space `S` a conditional intensity
exists. -/
theorem exists_isConditionalIntensity [IsProbabilityMeasure P] [StandardBorelSpace S]
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) :
    ∃ ρ : Kernel T S, IsConditionalIntensity ρ ξ η P := by
  have hBF_Borel : StandardBorelSpace (BoundedlyFiniteMeasure S) :=
    standardBorelSpace_boundedlyFiniteMeasure
  have hBF_Nonempty : Nonempty (BoundedlyFiniteMeasure S) :=
    ⟨⟨0, inferInstance⟩⟩
  let ξ' : Ω → BoundedlyFiniteMeasure S := fun ω ↦ (ξ ω).boundedlyFiniteVersion
  have hξ'_meas : Measurable ξ' :=
    (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion (S := S)).comp hξ.measurable
  let μ' : Kernel T (BoundedlyFiniteMeasure S) := condDistrib ξ' η P
  let ρ : Kernel T S := (BoundedlyFiniteMeasure.evalKernel (S := S)) ∘ₖ μ'
  have hEval : IsSFiniteKernel (BoundedlyFiniteMeasure.evalKernel (S := S)) :=
    BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel
  have hρ_sfinite : IsSFiniteKernel ρ := by
    change IsSFiniteKernel ((BoundedlyFiniteMeasure.evalKernel (S := S)) ∘ₖ μ')
    infer_instance
  have hPmap_sfinite : SFinite (P.map η) := inferInstance
  have hswap : (campbellMeasure ξ η P).map Prod.swap = P.map η ⊗ₘ ρ := by
    refine (Measure.ext_iff_lintegral _).2 fun f hf ↦ ?_
    have hf_t : ∀ t : T, Measurable (fun s : S ↦ f (t, s)) := fun t ↦
      hf.comp (measurable_const.prodMk measurable_id)
    let F : T × BoundedlyFiniteMeasure S → ℝ≥0∞ := fun p ↦
      ∫⁻ s, f (p.1, s) ∂(BoundedlyFiniteMeasure.evalKernel (S := S) p.2)
    have hF : Measurable F := by
      let K : Kernel (T × BoundedlyFiniteMeasure S) S :=
        (BoundedlyFiniteMeasure.evalKernel (S := S)).comap Prod.snd measurable_snd
      have hK : IsSFiniteKernel K := inferInstance
      have hG : Measurable (fun q : (T × BoundedlyFiniteMeasure S) × S ↦ f (q.1.1, q.2)) :=
        hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      have h := hG.lintegral_kernel_prod_right' (κ := K)
      convert h using 1
      funext p
      rw [show K p = BoundedlyFiniteMeasure.evalKernel (S := S) (Prod.snd p) from
        Kernel.comap_apply _ _ p]
    have hL : ∫⁻ z : T × S, f z ∂((campbellMeasure ξ η P).map Prod.swap) =
        ∫⁻ ω, F (η ω, ξ' ω) ∂P := by
      calc
        ∫⁻ z : T × S, f z ∂((campbellMeasure ξ η P).map Prod.swap)
            = ∫⁻ w : S × T, f (Prod.swap w) ∂(campbellMeasure ξ η P) :=
                lintegral_map hf measurable_swap
        _ = ∫⁻ ω, ∫⁻ s, f (Prod.swap (s, η ω)) ∂(ξ ω) ∂P :=
                lintegral_campbellMeasure hξ hη (f := fun w : S × T ↦ f (Prod.swap w))
                  (hf.comp measurable_swap)
        _ = ∫⁻ ω, ∫⁻ s, f (η ω, s) ∂(ξ ω) ∂P := rfl
        _ = ∫⁻ ω, ∫⁻ s, f (η ω, s) ∂(BoundedlyFiniteMeasure.evalKernel (S := S) (ξ' ω)) ∂P := by
                refine lintegral_congr_ae ?_
                filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
                have hω' : BoundedlyFiniteMeasure.evalKernel (S := S) (ξ' ω) = ξ ω :=
                  Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
                rw [hω']
        _ = ∫⁻ ω, F (η ω, ξ' ω) ∂P := rfl
    have hR : ∫⁻ z : T × S, f z ∂(P.map η ⊗ₘ ρ) =
        ∫⁻ ω, F (η ω, ξ' ω) ∂P := by
      calc
        ∫⁻ z : T × S, f z ∂(P.map η ⊗ₘ ρ)
            = ∫⁻ t, ∫⁻ s, f (t, s) ∂(ρ t) ∂(P.map η) :=
                Measure.lintegral_compProd hf
        _ = ∫⁻ t, ∫⁻ m, F (t, m) ∂(μ' t) ∂(P.map η) := by
                refine lintegral_congr fun t ↦ ?_
                have hρt : ρ t =
                    (BoundedlyFiniteMeasure.evalKernel (S := S)) ∘ₘ (μ' t) := by
                  change ((BoundedlyFiniteMeasure.evalKernel (S := S)) ∘ₖ μ') t = _
                  exact Kernel.comp_apply _ _ t
                rw [hρt]
                rw [Measure.lintegral_bind (Kernel.aemeasurable _) (hf_t t).aemeasurable]
        _ = ∫⁻ z : T × BoundedlyFiniteMeasure S, F z ∂((P.map η) ⊗ₘ μ') :=
                (Measure.lintegral_compProd hF).symm
        _ = ∫⁻ z : T × BoundedlyFiniteMeasure S, F z ∂(P.map (fun ω ↦ (η ω, ξ' ω))) := by
                rw [compProd_map_condDistrib hη.aemeasurable hξ'_meas.aemeasurable]
        _ = ∫⁻ ω, F (η ω, ξ' ω) ∂P :=
                lintegral_map hF (hη.prodMk hξ'_meas)
    rw [hL, hR]
  refine ⟨ρ, hPmap_sfinite, hρ_sfinite, hswap⟩

end Kallenberg.Internal.PalmMeasures
