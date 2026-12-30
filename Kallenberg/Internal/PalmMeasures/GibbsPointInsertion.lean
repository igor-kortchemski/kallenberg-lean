/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.GibbsKernelConditioning
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Adding points with the Gibbs kernel

Proof of Theorem 31.15 (i) and Lemma 31.17 (i) of [kallenberg2021], stated in
`Kallenberg.PalmMeasures.GibbsKernels`. Both sides of the identity are written with a conditional
law of `1_B ξ` given `1_{Bᶜ} ξ`, by `restrict_compProd_gibbsKernel_eq`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

section Gibbs

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
  [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {G : Kernel (BoundedlyFiniteMeasure S) (BoundedlyFiniteMeasure S)}

/-- [kallenberg2021], Theorem 31.15 (i): for a bounded measurable set `B` and `f ≥ 0`,
`E ∫ Γ(dμ) f(ξ + μ) 1{ξ B = μ Bᶜ = 0} = E{f(ξ); P(ξ B = 0 | 1_{Bᶜ} ξ) > 0}`. -/
theorem lintegral_gibbsKernel_add_eq (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {f : Measure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in {ω | ξ ω B = 0}, ∫⁻ μ in {μ | (μ : Measure S) Bᶜ = 0}, f (ξ ω + μ) ∂(G (ξ ω).boundedlyFiniteVersion) ∂P =
      ∫⁻ ω in {ω | 0 < condVoidProb ξ B P ω}, f (ξ ω) ∂P := by
  classical
  have : StandardBorelSpace (BoundedlyFiniteMeasure S) := standardBorelSpace_boundedlyFiniteMeasure (S := S)
  have : Nonempty (BoundedlyFiniteMeasure S) := ⟨⟨0, inferInstance⟩⟩
  have : IsSFiniteKernel G := hG.isSFiniteKernel
  let ξ' : Ω → BoundedlyFiniteMeasure S := fun ω ↦ (ξ ω).boundedlyFiniteVersion
  let X : Ω → Measure S := fun ω ↦ (ξ ω).restrict Bᶜ
  let X' : Ω → BoundedlyFiniteMeasure S := fun ω ↦ ((ξ ω).restrict Bᶜ).boundedlyFiniteVersion
  let Y : Ω → BoundedlyFiniteMeasure S := fun ω ↦ ((ξ ω).restrict B).boundedlyFiniteVersion
  let κ : Kernel (Measure S) (BoundedlyFiniteMeasure S) := condDistrib Y X P
  have : IsMarkovKernel κ := by
    dsimp [κ]
    infer_instance
  have hξm : Measurable ξ := hξ.measurable
  have hX : Measurable X := (Internal.InfinitelyDivisible.measurable_restrict_measure hB.compl).comp hξm
  have hY : Measurable Y := measurable_boundedlyFiniteVersion_restrict hξm hB
  have hX' : Measurable X' := measurable_boundedlyFiniteVersion_restrict hξm hB.compl
  have hξ' : Measurable ξ' :=
    (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion (S := S)).comp hξm
  have hκ : HasCondDistrib Y X κ P := by
    refine ⟨(hX.prodMk hY).aemeasurable, ?_⟩
    exact (compProd_map_condDistrib hX.aemeasurable hY.aemeasurable).symm
  let U : Set (BoundedlyFiniteMeasure S) := {ν | (ν : Measure S) B = 0}
  let W : Set (BoundedlyFiniteMeasure S) := {μ | (μ : Measure S) Bᶜ = 0}
  have hU : MeasurableSet U := measurableSet_apply_eq_zero hB
  have hW : MeasurableSet W := measurableSet_apply_eq_zero hB.compl
  let pS : Measure S → ℝ≥0∞ := fun ν ↦
    κ ν {μ : BoundedlyFiniteMeasure S | (μ : Measure S) Set.univ = 0}
  have hpS : Measurable pS :=
    Kernel.measurable_coe κ (measurableSet_apply_eq_zero MeasurableSet.univ)
  let pM : BoundedlyFiniteMeasure S → ℝ≥0∞ := fun ν ↦ pS (ν : Measure S)
  have hpM : Measurable pM := hpS.comp measurable_toMeasure
  let Z : Set (BoundedlyFiniteMeasure S) := {ν | pM ν ≠ 0}
  have hZ : MeasurableSet Z := hpM (measurableSet_singleton 0).compl
  let F : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S → ℝ≥0∞ :=
    fun q ↦ f ((q.1 : Measure S) + (q.2 : Measure S))
  have hF : Measurable F := by
    refine hf.comp ?_
    exact (measurable_toMeasure.comp measurable_fst).add
      (measurable_toMeasure.comp measurable_snd)
  let E : Set Ω := {ω | ξ ω B = 0}
  have hE : MeasurableSet E :=
    ((Measure.measurable_coe hB).comp hξm) (measurableSet_singleton 0)
  let H : Ω → ℝ≥0∞ := fun ω ↦
    ∫⁻ μ in W, f (ξ ω + μ) ∂(G (ξ' ω))
  let H' : BoundedlyFiniteMeasure S → ℝ≥0∞ := fun ν ↦
    ∫⁻ μ in W, F (ν, μ) ∂(G ν)
  have hH' : Measurable H' := by
    have hFW : Measurable ((Set.univ ×ˢ W).indicator F) :=
      hF.indicator (MeasurableSet.univ.prod hW)
    have hmeas := hFW.lintegral_kernel_prod_right' (κ := G)
    convert hmeas using 1
    ext ν
    dsimp only [H']
    rw [← lintegral_indicator hW]
    refine lintegral_congr fun μ ↦ ?_
    simp [Set.indicator, F]
  have hH_ae : H =ᵐ[P] fun ω ↦ H' (ξ' ω) := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    have hc : (ξ' ω : Measure S) = ξ ω := by
      dsimp [ξ']
      exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
    simp only [H, H', F]
    rw [hc]
  let E' : Set Ω := ξ' ⁻¹' U
  have hE' : MeasurableSet E' := hξ' hU
  have hEE' : E =ᵐ[P] E' := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    have hc : (ξ' ω : Measure S) = ξ ω := by
      dsimp [ξ']
      exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
    simp only [E, E', U, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [hc]
  have hLHS_eq : (∫⁻ ω in E, H ω ∂P) = ∫⁻ ν in U, H' ν ∂(P.map ξ') := by
    have hH_on : ∀ᵐ ω ∂P, ω ∈ E → H ω = H' (ξ' ω) := by
      filter_upwards [hH_ae] with ω hω _
      exact hω
    rw [setLIntegral_congr_fun_ae hE hH_on, setLIntegral_congr hEE']
    exact (setLIntegral_map hU hH' hξ').symm
  have hLHS_comp : (∫⁻ ω in E, H ω ∂P) =
      ∫⁻ q, F q ∂(((P.map ξ') ⊗ₘ G).restrict (U ×ˢ W)) := by
    rw [hLHS_eq]
    dsimp only [H']
    exact (Measure.setLIntegral_compProd hF hU hW).symm
  have hcomp := restrict_compProd_gibbsKernel_eq hξ hG hB hBb hκ
  have hcomp' :
      ((P.map ξ') ⊗ₘ G).restrict (U ×ˢ W) =
        ((P.map X').restrict Z) ⊗ₘ
          κ.comap BoundedlyFiniteMeasure.toMeasure measurable_toMeasure := by
    simpa only [ξ', X', U, W, Z, pM, pS] using hcomp
  have hLHS_final : (∫⁻ ω in E, H ω ∂P) =
      ∫⁻ ν in Z, ∫⁻ μ, F (ν, μ) ∂(κ (ν : Measure S)) ∂(P.map X') := by
    rw [hLHS_comp, hcomp', Measure.lintegral_compProd hF]
    refine lintegral_congr fun ν ↦ ?_
    rw [Kernel.comap_apply]
  have hcond := ae_condDistrib_apply_eq_condVoidProb (κ := κ) hξ.toIsRandomMeasure hB hκ
  let T : Set Ω := {ω | pS (X ω) ≠ 0}
  have hT : MeasurableSet T := (hpS.comp hX) (measurableSet_singleton 0).compl
  have hS_T : {ω | 0 < condVoidProb ξ B P ω} =ᵐ[P] T := by
    filter_upwards [hcond] with ω hω
    dsimp only [T, pS, X] at hω ⊢
    simp only [Set.mem_ofPred_eq]
    rw [hω]
    exact propext pos_iff_ne_zero
  have hξ_XY : ∀ᵐ ω ∂P, f (ξ ω) = f (X ω + (Y ω : Measure S)) := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    have : (ξ ω).IsBoundedlyFinite := hω
    have hYcoe : (Y ω : Measure S) = (ξ ω).restrict B := by
      dsimp only [Y]
      exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite
        (μ := (ξ ω).restrict B) inferInstance
    have hadd : (ξ ω).restrict Bᶜ + (ξ ω).restrict B = ξ ω :=
      Measure.restrict_compl_add_restrict hB
    rw [← hadd, ← hYcoe]
  have hRHS_T : (∫⁻ ω in {ω | 0 < condVoidProb ξ B P ω}, f (ξ ω) ∂P)
      = ∫⁻ ω in T, f (X ω + (Y ω : Measure S)) ∂P := by
    rw [setLIntegral_congr hS_T]
    refine setLIntegral_congr_fun_ae hT ?_
    filter_upwards [hξ_XY] with ω hω _
    exact hω
  let Q : Measure S × BoundedlyFiniteMeasure S → ℝ≥0∞ := fun q ↦
    if pS q.1 ≠ 0 then f (q.1 + (q.2 : Measure S)) else 0
  have hQ : Measurable Q := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (hpS.comp measurable_fst) (measurableSet_singleton 0).compl
    · exact hf.comp (measurable_fst.add (measurable_toMeasure.comp measurable_snd))
  have hRHS_Q : (∫⁻ ω in T, f (X ω + (Y ω : Measure S)) ∂P)
      = ∫⁻ ω, Q (X ω, Y ω) ∂P := by
    rw [← lintegral_indicator hT (fun ω ↦ f (X ω + (Y ω : Measure S)))]
    refine lintegral_congr fun ω ↦ ?_
    simp [Q, T, Set.indicator]
  have hRHS_comp : (∫⁻ ω, Q (X ω, Y ω) ∂P)
      = ∫⁻ ν, ∫⁻ μ, Q (ν, μ) ∂(κ ν) ∂(P.map X) := by
    rw [← lintegral_map hQ (hX.prodMk hY), hκ.map_eq]
    exact Measure.lintegral_compProd hQ
  have hXcoe : (fun ω ↦ (X' ω : Measure S)) =ᵐ[P] X := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    have : (ξ ω).IsBoundedlyFinite := hω
    have hbc : ((ξ ω).restrict Bᶜ).IsBoundedlyFinite := inferInstance
    dsimp only [X', X]
    exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbc
  have hmapX : P.map X = (P.map X').map BoundedlyFiniteMeasure.toMeasure := by
    rw [(Measure.map_congr hXcoe).symm]
    exact (Measure.map_map measurable_toMeasure hX').symm
  have hRHS_map : (∫⁻ ν, ∫⁻ μ, Q (ν, μ) ∂(κ ν) ∂(P.map X))
      = ∫⁻ ν : BoundedlyFiniteMeasure S, ∫⁻ μ, Q ((ν : Measure S), μ) ∂(κ (ν : Measure S)) ∂(P.map X') := by
    rw [hmapX]
    exact lintegral_map (μ := P.map X') (hQ.lintegral_kernel_prod_right' (κ := κ))
      measurable_toMeasure
  have hRHS_final :
      (∫⁻ ν : BoundedlyFiniteMeasure S, ∫⁻ μ, Q ((ν : Measure S), μ) ∂(κ (ν : Measure S)) ∂(P.map X'))
      = ∫⁻ ν in Z, ∫⁻ μ, F (ν, μ) ∂(κ (ν : Measure S)) ∂(P.map X') := by
    rw [← lintegral_indicator hZ (fun ν : BoundedlyFiniteMeasure S ↦
      ∫⁻ μ, F (ν, μ) ∂(κ (ν : Measure S)))]
    refine lintegral_congr fun ν ↦ ?_
    by_cases hν : pM ν ≠ 0
    · rw [Set.indicator_of_mem (show ν ∈ Z from hν)]
      refine lintegral_congr fun μ ↦ ?_
      dsimp only [Q, F, pM] at hν ⊢
      rw [ite_eq_left hν]
    · rw [Set.indicator_of_notMem (show ν ∉ Z from hν)]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun μ ↦ ?_)
      dsimp only [Q, pM] at hν ⊢
      rw [ite_eq_right hν]
      rfl
  have hRHS_eq : (∫⁻ ω in {ω | 0 < condVoidProb ξ B P ω}, f (ξ ω) ∂P)
      = ∫⁻ ν in Z, ∫⁻ μ, F (ν, μ) ∂(κ (ν : Measure S)) ∂(P.map X') := by
    rw [hRHS_T, hRHS_Q, hRHS_comp, hRHS_map, hRHS_final]
  exact hLHS_final.trans hRHS_eq.symm

/-- [kallenberg2021], Lemma 31.17 (i): under condition (Σ), the right-hand side of Theorem 31.15 (i)
is `E f(ξ)`. The process need not be simple. -/
theorem lintegral_gibbsKernel_add_eq_of_hasPosCondVoidProb (hξ : IsPointProcess ξ P) (hG : IsGibbsKernel G ξ P)
    (hpos : HasPosCondVoidProb ξ P) {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) {f : Measure S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω in {ω | 0 < condVoidProb ξ B P ω}, f (ξ ω) ∂P = ∫⁻ ω, f (ξ ω) ∂P ∧
      ∫⁻ ω in {ω | ξ ω B = 0}, ∫⁻ μ in {μ | (μ : Measure S) Bᶜ = 0}, f (ξ ω + μ) ∂(G (ξ ω).boundedlyFiniteVersion) ∂P =
        ∫⁻ ω, f (ξ ω) ∂P := by
  have hA : ∫⁻ ω in {ω | 0 < condVoidProb ξ B P ω}, f (ξ ω) ∂P = ∫⁻ ω, f (ξ ω) ∂P := by
    have hS_univ : {ω | 0 < condVoidProb ξ B P ω} =ᵐ[P] Set.univ := by
      filter_upwards [hpos B hB hBb] with ω hω
      simp [hω]
    simpa using setLIntegral_congr (μ := P) (f := fun ω ↦ f (ξ ω)) hS_univ
  refine ⟨hA, ?_⟩
  rw [lintegral_gibbsKernel_add_eq hξ hG hB hBb hf, hA]

end Gibbs

end Kallenberg.Internal.PalmMeasures
