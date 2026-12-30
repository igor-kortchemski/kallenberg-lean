/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.PathMeasureCalculus
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Internal.LocalTime.RevuzMeasureIntegral
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Auxiliary results: The Revuz measure of an integral functional

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.RevuzMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- For a bounded, measurable nonnegative density `f`, the integral `t ↦ ∫_0^t f(ω_s) ds`
along a continuous path `ω` is additive under path shifts:
`A_{s+t}(ω) = A_s(ω) + A_t(ω.shift s)`. -/
private theorem setIntegral_shift_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hf : Measurable f) (hb : ∃ C, ∀ x, f x ≤ C) (s t : ℝ≥0)
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    ∫ u in Set.Iic (s + t), (f (ω.1 u) : ℝ) ∂lebesgueNNReal =
      ∫ u in Set.Iic s, (f (ω.1 u) : ℝ) ∂lebesgueNNReal +
        ∫ u in Set.Iic t, (f ((ω.shift s).1 u) : ℝ) ∂lebesgueNNReal := by
  let y : ℝ≥0 → ℝ := fun u ↦ (f (ω.1 u) : ℝ)
  have hy : Measurable y := (hf.coe_nnreal_real).comp ω.2.measurable
  obtain ⟨C, hC⟩ := hb
  have hbdd : ∀ u : ℝ≥0, |y u| ≤ (C : ℝ) := fun u ↦ by
    dsimp only [y]
    rw [abs_of_nonneg (NNReal.coe_nonneg (f (ω.1 u)))]
    exact_mod_cast hC (ω.1 u)
  have hst : s ≤ s + t := le_self_add
  have hsub := Kallenberg.Internal.Feller.setIntegral_Iic_sub_setIntegral_Iic (y := y) hy (C := (C : ℝ)) hbdd hst
  rw [show s + t - s = t by exact add_tsub_cancel_left s t] at hsub
  have hshift : (∫ u in Set.Iic t, y (s + u) ∂lebesgueNNReal) =
      ∫ u in Set.Iic t, (f ((ω.shift s).1 u) : ℝ) ∂lebesgueNNReal := by
    refine setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
    dsimp only [y]
    change (f (ω.1 (s + u)) : ℝ) = (f (ω.1 (u + s)) : ℝ)
    rw [add_comm s u]
  rw [hshift] at hsub
  linarith [hsub]

set_option linter.style.haveILetI false in
/-- For fixed `t`, the integral `ω ↦ ∫_0^t f(ω_s) ds` of a measurable `f ≥ 0` along the
coordinate process is `𝓕_t`-measurable for the right-continuous filtration of continuous
paths. -/
private theorem measurable_setIntegral_Iic {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hf : Measurable f) (t : ℝ≥0) :
    Measurable[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous t]
      (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
        ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath E)) :=
    Filtration.pathRightCont (S := E) Continuous
  let mP : MeasurableSpace (ContinuousPath E) := 𝓕 t
  let mTP : MeasurableSpace (ℝ≥0 × ContinuousPath E) :=
    (inferInstance : MeasurableSpace ℝ≥0).prod mP
  letI : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hcont : ∀ ω : ContinuousPath E, Continuous fun s : ℝ≥0 ↦ ω.1 (min s t) := by
    intro ω
    exact ω.2.comp (continuous_id.min continuous_const)
  have hu_meas : ∀ s : ℝ≥0,
      @Measurable (ContinuousPath E) E mP (inferInstance : MeasurableSpace E)
        (fun ω : ContinuousPath E ↦ ω.1 (min s t)) := by
    intro s
    have hadapt : Measurable[𝓕 (min s t)] fun ω : ContinuousPath E ↦ ω.1 (min s t) :=
      adapted_pathRightCont (min s t)
    have hle : 𝓕 (min s t) ≤ 𝓕 t := 𝓕.mono (min_le_right s t)
    exact hadapt.mono hle le_rfl
  have huncurry : @Measurable (ℝ≥0 × ContinuousPath E) E mTP (inferInstance : MeasurableSpace E)
      (Function.uncurry fun s (ω : ContinuousPath E) ↦ ω.1 (min s t)) :=
    measurable_uncurry_of_continuous_of_measurable (m := mP)
      (u := fun s (ω : ContinuousPath E) ↦ ω.1 (min s t)) hcont hu_meas
  have hφ : @Measurable (ℝ≥0 × ContinuousPath E) ℝ≥0∞ mTP (inferInstance : MeasurableSpace ℝ≥0∞)
      (fun p : ℝ≥0 × ContinuousPath E ↦ (f (p.2.1 (min p.1 t)) : ℝ≥0∞)) :=
    @Measurable.comp (ℝ≥0 × ContinuousPath E) E ℝ≥0∞ mTP (inferInstance : MeasurableSpace E)
      (inferInstance : MeasurableSpace ℝ≥0∞) (fun x ↦ (f x : ℝ≥0∞))
      (Function.uncurry fun s (ω : ContinuousPath E) ↦ ω.1 (min s t))
      hf.coe_nnreal_ennreal huncurry
  let S : Set (ℝ≥0 × ContinuousPath E) := {q | q.1 ∈ Set.Iic t}
  have hfstT : @Measurable (ℝ≥0 × ContinuousPath E) ℝ≥0 mTP
      (inferInstance : MeasurableSpace ℝ≥0) Prod.fst :=
    @measurable_fst ℝ≥0 (ContinuousPath E) (inferInstance : MeasurableSpace ℝ≥0) mP
  have hS : @MeasurableSet (ℝ≥0 × ContinuousPath E) mTP S :=
    @measurableSet_preimage (ℝ≥0 × ContinuousPath E) ℝ≥0 Prod.fst mTP
      (inferInstance : MeasurableSpace ℝ≥0) (Set.Iic t) hfstT measurableSet_Iic
  have hφind : @Measurable (ℝ≥0 × ContinuousPath E) ℝ≥0∞ mTP (inferInstance : MeasurableSpace ℝ≥0∞)
      (S.indicator fun p : ℝ≥0 × ContinuousPath E ↦ (f (p.2.1 (min p.1 t)) : ℝ≥0∞)) :=
    @Measurable.indicator (ℝ≥0 × ContinuousPath E) ℝ≥0∞ S _ mTP (inferInstance : MeasurableSpace ℝ≥0∞)
      (inferInstance : Zero ℝ≥0∞) hφ hS
  have hIntMeas : @Measurable (ContinuousPath E) ℝ≥0∞ mP (inferInstance : MeasurableSpace ℝ≥0∞)
      (fun ω : ContinuousPath E ↦ ∫⁻ s : ℝ≥0,
        (S.indicator fun p : ℝ≥0 × ContinuousPath E ↦ (f (p.2.1 (min p.1 t)) : ℝ≥0∞)) (s, ω)
        ∂lebesgueNNReal) :=
    @Measurable.lintegral_prod_left' ℝ≥0 (ContinuousPath E)
      (inferInstance : MeasurableSpace ℝ≥0) mP lebesgueNNReal
      (inferInstance : SFinite lebesgueNNReal)
      (S.indicator fun p : ℝ≥0 × ContinuousPath E ↦ (f (p.2.1 (min p.1 t)) : ℝ≥0∞)) hφind
  let F : ContinuousPath E → ℝ≥0∞ := fun ω ↦
    ∫⁻ s in Set.Iic t, (f (ω.1 s) : ℝ≥0∞) ∂lebesgueNNReal
  have hIntEq : (fun ω : ContinuousPath E ↦ ∫⁻ s : ℝ≥0,
        (S.indicator fun p : ℝ≥0 × ContinuousPath E ↦ (f (p.2.1 (min p.1 t)) : ℝ≥0∞)) (s, ω)
        ∂lebesgueNNReal) = F := by
    funext ω
    dsimp only [F]
    have h1 : (fun s : ℝ≥0 ↦
        (S.indicator fun p : ℝ≥0 × ContinuousPath E ↦ (f (p.2.1 (min p.1 t)) : ℝ≥0∞)) (s, ω)) =
        (Set.Iic t).indicator (fun s : ℝ≥0 ↦ (f (ω.1 (min s t)) : ℝ≥0∞)) := by
      funext s
      by_cases hs : s ∈ Set.Iic t
      · have hmem : (s, ω) ∈ S := hs
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hs]
      · have hmem : (s, ω) ∉ S := hs
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hs]
    rw [h1, lintegral_indicator measurableSet_Iic]
    refine setLIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    have hmin : min s t = s := min_eq_left (Set.mem_Iic.mp hs)
    simp only [hmin]
  have hF : @Measurable (ContinuousPath E) ℝ≥0∞ mP (inferInstance : MeasurableSpace ℝ≥0∞) F := by
    rw [← hIntEq]
    exact hIntMeas
  have hAeq : (fun ω : ContinuousPath E ↦
        ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) = fun ω ↦ (F ω).toReal := by
    funext ω
    have hnonneg : 0 ≤ᵐ[lebesgueNNReal.restrict (Set.Iic t)] fun s : ℝ≥0 ↦ (f (ω.1 s) : ℝ) :=
      Filter.Eventually.of_forall fun s ↦ NNReal.coe_nonneg (f (ω.1 s))
    have haesm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ (f (ω.1 s) : ℝ))
        (lebesgueNNReal.restrict (Set.Iic t)) :=
      (hf.coe_nnreal_real.comp ω.2.measurable).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg haesm]
    congr 1
    exact lintegral_congr fun s ↦ ENNReal.ofReal_coe_nnreal
  rw [hAeq]
  exact hF.ennreal_toReal

set_option linter.style.haveILetI false in
/-- [kallenberg2021], before Lemma 29.20: the functional `A_t = ∫_0^t f(X_s) ds` of Brownian motion,
for a bounded, measurable `f ≥ 0`, is a continuous additive functional, and its Revuz measure has
the density `f`. -/
theorem revuzMeasure_integral_eq_withDensity {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f)
    (hb : ∃ C, ∀ x, f x ≤ C) :
    IsContinuousPathAdditiveFunctional Q (fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) ∧
      revuzMeasure volume Q (fun t ω ↦ ω.1 t)
          (fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) =
        volume.withDensity fun x ↦ (f x : ℝ≥0∞) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let A : ℝ≥0 → ContinuousPath E → ℝ :=
    fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal
  have hQF : IsTranslationFamily Q := isTranslationFamily_of_isBrownianFamily hQ
  letI : IsMarkovKernel Q := hQF.isMarkovKernel
  letI : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hA : IsContinuousPathAdditiveFunctional Q A :=
    { adapted := fun t ↦ measurable_setIntegral_Iic hf t
      ae_zero := fun _ ↦ Filter.Eventually.of_forall fun ω ↦
        pathMeasure_setIntegral_zero (fun s ↦ (f (ω.1 s) : ℝ))
      ae_monotone := fun _ ↦ Filter.Eventually.of_forall fun ω ↦
        pathMeasure_setIntegral_monotone (y := fun s ↦ f (ω.1 s))
          (hf.comp ω.2.measurable) (hb.imp fun C hC s ↦ hC (ω.1 s))
      ae_continuous := fun _ ↦ Filter.Eventually.of_forall fun ω ↦
        pathMeasure_setIntegral_continuous (y := fun s ↦ f (ω.1 s))
          (hf.comp ω.2.measurable) (hb.imp fun C hC s ↦ hC (ω.1 s))
      ae_eq_of_lifetime_le := fun _ ↦ Filter.Eventually.of_forall fun _ s _ hs _ ↦
        (not_le_of_gt (WithTop.coe_lt_top s) hs).elim
      ae_add := fun _ s ↦ Filter.Eventually.of_forall fun ω t _ ↦ setIntegral_shift_eq hf hb s t ω }
  refine ⟨hA, ?_⟩
  change revuzMeasure volume Q (fun t ω ↦ ω.1 t) A =
    volume.withDensity fun x ↦ (f x : ℝ≥0∞)
  refine Measure.ext fun D hD ↦ ?_
  let g : E → ℝ≥0∞ := D.indicator (1 : E → ℝ≥0∞)
  have hg : Measurable g := measurable_const.indicator hD
  have hL := lintegral_revuzMeasure hQ hA hg
  have hLHS : ∫⁻ y, g y ∂revuzMeasure volume Q (fun t ω ↦ ω.1 t) A =
      revuzMeasure volume Q (fun t ω ↦ ω.1 t) A D := by
    simpa [g] using (lintegral_indicator_one (μ := revuzMeasure volume Q (fun t ω ↦ ω.1 t) A) hD)
  have hpath (ω : ContinuousPath E) :
      pathMeasure (fun t ↦ A t ω) =
        lebesgueNNReal.withDensity (fun s ↦ (f (ω.1 s) : ℝ≥0∞)) := by
    have hy : Measurable fun s : ℝ≥0 ↦ f (ω.1 s) := hf.comp ω.2.measurable
    have hbω : ∃ C, ∀ s : ℝ≥0, f (ω.1 s) ≤ C := hb.imp fun C hC s ↦ hC (ω.1 s)
    exact pathMeasure_setIntegral_eq_withDensity hy hbω
  have hinner (ω : ContinuousPath E) :
      ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t ↦ A t ω) =
        ∫⁻ t in Set.Iic 1, (f (ω.1 t) : ℝ≥0∞) * g (ω.1 t) ∂lebesgueNNReal := by
    rw [hpath ω]
    have hdens : Measurable fun s : ℝ≥0 ↦ (f (ω.1 s) : ℝ≥0∞) :=
      hf.coe_nnreal_ennreal.comp ω.2.measurable
    have hgt : Measurable fun t : ℝ≥0 ↦ g (ω.1 t) := hg.comp ω.2.measurable
    rw [setLIntegral_withDensity_eq_setLIntegral_mul lebesgueNNReal hdens hgt measurableSet_Iic]
    simp only [Pi.mul_apply]
  have hRHS1 :
      ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t ↦ A t ω) ∂Q x =
        ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, (f (ω.1 t) : ℝ≥0∞) * g (ω.1 t)
          ∂lebesgueNNReal ∂Q x := by
    refine lintegral_congr fun _ ↦ lintegral_congr fun ω ↦ ?_
    exact hinner ω
  have heval_swap : Measurable fun p : ContinuousPath E × ℝ≥0 ↦ p.1.1 p.2 := by
    have h := measurable_uncurry_of_continuous_of_measurable
      (fun ω : ContinuousPath E ↦ ω.2) (measurable_continuousPath_eval (E := E))
    exact h.comp measurable_swap
  have hH : Measurable fun p : ContinuousPath E × ℝ≥0 ↦
      (f (p.1.1 p.2) : ℝ≥0∞) * g (p.1.1 p.2) :=
    (hf.coe_nnreal_ennreal.comp heval_swap).mul (hg.comp heval_swap)
  have hswapωt (x : E) :
      ∫⁻ ω, ∫⁻ t in Set.Iic 1, (f (ω.1 t) : ℝ≥0∞) * g (ω.1 t) ∂lebesgueNNReal ∂Q x =
        ∫⁻ t in Set.Iic 1, ∫⁻ ω, (f (ω.1 t) : ℝ≥0∞) * g (ω.1 t)
          ∂Q x ∂lebesgueNNReal :=
    lintegral_lintegral_swap (μ := Q x) (ν := lebesgueNNReal.restrict (Set.Iic 1))
      (f := fun ω t ↦ (f (ω.1 t) : ℝ≥0∞) * g (ω.1 t)) hH.aemeasurable
  have hKmeas : Measurable fun p : E × ℝ≥0 ↦
      ∫⁻ ω, (f (ω.1 p.2) : ℝ≥0∞) * g (ω.1 p.2) ∂Q p.1 := by
    let κ : Kernel (E × ℝ≥0) (ContinuousPath E) := Kernel.comap Q Prod.fst measurable_fst
    have hevalK : Measurable fun q : (E × ℝ≥0) × ContinuousPath E ↦ q.2.1 q.1.2 := by
      have hp : Measurable fun q : (E × ℝ≥0) × ContinuousPath E ↦ (q.2, q.1.2) :=
        measurable_snd.prodMk (measurable_snd.comp measurable_fst)
      exact heval_swap.comp hp
    have hHK : Measurable fun q : (E × ℝ≥0) × ContinuousPath E ↦
        (f (q.2.1 q.1.2) : ℝ≥0∞) * g (q.2.1 q.1.2) :=
      (hf.coe_nnreal_ennreal.comp hevalK).mul (hg.comp hevalK)
    have h := hHK.lintegral_kernel_prod_right' (κ := κ)
    simpa [κ] using h
  have hswapxt :
      ∫⁻ x, ∫⁻ t in Set.Iic 1, ∫⁻ ω, (f (ω.1 t) : ℝ≥0∞) * g (ω.1 t)
          ∂Q x ∂lebesgueNNReal ∂volume =
        ∫⁻ t in Set.Iic 1, ∫⁻ x, ∫⁻ ω, (f (ω.1 t) : ℝ≥0∞) * g (ω.1 t)
          ∂Q x ∂volume ∂lebesgueNNReal :=
    lintegral_lintegral_swap (μ := volume) (ν := lebesgueNNReal.restrict (Set.Iic 1))
      (f := fun x t ↦ ∫⁻ ω, (f (ω.1 t) : ℝ≥0∞) * g (ω.1 t) ∂Q x) hKmeas.aemeasurable
  have hφ : Measurable fun y : E ↦ (f y : ℝ≥0∞) * g y :=
    hf.coe_nnreal_ennreal.mul hg
  have hcomp (t : ℝ≥0) :
      ∫⁻ x, ∫⁻ ω, (f (ω.1 t) : ℝ≥0∞) * g (ω.1 t) ∂Q x ∂volume =
        ∫⁻ y, (f y : ℝ≥0∞) * g y ∂volume := by
    let ξ : ContinuousPath E → ℝ≥0∞ := fun ω ↦ (f (ω.1 0) : ℝ≥0∞) * g (ω.1 0)
    have hξ : Measurable ξ := hφ.comp (measurable_continuousPath_eval 0)
    have hshift := lintegral_lintegral_shift_volume hQ t hξ
    have hξshift : (fun ω : ContinuousPath E ↦ ξ (ω.shift t)) =
        fun ω ↦ (f (ω.1 t) : ℝ≥0∞) * g (ω.1 t) := by
      funext ω
      dsimp only [ξ]
      have h0 : (ω.shift t).1 0 = ω.1 t := by
        change ω.1 (0 + t) = ω.1 t
        rw [zero_add]
      rw [h0]
    have h1 : ∫⁻ x, ∫⁻ ω, (f (ω.1 t) : ℝ≥0∞) * g (ω.1 t) ∂Q x =
        ∫⁻ x, ∫⁻ ω, ξ (ω.shift t) ∂Q x := by
      refine lintegral_congr fun _ ↦ lintegral_congr fun ω ↦ ?_
      exact (congrFun hξshift ω).symm
    rw [h1, hshift]
    refine lintegral_congr fun x ↦ ?_
    have hae : ξ =ᵐ[Q x] fun _ ↦ (f x : ℝ≥0∞) * g x := by
      filter_upwards [hQF.ae_eval_zero x] with ω hω
      dsimp only [ξ]
      rw [hω]
    rw [lintegral_congr_ae hae, lintegral_const]
    simp
  have hRHS2 :
      ∫⁻ x, ∫⁻ t in Set.Iic 1, ∫⁻ ω, (f (ω.1 t) : ℝ≥0∞) * g (ω.1 t)
          ∂Q x ∂lebesgueNNReal ∂volume =
        ∫⁻ t in Set.Iic 1, ∫⁻ y, (f y : ℝ≥0∞) * g y ∂volume ∂lebesgueNNReal := by
    rw [hswapxt]
    refine setLIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
    exact hcomp t
  have hRHS3 :
      ∫⁻ t in Set.Iic 1, ∫⁻ y, (f y : ℝ≥0∞) * g y ∂volume ∂lebesgueNNReal =
        ∫⁻ y, (f y : ℝ≥0∞) * g y ∂volume := by
    rw [setLIntegral_const, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic (1 : ℝ≥0)]
    simp
  have hRHS4 :
      ∫⁻ y, (f y : ℝ≥0∞) * g y ∂volume =
        (volume.withDensity fun x ↦ (f x : ℝ≥0∞)) D := by
    have hΦind : (fun y : E ↦ (f y : ℝ≥0∞) * g y) =
        D.indicator (fun y : E ↦ (f y : ℝ≥0∞)) := by
      funext y
      by_cases hy : y ∈ D <;> simp [g, hy]
    rw [hΦind, lintegral_indicator hD, withDensity_apply _ hD]
  calc
    revuzMeasure volume Q (fun t ω ↦ ω.1 t) A D
        = ∫⁻ y, g y ∂revuzMeasure volume Q (fun t ω ↦ ω.1 t) A := hLHS.symm
    _ = ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t)
          ∂pathMeasure (fun t ↦ A t ω) ∂Q x := hL
    _ = ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, (f (ω.1 t) : ℝ≥0∞) * g (ω.1 t)
          ∂lebesgueNNReal ∂Q x := hRHS1
    _ = ∫⁻ x, ∫⁻ t in Set.Iic 1, ∫⁻ ω, (f (ω.1 t) : ℝ≥0∞) * g (ω.1 t)
          ∂Q x ∂lebesgueNNReal ∂volume := by
        refine lintegral_congr fun x ↦ ?_
        exact hswapωt x
    _ = ∫⁻ t in Set.Iic 1, ∫⁻ y, (f y : ℝ≥0∞) * g y ∂volume ∂lebesgueNNReal := hRHS2
    _ = ∫⁻ y, (f y : ℝ≥0∞) * g y ∂volume := hRHS3
    _ = (volume.withDensity fun x ↦ (f x : ℝ≥0∞)) D := hRHS4

end Kallenberg.Internal.LocalTime
