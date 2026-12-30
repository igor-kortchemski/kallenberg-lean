/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.MalliavinCalculus.BrownianKernels
public import Kallenberg.Internal.MalliavinCalculus.PastProjection
import all Kallenberg.Internal.MalliavinCalculus.PastProjection -- private section L² lemma
public import Kallenberg.Internal.MalliavinCalculus.SupportTest
public import Kallenberg.Internal.MalliavinCalculus.TensorSections
import all Kallenberg.Internal.MalliavinCalculus.TensorSections -- private process-version and product-section helpers
public import Kallenberg.MalliavinCalculus.ProcessGraphs

/-! # Auxiliary results: Adapted derivatives for the raw past

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.AdaptedDerivatives`.

The two-time derivative `W t s` of a process adapted to a Brownian motion is, for almost all times,
measurable for the past of `s` up to null sets, and zero for `s < t`. It is hence almost everywhere
equal to its projection on the past, which has a progressive version; this version is then set to
zero for `s ≤ t`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}

/-! ### Null sets for two times and a sample point -/

section TwoTimes

variable [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Two almost everywhere measurable functions of two times and a sample point are almost everywhere
equal, if they are so on the successive sections. -/
private theorem ae_eq_of_nested {f g : (T × T) × Ω → ℝ} (hf : AEStronglyMeasurable f ((μ.prod μ).prod P))
    (hg : AEStronglyMeasurable g ((μ.prod μ).prod P))
    (h : ∀ᵐ s ∂μ, ∀ᵐ t ∂μ, ∀ᵐ ω ∂P, f ((t, s), ω) = g ((t, s), ω)) : f =ᵐ[(μ.prod μ).prod P] g := by
  have hS : MeasurableSet {x | hf.mk f x = hg.mk g x} :=
    measurableSet_eq_fun hf.stronglyMeasurable_mk.measurable hg.stronglyMeasurable_mk.measurable
  have hA : MeasurableSet {x : T × T | ∀ᵐ ω ∂P, hf.mk f (x, ω) = hg.mk g (x, ω)} :=
    measurable_measure_prodMk_left hS.compl (measurableSet_singleton 0)
  have hmk : ∀ᵐ x ∂(μ.prod μ).prod P, hf.mk f x = hg.mk g x := by
    rw [Measure.ae_prod_iff_ae_ae hS]
    have h' : ∀ᵐ s ∂μ, ∀ᵐ t ∂μ, ∀ᵐ ω ∂P, hf.mk f ((t, s), ω) = hg.mk g ((t, s), ω) := by
      filter_upwards [h, ae_ae_of_ae_prod_swap (Measure.ae_ae_of_ae_prod hf.ae_eq_mk),
        ae_ae_of_ae_prod_swap (Measure.ae_ae_of_ae_prod hg.ae_eq_mk)] with s h1 h2 h3
      filter_upwards [h1, h2, h3] with t h1 h2 h3
      filter_upwards [h1, h2, h3] with ω h1 h2 h3
      rw [← h2, ← h3, h1]
    have h2 := (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := μ) (measurable_swap hA)).2 h'
    exact (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae h2
  exact hf.ae_eq_mk.trans (EventuallyEq.trans hmk hg.ae_eq_mk.symm)

/-- For almost every second time, the sections of almost everywhere equal functions of two times and
a sample point are almost everywhere equal for the first time and the sample point. -/
private theorem ae_section_snd {f g : (T × T) × Ω → ℝ} (h : f =ᵐ[(μ.prod μ).prod P] g) :
    ∀ᵐ s ∂μ, (fun p : T × Ω ↦ f ((p.1, s), p.2)) =ᵐ[μ.prod P] fun p ↦ g ((p.1, s), p.2) := by
  have hmp : MeasurePreserving (fun q : T × T × Ω ↦ ((q.2.1, q.1), q.2.2)) (μ.prod (μ.prod P)) ((μ.prod μ).prod P) :=
    ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id P)).comp
      (measurePreserving_prodAssoc μ μ P).symm
  exact Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae h)

/-- A two-time process that is almost everywhere equal to a two-time Malliavin derivative is also
one. -/
private theorem memMalliavinSobolevProcess_congr {ζ : Lp ℝ 2 μ → Ω → ℝ} {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    {W W' : T → T → Ω → ℝ} (hW : MemMalliavinSobolevProcess ζ P X Y W)
    (h : (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2) =ᵐ[(μ.prod μ).prod P] fun p ↦ W' p.1.1 p.1.2 p.2) :
    MemMalliavinSobolevProcess ζ P X Y W' := by
  refine ⟨hW.1, hW.2.1.ae_eq h, hW.2.2.1.congr h, ?_⟩
  filter_upwards [hW.2.2.2, ae_section_snd h] with s ⟨V, hV, hU⟩ hs
  exact ⟨V, hV, isLpProcessVersion_congr_ae hU hs⟩

end TwoTimes

/-! ### The progressive version -/

/-- A process with a parameter, progressive jointly with the parameter, stays so when it is set to
zero at the times before the parameter. -/
private theorem isParamProgressive_mask {𝓕 : Filtration ℝ≥0 m} {V : ℝ≥0 → ℝ≥0 → Ω → ℝ} (hV : IsParamProgressive 𝓕 V) :
    IsParamProgressive 𝓕 fun t s ω ↦ if t < s then V t s ω else 0 := by
  intro r
  let _ : MeasurableSpace Ω := 𝓕 r
  have hs : MeasurableSet {p : (ℝ≥0 × Set.Iic r) × Ω | p.1.1 < (p.1.2 : ℝ≥0)} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  exact Measurable.ite hs (hV r) measurable_const

/-- Let `X` be a process with a Malliavin differentiable `L²`-valued version, such that every `X s`
is measurable for the past of a Brownian motion up to `s`, modulo null sets. Then the two-time
derivative of `X` has a version `W t s` that is progressive in `s` for the filtration that the
Brownian motion generates, without completion, jointly with the parameter `t`, and that vanishes for
all `s ≤ t` and every sample point. -/
theorem RawGradient.raw {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) (hB : IsBrownianReal B P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (hBm : ∀ t, Measurable (B t)) (h𝓕 : 𝓕 = Filtration.induced B hBm) {X : ℝ≥0 → Ω → ℝ} {Y : Ω → Lp ℝ 2 lebesgueNNReal}
    (hX : IsLpProcessVersion ζ P X Y) (hY : ∃ Z, HasMalliavinDerivativeHilbertValued ζ P 2 Y Z)
    (hXa : ∀ s, AEStronglyMeasurable[Filtration.induced B hBm s] (X s) P) :
    ∃ W : ℝ≥0 → ℝ≥0 → Ω → ℝ, MemMalliavinSobolevProcess ζ P X Y W ∧ IsParamProgressive 𝓕 W ∧
      ∀ t s : ℝ≥0, s ≤ t → ∀ ω : Ω, W t s ω = 0 := by
  subst h𝓕
  have hσ : SigmaFinite lebesgueNNReal := Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hpast (s : ℝ≥0) (f : Ω → ℝ) : AEStronglyMeasurable[Filtration.induced B hBm s] f P ↔
      AEStronglyMeasurable[supportedGaussianMeasurableSpace lebesgueNNReal ζ (Set.Iic s)] f P :=
    (BrownianKernels.past (Internal.JumpProcess.lebesgueNNReal_singleton 0) hBm hζ hζm (fun t ↦ ⟨_, hBζ t⟩) s f).1
  obtain ⟨W, hW⟩ := TensorSections.slice hζ hζm hX hY
  obtain ⟨V, hVp, hV2, hVW⟩ := PastProjection.project hBm hB.cont hW.2.1
  have hWi : ∀ᵐ p ∂lebesgueNNReal.prod lebesgueNNReal, MemLp (W p.1 p.2) 2 P :=
    section_memLp_ae (f := fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ W p.1.1 p.1.2 p.2) hW.2.1
  let V' : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun t s ω ↦ if t < s then V t s ω else 0
  have hV'm : AEStronglyMeasurable (fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ V' p.1.1 p.1.2 p.2)
      ((lebesgueNNReal.prod lebesgueNNReal).prod P) := by
    have hs : MeasurableSet {p : (ℝ≥0 × ℝ≥0) × Ω | p.1.1 < p.1.2} := measurableSet_lt (by fun_prop) (by fun_prop)
    exact hV2.aestronglyMeasurable.indicator hs
  have hnested : ∀ᵐ s ∂lebesgueNNReal, ∀ᵐ t ∂lebesgueNNReal, ∀ᵐ ω ∂P, W t s ω = V' t s ω := by
    filter_upwards [hW.2.2.2, ae_ae_of_ae_prod_swap hVW, ae_ae_of_ae_prod_swap hWi] with s h1 h2 h3
    have hne : ∀ᵐ t ∂lebesgueNNReal, t ≠ s := by
      rw [ae_iff]
      simpa using Internal.JumpProcess.lebesgueNNReal_singleton s
    filter_upwards [SupportTest.fixed hζ hζm h1 measurableSet_Iic ((hpast s _).1 (hXa s)), h2, h3, hne]
      with t ht hVt hWt hts
    rcases lt_or_gt_of_ne hts with hlt | hgt
    · have hc := condExp_of_aestronglyMeasurable' ((Filtration.induced B hBm).le s) ((hpast s _).2 ht.1)
        (hWt.integrable one_le_two)
      filter_upwards [hVt, hc] with ω hω1 hω2
      simp only [V', ite_eq_left hlt]
      exact hω2.symm.trans hω1.symm
    · filter_upwards [ht.2 (not_le.2 hgt)] with ω hω
      exact hω.trans (ite_eq_right hgt.not_gt).symm
  exact ⟨V', memMalliavinSobolevProcess_congr hW (ae_eq_of_nested hW.2.1.aestronglyMeasurable hV'm hnested),
    isParamProgressive_mask hVp, fun t s hst ω ↦ ite_eq_right hst.not_gt⟩

/-- [kallenberg2021], Corollary 21.13, for the filtration that the Brownian motion generates,
without completion: the process `X` is adapted to it, and the version of the derivative is
progressive for it. -/
theorem exists_memMalliavinSobolevProcess_isParamProgressive_of_adapted_induced {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) (hB : IsBrownianReal B P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (hBm : ∀ t, Measurable (B t)) (h𝓕 : 𝓕 = Filtration.induced B hBm) {X : ℝ≥0 → Ω → ℝ} {Y : Ω → Lp ℝ 2 lebesgueNNReal}
    (hX : IsLpProcessVersion ζ P X Y) (hY : ∃ Z, HasMalliavinDerivativeHilbertValued ζ P 2 Y Z) (hXa : Adapted 𝓕 X) :
    ∃ W : ℝ≥0 → ℝ≥0 → Ω → ℝ, MemMalliavinSobolevProcess ζ P X Y W ∧ IsParamProgressive 𝓕 W ∧
      ∀ t s : ℝ≥0, s ≤ t → ∀ ω : Ω, W t s ω = 0 :=
  RawGradient.raw hζ hζm hB hBζ hBm h𝓕 hX hY fun s ↦ by
    subst h𝓕
    exact (hXa s).stronglyMeasurable.aestronglyMeasurable

end Kallenberg.Internal.MalliavinCalculus
