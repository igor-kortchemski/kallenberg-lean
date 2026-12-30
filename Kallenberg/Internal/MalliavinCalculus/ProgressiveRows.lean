/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.MalliavinCalculus.ChaosDuality
public import Kallenberg.MalliavinCalculus.AdaptedDerivatives
public import Kallenberg.MalliavinCalculus.BrownianIntegration
public import Kallenberg.Internal.MalliavinCalculus.BrownianKernels
public import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
public import Kallenberg.Internal.MalliavinCalculus.IntegralRows
public import Kallenberg.Internal.MalliavinCalculus.PastProjection
public import Kallenberg.Internal.MalliavinCalculus.RawGradient
import all Kallenberg.Internal.MalliavinCalculus.RawGradient -- private null-set, congruence and masking lemmas
public import Kallenberg.Internal.MalliavinCalculus.SupportTest

/-! # Auxiliary results: Adapted gradients and exceptional rows

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.StochasticGradients`.

The two-time derivative `W s r` of a process adapted to a Brownian motion has a version that is
progressive in `r` jointly with `s`, vanishes for `r ≤ s` and for `r` outside a given set of full
measure, and whose rows `W s` are all square integrable: the exceptional rows, whose parameters form
a null set, are replaced by zero. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.MalliavinCalculus

/-! ### Masking a process with a parameter -/

section Mask

variable {Ω : Type*} {m : MeasurableSpace Ω} {S : Type*} [MeasurableSpace S]

/-- A process with a parameter, progressive jointly with the parameter, stays so when it is set to
zero for the parameters outside a measurable set and at the times outside a measurable set. -/
private theorem isParamProgressive_ite_mem {𝓕 : Filtration ℝ≥0 m} {V : S → ℝ≥0 → Ω → ℝ} (hV : IsParamProgressive 𝓕 V)
    {A : Set S} (hA : MeasurableSet A) {D : Set ℝ≥0} (hD : MeasurableSet D) [∀ s r, Decidable (s ∈ A ∧ r ∈ D)] :
    IsParamProgressive 𝓕 fun s r ω ↦ if s ∈ A ∧ r ∈ D then V s r ω else 0 := by
  intro t
  let _ : MeasurableSpace Ω := 𝓕 t
  have hs : MeasurableSet {p : (S × Set.Iic t) × Ω | p.1.1 ∈ A ∧ (p.1.2 : ℝ≥0) ∈ D} :=
    (hA.preimage (by fun_prop : Measurable fun p : (S × Set.Iic t) × Ω ↦ p.1.1)).inter
      (hD.preimage (by fun_prop : Measurable fun p : (S × Set.Iic t) × Ω ↦ (p.1.2 : ℝ≥0)))
  exact Measurable.ite hs (hV t) measurable_const

end Mask

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ≥0} [SigmaFinite μ]
  {ζ : Lp ℝ 2 μ → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- For a jointly square integrable function of two times and a sample point, almost every value at
two times is integrable. -/
private theorem ae_integrable_section {W : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (hW : MemLp (fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ W p.1.1 p.1.2 p.2) 2 ((μ.prod μ).prod P)) :
    ∀ᵐ p ∂μ.prod μ, Integrable (W p.1 p.2) P := by
  filter_upwards [hW.integrable_sq.prod_right_ae, hW.aestronglyMeasurable.prodMk_left] with p h1 h2
  exact ((memLp_two_iff_integrable_sq h2).2 h1).integrable one_le_two

/-- The derivative of an adapted process has a progressive version that vanishes up to the
parameter: the version for an isonormal process with measurable coordinates and a measure without
mass at points. -/
private theorem exists_progressive_version (hμ : ∀ s, μ {s} = 0) (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    (hm : ∀ t, Measurable (B t)) (hc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hb : ∀ t, ∃ ht : μ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    {X : ℝ≥0 → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} {W : ℝ≥0 → ℝ≥0 → Ω → ℝ} (hW : MemMalliavinSobolevProcess ζ P X Y W)
    (ha : ∀ᵐ r ∂μ, AEStronglyMeasurable[Filtration.induced B hm r] (X r) P) :
    ∃ V, MemMalliavinSobolevProcess ζ P X Y V ∧ IsParamProgressive (Filtration.induced B hm) V ∧
      ∀ s r, r ≤ s → ∀ ω, V s r ω = 0 := by
  have hpast (s : ℝ≥0) (f : Ω → ℝ) : AEStronglyMeasurable[Filtration.induced B hm s] f P ↔
      AEStronglyMeasurable[supportedGaussianMeasurableSpace μ ζ (Set.Iic s)] f P :=
    (BrownianKernels.past (hμ 0) hm hζ hζm hb s f).1
  obtain ⟨V, hVp, hV2, hVW⟩ := PastProjection.project hm hc hW.2.1
  let V' : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun t s ω ↦ if t < s then V t s ω else 0
  have hV'm : AEStronglyMeasurable (fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ V' p.1.1 p.1.2 p.2) ((μ.prod μ).prod P) := by
    have hs : MeasurableSet {p : (ℝ≥0 × ℝ≥0) × Ω | p.1.1 < p.1.2} := measurableSet_lt (by fun_prop) (by fun_prop)
    exact hV2.aestronglyMeasurable.indicator hs
  have hnested : ∀ᵐ s ∂μ, ∀ᵐ t ∂μ, ∀ᵐ ω ∂P, W t s ω = V' t s ω := by
    filter_upwards [hW.2.2.2, ha, ae_ae_of_ae_prod_swap hVW, ae_ae_of_ae_prod_swap (ae_integrable_section hW.2.1)]
      with s h1 has h2 h3
    have hne : ∀ᵐ t ∂μ, t ≠ s := by
      rw [ae_iff]
      simpa using hμ s
    filter_upwards [SupportTest.fixed hζ hζm h1 measurableSet_Iic ((hpast s _).1 has), h2, h3, hne]
      with t ht hVt hWt hts
    rcases lt_or_gt_of_ne hts with hlt | hgt
    · have hcond := condExp_of_aestronglyMeasurable' ((Filtration.induced B hm).le s) ((hpast s _).2 ht.1) hWt
      filter_upwards [hVt, hcond] with ω hω1 hω2
      simp only [V', ite_eq_left hlt]
      exact hω2.symm.trans hω1.symm
    · filter_upwards [ht.2 (not_le.2 hgt)] with ω hω
      exact hω.trans (ite_eq_right hgt.not_gt).symm
  exact ⟨V', memMalliavinSobolevProcess_congr hW (ae_eq_of_nested hW.2.1.aestronglyMeasurable hV'm hnested),
    isParamProgressive_mask hVp, fun t s hst ω ↦ ite_eq_right hst.not_gt⟩

/-- Let `X` be a square integrable process with a two-time Malliavin derivative, such that almost
every `X r` is measurable for the past of the Brownian motion `B` up to `r`, modulo null sets. Let
`D` be a measurable set of times of full measure. Then the derivative of `X` has a version `W s r`
that is progressive in `r` for the filtration that `B` generates, without completion, jointly with
the parameter `s`; that vanishes at every sample point for `r ≤ s` and for `r` outside `D`; and
whose row `W s` is square integrable for every `s`, without exception. -/
theorem ProgressiveRows.rows {D : Set ℝ≥0} (hmD : MeasurableSet D) (hD : ∀ᵐ r ∂μ, r ∈ D) (hμ : μ ≤ lebesgueNNReal)
    (hζ : IsIsonormal ζ P) (hm : ∀ t, Measurable (B t)) (hc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hb : ∀ t, ∃ ht : μ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    {X : ℝ≥0 → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} {W₀ : ℝ≥0 → ℝ≥0 → Ω → ℝ} (hx : MemMalliavinSobolevProcess ζ P X Y W₀)
    (ha : ∀ᵐ r ∂μ, AEStronglyMeasurable[Filtration.induced B hm r] (X r) P) :
    ∃ W, MemMalliavinSobolevProcess ζ P X Y W ∧ IsParamProgressive (Filtration.induced B hm) W ∧
      (∀ s r, r ≤ s → ∀ ω, W s r ω = 0) ∧ (∀ s r, r ∉ D → W s r = 0) ∧
      ∀ s, MemLp (Function.uncurry (W s)) 2 (μ.prod P) := by
  classical
  have hμ0 (s : ℝ≥0) : μ {s} = 0 := le_antisymm ((hμ {s}).trans (Internal.JumpProcess.lebesgueNNReal_singleton s).le) zero_le
  obtain ⟨Z, hZ, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  obtain ⟨V, hV, hVp, hV0⟩ := exists_progressive_version hμ0 hZ hZm hm hc
    (fun t ↦ ⟨(hb t).choose, (hb t).choose_spec.trans (e _)⟩) ((CoordinateVersions.sobolev e).1 hx) ha
  have hVm : Measurable fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ V p.1.1 p.1.2 p.2 := IntegralRows.measurable hVp
  have hVm' : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ V q.1 q.2.1 q.2.2 :=
    hVm.comp (by fun_prop : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ ((q.1, q.2.1), q.2.2))
  -- the rows of finite energy
  let A : Set ℝ≥0 := {s | ∫⁻ q, ‖V s q.1 q.2‖ₑ ^ (2 : ℝ) ∂μ.prod P < ∞}
  have hEm : Measurable fun s ↦ ∫⁻ q, ‖V s q.1 q.2‖ₑ ^ (2 : ℝ) ∂μ.prod P :=
    (hVm'.enorm.pow_const (2 : ℝ)).lintegral_prod_right'
  have hAm : MeasurableSet A := measurableSet_lt hEm measurable_const
  have hA : ∀ᵐ s ∂μ, s ∈ A := by
    refine ae_lt_top hEm ?_
    have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hV.2.1.aestronglyMeasurable).1 hV.2.1
    have h3 := (measurePreserving_prodAssoc μ μ P).lintegral_comp (hVm'.enorm.pow_const (2 : ℝ))
    rw [lintegral_prod _ (hVm'.enorm.pow_const (2 : ℝ)).aemeasurable] at h3
    exact (h3.symm.trans_lt h2).ne
  let W : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun s r ω ↦ if s ∈ A ∧ r ∈ D then V s r ω else 0
  have hWp : IsParamProgressive (Filtration.induced B hm) W := isParamProgressive_ite_mem hVp hAm hmD
  have hWm : Measurable fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ W p.1.1 p.1.2 p.2 := IntegralRows.measurable hWp
  have hVW : (fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ V p.1.1 p.1.2 p.2) =ᵐ[(μ.prod μ).prod P] fun p ↦ W p.1.1 p.1.2 p.2 := by
    refine ae_eq_of_nested hVm.aestronglyMeasurable hWm.aestronglyMeasurable ?_
    filter_upwards [hD] with r hr
    filter_upwards [hA] with s hs
    exact .of_forall fun ω ↦ (ite_eq_left ⟨hs, hr⟩).symm
  refine ⟨W, (CoordinateVersions.sobolev e).2 (memMalliavinSobolevProcess_congr hV hVW), hWp, ?_, ?_, ?_⟩
  · intro s r hrs ω
    simp only [W, hV0 s r hrs ω, ite_self]
  · intro s r hr
    funext ω
    exact ite_eq_right fun h ↦ hr h.2
  · intro s
    have hWs : Measurable (Function.uncurry (W s)) :=
      hWm.comp (by fun_prop : Measurable fun q : ℝ≥0 × Ω ↦ ((s, q.1), q.2))
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hWs.aestronglyMeasurable]
    by_cases hs : s ∈ A
    · refine lt_of_le_of_lt (lintegral_mono fun q ↦ ?_) hs
      by_cases hq : q.1 ∈ D
      · simp [Function.uncurry, W, hs, hq]
      · simp [Function.uncurry, W, hq]
    · simp [Function.uncurry, W, hs]

end Kallenberg.Internal.MalliavinCalculus
