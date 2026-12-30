/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.MalliavinCalculus.AdaptedDerivatives
public import Kallenberg.MalliavinCalculus.BrownianIntegration
public import Kallenberg.MalliavinCalculus.ChaosDuality
public import Kallenberg.Internal.MalliavinCalculus.AdaptedVersion
public import Kallenberg.Internal.MalliavinCalculus.Commutator
public import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
public import Kallenberg.Internal.MalliavinCalculus.IntegralRows
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
public import Kallenberg.Internal.MalliavinCalculus.ProductFields
public import Kallenberg.Internal.MalliavinCalculus.ProgressiveRows
public import Kallenberg.Internal.MalliavinCalculus.RawTerminal
public import Kallenberg.Internal.MalliavinCalculus.StoppedDomain
public import Kallenberg.Internal.MalliavinCalculus.TerminalGradient
import all Kallenberg.Internal.MalliavinCalculus.TerminalGradient -- private `eLpNorm_prod_le`
import Kallenberg.Internal.Feller.DynkinFormula
public import Kallenberg.StochasticCalculus.DefinitionChecks
public import Kallenberg.StochasticCalculus.MartingaleIntegral
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Malliavin derivatives of Brownian integrals on the unit interval

The derivative of a Brownian integral is the integrand up to the terminal time plus the integral of
the derivative of the integrand. The integrals are progressive for the completed filtration, which
gives joint measurability for the completed sample σ-field. They have jointly measurable versions
for the original sample σ-field up to null sets of the product measure, which suffices for
integration. See `Kallenberg.MalliavinCalculus.StochasticGradients`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-! ### From the completed σ-field to the original one -/

/-- A function of a parameter and a sample point that is jointly measurable for the completed
σ-field of the sample space is measurable up to null sets of every product measure, for the original
σ-field. -/
theorem StoppedGradient.descend {S : Type*} [MeasurableSpace S] {ρ : Measure S} [SFinite P] {f : S × Ω → ℝ}
    (hf : Measurable fun p : S × NullMeasurableSpace Ω P ↦ f (p.1, p.2)) : AEStronglyMeasurable f (ρ.prod P) := by
  have hle : (inferInstance : MeasurableSpace S).prod (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace (S × Ω) (ρ.prod P))) := by
    refine sup_le ?_ ?_
    · rintro _ ⟨A, hA, rfl⟩
      exact (measurable_fst hA : MeasurableSet (Prod.fst ⁻¹' A : Set (S × Ω))).nullMeasurableSet
    · rintro _ ⟨A, hA, rfl⟩
      have hA' : NullMeasurableSet (α := Ω) A P := hA
      have hq : QuasiMeasurePreserving (Prod.snd : S × Ω → Ω) (ρ.prod P) P := Measure.quasiMeasurePreserving_snd
      exact hA'.preimage hq
  have h : NullMeasurable f (ρ.prod P) := fun s hs ↦ hle _ (hf hs)
  exact h.aemeasurable.aestronglyMeasurable

/-- A process with a parameter that is progressive for a filtration, jointly with the parameter, is
so for the completed filtration. -/
theorem StoppedGradient.progressive {S : Type*} [MeasurableSpace S] {𝓕 : Filtration ℝ≥0 m} {V : S → ℝ≥0 → Ω → ℝ}
    (hV : IsParamProgressive 𝓕 V) : IsParamProgressive (𝓕.completed P) V := fun t ↦
  (hV t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (P.le_completionWithin (𝓕 t) (𝓕.le t)))) le_rfl

section UnitInterval

/-- Lebesgue measure on the unit interval, as a measure on the half-line. -/
local notation "ν₁" => (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0)))

/-- A stochastic integral for the completed filtration and measure is jointly measurable in the time
and the sample point, up to null sets of a product measure, for the original σ-field. -/
theorem StoppedGradient.integral_aestronglyMeasurable [IsProbabilityMeasure P] {𝓖 : Filtration ℝ≥0 m} {B X J : ℝ≥0 → Ω → ℝ}
    (hrc : (𝓖.completed P).IsRightContinuous) (hc : (𝓖.completed P).IsCompleteFor P.completion)
    (hJ : IsStochasticIntegral (𝓖.completed P) P.completion B X J) (ρ : Measure ℝ≥0) :
    AEStronglyMeasurable (Function.uncurry J) (ρ.prod P) := by
  have hPc : IsProbabilityMeasure P.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  obtain ⟨J', hJ', hJc⟩ := Kallenberg.exists_isStochasticIntegral hc hJ.integrator hJ.integrand
  have hm : Measurable fun p : ℝ≥0 × NullMeasurableSpace Ω P ↦ J' p.1 p.2 :=
    measurable_uncurry_of_continuous_of_measurable (fun ω ↦ (hJc ω).1)
      fun t ↦ ((hJ'.isContinuousLocalMartingale.stronglyAdapted t).mono ((𝓖.completed P).le t)).measurable
  refine (StoppedGradient.descend (Ω := Ω) (P := P) (f := fun p ↦ J' p.1 p.2) hm).congr ?_
  have h : ∀ᵐ ω ∂P, ∀ t, J' t ω = J t ω :=
    Kallenberg.Internal.BrownianCalculus.ae_completion_iff.1 (Kallenberg.isStochasticIntegral_unique hc hJ' hJ)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with p hp
  exact hp p.1

/-- Let the isonormal process `ζ` on `L²([0,1])` generate `B`. Let `X` have the two-time Malliavin
derivative `W` and the integral `J`, and let every row `W s` be square integrable, with integral
`K s`. If the integrals of the rows up to time `t` are jointly square integrable, then
`X s 1_{s ≤ t} + K s t` is the derivative of `J t`. -/
theorem StoppedGradient.derivative {ζ : Lp ℝ 2 ν₁ → Ω → ℝ} (hζ : IsIsonormal ζ P) {B X J : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t))
    (hBζ : ∀ t, ∃ ht : ν₁ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    (hJ : IsStochasticIntegral ((Filtration.induced B hBm).completed P) P.completion B X J)
    {Y : Ω → Lp ℝ 2 ν₁} {W K : ℝ≥0 → ℝ≥0 → Ω → ℝ} (hX : MemMalliavinSobolevProcess ζ P X Y W)
    (hW : ∀ s, MemLp (Function.uncurry (W s)) 2 (Measure.prod ν₁ P))
    (hK : ∀ s, IsStochasticIntegral ((Filtration.induced B hBm).completed P) P.completion B (W s) (K s)) (t : ℝ≥0)
    (hKt : MemLp (fun p : ℝ≥0 × Ω ↦ K p.1 t p.2) 2 (Measure.prod ν₁ P)) :
    HasMalliavinDerivativeProcess ζ P (J t) fun s ω ↦ (if s ≤ t then X s ω else 0) + K s t ω := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hL : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  obtain ⟨Y', hY'⟩ := TerminalGradient.cut hζ hX t
  obtain ⟨Y₁, hY₁, hdiv, -⟩ := StoppedDomain.cutoff hζ hBm hBζ hX.1.1 hJ t
  have hY : Y₁ =ᵐ[P] Y' := by
    filter_upwards [ProcessRealization.section hY₁, ProcessRealization.section hY'.1] with ω h1 h2
    exact Lp.ext (h1.symm.trans h2)
  refine (Commutator.formula (G := fun s ↦ K s t) hζ hY' (.of_forall fun s ↦ ?_) hKt).2 (J t)
    (hdiv.congr hY (ae_eq_refl _))
  obtain ⟨V, hV, hVdiv, -⟩ := StoppedDomain.cutoff hζ hBm hBζ (hW s) (hK s) t
  exact ⟨V, hV, hVdiv⟩

/-- [kallenberg2021], Theorem 21.29 (ii) and (iii), in the setting of
`exists_memMalliavinSobolevProcess_iff_exists_hasMalliavinDerivative_integral`. If `X` is in the
Sobolev class, its derivative has a version `W s r = D_s X_r` that is progressive in `r`, jointly
with `s`, and vanishes for `r ≤ s`. Every process `W s` has a stochastic integral `K s`; since `W s`
vanishes up to time `s`, `K s t` is the integral of `D_s X_r` over `s < r ≤ t`. The version `K` is
progressive in `t`, jointly with `s`, and it is zero for `t ≤ s`. The integral process `J` is in the
Sobolev class, and every `J t` is differentiable. For every `t`, for almost every `s ≤ 1`, almost
surely, `D_s J_t = X_s 1_{s ≤ t} + K s t`. -/
theorem exists_hasMalliavinDerivativeProcess_stochasticIntegral
    {ζ : Lp ℝ 2 ν₁ → Ω → ℝ} (hζ : IsIsonormal ζ P) {B X J : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hBζ : ∀ t, ∃ ht : ν₁ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    (hJ : IsStochasticIntegral ((Filtration.induced B hBm).completed P) P.completion B X J)
    {Y : Ω → Lp ℝ 2 ν₁} {W₀ : ℝ≥0 → ℝ≥0 → Ω → ℝ} (hX : MemMalliavinSobolevProcess ζ P X Y W₀) :
    ∃ W K : ℝ≥0 → ℝ≥0 → Ω → ℝ, MemMalliavinSobolevProcess ζ P X Y W ∧
      IsParamProgressive ((Filtration.induced B hBm).completed P) W ∧
      (∀ s r : ℝ≥0, r ≤ s → ∀ ω : Ω, W s r ω = 0) ∧
      IsParamProgressive ((Filtration.induced B hBm).completed P) K ∧
      (∀ s t : ℝ≥0, t ≤ s → ∀ ω : Ω, K s t ω = 0) ∧
      (∀ s, IsStochasticIntegral ((Filtration.induced B hBm).completed P) P.completion B (W s) (K s)) ∧
      (∃ Y' : Ω → Lp ℝ 2 ν₁, MemMalliavinSobolevProcess ζ P J Y'
        fun s t ω ↦ (if s ≤ t then X s ω else 0) + K s t ω) ∧
      ∀ t, HasMalliavinDerivativeProcess ζ P (J t) fun s ω ↦ (if s ≤ t then X s ω else 0) + K s t ω := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hPc : IsProbabilityMeasure P.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  have hL : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hBc : ∀ᵐ ω ∂P, Continuous (B · ω) := Kallenberg.Internal.BrownianCalculus.ae_completion_iff.1 hJ.integrator.continuous
  obtain ⟨hc, hrc, hB, hcov⟩ := AdaptedVersion.usual hζ hBm hBζ hBc
  -- the version of the derivative, and the integrals of its rows
  obtain ⟨W, hW, hWp', hW0, hW1, hWs⟩ := ProgressiveRows.rows (D := Set.Iic 1) measurableSet_Iic
    (ae_restrict_mem measurableSet_Iic) Measure.restrict_le_self hζ hBm hBc hBζ hX (.of_forall (StoppedDomain.adapted hBm hJ))
  have hWp : IsParamProgressive ((Filtration.induced B hBm).completed P) W := StoppedGradient.progressive hWp'
  have hWs' (s : ℝ≥0) : MemLp (Function.uncurry (W s)) 2 (lebesgueNNReal.prod P) := by
    have hs : MeasurableSet (Set.Iic (1 : ℝ≥0) ×ˢ (Set.univ : Set Ω)) := measurableSet_Iic.prod .univ
    have h := hWs s
    rw [Measure.restrict_prod_eq_prod_univ, ← memLp_indicator_iff_restrict hs.nullMeasurableSet] at h
    refine (congrArg (fun f ↦ MemLp f 2 (lebesgueNNReal.prod P)) (funext fun p ↦ ?_)).mp h
    by_cases hp : p.1 ≤ 1
    · exact Set.indicator_of_mem (s := Set.Iic (1 : ℝ≥0) ×ˢ (Set.univ : Set Ω)) ⟨hp, trivial⟩ _
    · rw [Set.indicator_of_notMem fun h ↦ hp h.1]
      exact (congrFun (hW1 s p.1 hp) p.2).symm
  obtain ⟨Z, hZ, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  obtain ⟨K, hKp, hK0, hK⟩ := IntegralRows.joint hc hWp hW0 fun s ↦ by
    obtain ⟨-, I, -, -, hI, -⟩ := RawTerminal.stopped hZ hZm
      (fun t ↦ ⟨(hBζ t).choose, (hBζ t).choose_spec.trans (e _)⟩) hBm rfl (hWs' s)
      (Kallenberg.isParamProgressive_spec.1 W hWp' s) (fun r hr ↦ hW1 s r hr.not_ge) hrc hc hB hcov
    exact ⟨I, hI⟩
  -- the joint measurability of the integrals, for the original σ-field
  have hKm : Measurable fun p : (ℝ≥0 × ℝ≥0) × NullMeasurableSpace Ω P ↦ K p.1.1 p.1.2 p.2 := IntegralRows.measurable hKp
  have hKt (t : ℝ≥0) : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ K p.1 t p.2) (Measure.prod ν₁ P) :=
    StoppedGradient.descend (hKm.comp (by fun_prop : Measurable fun p : ℝ≥0 × NullMeasurableSpace Ω P ↦ ((p.1, t), p.2)))
  -- the joint bounds, uniform in time
  let N : ℝ≥0 → ℝ≥0∞ := fun s ↦ eLpNorm (Function.uncurry (W s)) 2 (Measure.prod ν₁ P)
  let M : ℝ≥0∞ := (∫⁻ s, N s ^ (2 : ℝ) ∂ν₁) ^ (1 / 2 : ℝ)
  have hM : M < ∞ := by
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    have hW' : MemLp (fun q : ℝ≥0 × ℝ≥0 × Ω ↦ W q.1 q.2.1 q.2.2) 2 (Measure.prod ν₁ (Measure.prod ν₁ P)) :=
      hW.2.1.comp_measurePreserving (measurePreserving_prodAssoc ν₁ ν₁ P).symm
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hW'.aestronglyMeasurable).1 hW'
    rw [ENNReal.toReal_ofNat, lintegral_prod _ (hW'.aestronglyMeasurable.enorm.pow_const _)] at h
    refine lt_of_eq_of_lt (lintegral_congr fun s ↦ ?_) h
    simpa [N, Function.uncurry_def] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) (hWs s).aestronglyMeasurable
  have hKM (t : ℝ≥0) : eLpNorm (fun p : ℝ≥0 × Ω ↦ K p.1 t p.2) 2 (Measure.prod ν₁ P) ≤ M :=
    eLpNorm_prod_le (hKt t) fun s ↦ by
      obtain ⟨-, -, -, h⟩ := StoppedDomain.cutoff hζ hBm hBζ (hWs s) (hK s) t
      have hs : MeasurableSet {p : ℝ≥0 × Ω | p.1 ≤ t} := measurable_fst measurableSet_Iic
      exact h.trans (eLpNorm_indicator_le (Function.uncurry (W s)) hs.nullMeasurableSet)
  -- the derivative at a fixed time
  have hJt (t : ℝ≥0) : HasMalliavinDerivativeProcess ζ P (J t) fun s ω ↦ (if s ≤ t then X s ω else 0) + K s t ω :=
    StoppedGradient.derivative hζ hBm hBζ hJ hW hWs hK t (memLp_iff.2 ((hKM t).trans_lt hM))
  -- a uniform bound on the sections gives square integrability, since the unit interval has finite measure
  have hfin {C : ℝ≥0∞} (hC : C < ∞) : (∫⁻ _, C ^ (2 : ℝ) ∂ν₁) ^ (1 / 2 : ℝ) < ∞ := by
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg zero_le_two hC.ne) (Kallenberg.Internal.Feller.lebesgueNNReal_Iic_lt_top 1)
  refine ⟨W, K, hW, hWp, hW0, hKp, hK0, hK, ProductFields.assemble hζ ?_ ?_ (.of_forall hJt), hJt⟩
  · refine memLp_iff.2 ((eLpNorm_prod_le (StoppedGradient.integral_aestronglyMeasurable hrc hc hJ _) fun t ↦ ?_).trans_lt
      (hfin (memLp_iff.1 hX.1.1)))
    obtain ⟨-, -, -, h⟩ := StoppedDomain.cutoff hζ hBm hBζ hX.1.1 hJ t
    have hs : MeasurableSet {p : ℝ≥0 × Ω | p.1 ≤ t} := measurable_fst measurableSet_Iic
    exact h.trans (eLpNorm_indicator_le (Function.uncurry X) hs.nullMeasurableSet)
  · let g : ℝ≥0 × ℝ≥0 × Ω → ℝ := fun q ↦ (if q.2.1 ≤ q.1 then X q.2.1 q.2.2 else 0) + K q.2.1 q.1 q.2.2
    have hgm : AEStronglyMeasurable g (Measure.prod ν₁ (Measure.prod ν₁ P)) := by
      have hs : MeasurableSet {q : ℝ≥0 × ℝ≥0 × Ω | q.2.1 ≤ q.1} := measurableSet_le (by fun_prop) (by fun_prop)
      have h1 : AEStronglyMeasurable (fun q : ℝ≥0 × ℝ≥0 × Ω ↦ X q.2.1 q.2.2) (Measure.prod ν₁ (Measure.prod ν₁ P)) :=
        hX.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have h2 : AEStronglyMeasurable (fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ K p.1.2 p.1.1 p.2) ((Measure.prod ν₁ ν₁).prod P) :=
        StoppedGradient.descend
          (hKm.comp (by fun_prop : Measurable fun p : (ℝ≥0 × ℝ≥0) × NullMeasurableSpace Ω P ↦ ((p.1.2, p.1.1), p.2)))
      exact (h1.indicator hs).add (h2.comp_measurePreserving (measurePreserving_prodAssoc ν₁ ν₁ P).symm)
    have hg : MemLp g 2 (Measure.prod ν₁ (Measure.prod ν₁ P)) := by
      refine memLp_iff.2 ((eLpNorm_prod_le hgm fun t ↦ ?_).trans_lt
        (hfin (ENNReal.add_lt_top.2 ⟨memLp_iff.1 hX.1.1, hM⟩)))
      have hs : MeasurableSet {p : ℝ≥0 × Ω | p.1 ≤ t} := measurable_fst measurableSet_Iic
      exact (eLpNorm_add_le (f := {p : ℝ≥0 × Ω | p.1 ≤ t}.indicator (Function.uncurry X)) (g := fun p ↦ K p.1 t p.2)
        one_le_two).trans (add_le_add (eLpNorm_indicator_le _ hs.nullMeasurableSet) (hKM t))
    have hmp : MeasurePreserving (fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ (p.1.2, p.1.1, p.2))
        ((Measure.prod ν₁ ν₁).prod P) (Measure.prod ν₁ (Measure.prod ν₁ P)) :=
      (measurePreserving_prodAssoc ν₁ ν₁ P).comp
        ((Measure.measurePreserving_swap (μ := ν₁) (ν := ν₁)).prod (MeasurePreserving.id P))
    exact hg.comp_measurePreserving hmp

end UnitInterval

end Kallenberg.Internal.MalliavinCalculus
