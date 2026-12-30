/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.MalliavinCalculus.AdaptedDerivatives
public import Kallenberg.MalliavinCalculus.BrownianIntegration
public import Kallenberg.MalliavinCalculus.ChaosDuality
public import Kallenberg.Internal.MalliavinCalculus.Commutator
public import Kallenberg.Internal.MalliavinCalculus.IntegralRows
public import Kallenberg.Internal.MalliavinCalculus.ItoEstimate
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
public import Kallenberg.Internal.MalliavinCalculus.ProductFields
public import Kallenberg.Internal.MalliavinCalculus.ProgressiveGradient
import all Kallenberg.Internal.MalliavinCalculus.ProgressiveGradient -- private monotonicity and completion lemmas
public import Kallenberg.Internal.MalliavinCalculus.ProgressiveRows
public import Kallenberg.Internal.MalliavinCalculus.TensorSections
import all Kallenberg.Internal.MalliavinCalculus.TensorSections -- private general section `L²` lemma
public import Kallenberg.Internal.MalliavinCalculus.TerminalDomain
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.StochasticCalculus.DefinitionChecks
public import Kallenberg.StochasticCalculus.MartingaleIntegral
import Kallenberg.Internal.Feller.DynkinFormula
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Malliavin derivatives of Brownian integrals on the half-line

The derivative of the terminal integral is the integrand plus the integral of the derivative of the
integrand. Commuting the derivative with the divergence gives this formula for the process and for
its truncation at time `t`. The integrals of the rows of the derivative are bounded in `L²` by the
rows, uniformly in time, so their fixed-time values and limits are square integrable jointly with
the parameter. See `Kallenberg.MalliavinCalculus.StochasticGradients`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.MalliavinCalculus

/-! ### Square integrability on a product from bounds on the sections -/

section Sections

variable {S α : Type*} [MeasurableSpace S] [MeasurableSpace α] {μ : Measure S} {ν : Measure α} [SFinite ν]

/-- The `L²` seminorm on a product is bounded by the `L²` seminorm of any bound on the `L²`
seminorms of the sections. -/
private theorem eLpNorm_prod_le {f : S × α → ℝ} (hf : AEStronglyMeasurable f (μ.prod ν)) {g : S → ℝ≥0∞}
    (hg : ∀ s, eLpNorm (fun y ↦ f (s, y)) 2 ν ≤ g s) :
    eLpNorm f 2 (μ.prod ν) ≤ (∫⁻ s, g s ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf, ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [lintegral_prod _ (hf.enorm.pow_const _)]
  refine lintegral_mono_ae ?_
  filter_upwards [hf.prodMk_left] with s hs
  have h : eLpNorm (fun y ↦ f (s, y)) 2 ν ^ (2 : ℝ) = ∫⁻ y, ‖f (s, y)‖ₑ ^ (2 : ℝ) ∂ν := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hs
  exact h.symm.trans_le (ENNReal.rpow_le_rpow (hg s) zero_le_two)

/-- A function whose sections are bounded in `L²` for times up to `c`, and vanish after `c`, is
square integrable on the product. -/
private theorem memLp_of_uniform {f : ℝ≥0 × α → ℝ} (hf : AEStronglyMeasurable f (lebesgueNNReal.prod ν)) {c : ℝ≥0}
    {C : ℝ≥0∞} (hC : C < ∞) (hle : ∀ t ≤ c, eLpNorm (fun y ↦ f (t, y)) 2 ν ≤ C) (h0 : ∀ t, c < t → ∀ y, f (t, y) = 0) :
    MemLp f 2 (lebesgueNNReal.prod ν) := by
  refine memLp_iff.2 ((eLpNorm_prod_le hf (g := (Set.Iic c).indicator fun _ ↦ C) fun t ↦ ?_).trans_lt ?_)
  · by_cases ht : t ≤ c
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 ht)]
      exact hle t ht
    · rw [show (fun y ↦ f (t, y)) = 0 from funext (h0 t (not_le.1 ht))]
      simp
  · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    have h : (fun t ↦ (Set.Iic c).indicator (fun _ ↦ C) t ^ (2 : ℝ)) = (Set.Iic c).indicator fun _ ↦ C ^ (2 : ℝ) := by
      funext t
      by_cases ht : t ∈ Set.Iic c
      · simp only [Set.indicator_of_mem ht]
      · simp only [Set.indicator_of_notMem ht]
        exact ENNReal.zero_rpow_of_pos two_pos
    rw [h, lintegral_indicator measurableSet_Iic, setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg zero_le_two hC.ne) (Kallenberg.Internal.Feller.lebesgueNNReal_Iic_lt_top c)

end Sections

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Cutting a process with a two-time derivative -/

section Cut

variable {μ : Measure ℝ≥0} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ}

omit [SigmaFinite μ] in
/-- The zero variable has the zero process as Malliavin derivative. -/
private theorem hasMalliavinDerivativeProcess_zero (hζ : IsIsonormal ζ P) :
    HasMalliavinDerivativeProcess ζ P (fun _ ↦ 0) fun _ _ ↦ 0 := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  refine ⟨0, hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (p := 2) (by norm_num) ?_,
    isLpProcessVersion_zero ζ P⟩
  refine ⟨0, Fin.elim0, fun _ ↦ (0 : ℝ), contDiff_const, ⟨0, fun i ↦ Fin.elim0 i⟩, rfl, ?_⟩
  funext ω
  simp

/-- A process with a two-time Malliavin derivative keeps one when it is set to zero after a time
`c`: the derivative is set to zero when its second time, that of the process, is after `c`. -/
theorem TerminalGradient.cut (hζ : IsIsonormal ζ P) {X : ℝ≥0 → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} {W : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (hX : MemMalliavinSobolevProcess ζ P X Y W) (c : ℝ≥0) :
    ∃ Y' : Ω → Lp ℝ 2 μ, MemMalliavinSobolevProcess ζ P (fun r ω ↦ if r ≤ c then X r ω else 0) Y'
      fun s r ω ↦ if r ≤ c then W s r ω else 0 := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  refine ProductFields.assemble hζ ?_ ?_ ?_
  · have hs : MeasurableSet {p : ℝ≥0 × Ω | p.1 ≤ c} := measurableSet_le (by fun_prop) (by fun_prop)
    exact hX.1.1.indicator hs.nullMeasurableSet
  · have hs : MeasurableSet {p : (ℝ≥0 × ℝ≥0) × Ω | p.1.2 ≤ c} := measurableSet_le (by fun_prop) (by fun_prop)
    exact hX.2.1.indicator hs.nullMeasurableSet
  · filter_upwards [hX.2.2.2] with r hr
    by_cases hrc : r ≤ c
    · simpa only [ite_eq_left hrc] using hr
    · simpa only [ite_eq_right hrc] using hasMalliavinDerivativeProcess_zero hζ

end Cut

/-! ### Bounds on Brownian integrals -/

/-- The integral of a square integrable process with respect to a Brownian motion is bounded in `L²`
by the process, at every time, and has an almost sure limit with the same bound. -/
private theorem integral_bounds [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (hc : 𝓕.IsCompleteFor P) {B V I : ℝ≥0 → Ω → ℝ} (hB : IsFiltrationBrownianReal 𝓕 P B)
    (hI : IsStochasticIntegral 𝓕 P B V I) (hV : MemLp (Function.uncurry V) 2 (lebesgueNNReal.prod P)) :
    (∀ r, eLpNorm (I r) 2 P ≤ eLpNorm (Function.uncurry V) 2 (lebesgueNNReal.prod P)) ∧
      ∃ γ : Ω → ℝ, (∀ᵐ ω ∂P, Tendsto (fun t ↦ I t ω) atTop (𝓝 (γ ω))) ∧
        eLpNorm γ 2 P ≤ eLpNorm (Function.uncurry V) 2 (lebesgueNNReal.prod P) := by
  obtain ⟨hBm, hBq⟩ := Kallenberg.isCovariation_brownian hB.isBrownianReal hB.hasIndepFutureIncrements
  obtain ⟨J, γ, hJ, hγ, hlim, -, hbd, -⟩ := ItoEstimate.integrate hc NNReal.continuous_coe NNReal.coe_mono
    Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal.le hBm hBq hI.integrand.isStronglyProgressive hV
  have hu := Kallenberg.isStochasticIntegral_unique hc hJ hI
  refine ⟨fun r ↦ ?_, γ, ?_, ?_⟩
  · rw [← eLpNorm_congr_ae (hu.mono fun ω h ↦ h r)]
    exact hbd r
  · filter_upwards [hlim, hu] with ω h1 h2
    exact h1.congr h2
  · have hJm (n : ℕ) : AEStronglyMeasurable (J n) P :=
      ((hJ.isContinuousLocalMartingale.stronglyAdapted (n : ℝ≥0)).mono (𝓕.le _)).aestronglyMeasurable
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n : ℕ ↦ J n) hJm γ hγ.aestronglyMeasurable ?_).trans ?_
    · filter_upwards [hlim] with ω h
      exact h.comp tendsto_natCast_atTop_atTop
    · exact liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hbd n)

/-! ### The derivative of a terminal integral -/

section Terminal

variable {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {B X J : ℝ≥0 → Ω → ℝ} {γ : Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}

/-- Let `X` have the two-time Malliavin derivative `W` and the Brownian integral `J`, with limit `γ`
at infinity, and let every row `W s` have the integral `K s`, with limit `G s`. If `G` is jointly
square integrable, then `X s + G s` is the derivative of `γ`. -/
theorem TerminalGradient.derivative (hζ : IsIsonormal ζ P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {Y : Ω → Lp ℝ 2 lebesgueNNReal} {W K : ℝ≥0 → ℝ≥0 → Ω → ℝ} {G : ℝ≥0 → Ω → ℝ}
    (hX : MemMalliavinSobolevProcess ζ P X Y W) (hJ : IsStochasticIntegral 𝓕 P B X J)
    (hγ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ J t ω) atTop (𝓝 (γ ω))) (hK : ∀ s, IsStochasticIntegral 𝓕 P B (W s) (K s))
    (hKG : ∀ s, ∀ᵐ ω ∂P, Tendsto (fun t ↦ K s t ω) atTop (𝓝 (G s ω)))
    (hG : MemLp (Function.uncurry G) 2 (lebesgueNNReal.prod P)) :
    HasMalliavinDerivativeProcess ζ P γ fun s ω ↦ X s ω + G s ω := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hL : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  obtain ⟨Y₁, hY₁, hdiv⟩ := TerminalDomain.terminal hζ hBζ h𝓕 hX.1.1 hJ hγ
  have hY : Y₁ =ᵐ[P] Y := by
    filter_upwards [ProcessRealization.section hY₁, ProcessRealization.section hX.1] with ω h1 h2
    exact Lp.ext (h1.symm.trans h2)
  have hW : MemLp (fun q : ℝ≥0 × ℝ≥0 × Ω ↦ W q.1 q.2.1 q.2.2) 2 (lebesgueNNReal.prod (lebesgueNNReal.prod P)) :=
    hX.2.1.comp_measurePreserving (measurePreserving_prodAssoc lebesgueNNReal lebesgueNNReal P).symm
  refine (Commutator.formula hζ hX ?_ hG).2 γ (hdiv.congr hY (ae_eq_refl _))
  filter_upwards [section_memLp_ae hW] with s hs
  exact TerminalDomain.terminal hζ hBζ h𝓕 hs (hK s) (hKG s)

/-- In the half-line form of [kallenberg2021], Theorem 21.29 (ii) and (iii), let `X` belong to the
Sobolev class, with stochastic integral `J` and almost-sure terminal value `γ`. Its derivative has a
version `W s r = D_s X_r`, progressive in `r` jointly with `s` and zero for `r ≤ s`. For every `s`,
`W s` has a stochastic integral `K s`, progressive in the same sense and zero up to time `s`, with
almost-sure limit `G s` at infinity. For every fixed `t`, `D_s J_t = X_s 1_{s ≤ t} + K s t` as a
process version of the derivative. The terminal derivative is `D_s γ = X_s + G s` in the same sense.
For every `c`, `J` restricted to `[0, c]` and extended by zero belongs to the Sobolev class, with
derivative `1_{t ≤ c}(X_s 1_{s ≤ t} + K s t)`. The process `J` need not be square integrable on the
whole half-line. -/
theorem exists_hasMalliavinDerivativeProcess_terminalIntegral
    {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {B X J : ℝ≥0 → Ω → ℝ} {γ : Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    (hJ : IsStochasticIntegral 𝓕 P B X J) (hγ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ J t ω) atTop (𝓝 (γ ω)))
    {Y : Ω → Lp ℝ 2 lebesgueNNReal} {W₀ : ℝ≥0 → ℝ≥0 → Ω → ℝ} (hX : MemMalliavinSobolevProcess ζ P X Y W₀) :
    ∃ (W K : ℝ≥0 → ℝ≥0 → Ω → ℝ) (G : ℝ≥0 → Ω → ℝ), MemMalliavinSobolevProcess ζ P X Y W ∧
      IsParamProgressive 𝓕 W ∧ (∀ s r : ℝ≥0, r ≤ s → ∀ ω : Ω, W s r ω = 0) ∧
      IsParamProgressive 𝓕 K ∧ (∀ s t : ℝ≥0, t ≤ s → ∀ ω : Ω, K s t ω = 0) ∧
      (∀ s, IsStochasticIntegral 𝓕 P B (W s) (K s)) ∧
      (∀ s, ∀ᵐ ω ∂P, Tendsto (fun t ↦ K s t ω) atTop (𝓝 (G s ω))) ∧
      (∀ c : ℝ≥0, ∃ Y' : Ω → Lp ℝ 2 lebesgueNNReal,
        MemMalliavinSobolevProcess ζ P (fun t ω ↦ if t ≤ c then J t ω else 0) Y'
          fun s t ω ↦ if t ≤ c then (if s ≤ t then X s ω else 0) + K s t ω else 0) ∧
      (∀ t, HasMalliavinDerivativeProcess ζ P (J t) fun s ω ↦ (if s ≤ t then X s ω else 0) + K s t ω) ∧
      HasMalliavinDerivativeProcess ζ P γ fun s ω ↦ X s ω + G s ω := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hL : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  obtain ⟨hB, hcomp, hrc, hfil, mb, ha⟩ := TerminalDomain.brownian hζ hBζ h𝓕 hJ
  -- the version of the derivative, and the integrals of its rows
  obtain ⟨W, hW, hWp', hW0, -, hWs⟩ := ProgressiveRows.rows MeasurableSet.univ (.of_forall fun _ ↦ Set.mem_univ _) le_rfl hζ
    mb hB.cont (fun t ↦ ⟨_, hBζ t⟩) hX (.of_forall ha)
  have hWp : IsParamProgressive 𝓕 W := by
    refine isParamProgressive_mono (fun s ↦ ?_) hWp'
    rw [eq_completionWithin_induced h𝓕 mb s]
    exact P.le_completionWithin _ ((Filtration.induced B mb).le s)
  obtain ⟨hBm, hBq⟩ := Kallenberg.isCovariation_brownian hfil.isBrownianReal hfil.hasIndepFutureIncrements
  obtain ⟨K, hKp, hK0, hK⟩ := IntegralRows.joint hcomp hWp hW0 fun s ↦ by
    obtain ⟨I, -, hI, -⟩ := ItoEstimate.integrate hcomp NNReal.continuous_coe NNReal.coe_mono
      Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal.le hBm hBq
      (Kallenberg.isParamProgressive_spec.1 W hWp s) (hWs s)
    exact ⟨I, hI⟩
  have hKm : Measurable fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ K p.1.1 p.1.2 p.2 := IntegralRows.measurable hKp
  have hKt (t : ℝ≥0) : Measurable fun p : ℝ≥0 × Ω ↦ K p.1 t p.2 :=
    hKm.comp (by fun_prop : Measurable fun p : ℝ≥0 × Ω ↦ ((p.1, t), p.2))
  -- the limits of the integrals
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ limUnder atTop fun n : ℕ ↦ K s n ω
  have hGm : StronglyMeasurable (Function.uncurry G) :=
    StronglyMeasurable.limUnder fun n : ℕ ↦ (hKt n).stronglyMeasurable
  have hbd (s : ℝ≥0) := integral_bounds hcomp hfil (hK s) (hWs s)
  have hG_eq (s : ℝ≥0) {g : Ω → ℝ} (hg : ∀ᵐ ω ∂P, Tendsto (fun t ↦ K s t ω) atTop (𝓝 (g ω))) : G s =ᵐ[P] g := by
    filter_upwards [hg] with ω h
    exact (h.comp tendsto_natCast_atTop_atTop).limUnder_eq
  have hKG (s : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (fun t ↦ K s t ω) atTop (𝓝 (G s ω)) := by
    obtain ⟨g, hg, -⟩ := (hbd s).2
    filter_upwards [hg, hG_eq s hg] with ω h1 h2
    rwa [h2]
  -- the joint bounds, uniform in time
  let N : ℝ≥0 → ℝ≥0∞ := fun s ↦ eLpNorm (Function.uncurry (W s)) 2 (lebesgueNNReal.prod P)
  let M : ℝ≥0∞ := (∫⁻ s, N s ^ (2 : ℝ) ∂lebesgueNNReal) ^ (1 / 2 : ℝ)
  have hM : M < ∞ := by
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    have hW' : MemLp (fun q : ℝ≥0 × ℝ≥0 × Ω ↦ W q.1 q.2.1 q.2.2) 2 (lebesgueNNReal.prod (lebesgueNNReal.prod P)) :=
      hW.2.1.comp_measurePreserving (measurePreserving_prodAssoc lebesgueNNReal lebesgueNNReal P).symm
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hW'.aestronglyMeasurable).1 hW'
    rw [ENNReal.toReal_ofNat, lintegral_prod _ (hW'.aestronglyMeasurable.enorm.pow_const _)] at h
    refine lt_of_eq_of_lt (lintegral_congr fun s ↦ ?_) h
    simpa [N, Function.uncurry_def] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) (hWs s).aestronglyMeasurable
  have hKM (t : ℝ≥0) : eLpNorm (fun p : ℝ≥0 × Ω ↦ K p.1 t p.2) 2 (lebesgueNNReal.prod P) ≤ M :=
    eLpNorm_prod_le (hKt t).aestronglyMeasurable fun s ↦ (hbd s).1 t
  have hG2 : MemLp (Function.uncurry G) 2 (lebesgueNNReal.prod P) := by
    refine memLp_iff.2 ((eLpNorm_prod_le hGm.aestronglyMeasurable (g := N) fun s ↦ ?_).trans_lt hM)
    obtain ⟨g, hg, hgN⟩ := (hbd s).2
    exact (eLpNorm_congr_ae (hG_eq s hg)).trans_le hgN
  -- the derivative at a fixed time
  have hJt (t : ℝ≥0) : HasMalliavinDerivativeProcess ζ P (J t) fun s ω ↦ (if s ≤ t then X s ω else 0) + K s t ω := by
    obtain ⟨Y', hY'⟩ := TerminalGradient.cut hζ hW t
    have hev (f : ℝ≥0 → ℝ) : Tendsto (fun r ↦ f (min r t)) atTop (𝓝 (f t)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop t] with r hr
      rw [min_eq_right hr]
    exact TerminalGradient.derivative hζ hBζ h𝓕 hY' (IntegralRows.stop hcomp hJ t)
      (.of_forall fun ω ↦ hev fun r ↦ J r ω) (fun s ↦ IntegralRows.stop hcomp (hK s) t)
      (fun s ↦ .of_forall fun ω ↦ hev fun r ↦ K s r ω) (memLp_iff.2 ((hKM t).trans_lt hM))
  refine ⟨W, K, G, hW, hWp, hW0, hKp, hK0, hK, hKG, fun c ↦ ?_, hJt,
    TerminalGradient.derivative hζ hBζ h𝓕 hW hJ hγ hK hKG hG2⟩
  refine ProductFields.assemble hζ ?_ ?_ (.of_forall fun t ↦ ?_)
  · -- the integral on a finite interval
    have hJm : AEStronglyMeasurable (Function.uncurry J) (lebesgueNNReal.prod P) := by
      obtain ⟨J', hJ', hJc⟩ := Kallenberg.exists_isStochasticIntegral hcomp hJ.integrator hJ.integrand
      have hm : Measurable (Function.uncurry J') := measurable_uncurry_of_continuous_of_measurable (fun ω ↦ (hJc ω).1)
        fun t ↦ ((hJ'.isContinuousLocalMartingale.stronglyAdapted t).mono (𝓕.le t)).measurable
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Kallenberg.isStochasticIntegral_unique hcomp hJ' hJ)] with p hp
      exact hp p.1
    have hs : MeasurableSet {p : ℝ≥0 × Ω | p.1 ≤ c} := measurableSet_le (by fun_prop) (by fun_prop)
    refine memLp_of_uniform (c := c) (hJm.indicator hs) hX.1.1 (fun t ht ↦ ?_) fun t ht ω ↦ ite_eq_right ht.not_ge
    refine Eq.trans_le ?_ ((integral_bounds hcomp hfil hJ hX.1.1).1 t)
    congr 1
    funext ω
    exact ite_eq_left ht
  · -- its derivative on a finite interval
    have hXm : Measurable (Function.uncurry X) :=
      IsStronglyProgressive.measurable_uncurry hJ.integrand.isStronglyProgressive
    let g : ℝ≥0 × ℝ≥0 × Ω → ℝ := fun q ↦
      if q.1 ≤ c then (if q.2.1 ≤ q.1 then X q.2.1 q.2.2 else 0) + K q.2.1 q.1 q.2.2 else 0
    have hgm : Measurable g := by
      refine Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (Measurable.add ?_ ?_) measurable_const
      · exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (hXm.comp measurable_snd) measurable_const
      · exact hKm.comp (by fun_prop : Measurable fun q : ℝ≥0 × ℝ≥0 × Ω ↦ ((q.2.1, q.1), q.2.2))
    have hg : MemLp g 2 (lebesgueNNReal.prod (lebesgueNNReal.prod P)) := by
      refine memLp_of_uniform (c := c) hgm.aestronglyMeasurable (ENNReal.add_lt_top.2 ⟨hX.1.1, hM⟩) (fun t ht ↦ ?_)
        fun t ht y ↦ ite_eq_right ht.not_ge
      have hs : MeasurableSet {p : ℝ≥0 × Ω | p.1 ≤ t} := measurableSet_le (by fun_prop) (by fun_prop)
      have he : (fun y : ℝ≥0 × Ω ↦ g (t, y)) =
          {p : ℝ≥0 × Ω | p.1 ≤ t}.indicator (Function.uncurry X) + fun p ↦ K p.1 t p.2 := by
        funext y
        exact ite_eq_left ht
      rw [he]
      exact (eLpNorm_add_le one_le_two).trans (add_le_add (eLpNorm_indicator_le _ hs.nullMeasurableSet) (hKM t))
    have hmp : MeasurePreserving (fun p : (ℝ≥0 × ℝ≥0) × Ω ↦ (p.1.2, p.1.1, p.2))
        ((lebesgueNNReal.prod lebesgueNNReal).prod P) (lebesgueNNReal.prod (lebesgueNNReal.prod P)) :=
      (measurePreserving_prodAssoc lebesgueNNReal lebesgueNNReal P).comp
        ((Measure.measurePreserving_swap (μ := lebesgueNNReal) (ν := lebesgueNNReal)).prod (MeasurePreserving.id P))
    exact hg.comp_measurePreserving hmp
  · by_cases ht : t ≤ c
    · simpa only [ite_eq_left ht] using hJt t
    · simpa only [ite_eq_right ht] using hasMalliavinDerivativeProcess_zero hζ

end Terminal

end Kallenberg.Internal.MalliavinCalculus
