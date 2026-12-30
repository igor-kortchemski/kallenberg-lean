/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosDuality
public import Kallenberg.MalliavinCalculus.AdaptedDerivatives
public import Kallenberg.MalliavinCalculus.BrownianIntegration
public import Kallenberg.Internal.BrownianCalculus.Covariance
public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
import all Kallenberg.Internal.BrownianCalculus.BrownianFiltration -- private `measurable_of_isCompleteInducedFiltration`
public import Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral
import all Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral -- private `isFiltrationBrownianReal_of_isCompleteInducedFiltration`
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
import all Kallenberg.Internal.MalliavinCalculus.CoordinateVersions -- private `isLpProcessVersion_iff`
public import Kallenberg.Internal.MalliavinCalculus.DivergenceSeries
public import Kallenberg.Internal.MalliavinCalculus.GradientSeries
public import Kallenberg.Internal.MalliavinCalculus.KernelNorm
public import Kallenberg.Internal.MalliavinCalculus.LastSlot
public import Kallenberg.Internal.MalliavinCalculus.PastKernels
public import Kallenberg.Internal.MalliavinCalculus.ProcessEnergy
public import Kallenberg.Internal.MalliavinCalculus.ProcessIsometry
public import Kallenberg.Internal.MalliavinCalculus.ProcessSeries
public import Kallenberg.Internal.MalliavinCalculus.ProgressiveGradient
import all Kallenberg.Internal.MalliavinCalculus.ProgressiveGradient -- private `eq_completionWithin_induced`
public import Kallenberg.StochasticCalculus.MartingaleIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Auxiliary results: Malliavin energies of an adapted process and its divergence

The kernels of an adapted square-integrable process are supported on the past, so full
symmetrization of the kernel of order `n` divides its squared norm by `n + 1`. The energy series of
the divergence is the sum of the energy series of the process and the convergent series of the
squared norms of its chaos projections. Thus the process and its divergence are Malliavin
differentiable together. See `Kallenberg.MalliavinCalculus.StochasticGradients`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-! ### The energies of an adapted process and of its divergence -/

section Criterion

variable {μ : Measure ℝ≥0} {ζ : Lp ℝ 2 μ → Ω → ℝ} {B X : ℝ≥0 → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} {γ : Ω → ℝ}

/-- For an adapted process with kernels `fₙ`, the chaos projection of order `n + 1` of its
divergence has the squared norm `n! ‖fₙ‖²`, which is that of the term of order `n` of the process.
-/
theorem TerminalDomain.norm_sq [SigmaFinite μ] (hμ : μ ≤ lebesgueNNReal) (hζ : IsIsonormal ζ P)
    (hm : ∀ h, Measurable (ζ h)) (mb : ∀ t, Measurable (B t))
    (hb : ∀ t, ∃ ht : μ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    (ha : ∀ᵐ r ∂μ, AEStronglyMeasurable[Filtration.induced B mb r] (X r) P) (hX : IsLpProcessVersion ζ P X Y)
    {f : ∀ n : ℕ, (Fin (n + 1) → ℝ≥0) → ℝ} (hf : HasProcessChaosExpansion hζ X f) (hγ : HasDivergence ζ P Y γ)
    (h : MemLp γ 2 P) (n : ℕ) :
    ‖chaosProjection hζ (n + 1) (h.toLp γ)‖ ^ 2 =
      (n.factorial : ℝ) * ∫ x, f n x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hz : μ {0} = 0 :=
    le_antisymm ((hμ {0}).trans (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0).le) zero_le
  have hfn : MemLp (f n) 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ) := (hf.2.2.choose_spec.1 n).1
  have hE := LastSlot.energy hμ hfn (hf.2.1 n) (PastKernels.support hz hζ hm mb hb ha hf n)
  rw [(DivergenceSeries.orders hζ hX hf hγ h).2 n, (kernelIntegral_symmetrizedKernel hζ hfn).1,
    (KernelNorm.spec hζ hfn).1, ← hE, Nat.factorial_succ]
  push_cast
  ring

/-- The criterion for an isonormal process with measurable coordinates. -/
private theorem criterion_of_measurable [SigmaFinite μ] (hμ : μ ≤ lebesgueNNReal) (hζ : IsIsonormal ζ P)
    (hm : ∀ h, Measurable (ζ h)) (mb : ∀ t, Measurable (B t))
    (hb : ∀ t, ∃ ht : μ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    (ha : ∀ᵐ r ∂μ, AEStronglyMeasurable[Filtration.induced B mb r] (X r) P) (hX : IsLpProcessVersion ζ P X Y)
    (hγ : HasDivergence ζ P Y γ) :
    (∃ W, MemMalliavinSobolevProcess ζ P X Y W) ↔ ∃ U, HasMalliavinDerivative ζ P 2 γ U := by
  obtain ⟨f, -, -, hf⟩ := exists_hasProcessChaosExpansion hζ hX
  have h : MemLp γ 2 P := hγ.2.1.1
  have hmem : h.toLp γ ∈ lpMeas ℝ ℝ (processMeasurableSpace ζ) 2 P :=
    mem_lpMeas_iff_aestronglyMeasurable.2 (hγ.2.1.2.congr h.coeFn_toLp.symm)
  have hclass : (∃ U, HasMalliavinDerivative ζ P 2 γ U) ↔ ∃ U, HasMalliavinDerivative ζ P 2 (h.toLp γ) U :=
    exists_congr fun U ↦ ⟨fun hU ↦ hU.congr h.coeFn_toLp.symm (ae_eq_refl _),
      fun hU ↦ hU.congr h.coeFn_toLp (ae_eq_refl _)⟩
  have hS := (hasSum_norm_sq_of_hasProcessChaosExpansion hζ hf).summable
  rw [ProcessEnergy.criterion hζ hX hf, hclass, (GradientSeries.criterion hζ ⟨h.toLp γ, hmem⟩).1,
    ← summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) * ‖chaosProjection hζ n (h.toLp γ)‖ ^ 2) 1]
  have hterm (n : ℕ) : ((n + 1 : ℕ) : ℝ) * ‖chaosProjection hζ (n + 1) (h.toLp γ)‖ ^ 2 =
      (n : ℝ) * (n.factorial : ℝ) * (∫ x, f n x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ) +
        (n.factorial : ℝ) * ∫ x, f n x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ := by
    rw [TerminalDomain.norm_sq hμ hζ hm mb hb ha hX hf hγ h n]
    push_cast
    ring
  simp only [hterm]
  exact ⟨fun h1 ↦ h1.add hS, fun h1 ↦ (h1.sub hS).congr fun n ↦ add_sub_cancel_right _ _⟩

/-- Let `ζ` be an isonormal process on `L²(μ)`, for a measure `μ` on the half-line dominated by
Lebesgue measure, and let `B` be the process that it generates. For a square integrable process `X`,
adapted to `B` up to null sets, with divergence `γ`, the process `X` has a jointly square integrable
two-time Malliavin derivative if and only if `γ` has an `L²` Malliavin derivative. The coordinates
of `ζ` are not assumed measurable. -/
theorem TerminalDomain.criterion (hμ : μ ≤ lebesgueNNReal) (hζ : IsIsonormal ζ P) (mb : ∀ t, Measurable (B t))
    (hb : ∀ t, ∃ ht : μ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    (ha : ∀ᵐ r ∂μ, AEStronglyMeasurable[Filtration.induced B mb r] (X r) P) (hX : IsLpProcessVersion ζ P X Y)
    (hγ : HasDivergence ζ P Y γ) :
    (∃ W, MemMalliavinSobolevProcess ζ P X Y W) ↔ ∃ U, HasMalliavinDerivative ζ P 2 γ U := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hL : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hσ : SigmaFinite μ := Measure.sigmaFinite_of_le lebesgueNNReal hμ
  obtain ⟨Z, hZ, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  have hbZ (t : ℝ≥0) : ∃ ht : μ (Set.Ioc 0 t) ≠ ∞,
      B t =ᵐ[P] Z (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)) := by
    obtain ⟨ht, h⟩ := hb t
    exact ⟨ht, h.trans (e _)⟩
  have h := criterion_of_measurable hμ hZ hZm mb hbZ ha ((isLpProcessVersion_iff e).1 hX)
    ((CoordinateVersions.divergence e).1 hγ)
  simpa only [CoordinateVersions.sobolev e, CoordinateVersions.derivative e] using h

end Criterion

/-! ### The half-line -/

section HalfLine

variable {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {B X J : ℝ≥0 → Ω → ℝ} {γ : Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}

/-- An almost surely continuous process generated by an isonormal process on `L²(ℝ₊)` is a Brownian
motion. -/
private theorem isBrownianReal_of_isIsonormal (hζ : IsIsonormal ζ P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (hBc : ∀ᵐ ω ∂P, Continuous (B · ω)) : IsBrownianReal B P := by
  have hfin (t : ℝ≥0) : lebesgueNNReal (Set.Ioc 0 t) ≠ ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp
  let e : ℝ≥0 → Lp ℝ 2 lebesgueNNReal := fun t ↦ indicatorConstLp 2 measurableSet_Ioc (hfin t) (1 : ℝ)
  have hBe (t : ℝ≥0) : B t =ᵐ[P] ζ (e t) := hBζ t
  refine ⟨IsGaussianProcess.isPreBrownianReal_of_covariance
    ((hζ.isGaussianProcess.comp_right e).congr fun t ↦ (hBe t).symm) (fun t ↦ ?_) fun s t hst ↦ ?_, hBc⟩
  · rw [integral_congr_ae (hBe t)]
    exact hζ.integral_eval _
  · rw [Kallenberg.Internal.BrownianCalculus.covariance_congr_ae (hBe s) (hBe t), hζ.covariance_eval]
    change inner ℝ (indicatorConstLp 2 measurableSet_Ioc (hfin s) (1 : ℝ))
      (indicatorConstLp 2 measurableSet_Ioc (hfin t) (1 : ℝ)) = _
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc measurableSet_Ioc (hfin s) (hfin t),
      Set.Ioc_inter_Ioc, sup_idem, inf_eq_left.2 hst, measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp

/-- Let the isonormal process `ζ` on `L²(ℝ₊)` generate `B`, and let `X` have a stochastic integral
with respect to `B`, for the complete filtration induced by `B`. Then `B` is a Brownian motion, the
filtration is complete and right-continuous, and `B` is a Brownian motion for it. The variables
`B t` are measurable, and every `X t` is almost surely equal to a variable that is measurable for
the σ-field generated by `B` up to time `t`, without completion. -/
theorem TerminalDomain.brownian (hζ : IsIsonormal ζ P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) (hJ : IsStochasticIntegral 𝓕 P B X J) :
    IsBrownianReal B P ∧ 𝓕.IsCompleteFor P ∧ 𝓕.IsRightContinuous ∧ IsFiltrationBrownianReal 𝓕 P B ∧
      ∃ mb : ∀ t, Measurable (B t), ∀ t, AEStronglyMeasurable[Filtration.induced B mb t] (X t) P := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hB : IsBrownianReal B P := isBrownianReal_of_isIsonormal hζ hBζ hJ.integrator.continuous
  obtain ⟨hcomp, hrc, hfil⟩ := Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianReal_of_isCompleteInducedFiltration hB h𝓕
  have mb : ∀ t, Measurable (B t) := Kallenberg.Internal.BrownianCalculus.measurable_of_isCompleteInducedFiltration h𝓕
  refine ⟨hB, hcomp, hrc, hfil, mb, fun t ↦ ?_⟩
  have ht : Measurable[𝓕 t] (X t) := (hJ.integrand.isStronglyProgressive.stronglyAdapted t).measurable
  rw [eq_completionWithin_induced h𝓕 mb t] at ht
  obtain ⟨g, hg, hXg⟩ := (Measure.measurable_completionWithin_iff _ ((Filtration.induced B mb).le t) P (X t)).1 ht
  exact ⟨g, hg.stronglyMeasurable, hXg⟩

/-- Let the isonormal process `ζ` on `L²(ℝ₊)` generate `B`, and let `X` be square integrable on
`ℝ₊ × Ω`, with stochastic integral `J` with respect to `B`, for the complete filtration induced by
`B`. If `J t` tends to `γ` almost surely as `t → ∞`, then `X` is a version of a random element of
`L²(ℝ₊)` with divergence `γ`. The coordinates of `ζ` are not assumed measurable. -/
theorem TerminalDomain.terminal (hζ : IsIsonormal ζ P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) (hX : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod P))
    (hJ : IsStochasticIntegral 𝓕 P B X J) (hγ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ J t ω) atTop (𝓝 (γ ω))) :
    ∃ Y : Ω → Lp ℝ 2 lebesgueNNReal, IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y γ := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hL : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  obtain ⟨hB, hcomp, hrc, -⟩ := TerminalDomain.brownian hζ hBζ h𝓕 hJ
  obtain ⟨Z, hZ, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  obtain ⟨Y, γ', hY, hdiv, J', hJ', hγ'⟩ := exists_hasDivergence_isTerminalIntegral hZ hZm hB
    (fun t ↦ (hBζ t).trans (e _)) h𝓕 hX hJ.integrand.isStronglyProgressive
  have hlim : γ' =ᵐ[P] γ := by
    filter_upwards [hγ, hγ', Kallenberg.isStochasticIntegral_unique hcomp hJ (hJ' ())] with ω h1 h2 h3
    simp only [Finset.univ_unique, Finset.sum_singleton] at h2
    exact tendsto_nhds_unique h2 (h1.congr h3)
  exact ⟨Y, (isLpProcessVersion_iff e).2 hY,
    ((CoordinateVersions.divergence e).2 hdiv).congr (ae_eq_refl _) hlim⟩

/-- In the half-line form of [kallenberg2021], Theorem 21.29 (i), use the completed filtration
generated by `B` as in Theorem 21.28. Let `X` be progressive and square integrable on `ℝ₊ × Ω`, let
`J` be its stochastic integral, and suppose `J t` converges almost surely to `γ` as `t → ∞`. Then
`X` is in the Sobolev class if and only if `γ` has an `L²` Malliavin derivative. If `X` vanishes
after time one, then `γ` is almost surely the integral at time one. The almost-sure continuity of
`B` and progressivity of `X` are parts of `hJ`. Together with `hζ` and `hBζ`, the continuity gives a
Brownian motion `B`. -/
theorem exists_memMalliavinSobolevProcess_iff_exists_hasMalliavinDerivative_terminalIntegral
    {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {B X J : ℝ≥0 → Ω → ℝ} {γ : Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    (hX : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod P))
    (hJ : IsStochasticIntegral 𝓕 P B X J) (hγ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ J t ω) atTop (𝓝 (γ ω))) :
    (∃ Y W, MemMalliavinSobolevProcess ζ P X Y W) ↔ ∃ U, HasMalliavinDerivative ζ P 2 γ U := by
  obtain ⟨-, -, -, -, mb, ha⟩ := TerminalDomain.brownian hζ hBζ h𝓕 hJ
  obtain ⟨Y, hY, hdiv⟩ := TerminalDomain.terminal hζ hBζ h𝓕 hX hJ hγ
  rw [← TerminalDomain.criterion le_rfl hζ mb (fun t ↦ ⟨_, hBζ t⟩) (.of_forall ha) hY hdiv]
  -- the choice of the random element of `L²` does not matter: only the version condition contains it
  exact ⟨fun ⟨_, W, hW⟩ ↦ ⟨W, hY, hW.2⟩, fun ⟨W, hW⟩ ↦ ⟨Y, W, hW⟩⟩

end HalfLine

end Kallenberg.Internal.MalliavinCalculus
