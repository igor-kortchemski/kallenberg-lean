/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.AdjointTests
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
public import Kallenberg.Internal.MalliavinCalculus.RankCovariance
public import Kallenberg.Internal.MalliavinCalculus.SmoothCore
public import Kallenberg.Internal.MalliavinCalculus.SmoothDivergence
public import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod

/-! # Auxiliary results: Single cells and the zero-measure case

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.DivergenceDomain`.

The divergence of a differentiable scalar variable times a fixed vector, and the covariance of two
such divergences, are obtained from the case of smooth cylinders by an `L²` limit along the closed
derivative graph. The limit of the divergences is identified along an almost surely convergent
subsequence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

/-- Around [kallenberg2021], Corollary 21.16: when `μ = 0`, the Hilbert space is zero-dimensional
and every process version in the divergence domain belongs to the process Sobolev domain. -/
theorem not_exists_divergence_not_memMalliavinSobolevProcess_of_measure_eq_zero
    {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hμ : μ = 0) :
    ¬ ∃ (X : T → Ω → ℝ) (Y : Ω → Lp ℝ 2 μ) (γ : Ω → ℝ),
      IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y γ ∧
        ¬ ∃ W : T → T → Ω → ℝ, MemMalliavinSobolevProcess ζ P X Y W := by
  rintro ⟨X, Y, γ, hXY, -, hW⟩
  refine hW ⟨0, hXY, MemLp.zero, stronglyMeasurable_zero.aestronglyMeasurable, ?_⟩
  subst hμ
  exact ae_zero ▸ eventually_bot

namespace RankExtension

variable {Ω : Type*} {H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [MeasurableSpace Ω] in
private lemma smooth_sub {ζ : H → Ω → ℝ} {f g : Ω → ℝ} {U V : Ω → H}
    (hf : IsSmoothCylinderDerivative ζ f U) (hg : IsSmoothCylinderDerivative ζ g V) :
    IsSmoothCylinderDerivative ζ (fun w ↦ f w - g w) (fun w ↦ U w - V w) := by
  let F : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0 - z 1
  have hF : ContDiff ℝ 1 F :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).sub (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)
  have hd (z : Fin 2 → ℝ) : fderiv ℝ F z =
      ContinuousLinearMap.proj (0 : Fin 2) - ContinuousLinearMap.proj (1 : Fin 2) :=
    ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) z).sub (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) z)).fderiv
  have hp (i : Fin 2) (z : Fin 2 → ℝ) : partialDeriv i F z = if i = 0 then 1 else -1 := by
    fin_cases i <;> simp [partialDeriv, hd]
  have hb : ∃ C : ℝ, ∀ i z, ‖partialDeriv i F z‖ ≤ C := by
    refine ⟨1, fun i z ↦ ?_⟩
    rw [hp]
    fin_cases i <;> simp
  convert CylinderComposition.compose (X := ![f, g]) (U := ![U, V]) hF hb (Fin.forall_fin_two.2 ⟨hf, hg⟩) using 1
  · rfl
  · ext w
    rw [Fin.sum_univ_two, hp, hp]
    simp [sub_eq_add_neg]

private lemma inner_toLp {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ w, f w * g w ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with w h1 h2
  rw [h1, h2, Real.inner_apply]

private lemma integral_mul_tendsto {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {x y : Ω → ℝ}
    (hX : ∀ n, MemLp (X n) 2 P) (hx : MemLp x 2 P) (hY : ∀ n, MemLp (Y n) 2 P) (hy : MemLp y 2 P)
    (hXx : Tendsto (fun n ↦ eLpNorm (X n - x) 2 P) atTop (𝓝 0))
    (hYy : Tendsto (fun n ↦ eLpNorm (Y n - y) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ w, X n w * Y n w ∂P) atTop (𝓝 (∫ w, x w * y w ∂P)) := by
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X hX x hx).2 hXx
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Y hY y hy).2 hYy
  simpa only [inner_toLp] using Tendsto.inner (𝕜 := ℝ) h1 h2

private lemma tendsto_inner_const {P : Measure Ω} {Us : ℕ → Ω → H} {U : Ω → H} (hUs : ∀ n, MemLp (Us n) 2 P)
    (hU : MemLp U 2 P) (hl : Tendsto (fun n ↦ eLpNorm (fun w ↦ Us n w - U w) 2 P) atTop (𝓝 0)) (h : H) :
    Tendsto (fun n ↦ eLpNorm ((fun w ↦ inner ℝ (Us n w) h) - fun w ↦ inner ℝ (U w) h) 2 P) atTop (𝓝 0) := by
  have hc := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖h‖) hl (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ ↦ zero_le) fun n ↦ ?_
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (((hUs n).inner_const h).sub (hU.inner_const h)).aestronglyMeasurable
    (.of_forall fun w ↦ ?_) 2
  rw [Pi.sub_apply, ← inner_sub_left, mul_comm]
  exact norm_inner_le_norm _ _

/-- The divergences of smooth approximants converge in `L²` to the expected divergence. -/
private lemma divergence_limit [CompleteSpace H] {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {f : Ω → ℝ} {U : Ω → H}
    (hf : HasMalliavinDerivative ζ P 2 f U) (h : H) {fs : ℕ → Ω → ℝ} {Us : ℕ → Ω → H}
    (hs : ∀ n, IsSmoothCylinderDerivative ζ (fs n) (Us n))
    (hfl : Tendsto (fun n ↦ eLpNorm (fun w ↦ fs n w - f w) 2 P) atTop (𝓝 0))
    (hUl : Tendsto (fun n ↦ eLpNorm (fun w ↦ Us n w - U w) 2 P) atTop (𝓝 0)) :
    MemGaussianLp ζ (fun w ↦ f w * ζ h w - inner ℝ (U w) h) 2 P ∧
      Tendsto (fun n ↦ eLpNorm ((fun w ↦ fs n w * ζ h w - inner ℝ (Us n w) h) -
        fun w ↦ f w * ζ h w - inner ℝ (U w) h) 2 P) atTop (𝓝 0) := by
  have hD (n : ℕ) : HasMalliavinDerivative ζ P 2 (fs n) (Us n) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (by norm_num) (hs n)
  have hδ (n : ℕ) := (SmoothDivergence.single hζ hζm (hs n) h).2.1
  have hG (n : ℕ) : MemLp (fun w ↦ inner ℝ (Us n w) h) 2 P := (hD n).2.1.1.inner_const h
  let δ : ℕ → Ω → ℝ := fun n w ↦ fs n w * ζ h w - inner ℝ (Us n w) h
  let A : ℕ → Lp ℝ 2 P := fun n ↦ (hD n).1.1.toLp (fs n)
  let G : ℕ → Lp ℝ 2 P := fun n ↦ (hG n).toLp _
  let D : ℕ → Lp ℝ 2 P := fun n ↦ (hδ n).1.toLp (δ n)
  have hA : CauchySeq A := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ f hf.1.1).2 hfl).cauchySeq
  have hGl := tendsto_inner_const (fun n ↦ (hD n).2.1.1) hf.2.1.1 hUl h
  have hGc : CauchySeq G :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ (hf.2.1.1.inner_const h)).2 hGl).cauchySeq
  have hle (n k : ℕ) : dist (D n) (D k) ≤ ‖h‖ * dist (A n) (A k) + dist (G n) (G k) := by
    have hmix := RankCovariance.mixed hζ hζm (smooth_sub (hs n) (hs k)) (smooth_sub (hs n) (hs k)) h h
    have h1 : ‖D n - D k‖ ^ 2 = ∫ w, ((fs n w - fs k w) * ζ h w - inner ℝ (Us n w - Us k w) h) *
        ((fs n w - fs k w) * ζ h w - inner ℝ (Us n w - Us k w) h) ∂P := by
      rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, inner_toLp]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp only [δ, Pi.sub_apply, inner_sub_left]
      ring
    have h2 : ‖A n - A k‖ ^ 2 = ∫ w, (fs n w - fs k w) * (fs n w - fs k w) ∂P := by
      rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, inner_toLp]
      rfl
    have h3 : ‖G n - G k‖ ^ 2 = ∫ w, inner ℝ (Us n w - Us k w) h * inner ℝ (Us n w - Us k w) h ∂P := by
      rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, inner_toLp]
      simp only [Pi.sub_apply, inner_sub_left]
    rw [← h1, ← h2, ← h3, real_inner_self_eq_norm_sq] at hmix
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hmix]
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg h) (norm_nonneg (A n - A k))) (norm_nonneg (G n - G k))]
  have hDc : CauchySeq D := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hA hGc ⊢
    have hlim := (hA.const_mul ‖h‖).add hGc
    rw [mul_zero, add_zero] at hlim
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ hle p.1 p.2) hlim
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hDc
  have hL' : Tendsto (fun n ↦ eLpNorm (δ n - (L : Ω → ℝ)) 2 P) atTop (𝓝 0) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' δ (fun n ↦ (hδ n).1) L (Lp.memLp L)).1 ?_
    rwa [Lp.toLp_coeFn]
  -- successive subsequences along which values, gradients and divergences converge almost surely
  obtain ⟨a, ha, hfa⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (f := fs) (g := f) two_ne_zero hfl).exists_seq_tendsto_ae
  obtain ⟨b, hb, hUb⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := fun n ↦ Us (a n)) (g := U) two_ne_zero
    (hUl.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨c, hc, hLc⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := fun n ↦ δ (a (b n))) (g := L) two_ne_zero
    (hL'.comp (ha.comp hb).tendsto_atTop)).exists_seq_tendsto_ae
  have heq : (L : Ω → ℝ) =ᵐ[P] fun w ↦ f w * ζ h w - inner ℝ (U w) h := by
    filter_upwards [hfa, hUb, hLc] with w h1 h2 h3
    refine tendsto_nhds_unique h3 ?_
    exact ((h1.comp (hb.comp hc).tendsto_atTop).mul_const _).sub
      ((h2.comp hc.tendsto_atTop).inner tendsto_const_nhds)
  have hlim : Tendsto (fun n ↦ eLpNorm (δ n - fun w ↦ f w * ζ h w - inner ℝ (U w) h) 2 P) atTop (𝓝 0) :=
    hL'.congr fun n ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub heq)
  exact ⟨SmoothCore.memLimit hζm one_le_two (by norm_num) hδ hlim, hlim⟩

/-- The divergence of a scalar variable of the closed `L²` derivative graph times a fixed vector.
The product with the Gaussian coordinate need not be square integrable by itself; the difference
with the directional derivative is. -/
theorem single [CompleteSpace H] {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {f : Ω → ℝ} {U : Ω → H}
    (hf : HasMalliavinDerivative ζ P 2 f U) (h : H) :
    HasDivergence ζ P (fun w ↦ f w • h) (fun w ↦ f w * ζ h w - inner ℝ (U w) h) := by
  obtain ⟨fs, Us, hs, hfl, hUl⟩ := hf.2.2
  obtain ⟨hδ, hδl⟩ := divergence_limit hζ hζm hf h hs hfl hUl
  have hD (n : ℕ) : HasMalliavinDerivative ζ P 2 (fs n) (Us n) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (by norm_num) (hs n)
  refine ⟨⟨(ContinuousLinearMap.toSpanSingleton ℝ h).comp_memLp' hf.1.1, hf.1.2.smul_const h⟩, hδ,
    fun ξ V hV ↦ ?_⟩
  have hVh : MemLp (fun w ↦ inner ℝ (V w) h) 2 P := hV.2.1.1.inner_const h
  have hleft := integral_mul_tendsto (fun n ↦ (hD n).1.1) hf.1.1 (fun _ ↦ hVh) hVh hfl
    (by simp only [sub_self, eLpNorm_zero, tendsto_const_nhds])
  have hright := integral_mul_tendsto (fun _ ↦ hV.1.1) hV.1.1
    (fun n ↦ (SmoothDivergence.single hζ hζm (hs n) h).2.1.1) hδ.1
    (by simp only [sub_self, eLpNorm_zero, tendsto_const_nhds]) hδl
  simp only [real_inner_smul_right]
  refine tendsto_nhds_unique hleft (hright.congr fun n ↦ ?_)
  have := (SmoothDivergence.single hζ hζm (hs n) h).2.2 ξ V hV
  simp only [real_inner_smul_right] at this
  exact this.symm

/-- The covariance of the divergences of two scalar variables of the closed `L²` derivative graph
times fixed vectors: the trace term pairs each derivative with the direction of the other factor. -/
theorem mixed {Ω : Type*} {H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hz : IsIsonormal ζ P)
    (hm : ∀ h, Measurable (ζ h)) {f g : Ω → ℝ} {U V : Ω → H} (hf : HasMalliavinDerivative ζ P 2 f U)
    (hg : HasMalliavinDerivative ζ P 2 g V) (h k : H) :
    (∫ w, (f w * ζ h w - inner ℝ (U w) h) * (g w * ζ k w - inner ℝ (V w) k) ∂P) =
    inner ℝ h k * (∫ w, f w * g w ∂P) + ∫ w, inner ℝ (U w) k * inner ℝ (V w) h ∂P := by
  obtain ⟨fs, Us, hs, hfl, hUl⟩ := hf.2.2
  obtain ⟨gs, Vs, ht, hgl, hVl⟩ := hg.2.2
  obtain ⟨hδ, hδl⟩ := divergence_limit hz hm hf h hs hfl hUl
  obtain ⟨hε, hεl⟩ := divergence_limit hz hm hg k ht hgl hVl
  have hD (n : ℕ) : HasMalliavinDerivative ζ P 2 (fs n) (Us n) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hz (by norm_num) (hs n)
  have hE (n : ℕ) : HasMalliavinDerivative ζ P 2 (gs n) (Vs n) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hz (by norm_num) (ht n)
  have h1 := integral_mul_tendsto (fun n ↦ (SmoothDivergence.single hz hm (hs n) h).2.1.1) hδ.1
    (fun n ↦ (SmoothDivergence.single hz hm (ht n) k).2.1.1) hε.1 hδl hεl
  have h2 := integral_mul_tendsto (fun n ↦ (hD n).1.1) hf.1.1 (fun n ↦ (hE n).1.1) hg.1.1 hfl hgl
  have h3 := integral_mul_tendsto (fun n ↦ (hD n).2.1.1.inner_const k) (hf.2.1.1.inner_const k)
    (fun n ↦ (hE n).2.1.1.inner_const h) (hg.2.1.1.inner_const h)
    (tendsto_inner_const (fun n ↦ (hD n).2.1.1) hf.2.1.1 hUl k)
    (tendsto_inner_const (fun n ↦ (hE n).2.1.1) hg.2.1.1 hVl h)
  exact tendsto_nhds_unique h1 (((h2.const_mul _).add h3).congr fun n ↦
    (RankCovariance.mixed hz hm (hs n) (ht n) h k).symm)

/-- Exchanging the two time variables, with the sample point fixed, preserves the product measure.
-/
theorem measurePreserving_swapTimes {Ω : Type*} {T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure T) [SigmaFinite μ] (P : Measure Ω) [SFinite P] :
    MeasurePreserving (fun p : (T × T) × Ω ↦ (p.1.swap, p.2)) ((μ.prod μ).prod P) ((μ.prod μ).prod P) :=
  (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id P)

private lemma indicator_mul {T : Type*} (C : Set T) (a : T → ℝ) :
    (fun t ↦ C.indicator (fun _ ↦ (1 : ℝ)) t * a t) = C.indicator a := by
  ext t
  rw [← Set.indicator_mul_left C (fun _ ↦ (1 : ℝ)) a]
  simp

/-- The pairing of a random `L²` class with an indicator, computed on a process version. -/
private lemma inner_indicator_version {Ω : Type*} {T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {u : T → Ω → ℝ} {U : Ω → Lp ℝ 2 μ} (hu : IsLpProcessVersion ζ P u U) {D : Set T}
    (hD : MeasurableSet D) (hDμ : μ D ≠ ∞) :
    ∀ᵐ ω ∂P, ∫ t, D.indicator (fun _ ↦ (1 : ℝ)) t * u t ω ∂μ =
      inner ℝ (U ω) (indicatorConstLp 2 hD hDμ (1 : ℝ)) := by
  filter_upwards [ProcessRealization.section hu] with ω hω
  rw [real_inner_comm, L2.inner_indicatorConstLp_one, indicator_mul D fun t ↦ u t ω, integral_indicator hD]
  exact integral_congr_ae (ae_restrict_of_ae hω)

/-- For two scalar variables with derivative processes and two time cells, the right-hand side of
the covariance formula `RankExtension.mixed` is a sum of two inner products in joint `L²` spaces:
the one of the elementary processes, and the one of the first two-time derivative with the time swap
of the second. -/
theorem cell {Ω : Type*} {T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → ℝ} {U V : Ω → Lp ℝ 2 μ} {u v : T → Ω → ℝ}
    (hu : IsLpProcessVersion ζ P u U) (hv : IsLpProcessVersion ζ P v V)
    {C D : Set T} (hC : MeasurableSet C) (hCμ : μ C ≠ ∞) (hD : MeasurableSet D) (hDμ : μ D ≠ ∞)
    {x x' : Lp ℝ 2 (μ.prod P)} {w w' : Lp ℝ 2 ((μ.prod μ).prod P)}
    (hx : x =ᵐ[μ.prod P] fun p ↦ C.indicator (fun _ ↦ (1 : ℝ)) p.1 * f p.2)
    (hx' : x' =ᵐ[μ.prod P] fun p ↦ D.indicator (fun _ ↦ (1 : ℝ)) p.1 * g p.2)
    (hw : w =ᵐ[(μ.prod μ).prod P] fun p ↦ C.indicator (fun _ ↦ (1 : ℝ)) p.1.2 * u p.1.1 p.2)
    (hw' : w' =ᵐ[(μ.prod μ).prod P] fun p ↦ D.indicator (fun _ ↦ (1 : ℝ)) p.1.2 * v p.1.1 p.2) :
    inner ℝ (indicatorConstLp 2 hC hCμ (1 : ℝ)) (indicatorConstLp 2 hD hDμ (1 : ℝ)) * (∫ ω, f ω * g ω ∂P) +
        ∫ ω, inner ℝ (U ω) (indicatorConstLp 2 hD hDμ (1 : ℝ)) *
          inner ℝ (V ω) (indicatorConstLp 2 hC hCμ (1 : ℝ)) ∂P =
      inner ℝ x x' + inner ℝ w (Lp.compMeasurePreservingₗᵢ ℝ (fun p : (T × T) × Ω ↦ (p.1.swap, p.2))
        (measurePreserving_swapTimes μ P) w') := by
  have hmp := measurePreserving_swapTimes μ P
  congr 1
  · have hCD : ∫ t, C.indicator (fun _ ↦ (1 : ℝ)) t * D.indicator (fun _ ↦ (1 : ℝ)) t ∂μ = μ.real (C ∩ D) := by
      rw [indicator_mul, Set.indicator_indicator, integral_indicator_const _ (hC.inter hD), smul_eq_mul, mul_one]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hC hD hCμ hDμ, ← hCD, ← integral_prod_mul,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hx, hx'] with p h1 h2
    rw [h1, h2, Real.inner_apply]
    ring
  · set s := Lp.compMeasurePreservingₗᵢ ℝ (fun p : (T × T) × Ω ↦ (p.1.swap, p.2)) hmp w' with hs
    have hsw : s =ᵐ[(μ.prod μ).prod P] fun p ↦ D.indicator (fun _ ↦ (1 : ℝ)) p.1.1 * v p.1.2 p.2 :=
      (Lp.coeFn_compMeasurePreserving w' hmp).trans (hmp.quasiMeasurePreserving.ae_eq_comp hw')
    have heq : (fun p ↦ inner ℝ (w p) (s p)) =ᵐ[(μ.prod μ).prod P] fun p ↦
        (D.indicator (fun _ ↦ (1 : ℝ)) p.1.1 * u p.1.1 p.2) *
          (C.indicator (fun _ ↦ (1 : ℝ)) p.1.2 * v p.1.2 p.2) := by
      filter_upwards [hw, hsw] with p h1 h2
      rw [h1, h2, Real.inner_apply]
      ring
    have hint := (L2.integrable_inner (𝕜 := ℝ) w s).congr heq
    rw [L2.inner_def, integral_congr_ae heq, integral_prod_symm _ hint]
    refine integral_congr_ae ?_
    filter_upwards [inner_indicator_version hu hD hDμ, inner_indicator_version hv hC hCμ] with ω h1 h2
    rw [← h1, ← h2, ← integral_prod_mul]

/-- The covariance of the divergences of two scalar variables times indicators of time cells, as a
sum of two inner products in joint `L²` spaces. -/
theorem cell_covariance {Ω : Type*} {T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {μ : Measure T}
    [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {f g : Ω → ℝ} {U V : Ω → Lp ℝ 2 μ} {u v : T → Ω → ℝ}
    (hf : HasMalliavinDerivative ζ P 2 f U) (hu : IsLpProcessVersion ζ P u U)
    (hg : HasMalliavinDerivative ζ P 2 g V) (hv : IsLpProcessVersion ζ P v V)
    {C D : Set T} (hC : MeasurableSet C) (hCμ : μ C ≠ ∞) (hD : MeasurableSet D) (hDμ : μ D ≠ ∞)
    {x x' : Lp ℝ 2 (μ.prod P)} {w w' : Lp ℝ 2 ((μ.prod μ).prod P)}
    (hx : x =ᵐ[μ.prod P] fun p ↦ C.indicator (fun _ ↦ (1 : ℝ)) p.1 * f p.2)
    (hx' : x' =ᵐ[μ.prod P] fun p ↦ D.indicator (fun _ ↦ (1 : ℝ)) p.1 * g p.2)
    (hw : w =ᵐ[(μ.prod μ).prod P] fun p ↦ C.indicator (fun _ ↦ (1 : ℝ)) p.1.2 * u p.1.1 p.2)
    (hw' : w' =ᵐ[(μ.prod μ).prod P] fun p ↦ D.indicator (fun _ ↦ (1 : ℝ)) p.1.2 * v p.1.1 p.2) :
    ∫ ω, (f ω * ζ (indicatorConstLp 2 hC hCμ (1 : ℝ)) ω - inner ℝ (U ω) (indicatorConstLp 2 hC hCμ (1 : ℝ))) *
        (g ω * ζ (indicatorConstLp 2 hD hDμ (1 : ℝ)) ω - inner ℝ (V ω) (indicatorConstLp 2 hD hDμ (1 : ℝ))) ∂P =
      inner ℝ x x' + inner ℝ w (Lp.compMeasurePreservingₗᵢ ℝ (fun p : (T × T) × Ω ↦ (p.1.swap, p.2))
        (measurePreserving_swapTimes μ P) w') :=
  (mixed hζ hζm hf hg _ _).trans (cell hu hv hC hCμ hD hDμ hx hx' hw hw')

end RankExtension

end

end Kallenberg.Internal.MalliavinCalculus
