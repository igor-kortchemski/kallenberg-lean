/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosDuality
public import Kallenberg.MalliavinCalculus.AdaptedDerivatives
public import Kallenberg.MalliavinCalculus.BrownianIntegration
public import Kallenberg.Internal.MalliavinCalculus.AmbientProjection
public import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
import all Kallenberg.Internal.MalliavinCalculus.ChaosTests -- private `derivative_unique`, `exists_derivative`
import all Kallenberg.Internal.MalliavinCalculus.CoordinateVersions -- private `isLpProcessVersion_iff`
public import Kallenberg.Internal.MalliavinCalculus.GradientSeries
import all Kallenberg.Internal.MalliavinCalculus.GradientSeries -- private energy and orthogonality of derivatives
public import Kallenberg.Internal.MalliavinCalculus.GraphSampling
import all Kallenberg.Internal.MalliavinCalculus.GraphSampling -- private `reorderEquiv_measurePreserving`
public import Kallenberg.Internal.MalliavinCalculus.ProcessIsometry
import Kallenberg.Internal.MalliavinCalculus.KernelNorm
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
public import Kallenberg.Internal.MalliavinCalculus.ProductFields
public import Kallenberg.Internal.MalliavinCalculus.SectionIsometry
public import Kallenberg.Internal.MalliavinCalculus.SectionProjection
public import Kallenberg.Internal.MalliavinCalculus.SupportTest
public import Kallenberg.Internal.MalliavinCalculus.TensorGradient
import all Kallenberg.Internal.MalliavinCalculus.TensorGradient -- private `derivative_linear`, `derivative_closed`
public import Kallenberg.Internal.MalliavinCalculus.TensorSections
import all Kallenberg.Internal.MalliavinCalculus.TensorSections -- private `isLpProcessVersion_congr_ae`
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! # Auxiliary results: Malliavin derivatives of process chaos expansions

A square-integrable process has a jointly square-integrable two-time derivative if and only if the
energy series of its chaos expansion converges. The derivatives of the chaos projections are
continuous linear maps that act on the process time by time. Their values are orthogonal in the
iterated space, and their sum is the derivative of the process. See
`Kallenberg.MalliavinCalculus.StochasticGradients`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

namespace ProcessEnergy

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

section GradientMaps

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ζ : H → Ω → ℝ}

/-- The derivative of the chaos projection of a given order is a continuous linear map. -/
private theorem exists_gradientMap (hζ : IsIsonormal ζ P) (n : ℕ) :
    ∃ G : Lp ℝ 2 P →L[ℝ] Lp H 2 P, ∀ x, HasMalliavinDerivative ζ P 2 (chaosProjection hζ n x) (G x) := by
  choose V hV using ChaosTests.exists_derivative hζ n
  let L : Lp ℝ 2 P →ₗ[ℝ] Lp H 2 P :=
    { toFun := V
      map_add' := fun x y ↦ ChaosTests.derivative_unique hζ (hV (x + y)) (by
        simpa only [one_smul, map_add] using TensorGradient.derivative_linear hζ 1 1 (hV x) (hV y))
      map_smul' := fun c x ↦ ChaosTests.derivative_unique hζ (hV (c • x)) (by
        simpa only [zero_smul, add_zero, map_smul, RingHom.id_apply] using
          TensorGradient.derivative_linear hζ c 0 (hV x) (hV x)) }
  refine ⟨L.mkContinuous (√(n : ℝ)) fun x ↦ ?_, hV⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  refine (GradientSeries.norm_sq hζ (hV x)).trans_le ?_
  gcongr
  exact Submodule.norm_starProjection_apply_le _ x

/-- The partial sums of the derivatives of the chaos projections are the derivatives of the partial
sums. -/
private theorem derivative_sum (hζ : IsIsonormal ζ P) {G : ℕ → Lp ℝ 2 P →L[ℝ] Lp H 2 P}
    (hG : ∀ n x, HasMalliavinDerivative ζ P 2 (chaosProjection hζ n x) (G n x)) (x : Lp ℝ 2 P) (N : ℕ) :
    HasMalliavinDerivative ζ P 2 (∑ n ∈ Finset.range N, chaosProjection hζ n x : Lp ℝ 2 P)
      (∑ n ∈ Finset.range N, G n x : Lp H 2 P) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    simpa only [zero_smul, add_zero] using TensorGradient.derivative_linear hζ 0 0 (hG 0 x) (hG 0 x)
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simpa only [one_smul] using TensorGradient.derivative_linear hζ 1 1 ih (hG N x)

end GradientMaps

section Processes

variable {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ}

/-- The process as a square integrable function of time with values in `L²(P)`, and the energies of
its chaos projections. -/
private theorem exists_curry (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ}
    (hf : HasProcessChaosExpansion hζ X f) :
    ∃ x : Lp (Lp ℝ 2 P) 2 μ, (∀ᵐ r ∂μ, x r =ᵐ[P] X r) ∧ ∀ n : ℕ,
      Integrable (fun r ↦ ‖chaosProjection hζ n (x r)‖ ^ 2) μ ∧
      ∫ r, ‖chaosProjection hζ n (x r)‖ ^ 2 ∂μ =
        (n.factorial : ℝ) * ∫ y, f n y ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨V, hV⟩ := SectionIsometry.sections μ P
  have hproj := SectionProjection.project hζ hf
  obtain ⟨hX, hsym, Z, hZ, -⟩ := hf
  have hx : ∀ᵐ r ∂μ, V (hX.toLp _) r =ᵐ[P] X r := by
    filter_upwards [hV (hX.toLp _), Measure.ae_ae_of_ae_prod hX.coeFn_toLp] with r h1 h2
    exact h1.symm.trans h2
  refine ⟨V (hX.toLp _), hx, fun n ↦ ⟨?_, ?_⟩⟩
  · exact ((chaosProjection hζ n).comp_memLp (V (hX.toLp _))).norm.integrable_sq
  · rw [← ProcessIsometry.energy hζ (hZ n) (hsym n)]
    refine Eq.trans ?_ (integral_prod _ (hZ n).2.1.integrable_sq).symm
    refine integral_congr_ae ?_
    filter_upwards [hx, hproj, (hZ n).2.2.2] with r h1 ⟨h, h2⟩ h3
    have he : V (hX.toLp _) r = h.toLp (X r) := Lp.ext (h1.trans h.coeFn_toLp.symm)
    have hnorm : ‖hζ.kernelIntegral (fun x ↦ f n (Fin.snoc x r))‖ ^ 2 =
        ∫ ω, hζ.kernelIntegral (fun x ↦ f n (Fin.snoc x r)) ω ^ 2 ∂P := by
      rw [← KernelNorm.lp_norm_sq (Lp.memLp (hζ.kernelIntegral (fun x ↦ f n (Fin.snoc x r)))),
        Lp.toLp_coeFn]
    rw [he, h2 n, hnorm]
    refine integral_congr_ae ?_
    filter_upwards [h3] with ω hω
    exact congrArg (· ^ 2) hω.symm

/-- Square integrable functions with the same sections, for almost every sample point, are equal
almost everywhere. -/
private theorem ae_eq_of_sections [SFinite P] {U V : T → Ω → ℝ}
    (hU : AEStronglyMeasurable (Function.uncurry U) (μ.prod P))
    (hV : AEStronglyMeasurable (Function.uncurry V) (μ.prod P))
    (h : ∀ᵐ ω ∂P, (fun s ↦ U s ω) =ᵐ[μ] fun s ↦ V s ω) :
    Function.uncurry U =ᵐ[μ.prod P] Function.uncurry V := by
  have hS : MeasurableSet {z | hU.mk _ z = hV.mk _ z} :=
    measurableSet_eq_fun hU.stronglyMeasurable_mk.measurable hV.stronglyMeasurable_mk.measurable
  have hmk : ∀ᵐ z ∂P.prod μ, hU.mk _ z.swap = hV.mk _ z.swap := by
    refine (Measure.ae_prod_iff_ae_ae (measurable_swap hS)).2 ?_
    filter_upwards [h, ae_ae_of_ae_prod_swap hU.ae_eq_mk, ae_ae_of_ae_prod_swap hV.ae_eq_mk] with ω h1 h2 h3
    filter_upwards [h1, h2, h3] with s h1 h2 h3
    exact h2.symm.trans (h1.trans h3)
  have hmk' := (Measure.measurePreserving_swap (μ := μ) (ν := P)).quasiMeasurePreserving.ae hmk
  exact hU.ae_eq_mk.trans (EventuallyEq.trans hmk' hV.ae_eq_mk.symm)

/-- A square integrable function whose sections represent a random element of `L²(ζ; L²(μ))` is a
version of it. -/
private theorem version_of_sections (hζ : IsIsonormal ζ P) {U : T → Ω → ℝ} {D : Ω → Lp ℝ 2 μ}
    (hU : MemLp (Function.uncurry U) 2 (μ.prod P)) (hD : MemGaussianLp ζ D 2 P)
    (h : ∀ᵐ ω ∂P, (fun s ↦ U s ω) =ᵐ[μ] D ω) : IsLpProcessVersion ζ P U D := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, -, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  obtain ⟨V, hV⟩ := ProcessRealization.realize hZm ⟨hD.1, (CoordinateVersions.small e).1 hD.2⟩
  refine (isLpProcessVersion_iff e).2 (isLpProcessVersion_congr_ae hV ?_)
  refine ae_eq_of_sections hV.1.aestronglyMeasurable hU.aestronglyMeasurable ?_
  filter_upwards [h, ProcessRealization.section hV] with ω h1 h2
  exact h2.trans h1.symm

/-- A square integrable function of time with values in `L²(P; L²(μ))` is given by a function of two
times and a sample point. -/
private theorem exists_uncurry [IsProbabilityMeasure P] (d : Lp (Lp (Lp ℝ 2 μ) 2 P) 2 μ) :
    ∃ W : T → T → Ω → ℝ, MemLp (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2) 2 ((μ.prod μ).prod P) ∧
      ∀ᵐ r ∂μ, MemLp (Function.uncurry fun s ↦ W s r) 2 (μ.prod P) ∧
        ∀ᵐ ω ∂P, (fun s ↦ W s r ω) =ᵐ[μ] d r ω := by
  obtain ⟨a, ha⟩ := SectionIsometry.sections P μ
  obtain ⟨b, hb⟩ := SectionIsometry.sections μ (P.prod μ)
  let A : Lp (Lp ℝ 2 μ) 2 P →L[ℝ] Lp ℝ 2 (P.prod μ) := a.symm.toContinuousLinearEquiv
  let F : Lp ℝ 2 (μ.prod (P.prod μ)) := b.symm (A.compLpL 2 μ d)
  have hmp : MeasurePreserving (fun p : (T × T) × Ω ↦ (p.1.2, (p.2, p.1.1))) ((μ.prod μ).prod P)
      (μ.prod (P.prod μ)) :=
    ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := μ) (ν := P))).comp
      GraphSampling.reorderEquiv_measurePreserving
  refine ⟨fun s r ω ↦ F (r, (ω, s)), (Lp.memLp F).comp_measurePreserving hmp, ?_⟩
  filter_upwards [hb F, A.coeFn_compLpL (p := 2) (μ := μ) d] with r h1 h2
  have h3 : (fun q ↦ F (r, q)) =ᵐ[P.prod μ] a.symm (d r) := by
    have hbF : b F = A.compLpL 2 μ d := b.apply_symm_apply _
    rw [hbF, h2] at h1
    exact h1
  refine ⟨((memLp_congr_ae h3).2 (Lp.memLp _)).comp_measurePreserving
    (Measure.measurePreserving_swap (μ := μ) (ν := P)), ?_⟩
  have h4 := ha (a.symm (d r))
  rw [a.apply_symm_apply] at h4
  filter_upwards [h4, Measure.ae_ae_of_ae_prod h3] with ω h5 h6
  exact EventuallyEq.trans h6 h5

/-- The energy of the derivative of a process at a given time, as an integral of its version. -/
private theorem norm_sq_version [IsProbabilityMeasure P] {U : T → Ω → ℝ} {D : Ω → Lp ℝ 2 μ}
    (h : IsLpProcessVersion ζ P U D) :
    ‖h.2.2.1.1.toLp D‖ ^ 2 = ∫ q : T × Ω, U q.1 q.2 ^ 2 ∂(μ.prod P) := by
  rw [Lp.norm_toLp, ← ProcessRealization.norm h, ← Lp.norm_toLp _ h.1, KernelNorm.lp_norm_sq h.1]
  simp only [Function.uncurry]

/-- The energy series converges when the process has a two-time derivative. -/
private theorem summable_of_mem (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ} (hf : HasProcessChaosExpansion hζ X f) {W : T → T → Ω → ℝ}
    (hW : MemMalliavinSobolevProcess ζ P X Y W) :
    Summable fun n : ℕ ↦ (n : ℝ) * (n.factorial : ℝ) * ∫ y, f n y ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨x, hx, hen⟩ := exists_curry hζ hf
  let g : T → ℝ := fun r ↦ ∫ q : T × Ω, W q.1 r q.2 ^ 2 ∂(μ.prod P)
  have hg : Integrable g μ := by
    have h1 : MemLp (fun q : T × (T × Ω) ↦ W q.2.1 q.1 q.2.2) 2 (μ.prod (μ.prod P)) :=
      hW.2.1.comp_measurePreserving (GraphSampling.reorderEquiv_measurePreserving (μ := μ) (P := P)).symm
    exact h1.integrable_sq.integral_prod_left
  have hbound : ∀ᵐ r ∂μ, ∀ N, ∑ n ∈ Finset.range N, (n : ℝ) * ‖chaosProjection hζ n (x r)‖ ^ 2 ≤ g r := by
    filter_upwards [hx, hW.2.2.2] with r h1 ⟨D, hD, hU⟩ N
    have hD' : HasMalliavinDerivative ζ P 2 (x r) (hU.2.2.1.1.toLp D) :=
      hD.congr h1.symm hU.2.2.1.1.coeFn_toLp.symm
    obtain ⟨-, V, -, -, hs⟩ := GradientSeries.criterion hζ
      ⟨x r, mem_lpMeas_iff_aestronglyMeasurable.2 hD'.1.2⟩
    refine (sum_le_hasSum _ (fun n _ ↦ by positivity) (hs _ hD').2).trans_eq ?_
    exact norm_sq_version hU
  refine summable_of_sum_range_le (c := ∫ r, g r ∂μ) (fun n ↦ by positivity) fun N ↦ ?_
  have hterm (n : ℕ) : (n : ℝ) * (n.factorial : ℝ) * ∫ y, f n y ^ 2 ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) =
      ∫ r, (n : ℝ) * ‖chaosProjection hζ n (x r)‖ ^ 2 ∂μ := by
    rw [integral_const_mul, (hen n).2, mul_assoc]
  simp only [hterm]
  rw [← integral_finsetSum _ fun n _ ↦ (hen n).1.const_mul _]
  exact integral_mono_ae (integrable_finsetSum _ fun n _ ↦ (hen n).1.const_mul _) hg
    (hbound.mono fun r hr ↦ hr N)

/-- When the energy series converges, the derivatives of the process at almost all times form a
square integrable function of time. -/
private theorem exists_derivative_of_summable (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ} (hx : IsLpProcessVersion ζ P X Y) (hf : HasProcessChaosExpansion hζ X f)
    (hs : Summable fun n : ℕ ↦
      (n : ℝ) * (n.factorial : ℝ) * ∫ y, f n y ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ) :
    ∃ d : Lp (Lp (Lp ℝ 2 μ) 2 P) 2 μ, ∀ᵐ r ∂μ, HasMalliavinDerivative ζ P 2 (X r) (d r) := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨x, hxX, hen⟩ := exists_curry hζ hf
  choose G hG using exists_gradientMap hζ
  let v : ℕ → Lp (Lp (Lp ℝ 2 μ) 2 P) 2 μ := fun n ↦ (G n).compLpL 2 μ x
  have hv (n : ℕ) : ∀ᵐ r ∂μ, v n r = G n (x r) := (G n).coeFn_compLpL x
  have hnorm (n : ℕ) : ‖v n‖ ^ 2 =
      (n : ℝ) * (n.factorial : ℝ) * ∫ y, f n y ^ 2 ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_assoc, ← (hen n).2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hv n] with r hr
    rw [hr, real_inner_self_eq_norm_sq, GradientSeries.norm_sq hζ (hG n (x r))]
  have horth (j k : ℕ) (hjk : j ≠ k) : inner ℝ (v j) (v k) = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hv j, hv k] with r hj hk
    rw [hj, hk]
    exact GradientSeries.inner_eq_zero hζ (hG j (x r)) (hG k (x r)) hjk
  have hfam : OrthogonalFamily ℝ (fun n ↦ Submodule.span ℝ {v n}) fun n ↦ (Submodule.span ℝ {v n}).subtypeₗᵢ := by
    rw [orthogonalFamily_iff_pairwise]
    intro j k hjk
    refine Submodule.isOrtho_span.2 ?_
    rintro _ rfl _ rfl
    exact horth j k hjk
  obtain ⟨d, hd⟩ : Summable v :=
    (hfam.summable_iff_norm_sq_summable fun n ↦ ⟨v n, Submodule.mem_span_singleton_self _⟩).2
      (hs.congr fun n ↦ (hnorm n).symm)
  obtain ⟨a, ha, hda⟩ := (tendstoInMeasure_of_tendsto_Lp hd.tendsto_sum_nat).exists_seq_tendsto_ae
  refine ⟨d, ?_⟩
  filter_upwards [hxX, (ProductFields.joint hζ hx.1).1 hx.2.1, hda, ae_all_iff.2 hv,
    ae_all_iff.2 fun N ↦ Lp.coeFn_finsetSum (Finset.range N) v] with r h1 h2 h3 h4 h5
  have hser := AmbientProjection.series hζ ⟨x r, mem_lpMeas_iff_aestronglyMeasurable.2 (h2.congr h1.symm)⟩
  have hlim : Tendsto (fun i ↦ ∑ n ∈ Finset.range (a i), G n (x r)) atTop (𝓝 (d r)) := by
    refine h3.congr fun i ↦ ?_
    rw [h5, Finset.sum_apply]
    exact Finset.sum_congr rfl fun n _ ↦ h4 n
  exact (TensorGradient.derivative_closed hζ (fun i ↦ derivative_sum hζ hG (x r) (a i))
    (hser.tendsto_sum_nat.comp ha.tendsto_atTop) hlim).congr h1 (ae_eq_refl _)

/-- A square integrable process with chaos kernels `fₙ` has a jointly square integrable two-time
Malliavin derivative if and only if the series `∑ₙ n n! ‖fₙ‖²` converges, with the norms of
`L²(μⁿ⁺¹)`. -/
theorem criterion (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} {f : ∀ n : ℕ, (Fin (n + 1) → T) → ℝ}
    (hx : IsLpProcessVersion ζ P X Y) (hf : HasProcessChaosExpansion hζ X f) :
    (∃ W, MemMalliavinSobolevProcess ζ P X Y W) ↔ Summable (fun n : ℕ ↦
      (n : ℝ) * (n.factorial : ℝ) * ∫ x, f n x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  refine ⟨fun ⟨W, hW⟩ ↦ summable_of_mem hζ hf hW, fun hs ↦ ?_⟩
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨d, hd⟩ := exists_derivative_of_summable hζ hx hf hs
  obtain ⟨W, hWm, hW⟩ := exists_uncurry d
  obtain ⟨Y', hY'⟩ := ProductFields.assemble hζ hx.1 hWm (by
    filter_upwards [hd, hW] with r h1 h2
    exact ⟨d r, h1, version_of_sections hζ h2.1 h1.2.1 h2.2⟩)
  exact ⟨W, hx, hY'.2⟩

end Processes

end ProcessEnergy

end Kallenberg.Internal.MalliavinCalculus
