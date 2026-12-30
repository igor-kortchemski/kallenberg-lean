/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.CompactOperator
public import Kallenberg.Internal.StochasticGeometry.MaximalLaw
public import Kallenberg.Internal.StochasticGeometry.SurvivalWeights
-- `import all` for the private `martingale_cond`
import all Kallenberg.Internal.StochasticGeometry.SurvivalWeights
import Kallenberg.Internal.LimitTheorems.WeakConvergence
import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
import Kallenberg.Internal.StochasticGeometry.KilledTests
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Kallenberg.Internal.StochasticGeometry.SpliceMartingale
-- `import all` for the private `integrableOn_path`
import all Kallenberg.Internal.StochasticGeometry.SpliceMartingale

/-! # Auxiliary results: Survival approximation, uniqueness and continuity

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`: all
solutions of the martingale problem on the continuous paths in `S ∪ {∞}` have the same transition
kernels, and without explosion these kernels preserve the bounded continuous functions on `S`.

The localized weights of `SurvivalWeights.step` are iterated along the `n` segments of length
`t / n`. This gives functionals of the path, whose integrals are the same continuous function of the
initial point for all solutions. For large `n` they approach `f(p_t)` if `f` vanishes at `∞`. They
are at most `f(p_t)` if moreover `f ≥ 0`, so the limit is lower semicontinuous in the initial point.
-/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal Topology Manifold BoundedContinuousFunction

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace MinimalTransition

open CompactOperator DenseJets SpliceMartingale StochasticEquations

/-! ### General facts -/

section General

/-- A family of probability measures on a compact space is measurable if the integrals of the
continuous functions are. -/
private lemma measurable_of_integral {α β : Type*} [MeasurableSpace α] [TopologicalSpace β] [CompactSpace β] [HasOuterApproxClosed β]
    [MeasurableSpace β] [BorelSpace β] {μ : α → Measure β} [∀ a, IsProbabilityMeasure (μ a)]
    (h : ∀ f : β →ᵇ ℝ, Measurable fun a ↦ ∫ y, f y ∂μ a) : Measurable μ := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    ((BorelSpace.measurable_eq (α := β)).trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed fun F hF ↦ ?_
  have hF' : IsClosed F := hF
  refine measurable_of_tendsto_metrizable (f := fun n a ↦ ∫⁻ y, hF'.apprSeq n y ∂μ a) (fun n ↦ ?_)
    (tendsto_pi_nhds.2 fun a ↦ HasOuterApproxClosed.tendsto_lintegral_apprSeq hF' (μ a))
  have h1 := (h (.mkOfCompact ⟨fun y ↦ (hF'.apprSeq n y : ℝ), by fun_prop⟩)).ennreal_ofReal
  convert h1 using 2 with a
  have h2 := (hF'.apprSeq n).toReal_lintegral_coe_eq_integral (μ a)
  change _ = ENNReal.ofReal (∫ y, (hF'.apprSeq n y : ℝ) ∂μ a)
  rw [← h2, ENNReal.ofReal_toReal ((hF'.apprSeq n).lintegral_lt_top_of_nnreal (μ a)).ne]

/-- A pointwise limit of smaller lower semicontinuous functions is lower semicontinuous. -/
private lemma lower_of_tendsto {Y : Type*} [TopologicalSpace Y] {v : ℕ → Y → ℝ} {u : Y → ℝ} (hv : ∀ n z y, y < v n z → ∀ᶠ w in 𝓝 z, y < v n w)
    (hle : ∀ n z, v n z ≤ u z) (hlim : ∀ z, Tendsto (fun n ↦ v n z) atTop (𝓝 (u z))) (z : Y) (y : ℝ) (hy : y < u z) :
    ∀ᶠ w in 𝓝 z, y < u w := by
  obtain ⟨n, hn⟩ := ((hlim z).eventually_const_lt hy).exists
  exact (hv n z y hn).mono fun w hw ↦ hw.trans_le (hle n w)

variable {Z : Type*} [TopologicalSpace Z]

/-- The path `p` after the time `r`. -/
private def shift (r : ℝ≥0) (p : C(ℝ≥0, Z)) : C(ℝ≥0, Z) := ⟨fun s ↦ p (s + r), by fun_prop⟩

private lemma shift_apply (r s : ℝ≥0) (p : C(ℝ≥0, Z)) : shift r p s = p (s + r) := rfl

private lemma continuous_shift (r : ℝ≥0) : Continuous (shift r : C(ℝ≥0, Z) → C(ℝ≥0, Z)) :=
  ContinuousMap.continuous_precomp (⟨fun s ↦ s + r, by fun_prop⟩ : C(ℝ≥0, ℝ≥0))

private lemma shift_shift (r s : ℝ≥0) (p : C(ℝ≥0, Z)) : shift s (shift r p) = shift (s + r) p := by
  ext u
  rw [shift_apply, shift_apply, shift_apply, add_assoc]

/-- The process `J` along a shifted path is an increment of `J`. -/
private lemma J_shift (f g : Z →ᵇ ℝ) (r t : ℝ≥0) (p : C(ℝ≥0, Z)) : J f g t (shift r p) = J f g (t + r) p - J f g r p := by
  have h1 : Set.Ioc 0 (t + r) = Set.Ioc 0 r ∪ Set.Ioc r (t + r) := (Set.Ioc_union_Ioc_eq_Ioc zero_le le_add_self).symm
  have h2 := integral_lebesgueNNReal_Ioc_add (fun s ↦ g (p s)) r 0 t
  rw [add_zero, add_comm r t] at h2
  rw [J, J, J, h1, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (integrableOn_path g _ _ _) (integrableOn_path g _ _ _), h2]
  simp only [shift_apply, zero_add, add_comm r]
  ring

end General

/-! ### Solutions after a fixed time -/

section Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
  {D : HessianConnection I S} {a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯} {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}

omit [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The process of the martingale problem is a process `J`. -/
private lemma exists_J (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ} (hc : IsSmoothTensorField I c) (f : C^∞⟮I, S; ℝ⟯)
    (hf : HasCompactSupport f) : ∃ F G : OnePoint S →ᵇ ℝ, F OnePoint.infty = 0 ∧ G OnePoint.infty = 0 ∧ inc f (op D a c f) = J F G :=
  ⟨.mkOfCompact ⟨_, continuous_elim f.contMDiff.continuous hf⟩, .mkOfCompact ⟨_, continuous_elim_op D a c hc f hf⟩, rfl, rfl, rfl⟩

/-- A solution, conditioned on an event of the past at the time `r`, solves the problem again after
this time. -/
private lemma full_shift (hc : IsSmoothTensorField I c) {P : Measure C(ℝ≥0, OnePoint S)} [IsProbabilityMeasure P]
    (hP : Full D a c (evalFiltration (OnePoint S)) P id) (r : ℝ≥0) {A : Set C(ℝ≥0, OnePoint S)}
    (hA : MeasurableSet[evalFiltration (OnePoint S) r] A) (hA0 : P A ≠ 0) :
    IsProbabilityMeasure (((P A)⁻¹ • P.restrict A).map (shift r)) ∧
      Full D a c (evalFiltration (OnePoint S)) (((P A)⁻¹ • P.restrict A).map (shift r)) id := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  have hm : Measurable (shift r : C(ℝ≥0, OnePoint S) → C(ℝ≥0, OnePoint S)) := (continuous_shift r).measurable
  have hQ : IsProbabilityMeasure ((P A)⁻¹ • P.restrict A) := ⟨by simp [ENNReal.inv_mul_cancel hA0 (measure_ne_top P A)]⟩
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hQ, fun t ↦ measurable_iff_comap_le.2 (comap_eval_le t), ?_, fun f hf ↦ ?_⟩
  · refine (ae_map_iff hm.aemeasurable (KilledTests.measurableSet_isFellerPath I)).2 (Measure.ae_smul_measure (ae_restrict_of_ae ?_) _)
    exact hP.2.1.mono fun p hp ↦ hp.shiftPath r
  · obtain ⟨F, G, -, -, hFG⟩ := exists_J D a hc f hf
    have hM : Martingale (J F G) (evalFiltration (OnePoint S)) P := hFG ▸ hP.2.2 f hf
    let 𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, OnePoint S)) :=
      ⟨fun t ↦ evalFiltration (OnePoint S) (t + r), fun s t hst ↦ (evalFiltration (OnePoint S)).mono (by gcongr), fun t ↦ (evalFiltration (OnePoint S)).le _⟩
    have h1 : Martingale (fun t p ↦ J F G t (shift r p)) 𝓖 P := by
      have h2 : Martingale (fun t ↦ J F G (t + r)) 𝓖 P := ⟨fun t ↦ hM.1 (t + r), fun s t hst ↦ hM.2 (s + r) (t + r) (by gcongr)⟩
      have h3 (t : ℝ≥0) : StronglyMeasurable[𝓖 t] (J F G r) := (hM.1 r).mono ((evalFiltration (OnePoint S)).mono le_add_self)
      have h4 : Martingale (fun _ : ℝ≥0 ↦ J F G r) 𝓖 P :=
        ⟨h3, fun s t _ ↦ (condExp_of_stronglyMeasurable (𝓖.le s) (h3 s) (hM.integrable r)).eventuallyEq⟩
      have h5 : (fun t p ↦ J F G t (shift r p)) = (fun t ↦ J F G (t + r)) - fun _ ↦ J F G r := by
        funext t p
        exact J_shift F G r t p
      rw [h5]
      exact h2.sub h4
    have hA' : MeasurableSet[𝓖 0] A := (evalFiltration (OnePoint S)).mono le_add_self A hA
    have h6 := SurvivalWeights.martingale_cond h1 hA' hA0
    rw [hFG]
    refine martingale_map (P := (P A)⁻¹ • P.restrict A) hm (fun t ↦ measurable_iff_comap_le.2 (comap_evalFiltration_le (fun s ↦ ?_) t))
      (stronglyAdapted_J F G) h6
    exact measurable_iff_comap_le.2 (comap_eval_le (s + r))

/-- If the integral of `G` is the integral of `u(p_0)` for all solutions, then `u(p_r)` is the
conditional expectation of `G`, along the path after `r`, given the past at `r`. -/
private lemma condExp_shift (hc : IsSmoothTensorField I c) {G : C(ℝ≥0, OnePoint S) → ℝ} (hG : Measurable G) {C : ℝ} (hGC : ∀ p, ‖G p‖ ≤ C)
    {u : OnePoint S → ℝ} (hu : Measurable u) {C' : ℝ} (huC : ∀ z, ‖u z‖ ≤ C')
    (h : ∀ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P → Full D a c (evalFiltration (OnePoint S)) P id → ∫ p, G p ∂P = ∫ p, u (p 0) ∂P)
    {P : Measure C(ℝ≥0, OnePoint S)} [IsProbabilityMeasure P] (hP : Full D a c (evalFiltration (OnePoint S)) P id) (r : ℝ≥0) :
    P[fun p ↦ G (shift r p) | evalFiltration (OnePoint S) r] =ᵐ[P] fun p ↦ u (p r) := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  have hm : Measurable (shift r : C(ℝ≥0, OnePoint S) → C(ℝ≥0, OnePoint S)) := (continuous_shift r).measurable
  have hur : Measurable[evalFiltration (OnePoint S) r] fun p : C(ℝ≥0, OnePoint S) ↦ u (p r) :=
    hu.comp (measurable_iff_comap_le.2 (comap_eval_le r))
  have h1 : Integrable (fun p ↦ G (shift r p)) P := .of_bound (hG.comp hm).aestronglyMeasurable C (.of_forall fun p ↦ hGC _)
  have h2 : Integrable (fun p : C(ℝ≥0, OnePoint S) ↦ u (p r)) P :=
    .of_bound (hu.comp (measurable_eval r)).aestronglyMeasurable C' (.of_forall fun p ↦ huC _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((evalFiltration (OnePoint S)).le r) h1 (fun A _ _ ↦ h2.integrableOn) (fun A hA _ ↦ ?_)
    hur.stronglyMeasurable.aestronglyMeasurable).symm
  by_cases hA0 : P A = 0
  · rw [Measure.restrict_eq_zero.2 hA0, integral_zero_measure, integral_zero_measure]
  obtain ⟨h3, h4⟩ := full_shift hc hP r hA hA0
  have h5 := h _ h3 h4
  rw [integral_map hm.aemeasurable hG.aestronglyMeasurable,
    integral_map (f := fun p : C(ℝ≥0, OnePoint S) ↦ u (p 0)) hm.aemeasurable (hu.comp (measurable_eval 0)).aestronglyMeasurable,
    integral_smul_measure, integral_smul_measure] at h5
  simp only [shift_apply, zero_add] at h5
  exact (smul_right_injective ℝ (ENNReal.toReal_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 (measure_ne_top P A), ENNReal.inv_ne_top.2 hA0⟩) h5).symm

/-! ### Iteration of the weights -/

/-- Iteration of a weight along `n` segments of length `h`. -/
private lemma exists_iterate (hc : IsSmoothTensorField I c) {W : C(ℝ≥0, OnePoint S) → ℝ} {h : ℝ≥0} (hWc : Continuous W)
    (hW1 : ∀ p, W p ∈ Set.Icc (0 : ℝ) 1) (hWp : ∀ p q, (∀ s ≤ h, p s = q s) → W p = W q)
    (hW : ∀ f : OnePoint S →ᵇ ℝ, ∃ g : OnePoint S →ᵇ ℝ, ∀ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P →
      Full D a c (evalFiltration (OnePoint S)) P id → ∫ p, W p * f (p h) ∂P = ∫ p, g (p 0) ∂P) (f : OnePoint S →ᵇ ℝ) (n : ℕ) :
    ∃ g : OnePoint S →ᵇ ℝ, ∀ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P → Full D a c (evalFiltration (OnePoint S)) P id →
      ∫ p, (∏ i ∈ Finset.range n, W (shift (i * h) p)) * f (p (n * h)) ∂P = ∫ p, g (p 0) ∂P := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  induction n with
  | zero => exact ⟨f, fun P _ _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨g', hg'⟩ := hW g
    refine ⟨g', fun P hP hPf ↦ ?_⟩
    rw [← hg' P hP hPf]
    let G : C(ℝ≥0, OnePoint S) → ℝ := fun p ↦ (∏ i ∈ Finset.range n, W (shift (i * h) p)) * f (p (n * h))
    have hGc : Continuous G := (continuous_finsetProd _ fun i _ ↦ hWc.comp (continuous_shift _)).mul (f.continuous.comp (continuous_eval_const _))
    have hGC (p : C(ℝ≥0, OnePoint S)) : ‖G p‖ ≤ ‖f‖ := by
      rw [norm_mul, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hW1 _).1)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀ (fun i _ ↦ (hW1 _).1) fun i _ ↦ (hW1 _).2)).trans (f.norm_coe_le_norm _)
    have h1 (p : C(ℝ≥0, OnePoint S)) :
        (∏ i ∈ Finset.range (n + 1), W (shift (i * h) p)) * f (p ((n + 1 : ℕ) * h)) = W p * G (shift h p) := by
      have h2 (i : ℕ) : shift (i * h) (shift h p) = shift ((i + 1 : ℕ) * h) p := by
        rw [shift_shift, Nat.cast_add_one, add_one_mul]
      have h3 : shift ((0 : ℕ) * h) p = p := by
        ext s
        rw [shift_apply, Nat.cast_zero, zero_mul, add_zero]
      have h4 : shift h p (n * h) = p ((n + 1 : ℕ) * h) := by
        rw [shift_apply, Nat.cast_add_one, add_one_mul]
      simp only [G, h2, h4]
      rw [Finset.prod_range_succ', h3]
      ring
    have hWm : StronglyMeasurable[evalFiltration (OnePoint S) h] W := by
      have h2 : W = W ∘ stoppedPath h := by
        funext p
        exact hWp _ _ fun s hs ↦ by rw [stoppedPath_apply, min_eq_left hs]
      rw [h2]
      exact (hWc.measurable.comp (measurable_stoppedPath h)).stronglyMeasurable
    have h5 : Integrable (fun p ↦ G (shift h p)) P :=
      .of_bound (hGc.comp (continuous_shift h)).measurable.aestronglyMeasurable ‖f‖ (.of_forall fun p ↦ hGC _)
    have h6 := condExp_stronglyMeasurable_mul_of_bound ((evalFiltration (OnePoint S)).le h) hWm h5 1
      (.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hW1 p).1]; exact (hW1 p).2)
    have h7 := condExp_shift hc hGc.measurable hGC g.continuous.measurable g.norm_coe_le_norm hg hPf h
    calc ∫ p, (∏ i ∈ Finset.range (n + 1), W (shift (i * h) p)) * f (p ((n + 1 : ℕ) * h)) ∂P = ∫ p, (W * fun p ↦ G (shift h p)) p ∂P := by
          simp only [h1, Pi.mul_apply]
      _ = ∫ p, (P[W * fun p ↦ G (shift h p) | evalFiltration (OnePoint S) h]) p ∂P := (integral_condExp ((evalFiltration (OnePoint S)).le h)).symm
      _ = ∫ p, W p * g (p h) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [h6, h7] with p h8 h9
          rw [h8, Pi.mul_apply, h9]

variable [BoundarylessManifold I S]

/-- Weights with values in `[0, 1]`, equal to `1` for large `n` along every path that does not reach
`∞` before `t`, such that the integral of the weight times `f(p_t)` is the integral of a continuous
function of the initial point, the same one for all solutions. -/
private lemma exists_weights (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ} (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) (t : ℝ≥0) :
    ∃ Φ : ℕ → C(ℝ≥0, OnePoint S) → ℝ, (∀ n, Continuous (Φ n)) ∧ (∀ n p, Φ n p ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ p, (∀ s ≤ t, p s ≠ OnePoint.infty) → ∀ᶠ n in atTop, Φ n p = 1) ∧
        ∀ f : OnePoint S →ᵇ ℝ, ∃ g : ℕ → OnePoint S →ᵇ ℝ, ∀ n, ∀ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P →
          Full D a c (evalFiltration (OnePoint S)) P id → ∫ p, Φ n p * f (p t) ∂P = ∫ p, g n (p 0) ∂P := by
  obtain ⟨W, h1, h2, h3⟩ := SurvivalWeights.step D a c hc hn
  let h : ℕ → ℝ≥0 := fun n ↦ t / (n + 1 : ℕ)
  have hW1 (n : ℕ) := (h1 (h n) (n + 1)).2.1
  refine ⟨fun n p ↦ ∏ i ∈ Finset.range (n + 1), W (h n) (n + 1) (shift (i * h n) p), fun n ↦ ?_, fun n p ↦ ⟨?_, ?_⟩, fun p hp ↦ ?_, fun f ↦ ?_⟩
  · exact continuous_finsetProd _ fun i _ ↦ (h1 _ _).1.comp (continuous_shift _)
  · exact Finset.prod_nonneg fun i _ ↦ (hW1 n _).1
  · exact Finset.prod_le_one₀ (fun i _ ↦ (hW1 n _).1) fun i _ ↦ (hW1 n _).2
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually (h3 p t hp)] with n hn
    exact Finset.prod_eq_one fun i hi ↦ hn i (Finset.mem_range.1 hi)
  · choose g hg using fun n ↦ exists_iterate hc (h1 (h n) (n + 1)).1 (hW1 n) (h1 (h n) (n + 1)).2.2.1 (h2 (h n) (n + 1)) f (n + 1)
    refine ⟨g, fun n P hP hPf ↦ ?_⟩
    have h4 : ((n + 1 : ℕ) : ℝ≥0) * h n = t := mul_div_cancel₀ t (Nat.cast_ne_zero.2 n.succ_ne_zero)
    rw [← hg n P hP hPf, h4]

omit [BoundarylessManifold I S] in
/-- For `f` equal to `0` at `∞`, the integrals with the weights converge to the integral of
`f(p_t)`. -/
private lemma tendsto_weights {t : ℝ≥0} {Φ : ℕ → C(ℝ≥0, OnePoint S) → ℝ} (hΦc : ∀ n, Continuous (Φ n)) (hΦ : ∀ n p, Φ n p ∈ Set.Icc (0 : ℝ) 1)
    (hΦ1 : ∀ p, (∀ s ≤ t, p s ≠ OnePoint.infty) → ∀ᶠ n in atTop, Φ n p = 1) {f : OnePoint S →ᵇ ℝ} (hf : f OnePoint.infty = 0)
    {P : Measure C(ℝ≥0, OnePoint S)} [IsProbabilityMeasure P] (hP : Full D a c (evalFiltration (OnePoint S)) P id) :
    Tendsto (fun n ↦ ∫ p, Φ n p * f (p t) ∂P) atTop (𝓝 (∫ p, f (p t) ∂P)) := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ ((hΦc n).mul (f.continuous.comp (continuous_eval_const t))).measurable.aestronglyMeasurable) (integrable_const _)
    (fun n ↦ .of_forall fun p ↦ ?_) ?_
  · rw [norm_mul, Real.norm_of_nonneg (hΦ n p).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hΦ n p).2).trans (f.norm_coe_le_norm _)
  · filter_upwards [hP.2.1] with p hp
    by_cases h : ∃ s ≤ t, p s = OnePoint.infty
    · obtain ⟨s, hs, h1⟩ := h
      have h2 : p t = OnePoint.infty := hp.absorbing s (.inl h1) t hs
      simp only [h2, hf, mul_zero]
      exact tendsto_const_nhds
    · push Not at h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hΦ1 p h] with n hn
      rw [hn, one_mul]

/-! ### The reference laws and the kernels -/

/-- For every initial point in `S ∪ {∞}` there is a solution. From `∞` it is the constant path. -/
private lemma exists_law [MeasurableSpace S] [BorelSpace S] (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ} (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) (z : OnePoint S) :
    ∃ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P ∧ Full D a c (evalFiltration (OnePoint S)) P id ∧ ∀ᵐ p ∂P, p 0 = z := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  induction z using OnePoint.rec with
  | coe x => exact MaximalLaw.existsLaw D a c hc hn x
  | infty =>
    let e : C(ℝ≥0, OnePoint S) := .const _ OnePoint.infty
    refine ⟨Measure.dirac e, inferInstance, ⟨fun t ↦ measurable_iff_comap_le.2 (comap_eval_le t), ?_, fun f hf ↦ ?_⟩, ?_⟩
    · refine (ae_dirac_iff (KilledTests.measurableSet_isFellerPath I)).2 ⟨e.continuous.isCadlag, fun _ _ _ _ ↦ rfl⟩
    · obtain ⟨F, G, hF, hG, hFG⟩ := exists_J D a hc f hf
      rw [hFG]
      refine (martingale_zero ℝ (evalFiltration (OnePoint S)) (Measure.dirac e)).congr (stronglyAdapted_J F G) fun t ↦ ?_
      have h1 : Measurable (J F G t) := ((stronglyAdapted_J F G t).mono ((evalFiltration (OnePoint S)).le t)).measurable
      refine (ae_dirac_iff (measurableSet_eq_fun measurable_const h1)).2 ?_
      change (0 : ℝ) = J F G t e
      simp [J, e, hG]
    · exact (ae_dirac_iff (measurable_eval 0 (measurableSet_singleton _))).2 rfl

/-- The solutions have common transition kernels `k`, given at each point by a reference solution.
The law at `t` of every solution is the image of its initial law by `k t`. The integral of a
nonnegative continuous function that vanishes at `∞` is lower semicontinuous in the initial point.
-/
private lemma exists_kernel [MeasurableSpace S] [BorelSpace S] (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ} (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) (t : ℝ≥0) :
    ∃ k : Kernel (OnePoint S) (OnePoint S), IsMarkovKernel k ∧
      (∀ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P → Full D a c (evalFiltration (OnePoint S)) P id →
        P.map (fun p ↦ p t) = (P.map fun p ↦ p 0).bind k) ∧
        ∀ f : OnePoint S →ᵇ ℝ, f OnePoint.infty = 0 → (∀ y, 0 ≤ f y) → ∀ z y, y < ∫ w, f w ∂k z → ∀ᶠ z' in 𝓝 z, y < ∫ w, f w ∂k z' := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  choose Q hQ hQf hQ0 using exists_law D a hc hn
  obtain ⟨Φ, hΦc, hΦ, hΦ1, hΦg⟩ := exists_weights D a hc hn t
  have hev : Measurable fun p : C(ℝ≥0, OnePoint S) ↦ p t := measurable_eval t
  have hint (f : OnePoint S →ᵇ ℝ) (P : Measure C(ℝ≥0, OnePoint S)) [IsProbabilityMeasure P] : ∫ w, f w ∂P.map (fun p ↦ p t) = ∫ p, f (p t) ∂P :=
    integral_map hev.aemeasurable f.continuous.aestronglyMeasurable
  have hstart (g : OnePoint S →ᵇ ℝ) (z : OnePoint S) : ∫ p, g (p 0) ∂Q z = g z := by
    rw [integral_congr_ae ((hQ0 z).mono fun p hp ↦ show g (p 0) = g z by rw [hp])]
    simp
  -- the functions that vanish at `∞`
  have h0 (f : OnePoint S →ᵇ ℝ) (hf : f OnePoint.infty = 0) : Measurable (fun z ↦ ∫ p, f (p t) ∂Q z) ∧
      ∀ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P → Full D a c (evalFiltration (OnePoint S)) P id →
        ∫ p, f (p t) ∂P = ∫ p, ∫ q, f (q t) ∂Q (p 0) ∂P := by
    obtain ⟨g, hg⟩ := hΦg f
    have h1 (z : OnePoint S) : Tendsto (fun n ↦ g n z) atTop (𝓝 (∫ p, f (p t) ∂Q z)) := by
      refine (tendsto_weights hΦc hΦ hΦ1 hf (hQf z)).congr fun n ↦ ?_
      rw [hg n _ (hQ z) (hQf z), hstart]
    refine ⟨measurable_of_tendsto_metrizable (fun n ↦ (g n).continuous.measurable) (tendsto_pi_nhds.2 h1), fun P hP hPf ↦ ?_⟩
    have h2 (n : ℕ) (z : OnePoint S) : ‖g n z‖ ≤ ‖f‖ := by
      rw [← hstart (g n) z, ← hg n _ (hQ z) (hQf z)]
      refine (norm_integral_le_of_norm_le_const (C := ‖f‖) (.of_forall fun p ↦ ?_)).trans (by simp)
      rw [norm_mul, Real.norm_of_nonneg (hΦ n p).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hΦ n p).2).trans (f.norm_coe_le_norm _)
    refine tendsto_nhds_unique (tendsto_weights hΦc hΦ hΦ1 hf hPf) ?_
    simp only [hg _ P hP hPf]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ ((g n).continuous.comp (continuous_eval_const 0)).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun p ↦ h2 n _) (.of_forall fun p ↦ h1 _)
  -- all continuous functions
  have h1 (f : OnePoint S →ᵇ ℝ) : Measurable (fun z ↦ ∫ p, f (p t) ∂Q z) ∧
      ∀ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P → Full D a c (evalFiltration (OnePoint S)) P id →
        ∫ p, f (p t) ∂P = ∫ p, ∫ q, f (q t) ∂Q (p 0) ∂P := by
    let f0 : OnePoint S →ᵇ ℝ := f - .const _ (f OnePoint.infty)
    obtain ⟨h2, h3⟩ := h0 f0 (sub_self _)
    have h4 (P : Measure C(ℝ≥0, OnePoint S)) [IsProbabilityMeasure P] : ∫ p, f (p t) ∂P = ∫ p, f0 (p t) ∂P + f OnePoint.infty := by
      have h5 : Integrable (fun p : C(ℝ≥0, OnePoint S) ↦ f (p t)) P :=
        .of_bound (f.continuous.measurable.comp hev).aestronglyMeasurable ‖f‖ (.of_forall fun p ↦ f.norm_coe_le_norm _)
      change _ = ∫ p, (f (p t) - f OnePoint.infty) ∂P + _
      rw [integral_sub h5 (integrable_const _)]
      simp
    simp only [h4]
    refine ⟨h2.add_const _, fun P hP hPf ↦ ?_⟩
    have h6 : Integrable (fun p : C(ℝ≥0, OnePoint S) ↦ ∫ q, f0 (q t) ∂Q (p 0)) P := by
      refine .of_bound (h2.comp (measurable_eval 0)).aestronglyMeasurable ‖f0‖ (.of_forall fun p ↦ ?_)
      exact (norm_integral_le_of_norm_le_const (.of_forall fun q ↦ f0.norm_coe_le_norm _)).trans (by simp)
    rw [h4, h3 P hP hPf, integral_add h6 (integrable_const _)]
    simp
  have hprob (z : OnePoint S) : IsProbabilityMeasure ((Q z).map fun p ↦ p t) := (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).2 (hQ z)
  let k : Kernel (OnePoint S) (OnePoint S) := ⟨fun z ↦ (Q z).map fun p ↦ p t, measurable_of_integral fun f ↦ by simpa only [hint] using (h1 f).1⟩
  have hk (z : OnePoint S) : k z = (Q z).map fun p ↦ p t := rfl
  have hkm : IsMarkovKernel k := ⟨hprob⟩
  refine ⟨k, hkm, fun P hP hPf ↦ ?_, fun f hf hf0 ↦ ?_⟩
  · have hP0 : IsProbabilityMeasure (P.map fun p ↦ p 0) := (Measure.isProbabilityMeasure_map_iff (measurable_eval 0).aemeasurable).2 hP
    have hPt : IsProbabilityMeasure (P.map fun p ↦ p t) := (Measure.isProbabilityMeasure_map_iff hev.aemeasurable).2 hP
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [Internal.LimitTheorems.integral_bind_kernel _ k f (f.integrable _), hint, (h1 f).2 P hP hPf]
    simp only [hk, hint]
    exact (integral_map (measurable_eval 0).aemeasurable (h1 f).1.aestronglyMeasurable).symm
  · simp only [hk, hint]
    obtain ⟨g, hg⟩ := hΦg f
    have h2 (n : ℕ) (z : OnePoint S) : g n z = ∫ p, Φ n p * f (p t) ∂Q z := by rw [hg n _ (hQ z) (hQf z), hstart]
    have h3 (z : OnePoint S) (F : C(ℝ≥0, OnePoint S) → ℝ) (hF : Continuous F) (hFf : ∀ p, ‖F p‖ ≤ ‖f‖) : Integrable F (Q z) :=
      .of_bound hF.measurable.aestronglyMeasurable ‖f‖ (.of_forall hFf)
    refine lower_of_tendsto (v := fun n z ↦ g n z) (fun n z y hy ↦ (g n).continuous.continuousAt.eventually_const_lt hy) (fun n z ↦ ?_) fun z ↦ ?_
    · rw [h2]
      refine integral_mono (h3 z _ ((hΦc n).mul (f.continuous.comp (continuous_eval_const t))) fun p ↦ ?_)
        (h3 z _ (f.continuous.comp (continuous_eval_const t)) fun p ↦ f.norm_coe_le_norm _) fun p ↦ mul_le_of_le_one_left (hf0 _) (hΦ n p).2
      rw [norm_mul, Real.norm_of_nonneg (hΦ n p).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hΦ n p).2).trans (f.norm_coe_le_norm _)
    · simp only [h2]
      exact tendsto_weights hΦc hΦ hΦ1 hf (hQf z)

/-! ### Continuity without explosion -/

omit [SecondCountableTopology S] [BoundarylessManifold I S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
variable (I) in
include I in
/-- A nonnegative bounded continuous function on `S`, extended by `0` at `∞`, is a limit of smaller
nonnegative continuous functions on `S ∪ {∞}` that vanish at `∞`. -/
private lemma exists_cutoffs [SigmaCompactSpace S] [LocallyCompactSpace S] {f : S →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∃ F : ℕ → OnePoint S →ᵇ ℝ, (∀ n, F n OnePoint.infty = 0) ∧ (∀ n y, 0 ≤ F n y) ∧ (∀ n y, F n y ≤ y.elim 0 f) ∧ ∀ y, Tendsto (fun n ↦ F n y) atTop (𝓝 (y.elim 0 f)) := by
  let K : CompactExhaustion S := default
  choose q hq1 _ hq3 hq4 using fun n ↦ SmoothCutoff.cutoff I (K.isCompact n) isOpen_univ (Set.subset_univ _)
  have h1 (n : ℕ) : Continuous fun y : OnePoint S ↦ y.elim 0 fun x ↦ q n x * f x :=
    continuous_elim ((q n).contMDiff.continuous.mul f.continuous) (hq1 n).mul_right
  refine ⟨fun n ↦ .mkOfCompact ⟨_, h1 n⟩, fun n ↦ rfl, fun n y ↦ ?_, fun n y ↦ ?_, fun y ↦ ?_⟩
  · induction y using OnePoint.rec with
    | infty => exact le_rfl
    | coe x => exact mul_nonneg (hq3 n x).1 (hf x)
  · induction y using OnePoint.rec with
    | infty => exact le_rfl
    | coe x => exact mul_le_of_le_one_left (hf x) (hq3 n x).2
  · induction y using OnePoint.rec with
    | infty => exact tendsto_const_nhds
    | coe x =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (K.find x)] with n hn
      have h2 : q n x = 1 := (hq4 n).self_of_nhdsSet x (K.subset hn (K.mem_find x))
      change f x = q n x * f x
      rw [h2, one_mul]

omit [BoundarylessManifold I S] in
variable (I) in
include I in
/-- If the integrals of the nonnegative continuous functions that vanish at `∞` are lower
semicontinuous in the initial point, and the kernel does not charge `∞`, the integrals of the
bounded continuous functions on `S` are continuous. -/
private lemma continuous_of_lower (k : Kernel (OnePoint S) (OnePoint S)) [IsMarkovKernel k] (hk : ∀ x : S, k x {OnePoint.infty} = 0)
    (h : ∀ f : OnePoint S →ᵇ ℝ, f OnePoint.infty = 0 → (∀ y, 0 ≤ f y) → ∀ z y, y < ∫ w, f w ∂k z → ∀ᶠ z' in 𝓝 z, y < ∫ w, f w ∂k z')
    (f : S →ᵇ ℝ) : Continuous fun x : S ↦ ∫ y, y.elim 0 f ∂k x := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  -- nonnegative functions
  have h1 (f : S →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) : Measurable (fun y : OnePoint S ↦ y.elim 0 f) ∧ (∀ z, Integrable (fun y ↦ y.elim 0 f) (k z)) ∧
      ∀ z y, y < ∫ w, w.elim 0 f ∂k z → ∀ᶠ z' in 𝓝 z, y < ∫ w, w.elim 0 f ∂k z' := by
    obtain ⟨F, hF0, hF1, hF2, hF3⟩ := exists_cutoffs I hf
    have h2 : Measurable fun y : OnePoint S ↦ y.elim 0 f :=
      measurable_of_tendsto_metrizable (fun n ↦ (F n).continuous.measurable) (tendsto_pi_nhds.2 hF3)
    have h3 (y : OnePoint S) : ‖(y.elim 0 f : ℝ)‖ ≤ ‖f‖ := by
      induction y using OnePoint.rec with
      | infty => exact norm_zero.trans_le (norm_nonneg f)
      | coe x => exact f.norm_coe_le_norm x
    have h4 (z : OnePoint S) : Integrable (fun y ↦ y.elim 0 f) (k z) := .of_bound h2.aestronglyMeasurable ‖f‖ (.of_forall h3)
    refine ⟨h2, h4, lower_of_tendsto (fun n ↦ h (F n) (hF0 n) (hF1 n)) (fun n z ↦ integral_mono ((F n).integrable _) (h4 z) (hF2 n)) fun z ↦ ?_⟩
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) (fun n ↦ (F n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun y ↦ ?_) (.of_forall hF3)
    rw [Real.norm_of_nonneg (hF1 n y)]
    exact (hF2 n y).trans ((le_abs_self _).trans (h3 y))
  -- the functions `‖f‖ + f` and `‖f‖ - f`
  let f1 : S →ᵇ ℝ := .const _ ‖f‖ + f
  let f2 : S →ᵇ ℝ := .const _ ‖f‖ - f
  obtain ⟨-, h2, h3⟩ := h1 f1 fun x ↦ by
    change 0 ≤ ‖f‖ + f x
    linarith [neg_le_of_abs_le (f.norm_coe_le_norm x)]
  obtain ⟨-, h4, h5⟩ := h1 f2 fun x ↦ by
    change 0 ≤ ‖f‖ - f x
    linarith [le_of_abs_le (f.norm_coe_le_norm x)]
  have h6 (x : S) : ∀ᵐ y ∂k x, y ≠ OnePoint.infty := measure_eq_zero_iff_ae_notMem.1 (hk x)
  have h7 (x : S) : ∫ y, y.elim 0 f ∂k x = ∫ y, y.elim 0 f1 ∂k x - ‖f‖ := by
    have h8 : ∫ y, y.elim 0 f ∂k x = ∫ y, (y.elim 0 f1 - ‖f‖) ∂k x := by
      refine integral_congr_ae ((h6 x).mono fun y hy ↦ ?_)
      obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hy
      change f w = ‖f‖ + f w - ‖f‖
      ring
    rw [h8, integral_sub (h2 x) (integrable_const _)]
    simp
  have h9 (x : S) : ∫ y, y.elim 0 f ∂k x = ‖f‖ - ∫ y, y.elim 0 f2 ∂k x := by
    have h8 : ∫ y, y.elim 0 f ∂k x = ∫ y, (‖f‖ - y.elim 0 f2) ∂k x := by
      refine integral_congr_ae ((h6 x).mono fun y hy ↦ ?_)
      obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hy
      change f w = ‖f‖ - (‖f‖ - f w)
      ring
    rw [h8, integral_sub (integrable_const _) (h4 x)]
    simp
  refine continuous_iff_continuousAt.2 fun x ↦ tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · beta_reduce at hy
    rw [h7] at hy
    filter_upwards [OnePoint.continuous_coe.continuousAt.eventually (h3 x (y + ‖f‖) (by linarith))] with x' hx'
    rw [h7]
    linarith
  · beta_reduce at hy
    rw [h9] at hy
    filter_upwards [OnePoint.continuous_coe.continuousAt.eventually (h5 x (‖f‖ - y) (by linarith))] with x' hx'
    rw [h9]
    linarith

end Problem

/-! ### The transition kernels -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- All solutions of the martingale problem of the operator `f ↦ ½ c(∇f) + df(a)` on the continuous
paths in `S ∪ {∞}`, absorbed at `∞`, are Markov processes with the same homogeneous transition
kernels `k`. If from the points of `S` the point `∞` is not reached at the time `t`, then `k t` maps
the bounded continuous functions on `S` to continuous functions on `S`. -/
theorem transitions (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) :
    ∃ k : ℝ≥0 → Kernel (OnePoint S) (OnePoint S),
      (∀ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P → Full D a c (evalFiltration (OnePoint S)) P id →
        HasTransitionKernels (fun t p ↦ p t) (evalFiltration (OnePoint S)) (fun s t ↦ k (t - s)) P) ∧
      ∀ t, (∀ x : S, k t x {OnePoint.infty} = 0) → ∀ f : S →ᵇ ℝ, Continuous (fun x : S ↦ ∫ y, y.elim 0 f ∂k t x) := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  choose k hkm hk hkc using exists_kernel D a hc hn
  refine ⟨k, fun P hP hPf ↦ ⟨fun t ↦ measurable_iff_comap_le.2 (comap_eval_le t), fun s t _ ↦ hkm (t - s), fun s t hst B hB ↦ ?_⟩,
    fun t ht f ↦ continuous_of_lower I (k t) ht (hkc t) f⟩
  have hev (r : ℝ≥0) : Measurable fun p : C(ℝ≥0, OnePoint S) ↦ p r := measurable_eval r
  have h1 : Measurable (B.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hB
  have h2 (y : OnePoint S) : ‖B.indicator (fun _ ↦ (1 : ℝ)) y‖ ≤ 1 := by
    by_cases hy : y ∈ B <;> simp [hy]
  have h3 : Measurable fun z ↦ (k (t - s) z).real B := ((k (t - s)).measurable_coe hB).ennreal_toReal
  have h4 (z : OnePoint S) : ‖(k (t - s) z).real B‖ ≤ 1 := by
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have h5 := condExp_shift (G := fun p ↦ B.indicator (fun _ ↦ (1 : ℝ)) (p (t - s))) hc (h1.comp (hev _)) (fun p ↦ h2 _) h3 h4
    (fun P' hP' hPf' ↦ ?_) hPf s
  · simp only [shift_apply, tsub_add_cancel_of_le hst] at h5
    exact h5
  · have hP0 : IsProbabilityMeasure (P'.map fun p ↦ p 0) := (Measure.isProbabilityMeasure_map_iff (hev 0).aemeasurable).2 hP'
    have hPt : IsProbabilityMeasure (P'.map fun p ↦ p (t - s)) := (Measure.isProbabilityMeasure_map_iff (hev _).aemeasurable).2 hP'
    have h6 : Integrable (B.indicator fun _ ↦ (1 : ℝ)) (P'.map fun p ↦ p (t - s)) := .of_bound h1.aestronglyMeasurable 1 (.of_forall h2)
    rw [← integral_map (f := B.indicator fun _ ↦ (1 : ℝ)) (hev _).aemeasurable h1.aestronglyMeasurable]
    rw [hk (t - s) P' hP' hPf'] at h6 ⊢
    rw [Internal.LimitTheorems.integral_bind_kernel _ _ _ h6, integral_map (hev 0).aemeasurable]
    · refine integral_congr_ae (.of_forall fun p ↦ ?_)
      exact integral_indicator_one hB
    · exact h1.stronglyMeasurable.integral_kernel.aestronglyMeasurable

end Main

end MinimalTransition

end Kallenberg.Internal.StochasticGeometry
