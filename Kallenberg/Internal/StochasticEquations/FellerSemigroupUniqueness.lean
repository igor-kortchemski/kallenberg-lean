/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.EllipticOperatorChecks
public import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
public import Kallenberg.Feller.Regularization
public import Kallenberg.Feller.Diffusion
public import Kallenberg.Feller.Dynkin
public import Kallenberg.Feller.Generator
public import Kallenberg.Feller.Compactification
public import Kallenberg.Internal.Feller.SmoothCompactSupport
public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.BrownianCalculus.CompletedFiltration
public import Kallenberg.Internal.LevyProcesses.Completions
public import Kallenberg.Internal.StochasticEquations.SolutionPathSpace
public import Kallenberg.Internal.StochasticEquations.SolutionSecondOrderOperator

/-! # Uniqueness of the Feller semigroup of a well-posed martingale problem

Used for the statements of `Kallenberg.StochasticEquations.WellPosedness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty ContDiff Classical

namespace Kallenberg.Internal.StochasticEquations

private local instance measurableSpace_onePoint {d : ℕ} :
    MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin d))) := borel _
private local instance borelSpace_onePoint {d : ℕ} :
    BorelSpace (OnePoint (EuclideanSpace ℝ (Fin d))) := ⟨rfl⟩

attribute [local instance] Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion

attribute [local instance] pseudoMetrizableSpace_matrix secondCountableTopology_matrix

section Transport

/-- Composition with a homeomorphism as a continuous linear map on `C₀(·, ℝ)`. -/
private noncomputable def zeroAtInftyCompCLM {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) :
    C₀(Y, ℝ) →L[ℝ] C₀(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.comp h.toCocompactMap
      map_add' := fun f g => by ext x; rfl
      map_smul' := fun c f => by ext x; rfl }
    1 fun f => by
      rw [one_mul]
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro x
      change |(f.comp h.toCocompactMap) x| ≤ ‖f‖
      rw [ZeroAtInftyContinuousMap.coe_comp_to_continuous_fun]
      exact Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f (h x)

private lemma zeroAtInftyCompCLM_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (f : C₀(Y, ℝ)) (x : X) :
    zeroAtInftyCompCLM h f x = f (h x) := rfl

private lemma norm_zeroAtInftyCompCLM_le_one {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : ‖zeroAtInftyCompCLM h‖ ≤ 1 := by
  rw [ContinuousLinearMap.opNorm_le_iff (by norm_num : (0 : ℝ) ≤ 1)]
  intro f
  rw [one_mul]
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro x
  change |(f.comp h.toCocompactMap) x| ≤ ‖f‖
  rw [ZeroAtInftyContinuousMap.coe_comp_to_continuous_fun]
  exact Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f (h x)

private lemma zeroAtInftyCompCLM_comp_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (f : C₀(Y, ℝ)) : zeroAtInftyCompCLM h.symm (zeroAtInftyCompCLM h f) = f := by
  ext y
  simp [zeroAtInftyCompCLM_apply]

private lemma zeroAtInftyCompCLM_symm_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (g : C₀(X, ℝ)) : zeroAtInftyCompCLM h (zeroAtInftyCompCLM h.symm g) = g := by
  ext x
  simp [zeroAtInftyCompCLM_apply]

private noncomputable def transportSemigroup {d : ℕ}
    (T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)) :
    ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  fun t => (zeroAtInftyCompCLM e).comp ((T t).comp (zeroAtInftyCompCLM e.symm))

private lemma transportSemigroup_apply {d : ℕ}
    {T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)} (t : ℝ≥0)
    (g : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    transportSemigroup T t g x =
      T t (zeroAtInftyCompCLM (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm g) (WithLp.ofLp x) := rfl

private lemma transportSemigroup_isFellerSemigroup {d : ℕ}
    {T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)} (hT : IsFellerSemigroup T) :
    IsFellerSemigroup (transportSemigroup T) := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  refine
    { zero := ?_
      add := ?_
      nonneg := ?_
      norm_le_one := ?_
      tendsto_zero := ?_ }
  · ext g
    simp only [transportSemigroup, ContinuousLinearMap.comp_apply]
    rw [hT.zero, ContinuousLinearMap.id_apply, zeroAtInftyCompCLM_symm_comp]
    rfl
  · intro s t
    ext g x
    change zeroAtInftyCompCLM e (T (s + t) (zeroAtInftyCompCLM e.symm g)) x =
      zeroAtInftyCompCLM e (T s (zeroAtInftyCompCLM e.symm (zeroAtInftyCompCLM e (T t (zeroAtInftyCompCLM e.symm g))))) x
    rw [hT.add, zeroAtInftyCompCLM_comp_symm]
    rfl
  · intro t f hf x
    change 0 ≤ T t (zeroAtInftyCompCLM e.symm f) (e x)
    apply hT.nonneg
    intro y
    exact hf (e.symm y)
  · intro t
    have he : ‖zeroAtInftyCompCLM e‖ ≤ 1 := norm_zeroAtInftyCompCLM_le_one e
    have hes : ‖zeroAtInftyCompCLM e.symm‖ ≤ 1 := norm_zeroAtInftyCompCLM_le_one e.symm
    calc ‖transportSemigroup T t‖
        ≤ ‖zeroAtInftyCompCLM e‖ * ‖(T t).comp (zeroAtInftyCompCLM e.symm)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖zeroAtInftyCompCLM e‖ * (‖T t‖ * ‖zeroAtInftyCompCLM e.symm‖) := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (1 * 1) := by
          have hTt : ‖T t‖ ≤ 1 := hT.norm_le_one t
          have h2 : ‖T t‖ * ‖zeroAtInftyCompCLM e.symm‖ ≤ 1 * 1 :=
            mul_le_mul hTt hes (norm_nonneg _) (by norm_num)
          exact mul_le_mul he h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
      _ = 1 := by norm_num
  · intro f x
    change Tendsto (fun t : ℝ≥0 => T t (zeroAtInftyCompCLM e.symm f) (e x)) (𝓝 0) (𝓝 (f x))
    have h := hT.tendsto_zero (zeroAtInftyCompCLM e.symm f) (e x)
    have hx : zeroAtInftyCompCLM e.symm f (e x) = f x := by
      rw [zeroAtInftyCompCLM_apply]
      simp
    rwa [hx] at h

private lemma transport_slope_eq {d : ℕ}
    {T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)} (r : ℝ≥0)
    (g : C₀(EuclideanSpace ℝ (Fin d), ℝ)) :
    let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
    (r : ℝ)⁻¹ • (transportSemigroup T r g - g) =
      zeroAtInftyCompCLM e ((r : ℝ)⁻¹ • (T r (zeroAtInftyCompCLM e.symm g) - zeroAtInftyCompCLM e.symm g)) := by
  intro e
  simp only [transportSemigroup, ContinuousLinearMap.comp_apply]
  rw [map_smul, map_sub, zeroAtInftyCompCLM_symm_comp]

private lemma tendsto_slope_transport_iff {d : ℕ}
    {T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)}
    (g h : C₀(EuclideanSpace ℝ (Fin d), ℝ)) :
    Tendsto (fun r : ℝ≥0 => (r : ℝ)⁻¹ • (transportSemigroup T r g - g)) (𝓝[>] 0) (𝓝 h) ↔
      Tendsto (fun r : ℝ≥0 => (r : ℝ)⁻¹ • (T r (zeroAtInftyCompCLM (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm g) -
        zeroAtInftyCompCLM (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm g)) (𝓝[>] 0)
        (𝓝 (zeroAtInftyCompCLM (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm h)) := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have hlin (r : ℝ≥0) :
      (r : ℝ)⁻¹ • (transportSemigroup T r g - g) =
        zeroAtInftyCompCLM e ((r : ℝ)⁻¹ • (T r (zeroAtInftyCompCLM e.symm g) - zeroAtInftyCompCLM e.symm g)) :=
    transport_slope_eq r g
  constructor
  · intro hS
    have hP := ((zeroAtInftyCompCLM e.symm).continuous.tendsto _).comp hS
    refine hP.congr' ?_
    filter_upwards with r
    simp only [Function.comp_apply]
    rw [hlin r, zeroAtInftyCompCLM_comp_symm]
  · intro hT
    have h0 := ((zeroAtInftyCompCLM e).continuous.tendsto _).comp hT
    change Tendsto (fun r : ℝ≥0 =>
        zeroAtInftyCompCLM e ((r : ℝ)⁻¹ • (T r (zeroAtInftyCompCLM e.symm g) - zeroAtInftyCompCLM e.symm g)))
        (𝓝[>] 0) (𝓝 (zeroAtInftyCompCLM e (zeroAtInftyCompCLM e.symm h))) at h0
    rw [zeroAtInftyCompCLM_symm_comp e h] at h0
    refine h0.congr' ?_
    filter_upwards with r
    exact (transport_slope_eq r g).symm

private lemma mem_domain_transportSemigroup_iff {d : ℕ}
    {T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)}
    (g : C₀(EuclideanSpace ℝ (Fin d), ℝ)) :
    g ∈ (semigroupGenerator (transportSemigroup T)).domain ↔
      zeroAtInftyCompCLM (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm g ∈
        (semigroupGenerator T).domain := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨zeroAtInftyCompCLM e.symm h, (tendsto_slope_transport_iff g h).1 hh⟩
  · rintro ⟨h, hh⟩
    refine ⟨zeroAtInftyCompCLM e h, ?_⟩
    have hh' : Tendsto (fun r : ℝ≥0 =>
        (r : ℝ)⁻¹ • (T r (zeroAtInftyCompCLM e.symm g) - zeroAtInftyCompCLM e.symm g))
        (𝓝[>] 0) (𝓝 (zeroAtInftyCompCLM e.symm (zeroAtInftyCompCLM e h))) := by
      rw [zeroAtInftyCompCLM_comp_symm e h]
      exact hh
    exact (tendsto_slope_transport_iff g (zeroAtInftyCompCLM e h)).2 hh'

private lemma semigroupGenerator_transport_val {d : ℕ}
    {T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)}
    (g : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hg : g ∈ (semigroupGenerator (transportSemigroup T)).domain) :
    let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
    semigroupGenerator (transportSemigroup T) ⟨g, hg⟩ =
      zeroAtInftyCompCLM e (semigroupGenerator T ⟨zeroAtInftyCompCLM e.symm g,
        (mem_domain_transportSemigroup_iff g).1 hg⟩) := by
  intro e
  have h1 : Tendsto (fun r : ℝ≥0 => (r : ℝ)⁻¹ • (transportSemigroup T r g - g)) (𝓝[>] 0)
      (𝓝 (semigroupGenerator (transportSemigroup T) ⟨g, hg⟩)) :=
    (⟨g, hg⟩ : (semigroupGenerator (transportSemigroup T)).domain).2.choose_spec
  let gT : (semigroupGenerator T).domain :=
    ⟨zeroAtInftyCompCLM e.symm g, (mem_domain_transportSemigroup_iff g).1 hg⟩
  have hT : Tendsto (fun r : ℝ≥0 => (r : ℝ)⁻¹ • (T r (zeroAtInftyCompCLM e.symm g) - zeroAtInftyCompCLM e.symm g))
      (𝓝[>] 0) (𝓝 (semigroupGenerator T gT)) := gT.2.choose_spec
  have h2 : Tendsto (fun r : ℝ≥0 => (r : ℝ)⁻¹ • (transportSemigroup T r g - g)) (𝓝[>] 0)
      (𝓝 (zeroAtInftyCompCLM e (semigroupGenerator T gT))) := by
    have h0 := ((zeroAtInftyCompCLM e).continuous.tendsto _).comp hT
    refine h0.congr' ?_
    filter_upwards with r
    simp only [Function.comp_apply]
    exact (transport_slope_eq r g).symm
  exact tendsto_nhds_unique h1 h2

private lemma comp_ofLp_mem_smoothCompactSupport {d : ℕ}
    {f : C₀(Fin d → ℝ, ℝ)} (hf : f ∈ smoothCompactSupport (Fin d → ℝ)) :
    zeroAtInftyCompCLM (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph f ∈
      smoothCompactSupport (EuclideanSpace ℝ (Fin d)) := by
  let eL : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let e := eL.toHomeomorph
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ ∞ (f ∘ e)
    exact hf.1.comp (ContinuousLinearEquiv.contDiff (n := ∞) eL)
  · change HasCompactSupport (f ∘ e)
    exact hf.2.comp_homeomorph e

private lemma comp_toLp_mem_smoothCompactSupport {d : ℕ}
    {g : C₀(EuclideanSpace ℝ (Fin d), ℝ)} (hg : g ∈ smoothCompactSupport (EuclideanSpace ℝ (Fin d))) :
    zeroAtInftyCompCLM (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.symm g ∈
      smoothCompactSupport (Fin d → ℝ) := by
  let eL : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let e := eL.toHomeomorph
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ ∞ (g ∘ e.symm)
    exact hg.1.comp (ContinuousLinearEquiv.contDiff (n := ∞) eL.symm)
  · change HasCompactSupport (g ∘ e.symm)
    exact hg.2.comp_homeomorph e.symm

private lemma smoothCompactSupport_le_transport_domain {d : ℕ}
    {T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)}
    (hD : smoothCompactSupport (Fin d → ℝ) ≤ (semigroupGenerator T).domain) :
    smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤
      (semigroupGenerator (transportSemigroup T)).domain := by
  intro g hg
  rw [mem_domain_transportSemigroup_iff]
  exact hD (comp_toLp_mem_smoothCompactSupport hg)

private lemma semigroupGenerator_transport_apply_smooth {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)}
    (hgen : (semigroupGenerator T).ExtendsSecondOrderOperator a b)
    (hD : smoothCompactSupport (Fin d → ℝ) ≤ (semigroupGenerator T).domain)
    (f : smoothCompactSupport (Fin d → ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
    semigroupGenerator (transportSemigroup T)
        ⟨zeroAtInftyCompCLM e f,
          smoothCompactSupport_le_transport_domain hD (comp_ofLp_mem_smoothCompactSupport f.2)⟩ x =
      secondOrderOperator (a (WithLp.ofLp x)) (b (WithLp.ofLp x)) f.1 (WithLp.ofLp x) := by
  intro e
  have hmem := smoothCompactSupport_le_transport_domain hD (comp_ofLp_mem_smoothCompactSupport f.2)
  let gT : (semigroupGenerator T).domain :=
    ⟨zeroAtInftyCompCLM e.symm (zeroAtInftyCompCLM e f), (mem_domain_transportSemigroup_iff (zeroAtInftyCompCLM e f)).1 hmem⟩
  have htrans := semigroupGenerator_transport_val (zeroAtInftyCompCLM e f) hmem
  change semigroupGenerator (transportSemigroup T) ⟨zeroAtInftyCompCLM e f, hmem⟩ =
    zeroAtInftyCompCLM e (semigroupGenerator T gT) at htrans
  rw [htrans, zeroAtInftyCompCLM_apply]
  have hdom : gT = ⟨f.1, hD f.2⟩ := by
    apply Subtype.ext
    exact zeroAtInftyCompCLM_comp_symm e f.1
  rw [hdom]
  exact hgen.2 f (WithLp.ofLp x)

/-! ### Cutoff functions and second-order estimates -/

private lemma partialDeriv_comp_smul {d : ℕ} (c : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (i : Fin d) (y : Fin d → ℝ) :
    partialDeriv i (fun z => f (c • z)) y = c * partialDeriv i f (c • y) := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := c • ContinuousLinearMap.id ℝ (Fin d → ℝ)
  have hcomp : fderiv ℝ (fun z => f (c • z)) y =
      (fderiv ℝ f (c • y)).comp L := by
    change fderiv ℝ (f ∘ L) y = _
    rw [fderiv_comp y (hf _) L.differentiableAt, ContinuousLinearMap.fderiv]
    simp [L]
  unfold partialDeriv
  rw [hcomp]
  simp [L]

private lemma partialDeriv_const_mul {d : ℕ} (c : ℝ) {g : (Fin d → ℝ) → ℝ}
    (hg : Differentiable ℝ g) (i : Fin d) (y : Fin d → ℝ) :
    partialDeriv i (fun z => c * g z) y = c * partialDeriv i g y := by
  unfold partialDeriv
  have h : fderiv ℝ (fun z => c * g z) y = c • fderiv ℝ g y := by
    have hg' : DifferentiableAt ℝ g y := hg y
    convert fderiv_const_smul hg' c using 1
  rw [h]
  simp [smul_eq_mul]

private lemma partialDeriv_comp_smul_two {d : ℕ} (c : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i j : Fin d) (y : Fin d → ℝ) :
    partialDeriv i (partialDeriv j (fun z => f (c • z))) y =
      c ^ 2 * partialDeriv i (partialDeriv j f) (c • y) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfun : partialDeriv j (fun z => f (c • z)) = fun z => c * partialDeriv j f (c • z) := by
    funext z; exact partialDeriv_comp_smul c hdiff j z
  rw [hfun]
  have hdj : Differentiable ℝ (partialDeriv j f) := by
    unfold partialDeriv
    have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
    have h2 : Differentiable ℝ (fderiv ℝ f) := h1.differentiable (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).differentiable.comp h2
  have hscaled : Differentiable ℝ (fun w : Fin d → ℝ => partialDeriv j f (c • w)) := by
    have hlin : Differentiable ℝ (fun z : Fin d → ℝ => c • z) := by fun_prop
    exact hdj.comp hlin
  have hrewrite : (fun z : Fin d → ℝ => c * partialDeriv j f (c • z)) =
      (fun z : Fin d → ℝ => c * (fun w => partialDeriv j f (c • w)) z) := rfl
  rw [hrewrite, partialDeriv_const_mul c hscaled]
  rw [partialDeriv_comp_smul c hdj i y]
  ring

private lemma exists_partialDeriv_bounds {d : ℕ} (φ : smoothCompactSupport (Fin d → ℝ)) :
    ∃ (B1 B2 : ℝ), 0 ≤ B1 ∧ 0 ≤ B2 ∧
      (∀ (i : Fin d) (y : Fin d → ℝ), |partialDeriv i φ.1 y| ≤ B1) ∧
      (∀ (i j : Fin d) (y : Fin d → ℝ), |partialDeriv i (partialDeriv j φ.1) y| ≤ B2) := by
  have hcs1 (i : Fin d) : HasCompactSupport (partialDeriv i φ.1) := φ.2.2.fderiv_apply ℝ _
  choose K1 hK1 using fun i => exists_enorm_le (contDiff_partialDeriv_one (contDiff_two_of_mem_smoothCompactSupport φ.2) i).continuous (hcs1 i)
  have hcs2 (i j : Fin d) : HasCompactSupport (partialDeriv i (partialDeriv j φ.1)) :=
    (hcs1 j).fderiv_apply ℝ _
  choose K2 hK2 using fun p : Fin d × Fin d =>
    exists_enorm_le (continuous_partialDeriv_two (contDiff_two_of_mem_smoothCompactSupport φ.2) p.1 p.2) (hcs2 p.1 p.2)
  let B1 : ℝ := ∑ i : Fin d, (K1 i : ℝ)
  let B2 : ℝ := ∑ i : Fin d, ∑ j : Fin d, (K2 (i, j) : ℝ)
  have hB1nonneg : 0 ≤ B1 := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg (K1 i)
  have hB2nonneg : 0 ≤ B2 := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => NNReal.coe_nonneg (K2 (i, j))
  refine ⟨B1, B2, hB1nonneg, hB2nonneg, ?_, ?_⟩
  · intro i y
    have hle := hK1 i y
    have hK : |partialDeriv i φ.1 y| ≤ (K1 i : ℝ) := by
      have h1 : ENNReal.ofReal |partialDeriv i φ.1 y| ≤ ENNReal.ofReal (K1 i : ℝ) := by
        simpa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_coe_nnreal] using hle
      exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg (K1 i))).1 h1
    refine hK.trans ?_
    exact Finset.single_le_sum (fun j _ => NNReal.coe_nonneg (K1 j)) (Finset.mem_univ i)
  · intro i j y
    have hle := hK2 (i, j) y
    have hK : |partialDeriv i (partialDeriv j φ.1) y| ≤ (K2 (i, j) : ℝ) := by
      have h1 : ENNReal.ofReal |partialDeriv i (partialDeriv j φ.1) y| ≤
          ENNReal.ofReal (K2 (i, j) : ℝ) := by
        simpa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_coe_nnreal] using hle
      exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg (K2 (i, j)))).1 h1
    refine hK.trans ?_
    have hinner : (K2 (i, j) : ℝ) ≤ ∑ j' : Fin d, (K2 (i, j') : ℝ) :=
      Finset.single_le_sum (fun j' _ => NNReal.coe_nonneg (K2 (i, j'))) (Finset.mem_univ j)
    exact hinner.trans (Finset.single_le_sum (fun i' _ =>
      Finset.sum_nonneg fun j' _ => NNReal.coe_nonneg (K2 (i', j'))) (Finset.mem_univ i))

private noncomputable def scaleCutoff {d : ℕ} (R : ℝ) (hR : R ≠ 0)
    (φ : smoothCompactSupport (Fin d → ℝ)) : smoothCompactSupport (Fin d → ℝ) :=
  Kallenberg.Internal.Feller.smoothCompactSupportOfContDiff (fun y => φ.1 (R⁻¹ • y))
    (φ.2.1.comp (ContinuousLinearMap.contDiff (R⁻¹ • ContinuousLinearMap.id ℝ (Fin d → ℝ)) (n := ∞)))
    (φ.2.2.comp_smul (c := R⁻¹) (inv_ne_zero hR))

private lemma abs_secondOrderOperator_le_of_partial_bounds {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {β : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ}
    {K B1 B2 c : ℝ} (hK : 0 ≤ K)
    (hA : ∀ i j, |A i j| ≤ K) (hβ : ∀ i, |β i| ≤ K)
    (h1 : ∀ i, |partialDeriv i f y| ≤ B1 * c)
    (h2 : ∀ i j, |partialDeriv i (partialDeriv j f) y| ≤ B2 * c) :
    |secondOrderOperator A β f y| ≤
      (1 / 2 * (d : ℝ) ^ 2 * K * B2 + (d : ℝ) * K * B1) * c := by
  unfold secondOrderOperator
  have h1sum : |∑ i : Fin d, ∑ j : Fin d, A i j * partialDeriv i (partialDeriv j f) y| ≤
      (d : ℝ) ^ 2 * K * (B2 * c) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin d, |∑ j : Fin d, A i j * partialDeriv i (partialDeriv j f) y|
        ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j * partialDeriv i (partialDeriv j f) y| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, K * (B2 * c) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hA i j) (h2 i j) (abs_nonneg _) hK
      _ = (d : ℝ) ^ 2 * K * (B2 * c) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h2sum : |∑ i : Fin d, β i * partialDeriv i f y| ≤ (d : ℝ) * K * (B1 * c) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin d, |β i * partialDeriv i f y|
        ≤ ∑ i : Fin d, K * (B1 * c) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hβ i) (h1 i) (abs_nonneg _) hK
      _ = (d : ℝ) * K * (B1 * c) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc |(1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, A i j * partialDeriv i (partialDeriv j f) y) +
        (∑ i : Fin d, β i * partialDeriv i f y)|
      ≤ |(1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, A i j * partialDeriv i (partialDeriv j f) y)| +
        |∑ i : Fin d, β i * partialDeriv i f y| := abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * K * (B2 * c)) + (d : ℝ) * K * (B1 * c) := by
        refine add_le_add ?_ h2sum
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left h1sum (by norm_num)
    _ = (1 / 2 * (d : ℝ) ^ 2 * K * B2 + (d : ℝ) * K * B1) * c := by ring

private lemma isLocalOnSmooth_transport_generator {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)}
    (hgen : (semigroupGenerator T).ExtendsSecondOrderOperator a b)
    (hD : smoothCompactSupport (Fin d → ℝ) ≤ (semigroupGenerator T).domain) :
    (semigroupGenerator (transportSemigroup T)).IsLocalOnSmooth := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have hDS := smoothCompactSupport_le_transport_domain hD
  have hap (f : smoothCompactSupport (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
      semigroupGenerator (transportSemigroup T) ⟨f.1, hDS f.2⟩ x =
        secondOrderOperator (a (e x)) (b (e x)) (fun y : Fin d → ℝ => f.1 (e.symm y)) (e x) := by
    let φ : smoothCompactSupport (Fin d → ℝ) :=
      ⟨zeroAtInftyCompCLM e.symm f.1, comp_toLp_mem_smoothCompactSupport f.2⟩
    have hmem : zeroAtInftyCompCLM e.symm f.1 ∈ (semigroupGenerator T).domain := hD φ.2
    let gT : (semigroupGenerator T).domain := ⟨zeroAtInftyCompCLM e.symm f.1, hmem⟩
    have htrans := semigroupGenerator_transport_val f.1 (hDS f.2)
    change semigroupGenerator (transportSemigroup T) ⟨f.1, hDS f.2⟩ =
      zeroAtInftyCompCLM e (semigroupGenerator T gT) at htrans
    rw [htrans, zeroAtInftyCompCLM_apply]
    have hdom : gT = ⟨φ.1, hD φ.2⟩ := by
      apply Subtype.ext
      rfl
    rw [hdom]
    exact hgen.2 φ (e x)
  rw [Kallenberg.Internal.Feller.isLocalOnSmooth_iff hDS]
  intro f g x hfg
  rw [hap f x, hap g x]
  refine secondOrderOperator_congr ?_ _ _
  have hcont : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have := e.symm.continuous.tendsto (e x)
    simpa using this
  filter_upwards [hcont.eventually hfg] with y hy
  exact hy

private lemma exists_bound_norm_transport_generator_scaleCutoff {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)}
    (hgen : (semigroupGenerator T).ExtendsSecondOrderOperator a b)
    (hD : smoothCompactSupport (Fin d → ℝ) ≤ (semigroupGenerator T).domain)
    (φ : smoothCompactSupport (Fin d → ℝ))
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K) :
    let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (hR : 1 ≤ R),
      let hRne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      ‖semigroupGenerator (transportSemigroup T)
        ⟨zeroAtInftyCompCLM e (scaleCutoff (R : ℝ) hRne φ),
          smoothCompactSupport_le_transport_domain hD
            (comp_ofLp_mem_smoothCompactSupport (scaleCutoff (R : ℝ) hRne φ).2)⟩‖ ≤ C / (R : ℝ) := by
  intro e
  obtain ⟨B1, B2, hB10, hB20, hB1, hB2⟩ := exists_partialDeriv_bounds φ
  let C : ℝ := 1 / 2 * (d : ℝ) ^ 2 * K * B2 + (d : ℝ) * K * B1
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC0, fun R hR => ?_⟩
  intro hRne
  let c : ℝ := (R : ℝ)⁻¹
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hR)
  have hc2 : c ^ 2 ≤ c := by nlinarith [hc0, hc1]
  let φR := scaleCutoff (R : ℝ) hRne φ
  let χR : C₀(EuclideanSpace ℝ (Fin d), ℝ) := zeroAtInftyCompCLM e φR
  have hmem : χR ∈ smoothCompactSupport (EuclideanSpace ℝ (Fin d)) :=
    comp_ofLp_mem_smoothCompactSupport φR.2
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (div_nonneg hC0 (Nat.cast_nonneg R))]
  intro x
  have hval := semigroupGenerator_transport_apply_smooth hgen hD φR x
  change |semigroupGenerator (transportSemigroup T)
      ⟨χR, smoothCompactSupport_le_transport_domain hD hmem⟩ x| ≤ C / (R : ℝ)
  rw [hval]
  let y : Fin d → ℝ := WithLp.ofLp x
  have hdiff : Differentiable ℝ φ.1 := φ.2.1.differentiable (by norm_num)
  have h1 : ∀ i : Fin d, |partialDeriv i φR.1 y| ≤ B1 * c := by
    intro i
    have hφR : φR.1 = fun z : Fin d → ℝ => φ.1 (c • z) := rfl
    rw [hφR, partialDeriv_comp_smul c hdiff i y, abs_mul, abs_of_nonneg hc0]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hB1 i (c • y)) hc0
  have h2 : ∀ i j : Fin d, |partialDeriv i (partialDeriv j φR.1) y| ≤ B2 * c := by
    intro i j
    have hφR : φR.1 = fun z : Fin d → ℝ => φ.1 (c • z) := rfl
    rw [hφR, partialDeriv_comp_smul_two c φ.2.1 i j y, abs_mul, abs_of_nonneg (sq_nonneg c)]
    calc c ^ 2 * |partialDeriv i (partialDeriv j φ.1) (c • y)|
        ≤ c ^ 2 * B2 := mul_le_mul_of_nonneg_left (hB2 i j (c • y)) (sq_nonneg c)
      _ ≤ c * B2 := mul_le_mul_of_nonneg_right hc2 hB20
      _ = B2 * c := mul_comm _ _
  have hKx := hK y
  have hmain := abs_secondOrderOperator_le_of_partial_bounds (A := a y) (β := b y) (f := φR.1) (y := y)
    hK0 hKx.1 hKx.2 h1 h2
  calc |secondOrderOperator (a y) (b y) φR.1 y| ≤ C * c := hmain
    _ = C / (R : ℝ) := by simp [c, div_eq_mul_inv]

/-! ### Conservativeness of the transported semigroup -/

private noncomputable def scaledCutoffC0 {d : ℕ} (n : ℕ) (φ : smoothCompactSupport (Fin d → ℝ)) :
    C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
  let R : ℕ := n + 1
  let hRne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  zeroAtInftyCompCLM (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph (scaleCutoff (R : ℝ) hRne φ)

private lemma scaledCutoffC0_apply {d : ℕ} (n : ℕ) (φ : smoothCompactSupport (Fin d → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    scaledCutoffC0 n φ x = φ.1 ((((n + 1 : ℕ) : ℝ))⁻¹ • (WithLp.ofLp x)) := rfl

private lemma mem_scaledCutoffC0 {d : ℕ} (n : ℕ) (φ : smoothCompactSupport (Fin d → ℝ)) :
    scaledCutoffC0 n φ ∈ smoothCompactSupport (EuclideanSpace ℝ (Fin d)) := by
  change zeroAtInftyCompCLM (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
    (scaleCutoff (((n + 1 : ℕ) : ℝ)) (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)) φ) ∈
      smoothCompactSupport (EuclideanSpace ℝ (Fin d))
  exact comp_ofLp_mem_smoothCompactSupport (scaleCutoff (((n + 1 : ℕ) : ℝ))
    (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)) φ).2

private lemma scaledCutoffC0_toOnePoint_le_one {d : ℕ} (n : ℕ) (φ : smoothCompactSupport (Fin d → ℝ))
    (hφ : ∀ y, φ.1 y ≤ 1) (y : OnePoint (EuclideanSpace ℝ (Fin d))) :
    (scaledCutoffC0 n φ).toOnePoint y ≤ 1 := by
  induction y using OnePoint.rec with
  | infty => simp
  | coe x =>
      rw [ZeroAtInftyContinuousMap.toOnePoint_coe, scaledCutoffC0_apply]
      exact hφ _

private lemma measure_singleton_infty_le_of_hasFellerKernels {d : ℕ}
    {S : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    {μ : ℝ≥0 → Kernel (OnePoint (EuclideanSpace ℝ (Fin d))) (OnePoint (EuclideanSpace ℝ (Fin d)))}
    (hμ : HasFellerKernels S μ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d))
    (f : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hf1 : ∀ y : OnePoint (EuclideanSpace ℝ (Fin d)), f.toOnePoint y ≤ 1) :
    μ t (x : OnePoint _) {OnePoint.infty} ≤ ENNReal.ofReal (1 - S t f x) := by
  let ν : Measure (OnePoint (EuclideanSpace ℝ (Fin d))) := μ t (x : OnePoint _)
  have hmark : IsMarkovKernel (μ t) := hμ.isTransitionSemigroup.isMarkovKernel t
  have hν : IsProbabilityMeasure ν := hmark.isProbabilityMeasure (x : OnePoint _)
  have happly : S t f x = ∫ y, f.toOnePoint y ∂ν := hμ.apply_eq t f x
  have hmeas_infty : MeasurableSet ({OnePoint.infty} : Set (OnePoint (EuclideanSpace ℝ (Fin d)))) :=
    measurableSet_singleton _
  have hint_ind : Integrable (({OnePoint.infty} : Set (OnePoint _)).indicator
      (fun _ : OnePoint _ => (1 : ℝ))) ν :=
    (integrable_const (1 : ℝ)).indicator hmeas_infty
  have hint_f : Integrable f.toOnePoint ν :=
    Integrable.of_bound f.toOnePoint.continuous.measurable.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun y => Kallenberg.Internal.Feller.abs_toOnePoint_le f y)
  have hint_sub : Integrable (fun y => 1 - f.toOnePoint y) ν :=
    (integrable_const (1 : ℝ)).sub hint_f
  have hineq : (fun y => ({OnePoint.infty} : Set (OnePoint _)).indicator
      (fun _ => (1 : ℝ)) y) ≤ᵐ[ν] fun y => 1 - f.toOnePoint y := by
    refine ae_of_all _ fun y => ?_
    by_cases hy : y = OnePoint.infty
    · subst hy
      simp
    · simp [hy]
      exact hf1 y
  have hint_le := integral_mono_ae hint_ind hint_sub hineq
  have hreal_ind : ∫ y, ({OnePoint.infty} : Set (OnePoint _)).indicator
      (fun _ : OnePoint _ => (1 : ℝ)) y ∂ν = ν.real {OnePoint.infty} :=
    integral_indicator_one hmeas_infty
  have hreal_sub : ∫ y, (1 - f.toOnePoint y) ∂ν = 1 - S t f x := by
    rw [integral_sub (integrable_const 1) hint_f, happly]
    have hone : ∫ y, (1 : ℝ) ∂ν = 1 := by simp [integral_const]
    rw [hone]
  rw [hreal_ind, hreal_sub] at hint_le
  have hnonneg : 0 ≤ 1 - S t f x := by
    have hνreal_nonneg : 0 ≤ ν.real {OnePoint.infty} := measureReal_nonneg
    linarith
  calc ν {OnePoint.infty} = ENNReal.ofReal (ν.real {OnePoint.infty}) :=
        (MeasureTheory.ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (1 - S t f x) := ENNReal.ofReal_le_ofReal hint_le

private lemma integral_eval_Iic {d : ℕ} (g : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hg : Continuous g) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ s in Set.Iic t, g s ∂lebesgueNNReal) x =
      ∫ s in Set.Iic t, g s x ∂lebesgueNNReal := by
  have hIic : IsCompact (Set.Iic t) := by
    rw [show Set.Iic t = Set.Icc (0 : ℝ≥0) t by ext s; simp]
    exact isCompact_Icc
  have hs : lebesgueNNReal (Set.Iic t) < (⊤ : ℝ≥0∞) := by
    rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
    exact ENNReal.coe_lt_top
  obtain ⟨M, hM⟩ := hIic.exists_bound_of_continuousOn hg.continuousOn
  have hint : IntegrableOn g (Set.Iic t) lebesgueNNReal :=
    IntegrableOn.of_bound hs hg.aestronglyMeasurable.restrict M
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs' => hM s hs')
  have h := (Kallenberg.Internal.Feller.evalOnePointCLM (x : OnePoint (EuclideanSpace ℝ (Fin d)))).integral_comp_comm
    (μ := lebesgueNNReal.restrict (Set.Iic t)) hint
  simpa [Kallenberg.Internal.Feller.evalOnePointCLM] using h.symm

private lemma measure_singleton_infty_eq_zero_of_transport {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)}
    (hT : IsFellerSemigroup T)
    (hgen : (semigroupGenerator T).ExtendsSecondOrderOperator a b)
    (hD : smoothCompactSupport (Fin d → ℝ) ≤ (semigroupGenerator T).domain)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    {μ : ℝ≥0 → Kernel (OnePoint (EuclideanSpace ℝ (Fin d))) (OnePoint (EuclideanSpace ℝ (Fin d)))}
    (hμ : HasFellerKernels (transportSemigroup T) μ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    μ t (x : OnePoint _) {OnePoint.infty} = 0 := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let S := transportSemigroup T
  have hS : IsFellerSemigroup S := transportSemigroup_isFellerSemigroup hT
  obtain ⟨K, hK⟩ := hbdd
  let K' : ℝ := max K 0
  have hK0 : 0 ≤ K' := le_max_right _ _
  have hK' : ∀ y, (∀ i j, |a y i j| ≤ K') ∧ ∀ i, |b y i| ≤ K' := fun y =>
    ⟨fun i j => ((hK y).1 i j).trans (le_max_left _ _),
      fun i => ((hK y).2 i).trans (le_max_left _ _)⟩
  obtain ⟨φ0, hφ0_nonneg, hφ0_le_one, hφ0_one⟩ :=
    Kallenberg.Internal.Feller.exists_smoothCompactSupport_bump (0 : Fin d → ℝ)
  obtain ⟨C, hC0, hbound⟩ :=
    exists_bound_norm_transport_generator_scaleCutoff hgen hD φ0 K' hK0 hK'
  have hstep_bound (n : ℕ) :
      let χn : C₀(EuclideanSpace ℝ (Fin d), ℝ) := scaledCutoffC0 n φ0
      |S t χn x - χn x| ≤ (C / (((n + 1 : ℕ) : ℝ))) * (t : ℝ) := by
    intro χn
    have hmem : χn ∈ smoothCompactSupport (EuclideanSpace ℝ (Fin d)) := mem_scaledCutoffC0 n φ0
    have hnorm : ‖semigroupGenerator S
        ⟨χn, smoothCompactSupport_le_transport_domain hD hmem⟩‖ ≤
        C / (((n + 1 : ℕ) : ℝ)) := by
      have h := hbound (n + 1) (show 1 ≤ n + 1 by omega)
      simpa [S, χn, scaledCutoffC0, Nat.cast_add, Nat.cast_one] using h
    have hcont : Continuous fun s : ℝ≥0 =>
        S s (semigroupGenerator S ⟨χn, smoothCompactSupport_le_transport_domain hD hmem⟩) :=
      (Kallenberg.Internal.Feller.continuous_and_sub_eq_integral hS).1 _
    have hstep_eq : S t χn x - χn x =
        ∫ s in Set.Iic t, S s (semigroupGenerator S ⟨χn,
          smoothCompactSupport_le_transport_domain hD hmem⟩) x ∂lebesgueNNReal := by
      have h := (Kallenberg.Internal.Feller.continuous_and_sub_eq_integral hS).2
        ⟨χn, smoothCompactSupport_le_transport_domain hD hmem⟩ t
      have hx := congrArg (fun f : C₀(EuclideanSpace ℝ (Fin d), ℝ) => f x) h
      have hintEval := integral_eval_Iic
        (fun s => S s (semigroupGenerator S ⟨χn, smoothCompactSupport_le_transport_domain hD hmem⟩))
        hcont t x
      rw [hintEval] at hx
      simpa using hx
    rw [hstep_eq]
    have hs : lebesgueNNReal (Set.Iic t) < (⊤ : ℝ≥0∞) := by
      rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
      exact ENNReal.coe_lt_top
    have hμreal : lebesgueNNReal.real (Set.Iic t) = (t : ℝ) := by
      simp [Measure.real, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
    have hbdd_int := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal) (s := Set.Iic t)
      (f := fun s : ℝ≥0 => S s (semigroupGenerator S ⟨χn,
        smoothCompactSupport_le_transport_domain hD hmem⟩) x)
      hs (fun s _ => (Kallenberg.Internal.Feller.abs_semigroup_apply_le hS _ s x).trans hnorm)
    rw [hμreal] at hbdd_int
    simpa [Real.norm_eq_abs] using hbdd_int
  have hχlim : Tendsto (fun n : ℕ => scaledCutoffC0 n φ0 x) atTop (𝓝 1) := by
    have hnat : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hinv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnat
    have hscale : Tendsto (fun n : ℕ => ((((n + 1 : ℕ) : ℝ))⁻¹) • (e x)) atTop (𝓝 0) := by
      simpa using hinv.smul_const (e x)
    have hev : ∀ᶠ n : ℕ in atTop, scaledCutoffC0 n φ0 x = 1 := by
      filter_upwards [hscale.eventually hφ0_one] with n hn
      rw [scaledCutoffC0_apply]
      exact hn
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  have hlim_inv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact tendsto_inv_atTop_zero.comp hnat
  have hlim_bound : Tendsto (fun n : ℕ => (C / (((n + 1 : ℕ) : ℝ))) * (t : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => C / (((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have hmul := hlim_inv.const_mul C
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
    simpa using h1.mul_const (t : ℝ)
  have hdiff : Tendsto (fun n : ℕ => S t (scaledCutoffC0 n φ0) x - scaledCutoffC0 n φ0 x)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hlim_bound
    simpa [Real.norm_eq_abs] using hstep_bound n
  have hSlim : Tendsto (fun n : ℕ => S t (scaledCutoffC0 n φ0) x) atTop (𝓝 1) := by
    have h := hχlim.add hdiff
    have heq : (fun n : ℕ => scaledCutoffC0 n φ0 x + (S t (scaledCutoffC0 n φ0) x - scaledCutoffC0 n φ0 x)) =
        fun n : ℕ => S t (scaledCutoffC0 n φ0) x := by
      funext n; ring
    rw [heq] at h
    simpa using h
  have hlimE : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - S t (scaledCutoffC0 n φ0) x))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 - S t (scaledCutoffC0 n φ0) x) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hSlim
    simpa using ENNReal.tendsto_ofReal h1
  have hle : ∀ n : ℕ, μ t (x : OnePoint _) {OnePoint.infty} ≤
      ENNReal.ofReal (1 - S t (scaledCutoffC0 n φ0) x) := fun n =>
    measure_singleton_infty_le_of_hasFellerKernels hμ t x (scaledCutoffC0 n φ0)
      (scaledCutoffC0_toOnePoint_le_one n φ0 hφ0_le_one)
  have hle0 : μ t (x : OnePoint _) {OnePoint.infty} ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlimE (Filter.Eventually.of_forall hle)
  exact le_antisymm hle0 (by exact zero_le)

private lemma exists_rat_ge_nnreal (r : ℝ≥0) : ∃ q : ℚ≥0, r ≤ (q : ℝ≥0) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (r : ℝ)
  refine ⟨(n : ℕ), ?_⟩
  exact_mod_cast hn

private lemma ae_terminalTime_eq_top {d : ℕ}
    {T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    {Q : Kernel (OnePoint (EuclideanSpace ℝ (Fin d))) (FellerPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsFellerFamily T Q)
    {μ : ℝ≥0 → Kernel (OnePoint (EuclideanSpace ℝ (Fin d))) (OnePoint (EuclideanSpace ℝ (Fin d)))}
    (hμ : HasFellerKernels T μ)
    (hμinf : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      μ t (x : OnePoint _) {OnePoint.infty} = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ y ∂Q (x : OnePoint _), terminalTime y.1 = ⊤ := by
  have hq (q : ℚ≥0) : ∀ᵐ y ∂Q (x : OnePoint _), y.1 ((q : ℚ≥0) : ℝ≥0) ≠ OnePoint.infty := by
    have hzero : Q (x : OnePoint _) {y : FellerPath (EuclideanSpace ℝ (Fin d)) |
        y.1 ((q : ℚ≥0) : ℝ≥0) = OnePoint.infty} = 0 := by
      have hset : {y : FellerPath (EuclideanSpace ℝ (Fin d)) |
          y.1 ((q : ℚ≥0) : ℝ≥0) = OnePoint.infty} =
          (fun y : FellerPath (EuclideanSpace ℝ (Fin d)) => y.1 ((q : ℚ≥0) : ℝ≥0)) ⁻¹'
            {OnePoint.infty} := by
        ext y; simp
      rw [hset, ← Measure.map_apply (Kallenberg.Internal.Feller.measurable_fellerPath_eval _)
        (measurableSet_singleton OnePoint.infty),
        Kallenberg.Internal.Feller.map_eval_eq_kernel hQ hμ (x : OnePoint _) ((q : ℚ≥0) : ℝ≥0)]
      exact hμinf _ _
    exact (measure_eq_zero_iff_ae_notMem).1 hzero
  refine (ae_all_iff.2 hq).mono fun y hy => ?_
  by_contra hne
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
  obtain ⟨q, hq⟩ := exists_rat_ge_nnreal r
  have hterm_le : terminalTime y.1 ≤ ((q : ℚ≥0) : ℝ≥0) := by
    rw [← hr]
    exact WithTop.coe_le_coe.2 hq
  have hinf : y.1 ((q : ℚ≥0) : ℝ≥0) = OnePoint.infty :=
    ((Kallenberg.Internal.Feller.eq_infty_iff_terminalTime_le y ((q : ℚ≥0) : ℝ≥0)).1).2 hterm_le
  exact hy q hinf

/-! ### The map from Feller paths to continuous paths -/

private noncomputable def pointToF {d : ℕ} :
    OnePoint (EuclideanSpace ℝ (Fin d)) → (Fin d → ℝ) :=
  fun z => OnePoint.rec 0 (fun y => WithLp.ofLp y) z

private lemma pointToF_coe {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    pointToF (d := d) (OnePoint.some y) = WithLp.ofLp y := rfl

private lemma pointToF_continuousOn_compl {d : ℕ} :
    ContinuousOn (pointToF (d := d)) ({OnePoint.infty}ᶜ) := by
  intro z hz
  have hz_ne : z ≠ OnePoint.infty := by simpa using hz
  obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hz_ne
  rw [← hy]
  have hcoe : Topology.IsOpenEmbedding
      ((↑) : EuclideanSpace ℝ (Fin d) → OnePoint (EuclideanSpace ℝ (Fin d))) :=
    OnePoint.isOpenEmbedding_coe
  have hca : ContinuousAt (pointToF (d := d)) (OnePoint.some y) := by
    rw [← hcoe.continuousAt_iff]
    have hcomp : (pointToF (d := d) ∘
        ((↑) : EuclideanSpace ℝ (Fin d) → OnePoint (EuclideanSpace ℝ (Fin d)))) =
        fun w => WithLp.ofLp w := by
      funext w; rfl
    rw [hcomp]
    exact (EuclideanSpace.equiv (Fin d) ℝ).continuous.continuousAt
  exact hca.continuousWithinAt

private lemma pointToF_measurable {d : ℕ} : Measurable (pointToF (d := d)) :=
  measurable_of_continuousOn_compl_singleton OnePoint.infty pointToF_continuousOn_compl

private lemma continuous_pointToF_comp {d : ℕ}
    {x : ℝ≥0 → OnePoint (EuclideanSpace ℝ (Fin d))}
    (hx : Continuous x) (hfin : ∀ t, x t ≠ OnePoint.infty) :
    Continuous fun t => pointToF (d := d) (x t) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 (hfin t)
  have hcoe : Topology.IsOpenEmbedding
      ((↑) : EuclideanSpace ℝ (Fin d) → OnePoint (EuclideanSpace ℝ (Fin d))) :=
    OnePoint.isOpenEmbedding_coe
  have hca : ContinuousAt (pointToF (d := d)) (OnePoint.some y) := by
    rw [← hcoe.continuousAt_iff]
    have hcomp : (pointToF (d := d) ∘
        ((↑) : EuclideanSpace ℝ (Fin d) → OnePoint (EuclideanSpace ℝ (Fin d)))) =
        fun w => WithLp.ofLp w := by
      funext w; rfl
    rw [hcomp]
    exact (EuclideanSpace.equiv (Fin d) ℝ).continuous.continuousAt
  exact (hy ▸ hca).comp hx.continuousAt

private noncomputable def pathToContinuousMap {d : ℕ}
    (A : Set (FellerPath (EuclideanSpace ℝ (Fin d))))
    (hAcont : ∀ y ∈ A, Continuous (fun t => pointToF (d := d) (y.1 t))) :
    FellerPath (EuclideanSpace ℝ (Fin d)) → C(ℝ≥0, Fin d → ℝ) :=
  fun y => if hy : y ∈ A then ⟨fun t => pointToF (d := d) (y.1 t), hAcont y hy⟩ else 0

private lemma pathToContinuousMap_apply_of_mem {d : ℕ}
    {A : Set (FellerPath (EuclideanSpace ℝ (Fin d)))}
    (hAcont : ∀ y ∈ A, Continuous (fun t => pointToF (d := d) (y.1 t)))
    {y : FellerPath (EuclideanSpace ℝ (Fin d))} (hy : y ∈ A) (t : ℝ≥0) :
    (pathToContinuousMap A hAcont y) t = pointToF (d := d) (y.1 t) := by
  simp [pathToContinuousMap, hy]

private lemma pathToContinuousMap_measurable {d : ℕ}
    {A : Set (FellerPath (EuclideanSpace ℝ (Fin d)))} (hAmeas : MeasurableSet A)
    (hAcont : ∀ y ∈ A, Continuous (fun t => pointToF (d := d) (y.1 t))) :
    Measurable (pathToContinuousMap A hAcont) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have hite : Measurable (fun y : FellerPath (EuclideanSpace ℝ (Fin d)) =>
      if y ∈ A then pointToF (d := d) (y.1 t) else 0) := by
    refine Measurable.ite hAmeas ?_ measurable_const
    exact pointToF_measurable.comp ((measurable_pi_apply t).comp measurable_subtype_coe)
  convert hite using 1
  funext y
  by_cases hy : y ∈ A <;> simp [pathToContinuousMap, hy]

private lemma measurable_completed_eval {d : ℕ} {P : Measure (FellerPath (EuclideanSpace ℝ (Fin d)))}
    {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[((fellerFiltration (EuclideanSpace ℝ (Fin d))).completed P) t]
      fun y : FellerPath (EuclideanSpace ℝ (Fin d)) => y.1 s := by
  have h1 : Measurable[(fellerFiltration (EuclideanSpace ℝ (Fin d))) s]
      fun y : FellerPath (EuclideanSpace ℝ (Fin d)) => y.1 s :=
    Kallenberg.Internal.Feller.adapted_eval s
  have hle : (fellerFiltration (EuclideanSpace ℝ (Fin d))) s ≤
      ((fellerFiltration (EuclideanSpace ℝ (Fin d))).completed P) t := by
    exact le_trans ((fellerFiltration (EuclideanSpace ℝ (Fin d))).mono hst)
      (P.le_completionWithin ((fellerFiltration (EuclideanSpace ℝ (Fin d))) t)
        ((fellerFiltration (EuclideanSpace ℝ (Fin d))).le t))
  exact h1.mono hle le_rfl

private lemma pathToContinuousMap_adapted_completed {d : ℕ}
    {A : Set (FellerPath (EuclideanSpace ℝ (Fin d)))}
    (hAcont : ∀ y ∈ A, Continuous (fun t => pointToF (d := d) (y.1 t)))
    {P : Measure (FellerPath (EuclideanSpace ℝ (Fin d)))} (hAae : A ∈ ae P) (t : ℝ≥0) :
    Measurable[((fellerFiltration (EuclideanSpace ℝ (Fin d))).completed P) t,
      evalFiltration (Fin d → ℝ) t]
      (fun y : NullMeasurableSpace (FellerPath (EuclideanSpace ℝ (Fin d))) P =>
        pathToContinuousMap A hAcont y) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap
      (fun y : NullMeasurableSpace (FellerPath (EuclideanSpace ℝ (Fin d))) P =>
        pathToContinuousMap A hAcont y)
      (⨆ s : ℝ≥0, ⨆ (_ : s ≤ t),
        MeasurableSpace.comap (fun w : C(ℝ≥0, Fin d → ℝ) => w s) inferInstance) ≤
    ((fellerFiltration (EuclideanSpace ℝ (Fin d))).completed P) t
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun s => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hst => ?_
  rw [MeasurableSpace.comap_comp]
  change MeasurableSpace.comap
      (fun y : NullMeasurableSpace (FellerPath (EuclideanSpace ℝ (Fin d))) P =>
        (pathToContinuousMap A hAcont y) s) inferInstance ≤
    ((fellerFiltration (EuclideanSpace ℝ (Fin d))).completed P) t
  rw [← measurable_iff_comap_le]
  have hA_t : MeasurableSet[((fellerFiltration (EuclideanSpace ℝ (Fin d))).completed P) t] A :=
    eventuallyMeasurableSet_of_mem_filter (m := (fellerFiltration (EuclideanSpace ℝ (Fin d))) t)
      (l := ae P) hAae
  have heval : Measurable[((fellerFiltration (EuclideanSpace ℝ (Fin d))).completed P) t]
      fun y : FellerPath (EuclideanSpace ℝ (Fin d)) => pointToF (d := d) (y.1 s) :=
    pointToF_measurable.comp (measurable_completed_eval hst)
  have hite : Measurable[((fellerFiltration (EuclideanSpace ℝ (Fin d))).completed P) t]
      fun y : FellerPath (EuclideanSpace ℝ (Fin d)) =>
        if y ∈ A then pointToF (d := d) (y.1 s) else 0 :=
    Measurable.ite hA_t heval measurable_const
  change Measurable[((fellerFiltration (EuclideanSpace ℝ (Fin d))).completed P) t]
    (fun y : FellerPath (EuclideanSpace ℝ (Fin d)) =>
      (pathToContinuousMap A hAcont y) s)
  have h_eq : (fun y : FellerPath (EuclideanSpace ℝ (Fin d)) =>
      (pathToContinuousMap A hAcont y) s) =
      fun y : FellerPath (EuclideanSpace ℝ (Fin d)) =>
        if y ∈ A then pointToF (d := d) (y.1 s) else 0 := by
    funext y
    by_cases hy : y ∈ A
    · simp only [pathToContinuousMap]
      rw [dite_eq_left hy, ite_eq_left hy]
      rfl
    · simp only [pathToContinuousMap]
      rw [dite_eq_right hy, ite_eq_right hy]
      rfl
  rw [h_eq]
  exact hite

/-! ### Comparing the Dynkin process of the Feller family with the martingale problem -/

private lemma coe_toOnePoint_transport_eq {d : ℕ}
    (f : C₀(Fin d → ℝ, ℝ)) {y : OnePoint (EuclideanSpace ℝ (Fin d))} (hy : y ≠ OnePoint.infty) :
    (zeroAtInftyCompCLM (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph f).toOnePoint y = f (pointToF y) := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hy
  rw [ZeroAtInftyContinuousMap.toOnePoint_coe]
  rfl

private lemma transport_generator_toOnePoint_eq {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)}
    (hgen : (semigroupGenerator T).ExtendsSecondOrderOperator a b)
    (hD : smoothCompactSupport (Fin d → ℝ) ≤ (semigroupGenerator T).domain)
    (f : smoothCompactSupport (Fin d → ℝ))
    {y : OnePoint (EuclideanSpace ℝ (Fin d))} (hy : y ≠ OnePoint.infty) :
    (semigroupGenerator (transportSemigroup T)
      ⟨zeroAtInftyCompCLM (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph f.1,
       smoothCompactSupport_le_transport_domain hD (comp_ofLp_mem_smoothCompactSupport f.2)⟩).toOnePoint y =
      secondOrderOperator (a (pointToF y)) (b (pointToF y)) f.1 (pointToF y) := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hy
  rw [ZeroAtInftyContinuousMap.toOnePoint_coe]
  rw [semigroupGenerator_transport_apply_smooth hgen hD f z]
  rfl

private lemma Iic_ae_eq_Ioc (t : ℝ≥0) : Set.Iic t =ᵐ[lebesgueNNReal] Set.Ioc 0 t := by
  have hnull : lebesgueNNReal (Set.Iic t \ Set.Ioc 0 t) = 0 := by
    refine measure_mono_null (fun s hs => ?_) (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
    have hs1 : s ≤ t := hs.1
    have hs2 : ¬ (0 < s ∧ s ≤ t) := hs.2
    have hs0 : s ≤ 0 := le_of_not_gt fun h0 => hs2 ⟨h0, hs1⟩
    exact le_antisymm hs0 zero_le
  refine ae_eq_set.2 ⟨hnull, ?_⟩
  simp

private lemma dynkinProcess_eq_martingaleProblemProcess {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)}
    (hgen : (semigroupGenerator T).ExtendsSecondOrderOperator a b)
    (hD : smoothCompactSupport (Fin d → ℝ) ≤ (semigroupGenerator T).domain)
    (f : smoothCompactSupport (Fin d → ℝ))
    (y : ℝ≥0 → OnePoint (EuclideanSpace ℝ (Fin d)))
    (w : C(ℝ≥0, Fin d → ℝ)) (hw : ∀ s, w s = pointToF (d := d) (y s))
    (hfiny : ∀ s, y s ≠ OnePoint.infty) (t : ℝ≥0) :
    dynkinProcess (transportSemigroup T)
      ⟨zeroAtInftyCompCLM (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph f.1,
       smoothCompactSupport_le_transport_domain hD (comp_ofLp_mem_smoothCompactSupport f.2)⟩ y t =
      martingaleProblemProcess (stateFunctional a) (stateFunctional b) f.1 t w := by
  unfold dynkinProcess martingaleProblemProcess
  have hval : ∀ s : ℝ≥0,
      (zeroAtInftyCompCLM (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph f.1).toOnePoint (y s) = f.1 (w s) := by
    intro s
    rw [hw s]
    exact coe_toOnePoint_transport_eq f.1 (hfiny s)
  have hgenval : ∀ s : ℝ≥0,
      (semigroupGenerator (transportSemigroup T)
        ⟨zeroAtInftyCompCLM (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph f.1,
         smoothCompactSupport_le_transport_domain hD (comp_ofLp_mem_smoothCompactSupport f.2)⟩).toOnePoint (y s) =
        secondOrderOperator (stateFunctional a s w) (stateFunctional b s w) f.1 (w s) := by
    intro s
    simpa [stateFunctional, hw s] using transport_generator_toOnePoint_eq hgen hD f (hfiny s)
  rw [hval t, hval 0]
  congr 1
  rw [setIntegral_congr_set (Iic_ae_eq_Ioc t)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  exact hgenval s

/-! ### Uniqueness of the Feller semigroup -/

/-- Step for [kallenberg2021], Theorem 32.11 (ii): if the local martingale problem for the bounded
continuous coefficients `(a, b)` is well posed and `T` is a Feller semigroup whose generator extends
the operator `A` on infinitely differentiable functions with compact support, then
`T_t f(x) = ∫ f(w_t) ∂κ(x, dw)`. -/
theorem apply_eq_integral_of_extendsSecondOrderOperator {d : ℕ} {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ}
    {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)} (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ x, (∀ i j, |a x i j| ≤ K) ∧ ∀ i, |b x i| ≤ K)
    (hκ : ∀ x, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b) (Measure.dirac x) (κ x))
    {T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ)} (hT : IsFellerSemigroup T)
    (hgen : (semigroupGenerator T).ExtendsSecondOrderOperator a b) (t : ℝ≥0) (f : C₀(Fin d → ℝ, ℝ)) (x : Fin d → ℝ) :
    T t f x = ∫ w, f (w t) ∂κ x := by
  obtain ⟨hD, hgen_val⟩ := hgen
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let xE : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm x
  have hxE : e xE = x := by
    change (EuclideanSpace.equiv (Fin d) ℝ) ((EuclideanSpace.equiv (Fin d) ℝ).symm x) = x
    exact (EuclideanSpace.equiv (Fin d) ℝ).apply_symm_apply x
  let S := transportSemigroup T
  have hS : IsFellerSemigroup S := transportSemigroup_isFellerSemigroup hT
  have hDS_E : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator S).domain :=
    smoothCompactSupport_le_transport_domain hD
  have hlocS : (semigroupGenerator S).IsLocalOnSmooth :=
    isLocalOnSmooth_transport_generator ⟨hD, hgen_val⟩ hD
  obtain ⟨Q, hQ, -⟩ := Kallenberg.Internal.Feller.existsUnique_isFellerFamily
    (S := EuclideanSpace ℝ (Fin d)) hS
  obtain ⟨μ, hμ, -⟩ := hQ.exists_kernels
  have hμinf : ∀ (s : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)),
      μ s (z : OnePoint (EuclideanSpace ℝ (Fin d))) {OnePoint.infty} = 0 :=
    fun s z => measure_singleton_infty_eq_zero_of_transport hT ⟨hD, hgen_val⟩ hD hbdd hμ s z
  have hterm : ∀ᵐ y ∂Q (xE : OnePoint (EuclideanSpace ℝ (Fin d))), terminalTime y.1 = ⊤ :=
    ae_terminalTime_eq_top hQ hμ hμinf xE
  have hcontOn : ∀ᵐ y ∂Q (xE : OnePoint (EuclideanSpace ℝ (Fin d))),
      ContinuousOn y.1 {s : ℝ≥0 | (s : WithTop ℝ≥0) < terminalTime y.1} := by
    have h := (Kallenberg.Internal.Feller.ae_continuousOn_iff_isLocalOnSmooth hQ hDS_E).2 hlocS
      (Measure.dirac (xE : OnePoint (EuclideanSpace ℝ (Fin d))))
    rwa [Measure.dirac_bind Q.measurable] at h
  have hgood : ∀ᵐ y ∂Q (xE : OnePoint (EuclideanSpace ℝ (Fin d))),
      terminalTime y.1 = ⊤ ∧ Continuous y.1 := by
    filter_upwards [hterm, hcontOn] with y hyt hyc
    refine ⟨hyt, ?_⟩
    have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) < terminalTime y.1} = Set.univ := by
      ext s
      constructor
      · intro _; exact Set.mem_univ s
      · intro _
        rw [hyt]
        exact WithTop.coe_lt_top s
    rw [hset] at hyc
    simpa using hyc
  obtain ⟨A, hAae, hAmeas, hAprop⟩ := hgood.exists_measurable_mem
  have hAfinite : ∀ y ∈ A, ∀ s : ℝ≥0, y.1 s ≠ OnePoint.infty := by
    intro y hy s hs
    have hle : terminalTime y.1 ≤ (s : WithTop ℝ≥0) :=
      ((Kallenberg.Internal.Feller.eq_infty_iff_terminalTime_le y s).1).1 hs
    rw [(hAprop y hy).1] at hle
    exact not_le_of_gt (WithTop.coe_lt_top s) hle
  have hAcont : ∀ y ∈ A, Continuous (fun s => pointToF (d := d) (y.1 s)) := fun y hy =>
    continuous_pointToF_comp (hAprop y hy).2 (hAfinite y hy)
  let Φ : FellerPath (EuclideanSpace ℝ (Fin d)) → C(ℝ≥0, Fin d → ℝ) :=
    pathToContinuousMap A hAcont
  have hΦmeas : Measurable Φ := pathToContinuousMap_measurable hAmeas hAcont
  have hΦapply : ∀ y ∈ A, ∀ s : ℝ≥0, (Φ y) s = pointToF (d := d) (y.1 s) :=
    fun y hy s => pathToContinuousMap_apply_of_mem hAcont hy s
  let P : Measure (FellerPath (EuclideanSpace ℝ (Fin d))) :=
    Q (xE : OnePoint (EuclideanSpace ℝ (Fin d)))
  have hPprob : IsProbabilityMeasure P :=
    (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1.isProbabilityMeasure
      (xE : OnePoint (EuclideanSpace ℝ (Fin d)))
  have hAae_comp : ∀ᵐ y ∂P.completion, y ∈ A := by
    rw [Kallenberg.Internal.BrownianCalculus.ae_completion_iff]
    exact hAae
  let Q' : Measure (C(ℝ≥0, Fin d → ℝ)) := P.map Φ
  have hQ'prob : IsProbabilityMeasure Q' :=
    (Measure.isProbabilityMeasure_map_iff hΦmeas.aemeasurable).2 hPprob
  have hQ'0 : Q'.map (fun w : C(ℝ≥0, Fin d → ℝ) => w 0) = Measure.dirac x := by
    have h0_ae : ∀ᵐ y ∂P, (Φ y) 0 = x := by
      filter_upwards [hAae, (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).2
        (xE : OnePoint (EuclideanSpace ℝ (Fin d)))] with y hyA hy0
      rw [hΦapply y hyA 0, hy0, pointToF_coe]
      simp [xE]
    change (P.map Φ).map (fun w : C(ℝ≥0, Fin d → ℝ) => w 0) = _
    rw [Measure.map_map (continuous_eval_const (0 : ℝ≥0)).measurable hΦmeas]
    change Measure.map (fun y : FellerPath (EuclideanSpace ℝ (Fin d)) => (Φ y) 0) P = _
    have hcomp : (fun y : FellerPath (EuclideanSpace ℝ (Fin d)) => (Φ y) 0) =ᵐ[P] fun _ => x := h0_ae
    rw [Measure.map_congr hcomp]
    simp
  have ha_meas : Measurable a := by
    rw [Matrix.measurable_iff]
    intro i j
    exact ((continuous_apply j).comp ((continuous_apply i).comp ha)).measurable
  have ha_prog : IsProgressiveFunctional (stateFunctional a) :=
    isProgressiveFunctional_stateFunctional ha_meas.stronglyMeasurable
  have hb_prog : IsProgressiveFunctional (stateFunctional b) :=
    isProgressiveFunctional_stateFunctional hb.measurable.stronglyMeasurable
  have hbdd_state : IsBoundedCoefficients (stateFunctional a) (stateFunctional b) := by
    obtain ⟨K, hK⟩ := hbdd
    exact ⟨K, fun s w => hK (w s)⟩
  have hQ'law : IsLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b) Q' := by
    refine (@isLocalMartingaleProblemLaw_iff_martingale d (stateFunctional a) (stateFunctional b)
      ha_prog hb_prog hbdd_state Q' hQ'prob).2 fun g hg => ?_
    let gE : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) :=
      ⟨zeroAtInftyCompCLM e g, comp_ofLp_mem_smoothCompactSupport hg⟩
    let gDom : (semigroupGenerator S).domain := ⟨gE.1, hDS_E gE.2⟩
    have hFeller : IsFellerProcess S
        (fun s (y : FellerPath (EuclideanSpace ℝ (Fin d))) => y.1 s)
        (fellerFiltration (EuclideanSpace ℝ (Fin d))) P := by
      have h := (Kallenberg.Internal.Feller.isFellerProcess_canonical hQ
        (Measure.dirac (xE : OnePoint (EuclideanSpace ℝ (Fin d))))).2.2
      rwa [Measure.dirac_bind Q.measurable] at h
    have hDyn_raw : Martingale (fun s (y : FellerPath (EuclideanSpace ℝ (Fin d))) =>
        dynkinProcess S gDom (fun u => y.1 u) s)
        (fellerFiltration (EuclideanSpace ℝ (Fin d))) P :=
      Kallenberg.Internal.Feller.martingale_dynkinProcess hFeller (fun y => y.2.isCadlag.isRightContinuous) gDom
    have hDyn_completed := Kallenberg.Internal.BrownianCalculus.martingale_completed hDyn_raw
    let N : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ :=
      martingaleProblemProcess (stateFunctional a) (stateFunctional b) g
    have hNprog := isStronglyProgressive_martingaleProblemProcess ha_prog hb_prog
      (contDiff_two_of_mem_smoothCompactSupport hg)
    have had : StronglyAdapted (evalFiltration (Fin d → ℝ)) N := hNprog.stronglyAdapted
    have hΦ_adapted : ∀ s : ℝ≥0,
        Measurable[((fellerFiltration (EuclideanSpace ℝ (Fin d))).completed P) s,
          evalFiltration (Fin d → ℝ) s]
          (fun y : NullMeasurableSpace (FellerPath (EuclideanSpace ℝ (Fin d))) P => Φ y) :=
      fun s => pathToContinuousMap_adapted_completed hAcont hAae s
    have hstrong : StronglyAdapted
        ((fellerFiltration (EuclideanSpace ℝ (Fin d))).completed P)
        (fun (s : ℝ≥0) (y : NullMeasurableSpace (FellerPath (EuclideanSpace ℝ (Fin d))) P) => N s (Φ y)) := by
      intro s
      exact (had s).comp_measurable (hΦ_adapted s)
    have h_eq (s : ℝ≥0) :
        (fun y : NullMeasurableSpace (FellerPath (EuclideanSpace ℝ (Fin d))) P =>
          dynkinProcess S gDom (fun u => y.1 u) s) =ᵐ[P.completion]
        (fun y : NullMeasurableSpace (FellerPath (EuclideanSpace ℝ (Fin d))) P => N s (Φ y)) := by
      filter_upwards [hAae_comp] with y hyA
      have hw : ∀ u : ℝ≥0, (Φ y) u = pointToF (d := d) (y.1 u) := hΦapply y hyA
      exact dynkinProcess_eq_martingaleProblemProcess ⟨hD, hgen_val⟩ hD ⟨g, hg⟩ (fun u => y.1 u)
        (Φ y) hw (hAfinite y hyA) s
    have hNcomp : Martingale (fun s y => N s (Φ y))
        ((fellerFiltration (EuclideanSpace ℝ (Fin d))).completed P) P.completion :=
      hDyn_completed.congr hstrong h_eq
    have hΦmeas_comp : Measurable
        (fun y : NullMeasurableSpace (FellerPath (EuclideanSpace ℝ (Fin d))) P => Φ y) :=
      hΦmeas.mono (le_eventuallyMeasurableSpace (m := (inferInstance : MeasurableSpace
        (FellerPath (EuclideanSpace ℝ (Fin d))))) (l := ae P)) le_rfl
    have hmap_mart : Martingale N (evalFiltration (Fin d → ℝ))
        (P.completion.map (fun y : NullMeasurableSpace (FellerPath (EuclideanSpace ℝ (Fin d))) P => Φ y)) :=
      martingale_map hΦmeas_comp hΦ_adapted had hNcomp
    have hQ'_mart : Martingale N (evalFiltration (Fin d → ℝ)) Q' := by
      change Martingale N (evalFiltration (Fin d → ℝ)) (P.map Φ)
      rw [← Kallenberg.Internal.LevyProcesses.map_completion_eq_map hΦmeas]
      exact hmap_mart
    exact hQ'_mart
  have huniq : Q' = κ x := (hκ x).eq_of_isLocalMartingaleProblemLaw Q' hQ'law hQ'0
  have hT_S : T t f x = S t (zeroAtInftyCompCLM e f) xE := by
    dsimp [S]
    rw [transportSemigroup_apply]
    rw [zeroAtInftyCompCLM_comp_symm e f]
    rfl
  have hS_int : S t (zeroAtInftyCompCLM e f) xE = ∫ y, (zeroAtInftyCompCLM e f).toOnePoint (y.1 t) ∂P := by
    symm
    change ∫ y, (zeroAtInftyCompCLM e f).toOnePoint (y.1 t) ∂(Q (xE : OnePoint (EuclideanSpace ℝ (Fin d)))) = _
    rw [← integral_map (Kallenberg.Internal.Feller.measurable_fellerPath_eval t).aemeasurable
      (((zeroAtInftyCompCLM e f).toOnePoint.continuous.measurable).aestronglyMeasurable)]
    rw [Kallenberg.Internal.Feller.map_eval_eq_kernel hQ hμ (xE : OnePoint (EuclideanSpace ℝ (Fin d))) t]
    rw [hμ.apply_eq t (zeroAtInftyCompCLM e f) xE]
  have hInt_change : ∫ y, (zeroAtInftyCompCLM e f).toOnePoint (y.1 t) ∂P = ∫ y, f ((Φ y) t) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hAae] with y hyA
    rw [coe_toOnePoint_transport_eq f (hAfinite y hyA t), hΦapply y hyA t]
  have hInt_push : ∫ y, f ((Φ y) t) ∂P = ∫ w, f (w t) ∂Q' := by
    change ∫ y, f ((Φ y) t) ∂P = ∫ w, f (w t) ∂(P.map Φ)
    exact (integral_map hΦmeas.aemeasurable
      ((f.continuous.comp (continuous_eval_const t)).aestronglyMeasurable)).symm
  calc T t f x = S t (zeroAtInftyCompCLM e f) xE := hT_S
    _ = ∫ y, (zeroAtInftyCompCLM e f).toOnePoint (y.1 t) ∂P := hS_int
    _ = ∫ y, f ((Φ y) t) ∂P := hInt_change
    _ = ∫ w, f (w t) ∂Q' := hInt_push
    _ = ∫ w, f (w t) ∂κ x := by rw [huniq]

end Transport

end Kallenberg.Internal.StochasticEquations
