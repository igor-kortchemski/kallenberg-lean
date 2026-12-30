/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.StochasticGeometry.MaximalDiffusions
public import Kallenberg.Internal.StochasticGeometry.ConvolutionJets
public import Kallenberg.Internal.StochasticGeometry.AffineTranslation
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.StochasticGeometry.ConvolutionJets
import Kallenberg.Markov.Increments
import Kallenberg.StochasticCalculus.LocalMartingales
import Kallenberg.Internal.StochasticCalculus.IntegralFoundations
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
import Kallenberg.Internal.StochasticGeometry.PrimitiveTests
import Kallenberg.StochasticGeometry.LocalCharacteristics
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.Bases

/-! # Auxiliary results: Identification by invariant test functions

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InvariantDiffusions`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Ω : Type*}
  {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- The intrinsic value of the generator at the identity for a tangent vector `v` and a diffusion
rate `q` at `x`, pulled back to the identity by left translation. -/
noncomputable def ConvolutionDrift.back (x : G) (v : TangentSpace I x)
    (q : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (f : C^∞⟮I,G;ℝ⟯)
    (D : HessianConnection I G) : ℝ :=
  let L := mfderiv I I (x⁻¹ * ·) x
  mvfderiv I f 1 (L v) + 1/2 * q ((L.precomp ℝ).comp ((D.hessian f 1).comp L))

set_option linter.unusedSectionVars false in
/-- The `back` value is the generator applied to the left translate by `x⁻¹` at `x`. -/
private lemma ConvolutionDrift.back_eq_generator {ρ : SmoothRiemannianMetric I G}
    (hρ : IsLeftInvariantMetric ρ) {D : HessianConnection I G} (hD : D.IsRiemannianConnection ρ)
    (x : G) (v : TangentSpace I x) (q : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (f : C^∞⟮I,G;ℝ⟯) :
    ConvolutionDrift.back x v q f D =
      mvfderiv I (f.comp ⟨(x⁻¹ * ·), contMDiff_mul_left (I := I) (n := ∞) (a := x⁻¹)⟩) x v +
        1/2 * q (D.hessian (f.comp ⟨(x⁻¹ * ·), contMDiff_mul_left (I := I) (n := ∞) (a := x⁻¹)⟩) x) := by
  let φ : C^∞⟮I, G; I, G⟯ := ⟨(x⁻¹ * ·), contMDiff_mul_left (I := I) (n := ∞) (a := x⁻¹)⟩
  change ConvolutionDrift.back x v q f D =
    mvfderiv I (f.comp φ) x v + 1/2 * q (D.hessian (f.comp φ) x)
  set L := mfderiv I I (x⁻¹ * ·) x with hL
  have hx : φ x = (1 : G) := inv_mul_cancel x
  have hderiv : mfderiv I I φ x = L := rfl
  have h1 : mvfderiv I (f.comp φ) x v = mvfderiv I f 1 (L v) := by
    have hcomp := mvfderiv_comp (I := I) (I' := I) x
      (g := ⇑f) (f := ⇑φ)
      (f.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    rw [show ⇑(f.comp φ) = ⇑f ∘ ⇑φ from rfl, hcomp, hx, hderiv]
    rfl
  have haff : D.hessian (f.comp φ) x = pullbackBilinearForm I I φ (fun y => D.hessian f y) x :=
    AffineTranslation.affine hρ hD x⁻¹ f x
  have hhess : D.hessian (f.comp φ) x = ((L.precomp ℝ).comp ((D.hessian f 1).comp L)) := by
    rw [haff]
    simp only [pullbackBilinearForm]
    rw [hx, hderiv]
    rfl
  rw [ConvolutionDrift.back, h1, hhess]

/-! ### Continuity of the generator in the translation -/

/-- The composite of a smooth function with the left translation by `g`. -/
private noncomputable abbrev ConvolutionDrift.translate (w : C^∞⟮I, G; ℝ⟯) (g : G) : C^∞⟮I, G; ℝ⟯ :=
  w.comp ⟨(g * ·), contMDiff_mul_left (I := I) (n := ∞) (a := g)⟩

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The first derivative and the Hessian at `x` of the left translates `w (g ·)` depend continuously
on `g`. A cutoff in `g` makes `(y, g) ↦ w (g z⁻¹(y))` a local family, so that its partial
derivatives in `y` are smooth in `(y, g)`. -/
private lemma ConvolutionDrift.tendsto_translate (D : HessianConnection I G) (w : C^∞⟮I, G; ℝ⟯) (x : G) {γ : ℕ → G} {g₀ : G}
    (hγ : Tendsto γ atTop (𝓝 g₀)) :
    Tendsto (fun k ↦ mvfderiv I (ConvolutionDrift.translate w (γ k)) x) atTop (𝓝 (mvfderiv I (ConvolutionDrift.translate w g₀) x)) ∧
      Tendsto (fun k ↦ D.hessian (ConvolutionDrift.translate w (γ k)) x) atTop
        (𝓝 (D.hessian (ConvolutionDrift.translate w g₀) x)) := by
  obtain ⟨⟨z, hx⟩, -⟩ := Kallenberg.Internal.StochasticGeometry.exists_localCoordinates_mem_source (I := I) x
  let e := z.toOpenPartialHomeomorph
  have hy : z x ∈ e.target := e.map_source hx
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction I g₀) := inferInstance
  let F : (Fin (Module.finrank ℝ E) → ℝ) → G → ℝ := fun y g ↦ χ g * w (g * e.symm y)
  have hF : IsLocalFamily I e.target F :=
    { smooth := (χ.contMDiff.comp contMDiff_snd).contMDiffOn.mul
        (w.contMDiff.comp_contMDiffOn (contMDiffOn_snd.mul (z.contMDiffOn_symm.comp contMDiffOn_fst fun _ hp ↦ hp.1)))
      supp := fun y _ ↦ ⟨Set.univ, univ_mem, tsupport χ, χ.hasCompactSupport, fun y' _ g hg ↦ by
        simp only [F, image_eq_zero_of_notMem_tsupport hg, zero_mul]⟩ }
  have h1 : ∀ g, χ g = 1 → ∀ i, z.coordDeriv i (ConvolutionDrift.translate w g) x = partialFamily i F (z x) g := by
    intro g hg i
    simp only [LocalCoordinates.coordDeriv, partialFamily, F, hg, one_mul]
    rfl
  have h2 : ∀ g, χ g = 1 → ∀ i j, z.coordDeriv i (z.coordDeriv j (ConvolutionDrift.translate w g)) x =
      partialFamily i (partialFamily j F) (z x) g := by
    intro g hg i j
    have h : (fun y ↦ z.coordDeriv j (ConvolutionDrift.translate w g) (e.symm y)) =ᶠ[𝓝 (z x)] fun y ↦ partialFamily j F y g := by
      filter_upwards [e.open_target.mem_nhds hy] with y hy
      simp only [LocalCoordinates.coordDeriv, partialFamily, F, hg, one_mul]
      rw [show z (e.symm y) = y from e.right_inv hy]
      rfl
    change fderiv ℝ (fun y ↦ z.coordDeriv j (ConvolutionDrift.translate w g) (e.symm y)) (z x) _ =
      fderiv ℝ (fun y ↦ partialFamily j F y g) (z x) _
    rw [h.fderiv_eq]
  have hev : ∀ᶠ k in atTop, χ (γ k) = 1 := hγ.eventually χ.eventuallyEq_one
  have ht1 : ∀ i, Tendsto (fun k ↦ z.coordDeriv i (ConvolutionDrift.translate w (γ k)) x) atTop
      (𝓝 (z.coordDeriv i (ConvolutionDrift.translate w g₀) x)) := by
    intro i
    rw [h1 g₀ χ.eq_one i]
    refine ((((hF.partial e.open_target i).continuous e.open_target hy).tendsto g₀).comp hγ).congr' ?_
    filter_upwards [hev] with k hk using (h1 _ hk i).symm
  have ht2 : ∀ i j, Tendsto (fun k ↦ z.coordDeriv i (z.coordDeriv j (ConvolutionDrift.translate w (γ k))) x) atTop
      (𝓝 (z.coordDeriv i (z.coordDeriv j (ConvolutionDrift.translate w g₀)) x)) := by
    intro i j
    rw [h2 g₀ χ.eq_one i j]
    refine (((((hF.partial e.open_target j).partial e.open_target i).continuous e.open_target hy).tendsto g₀).comp hγ).congr' ?_
    filter_upwards [hev] with k hk using (h2 _ hk i j).symm
  exact ⟨tendsto_mvfderiv z hx ht1, tendsto_hessian D z hx ht1 ht2⟩

omit [MeasurableSpace G] [BorelSpace G] in
/-- The generator at `x` of the left translates `w (g ·)` depends continuously on `g`. -/
private lemma ConvolutionDrift.continuous_generator (D : HessianConnection I G) (w : C^∞⟮I, G; ℝ⟯) (x : G) (v : TangentSpace I x)
    (q : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) :
    Continuous fun g : G ↦ 1 / 2 * q (D.hessian (ConvolutionDrift.translate w g) x) +
      mvfderiv I (ConvolutionDrift.translate w g) x v := by
  refine continuous_iff_seqContinuous.2 fun γ g₀ hγ ↦ ?_
  obtain ⟨h1, h2⟩ := ConvolutionDrift.tendsto_translate D w x hγ
  exact (((q.continuous.tendsto _).comp h2).const_mul _).add
    (((continuous_eval_const v).tendsto _).comp h1)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The value `back` is continuous in the first derivative and the Hessian at the identity. -/
private lemma ConvolutionDrift.tendsto_back (D : HessianConnection I G) (x : G) (v : TangentSpace I x)
    (q : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) {u : ℕ → C^∞⟮I, G; ℝ⟯} {f : C^∞⟮I, G; ℝ⟯}
    (h1 : Tendsto (fun n ↦ mvfderiv I (u n) 1) atTop (𝓝 (mvfderiv I f 1)))
    (h2 : Tendsto (fun n ↦ D.hessian (u n) 1) atTop (𝓝 (D.hessian f 1))) :
    Tendsto (fun n ↦ ConvolutionDrift.back x v q (u n) D) atTop (𝓝 (ConvolutionDrift.back x v q f D)) := by
  let L : TangentSpace I x →L[ℝ] TangentSpace I (1 : G) := mfderiv I I (x⁻¹ * ·) x
  have hE : ∀ L : E →L[ℝ] E, Continuous fun b : E →L[ℝ] E →L[ℝ] ℝ ↦ (L.precomp ℝ).comp (b.comp L) := fun L ↦
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have hc : Continuous fun b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ ↦ (L.precomp ℝ).comp (b.comp L) := hE L
  exact (((continuous_eval_const (L v)).tendsto _).comp h1).add
    ((((q.continuous.comp hc).tendsto _).comp h2).const_mul (1 / 2))

/-! ### The drift of an averaged function along a translated process -/

/-- The mean of `f` over the increments `X_0⁻¹ X_v`, seen from the point `x`. -/
private noncomputable def ConvolutionDrift.mean (X : ℝ≥0 → Ω → G) (P : Measure Ω) (f : G → ℝ) (v : ℝ≥0) (x : G) : ℝ :=
  ∫ ω, f (x * ((X 0 ω)⁻¹ * X v ω)) ∂P

include I

set_option linter.unusedSectionVars false in
/-- For a transition kernel given by the law of `r * (X s)⁻¹ * X t`, its integral is the
expectation of the function evaluated at `r * (X s)⁻¹ * X t`. -/
private lemma ConvolutionDrift.integral_kernel_eq_integral
    {X : ℝ≥0 → Ω → G}
    (hX : IsContinuousLeftLevyProcess X 𝓕 P) {μ : ℝ≥0 → ℝ≥0 → Kernel G G}
    (hμ_eq : ∀ s t : ℝ≥0, s ≤ t → ∀ (r : G) (B : Set G), MeasurableSet B →
      (μ s t r) B = P {ω | r * ((X s ω)⁻¹ * X t ω) ∈ B})
    {s t : ℝ≥0} (hst : s ≤ t) (r : G) {Ψ : G → ℝ} (hΨ : Continuous Ψ) :
    ∫ y, Ψ y ∂(μ s t r) = ∫ ω, Ψ (r * ((X s ω)⁻¹ * X t ω)) ∂P := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hm : ∀ u, Measurable (X u) :=
    fun u ↦ (hX.hasFilteredIndepIncrements.adapted u).mono (𝓕.le u) le_rfl
  let φ : Ω → G := fun ω ↦ r * ((X s ω)⁻¹ * X t ω)
  have hφm : Measurable φ := measurable_const.mul ((hm s).inv.mul (hm t))
  have hmap : μ s t r = P.map φ := by
    ext B hB
    rw [Measure.map_apply hφm hB]
    exact hμ_eq s t hst r B hB
  rw [hmap, integral_map hφm.aemeasurable hΨ.measurable.aestronglyMeasurable]

omit I in
set_option linter.unusedSectionVars false in
/-- The map sending a point of `G` to the integral of a bounded continuous function against
the transition kernel is measurable. -/
private lemma ConvolutionDrift.measurable_kernel_integral {κ : Kernel G G} [IsMarkovKernel κ]
    {Φ : G → ℝ} (hΦ : Continuous Φ) {C : ℝ} (hC : ∀ y, |Φ y| ≤ C) :
    Measurable fun x : G => ∫ y, Φ y ∂(κ x) := by
  let Φp : G → ℝ := fun y => max (Φ y) 0
  let Φn : G → ℝ := fun y => max (-Φ y) 0
  have hΦp_cont : Continuous Φp := hΦ.max continuous_const
  have hΦn_cont : Continuous Φn := hΦ.neg.max continuous_const
  have hΦp_nn : ∀ y, 0 ≤ Φp y := fun y => le_max_right _ _
  have hΦn_nn : ∀ y, 0 ≤ Φn y := fun y => le_max_right _ _
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hΦp_bound : ∀ y, ‖Φp y‖ ≤ max C 0 := by
    intro y
    have h1 : Φp y ≤ max C 0 := by
      refine max_le ?_ hC0
      exact (le_abs_self (Φ y)).trans (hC y) |>.trans (le_max_left C 0)
    rw [Real.norm_of_nonneg (hΦp_nn y)]
    exact h1
  have hΦn_bound : ∀ y, ‖Φn y‖ ≤ max C 0 := by
    intro y
    have h1 : Φn y ≤ max C 0 := by
      refine max_le ?_ hC0
      have : -Φ y ≤ |Φ y| := neg_le_abs (Φ y)
      exact this.trans ((hC y).trans (le_max_left C 0))
    rw [Real.norm_of_nonneg (hΦn_nn y)]
    exact h1
  have hp_meas : Measurable fun x : G => ∫ y, Φp y ∂(κ x) := by
    have hfun : (fun x : G => ∫ y, Φp y ∂(κ x)) =
        fun x => (∫⁻ y, ENNReal.ofReal (Φp y) ∂(κ x)).toReal := by
      funext x
      exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hΦp_nn)
        hΦp_cont.measurable.aestronglyMeasurable
    rw [hfun]
    exact (Measurable.lintegral_kernel (κ := κ)
      (ENNReal.measurable_ofReal.comp hΦp_cont.measurable)).ennreal_toReal
  have hn_meas : Measurable fun x : G => ∫ y, Φn y ∂(κ x) := by
    have hfun : (fun x : G => ∫ y, Φn y ∂(κ x)) =
        fun x => (∫⁻ y, ENNReal.ofReal (Φn y) ∂(κ x)).toReal := by
      funext x
      exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hΦn_nn)
        hΦn_cont.measurable.aestronglyMeasurable
    rw [hfun]
    exact (Measurable.lintegral_kernel (κ := κ)
      (ENNReal.measurable_ofReal.comp hΦn_cont.measurable)).ennreal_toReal
  have hsub : (fun x : G => ∫ y, Φ y ∂(κ x)) =
      fun x => (∫ y, Φp y ∂(κ x)) - ∫ y, Φn y ∂(κ x) := by
    funext x
    have hintp : Integrable (fun y => Φp y) (κ x) :=
      Integrable.of_bound hΦp_cont.measurable.aestronglyMeasurable (max C 0) (Eventually.of_forall hΦp_bound)
    have hintn : Integrable (fun y => Φn y) (κ x) :=
      Integrable.of_bound hΦn_cont.measurable.aestronglyMeasurable (max C 0) (Eventually.of_forall hΦn_bound)
    rw [← integral_sub hintp hintn]
    congr 1
    funext y
    by_cases h : 0 ≤ Φ y
    · have h' : -Φ y ≤ 0 := neg_nonpos.2 h
      simp [Φp, Φn, max_eq_left h, max_eq_right h']
    · have h' : 0 ≤ -Φ y := le_of_lt (neg_pos.2 (lt_of_not_ge h))
      have h'' : Φ y ≤ 0 := le_of_not_ge h
      simp [Φp, Φn, max_eq_right h'', max_eq_left h']
  rw [hsub]
  exact hp_meas.sub hn_meas

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
/-- For a process with transition kernels, the integral over a past event of a function of the
current state is the integral of its conditional expectation given the past, computed with the
transition kernel. -/
private lemma ConvolutionDrift.setIntegral_comp_eq_integral_kernel {X : ℝ≥0 → Ω → G}
    {μ : ℝ≥0 → ℝ≥0 → Kernel G G} (hμ : HasTransitionKernels X 𝓕 μ P)
    {s t : ℝ≥0} (hst : s ≤ t) {Φ : G → ℝ}
    (hΦ : Continuous Φ) (hΦb : ∃ C, ∀ y, |Φ y| ≤ C) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, Φ (X t ω) ∂P =
      ∫ ω in A, (∫ y, Φ y ∂(μ s t (X s ω))) ∂P := by
  have hm : ∀ u, Measurable (X u) :=
    fun u ↦ (hμ.adapted u).mono (𝓕.le u) le_rfl
  haveI : IsMarkovKernel (μ s t) := hμ.isMarkovKernel hst
  let ν : Measure G := (P.restrict A).map (X t)
  let ρ : Measure G := (((P.restrict A).map (X s)) ⊗ₘ μ s t).map Prod.snd
  have hνρ : ν = ρ := by
    refine Measure.ext fun B hB ↦ ?_
    have h1 : P.real (A ∩ X t ⁻¹' B) =
        ∫ ω in A, ((X t ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω) ∂P := by
      rw [setIntegral_indicator (hm t hB), setIntegral_const, smul_eq_mul, mul_one]
    have h2 : ∫ ω in A, ((X t ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω) ∂P =
        ∫ ω in A, (μ s t (X s ω)).real B ∂P := by
      have hgm : Measurable ((X t ⁻¹' B).indicator (fun _ : Ω => (1 : ℝ))) :=
        Measurable.indicator measurable_const (hm t hB)
      have hf_int : Integrable ((X t ⁻¹' B).indicator (fun _ : Ω => (1 : ℝ))) P :=
        Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
          by_cases h : ω ∈ X t ⁻¹' B <;> simp [h])
      rw [← setIntegral_condExp (𝓕.le s) hf_int hA]
      refine setIntegral_congr_ae (𝓕.le s A hA) ?_
      filter_upwards [hμ.condProb hst hB] with ω hω _
      exact hω
    have hνreal : ν.real B = ∫ ω in A, (μ s t (X s ω)).real B ∂P := by
      change ((P.restrict A).map (X t)).real B = ∫ ω in A, (μ s t (X s ω)).real B ∂P
      rw [map_measureReal_apply (hm t) hB, measureReal_restrict_apply (hm t hB), Set.inter_comm]
      exact h1.trans h2
    have hρreal : ρ.real B = ∫ ω in A, (μ s t (X s ω)).real B ∂P := by
      let f : G → ℝ≥0∞ := fun x ↦ (μ s t x) B
      have hf_meas : Measurable f := Kernel.measurable_coe (μ s t) hB
      have hf_fin : ∀ x, f x < (∞ : ℝ≥0∞) := fun x ↦ by
        haveI : IsProbabilityMeasure (μ s t x) := hμ.isMarkovKernel hst |>.isProbabilityMeasure x
        exact measure_lt_top (μ s t x) B
      have hcomp : ρ B = ∫⁻ x, f x ∂((P.restrict A).map (X s)) := by
        change (((P.restrict A).map (X s)) ⊗ₘ μ s t).map Prod.snd B = ∫⁻ x, f x ∂((P.restrict A).map (X s))
        rw [Measure.map_apply measurable_snd hB]
        have hset : Prod.snd ⁻¹' B = (Set.univ : Set G) ×ˢ B := by
          ext p
          simp
        rw [hset, Measure.compProd_apply_prod MeasurableSet.univ hB]
        simp [f]
      rw [measureReal_def, hcomp, ← integral_toReal hf_meas.aemeasurable
        (Eventually.of_forall hf_fin), integral_map (hm s).aemeasurable]
      · rfl
      · exact hf_meas.ennreal_toReal.aestronglyMeasurable
    have hreal : ν.real B = ρ.real B := by rw [hνreal, hρreal]
    have hνfin : ν B ≠ (∞ : ℝ≥0∞) := measure_ne_top ν B
    have hρfin : ρ B ≠ (∞ : ℝ≥0∞) := measure_ne_top ρ B
    exact (measureReal_eq_measureReal_iff (μ := ν) (ν := ρ) (s := B) (t := B) hνfin hρfin).1 hreal
  obtain ⟨C, hC⟩ := hΦb
  have hint_comp : Integrable (fun p : G × G => Φ p.2)
      (((P.restrict A).map (X s)) ⊗ₘ μ s t) := by
    refine Integrable.of_bound ((hΦ.measurable.comp measurable_snd).aestronglyMeasurable) C ?_
    exact Eventually.of_forall fun p => hC p.2
  have hKmeas : Measurable fun x : G => ∫ y, Φ y ∂(μ s t x) :=
    ConvolutionDrift.measurable_kernel_integral hΦ hC
  calc ∫ ω in A, Φ (X t ω) ∂P
      = ∫ y, Φ y ∂ν := by
          change ∫ ω in A, Φ (X t ω) ∂P = ∫ y, Φ y ∂((P.restrict A).map (X t))
          rw [integral_map (hm t).aemeasurable hΦ.measurable.aestronglyMeasurable]
    _ = ∫ y, Φ y ∂ρ := by rw [hνρ]
    _ = ∫ p, Φ p.2 ∂(((P.restrict A).map (X s)) ⊗ₘ μ s t) := by
          change ∫ y, Φ y ∂(((P.restrict A).map (X s)) ⊗ₘ μ s t).map Prod.snd =
            ∫ p, Φ p.2 ∂(((P.restrict A).map (X s)) ⊗ₘ μ s t)
          rw [integral_map measurable_snd.aemeasurable hΦ.measurable.aestronglyMeasurable]
    _ = ∫ x, ∫ y, Φ y ∂(μ s t x) ∂((P.restrict A).map (X s)) := by
          rw [Measure.integral_compProd hint_comp]
    _ = ∫ ω in A, (∫ y, Φ y ∂(μ s t (X s ω))) ∂P := by
          rw [integral_map (hm s).aemeasurable hKmeas.aestronglyMeasurable]

set_option linter.unusedSectionVars false in
/-- The mean of a bounded continuous function over the increments is jointly continuous in the time
and the point. -/
private lemma ConvolutionDrift.continuous_mean {X : ℝ≥0 → Ω → G} (hX : IsContinuousLeftLevyProcess X 𝓕 P) {f : G → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Continuous fun p : ℝ≥0 × G ↦ ConvolutionDrift.mean X P f p.1 p.2 := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hm : ∀ u, Measurable (X u) := fun u ↦ (hX.hasFilteredIndepIncrements.adapted u).mono (𝓕.le u) le_rfl
  refine continuous_of_dominated (bound := fun _ ↦ C) (fun p ↦ ?_) (fun p ↦ .of_forall fun ω ↦ hC _) (integrable_const _) ?_
  · exact (hf.measurable.comp (measurable_const.mul ((hm 0).inv.mul (hm p.1)))).aestronglyMeasurable
  · filter_upwards [hX.continuous] with ω hω
    exact hf.comp (continuous_snd.mul (continuous_const.mul (hω.comp continuous_fst)))

omit I [TopologicalSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace G] in
set_option linter.unusedSectionVars false in
/-- The mean of a bounded function has the same bound. -/
private lemma ConvolutionDrift.norm_mean_le (X : ℝ≥0 → Ω → G) {f : G → ℝ} {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (v : ℝ≥0) (x : G) :
    ‖ConvolutionDrift.mean X P f v x‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω ↦ f (x * ((X 0 ω)⁻¹ * X v ω))) (.of_forall fun ω ↦ hC _)
  simpa [ConvolutionDrift.mean] using h

set_option linter.unusedSectionVars false in
/-- On an event of the past of `r`, the value at time `r + v` can be replaced by its mean from the
state at time `r`. -/
private lemma ConvolutionDrift.setIntegral_mean {X : ℝ≥0 → Ω → G} (hX : IsContinuousLeftLevyProcess X 𝓕 P) {f : G → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (g : G) (r v : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 r] A) :
    ∫ ω in A, f (g * X (r + v) ω) ∂P = ∫ ω in A, ConvolutionDrift.mean X P f v (g * X r ω) ∂P := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨μ, -, hμ, hμeq⟩ := Kallenberg.exists_transitionKernels_of_indepIncrements hX.hasFilteredIndepIncrements
  have hle : r ≤ r + v := le_self_add
  have hc : Continuous fun x ↦ f (g * x) := hf.comp (continuous_const.mul continuous_id)
  rw [ConvolutionDrift.setIntegral_comp_eq_integral_kernel (I := I) hμ hle hc ⟨C, fun y ↦ hC _⟩ hA]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  change ∫ y, f (g * y) ∂(μ r (r + v) (X r ω)) = _
  rw [ConvolutionDrift.integral_kernel_eq_integral (I := I) hX hμeq hle (X r ω) hc]
  have h := ((hX.hasStationaryLeftIncrements r 0 v).comp (u := fun x ↦ f (g * (X r ω * x)))
    (hf.comp (continuous_const.mul (continuous_const.mul continuous_id))).measurable).integral_eq
  simpa only [Function.comp_def, ConvolutionDrift.mean, zero_add, mul_assoc] using h

omit I in
/-- The increment over `(s, t]` of a sliding integral of length `h`. -/
private lemma ConvolutionDrift.sliding {a : ℝ≥0 → ℝ} (ha : Continuous a) {s t : ℝ≥0} (hst : s ≤ t) (h : ℝ≥0) :
    (∫ v in Set.Ioc 0 h, a (t + v) ∂lebesgueNNReal) - ∫ v in Set.Ioc 0 h, a (s + v) ∂lebesgueNNReal =
      ∫ r in Set.Ioc s t, (a (r + h) - a r) ∂lebesgueNNReal := by
  have hi : ∀ {b : ℝ≥0 → ℝ}, Continuous b → ∀ p q, IntegrableOn b (Set.Ioc p q) lebesgueNNReal := fun hb p q ↦
    (Internal.LargeDeviations.integrableOn_Ioc_lebesgueNNReal hb q).mono_set (Set.Ioc_subset_Ioc_left bot_le)
  have hadd : ∀ p q r : ℝ≥0, p ≤ q → q ≤ r → (∫ x in Set.Ioc p q, a x ∂lebesgueNNReal) + ∫ x in Set.Ioc q r, a x ∂lebesgueNNReal =
      ∫ x in Set.Ioc p r, a x ∂lebesgueNNReal := by
    intro p q r hpq hqr
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi ha _ _) (hi ha _ _),
      Set.Ioc_union_Ioc_eq_Ioc hpq hqr]
  have h1 : ∀ p : ℝ≥0, ∫ v in Set.Ioc 0 h, a (p + v) ∂lebesgueNNReal = ∫ x in Set.Ioc p (p + h), a x ∂lebesgueNNReal := by
    intro p
    rw [← Internal.StochasticEquations.integral_lebesgueNNReal_Ioc_add, add_zero]
  have h2 : ∫ r in Set.Ioc s t, a (r + h) ∂lebesgueNNReal = ∫ x in Set.Ioc (s + h) (t + h), a x ∂lebesgueNNReal := by
    rw [add_comm s, add_comm t, Internal.StochasticEquations.integral_lebesgueNNReal_Ioc_add]
    simp only [add_comm h]
  have h3 : Continuous fun r ↦ a (r + h) := ha.comp (continuous_add_const h)
  rw [integral_sub (hi h3 s t) (hi ha s t), h1, h1, h2]
  linarith [hadd s t (t + h) hst le_self_add, hadd s (s + h) (t + h) le_self_add (add_le_add_left hst h)]

set_option linter.unusedSectionVars false in
/-- For a version `Y` of `X` with continuous paths, the mean of `f` over a time interval of length
`h`, along the process `g Y`, has the drift `(P_h f - f) / h` along `g Y`. -/
private lemma ConvolutionDrift.martingale_average {X Y : ℝ≥0 → Ω → G} (hX : IsContinuousLeftLevyProcess X 𝓕 P) (hYa : Adapted 𝓕 Y)
    (hYc : ∀ ω, Continuous fun t ↦ Y t ω) (hYX : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) {f : G → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (h : ℝ≥0) (g : G) :
    Martingale (fun t ω ↦ (∫ v in Set.Ioc 0 h, ConvolutionDrift.mean X P f v (g * Y t ω) ∂lebesgueNNReal) / (h : ℝ) -
      ∫ r in Set.Ioc 0 t, (ConvolutionDrift.mean X P f h (g * Y r ω) - f (g * Y r ω)) / (h : ℝ) ∂lebesgueNNReal) 𝓕 P := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  have : TopologicalSpace.MetrizableSpace G := TopologicalSpace.metrizableSpace_of_t3_secondCountable G
  have hfin : ∀ a b : ℝ≥0, IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc a b)) := fun a b ↦
    isFiniteMeasure_restrict.2 (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; finiteness)
  have hQ := ConvolutionDrift.continuous_mean (I := I) hX hf hC
  have hQb := fun v x ↦ ConvolutionDrift.norm_mean_le (P := P) X hC v x
  let U : G → ℝ := fun x ↦ (∫ v in Set.Ioc 0 h, ConvolutionDrift.mean X P f v x ∂lebesgueNNReal) / (h : ℝ)
  let ψ : G → ℝ := fun x ↦ (ConvolutionDrift.mean X P f h x - f x) / (h : ℝ)
  have hQv : ∀ v, Continuous (ConvolutionDrift.mean X P f v) := fun v ↦ hQ.comp (Continuous.prodMk_right v)
  have hU : Continuous U := by
    refine Continuous.div_const (continuous_of_dominated (bound := fun _ ↦ C) (fun x ↦ ?_) (fun x ↦ .of_forall fun v ↦ hQb v x)
      (integrable_const _) (.of_forall fun v ↦ hQv v)) _
    exact (hQ.comp (Continuous.prodMk_left x)).measurable.aestronglyMeasurable
  have hψ : Continuous ψ := ((hQv h).sub hf).div_const _
  have hψb : ∀ x, ‖ψ x‖ ≤ (C + C) / h := fun x ↦ by
    rw [norm_div, Real.norm_of_nonneg h.coe_nonneg]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hQb h x) (hC x))) h.coe_nonneg
  have hUb : ∀ x, ‖U x‖ ≤ C * lebesgueNNReal.real (Set.Ioc 0 h) / h := fun x ↦ by
    rw [norm_div, Real.norm_of_nonneg h.coe_nonneg]
    refine div_le_div_of_nonneg_right ?_ h.coe_nonneg
    exact norm_setIntegral_le_of_norm_le_const (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; finiteness) fun v _ ↦ hQb v x
  have hg : Continuous fun x : G ↦ g * x := continuous_const.mul continuous_id
  have hYm : ∀ t, Measurable (Y t) := fun t ↦ (hYa t).mono (𝓕.le t) le_rfl
  have hYj : Measurable (Function.uncurry Y) := measurable_uncurry_of_continuous_of_measurable hYc hYm
  -- adaptedness and integrability
  have hprog : IsStronglyProgressive 𝓕 fun r ω ↦ ψ (g * Y r ω) :=
    Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous
      (fun t ↦ ((hψ.comp hg).measurable.comp (hYa t)).stronglyMeasurable)
      fun ω ↦ ((hψ.comp hg).comp (hYc ω)).isRightContinuous
  have hIa : ∀ t, StronglyMeasurable[𝓕 t] fun ω ↦ ∫ r in Set.Ioc 0 t, ψ (g * Y r ω) ∂lebesgueNNReal :=
    Internal.StochasticEquations.stronglyMeasurable_integral_Ioc_of_isStronglyProgressive hprog
  have hUa : ∀ t, StronglyMeasurable[𝓕 t] fun ω ↦ U (g * Y t ω) := fun t ↦
    ((hU.comp hg).measurable.comp (hYa t)).stronglyMeasurable
  have hUi : ∀ t, Integrable (fun ω ↦ U (g * Y t ω)) P := fun t ↦
    .of_bound ((hUa t).mono (𝓕.le t)).aestronglyMeasurable _ (.of_forall fun ω ↦ hUb _)
  have hIi : ∀ t, Integrable (fun ω ↦ ∫ r in Set.Ioc 0 t, ψ (g * Y r ω) ∂lebesgueNNReal) P := fun t ↦
    .of_bound ((hIa t).mono (𝓕.le t)).aestronglyMeasurable _ (.of_forall fun ω ↦
      norm_setIntegral_le_of_norm_le_const (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; finiteness) fun r _ ↦ hψb _)
  change Martingale (fun t ω ↦ U (g * Y t ω) - ∫ r in Set.Ioc 0 t, ψ (g * Y r ω) ∂lebesgueNNReal) 𝓕 P
  refine ⟨fun t ↦ (hUa t).sub (hIa t), fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) ((hUi t).sub (hIi t)) (fun A _ _ ↦ ((hUi s).sub (hIi s)).integrableOn)
    (fun A hA _ ↦ ?_) ((hUa s).sub (hIa s)).aestronglyMeasurable).symm
  -- the mean of `f` along the process on the event `A`
  let a : ℝ≥0 → ℝ := fun r ↦ ∫ ω in A, f (g * Y r ω) ∂P
  have ha : Continuous a := continuous_of_dominated (bound := fun _ ↦ C)
    (fun r ↦ ((hf.comp hg).measurable.comp (hYm r)).aestronglyMeasurable) (fun r ↦ .of_forall fun ω ↦ hC _) (integrable_const _)
    (.of_forall fun ω ↦ (hf.comp hg).comp (hYc ω))
  have hmark : ∀ r, s ≤ r → ∀ v, ∫ ω in A, ConvolutionDrift.mean X P f v (g * Y r ω) ∂P = a (r + v) := by
    intro r hr v
    have h1 : a (r + v) = ∫ ω in A, f (g * X (r + v) ω) ∂P :=
      integral_congr_ae (ae_restrict_of_ae (hYX.mono fun ω hω ↦ by simp only [hω]))
    rw [h1, ConvolutionDrift.setIntegral_mean (I := I) hX hf hC g r v (𝓕.mono hr _ hA)]
    exact integral_congr_ae (ae_restrict_of_ae (hYX.mono fun ω hω ↦ by simp only [hω]))
  have hAU : ∀ r, s ≤ r → ∫ ω in A, U (g * Y r ω) ∂P = (∫ v in Set.Ioc 0 h, a (r + v) ∂lebesgueNNReal) / h := by
    intro r hr
    simp only [U]
    rw [integral_div]
    congr 1
    rw [integral_integral_swap (f := fun ω v ↦ ConvolutionDrift.mean X P f v (g * Y r ω))]
    · exact integral_congr_ae (.of_forall fun v ↦ hmark r hr v)
    · refine .of_bound (Measurable.aestronglyMeasurable ?_) C (.of_forall fun p ↦ hQb _ _)
      exact hQ.measurable.comp (measurable_snd.prodMk (hg.measurable.comp ((hYm r).comp measurable_fst)))
  have hAψ : ∀ r, s ≤ r → ∫ ω in A, ψ (g * Y r ω) ∂P = (a (r + h) - a r) / h := by
    intro r hr
    simp only [ψ]
    rw [integral_div, integral_sub, hmark r hr h]
    · exact (.of_bound (((hQv h).comp hg).measurable.comp (hYm r)).aestronglyMeasurable C (.of_forall fun ω ↦ hQb _ _))
    · exact (.of_bound ((hf.comp hg).measurable.comp (hYm r)).aestronglyMeasurable C (.of_forall fun ω ↦ hC _))
  have hsplit : ∀ ω, (∫ r in Set.Ioc 0 t, ψ (g * Y r ω) ∂lebesgueNNReal) =
      (∫ r in Set.Ioc 0 s, ψ (g * Y r ω) ∂lebesgueNNReal) + ∫ r in Set.Ioc s t, ψ (g * Y r ω) ∂lebesgueNNReal := by
    intro ω
    have hi := Internal.LargeDeviations.integrableOn_Ioc_lebesgueNNReal ((hψ.comp hg).comp (hYc ω)) t
    rw [← Set.Ioc_union_Ioc_eq_Ioc (show 0 ≤ s from bot_le) hst]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi.mono_set (Set.Ioc_subset_Ioc_right hst))
      (hi.mono_set (Set.Ioc_subset_Ioc_left bot_le))
  have hswap : ∫ ω in A, ((∫ r in Set.Ioc 0 t, ψ (g * Y r ω) ∂lebesgueNNReal) - ∫ r in Set.Ioc 0 s, ψ (g * Y r ω) ∂lebesgueNNReal) ∂P =
      ∫ r in Set.Ioc s t, (a (r + h) - a r) / h ∂lebesgueNNReal := by
    simp only [hsplit, add_sub_cancel_left]
    rw [integral_integral_swap (f := fun ω r ↦ ψ (g * Y r ω))]
    · exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ hAψ r hr.1.le
    · refine .of_bound (Measurable.aestronglyMeasurable ?_) _ (.of_forall fun p ↦ hψb _)
      exact (hψ.comp hg).measurable.comp (hYj.comp measurable_swap)
  rw [integral_sub (hIi t).integrableOn (hIi s).integrableOn, integral_div, ← ConvolutionDrift.sliding ha hst h, sub_div] at hswap
  change ∫ ω in A, (U (g * Y s ω) - ∫ r in Set.Ioc 0 s, ψ (g * Y r ω) ∂lebesgueNNReal) ∂P =
    ∫ ω in A, (U (g * Y t ω) - ∫ r in Set.Ioc 0 t, ψ (g * Y r ω) ∂lebesgueNNReal) ∂P
  rw [integral_sub (hUi s).integrableOn (hIi s).integrableOn, integral_sub (hUi t).integrableOn (hIi t).integrableOn, hAU s le_rfl,
    hAU t hst]
  linarith

/-- For a fixed translation `g`, the generator of the translate by `g` of the mean `u` of `f` over a
time interval of length `h` is `(P_h f - f) / h` at `g X_t`, for almost every `ω` and almost every
time. -/
private lemma ConvolutionDrift.ae_drift_eq (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I G} {X : ℝ≥0 → Ω → G}
    {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)} (hA : IsLocalDrift D 𝓕 P X A)
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : IsLocalDiffusionRate I 𝓕 P X C) (hX : IsContinuousLeftLevyProcess X 𝓕 P) {f : G → ℝ} (hf : Continuous f) {K : ℝ}
    (hK : ∀ x, ‖f x‖ ≤ K) {h : ℝ≥0} {u : C^∞⟮I, G; ℝ⟯}
    (hu : ∀ x, u x = (∫ s in Set.Ioc 0 h, ConvolutionDrift.mean X P f s x ∂lebesgueNNReal) / (h : ℝ)) (g : G) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, 1 / 2 * C t ω (D.hessian (ConvolutionDrift.translate u g) (X t ω)) +
      mvfderiv I (ConvolutionDrift.translate u g) (X t ω) (A t ω) =
        (ConvolutionDrift.mean X P f h (g * X t ω) - f (g * X t ω)) / (h : ℝ) := by
  classical
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hsol := (isLocalDrift_and_isLocalDiffusionRate_iff h𝓕).1 ⟨hA, hC⟩
  -- a version with continuous paths
  let N : Set Ω := {ω | ¬ Continuous fun t ↦ X t ω}
  have hN : P N = 0 := ae_iff.1 hX.continuous
  let Y : ℝ≥0 → Ω → G := fun t ω ↦ if ω ∈ N then 1 else X t ω
  have hYa : Adapted 𝓕 Y := fun t ↦
    Measurable.ite (h𝓕.measurableSet_of_null t N hN) measurable_const (hX.hasFilteredIndepIncrements.adapted t)
  have hYc : ∀ ω, Continuous fun t ↦ Y t ω := by
    intro ω
    by_cases hω : ω ∈ N
    · simp only [Y, hω, ite_true]
      exact continuous_const
    · simp only [Y, hω, ite_false]
      exact not_not.1 hω
  have hYX : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω hω t
    simp only [Y, hω, ite_false]
  let ψ : G → ℝ := fun x ↦ (ConvolutionDrift.mean X P f h x - f x) / (h : ℝ)
  have hψ : Continuous ψ := ((((ConvolutionDrift.continuous_mean (I := I) hX hf hK).comp (Continuous.prodMk_right h))).sub hf).div_const _
  have hg : Continuous fun x : G ↦ g * x := continuous_const.mul continuous_id
  have hψi : ∀ ω t, IntegrableOn (fun r ↦ ψ (g * Y r ω)) (Set.Ioc 0 t) lebesgueNNReal := fun ω t ↦
    Internal.LargeDeviations.integrableOn_Ioc_lebesgueNNReal ((hψ.comp hg).comp (hYc ω)) t
  let w : C^∞⟮I, G; ℝ⟯ := ConvolutionDrift.translate u g
  let b : ℝ≥0 → Ω → ℝ := fun s ω ↦ 1 / 2 * C s ω (D.hessian w (X s ω)) + mvfderiv I w (X s ω) (A s ω)
  have hbi : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ b s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hsol.lintegral_drift_lt_top w, hsol.lintegral_diffusion_lt_top (D.hessian w)] with ω h1 h2 t
    have m1 := Internal.StochasticCalculus.measurable_section_of_isStronglyProgressive (hsol.isStronglyProgressive_drift w) ω
    have m2 := Internal.StochasticCalculus.measurable_section_of_isStronglyProgressive (hsol.isStronglyProgressive_diffusion (D.hessian w)) ω
    have i1 : IntegrableOn (fun s ↦ mvfderiv I w (X s ω) (A s ω)) (Set.Ioc 0 t) lebesgueNNReal := ⟨m1.aestronglyMeasurable, h1 t⟩
    have i2 : IntegrableOn (fun s ↦ C s ω (D.hessian w (X s ω))) (Set.Ioc 0 t) lebesgueNNReal := ⟨m2.aestronglyMeasurable, h2 t⟩
    exact (i2.const_mul (1 / 2)).add i1
  -- the two local martingales
  have hM := ConvolutionDrift.martingale_average (I := I) hX hYa hYc hYX hf hK h g
  simp only [← hu] at hM
  have hMc : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ u (g * Y t ω) - ∫ r in Set.Ioc 0 t, ψ (g * Y r ω) ∂lebesgueNNReal :=
    ⟨Internal.StochasticCalculus.isLocalMartingale_of_martingale hM, .of_forall fun ω ↦
      ((u.contMDiff.continuous.comp hg).comp (hYc ω)).sub (Internal.StochasticEquations.continuous_integral_Ioc (hψi ω))⟩
  have hZ := StochasticCalculus.IsContinuousLocalMartingale.sub h𝓕 (hsol.isContinuousLocalMartingale w) hMc
  have hdiff : ∀ᵐ ω ∂P, ∀ t, (w (X t ω) - ∫ s in Set.Ioc 0 t, b s ω ∂lebesgueNNReal) -
      (u (g * Y t ω) - ∫ r in Set.Ioc 0 t, ψ (g * Y r ω) ∂lebesgueNNReal) =
        ∫ s in Set.Ioc 0 t, (ψ (g * Y s ω) - b s ω) ∂lebesgueNNReal := by
    filter_upwards [hbi, hYX] with ω h1 h2 t
    rw [integral_sub (hψi ω t) (h1 t), h2 t, show w (X t ω) = u (g * X t ω) from rfl]
    ring
  have hconst := (hasLocallyFiniteVariation_iff_ae_const h𝓕 hZ).1 (by
    filter_upwards [hdiff, hbi] with ω h1 h2
    have h3 := Internal.StochasticEquations.locallyBoundedVariationOn_integral_Ioc fun t ↦ (hψi ω t).sub (h2 t)
    exact (funext h1).symm ▸ h3)
  filter_upwards [hconst, hdiff, hbi, hYX] with ω h1 h2 h3 h4
  have hz : ∀ t, ∫ s in Set.Ioc 0 t, b s ω ∂lebesgueNNReal = ∫ r in Set.Ioc 0 t, ψ (g * Y r ω) ∂lebesgueNNReal := by
    intro t
    have h5 := (h2 t).symm.trans ((h1 t).trans (h2 0))
    rw [Set.Ioc_self, setIntegral_empty, integral_sub (hψi ω t) (h3 t)] at h5
    linarith
  filter_upwards [PrimitiveTests.unique h3 (hψi ω) hz] with t ht
  rw [h4 t] at ht
  exact ht

/-- For a continuous Lévy process in a Lie group, with a left-invariant metric and its Riemannian
connection, the generator of the local rates at `X_t`, pulled back to the identity by the left
translation by `X_t⁻¹`, has the same deterministic value on a smooth function with compact support,
for almost every `ω` and almost every time. -/
theorem ConvolutionDrift.deterministic (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I G} (hρ : IsLeftInvariantMetric ρ)
    {D : HessianConnection I G} (hD : D.IsRiemannianConnection ρ) {X : ℝ≥0 → Ω → G}
    {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)} (hA : IsLocalDrift D 𝓕 P X A)
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : IsLocalDiffusionRate I 𝓕 P X C) (hX : IsContinuousLeftLevyProcess X 𝓕 P) (f : C^∞⟮I, G; ℝ⟯) (hf : HasCompactSupport f) :
    ∃ d : ℝ, ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, ConvolutionDrift.back (X t ω) (A t ω) (C t ω) f D = d := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hfc : Continuous f := f.contMDiff.continuous
  obtain ⟨K, hK⟩ := hf.exists_bound_of_continuous hfc
  obtain ⟨u, hu, hu1, hu2⟩ := ConvolutionJets.average hX D f hf
  let h : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1)⁻¹
  let ψ : ℕ → G → ℝ := fun n x ↦ (ConvolutionDrift.mean X P f (h n) x - f x) / (h n : ℝ)
  have hψ : ∀ n, Continuous (ψ n) := fun n ↦
    (((ConvolutionDrift.continuous_mean (I := I) hX hfc hK).comp (Continuous.prodMk_right (h n))).sub hfc).div_const _
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense G
  have : Countable S := hSc.to_subtype
  have hall : ∀ᵐ ω ∂P, ∀ (n : ℕ) (g : S), ∀ᵐ t ∂lebesgueNNReal,
      1 / 2 * C t ω (D.hessian (ConvolutionDrift.translate (u n) g) (X t ω)) +
        mvfderiv I (ConvolutionDrift.translate (u n) (g : G)) (X t ω) (A t ω) = ψ n (g * X t ω) :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun g ↦ ConvolutionDrift.ae_drift_eq h𝓕 hA hC hX hfc hK (hu n) (g : G)
  refine ⟨limUnder atTop fun n ↦ ψ n 1, ?_⟩
  filter_upwards [hall] with ω hω
  filter_upwards [ae_all_iff.2 fun n ↦ ae_all_iff.2 (hω n)] with t ht
  -- by continuity in `g` the identity holds at `g = X_t⁻¹`
  have hback : ∀ n, ConvolutionDrift.back (X t ω) (A t ω) (C t ω) (u n) D = ψ n 1 := by
    intro n
    have hext := Continuous.ext_on hSd (ConvolutionDrift.continuous_generator D (u n) (X t ω) (A t ω) (C t ω))
      ((hψ n).comp (continuous_id.mul continuous_const)) fun g hg ↦ ht n ⟨g, hg⟩
    have h1 : ψ n ((X t ω)⁻¹ * X t ω) = ψ n 1 := by rw [inv_mul_cancel]
    exact (ConvolutionDrift.back_eq_generator hρ hD (X t ω) (A t ω) (C t ω) (u n)).trans
      ((add_comm _ _).trans ((congrFun hext (X t ω)⁻¹).trans h1))
  have hlim := ConvolutionDrift.tendsto_back D (X t ω) (A t ω) (C t ω) hu1 hu2
  simp only [hback] at hlim
  exact hlim.limUnder_eq.symm

end Kallenberg.Internal.StochasticGeometry
