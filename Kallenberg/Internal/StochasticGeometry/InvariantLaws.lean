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
public import Kallenberg.Internal.StochasticGeometry.AffineTranslation
public import Kallenberg.Internal.StochasticGeometry.SmoothDiffusion
public import Kallenberg.Internal.StochasticGeometry.MinimalTransition
-- `import all` for the private `J_shift`, `continuous_shift`, `exists_J`, `shift`, `shift_apply`
import all Kallenberg.Internal.StochasticGeometry.MinimalTransition
-- `import all` for the private `martingale_of_bounded`
import all Kallenberg.Internal.StochasticGeometry.KilledContinuity
import Kallenberg.Internal.StochasticGeometry.PositiveRates
import Kallenberg.Internal.StochasticGeometry.InvariantFrame
import Kallenberg.Internal.StochasticGeometry.InvariantMetric

/-! # Auxiliary results: Translation of conditional futures

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InvariantDiffusions`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open ContinuousMap Kallenberg.Internal.StochasticGeometry.DenseJets Kallenberg.Internal.StochasticGeometry.CompactOperator Kallenberg.Internal.StochasticGeometry.SpliceMartingale
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty BoundedContinuousFunction

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace InvariantLaws

section Positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G]
  {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous]

/-- An invariant diffusion tensor `c` whose pullback along a semimartingale is a local diffusion
rate is everywhere nonnegative definite and symmetric. -/
private lemma c_nonneg_and_symm (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → G}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : IsLocalDiffusionRate I 𝓕 P X C)
    (c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hi : IsLeftInvariantTensorField I c)
    (heC : ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, C t ω = c (X t ω)) :
    (∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) ∧
      (∀ x (b b' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
        (∀ u v, b' u v = b v u) → c x b' = c x b) := by
  classical
  have hnonneg := IsLocalDiffusionRate_ae_nonneg h𝓕 hC
  have hgood : ∀ᵐ ω ∂P, (∀ᵐ t ∂lebesgueNNReal, ∀ b : TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ,
        (∀ u, 0 ≤ b u u) → 0 ≤ C t ω b) ∧ (∀ᵐ t ∂lebesgueNNReal, C t ω = c (X t ω)) :=
    hnonneg.and heC
  obtain ⟨ω₀, -, hω₀⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (μ := P) (s := Set.univ)
    (p := fun ω => (∀ᵐ t ∂lebesgueNNReal, ∀ b : TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ,
        (∀ u, 0 ≤ b u u) → 0 ≤ C t ω b) ∧ (∀ᵐ t ∂lebesgueNNReal, C t ω = c (X t ω)))
    (by simp) (by simpa only [Measure.restrict_univ] using hgood)
  have hIoc : lebesgueNNReal (Set.Ioc (0 : ℝ≥0) 1) ≠ 0 := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hω₀ae : ∀ᵐ t ∂lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1),
      (∀ b : TangentSpace I (X t ω₀) →L[ℝ] TangentSpace I (X t ω₀) →L[ℝ] ℝ,
        (∀ u, 0 ≤ b u u) → 0 ≤ C t ω₀ b) ∧ C t ω₀ = c (X t ω₀) :=
    ae_restrict_of_ae (hω₀.1.and hω₀.2)
  obtain ⟨t₀, -, ht₀nonneg, ht₀eq⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIoc hω₀ae
  let x₀ : G := X t₀ ω₀
  have hx₀_nonneg : ∀ b : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ,
      (∀ u, 0 ≤ b u u) → 0 ≤ c x₀ b := by
    intro b hb
    simpa only [x₀, ht₀eq] using ht₀nonneg b hb
  have hx₀_symm : ∀ b b' : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ,
      (∀ u v, b' u v = b v u) → c x₀ b' = c x₀ b := by
    intro b b' hbb'
    have h1 := hC.symm t₀ ω₀ b b' hbb'
    simpa only [ht₀eq] using h1
  refine ⟨?_, ?_⟩
  · intro y b hb
    let g : G := y * x₀⁻¹
    have hgy : g * x₀ = y := by simp [g]
    let L : TangentSpace I x₀ →L[ℝ] TangentSpace I y := mfderiv I I (fun z => g * z) x₀
    let b' : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ :=
      ((L.precomp ℝ).comp (b.comp L))
    have hb' : ∀ u, 0 ≤ b' u u := fun u => hb (L u)
    have h := hi g x₀ b
    rw [hgy] at h
    rw [h]
    exact hx₀_nonneg b' hb'
  · intro y b b' hbb'
    let g : G := y * x₀⁻¹
    have hgy : g * x₀ = y := by simp [g]
    let L : TangentSpace I x₀ →L[ℝ] TangentSpace I y := mfderiv I I (fun z => g * z) x₀
    let B : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ :=
      ((L.precomp ℝ).comp (b.comp L))
    let B' : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ :=
      ((L.precomp ℝ).comp (b'.comp L))
    have hB : ∀ u v, B' u v = B v u := by
      intro u v
      exact hbb' (L u) (L v)
    have h := hi g x₀ b
    have h' := hi g x₀ b'
    rw [hgy] at h h'
    rw [h', h]
    exact hx₀_symm B B' hB

end Positivity

section Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G]

/-- Left multiplication by `g` on the one-point compactification of a Lie group, fixing infinity. -/
private noncomputable def onePointMulLeftHomeo (g : G) : OnePoint G ≃ₜ OnePoint G := by
  letI invLawsIsTopologicalGroup : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact Homeomorph.onePointCongr (Homeomorph.mulLeft g)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G] in
private lemma onePointMulLeftHomeo_apply_coe (g x : G) :
    onePointMulLeftHomeo (I := I) g (x : OnePoint G) = ((g * x : G) : OnePoint G) := by
  let invLawsIsTopologicalGroup : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rfl

omit [FiniteDimensional ℝ E] [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G] in
private lemma onePointMulLeftHomeo_infty (g : G) :
    onePointMulLeftHomeo (I := I) g (OnePoint.infty : OnePoint G) = OnePoint.infty := by
  rfl

/-- Postcomposition of a continuous path with a homeomorphism of `OnePoint G`. -/
private noncomputable def pathMap (e : OnePoint G ≃ₜ OnePoint G) :
    C(ℝ≥0, OnePoint G) → C(ℝ≥0, OnePoint G) :=
  fun p => ⟨e ∘ p, e.continuous.comp p.continuous⟩

omit [Group G] [T2Space G] [SecondCountableTopology G] in
private lemma pathMap_apply (e : OnePoint G ≃ₜ OnePoint G) (p : C(ℝ≥0, OnePoint G)) (t : ℝ≥0) :
    pathMap e p t = e (p t) := rfl

omit [Group G] [T2Space G] [SecondCountableTopology G] in
private lemma pathMap_continuous (e : OnePoint G ≃ₜ OnePoint G) : Continuous (pathMap e) := by
  have h : Continuous (ContinuousMap.comp (⟨e, e.continuous⟩ : C(OnePoint G, OnePoint G)) :
      C(ℝ≥0, OnePoint G) → C(ℝ≥0, OnePoint G)) :=
    ContinuousMap.continuous_postcomp (X := ℝ≥0) (Y := OnePoint G) (Z := OnePoint G) (⟨e, e.continuous⟩)
  convert h using 1
  ext p t
  rfl

omit [Group G] [T2Space G] [SecondCountableTopology G] in
private lemma pathMap_measurable (e : OnePoint G ≃ₜ OnePoint G) : Measurable (pathMap e) :=
  (pathMap_continuous e).measurable

omit [Group G] [T2Space G] [SecondCountableTopology G] in
private lemma pathMap_symm_apply (e : OnePoint G ≃ₜ OnePoint G) (p : C(ℝ≥0, OnePoint G)) :
    pathMap e (pathMap e.symm p) = p := by
  ext t
  simp [pathMap_apply]

omit [Group G] [T2Space G] [SecondCountableTopology G] in
private lemma pathMap_apply_symm (e : OnePoint G ≃ₜ OnePoint G) (p : C(ℝ≥0, OnePoint G)) :
    pathMap e.symm (pathMap e p) = p := by
  ext t
  simp [pathMap_apply]

omit [Group G] [T2Space G] [SecondCountableTopology G] in
/-- Postcomposition with a homeomorphism preserves the induced filtration of the evaluations. -/
private lemma comap_evalFiltration_pathMap_le [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)]
    (e : OnePoint G ≃ₜ OnePoint G) (u : ℝ≥0) :
    (evalFiltration (OnePoint G) u).comap (pathMap e) ≤ evalFiltration (OnePoint G) u := by
  change (⨆ r ≤ u, MeasurableSpace.comap (fun p : C(ℝ≥0, OnePoint G) ↦ p r) inferInstance).comap
    (pathMap e) ≤ _
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun r hr ↦ ?_
  have heq : (fun p : C(ℝ≥0, OnePoint G) ↦ (fun q ↦ q r) (pathMap e p)) =
      e ∘ (fun p : C(ℝ≥0, OnePoint G) ↦ p r) := by
    funext p
    rfl
  refine (MeasurableSpace.comap_le_comap_of_eq_comp e e.continuous.measurable heq).trans ?_
  exact (Kallenberg.Internal.StochasticEquations.comap_eval_le r).trans
    ((evalFiltration (OnePoint G)).mono hr)

/-- Postcomposition with a homeomorphism fixing infinity preserves `IsFellerPath`. -/
private lemma isFellerPath_comp_homeo {S : Type*} [TopologicalSpace S] [T2Space (OnePoint S)]
    (e : OnePoint S ≃ₜ OnePoint S) (he : e OnePoint.infty = OnePoint.infty)
    {p : ℝ≥0 → OnePoint S} (hp : IsFellerPath p) :
    IsFellerPath fun t => e (p t) := by
  have hpre : ∀ y, e y = OnePoint.infty → y = OnePoint.infty := by
    intro y hy
    exact e.injective (hy.trans he.symm)
  refine ⟨hp.isCadlag.continuous_comp e.continuous, ?_⟩
  intro t ht u hu
  have hleft : Function.leftLim (fun s => e (p s)) t = e (Function.leftLim p t) := by
    by_cases ht0 : t = 0
    · subst ht0
      have hbot : IsBot (0 : ℝ≥0) := fun b => (zero_le : (0 : ℝ≥0) ≤ b)
      rw [leftLim_eq_of_isBot (f := fun s => e (p s)) (a := 0) hbot,
        leftLim_eq_of_isBot (f := p) (a := 0) hbot]
    · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
      have invLawsNhdsLT : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
      obtain ⟨l, hl⟩ := hp.isCadlag.tendsto_nhdsLT t
      have hl' : Function.leftLim p t = l := leftLim_eq_of_tendsto hl
      have hcomp : Tendsto (fun s => e (p s)) (𝓝[<] t) (𝓝 (e l)) :=
        (e.continuous.tendsto l).comp hl
      rw [leftLim_eq_of_tendsto hcomp, hl']
  rcases ht with ht | ht
  · have hpt : p t = OnePoint.infty := hpre _ ht
    have hpu : p u = OnePoint.infty := hp.absorbing t (Or.inl hpt) u hu
    change e (p u) = OnePoint.infty
    rw [hpu, he]
  · rw [hleft] at ht
    have hpt : Function.leftLim p t = OnePoint.infty := hpre _ ht
    have hpu : p u = OnePoint.infty := hp.absorbing t (Or.inr hpt) u hu
    change e (p u) = OnePoint.infty
    rw [hpu, he]

/-- The continuous path in `OnePoint G` obtained from `X`, replaced by the constant path at infinity
where the path of `X` fails to be continuous. -/
private noncomputable def cleanedPath {Ω : Type*} (X : ℝ≥0 → Ω → G) (ω : Ω) :
    C(ℝ≥0, OnePoint G) := by
  classical
  exact if h : Continuous fun t => X t ω then
    ⟨fun t => (X t ω : OnePoint G), OnePoint.continuous_coe.comp h⟩
  else
    ContinuousMap.const ℝ≥0 OnePoint.infty

omit [Group G] [T2Space G] [SecondCountableTopology G] in
private lemma cleanedPath_apply_of_continuous {Ω : Type*} {X : ℝ≥0 → Ω → G} {ω : Ω}
    (h : Continuous fun t => X t ω) (t : ℝ≥0) :
    cleanedPath X ω t = (X t ω : OnePoint G) := by
  classical
  simp [cleanedPath, h]

omit [Group G] [T2Space G] [SecondCountableTopology G] in
private lemma cleanedPath_apply_of_not_continuous {Ω : Type*} {X : ℝ≥0 → Ω → G} {ω : Ω}
    (h : ¬ Continuous fun t => X t ω) (t : ℝ≥0) :
    cleanedPath X ω t = OnePoint.infty := by
  classical
  simp [cleanedPath, h]

omit [Group G] [T2Space G] [SecondCountableTopology G] in
private lemma cleanedPath_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → G}
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω) :
    ∀ᵐ ω ∂P, ∀ t, cleanedPath X ω t = (X t ω : OnePoint G) :=
  hcont.mono fun _ hω t => cleanedPath_apply_of_continuous hω t

omit [Group G] [T2Space G] [SecondCountableTopology G] in
private lemma cleanedPath_adapted {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
    {X : ℝ≥0 → Ω → G} (h𝓕 : 𝓕.IsCompleteFor P) [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)]
    (hX : Adapted 𝓕 X) (hcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω) :
    Adapted 𝓕 fun t ω => cleanedPath X ω t := by
  classical
  intro t
  change Measurable[𝓕 t] fun ω => cleanedPath X ω t
  let Cset : Set Ω := {ω | Continuous fun s => X s ω}
  have hCmeas : MeasurableSet[𝓕 t] Cset := by
    have h0 : MeasurableSet[𝓕 t] Csetᶜ := h𝓕.measurableSet_of_null t _ (ae_iff.1 hcont)
    simpa using h0.compl
  have heq : (fun ω => cleanedPath X ω t) =
      fun ω => if ω ∈ Cset then (X t ω : OnePoint G) else OnePoint.infty := by
    funext ω
    by_cases hω : ω ∈ Cset
    · simp only [hω, ite_true]
      exact cleanedPath_apply_of_continuous hω t
    · simp only [hω, ite_false]
      exact cleanedPath_apply_of_not_continuous hω t
  rw [heq]
  exact Measurable.ite hCmeas (OnePoint.continuous_coe.measurable.comp (hX t)) measurable_const

omit [Group G] [SecondCountableTopology G] in
private lemma cleanedPath_measurable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
    {X : ℝ≥0 → Ω → G} (h𝓕 : 𝓕.IsCompleteFor P) [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)]
    [LocallyCompactSpace G] [SecondCountableTopology (OnePoint G)]
    (hX : Adapted 𝓕 X) (hcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω) :
    Measurable (cleanedPath X) := by
  exact ContinuousMap.measurable_iff_eval.2 fun t =>
    ((cleanedPath_adapted h𝓕 hX hcont) t).mono (𝓕.le t) le_rfl

end Paths

section TranslationOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Left translation by `g` as a smooth map `G → G`. -/
private noncomputable abbrev leftMulSmooth (g : G) : C^∞⟮I, G; I, G⟯ :=
  ⟨fun y => g * y, contMDiff_mul_left (I := I) (n := ∞) (a := g)⟩

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The autonomous operator is invariant under left translation by a smooth left-invariant vector
field and a left-invariant tensor field. -/
private lemma op_leftMul {ρ : SmoothRiemannianMetric I G} (hρ : IsLeftInvariantMetric ρ)
    {D : HessianConnection I G} (hD : D.IsRiemannianConnection ρ)
    {a : Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯} (ha : IsLeftInvariantVectorField I a)
    {c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hi : IsLeftInvariantTensorField I c) (g : G) (f : C^∞⟮I, G; ℝ⟯) (x : G) :
    op D a c f (g * x) = op D a c (f.comp (leftMulSmooth g)) x := by
  let φ : C^∞⟮I, G; I, G⟯ := leftMulSmooth g
  have hhess : D.hessian (f.comp φ) x =
      ((mfderiv I I (fun y => g * y) x).precomp ℝ).comp
        ((D.hessian f (g * x)).comp (mfderiv I I (fun y => g * y) x)) := by
    rw [AffineTranslation.affine hρ hD g f x]
    rfl
  have h1 : c (g * x) (D.hessian f (g * x)) = c x (D.hessian (f.comp φ) x) := by
    rw [hhess]
    exact hi g x (D.hessian f (g * x))
  have h2 : mvfderiv I f (g * x) (a (g * x)) = mvfderiv I (f.comp φ) x (a x) := by
    have hcomp := mvfderiv_comp_apply (I := I) (I' := I)
      (f := fun y => g * y) (g := (f : G → ℝ)) x
      (f.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (a x)
    have hsub : ((f : G → ℝ) ∘ (fun y => g * y)) = (f.comp φ : G → ℝ) := rfl
    rw [hsub, ha g x] at hcomp
    exact hcomp.symm
  unfold op
  rw [h1, h2]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- Left translation preserves compact support. -/
private lemma hasCompactSupport_comp_leftMul (g : G) {f : C^∞⟮I, G; ℝ⟯}
    (hf : HasCompactSupport f) :
    HasCompactSupport (f.comp (leftMulSmooth g)) := by
  let invLawsIsTopologicalGroup : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have h : HasCompactSupport ((f : G → ℝ) ∘ (Homeomorph.mulLeft g : G → G)) :=
    hf.comp_homeomorph (Homeomorph.mulLeft g)
  convert h using 2
  funext x
  rfl

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The compensated increment is invariant under left translation of paths and test functions. -/
private lemma inc_leftMul_pathMap {ρ : SmoothRiemannianMetric I G} (hρ : IsLeftInvariantMetric ρ)
    {D : HessianConnection I G} (hD : D.IsRiemannianConnection ρ)
    {a : Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯} (ha : IsLeftInvariantVectorField I a)
    {c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hi : IsLeftInvariantTensorField I c) (g : G) (f : C^∞⟮I, G; ℝ⟯) (t : ℝ≥0)
    (p : C(ℝ≥0, OnePoint G)) :
    inc f (op D a c f) t (pathMap (onePointMulLeftHomeo (I := I) g) p) =
      inc (f.comp (leftMulSmooth g)) (op D a c (f.comp (leftMulSmooth g))) t p := by
  classical
  let e : OnePoint G ≃ₜ OnePoint G := onePointMulLeftHomeo (I := I) g
  let F : C^∞⟮I, G; ℝ⟯ := f.comp (leftMulSmooth g)
  have helim : ∀ y : OnePoint G, (e y).elim 0 f = y.elim 0 F := by
    intro y
    induction y using OnePoint.rec with
    | infty => simp [e, F, onePointMulLeftHomeo_infty]
    | coe x => simp [e, F, onePointMulLeftHomeo_apply_coe]
  have helimop : ∀ y : OnePoint G, (e y).elim 0 (op D a c f) = y.elim 0 (op D a c F) := by
    intro y
    induction y using OnePoint.rec with
    | infty => simp [e, F, onePointMulLeftHomeo_infty]
    | coe x =>
        simp [e, F, onePointMulLeftHomeo_apply_coe, op_leftMul hρ hD ha hi g f x]
  unfold inc
  rw [pathMap_apply, pathMap_apply]
  rw [helim, helim]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  rw [pathMap_apply, helimop]

end TranslationOp

section Quotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)]

/-- The quotient `x⁻¹ y` on `G`, extended to the one-point compactification by `∞` at infinity. -/
private def onePointQuotient (x y : OnePoint G) : OnePoint G :=
  match x, y with
  | some a, some b => some (a⁻¹ * b)
  | _, _ => none

omit [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)] in
private lemma onePointQuotient_coe (a b : G) :
    onePointQuotient (a : OnePoint G) (b : OnePoint G) = ((a⁻¹ * b : G) : OnePoint G) := rfl

omit [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)] in
private lemma onePointQuotient_infty_left (y : OnePoint G) :
    onePointQuotient (OnePoint.infty : OnePoint G) y = OnePoint.infty := by
  cases y using OnePoint.rec <;> rfl

omit [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)] in
private lemma onePointQuotient_infty_right (x : OnePoint G) :
    onePointQuotient x (OnePoint.infty : OnePoint G) = OnePoint.infty := by
  cases x using OnePoint.rec <;> rfl

/-- The inverse of the embedding `G → OnePoint G`, with the default value `1` at infinity. -/
private def coeInv (z : OnePoint G) : G :=
  match z with
  | some x => x
  | none => 1

omit [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)] in
private lemma coeInv_coe (x : G) : coeInv (x : OnePoint G) = x := rfl

omit [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)] in
private lemma coeInv_infty : coeInv (OnePoint.infty : OnePoint G) = 1 := rfl

omit [SecondCountableTopology G] in
private lemma measurable_coeInv :
    Measurable (coeInv (G := G) : OnePoint G → G) := by
  classical
  intro B hB
  let hcoe : MeasurableEmbedding ((↑) : G → OnePoint G) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hset : (coeInv (G := G) : OnePoint G → G) ⁻¹' B =
      ((↑) : G → OnePoint G) '' B ∪
        (if (1 : G) ∈ B then ({OnePoint.infty} : Set (OnePoint G)) else ∅) := by
    ext z
    cases z using OnePoint.rec with
    | infty =>
        by_cases h1 : (1 : G) ∈ B <;> simp [coeInv, h1]
    | coe x =>
        simp [coeInv, hcoe.injective.eq_iff]
  rw [hset]
  refine (hcoe.measurableSet_image' hB).union ?_
  by_cases h1 : (1 : G) ∈ B <;> simp [h1]

private lemma measurable_onePointQuotient [IsTopologicalGroup G] :
    Measurable fun p : OnePoint G × OnePoint G => onePointQuotient p.1 p.2 := by
  classical
  let H : OnePoint G × OnePoint G → OnePoint G := fun p =>
    if p.1 = OnePoint.infty ∨ p.2 = OnePoint.infty then OnePoint.infty
    else ((((↑) : G → OnePoint G) ((coeInv p.1)⁻¹ * coeInv p.2)))
  have hH : Measurable H := by
    have hcond : MeasurableSet {p : OnePoint G × OnePoint G |
        p.1 = OnePoint.infty ∨ p.2 = OnePoint.infty} := by
      have h1 : MeasurableSet {p : OnePoint G × OnePoint G | p.1 = OnePoint.infty} :=
        measurable_fst (measurableSet_singleton _)
      have h2 : MeasurableSet {p : OnePoint G × OnePoint G | p.2 = OnePoint.infty} :=
        measurable_snd (measurableSet_singleton _)
      exact h1.union h2
    have helse : Measurable fun p : OnePoint G × OnePoint G =>
        ((((↑) : G → OnePoint G) ((coeInv p.1)⁻¹ * coeInv p.2))) := by
      have hprod : Measurable fun p : OnePoint G × OnePoint G =>
          (coeInv p.1, coeInv p.2) := (measurable_coeInv.comp measurable_fst).prodMk
            (measurable_coeInv.comp measurable_snd)
      have hmul : Measurable fun p : OnePoint G × OnePoint G =>
          ((coeInv p.1)⁻¹ * coeInv p.2 : G) :=
        (continuous_fst.inv.mul continuous_snd).measurable.comp hprod
      exact OnePoint.continuous_coe.measurable.comp hmul
    exact Measurable.ite hcond measurable_const helse
  have hEq : (fun p : OnePoint G × OnePoint G => onePointQuotient p.1 p.2) = H := by
    funext p
    rcases p with ⟨x, y⟩
    cases x using OnePoint.rec with
    | infty =>
        cases y using OnePoint.rec with
        | infty =>
            dsimp only [H]
            rw [ite_eq_left (Or.inl rfl)]
            rfl
        | coe b =>
            dsimp only [H]
            rw [ite_eq_left (Or.inl rfl)]
            rfl
    | coe a =>
        cases y using OnePoint.rec with
        | infty =>
            dsimp only [H]
            rw [ite_eq_left (Or.inr rfl)]
            rfl
        | coe b =>
            have hnot : ¬ ((a : OnePoint G) = OnePoint.infty ∨ (b : OnePoint G) = OnePoint.infty) := by
              simp [OnePoint.coe_ne_infty]
            dsimp only [H]
            rw [ite_eq_right hnot]
            rfl
  rw [hEq]
  exact hH

end Quotient

section MartingaleBounded

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A criterion for martingales by set integrals on past events. -/
private lemma martingale_of_setIntegral_eq {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {𝓕 : Filtration ℝ≥0 m} {f : ℝ≥0 → Ω → ℝ}
    (hf : StronglyAdapted 𝓕 f) (hint : ∀ t, Integrable (f t) μ)
    (h : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
      ∫ ω in A, f t ω ∂μ = ∫ ω in A, f s ω ∂μ) :
    Martingale f 𝓕 μ := by
  refine ⟨hf, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hint t)
    (fun A _ _ ↦ (hint s).integrableOn) ?_ (hf s).aestronglyMeasurable).symm
  intro A hA _
  exact (h s t hst A hA).symm

end MartingaleBounded

section CleanedMartingale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)]

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)] in
/-- For a compactly supported smooth test function, the compensated increment along the cleaned
continuous path is a martingale. -/
private lemma J_cleanedPath_martingale (h𝓕 : 𝓕.IsCompleteFor P)
    {D : HessianConnection I G} {X : ℝ≥0 → Ω → G}
    {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)}
    (hA : IsLocalDrift D 𝓕 P X A)
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : IsLocalDiffusionRate I 𝓕 P X C)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯)
    (c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hc : IsSmoothTensorField I c)
    (he : ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A t ω = a (X t ω) ∧ C t ω = c (X t ω))
    {f : C^∞⟮I, G; ℝ⟯} (hf : HasCompactSupport f) :
    ∃ Fb Gb : OnePoint G →ᵇ ℝ, inc f (op D a c f) = J Fb Gb ∧
      Martingale (fun t ω ↦ J Fb Gb t (cleanedPath X ω)) 𝓕 P := by
  classical
  obtain ⟨Fb, Gb, -, -, hFG⟩ := MinimalTransition.exists_J D a hc f hf
  refine ⟨Fb, Gb, hFG, ?_⟩
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ f (X t ω) -
    ∫ s in Set.Ioc 0 t, (1 / 2 * C s ω (D.hessian f (X s ω)) + mvfderiv I f (X s ω) (A s ω)) ∂lebesgueNNReal
  have hRate : IsRateMartingaleProblemSolution D 𝓕 P X A C :=
    (isLocalDrift_and_isLocalDiffusionRate_iff h𝓕).1 ⟨hA, hC⟩
  have hL : IsContinuousLocalMartingale 𝓕 P L := hRate.isContinuousLocalMartingale f
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ J Fb Gb t (cleanedPath X ω)
  have hMess : Indistinguishable P (fun t ω ↦ L t ω - L 0 ω) M := by
    filter_upwards [hA.isManifoldSemimartingale.continuous, he] with ω hωc hωhe
    intro t
    have hY : ∀ s, cleanedPath X ω s = (X s ω : OnePoint G) :=
      fun s ↦ cleanedPath_apply_of_continuous hωc s
    have hint : ∫ s in Set.Ioc 0 t, (1 / 2 * C s ω (D.hessian f (X s ω)) +
          mvfderiv I f (X s ω) (A s ω)) ∂lebesgueNNReal =
        ∫ s in Set.Ioc 0 t, op D a c f (X s ω) ∂lebesgueNNReal := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hωhe] with s hs
      rw [hs.1, hs.2]
      simp [op]
    have hinc : M t ω = inc f (op D a c f) t (cleanedPath X ω) := by
      exact (congrFun (congrFun hFG t) (cleanedPath X ω)).symm
    have hMval : M t ω = f (X t ω) - f (X 0 ω) -
        ∫ s in Set.Ioc 0 t, op D a c f (X s ω) ∂lebesgueNNReal := by
      rw [hinc, inc]
      simp [hY]
    have hL0 : L 0 ω = f (X 0 ω) := by
      simp [L]
    change L t ω - L 0 ω = M t ω
    rw [hMval, hL0]
    unfold L
    rw [hint]
    ring
  have hMlocal : IsContinuousLocalMartingale 𝓕 P M :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕
      (Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub_initial hL) hMess
  have hbound : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ ω, ∀ t ≤ T, |M t ω| ≤ C := by
    intro T
    refine ⟨2 * ‖Fb‖ + ‖Gb‖ * T, fun ω t ht ↦ ?_⟩
    have h1 := norm_J_le Fb Gb t (cleanedPath X ω)
    have h2 : ‖Gb‖ * t ≤ ‖Gb‖ * T := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    calc
      |M t ω| = ‖M t ω‖ := (Real.norm_eq_abs _).symm
      _ = ‖J Fb Gb t (cleanedPath X ω)‖ := rfl
      _ ≤ 2 * ‖Fb‖ + ‖Gb‖ * t := h1
      _ ≤ 2 * ‖Fb‖ + ‖Gb‖ * T := by linarith
  exact Kallenberg.Internal.StochasticGeometry.KilledContinuity.martingale_of_bounded h𝓕 hMlocal hbound

end CleanedMartingale

section TranslationLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)]

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- Left translation of the paths maps the canonical solution from `x` to the canonical solution
from `g x`. -/
private lemma canonical_translation {ρ : SmoothRiemannianMetric I G} (hρ : IsLeftInvariantMetric ρ)
    {D : HessianConnection I G} (hD : D.IsRiemannianConnection ρ)
    {a : Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯} (ha : IsLeftInvariantVectorField I a)
    {c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsSmoothTensorField I c) (hi : IsLeftInvariantTensorField I c)
    (k : Kernel (OnePoint G) C(ℝ≥0, OnePoint G)) (hk : IsMarkovKernel k)
    (hkfull : ∀ z, Full D a c (evalFiltration (OnePoint G)) (k z) id ∧ ∀ᵐ p ∂k z, p 0 = z)
    (hkuniq : ∀ μ : Measure (OnePoint G), IsProbabilityMeasure μ →
      ∀ Q : Measure C(ℝ≥0, OnePoint G), IsProbabilityMeasure Q →
        ((Full D a c (evalFiltration (OnePoint G)) Q id ∧ Q.map (fun p ↦ p 0) = μ) ↔ Q = μ.bind k))
    (g x : G) :
    k ((g * x : G) : OnePoint G) =
      (k (x : OnePoint G)).map (pathMap (onePointMulLeftHomeo (I := I) g)) := by
  classical
  let invLawsLocallyCompactG : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  let e : OnePoint G ≃ₜ OnePoint G := onePointMulLeftHomeo (I := I) g
  let Q : Measure C(ℝ≥0, OnePoint G) := k (x : OnePoint G)
  let Q' : Measure C(ℝ≥0, OnePoint G) := Q.map (pathMap e)
  have hQprob : IsProbabilityMeasure Q := hk.isProbabilityMeasure _
  have hQ'prob : IsProbabilityMeasure Q' :=
    (Measure.isProbabilityMeasure_map_iff (pathMap_measurable e).aemeasurable).2 hQprob
  have hQfull : Full D a c (evalFiltration (OnePoint G)) Q id := (hkfull (x : OnePoint G)).1
  have hQ0 : ∀ᵐ p ∂Q, p 0 = (x : OnePoint G) := (hkfull (x : OnePoint G)).2
  have hQ'full : Full D a c (evalFiltration (OnePoint G)) Q' id := by
    refine ⟨?_, ?_, ?_⟩
    · intro t
      exact measurable_iff_comap_le.2 (Kallenberg.Internal.StochasticEquations.comap_eval_le t)
    · refine (ae_map_iff (pathMap_measurable e).aemeasurable
        (KilledTests.measurableSet_isFellerPath I)).2 ?_
      exact hQfull.2.1.mono fun p hp =>
        isFellerPath_comp_homeo e (onePointMulLeftHomeo_infty (I := I) g) hp
    · intro f hf
      obtain ⟨Fb, Gb, -, -, hFG⟩ := MinimalTransition.exists_J D a hc f hf
      let Ftest : C^∞⟮I, G; ℝ⟯ := f.comp (leftMulSmooth g)
      have hFtest : HasCompactSupport Ftest := hasCompactSupport_comp_leftMul g hf
      obtain ⟨Fb', Gb', -, -, hFG'⟩ := MinimalTransition.exists_J D a hc Ftest hFtest
      have hQF' : Martingale (J Fb' Gb') (evalFiltration (OnePoint G)) Q := by
        have h := hQfull.2.2 Ftest hFtest
        rw [hFG'] at h
        exact h
      have hJtrans : ∀ (t : ℝ≥0) (p : C(ℝ≥0, OnePoint G)),
          J Fb Gb t (pathMap e p) = J Fb' Gb' t p := by
        intro t p
        have h1 : J Fb Gb t (pathMap e p) = inc f (op D a c f) t (pathMap e p) :=
          (congrFun (congrFun hFG t) (pathMap e p)).symm
        have h2 : inc f (op D a c f) t (pathMap e p) =
            inc Ftest (op D a c Ftest) t p :=
          inc_leftMul_pathMap hρ hD ha hi g f t p
        have h3 : inc Ftest (op D a c Ftest) t p = J Fb' Gb' t p :=
          congrFun (congrFun hFG' t) p
        exact h1.trans (h2.trans h3)
      have hJmart : Martingale (J Fb Gb) (evalFiltration (OnePoint G)) Q' := by
        refine martingale_of_setIntegral_eq (stronglyAdapted_J Fb Gb) ?_ ?_
        · intro t
          have hmeas : AEStronglyMeasurable (J Fb Gb t) Q' :=
            ((stronglyAdapted_J Fb Gb t).mono ((evalFiltration (OnePoint G)).le t)).aestronglyMeasurable
          refine Integrable.of_bound hmeas (2 * ‖Fb‖ + ‖Gb‖ * t) (.of_forall fun p ↦ ?_)
          have h := norm_J_le Fb Gb t p
          simpa only [Real.norm_eq_abs] using h
        · intro u v huv B hB
          let B' : Set C(ℝ≥0, OnePoint G) := (pathMap e) ⁻¹' B
          have hBm : MeasurableSet B := (evalFiltration (OnePoint G)).le u B hB
          have hB' : MeasurableSet[evalFiltration (OnePoint G) u] B' :=
            comap_evalFiltration_pathMap_le e u _ ⟨B, hB, rfl⟩
          have hBm' : MeasurableSet B' := (evalFiltration (OnePoint G)).le u B' hB' 
          have hmeasV : AEStronglyMeasurable (J Fb Gb v) Q' :=
            ((stronglyAdapted_J Fb Gb v).mono ((evalFiltration (OnePoint G)).le v)).aestronglyMeasurable
          have hmeasU : AEStronglyMeasurable (J Fb Gb u) Q' :=
            ((stronglyAdapted_J Fb Gb u).mono ((evalFiltration (OnePoint G)).le u)).aestronglyMeasurable
          calc
            ∫ p in B, J Fb Gb v p ∂Q' =
                ∫ p in B', J Fb Gb v (pathMap e p) ∂Q := by
              exact setIntegral_map hBm hmeasV (pathMap_measurable e).aemeasurable
            _ = ∫ p in B', J Fb' Gb' v p ∂Q := by
              refine setIntegral_congr_fun hBm' fun p _ ↦ hJtrans v p
            _ = ∫ p in B', J Fb' Gb' u p ∂Q := (hQF'.setIntegral_eq huv hB').symm
            _ = ∫ p in B', J Fb Gb u (pathMap e p) ∂Q := by
              refine (setIntegral_congr_fun hBm' fun p _ ↦ hJtrans u p).symm
            _ = ∫ p in B, J Fb Gb u p ∂Q' := by
              exact (setIntegral_map hBm hmeasU (pathMap_measurable e).aemeasurable).symm
      simpa only [hFG, id_eq] using hJmart
  have hQ'0 : Q'.map (fun p ↦ p 0) =
      Measure.dirac ((g * x : G) : OnePoint G) := by
    have h0Q : Q.map (fun p ↦ p 0) = Measure.dirac (x : OnePoint G) := by
      rw [Measure.map_congr hQ0, Measure.map_const, measure_univ, one_smul]
    calc
      Q'.map (fun p ↦ p 0) = Q.map ((fun p ↦ p 0) ∘ pathMap e) := by
        dsimp only [Q']
        rw [Measure.map_map (measurable_eval 0) (pathMap_measurable e)]
      _ = Q.map (e ∘ (fun p ↦ p 0)) := by rfl
      _ = (Q.map (fun p ↦ p 0)).map e := by
        exact (Measure.map_map e.continuous.measurable (measurable_eval 0)).symm
      _ = Measure.dirac (e (x : OnePoint G)) := by
        rw [h0Q, Measure.map_dirac' e.continuous.measurable]
      _ = Measure.dirac ((g * x : G) : OnePoint G) := by
        rw [onePointMulLeftHomeo_apply_coe]
  have hk0 : (k ((g * x : G) : OnePoint G)).map (fun p ↦ p 0) =
      Measure.dirac ((g * x : G) : OnePoint G) := by
    have h0 := (hkfull ((g * x : G) : OnePoint G)).2
    rw [Measure.map_congr h0, Measure.map_const, measure_univ, one_smul]
  let μ : Measure (OnePoint G) := Measure.dirac ((g * x : G) : OnePoint G)
  have hμ : IsProbabilityMeasure μ := by infer_instance
  have hkprob : IsProbabilityMeasure (k ((g * x : G) : OnePoint G)) :=
    hk.isProbabilityMeasure _
  have h1 : k ((g * x : G) : OnePoint G) = μ.bind k :=
    (hkuniq μ hμ (k ((g * x : G) : OnePoint G)) hkprob).1
      ⟨(hkfull ((g * x : G) : OnePoint G)).1, hk0⟩
  have h2 : Q' = μ.bind k :=
    (hkuniq μ hμ Q' hQ'prob).1 ⟨hQ'full, hQ'0⟩
  exact h1.trans h2.symm

end TranslationLaw

section ShiftedLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)]

omit [Group G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)] in
private lemma isFellerPath_cleanedPath {Ω : Type*} (X : ℝ≥0 → Ω → G) (ω : Ω)
    [T2Space (OnePoint G)] :
    IsFellerPath (cleanedPath X ω) := by
  classical
  by_cases h : Continuous fun t => X t ω
  · have hcont : Continuous fun t => cleanedPath X ω t := by
      have heq : (fun t => cleanedPath X ω t) = fun t => (X t ω : OnePoint G) := by
        funext t
        exact cleanedPath_apply_of_continuous h t
      rw [heq]
      exact OnePoint.continuous_coe.comp h
    refine ⟨hcont.isCadlag, ?_⟩
    intro t ht u hu
    have hnever : cleanedPath X ω t ≠ OnePoint.infty := by
      rw [cleanedPath_apply_of_continuous h t]
      exact OnePoint.coe_ne_infty _
    rcases ht with ht | ht
    · exact absurd ht hnever
    · have hleft : Function.leftLim (cleanedPath X ω) t = cleanedPath X ω t :=
        hcont.continuousAt.continuousWithinAt.leftLim_eq
      rw [hleft] at ht
      exact absurd ht hnever
  · have hconst : (fun t => cleanedPath X ω t) = fun _ => OnePoint.infty := by
      funext t
      exact cleanedPath_apply_of_not_continuous h t
    change IsFellerPath (fun t => cleanedPath X ω t)
    rw [hconst]
    exact ⟨continuous_const.isCadlag, fun t _ u _ => rfl⟩

omit [Group G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)] in
private lemma isFellerPath_shift_cleanedPath {Ω : Type*} (X : ℝ≥0 → Ω → G) (s : ℝ≥0) (ω : Ω)
    [T2Space (OnePoint G)] :
    IsFellerPath fun t => MinimalTransition.shift s (cleanedPath X ω) t := by
  have h := (isFellerPath_cleanedPath X ω).shiftPath s
  convert h using 1
  funext t
  rfl

omit [Group G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma comap_evalFiltration_shift_le {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → G}
    (hYad : Adapted 𝓕 fun t ω => cleanedPath X ω t) (s u : ℝ≥0) :
    (evalFiltration (OnePoint G) u).comap
      (fun ω => MinimalTransition.shift s (cleanedPath X ω)) ≤ 𝓕 (s + u) := by
  change (⨆ r ≤ u, MeasurableSpace.comap (fun p : C(ℝ≥0, OnePoint G) ↦ p r) inferInstance).comap
    (fun ω => MinimalTransition.shift s (cleanedPath X ω)) ≤ 𝓕 (s + u)
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun r hr ↦ ?_
  have hmeas : Measurable[𝓕 (s + u)] (fun ω => MinimalTransition.shift s (cleanedPath X ω) r) := by
    have heq : (fun ω => MinimalTransition.shift s (cleanedPath X ω) r) =
        fun ω => cleanedPath X ω (r + s) := by
      funext ω
      exact MinimalTransition.shift_apply s r (cleanedPath X ω)
    rw [heq]
    have hle : r + s ≤ s + u := by
      calc r + s ≤ u + s := add_le_add_left hr s
        _ = s + u := add_comm u s
    exact (hYad (r + s)).mono (𝓕.mono hle) le_rfl
  exact hmeas.comap_le

/-- The path shifted at time `s`, obtained from the cleaned path of `X`. -/
private noncomputable def shiftedPath {Ω : Type*} (s : ℝ≥0) (X : ℝ≥0 → Ω → G) (ω : Ω) :
    C(ℝ≥0, OnePoint G) :=
  MinimalTransition.shift s (cleanedPath X ω)

/-- The normalized restriction to a positive past event of the shifted cleaned path solves the
martingale problem on the path space. -/
private lemma full_restrict_shift {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [T2Space (OnePoint G)]
    {D : HessianConnection I G} {X : ℝ≥0 → Ω → G}
    {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)}
    (hA : IsLocalDrift D 𝓕 P X A)
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : IsLocalDiffusionRate I 𝓕 P X C)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯)
    (c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hc : IsSmoothTensorField I c)
    (he : ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A t ω = a (X t ω) ∧ C t ω = c (X t ω))
    (s : ℝ≥0) {Aev : Set Ω} (hAev : MeasurableSet[𝓕 s] Aev) (hApos : P Aev ≠ 0) :
    IsProbabilityMeasure (((P Aev)⁻¹ • P.restrict Aev).map (fun ω => shiftedPath s X ω)) ∧
      Full D a c (evalFiltration (OnePoint G))
        (((P Aev)⁻¹ • P.restrict Aev).map (fun ω => shiftedPath s X ω)) id := by
  classical
  let invLawsLC : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  let invLawsSC : SecondCountableTopology (OnePoint G) :=
    Kallenberg.Internal.Measure.secondCountableTopology_onePoint G
  let Ys : Ω → C(ℝ≥0, OnePoint G) := fun ω => shiftedPath s X ω
  let Ps : Measure Ω := (P Aev)⁻¹ • P.restrict Aev
  let Qs : Measure C(ℝ≥0, OnePoint G) := Ps.map Ys
  have hPsprob : IsProbabilityMeasure Ps :=
    ⟨by simp [Ps, ENNReal.inv_mul_cancel hApos (measure_ne_top P Aev)]⟩
  have hXad : Adapted 𝓕 X := Kallenberg.Internal.StochasticGeometry.IsManifoldSemimartingale_adapted hA.isManifoldSemimartingale
  have hXcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω :=
    hA.isManifoldSemimartingale.continuous
  have hYad : Adapted 𝓕 fun t ω => cleanedPath X ω t :=
    cleanedPath_adapted h𝓕 hXad hXcont
  have hYm : Measurable Ys := by
    dsimp only [Ys, shiftedPath]
    exact (MinimalTransition.continuous_shift s).measurable.comp
      (cleanedPath_measurable h𝓕 hXad hXcont)
  have hQprob : IsProbabilityMeasure Qs :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 hPsprob
  refine ⟨hQprob, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact measurable_iff_comap_le.2 (Kallenberg.Internal.StochasticEquations.comap_eval_le t)
  · refine (ae_map_iff hYm.aemeasurable (KilledTests.measurableSet_isFellerPath I)).2 ?_
    exact .of_forall fun ω => by
      dsimp only [Ys, shiftedPath]
      exact isFellerPath_shift_cleanedPath X s ω
  · intro f hf
    obtain ⟨Fb, Gb, hFG, hMmart⟩ := J_cleanedPath_martingale h𝓕 hA hC a c hc he hf
    have hStrong : StronglyAdapted (evalFiltration (OnePoint G))
        (fun (t : ℝ≥0) (p : C(ℝ≥0, OnePoint G)) => inc f (op D a c f) t p) := by
      simpa only [hFG] using stronglyAdapted_J Fb Gb
    have hinc_shift (w : ℝ≥0) : ∀ ω,
        inc f (op D a c f) w (Ys ω) =
          J Fb Gb (s + w) (cleanedPath X ω) - J Fb Gb s (cleanedPath X ω) := by
      intro ω
      have h1 : inc f (op D a c f) w (Ys ω) = J Fb Gb w (Ys ω) :=
        congrFun (congrFun hFG w) (Ys ω)
      rw [h1]
      have hshift := MinimalTransition.J_shift Fb Gb s w (cleanedPath X ω)
      dsimp only [Ys, shiftedPath]
      rw [hshift, add_comm w s]
    have hIntW (w : ℝ≥0) : Integrable (fun ω => inc f (op D a c f) w (Ys ω)) P := by
      have hsub : Integrable (fun ω =>
          J Fb Gb (s + w) (cleanedPath X ω) - J Fb Gb s (cleanedPath X ω)) P :=
        (hMmart.integrable (s + w)).sub (hMmart.integrable s)
      exact hsub.congr (.of_forall fun ω => (hinc_shift w ω).symm)
    refine martingale_of_setIntegral_eq hStrong ?_ ?_
    · intro t
      have hmeas : AEStronglyMeasurable (fun p : C(ℝ≥0, OnePoint G) =>
          inc f (op D a c f) t p) Qs :=
        ((hStrong t).mono ((evalFiltration (OnePoint G)).le t)).aestronglyMeasurable
      refine Integrable.of_bound hmeas (2 * ‖Fb‖ + ‖Gb‖ * t) (.of_forall fun p => ?_)
      have h1 : inc f (op D a c f) t (id p) = J Fb Gb t p := by
        simpa only [id_eq] using congrFun (congrFun hFG t) p
      rw [h1, Real.norm_eq_abs]
      exact norm_J_le Fb Gb t p
    · intro u v huv B hB
      let B' : Set Ω := Ys ⁻¹' B
      have hBm : MeasurableSet B := (evalFiltration (OnePoint G)).le u B hB
      have hB' : MeasurableSet[𝓕 (s + u)] B' :=
        (comap_evalFiltration_shift_le hYad s u) _ ⟨B, hB, rfl⟩
      have hB'm : MeasurableSet B' := (𝓕.le (s + u)) B' hB'
      have hsetint (w : ℝ≥0) :
          ∫ p in B, inc f (op D a c f) w p ∂Qs =
            ((P Aev)⁻¹).toReal * ∫ ω in Aev ∩ B', inc f (op D a c f) w (Ys ω) ∂P := by
        have hmeasW : AEStronglyMeasurable (fun p : C(ℝ≥0, OnePoint G) =>
            inc f (op D a c f) w p) Qs :=
          ((hStrong w).mono ((evalFiltration (OnePoint G)).le w)).aestronglyMeasurable
        calc
          ∫ p in B, inc f (op D a c f) w p ∂Qs =
              ∫ ω in B', inc f (op D a c f) w (Ys ω) ∂Ps := by
            dsimp only [Qs]
            exact setIntegral_map hBm hmeasW hYm.aemeasurable
          _ = ((P Aev)⁻¹).toReal * ∫ ω in B', inc f (op D a c f) w (Ys ω) ∂(P.restrict Aev) := by
            dsimp only [Ps]
            rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul]
          _ = ((P Aev)⁻¹).toReal * ∫ ω in Aev ∩ B', inc f (op D a c f) w (Ys ω) ∂P := by
            congr 1
            rw [Measure.restrict_restrict hB'm, Set.inter_comm]
      have hCmeas : MeasurableSet[𝓕 (s + u)] (Aev ∩ B') := by
        have hAev' : MeasurableSet[𝓕 (s + u)] Aev :=
          (𝓕.mono (show s ≤ s + u from le_add_right le_rfl)) Aev hAev
        exact hAev'.inter hB'
      have hCmeasAmb : MeasurableSet (Aev ∩ B') := (𝓕.le (s + u)) _ hCmeas
      have hzero : ∫ ω in Aev ∩ B',
          (inc f (op D a c f) v (Ys ω) - inc f (op D a c f) u (Ys ω)) ∂P = 0 := by
        have hdiff_fun : (fun ω => inc f (op D a c f) v (Ys ω) -
            inc f (op D a c f) u (Ys ω)) =
            fun ω => J Fb Gb (s + v) (cleanedPath X ω) -
              J Fb Gb (s + u) (cleanedPath X ω) := by
          funext ω
          rw [hinc_shift v ω, hinc_shift u ω]
          ring
        rw [hdiff_fun]
        have huv' : s + u ≤ s + v := by
          calc s + u = u + s := add_comm s u
            _ ≤ v + s := add_le_add_left huv s
            _ = s + v := add_comm v s
        have hEq := hMmart.setIntegral_eq huv' hCmeas
        rw [integral_sub (hMmart.integrable (s + v)).integrableOn
          (hMmart.integrable (s + u)).integrableOn, hEq, sub_self]
      have hIntEq : ∫ ω in Aev ∩ B', inc f (op D a c f) v (Ys ω) ∂P =
          ∫ ω in Aev ∩ B', inc f (op D a c f) u (Ys ω) ∂P := by
        have hsub := hzero
        rw [integral_sub (hIntW v).integrableOn (hIntW u).integrableOn] at hsub
        linarith
      change ∫ p in B, inc f (op D a c f) v p ∂Qs =
        ∫ p in B, inc f (op D a c f) u p ∂Qs
      rw [hsetint v, hsetint u, hIntEq]

end ShiftedLaw

section QuotientLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)]

omit [Group G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)] in
private lemma shiftedPath_zero {Ω : Type*} {X : ℝ≥0 → Ω → G} {ω : Ω} (s : ℝ≥0)
    (hcont : Continuous fun t => X t ω) :
    shiftedPath s X ω 0 = (X s ω : OnePoint G) := by
  dsimp only [shiftedPath]
  rw [MinimalTransition.shift_apply, zero_add, cleanedPath_apply_of_continuous hcont]

omit [Group G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)] in
private lemma shiftedPath_apply {Ω : Type*} {X : ℝ≥0 → Ω → G} {ω : Ω} (s h : ℝ≥0)
    (hcont : Continuous fun t => X t ω) :
    shiftedPath s X ω h = (X (s + h) ω : OnePoint G) := by
  dsimp only [shiftedPath]
  rw [MinimalTransition.shift_apply, add_comm h s, cleanedPath_apply_of_continuous hcont]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (OnePoint G)] [BorelSpace (OnePoint G)] in
private lemma onePointQuotient_eq_mulLeftHomeo (a : G) (y : OnePoint G) :
    onePointQuotient (a : OnePoint G) y = onePointMulLeftHomeo (I := I) a⁻¹ y := by
  cases y using OnePoint.rec with
  | infty =>
      rw [onePointQuotient_infty_right, onePointMulLeftHomeo_infty]
  | coe b =>
      rw [onePointQuotient_coe, onePointMulLeftHomeo_apply_coe]

/-- For a positive event in the past at time `s`, the enlarged filtration gives the identity-start
law to the quotient `X_s⁻¹ X_{s+h}`. -/
private lemma increments_law {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [T2Space (OnePoint G)]
    {ρ : SmoothRiemannianMetric I G} (hρ : IsLeftInvariantMetric ρ)
    {D : HessianConnection I G} (hD : D.IsRiemannianConnection ρ)
    {X : ℝ≥0 → Ω → G} {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)}
    (hA : IsLocalDrift D 𝓕 P X A)
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : IsLocalDiffusionRate I 𝓕 P X C)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯)
    (c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hc : IsSmoothTensorField I c) (hi : IsLeftInvariantTensorField I c)
    (ha : IsLeftInvariantVectorField I a)
    (he : ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A t ω = a (X t ω) ∧ C t ω = c (X t ω))
    (k : Kernel (OnePoint G) C(ℝ≥0, OnePoint G)) (hk : IsMarkovKernel k)
    (hkfull : ∀ z, Full D a c (evalFiltration (OnePoint G)) (k z) id ∧ ∀ᵐ p ∂k z, p 0 = z)
    (hkuniq : ∀ μ : Measure (OnePoint G), IsProbabilityMeasure μ →
      ∀ Q : Measure C(ℝ≥0, OnePoint G), IsProbabilityMeasure Q →
        ((Full D a c (evalFiltration (OnePoint G)) Q id ∧ Q.map (fun p ↦ p 0) = μ) ↔ Q = μ.bind k))
    (s h : ℝ≥0) {Aev : Set Ω} (hAev : MeasurableSet[𝓕 s] Aev) (hApos : P Aev ≠ 0)
    {B : Set G} (hB : MeasurableSet B) :
    P (Aev ∩ {ω | (X s ω)⁻¹ * X (s + h) ω ∈ B}) =
      P Aev * ((k ((1 : G) : OnePoint G)).map (fun p ↦ p h)
        (((↑) : G → OnePoint G) '' B)) := by
  classical
  let invLawsTopologicalGroup : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let invLawsLC : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  let invLawsSC : SecondCountableTopology (OnePoint G) :=
    Kallenberg.Internal.Measure.secondCountableTopology_onePoint G
  let hCoe : MeasurableEmbedding ((↑) : G → OnePoint G) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  let target : Set (OnePoint G) := ((↑) : G → OnePoint G) '' B
  have htarget : MeasurableSet target := hCoe.measurableSet_image' hB
  let Ys : Ω → C(ℝ≥0, OnePoint G) := fun ω => shiftedPath s X ω
  let Ps : Measure Ω := (P Aev)⁻¹ • P.restrict Aev
  let Qs : Measure C(ℝ≥0, OnePoint G) := Ps.map Ys
  have hXad : Adapted 𝓕 X := Kallenberg.Internal.StochasticGeometry.IsManifoldSemimartingale_adapted hA.isManifoldSemimartingale
  have hXcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω := hA.isManifoldSemimartingale.continuous
  have hYm : Measurable Ys := by
    dsimp only [Ys, shiftedPath]
    exact (MinimalTransition.continuous_shift s).measurable.comp
      (cleanedPath_measurable h𝓕 hXad hXcont)
  have hFull := full_restrict_shift h𝓕 hA hC a c hc he s hAev hApos
  have hQprob : IsProbabilityMeasure Qs := hFull.1
  have hQfull : Full D a c (evalFiltration (OnePoint G)) Qs id := hFull.2
  let ν : Measure (OnePoint G) := Qs.map (fun p => p 0)
  have hνprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_eval 0).aemeasurable).2 hQprob
  have hQbind : Qs = ν.bind k :=
    (hkuniq ν hνprob Qs hQprob).1 ⟨hQfull, rfl⟩
  let E : Set C(ℝ≥0, OnePoint G) := {p | onePointQuotient (p 0) (p h) ∈ target}
  have hEmap : Measurable fun p : C(ℝ≥0, OnePoint G) => onePointQuotient (p 0) (p h) :=
    measurable_onePointQuotient.comp ((measurable_eval 0).prodMk (measurable_eval h))
  have hE : MeasurableSet E := by
    dsimp only [E]
    exact hEmap htarget
  have hνinfty : ν {OnePoint.infty} = 0 := by
    have hYs0 : ∀ᵐ ω ∂Ps, (Ys ω) 0 ≠ OnePoint.infty := by
      refine Measure.ae_smul_measure ?_ _
      refine ae_restrict_of_ae ?_
      filter_upwards [hXcont] with ω hω
      rw [show Ys ω 0 = (X s ω : OnePoint G) from shiftedPath_zero s hω]
      exact OnePoint.coe_ne_infty _
    dsimp only [ν]
    rw [Measure.map_apply (measurable_eval 0) (measurableSet_singleton _)]
    have hset0 : MeasurableSet {p : C(ℝ≥0, OnePoint G) | p 0 = OnePoint.infty} :=
      measurable_eval 0 (measurableSet_singleton _)
    -- Qs = Ps.map Ys
    change Qs {p | p 0 = OnePoint.infty} = 0
    dsimp only [Qs]
    rw [Measure.map_apply hYm hset0]
    have hnull : Ps {ω | (Ys ω) 0 = OnePoint.infty} = 0 := by
      have h := (ae_iff (μ := Ps) (p := fun ω => (Ys ω) 0 ≠ OnePoint.infty)).1 hYs0
      simpa using h
    simpa only [Set.preimage_ofPred_eq] using hnull
  have hquot_eq : ∀ a : G, ∀ y : OnePoint G,
      onePointQuotient (a : OnePoint G) y = onePointMulLeftHomeo (I := I) a⁻¹ y :=
    onePointQuotient_eq_mulLeftHomeo
  have hinner : ∀ x : OnePoint G, x ≠ OnePoint.infty →
      k x E = (k ((1 : G) : OnePoint G)) {q | q h ∈ target} := by
    intro x hx
    cases x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe a =>
        let e : OnePoint G ≃ₜ OnePoint G := onePointMulLeftHomeo (I := I) a⁻¹
        let S : Set C(ℝ≥0, OnePoint G) := {p | p 0 = (a : OnePoint G)}
        let S1 : Set C(ℝ≥0, OnePoint G) := {q | q 0 = ((1 : G) : OnePoint G)}
        let A1 : Set C(ℝ≥0, OnePoint G) := {q | q h ∈ target}
        have hS_ae : ∀ᵐ p ∂k (a : OnePoint G), p ∈ S := (hkfull (a : OnePoint G)).2
        have hS1_ae : ∀ᵐ q ∂k ((1 : G) : OnePoint G), q ∈ S1 :=
          (hkfull ((1 : G) : OnePoint G)).2
        have htrans : k ((1 : G) : OnePoint G) = (k (a : OnePoint G)).map (pathMap e) := by
          have h := canonical_translation hρ hD ha hc hi k hk hkfull hkuniq a⁻¹ a
          simpa [e] using h
        have hS1_meas : MeasurableSet S1 := measurable_eval 0 (measurableSet_singleton _)
        have hA1_meas : MeasurableSet A1 := measurable_eval h htarget
        have he_a : e (a : OnePoint G) = ((1 : G) : OnePoint G) := by
          rw [show e = onePointMulLeftHomeo (I := I) a⁻¹ from rfl,
            onePointMulLeftHomeo_apply_coe]
          simp
        have hset_eq : S ∩ E = (pathMap e) ⁻¹' (S1 ∩ A1) := by
          ext p
          constructor
          · rintro ⟨hp0, hpE⟩
            have hq_apply : ∀ y : OnePoint G,
                onePointQuotient (a : OnePoint G) y = e y := fun y => hquot_eq a y
            change onePointQuotient (p 0) (p h) ∈ target at hpE
            rw [hp0, hq_apply (p h)] at hpE
            refine ⟨?_, ?_⟩
            · change (pathMap e p) 0 = ((1 : G) : OnePoint G)
              rw [pathMap_apply, hp0, he_a]
            · change (pathMap e p) h ∈ target
              rw [pathMap_apply]
              exact hpE
          · rintro ⟨hpS1, hpA1⟩
            have hp0 : p 0 = (a : OnePoint G) := by
              have h1 : e (p 0) = e (a : OnePoint G) := by
                change (pathMap e p) 0 = ((1 : G) : OnePoint G) at hpS1
                rw [pathMap_apply] at hpS1
                exact hpS1.trans he_a.symm
              exact e.injective h1
            refine ⟨hp0, ?_⟩
            change onePointQuotient (p 0) (p h) ∈ target
            rw [hp0, hquot_eq a (p h), ← pathMap_apply]
            exact hpA1
        calc
          k (a : OnePoint G) E = k (a : OnePoint G) (S ∩ E) :=
            (Measure.measure_inter_eq_of_ae hS_ae).symm
          _ = k (a : OnePoint G) ((pathMap e) ⁻¹' (S1 ∩ A1)) := by rw [hset_eq]
          _ = ((k (a : OnePoint G)).map (pathMap e)) (S1 ∩ A1) :=
            (Measure.map_apply (pathMap_measurable e) (hS1_meas.inter hA1_meas)).symm
          _ = (k ((1 : G) : OnePoint G)) (S1 ∩ A1) := by rw [← htrans]
          _ = (k ((1 : G) : OnePoint G)) A1 := Measure.measure_inter_eq_of_ae hS1_ae
  have hQE : Qs E = (k ((1 : G) : OnePoint G)) {q | q h ∈ target} := by
    rw [hQbind, Measure.bind_apply hE k.measurable.aemeasurable]
    have hνae : ∀ᵐ x ∂ν, x ≠ OnePoint.infty := by
      rw [ae_iff]
      simpa using hνinfty
    have hconst : (fun x => k x E) =ᵐ[ν] fun _ => (k ((1 : G) : OnePoint G)) {q | q h ∈ target} := by
      filter_upwards [hνae] with x hx
      exact hinner x hx
    rw [lintegral_congr_ae hconst, lintegral_const, measure_univ, mul_one]
  have hEventEq : Aev ∩ Ys ⁻¹' E =ᵐ[P]
      Aev ∩ {ω | (X s ω)⁻¹ * X (s + h) ω ∈ B} := by
    filter_upwards [hXcont] with ω hω
    have h0 : Ys ω 0 = (X s ω : OnePoint G) := shiftedPath_zero s hω
    have hh : Ys ω h = (X (s + h) ω : OnePoint G) := shiftedPath_apply s h hω
    have heq : onePointQuotient (Ys ω 0) (Ys ω h) ∈ target ↔
        (X s ω)⁻¹ * X (s + h) ω ∈ B := by
      rw [h0, hh, onePointQuotient_coe]
      constructor
      · intro hmem
        rcases hmem with ⟨y, hyB, hyEq⟩
        have hy : y = (X s ω)⁻¹ * X (s + h) ω := hCoe.injective hyEq
        rwa [← hy]
      · intro hmem
        exact ⟨_, hmem, rfl⟩
    have hiff : (ω ∈ Aev ∩ Ys ⁻¹' E) ↔
        (ω ∈ Aev ∩ {ω | (X s ω)⁻¹ * X (s + h) ω ∈ B}) := by
      by_cases hmem : ω ∈ Aev
      · change (ω ∈ Aev ∧ onePointQuotient (Ys ω 0) (Ys ω h) ∈ target) ↔
            (ω ∈ Aev ∧ (X s ω)⁻¹ * X (s + h) ω ∈ B)
        constructor
        · rintro ⟨_, h⟩
          exact ⟨hmem, heq.mp h⟩
        · rintro ⟨_, h⟩
          exact ⟨hmem, heq.mpr h⟩
      · change (ω ∈ Aev ∧ onePointQuotient (Ys ω 0) (Ys ω h) ∈ target) ↔
            (ω ∈ Aev ∧ (X s ω)⁻¹ * X (s + h) ω ∈ B)
        constructor
        · rintro ⟨hmem', _⟩
          exact absurd hmem' hmem
        · rintro ⟨hmem', _⟩
          exact absurd hmem' hmem
    exact propext hiff
  have hQsE : Qs E = (P Aev)⁻¹ * P (Aev ∩ {ω | (X s ω)⁻¹ * X (s + h) ω ∈ B}) := by
    dsimp only [Qs]
    rw [Measure.map_apply hYm hE]
    change ((P Aev)⁻¹ • P.restrict Aev) (Ys ⁻¹' E) = _
    rw [Measure.smul_apply, Measure.restrict_apply (hYm hE), Set.inter_comm]
    congr 1
    exact measure_congr hEventEq
  have hQeq : (P Aev)⁻¹ * P (Aev ∩ {ω | (X s ω)⁻¹ * X (s + h) ω ∈ B}) =
      (k ((1 : G) : OnePoint G)) {q | q h ∈ target} := by
    rw [← hQsE, hQE]
  have hcancel : P Aev * (P Aev)⁻¹ = 1 := by
    rw [mul_comm, ENNReal.inv_mul_cancel hApos (measure_ne_top P Aev)]
  have hmul := congrArg (fun z : ℝ≥0∞ => P Aev * z) hQeq
  rw [← mul_assoc, hcancel, one_mul] at hmul
  have hmap_target : (k ((1 : G) : OnePoint G)) {q | q h ∈ target} =
      (k ((1 : G) : OnePoint G)).map (fun p => p h) target := by
    rw [Measure.map_apply (measurable_eval h) htarget]
    rfl
  simpa only [hmap_target] using hmul

end QuotientLaw

section Increments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 35.25: if the local drift and diffusion rates of a semimartingale
in a Lie group are autonomous, smooth and left-invariant, then the process is a continuous left
Lévy process. -/
theorem increments (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I G} (hρ : IsLeftInvariantMetric ρ)
    {D : HessianConnection I G} (hD : D.IsRiemannianConnection ρ) {X : ℝ≥0 → Ω → G}
    {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)} (hA : IsLocalDrift D 𝓕 P X A)
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : IsLocalDiffusionRate I 𝓕 P X C)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : G → Type _)⟯)
    (c : ∀ x : G, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (ha : IsLeftInvariantVectorField I a) (hc : IsSmoothTensorField I c)
    (hi : IsLeftInvariantTensorField I c)
    (he : ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A t ω = a (X t ω) ∧ C t ω = c (X t ω)) :
    IsContinuousLeftLevyProcess X 𝓕 P := by
  classical
  let invLawsOnePointMeasurableSpace : MeasurableSpace (OnePoint G) := borel (OnePoint G)
  let invLawsOnePointBorelSpace : BorelSpace (OnePoint G) := ⟨rfl⟩
  let invLawsTopologicalGroup : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let invLawsLC : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  let invLawsSC : SecondCountableTopology (OnePoint G) :=
    Kallenberg.Internal.Measure.secondCountableTopology_onePoint G
  have hXad : Adapted 𝓕 X :=
    Kallenberg.Internal.StochasticGeometry.IsManifoldSemimartingale_adapted hA.isManifoldSemimartingale
  have hXmeas (r : ℝ≥0) : Measurable (X r) := (hXad r).mono (𝓕.le r) le_rfl
  have hZmeas (s h : ℝ≥0) :
      Measurable fun ω => (X s ω)⁻¹ * X (s + h) ω := by
    have hpair : Measurable fun ω => ((X s ω)⁻¹, X (s + h) ω) :=
      (continuous_inv.measurable.comp (hXmeas s)).prodMk (hXmeas (s + h))
    exact continuous_mul.measurable.comp hpair
  have heC : ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, C t ω = c (X t ω) :=
    he.mono fun _ hω => hω.mono fun _ ht => ht.2
  obtain ⟨hn, -⟩ := c_nonneg_and_symm h𝓕 hC c hi heC
  obtain ⟨k, -, hk, hkfull, hkuniq, -, -, -⟩ := SmoothDiffusion.kernels.{0} D a c hc hn
  refine ⟨?_, ?_, hA.isManifoldSemimartingale.continuous⟩
  · refine ⟨hXad, ?_⟩
    intro s t hst
    refine (Indep_iff (MeasurableSpace.comap (fun ω => (X s ω)⁻¹ * X t ω) inferInstance)
      (𝓕 s) P).2 ?_
    intro t1 t2 ht1 ht2
    rw [MeasurableSpace.measurableSet_comap] at ht1
    obtain ⟨B, hB, rfl⟩ := ht1
    by_cases h2zero : P t2 = 0
    · rw [h2zero, mul_zero, measure_mono_null Set.inter_subset_right h2zero]
    · have hsub : s + (t - s) = t := by
        rw [add_comm s (t - s), tsub_add_cancel_of_le hst]
      have hAint := increments_law h𝓕 hρ hD hA hC a c hc hi ha he k hk hkfull hkuniq
        s (t - s) ht2 h2zero hB
      rw [hsub] at hAint
      have hPuniv := increments_law h𝓕 hρ hD hA hC a c hc hi ha he k hk hkfull hkuniq
        s (t - s) (Aev := Set.univ) MeasurableSet.univ (by simp) hB
      rw [hsub] at hPuniv
      have hPZ : P {ω | (X s ω)⁻¹ * X t ω ∈ B} =
          ((k ((1 : G) : OnePoint G)).map (fun p => p (t - s))
            (((↑) : G → OnePoint G) '' B)) := by
        simpa using hPuniv
      rw [Set.inter_comm]
      change P (t2 ∩ {ω | (X s ω)⁻¹ * X t ω ∈ B}) =
        P {ω | (X s ω)⁻¹ * X t ω ∈ B} * P t2
      rw [hAint, hPZ]
      exact mul_comm _ _
  · intro s t h
    refine ⟨(hZmeas s h).aemeasurable, (hZmeas t h).aemeasurable, ?_⟩
    ext B hB
    rw [Measure.map_apply (hZmeas s h) hB, Measure.map_apply (hZmeas t h) hB]
    have h1 := increments_law h𝓕 hρ hD hA hC a c hc hi ha he k hk hkfull hkuniq
      s h (Aev := Set.univ) MeasurableSet.univ (by simp) hB
    have h2 := increments_law h𝓕 hρ hD hA hC a c hc hi ha he k hk hkfull hkuniq
      t h (Aev := Set.univ) MeasurableSet.univ (by simp) hB
    have h1' : P {ω | (X s ω)⁻¹ * X (s + h) ω ∈ B} =
        ((k ((1 : G) : OnePoint G)).map (fun p => p h)
          (((↑) : G → OnePoint G) '' B)) := by simpa using h1
    have h2' : P {ω | (X t ω)⁻¹ * X (t + h) ω ∈ B} =
        ((k ((1 : G) : OnePoint G)).map (fun p => p h)
          (((↑) : G → OnePoint G) '' B)) := by simpa using h2
    exact h1'.trans h2'.symm

end Increments

end InvariantLaws

end Kallenberg.Internal.StochasticGeometry
