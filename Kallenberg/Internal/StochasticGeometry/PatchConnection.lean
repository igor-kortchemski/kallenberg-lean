/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.ChartExistence
public import Kallenberg.Internal.StochasticGeometry.FormPullback
public import Kallenberg.Internal.StochasticGeometry.ManifoldClass
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! # Auxiliary results: Existence by convex combination

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.PatchConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

private noncomputable def localForm {n : ℕ} (z : LocalCoordinates I S n)
    (f : C^∞⟮I, S; ℝ⟯) : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  pullbackBilinearForm I 𝓘(ℝ, Fin n → ℝ) z
    (fun y ↦ fderiv ℝ (fderiv ℝ (fun q ↦ f (z.toOpenPartialHomeomorph.symm q))) y)

private lemma exists_coordinate_extension {n : ℕ} (z : LocalCoordinates I S n)
    {x : S} (hx : x ∈ z.source) :
    ∃ φ : C^∞⟮I, S; 𝓘(ℝ, Fin n → ℝ), Fin n → ℝ⟯, φ =ᶠ[𝓝 x] z := by
  have hcoord : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ z y i) z.source :=
    fun i ↦ contMDiffOn_pi_module_iff.1 z.contMDiffOn i
  choose g hg using fun i ↦ exists_contMDiffMap_eventuallyEq I
    z.toOpenPartialHomeomorph.open_source (hcoord i) hx
  let φ : C^∞⟮I, S; 𝓘(ℝ, Fin n → ℝ), Fin n → ℝ⟯ :=
    ⟨fun y i ↦ g i y, contMDiff_pi_module_iff.2 fun i ↦ (g i).contMDiff⟩
  refine ⟨φ, ?_⟩
  filter_upwards [Filter.eventually_all.2 hg] with y hy
  funext i
  exact hy i

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
private lemma localForm_eq_pullback_flat {n : ℕ} (z : LocalCoordinates I S n)
    (f : C^∞⟮I, S; ℝ⟯) (g : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯) (x : S)
    (hg : g =ᶠ[𝓝 (z x)] fun y ↦ f (z.toOpenPartialHomeomorph.symm y)) :
    localForm z f x = pullbackBilinearForm I 𝓘(ℝ, Fin n → ℝ) z
      (fun y ↦ (flatConnection (Fin n → ℝ)).hessian g y) x := by
  change pullbackBilinearForm I 𝓘(ℝ, Fin n → ℝ) z
      (fun y ↦ fderiv ℝ (fderiv ℝ (fun q ↦ f (z.toOpenPartialHomeomorph.symm q))) y) x = _
  have hsecond : fderiv ℝ (fderiv ℝ (fun q ↦ f (z.toOpenPartialHomeomorph.symm q))) (z x) =
      (flatConnection (Fin n → ℝ)).hessian g (z x) := hg.fderiv.fderiv_eq.symm
  unfold pullbackBilinearForm
  simp only
  congr 2

private lemma contMDiffOn_localForm {n : ℕ} (z : LocalCoordinates I S n)
    (f : C^∞⟮I, S; ℝ⟯) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : S ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (localForm z f x))
      z.source := by
  intro x hx
  rcases exists_coordinate_extension z hx with ⟨φ, hφ⟩
  rcases exists_contMDiffMap_eventuallyEq 𝓘(ℝ, Fin n → ℝ) z.toOpenPartialHomeomorph.open_target
    (f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm) (z.toOpenPartialHomeomorph.map_source hx) with ⟨g, hg_raw⟩
  have hg : g =ᶠ[𝓝 (z x)] fun y ↦ f (z.toOpenPartialHomeomorph.symm y) := hg_raw
  rcases FormPullback.exists_smoothBilinearForm_eq_pullback φ
    ((flatConnection (Fin n → ℝ)).hessian g) with ⟨b, hb⟩
  have hderiv : ∀ᶠ y in 𝓝 x,
      mfderiv I 𝓘(ℝ, Fin n → ℝ) φ y = mfderiv I 𝓘(ℝ, Fin n → ℝ) (fun y : S ↦ z y) y := by
    filter_upwards [hφ.eventuallyEq_nhds] with y hy
    rw [hy.mfderiv_eq]
    ext u
    rfl
  have hzcont : ContinuousAt z x :=
    (z.contMDiffOn.contMDiffAt (z.toOpenPartialHomeomorph.open_source.mem_nhds hx)).continuousAt
  have hsecond : ∀ᶠ y in 𝓝 x,
      fderiv ℝ (fderiv ℝ g) (z y) =
        fderiv ℝ (fderiv ℝ (fun q ↦ f (z.toOpenPartialHomeomorph.symm q))) (z y) :=
    hg.fderiv.fderiv.comp_tendsto hzcont
  refine ((b.contMDiff x).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hφ, hderiv, hsecond] with y hy hdy h2
  rw [Bundle.TotalSpace.mk_inj, (hb y).1]
  ext u v
  simp only [localForm, pullbackBilinearForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply]
  rw [hy, hdy]
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ ↦
    L (mfderiv I 𝓘(ℝ, Fin n → ℝ) (fun y : S ↦ z y) y u)
      (mfderiv I 𝓘(ℝ, Fin n → ℝ) (fun y : S ↦ z y) y v)) h2.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
private lemma localForm_symm {n : ℕ} (z : LocalCoordinates I S n)
    (f : C^∞⟮I, S; ℝ⟯) {x : S} (hx : x ∈ z.source) (u v : TangentSpace I x) :
    localForm z f x u v = localForm z f x v u := by
  rcases exists_contMDiffMap_eventuallyEq 𝓘(ℝ, Fin n → ℝ) z.toOpenPartialHomeomorph.open_target
    (f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm) (z.toOpenPartialHomeomorph.map_source hx) with ⟨g, hg_raw⟩
  have hg : g =ᶠ[𝓝 (z x)] fun y ↦ f (z.toOpenPartialHomeomorph.symm y) := hg_raw
  rw [localForm_eq_pullback_flat z f g x hg]
  exact (flatConnection (Fin n → ℝ)).symm g (z x) _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
private lemma localForm_add {n : ℕ} (z : LocalCoordinates I S n)
    (f₁ f₂ : C^∞⟮I, S; ℝ⟯) {x : S} (hx : x ∈ z.source) (u v : TangentSpace I x) :
    localForm z (f₁ + f₂) x u v = localForm z f₁ x u v + localForm z f₂ x u v := by
  rcases exists_contMDiffMap_eventuallyEq 𝓘(ℝ, Fin n → ℝ) z.toOpenPartialHomeomorph.open_target
    (f₁.contMDiff.comp_contMDiffOn z.contMDiffOn_symm) (z.toOpenPartialHomeomorph.map_source hx) with ⟨g₁, hg₁_raw⟩
  have hg₁ : g₁ =ᶠ[𝓝 (z x)] fun y ↦ f₁ (z.toOpenPartialHomeomorph.symm y) := hg₁_raw
  rcases exists_contMDiffMap_eventuallyEq 𝓘(ℝ, Fin n → ℝ) z.toOpenPartialHomeomorph.open_target
    (f₂.contMDiff.comp_contMDiffOn z.contMDiffOn_symm) (z.toOpenPartialHomeomorph.map_source hx) with ⟨g₂, hg₂_raw⟩
  have hg₂ : g₂ =ᶠ[𝓝 (z x)] fun y ↦ f₂ (z.toOpenPartialHomeomorph.symm y) := hg₂_raw
  have hg : g₁ + g₂ =ᶠ[𝓝 (z x)]
      fun y ↦ (f₁ + f₂) (z.toOpenPartialHomeomorph.symm y) := hg₁.add hg₂
  rw [localForm_eq_pullback_flat z (f₁ + f₂) (g₁ + g₂) x hg,
    localForm_eq_pullback_flat z f₁ g₁ x hg₁, localForm_eq_pullback_flat z f₂ g₂ x hg₂]
  exact congrArg (fun b : SmoothBilinearForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ↦
    b (z x) (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x u) (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x v))
    ((flatConnection (Fin n → ℝ)).hessian.map_add g₁ g₂)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
private lemma localForm_smul {n : ℕ} (z : LocalCoordinates I S n) (c : ℝ)
    (f : C^∞⟮I, S; ℝ⟯) {x : S} (hx : x ∈ z.source) (u v : TangentSpace I x) :
    localForm z (c • f) x u v = c * localForm z f x u v := by
  rcases exists_contMDiffMap_eventuallyEq 𝓘(ℝ, Fin n → ℝ) z.toOpenPartialHomeomorph.open_target
    (f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm) (z.toOpenPartialHomeomorph.map_source hx) with ⟨g, hg_raw⟩
  have hg : g =ᶠ[𝓝 (z x)] fun y ↦ f (z.toOpenPartialHomeomorph.symm y) := hg_raw
  have hcg : c • g =ᶠ[𝓝 (z x)]
      fun y ↦ (c • f) (z.toOpenPartialHomeomorph.symm y) := hg.const_smul c
  rw [localForm_eq_pullback_flat z (c • f) (c • g) x hcg,
    localForm_eq_pullback_flat z f g x hg]
  exact congrArg (fun b : SmoothBilinearForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ↦
    b (z x) (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x u) (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x v))
    ((flatConnection (Fin n → ℝ)).hessian.map_smul c g)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
private lemma mvfderiv_eq_fderiv_flat {n : ℕ} (z : LocalCoordinates I S n)
    (f : C^∞⟮I, S; ℝ⟯) (g : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯)
    {x : S} (hx : x ∈ z.source)
    (hg : g =ᶠ[𝓝 (z x)] fun y ↦ f (z.toOpenPartialHomeomorph.symm y)) (u : TangentSpace I x) :
    mvfderiv I f x u = fderiv ℝ g (z x) (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x u) := by
  have hz : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) z x :=
    (z.contMDiffOn.contMDiffAt (z.toOpenPartialHomeomorph.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hg' : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) g (z x) :=
    g.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp : (fun y ↦ g (z y)) =ᶠ[𝓝 x] f := by
    filter_upwards [hg.comp_tendsto hz.continuousAt,
      z.toOpenPartialHomeomorph.open_source.mem_nhds hx] with y hy hy'
    change g (z y) = f (z.toOpenPartialHomeomorph.symm (z y)) at hy
    rw [hy, z.toOpenPartialHomeomorph.left_inv hy']
  have hderiv : mvfderiv I (fun y ↦ g (z y)) x = mvfderiv I f x := by
    simp only [mvfderiv]
    rw [hcomp.mfderiv_eq]
    ext w
    rfl
  have hchain := mvfderiv_comp x hg' hz
  calc
    mvfderiv I f x u = mvfderiv I (fun y ↦ g (z y)) x u := congrArg (fun L ↦ L u) hderiv.symm
    _ = (mvfderiv 𝓘(ℝ, Fin n → ℝ) g (z x)).comp (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x) u :=
      congrArg (fun L ↦ L u) hchain
    _ = fderiv ℝ g (z x) (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x u) := by
      rw [mvfderiv_eq_fderiv]
      rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
private lemma localForm_mul_self {n : ℕ} (z : LocalCoordinates I S n)
    (f : C^∞⟮I, S; ℝ⟯) {x : S} (hx : x ∈ z.source) (u v : TangentSpace I x) :
    localForm z (f * f) x u v = 2 * f x * localForm z f x u v +
      2 * (mvfderiv I f x u * mvfderiv I f x v) := by
  rcases exists_contMDiffMap_eventuallyEq 𝓘(ℝ, Fin n → ℝ) z.toOpenPartialHomeomorph.open_target
    (f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm) (z.toOpenPartialHomeomorph.map_source hx) with ⟨g, hg_raw⟩
  have hg : g =ᶠ[𝓝 (z x)] fun y ↦ f (z.toOpenPartialHomeomorph.symm y) := hg_raw
  have hgg : g * g =ᶠ[𝓝 (z x)]
      fun y ↦ (f * f) (z.toOpenPartialHomeomorph.symm y) := hg.mul hg
  have hvalue : g (z x) = f x := by
    rw [hg.eq_of_nhds, z.toOpenPartialHomeomorph.left_inv hx]
  have hdu := mvfderiv_eq_fderiv_flat z f g hx hg u
  have hdv := mvfderiv_eq_fderiv_flat z f g hx hg v
  rw [localForm_eq_pullback_flat z (f * f) (g * g) x hgg,
    localForm_eq_pullback_flat z f g x hg, ← hvalue, hdu, hdv]
  have hflat := (flatConnection (Fin n → ℝ)).hessian_mul_self g (z x)
    (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x u) (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x v)
  have hgu : mvfderiv 𝓘(ℝ, Fin n → ℝ) g (z x) (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x u) =
      fderiv ℝ g (z x) (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x u) := by
    rw [mvfderiv_eq_fderiv]
    rfl
  have hgv : mvfderiv 𝓘(ℝ, Fin n → ℝ) g (z x) (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x v) =
      fderiv ℝ g (z x) (mfderiv I 𝓘(ℝ, Fin n → ℝ) z x v) := by
    rw [mvfderiv_eq_fderiv]
    rfl
  rw [hgu, hgv] at hflat
  exact hflat

private noncomputable def patchedForm {n : ℕ} (z : S → LocalCoordinates I S n)
    (p : SmoothPartitionOfUnity S I S) (hp : p.IsSubordinate fun c ↦ (z c).source)
    (f : C^∞⟮I, S; ℝ⟯) : SmoothBilinearForm I S where
  toFun x := ∑ᶠ c, p c x • localForm (z c) f x
  contMDiff_toFun := by
    apply ContMDiff.finsum_section_of_locallyFinite
    · exact p.locallyFinite.subset fun c x hx ↦ left_ne_zero_of_smul hx
    · intro c
      exact ContMDiffOn.smul_section_of_tsupport (p c).contMDiff.contMDiffOn
        (z c).toOpenPartialHomeomorph.open_source (hp c) (contMDiffOn_localForm (z c) f)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
private lemma mem_source_of_mem_finsupport {n : ℕ} {z : S → LocalCoordinates I S n}
    {p : SmoothPartitionOfUnity S I S} (hp : p.IsSubordinate fun c ↦ (z c).source)
    {x c : S} (hc : c ∈ p.finsupport x) : x ∈ (z c).source := by
  have hcne : p c x ≠ 0 := (p.mem_finsupport x).1 hc
  exact hp c (subset_closure hcne)

private lemma patchedForm_apply {n : ℕ} (z : S → LocalCoordinates I S n)
    (p : SmoothPartitionOfUnity S I S) (hp : p.IsSubordinate fun c ↦ (z c).source)
    (f : C^∞⟮I, S; ℝ⟯) (x : S) (u v : TangentSpace I x) :
    patchedForm z p hp f x u v =
      ∑ c ∈ p.finsupport x, p c x * localForm (z c) f x u v := by
  change (∑ᶠ c, p c x • localForm (z c) f x) u v = _
  calc
    (∑ᶠ c, p c x • localForm (z c) f x) u v =
        (∑ c ∈ p.finsupport x, p c x • localForm (z c) f x) u v :=
      congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L u v)
        (p.sum_finsupport_smul_eq_finsum
          (A := TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
          (fun c (_ : S) ↦ localForm (z c) f x)).symm
    _ = _ := by simp

private lemma patchedForm_symm {n : ℕ} (z : S → LocalCoordinates I S n)
    (p : SmoothPartitionOfUnity S I S) (hp : p.IsSubordinate fun c ↦ (z c).source)
    (f : C^∞⟮I, S; ℝ⟯) (x : S) (u v : TangentSpace I x) :
    patchedForm z p hp f x u v = patchedForm z p hp f x v u := by
  rw [patchedForm_apply, patchedForm_apply]
  apply Finset.sum_congr rfl
  intro c hc
  rw [localForm_symm (z c) f (mem_source_of_mem_finsupport hp hc)]

private lemma patchedForm_add {n : ℕ} (z : S → LocalCoordinates I S n)
    (p : SmoothPartitionOfUnity S I S) (hp : p.IsSubordinate fun c ↦ (z c).source)
    (f₁ f₂ : C^∞⟮I, S; ℝ⟯) :
    patchedForm z p hp (f₁ + f₂) = patchedForm z p hp f₁ + patchedForm z p hp f₂ := by
  ext x u v
  rw [patchedForm_apply]
  change _ = patchedForm z p hp f₁ x u v + patchedForm z p hp f₂ x u v
  rw [patchedForm_apply, patchedForm_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  rw [localForm_add (z c) f₁ f₂ (mem_source_of_mem_finsupport hp hc), mul_add]

private lemma patchedForm_smul {n : ℕ} (z : S → LocalCoordinates I S n)
    (p : SmoothPartitionOfUnity S I S) (hp : p.IsSubordinate fun c ↦ (z c).source)
    (c : ℝ) (f : C^∞⟮I, S; ℝ⟯) :
    patchedForm z p hp (c • f) = c • patchedForm z p hp f := by
  ext x u v
  rw [patchedForm_apply]
  change _ = c * patchedForm z p hp f x u v
  rw [patchedForm_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [localForm_smul (z d) c f (mem_source_of_mem_finsupport hp hd)]
  ring

private lemma patchedForm_mul_self {n : ℕ} (z : S → LocalCoordinates I S n)
    (p : SmoothPartitionOfUnity S I S) (hp : p.IsSubordinate fun c ↦ (z c).source)
    (f : C^∞⟮I, S; ℝ⟯) (x : S) (u v : TangentSpace I x) :
    patchedForm z p hp (f * f) x u v = 2 * f x * patchedForm z p hp f x u v +
      2 * (mvfderiv I f x u * mvfderiv I f x v) := by
  rw [patchedForm_apply, patchedForm_apply]
  have hsum : ∑ c ∈ p.finsupport x, p c x = 1 := p.sum_finsupport x (Set.mem_univ x)
  calc
    (∑ c ∈ p.finsupport x, p c x * localForm (z c) (f * f) x u v) =
        ∑ c ∈ p.finsupport x, (2 * f x * (p c x * localForm (z c) f x u v) +
          2 * (p c x * (mvfderiv I f x u * mvfderiv I f x v))) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [localForm_mul_self (z c) f (mem_source_of_mem_finsupport hp hc)]
      ring
    _ = 2 * f x * (∑ c ∈ p.finsupport x, p c x * localForm (z c) f x u v) +
        2 * ((∑ c ∈ p.finsupport x, p c x) * (mvfderiv I f x u * mvfderiv I f x v)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by rw [hsum]; ring

end Kallenberg.Internal.StochasticGeometry.PatchConnection

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- Check of `HessianConnection`: every manifold of the class has a connection. -/
theorem nonempty_hessianConnection [BoundarylessManifold I S] [SecondCountableTopology S] :
    Nonempty (HessianConnection I S) := by
  classical
  choose z hz using fun x : S ↦ (exists_localCoordinates_mem_source (I := I) x).1
  have hopen : ∀ c, IsOpen (z c).source :=
    fun c ↦ (z c).toOpenPartialHomeomorph.open_source
  have hcover : ⋃ c, (z c).source = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.2 ⟨x, hz x⟩
  rcases exists_smoothPartitionOfUnity_isSubordinate I (fun c ↦ (z c).source) hopen hcover with ⟨p, hp⟩
  let D : HessianConnection I S :=
    { hessian :=
        { toFun := fun f ↦ PatchConnection.patchedForm z p hp f
          map_add' := fun f₁ f₂ ↦ PatchConnection.patchedForm_add z p hp f₁ f₂
          map_smul' := fun c f ↦ PatchConnection.patchedForm_smul z p hp c f }
      symm := fun f x u v ↦ PatchConnection.patchedForm_symm z p hp f x u v
      hessian_mul_self := fun f x u v ↦ PatchConnection.patchedForm_mul_self z p hp f x u v }
  exact ⟨D⟩

end Kallenberg.Internal.StochasticGeometry
