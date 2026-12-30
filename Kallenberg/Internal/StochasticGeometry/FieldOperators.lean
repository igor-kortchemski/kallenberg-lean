/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.DefinitionsLieDerivatives
import Kallenberg.Internal.StochasticGeometry.ChartExistence
import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
import Kallenberg.Internal.StochasticGeometry.CovFromHessian
-- opened for the private `frame_contMDiffAt`
import all Kallenberg.Internal.StochasticGeometry.FrameComponents
-- opened for the private `mvfderiv_smoothComp`
import all Kallenberg.Internal.StochasticGeometry.HessianChain
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Kallenberg.Internal.StochasticGeometry.SmoothFactor

/-! # Auxiliary results: Vector fields as operators on smooth functions

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.VectorFieldsAndForms`. -/

@[expose] public section

open Filter Manifold MeasureTheory
open scoped Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

private lemma contDiff_fin2_add :
    ContDiff ℝ ∞ (fun v : Fin 2 → ℝ ↦ v 0 + v 1) :=
  (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).add (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)

private lemma contDiff_fin2_smul (c : ℝ) :
    ContDiff ℝ ∞ (fun v : Fin 2 → ℝ ↦ c * v 0) :=
  contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)

private lemma contDiff_fin2_sq :
    ContDiff ℝ ∞ (fun v : Fin 2 → ℝ ↦ (v 0) ^ 2) :=
  (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2

private lemma partialDeriv_fin2_add (i : Fin 2) (y : Fin 2 → ℝ) :
    partialDeriv i (fun v : Fin 2 → ℝ ↦ v 0 + v 1) y = 1 := by
  let P0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let P1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have h : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0 + v 1) (P0 + P1) y :=
    P0.hasFDerivAt.add P1.hasFDerivAt
  rw [partialDeriv, h.fderiv]
  change (P0 + P1) (Pi.single i (1 : ℝ)) = 1
  fin_cases i <;> simp [P0, P1]

private lemma partialDeriv_fin2_smul (c : ℝ) (i : Fin 2) (y : Fin 2 → ℝ) :
    partialDeriv i (fun v : Fin 2 → ℝ ↦ c * v 0) y = if i = 0 then c else 0 := by
  let P0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  have h : HasFDerivAt (fun v : Fin 2 → ℝ ↦ c * v 0) (c • P0) y :=
    P0.hasFDerivAt.const_mul c
  rw [partialDeriv, h.fderiv, smul_apply]
  change c * ((Pi.single i (1 : ℝ) : Fin 2 → ℝ) 0) = if i = 0 then c else 0
  by_cases hi : i = 0
  · subst hi; simp
  · have hne0 : (0 : Fin 2) ≠ i := Ne.symm hi
    simp [hi, hne0]

private lemma partialDeriv_fin2_sq (i : Fin 2) (y : Fin 2 → ℝ) :
    partialDeriv i (fun v : Fin 2 → ℝ ↦ (v 0) ^ 2) y = if i = 0 then 2 * y 0 else 0 := by
  let P0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  have h0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0) P0 y := P0.hasFDerivAt
  have hsq : HasFDerivAt (fun x : ℝ ↦ x ^ 2)
      ((2 * y 0) • (ContinuousLinearMap.id ℝ ℝ)) (y 0) := by
    simpa using (hasFDerivAt_pow (𝕜 := ℝ) (𝔸 := ℝ) 2 (x := y 0))
  have hcomp := hsq.comp y h0
  have hcomp' : HasFDerivAt (fun v : Fin 2 → ℝ ↦ (v 0) ^ 2)
      (((2 * y 0) • ContinuousLinearMap.id ℝ ℝ).comp P0) y := hcomp
  rw [partialDeriv, hcomp'.fderiv]
  have hcomp'' : (((2 * y 0) • ContinuousLinearMap.id ℝ ℝ).comp P0) =
      (2 * y 0) • P0 := by
    ext v; simp [P0]
  rw [hcomp'', smul_apply]
  change (2 * y 0) * ((Pi.single i (1 : ℝ) : Fin 2 → ℝ) 0) = if i = 0 then 2 * y 0 else 0
  by_cases hi : i = 0
  · subst hi; simp
  · have hne0 : (0 : Fin 2) ≠ i := Ne.symm hi
    simp [hi, hne0]

section VectorFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

omit [FiniteDimensional ℝ E] in
private lemma mvfderiv_apply_eq_sum_coordDeriv_and_unique_aux [hfin : FiniteDimensional ℝ E] {n : ℕ}
    (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) (u : TangentSpace I x) :
    (∀ f : C^∞⟮I, S; ℝ⟯, mvfderiv I f x u = ∑ i, mvfderiv I (fun y ↦ z y i) x u * z.coordDeriv i f x) ∧
      ∀ c : Fin n → ℝ, (∀ f : C^∞⟮I, S; ℝ⟯, mvfderiv I f x u = ∑ i, c i * z.coordDeriv i f x) → ∀ i, c i = mvfderiv I (fun y ↦ z y i) x u := by
  constructor
  · intro f
    have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) (f : S → ℝ) x :=
      f.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    conv_lhs => rw [CoordinateFrame.expand z hx u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, (mvfderiv_coordVector z hx i).2 f hf]
    simp [smul_eq_mul]
  · intro c hc i
    let e := z.toOpenPartialHomeomorph
    have hproj : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ (fun v : Fin n → ℝ ↦ v i) :=
      (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).contMDiff
    have hcoord : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ z y i) z.source :=
      hproj.comp_contMDiffOn z.contMDiffOn
    obtain ⟨g, hg⟩ := exists_contMDiffMap_eventuallyEq I e.open_source hcoord hx
    have hg' : (g : S → ℝ) =ᶠ[𝓝 x] (fun y ↦ z y i) := hg
    have hg_mvf : mvfderiv I (g : S → ℝ) x = mvfderiv I (fun y ↦ z y i) x := by
      rw [mvfderiv, mvfderiv, hg'.mfderiv_eq]
      ext v
      rfl
    have hgd : ∀ j, z.coordDeriv j (g : S → ℝ) x = if j = i then 1 else 0 := by
      intro j
      have htend : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
        have h1 := (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hx))).tendsto
        rwa [e.left_inv hx] at h1
      have heq : (fun v ↦ (g : S → ℝ) (e.symm v)) =ᶠ[𝓝 (e x)] (fun v : Fin n → ℝ ↦ v i) := by
        filter_upwards [e.open_target.mem_nhds (e.map_source hx), htend.eventually hg] with v hv hgv
        rw [hgv]
        exact congr_fun (e.right_inv hv) i
      change partialDeriv j (fun v ↦ (g : S → ℝ) (e.symm v)) (e x) = _
      rw [Kallenberg.Internal.StochasticCalculus.partialDeriv_eq_of_eventuallyEq j heq, partialDeriv]
      have hderiv : HasFDerivAt (fun v : Fin n → ℝ ↦ v i)
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) (e x) :=
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt
      rw [hderiv.fderiv]
      simp [Pi.single_apply, eq_comm]
    have hmv : mvfderiv I (fun y ↦ z y i) x u = mvfderiv I (g : S → ℝ) x u := by
      rw [hg_mvf]
    rw [hmv, hc g]
    calc
      c i = ∑ j, c j * (if j = i then (1 : ℝ) else 0) := by simp
      _ = ∑ j, c j * z.coordDeriv j (g : S → ℝ) x := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hgd j]

omit [FiniteDimensional ℝ E] in
/-- [kallenberg2021], Lemma A7.1, the identification of a tangent vector `u` at `x` with its
coordinates `(u^1, …, u^n)`: in local coordinates `z` around `x`, `u f = ∑ i, u^i ∂_i f` for every
smooth function `f`, with `u^i = dz^i(u)`, and these are the only numbers with this property. -/
theorem mvfderiv_apply_eq_sum_coordDeriv_and_unique {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) (u : TangentSpace I x) :
    (∀ f : C^∞⟮I, S; ℝ⟯, mvfderiv I f x u = ∑ i, mvfderiv I (fun y ↦ z y i) x u * z.coordDeriv i f x) ∧
      ∀ c : Fin n → ℝ, (∀ f : C^∞⟮I, S; ℝ⟯, mvfderiv I f x u = ∑ i, c i * z.coordDeriv i f x) → ∀ i, c i = mvfderiv I (fun y ↦ z y i) x u := by
  have hfin : FiniteDimensional ℝ E := by
    have htan : FiniteDimensional ℝ (TangentSpace I x) := by
      obtain ⟨A, _⟩ := CoordinateFrame.mvfderiv_isInvertible z hx
      exact FiniteDimensional.of_injective (A : TangentSpace I x →ₗ[ℝ] (Fin n → ℝ)) A.injective
    exact LinearEquiv.finiteDimensional (tangentSpaceCastModel I x).toLinearEquiv
  exact mvfderiv_apply_eq_sum_coordDeriv_and_unique_aux (hfin := hfin) z hx u

section OperatorAlgebra

variable (u : C^∞⟮I, S; ℝ⟯ → C^∞⟮I, S; ℝ⟯)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
private lemma cinf_sum_apply {ι : Type*} (s : Finset ι) (F : ι → C^∞⟮I, S; ℝ⟯) (y : S) :
    (∑ i ∈ s, F i) y = ∑ i ∈ s, F i y := by
  have h := map_sum (ContMDiffMap.coeFnAddMonoidHom (I := I) (N := S) (I' := 𝓘(ℝ, ℝ))
    (G := ℝ) (n := ∞)) F s
  exact (congrFun h y).trans (Finset.sum_apply y s (fun i => (F i : S → ℝ)))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
private lemma u_sum (hlin : IsLinearMap ℝ u) {ι : Type*} (s : Finset ι)
    (F : ι → C^∞⟮I, S; ℝ⟯) :
    u (∑ i ∈ s, F i) = ∑ i ∈ s, u (F i) :=
  map_sum (hlin.mk' u) F s

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
private lemma u_map_one
    (hsq : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u (f * f) x = 2 * f x * u f x) : u 1 = 0 := by
  ext x
  simp only [ContMDiffMap.coe_zero, Pi.zero_apply]
  have h := hsq 1 x
  simp only [ContMDiffMap.coe_one, Pi.one_apply, mul_one] at h
  linarith

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
private lemma u_prod (hlin : IsLinearMap ℝ u)
    (hsq : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u (f * f) x = 2 * f x * u f x)
    (f g : C^∞⟮I, S; ℝ⟯) (x : S) :
    u (f * g) x = f x * u g x + g x * u f x := by
  have hsum : u (f + g) x = u f x + u g x := by
    have h := congrArg (fun h : C^∞⟮I, S; ℝ⟯ ↦ h x) (hlin.map_add f g)
    simpa only [ContMDiffMap.coe_add, Pi.add_apply] using h
  have halg : (f + g) * (f + g) = f * f + ((2 : ℝ) • (f * g) + g * g) := by
    ext y
    simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
      Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsq_add := hsq (f + g) x
  have hsq_f := hsq f x
  have hsq_g := hsq g x
  have hu_alg : u ((f + g) * (f + g)) x = u (f * f) x + 2 * u (f * g) x + u (g * g) x := by
    rw [halg]
    have h1 := congrArg (fun h : C^∞⟮I, S; ℝ⟯ ↦ h x) (hlin.map_add (f * f) ((2 : ℝ) • (f * g) + g * g))
    have h2 := congrArg (fun h : C^∞⟮I, S; ℝ⟯ ↦ h x) (hlin.map_add ((2 : ℝ) • (f * g)) (g * g))
    have h3 := congrArg (fun h : C^∞⟮I, S; ℝ⟯ ↦ h x) (hlin.map_smul (2 : ℝ) (f * g))
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h1 h2 h3
    rw [h1, h2, h3]
    ring
  have hsq_add' : u ((f + g) * (f + g)) x = 2 * (f x + g x) * (u f x + u g x) := by
    rw [hsq_add, hsum]
    simp only [ContMDiffMap.coe_add, Pi.add_apply]
  have hf_eq : u (f * f) x = 2 * f x * u f x := hsq_f
  have hg_eq : u (g * g) x = 2 * g x * u g x := hsq_g
  nlinarith [hu_alg, hsq_add', hf_eq, hg_eq]

private lemma u_eq_zero_of_eventuallyEq_zero (hlin : IsLinearMap ℝ u)
    (hsq : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u (f * f) x = 2 * f x * u f x)
    {f : C^∞⟮I, S; ℝ⟯} {x : S} (hf : (f : S → ℝ) =ᶠ[𝓝 x] 0) : u f x = 0 := by
  have hf' : ∀ᶠ y in 𝓝 x, (f : S → ℝ) y = 0 := hf
  rw [Filter.eventually_iff_exists_mem] at hf'
  obtain ⟨U, hU, hfU⟩ := hf'
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨q, -, hq_tsupp, -, hq_one⟩ :=
    SmoothCutoff.cutoff I (isCompact_singleton (x := x)) hVopen (Set.singleton_subset_iff.mpr hxV)
  have hqx : q x = 1 := hq_one.self_of_nhdsSet x rfl
  have hfx : f x = 0 := hfU x (hVU hxV)
  have hqf : q * f = 0 := by
    ext y
    by_cases hyV : y ∈ V
    · simp [hfU y (hVU hyV)]
    · have hyNot : y ∉ tsupport q := fun hy => hyV (hq_tsupp hy)
      rw [ContMDiffMap.coe_mul, Pi.mul_apply, image_eq_zero_of_notMem_tsupport hyNot, zero_mul]
      rfl
  have huqf : u (q * f) x = 0 := by
    rw [hqf, hlin.map_zero]
    rfl
  have hprod := u_prod u hlin hsq q f x
  rw [huqf, hqx, hfx] at hprod
  simpa using hprod.symm

private lemma u_locality (hlin : IsLinearMap ℝ u)
    (hsq : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u (f * f) x = 2 * f x * u f x)
    {f g : C^∞⟮I, S; ℝ⟯} {x : S} (hfg : (f : S → ℝ) =ᶠ[𝓝 x] g) : u f x = u g x := by
  have h0 : ((f - g : C^∞⟮I, S; ℝ⟯) : S → ℝ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hfg] with y hy
    simp only [ContMDiffMap.coe_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    exact hy
  have hz : u (f - g) x = 0 := u_eq_zero_of_eventuallyEq_zero u hlin hsq h0
  have hdecomp : f = (f - g) + g := by abel
  calc
    u f x = u ((f - g) + g) x := by conv_lhs => rw [hdecomp]
    _ = (u (f - g) + u g) x := by
      exact congrArg (fun h : C^∞⟮I, S; ℝ⟯ ↦ h x) (hlin.map_add (f - g) g)
    _ = u (f - g) x + u g x := by rw [ContMDiffMap.coe_add, Pi.add_apply]
    _ = u g x := by rw [hz, zero_add]

private lemma local_representation (hlin : IsLinearMap ℝ u)
    (hsq : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u (f * f) x = 2 * f x * u f x)
    {n : ℕ} {z : LocalCoordinates I S n} {x : S} (hx : x ∈ z.source)
    (Z : Fin n → C^∞⟮I, S; ℝ⟯) (hZ : ∀ᶠ y in 𝓝 x, ∀ i, Z i y = z y i)
    (f : C^∞⟮I, S; ℝ⟯) :
    u f x = ∑ i, u (Z i) x * z.coordDeriv i f x := by
  have hu1 : u 1 = 0 := u_map_one u hsq
  have hu1x : u 1 x = 0 := by
    have := congrArg (fun h : C^∞⟮I, S; ℝ⟯ ↦ h x) hu1
    simpa using this
  let e := z.toOpenPartialHomeomorph
  let F : (Fin n → ℝ) → ℝ := fun v ↦ f (e.symm v)
  have hF : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ F e.target :=
    f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm
  obtain ⟨φ, hφ_eq⟩ := exists_contMDiffMap_eventuallyEq 𝓘(ℝ, Fin n → ℝ) e.open_target hF (e.map_source hx)
  have hφ : ContDiff ℝ ∞ (φ : (Fin n → ℝ) → ℝ) := φ.contMDiff.contDiff
  obtain ⟨h, hh_smooth, hh_decomp, hh_val, -⟩ := SmoothFactor.factor hφ (e x)
  have hG_exists : ∀ i : Fin n, ∃ G : C^∞⟮I, S; ℝ⟯, ∀ᶠ y in 𝓝 x, G y = h i (z y) := by
    intro i
    have hhi : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ h i (z y)) z.source :=
      (hh_smooth i).contMDiff.comp_contMDiffOn z.contMDiffOn
    exact exists_contMDiffMap_eventuallyEq I e.open_source hhi hx
  choose G hG using hG_exists
  let P : C^∞⟮I, S; ℝ⟯ := (f x) • (1 : C^∞⟮I, S; ℝ⟯) +
    ∑ i, (Z i - (z x i) • (1 : C^∞⟮I, S; ℝ⟯)) * G i
  have hP_val : ∀ y : S, P y = f x + ∑ i, (Z i y - z x i) * G i y := by
    intro y
    dsimp only [P]
    rw [ContMDiffMap.coe_add, Pi.add_apply,
      cinf_sum_apply Finset.univ (fun i => (Z i - (z x i) • (1 : C^∞⟮I, S; ℝ⟯)) * G i) y]
    have hfirst : ((f x) • (1 : C^∞⟮I, S; ℝ⟯)) y = f x := by
      simp only [ContMDiffMap.coe_smul, Pi.smul_apply, ContMDiffMap.coe_one, Pi.one_apply,
        smul_eq_mul, mul_one]
    rw [hfirst]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_one, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.one_apply,
      smul_eq_mul, mul_one]
  have hz_tend : Tendsto e (𝓝 x) (𝓝 (e x)) :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hx)).tendsto
  have hz_event : ∀ᶠ y in 𝓝 x, φ (z y) = f y := by
    filter_upwards [e.open_source.mem_nhds hx, hz_tend.eventually hφ_eq] with y hy hφy
    rw [hφy]
    change f (e.symm (e y)) = f y
    rw [e.left_inv hy]
  have hφx : φ (e x) = f x := by
    rw [hφ_eq.self_of_nhds]
    change f (e.symm (e x)) = f x
    rw [e.left_inv hx]
  have hP_eq : (P : S → ℝ) =ᶠ[𝓝 x] f := by
    filter_upwards [hZ, Filter.eventually_all.mpr hG, hz_event] with y hZy hGy hφy
    rw [hP_val y, ← hφy, hh_decomp (z y), hφx]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hZy i, hGy i]
  have hGx : ∀ i, G i x = z.coordDeriv i f x := by
    intro i
    have h1 : G i x = h i (z x) := (hG i).self_of_nhds
    have h2 : h i (e x) = partialDeriv i φ (e x) := hh_val i
    have h3 : partialDeriv i φ (e x) = partialDeriv i F (e x) :=
      Kallenberg.Internal.StochasticCalculus.partialDeriv_eq_of_eventuallyEq i hφ_eq
    exact h1.trans (h2.trans h3)
  have hzero : u ((f x) • (1 : C^∞⟮I, S; ℝ⟯)) x = 0 := by
    have h1 := congrArg (fun h : C^∞⟮I, S; ℝ⟯ ↦ h x)
      (hlin.map_smul (f x) (1 : C^∞⟮I, S; ℝ⟯))
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, hu1x, mul_zero]
  have hterm : ∀ i, u ((Z i - (z x i) • (1 : C^∞⟮I, S; ℝ⟯)) * G i) x =
      u (Z i) x * z.coordDeriv i f x := by
    intro i
    have hprod := u_prod u hlin hsq (Z i - (z x i) • (1 : C^∞⟮I, S; ℝ⟯)) (G i) x
    have hsub_val : (Z i - (z x i) • (1 : C^∞⟮I, S; ℝ⟯)) x = 0 := by
      have hZx : Z i x = z x i := hZ.self_of_nhds i
      simp [hZx]
    have hlin_sub : u (Z i - (z x i) • (1 : C^∞⟮I, S; ℝ⟯)) x = u (Z i) x := by
      have h1 := congrArg (fun h : C^∞⟮I, S; ℝ⟯ ↦ h x)
        (hlin.map_sub (Z i) ((z x i) • (1 : C^∞⟮I, S; ℝ⟯)))
      have h2 := congrArg (fun h : C^∞⟮I, S; ℝ⟯ ↦ h x)
        (hlin.map_smul (z x i) (1 : C^∞⟮I, S; ℝ⟯))
      simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at h1 h2
      rw [h1, h2, hu1x, mul_zero, sub_zero]
    rw [hprod, hsub_val, zero_mul, zero_add, hGx i, hlin_sub, mul_comm]
  have huP : u P x = ∑ i, u (Z i) x * z.coordDeriv i f x := by
    have h1 := congrArg (fun h : C^∞⟮I, S; ℝ⟯ ↦ h x)
      (hlin.map_add ((f x) • (1 : C^∞⟮I, S; ℝ⟯))
        (∑ i, (Z i - (z x i) • (1 : C^∞⟮I, S; ℝ⟯)) * G i))
    simp only [ContMDiffMap.coe_add, Pi.add_apply] at h1
    have h2 := congrArg (fun h : C^∞⟮I, S; ℝ⟯ ↦ h x)
      (u_sum u hlin Finset.univ (fun i => (Z i - (z x i) • (1 : C^∞⟮I, S; ℝ⟯)) * G i))
    dsimp only [P]
    rw [h1, hzero, h2]
    rw [cinf_sum_apply Finset.univ (fun i => u ((Z i - (z x i) • (1 : C^∞⟮I, S; ℝ⟯)) * G i)) x]
    rw [Finset.sum_congr rfl fun i _ => hterm i, zero_add]
  exact (u_locality u hlin hsq hP_eq).symm.trans huP

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
private lemma mvfderiv_sum_smul_coordVector {n : ℕ} (z : LocalCoordinates I S n) {x : S}
    (hx : x ∈ z.source) (a : Fin n → ℝ) (f : C^∞⟮I, S; ℝ⟯) :
    mvfderiv I f x (∑ i, a i • z.coordVector i x) = ∑ i, a i * z.coordDeriv i f x := by
  have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) (f : S → ℝ) x :=
    f.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, (mvfderiv_coordVector z hx i).2 f hf, smul_eq_mul]

private lemma exists_local_coordinates_with_extensions [BoundarylessManifold I S] (x : S) :
    ∃ (n : ℕ) (z : LocalCoordinates I S n) (Z : Fin n → C^∞⟮I, S; ℝ⟯),
      x ∈ z.source ∧ ∀ᶠ y in 𝓝 x, ∀ i, Z i y = z y i := by
  obtain ⟨z, hx⟩ := (exists_localCoordinates_mem_source (I := I) x).1
  have hZ_exists : ∀ i : Fin (Module.finrank ℝ E),
      ∃ Z : C^∞⟮I, S; ℝ⟯, ∀ᶠ y in 𝓝 x, Z y = z y i := by
    intro i
    have hproj : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) 𝓘(ℝ, ℝ) ∞
        (fun v : Fin (Module.finrank ℝ E) → ℝ ↦ v i) :=
      (contDiff_apply ℝ (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ) i).contMDiff
    have hcoord : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ z y i) z.source :=
      hproj.comp_contMDiffOn z.contMDiffOn
    exact exists_contMDiffMap_eventuallyEq I z.toOpenPartialHomeomorph.open_source hcoord hx
  choose Z hZ using hZ_exists
  exact ⟨Module.finrank ℝ E, z, Z, hx, Filter.eventually_all.mpr hZ⟩

omit [FiniteDimensional ℝ E] [T2Space S] in
private lemma smoothAt_of_chart_representation {n : ℕ} (z : LocalCoordinates I S n) {x₀ : S}
    (hx₀ : x₀ ∈ z.source) (Z : Fin n → C^∞⟮I, S; ℝ⟯)
    (fld : ∀ y : S, TangentSpace I y)
    (heq : ∀ᶠ y in 𝓝 x₀, fld y = ∑ i, u (Z i) y • z.coordVector i y) :
    ContMDiffAt I I.tangent ∞ (T% fld) x₀ := by
  have hterm : ∀ i, ContMDiffAt I I.tangent ∞ (T% fun y : S ↦ u (Z i) y • z.coordVector i y) x₀ := by
    intro i
    have hscalar : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y : S ↦ u (Z i) y) x₀ :=
      (u (Z i)).contMDiff.contMDiffAt
    have hframe : ContMDiffAt I I.tangent ∞ (T% fun y : S ↦ z.coordVector i y) x₀ :=
      frame_contMDiffAt z hx₀ i
    simpa [Bundle.TotalSpace.mk'] using hscalar.smul_section hframe
  have hsum : ContMDiffAt I I.tangent ∞
      (T% fun y : S ↦ ∑ i, u (Z i) y • z.coordVector i y) x₀ := by
    have h := ContMDiffAt.sum_section (t := fun i y => u (Z i) y • z.coordVector i y)
      (s := Finset.univ) (fun i _ => hterm i)
    simpa [Bundle.TotalSpace.mk'] using h
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [heq] with y hy
  simp [hy]

private lemma exists_smooth_vectorField_of_linear_square [BoundarylessManifold I S] (hlin : IsLinearMap ℝ u)
    (hsq : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u (f * f) x = 2 * f x * u f x) :
    ∃ V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯,
      ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u f x = mvfderiv I f x (V x) := by
  classical
  choose n z Z hx hZ using fun x => exists_local_coordinates_with_extensions (I := I) (S := S) (E := E) (H := H) x
  let Vfun : ∀ x : S, TangentSpace I x :=
    fun x => ∑ i, u (Z x i) x • (z x).coordVector i x
  have hVfun_apply : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u f x = mvfderiv I f x (Vfun x) := by
    intro f x
    have h1 := local_representation u hlin hsq (hx x) (Z x) (hZ x) f
    have h2 := mvfderiv_sum_smul_coordVector (z x) (hx x) (fun i => u (Z x i) x) f
    exact h1.trans h2.symm
  have hVfun_smooth : ContMDiff I I.tangent ∞ (T% Vfun) := by
    intro x₀
    have hZ_set : {y : S | ∀ i, Z x₀ i y = z x₀ y i} ∈ 𝓝 x₀ := by
      rw [← Filter.eventually_iff]
      exact hZ x₀
    have hmem : ({y : S | ∀ i, Z x₀ i y = z x₀ y i} ∩ (z x₀).source) ∈ 𝓝 x₀ :=
      Filter.inter_mem hZ_set ((z x₀).toOpenPartialHomeomorph.open_source.mem_nhds (hx x₀))
    obtain ⟨O, hOW, hOopen, hxO⟩ := mem_nhds_iff.mp hmem
    have heq_event : ∀ᶠ y in 𝓝 x₀,
        Vfun y = ∑ i, u (Z x₀ i) y • (z x₀).coordVector i y := by
      filter_upwards [hOopen.mem_nhds hxO] with y hyO
      have hy_src : y ∈ (z x₀).source := (hOW hyO).2
      have hloc : ∀ᶠ w in 𝓝 y, ∀ i, Z x₀ i w = z x₀ w i := by
        filter_upwards [hOopen.mem_nhds hyO] with w hw
        exact (hOW hw).1
      obtain ⟨zy, hzy⟩ := (exists_localCoordinates_mem_source (I := I) y).1
      refine CovFromHessian.eq_of_mvfderiv_eq zy hzy fun f => ?_
      rw [← hVfun_apply f y, mvfderiv_sum_smul_coordVector (z x₀) hy_src _ f]
      exact local_representation u hlin hsq hy_src (Z x₀) hloc f
    exact smoothAt_of_chart_representation (u := u) (z x₀) (hx x₀) (Z x₀) Vfun heq_event
  exact ⟨⟨Vfun, hVfun_smooth⟩, hVfun_apply⟩

end OperatorAlgebra

private lemma exists_unique_vectorField_of_linear_square [BoundarylessManifold I S]
    (u : C^∞⟮I, S; ℝ⟯ → C^∞⟮I, S; ℝ⟯) (hlin : IsLinearMap ℝ u)
    (hsq : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u (f * f) x = 2 * f x * u f x) :
    ∃! V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯,
      ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u f x = mvfderiv I f x (V x) := by
  obtain ⟨V, hV⟩ := exists_smooth_vectorField_of_linear_square u hlin hsq
  refine ⟨V, hV, ?_⟩
  intro W hW
  refine ContMDiffSection.ext fun x => ?_
  obtain ⟨z, hz⟩ := (exists_localCoordinates_mem_source (I := I) x).1
  exact CovFromHessian.eq_of_mvfderiv_eq z hz fun f => by
    rw [← hW f x, hV f x]

/-- [kallenberg2021], Lemma A7.1. Let `u` be any map from the smooth functions on `S` to the smooth
functions on `S`. The following conditions are equivalent.
* First three conditions, for (i): `u` is a smooth vector field `V`, that is, `u f = df(V)`, and `V`
  is then unique; in all local coordinates `z` it has the form `u f = ∑ i, c i ∂_i f`, where the
  functions `c i` are smooth on the domain of `z` and do not depend on `f`; at every point `x` it
  has this form in some local coordinates around `x`, with numbers `c i` that do not depend on `f`.
* Fourth condition, for (ii): `u` is linear and `u f² = 2 f (u f)`.
* Last two conditions, for (iii): `u (φ ∘ f) = ∑ i, (∂_i φ ∘ f) u f^i` for all smooth
  `f = (f^1, …, f^n)` and `φ`, for every `n`, including `n = 0`; the same for `n = 2` only, which
  contains the case `n = 1`. The number `n` in (iii) need not be the dimension of `S`. -/
theorem smoothOperator_tfae_vectorField [BoundarylessManifold I S] (u : C^∞⟮I, S; ℝ⟯ → C^∞⟮I, S; ℝ⟯) :
    List.TFAE [
      ∃! V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯, ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u f x = mvfderiv I f x (V x),
      ∀ (n : ℕ) (z : LocalCoordinates I S n), ∃ c : Fin n → S → ℝ, (∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (c i) z.source) ∧
        ∀ (f : C^∞⟮I, S; ℝ⟯), ∀ x ∈ z.source, u f x = ∑ i, c i x * z.coordDeriv i f x,
      ∀ x : S, ∃ (n : ℕ) (z : LocalCoordinates I S n), x ∈ z.source ∧ ∃ c : Fin n → ℝ, ∀ f : C^∞⟮I, S; ℝ⟯, u f x = ∑ i, c i * z.coordDeriv i f x,
      IsLinearMap ℝ u ∧ ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u (f * f) x = 2 * f x * u f x,
      ∀ (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (f : Fin n → C^∞⟮I, S; ℝ⟯) (x : S),
        u (smoothComp φ hφ f) x = ∑ i, partialDeriv i φ (fun k ↦ f k x) * u (f i) x,
      ∀ (φ : (Fin 2 → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (f : Fin 2 → C^∞⟮I, S; ℝ⟯) (x : S),
        u (smoothComp φ hφ f) x = ∑ i, partialDeriv i φ (fun k ↦ f k x) * u (f i) x] := by
  tfae_have 1 → 2 := by
    intro h1 n z
    obtain ⟨V, hV, -⟩ := h1
    let c : Fin n → S → ℝ := fun i y => mvfderiv I (fun w ↦ z w i) y (V y)
    refine ⟨c, ?_, ?_⟩
    · intro i x₀ hx₀
      have hproj : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ (fun v : Fin n → ℝ ↦ v i) :=
        (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).contMDiff
      have hcoord : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ z y i) z.source :=
        hproj.comp_contMDiffOn z.contMDiffOn
      exact (CovFromHessian.contMDiffAt_apply
        (hcoord.contMDiffAt (z.toOpenPartialHomeomorph.open_source.mem_nhds hx₀))
        V.contMDiff.contMDiffAt).contMDiffWithinAt
    · intro f x hx
      rw [hV f x]
      exact (mvfderiv_apply_eq_sum_coordDeriv_and_unique z hx (V x)).1 f
  tfae_have 2 → 3 := by
    intro h2 x
    obtain ⟨z, hx⟩ := (exists_localCoordinates_mem_source (I := I) x).1
    obtain ⟨c, -, hc_formula⟩ := h2 (Module.finrank ℝ E) z
    exact ⟨Module.finrank ℝ E, z, hx, fun i => c i x, fun f => hc_formula f x hx⟩
  tfae_have 3 → 5 := by
    intro h3 n φ hφ f x
    obtain ⟨m, z, hx, c, hc⟩ := h3 x
    have hchain : ∀ j : Fin m,
        z.coordDeriv j (smoothComp φ hφ f) x =
          ∑ k : Fin n, partialDeriv k φ (fun l ↦ f l x) * z.coordDeriv j (f k) x := by
      intro j
      have hcomp_md : MDifferentiableAt I 𝓘(ℝ, ℝ) (smoothComp φ hφ f : S → ℝ) x :=
        (smoothComp φ hφ f).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
      rw [← (mvfderiv_coordVector z hx j).2 _ hcomp_md]
      rw [mvfderiv_smoothComp hφ f x (z.coordVector j x)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(mvfderiv_coordVector z hx j).2 _ ((f k).contMDiff.contMDiffAt.mdifferentiableAt (by simp))]
    calc
      u (smoothComp φ hφ f) x = ∑ j, c j * z.coordDeriv j (smoothComp φ hφ f) x := hc _
      _ = ∑ j, c j * ∑ k, partialDeriv k φ (fun l ↦ f l x) * z.coordDeriv j (f k) x := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hchain j]
      _ = ∑ k, partialDeriv k φ (fun l ↦ f l x) * ∑ j, c j * z.coordDeriv j (f k) x := by
        calc
          ∑ j, c j * ∑ k, partialDeriv k φ (fun l ↦ f l x) * z.coordDeriv j (f k) x
              = ∑ j, ∑ k, c j * (partialDeriv k φ (fun l ↦ f l x) * z.coordDeriv j (f k) x) := by
                simp_rw [Finset.mul_sum]
          _ = ∑ k, ∑ j, c j * (partialDeriv k φ (fun l ↦ f l x) * z.coordDeriv j (f k) x) :=
                Finset.sum_comm
          _ = ∑ k, partialDeriv k φ (fun l ↦ f l x) * ∑ j, c j * z.coordDeriv j (f k) x := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
      _ = ∑ k, partialDeriv k φ (fun l ↦ f l x) * u (f k) x := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hc (f k)]
  tfae_have 5 → 6 := by
    intro h5 φ hφ f x
    exact h5 2 φ hφ f x
  tfae_have 6 → 4 := by
    intro h6
    have hlin : IsLinearMap ℝ u := by
      refine ⟨?_, ?_⟩
      · intro f g
        let φ : (Fin 2 → ℝ) → ℝ := fun v ↦ v 0 + v 1
        have hφ : ContDiff ℝ ∞ φ := contDiff_fin2_add
        have hsc : smoothComp φ hφ ![f, g] = f + g := by
          ext y
          simp [smoothComp, φ]
        ext x
        rw [ContMDiffMap.coe_add, Pi.add_apply]
        conv_lhs => rw [← hsc]
        rw [h6 φ hφ ![f, g] x, Fin.sum_univ_two]
        have hsum : partialDeriv 0 φ (fun k ↦ ![f, g] k x) * u (![f, g] 0) x +
            partialDeriv 1 φ (fun k ↦ ![f, g] k x) * u (![f, g] 1) x = u f x + u g x := by
          simp [φ, partialDeriv_fin2_add]
        exact hsum
      · intro c f
        let φ : (Fin 2 → ℝ) → ℝ := fun v ↦ c * v 0
        have hφ : ContDiff ℝ ∞ φ := contDiff_fin2_smul c
        have hsc : smoothComp φ hφ ![f, 0] = c • f := by
          ext y
          simp [smoothComp, φ]
        ext x
        rw [ContMDiffMap.coe_smul, Pi.smul_apply]
        conv_lhs => rw [← hsc]
        rw [h6 φ hφ ![f, 0] x, Fin.sum_univ_two]
        have hsum : partialDeriv 0 φ (fun k ↦ ![f, 0] k x) * u (![f, 0] 0) x +
            partialDeriv 1 φ (fun k ↦ ![f, 0] k x) * u (![f, 0] 1) x = c * u f x := by
          simp [φ, partialDeriv_fin2_smul]
        exact hsum
    have hsq : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u (f * f) x = 2 * f x * u f x := by
      intro f x
      let φ : (Fin 2 → ℝ) → ℝ := fun v ↦ (v 0) ^ 2
      have hφ : ContDiff ℝ ∞ φ := contDiff_fin2_sq
      have hsc : smoothComp φ hφ ![f, 0] = f * f := by
        ext y
        simp [smoothComp, φ, pow_two]
      conv_lhs => rw [← hsc]
      rw [h6 φ hφ ![f, 0] x, Fin.sum_univ_two]
      have hsum : partialDeriv 0 φ (fun k ↦ ![f, 0] k x) * u (![f, 0] 0) x +
          partialDeriv 1 φ (fun k ↦ ![f, 0] k x) * u (![f, 0] 1) x = 2 * f x * u f x := by
        have h0 : partialDeriv 0 φ (fun k ↦ ![f, 0] k x) = 2 * f x := by
          simpa [φ] using partialDeriv_fin2_sq 0 (fun k ↦ ![f, 0] k x)
        have h1 : partialDeriv 1 φ (fun k ↦ ![f, 0] k x) = 0 := by
          simpa [φ] using partialDeriv_fin2_sq 1 (fun k ↦ ![f, 0] k x)
        rw [h0, h1]
        simp
      exact hsum
    exact ⟨hlin, hsq⟩
  tfae_have 4 → 1 := by
    intro h4
    exact exists_unique_vectorField_of_linear_square u h4.1 h4.2
  tfae_finish

end VectorFields

end Kallenberg.Internal.StochasticGeometry
