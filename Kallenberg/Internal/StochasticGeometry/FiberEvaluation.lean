/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
import Kallenberg.Internal.StochasticGeometry.FormBundles
import Kallenberg.Internal.StochasticGeometry.FrameCalculus
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-! # Auxiliary results: Pointwise representation of positive operators

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricRateOperators`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- In the tangent frame at `x₀`, every bilinear form `A` on the model space extends to the smooth
bilinear form `q A`, constant in the frame up to one fixed smooth function `q ≥ 0`, supported in the
domain of the frame, with `q x₀ = 1`. -/
theorem FiberEvaluation.exists_extension [T2Space S] (x₀ : S) :
    ∃ (q : C^∞⟮I, S; ℝ⟯) (T : (E →L[ℝ] E →L[ℝ] ℝ) → SmoothBilinearForm I S),
      tsupport q ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet ∧ (∀ y, 0 ≤ q y) ∧ q x₀ = 1 ∧
        ∀ A y, ∀ u v : TangentSpace I y, T A y u v =
          q y * A ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y u)
            ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y v) := by
  set e := trivializationAt E (TangentSpace I) x₀ with he
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  obtain ⟨q, -, hq, hq01, hq1⟩ := SmoothCutoff.cutoff I (isCompact_singleton (x := x₀)) e.open_baseSet
    (Set.singleton_subset_iff.2 hx₀)
  have key : ∀ A : E →L[ℝ] E →L[ℝ] ℝ, ∃ b : SmoothBilinearForm I S, ∀ y, ∀ u v : TangentSpace I y,
      b y u v = q y * A (e.continuousLinearMapAt ℝ y u) (e.continuousLinearMapAt ℝ y v) := by
    intro A
    obtain ⟨b, hb⟩ := FrameCalculus.exists_smoothBilinearForm_eq (I := I) (S := S)
      (fun y ↦ q y • ((e.continuousLinearMapAt ℝ y).precomp ℝ).comp (A.comp (e.continuousLinearMapAt ℝ y)))
      fun x v w hv hw ↦ by
        by_cases hx : x ∈ tsupport q
        · have hxe := hq hx
          have h1 : ∀ v : ∀ y : S, TangentSpace I y,
              ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, v y⟩ : TangentBundle I S)) x →
                ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y ↦ e.continuousLinearMapAt ℝ y (v y)) x := by
            intro v hv
            refine ((e.contMDiffAt_section_iff hxe).1 hv).congr_of_eventuallyEq ?_
            filter_upwards [e.open_baseSet.mem_nhds hxe] with y hy
            exact e.continuousLinearMapAt_apply_of_mem ℝ hy (v y)
          have h2 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (fun y ↦ A (e.continuousLinearMapAt ℝ y (v y))) x :=
            A.contMDiff.contMDiffAt.comp x (h1 v hv.self_of_nhds)
          exact (q.contMDiff x).mul (h2.clm_apply (h1 w hw.self_of_nhds))
        · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [(isClosed_tsupport q).isOpen_compl.mem_nhds hx] with y hy
          change q y * _ = 0
          rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact ⟨b, fun y u v ↦ by rw [hb]; rfl⟩
  choose T hT using key
  exact ⟨q, T, hq, fun y ↦ (hq01 y).1, hq1.self_of_nhdsSet x₀ rfl, hT⟩

/-- An operator that is linear over the smooth functions vanishes at `x` on every smooth bilinear
form that vanishes at `x`. -/
theorem FiberEvaluation.apply_eq_zero [T2Space S] {L : SmoothBilinearForm I S →ₗ[ℝ] C^∞⟮I, S; ℝ⟯}
    (hL : ∀ (f : C^∞⟮I, S; ℝ⟯) (b b' : SmoothBilinearForm I S), (∀ x, b' x = f x • b x) → ∀ x, L b' x = f x * L b x)
    {b : SmoothBilinearForm I S} {x : S} (hb : b x = 0) : L b x = 0 := by
  classical
  obtain ⟨q, T, hq, -, hq1, hT⟩ := FiberEvaluation.exists_extension (I := I) x
  set e := trivializationAt E (TangentSpace I) x with he
  let β := Module.finBasis ℝ E
  let κ : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦ LinearMap.toContinuousLinearMap (β.coord i)
  let w : Fin (Module.finrank ℝ E) → ∀ y : S, TangentSpace I y := fun i ↦ (q : S → ℝ) • e.localFrame β i
  have hw : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ fun y ↦ Bundle.TotalSpace.mk' E y (w i y) := fun i ↦
    ContMDiffOn.smul_section_of_tsupport q.contMDiff.contMDiffOn e.open_baseSet hq
      (e.contMDiffOn_localFrame_baseSet ∞ β i)
  have hg : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y ↦ b y (w i y) (w j y) := fun i j y ↦ by
    have h := ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ) (E₃ := fun _ : S ↦ ℝ)
      (b.contMDiff y) (hw i y) (hw j y)
    exact (Bundle.contMDiffAt_section y).1 h
  let g : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → C^∞⟮I, S; ℝ⟯ := fun i j ↦ ⟨_, hg i j⟩
  let r : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → SmoothBilinearForm I S := fun i j ↦
    FormBundles.mulTwo (g i j) (T ((κ i).smulRight (κ j)))
  have hsum : FormBundles.mulTwo (q * q * q) b = ∑ i, ∑ j, r i j := by
    ext y u v
    let ev : SmoothBilinearForm I S →+ ℝ :=
      { toFun := fun b ↦ b y u v
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    change q y * q y * q y * b y u v = ev (∑ i, ∑ j, r i j)
    simp only [map_sum]
    have hr : ∀ i j, ev (r i j) = b y (w i y) (w j y) *
        (q y * (κ i (e.continuousLinearMapAt ℝ y u) * κ j (e.continuousLinearMapAt ℝ y v))) := fun i j ↦
      congrArg (b y (w i y) (w j y) * ·) (hT _ y u v)
    simp only [hr]
    by_cases hy : y ∈ e.baseSet
    · have hexp : ∀ u : TangentSpace I y, u = ∑ i, κ i (e.continuousLinearMapAt ℝ y u) • e.localFrame β i y := by
        intro u
        conv_lhs => rw [← e.symmL_continuousLinearMapAt (R := ℝ) hy u, ← β.sum_repr (e.continuousLinearMapAt ℝ y u), map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
        congr 1
        simp [Bundle.Trivialization.basisAt, hy]
      have hw' : ∀ i, w i y = q y • e.localFrame β i y := fun _ ↦ rfl
      conv_lhs => rw [hexp u, hexp v]
      simp only [hw', map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · have h0 : q y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hq h)
      simp [h0]
  have h1 : L (FormBundles.mulTwo (q * q * q) b) x = L b x := by
    rw [hL (q * q * q) b _ (fun _ ↦ rfl) x]
    change q x * q x * q x * L b x = _
    rw [hq1]
    ring
  have h2 : ∀ i j, L (r i j) x = 0 := fun i j ↦ by
    rw [hL (g i j) _ (r i j) (fun _ ↦ rfl) x]
    change b x (w i x) (w j x) * _ = 0
    rw [hb]
    exact zero_mul _
  let ℓ : SmoothBilinearForm I S →+ ℝ :=
    { toFun := fun b ↦ L b x
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun b b' ↦ by rw [map_add]; rfl }
  rw [← h1, hsum]
  change ℓ (∑ i, ∑ j, r i j) = 0
  simp only [map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ h2 i j

/-- For an operator that is linear over the smooth functions, the value `L b x` depends only on the
bilinear form `b x`. -/
theorem FiberEvaluation.apply_congr [T2Space S] {L : SmoothBilinearForm I S →ₗ[ℝ] C^∞⟮I, S; ℝ⟯}
    (hL : ∀ (f : C^∞⟮I, S; ℝ⟯) (b b' : SmoothBilinearForm I S), (∀ x, b' x = f x • b x) → ∀ x, L b' x = f x * L b x)
    {b b' : SmoothBilinearForm I S} {x : S} (hb : b x = b' x) : L b x = L b' x := by
  have h : L (b - b') x = 0 := FiberEvaluation.apply_eq_zero hL (by
    change b x - b' x = 0
    rw [hb, sub_self])
  rw [map_sub] at h
  exact sub_eq_zero.1 h

/-- Every bilinear form on the tangent space at `x` is the value at `x` of a smooth bilinear form.
If `b' (u, v) = b (v, u)`, the extensions of `b` and `b'` can be chosen with the same relation, and
if `b` is nonnegative on the diagonal, so is its extension. -/
theorem FiberEvaluation.exists_smoothBilinearForm_apply_eq [T2Space S] (x : S) :
    ∃ B : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) → SmoothBilinearForm I S, (∀ b, B b x = b) ∧
      (∀ b b', (∀ u v, b' u v = b v u) → ∀ (y : S) (u v : TangentSpace I y), B b' y u v = B b y v u) ∧
        ∀ b, (∀ u, 0 ≤ b u u) → ∀ (y : S) (u : TangentSpace I y), 0 ≤ B b y u u := by
  obtain ⟨q, T, -, hq0, hq1, hT⟩ := FiberEvaluation.exists_extension (I := I) x
  set e := trivializationAt E (TangentSpace I) x with he
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let A : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) → E →L[ℝ] E →L[ℝ] ℝ := fun b ↦
    ((e.symmL ℝ x).precomp ℝ).comp (b.comp (e.symmL ℝ x))
  have hA : ∀ b u v, A b u v = b (e.symmL ℝ x u) (e.symmL ℝ x v) := fun _ _ _ ↦ rfl
  refine ⟨fun b ↦ T (A b), fun b ↦ ?_, fun b b' h y u v ↦ ?_, fun b h y u ↦ ?_⟩
  · ext u v
    rw [hT, hq1, one_mul, hA, e.symmL_continuousLinearMapAt hx, e.symmL_continuousLinearMapAt hx]
  · rw [hT, hT, hA, hA, h]
  · rw [hT, hA]
    exact mul_nonneg (hq0 y) (h _)

/-- Check of `IsRateOperator`: these are the maps `L b (x) = ⟨c(x), b(x)⟩`, for a smooth field `c`
of symmetric, nonnegative tensors, which `L` determines. -/
theorem isRateOperator_iff_existsUnique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    (L : SmoothBilinearForm I S →ₗ[ℝ] C^∞⟮I, S; ℝ⟯) :
    IsRateOperator L ↔ ∃! c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ, IsSmoothTensorField I c ∧
      (∀ x, ∀ b b' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u v, b' u v = b v u) → c x b' = c x b) ∧
        (∀ x, ∀ b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u, 0 ≤ b u u) → 0 ≤ c x b) ∧ ∀ b x, L b x = c x (b x) := by
  constructor
  · intro hL
    choose B hB hBsymm hBnonneg using fun x : S ↦ FiberEvaluation.exists_smoothBilinearForm_apply_eq (I := I) x
    let c₀ : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ := fun x ↦
      { toFun := fun b ↦ L (B x b) x
        map_add' := fun b b' ↦ by
          have h : L (B x (b + b')) x = L (B x b + B x b') x := FiberEvaluation.apply_congr hL.smul (by
            change _ = B x b x + B x b' x
            rw [hB, hB, hB])
          rw [h, map_add]
          rfl
        map_smul' := fun a b ↦ by
          have h : L (B x (a • b)) x = L (a • B x b) x := FiberEvaluation.apply_congr hL.smul (by
            change _ = a • B x b x
            rw [hB, hB])
          rw [h, map_smul]
          rfl }
    let c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ := fun x ↦
      ⟨c₀ x, (c₀ x).continuous_of_finiteDimensional⟩
    have hc : ∀ x b, c x b = L (B x b) x := fun _ _ ↦ rfl
    have hrep : ∀ b x, L b x = c x (b x) := fun b x ↦ by
      rw [hc]
      exact FiberEvaluation.apply_congr hL.smul (hB x (b x)).symm
    refine ⟨c, ⟨fun b ↦ ?_, fun x b b' h ↦ ?_, fun x b h ↦ ?_, hrep⟩, fun c' hc' ↦ ?_⟩
    · exact (L b).contMDiff.congr fun x ↦ (hrep b x).symm
    · rw [hc, hc, hL.symm _ _ (hBsymm x b b' h)]
    · exact hL.nonneg _ (hBnonneg x b h) x
    · funext x
      ext1 b
      rw [hc, hc'.2.2.2 (B x b) x, hB]
  · rintro ⟨c, ⟨-, hsymm, hnonneg, hrep⟩, -⟩
    refine ⟨fun f b b' h x ↦ ?_, fun b b' h ↦ ?_, fun b h x ↦ ?_⟩
    · rw [hrep, hrep, h, map_smul, smul_eq_mul]
    · ext x
      rw [hrep, hrep]
      exact hsymm x _ _ (h x)
    · rw [hrep]
      exact hnonneg x _ (h x)

end Kallenberg.Internal.StochasticGeometry
