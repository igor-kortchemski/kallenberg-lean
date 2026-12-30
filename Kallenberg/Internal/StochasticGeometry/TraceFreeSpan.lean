/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.Internal.StochasticGeometry.TraceBasis
import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Auxiliary results: Pointwise trace-free quadratic forms

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TraceClocks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- In normal coordinates at `x`, the coordinate vectors form an orthonormal basis of the tangent
space for the metric. -/
private theorem exists_orthonormalBasis_of_isNormalAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    {n : ℕ} {ρ : SmoothRiemannianMetric I S} {x : S} {z : LocalCoordinates I S n}
    (hz : z.IsNormalAt ρ x) :
    ∃ e : Module.Basis (Fin n) ℝ (TangentSpace I x),
      ∀ i j, ρ.inner x (e i) (e j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨A, hA⟩ := CoordinateFrame.mvfderiv_isInvertible z hz.mem_source
  let L : (Fin n → ℝ) ≃ₗ[ℝ] TangentSpace I x := A.symm.toLinearEquiv
  refine ⟨(Pi.basisFun ℝ (Fin n)).map L, ?_⟩
  have he_coord : ∀ i : Fin n, ((Pi.basisFun ℝ (Fin n)).map L) i = z.coordVector i x := by
    intro i
    simp only [Module.Basis.map_apply, Pi.basisFun_apply, L, ContinuousLinearEquiv.coe_toLinearEquiv,
      LocalCoordinates.coordVector]
    have hinv : (mvfderiv I z x).inverse = A.symm := by
      rw [← hA]
      exact ContinuousLinearMap.inverse_equiv A
    rw [hinv]
    rfl
  intro i j
  have hM := congrFun (congrFun hz.metricMatrix_eq_one i) j
  simpa [LocalCoordinates.metricMatrix, Matrix.one_apply, he_coord] using hM

/-- Expansion of a bilinear form on the diagonal in an orthonormal basis. -/
private theorem orthonormal_expansion
    {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (g : V →L[ℝ] V →L[ℝ] ℝ) (hg : ∀ u v, g u v = g v u)
    (e : Module.Basis (Fin n) ℝ V) (he : ∀ i j, g (e i) (e j) = if i = j then 1 else 0)
    (b : V →L[ℝ] V →L[ℝ] ℝ) (w : V) :
    b w w = ∑ i : Fin n, ∑ j : Fin n, b (e i) (e j) * (g (e i) w * g (e j) w) := by
  let α : Fin n → ℝ := fun i => g (e i) w
  have hcoord : ∀ i, e.repr w i = α i := by
    intro i
    calc
      e.repr w i = ∑ j, e.repr w j * (if j = i then 1 else 0) := by simp
      _ = ∑ j, e.repr w j * g (e j) (e i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [he j i]
      _ = g (∑ j, e.repr w j • e j) (e i) := by
          simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      _ = g w (e i) := by rw [e.sum_repr w]
      _ = α i := by rw [hg w (e i)]
  have hw : w = ∑ i, α i • e i := by
    conv_lhs => rw [← e.sum_repr w]
    exact Finset.sum_congr rfl fun i _ => by rw [hcoord i]
  have hb1 : b (∑ i, α i • e i) = ∑ i, α i • b (e i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
  have hb2 (i : Fin n) : b (e i) (∑ j, α j • e j) = ∑ j, α j * b (e i) (e j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have hs1 : (∑ i, α i • b (e i)) (∑ j, α j • e j) =
      ∑ i, α i * (b (e i) (∑ j, α j • e j)) := by
    rw [sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_apply, smul_eq_mul]
  calc
    b w w = b (∑ i, α i • e i) (∑ j, α j • e j) := by rw [hw]
    _ = (∑ i, α i • b (e i)) (∑ j, α j • e j) := by rw [hb1]
    _ = ∑ i, α i * (b (e i) (∑ j, α j • e j)) := hs1
    _ = ∑ i, α i * (∑ j, α j * b (e i) (e j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb2 i]
    _ = ∑ i, ∑ j, α i * (α j * b (e i) (e j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, b (e i) (e j) * (α i * α j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring

/-- Split a double sum on the diagonal and the off-diagonal. -/
private lemma sum_split_diag_off {n : ℕ} (F : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, F i j =
      (∑ i : Fin n, F i i) + ∑ p : Fin n × Fin n, if p.1 = p.2 then 0 else F p.1 p.2 := by
  have hrow : ∀ i : Fin n, ∑ j : Fin n, F i j =
      F i i + ∑ j : Fin n, if i = j then 0 else F i j := by
    intro i
    calc
      ∑ j, F i j = ∑ j, ((if i = j then F i j else 0) + (if i = j then 0 else F i j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j <;> simp [h]
      _ = (∑ j, if i = j then F i j else 0) + ∑ j, if i = j then 0 else F i j :=
        Finset.sum_add_distrib
      _ = F i i + ∑ j, if i = j then 0 else F i j := by simp
  calc
    ∑ i, ∑ j, F i j = ∑ i, (F i i + ∑ j, if i = j then 0 else F i j) :=
      Finset.sum_congr rfl fun i _ => hrow i
    _ = (∑ i, F i i) + ∑ i, ∑ j, if i = j then 0 else F i j := Finset.sum_add_distrib
    _ = (∑ i, F i i) + ∑ p : Fin n × Fin n, if p.1 = p.2 then 0 else F p.1 p.2 := by
      have hprod : (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else F i j) =
          ∑ p : Fin n × Fin n, if p.1 = p.2 then 0 else F p.1 p.2 := by
        simpa using (Fintype.sum_prod_type (fun p : Fin n × Fin n =>
          if p.1 = p.2 then 0 else F p.1 p.2)).symm
      rw [hprod]

/-- Decomposition of the diagonal value of a trace-free bilinear form in an orthonormal basis
into orthogonal rank-one terms. -/
private theorem orthonormal_split
    {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (g : V →L[ℝ] V →L[ℝ] ℝ) (hg : ∀ u v, g u v = g v u)
    (e : Module.Basis (Fin n) ℝ V) (he : ∀ i j, g (e i) (e j) = if i = j then 1 else 0)
    (b : V →L[ℝ] V →L[ℝ] ℝ) (htrace : ∑ i, b (e i) (e i) = 0)
    (k : Fin n) (w : V) :
    b w w = (∑ i : Fin n, b (e i) (e i) * (g (e i + e k) w * g (e i - e k) w)) +
      ∑ p : Fin n × Fin n,
        if p.1 = p.2 then 0 else b (e p.1) (e p.2) * (g (e p.1) w * g (e p.2) w) := by
  let α : Fin n → ℝ := fun i => g (e i) w
  have hexp := orthonormal_expansion g hg e he b w
  have hsplit := sum_split_diag_off (fun i j => b (e i) (e j) * (α i * α j))
  have hdiag : (∑ i : Fin n, b (e i) (e i) * (α i * α i)) =
      ∑ i : Fin n, b (e i) (e i) * (g (e i + e k) w * g (e i - e k) w) := by
    have h1 : (∑ i : Fin n, b (e i) (e i) * (α i * α i)) =
        ∑ i : Fin n, b (e i) (e i) * ((α i * α i) - (α k * α k)) := by
      have hsub : (∑ i : Fin n, b (e i) (e i) * ((α i * α i) - (α k * α k))) =
          (∑ i : Fin n, b (e i) (e i) * (α i * α i)) -
            (∑ i : Fin n, b (e i) (e i)) * (α k * α k) := by
        calc
          ∑ i, b (e i) (e i) * ((α i * α i) - (α k * α k))
              = ∑ i, (b (e i) (e i) * (α i * α i) - b (e i) (e i) * (α k * α k)) := by
                  refine Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i, b (e i) (e i) * (α i * α i)) -
                ∑ i, b (e i) (e i) * (α k * α k) := by
                  rw [Finset.sum_sub_distrib]
          _ = (∑ i, b (e i) (e i) * (α i * α i)) -
                (∑ i, b (e i) (e i)) * (α k * α k) := by
                  rw [Finset.sum_mul]
      rw [hsub, htrace, zero_mul, sub_zero]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hplus : g (e i + e k) w = α i + α k := by
      rw [map_add, add_apply]
    have hminus : g (e i - e k) w = α i - α k := by
      rw [map_sub, sub_apply]
    rw [hplus, hminus]
    ring
  calc
    b w w = ∑ i, ∑ j, b (e i) (e j) * (α i * α j) := hexp
    _ = (∑ i, b (e i) (e i) * (α i * α i)) +
          ∑ p : Fin n × Fin n,
            if p.1 = p.2 then 0 else b (e p.1) (e p.2) * (α p.1 * α p.2) := hsplit
    _ = (∑ i, b (e i) (e i) * (g (e i + e k) w * g (e i - e k) w)) +
          ∑ p : Fin n × Fin n,
            if p.1 = p.2 then 0 else b (e p.1) (e p.2) * (g (e p.1) w * g (e p.2) w) := by
        rw [hdiag]

/-- A trace-free bilinear form on a finite-dimensional real tangent space is a finite sum of
rank-one forms with orthogonal factors. -/
theorem TraceFreeSpan.span
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
    (ρ : SmoothRiemannianMetric I S) (x : S)
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hb : metricTrace ρ x b = 0) :
    ∃ (n : ℕ) (u v : Fin n → TangentSpace I x) (a : Fin n → ℝ),
      (∀ i, ρ.inner x (u i) (v i) = 0) ∧
        ∀ w, b w w = ∑ i, a i * (ρ.inner x (u i) w * ρ.inner x (v i) w) := by
  classical
  obtain ⟨z, hz⟩ := exists_isNormalAt ρ x
  obtain ⟨e, he⟩ := exists_orthonormalBasis_of_isNormalAt hz
  have htrace : ∑ i, b (e i) (e i) = 0 := by
    rw [← metricTrace_eq_sum ρ x e he b]
    exact hb
  by_cases hd : Module.finrank ℝ E = 0
  · refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro w
      rw [orthonormal_expansion (ρ.inner x) (fun u v => ρ.symm x u v) e he b w]
      simp [hd]
  · have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
    let k : Fin (Module.finrank ℝ E) := ⟨0, hn⟩
    let ι := Fin (Module.finrank ℝ E) ⊕ (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))
    let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let uι : ι → TangentSpace I x := fun i =>
      match i with
      | Sum.inl i => e i + e k
      | Sum.inr p => if p.1 = p.2 then 0 else e p.1
    let vι : ι → TangentSpace I x := fun i =>
      match i with
      | Sum.inl i => e i - e k
      | Sum.inr p => if p.1 = p.2 then 0 else e p.2
    let aι : ι → ℝ := fun i =>
      match i with
      | Sum.inl i => b (e i) (e i)
      | Sum.inr p => if p.1 = p.2 then 0 else b (e p.1) (e p.2)
    let u : Fin (Fintype.card ι) → TangentSpace I x := fun j => uι (eι.symm j)
    let v : Fin (Fintype.card ι) → TangentSpace I x := fun j => vι (eι.symm j)
    let a : Fin (Fintype.card ι) → ℝ := fun j => aι (eι.symm j)
    refine ⟨Fintype.card ι, u, v, a, ?_, ?_⟩
    · intro j
      change ρ.inner x (uι (eι.symm j)) (vι (eι.symm j)) = 0
      cases h : eι.symm j with
      | inl i =>
          change ρ.inner x (e i + e k) (e i - e k) = 0
          rw [map_add, add_apply, map_sub, map_sub, he i i, he i k, he k i, he k k]
          by_cases hik : i = k
          · subst hik
            simp
          · have hki : k ≠ i := Ne.symm hik
            simp [hik, hki]
      | inr p =>
          change ρ.inner x (if p.1 = p.2 then 0 else e p.1)
            (if p.1 = p.2 then 0 else e p.2) = 0
          by_cases hp : p.1 = p.2
          · simp [hp]
          · simp [hp, he p.1 p.2]
    · intro w
      let G : ι → ℝ := fun i =>
        aι i * (ρ.inner x (uι i) w * ρ.inner x (vι i) w)
      have htarget : (∑ j : Fin (Fintype.card ι),
          a j * (ρ.inner x (u j) w * ρ.inner x (v j) w)) = ∑ i : ι, G i := by
        simpa [G, u, v, a] using Equiv.sum_comp eι.symm G
      rw [htarget, Fintype.sum_sum_type G]
      rw [orthonormal_split (ρ.inner x) (fun u v => ρ.symm x u v) e he b htrace k w]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.1 = p.2 <;> simp [G, uι, vι, aι, hp]

end Kallenberg.Internal.StochasticGeometry
