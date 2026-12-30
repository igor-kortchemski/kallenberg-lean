/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Kallenberg.Internal.WienerChaos.PureSpan
public import Kallenberg.Internal.WienerChaos.WickExtension
public import Kallenberg.Internal.WienerChaos.WickOrthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Auxiliary results: Uniqueness without completeness of the index space

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. Over an
infinite-dimensional space, possibly incomplete, the pure tensors with pairwise orthogonal factors
have dense linear span, so a continuous linear map is determined by its values on them. -/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace

universe u w

namespace Kallenberg.Internal.WienerChaos

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In an infinite-dimensional real inner product space, complete or not, some unit vector is
orthogonal to any given finite set. -/
theorem OrthogonalDensity.exists_unit_orthogonal (hH : ¬ FiniteDimensional ℝ H) {F : Set H}
    (hF : F.Finite) : ∃ e : H, ‖e‖ = 1 ∧ ∀ f ∈ F, inner ℝ f e = 0 := by
  have : FiniteDimensional ℝ (Submodule.span ℝ F) := FiniteDimensional.span_of_finite ℝ hF
  have hne : (Submodule.span ℝ F)ᗮ ≠ ⊥ := by
    intro hbot
    rw [Submodule.orthogonal_eq_bot_iff] at hbot
    apply hH
    refine FiniteDimensional.of_surjective (Submodule.span ℝ F).subtype fun x ↦ ?_
    exact ⟨⟨x, hbot ▸ Submodule.mem_top⟩, rfl⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(‖x‖⁻¹ : ℝ) • x, ?_, fun f hf ↦ ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  · rw [real_inner_smul_right,
      (Submodule.mem_orthogonal _ _).mp hx f (Submodule.subset_span hf), mul_zero]

/-- Moving the factors of a pure tensor along a direction orthogonal to finitely many vectors does
not change its pairing with a given finite combination of pure tensors. -/
private theorem exists_finite_inner_eq {n : ℕ} (h : Fin n → H) (d : Fin n → ℝ)
    {v : HilbertTensorPower H n}
    (hv : v ∈ Submodule.span ℝ (Set.range (pureTensor (H := H) (n := n)))) :
    ∃ F : Set H, F.Finite ∧ ∀ e : H, (∀ f ∈ F, inner ℝ f e = 0) →
      inner ℝ v (pureTensor fun k ↦ h k + d k • e) = inner ℝ v (pureTensor h) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      refine ⟨Set.range a, Set.finite_range a, fun e he ↦ ?_⟩
      rw [PureSpan.inner_pure, PureSpan.inner_pure]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [inner_add_right, real_inner_smul_right, he _ (Set.mem_range_self k), mul_zero, add_zero]
  | zero => exact ⟨∅, Set.finite_empty, fun e _ ↦ by simp only [inner_zero_left]⟩
  | add x y _ _ hx hy =>
      obtain ⟨F, hF, hFe⟩ := hx
      obtain ⟨G, hG, hGe⟩ := hy
      refine ⟨F ∪ G, hF.union hG, fun e he ↦ ?_⟩
      rw [inner_add_left, inner_add_left, hFe e fun f hf ↦ he f (Or.inl hf),
        hGe e fun f hf ↦ he f (Or.inr hf)]
  | smul c x _ hx =>
      obtain ⟨F, hF, hFe⟩ := hx
      exact ⟨F, hF, fun e he ↦ by rw [real_inner_smul_left, real_inner_smul_left, hFe e he]⟩

/-- Moving the factors along a fresh unit direction adds a product of coefficients to each inner
product. -/
private theorem inner_shift {n : ℕ} {h : Fin n → H} {e : H} (d : Fin n → ℝ) (he : ‖e‖ = 1)
    (heh : ∀ k, inner ℝ (h k) e = 0) (k l : Fin n) :
    inner ℝ (h k + d k • e) (h l + d l • e) = inner ℝ (h k) (h l) + d k * d l := by
  have hel : inner ℝ e (h l) = 0 := by rw [real_inner_comm, heh]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, heh, hel, real_inner_self_eq_norm_sq, he]
  ring

/-- If a tensor is orthogonal to a pure tensor after every shift of its factors along fresh unit
directions with fixed coefficients, then it is orthogonal to the pure tensor itself. -/
private theorem inner_eq_zero_of_shift (hH : ¬ FiniteDimensional ℝ H) {n : ℕ}
    {z : HilbertTensorPower H n} (h : Fin n → H) (d : Fin n → ℝ)
    (hz : ∀ e : H, ‖e‖ = 1 → (∀ k, inner ℝ (h k) e = 0) →
      inner ℝ z (pureTensor fun k ↦ h k + d k • e) = 0) :
    inner ℝ z (pureTensor h) = 0 := by
  set M : ℝ := √(∏ k, (inner ℝ (h k) (h k) + d k * d k)) + ‖pureTensor h‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have key : ∀ ε > 0, |inner ℝ z (pureTensor h)| ≤ ε * M := by
    intro ε hε
    have hmem : z ∈ closure
        (Submodule.span ℝ (Set.range (pureTensor (H := H) (n := n))) : Set _) := by
      rw [← Submodule.topologicalClosure_coe, PureSpan.dense]
      trivial
    obtain ⟨v, hv, hzv⟩ := Metric.mem_closure_iff.mp hmem ε hε
    obtain ⟨F, hF, hFe⟩ := exists_finite_inner_eq h d hv
    obtain ⟨e, he, heF⟩ := OrthogonalDensity.exists_unit_orthogonal hH
      (hF.union (Set.finite_range h))
    have heh : ∀ k, inner ℝ (h k) e = 0 := fun k ↦ heF _ (Or.inr (Set.mem_range_self k))
    have hv' := hFe e fun f hf ↦ heF f (Or.inl hf)
    have hz' := hz e he heh
    set y : HilbertTensorPower H n := pureTensor fun k ↦ h k + d k • e with hy
    have hnorm : ‖y‖ = √(∏ k, (inner ℝ (h k) (h k) + d k * d k)) := by
      rw [norm_eq_sqrt_real_inner, hy, PureSpan.inner_pure]
      simp only [inner_shift d he heh]
    have heq : inner ℝ z (pureTensor h) = - inner ℝ (z - v) (y - pureTensor h) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hz', hv']
      ring
    rw [heq, abs_neg]
    calc |inner ℝ (z - v) (y - pureTensor h)| ≤ ‖z - v‖ * ‖y - pureTensor h‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ε * M := by
          refine mul_le_mul (dist_eq_norm z v ▸ hzv.le) ?_ (norm_nonneg _) hε.le
          exact (norm_sub_le _ _).trans_eq (by rw [hnorm])
  by_contra hne
  have hpos : 0 < |inner ℝ z (pureTensor h)| := abs_pos.mpr hne
  have h1 := key (|inner ℝ z (pureTensor h)| / (2 * (M + 1))) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  nlinarith

/-- Over an infinite-dimensional real inner product space, a tensor orthogonal to all pure tensors
with pairwise orthogonal factors is orthogonal to every pure tensor. -/
theorem OrthogonalDensity.inner_pureTensor_eq_zero (hH : ¬ FiniteDimensional ℝ H) {n : ℕ}
    {z : HilbertTensorPower H n}
    (hz : ∀ h : Fin n → H, Pairwise (fun i j ↦ inner ℝ (h i) (h j) = 0) →
      inner ℝ z (pureTensor h) = 0) (h : Fin n → H) :
    inner ℝ z (pureTensor h) = 0 := by
  classical
  suffices hs : ∀ (s : Finset (Fin n × Fin n)) (h : Fin n → H),
      (∀ i j, i ≠ j → (i, j) ∉ s → (j, i) ∉ s → inner ℝ (h i) (h j) = 0) →
        inner ℝ z (pureTensor h) = 0 from
    hs Finset.univ h fun i j _ hij ↦ absurd (Finset.mem_univ _) hij
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro h hh
      exact hz h fun i j hij ↦ hh i j hij (Finset.notMem_empty _) (Finset.notMem_empty _)
  | insert a s _ ih =>
      obtain ⟨i, j⟩ := a
      intro h hh
      by_cases hij : i = j
      · subst hij
        refine ih h fun k l hkl hk hl ↦ hh k l hkl ?_ ?_
        · rw [Finset.mem_insert, not_or]
          exact ⟨fun H ↦ hkl ((Prod.ext_iff.mp H).1.trans (Prod.ext_iff.mp H).2.symm), hk⟩
        · rw [Finset.mem_insert, not_or]
          exact ⟨fun H ↦ hkl ((Prod.ext_iff.mp H).2.trans (Prod.ext_iff.mp H).1.symm), hl⟩
      · let d : Fin n → ℝ := fun k ↦ if k = i then 1 else if k = j then -inner ℝ (h i) (h j) else 0
        have hdi : d i = 1 := ite_eq_left rfl
        have hdj : d j = -inner ℝ (h i) (h j) := by
          simp only [d, ite_eq_right (Ne.symm hij), ite_true]
        have hd : ∀ k, k ≠ i → k ≠ j → d k = 0 := fun k hki hkj ↦ by
          simp only [d, ite_eq_right hki, ite_eq_right hkj]
        refine inner_eq_zero_of_shift hH h d fun e he heh ↦ ih _ fun k l hkl hk hl ↦ ?_
        rw [inner_shift d he heh]
        by_cases h1 : k = i ∧ l = j
        · obtain ⟨rfl, rfl⟩ := h1
          rw [hdi, hdj]
          ring
        by_cases h2 : k = j ∧ l = i
        · obtain ⟨rfl, rfl⟩ := h2
          rw [hdi, hdj, real_inner_comm]
          ring
        have hdd : d k * d l = 0 := by
          by_cases hki : k = i
          · rw [hd l (fun H ↦ hkl (hki.trans H.symm)) (fun H ↦ h1 ⟨hki, H⟩), mul_zero]
          by_cases hkj : k = j
          · rw [hd l (fun H ↦ h2 ⟨hkj, H⟩) (fun H ↦ hkl (hkj.trans H.symm)), mul_zero]
          rw [hd k hki hkj, zero_mul]
        rw [hdd, add_zero]
        refine hh k l hkl ?_ ?_
        · rw [Finset.mem_insert, not_or]
          exact ⟨fun H ↦ h1 (Prod.ext_iff.mp H), hk⟩
        · rw [Finset.mem_insert, not_or]
          exact ⟨fun H ↦ h2 (Prod.ext_iff.mp H).symm, hl⟩

/-- Over an infinite-dimensional real inner product space, complete or not, the pure tensors with
pairwise orthogonal factors have dense linear span in every completed tensor power. -/
theorem OrthogonalDensity.dense (hH : ¬ FiniteDimensional ℝ H) (n : ℕ) :
    (Submodule.span ℝ {x : HilbertTensorPower H n | ∃ h : Fin n → H,
      Pairwise (fun i j ↦ inner ℝ (h i) (h j) = 0) ∧ pureTensor h = x}).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro z hz
  have hpure := OrthogonalDensity.inner_pureTensor_eq_zero hH (z := z) fun h hh ↦ by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hz _ (Submodule.subset_span ⟨h, hh, rfl⟩)
  refine inner_self_eq_zero (𝕜 := ℝ).mp ?_
  refine PureSpan.induction (C := fun x ↦ inner ℝ z x = 0) ?_ hpure (inner_zero_right _) ?_ ?_ z
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro x y hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro c x hx
    rw [real_inner_smul_right, hx, mul_zero]

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Theorem 14.21: on an infinite-dimensional real inner product space, the
orthogonal-pure-tensor identity determines a unique continuous linear integral at each order. It is
not needed that the space is separable. -/
theorem existsUnique_multipleWienerItoIntegral {ζ : H → Ω → ℝ}
    (hζ : IsIsonormal ζ P) (hH : ¬ FiniteDimensional ℝ H) (n : ℕ) :
    ∃! J : HilbertTensorPower H n →L[ℝ] Lp ℝ 2 P,
      ∀ h : Fin n → H, Pairwise (fun i j ↦ inner ℝ (h i) (h j) = 0) →
        J (pureTensor h) =ᵐ[P] fun ω ↦ ∏ i, ζ (h i) ω := by
  obtain ⟨J, hJ, -⟩ := IsIsonormal_existsUnique_wickProduct_extension hζ n
  have hJ' : ∀ h : Fin n → H, Pairwise (fun i j ↦ inner ℝ (h i) (h j) = 0) →
      J (pureTensor h) =ᵐ[P] fun ω ↦ ∏ i, ζ (h i) ω := fun h hh ↦
    (hJ h).trans (.of_forall (wickProduct_of_pairwise_orthogonal ζ h hh))
  refine ⟨J, hJ', fun K hK ↦ ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (OrthogonalDensity.dense hH n)) ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact Lp.ext ((hK h hh).trans (hJ' h hh).symm)

end Kallenberg.Internal.WienerChaos
