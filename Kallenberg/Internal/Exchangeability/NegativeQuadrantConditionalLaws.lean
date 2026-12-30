/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.ArrayUniform
public import Kallenberg.Internal.Exchangeability.ShellFieldChecks
public import Kallenberg.Internal.Conditioning.ConditionalIndependence
public import Kallenberg.Internal.Conditioning.Disintegration
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Auxiliary results: Conditional laws given the negative quadrant

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.DissociatedArrays`.

The conditional probability `p` of a block event given the negative quadrant and its conditional
probability `q` given `α` are compared in `L²`. The indicators of the event on the diagonal blocks
have constant scalar products, and the only analytic input is that the common scalar product of the
terms of such a sequence is nonnegative (`nonneg_of_forall_inner_eq`). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-- The unit interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Sequences with constant scalar products -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If the vectors of an infinite sequence have the same norm and constant mutual scalar products,
this constant is nonnegative. -/
theorem nonneg_of_forall_inner_eq {f : ℕ → H} {b e : ℝ} (hb : ∀ k, ⟪f k, f k⟫ = b) (he : ∀ k l, k ≠ l → ⟪f k, f l⟫ = e) : 0 ≤ e := by
  by_contra! hneg
  have hsum (N : ℕ) : ⟪∑ k ∈ Finset.range N, f k, ∑ l ∈ Finset.range N, f l⟫ = N * b + N * (N - 1) * e := by
    have h1 (k l : ℕ) : ⟪f k, f l⟫ = e + if k = l then b - e else 0 := by
      split_ifs with h
      · rw [h, hb]; ring
      · rw [he k l h, add_zero]
    have h2 (k : ℕ) (hk : k ∈ Finset.range N) : ∑ l ∈ Finset.range N, ⟪f k, f l⟫ = N * e + (b - e) := by
      simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_ite_eq, hk, ite_true]
    simp only [sum_inner, inner_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  obtain ⟨N, hN⟩ := exists_nat_gt (b / -e)
  rw [div_lt_iff₀ (neg_pos.2 hneg)] at hN
  have h := hsum (N + 1) ▸ real_inner_self_nonneg (x := ∑ k ∈ Finset.range (N + 1), f k)
  push_cast at h
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- The comparison of two projections `p` and `q`. The sequences `v` and `w` have the same constant
scalar products `c`, `q` is the limit of the averages of `v`, and `p` has the scalar products of a
projection of the terms of `v` on a space containing `w`. Then `p = q`. -/
theorem eq_of_forall_inner_eq {v w : ℕ → H} {p q : H} {b c : ℝ} (hvb : ∀ k, ⟪v k, v k⟫ = b) (hvc : ∀ k l, k ≠ l → ⟪v k, v l⟫ = c)
    (hwb : ∀ k, ⟪w k, w k⟫ = b) (hwc : ∀ k l, k ≠ l → ⟪w k, w l⟫ = c) (hvq : ∀ k, ⟪v k, q⟫ = c) (hqq : ⟪q, q⟫ = c)
    (hvp : ∀ k, ⟪v k, p⟫ = ⟪p, p⟫) (hwp : ∀ k, ⟪w k, p⟫ = c) : p = q := by
  have hqv (k : ℕ) : ⟪q, v k⟫ = c := by rw [real_inner_comm, hvq]
  have hpv (k : ℕ) : ⟪p, v k⟫ = ⟪p, p⟫ := by rw [real_inner_comm, hvp]
  have hpw (k : ℕ) : ⟪p, w k⟫ = c := by rw [real_inner_comm, hwp]
  have hpq : ⟪p, q⟫ = ⟪q, p⟫ := real_inner_comm _ _
  have h1 (t : ℝ) : 0 ≤ 2 * t * (⟪p, p⟫ - ⟪q, p⟫) + t ^ 2 * ⟪p, p⟫ := by
    refine nonneg_of_forall_inner_eq (f := fun k ↦ v k - q + t • p) (b := b - c + 2 * t * (⟪p, p⟫ - ⟪q, p⟫) + t ^ 2 * ⟪p, p⟫)
      (fun k ↦ ?_) (fun k l hkl ↦ ?_)
    · simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hvb, hvq,
        hqv, hqq, hvp, hpv, hpq]
      ring
    · simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hvc k l hkl, hvq, hqv, hqq, hvp, hpv, hpq]
      ring
  have h2 : 0 ≤ ⟪p, p⟫ - c := by
    refine nonneg_of_forall_inner_eq (f := fun k ↦ w k - p) (b := b - 2 * c + ⟪p, p⟫) (fun k ↦ ?_) (fun k l hkl ↦ ?_)
    · simp only [inner_sub_left, inner_sub_right, hwb, hwp, hpw]
      ring
    · simp only [inner_sub_left, inner_sub_right, hwc k l hkl, hwp, hpw]
      ring
  have hpp : 0 ≤ ⟪p, p⟫ := real_inner_self_nonneg
  have h3 : ⟪p, p⟫ - ⟪q, p⟫ = 0 := by
    set d := ⟪p, p⟫ - ⟪q, p⟫
    set K := ⟪p, p⟫
    have h4 := h1 (-d / (K + 1))
    have hK : (0 : ℝ) < K + 1 := by linarith
    have h5 : 2 * (-d / (K + 1)) * d + (-d / (K + 1)) ^ 2 * K = -(d ^ 2 * (K + 2)) / (K + 1) ^ 2 := by
      field_simp
      ring
    rw [h5, le_div_iff₀ (by positivity), zero_mul] at h4
    have h6 : 0 ≤ d ^ 2 * K := by positivity
    have h7 : d ^ 2 ≤ 0 := by nlinarith [sq_nonneg d]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h7 (sq_nonneg d))
  refine sub_eq_zero.1 (real_inner_self_nonpos.1 ?_)
  simp only [inner_sub_left, inner_sub_right, hqq, hpq]
  linarith

end Hilbert

section Projections

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The scalar product in `L²` of two real functions. -/
private theorem inner_toLp_eq_integral {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  simp [h1, h2, mul_comm]

/-- Let `V` and `W` be two sequences in `L²` with the same constant scalar products `c`, also
between `V 0` and the `W k`. Let the `W k` be measurable for `𝓜`, let the scalar products of `V k`
with an `𝓜`-measurable function not depend on `k`, and let `q` have the scalar products of the limit
of the averages of `V`. Then `q` is the conditional expectation of `V 0` given `𝓜`. -/
theorem condExp_ae_eq_of_forall_integral_mul_eq [IsProbabilityMeasure P] {𝓜 : MeasurableSpace Ω} (h𝓜 : 𝓜 ≤ m) {V W : ℕ → Ω → ℝ}
    {q : Ω → ℝ} {b c : ℝ} (hV : ∀ k, MemLp (V k) 2 P) (hW : ∀ k, MemLp (W k) 2 P) (hq : MemLp q 2 P)
    (hWm : ∀ k, StronglyMeasurable[𝓜] (W k)) (hVb : ∀ k, ∫ ω, V k ω * V k ω ∂P = b) (hVc : ∀ k l, k ≠ l → ∫ ω, V k ω * V l ω ∂P = c)
    (hWb : ∀ k, ∫ ω, W k ω * W k ω ∂P = b) (hWc : ∀ k l, k ≠ l → ∫ ω, W k ω * W l ω ∂P = c) (hWV : ∀ k, ∫ ω, W k ω * V 0 ω ∂P = c)
    (hVq : ∀ k, ∫ ω, V k ω * q ω ∂P = c) (hqq : ∫ ω, q ω * q ω ∂P = c)
    (hVG : ∀ G : Ω → ℝ, StronglyMeasurable[𝓜] G → ∀ k, ∫ ω, V k ω * G ω ∂P = ∫ ω, V 0 ω * G ω ∂P) : P[V 0 | 𝓜] =ᵐ[P] q := by
  have hp : MemLp (P[V 0 | 𝓜]) 2 P := (hV 0).condExp one_le_two
  have hpull {G : Ω → ℝ} (hG : StronglyMeasurable[𝓜] G) (hG2 : MemLp G 2 P) :
      ∫ ω, G ω * (P[V 0 | 𝓜]) ω ∂P = ∫ ω, G ω * V 0 ω ∂P := by
    have h := condExp_mul_of_stronglyMeasurable_left hG (hG2.integrable_mul (hV 0)) ((hV 0).integrable one_le_two)
    rw [← integral_condExp h𝓜 (f := fun ω ↦ G ω * V 0 ω)]
    exact (integral_congr_ae h).symm
  have key : hp.toLp _ = hq.toLp _ := by
    refine eq_of_forall_inner_eq (v := fun k ↦ (hV k).toLp _) (w := fun k ↦ (hW k).toLp _) (b := b) (c := c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [inner_toLp_eq_integral]
    · exact hVb
    · exact hVc
    · exact hWb
    · exact hWc
    · exact hVq
    · exact hqq
    · intro k
      rw [hVG _ stronglyMeasurable_condExp, hpull stronglyMeasurable_condExp hp]
      simp only [mul_comm]
    · intro k
      rw [hpull (hWm k) (hW k), hWV]
  exact (MemLp.toLp_eq_toLp_iff hp hq).1 key

end Projections

/-! ### The blocks of a coded array -/

section Coding

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A member of a uniform family and two disjoint finite subfamilies are independent, with uniform
laws. -/
private theorem measurePreserving_prodMk_of_isUniformFamily {J : Type*} [Fintype J] {U : ι → Ω → I} (hU : IsUniformFamily U P) (a : ι)
    {σ τ : J → ι} (h : Function.Injective (Sum.elim (fun _ : Unit ↦ a) (Sum.elim σ τ))) :
    MeasurePreserving (fun ω ↦ (U a ω, (fun j ↦ U (σ j) ω), fun j ↦ U (τ j) ω)) P
      ((volume : Measure I).prod ((Measure.pi fun _ : J ↦ (volume : Measure I)).prod (Measure.pi fun _ : J ↦ (volume : Measure I)))) := by
  have h0 := isUniformFamily_comp_of_injective hU h
  have h1 := ((isUniformFamily_iff_hasLaw_infinitePi h0.measurable).1 h0)
  have h2 : MeasurePreserving (fun ω j ↦ (U ∘ Sum.elim (fun _ : Unit ↦ a) (Sum.elim σ τ)) j ω) P
      (Measure.pi fun _ ↦ (volume : Measure I)) :=
    ⟨.of_eval h0.measurable, by rw [← Measure.infinitePi_eq_pi]; exact h1.map_eq⟩
  have h3 := (measurePreserving_sumPiEquivProdPi (X := fun _ : Unit ⊕ (J ⊕ J) ↦ I) fun _ ↦ (volume : Measure I)).comp h2
  have h4 := (measurePreserving_funUnique (volume : Measure I) Unit).prod
    (measurePreserving_sumPiEquivProdPi (X := fun _ : J ⊕ J ↦ I) fun _ ↦ (volume : Measure I))
  exact h4.comp h3

/-- The integral of a measurable real function does not change under a measure-preserving map. -/
private theorem integral_comp_eq_of_measurePreserving {E : Type*} [MeasurableSpace E] {μ : Measure E} {φ : Ω → E}
    (hφ : MeasurePreserving φ P μ) {g : E → ℝ} (hg : Measurable g) : ∫ ω, g (φ ω) ∂P = ∫ x, g x ∂μ := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable hg.aestronglyMeasurable]

/-- Fubini's theorem for a function of `α` and of independent blocks `β k`, all of the law `ν`: with
`q (α)` the integral of `F (α, ·)`, the function `q (α)` is the conditional expectation of
`F (α, β 0)` given `α`, and has the scalar products of the limit of the averages. -/
private theorem exists_condExp_of_measurePreserving [IsProbabilityMeasure P] {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    {μ : Measure A} {ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : Ω → A} {β : ℕ → Ω → E}
    (h : ∀ k l, k ≠ l → MeasurePreserving (fun ω ↦ (α ω, β k ω, β l ω)) P (μ.prod (ν.prod ν)))
    {F : A × E → ℝ} (hF : Measurable F) (hF1 : ∀ x, ‖F x‖ ≤ 1) {V : ℕ → Ω → ℝ} (hV : ∀ k, V k =ᵐ[P] fun ω ↦ F (α ω, β k ω)) :
    ∃ q : Ω → ℝ, MemLp q 2 P ∧ q =ᵐ[P] P[V 0 | MeasurableSpace.comap α inferInstance] ∧ (∀ k, ∫ ω, V k ω * q ω ∂P = ∫ ω, q ω * q ω ∂P) ∧
      ∀ k l, k ≠ l → ∫ ω, V k ω * V l ω ∂P = ∫ ω, q ω * q ω ∂P := by
  let g : A → ℝ := fun a ↦ ∫ x, F (a, x) ∂ν
  have hg : Measurable g := (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hg1 (a : A) : ‖g a‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (.of_forall fun x ↦ hF1 (a, x))
  have hα : MeasurePreserving α P μ := measurePreserving_fst.comp (h 0 1 zero_ne_one)
  have hαβ (k : ℕ) : MeasurePreserving (fun ω ↦ (α ω, β k ω)) P (μ.prod ν) :=
    ((MeasurePreserving.id μ).prod (measurePreserving_fst (μ := ν) (ν := ν))).comp (h k (k + 1) (by simp))
  -- the scalar product with a bounded function of `α`
  have hVG (k : ℕ) {G : A → ℝ} (hG : Measurable G) (hG1 : ∀ a, ‖G a‖ ≤ 1) : ∫ ω, V k ω * G (α ω) ∂P = ∫ ω, g (α ω) * G (α ω) ∂P := by
    have hm : Measurable fun x : A × E ↦ F x * G x.1 := hF.mul (hG.comp measurable_fst)
    have hint : Integrable (fun x : A × E ↦ F x * G x.1) (μ.prod ν) :=
      .of_bound hm.aestronglyMeasurable 1 (.of_forall fun x ↦ by
        rw [norm_mul]; exact (mul_le_mul (hF1 x) (hG1 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    calc ∫ ω, V k ω * G (α ω) ∂P = ∫ ω, (fun x : A × E ↦ F x * G x.1) (α ω, β k ω) ∂P :=
          integral_congr_ae ((hV k).mono fun ω hω ↦ by simp only [hω])
      _ = ∫ x, F x * G x.1 ∂μ.prod ν := integral_comp_eq_of_measurePreserving (hαβ k) hm
      _ = ∫ a, g a * G a ∂μ := by
          rw [integral_prod _ hint]
          exact integral_congr_ae (.of_forall fun a ↦ integral_mul_const (G a) fun x ↦ F (a, x))
      _ = ∫ ω, g (α ω) * G (α ω) ∂P := (integral_comp_eq_of_measurePreserving hα (hg.mul hG)).symm
  have hVint : Integrable (V 0) P :=
    (Integrable.of_bound (hF.comp (hαβ 0).measurable).aestronglyMeasurable 1 (.of_forall fun ω ↦ hF1 _)).congr (hV 0).symm
  have hqint : Integrable (fun ω ↦ g (α ω)) P :=
    .of_bound (hg.comp hα.measurable).aestronglyMeasurable 1 (.of_forall fun ω ↦ hg1 _)
  refine ⟨fun ω ↦ g (α ω), .of_bound (hg.comp hα.measurable).aestronglyMeasurable 1 (.of_forall fun ω ↦ hg1 _), ?_,
    fun k ↦ hVG k hg hg1, fun k l hkl ↦ ?_⟩
  · refine ae_eq_condExp_of_forall_setIntegral_eq hα.measurable.comap_le hVint (fun _ _ _ ↦ hqint.integrableOn) ?_
      (hg.comp (comap_measurable α)).aestronglyMeasurable
    rintro _ ⟨D, hD, rfl⟩ -
    have h1 := hVG 0 (G := D.indicator fun _ ↦ 1) (measurable_const.indicator hD) fun a ↦ by
      by_cases ha : a ∈ D <;> simp [ha]
    have h2 (f : Ω → ℝ) : ∫ ω, f ω * D.indicator (fun _ ↦ 1) (α ω) ∂P = ∫ ω in α ⁻¹' D, f ω ∂P := by
      rw [← integral_indicator (hα.measurable hD)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      by_cases hω : α ω ∈ D <;> simp [hω]
    rw [← h2, ← h2, h1]
  · have hm : Measurable fun x : A × E × E ↦ F (x.1, x.2.1) * F (x.1, x.2.2) := by fun_prop
    have hint : Integrable (fun x : A × E × E ↦ F (x.1, x.2.1) * F (x.1, x.2.2)) (μ.prod (ν.prod ν)) :=
      .of_bound hm.aestronglyMeasurable 1 (.of_forall fun x ↦ by
        rw [norm_mul]; exact (mul_le_mul (hF1 _) (hF1 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    calc ∫ ω, V k ω * V l ω ∂P = ∫ ω, (fun x : A × E × E ↦ F (x.1, x.2.1) * F (x.1, x.2.2)) (α ω, β k ω, β l ω) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hV k, hV l] with ω h1 h2
          simp only [h1, h2]
      _ = ∫ x, F (x.1, x.2.1) * F (x.1, x.2.2) ∂μ.prod (ν.prod ν) :=
          integral_comp_eq_of_measurePreserving (h k l hkl) hm
      _ = ∫ a, g a * g a ∂μ := by
          rw [integral_prod _ hint]
          exact integral_congr_ae (.of_forall fun a ↦ integral_prod_mul (fun x ↦ F (a, x)) fun x ↦ F (a, x))
      _ = ∫ ω, g (α ω) * g (α ω) ∂P := (integral_comp_eq_of_measurePreserving hα (hg.mul hg)).symm

variable {S : Type*} [MeasurableSpace S] {X : ℕ → ℕ → Ω → S} {f : I × I × I × I → S} {α : Ω → I} {ξ η : ℕ → Ω → I} {ζ : ℕ → ℕ → Ω → I}

/-- The indicators `V k` of an event on the disjoint diagonal blocks of order `n + 1` of a coded
array: the conditional expectation `q` of `V 0` given `α` satisfies `E[V k q] = E[q²]`, and
`E[V k V l] = E[q²]` for `k ≠ l`. -/
theorem exists_condExp_diagonalBlock_of_isSeparateCoding (hX : IsSeparateCoding X f α ξ η ζ P) (n : ℕ)
    {C : Set (Fin (n + 1) × Fin (n + 1) → S)} (hC : MeasurableSet C) :
    let V := fun (k : ℕ) (ω : Ω) ↦ C.indicator (fun _ ↦ (1 : ℝ)) fun t ↦ X (k * (n + 1) + t.1) (k * (n + 1) + t.2) ω
    ∃ q : Ω → ℝ, MemLp q 2 P ∧ q =ᵐ[P] P[V 0 | MeasurableSpace.comap α inferInstance] ∧ (∀ k, ∫ ω, V k ω * q ω ∂P = ∫ ω, q ω * q ω ∂P) ∧
      ∀ k l, k ≠ l → ∫ ω, V k ω * V l ω ∂P = ∫ ω, q ω * q ω ∂P := by
  intro V
  have : IsProbabilityMeasure P := hX.isUniformFamily.iIndepFun.isProbabilityMeasure
  let J : Type := Fin (n + 1) ⊕ Fin (n + 1) ⊕ Fin (n + 1) × Fin (n + 1)
  let U : Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) → Ω → I := fun o ↦ o.elim α (Sum.elim ξ (Sum.elim η fun t : ℕ × ℕ ↦ ζ t.1 t.2))
  let b : ℕ → Fin (n + 1) → ℕ := fun k i ↦ k * (n + 1) + i
  let τ : ℕ → J → Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) := fun k j ↦ some (Sum.map (b k) (Sum.map (b k) (Prod.map (b k) (b k))) j)
  have hb {k l : ℕ} {i j : Fin (n + 1)} (h : b k i = b l j) : k = l ∧ i = j :=
    Prod.mk.inj ((Nat.divModEquiv (n + 1)).symm.injective (a₁ := (k, i)) (a₂ := (l, j)) h)
  have hbi (k : ℕ) : Function.Injective (b k) := fun i j h ↦ (hb h).2
  have hτ (k : ℕ) : Function.Injective (τ k) :=
    (Option.some_injective _).comp ((hbi k).sumMap ((hbi k).sumMap ((hbi k).prodMap (hbi k))))
  have hdis {k l : ℕ} (hkl : k ≠ l) (i j : J) : τ k i ≠ τ l j := by
    intro h
    have h := Option.some_injective _ h
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.map, Prod.mk.injEq] at h
    · exact hkl (hb h).1
    · exact hkl (hb h).1
    · exact hkl (hb h.1).1
  let F : I × (J → I) → ℝ := fun x ↦
    C.indicator (fun _ ↦ (1 : ℝ)) fun t ↦ f (x.1, x.2 (.inl t.1), x.2 (.inr (.inl t.2)), x.2 (.inr (.inr t)))
  have hF : Measurable F := by
    refine (measurable_const.indicator hC).comp (.of_eval fun t ↦ hX.measurable.comp ?_)
    fun_prop
  refine exists_condExp_of_measurePreserving (α := α) (β := fun k ω j ↦ U (τ k j) ω) (F := F) (V := V)
    (fun k l hkl ↦ measurePreserving_prodMk_of_isUniformFamily hX.isUniformFamily none
      (Function.Injective.sumElim (fun _ _ _ ↦ rfl) ((hτ k).sumElim (hτ l) (hdis hkl)) ?_)) hF (fun x ↦ ?_) fun k ↦ ?_
  · rintro - (j | j) <;> simp [τ]
  · by_cases hx : (fun t : Fin (n + 1) × Fin (n + 1) ↦ f (x.1, x.2 (.inl t.1), x.2 (.inr (.inl t.2)), x.2 (.inr (.inr t)))) ∈ C <;> simp [F, hx]
  · have h : ∀ᵐ ω ∂P, ∀ t : Fin (n + 1) × Fin (n + 1), X (b k t.1) (b k t.2) ω = f (α ω, ξ (b k t.1) ω, η (b k t.2) ω, ζ (b k t.1) (b k t.2) ω) :=
      ae_all_iff.2 fun t ↦ hX.ae_eq _ _
    filter_upwards [h] with ω hω
    exact congrArg (C.indicator fun _ ↦ (1 : ℝ)) (funext hω)

end Coding

/-! ### The blocks of a separately exchangeable array on `ℤ²` -/

section Blocks

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S]

/-- The `i`-th element of the block of number `k` of length `n + 1` in `ℤ`. -/
private def intBlock (n : ℕ) (k : ℤ) (i : Fin (n + 1)) : ℤ :=
  (Int.divModEquiv (n + 1)).symm (k, i)

/-- The permutation of `ℤ` that permutes the blocks of length `n + 1`. -/
private def blockPerm (n : ℕ) (ρ : Equiv.Perm ℤ) : Equiv.Perm ℤ :=
  ((Int.divModEquiv (n + 1)).trans (ρ.prodCongr (Equiv.refl _))).trans (Int.divModEquiv (n + 1)).symm

private theorem blockPerm_intBlock (n : ℕ) (ρ : Equiv.Perm ℤ) (k : ℤ) (i : Fin (n + 1)) :
    blockPerm n ρ (intBlock n k i) = intBlock n (ρ k) i := by
  simp only [blockPerm, intBlock, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]

private theorem intBlock_eq (n : ℕ) (k : ℤ) (i : Fin (n + 1)) : intBlock n k i = k * ((n + 1 : ℕ) : ℤ) + ((i : ℕ) : ℤ) := rfl

private theorem intBlock_neg (n : ℕ) {k : ℤ} (hk : k < 0) (i : Fin (n + 1)) : intBlock n k i < 0 := by
  have hi : ((i : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ) := by exact_mod_cast i.isLt
  rw [intBlock_eq]
  nlinarith

private theorem blockPerm_of_neg (n : ℕ) {ρ : Equiv.Perm ℤ} (hρ : ∀ k < 0, ρ k = k) {a : ℤ} (ha : a < 0) : blockPerm n ρ a = a := by
  have h1 : (Int.divModEquiv (n + 1) a).1 < 0 := Int.ediv_neg_of_neg_of_pos ha (by positivity)
  have h2 : (ρ.prodCongr (Equiv.refl (Fin (n + 1)))) (Int.divModEquiv (n + 1) a) = Int.divModEquiv (n + 1) a :=
    Prod.ext (hρ _ h1) rfl
  simp only [blockPerm, Equiv.trans_apply, h2, Equiv.symm_apply_apply]

/-- The indicator of the event `C` on the diagonal block of number `k`. -/
private noncomputable def blockIndicator (n : ℕ) (C : Set (Fin (n + 1) × Fin (n + 1) → S)) (z : (Fin 2 → ℤ) → S) (k : ℤ) : ℝ :=
  C.indicator (fun _ ↦ (1 : ℝ)) fun t ↦ z ![intBlock n k t.1, intBlock n k t.2]

private theorem measurable_blockIndicator {n : ℕ} {C : Set (Fin (n + 1) × Fin (n + 1) → S)} (hC : MeasurableSet C) (k : ℤ) :
    Measurable fun z ↦ blockIndicator n C z k :=
  (measurable_const.indicator hC).comp (.of_eval fun _ ↦ measurable_pi_apply _)

omit [MeasurableSpace S] in
private theorem blockIndicator_comp (n : ℕ) (C : Set (Fin (n + 1) × Fin (n + 1) → S)) (z : (Fin 2 → ℤ) → S) (ρ : Equiv.Perm ℤ) (k : ℤ) :
    blockIndicator n C (fun s ↦ z fun i ↦ blockPerm n ρ (s i)) k = blockIndicator n C z (ρ k) := by
  refine congrArg (C.indicator fun _ ↦ (1 : ℝ)) (funext fun t ↦ congrArg z (funext fun i ↦ ?_))
  fin_cases i <;> simp [blockPerm_intBlock]

/-- The law of a separately exchangeable array is invariant under a permutation of the blocks. -/
private theorem identDistrib_blockPerm {Z : ℤ → ℤ → Ω → S} (hexch : IsSeparatelyExchangeable (finTwoArray Z) P) (n : ℕ)
    (ρ : Equiv.Perm ℤ) : IdentDistrib (fun ω (s : Fin 2 → ℤ) ↦ finTwoArray Z (fun i ↦ blockPerm n ρ (s i)) ω)
      (fun ω s ↦ finTwoArray Z s ω) P P :=
  hexch _ ⟨fun _ ↦ blockPerm n ρ, rfl⟩ _ ⟨fun _ ↦ Equiv.refl ℤ, rfl⟩

/-- The scalar products of the block indicators are invariant under a permutation of the blocks. -/
private theorem integral_blockIndicator_mul_perm {Z : ℤ → ℤ → Ω → S} (hexch : IsSeparatelyExchangeable (finTwoArray Z) P) {n : ℕ}
    {C : Set (Fin (n + 1) × Fin (n + 1) → S)} (hC : MeasurableSet C) (ρ : Equiv.Perm ℤ) (k l : ℤ) :
    ∫ ω, blockIndicator n C (fun s ↦ finTwoArray Z s ω) (ρ k) * blockIndicator n C (fun s ↦ finTwoArray Z s ω) (ρ l) ∂P =
      ∫ ω, blockIndicator n C (fun s ↦ finTwoArray Z s ω) k * blockIndicator n C (fun s ↦ finTwoArray Z s ω) l ∂P := by
  have h := ((identDistrib_blockPerm hexch n ρ).comp ((measurable_blockIndicator hC k).mul (measurable_blockIndicator hC l))).integral_eq
  have hb (ω : Ω) (j : ℤ) : blockIndicator n C (fun s ↦ finTwoArray Z (fun i ↦ blockPerm n ρ (s i)) ω) j =
      blockIndicator n C (fun s ↦ finTwoArray Z s ω) (ρ j) := blockIndicator_comp n C (fun s ↦ finTwoArray Z s ω) ρ j
  simpa only [Function.comp_def, Pi.mul_apply, hb] using h

/-- Two distinct integers are the images of `0` and `1` under a permutation. -/
private theorem exists_perm_int {k l : ℤ} (h : k ≠ l) : ∃ ρ : Equiv.Perm ℤ, ρ 0 = k ∧ ρ 1 = l := by
  refine ⟨(Equiv.swap 1 (Equiv.swap 0 k l)).trans (Equiv.swap 0 k), ?_, by simp⟩
  have h1 : Equiv.swap 0 k l ≠ 0 := fun h0 ↦ h ((Equiv.swap_apply_eq_iff.1 h0).trans (Equiv.swap_apply_left 0 k)).symm
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne zero_ne_one h1.symm, Equiv.swap_apply_left]

/-- The scalar products of the indicators of the nonnegative blocks with a function of the negative
quadrant are all equal. -/
private theorem integral_blockIndicator_mul_negative {Z : ℤ → ℤ → Ω → S} (hexch : IsSeparatelyExchangeable (finTwoArray Z) P) {n : ℕ}
    {C : Set (Fin (n + 1) × Fin (n + 1) → S)} (hC : MeasurableSet C) {G : Ω → ℝ} (hG : StronglyMeasurable[negativeQuadrantField Z] G)
    (k : ℕ) : ∫ ω, blockIndicator n C (fun s ↦ finTwoArray Z s ω) k * G ω ∂P =
      ∫ ω, blockIndicator n C (fun s ↦ finTwoArray Z s ω) 0 * G ω ∂P := by
  rw [negativeQuadrantField_eq_comap] at hG
  obtain ⟨g, hg, rfl⟩ := Kallenberg.Internal.Conditioning.exists_measurable_comp_of_stronglyMeasurable_comap hG
  let ν : ((Fin 2 → ℤ) → S) → {t : ℤ × ℤ // t.1 < 0 ∧ t.2 < 0} → S := fun z t ↦ z ![t.1.1, t.1.2]
  have hν : Measurable ν := .of_eval fun _ ↦ measurable_pi_apply _
  let ρ : Equiv.Perm ℤ := Equiv.swap 0 k
  have hρ (j : ℤ) (hj : j < 0) : ρ j = j := Equiv.swap_apply_of_ne_of_ne hj.ne (by omega)
  have hb (ω : Ω) (j : ℤ) : blockIndicator n C (fun s ↦ finTwoArray Z (fun i ↦ blockPerm n ρ (s i)) ω) j =
      blockIndicator n C (fun s ↦ finTwoArray Z s ω) (ρ j) := blockIndicator_comp n C (fun s ↦ finTwoArray Z s ω) ρ j
  have hνρ (ω : Ω) : ν (fun s ↦ finTwoArray Z (fun i ↦ blockPerm n ρ (s i)) ω) = ν (fun s ↦ finTwoArray Z s ω) := by
    refine funext fun t ↦ congrArg (fun s ↦ finTwoArray Z s ω) (funext fun i ↦ ?_)
    fin_cases i
    · exact blockPerm_of_neg n hρ t.2.1
    · exact blockPerm_of_neg n hρ t.2.2
  have h := ((identDistrib_blockPerm hexch n ρ).comp ((measurable_blockIndicator hC 0).mul (hg.comp hν))).integral_eq
  simp only [Function.comp_def, Pi.mul_apply, hb, hνρ] at h
  rw [show ρ 0 = k from Equiv.swap_apply_left _ _] at h
  exact h

end Blocks

/-! ### Conditional probabilities given the negative quadrant -/

section Conditioning

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S] {X : ℕ → ℕ → Ω → S} {f : I × I × I × I → S} {α : Ω → I}
  {ξ η : ℕ → Ω → I} {ζ : ℕ → ℕ → Ω → I}

/-- Step for [kallenberg2021], Theorem 28.17 (vii), for the events of the finite block `{0, …, n}²`.
-/
theorem condExp_negativeQuadrantField_ae_eq_of_block (hX : IsSeparateCoding X f α ξ η ζ P)
    {Z : ℤ → ℤ → Ω → S} (hZ : ∀ i j, Measurable (Z i j)) (hexch : IsSeparatelyExchangeable (finTwoArray Z) P)
    (hext : ∀ (i j : ℕ) (ω : Ω), Z i j ω = X i j ω) {n : ℕ} {C : Set (Fin (n + 1) × Fin (n + 1) → S)} (hC : MeasurableSet C) :
    P⟦(fun ω (t : Fin (n + 1) × Fin (n + 1)) ↦ X t.1 t.2 ω) ⁻¹' C | negativeQuadrantField Z⟧ =ᵐ[P]
      P⟦(fun ω (t : Fin (n + 1) × Fin (n + 1)) ↦ X t.1 t.2 ω) ⁻¹' C | MeasurableSpace.comap α inferInstance⟧ := by
  have : IsProbabilityMeasure P := hX.isUniformFamily.iIndepFun.isProbabilityMeasure
  let U : ℤ → Ω → ℝ := fun k ω ↦ blockIndicator n C (fun s ↦ finTwoArray Z s ω) k
  have hZm : Measurable fun ω (s : Fin 2 → ℤ) ↦ finTwoArray Z s ω := .of_eval fun s ↦ hZ (s 0) (s 1)
  have hUm (k : ℤ) : Measurable (U k) := (measurable_blockIndicator hC k).comp hZm
  have hU2 (k : ℤ) : MemLp (U k) 2 P := by
    refine .of_bound (hUm k).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    simp only [U, blockIndicator, Set.indicator]
    split_ifs <;> simp
  have hUX (k : ℕ) : U k = fun ω ↦ C.indicator (fun _ ↦ (1 : ℝ)) fun t ↦ X (k * (n + 1) + t.1) (k * (n + 1) + t.2) ω := by
    refine funext fun ω ↦ congrArg (C.indicator fun _ ↦ (1 : ℝ)) (funext fun t ↦ ?_)
    rw [← hext]
    simp [finTwoArray, intBlock_eq]
  have hU0 : ((fun ω (t : Fin (n + 1) × Fin (n + 1)) ↦ X t.1 t.2 ω) ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) = U (0 : ℕ) := by
    rw [hUX]
    simp only [zero_mul, zero_add]
    rfl
  obtain ⟨q, hq2, hq, hVq', hVV'⟩ := exists_condExp_diagonalBlock_of_isSeparateCoding hX n hC
  have hVq (k : ℕ) : ∫ ω, U k ω * q ω ∂P = ∫ ω, q ω * q ω ∂P := by rw [hUX]; exact hVq' k
  have hVV (k l : ℕ) (hkl : k ≠ l) : ∫ ω, U k ω * U l ω ∂P = ∫ ω, q ω * q ω ∂P := by rw [hUX, hUX]; exact hVV' k l hkl
  replace hq : q =ᵐ[P] P[U (0 : ℕ) | MeasurableSpace.comap α inferInstance] := by rw [hUX]; exact hq
  have hUU {k l : ℤ} (hkl : k ≠ l) : ∫ ω, U k ω * U l ω ∂P = ∫ ω, q ω * q ω ∂P := by
    obtain ⟨ρ, rfl, rfl⟩ := exists_perm_int hkl
    exact (integral_blockIndicator_mul_perm hexch hC ρ 0 1).trans (hVV 0 1 zero_ne_one)
  have hUb (k : ℤ) : ∫ ω, U k ω * U k ω ∂P = ∫ ω, U 0 ω * U 0 ω ∂P := by
    have h := integral_blockIndicator_mul_perm hexch hC (Equiv.swap 0 k) 0 0
    rwa [Equiv.swap_apply_left] at h
  rw [hU0]
  refine EventuallyEq.trans ?_ hq
  refine condExp_ae_eq_of_forall_integral_mul_eq (negativeQuadrantField_le hZ) (V := fun k : ℕ ↦ U k) (W := fun k : ℕ ↦ U (-(k + 1 : ℤ)))
    (fun k ↦ hU2 _) (fun k ↦ hU2 _) hq2 (fun k ↦ ?_) (fun k ↦ hUb _) (fun k l hkl ↦ hUU (by exact_mod_cast hkl)) (fun k ↦ hUb _)
    (fun k l hkl ↦ hUU (by omega)) (fun k ↦ hUU (by omega)) hVq rfl
    fun G hG k ↦ integral_blockIndicator_mul_negative hexch hC hG k
  -- a negative block is a function of the negative quadrant
  have hneg (i : Fin (n + 1)) : intBlock n (-(k + 1 : ℤ)) i < 0 := intBlock_neg n (by omega) i
  let g : ({t : ℤ × ℤ // t.1 < 0 ∧ t.2 < 0} → S) → ℝ := fun w ↦ C.indicator (fun _ ↦ (1 : ℝ)) fun t ↦
    w ⟨(intBlock n (-(k + 1 : ℤ)) t.1, intBlock n (-(k + 1 : ℤ)) t.2), hneg _, hneg _⟩
  have hg : Measurable g := (measurable_const.indicator hC).comp (.of_eval fun _ ↦ measurable_pi_apply _)
  rw [negativeQuadrantField_eq_comap]
  exact (hg.comp (comap_measurable fun ω (t : {t : ℤ × ℤ // t.1 < 0 ∧ t.2 < 0}) ↦ Z t.1.1 t.1.2 ω)).stronglyMeasurable

/-- Two conditional expectations of the indicators of the events `Y ∈ B` that are almost surely
equal for the sets `B` of a π-system are almost surely equal for the sets `B` of the σ-field it
generates. -/
theorem condExp_preimage_ae_eq_of_isPiSystem [IsProbabilityMeasure P] {E : Type*} [mE : MeasurableSpace E] {Y : Ω → E} (hY : Measurable Y)
    {𝓐 𝓑 : MeasurableSpace Ω} (h𝓐 : 𝓐 ≤ m) (h𝓑 : 𝓑 ≤ m) {𝒞 : Set (Set E)} (hgen : mE = MeasurableSpace.generateFrom 𝒞)
    (hpi : IsPiSystem 𝒞) (h : ∀ B ∈ 𝒞, P⟦Y ⁻¹' B | 𝓐⟧ =ᵐ[P] P⟦Y ⁻¹' B | 𝓑⟧) {B : Set E} (hB : MeasurableSet B) :
    P⟦Y ⁻¹' B | 𝓐⟧ =ᵐ[P] P⟦Y ⁻¹' B | 𝓑⟧ := by
  have hint {A : Set E} (hA : MeasurableSet A) : Integrable ((Y ⁻¹' A).indicator fun _ ↦ (1 : ℝ)) P :=
    Kallenberg.Internal.Conditioning.integrable_indicator_one (hY hA)
  induction B, hB using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic B hB => exact h B hB
  | compl B hB ih =>
    have h1 : (Y ⁻¹' Bᶜ).indicator (fun _ ↦ (1 : ℝ)) = (fun _ ↦ 1) - (Y ⁻¹' B).indicator fun _ ↦ 1 := by
      ext ω
      by_cases hω : Y ω ∈ B <;> simp [hω]
    rw [h1]
    refine (condExp_sub (integrable_const 1) (hint hB) 𝓐).trans (.trans ?_ (condExp_sub (integrable_const 1) (hint hB) 𝓑).symm)
    rw [condExp_const h𝓐, condExp_const h𝓑]
    exact ih.fun_comp (fun x ↦ 1 - x)
  | iUnion B hd hB ih =>
    have h1 : (Y ⁻¹' ⋃ i, B i).indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ ∑' i, (Y ⁻¹' B i).indicator (fun _ ↦ (1 : ℝ)) ω := by
      rw [Set.preimage_iUnion]
      exact indicator_iUnion_of_pairwise_disjoint _ (fun i j hij ↦ (hd hij).preimage Y) _
    have h2 : ∑' i, ∫⁻ ω, ‖(Y ⁻¹' B i).indicator (fun _ ↦ (1 : ℝ)) ω‖ₑ ∂P ≠ ∞ := by
      have h3 (i : ℕ) : ∫⁻ ω, ‖(Y ⁻¹' B i).indicator (fun _ ↦ (1 : ℝ)) ω‖ₑ ∂P = P (Y ⁻¹' B i) := by
        simp [enorm_indicator_eq_indicator_enorm, lintegral_indicator (hY (hB i))]
      simp only [h3]
      rw [← measure_iUnion (fun i j hij ↦ (hd hij).preimage Y) fun i ↦ hY (hB i)]
      exact measure_ne_top _ _
    have h4 (i : ℕ) : AEStronglyMeasurable[m] ((Y ⁻¹' B i).indicator fun _ ↦ (1 : ℝ)) P := (hint (hB i)).aestronglyMeasurable
    rw [h1]
    refine (condExp_tsum h4 h2).trans (.trans ?_ (condExp_tsum h4 h2).symm)
    filter_upwards [ae_all_iff.2 ih] with ω hω
    exact tsum_congr hω

/-- [kallenberg2021], Theorem 28.17 (vii), event by event and for an arbitrary space `S`: if `Z` is
a separately exchangeable array on `ℤ²` that extends `X`, the conditional probabilities of `{X ∈ B}`
given the restriction of `Z` to the negative quadrant and given `α` are almost surely equal. -/
theorem condExp_negativeQuadrantField_ae_eq_condExp_comap (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P)
    {Z : ℤ → ℤ → Ω → S} (hZ : ∀ i j, Measurable (Z i j)) (hexch : IsSeparatelyExchangeable (finTwoArray Z) P)
    (hext : ∀ (i j : ℕ) (ω : Ω), Z i j ω = X i j ω) {B : Set (ℕ × ℕ → S)} (hB : MeasurableSet B) :
    P⟦(fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) ⁻¹' B | negativeQuadrantField Z⟧ =ᵐ[P]
      P⟦(fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) ⁻¹' B | MeasurableSpace.comap α inferInstance⟧ := by
  have : IsProbabilityMeasure P := hX.isUniformFamily.iIndepFun.isProbabilityMeasure
  refine condExp_preimage_ae_eq_of_isPiSystem (P := P) (Y := fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) (.of_eval fun t ↦ hXm t.1 t.2) (negativeQuadrantField_le hZ)
    (hX.isUniformFamily.measurable none).comap_le generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun D hD ↦ ?_) hB
  obtain ⟨s, T, hT, rfl⟩ := (mem_measurableCylinders D).1 hD
  -- a finite set of indices is contained in a square block
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ t ∈ s, t.1 < n + 1 ∧ t.2 < n + 1 := by
    refine ⟨s.sup fun t ↦ max t.1 t.2, fun t ht ↦ ?_⟩
    have h := Finset.le_sup (f := fun t : ℕ × ℕ ↦ max t.1 t.2) ht
    simp only [max_le_iff] at h
    omega
  let r : (Fin (n + 1) × Fin (n + 1) → S) → s → S := fun y t ↦ y (⟨t.1.1, (hn t.1 t.2).1⟩, ⟨t.1.2, (hn t.1 t.2).2⟩)
  have hr : Measurable r := .of_eval fun _ ↦ measurable_pi_apply _
  exact condExp_negativeQuadrantField_ae_eq_of_block hX hZ hexch hext (hr hT)

/-- [kallenberg2021], Theorem 28.17 (vii): if `Z` is a separately exchangeable array on `ℤ²` that
extends `X`, with values in a Borel space, the conditional laws of `X` given the restriction of `Z`
to the negative quadrant and given `α` are almost surely equal. -/
theorem condDistrib_negativeQuadrantField_ae_eq_condDistrib [StandardBorelSpace S] [Nonempty S] [IsProbabilityMeasure P]
    (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P)
    {Z : ℤ → ℤ → Ω → S} (hZ : ∀ i j, Measurable (Z i j)) (hexch : IsSeparatelyExchangeable (finTwoArray Z) P)
    (hext : ∀ (i j : ℕ) (ω : Ω), Z i j ω = X i j ω) :
    let Y := fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω
    let W := fun ω (t : {t : ℤ × ℤ // t.1 < 0 ∧ t.2 < 0}) ↦ Z t.1.1 t.1.2 ω
    (fun ω ↦ condDistrib Y W P (W ω)) =ᵐ[P] fun ω ↦ condDistrib Y α P (α ω) := by
  intro Y W
  have hY : Measurable Y := .of_eval fun t ↦ hXm t.1 t.2
  have hW : Measurable W := .of_eval fun t ↦ hZ _ _
  have hα : Measurable α := hX.isUniformFamily.measurable none
  -- a countable algebra that generates the σ-field
  let 𝒜 : Set (Set (ℕ × ℕ → S)) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet (ℕ × ℕ → S))
  have h𝒜 : 𝒜.Countable := countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet (α := ℕ × ℕ → S))
  have hgen : (inferInstance : MeasurableSpace (ℕ × ℕ → S)) = MeasurableSpace.generateFrom 𝒜 := by
    rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hpi : IsPiSystem 𝒜 := fun A hA B hB _ ↦ isSetAlgebra_generateSetAlgebra.inter_mem hA hB
  have hae : ∀ᵐ ω ∂P, ∀ B ∈ 𝒜, (condDistrib Y W P (W ω)).real B = (condDistrib Y α P (α ω)).real B := by
    refine (ae_ball_iff h𝒜).2 fun B hB ↦ ?_
    have hBm : MeasurableSet B := hgen.ge B (MeasurableSpace.measurableSet_generateFrom hB)
    have h := condExp_negativeQuadrantField_ae_eq_condExp_comap hXm hX hZ hexch hext hBm
    rw [negativeQuadrantField_eq_comap] at h
    exact (condDistrib_ae_eq_condExp hW hY hBm).trans (h.trans (condDistrib_ae_eq_condExp hα hY hBm).symm)
  filter_upwards [hae] with ω hω
  refine ext_of_generate_finite 𝒜 hgen hpi (fun B hB ↦ ?_) (by simp)
  exact (measureReal_eq_measureReal_iff).1 (hω B hB)

end Conditioning

end Kallenberg.Internal.Exchangeability
