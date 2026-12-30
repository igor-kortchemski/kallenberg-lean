/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosKernels
public import Kallenberg.MalliavinCalculus.ProcessGraphs
import Kallenberg.Internal.WienerChaos.WickOrthogonal
import Kallenberg.Internal.WienerChaos.KernelContraction
import Kallenberg.Internal.JumpProcess.Points
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Fin.SuccPred

/-! # Auxiliary results: Last-slot average and adapted energy

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.KernelIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

universe w

namespace Kallenberg.Internal.MalliavinCalculus

section Kernels

variable {T : Type w} [MeasurableSpace T]

/-- Indexing permutations of `Fin (n + 1)` by the image of zero and a permutation of the remaining
`n` entries. -/
private noncomputable def splitLastEquiv (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) :=
  (Kallenberg.Internal.WienerChaos.WickOrthogonal.split n).choose

/-- The indexing equivalence sends `(i, q)` to a permutation taking zero to `i`. -/
private lemma splitLastEquiv_symm_zero (n : ℕ) (i : Fin (n + 1)) (q : Equiv.Perm (Fin n)) :
    (splitLastEquiv n).symm (i, q) 0 = i :=
  ((Kallenberg.Internal.WienerChaos.WickOrthogonal.split n).choose_spec i q).1

/-- Indexing permutations of `Fin (n + 1)` by the image of the last index and a permutation of the
remaining `n` entries. -/
private noncomputable def splitLast (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) :=
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 (Fin.last n)
  { toFun := fun p => splitLastEquiv n (p * τ)
    invFun := fun iq => (splitLastEquiv n).symm iq * τ
    left_inv := fun p => by
      dsimp only
      rw [Equiv.symm_apply_apply]
      have hτ : τ * τ = 1 := by
        rw [Equiv.Perm.mul_def, Equiv.swap_swap, Equiv.Perm.one_def]
      rw [mul_assoc, hτ, mul_one]
    right_inv := fun iq => by
      dsimp only
      have hτ : τ * τ = 1 := by
        rw [Equiv.Perm.mul_def, Equiv.swap_swap, Equiv.Perm.one_def]
      rw [mul_assoc, hτ, mul_one, Equiv.apply_symm_apply] }

/-- The inverse indexing equivalence of `splitLast` sends `(i, q)` to a permutation taking the last
index to `i`. -/
private lemma splitLast_symm_last (n : ℕ) (i : Fin (n + 1)) (q : Equiv.Perm (Fin n)) :
    (splitLast n).symm (i, q) (Fin.last n) = i := by
  change ((splitLastEquiv n).symm (i, q) * Equiv.swap 0 (Fin.last n)) (Fin.last n) = i
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  exact splitLastEquiv_symm_zero n i q

/-- The sum of a kernel symmetric in its first `n` variables over all permutations is `n!` times
its last-slot sum. -/
private lemma sum_perm_ae {μ : Measure T} [SigmaFinite μ] {n : ℕ}
    {f : (Fin (n + 1) → T) → ℝ} (hf : IsInitSymmetricKernel μ f) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ),
      ∑ p : Equiv.Perm (Fin (n + 1)), f (x ∘ p) =
        (n.factorial : ℝ) * ∑ i : Fin (n + 1), f (x ∘ Equiv.swap i (Fin.last n)) := by
  classical
  let ν := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
  let σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) := fun i => Equiv.swap i (Fin.last n)
  have hfix_ae : ∀ (i : Fin (n + 1)) (q : Equiv.Perm (Fin n)),
      ∀ᵐ x ∂ν, f (x ∘ (splitLast n).symm (i, q)) = f (x ∘ σ i) := by
    intro i q
    let p := (splitLast n).symm (i, q)
    let r := σ i * p
    have hp_last : p (Fin.last n) = i := splitLast_symm_last n i q
    have hr : r (Fin.last n) = Fin.last n := by
      dsimp [r, σ]
      rw [hp_last, Equiv.swap_apply_left]
    have hσ : σ i * σ i = 1 := by
      rw [Equiv.Perm.mul_def, Equiv.swap_swap, Equiv.Perm.one_def]
    have hp_eq : p = σ i * r := by
      dsimp [r]
      rw [← mul_assoc, hσ, one_mul]
    have hmp : MeasurePreserving (fun x : Fin (n + 1) → T => x ∘ σ i) ν ν := by
      have h := measurePreserving_piCongrLeft (α := fun _ : Fin (n + 1) => T)
        (μ := fun _ : Fin (n + 1) => μ) (σ i)
      convert h using 1
      ext x j
      have h2 := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin (n + 1) => T)
        (e := σ i) x (σ i j)
      rw [Equiv.swap_apply_self] at h2
      rw [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, h2]
    have h_ae := hmp.quasiMeasurePreserving.ae (hf r hr)
    filter_upwards [h_ae] with x hx
    change f (x ∘ p) = f (x ∘ σ i)
    rw [hp_eq]
    have hx' : f ((x ∘ σ i) ∘ r) = f (x ∘ σ i) := hx
    simpa [Function.comp_def, Equiv.Perm.mul_apply] using hx'
  have hall : ∀ᵐ x ∂ν, ∀ iq : Fin (n + 1) × Equiv.Perm (Fin n),
      f (x ∘ (splitLast n).symm iq) = f (x ∘ σ iq.1) :=
    (Filter.eventually_all).2 (fun iq => hfix_ae iq.1 iq.2)
  filter_upwards [hall] with x hx
  calc
    ∑ p : Equiv.Perm (Fin (n + 1)), f (x ∘ p)
        = ∑ iq : Fin (n + 1) × Equiv.Perm (Fin n), f (x ∘ (splitLast n).symm iq) := by
          exact ((Equiv.sum_comp (splitLast n).symm (fun p => f (x ∘ p))).symm)
    _ = ∑ i : Fin (n + 1), ∑ q : Equiv.Perm (Fin n), f (x ∘ (splitLast n).symm (i, q)) :=
          Fintype.sum_prod_type _
    _ = ∑ i : Fin (n + 1), ∑ q : Equiv.Perm (Fin n), f (x ∘ σ i) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
          exact hx (i, q)
    _ = ∑ i : Fin (n + 1), (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * f (x ∘ σ i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (n.factorial : ℝ) * ∑ i : Fin (n + 1), f (x ∘ σ i) := by
          rw [Fintype.card_perm, Fintype.card_fin, Finset.mul_sum]

/-- The average of a kernel symmetric in its first `n` variables over all permutations of the
`n + 1` coordinates is the average over the `n + 1` slots of the last coordinate. -/
private lemma average_ae {μ : Measure T} [SigmaFinite μ] {n : ℕ}
    {f : (Fin (n + 1) → T) → ℝ} (hf : IsInitSymmetricKernel μ f) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ),
      ((n : ℝ) + 1) * symmetrizedKernel f x =
        f x + ∑ i : Fin n, f (x ∘ Equiv.swap i.castSucc (Fin.last n)) := by
  filter_upwards [sum_perm_ae hf] with x hx
  have hrhs :
      f x + ∑ i : Fin n, f (x ∘ Equiv.swap i.castSucc (Fin.last n)) =
        ∑ i : Fin (n + 1), f (x ∘ Equiv.swap i (Fin.last n)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
    ring
  rw [hrhs]
  unfold symmetrizedKernel
  rw [hx]
  have hfac : (((n + 1).factorial : ℕ) : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hcoef : ((n : ℝ) + 1) * (((n + 1).factorial : ℕ) : ℝ)⁻¹ * (n.factorial : ℝ) = 1 := by
    rw [hfac]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  calc
    ((n : ℝ) + 1) * ((((n + 1).factorial : ℕ) : ℝ)⁻¹ *
        ((n.factorial : ℝ) * ∑ i : Fin (n + 1), f (x ∘ Equiv.swap i (Fin.last n))))
        = (((n : ℝ) + 1) * (((n + 1).factorial : ℕ) : ℝ)⁻¹ * (n.factorial : ℝ)) *
            ∑ i : Fin (n + 1), f (x ∘ Equiv.swap i (Fin.last n)) := by ring
    _ = ∑ i : Fin (n + 1), f (x ∘ Equiv.swap i (Fin.last n)) := by rw [hcoef, one_mul]

/-- The last-slot form of `average_ae`: the sum runs over all `n + 1` indices, including the
last one. -/
private lemma average_sum_ae {μ : Measure T} [SigmaFinite μ] {n : ℕ}
    {f : (Fin (n + 1) → T) → ℝ} (hf : IsInitSymmetricKernel μ f) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ),
      ((n : ℝ) + 1) * symmetrizedKernel f x =
        ∑ i : Fin (n + 1), f (x ∘ Equiv.swap i (Fin.last n)) := by
  filter_upwards [average_ae hf] with x hx
  rw [hx, Fin.sum_univ_castSucc]
  simp only [Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
  ring

/-- The last-slot average formula: the average of a kernel symmetric in its first `n` variables
over all permutations of the `n + 1` coordinates is obtained by summing over the `n + 1` slots of
the last coordinate. -/
theorem LastSlot.average {μ : Measure T} [SigmaFinite μ] {n : ℕ}
    {f : (Fin (n + 1) → T) → ℝ} (hf : IsInitSymmetricKernel μ f) :
    ∀ᵐ x ∂Measure.pi fun _ : Fin (n + 1) ↦ μ,
      ((n : ℝ) + 1) * symmetrizedKernel f x =
        f x + ∑ i : Fin n, f (x ∘ Equiv.swap i.castSucc (Fin.last n)) :=
  average_ae hf

/-- [kallenberg2021], before Theorem 21.15: if `f` is symmetric in its first `n` variables, then
`n + 1` times its full symmetrization is the sum of `f` and of the `n` kernels obtained by
exchanging the last variable with one of the others. -/
theorem succ_mul_symmetrizedKernel {μ : Measure T} [SigmaFinite μ] {n : ℕ}
    {f : (Fin (n + 1) → T) → ℝ} (hf : IsInitSymmetricKernel μ f) :
    ∀ᵐ x ∂Measure.pi fun _ : Fin (n + 1) ↦ μ,
      ((n : ℝ) + 1) * symmetrizedKernel f x =
        f x + ∑ i : Fin n, f (x ∘ Equiv.swap i.castSucc (Fin.last n)) :=
  LastSlot.average hf

end Kernels

section Energy

/-- Two products off the diagonal of a finite sum of real numbers vanish when the off-diagonal
products all vanish. -/
private lemma sq_sum_eq_sum_sq_of_offDiag_zero {N : ℕ} {g : Fin N → ℝ}
    (h : ∀ i j : Fin N, i ≠ j → g i * g j = 0) :
    (∑ i, g i) ^ 2 = ∑ i, g i ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hji
    exact h i j hji.symm
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- When the measure gives every point of `ℝ≥0` zero mass, the tie set of two distinct coordinates
under the product measure is null. -/
private lemma measure_tie_eq_zero {n : ℕ} {μ : Measure ℝ≥0} [SigmaFinite μ]
    (hμ_sing : ∀ s : ℝ≥0, μ {s} = 0) {i j : Fin (n + 1)} (hij : i ≠ j) :
    Measure.pi (fun _ : Fin (n + 1) ↦ μ) {x | x i = x j} = 0 := by
  classical
  let ν := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (Fin.last n)
  have hmpσ : MeasurePreserving (fun x : Fin (n + 1) → ℝ≥0 => x ∘ σ) ν ν := by
    have h := measurePreserving_piCongrLeft (α := fun _ : Fin (n + 1) => ℝ≥0)
      (μ := fun _ : Fin (n + 1) => μ) σ
    convert h using 1
    ext x k
    have h2 := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin (n + 1) => ℝ≥0)
      (e := σ) x (σ k)
    rw [Equiv.swap_apply_self] at h2
    rw [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, h2]
  have hpre : (fun x : Fin (n + 1) → ℝ≥0 => x ∘ σ) ⁻¹' {y | y (Fin.last n) = y (σ j)} =
      {x | x i = x j} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, σ,
      Equiv.swap_apply_right, Equiv.swap_apply_self]
  have hmeas_target : MeasurableSet {y : Fin (n + 1) → ℝ≥0 | y (Fin.last n) = y (σ j)} :=
    measurableSet_eq_fun (measurable_pi_apply (Fin.last n)) (measurable_pi_apply (σ j))
  rw [← hpre, hmpσ.measure_preimage hmeas_target.nullMeasurableSet]
  have hσj : σ j ≠ Fin.last n := by
    intro h
    have hlast : σ i = Fin.last n := Equiv.swap_apply_left i (Fin.last n)
    have hji : j = i := σ.injective (h.trans hlast.symm)
    exact hij hji.symm
  obtain ⟨k, hk⟩ := Fin.eq_castSucc_of_ne_last hσj
  have hset : {y : Fin (n + 1) → ℝ≥0 | y (Fin.last n) = y (σ j)} =
      {y | y (Fin.last n) = y k.castSucc} := by rw [hk]
  rw [hset]
  let ρ := Measure.pi (fun _ : Fin n ↦ μ)
  have hT := Kallenberg.Internal.WienerChaos.KernelContraction.measurePreserving_snoc (μ := μ) n
  have hmeas : MeasurableSet {y : Fin (n + 1) → ℝ≥0 | y (Fin.last n) = y k.castSucc} :=
    measurableSet_eq_fun (measurable_pi_apply (Fin.last n)) (measurable_pi_apply k.castSucc)
  rw [← hT.measure_preimage hmeas.nullMeasurableSet]
  have hpre_snoc : (fun p : ℝ≥0 × (Fin n → ℝ≥0) => (Fin.snoc p.2 p.1 : Fin (n + 1) → ℝ≥0)) ⁻¹'
      {y | y (Fin.last n) = y k.castSucc} = {p | p.1 = p.2 k} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  rw [hpre_snoc]
  rw [measure_eq_zero_iff_ae_notMem]
  rw [Measure.ae_prod_iff_ae_ae (p := fun p : ℝ≥0 × (Fin n → ℝ≥0) => p ∉ {q | q.1 = q.2 k})]
  · refine Filter.Eventually.of_forall fun s => ?_
    have hzero : ρ (Function.eval k ⁻¹' {s}) = 0 :=
      Measure.pi_eval_preimage_null (fun _ : Fin n ↦ μ) (hμ_sing s)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with z hz
    simpa [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, eq_comm] using hz
  · have hm : MeasurableSet {q : ℝ≥0 × (Fin n → ℝ≥0) | q.1 = q.2 k} :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
    exact hm.compl

/-- The adapted energy identity: for a kernel symmetric in its first `n` variables and supported on
tuples whose last coordinate is maximal, the squared norm of the symmetrization is `(n + 1)⁻¹`
times the squared norm of the kernel. -/
theorem LastSlot.energy {μ : Measure ℝ≥0} [SigmaFinite μ] {n : ℕ}
    {f : (Fin (n + 1) → ℝ≥0) → ℝ}
    (hμ : μ ≤ lebesgueNNReal) (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ))
    (hsym : IsInitSymmetricKernel μ f)
    (hsupp : ∀ᵐ x ∂Measure.pi fun _ : Fin (n + 1) ↦ μ, f x ≠ 0 → ∀ i, x i ≤ x (Fin.last n)) :
    ((n : ℝ) + 1) * (∫ x : Fin (n + 1) → ℝ≥0, symmetrizedKernel f x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ) =
      ∫ x : Fin (n + 1) → ℝ≥0, f x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ := by
  classical
  let ν := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
  let σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) := fun i => Equiv.swap i (Fin.last n)
  have hμ_sing : ∀ s : ℝ≥0, μ {s} = 0 := by
    intro s
    refine le_antisymm ?_ zero_le
    exact (hμ {s}).trans (le_of_eq (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton s))
  let e : Fin (n + 1) → ((Fin (n + 1) → ℝ≥0) ≃ᵐ (Fin (n + 1) → ℝ≥0)) :=
    fun i => MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ≥0) (σ i)
  have he_apply : ∀ (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ≥0), e i x = x ∘ σ i := by
    intro i x
    funext j
    have h2 := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin (n + 1) => ℝ≥0)
      (e := σ i) x (σ i j)
    rw [Equiv.swap_apply_self] at h2
    rw [Function.comp_apply]
    change (Equiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ≥0) (σ i)) x j = x (σ i j)
    exact h2
  have hmp : ∀ i : Fin (n + 1), MeasurePreserving (e i) ν ν := by
    intro i
    exact measurePreserving_piCongrLeft (α := fun _ : Fin (n + 1) => ℝ≥0)
      (μ := fun _ : Fin (n + 1) => μ) (σ i)
  have hsupp_i : ∀ i : Fin (n + 1), ∀ᵐ x ∂ν, f (x ∘ σ i) ≠ 0 → ∀ j : Fin (n + 1), x j ≤ x i := by
    intro i
    filter_upwards [(hmp i).quasiMeasurePreserving.ae hsupp] with x hx hfx j
    have hfx' : f (e i x) ≠ 0 := by rwa [he_apply]
    have hk := hx hfx' (σ i j)
    rw [he_apply i x] at hk
    simpa [Function.comp_apply, σ, Equiv.swap_apply_self, Equiv.swap_apply_right] using hk
  have hsupp_all : ∀ᵐ x ∂ν, ∀ i : Fin (n + 1), f (x ∘ σ i) ≠ 0 → ∀ j, x j ≤ x i :=
    (Filter.eventually_all).2 hsupp_i
  have hties : ∀ᵐ x ∂ν, ∀ i j : Fin (n + 1), i ≠ j → x i ≠ x j := by
    have hall : ∀ᵐ x ∂ν, ∀ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2},
        x p.1.1 ≠ x p.1.2 := by
      rw [Filter.eventually_all]
      intro p
      have hzero := measure_tie_eq_zero hμ_sing p.2
      rw [measure_eq_zero_iff_ae_notMem] at hzero
      filter_upwards [hzero] with x hx
      exact hx
    filter_upwards [hall] with x hx i j hij
    exact hx ⟨(i, j), hij⟩
  have hbridge : ∀ᵐ x ∂ν, ((n : ℝ) + 1) * symmetrizedKernel f x =
      ∑ i : Fin (n + 1), f (x ∘ σ i) :=
    average_sum_ae hsym
  have hsq_ae : ∀ᵐ x ∂ν, (((n : ℝ) + 1) * symmetrizedKernel f x) ^ 2 =
      ∑ i : Fin (n + 1), (f (x ∘ σ i)) ^ 2 := by
    filter_upwards [hbridge, hsupp_all, hties] with x hx hxsupp hxtie
    rw [hx]
    refine sq_sum_eq_sum_sq_of_offDiag_zero ?_
    intro i j hij
    by_contra hprod
    have hfi : f (x ∘ σ i) ≠ 0 := by
      intro h0
      exact hprod (by rw [h0, zero_mul])
    have hfj : f (x ∘ σ j) ≠ 0 := by
      intro h0
      exact hprod (by rw [h0, mul_zero])
    have hle1 : x j ≤ x i := hxsupp i hfi j
    have hle2 : x i ≤ x j := hxsupp j hfj i
    exact hxtie i j hij (le_antisymm hle2 hle1)
  have hint_sq : ∀ i : Fin (n + 1), Integrable (fun x : Fin (n + 1) → ℝ≥0 => (f (x ∘ σ i)) ^ 2) ν := by
    intro i
    have h : Integrable (fun x : Fin (n + 1) → ℝ≥0 => f (e i x) ^ 2) ν :=
      (hmp i).integrable_comp_of_integrable hf.integrable_sq
    simpa [he_apply] using h
  have hInt_eq : ∫ x, (((n : ℝ) + 1) * symmetrizedKernel f x) ^ 2 ∂ν =
      ∑ i : Fin (n + 1), ∫ x, (f (x ∘ σ i)) ^ 2 ∂ν := by
    rw [integral_congr_ae hsq_ae]
    exact integral_finsetSum Finset.univ (fun i _ => hint_sq i)
  have hInt_swap : ∀ i : Fin (n + 1), ∫ x, (f (x ∘ σ i)) ^ 2 ∂ν = ∫ y, f y ^ 2 ∂ν := by
    intro i
    have h := (hmp i).integral_comp' (fun y : Fin (n + 1) → ℝ≥0 => f y ^ 2)
    simpa [he_apply] using h
  have hleft : ∫ x, (((n : ℝ) + 1) * symmetrizedKernel f x) ^ 2 ∂ν =
      ((n : ℝ) + 1) ^ 2 * ∫ x, symmetrizedKernel f x ^ 2 ∂ν := by
    have hfun : (fun x : Fin (n + 1) → ℝ≥0 => (((n : ℝ) + 1) * symmetrizedKernel f x) ^ 2) =
        fun x => ((n : ℝ) + 1) ^ 2 * symmetrizedKernel f x ^ 2 := by
      funext x
      rw [mul_pow]
    rw [hfun, integral_const_mul]
  have hmain : ((n : ℝ) + 1) ^ 2 * ∫ x, symmetrizedKernel f x ^ 2 ∂ν =
      ((n : ℝ) + 1) * ∫ x, f x ^ 2 ∂ν := by
    rw [← hleft, hInt_eq]
    simp_rw [hInt_swap]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [sq] at hmain
  rw [mul_assoc] at hmain
  exact mul_left_cancel₀ hn1 hmain

end Energy

end Kallenberg.Internal.MalliavinCalculus
