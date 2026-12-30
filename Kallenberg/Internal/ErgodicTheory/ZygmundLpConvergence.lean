/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.BirkhoffLpConvergence
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Finset
public import Mathlib.Order.Filter.AtTopBot.Map
public import Mathlib.Order.Filter.AtTopBot.Prod
public import Mathlib.Order.Fin.Tuple

/-! # Auxiliary results

[kallenberg2021], 25.12: convergence in L^p, for maps that need not commute.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SeveralTransformations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section OrderedIterate

/-- The ordered product of powers of `d + 1` maps is the ordered product for the first `d` maps,
composed with the power of the last map. -/
theorem orderedIterate_castSucc_last {S : Type*} {d : ℕ} (T : Fin (d + 1) → S → S)
    (k : Fin (d + 1) → ℕ) :
    Function.orderedIterate T k =
      Function.orderedIterate (T ∘ Fin.castSucc) (k ∘ Fin.castSucc) ∘ (T (Fin.last d))^[k (Fin.last d)] := by
  unfold Function.orderedIterate
  rw [List.ofFn_succ', List.concat_eq_append, List.foldr_append]
  have hfold : ∀ (l : List (S → S)) (g : S → S),
      l.foldr (· ∘ ·) g = l.foldr (· ∘ ·) id ∘ g := by
    intro l g
    induction l with
    | nil => simp
    | cons f l ih =>
        simp only [List.foldr_cons, ih, Function.comp_assoc]
  rw [hfold]
  simp [Function.comp_def]

/-- The ordered product of powers of maps that preserve `μ` preserves `μ`. -/
theorem measurePreserving_orderedIterate {S : Type*} [MeasurableSpace S] {μ : Measure S} {d : ℕ} {T : Fin d → S → S}
    (hT : ∀ i, MeasurePreserving (T i) μ μ) (k : Fin d → ℕ) : MeasurePreserving (Function.orderedIterate T k) μ μ := by
  induction d with
  | zero => simpa [Function.orderedIterate] using MeasurePreserving.id μ
  | succ d ih =>
    rw [orderedIterate_castSucc_last]
    exact (ih (fun i ↦ hT i.castSucc) _).comp ((hT _).iterate _)

end OrderedIterate

section Average

/-- The average of [kallenberg2021], formula (3) of Chapter 25, over `d + 1` maps is the average
along the last map of the averages over the first `d` maps. -/
theorem orderedAverage_castSucc_last {S : Type*} {d : ℕ} (T : Fin (d + 1) → S → S)
    (n : Fin (d + 1) → ℕ) (f : S → ℝ) (x : S) :
    (∏ i, (n i : ℝ))⁻¹ *
        ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
          f (Function.orderedIterate T k x) =
      (n (Fin.last d) : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (n (Fin.last d)),
          ((∏ i : Fin d, (n (Fin.castSucc i) : ℝ))⁻¹ *
            ∑ k ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (n (Fin.castSucc i))),
              f (Function.orderedIterate (T ∘ Fin.castSucc) k ((T (Fin.last d))^[j] x))) := by
  set m : ℕ := n (Fin.last d)
  set n' : Fin d → ℕ := fun i ↦ n (Fin.castSucc i)
  set P : ℝ := ∏ i : Fin d, (n' i : ℝ)
  set s : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset (fun i ↦ Finset.range (n i))
  set s' : Finset (Fin d → ℕ) := Fintype.piFinset (fun i ↦ Finset.range (n' i))
  have hsum : ∑ k ∈ s, f (Function.orderedIterate T k x) =
      ∑ j ∈ Finset.range m, ∑ k ∈ s', f (Function.orderedIterate (T ∘ Fin.castSucc) k ((T (Fin.last d))^[j] x)) := by
    rw [← Finset.sum_product (s := Finset.range m) (t := s')
      (f := fun p : ℕ × (Fin d → ℕ) ↦ f (Function.orderedIterate (T ∘ Fin.castSucc) p.2 ((T (Fin.last d))^[p.1] x)))]
    refine Finset.sum_nbij' (fun k ↦ (k (Fin.last d), Fin.init k))
      (fun p ↦ Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [s, s', m, n', Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range] at hk ⊢
      exact ⟨hk (Fin.last d), fun i ↦ hk i.castSucc⟩
    · intro p hp
      simp only [s, s', m, n', Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range] at hp ⊢
      intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa [Fin.snoc_castSucc] using hp.2 j
      · simpa [Fin.snoc_last] using hp.1
    · intro k _
      exact Fin.snoc_init_self k
    · intro p _
      simp
    · intro k _
      simp only [orderedIterate_castSucc_last, Function.comp_apply]
      rfl
  rw [hsum, Fin.prod_univ_castSucc (fun i : Fin (d + 1) ↦ (n i : ℝ))]
  simp only [P, m, n']
  rw [mul_inv, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Average

section CondExp

/-- The iterated conditional expectation for `d + 1` σ-fields, the first one used first, is the
conditional expectation, for the last σ-field, of the iterated conditional expectation for the first
`d`. -/
theorem iteratedCondExp_reverse_ofFn_castSucc_last {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    {d : ℕ} (𝓖 : Fin (d + 1) → MeasurableSpace Ω) (g : Ω → ℝ) :
    iteratedCondExp P (List.ofFn 𝓖).reverse g =
      P[iteratedCondExp P (List.ofFn fun i : Fin d ↦ 𝓖 (Fin.castSucc i)).reverse g | 𝓖 (Fin.last d)] := by
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  simp [iteratedCondExp]

/-- An iterated conditional expectation of an integrable function is integrable. -/
theorem integrable_iteratedCondExp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (L : List (MeasurableSpace Ω)) {f : Ω → ℝ} (hf : Integrable f P) : Integrable (iteratedCondExp P L f) P := by
  induction L with
  | nil => simpa [iteratedCondExp] using hf
  | cons 𝓖 L ih =>
      simp only [iteratedCondExp, List.foldr_cons]
      exact integrable_condExp

/-- Iterated conditional expectation commutes with pull-back along a measure-preserving map. -/
theorem iteratedCondExp_comp_measurePreserving {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P)
    (L : List (MeasurableSpace Ω)) (hL : ∀ 𝓖 ∈ L, 𝓖 ≤ m)
    {f : Ω → ℝ} (hf : Integrable f P) :
    iteratedCondExp P' (L.map fun 𝓖 ↦ 𝓖.comap π) (f ∘ π) =ᵐ[P']
      (iteratedCondExp P L f) ∘ π := by
  induction L generalizing f with
  | nil => simp [iteratedCondExp]
  | cons 𝓖 L ih =>
      have h𝓖 : 𝓖 ≤ m := hL 𝓖 (by simp)
      have hL' : ∀ 𝓗 ∈ L, 𝓗 ≤ m := fun 𝓗 h𝓗 ↦ hL 𝓗 (by simp [h𝓗])
      have hinner : Integrable (iteratedCondExp P L f) P := integrable_iteratedCondExp L hf
      have h1 : P'[iteratedCondExp P L f ∘ π | 𝓖.comap π] =ᵐ[P']
          (P[iteratedCondExp P L f | 𝓖]) ∘ π :=
        condExp_comp_measurePreserving (m := m) h𝓖 hπ hinner
      have h2 := ih hL' hf
      have h3 := condExp_congr_ae (m := 𝓖.comap π) (μ := P')
        (f := iteratedCondExp P' (L.map fun 𝓗 ↦ 𝓗.comap π) (f ∘ π))
        (g := iteratedCondExp P L f ∘ π) h2
      exact h3.trans h1

end CondExp

section Measurability

private theorem aestronglyMeasurable_orderedAverage
    {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {d : ℕ} {T : Fin d → S → S} (hT : ∀ i, MeasurePreserving (T i) μ μ)
    {f : S → ℝ} (hf : AEStronglyMeasurable f μ) (n : Fin d → ℕ) :
    AEStronglyMeasurable (fun x ↦ (∏ i, (n i : ℝ))⁻¹ *
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
        f (Function.orderedIterate T k x)) μ := by
  classical
  set s : Finset (Fin d → ℕ) := Fintype.piFinset (fun i ↦ Finset.range (n i))
  have hcomp : ∀ k : Fin d → ℕ,
      AEStronglyMeasurable (fun x ↦ f (Function.orderedIterate T k x)) μ := fun k ↦
    hf.comp_quasiMeasurePreserving (measurePreserving_orderedIterate hT k).quasiMeasurePreserving
  have hsum : AEStronglyMeasurable (fun x ↦ ∑ k ∈ s, f (Function.orderedIterate T k x)) μ :=
    s.aestronglyMeasurable_fun_sum fun k _ ↦ hcomp k
  have hscale := hsum.const_smul (∏ i, (n i : ℝ))⁻¹
  have hfun : ((∏ i, (n i : ℝ))⁻¹ • fun x ↦ ∑ k ∈ s, f (Function.orderedIterate T k x))
      = fun x ↦ (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ s, f (Function.orderedIterate T k x) := by
    funext x
    simp [Pi.smul_apply, smul_eq_mul]
  rwa [hfun] at hscale

private theorem memLp_iteratedCondExp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (L : List (MeasurableSpace Ω)) {f : Ω → ℝ} (hf : MemLp f p P) :
    MemLp (iteratedCondExp P L f) p P := by
  induction L with
  | nil => simpa [iteratedCondExp] using hf
  | cons 𝓖 L ih =>
      simp only [iteratedCondExp, List.foldr_cons]
      exact ih.condExp hp

private theorem aestronglyMeasurable_iteratedCondExp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (L : List (MeasurableSpace Ω)) {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    AEStronglyMeasurable (iteratedCondExp P L f) P := by
  induction L with
  | nil => simpa [iteratedCondExp] using hf
  | cons 𝓖 L ih =>
      simp only [iteratedCondExp, List.foldr_cons]
      exact (integrable_condExp (μ := P) (m := 𝓖)
        (f := iteratedCondExp P L f)).aestronglyMeasurable

private theorem eLpNorm_orbitAverage_le
    {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {U : S → S} (hU : MeasurePreserving U μ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : S → ℝ} (hg : AEStronglyMeasurable g μ) (m : ℕ) :
    eLpNorm (fun x ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, g (U^[j] x)) p μ ≤ eLpNorm g p μ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hcoef : ‖(m : ℝ)⁻¹‖ₑ = (m : ℝ≥0∞)⁻¹ := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hm_pos), ENNReal.ofReal_inv_of_pos hm_pos,
      ENNReal.ofReal_natCast]
  calc
    eLpNorm (fun x ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, g (U^[j] x)) p μ
        = eLpNorm ((m : ℝ)⁻¹ • fun x ↦ ∑ j ∈ Finset.range m, g (U^[j] x)) p μ := by
            rfl
    _ = ‖(m : ℝ)⁻¹‖ₑ * eLpNorm (fun x ↦ ∑ j ∈ Finset.range m, g (U^[j] x)) p μ :=
          eLpNorm_const_smul _ _ _ _
    _ ≤ ‖(m : ℝ)⁻¹‖ₑ * ∑ j ∈ Finset.range m, eLpNorm (fun x ↦ g (U^[j] x)) p μ := by
          gcongr
          have hsumfun : (fun x ↦ ∑ j ∈ Finset.range m, g (U^[j] x)) =
              ∑ j ∈ Finset.range m, (fun x ↦ g (U^[j] x)) := by
            funext x
            simp
          rw [hsumfun]
          exact eLpNorm_sum_le hp
    _ = ‖(m : ℝ)⁻¹‖ₑ * ∑ j ∈ Finset.range m, eLpNorm g p μ := by
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          exact eLpNorm_comp_measurePreserving hg (hU.iterate j)
    _ = ‖(m : ℝ)⁻¹‖ₑ * ((m : ℝ≥0∞) * eLpNorm g p μ) := by
          congr 1
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = eLpNorm g p μ := by
          rw [hcoef, ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.2 hm) (ENNReal.natCast_ne_top m)]

end Measurability

private theorem tendsto_eLpNorm_orderedAverage_sub_iteratedCondExp
    {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] :
    ∀ {d : ℕ} (T : Fin d → S → S), (∀ i, MeasurePreserving (T i) μ μ) →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → ∀ {f : S → ℝ}, MemLp f p μ →
      Tendsto (fun n : Fin d → ℕ ↦ eLpNorm (fun x ↦
        (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
          f (Function.orderedIterate T k x) -
        iteratedCondExp μ (List.ofFn fun i ↦ MeasurableSpace.invariants (T i)).reverse f x) p μ)
        atTop (𝓝 0) := by
  intro d
  induction d with
  | zero =>
      intro T hT p hp hp' f hf
      have hzero : ∀ n : Fin 0 → ℕ, eLpNorm (fun x ↦
          (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
            f (Function.orderedIterate T k x) -
          iteratedCondExp μ (List.ofFn fun i ↦ MeasurableSpace.invariants (T i)).reverse f x) p μ = 0 := by
        intro n
        have hconst : (fun x ↦
            (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
              f (Function.orderedIterate T k x) -
            iteratedCondExp μ (List.ofFn fun i ↦ MeasurableSpace.invariants (T i)).reverse f x) = 0 := by
          funext x
          simp [Function.orderedIterate, iteratedCondExp]
        rw [hconst, eLpNorm_zero]
      exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ (hzero n).symm)
  | succ d ih =>
      intro T hT p hp hp' f hf
      let T₀ : Fin d → S → S := T ∘ Fin.castSucc
      let U : S → S := T (Fin.last d)
      have hU : MeasurePreserving U μ μ := hT (Fin.last d)
      have hT₀ : ∀ i, MeasurePreserving (T₀ i) μ μ := fun i ↦ hT (Fin.castSucc i)
      let L₀ : List (MeasurableSpace S) := List.ofFn fun i : Fin d ↦ MeasurableSpace.invariants (T₀ i)
      let L : List (MeasurableSpace S) := List.ofFn fun i : Fin (d + 1) ↦ MeasurableSpace.invariants (T i)
      let fLim : S → ℝ := iteratedCondExp μ L₀.reverse f
      let c : S → ℝ := μ[fLim | MeasurableSpace.invariants U]
      have hfLim : MemLp fLim p μ := by
        simpa only [fLim] using memLp_iteratedCondExp hp L₀.reverse hf
      let v' : (Fin d → ℕ) → ℝ≥0∞ := fun n' ↦ eLpNorm (fun x ↦
        (∏ i, (n' i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n' i)),
          f (Function.orderedIterate T₀ k x) - fLim x) p μ
      let w' : ℕ → ℝ≥0∞ := fun m ↦ eLpNorm (fun x ↦
        (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, fLim (U^[j] x) - c x) p μ
      let u : ℕ × (Fin d → ℕ) → ℝ≥0∞ := fun q ↦ eLpNorm (fun x ↦
        (q.1 : ℝ)⁻¹ * ∑ j ∈ Finset.range q.1,
          ((∏ i, (q.2 i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (q.2 i)),
            f (Function.orderedIterate T₀ k (U^[j] x))) - c x) p μ
      have hv : Tendsto v' atTop (𝓝 0) := by
        simpa only [v', fLim, L₀, T₀] using ih T₀ hT₀ hp hp' hf
      have hw : Tendsto w' atTop (𝓝 0) := by
        simpa only [w', c, U] using
          (MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp hU hp hp' hfLim)
      have hbound : ∀ q : ℕ × (Fin d → ℕ), u q ≤ v' q.2 + w' q.1 := by
        intro q
        set m : ℕ := q.1
        set n' : Fin d → ℕ := q.2
        set A : S → ℝ := fun y ↦
          (∏ i, (n' i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n' i)),
            f (Function.orderedIterate T₀ k y)
        let F : S → ℝ := fun x ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, (A (U^[j] x) - fLim (U^[j] x))
        let G : S → ℝ := fun x ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, fLim (U^[j] x) - c x
        have hu_eq : u q = eLpNorm (fun x ↦
            (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, A (U^[j] x) - c x) p μ := rfl
        have hsplit : (fun x ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, A (U^[j] x) - c x) = F + G := by
          funext x
          change (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, A (U^[j] x) - c x =
            (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, (A (U^[j] x) - fLim (U^[j] x)) +
              ((m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, fLim (U^[j] x) - c x)
          simp only [Finset.sum_sub_distrib, mul_sub]
          ring
        have htri : eLpNorm (F + G) p μ ≤ eLpNorm F p μ + eLpNorm G p μ :=
          eLpNorm_add_le (p := p) (μ := μ) (f := F) (g := G) hp
        have hcontr : eLpNorm F p μ ≤ eLpNorm (fun x ↦ A x - fLim x) p μ := by
          have hAESM : AEStronglyMeasurable (fun x ↦ A x - fLim x) μ :=
            (aestronglyMeasurable_orderedAverage hT₀ hf.aestronglyMeasurable n').sub hfLim.aestronglyMeasurable
          exact eLpNorm_orbitAverage_le hU hp hAESM m
        have hG : eLpNorm G p μ = w' q.1 := by
          simp only [G, w', m]
        rw [hu_eq, hsplit]
        refine htri.trans (le_trans (add_le_add_left hcontr _) ?_)
        rw [hG]
      have hv_prod : Tendsto (fun q : ℕ × (Fin d → ℕ) ↦ v' q.2) (atTop ×ˢ atTop) (𝓝 0) :=
        hv.comp tendsto_snd
      have hw_prod : Tendsto (fun q : ℕ × (Fin d → ℕ) ↦ w' q.1) (atTop ×ˢ atTop) (𝓝 0) :=
        hw.comp tendsto_fst
      have hvw : Tendsto (fun q : ℕ × (Fin d → ℕ) ↦ v' q.2 + w' q.1) (atTop ×ˢ atTop) (𝓝 0) := by
        simpa using hv_prod.add hw_prod
      have hu_prod : Tendsto u (atTop ×ˢ atTop) (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvw
          (Filter.Eventually.of_forall fun q ↦ (zero_le : (0 : ℝ≥0∞) ≤ u q))
          (Filter.Eventually.of_forall hbound)
      let e : ℕ × (Fin d → ℕ) ≃o (Fin (d + 1) → ℕ) := Fin.snocOrderIso (fun _ ↦ ℕ)
      have hsymm : Tendsto (e.symm : (Fin (d + 1) → ℕ) → ℕ × (Fin d → ℕ)) atTop (atTop ×ˢ atTop) := by
        rw [prod_atTop_atTop_eq]
        exact e.symm.tendsto_atTop
      have hcomp : Tendsto (u ∘ e.symm) atTop (𝓝 0) := hu_prod.comp hsymm
      refine hcomp.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      have hsymm_apply : e.symm n = (n (Fin.last d), Fin.init n) := by
        simp [e, Fin.snocOrderIso, Fin.snocEquiv]
      rw [Function.comp_apply, hsymm_apply]
      let n' : Fin d → ℕ := Fin.init n
      change eLpNorm (fun x ↦
        (n (Fin.last d) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n (Fin.last d)),
          ((∏ i, (n' i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n' i)),
            f (Function.orderedIterate T₀ k (U^[j] x))) - c x) p μ =
        eLpNorm (fun x ↦
          (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
            f (Function.orderedIterate T k x) - iteratedCondExp μ L.reverse f x) p μ
      have hpt : (fun x ↦
          (n (Fin.last d) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n (Fin.last d)),
            ((∏ i, (n' i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n' i)),
              f (Function.orderedIterate T₀ k (U^[j] x))) - c x) =
          (fun x ↦
            (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
              f (Function.orderedIterate T k x) - iteratedCondExp μ L.reverse f x) := by
        funext x
        have h1 : iteratedCondExp μ L.reverse f x = c x := by
          simp only [L, c, fLim, L₀, U, T₀]
          exact congrFun (iteratedCondExp_reverse_ofFn_castSucc_last μ
            (fun i ↦ MeasurableSpace.invariants (T i)) f) x
        have h2 : (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
            f (Function.orderedIterate T k x) =
            (n (Fin.last d) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n (Fin.last d)),
              ((∏ i, (n' i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n' i)),
                f (Function.orderedIterate T₀ k (U^[j] x))) := by
          simpa only [n', T₀, U, Fin.init] using orderedAverage_castSucc_last T n f x
        rw [h1, h2]
      rw [hpt]

section Target

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S]
  {ξ : Ω → S} {d : ℕ} {T : Fin d → S → S}

/-- [kallenberg2021], Theorem 25.12 (Zygmund), convergence in `L^p`: if `f` is in `L^p` for the law
of `ξ`, with `1 ≤ p < ∞`, then the averages of the first part converge in `L^p`. For `p = 1` the
function need not be in `L log^{d-1} L`. -/
theorem tendsto_eLpNorm_prod_inv_mul_sum_sub_iteratedCondExp (hξ : Measurable ξ)
    (hT : ∀ i, MeasurePreserving (T i) (P.map ξ) (P.map ξ))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : S → ℝ} (hf : MemLp f p (P.map ξ)) :
    Tendsto (fun n : Fin d → ℕ ↦ eLpNorm (fun ω ↦
      (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset fun i ↦ Finset.range (n i), f (Function.orderedIterate T k (ξ ω)) -
        iteratedCondExp P (List.ofFn fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ).reverse (fun ω ↦ f (ξ ω)) ω) p P) atTop
      (𝓝 0) := by
  have probabilityMap : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  let mS : MeasurableSpace S := ‹MeasurableSpace S›
  let L : List (MeasurableSpace S) := List.ofFn fun i ↦ MeasurableSpace.invariants (T i)
  have hstate := tendsto_eLpNorm_orderedAverage_sub_iteratedCondExp (μ := P.map ξ) T hT hp hp' hf
  have hL : ∀ 𝓖 ∈ L, 𝓖 ≤ mS := by
    intro 𝓖 h𝓖
    rw [List.mem_ofFn'] at h𝓖
    obtain ⟨i, rfl⟩ := h𝓖
    exact MeasurableSpace.invariants_le (T i)
  have hLmap : L.map (fun 𝓖 ↦ 𝓖.comap ξ) =
      List.ofFn fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ := by
    simpa only [L] using (List.ofFn_comp' (fun i : Fin d ↦ MeasurableSpace.invariants (T i))
      (fun 𝓖 : MeasurableSpace S ↦ 𝓖.comap ξ)).symm
  have hLrev : ∀ 𝓖 ∈ L.reverse, 𝓖 ≤ mS := by
    intro 𝓖 h𝓖
    exact hL 𝓖 (List.mem_reverse.mp h𝓖)
  have hcond : iteratedCondExp P (L.reverse.map fun 𝓖 ↦ 𝓖.comap ξ) (f ∘ ξ) =ᵐ[P]
      (iteratedCondExp (P.map ξ) L.reverse f) ∘ ξ :=
    iteratedCondExp_comp_measurePreserving (m := mS) (m' := ‹MeasurableSpace Ω›)
      (P := P.map ξ) (P' := P) (hξ.measurePreserving P) L.reverse hLrev (hf.integrable hp)
  have hlist : L.reverse.map (fun 𝓖 ↦ 𝓖.comap ξ) =
      (List.ofFn fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ).reverse := by
    rw [List.map_reverse, hLmap]
  have hcond' : iteratedCondExp P (List.ofFn fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ).reverse
        (fun ω ↦ f (ξ ω)) =ᵐ[P] (iteratedCondExp (P.map ξ) L.reverse f) ∘ ξ := by
    rw [← hlist]
    simpa only [Function.comp_def] using hcond
  have hG_aes : ∀ n : Fin d → ℕ, AEStronglyMeasurable (fun x ↦
      (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
        f (Function.orderedIterate T k x) -
      iteratedCondExp (P.map ξ) L.reverse f x) (P.map ξ) := by
    intro n
    exact (aestronglyMeasurable_orderedAverage hT hf.aestronglyMeasurable n).sub
      (aestronglyMeasurable_iteratedCondExp L.reverse hf.aestronglyMeasurable)
  have hEq : ∀ n : Fin d → ℕ,
      eLpNorm (fun ω ↦
        (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
          f (Function.orderedIterate T k (ξ ω)) -
        iteratedCondExp P (List.ofFn fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ).reverse
          (fun ω ↦ f (ξ ω)) ω) p P =
      eLpNorm (fun x ↦
        (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
          f (Function.orderedIterate T k x) -
        iteratedCondExp (P.map ξ) L.reverse f x) p (P.map ξ) := by
    intro n
    have hfun_eq : (fun ω ↦
        (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
          f (Function.orderedIterate T k (ξ ω)) -
        iteratedCondExp P (List.ofFn fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ).reverse
          (fun ω ↦ f (ξ ω)) ω) =ᵐ[P]
        (fun x ↦
          (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
            f (Function.orderedIterate T k x) -
          iteratedCondExp (P.map ξ) L.reverse f x) ∘ ξ := by
      filter_upwards [hcond'] with ω hω
      simp only [Function.comp_apply] at hω
      rw [hω]
      rfl
    calc
      eLpNorm (fun ω ↦
          (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
            f (Function.orderedIterate T k (ξ ω)) -
          iteratedCondExp P (List.ofFn fun i ↦ (MeasurableSpace.invariants (T i)).comap ξ).reverse
            (fun ω ↦ f (ξ ω)) ω) p P
          = eLpNorm ((fun x ↦
              (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
                f (Function.orderedIterate T k x) -
              iteratedCondExp (P.map ξ) L.reverse f x) ∘ ξ) p P := eLpNorm_congr_ae hfun_eq
      _ = eLpNorm (fun x ↦
            (∏ i, (n i : ℝ))⁻¹ * ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.range (n i)),
              f (Function.orderedIterate T k x) -
            iteratedCondExp (P.map ξ) L.reverse f x) p (P.map ξ) :=
            (eLpNorm_map_measure (hG_aes n) hξ.aemeasurable).symm
  exact hstate.congr' (Filter.Eventually.of_forall fun n ↦ (hEq n).symm)

end Target

end Kallenberg.Internal.ErgodicTheory
