/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.ArrayIndex
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
public import Kallenberg.Internal.Exchangeability.ContractableArraySymmetry
public import Mathlib.Order.Hom.Set
public import Mathlib.Algebra.Order.Group.OrderIso

/-! # Auxiliary results: three conditionally independent contractable arrays on the rationals

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ConditionalCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Order isomorphisms of `ℚ` -/

/-- A strictly increasing bijection of `ℚ` that fixes `(-∞, c]` and sends `u` to `v`, for `c < u`
and `c < v`. -/
private lemma exists_orderIso_eq_of_lt {c u v : ℚ} (hcu : c < u) (hcv : c < v) :
    ∃ ψ : ℚ ≃o ℚ, (∀ x, x ≤ c → ψ x = x) ∧ ψ u = v := by
  let a : ℚ := (v - c) / (u - c)
  have ha : 0 < a := div_pos (sub_pos.mpr hcv) (sub_pos.mpr hcu)
  let f : ℚ → ℚ := fun x => if x ≤ c then x else c + a * (x - c)
  have hf_le : ∀ x, x ≤ c → f x = x := by
    intro x hx
    simp [f, hx]
  have hf_gt : ∀ x, c < x → f x = c + a * (x - c) := by
    intro x hx
    simp [f, not_le.mpr hx]
  have hmono : StrictMono f := by
    intro x y hxy
    by_cases hyc : y ≤ c
    · rw [hf_le x (le_trans hxy.le hyc), hf_le y hyc]
      exact hxy
    · have hcy : c < y := not_le.mp hyc
      by_cases hxc : x ≤ c
      · rw [hf_le x hxc, hf_gt y hcy]
        have hpos : 0 < a * (y - c) := mul_pos ha (sub_pos.mpr hcy)
        linarith
      · have hcx : c < x := not_le.mp hxc
        rw [hf_gt x hcx, hf_gt y hcy]
        have hsub : x - c < y - c := by linarith
        have hmul : a * (x - c) < a * (y - c) := mul_lt_mul_of_pos_left hsub ha
        linarith
  have hsurj : Function.Surjective f := by
    intro z
    by_cases hz : z ≤ c
    · exact ⟨z, hf_le z hz⟩
    · have hcz : c < z := not_le.mp hz
      refine ⟨c + (z - c) * (u - c) / (v - c), ?_⟩
      have hx : c < c + (z - c) * (u - c) / (v - c) := by
        have hpos : 0 < (z - c) * (u - c) / (v - c) :=
          div_pos (mul_pos (sub_pos.mpr hcz) (sub_pos.mpr hcu)) (sub_pos.mpr hcv)
        linarith
      rw [hf_gt _ hx]
      have huc : u - c ≠ 0 := (sub_pos.mpr hcu).ne'
      have hvc : v - c ≠ 0 := (sub_pos.mpr hcv).ne'
      have hxc : c + (z - c) * (u - c) / (v - c) - c = (z - c) * (u - c) / (v - c) := by
        ring
      rw [hxc]
      dsimp only [a]
      field_simp
      ring
  refine ⟨StrictMono.orderIsoOfSurjective f hmono hsurj, ?_, ?_⟩
  · intro x hx
    exact hf_le x hx
  · show f u = v
    rw [hf_gt u hcu]
    dsimp only [a]
    have huc : u - c ≠ 0 := (sub_pos.mpr hcu).ne'
    field_simp
    ring

/-- Given two strictly increasing sequences of the same length in `ℚ`, there is an order
automorphism of `ℚ` taking the first to the second. -/
theorem exists_orderIso_apply_eq {n : ℕ} (k k' : Fin n ↪o ℚ) :
    ∃ φ : ℚ ≃o ℚ, ∀ i, φ (k i) = k' i := by
  induction n with
  | zero => exact ⟨OrderIso.refl ℚ, fun i => i.elim0⟩
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨OrderIso.addRight (k' 0 - k 0), fun i => ?_⟩
      rw [Fin.eq_zero i]
      simp
    | succ m =>
      let k₁ : Fin (m + 1) ↪o ℚ := Fin.castSuccOrderEmb.comp k
      let k'₁ : Fin (m + 1) ↪o ℚ := Fin.castSuccOrderEmb.comp k'
      obtain ⟨φ, hφ⟩ := ih k₁ k'₁
      let m₀ : Fin (m + 2) := (Fin.last m).castSucc
      let c : ℚ := k' m₀
      let u : ℚ := φ (k (Fin.last (m + 1)))
      let v : ℚ := k' (Fin.last (m + 1))
      have hcm : φ (k m₀) = c := by
        have h := hφ (Fin.last m)
        have hcast : Fin.castSucc (Fin.last m) = m₀ := rfl
        simpa [k₁, k'₁, hcast, c] using h
      have hm_lt_last : m₀ < Fin.last (m + 1) := by
        rw [Fin.lt_def]
        simp [m₀]
      have hcu : c < u := by
        rw [← hcm]
        exact φ.strictMono (k.strictMono hm_lt_last)
      have hcv : c < v := k'.strictMono hm_lt_last
      obtain ⟨ψ, hψ_le, hψ_u⟩ := exists_orderIso_eq_of_lt hcu hcv
      refine ⟨φ.trans ψ, fun i => ?_⟩
      cases i using Fin.lastCases with
      | last =>
        change ψ (φ (k (Fin.last (m + 1)))) = k' (Fin.last (m + 1))
        exact hψ_u
      | cast j =>
        change ψ (φ (k j.castSucc)) = k' j.castSucc
        have hkj : φ (k j.castSucc) = k' j.castSucc := by
          have h := hφ j
          simpa [k₁, k'₁] using h
        rw [hkj]
        have hjm : j.castSucc ≤ m₀ := by
          rw [Fin.le_def]
          change j.val ≤ m
          exact Nat.lt_succ_iff.mp j.isLt
        exact hψ_le (k' j.castSucc) (k'.monotone hjm)

/-! ### Invariance of the triple under order automorphisms of `ℚ` -/

section OrderIsoInvariance

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Step for [kallenberg2021], Lemma 28.4 (ii): if `X` and `Z` are conditionally independent given
`Y`, and the pairs `(X, Y)` and `(Y, Z)` are contractable on `ℚ`, the law of the triple `(X, Y, Z)`
is invariant under order automorphisms of `ℚ`. -/
private lemma identDistrib_map_orderIso_of_condIndepField {S₁ S₂ S₃ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    [MeasurableSpace S₃] {d : ℕ∞} {X : SetIndex ℚ d → Ω → S₁} {Y : SetIndex ℚ d → Ω → S₂} {Z : SetIndex ℚ d → Ω → S₃}
    (hX : ∀ J, Measurable (X J)) (hY : ∀ J, Measurable (Y J)) (hZ : ∀ J, Measurable (Z J))
    (h : CondIndepField (MeasurableSpace.comap (fun ω J ↦ Y J ω) inferInstance)
      (MeasurableSpace.comap (fun ω J ↦ X J ω) inferInstance) (MeasurableSpace.comap (fun ω J ↦ Z J ω) inferInstance) P)
    (hXY : IsContractableOnSets (fun J ω ↦ (X J ω, Y J ω)) P)
    (hYZ : IsContractableOnSets (fun J ω ↦ (Y J ω, Z J ω)) P) (φ : ℚ ≃o ℚ) :
    IdentDistrib (fun ω (J : SetIndex ℚ d) ↦
        (X (J.map φ.toOrderEmbedding.toEmbedding) ω, Y (J.map φ.toOrderEmbedding.toEmbedding) ω,
          Z (J.map φ.toOrderEmbedding.toEmbedding) ω))
      (fun ω (J : SetIndex ℚ d) ↦ (X J ω, Y J ω, Z J ω)) P P := by
  let e : SetIndex ℚ d ≃ SetIndex ℚ d := SetIndex.equivMap φ.toEquiv
  have hid (J : SetIndex ℚ d) : J.map (OrderIso.refl ℚ).toOrderEmbedding.toEmbedding = J := SetIndex.map_refl J
  have hmeasXY : ∀ q : ℚ ↪ ℚ,
      AEMeasurable (fun ω (J : SetIndex ℚ d) ↦ (X (J.map q) ω, Y (J.map q) ω)) P := by
    intro q
    apply Measurable.aemeasurable
    rw [measurable_pi_iff]
    intro J
    exact (hX _).prodMk (hY _)
  have hmeasYZ : ∀ q : ℚ ↪ ℚ,
      AEMeasurable (fun ω (J : SetIndex ℚ d) ↦ (Y (J.map q) ω, Z (J.map q) ω)) P := by
    intro q
    apply Measurable.aemeasurable
    rw [measurable_pi_iff]
    intro J
    exact (hY _).prodMk (hZ _)
  have hpairXY : IdentDistrib
      (fun ω (J : SetIndex ℚ d) ↦ (X (e J) ω, Y (e J) ω))
      (fun ω (J : SetIndex ℚ d) ↦ (X J ω, Y J ω)) P P := by
    have h0 := identDistrib_map_of_isContractableOnSets hXY φ.toOrderEmbedding
      (OrderIso.refl ℚ).toOrderEmbedding (hmeasXY φ.toOrderEmbedding.toEmbedding)
      (hmeasXY (OrderIso.refl ℚ).toOrderEmbedding.toEmbedding)
    simp only [hid] at h0
    exact h0
  have hpairYZ : IdentDistrib
      (fun ω (J : SetIndex ℚ d) ↦ (Y (e J) ω, Z (e J) ω))
      (fun ω (J : SetIndex ℚ d) ↦ (Y J ω, Z J ω)) P P := by
    have h0 := identDistrib_map_of_isContractableOnSets hYZ φ.toOrderEmbedding
      (OrderIso.refl ℚ).toOrderEmbedding (hmeasYZ φ.toOrderEmbedding.toEmbedding)
      (hmeasYZ (OrderIso.refl ℚ).toOrderEmbedding.toEmbedding)
    simp only [hid] at h0
    exact h0
  have hxy : IdentDistrib
      (fun ω ↦ (fun J : SetIndex ℚ d ↦ X (e J) ω, fun J ↦ Y (e J) ω))
      (fun ω ↦ (fun J : SetIndex ℚ d ↦ X J ω, fun J ↦ Y J ω)) P P :=
    hpairXY.comp (u := fun (F : SetIndex ℚ d → S₁ × S₂) ↦ (fun J ↦ (F J).1, fun J ↦ (F J).2))
      (by fun_prop)
  have hyz : IdentDistrib
      (fun ω ↦ (fun J : SetIndex ℚ d ↦ Y (e J) ω, fun J ↦ Z (e J) ω))
      (fun ω ↦ (fun J : SetIndex ℚ d ↦ Y J ω, fun J ↦ Z J ω)) P P :=
    hpairYZ.comp (u := fun (F : SetIndex ℚ d → S₂ × S₃) ↦ (fun J ↦ (F J).1, fun J ↦ (F J).2))
      (by fun_prop)
  exact (identDistrib_comp_equiv_of_condIndepField hX hY hZ h e e e hxy hyz).comp
    (u := fun (F : (SetIndex ℚ d → S₁) × (SetIndex ℚ d → S₂) × (SetIndex ℚ d → S₃)) ↦
      fun J : SetIndex ℚ d ↦ (F.1 J, F.2.1 J, F.2.2 J)) (by fun_prop)

/-- [kallenberg2021], Lemma 28.4 (ii): let `X`, `Y`, `Z` be arrays on `ℚ̃^d` such that `X` and `Z`
are conditionally independent given `Y`. If the pairs `(X, Y)` and `(Y, Z)` are contractable, so is
the triple `(X, Y, Z)`. The index set is `ℚ`, as in the book. -/
theorem isContractableOnSets_prodMk_of_condIndepField {S₁ S₂ S₃ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    [MeasurableSpace S₃] {d : ℕ∞} {X : SetIndex ℚ d → Ω → S₁} {Y : SetIndex ℚ d → Ω → S₂} {Z : SetIndex ℚ d → Ω → S₃}
    (hX : ∀ J, Measurable (X J)) (hY : ∀ J, Measurable (Y J)) (hZ : ∀ J, Measurable (Z J))
    (h : CondIndepField (MeasurableSpace.comap (fun ω J ↦ Y J ω) inferInstance)
      (MeasurableSpace.comap (fun ω J ↦ X J ω) inferInstance) (MeasurableSpace.comap (fun ω J ↦ Z J ω) inferInstance) P)
    (hXY : IsContractableOnSets (fun J ω ↦ (X J ω, Y J ω)) P) (hYZ : IsContractableOnSets (fun J ω ↦ (Y J ω, Z J ω)) P) :
    IsContractableOnSets (fun J ω ↦ (X J ω, Y J ω, Z J ω)) P := by
  intro n f hf g hg
  rcases hf with ⟨p, rfl⟩
  rcases hg with ⟨q, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_orderIso_apply_eq p q
  have hmap : ∀ J : SetIndex (Fin n) d,
      (J.map p.toEmbedding).map φ.toOrderEmbedding.toEmbedding = J.map q.toEmbedding := by
    intro J
    rw [SetIndex.map_map]
    congr 1
    ext i
    exact hφ i
  have h2 := identDistrib_map_orderIso_of_condIndepField hX hY hZ h hXY hYZ φ
  let u : (SetIndex ℚ d → S₁ × S₂ × S₃) → (SetIndex (Fin n) d → S₁ × S₂ × S₃) :=
    fun F J ↦ F (J.map p.toEmbedding)
  have hu : Measurable u := by
    rw [measurable_pi_iff]
    intro J
    exact measurable_pi_apply (J.map p.toEmbedding)
  have h3 := h2.comp hu
  have hleft : (u ∘ fun ω (K : SetIndex ℚ d) ↦
      (X (K.map φ.toOrderEmbedding.toEmbedding) ω, Y (K.map φ.toOrderEmbedding.toEmbedding) ω,
        Z (K.map φ.toOrderEmbedding.toEmbedding) ω)) =
      fun ω (J : SetIndex (Fin n) d) ↦
        (X (J.map q.toEmbedding) ω, Y (J.map q.toEmbedding) ω, Z (J.map q.toEmbedding) ω) := by
    funext ω J
    simp [u, hmap J]
  have hright : (u ∘ fun ω (K : SetIndex ℚ d) ↦ (X K ω, Y K ω, Z K ω)) =
      fun ω (J : SetIndex (Fin n) d) ↦
        (X (J.map p.toEmbedding) ω, Y (J.map p.toEmbedding) ω, Z (J.map p.toEmbedding) ω) := by
    funext ω J
    simp [u]
  rw [hleft, hright] at h3
  exact h3.symm

end OrderIsoInvariance

end Kallenberg.Internal.Exchangeability
