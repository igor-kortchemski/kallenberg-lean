/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.StationaryProcess
public import Kallenberg.Internal.ErgodicTheory.BallotMaximalInequality
public import Kallenberg.Internal.ErgodicTheory.IntegerCrossingProbability
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # Auxiliary results: The ballot theorems for finite cyclic sequences

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.BallotTheorems`.

* `condLExp_comp_eq_sum_inv_card_mul_sum`: for a stationary cyclic sequence `ξ` and `f ≥ 0`, the
  conditional expectation `E[f(ξ_0) | 𝓘_ξ]` equals the average `N⁻¹ ∑ k, f(ξ_k)` almost surely.
* `exists_extension_uniform_mul_iSup_average_le_of_fin`: Corollary 25.28 (i) for finite cyclic
  sequences.
* `condLExp_exists_le_sum_ae_eq_min_one_of_fin`: Corollary 25.28 (ii) for finite cyclic sequences.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.ErgodicTheory

private lemma fin_ofNat_succ (N : ℕ) [NeZero N] (k : ℕ) :
    Fin.ofNat N (k + 1) = Fin.ofNat N k + 1 := by
  ext
  simp [Fin.val_add, Nat.add_mod]

private lemma fin_ofNat_val {N : ℕ} [NeZero N] (j : Fin N) : Fin.ofNat N j.val = j := by
  ext
  simp

private lemma shiftPath_one_iterate_fin {N : ℕ} [NeZero N] {S : Type*} (k : ℕ) :
    (shiftPath (1 : Fin N) : (Fin N → S) → Fin N → S)^[k] = shiftPath (Fin.ofNat N k) := by
  induction k with
  | zero =>
      funext x i
      simp [shiftPath, Fin.ofNat]
  | succ k ih =>
      funext x i
      rw [Function.iterate_succ_apply', ih]
      simp only [shiftPath]
      rw [add_assoc, add_comm (1 : Fin N) (Fin.ofNat N k), ← add_assoc]
      rw [show Fin.ofNat N (k + 1) = Fin.ofNat N k + 1 from fin_ofNat_succ N k, add_assoc]

/-- The σ-field of the sets of sequences indexed by `Fin N` that are invariant under all the cyclic
shifts. -/
private abbrev finShiftInvariants (N : ℕ) (S : Type*) [MeasurableSpace S] :
    MeasurableSpace (Fin N → S) :=
  MeasurableSpace.jointInvariants (fun j : Fin N ↦ shiftPath (S := S) j)

private lemma invariants_shiftPath_one_eq_jointInvariants {N : ℕ} [NeZero N] {S : Type*} [MeasurableSpace S] :
    MeasurableSpace.invariants (shiftPath (1 : Fin N) : (Fin N → S) → Fin N → S) =
      MeasurableSpace.jointInvariants (fun j : Fin N ↦ shiftPath (S := S) j) := by
  apply le_antisymm
  · refine le_inf (MeasurableSpace.invariants_le _) (le_iInf fun j ↦ ?_)
    have h := shiftPath_one_iterate_fin (N := N) (S := S) (j : ℕ)
    rw [fin_ofNat_val j] at h
    change MeasurableSpace.invariants (shiftPath (1 : Fin N) : (Fin N → S) → Fin N → S) ≤
      MeasurableSpace.invariants (shiftPath j)
    rw [← h]
    exact MeasurableSpace.le_invariants_iterate _ (j : ℕ)
  · exact le_trans inf_le_right (iInf_le _ 1)

private lemma eval_zero_shiftPath_iterate_fin {N : ℕ} [NeZero N] {S : Type*} (k : ℕ) (x : Fin N → S) :
    (fun y : Fin N → S => y 0) ((shiftPath (1 : Fin N))^[k] x) = x (Fin.ofNat N k) := by
  rw [shiftPath_one_iterate_fin (N := N) (S := S) k]
  simp [shiftPath]

private lemma sum_range_fin_add_N {N : ℕ} [NeZero N] {α : Type*} [AddCommMonoid α]
    (x : Fin N → α) (a : ℕ) :
    ∑ i ∈ Finset.range (a + N), x (Fin.ofNat N i) =
      ∑ i ∈ Finset.range a, x (Fin.ofNat N i) + ∑ i ∈ Finset.range N, x (Fin.ofNat N i) := by
  rw [Finset.sum_range_add]
  congr 1
  have h1 : ∑ j : Fin N, x (Fin.ofNat N (a + j.val)) =
      ∑ i ∈ Finset.range N, x (Fin.ofNat N (a + i)) := by
    simpa using (Fin.sum_univ_eq_sum_range (fun i => x (Fin.ofNat N (a + i))) N)
  rw [← h1]
  have h2 : ∀ j : Fin N, x (Fin.ofNat N (a + j.val)) = x (Fin.ofNat N a + j) := by
    intro j
    congr 1
    ext
    simp [Fin.val_add, Nat.add_mod]
  simp_rw [h2]
  have h3 : ∑ j : Fin N, x (Fin.ofNat N a + j) = ∑ j : Fin N, x j := by
    exact Equiv.sum_comp (Equiv.addLeft (Fin.ofNat N a)) x
  rw [h3]
  have h4 : ∑ j : Fin N, x j = ∑ j : Fin N, x (Fin.ofNat N j.val) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ext
    simp
  rw [h4]
  simpa using (Fin.sum_univ_eq_sum_range (fun i => x (Fin.ofNat N i)) N)

private lemma sum_range_fin_add_mul_N {N : ℕ} [NeZero N] {α : Type*} [AddCommMonoid α]
    (x : Fin N → α) (a q : ℕ) :
    ∑ i ∈ Finset.range (a + q * N), x (Fin.ofNat N i) =
      ∑ i ∈ Finset.range a, x (Fin.ofNat N i) + q • ∑ i ∈ Finset.range N, x (Fin.ofNat N i) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.succ_mul, ← add_assoc, sum_range_fin_add_N, ih, succ_nsmul, add_assoc]

private lemma sum_Iic_eq_sum_range_fin {N : ℕ} [NeZero N] {α : Type*} [AddCommMonoid α]
    (x : Fin N → α) (n : Fin N) :
    ∑ k ∈ Finset.Iic n, x k = ∑ i ∈ Finset.range (n.val + 1), x (Fin.ofNat N i) := by
  symm
  refine Finset.sum_bij (fun i hi => (⟨i, ?_⟩ : Fin N)) ?_ ?_ ?_ ?_
  · have hi' : i < n.val + 1 := Finset.mem_range.1 hi
    omega
  · intro i hi
    rw [Finset.mem_Iic, Fin.le_def]
    exact Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  · intro i₁ hi₁ i₂ hi₂ h
    exact congrArg Fin.val h
  · intro k hk
    refine ⟨k.val, Finset.mem_range.2 ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Fin.le_def.1 (Finset.mem_Iic.1 hk))
    · ext
      simp
  · intro i hi
    have hiN : i < N := by
      have := Finset.mem_range.1 hi
      have := n.is_lt
      omega
    congr 1
    ext
    simp [Nat.mod_eq_of_lt hiN]

private lemma iSup_range_average_fin_eq {N : ℕ} [NeZero N] (x : Fin N → ℝ≥0∞) :
    (⨆ n : ℕ, (((n : ℕ) : ℝ≥0∞) + 1)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), x (Fin.ofNat N k)) =
    (⨆ n : Fin N, (((n : ℕ) : ℝ≥0∞) + 1)⁻¹ *
      ∑ k ∈ Finset.Iic n, x k) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  set C := ⨆ n : Fin (M + 1), (((n : ℕ) : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.Iic n, x k with hC
  have hIic : Finset.Iic (Fin.last M : Fin (M + 1)) = Finset.univ := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def, Fin.val_last]
    omega
  have hlast : ∑ k ∈ Finset.range (M + 1), x (Fin.ofNat (M + 1) k) = ∑ k : Fin (M + 1), x k := by
    have h := (sum_Iic_eq_sum_range_fin x (Fin.last M)).symm
    rw [Fin.val_last] at h
    rw [h, hIic]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    set r := n + 1 with hr
    have hcast_r : ((n : ℕ) : ℝ≥0∞) + 1 = (r : ℝ≥0∞) := by
      rw [hr, Nat.cast_add, Nat.cast_one]
    rw [hcast_r]
    obtain ⟨q, m, hrq, hmN⟩ : ∃ q m : ℕ, r = q * (M + 1) + m ∧ m < M + 1 := by
      refine ⟨r / (M + 1), r % (M + 1), ?_, Nat.mod_lt r (Nat.succ_pos M)⟩
      rw [mul_comm]
      exact (Nat.div_add_mod r (M + 1)).symm
    have hpos : 0 < M + 1 := Nat.succ_pos M
    have hS : ∑ k ∈ Finset.range r, x (Fin.ofNat (M + 1) k) =
        ∑ k ∈ Finset.range m, x (Fin.ofNat (M + 1) k) + q • ∑ k ∈ Finset.range (M + 1), x (Fin.ofNat (M + 1) k) := by
      rw [hrq, add_comm (q * (M + 1)) m]
      exact sum_range_fin_add_mul_N x m q
    have hSN_le : (∑ k ∈ Finset.range (M + 1), x (Fin.ofNat (M + 1) k)) ≤ ((M + 1 : ℕ) : ℝ≥0∞) * C := by
      have h := le_iSup (fun n : Fin (M + 1) => (((n : ℕ) : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.Iic n, x k) (Fin.last M)
      have hsum : ∑ k ∈ Finset.Iic (Fin.last M : Fin (M + 1)), x k =
          ∑ k ∈ Finset.range (M + 1), x (Fin.ofNat (M + 1) k) := by
        have hh := (sum_Iic_eq_sum_range_fin x (Fin.last M)).symm
        rw [Fin.val_last] at hh
        exact hh.symm
      have hcast : ((Fin.last M : ℕ) : ℝ≥0∞) + 1 = ((M + 1 : ℕ) : ℝ≥0∞) := by
        rw [Fin.val_last]
        push_cast
        rfl
      rw [hsum, hcast] at h
      calc (∑ k ∈ Finset.range (M + 1), x (Fin.ofNat (M + 1) k))
          = ((M + 1 : ℕ) : ℝ≥0∞) * ((((M + 1 : ℕ) : ℝ≥0∞))⁻¹ * ∑ k ∈ Finset.range (M + 1), x (Fin.ofNat (M + 1) k)) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hpos.ne') (ENNReal.natCast_ne_top (M + 1)), one_mul]
        _ ≤ ((M + 1 : ℕ) : ℝ≥0∞) * C := by exact mul_le_mul_right h ((M + 1 : ℕ) : ℝ≥0∞)
    have hm_le : ∑ k ∈ Finset.range m, x (Fin.ofNat (M + 1) k) ≤ (m : ℝ≥0∞) * C := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · simp [hm0]
      · obtain ⟨mFin, hval⟩ : ∃ mFin : Fin (M + 1), (mFin : ℕ) + 1 = m := by
          refine ⟨⟨m - 1, by omega⟩, ?_⟩
          simp
          omega
        have h := le_iSup (fun n : Fin (M + 1) => (((n : ℕ) : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.Iic n, x k) mFin
        have hsum : ∑ k ∈ Finset.Iic mFin, x k = ∑ k ∈ Finset.range m, x (Fin.ofNat (M + 1) k) := by
          rw [sum_Iic_eq_sum_range_fin, hval]
        have hcast : ((mFin : ℕ) : ℝ≥0∞) + 1 = (m : ℝ≥0∞) := by
          exact_mod_cast hval
        rw [hsum, hcast] at h
        calc ∑ k ∈ Finset.range m, x (Fin.ofNat (M + 1) k)
            = (m : ℝ≥0∞) * ((m : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range m, x (Fin.ofNat (M + 1) k)) := by
                rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hmpos.ne') (ENNReal.natCast_ne_top m), one_mul]
          _ ≤ (m : ℝ≥0∞) * C := by exact mul_le_mul_right h (m : ℝ≥0∞)
    calc (r : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range r, x (Fin.ofNat (M + 1) k)
        = (r : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range m, x (Fin.ofNat (M + 1) k) + (q : ℝ≥0∞) * ∑ k ∈ Finset.range (M + 1), x (Fin.ofNat (M + 1) k)) := by
            rw [hS, nsmul_eq_mul]
      _ ≤ (r : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) * C + (q : ℝ≥0∞) * (((M + 1 : ℕ) : ℝ≥0∞) * C)) := by
            refine mul_le_mul_right ?_ _
            exact add_le_add hm_le (mul_le_mul_right hSN_le (q : ℝ≥0∞))
      _ = (r : ℝ≥0∞)⁻¹ * ((r : ℝ≥0∞) * C) := by
            congr 1
            have hrc : (r : ℝ≥0∞) = (m : ℝ≥0∞) + (q : ℝ≥0∞) * ((M + 1 : ℕ) : ℝ≥0∞) := by
              rw [hrq]; push_cast; ring
            rw [hrc]
            ring
      _ = C := by
            have hr0 : (r : ℝ≥0∞) ≠ 0 := by
              rw [hr]; simp
            have hrtop : (r : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top r
            rw [← mul_assoc, ENNReal.inv_mul_cancel hr0 hrtop, one_mul]
  · refine iSup_le fun n => ?_
    have hle : (((n : ℕ) : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.Iic n, x k =
        (((n : ℕ) : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.range ((n : ℕ) + 1), x (Fin.ofNat (M + 1) k) := by
      rw [sum_Iic_eq_sum_range_fin]
    rw [hle]
    exact le_iSup (fun k : ℕ => (((k : ℕ) : ℝ≥0∞) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1), x (Fin.ofNat (M + 1) i)) (n : ℕ)

private lemma measurable_jointInvariants_of_forall_shiftPath_eq {N : ℕ} [NeZero N] {S : Type*} [MeasurableSpace S]
    {E : Type*} [MeasurableSpace E] {g : (Fin N → S) → E}
    (hg : Measurable g) (hinv : ∀ j : Fin N, g ∘ shiftPath (S := S) j = g) :
    Measurable[MeasurableSpace.jointInvariants (fun j : Fin N ↦ shiftPath (S := S) j)] g := by
  intro A hA
  rw [measurableSet_jointInvariants_iff]
  refine ⟨hg hA, fun j ↦ ?_⟩
  change (g ∘ shiftPath (S := S) j) ⁻¹' A = g ⁻¹' A
  rw [hinv j]

private lemma measurable_sum_inv_card_mul_sum_comap {N : ℕ} [NeZero N] {Ω : Type u} {m : MeasurableSpace Ω}
    {S : Type*} [MeasurableSpace S] {ξ : Fin N → Ω → S} (hξ : ∀ k, Measurable (ξ k))
    {f : S → ℝ≥0} (hf : Measurable f) :
    Measurable[(finShiftInvariants N S).comap fun ω k ↦ ξ k ω]
      (fun ω => (N : ℝ≥0∞)⁻¹ * ∑ k, (f (ξ k ω) : ℝ≥0∞)) := by
  let path : Ω → Fin N → S := fun ω k => ξ k ω
  have hpath : Measurable path := measurable_pi_iff.2 hξ
  let g : (Fin N → S) → ℝ≥0∞ := fun x => (N : ℝ≥0∞)⁻¹ * ∑ k, (f (x k) : ℝ≥0∞)
  have hg : Measurable g :=
    measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun k _ => (hf.comp (measurable_pi_apply k)).coe_nnreal_ennreal)
  have hginv : ∀ j : Fin N, g ∘ shiftPath (S := S) j = g := by
    intro j
    funext x
    simp only [Function.comp_def, g, shiftPath]
    congr 1
    exact Equiv.sum_comp (Equiv.addRight j) (fun k => (f (x k) : ℝ≥0∞))
  have hgmeas : Measurable[finShiftInvariants N S] g :=
    measurable_jointInvariants_of_forall_shiftPath_eq hg hginv
  have hfun : (fun ω => (N : ℝ≥0∞)⁻¹ * ∑ k, (f (ξ k ω) : ℝ≥0∞)) = g ∘ path := rfl
  rw [hfun]
  exact Measurable.comp hgmeas (comap_measurable (m := finShiftInvariants N S) path)

/-- Step for [kallenberg2021], Corollary 25.28: for a stationary sequence `ξ` indexed by `Fin N` and
a measurable map `f : S → ℝ≥0`, the conditional expectation of `f (ξ 0)` given the invariant σ-field
`𝓘_ξ` is almost surely the average `N⁻¹ ∑ k, f (ξ k)`. -/
theorem condLExp_comp_eq_sum_inv_card_mul_sum {N : ℕ} [NeZero N] {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S] {ξ : Fin N → Ω → S} (hξ : ∀ k, Measurable (ξ k))
    (hst : IsStationaryProcess ξ P) {f : S → ℝ≥0} (hf : Measurable f) :
    P⁻[fun ω ↦ (f (ξ 0 ω) : ℝ≥0∞) |
        (MeasurableSpace.jointInvariants fun j : Fin N ↦ shiftPath (S := S) j).comap fun ω k ↦ ξ k ω] =ᵐ[P]
      fun ω ↦ (N : ℝ≥0∞)⁻¹ * ∑ k, (f (ξ k ω) : ℝ≥0∞) := by
  classical
  let path : Ω → Fin N → S := fun ω k => ξ k ω
  have hpath : Measurable path := measurable_pi_iff.2 hξ
  let g : (Fin N → S) → ℝ≥0∞ := fun x => (N : ℝ≥0∞)⁻¹ * ∑ k, (f (x k) : ℝ≥0∞)
  have hg : Measurable g :=
    measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun k _ => (hf.comp (measurable_pi_apply k)).coe_nnreal_ennreal)
  let Y : Ω → ℝ≥0∞ := fun ω => (N : ℝ≥0∞)⁻¹ * ∑ k, (f (ξ k ω) : ℝ≥0∞)
  have hY : Measurable[(finShiftInvariants N S).comap path] Y :=
    measurable_sum_inv_card_mul_sum_comap (ξ := ξ) hξ hf
  have h𝓖 : (finShiftInvariants N S).comap path ≤ m := by
    rintro _ ⟨J, hJ, rfl⟩
    exact hpath hJ.1
  have hT : MeasurePreserving (shiftPath (1 : Fin N) : (Fin N → S) → Fin N → S)
      (P.map path) (P.map path) := by
    rw [measurePreserving_map_iff_identDistrib hpath.aemeasurable (measurable_shiftPath (S := S) 1)]
    simpa [Function.comp_def, path] using hst 1
  have hTj : ∀ j : Fin N, MeasurePreserving (shiftPath (S := S) j) (P.map path) (P.map path) := by
    intro j
    have h := shiftPath_one_iterate_fin (N := N) (S := S) (j : ℕ)
    rw [fin_ofNat_val j] at h
    rw [← h]
    exact hT.iterate (j : ℕ)
  refine (ae_eq_condLExp h𝓖 P _ hY fun A hA => ?_).symm
  obtain ⟨I, hI, rfl⟩ := hA
  have hIm : MeasurableSet I := hI.1
  have hIinv : ∀ j : Fin N, shiftPath (S := S) j ⁻¹' I = I := by
    intro j
    exact (measurableSet_jointInvariants_iff.1 hI).2 j
  let f₀ : (Fin N → S) → ℝ≥0∞ := fun x => (f (x 0) : ℝ≥0∞)
  have hf₀ : Measurable f₀ := (hf.comp (measurable_pi_apply 0)).coe_nnreal_ennreal
  have hL : ∫⁻ ω in path ⁻¹' I, Y ω ∂P = ∫⁻ x in I, g x ∂(P.map path) := by
    have hYeq : Y = g ∘ path := rfl
    rw [hYeq]
    exact (setLIntegral_map hIm hg hpath).symm
  have hR : ∫⁻ ω in path ⁻¹' I, (fun ω => (f (ξ 0 ω) : ℝ≥0∞)) ω ∂P =
      ∫⁻ x in I, f₀ x ∂(P.map path) := by
    have hfeq : (fun ω => (f (ξ 0 ω) : ℝ≥0∞)) = f₀ ∘ path := rfl
    rw [hfeq]
    exact (setLIntegral_map hIm hf₀ hpath).symm
  rw [hL, hR]
  let μ : Measure (Fin N → S) := P.map path
  let fk : Fin N → (Fin N → S) → ℝ≥0∞ := fun k x => (f (x k) : ℝ≥0∞)
  have hfk : ∀ k, Measurable (fk k) := fun k => (hf.comp (measurable_pi_apply k)).coe_nnreal_ennreal
  have hsum_meas : Measurable fun x => ∑ k, fk k x := Finset.measurable_fun_sum Finset.univ fun k _ => hfk k
  have hg_eq : g = fun x => (N : ℝ≥0∞)⁻¹ * ∑ k, fk k x := rfl
  have hInt_g : ∫⁻ x in I, g x ∂μ = (N : ℝ≥0∞)⁻¹ * ∫⁻ x in I, (∑ k, fk k x) ∂μ := by
    rw [hg_eq]
    exact lintegral_const_mul _ hsum_meas
  have hInt_sum : ∫⁻ x in I, (∑ k, fk k x) ∂μ = ∑ k, ∫⁻ x in I, fk k x ∂μ := by
    exact lintegral_finsetSum Finset.univ (fun k _ => hfk k)
  have hfk_eq : ∀ k : Fin N, ∫⁻ x in I, fk k x ∂μ = ∫⁻ x in I, f₀ x ∂μ := by
    intro k
    have hshift := hTj (-k)
    have hIneg : shiftPath (S := S) (-k) ⁻¹' I = I := hIinv (-k)
    have hmap := setLIntegral_map (μ := μ) (f := fk k) (g := shiftPath (S := S) (-k)) hIm (hfk k) (measurable_shiftPath (S := S) (-k))
    rw [hshift.map_eq] at hmap
    rw [hmap, hIneg]
    refine setLIntegral_congr_fun hIm fun x _ => ?_
    simp only [fk, f₀, shiftPath]
    rw [add_neg_cancel]
  rw [hInt_g, hInt_sum]
  simp_rw [hfk_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne N)) (ENNReal.natCast_ne_top N), one_mul]

private lemma exists_range_le_sum_iff_exists_fin {N : ℕ} [NeZero N] (x : Fin N → ℕ) :
    (∃ n : ℕ, n + 1 ≤ ∑ k ∈ Finset.range (n + 1), x (Fin.ofNat N k)) ↔
      ∃ n : Fin N, (n : ℕ) + 1 ≤ ∑ k ∈ Finset.Iic n, x k := by
  constructor
  · rintro ⟨n, hn⟩
    set r := n + 1 with hr
    have hpos : 0 < N := NeZero.pos N
    obtain ⟨q, m, hrq, hmN⟩ : ∃ q m : ℕ, r = q * N + m ∧ m < N := by
      refine ⟨r / N, r % N, ?_, Nat.mod_lt r hpos⟩
      rw [mul_comm]
      exact (Nat.div_add_mod r N).symm
    have hPr : ∑ k ∈ Finset.range r, x (Fin.ofNat N k) =
        ∑ k ∈ Finset.range m, x (Fin.ofNat N k) + q * ∑ k ∈ Finset.range N, x (Fin.ofNat N k) := by
      have h := sum_range_fin_add_mul_N x m q
      rw [Nat.nsmul_eq_mul] at h
      rw [hrq, add_comm (q * N) m]
      exact h
    by_cases hbig : N ≤ ∑ k ∈ Finset.range N, x (Fin.ofNat N k)
    · let last : Fin N := ⟨N - 1, by omega⟩
      refine ⟨last, ?_⟩
      have hval : (last : ℕ) + 1 = N := by simp [last]; omega
      have hsum : ∑ k ∈ Finset.Iic last, x k = ∑ k ∈ Finset.range N, x (Fin.ofNat N k) := by
        rw [sum_Iic_eq_sum_range_fin, hval]
      rw [hval, hsum]
      exact hbig
    · have hsmall : ∑ k ∈ Finset.range N, x (Fin.ofNat N k) < N := Nat.lt_of_not_ge hbig
      have hineq : q * N + m ≤ ∑ k ∈ Finset.range m, x (Fin.ofNat N k) + q * ∑ k ∈ Finset.range N, x (Fin.ofNat N k) := by
        rw [← hPr, ← hrq]
        simpa [hr] using hn
      set PN := ∑ k ∈ Finset.range N, x (Fin.ofNat N k)
      set Pm := ∑ k ∈ Finset.range m, x (Fin.ofNat N k)
      have hsub : q * (N - PN) + m ≤ Pm := by
        have hmul : q * N = q * (N - PN) + q * PN := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hsmall)]
        omega
      have hm_ne_zero : m ≠ 0 := by
        intro hm0
        have hNsub : 0 < N - PN := Nat.sub_pos_of_lt hsmall
        have h0 : Pm = 0 := by simp [Pm, hm0]
        have hq0 : q = 0 := by
          by_contra hq
          have hqpos : 0 < q := Nat.pos_of_ne_zero hq
          have : q * (N - PN) = 0 := by omega
          exact Nat.mul_ne_zero (Nat.ne_of_gt hqpos) (Nat.ne_of_gt hNsub) this
        rw [hm0, hq0] at hrq
        omega
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm_ne_zero
      have hm_le : m ≤ Pm := by omega
      let mFin : Fin N := ⟨m - 1, by omega⟩
      refine ⟨mFin, ?_⟩
      have hval : (mFin : ℕ) + 1 = m := by simp [mFin]; omega
      have hsum : ∑ k ∈ Finset.Iic mFin, x k = ∑ k ∈ Finset.range m, x (Fin.ofNat N k) := by
        rw [sum_Iic_eq_sum_range_fin, hval]
      rw [hval, hsum]
      exact hm_le
  · rintro ⟨n, hn⟩
    refine ⟨n.val, ?_⟩
    rw [← sum_Iic_eq_sum_range_fin x n]
    exact hn

section Ballot

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma exists_extension_uniform_mul_iSup_average_le_of_fin_zero
    {ξ : Fin 0 → Ω → ℝ≥0} (hξ : ∀ k, Measurable (ξ k)) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable σ ∧ HasLaw σ volume P' ∧
        Indep (MeasurableSpace.comap σ inferInstance)
          ((MeasurableSpace.jointInvariants fun j : Fin 0 ↦ shiftPath (S := ℝ≥0) j).comap fun ω k ↦ ξ k (π ω)) P' ∧
        ∀ᵐ ω ∂P', ENNReal.ofReal (σ ω) * ⨆ n : Fin 0, (((n : ℕ) : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.Iic n, (ξ k (π ω) : ℝ≥0∞) ≤
          (((0 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k, (ξ k (π ω) : ℝ≥0∞)) := by
  classical
  let path : Ω → Fin 0 → ℝ≥0 := fun ω k => ξ k ω
  have hpath : Measurable path := measurable_pi_iff.2 hξ
  have h𝓖 : (finShiftInvariants 0 ℝ≥0).comap path ≤ m := by
    rintro _ ⟨J, hJ, rfl⟩
    exact hpath hJ.1
  have hY : Measurable[(finShiftInvariants 0 ℝ≥0).comap path] (fun _ : Ω => (0 : ℝ≥0∞)) := measurable_const
  have hM : Measurable[m] (fun _ : Ω => (0 : ℝ≥0∞)) := measurable_const
  have htail : ∀ A, MeasurableSet[(finShiftInvariants 0 ℝ≥0).comap path] A → ∀ r : ℝ≥0, 0 < r →
      r * P (A ∩ {ω | (r : ℝ≥0∞) < (0 : ℝ≥0∞)}) ≤ ∫⁻ ω in A, (0 : ℝ≥0∞) ∂P := by
    intro A hA r hr
    simp
  obtain ⟨Ω', m', P', π, σ, hP', hπ, hsurj, hσ, hlaw, hind, hmul⟩ :=
    exists_extension_uniform_mul_le_of_tail_le h𝓖 hY hM htail
  refine ⟨Ω', m', P', π, σ, hP', hπ, hsurj, hσ, hlaw, ?_, ?_⟩
  · rw [MeasurableSpace.comap_comp] at hind
    exact hind
  · filter_upwards [hmul] with ω hω
    have hsup : (⨆ n : Fin 0, (((n : ℕ) : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.Iic n, (ξ k (π ω) : ℝ≥0∞)) = 0 := by
      simp
    have hsum : (∑ k : Fin 0, (ξ k (π ω) : ℝ≥0∞)) = 0 := by simp
    rw [hsup, hsum]
    simp

private lemma exists_extension_uniform_mul_iSup_average_le_of_fin_pos {M : ℕ} {ξ : Fin (M + 1) → Ω → ℝ≥0}
    (hξ : ∀ k, Measurable (ξ k)) (hst : IsStationaryProcess ξ P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable σ ∧ HasLaw σ volume P' ∧
        Indep (MeasurableSpace.comap σ inferInstance)
          ((MeasurableSpace.jointInvariants fun j : Fin (M + 1) ↦ shiftPath (S := ℝ≥0) j).comap fun ω k ↦ ξ k (π ω)) P' ∧
        ∀ᵐ ω ∂P', ENNReal.ofReal (σ ω) *
            ⨆ n : Fin (M + 1), (((n : ℕ) : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.Iic n, (ξ k (π ω) : ℝ≥0∞) ≤
          ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k, (ξ k (π ω) : ℝ≥0∞) := by
  classical
  let N := M + 1
  let S := Fin N → ℝ≥0
  let path : Ω → S := fun ω k => ξ k ω
  have hpath : Measurable path := measurable_pi_iff.2 hξ
  let T : S → S := shiftPath (1 : Fin N)
  have hT : MeasurePreserving T (P.map path) (P.map path) := by
    rw [measurePreserving_map_iff_identDistrib hpath.aemeasurable (measurable_shiftPath (S := ℝ≥0) 1)]
    simpa [Function.comp_def, path, T] using hst 1
  let f : S → ℝ≥0 := fun x => x 0
  have hf : Measurable f := measurable_pi_apply 0
  let Y : Ω → ℝ≥0∞ := fun ω => (N : ℝ≥0∞)⁻¹ * ∑ k, (ξ k ω : ℝ≥0∞)
  have hY : Measurable[(finShiftInvariants N ℝ≥0).comap path] Y :=
    measurable_sum_inv_card_mul_sum_comap (ξ := ξ) hξ (f := fun x : ℝ≥0 => x) measurable_id
  have h𝓖 : (finShiftInvariants N ℝ≥0).comap path ≤ m := by
    rintro _ ⟨J, hJ, rfl⟩
    exact hpath hJ.1
  let Mfun : Ω → ℝ≥0∞ := fun ω =>
    ⨆ n : Fin N, (((n : ℕ) : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.Iic n, (ξ k ω : ℝ≥0∞)
  have hM : Measurable[m] Mfun := by
    refine Measurable.iSup fun n => ?_
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun k _ => (hξ k).coe_nnreal_ennreal)
  have hcond : P⁻[fun ω => (ξ 0 ω : ℝ≥0∞) | (finShiftInvariants N ℝ≥0).comap path] =ᵐ[P] Y := by
    simpa [Y, N, path] using
      condLExp_comp_eq_sum_inv_card_mul_sum (N := N) (P := P) (ξ := ξ) hξ hst (f := fun x : ℝ≥0 => x) measurable_id
  have htail : ∀ A, MeasurableSet[(finShiftInvariants N ℝ≥0).comap path] A → ∀ r : ℝ≥0, 0 < r →
      r * P (A ∩ {ω | (r : ℝ≥0∞) < Mfun ω}) ≤ ∫⁻ ω in A, Y ω ∂P := by
    intro A hA r hr
    obtain ⟨J, hJ, rfl⟩ := hA
    have hJ' : MeasurableSet[MeasurableSpace.invariants T] J := by
      rw [invariants_shiftPath_one_eq_jointInvariants]
      exact hJ
    have h := mul_measure_inter_iSup_average_gt_le hpath hT hf hJ' r
    have hsup : ∀ ω, (⨆ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ *
        ∑ k ∈ Finset.range (n + 1), (f (T^[k] (path ω)) : ℝ≥0∞)) = Mfun ω := by
      intro ω
      have hterm : ∀ k : ℕ, (f (T^[k] (path ω)) : ℝ≥0∞) = (ξ (Fin.ofNat N k) ω : ℝ≥0∞) := by
        intro k
        rw [show f (T^[k] (path ω)) = path ω (Fin.ofNat N k) from
          eval_zero_shiftPath_iterate_fin (N := N) (S := ℝ≥0) k (path ω)]
      simp_rw [hterm]
      exact iSup_range_average_fin_eq (fun k : Fin N => (ξ k ω : ℝ≥0∞))
    simp_rw [hsup] at h
    have hAmeas : MeasurableSet (path ⁻¹' J) := hpath hJ.1
    have hAcomap : MeasurableSet[(finShiftInvariants N ℝ≥0).comap path] (path ⁻¹' J) :=
      (comap_measurable (m := finShiftInvariants N ℝ≥0) path) hJ
    have hR : ∫⁻ ω in path ⁻¹' J, (f (path ω) : ℝ≥0∞) ∂P =
        ∫⁻ ω in path ⁻¹' J, Y ω ∂P := by
      have hfpath : (fun ω => (f (path ω) : ℝ≥0∞)) = fun ω => (ξ 0 ω : ℝ≥0∞) := rfl
      rw [hfpath]
      rw [← setLIntegral_condLExp h𝓖 P (fun ω => (ξ 0 ω : ℝ≥0∞)) hAcomap]
      exact setLIntegral_congr_fun_ae hAmeas (hcond.mono fun ω hω _ => hω)
    rw [← hR]
    exact h
  obtain ⟨Ω', m', P', π, σ, hP', hπ, hsurj, hσ, hlaw, hind, hmul⟩ :=
    exists_extension_uniform_mul_le_of_tail_le h𝓖 hY hM htail
  refine ⟨Ω', m', P', π, σ, hP', hπ, hsurj, hσ, hlaw, ?_, ?_⟩
  · rw [MeasurableSpace.comap_comp] at hind
    exact hind
  · filter_upwards [hmul] with ω hω
    exact hω

omit [IsProbabilityMeasure P] in
private lemma condLExp_exists_le_sum_ae_eq_min_one_of_fin_zero {ξ : Fin 0 → Ω → ℕ} :
    P⁻[{ω | ∃ n : Fin 0, (n : ℕ) + 1 ≤ ∑ k ∈ Finset.Iic n, ξ k ω}.indicator 1 |
        (MeasurableSpace.jointInvariants fun j : Fin 0 ↦ shiftPath (S := ℕ) j).comap fun ω k ↦ ξ k ω] =ᵐ[P]
      fun ω ↦ min (((0 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k, (ξ k ω : ℝ≥0∞)) 1 := by
  have h0 : ({ω | ∃ n : Fin 0, (n : ℕ) + 1 ≤ ∑ k ∈ Finset.Iic n, ξ k ω} : Set Ω) = ∅ := by
    ext ω
    simp
  rw [h0]
  have hind0 : (∅ : Set Ω).indicator (1 : Ω → ℝ≥0∞) = (0 : Ω → ℝ≥0∞) := by
    funext ω
    simp
  rw [hind0, condLExp_zero]
  refine Filter.EventuallyEq.of_eq ?_
  funext ω
  simp

private lemma condLExp_exists_le_sum_ae_eq_min_one_of_fin_pos {M : ℕ} {ξ : Fin (M + 1) → Ω → ℕ}
    (hξ : ∀ k, Measurable (ξ k)) (hst : IsStationaryProcess ξ P) :
    P⁻[{ω | ∃ n : Fin (M + 1), (n : ℕ) + 1 ≤ ∑ k ∈ Finset.Iic n, ξ k ω}.indicator 1 |
        (MeasurableSpace.jointInvariants fun j : Fin (M + 1) ↦ shiftPath (S := ℕ) j).comap fun ω k ↦ ξ k ω] =ᵐ[P]
      fun ω ↦ min (((M + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k, (ξ k ω : ℝ≥0∞)) 1 := by
  classical
  let N := M + 1
  let path : Ω → Fin N → ℕ := fun ω k => ξ k ω
  have hpath : Measurable path := measurable_pi_iff.2 hξ
  let T : (Fin N → ℕ) → Fin N → ℕ := shiftPath (1 : Fin N)
  have hT : MeasurePreserving T (P.map path) (P.map path) := by
    rw [measurePreserving_map_iff_identDistrib hpath.aemeasurable (measurable_shiftPath (S := ℕ) 1)]
    simpa [Function.comp_def, path, T] using hst 1
  have hgen := condLExp_exists_le_sum_ae_eq_min_one_of_measurePreserving (P := P) hpath hT
    (f := fun x : Fin N → ℕ => x 0) (measurable_pi_apply 0)
  let W : Set (Fin N → ℕ) := {x | ∃ n : ℕ, n + 1 ≤ ∑ k ∈ Finset.range (n + 1), (fun y : Fin N → ℕ => y 0) (T^[k] x)}
  have hW_eq : W = {x : Fin N → ℕ | ∃ n : ℕ, n + 1 ≤ ∑ k ∈ Finset.range (n + 1), x (Fin.ofNat N k)} := by
    ext x
    simp only [W, Set.mem_ofPred_eq]
    refine exists_congr fun n => ?_
    have hterm : ∀ k : ℕ, (fun y : Fin N → ℕ => y 0) (T^[k] x) = x (Fin.ofNat N k) := by
      intro k
      exact eval_zero_shiftPath_iterate_fin (N := N) (S := ℕ) k x
    simp_rw [hterm]
  have hWpath : path ⁻¹' W = {ω | ∃ n : Fin N, (n : ℕ) + 1 ≤ ∑ k ∈ Finset.Iic n, ξ k ω} := by
    ext ω
    simp only [Set.mem_preimage, hW_eq, Set.mem_ofPred_eq]
    simpa [path] using exists_range_le_sum_iff_exists_fin (N := N) (path ω)
  have hind_eq : (fun ω => W.indicator (1 : (Fin N → ℕ) → ℝ≥0∞) (path ω)) =
      ({ω | ∃ n : Fin N, (n : ℕ) + 1 ≤ ∑ k ∈ Finset.Iic n, ξ k ω}.indicator (1 : Ω → ℝ≥0∞)) := by
    funext ω
    by_cases h : ω ∈ {ω | ∃ n : Fin N, (n : ℕ) + 1 ≤ ∑ k ∈ Finset.Iic n, ξ k ω}
    · have h' : path ω ∈ W := by
        rw [← Set.mem_preimage, hWpath]
        exact h
      rw [Set.indicator_of_mem h' (1 : (Fin N → ℕ) → ℝ≥0∞),
        Set.indicator_of_mem h (1 : Ω → ℝ≥0∞)]
      rfl
    · have h' : path ω ∉ W := by
        rw [← Set.mem_preimage, hWpath]
        exact h
      rw [Set.indicator_of_notMem h' (1 : (Fin N → ℕ) → ℝ≥0∞),
        Set.indicator_of_notMem h (1 : Ω → ℝ≥0∞)]
  have hσ : (MeasurableSpace.invariants T).comap path = (finShiftInvariants N ℕ).comap path := by
    rw [invariants_shiftPath_one_eq_jointInvariants]
  have hcond : P⁻[fun ω => (ξ 0 ω : ℝ≥0∞) | (finShiftInvariants N ℕ).comap path] =ᵐ[P]
      fun ω => (N : ℝ≥0∞)⁻¹ * ∑ k, (ξ k ω : ℝ≥0∞) := by
    have h := condLExp_comp_eq_sum_inv_card_mul_sum (N := N) (P := P) (ξ := ξ) hξ hst
      (f := fun k : ℕ => (k : ℝ≥0)) (by fun_prop)
    simpa [N, path, ENNReal.coe_natCast] using h
  rw [hσ] at hgen
  have hL : P⁻[fun ω => W.indicator (1 : (Fin N → ℕ) → ℝ≥0∞) (path ω) | (finShiftInvariants N ℕ).comap path] =
      P⁻[{ω | ∃ n : Fin N, (n : ℕ) + 1 ≤ ∑ k ∈ Finset.Iic n, ξ k ω}.indicator 1 |
        (finShiftInvariants N ℕ).comap path] := by
    rw [hind_eq]
  rw [hL] at hgen
  have hcond' : P⁻[fun ω => (path ω 0 : ℝ≥0∞) | (finShiftInvariants N ℕ).comap path] =ᵐ[P]
      fun ω => (N : ℝ≥0∞)⁻¹ * ∑ k, (ξ k ω : ℝ≥0∞) := by
    simpa [path] using hcond
  have hmin : (fun ω => min (P⁻[fun ω => (path ω 0 : ℝ≥0∞) | (finShiftInvariants N ℕ).comap path] ω) 1) =ᵐ[P]
      fun ω => min ((N : ℝ≥0∞)⁻¹ * ∑ k, (ξ k ω : ℝ≥0∞)) 1 :=
    hcond'.mono fun ω hω => congrArg (fun x => min x 1) hω
  exact hgen.trans hmin

/-- [kallenberg2021], Corollary 25.28 (i), for finite cyclic sequences: on an extension of the
probability space there is a uniform variable `σ`, independent of `𝓘_ξ`, with
`σ sup_{0 < n ≤ N} S_n / n ≤ ξ̄` almost surely. -/
theorem exists_extension_uniform_mul_iSup_average_le_of_fin {N : ℕ} {ξ : Fin N → Ω → ℝ≥0}
    (hξ : ∀ k, Measurable (ξ k)) (hst : IsStationaryProcess ξ P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable σ ∧ HasLaw σ volume P' ∧
        Indep (MeasurableSpace.comap σ inferInstance)
          ((MeasurableSpace.jointInvariants fun j : Fin N ↦ shiftPath (S := ℝ≥0) j).comap fun ω k ↦ ξ k (π ω)) P' ∧
        ∀ᵐ ω ∂P', ENNReal.ofReal (σ ω) * ⨆ n : Fin N, (((n : ℕ) : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.Iic n, (ξ k (π ω) : ℝ≥0∞) ≤
          (N : ℝ≥0∞)⁻¹ * ∑ k, (ξ k (π ω) : ℝ≥0∞) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact exists_extension_uniform_mul_iSup_average_le_of_fin_zero (P := P) (ξ := ξ) hξ
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hNpos)
    exact exists_extension_uniform_mul_iSup_average_le_of_fin_pos (P := P) (ξ := ξ) hξ hst

/-- [kallenberg2021], Corollary 25.28 (ii), for finite cyclic sequences:
`P(max_{0 < n ≤ N} (S_n - n) ≥ 0 | 𝓘_ξ) = ξ̄ ∧ 1` almost surely. -/
theorem condLExp_exists_le_sum_ae_eq_min_one_of_fin {N : ℕ} {ξ : Fin N → Ω → ℕ} (hξ : ∀ k, Measurable (ξ k))
    (hst : IsStationaryProcess ξ P) :
    P⁻[{ω | ∃ n : Fin N, (n : ℕ) + 1 ≤ ∑ k ∈ Finset.Iic n, ξ k ω}.indicator 1 |
        (MeasurableSpace.jointInvariants fun j : Fin N ↦ shiftPath (S := ℕ) j).comap fun ω k ↦ ξ k ω] =ᵐ[P]
      fun ω ↦ min ((N : ℝ≥0∞)⁻¹ * ∑ k, (ξ k ω : ℝ≥0∞)) 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact condLExp_exists_le_sum_ae_eq_min_one_of_fin_zero (P := P) (ξ := ξ)
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hNpos)
    exact condLExp_exists_le_sum_ae_eq_min_one_of_fin_pos (P := P) (ξ := ξ) hξ hst

end Ballot

end Kallenberg.Internal.ErgodicTheory
