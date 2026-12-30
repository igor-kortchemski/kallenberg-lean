/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.DefinitionsFactorialMeasure
import Kallenberg.Internal.MeasuresAndKernels.PointEnumerations
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Auxiliary results: Deletion of points and the lower integral

Lemmas for the proofs of the statements of `Kallenberg.Measure.FactorialMeasures`. -/

@[expose] public section

open MeasureTheory ENNReal
open scoped ENNReal
open Classical

namespace Kallenberg.Internal.MeasuresAndKernels
variable {S : Type*} [MeasurableSpace S]

private lemma sum_of_single_index {α ι : Type*} [MeasurableSpace α] (f : ι → Measure α)
    (x0 : ι) (h : ∀ x, x = x0) :
    Measure.sum f = f x0 := by
  ext A hA
  rw [Measure.sum_apply _ hA]
  exact tsum_eq_single x0 (fun b hb => (hb (h b)).elim)

private lemma factorialMeasure_zero_of_sum {ι : Type*} [Countable ι] (σ : ι → S) :
    (Measure.sum fun i ↦ Measure.dirac (σ i)).factorialMeasure 0 =
      Measure.dirac (Fin.elim0 : Fin 0 → S) := by
  rw [factorialMeasure_sum_dirac, Measure.factorialOfAtoms]
  let x0 : {x : Fin 0 → ι // Function.Injective x} := ⟨Fin.elim0, fun a => a.elim0⟩
  have hsingle : ∀ x : {x : Fin 0 → ι // Function.Injective x}, x = x0 :=
    fun x => Subtype.ext (Subsingleton.elim _ _)
  rw [sum_of_single_index (fun x : {x : Fin 0 → ι // Function.Injective x} =>
    Measure.dirac (fun a => σ (x.1 a))) x0 hsingle]
  congr 1
  funext a
  exact a.elim0

private lemma factorialMeasure_one_of_sum {ι : Type*} [Countable ι] (σ : ι → S) :
    (Measure.sum fun i ↦ Measure.dirac (σ i)).factorialMeasure 1 =
      (Measure.sum fun i ↦ Measure.dirac (σ i)).map (fun s (_ : Fin 1) => s) := by
  classical
  rw [factorialMeasure_sum_dirac, Measure.factorialOfAtoms]
  let e : {x : Fin 1 → ι // Function.Injective x} ≃ ι :=
    { toFun := fun x => x.1 0
      invFun := fun i => ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext a
        fin_cases a
        rfl
      right_inv := fun i => rfl }
  have hmap : (Measure.sum fun i ↦ Measure.dirac (σ i)).map (fun s (_ : Fin 1) => s) =
      Measure.sum fun i : ι ↦ Measure.dirac (fun _ : Fin 1 => σ i) := by
    have hmeas : Measurable (fun s : S => fun _ : Fin 1 => s) := by
      rw [measurable_pi_iff]
      intro a
      exact measurable_id
    rw [Measure.map_sum hmeas.aemeasurable]
    exact congrArg Measure.sum (funext fun i => Measure.map_dirac' hmeas (σ i))
  rw [hmap]
  rw [← Measure.sum_comp_equiv e (fun i : ι => Measure.dirac (fun _ : Fin 1 => σ i))]
  exact congrArg Measure.sum (funext fun x => by
    congr 1
    funext a
    fin_cases a
    rfl)

private lemma lintegral_dirac_le {α : Type*} [MeasurableSpace α] (a : α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂Measure.dirac a ≤ f a := by
  rw [← iSup_lintegral_measurable_le_eq_lintegral (μ := Measure.dirac a) f]
  refine iSup_le fun g => iSup_le fun hg => iSup_le fun hle => ?_
  rw [lintegral_dirac' a hg]
  exact hle a

private lemma measurable_append_left {m n : ℕ} (t : Fin n → S) :
    Measurable (fun s : Fin m → S => Fin.append s t) := by
  rw [measurable_pi_iff]
  intro a
  induction a using Fin.addCases with
  | left k =>
    simp only [Fin.append_left]
    exact measurable_pi_apply k
  | right l =>
    simp only [Fin.append_right]
    exact measurable_const

private lemma measurable_append_right {m n : ℕ} (s : Fin m → S) :
    Measurable (fun t : Fin n → S => Fin.append s t) := by
  rw [measurable_pi_iff]
  intro a
  induction a using Fin.addCases with
  | left k =>
    simp only [Fin.append_left]
    exact measurable_const
  | right l =>
    simp only [Fin.append_right]
    exact measurable_pi_apply l

private lemma sub_add_eq_of_restrict_disjoint {α : Type*} [MeasurableSpace α]
    {R U_in U_out : Measure α} [IsFiniteMeasure U_in]
    {B : Set α} (hB : MeasurableSet B) (hR : R.restrict Bᶜ = 0) (hUout : U_out.restrict B = 0) :
    (R + U_in) - (U_in + U_out) = R := by
  apply le_antisymm
  · apply Measure.sub_le_of_le_add
    rw [← add_assoc]
    exact Measure.le_add_right le_rfl
  · rw [Measure.sub_def]
    refine le_sInf fun d hd => ?_
    have hcancel : R ≤ d + U_out := by
      have h' : U_in + R ≤ U_in + (d + U_out) := by
        calc U_in + R = R + U_in := add_comm _ _
          _ ≤ d + (U_in + U_out) := hd
          _ = U_in + (d + U_out) := by abel
      exact Measure.le_of_add_le_add_left h'
    have hR_eq : R = R.restrict B := by
      calc R = R.restrict Bᶜ + R.restrict B := (Measure.restrict_compl_add_restrict hB).symm
        _ = 0 + R.restrict B := by rw [hR]
        _ = R.restrict B := zero_add _
    rw [hR_eq]
    calc R.restrict B ≤ (d + U_out).restrict B := Measure.restrict_mono_measure hcancel B
      _ = d.restrict B + U_out.restrict B := Measure.restrict_add d U_out B
      _ = d.restrict B := by rw [hUout, add_zero]
      _ ≤ d := Measure.restrict_le_self

private lemma isFinitePointMeasure_finsetSum_dirac {ι : Type*} (s : Finset ι) (τ : ι → S) :
    (∑ i ∈ s, Measure.dirac (τ i)).IsFinitePointMeasure := by
  classical
  have h : (∑ i ∈ s, Measure.dirac (τ i)) =
      ∑ i : {i : ι // i ∈ s}, Measure.dirac (τ i.1) :=
    (Finset.sum_coe_sort s (fun i => Measure.dirac (τ i))).symm
  let k := Fintype.card {i : ι // i ∈ s}
  let e : Fin k ≃ {i : ι // i ∈ s} := (Fintype.equivFin _).symm
  refine ⟨k, fun i : Fin k => τ (e i).1, ?_⟩
  rw [h]
  exact (Equiv.sum_comp e (fun i : {i : ι // i ∈ s} => Measure.dirac (τ i.1))).symm

private lemma isFinitePointMeasure_sub_fin_sum_dirac {k m : ℕ} (σ : Fin k → S) (s : Fin m → S) :
    ((Measure.sum fun i : Fin k ↦ Measure.dirac (σ i)) -
      ∑ j : Fin m, Measure.dirac (s j)).IsFinitePointMeasure := by
  classical
  let μ : Measure S := Measure.sum fun i : Fin k ↦ Measure.dirac (σ i)
  let U : Measure S := ∑ j : Fin m, Measure.dirac (s j)
  let C : Finset (Measure S) := Finset.univ.image (fun i : Fin k ↦ Measure.dirac (σ i))
  let Aidx : Measure S → Finset (Fin k) := fun c => Finset.univ.filter (fun i => Measure.dirac (σ i) = c)
  let Bidx : Measure S → Finset (Fin m) := fun c => Finset.univ.filter (fun j => Measure.dirac (s j) = c)
  let r : Measure S → ℕ := fun c => min (Aidx c).card (Bidx c).card
  have hA'_ex : ∀ c : Measure S, ∃ t ⊆ Aidx c, t.card = r c := fun c =>
    Finset.exists_subset_card_eq (min_le_left _ _)
  choose A' hA'_sub hA'_card using hA'_ex
  have hB'_ex : ∀ c : Measure S, ∃ t ⊆ Bidx c, t.card = r c := fun c =>
    Finset.exists_subset_card_eq (min_le_right _ _)
  choose B' hB'_sub hB'_card using hB'_ex
  let Aall : Finset (Fin k) := C.biUnion A'
  let Ball : Finset (Fin m) := C.biUnion B'
  let Arem : Finset (Fin k) := Finset.univ \ Aall
  let Brem : Finset (Fin m) := Finset.univ \ Ball
  let R : Measure S := ∑ i ∈ Arem, Measure.dirac (σ i)
  let D_rem : Measure S := ∑ c ∈ C, ∑ i ∈ A' c, Measure.dirac (σ i)
  let U_in : Measure S := ∑ c ∈ C, ∑ j ∈ B' c, Measure.dirac (s j)
  let U_out : Measure S := ∑ j ∈ Brem, Measure.dirac (s j)
  have hA'_disj : (↑C : Set (Measure S)).PairwiseDisjoint A' := by
    intro c1 hc1 c2 hc2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact hne ((Finset.mem_filter.1 (hA'_sub c1 hi1)).2.symm.trans (Finset.mem_filter.1 (hA'_sub c2 hi2)).2)
  have hB'_disj : (↑C : Set (Measure S)).PairwiseDisjoint B' := by
    intro c1 hc1 c2 hc2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact hne ((Finset.mem_filter.1 (hB'_sub c1 hj1)).2.symm.trans (Finset.mem_filter.1 (hB'_sub c2 hj2)).2)
  have hD_rem_eq : D_rem = ∑ i ∈ Aall, Measure.dirac (σ i) := by
    dsimp [D_rem, Aall]
    exact (Finset.sum_biUnion hA'_disj).symm
  have hU_in_eq : U_in = ∑ j ∈ Ball, Measure.dirac (s j) := by
    dsimp [U_in, Ball]
    exact (Finset.sum_biUnion hB'_disj).symm
  have hD_Uin : D_rem = U_in := by
    refine Finset.sum_congr rfl fun c hc => ?_
    have hleft : ∀ i ∈ A' c, Measure.dirac (σ i) = c := fun i hi =>
      (Finset.mem_filter.1 (hA'_sub c hi)).2
    have hright : ∀ j ∈ B' c, Measure.dirac (s j) = c := fun j hj =>
      (Finset.mem_filter.1 (hB'_sub c hj)).2
    calc ∑ i ∈ A' c, Measure.dirac (σ i)
        = ∑ _i ∈ A' c, c := Finset.sum_congr rfl hleft
      _ = (A' c).card • c := Finset.sum_const c
      _ = (B' c).card • c := by rw [hA'_card c, hB'_card c]
      _ = ∑ _j ∈ B' c, c := (Finset.sum_const c).symm
      _ = ∑ j ∈ B' c, Measure.dirac (s j) := (Finset.sum_congr rfl hright).symm
  have hμ_add : μ = R + D_rem := by
    dsimp [μ, R]
    rw [Measure.sum_fintype]
    rw [hD_rem_eq]
    exact (Finset.sum_sdiff (Finset.subset_univ Aall)).symm
  have hU_add : U = U_out + U_in := by
    dsimp [U, U_out]
    rw [hU_in_eq]
    exact (Finset.sum_sdiff (Finset.subset_univ Ball)).symm
  have hR_fin : R.IsFinitePointMeasure := isFinitePointMeasure_finsetSum_dirac Arem (fun i => σ i)
  have hdisj_dirac : ∀ i ∈ Arem, ∀ j ∈ Brem, Measure.dirac (σ i) ≠ Measure.dirac (s j) := by
    intro i hi j hj hEq
    have hi_notAall : i ∉ Aall := (Finset.mem_sdiff.1 hi).2
    have hc_mem : Measure.dirac (σ i) ∈ C := by
      dsimp [C]; exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
    have hi_A : i ∈ Aidx (Measure.dirac (σ i)) := by
      dsimp [Aidx]; exact Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩
    have hi_notA' : i ∉ A' (Measure.dirac (σ i)) := by
      intro hmem
      exact hi_notAall (Finset.mem_biUnion.2 ⟨Measure.dirac (σ i), hc_mem, hmem⟩)
    have hlt : (A' (Measure.dirac (σ i))).card < (Aidx (Measure.dirac (σ i))).card := by
      refine lt_of_le_of_ne (Finset.card_le_card (hA'_sub _)) ?_
      intro hcardEq
      have hEqA : A' (Measure.dirac (σ i)) = Aidx (Measure.dirac (σ i)) :=
        Finset.eq_of_subset_of_card_le (hA'_sub _) (le_of_eq hcardEq.symm)
      exact hi_notA' (hEqA ▸ hi_A)
    have hmin_lt : min (Aidx (Measure.dirac (σ i))).card (Bidx (Measure.dirac (σ i))).card <
        (Aidx (Measure.dirac (σ i))).card := by
      have h' := hA'_card (Measure.dirac (σ i))
      rw [h'] at hlt
      exact hlt
    have hB_lt_A : (Bidx (Measure.dirac (σ i))).card < (Aidx (Measure.dirac (σ i))).card := by
      by_contra hnot
      have hmin : min (Aidx (Measure.dirac (σ i))).card (Bidx (Measure.dirac (σ i))).card =
          (Aidx (Measure.dirac (σ i))).card := Nat.min_eq_left (Nat.le_of_not_lt hnot)
      omega
    have hmin_eq_B : min (Aidx (Measure.dirac (σ i))).card (Bidx (Measure.dirac (σ i))).card =
        (Bidx (Measure.dirac (σ i))).card := Nat.min_eq_right (le_of_lt hB_lt_A)
    have hBcard : (B' (Measure.dirac (σ i))).card = (Bidx (Measure.dirac (σ i))).card := by
      rw [hB'_card]
      dsimp [r]
      exact hmin_eq_B
    have hB'_eq : B' (Measure.dirac (σ i)) = Bidx (Measure.dirac (σ i)) :=
      Finset.eq_of_subset_of_card_le (hB'_sub _) (le_of_eq hBcard.symm)
    have hj_B : j ∈ Bidx (Measure.dirac (σ i)) := by
      dsimp [Bidx]; exact Finset.mem_filter.2 ⟨Finset.mem_univ j, hEq.symm⟩
    have hj_B' : j ∈ B' (Measure.dirac (σ i)) := by rw [hB'_eq]; exact hj_B
    have hj_ball : j ∈ Ball := Finset.mem_biUnion.2 ⟨Measure.dirac (σ i), hc_mem, hj_B'⟩
    exact (Finset.mem_sdiff.1 hj).2 hj_ball
  let E : Fin k → Fin m → Set S := fun i j =>
    if h : i ∈ Arem ∧ j ∈ Brem then
      Classical.choose (MeasureTheory.dirac_ne_dirac_iff_exists_measurableSet.1 (hdisj_dirac i h.1 j h.2))
    else Set.univ
  have hE_meas : ∀ i j, MeasurableSet (E i j) := by
    intro i j
    dsimp [E]
    split_ifs with h
    · exact (Classical.choose_spec (MeasureTheory.dirac_ne_dirac_iff_exists_measurableSet.1 (hdisj_dirac i h.1 j h.2))).1
    · exact MeasurableSet.univ
  have hE_in : ∀ i j, i ∈ Arem → j ∈ Brem → σ i ∈ E i j := by
    intro i j hi hj
    dsimp [E]
    rw [dite_eq_left ⟨hi, hj⟩]
    exact (Classical.choose_spec (MeasureTheory.dirac_ne_dirac_iff_exists_measurableSet.1 (hdisj_dirac i hi j hj))).2.1
  have hE_out : ∀ i j, i ∈ Arem → j ∈ Brem → s j ∉ E i j := by
    intro i j hi hj
    dsimp [E]
    rw [dite_eq_left ⟨hi, hj⟩]
    exact (Classical.choose_spec (MeasureTheory.dirac_ne_dirac_iff_exists_measurableSet.1 (hdisj_dirac i hi j hj))).2.2
  let F : Fin m → Set S := fun j =>
    ⋃ i : Fin k, (if i ∈ Arem then E i j else ∅)
  have hF_meas : ∀ j, MeasurableSet (F j) := by
    intro j
    dsimp [F]
    refine MeasurableSet.iUnion fun i => ?_
    split_ifs with hi
    · exact hE_meas i j
    · exact MeasurableSet.empty
  let Bset : Set S := ⋂ j : Fin m, (if j ∈ Brem then F j else Set.univ)
  have hB_meas : MeasurableSet Bset := by
    refine MeasurableSet.iInter fun j => ?_
    split_ifs with hj
    · exact hF_meas j
    · exact MeasurableSet.univ
  have hB_in : ∀ i ∈ Arem, σ i ∈ Bset := by
    intro i hi
    refine Set.mem_iInter.2 fun j => ?_
    split_ifs with hj
    · dsimp [F]
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      rw [ite_eq_left hi]
      exact hE_in i j hi hj
    · exact Set.mem_univ _
  have hB_out : ∀ j ∈ Brem, s j ∉ Bset := by
    intro j hj hmem
    have hmemF : s j ∈ F j := by
      have h := Set.mem_iInter.1 hmem j
      rw [ite_eq_left hj] at h
      exact h
    dsimp [F] at hmemF
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmemF
    split_ifs at hi with hiA
    · exact hE_out i j hiA hj hi
    · exact hi
  have hR_restrict : R.restrict Bsetᶜ = 0 := by
    rw [Measure.restrict_eq_zero]
    dsimp [R]
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Measure.dirac_apply' _ hB_meas.compl]
    simp only [Set.indicator, Set.mem_compl_iff, hB_in i hi, not_true_eq_false, ite_false]
  have hUout_restrict : U_out.restrict Bset = 0 := by
    rw [Measure.restrict_eq_zero]
    dsimp [U_out]
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Measure.dirac_apply' _ hB_meas]
    simp only [Set.indicator, hB_out j hj, ite_false]
  have hU_in_fin : IsFiniteMeasure U_in := by
    rw [hU_in_eq]
    infer_instance
  have hsub : μ - U = R := by
    have hμ' : μ = R + U_in := by
      rw [hμ_add, hD_Uin]
    have hU' : U = U_in + U_out := by
      rw [hU_add, add_comm]
    rw [hμ', hU']
    exact sub_add_eq_of_restrict_disjoint hB_meas hR_restrict hUout_restrict
  change (μ - U).IsFinitePointMeasure
  rw [hsub]
  exact hR_fin

private lemma sum_dirac_eq_add_residual {ι : Type*} {σ : ι → S} {m : ℕ}
    (i : {i : Fin m → ι // Function.Injective i}) :
    (Measure.sum fun j : ι ↦ Measure.dirac (σ j)) =
      (∑ k : Fin m, Measure.dirac (σ (i.1 k))) +
        Measure.sum (fun j : {j : ι // j ∉ Set.range i.1} ↦ Measure.dirac (σ j.1)) := by
  classical
  let e : Fin m ≃ Set.range i.1 := Equiv.ofInjective i.1 i.2
  have h1 : Measure.sum (fun j : Set.range i.1 ↦ Measure.dirac (σ j.1)) =
      ∑ k : Fin m, Measure.dirac (σ (i.1 k)) := by
    rw [← Measure.sum_fintype]
    rw [← Measure.sum_comp_equiv e (fun j : Set.range i.1 ↦ Measure.dirac (σ j.1))]
    exact congrArg Measure.sum (funext fun k => by
      congr 1)
  have h2 := Measure.sum_add_sum_compl (Set.range i.1) (fun j : ι ↦ Measure.dirac (σ j))
  rw [← h2, h1]
  rfl

private lemma sub_fin_sum_dirac_eq_residual_of_mem {ι : Type*} [Countable ι] {σ : ι → S} {m : ℕ}
    (i : {i : Fin m → ι // Function.Injective i})
    {A : Fin m → Set S} (hAmeas : ∀ k, MeasurableSet (A k))
    (hAsep : ∀ k, ∀ j : ι, σ j ∈ A k → Measure.dirac (σ j) = Measure.dirac (σ (i.1 k)))
    {s : Fin m → S} (hs : ∀ k, s k ∈ A k) :
    (Measure.sum fun j : ι ↦ Measure.dirac (σ j)) - ∑ k : Fin m, Measure.dirac (s k) =
      (Measure.sum fun j : {j : ι // j ∉ Set.range i.1} ↦ Measure.dirac (σ j.1)) +
        ∑ k ∈ (Finset.univ.filter fun k : Fin m => ¬ ∃ j : ι, Measure.dirac (σ j) = Measure.dirac (s k)),
          Measure.dirac (σ (i.1 k)) := by
  classical
  let x : Fin m → S := fun k => σ (i.1 k)
  let μ : Measure S := Measure.sum fun j : ι => Measure.dirac (σ j)
  let U : Measure S := ∑ k : Fin m, Measure.dirac (s k)
  let R : Measure S := Measure.sum fun j : {j : ι // j ∉ Set.range i.1} => Measure.dirac (σ j.1)
  let I : Finset (Fin m) := Finset.univ.filter fun k => ∃ j : ι, Measure.dirac (σ j) = Measure.dirac (s k)
  let J : Finset (Fin m) := Finset.univ.filter fun k => k ∉ I
  let U_in : Measure S := ∑ k ∈ I, Measure.dirac (x k)
  let U_out : Measure S := ∑ k ∈ J, Measure.dirac (s k)
  let S_s : Measure S := ∑ k ∈ J, Measure.dirac (x k)
  let D : Measure S := ∑ k : Fin m, Measure.dirac (x k)
  have hJ_eq : J = Finset.univ.filter (fun k : Fin m => ¬ ∃ j : ι, Measure.dirac (σ j) = Measure.dirac (s k)) := by
    ext k; simp [I, J]
  have hdirac_eq : ∀ k ∈ I, Measure.dirac (s k) = Measure.dirac (x k) := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    obtain ⟨j, hj⟩ := hk'
    have hσjA : σ j ∈ A k := by
      have h := (MeasureTheory.dirac_eq_dirac_iff_forall_mem_iff_mem.1 hj) (A k) (hAmeas k)
      exact h.mpr (hs k)
    have hsep := hAsep k j hσjA
    exact hj.symm.trans hsep
  have hIJ_disj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro k hkI hkJ
    exact (Finset.mem_filter.1 hkJ).2 hkI
  have hIJ_union : I ∪ J = Finset.univ := by
    ext k
    by_cases hk : k ∈ I <;> simp [J, hk]
  have hU_split : U = U_in + U_out := by
    dsimp [U, U_in, U_out]
    rw [← hIJ_union, Finset.sum_union hIJ_disj]
    congr 1
    exact Finset.sum_congr rfl fun k hk => hdirac_eq k hk
  have hD_split : D = U_in + S_s := by
    dsimp [D, U_in, S_s]
    rw [← hIJ_union, Finset.sum_union hIJ_disj]
  have hμ_add : μ = D + R := by
    dsimp [μ, D, R, x]
    exact sum_dirac_eq_add_residual i
  have hD_fin : IsFiniteMeasure D := by
    dsimp [D]
    infer_instance
  have hUin_fin : IsFiniteMeasure U_in := by
    dsimp [U_in]
    infer_instance
  have hUin_le_D : U_in ≤ D := by
    rw [Measure.le_iff]
    intro A hA
    dsimp [U_in, D]
    rw [Measure.finsetSum_apply, Measure.finsetSum_apply]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) ?_
    intro k hk hknot
    exact zero_le
  have hD_le_μ : D ≤ μ := by
    rw [hμ_add]
    exact Measure.le_add_right le_rfl
  have hsep_ex : ∀ k : Fin m, k ∈ J → ∀ j : ι, ∃ E : Set S, MeasurableSet E ∧ s k ∈ E ∧ σ j ∉ E := by
    intro k hk j
    have hnot := (Finset.mem_filter.1 hk).2
    have hnotI : ¬ ∃ i : ι, Measure.dirac (σ i) = Measure.dirac (s k) := by
      intro hex; exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ k, hex⟩)
    have hne : Measure.dirac (s k) ≠ Measure.dirac (σ j) := by
      intro hEq
      exact hnotI ⟨j, hEq.symm⟩
    exact MeasureTheory.dirac_ne_dirac_iff_exists_measurableSet.1 hne
  let E : Fin m → ι → Set S := fun k j =>
    if h : k ∈ J then Classical.choose (hsep_ex k h j) else Set.univ
  have hE_meas : ∀ k j, MeasurableSet (E k j) := by
    intro k j
    dsimp [E]
    split_ifs with hk
    · exact (Classical.choose_spec (hsep_ex k hk j)).1
    · exact MeasurableSet.univ
  have hE_in : ∀ k j, k ∈ J → s k ∈ E k j := by
    intro k j hk
    dsimp [E]
    rw [dite_eq_left hk]
    exact (Classical.choose_spec (hsep_ex k hk j)).2.1
  have hE_out : ∀ k j, k ∈ J → σ j ∉ E k j := by
    intro k j hk
    dsimp [E]
    rw [dite_eq_left hk]
    exact (Classical.choose_spec (hsep_ex k hk j)).2.2
  let Bset : Set S := ⋃ k : Fin m, (if k ∈ J then ⋂ j : ι, E k j else ∅)
  have hB_meas : MeasurableSet Bset := by
    refine MeasurableSet.iUnion fun k => ?_
    split_ifs with hk
    · exact MeasurableSet.iInter fun j => hE_meas k j
    · exact MeasurableSet.empty
  have hB_s : ∀ k ∈ J, s k ∈ Bset := by
    intro k hk
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    rw [ite_eq_left hk]
    exact Set.mem_iInter.2 fun j => hE_in k j hk
  have hB_σ : ∀ j : ι, σ j ∉ Bset := by
    intro j hjB
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hjB
    split_ifs at hk with hkJ
    · have hnot : σ j ∉ E k j := hE_out k j hkJ
      exact hnot (Set.mem_iInter.1 hk j)
    · exact hk
  have hμB : μ Bset = 0 := by
    dsimp [μ]
    rw [Measure.sum_apply_of_countable, ENNReal.tsum_eq_zero]
    intro j
    rw [Measure.dirac_apply' _ hB_meas, Set.indicator_of_notMem (hB_σ j) 1]
  have hUin_restrict_B : U_in.restrict Bset = 0 := by
    rw [Measure.restrict_eq_zero]
    dsimp [U_in]
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Measure.dirac_apply' _ hB_meas]
    exact Set.indicator_of_notMem (hB_σ (i.1 k)) 1
  have hUout_restrict_Bc : U_out.restrict Bsetᶜ = 0 := by
    rw [Measure.restrict_eq_zero]
    dsimp [U_out]
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Measure.dirac_apply' _ hB_meas.compl]
    exact Set.indicator_of_notMem (by simp [hB_s k hk]) 1
  have hUin_restrict_Bc : U_in.restrict Bsetᶜ = U_in := by
    calc U_in.restrict Bsetᶜ = 0 + U_in.restrict Bsetᶜ := (zero_add _).symm
      _ = U_in.restrict Bset + U_in.restrict Bsetᶜ := by rw [← hUin_restrict_B]
      _ = U_in := Measure.restrict_add_restrict_compl hB_meas
  have hμ_restrict_B : μ.restrict Bset = 0 := by
    rw [Measure.restrict_eq_zero]
    exact hμB
  have hμ_restrict_Bc : μ.restrict Bsetᶜ = μ := by
    calc μ.restrict Bsetᶜ = 0 + μ.restrict Bsetᶜ := (zero_add _).symm
      _ = μ.restrict Bset + μ.restrict Bsetᶜ := by rw [← hμ_restrict_B]
      _ = μ := Measure.restrict_add_restrict_compl hB_meas
  have hU_restrict_Bc : U.restrict Bsetᶜ = U_in := by
    rw [hU_split]
    rw [Measure.restrict_add, hUin_restrict_Bc, hUout_restrict_Bc, add_zero]
  have hsub_restrict_B : (μ - U).restrict Bset = 0 := by
    rw [Measure.restrict_sub_eq_restrict_sub_restrict hB_meas, hμ_restrict_B, Measure.zero_sub]
  have hsub_restrict_Bc : (μ - U).restrict Bsetᶜ = μ - U_in := by
    rw [Measure.restrict_sub_eq_restrict_sub_restrict hB_meas.compl, hμ_restrict_Bc, hU_restrict_Bc]
  have hsub_Uin : μ - U = μ - U_in := by
    rw [← hsub_restrict_Bc]
    calc μ - U = (μ - U).restrict Bset + (μ - U).restrict Bsetᶜ := (Measure.restrict_add_restrict_compl hB_meas).symm
      _ = 0 + (μ - U).restrict Bsetᶜ := by rw [hsub_restrict_B]
      _ = (μ - U).restrict Bsetᶜ := zero_add _
  have hD_sub_Uin : D - U_in = S_s := by
    have hEq : U_in + (D - U_in) = U_in + S_s := by
      rw [add_comm U_in (D - U_in), Measure.sub_add_cancel_of_le hUin_le_D]
      rw [hD_split, add_comm]
    exact le_antisymm (Measure.le_of_add_le_add_left hEq.le) (Measure.le_of_add_le_add_left hEq.ge)
  have hμ_sub_Uin : μ - U_in = (μ - D) + (D - U_in) := by
    have hA : ((μ - D) + (D - U_in)) + U_in = μ := by
      rw [add_assoc, Measure.sub_add_cancel_of_le hUin_le_D, Measure.sub_add_cancel_of_le hD_le_μ]
    have hB : (μ - U_in) + U_in = μ := Measure.sub_add_cancel_of_le (le_trans hUin_le_D hD_le_μ)
    have hEq : U_in + ((μ - D) + (D - U_in)) = U_in + (μ - U_in) := by
      rw [add_comm U_in ((μ - D) + (D - U_in)), add_comm U_in (μ - U_in), hA, hB]
    exact le_antisymm (Measure.le_of_add_le_add_left hEq.ge) (Measure.le_of_add_le_add_left hEq.le)
  have hμ_sub_D : μ - D = R := by
    rw [hμ_add, add_comm]
    exact Measure.add_sub_cancel
  have hfinal : μ - U = R + S_s := by
    rw [hsub_Uin, hμ_sub_Uin, hμ_sub_D, hD_sub_Uin]
  rw [← hJ_eq]
  exact hfinal

private lemma factorialMeasure_le_add {ι κ : Type*} [Countable ι] [Countable κ]
    {σ : ι → S} {τ : κ → S} (n : ℕ) :
    (Measure.sum fun i ↦ Measure.dirac (σ i)).factorialMeasure n ≤
      ((Measure.sum fun i ↦ Measure.dirac (σ i)) +
        (Measure.sum fun k ↦ Measure.dirac (τ k))).factorialMeasure n := by
  classical
  let γ : ι ⊕ κ → S := Sum.elim σ τ
  have hsum : (Measure.sum fun i ↦ Measure.dirac (σ i)) +
      (Measure.sum fun k ↦ Measure.dirac (τ k)) =
      Measure.sum (fun p : ι ⊕ κ ↦ Measure.dirac (γ p)) := by
    ext A hA
    rw [Measure.add_apply, Measure.sum_apply _ hA, Measure.sum_apply _ hA, Measure.sum_apply _ hA]
    rw [Summable.tsum_sum (f := fun p : ι ⊕ κ => Measure.dirac (γ p) A)
      ENNReal.summable ENNReal.summable]
    simp [γ]
  rw [hsum, factorialMeasure_sum_dirac γ n, factorialMeasure_sum_dirac σ n]
  rw [Measure.le_iff]
  intro A hA
  dsimp only [Measure.factorialOfAtoms]
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  let φ : {x : Fin n → ι // Function.Injective x} →
      {x : Fin n → ι ⊕ κ // Function.Injective x} :=
    fun x => ⟨fun a => Sum.inl (x.1 a), fun a b h => x.2 (Sum.inl.inj h)⟩
  have hφ_inj : Function.Injective φ := by
    intro x y h
    apply Subtype.ext
    funext a
    exact Sum.inl.inj (congrFun (congrArg Subtype.val h) a)
  have hterm : ∀ x : {x : Fin n → ι // Function.Injective x},
      (Measure.dirac (fun a => σ (x.1 a))) A =
        (Measure.dirac (fun a => γ ((φ x).1 a))) A := by
    intro x
    congr 1
  rw [show (∑' x : {x : Fin n → ι // Function.Injective x},
        (Measure.dirac (fun a => σ (x.1 a))) A) =
      ∑' x : {x : Fin n → ι // Function.Injective x},
        (Measure.dirac (fun a => γ ((φ x).1 a))) A from tsum_congr hterm]
  exact ENNReal.tsum_comp_le_tsum_of_injective hφ_inj
    (fun y : {x : Fin n → ι ⊕ κ // Function.Injective x} =>
      (Measure.dirac (fun a => γ (y.1 a))) A)

private lemma measurable_lintegral_residual {ι : Type*} [Countable ι] {σ : ι → S} {m n : ℕ}
    (i : {i : Fin m → ι // Function.Injective i})
    {f : (Fin (m + n) → S) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun s : Fin m → S =>
      ∫⁻ t, f (Fin.append s t) ∂
        (Measure.sum (fun j : {j : ι // j ∉ Set.range i.1} ↦ Measure.dirac (σ j.1))).factorialMeasure n) := by
  classical
  let J := {j : ι // j ∉ Set.range i.1}
  let σ' : J → S := fun j => σ j.1
  have hfac : (Measure.sum (fun j : J => Measure.dirac (σ' j))).factorialMeasure n =
      Measure.sum (fun j : {x : Fin n → J // Function.Injective x} =>
        Measure.dirac (fun a : Fin n => σ' (j.1 a))) := by
    rw [factorialMeasure_sum_dirac, Measure.factorialOfAtoms]
  have hF : (fun s : Fin m → S =>
      ∫⁻ t, f (Fin.append s t) ∂ (Measure.sum (fun j : J => Measure.dirac (σ' j))).factorialMeasure n)
      = fun s => ∑' j : {x : Fin n → J // Function.Injective x},
          f (Fin.append s (fun a : Fin n => σ' (j.1 a))) := by
    funext s
    rw [hfac, lintegral_sum_measure]
    refine tsum_congr fun j => ?_
    have hmeas : Measurable (fun t : Fin n → S => f (Fin.append s t)) :=
      hf.comp (measurable_append_right s)
    rw [lintegral_dirac' (fun a : Fin n => σ' (j.1 a)) hmeas]
  rw [hF]
  refine Measurable.tsum fun j => ?_
  exact hf.comp (measurable_append_left (fun a : Fin n => σ' (j.1 a)))

private lemma lintegral_dirac_eq_of_residual {ι : Type*} [Countable ι] {σ : ι → S} {m n : ℕ}
    (i : {i : Fin m → ι // Function.Injective i})
    {f : (Fin (m + n) → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, (∫⁻ t, f (Fin.append s t) ∂
        (((Measure.sum fun j : ι ↦ Measure.dirac (σ j)) - ∑ k : Fin m, Measure.dirac (s k)).factorialMeasure n))
      ∂Measure.dirac (fun k : Fin m ↦ σ (i.1 k)) =
    ∫⁻ t, f (Fin.append (fun k : Fin m ↦ σ (i.1 k)) t) ∂
      (Measure.sum fun j : {j : ι // j ∉ Set.range i.1} ↦ Measure.dirac (σ j.1)).factorialMeasure n := by
  classical
  let x : Fin m → S := fun k => σ (i.1 k)
  let R : Measure S := Measure.sum fun j : {j : ι // j ∉ Set.range i.1} => Measure.dirac (σ j.1)
  have hAex : ∀ k : Fin m, ∃ A : Set S, MeasurableSet A ∧ x k ∈ A ∧
      ∀ b ∈ Set.range σ, b ∈ A → Measure.dirac b = Measure.dirac (x k) :=
    fun k => PointEnumerations.exists_measurableSet_separating_dirac (Set.countable_range σ) (x k)
  choose A hAmeas hxA hAsep using hAex
  let C : Set (Fin m → S) := {s | ∀ k, s k ∈ A k}
  have hC : MeasurableSet C := by
    have hpi := MeasurableSet.pi (s := Set.univ) (t := A) Set.countable_univ (fun k _ => hAmeas k)
    simpa [C, Set.pi] using hpi
  have hsep : ∀ k, ∀ j : ι, σ j ∈ A k → Measure.dirac (σ j) = Measure.dirac (σ (i.1 k)) :=
    fun k j hj => hAsep k (σ j) ⟨j, rfl⟩ hj
  have hres_eq : ∀ s : Fin m → S, s ∈ C →
      (Measure.sum fun j : ι => Measure.dirac (σ j)) - ∑ k : Fin m, Measure.dirac (s k) =
        R + ∑ k ∈ (Finset.univ.filter fun k : Fin m => ¬ ∃ j : ι, Measure.dirac (σ j) = Measure.dirac (s k)),
          Measure.dirac (σ (i.1 k)) := by
    intro s hs
    exact sub_fin_sum_dirac_eq_residual_of_mem i hAmeas hsep (fun k => hs k)
  have hfac_le : ∀ s : Fin m → S, s ∈ C →
      R.factorialMeasure n ≤
        (((Measure.sum fun j : ι => Measure.dirac (σ j)) - ∑ k : Fin m, Measure.dirac (s k)).factorialMeasure n) := by
    intro s hs
    let Js : Finset (Fin m) := Finset.univ.filter fun k : Fin m => ¬ ∃ j : ι, Measure.dirac (σ j) = Measure.dirac (s k)
    have hSsum : (∑ k ∈ Js, Measure.dirac (σ (i.1 k))) =
        Measure.sum (fun k : {k : Fin m // k ∈ Js} => Measure.dirac (σ (i.1 k.1))) := by
      calc ∑ k ∈ Js, Measure.dirac (σ (i.1 k))
          = ∑ k : {k : Fin m // k ∈ Js}, Measure.dirac (σ (i.1 k.1)) :=
            (Finset.sum_coe_sort Js (fun k => Measure.dirac (σ (i.1 k)))).symm
        _ = Measure.sum (fun k : {k : Fin m // k ∈ Js} => Measure.dirac (σ (i.1 k.1))) :=
            (Measure.sum_fintype _).symm
    rw [hres_eq s hs, hSsum]
    exact factorialMeasure_le_add
      (σ := fun j : {j : ι // j ∉ Set.range i.1} => σ j.1)
      (τ := fun k : {k : Fin m // k ∈ Js} => σ (i.1 k.1)) n
  have hxres : (Measure.sum fun j : ι => Measure.dirac (σ j)) - ∑ k : Fin m, Measure.dirac (x k) = R := by
    have h := sub_fin_sum_dirac_eq_residual_of_mem i hAmeas hsep (s := x) (fun k => hxA k)
    rw [h]
    have hempty : (Finset.univ.filter (fun k : Fin m => ¬ ∃ j : ι, Measure.dirac (σ j) = Measure.dirac (x k))) = ∅ := by
      ext k
      simp [x]
    rw [hempty]
    simp
    rfl
  let H : (Fin m → S) → ℝ≥0∞ := fun s =>
    ∫⁻ t, f (Fin.append s t) ∂(((Measure.sum fun j : ι => Measure.dirac (σ j)) - ∑ k : Fin m, Measure.dirac (s k)).factorialMeasure n)
  let F : (Fin m → S) → ℝ≥0∞ := fun s =>
    ∫⁻ t, f (Fin.append s t) ∂(R.factorialMeasure n)
  have hF_meas : Measurable F := by
    dsimp [F, R]
    exact measurable_lintegral_residual i hf
  let g : (Fin m → S) → ℝ≥0∞ := C.indicator F
  have hg_meas : Measurable g := hF_meas.indicator hC
  have hg_le : g ≤ H := by
    intro s
    by_cases hs : s ∈ C
    · rw [show g s = F s from Set.indicator_of_mem hs F]
      dsimp [F, H]
      exact lintegral_mono' (hfac_le s hs) le_rfl
    · rw [show g s = 0 from Set.indicator_of_notMem hs F]
      exact zero_le
  have hxC : x ∈ C := fun k => hxA k
  have hg_x : g x = H x := by
    rw [show g x = F x from Set.indicator_of_mem hxC F]
    dsimp [F, H]
    rw [hxres]
  have hle : ∫⁻ s, H s ∂Measure.dirac x ≤ H x := lintegral_dirac_le x H
  have hge : H x ≤ ∫⁻ s, H s ∂Measure.dirac x := by
    rw [← hg_x, ← lintegral_dirac' x hg_meas]
    exact lintegral_mono' le_rfl hg_le
  have hH : ∫⁻ s, H s ∂Measure.dirac x = H x := le_antisymm hle hge
  have hF_eq : g x = F x := Set.indicator_of_mem hxC F
  rw [hH, ← hg_x, hF_eq]

/-- For the factorial-measure recursion in [kallenberg2021], Lemma 2.20, let `μ` be a sum of a
countable family of Dirac masses. For `m, n ≥ 0` and a measurable `f ≥ 0` on `S^(m+n)`,
`μ^(m+n) f = ∫ μ^(m)(ds) ∫ (μ - ∑ k, δ_{s k})^(n)(dt) f(s, t)`. The inner measure is the factorial
measure of `μ` after subtracting the Dirac masses at the first `m` points, with multiplicities. It
is not needed that the family be finite. The outer integral on the right is the lower Lebesgue
integral. If the singletons of `S` are measurable, its integrand is measurable. On an arbitrary
measurable space the integrand need not even be almost everywhere measurable. -/
theorem lintegral_factorialMeasure_add {ι : Type*} [Countable ι] {σ : ι → S} {μ : Measure S}
    (hμ : μ = Measure.sum fun i ↦ Measure.dirac (σ i)) (m n : ℕ) {f : (Fin (m + n) → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(μ.factorialMeasure (m + n)) =
      ∫⁻ s, ∫⁻ t, f (Fin.append s t) ∂((μ - ∑ k, Measure.dirac (s k)).factorialMeasure n) ∂(μ.factorialMeasure m) := by
  classical
  subst hμ
  have hLHS : ∫⁻ x, f x ∂(Measure.sum fun i : ι => Measure.dirac (σ i)).factorialMeasure (m + n) =
      ∑' i : {x : Fin (m + n) → ι // Function.Injective x}, f (fun k => σ (i.1 k)) := by
    rw [factorialMeasure_sum_dirac σ (m + n), Measure.factorialOfAtoms, lintegral_sum_measure]
    exact tsum_congr fun i => lintegral_dirac' _ hf
  have hRHS : ∫⁻ s, (∫⁻ t, f (Fin.append s t) ∂
        (((Measure.sum fun i : ι => Measure.dirac (σ i)) - ∑ k : Fin m, Measure.dirac (s k)).factorialMeasure n))
      ∂((Measure.sum fun i : ι => Measure.dirac (σ i)).factorialMeasure m) =
      ∑' i : {x : Fin m → ι // Function.Injective x},
        ∫⁻ s, (∫⁻ t, f (Fin.append s t) ∂
          (((Measure.sum fun i : ι => Measure.dirac (σ i)) - ∑ k : Fin m, Measure.dirac (s k)).factorialMeasure n))
        ∂Measure.dirac (fun k => σ (i.1 k)) := by
    rw [factorialMeasure_sum_dirac σ m, Measure.factorialOfAtoms, lintegral_sum_measure]
  rw [hLHS, hRHS]
  rw [show (∑' i : {x : Fin (m + n) → ι // Function.Injective x}, f (fun k => σ (i.1 k))) =
      ∑' i : {i : Fin m → ι // Function.Injective i},
        ∑' j : {j : Fin n → {j : ι // j ∉ Set.range i.1} // Function.Injective j},
          f (fun a => σ ((Fin.append i.1 (fun k => (j.1 k).1)) a)) from
    Kallenberg.Internal.Measure.tsum_injective_append m n (fun x => f (fun k => σ (x k)))]
  refine tsum_congr fun i => ?_
  rw [lintegral_dirac_eq_of_residual i hf]
  let J := {j : ι // j ∉ Set.range i.1}
  let σ' : J → S := fun j => σ j.1
  have hfac : (Measure.sum (fun j : J => Measure.dirac (σ' j))).factorialMeasure n =
      Measure.sum (fun j : {x : Fin n → J // Function.Injective x} =>
        Measure.dirac (fun a : Fin n => σ' (j.1 a))) := by
    rw [factorialMeasure_sum_dirac, Measure.factorialOfAtoms]
  rw [hfac, lintegral_sum_measure]
  refine tsum_congr fun j => ?_
  have hmeas : Measurable (fun t : Fin n → S => f (Fin.append (fun k : Fin m => σ (i.1 k)) t)) :=
    hf.comp (measurable_append_right (fun k : Fin m => σ (i.1 k)))
  rw [lintegral_dirac' (fun a : Fin n => σ' (j.1 a)) hmeas]
  congr 1
  funext a
  induction a using Fin.addCases with
  | left k =>
    simp only [Fin.append_left]
  | right l =>
    simp only [Fin.append_right]
    rfl

private lemma factorialMeasure_zero_of_isFinitePointMeasure {μ : Measure S}
    (hμ : μ.IsFinitePointMeasure) :
    μ.factorialMeasure 0 = Measure.dirac (Fin.elim0 : Fin 0 → S) := by
  obtain ⟨k, σ, rfl⟩ := hμ
  have hsum : (∑ i : Fin k, Measure.dirac (σ i)) =
      Measure.sum (fun i : Fin k => Measure.dirac (σ i)) := (Measure.sum_fintype _).symm
  rw [hsum]
  exact factorialMeasure_zero_of_sum σ

private lemma factorialMeasure_one_of_isFinitePointMeasure {μ : Measure S}
    (hμ : μ.IsFinitePointMeasure) :
    μ.factorialMeasure 1 = μ.map (fun s (_ : Fin 1) => s) := by
  obtain ⟨k, σ, rfl⟩ := hμ
  have hsum : (∑ i : Fin k, Measure.dirac (σ i)) =
      Measure.sum (fun i : Fin k => Measure.dirac (σ i)) := (Measure.sum_fintype _).symm
  rw [hsum]
  exact factorialMeasure_one_of_sum σ

private lemma isFinitePointMeasure_sub_finset_sum_dirac_of_isFinitePointMeasure {μ : Measure S}
    (hμ : μ.IsFinitePointMeasure) (m : ℕ) (s : Fin m → S) :
    (μ - ∑ j : Fin m, Measure.dirac (s j)).IsFinitePointMeasure := by
  obtain ⟨k, σ, rfl⟩ := hμ
  have hsum : (∑ i : Fin k, Measure.dirac (σ i)) =
      Measure.sum (fun i : Fin k => Measure.dirac (σ i)) := (Measure.sum_fintype _).symm
  rw [hsum]
  exact isFinitePointMeasure_sub_fin_sum_dirac σ s

/-- For the equivalence in [kallenberg2021], Lemma 2.20, let `G μ n` be a measure on `S^n` for every
measure `μ` on `S` and every `n ≥ 0`. The following conditions are equivalent. 1. `G μ n = μ^(n)`
for every finite point measure `μ` and every `n`. 2. For every finite point measure `μ`, `G μ 0` is
the unit mass at the empty tuple, `G μ 1` is the image of `μ` under the one-tuple map, and
`∫ f d(G μ (m+n)) = ∫ G μ m (ds) ∫ G (μ - ∑ k, δ_{s k}) n (dt) f(s, t)` for every `m, n ≥ 0` and
every measurable `f ≥ 0` on `S^(m+n)`, where `(s, t)` denotes concatenation. 3. Condition 2 with the
recursion restricted to `n = 1`. Subtracting the indicated Dirac masses from a finite point measure
again gives a finite point measure, so the values of `G` at other measures play no role. Both
integrals in the recursion are lower Lebesgue integrals. The family `G` need not be measurable in
`μ`. The equivalence concerns the conditions quantified over all finite point measures together. -/
theorem eq_factorialMeasure_tfae (G : Measure S → (n : ℕ) → Measure (Fin n → S)) :
    [∀ μ : Measure S, μ.IsFinitePointMeasure → ∀ n, G μ n = μ.factorialMeasure n,
      ∀ μ : Measure S, μ.IsFinitePointMeasure → G μ 0 = Measure.dirac Fin.elim0 ∧ G μ 1 = μ.map (fun s _ ↦ s) ∧
        ∀ (m n : ℕ) (f : (Fin (m + n) → S) → ℝ≥0∞), Measurable f → ∫⁻ x, f x ∂(G μ (m + n)) =
          ∫⁻ s, ∫⁻ t, f (Fin.append s t) ∂(G (μ - ∑ k, Measure.dirac (s k)) n) ∂(G μ m),
      ∀ μ : Measure S, μ.IsFinitePointMeasure → G μ 0 = Measure.dirac Fin.elim0 ∧ G μ 1 = μ.map (fun s _ ↦ s) ∧
        ∀ (m : ℕ) (f : (Fin (m + 1) → S) → ℝ≥0∞), Measurable f → ∫⁻ x, f x ∂(G μ (m + 1)) =
          ∫⁻ s, ∫⁻ t, f (Fin.append s t) ∂(G (μ - ∑ k, Measure.dirac (s k)) 1) ∂(G μ m)].TFAE := by
  classical
  let P1 : Prop := ∀ μ : Measure S, μ.IsFinitePointMeasure → ∀ n, G μ n = μ.factorialMeasure n
  let P2 : Prop := ∀ μ : Measure S, μ.IsFinitePointMeasure → G μ 0 = Measure.dirac Fin.elim0 ∧ G μ 1 = μ.map (fun s _ ↦ s) ∧
        ∀ (m n : ℕ) (f : (Fin (m + n) → S) → ℝ≥0∞), Measurable f → ∫⁻ x, f x ∂(G μ (m + n)) =
          ∫⁻ s, ∫⁻ t, f (Fin.append s t) ∂(G (μ - ∑ k, Measure.dirac (s k)) n) ∂(G μ m)
  let P3 : Prop := ∀ μ : Measure S, μ.IsFinitePointMeasure → G μ 0 = Measure.dirac Fin.elim0 ∧ G μ 1 = μ.map (fun s _ ↦ s) ∧
        ∀ (m : ℕ) (f : (Fin (m + 1) → S) → ℝ≥0∞), Measurable f → ∫⁻ x, f x ∂(G μ (m + 1)) =
          ∫⁻ s, ∫⁻ t, f (Fin.append s t) ∂(G (μ - ∑ k, Measure.dirac (s k)) 1) ∂(G μ m)
  change [P1, P2, P3].TFAE
  have h12 : P1 → P2 := by
    intro hP1 μ hμ
    obtain ⟨k, σ, rfl⟩ := hμ
    have hsum : (∑ i : Fin k, Measure.dirac (σ i)) =
        Measure.sum (fun i : Fin k => Measure.dirac (σ i)) := (Measure.sum_fintype _).symm
    have hfin : (Measure.sum (fun i : Fin k => Measure.dirac (σ i))).IsFinitePointMeasure :=
      ⟨k, σ, hsum.symm⟩
    rw [hsum]
    refine ⟨?_, ?_, ?_⟩
    · rw [hP1 _ hfin 0, factorialMeasure_zero_of_sum σ]
    · rw [hP1 _ hfin 1, factorialMeasure_one_of_sum σ]
    · intro m n f hf
      rw [hP1 _ hfin (m + n), hP1 _ hfin m]
      rw [lintegral_factorialMeasure_add (μ := Measure.sum (fun i : Fin k => Measure.dirac (σ i))) rfl m n hf]
      apply lintegral_congr
      intro s
      rw [hP1 _ (isFinitePointMeasure_sub_fin_sum_dirac σ s) n]
  have h23 : P2 → P3 := by
    intro hP2 μ hμ
    obtain ⟨h0, h1, hrec⟩ := hP2 μ hμ
    exact ⟨h0, h1, fun m f hf => hrec m 1 f hf⟩
  have h31 : P3 → P1 := by
    intro hP3 μ0 hμ0 n0
    obtain ⟨k, σ, rfl⟩ := hμ0
    let μ : Measure S := Measure.sum (fun i : Fin k => Measure.dirac (σ i))
    have hμ_def : (∑ i : Fin k, Measure.dirac (σ i)) = μ := (Measure.sum_fintype _).symm
    rw [hμ_def]
    have hfin : μ.IsFinitePointMeasure := ⟨k, σ, hμ_def.symm⟩
    obtain ⟨h0, h1, hrec⟩ := hP3 μ hfin
    induction n0 using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | m
      · rw [h0, factorialMeasure_zero_of_isFinitePointMeasure hfin]
      · rw [h1, factorialMeasure_one_of_isFinitePointMeasure hfin]
      · have hprev : G μ (m + 1) = μ.factorialMeasure (m + 1) := ih (m + 1) (by omega)
        apply Measure.ext
        intro E hE
        let f : (Fin (m + 2) → S) → ℝ≥0∞ := E.indicator 1
        have hf : Measurable f := measurable_const.indicator hE
        have hGE : G μ (m + 2) E = ∫⁻ x, f x ∂G μ (m + 2) := by
          dsimp [f]
          rw [lintegral_indicator_one hE]
        have hFE : μ.factorialMeasure (m + 2) E = ∫⁻ x, f x ∂ μ.factorialMeasure (m + 2) := by
          dsimp [f]
          rw [lintegral_indicator_one hE]
        rw [hGE, hFE]
        have hrecf := hrec (m + 1) f hf
        rw [hrecf]
        rw [hprev]
        have hinner : ∀ s : Fin (m + 1) → S,
            (∫⁻ t, f (Fin.append (m := m + 1) (n := 1) s t) ∂ G (μ - ∑ k : Fin (m + 1), Measure.dirac (s k)) 1) =
              ∫⁻ t, f (Fin.append (m := m + 1) (n := 1) s t) ∂ (μ - ∑ k : Fin (m + 1), Measure.dirac (s k)).factorialMeasure 1 := by
          intro s
          let ν : Measure S := μ - ∑ k : Fin (m + 1), Measure.dirac (s k)
          have hν : ν.IsFinitePointMeasure :=
            isFinitePointMeasure_sub_finset_sum_dirac_of_isFinitePointMeasure hfin (m + 1) s
          have hg1 : G ν 1 = ν.factorialMeasure 1 := by
            rw [(hP3 ν hν).2.1, factorialMeasure_one_of_isFinitePointMeasure hν]
          dsimp [ν] at hg1 ⊢
          rw [hg1]
        have hLHS_eq : (∫⁻ s : Fin (m + 1) → S, ∫⁻ t : Fin 1 → S,
            f (Fin.append (m := m + 1) (n := 1) s t) ∂G (μ - ∑ k : Fin (m + 1), Measure.dirac (s k)) 1
              ∂μ.factorialMeasure (m + 1)) =
            ∫⁻ s : Fin (m + 1) → S, ∫⁻ t : Fin 1 → S,
            f (Fin.append (m := m + 1) (n := 1) s t) ∂(μ - ∑ k : Fin (m + 1), Measure.dirac (s k)).factorialMeasure 1
              ∂μ.factorialMeasure (m + 1) := by
          refine lintegral_congr fun s => ?_
          exact hinner s
        rw [hLHS_eq]
        rw [← lintegral_factorialMeasure_add (μ := μ) rfl (m + 1) 1 hf]
  have h12_iff : P1 ↔ P2 := ⟨h12, fun h2 => h31 (h23 h2)⟩
  have h23_iff : P2 ↔ P3 := ⟨h23, fun h3 => h12 (h31 h3)⟩
  have h13_iff : P1 ↔ P3 := ⟨fun h1 => h23 (h12 h1), h31⟩
  rw [List.TFAE]
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12_iff
  · exact h13_iff
  · exact h12_iff.symm
  · exact Iff.rfl
  · exact h23_iff
  · exact h13_iff.symm
  · exact h23_iff.symm
  · exact Iff.rfl

end Kallenberg.Internal.MeasuresAndKernels
