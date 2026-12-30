/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fin.Rev
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.SequenceRestrict
public import Kallenberg.Internal.Exchangeability.SequenceStopping
public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.PredictableSequenceSampling

/-! # Auxiliary results: Strong stationarity of finite sequences

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.StrongStationarity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.Exchangeability

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  {𝓕 : Filtration ℕ m}

/-- `foldedShift` at a fixed shift is measurable on the product space. -/
private lemma measurable_foldedShift {N : ℕ} (k : ℕ) :
    Measurable (fun (x : Fin N → S) ↦ foldedShift k x) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  by_cases h : k + (i : ℕ) < N
  · simpa [foldedShift, h] using measurable_pi_apply (⟨k + (i : ℕ), h⟩ : Fin N)
  · simpa [foldedShift, h] using measurable_pi_apply i.rev

open Classical in
/-- Under strong stationarity, the folded shifts at `n` and at `j ≥ n` have the same law on an event
of `𝓕 n`. -/
private lemma identDistrib_foldedShift_of_isStronglyStationaryFin {N : ℕ} {ξ : Fin N → Ω → S}
    (hξ : IsStronglyStationaryFin 𝓕 ξ P) {n j : ℕ} (hnj : n ≤ j) {A : Set Ω}
    (hA : MeasurableSet[𝓕 n] A) :
    IdentDistrib (fun ω ↦ foldedShift n (fun i ↦ ξ i ω))
      (fun ω ↦ foldedShift j (fun i ↦ ξ i ω)) (P.restrict A) (P.restrict A) := by
  let seq : Ω → Fin N → S := fun ω i ↦ ξ i ω
  have hseq : Measurable seq := measurable_pi_iff.2 fun i ↦ (hξ.measurable i).mono (𝓕.le _) le_rfl
  have hAn : MeasurableSet A := 𝓕.le n _ hA
  let F : Ω → Fin N → S := fun ω ↦ foldedShift (if ω ∈ A then n else j) (seq ω)
  let G : Ω → Fin N → S := fun ω ↦ foldedShift j (seq ω)
  have hF : Measurable F := by
    have h1 : Measurable fun ω ↦ foldedShift n (seq ω) := (measurable_foldedShift n).comp hseq
    have h2 : Measurable fun ω ↦ foldedShift j (seq ω) := (measurable_foldedShift j).comp hseq
    have hEq : F = fun ω ↦ if ω ∈ A then foldedShift n (seq ω) else foldedShift j (seq ω) := by
      funext ω; by_cases hω : ω ∈ A <;> simp [F, hω]
    rw [hEq]
    exact Measurable.ite hAn h1 h2
  have hG : Measurable G := (measurable_foldedShift j).comp hseq
  have hτ : IsStoppingTime 𝓕 fun ω ↦ ((if ω ∈ A then n else j : ℕ) : WithTop ℕ) :=
    isStoppingTime_ite_const hnj hA
  have hstat1 := hξ.identDistrib (fun ω ↦ if ω ∈ A then n else j) hτ
  have hstatj := hξ.identDistrib (fun _ ↦ j) (isStoppingTime_const 𝓕 j)
  have hmap : P.map F = P.map G := hstat1.map_eq.trans hstatj.map_eq.symm
  have hfg : ∀ ω ∉ A, F ω = G ω := by
    intro ω hω; simp [F, G, hω]
  have hrestrict := map_restrict_eq_of_map_eq_of_eq_compl hF hG hAn hfg hmap
  have hFn : (P.restrict A).map F = (P.restrict A).map (fun ω ↦ foldedShift n (seq ω)) := by
    refine Measure.map_congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' hAn]
    exact Filter.Eventually.of_forall fun ω hω ↦ by simp [F, hω]
  have hmap' : (P.restrict A).map (fun ω ↦ foldedShift n (seq ω)) =
      (P.restrict A).map (fun ω ↦ foldedShift j (seq ω)) :=
    hFn.symm.trans hrestrict
  refine ⟨((measurable_foldedShift n).comp hseq).aemeasurable,
    ((measurable_foldedShift j).comp hseq).aemeasurable, ?_⟩
  simpa [seq] using hmap'

/-- [kallenberg2021], footnote to Corollary 27.6: a finite sequence, in any measurable space, is
`𝓕`-exchangeable iff it is strongly stationary, for the shifts
`θ_k ξ = (ξ_{k+1}, …, ξ_N, ξ_k, …, ξ_1)`. -/
theorem isFiltrationExchangeableFin_iff_isStronglyStationaryFin {N : ℕ} {ξ : Fin N → Ω → S} :
    IsFiltrationExchangeableFin 𝓕 ξ P ↔ IsStronglyStationaryFin 𝓕 ξ P := by
  constructor
  · intro hξ
    refine ⟨hξ.measurable, fun τ hτ ↦ ?_⟩
    let p : Ω → Fin N → Fin N := fun ω i ↦
      if h : τ ω + (i : ℕ) < N then ⟨τ ω + (i : ℕ), h⟩ else i.rev
    have hp_fold : (fun ω ↦ foldedShift (τ ω) fun i ↦ ξ i ω) = fun ω i ↦ ξ (p ω i) ω := by
      funext ω i
      simp only [foldedShift, p]
      split_ifs <;> rfl
    have hp_stop (i : Fin N) : IsStoppingTime 𝓕 fun ω ↦ ((p ω i : ℕ) : WithTop ℕ) := by
      refine isStoppingTime_of_measurableSet_nat fun j ↦ ?_
      by_cases hj : j < N
      · have hset : {ω | (p ω i : ℕ) = j} = {ω | p ω i = (⟨j, hj⟩ : Fin N)} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro h; exact Fin.ext h
          · intro h; exact congrArg Fin.val h
        rw [hset]
        have hsub : {ω | p ω i = (⟨j, hj⟩ : Fin N)} =
            {ω | τ ω + (i : ℕ) = j} ∪ {ω | i.rev = (⟨j, hj⟩ : Fin N) ∧ ¬ τ ω + (i : ℕ) < N} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_union]
          constructor
          · intro h
            by_cases hlt : τ ω + (i : ℕ) < N
            · left
              have hv := congrArg Fin.val h
              simpa [p, hlt] using hv
            · right
              refine ⟨?_, hlt⟩
              have hv := congrArg Fin.val h
              simp only [p, dite_eq_right hlt, Fin.val_rev] at hv
              exact Fin.ext (by simpa using hv)
          · rintro (h | ⟨hrev, hlt⟩)
            · have hlt : τ ω + (i : ℕ) < N := by omega
              simp only [p, dite_eq_left hlt]
              exact Fin.ext (by simpa using h)
            · simp only [p, dite_eq_right hlt]
              exact hrev
        rw [hsub]
        refine MeasurableSet.union ?_ ?_
        · by_cases hle : (i : ℕ) ≤ j
          · have hset1 : {ω | τ ω + (i : ℕ) = j} = {ω | τ ω = j - (i : ℕ)} := by
              ext ω; simp only [Set.mem_ofPred_eq]; omega
            rw [hset1]
            have hmeas := hτ.measurableSet_eq (j - (i : ℕ))
            have hset2 : {ω | τ ω = j - (i : ℕ)} =
                {ω | (τ ω : WithTop ℕ) = ((j - (i : ℕ) : ℕ) : WithTop ℕ)} :=
              Set.ext fun ω ↦ Nat.cast_inj.symm
            rw [hset2]
            exact 𝓕.mono (Nat.sub_le j (i : ℕ)) _ hmeas
          · have hset1 : {ω | τ ω + (i : ℕ) = j} = ∅ := by
              ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
            rw [hset1]; exact @MeasurableSet.empty Ω (𝓕 j)
        · by_cases hrev : i.rev = (⟨j, hj⟩ : Fin N)
          · have hset2 : {ω | i.rev = (⟨j, hj⟩ : Fin N) ∧ ¬ τ ω + (i : ℕ) < N} = {ω | j < τ ω} := by
              ext ω
              simp only [Set.mem_ofPred_eq, hrev, true_and]
              have hiv : (i.rev : ℕ) = N - ((i : ℕ) + 1) := Fin.val_rev i
              have hjv : j = N - ((i : ℕ) + 1) := by
                have := congrArg Fin.val hrev
                simpa [hiv] using this.symm
              have hi := i.isLt
              constructor <;> intro h <;> omega
            rw [hset2]
            have hgt := hτ.measurableSet_gt j
            convert hgt using 1
            ext ω
            simp only [Set.mem_ofPred_eq]
            exact WithTop.coe_lt_coe.symm
          · have hset2 : {ω | i.rev = (⟨j, hj⟩ : Fin N) ∧ ¬ τ ω + (i : ℕ) < N} = ∅ := by
              ext ω; simp [hrev]
            rw [hset2]; exact @MeasurableSet.empty Ω (𝓕 j)
      · have hset : {ω | (p ω i : ℕ) = j} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          have := (p ω i).isLt
          omega
        rw [hset]
        exact @MeasurableSet.empty Ω (𝓕 j)
    have hp_inj (ω : Ω) : Function.Injective (p ω) := by
      intro i j hij
      have hval : (p ω i : ℕ) = (p ω j : ℕ) := congrArg Fin.val hij
      by_cases hi : τ ω + (i : ℕ) < N <;> by_cases hj : τ ω + (j : ℕ) < N
      · simp only [p, dite_eq_left hi, dite_eq_left hj, Fin.val_mk] at hval
        exact Fin.ext (by omega)
      · simp only [p, dite_eq_left hi, dite_eq_right hj, Fin.val_mk, Fin.val_rev] at hval
        omega
      · simp only [p, dite_eq_right hi, dite_eq_left hj, Fin.val_mk, Fin.val_rev] at hval
        omega
      · simp only [p, dite_eq_right hi, dite_eq_right hj, Fin.val_rev] at hval
        exact Fin.ext (by omega)
    obtain ⟨hn, hdist⟩ := identDistrib_comp_isStoppingTime_of_isFiltrationExchangeableFin (n := N) hξ
      (fun i ↦ hp_stop i) (Filter.Eventually.of_forall fun ω ↦ hp_inj ω)
    have hn' : hn = le_rfl := Subsingleton.elim hn le_rfl
    rw [hn'] at hdist
    have hright : (fun ω (k : Fin N) ↦ ξ (Fin.castLE le_rfl k) ω) = fun ω i ↦ ξ i ω := by
      funext ω k
      have hk : Fin.castLE le_rfl k = k := Fin.ext rfl
      rw [hk]
    rw [hright] at hdist
    rw [hp_fold]
    exact hdist
  · intro hξ
    refine ⟨hξ.measurable, fun n A hA ↦ ?_⟩
    classical
    by_cases hn : n < N
    · obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = N - n := ⟨N - n, rfl⟩
      have hMn : n + M = N := by rw [hMdef]; exact Nat.add_sub_of_le hn.le
      have hMpos : 0 < M := by rw [hMdef]; exact Nat.sub_pos_of_lt hn
      let e : Fin M ≃ {i : Fin N // n ≤ (i : ℕ)} :=
        { toFun := fun k ↦ ⟨⟨n + (k : ℕ), by have := k.isLt; omega⟩, by simp⟩
          invFun := fun i ↦ ⟨((i.1 : Fin N) : ℕ) - n, by have hi := i.2; have := i.1.isLt; omega⟩
          left_inv := fun k ↦ by
            apply Fin.ext
            dsimp only
            omega
          right_inv := fun i ↦ by
            apply Subtype.ext
            apply Fin.ext
            dsimp only
            have := i.2
            omega }
      let y : Fin M → Ω → S := fun k ω ↦ ξ (e k) ω
      have hymeas : Measurable fun ω (k : Fin M) ↦ y k ω :=
        measurable_pi_iff.2 fun k ↦ (hξ.measurable (e k)).mono (𝓕.le _) le_rfl
      have hyEx : IsExchangeable y (P.restrict A) := by
        rw [isExchangeable_iff_forall_perm]
        by_cases hM1 : M = 1
        · subst hM1
          intro π
          have hπ : π = 1 := Subsingleton.elim _ _
          subst hπ
          simpa only [Equiv.Perm.coe_one, id_eq] using
            (IdentDistrib.refl (f := fun ω (k : Fin 1) ↦ y k ω) hymeas.aemeasurable)
        · have hM2 : 2 ≤ M := by omega
          obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
          let c : Equiv.Perm (Fin (m + 2)) := finRotate (m + 2)
          let x : Fin (m + 2) := ⟨m, by omega⟩
          have hcx : c x = Fin.last (m + 1) := by
            have h := finRotate_of_lt (n := m + 1) (k := m) (by omega)
            simpa [c, x, Fin.last] using h
          let proj : (Fin N → S) → (Fin (m + 2) → S) :=
            fun z k ↦ z ⟨k, by have := k.isLt; omega⟩
          have hproj : Measurable proj :=
            Measurable.of_eval fun k ↦ measurable_pi_apply _
          have hf0 : ∀ (ω : Ω) (k : Fin (m + 2)),
              foldedShift n (fun i ↦ ξ i ω) ⟨k, by have := k.isLt; omega⟩ = y k ω := by
            intro ω k
            have hlt : n + (k : ℕ) < N := by have := k.isLt; omega
            simp only [foldedShift, dite_eq_left hlt, y]
            have hfin : (⟨n + (k : ℕ), hlt⟩ : Fin N) = (e k : Fin N) := by
              apply Fin.ext
              simp only [e, Equiv.coe_fn_mk, Fin.val_mk]
            exact congrArg (fun z : Fin N ↦ ξ z ω) hfin
          have hf1 : ∀ (ω : Ω) (k : Fin (m + 2)),
              foldedShift (n + 1) (fun i ↦ ξ i ω) ⟨k, by have := k.isLt; omega⟩ = y (c k) ω := by
            intro ω k
            by_cases hklast : k = Fin.last (m + 1)
            · subst hklast
              have hnot : ¬ n + 1 + ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) < N := by
                simp only [Fin.val_last]; omega
              have hfr : c (Fin.last (m + 1)) = 0 := by
                simp [c]
              simp only [foldedShift, dite_eq_right hnot, y, hfr]
              have hfin : ((⟨Fin.last (m + 1),
                    by have := (Fin.last (m + 1)).isLt; omega⟩ : Fin N).rev) = (e 0 : Fin N) := by
                apply Fin.ext
                rw [Fin.val_rev]
                simp [e, Fin.val_last]
                omega
              exact congrArg (fun z : Fin N ↦ ξ z ω) hfin
            · have hklt : (k : ℕ) < m + 1 := by
                have hk := k.isLt
                have hne : (k : ℕ) ≠ m + 1 := by
                  intro h
                  exact hklast (Fin.ext h)
                omega
              have hlt : n + 1 + (k : ℕ) < N := by omega
              have hfr : c k = ⟨(k : ℕ) + 1, by omega⟩ := by
                have h := finRotate_of_lt (n := m + 1) (k := (k : ℕ)) hklt
                simpa [c] using h
              simp only [foldedShift, dite_eq_left hlt, y]
              rw [hfr]
              have hfin : (⟨n + 1 + (k : ℕ), hlt⟩ : Fin N) =
                  (e ⟨(k : ℕ) + 1, by omega⟩ : Fin N) := by
                apply Fin.ext
                simp [e]
                omega
              exact congrArg (fun z : Fin N ↦ ξ z ω) hfin
          have hf2 : ∀ (ω : Ω) (k : Fin (m + 2)),
              foldedShift (n + 2) (fun i ↦ ξ i ω) ⟨k, by have := k.isLt; omega⟩
                = y ((c * c * Equiv.swap x (c x)) k) ω := by
            intro ω k
            by_cases hkm : (k : ℕ) < m
            · have hlt : n + 2 + (k : ℕ) < N := by omega
              have hkx : k ≠ x := by
                intro h
                have := congrArg Fin.val h
                simp only [x] at this
                omega
              have hkcx : k ≠ c x := by
                intro h
                rw [hcx] at h
                have := congrArg Fin.val h
                simp only [Fin.val_last] at this
                omega
              have hswap : Equiv.swap x (c x) k = k := Equiv.swap_apply_of_ne_of_ne hkx hkcx
              have hc1 : c k = ⟨(k : ℕ) + 1, by omega⟩ := by
                have h := finRotate_of_lt (n := m + 1) (k := (k : ℕ)) (by omega)
                simpa [c] using h
              have hc2 : c ⟨(k : ℕ) + 1, by omega⟩ = ⟨(k : ℕ) + 2, by omega⟩ := by
                have h := finRotate_of_lt (n := m + 1) (k := (k : ℕ) + 1) (by omega)
                simpa [c] using h
              have hrk : (c * c * Equiv.swap x (c x)) k = ⟨(k : ℕ) + 2, by omega⟩ := by
                simp only [Equiv.Perm.mul_apply, hswap, hc1, hc2]
              simp only [foldedShift, dite_eq_left hlt, y]
              rw [hrk]
              have hfin : (⟨n + 2 + (k : ℕ), hlt⟩ : Fin N) =
                  (e ⟨(k : ℕ) + 2, by omega⟩ : Fin N) := by
                apply Fin.ext
                simp only [e, Equiv.coe_fn_mk, Fin.val_mk]
                omega
              exact congrArg (fun z : Fin N ↦ ξ z ω) hfin
            · by_cases hklast : k = Fin.last (m + 1)
              · subst hklast
                have hnot : ¬ n + 2 + ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) < N := by
                  simp only [Fin.val_last]; omega
                have hcxl : c x = Fin.last (m + 1) := hcx
                have hswap : Equiv.swap x (c x) (Fin.last (m + 1)) = x := by
                  rw [hcxl]
                  exact Equiv.swap_apply_right x (Fin.last (m + 1))
                have hclast : c (Fin.last (m + 1)) = 0 := by
                  simp [c]
                have hrk : (c * c * Equiv.swap x (c x)) (Fin.last (m + 1)) = 0 := by
                  simp only [Equiv.Perm.mul_apply, hswap]
                  rw [hcxl, hclast]
                simp only [foldedShift, dite_eq_right hnot, y]
                rw [hrk]
                have hfin : ((⟨Fin.last (m + 1),
                      by have := (Fin.last (m + 1)).isLt; omega⟩ : Fin N).rev) = (e 0 : Fin N) := by
                  apply Fin.ext
                  rw [Fin.val_rev]
                  simp [e, Fin.val_last]
                  omega
                exact congrArg (fun z : Fin N ↦ ξ z ω) hfin
              · have hkx : k = x := by
                  apply Fin.ext
                  simp only [x]
                  have hk := k.isLt
                  have hne : (k : ℕ) ≠ m + 1 := by
                    intro h
                    exact hklast (Fin.ext h)
                  omega
                subst hkx
                have hnot : ¬ n + 2 + (x : ℕ) < N := by
                  simp only [x]; omega
                have hswap : Equiv.swap x (c x) x = c x := Equiv.swap_apply_left x (c x)
                have hcxl : c x = Fin.last (m + 1) := hcx
                have hclast : c (Fin.last (m + 1)) = 0 := by
                  simp [c]
                have hc0 : c 0 = 1 := by
                  simp [c]
                have hrk : (c * c * Equiv.swap x (c x)) x = 1 := by
                  simp only [Equiv.Perm.mul_apply, hswap]
                  rw [hcxl, hclast, hc0]
                simp only [foldedShift, dite_eq_right hnot, y]
                rw [hrk]
                have hfin : ((⟨x, by have := x.isLt; omega⟩ : Fin N).rev) = (e 1 : Fin N) := by
                  apply Fin.ext
                  rw [Fin.val_rev]
                  simp [x, e]
                  omega
                exact congrArg (fun z : Fin N ↦ ξ z ω) hfin
          let H : Subgroup (Equiv.Perm (Fin (m + 2))) :=
            { carrier := {φ | IdentDistrib (fun ω (k : Fin (m + 2)) ↦ y (φ k) ω)
                (fun ω (k : Fin (m + 2)) ↦ y k ω) (P.restrict A) (P.restrict A)}
              one_mem' := by
                change IdentDistrib (fun ω (k : Fin (m + 2)) ↦ y k ω)
                  (fun ω (k : Fin (m + 2)) ↦ y k ω) (P.restrict A) (P.restrict A)
                exact IdentDistrib.refl hymeas.aemeasurable
              mul_mem' := by
                intro φ τ hφ hτ
                change IdentDistrib (fun ω (k : Fin (m + 2)) ↦ y (φ k) ω)
                  (fun ω (k : Fin (m + 2)) ↦ y k ω) (P.restrict A) (P.restrict A) at hφ
                change IdentDistrib (fun ω (k : Fin (m + 2)) ↦ y (τ k) ω)
                  (fun ω (k : Fin (m + 2)) ↦ y k ω) (P.restrict A) (P.restrict A) at hτ
                change IdentDistrib (fun ω (k : Fin (m + 2)) ↦ y ((φ * τ) k) ω)
                  (fun ω (k : Fin (m + 2)) ↦ y k ω) (P.restrict A) (P.restrict A)
                have hu : Measurable
                    (fun (z : Fin (m + 2) → S) ↦ fun k : Fin (m + 2) ↦ z (τ k)) :=
                  Measurable.of_eval fun k ↦ measurable_pi_apply (τ k)
                have hcomp := hφ.comp hu
                have hleft : ((fun (z : Fin (m + 2) → S) ↦ fun k : Fin (m + 2) ↦ z (τ k)) ∘
                    fun ω (k : Fin (m + 2)) ↦ y (φ k) ω)
                    = fun ω (k : Fin (m + 2)) ↦ y ((φ * τ) k) ω := by
                  funext ω k
                  simp only [Function.comp_def, Equiv.Perm.mul_apply]
                have hright : ((fun (z : Fin (m + 2) → S) ↦ fun k : Fin (m + 2) ↦ z (τ k)) ∘
                    fun ω (k : Fin (m + 2)) ↦ y k ω)
                    = fun ω (k : Fin (m + 2)) ↦ y (τ k) ω := rfl
                rw [hleft, hright] at hcomp
                exact hcomp.trans hτ
              inv_mem' := by
                intro φ hφ
                change IdentDistrib (fun ω (k : Fin (m + 2)) ↦ y (φ k) ω)
                  (fun ω (k : Fin (m + 2)) ↦ y k ω) (P.restrict A) (P.restrict A) at hφ
                change IdentDistrib (fun ω (k : Fin (m + 2)) ↦ y (φ.symm k) ω)
                  (fun ω (k : Fin (m + 2)) ↦ y k ω) (P.restrict A) (P.restrict A)
                have hu : Measurable
                    (fun (z : Fin (m + 2) → S) ↦ fun k : Fin (m + 2) ↦ z (φ.symm k)) :=
                  Measurable.of_eval fun k ↦ measurable_pi_apply (φ.symm k)
                have hcomp := hφ.comp hu
                have hleft : ((fun (z : Fin (m + 2) → S) ↦ fun k : Fin (m + 2) ↦ z (φ.symm k)) ∘
                    fun ω (k : Fin (m + 2)) ↦ y (φ k) ω)
                    = fun ω (k : Fin (m + 2)) ↦ y k ω := by
                  funext ω k
                  simp only [Function.comp_def]
                  congr 1
                  simp
                have hright : ((fun (z : Fin (m + 2) → S) ↦ fun k : Fin (m + 2) ↦ z (φ.symm k)) ∘
                    fun ω (k : Fin (m + 2)) ↦ y k ω)
                    = fun ω (k : Fin (m + 2)) ↦ y (φ.symm k) ω := rfl
                rw [hleft, hright] at hcomp
                exact hcomp.symm }
          have hc_mem : c ∈ H := by
            have hshift1 := identDistrib_foldedShift_of_isStronglyStationaryFin hξ (n := n) (j := n + 1)
              (by omega) hA
            have hcomp1 := hshift1.comp hproj
            have hl : (fun (ω : Ω) ↦ proj (foldedShift (n + 1) (fun i ↦ ξ i ω))) =
                fun ω (k : Fin (m + 2)) ↦ y (c k) ω := by
              funext ω k; exact hf1 ω k
            have hr : (fun (ω : Ω) ↦ proj (foldedShift n (fun i ↦ ξ i ω))) =
                fun ω (k : Fin (m + 2)) ↦ y k ω := by
              funext ω k; exact hf0 ω k
            have hcomp1' := hcomp1.symm
            simp only [Function.comp_def] at hcomp1'
            rw [hl, hr] at hcomp1'
            change IdentDistrib (fun ω (k : Fin (m + 2)) ↦ y (c k) ω)
              (fun ω (k : Fin (m + 2)) ↦ y k ω) (P.restrict A) (P.restrict A)
            exact hcomp1'
          have hr_mem : (c * c * Equiv.swap x (c x)) ∈ H := by
            have hshift2 := identDistrib_foldedShift_of_isStronglyStationaryFin hξ (n := n) (j := n + 2)
              (by omega) hA
            have hcomp2 := hshift2.comp hproj
            have hl : (fun (ω : Ω) ↦ proj (foldedShift (n + 2) (fun i ↦ ξ i ω))) =
                fun ω (k : Fin (m + 2)) ↦ y ((c * c * Equiv.swap x (c x)) k) ω := by
              funext ω k; exact hf2 ω k
            have hr : (fun (ω : Ω) ↦ proj (foldedShift n (fun i ↦ ξ i ω))) =
                fun ω (k : Fin (m + 2)) ↦ y k ω := by
              funext ω k; exact hf0 ω k
            have hcomp2' := hcomp2.symm
            simp only [Function.comp_def] at hcomp2'
            rw [hl, hr] at hcomp2'
            change IdentDistrib (fun ω (k : Fin (m + 2)) ↦ y ((c * c * Equiv.swap x (c x)) k) ω)
              (fun ω (k : Fin (m + 2)) ↦ y k ω) (P.restrict A) (P.restrict A)
            exact hcomp2'
          have hc2_mem : c * c ∈ H := H.mul_mem hc_mem hc_mem
          have hswap_mem : Equiv.swap x (c x) ∈ H := by
            have hmem := H.mul_mem (H.inv_mem hc2_mem) hr_mem
            have heq : (c * c)⁻¹ * (c * c * Equiv.swap x (c x)) = Equiv.swap x (c x) := by
              group
            rwa [heq] at hmem
          have hcycle : c.IsCycle := by
            simpa [c] using isCycle_finRotate (n := m)
          have hsupport : c.support = Finset.univ := by
            simp [c]
          have hclosure := Equiv.Perm.closure_cycle_adjacent_swap hcycle hsupport x
          have hH : H = ⊤ := by
            rw [eq_top_iff, ← hclosure, Subgroup.closure_le]
            intro φ hφ
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
            rcases hφ with rfl | rfl
            · exact hc_mem
            · exact hswap_mem
          intro π
          have hπ : π ∈ H := by rw [hH]; exact Subgroup.mem_top π
          change IdentDistrib (fun ω (k : Fin (m + 2)) ↦ y (π k) ω)
            (fun ω (k : Fin (m + 2)) ↦ y k ω) (P.restrict A) (P.restrict A)
          exact hπ
      have hιEx : IsExchangeable (fun i : {i : Fin N // n ≤ (i : ℕ)} ↦ ξ i) (P.restrict A) := by
        rw [isExchangeable_iff_forall_perm] at hyEx ⊢
        intro π
        let π' : Equiv.Perm (Fin M) := (e.trans π).trans e.symm
        have hdist := hyEx π'
        have hleft : (fun ω (k : Fin M) ↦ y (π' k) ω) =
            fun ω (k : Fin M) ↦ ξ (π (e k)) ω := by
          funext ω k
          simp only [y, π', Equiv.trans_apply, Equiv.apply_symm_apply]
        have hright : (fun ω (k : Fin M) ↦ y k ω) =
            fun ω (k : Fin M) ↦ ξ (e k) ω := rfl
        rw [hleft, hright] at hdist
        let u : (Fin M → S) → ({i : Fin N // n ≤ (i : ℕ)} → S) :=
          fun z i ↦ z (e.symm i)
        have hu : Measurable u :=
          Measurable.of_eval fun i ↦ measurable_pi_apply (e.symm i)
        have hcomp := hdist.comp hu
        have hcompL : (u ∘ fun ω (k : Fin M) ↦ ξ (π (e k)) ω) =
            fun ω (i : {i : Fin N // n ≤ (i : ℕ)}) ↦ ξ (π i) ω := by
          funext ω i
          simp only [Function.comp_def, u, Equiv.apply_symm_apply]
        have hcompR : (u ∘ fun ω (k : Fin M) ↦ ξ (e k) ω) =
            fun ω (i : {i : Fin N // n ≤ (i : ℕ)}) ↦ ξ i ω := by
          funext ω i
          simp only [Function.comp_def, u, Equiv.apply_symm_apply]
        rwa [hcompL, hcompR] at hcomp
      exact hιEx
    · rw [isExchangeable_iff_forall_perm]
      intro π
      have hmeas : AEMeasurable (fun ω (i : {i : Fin N // n ≤ (i : ℕ)}) ↦ ξ i ω) (P.restrict A) := by
        refine (measurable_pi_iff.2 ?_).aemeasurable
        intro i
        exact (hξ.measurable i).mono (𝓕.le _) le_rfl
      have hEq : (fun ω (i : {i : Fin N // n ≤ (i : ℕ)}) ↦ ξ (π i) ω) =
          fun ω (i : {i : Fin N // n ≤ (i : ℕ)}) ↦ ξ i ω := by
        funext ω i
        have h1 := i.2
        have h2 := i.1.isLt
        omega
      rw [hEq]
      exact IdentDistrib.refl hmeas

end Kallenberg.Internal.Exchangeability
