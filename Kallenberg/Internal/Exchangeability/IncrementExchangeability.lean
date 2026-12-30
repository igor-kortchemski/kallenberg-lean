/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Exchangeability.InvarianceLawChecks
public import Kallenberg.Internal.Exchangeability.FinitePatternExchangeability
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Order.Fin.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-! # Auxiliary results: Infinite families of intervals, contractable in every order

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ExchangeableIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S]

/-! ### Combinatorics of finite families contractable in every numbering -/

/-- Replacing one entry of an injective pattern leaves the law unchanged, when `Z` is
contractable in every numbering and the new entry is outside the pattern. -/
private lemma identDistrib_comp_replace_of_isContractable_perm {L r : ℕ} {Z : Fin L → Ω → S}
    (hZ : ∀ e : Equiv.Perm (Fin L), IsContractable (fun j : Fin L ↦ Z (e j)) P)
    {k k' : Fin r → Fin L} (hk : Function.Injective k)
    (hr : r < L) (j : Fin r) (e0 : Fin L) (he0 : e0 ∉ Set.range k)
    (hk'eq : ∀ i, k' i = if i = j then e0 else k i) :
    IdentDistrib (fun ω i ↦ Z (k i) ω) (fun ω i ↦ Z (k' i) ω) P P := by
  let hr1 : r + 1 ≤ L := Nat.succ_le_of_lt hr
  let F : Fin (r + 1) → Fin L := Fin.castLE hr1
  let G : Fin (r + 1) → Fin L := Fin.insertNth (α := fun _ ↦ Fin L) (Fin.castSucc j) e0 k
  have hF : Function.Injective F := (Fin.strictMono_castLE hr1).injective
  have hG : Function.Injective G := by
    intro a b hab
    by_cases ha : a = Fin.castSucc j
    · subst a
      by_cases hb : b = Fin.castSucc j
      · exact hb.symm
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hb
        have h : e0 = k i := by simpa [G] using hab
        exact absurd ⟨i, h.symm⟩ he0
    · by_cases hb : b = Fin.castSucc j
      · subst b
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ha
        have h : k i = e0 := by simpa [G] using hab
        exact absurd ⟨i, h⟩ he0
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ha
        obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hb
        have h : k i = k i' := by simpa [G] using hab
        rw [hk h]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair F G hF hG
  let p : Fin r → Fin L := fun i ↦ F ((Fin.castSucc j).succAbove i)
  let p' : Fin r → Fin L := fun i ↦ F ((Fin.succ j).succAbove i)
  have hp : StrictMono p :=
    (Fin.strictMono_castLE hr1).comp (Fin.strictMono_succAbove (Fin.castSucc j))
  have hp' : StrictMono p' :=
    (Fin.strictMono_castLE hr1).comp (Fin.strictMono_succAbove (Fin.succ j))
  have hσp : ∀ i : Fin r, σ (p i) = k i := by
    intro i
    simpa [p, G] using hσ ((Fin.castSucc j).succAbove i)
  have hσp' : ∀ i : Fin r, σ (p' i) = k' i := by
    intro i
    by_cases hi : i = j
    · subst i
      have hp'j : p' j = F (Fin.castSucc j) := by
        simp [p', Fin.succAbove_succ_self]
      rw [hp'j, hσ (Fin.castSucc j)]
      have hG_j : G (Fin.castSucc j) = e0 := by simp [G]
      rw [hG_j, hk'eq j]
      simp
    · have hpp' : p' i = p i := by
        have hsucc : (Fin.succ j).succAbove i = (Fin.castSucc j).succAbove i := by
          rcases lt_or_gt_of_ne hi with hlt | hgt
          · rw [Fin.succAbove_succ_of_le j i hlt.le, Fin.succAbove_castSucc_of_lt j i hlt]
          · rw [Fin.succAbove_succ_of_lt j i hgt, Fin.succAbove_castSucc_of_le j i hgt.le]
        simp [p, p', hsucc]
      rw [hpp', hσp i, hk'eq i]
      simp [hi]
  have hdist := hZ σ r p hp p' hp'
  have hleft : (fun ω (i : Fin r) ↦ Z (σ (p i)) ω) = (fun ω (i : Fin r) ↦ Z (k i) ω) := by
    funext ω i
    rw [hσp i]
  have hright : (fun ω (i : Fin r) ↦ Z (σ (p' i)) ω) = (fun ω (i : Fin r) ↦ Z (k' i) ω) := by
    funext ω i
    rw [hσp' i]
  rwa [hleft, hright] at hdist

/-- A finite family that is contractable in every numbering has the same law on all the
injective patterns of length `r < L`. -/
theorem identDistrib_comp_of_isContractable_perm {L : ℕ} {Z : Fin L → Ω → S}
    (hZm : ∀ j, Measurable (Z j))
    (hZ : ∀ e : Equiv.Perm (Fin L), IsContractable (fun j : Fin L ↦ Z (e j)) P)
    {r : ℕ} (hr : r < L) {k k' : Fin r → Fin L} (hk : Function.Injective k)
    (hk' : Function.Injective k') :
    IdentDistrib (fun ω i ↦ Z (k i) ω) (fun ω i ↦ Z (k' i) ω) P P := by
  classical
  have hmeas : ∀ f : Fin r → Fin L, AEMeasurable (fun ω (i : Fin r) ↦ Z (f i) ω) P := by
    intro f
    exact (measurable_pi_iff.mpr fun i ↦ hZm (f i)).aemeasurable
  -- Swap lemma: if `f` is injective and `r < L`, swapping two coordinates preserves the law.
  have hswap : ∀ (f : Fin r → Fin L), Function.Injective f → ∀ (i j : Fin r), i ≠ j →
      IdentDistrib (fun ω t ↦ Z (f t) ω) (fun ω t ↦ Z (f (Equiv.swap i j t)) ω) P P := by
    intro f hf i j hij
    have hcard : (Finset.univ.image f).card < (Finset.univ : Finset (Fin L)).card := by
      rw [Finset.card_image_of_injective _ hf]
      simp [hr]
    obtain ⟨e0, -, he0⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have he0' : e0 ∉ Set.range f := by simpa using he0
    let f1 : Fin r → Fin L := fun t ↦ if t = i then e0 else f t
    have hf1 : Function.Injective f1 := by
      intro a b hab
      by_cases hai : a = i
      · rw [hai] at hab ⊢
        by_cases hbi : b = i
        · rw [hbi]
        · have : e0 = f b := by simpa [f1, hbi] using hab
          exact absurd ⟨b, this.symm⟩ he0'
      · by_cases hbi : b = i
        · rw [hbi] at hab ⊢
          have : f a = e0 := by simpa [f1, hai] using hab
          exact absurd ⟨a, this⟩ he0'
        · have : f a = f b := by simpa [f1, hai, hbi] using hab
          exact hf this
    have hf1eq : ∀ t, f1 t = if t = i then e0 else f t := fun _ ↦ rfl
    have hdist1 : IdentDistrib (fun ω t ↦ Z (f t) ω) (fun ω t ↦ Z (f1 t) ω) P P :=
      identDistrib_comp_replace_of_isContractable_perm hZ hf hr i e0 he0' hf1eq
    have hfi_not_mem : f i ∉ Set.range f1 := by
      rintro ⟨t, ht⟩
      by_cases hti : t = i
      · rw [hti] at ht
        have : e0 = f i := by simpa [f1] using ht
        exact he0' ⟨i, this.symm⟩
      · have : f t = f i := by simpa [f1, hti] using ht
        exact hti (hf this)
    let f2 : Fin r → Fin L := fun t ↦ if t = j then f i else f1 t
    have hf2 : Function.Injective f2 := by
      intro a b hab
      by_cases haj : a = j
      · rw [haj] at hab ⊢
        by_cases hbj : b = j
        · rw [hbj]
        · have : f i = f1 b := by simpa [f2, hbj] using hab
          exact absurd ⟨b, this.symm⟩ hfi_not_mem
      · by_cases hbj : b = j
        · rw [hbj] at hab ⊢
          have : f1 a = f i := by simpa [f2, haj] using hab
          exact absurd ⟨a, this⟩ hfi_not_mem
        · have : f1 a = f1 b := by simpa [f2, haj, hbj] using hab
          exact hf1 this
    have hf2eq : ∀ t, f2 t = if t = j then f i else f1 t := fun _ ↦ rfl
    have hdist2 : IdentDistrib (fun ω t ↦ Z (f1 t) ω) (fun ω t ↦ Z (f2 t) ω) P P :=
      identDistrib_comp_replace_of_isContractable_perm hZ hf1 hr j (f i) hfi_not_mem hf2eq
    have hfj_not_mem : f j ∉ Set.range f2 := by
      rintro ⟨t, ht⟩
      by_cases hti : t = i
      · rw [hti] at ht
        have hji : i ≠ j := hij
        have : e0 = f j := by simpa [f2, f1, hji] using ht
        exact he0' ⟨j, this.symm⟩
      · by_cases htj : t = j
        · rw [htj] at ht
          have : f i = f j := by simpa [f2] using ht
          exact hij (hf this)
        · have : f t = f j := by simpa [f2, f1, htj, hti] using ht
          exact htj (hf this)
    let f3 : Fin r → Fin L := fun t ↦ if t = i then f j else f2 t
    have hf3 : Function.Injective f3 := by
      intro a b hab
      by_cases hai : a = i
      · rw [hai] at hab ⊢
        by_cases hbi : b = i
        · rw [hbi]
        · have : f j = f2 b := by simpa [f3, hbi] using hab
          exact absurd ⟨b, this.symm⟩ hfj_not_mem
      · by_cases hbi : b = i
        · rw [hbi] at hab ⊢
          have : f2 a = f j := by simpa [f3, hai] using hab
          exact absurd ⟨a, this⟩ hfj_not_mem
        · have : f2 a = f2 b := by simpa [f3, hai, hbi] using hab
          exact hf2 this
    have hf3eq : ∀ t, f3 t = if t = i then f j else f2 t := fun _ ↦ rfl
    have hdist3 : IdentDistrib (fun ω t ↦ Z (f2 t) ω) (fun ω t ↦ Z (f3 t) ω) P P :=
      identDistrib_comp_replace_of_isContractable_perm hZ hf2 hr i (f j) hfj_not_mem hf3eq
    have hf3_swap : f3 = fun t ↦ f (Equiv.swap i j t) := by
      funext t
      by_cases hti : t = i
      · rw [hti] at *
        simp [f3, Equiv.swap_apply_left]
      · by_cases htj : t = j
        · rw [htj] at *
          have hji : j ≠ i := hij.symm
          simp [f3, f2, hji, Equiv.swap_apply_right]
        · have hswap_t : Equiv.swap i j t = t := Equiv.swap_apply_of_ne_of_ne hti htj
          simp [f3, f2, f1, hti, htj, hswap_t]
    rw [hf3_swap] at hdist3
    exact (hdist1.trans hdist2).trans hdist3
  -- Every permutation of coordinates of a fixed injective pattern preserves the law.
  have hperm : ∀ (f : Fin r → Fin L), Function.Injective f → ∀ π : Equiv.Perm (Fin r),
      IdentDistrib (fun ω t ↦ Z (f (π t)) ω) (fun ω t ↦ Z (f t) ω) P P := by
    intro f hf π
    refine Equiv.Perm.swap_induction_on' π (IdentDistrib.refl (hmeas f)) ?_
    intro σ x y hxy hσ
    have hfσ : Function.Injective (fun t ↦ f (σ t)) := hf.comp σ.injective
    have hsw := (hswap (fun t ↦ f (σ t)) hfσ x y hxy).symm
    have hcomp : (fun ω t ↦ Z (f ((σ * Equiv.swap x y) t)) ω) =
        (fun ω t ↦ Z (f (σ (Equiv.swap x y t))) ω) := by
      funext ω t
      rfl
    rw [hcomp]
    exact hsw.trans hσ
  -- Now reduce any injective pattern to the standard initial pattern.
  let std : Fin r → Fin L := fun i ↦ Fin.castLE (Nat.le_of_lt hr) i
  have hstd : Function.Injective std := (Fin.strictMono_castLE _).injective
  let T : Finset (Fin L) := Finset.univ.image std
  have hTcard : T.card = r := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ hstd]
    simp
  have hstd_law : ∀ (d : ℕ) (k : Fin r → Fin L), Function.Injective k →
      (Finset.univ.image k \ T).card = d →
      IdentDistrib (fun ω i ↦ Z (k i) ω) (fun ω i ↦ Z (std i) ω) P P := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro k hk hcard
      by_cases hd0 : d = 0
      · have hsub : Finset.univ.image k ⊆ T := by
          intro x hx
          by_contra hxT
          have hmem : x ∈ Finset.univ.image k \ T := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
          have hpos : 0 < (Finset.univ.image k \ T).card := Finset.card_pos.mpr ⟨x, hmem⟩
          omega
        have hkcard : (Finset.univ.image k).card = r := by
          rw [Finset.card_image_of_injective _ hk]
          simp
        have heq : Finset.univ.image k = T :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hkcard, hTcard])
        have hk_mem : ∀ i, k i ∈ Set.range std := by
          intro i
          have : k i ∈ Finset.univ.image k := by simp
          rw [heq] at this
          simpa [T] using this
        let e_std : Fin r ≃ Set.range std := Equiv.ofInjective std hstd
        let e_k : Fin r → Set.range std := fun i ↦ ⟨k i, hk_mem i⟩
        have he_k_inj : Function.Injective e_k := by
          intro a b hab
          exact hk (congrArg Subtype.val hab)
        have he_k_bij : Function.Bijective e_k :=
          (Fintype.bijective_iff_injective_and_card e_k).2 ⟨he_k_inj, Fintype.card_congr e_std⟩
        let π : Equiv.Perm (Fin r) := (Equiv.ofBijective e_k he_k_bij).trans e_std.symm
        have hπ : ∀ i, std (π i) = k i := by
          intro i
          exact congrArg Subtype.val (e_std.apply_symm_apply (e_k i))
        have hp := hperm std hstd π
        have hleft : (fun ω i ↦ Z (std (π i)) ω) = (fun ω i ↦ Z (k i) ω) := by
          funext ω i
          rw [hπ i]
        rw [hleft] at hp
        exact hp
      · have hpos : 0 < (Finset.univ.image k \ T).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        obtain ⟨hxk, hxT⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxk
        have hkcard : (Finset.univ.image k).card = r := by
          rw [Finset.card_image_of_injective _ hk]
          simp
        have hcard_diff : (T \ Finset.univ.image k).card = d := by
          rw [← hcard, Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm, hkcard, hTcard]
        have hpos' : 0 < (T \ Finset.univ.image k).card := by omega
        obtain ⟨e0, he0⟩ := Finset.card_pos.mp hpos'
        obtain ⟨he0T, he0k⟩ := Finset.mem_sdiff.mp he0
        have he0' : e0 ∉ Set.range k := by simpa using he0k
        let k1 : Fin r → Fin L := fun i ↦ if i = j then e0 else k i
        have hk1 : Function.Injective k1 := by
          intro a b hab
          by_cases haj : a = j
          · rw [haj] at hab ⊢
            by_cases hbj : b = j
            · rw [hbj]
            · have h : e0 = k b := by simpa [k1, hbj] using hab
              exact absurd ⟨b, h.symm⟩ he0'
          · by_cases hbj : b = j
            · rw [hbj] at hab ⊢
              have h : k a = e0 := by simpa [k1, haj] using hab
              exact absurd ⟨a, h⟩ he0'
            · have h : k a = k b := by simpa [k1, haj, hbj] using hab
              exact hk h
        have hk1eq : ∀ i, k1 i = if i = j then e0 else k i := fun _ ↦ rfl
        have hdist := identDistrib_comp_replace_of_isContractable_perm hZ hk hr j e0 he0' hk1eq
        have hsub1 : Finset.univ.image k1 \ T ⊆ Finset.univ.image k \ T := by
          intro y hy
          obtain ⟨hy1, hyT⟩ := Finset.mem_sdiff.mp hy
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy1
          by_cases ht : t = j
          · rw [ht] at hyT
            have h : e0 ∉ T := by simpa [k1] using hyT
            exact absurd he0T h
          · exact Finset.mem_sdiff.mpr ⟨by simp [k1, ht], hyT⟩
        have hkj_mem : k j ∈ Finset.univ.image k \ T :=
          Finset.mem_sdiff.mpr ⟨by simp, hxT⟩
        have hkj_not_mem : k j ∉ Finset.univ.image k1 \ T := by
          intro hmem
          obtain ⟨hm1, -⟩ := Finset.mem_sdiff.mp hmem
          obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hm1
          by_cases ht' : t = j
          · rw [ht'] at ht
            have h : e0 = k j := by simpa [k1] using ht
            exact he0' ⟨j, h.symm⟩
          · have h : k t = k j := by simpa [k1, ht'] using ht
            exact ht' (hk h)
        have hlt : (Finset.univ.image k1 \ T).card < d := by
          have hlt' : (Finset.univ.image k1 \ T).card < (Finset.univ.image k \ T).card := by
            refine Finset.card_lt_card ?_
            exact ⟨hsub1, fun hEq ↦ hkj_not_mem (hEq hkj_mem)⟩
          simpa [hcard] using hlt'
        have hdist' := ih _ hlt k1 hk1 rfl
        exact hdist.trans hdist'
  have hkstd := hstd_law _ k hk rfl
  have hk'std := hstd_law _ k' hk' rfl
  exact hkstd.trans hk'std.symm

/-- Check of `HasExchangeableIncrements`: on `ℝ≥0` the increments over an infinite sequence of
disjoint intervals of equal length are exchangeable too. -/
theorem isExchangeable_increments_nat [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {X : ℝ≥0 → Ω → E} (hXm : ∀ s t, Measurable fun ω ↦ X t ω - X s ω) (hX : HasExchangeableIncrements X P) {s t : ℕ → ℝ≥0} {h : ℝ}
    (hst : ∀ i, s i ≤ t i ∧ dist (s i) (t i) = h) (hd : Pairwise fun i j ↦ Disjoint (Set.Ioc (s i) (t i)) (Set.Ioc (s j) (t j))) :
    IsExchangeable (fun i ω ↦ X (t i) ω - X (s i) ω) P := by
  let Y : ℕ → Ω → E := fun i ω ↦ X (t i) ω - X (s i) ω
  have hYm : ∀ i, Measurable (Y i) := fun i ↦ hXm (s i) (t i)
  rw [isExchangeable_iff_forall_injective hYm]
  intro n k hk k' hk'
  let N : ℕ := Finset.univ.sup (fun i : Fin n ↦ max (k i) (k' i) + 1)
  have hk_lt : ∀ i : Fin n, k i < N := by
    intro i
    have hle : max (k i) (k' i) + 1 ≤ N :=
      Finset.le_sup (f := fun i : Fin n ↦ max (k i) (k' i) + 1) (Finset.mem_univ i)
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) hle
  have hk'_lt : ∀ i : Fin n, k' i < N := by
    intro i
    have hle : max (k i) (k' i) + 1 ≤ N :=
      Finset.le_sup (f := fun i : Fin n ↦ max (k i) (k' i) + 1) (Finset.mem_univ i)
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) hle
  let sN : Fin N → ℝ≥0 := fun j ↦ s j
  let tN : Fin N → ℝ≥0 := fun j ↦ t j
  have hstN : IsDisjointEqualLength sN tN h := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      exact (hst j).1
    · intro j
      exact (hst j).2
    · intro j j' hne
      exact hd (by intro hval; exact hne (Fin.ext hval))
  let Z : Fin N → Ω → E := fun j ω ↦ X (t j.val) ω - X (s j.val) ω
  have hZm : ∀ j, Measurable (Z j) := fun j ↦ hXm (s j.val) (t j.val)
  have hExN : IsExchangeable Z P := hX N sN tN h hstN
  let α : Fin n → Fin N := fun i ↦ ⟨k i, hk_lt i⟩
  let β : Fin n → Fin N := fun i ↦ ⟨k' i, hk'_lt i⟩
  have hα : Function.Injective α := by
    intro a b hab
    exact hk (congrArg Fin.val hab)
  have hβ : Function.Injective β := by
    intro a b hab
    exact hk' (congrArg Fin.val hab)
  have hdist := (isExchangeable_iff_forall_injective hZm).mp hExN n α hα β hβ
  simpa only [Y, Z, α, β] using hdist

private lemma sum_fin_sub_succ {G : Type*} [AddCommGroup G] {M : ℕ} (f : Fin (M + 1) → G) :
    (∑ l : Fin M, (f l.succ - f l.castSucc)) = f (Fin.last M) - f 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Fin.sum_univ_castSucc]
      let f' : Fin (M + 1) → G := fun i => f i.castSucc
      have h1 : (∑ l : Fin M, (f l.castSucc.succ - f l.castSucc.castSucc)) =
          ∑ l : Fin M, (f' l.succ - f' l.castSucc) := by
        refine Finset.sum_congr rfl ?_
        intro l _
        simp [f']
      rw [h1, ih f']
      simp [f', Fin.succ_last]

private lemma tendstoInMeasure_fin_pi {E : Type*} [EDist E] {n : ℕ} {ι : Type*} {l : Filter ι}
    {F : ι → Ω → Fin n → E} {G : Ω → Fin n → E}
    (h : ∀ i : Fin n, TendstoInMeasure P (fun k ω ↦ F k ω i) l (fun ω ↦ G ω i)) :
    TendstoInMeasure P F l G := by
  intro ε hε
  have hbad : ∀ k, P {ω | ε ≤ edist (F k ω) (G ω)} ≤
      ∑ i : Fin n, P {ω | ε ≤ edist (F k ω i) (G ω i)} := by
    intro k
    have hsub : {ω | ε ≤ edist (F k ω) (G ω)} ⊆
        ⋃ i : Fin n, {ω | ε ≤ edist (F k ω i) (G ω i)} := by
      intro ω hω
      rw [Set.mem_iUnion]
      have hmem : ε ≤ Finset.univ.sup (fun i : Fin n ↦ edist (F k ω i) (G ω i)) := by
        simpa [edist_pi_def] using hω
      obtain ⟨i, -, hi⟩ := (Finset.le_sup_iff (by simpa using hε)).mp hmem
      exact ⟨i, hi⟩
    calc
      P {ω | ε ≤ edist (F k ω) (G ω)}
          ≤ P (⋃ i : Fin n, {ω | ε ≤ edist (F k ω i) (G ω i)}) := measure_mono hsub
      _ ≤ ∑ i : Fin n, P {ω | ε ≤ edist (F k ω i) (G ω i)} := measure_iUnion_fintype_le P _
  have hsum : Tendsto (fun k ↦ ∑ i : Fin n, P {ω | ε ≤ edist (F k ω i) (G ω i)}) l (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ (fun i _ ↦ h i ε hε)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) (fun k ↦ hbad k)

private lemma isExchangeable_fin_zero {E : Type*} [MeasurableSpace E] (Y : Fin 0 → Ω → E) :
    IsExchangeable Y P := by
  rw [isExchangeable_iff_forall_perm]
  intro π
  have hπ : ∀ i : Fin 0, π i = i := fun i ↦ Fin.elim0 i
  have hfun : (fun ω (i : Fin 0) ↦ Y (π i) ω) = (fun ω (i : Fin 0) ↦ Y i ω) := by
    funext ω i
    rw [hπ i]
  rw [hfun]
  have hmeas : Measurable (fun ω (i : Fin 0) ↦ Y i ω) := by
    rw [measurable_pi_iff]
    intro i
    exact Fin.elim0 i
  exact IdentDistrib.refl hmeas.aemeasurable

/-! ### Subdivision of disjoint equal-length intervals -/

private lemma unitInterval_dist_eq_sub {x y : I} (h : x ≤ y) : dist x y = (y : ℝ) - (x : ℝ) := by
  rw [Subtype.dist_eq, Real.dist_eq]
  have hxy : (x : ℝ) ≤ (y : ℝ) := h
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]

private lemma unitInterval_eq_add_of_dist_eq {x y : I} {h : ℝ} (hxy : x ≤ y)
    (hdist : dist x y = h) : (y : ℝ) = (x : ℝ) + h := by
  have := unitInterval_dist_eq_sub hxy
  linarith

private noncomputable def subdivPoint (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) (k : ℕ) (hk : k ≤ M + 1) : I :=
  ⟨(s : ℝ) + (k : ℝ) * (h / (M + 1 : ℝ)), by
    have hden : (0 : ℝ) < (M + 1 : ℝ) := by positivity
    have hδ_pos : 0 < h / (M + 1 : ℝ) := div_pos hpos hden
    have hδ_le : (k : ℝ) * (h / (M + 1 : ℝ)) ≤ h := by
      have hkR : (k : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hk
      have hMδ : ((M : ℝ) + 1) * (h / (M + 1 : ℝ)) = h := by
        field_simp
      nlinarith [hkR, hδ_pos, hMδ]
    refine ⟨?_, ?_⟩
    · exact add_nonneg (s.2.1) (mul_nonneg (Nat.cast_nonneg k) hδ_pos.le)
    · have ht_eq : (t : ℝ) = (s : ℝ) + h := unitInterval_eq_add_of_dist_eq hst.1 hst.2
      linarith [ht_eq, t.2.2, hδ_le]⟩

private noncomputable def pointAt (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) (k : Fin (M + 1)) : I :=
  subdivPoint s t h hst hpos M k.val (by omega)

private noncomputable def pieceStart (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) (l : Fin (M + 1)) : I :=
  pointAt s t h hst hpos M l

private noncomputable def pieceEnd (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) (l : Fin (M + 1)) : I :=
  subdivPoint s t h hst hpos M (l.val + 1) (by omega)

private noncomputable def shrunkenPoint (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) : I :=
  subdivPoint s t h hst hpos M M (Nat.le_succ M)

private lemma pieceStart_eq_pointAt (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) (l : Fin (M + 1)) :
    pieceStart s t h hst hpos M l = pointAt s t h hst hpos M l := rfl

private lemma pieceEnd_castSucc_eq_pointAt_succ (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) (l : Fin M) :
    pieceEnd s t h hst hpos M l.castSucc = pointAt s t h hst hpos M l.succ := by
  apply Subtype.ext
  simp [pieceEnd, pointAt, subdivPoint]

private lemma pieceStart_zero (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) : pieceStart s t h hst hpos M 0 = s := by
  apply Subtype.ext
  simp [pieceStart, pointAt, subdivPoint]

private lemma pointAt_last (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) :
    pointAt s t h hst hpos M (Fin.last M) = shrunkenPoint s t h hst hpos M := by
  apply Subtype.ext
  simp [pointAt, shrunkenPoint, subdivPoint]

private lemma pieceStart_real_val (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) (l : Fin (M + 1)) :
    (pieceStart s t h hst hpos M l : ℝ) = (s : ℝ) + (l.val : ℝ) * (h / (M + 1 : ℝ)) := by
  simp [pieceStart, pointAt, subdivPoint]

private lemma pieceEnd_real_val (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) (l : Fin (M + 1)) :
    (pieceEnd s t h hst hpos M l : ℝ) =
      (s : ℝ) + ((l.val + 1 : ℕ) : ℝ) * (h / (M + 1 : ℝ)) := by
  simp [pieceEnd, subdivPoint]

private lemma shrunkenPoint_real_val (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) :
    (shrunkenPoint s t h hst hpos M : ℝ) = (s : ℝ) + (M : ℝ) * (h / (M + 1 : ℝ)) := by
  simp [shrunkenPoint, subdivPoint]

private lemma pieceStart_le_pieceEnd (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) (l : Fin (M + 1)) :
    pieceStart s t h hst hpos M l ≤ pieceEnd s t h hst hpos M l := by
  have hden : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hδ_pos : 0 < h / (M + 1 : ℝ) := div_pos hpos hden
  change (pieceStart s t h hst hpos M l : ℝ) ≤ (pieceEnd s t h hst hpos M l : ℝ)
  rw [pieceStart_real_val, pieceEnd_real_val]
  have hl : (l.val : ℝ) ≤ ((l.val + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  nlinarith [hl, hδ_pos]

private lemma pieceEnd_sub_pieceStart (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) (l : Fin (M + 1)) :
    (pieceEnd s t h hst hpos M l : ℝ) - (pieceStart s t h hst hpos M l : ℝ) =
      h / (M + 1 : ℝ) := by
  rw [pieceStart_real_val, pieceEnd_real_val]
  push_cast
  ring

private lemma pieceStart_ge_s (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) (l : Fin (M + 1)) :
    (s : ℝ) ≤ (pieceStart s t h hst hpos M l : ℝ) := by
  have hden : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hδ_pos : 0 < h / (M + 1 : ℝ) := div_pos hpos hden
  rw [pieceStart_real_val]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le)

private lemma pieceEnd_le_t (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) (l : Fin (M + 1)) :
    (pieceEnd s t h hst hpos M l : ℝ) ≤ (t : ℝ) := by
  have hden : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hδ_pos : 0 < h / (M + 1 : ℝ) := div_pos hpos hden
  have hMδ : ((M : ℝ) + 1) * (h / (M + 1 : ℝ)) = h := by
    field_simp
  have hl : ((l.val + 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by
    exact_mod_cast (show l.val + 1 ≤ M + 1 by omega)
  have hmul : ((l.val + 1 : ℕ) : ℝ) * (h / (M + 1 : ℝ)) ≤ h := by
    nlinarith [hl, hδ_pos, hMδ]
  have ht_eq : (t : ℝ) = (s : ℝ) + h := unitInterval_eq_add_of_dist_eq hst.1 hst.2
  rw [pieceEnd_real_val]
  linarith

private lemma pieceEnd_le_pieceStart_of_lt (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) (M : ℕ) {l l' : Fin (M + 1)} (hll' : l < l') :
    (pieceEnd s t h hst hpos M l : ℝ) ≤ (pieceStart s t h hst hpos M l' : ℝ) := by
  have hden : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hδ_pos : 0 < h / (M + 1 : ℝ) := div_pos hpos hden
  change (pieceEnd s t h hst hpos M l : ℝ) ≤ (pieceStart s t h hst hpos M l' : ℝ)
  rw [pieceEnd_real_val, pieceStart_real_val]
  have hl : ((l.val + 1 : ℕ) : ℝ) ≤ (l'.val : ℝ) := by
    exact_mod_cast (show l.val + 1 ≤ l'.val by omega)
  nlinarith [hl, hδ_pos]

/-- If the increments over all disjoint equal-length intervals are contractable in every order, then
for every `M` the increments over the shortened intervals `(s_i, t_i - h/(M+1)]` are exchangeable.
-/
private lemma isExchangeable_shrunken_increments
    {d : ℕ} {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, Measurable (X t))
    {n : ℕ} (hn : 0 < n) {s t : Fin n → I} {h : ℝ} (hst : IsDisjointEqualLength s t h)
    (hpos : 0 < h)
    (hC : ∀ (n : ℕ) (s t : Fin n → I) (h : ℝ), IsDisjointEqualLength s t h →
      IsContractable (fun i ω ↦ X (t i) ω - X (s i) ω) P)
    (M : ℕ) :
    IsExchangeable (fun i ω ↦
      X (shrunkenPoint (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos M) ω - X (s i) ω) P := by
  classical
  let eL : Fin n × Fin (M + 1) ≃ Fin (n * (M + 1)) := finProdFinEquiv
  let eR : Fin n × Fin M ≃ Fin (n * M) := finProdFinEquiv
  let baseS : Fin (n * (M + 1)) → I := fun q ↦
    let p := eL.symm q
    pieceStart (s p.1) (t p.1) h ⟨hst.le p.1, hst.dist_eq p.1⟩ hpos M p.2
  let baseT : Fin (n * (M + 1)) → I := fun q ↦
    let p := eL.symm q
    pieceEnd (s p.1) (t p.1) h ⟨hst.le p.1, hst.dist_eq p.1⟩ hpos M p.2
  have hbase : IsDisjointEqualLength baseS baseT (h / (M + 1 : ℝ)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro q
      simp only [baseS, baseT]
      exact pieceStart_le_pieceEnd _ _ _ _ _ _ _
    · intro q
      have hle : baseS q ≤ baseT q := by
        simp only [baseS, baseT]
        exact pieceStart_le_pieceEnd _ _ _ _ _ _ _
      rw [unitInterval_dist_eq_sub hle]
      simp only [baseS, baseT]
      exact pieceEnd_sub_pieceStart _ _ _ _ _ _ _
    · intro q q' hne
      rw [Set.disjoint_left]
      intro x hx hx'
      have hx1 : (baseS q : ℝ) < (x : ℝ) := hx.1
      have hx2 : (x : ℝ) ≤ (baseT q : ℝ) := hx.2
      have hx1' : (baseS q' : ℝ) < (x : ℝ) := hx'.1
      have hx2' : (x : ℝ) ≤ (baseT q' : ℝ) := hx'.2
      let p := eL.symm q
      let p' := eL.symm q'
      have hpne : p ≠ p' := by
        intro hp
        apply hne
        simpa [p, p'] using congrArg eL hp
      by_cases hii : p.1 = p'.1
      · have h22 : p.2 ≠ p'.2 := by
          intro h2
          exact hpne (Prod.ext hii h2)
        rcases lt_or_gt_of_ne h22 with hlt | hgt
        · have hdisj := pieceEnd_le_pieceStart_of_lt (s p.1) (t p.1) h
            ⟨hst.le p.1, hst.dist_eq p.1⟩ hpos M hlt
          have hx2p : (x : ℝ) ≤ (pieceEnd (s p.1) (t p.1) h
              ⟨hst.le p.1, hst.dist_eq p.1⟩ hpos M p.2 : ℝ) := by
            simpa [baseT, p] using hx2
          have hx1'p : (pieceStart (s p.1) (t p.1) h
              ⟨hst.le p.1, hst.dist_eq p.1⟩ hpos M p'.2 : ℝ) < (x : ℝ) := by
            simpa [baseS, p, p', hii] using hx1'
          linarith
        · have hdisj := pieceEnd_le_pieceStart_of_lt (s p'.1) (t p'.1) h
            ⟨hst.le p'.1, hst.dist_eq p'.1⟩ hpos M hgt
          have hx2p' : (x : ℝ) ≤ (pieceEnd (s p'.1) (t p'.1) h
              ⟨hst.le p'.1, hst.dist_eq p'.1⟩ hpos M p'.2 : ℝ) := by
            simpa [baseT, p'] using hx2'
          have hx1p : (pieceStart (s p'.1) (t p'.1) h
              ⟨hst.le p'.1, hst.dist_eq p'.1⟩ hpos M p.2 : ℝ) < (x : ℝ) := by
            simpa [baseS, p, p', hii] using hx1
          linarith
      · have hx_orig : x ∈ Set.Ioc (s p.1) (t p.1) := by
          refine ⟨?_, ?_⟩
          · have hs := pieceStart_ge_s (s p.1) (t p.1) h
              ⟨hst.le p.1, hst.dist_eq p.1⟩ hpos M p.2
            dsimp [baseS] at hx1
            exact lt_of_le_of_lt hs hx1
          · have ht := pieceEnd_le_t (s p.1) (t p.1) h
              ⟨hst.le p.1, hst.dist_eq p.1⟩ hpos M p.2
            dsimp [baseT] at hx2
            exact le_trans hx2 ht
        have hx'_orig : x ∈ Set.Ioc (s p'.1) (t p'.1) := by
          refine ⟨?_, ?_⟩
          · have hs := pieceStart_ge_s (s p'.1) (t p'.1) h
              ⟨hst.le p'.1, hst.dist_eq p'.1⟩ hpos M p'.2
            dsimp [baseS] at hx1'
            exact lt_of_le_of_lt hs hx1'
          · have ht := pieceEnd_le_t (s p'.1) (t p'.1) h
              ⟨hst.le p'.1, hst.dist_eq p'.1⟩ hpos M p'.2
            dsimp [baseT] at hx2'
            exact le_trans hx2' ht
        exact Set.disjoint_left.mp (hst.pairwise_disjoint hii) hx_orig hx'_orig
  let Z : Fin (n * (M + 1)) → Ω → EuclideanSpace ℝ (Fin d) :=
    fun q ω ↦ X (baseT q) ω - X (baseS q) ω
  have hZm : ∀ q, Measurable (Z q) := fun q ↦ (hXm (baseT q)).sub (hXm (baseS q))
  have hZperm : ∀ e : Equiv.Perm (Fin (n * (M + 1))),
      IsContractable (fun j : Fin (n * (M + 1)) ↦ Z (e j)) P := by
    intro e
    let sPerm : Fin (n * (M + 1)) → I := fun j ↦ baseS (e j)
    let tPerm : Fin (n * (M + 1)) → I := fun j ↦ baseT (e j)
    have hPerm : IsDisjointEqualLength sPerm tPerm (h / (M + 1 : ℝ)) := by
      refine ⟨fun j ↦ hbase.le (e j), fun j ↦ hbase.dist_eq (e j), ?_⟩
      intro j j' hne
      exact hbase.pairwise_disjoint (fun he ↦ hne (e.injective he))
    simpa [sPerm, tPerm, Z] using
      hC (n * (M + 1)) sPerm tPerm (h / (M + 1 : ℝ)) hPerm
  have hRL : n * M < n * (M + 1) := by
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self M) hn
  let φ : Fin (n * M) → Fin (n * (M + 1)) := fun q ↦
    let p := eR.symm q
    eL (p.1, Fin.castLE (Nat.le_succ M) p.2)
  have hφ : Function.Injective φ := by
    intro q q' hq
    have hpair : (eR.symm q).1 = (eR.symm q').1 ∧
        Fin.castLE (Nat.le_succ M) (eR.symm q).2 = Fin.castLE (Nat.le_succ M) (eR.symm q').2 :=
      Prod.mk.inj (eL.injective hq)
    have h2 : (eR.symm q).2 = (eR.symm q').2 :=
      (Fin.strictMono_castLE (Nat.le_succ M)).injective hpair.2
    have hp : eR.symm q = eR.symm q' := Prod.ext hpair.1 h2
    simpa using congrArg eR hp
  have hWexch : IsExchangeable (fun (q : Fin (n * M)) (ω : Ω) ↦ Z (φ q) ω) P := by
    rw [isExchangeable_iff_forall_perm]
    intro π
    have hφπ : Function.Injective (fun q : Fin (n * M) ↦ φ (π q)) := hφ.comp π.injective
    have hdist := identDistrib_comp_of_isContractable_perm hZm hZperm hRL hφ
      (k' := fun q ↦ φ (π q)) hφπ
    exact hdist.symm
  let blockSums : (Fin (n * M) → EuclideanSpace ℝ (Fin d)) →
      (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun x i ↦ ∑ l : Fin M, x (eR (i, l))
  have hBlockMeas : Measurable blockSums := by
    rw [measurable_pi_iff]
    intro i
    exact Finset.measurable_fun_sum Finset.univ (fun l _ ↦ measurable_pi_apply (eR (i, l)))
  have hBlockExch : IsExchangeable (fun i ω ↦ blockSums (fun q ↦ Z (φ q) ω) i) P := by
    rw [isExchangeable_iff_forall_perm]
    intro π
    let eπ : Fin n × Fin M ≃ Fin n × Fin M := π.prodCongr (Equiv.refl (Fin M))
    let πL : Equiv.Perm (Fin (n * M)) := eR.symm.trans (eπ.trans eR)
    have hπL : ∀ (i : Fin n) (l : Fin M), πL (eR (i, l)) = eR (π i, l) := by
      intro i l
      simp [πL, eπ]
    have hWdist := (isExchangeable_iff_forall_perm.mp hWexch) πL
    have hcomp := hWdist.comp hBlockMeas
    have hleft : (blockSums ∘ fun ω q ↦ Z (φ (πL q)) ω) =
        fun ω i ↦ blockSums (fun q ↦ Z (φ q) ω) (π i) := by
      funext ω i
      simp only [Function.comp_apply, blockSums]
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [hπL i l]
    have hright : (blockSums ∘ fun ω q ↦ Z (φ q) ω) =
        fun ω i ↦ blockSums (fun q ↦ Z (φ q) ω) i := rfl
    rw [hleft, hright] at hcomp
    exact hcomp
  have hEq : (fun i ω ↦ blockSums (fun q ↦ Z (φ q) ω) i) =
      fun i ω ↦
        X (shrunkenPoint (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos M) ω - X (s i) ω := by
    funext i ω
    simp only [blockSums]
    let f : Fin (M + 1) → EuclideanSpace ℝ (Fin d) := fun k ↦
      X (pointAt (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos M k) ω
    have hsummand : ∀ l : Fin M, Z (φ (eR (i, l))) ω = f l.succ - f l.castSucc := by
      intro l
      have hφl : φ (eR (i, l)) = eL (i, Fin.castLE (Nat.le_succ M) l) := by
        dsimp only [φ]
        rw [Equiv.symm_apply_apply eR (i, l)]
      have hcast : Fin.castLE (Nat.le_succ M) l = l.castSucc := by
        ext
        rfl
      have hstart : baseS (eL (i, Fin.castLE (Nat.le_succ M) l)) =
          pointAt (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos M l.castSucc := by
        have hb : baseS (eL (i, Fin.castLE (Nat.le_succ M) l)) =
            pieceStart (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos M
              (Fin.castLE (Nat.le_succ M) l) := by
          dsimp only [baseS]
          rw [Equiv.symm_apply_apply eL (i, Fin.castLE (Nat.le_succ M) l)]
        rw [hb, hcast]
        rfl
      have hend : baseT (eL (i, Fin.castLE (Nat.le_succ M) l)) =
          pointAt (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos M l.succ := by
        have hb : baseT (eL (i, Fin.castLE (Nat.le_succ M) l)) =
            pieceEnd (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos M
              (Fin.castLE (Nat.le_succ M) l) := by
          dsimp only [baseT]
          rw [Equiv.symm_apply_apply eL (i, Fin.castLE (Nat.le_succ M) l)]
        rw [hb, hcast]
        exact pieceEnd_castSucc_eq_pointAt_succ (s i) (t i) h
          ⟨hst.le i, hst.dist_eq i⟩ hpos M l
      simp [Z, hφl, hstart, hend, f]
    simp_rw [hsummand]
    rw [sum_fin_sub_succ f]
    have hlast : pointAt (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos M (Fin.last M) =
        shrunkenPoint (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos M :=
      pointAt_last _ _ _ _ _ _
    have hzero : pointAt (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos M 0 = s i := by
      simpa [pieceStart_eq_pointAt] using
        pieceStart_zero (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos M
    simp [f, hlast, hzero]
  rwa [hEq] at hBlockExch

private lemma tendsto_shrunkenPoint (s t : I) (h : ℝ) (hst : s ≤ t ∧ dist s t = h)
    (hpos : 0 < h) :
    Tendsto (fun M : ℕ ↦ shrunkenPoint s t h hst hpos M) atTop (𝓝 t) := by
  have hval : ∀ M : ℕ, (shrunkenPoint s t h hst hpos M : ℝ) =
      (t : ℝ) - h * (1 / (M + 1 : ℝ)) := by
    intro M
    rw [shrunkenPoint_real_val]
    have ht_eq : (t : ℝ) = (s : ℝ) + h := unitInterval_eq_add_of_dist_eq hst.1 hst.2
    have hden : (M : ℝ) + 1 ≠ 0 := by positivity
    rw [ht_eq]
    field_simp [hden]
    ring
  have h1 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M + 1 : ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h2 : Tendsto (fun M : ℕ ↦ h * (1 / (M + 1 : ℝ))) atTop (𝓝 (h * 0)) :=
    tendsto_const_nhds.mul h1
  have hlim : Tendsto (fun M : ℕ ↦ (t : ℝ) - h * (1 / (M + 1 : ℝ))) atTop (𝓝 (t : ℝ)) := by
    simpa using tendsto_const_nhds.sub h2
  rw [tendsto_subtype_rng]
  simpa only [hval] using hlim

/-- Check of `HasContractableIncrements`, for a process on `[0, 1]` that is continuous in
probability: if the intervals can be numbered in any order, and not only in the order of time, then
contractable increments are exchangeable increments. -/
theorem hasExchangeableIncrements_iff_forall_isContractable [IsProbabilityMeasure P] {d : ℕ}
    {X : I → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ t, Measurable (X t)) (hX : IsContinuousInProbability X P) :
    HasExchangeableIncrements X P ↔ ∀ (n : ℕ) (s t : Fin n → I) (h : ℝ), IsDisjointEqualLength s t h →
      IsContractable (fun i ω ↦ X (t i) ω - X (s i) ω) P := by
  constructor
  · intro hEx n s t h hst
    exact isContractable_of_isExchangeable (hEx n s t h hst)
  · intro hC n s t h hst
    by_cases hn : n = 0
    · subst n
      exact isExchangeable_fin_zero _
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hnonneg : 0 ≤ h := by
        have hdist := hst.dist_eq ⟨0, hnpos⟩
        rw [← hdist]
        exact dist_nonneg
      rcases eq_or_lt_of_le hnonneg with h0 | hpos
      · have hh0 : h = 0 := h0.symm
        have hst_eq : ∀ i, s i = t i := by
          intro i
          have hd : dist (s i) (t i) = 0 := by rw [hst.dist_eq i, hh0]
          exact dist_eq_zero.mp hd
        have hzero : (fun i ω ↦ X (t i) ω - X (s i) ω) =
            fun i ω ↦ (0 : EuclideanSpace ℝ (Fin d)) := by
          funext i ω
          rw [← hst_eq i, sub_self]
        rw [hzero, isExchangeable_iff_forall_perm]
        intro π
        exact IdentDistrib.refl (measurable_const : Measurable fun _ : Ω ↦
          fun _ : Fin n ↦ (0 : EuclideanSpace ℝ (Fin d))).aemeasurable
      · let F : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d) := fun M ω i ↦
          X (shrunkenPoint (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos M) ω - X (s i) ω
        let G : Ω → Fin n → EuclideanSpace ℝ (Fin d) := fun ω i ↦ X (t i) ω - X (s i) ω
        have hExM : ∀ M, IsExchangeable (fun i ω ↦ F M ω i) P := by
          intro M
          simpa only [F] using isExchangeable_shrunken_increments hXm hnpos hst hpos hC M
        have hcoord : ∀ i : Fin n, TendstoInMeasure P (fun M ω ↦ F M ω i) atTop (fun ω ↦ G ω i) := by
          intro i
          have htend : Tendsto (fun M : ℕ ↦
              shrunkenPoint (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos M) atTop (𝓝 (t i)) :=
            tendsto_shrunkenPoint (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos
          have hcont : TendstoInMeasure P
              (fun M ω ↦ X (shrunkenPoint (s i) (t i) h ⟨hst.le i, hst.dist_eq i⟩ hpos M) ω)
              atTop (fun ω ↦ X (t i) ω) :=
            (hX (t i)).comp htend
          intro ε hε
          have h := hcont ε hε
          simpa only [F, G, edist_sub_right] using h
        have hFtend : TendstoInMeasure P F atTop G :=
          tendstoInMeasure_fin_pi hcoord
        have hFm : ∀ M, AEMeasurable (F M) P := by
          intro M
          refine (measurable_pi_iff.mpr ?_).aemeasurable
          intro i
          exact (hXm _).sub (hXm (s i))
        have hFdist : TendstoInDistribution F atTop G (fun _ ↦ P) P :=
          hFtend.tendstoInDistribution hFm
        rw [isExchangeable_iff_forall_perm]
        intro π
        let Fπ : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d) := fun M ω i ↦ F M ω (π i)
        let Gπ : Ω → Fin n → EuclideanSpace ℝ (Fin d) := fun ω i ↦ G ω (π i)
        have hperm_meas : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
            fun i : Fin n ↦ x (π i)) := by
          rw [measurable_pi_iff]
          intro i
          exact measurable_pi_apply (π i)
        have hFπm : ∀ M, AEMeasurable (Fπ M) P := by
          intro M
          simpa only [Fπ, Function.comp_def] using hperm_meas.comp_aemeasurable (hFm M)
        have hFπtend : TendstoInMeasure P Fπ atTop Gπ := by
          refine tendstoInMeasure_fin_pi ?_
          intro i
          exact hcoord (π i)
        have hFπdist : TendstoInDistribution Fπ atTop Gπ (fun _ ↦ P) P :=
          hFπtend.tendstoInDistribution hFπm
        have hseq : ∀ M, (⟨P.map (Fπ M), inferInstance⟩ :
              ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d))) =
            ⟨P.map (F M), inferInstance⟩ := by
          intro M
          have h := (isExchangeable_iff_forall_perm.mp (hExM M)) π
          exact Subtype.ext h.map_eq
        have hseq_fun : (fun M : ℕ ↦ (⟨P.map (Fπ M), inferInstance⟩ :
              ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d)))) =
            fun M : ℕ ↦ ⟨P.map (F M), inferInstance⟩ := funext hseq
        have htarget_eq : (⟨P.map Gπ, inferInstance⟩ :
              ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d))) =
            ⟨P.map G, inferInstance⟩ := by
          have hFπt : Tendsto (fun M : ℕ ↦ (⟨P.map (F M), inferInstance⟩ :
                ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d)))) atTop
              (@nhds (ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d)))
                ProbabilityMeasure.instTopologicalSpace
                (⟨P.map Gπ, inferInstance⟩ : ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d)))) := by
            rw [← hseq_fun]
            exact hFπdist.tendsto
          exact tendsto_nhds_unique (X := ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d)))
            hFπt hFdist.tendsto
        have hGπm : AEMeasurable Gπ P := by
          refine (measurable_pi_iff.mpr ?_).aemeasurable
          intro i
          exact (hXm (t (π i))).sub (hXm (s (π i)))
        have hGm : AEMeasurable G P := by
          refine (measurable_pi_iff.mpr ?_).aemeasurable
          intro i
          exact (hXm (t i)).sub (hXm (s i))
        exact ⟨hGπm, hGm, congrArg Subtype.val htarget_eq⟩

end Kallenberg.Internal.Exchangeability
