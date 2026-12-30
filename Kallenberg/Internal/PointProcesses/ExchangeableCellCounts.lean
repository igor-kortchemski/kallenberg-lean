/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.CellPermutation
public import Mathlib.Analysis.SpecialFunctions.Choose

/-! # ExchangeableCellCounts

Exchangeable families of cell counts: the void-probability identity for exchangeable variables and
identical distribution of counts under a permutation of equal-mass cells. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval Asymptotics

namespace Kallenberg.Internal.PointProcesses

private lemma exists_perm_maps_finset {N : ℕ} {T T' : Finset (Fin N)} (hcard : T.card = T'.card) :
    ∃ e : Equiv.Perm (Fin N), ∀ i, i ∈ T ↔ e i ∈ T' := by
  classical
  let s : Set (Fin N) := (T : Set (Fin N))
  let t : Set (Fin N) := (T' : Set (Fin N))
  have hcard_s : Fintype.card s = Fintype.card t := by
    simpa [s, t] using hcard
  have hcard_c : Fintype.card (sᶜ : Set (Fin N)) = Fintype.card (tᶜ : Set (Fin N)) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, hcard_s]
  let e0 : s ≃ t := Fintype.equivOfCardEq hcard_s
  let e1 : (sᶜ : Set (Fin N)) ≃ (tᶜ : Set (Fin N)) := Fintype.equivOfCardEq hcard_c
  let e : Equiv.Perm (Fin N) :=
    (Equiv.Set.sumCompl s).symm.trans ((e0.sumCongr e1).trans (Equiv.Set.sumCompl t))
  refine ⟨e, ?_⟩
  intro i
  by_cases hi : i ∈ T
  · have his : i ∈ s := hi
    have he : e i = (e0 ⟨i, his⟩).1 := by
      simp [e, Equiv.Set.sumCompl_symm_apply_of_mem his]
    rw [he]
    have hmem : (e0 ⟨i, his⟩).1 ∈ t := (e0 ⟨i, his⟩).2
    constructor
    · intro _; exact hmem
    · intro _; exact hi
  · have his : i ∉ s := hi
    have he : e i = (e1 ⟨i, his⟩).1 := by
      simp [e, Equiv.Set.sumCompl_symm_apply_of_notMem his]
    rw [he]
    have hnot : (e1 ⟨i, his⟩).1 ∉ t := (e1 ⟨i, his⟩).2
    constructor
    · intro h; exact absurd h hi
    · intro h; exact absurd h hnot

private lemma sum_comp_equiv_eq {N : ℕ} (e : Equiv.Perm (Fin N)) (f : Fin N → ℝ≥0∞) :
    (∑ i : Fin N, f (e i)) = ∑ i : Fin N, f i := by
  exact Finset.sum_equiv e (by simp) (by intro i _; rfl)

/-- For an exchangeable family of nonnegative variables, the probability that the support avoids a
set of coordinates, has a given size, and has a given sum is proportional to the number of available
coordinates. -/
lemma exchangeable_counts_void_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {X : Ω → Fin N → ℝ≥0∞}
    (hXm : Measurable X)
    (hexch : ∀ e : Equiv.Perm (Fin N), IdentDistrib X (fun ω i => X ω (e i)) P P)
    (A : Finset (Fin N)) (l : ℕ) {B : Set ℝ≥0∞} (hB : MeasurableSet B) :
    P {ω | Disjoint (Finset.univ.filter fun i => X ω i ≠ 0) A ∧
        (Finset.univ.filter fun i => X ω i ≠ 0).card = l ∧ (∑ i, X ω i) ∈ B}
      * (N.choose l : ℝ≥0∞) =
    ((N - A.card).choose l : ℝ≥0∞) *
      P {ω | (Finset.univ.filter fun i => X ω i ≠ 0).card = l ∧ (∑ i, X ω i) ∈ B} := by
  classical
  let O : Ω → Finset (Fin N) := fun ω => Finset.univ.filter fun i => X ω i ≠ 0
  let Y : Ω → ℝ≥0∞ := fun ω => ∑ i, X ω i
  let E : Finset (Fin N) → Set Ω := fun T => {ω | O ω = T ∧ Y ω ∈ B}
  have hOmeas : ∀ i, Measurable fun ω => X ω i := fun i =>
    (measurable_pi_iff.mp hXm) i
  have hYm : Measurable Y := Finset.measurable_sum _ fun i _ => hOmeas i
  let chi : Finset (Fin N) → Fin N → ℝ≥0∞ := fun T i => if i ∈ T then 1 else 0
  let Z : Ω → Fin N → ℝ≥0∞ := fun ω i => if X ω i = 0 then 0 else 1
  have hZm : Measurable Z := by
    refine measurable_pi_iff.mpr fun i => ?_
    exact Measurable.ite (measurableSet_eq_fun (hOmeas i) measurable_const)
      measurable_const measurable_const
  have hZeq : ∀ T, {ω | Z ω = chi T} = {ω | O ω = T} := by
    intro T
    ext ω
    have hfun : Z ω = chi T ↔ ∀ i, (X ω i ≠ 0 ↔ i ∈ T) := by
      simp only [funext_iff, Z, chi]
      constructor
      · intro h i
        have hi := h i
        by_cases hz : X ω i = 0 <;> by_cases hiT : i ∈ T <;> simp [hz, hiT] at hi ⊢
      · intro h i
        have hi := h i
        by_cases hz : X ω i = 0 <;> by_cases hiT : i ∈ T <;> simp [hz, hiT] at hi ⊢
    have hOeq : O ω = T ↔ ∀ i, (X ω i ≠ 0 ↔ i ∈ T) := by
      simp only [O, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Set.mem_ofPred_eq]
    rw [hfun, hOeq]
  let Φ : (Fin N → ℝ≥0∞) → (Fin N → ℝ≥0∞) × ℝ≥0∞ :=
    fun x => (fun i => if x i = 0 then 0 else 1, ∑ i, x i)
  have hΦm : Measurable Φ := by
    refine Measurable.prodMk ?_ ?_
    · refine measurable_pi_iff.mpr fun i => ?_
      exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
        measurable_const measurable_const
    · exact Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hSmeas : ∀ T : Finset (Fin N), MeasurableSet {p : (Fin N → ℝ≥0∞) × ℝ≥0∞ | p.1 = chi T ∧ p.2 ∈ B} := by
    intro T
    have h1 : MeasurableSet {p : (Fin N → ℝ≥0∞) × ℝ≥0∞ | p.1 = chi T} := by
      have heq : {p : (Fin N → ℝ≥0∞) × ℝ≥0∞ | p.1 = chi T} =
          ⋂ i : Fin N, {p : (Fin N → ℝ≥0∞) × ℝ≥0∞ | p.1 i = chi T i} := by
        ext p
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, funext_iff]
      rw [heq]
      refine MeasurableSet.iInter fun i => ?_
      exact measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const
    exact h1.inter (measurable_snd hB)
  have hperm_inv : ∀ (e : Equiv.Perm (Fin N)) (T : Finset (Fin N)),
      P (E T) = P (E (T.map e.toEmbedding)) := by
    intro e T
    let Xe : Ω → Fin N → ℝ≥0∞ := fun ω i => X ω (e i)
    have hId : IdentDistrib (fun ω => Φ (X ω)) (fun ω => Φ (Xe ω)) P P :=
      (hexch e).comp hΦm
    let S : Set ((Fin N → ℝ≥0∞) × ℝ≥0∞) := {p | p.1 = chi T ∧ p.2 ∈ B}
    have hpre1 : (fun ω => Φ (X ω)) ⁻¹' S = E T := by
      ext ω
      have hmem := congrArg (fun s : Set Ω => ω ∈ s) (hZeq T)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, E, Φ] at hmem ⊢
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hmem.mp (by simpa [Z] using h1), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by simpa [Z] using hmem.mpr h1, h2⟩
    have hpre2 : (fun ω => Φ (Xe ω)) ⁻¹' S = E (T.map e.toEmbedding) := by
      ext ω
      change (((fun i : Fin N => if X ω (e i) = 0 then (0 : ℝ≥0∞) else 1) = chi T) ∧
          (∑ i : Fin N, X ω (e i)) ∈ B) ↔ (O ω = T.map e.toEmbedding ∧ Y ω ∈ B)
      have hsum : (∑ i : Fin N, X ω (e i)) = ∑ i : Fin N, X ω i :=
        sum_comp_equiv_eq e (fun i => X ω i)
      have hZiff : (∀ i : Fin N, (if X ω (e i) = 0 then (0 : ℝ≥0∞) else 1) = if i ∈ T then 1 else 0) ↔
          O ω = T.map e.toEmbedding := by
        rw [Finset.ext_iff]
        constructor
        · intro h j
          have hj := h (e.symm j)
          have hmem_j : X ω j ≠ 0 ↔ e.symm j ∈ T := by
            by_cases hz : X ω j = 0 <;> by_cases hiT : e.symm j ∈ T <;>
              simp [Equiv.apply_symm_apply, hz, hiT] at hj ⊢
          simp only [O, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hx
            refine ⟨e.symm j, ?_, by simp⟩
            exact hmem_j.mp hx
          · rintro ⟨a, ha, hEq⟩
            have ha' : e.symm j ∈ T := by rw [← hEq]; simpa using ha
            exact hmem_j.mpr ha'
        · intro h i
          have hmem := h (e i)
          simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have hmem_i : e i ∈ T.map e.toEmbedding ↔ i ∈ T := by
            simp only [Finset.mem_map]
            constructor
            · rintro ⟨a, ha, hEq⟩
              rwa [e.injective hEq] at ha
            · intro hi
              exact ⟨i, hi, rfl⟩
          by_cases hz : X ω (e i) = 0
          · have hnot : i ∉ T := by
              have h1 : ¬ (X ω (e i) ≠ 0) := by simp [hz]
              have h2 : ¬ (e i ∈ T.map e.toEmbedding) := fun hm => h1 (hmem.mpr hm)
              exact fun hi => h2 (hmem_i.mpr hi)
            simp [hz, hnot]
          · have hmemT : i ∈ T := hmem_i.mp (hmem.mp (by simpa using hz))
            simp [hz, hmemT]
      have hfuniff : ((fun i : Fin N => if X ω (e i) = 0 then (0 : ℝ≥0∞) else 1) = chi T) ↔
          ∀ i : Fin N, (if X ω (e i) = 0 then (0 : ℝ≥0∞) else 1) = if i ∈ T then 1 else 0 := by
        simp only [funext_iff, chi]
      rw [hfuniff, hZiff]
      have hY : Y ω = ∑ i : Fin N, X ω (e i) := by dsimp [Y]; rw [hsum]
      rw [hY]
    rw [← hpre1, hId.measure_mem_eq (hSmeas T), hpre2]
  have hEmeas : ∀ T, MeasurableSet (E T) := by
    intro T
    have hpre : E T = Z ⁻¹' {z : Fin N → ℝ≥0∞ | z = chi T} ∩ Y ⁻¹' B := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, E]
      have hmem := congrArg (fun s : Set Ω => ω ∈ s) (hZeq T)
      simp only [Set.mem_ofPred_eq] at hmem
      constructor
      · rintro ⟨hO, hY⟩
        exact ⟨hmem.mpr hO, hY⟩
      · rintro ⟨hZ, hY⟩
        exact ⟨hmem.mp hZ, hY⟩
    rw [hpre]
    have hconstmeas : MeasurableSet {z : Fin N → ℝ≥0∞ | z = chi T} := by
      have heq : {z : Fin N → ℝ≥0∞ | z = chi T} = ⋂ i : Fin N, {z | z i = chi T i} := by
        ext z; simp [funext_iff]
      rw [heq]
      exact MeasurableSet.iInter fun i =>
        measurableSet_eq_fun (measurable_pi_apply i) measurable_const
    exact (hZm hconstmeas).inter (hYm hB)
  let F : Finset (Finset (Fin N)) := Finset.powersetCard l Finset.univ
  let Fsub : Finset (Finset (Fin N)) := Finset.powersetCard l (Finset.univ \ A)
  have hFmem : ∀ T, T ∈ F ↔ T.card = l := by
    intro T; simp [F]
  have hFsubmem : ∀ T, T ∈ Fsub ↔ Disjoint T A ∧ T.card = l := by
    intro T
    simp [Fsub, Finset.disjoint_left, Finset.subset_iff, and_comm]
  have hFcard : F.card = N.choose l := by
    simp [F, Finset.card_powersetCard]
  have hFsubcard : Fsub.card = (N - A.card).choose l := by
    rw [Finset.card_powersetCard]
    congr 1
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  let q : ℝ≥0∞ := if h : F.Nonempty then P (E h.choose) else 0
  have hQconst : ∀ T ∈ F, P (E T) = q := by
    intro T hT
    by_cases hF : F.Nonempty
    · have hq : q = P (E hF.choose) := by dsimp [q]; rw [dite_eq_left hF]
      rw [hq]
      let T0 := hF.choose
      have hT0 : T0 ∈ F := hF.choose_spec
      have hcard0 : T0.card = l := (hFmem T0).mp hT0
      have hcardT : T.card = l := (hFmem T).mp hT
      have hcard_eq : T0.card = T.card := hcard0.trans hcardT.symm
      obtain ⟨e, he⟩ := exists_perm_maps_finset (T := T0) (T' := T) hcard_eq
      have hmap : T0.map e.toEmbedding = T := by
        ext j
        simp only [Finset.mem_map]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact (he i).mp hi
        · intro hj
          refine ⟨e.symm j, ?_, by simp⟩
          have := (he (e.symm j)).mpr (by simpa using hj)
          simpa using this
      rw [← hmap]
      exact (hperm_inv e T0).symm
    · have hq0 : q = 0 := by dsimp [q]; rw [dite_eq_right hF]
      rw [hq0]
      have hempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
      have hmem0 : T ∈ (∅ : Finset (Finset (Fin N))) := by rw [← hempty]; exact hT
      simp at hmem0
  have hunion1 : {ω | (O ω).card = l ∧ Y ω ∈ B} = ⋃ T ∈ F, E T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, E]
    constructor
    · rintro ⟨hcard, hY⟩
      exact ⟨O ω, (hFmem (O ω)).mpr hcard, rfl, hY⟩
    · rintro ⟨T, hT, hO, hY⟩
      rw [hO]
      exact ⟨(hFmem T).mp hT, hY⟩
  have hunion2 : {ω | Disjoint (O ω) A ∧ (O ω).card = l ∧ Y ω ∈ B} =
      ⋃ T ∈ Fsub, E T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, E]
    constructor
    · rintro ⟨hdisj, hcard, hY⟩
      exact ⟨O ω, (hFsubmem (O ω)).mpr ⟨hdisj, hcard⟩, rfl, hY⟩
    · rintro ⟨T, hT, hO, hY⟩
      rw [hO]
      exact ⟨((hFsubmem T).mp hT).1, ((hFsubmem T).mp hT).2, hY⟩
  have hdisjFamily : Set.PairwiseDisjoint (F : Set (Finset (Fin N))) E := by
    intro T1 _ T2 _ hne
    change Disjoint (E T1) (E T2)
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hsumF : P {ω | (O ω).card = l ∧ Y ω ∈ B} = (F.card : ℝ≥0∞) * q := by
    rw [hunion1, measure_biUnion_finset (s := F) (f := E) hdisjFamily (fun T _ => hEmeas T)]
    rw [Finset.sum_congr rfl hQconst, Finset.sum_const, nsmul_eq_mul]
  have hsub : Fsub ⊆ F := by
    intro U hU
    rw [hFsubmem] at hU
    rw [hFmem]
    exact hU.2
  have hsumFsub : P {ω | Disjoint (O ω) A ∧ (O ω).card = l ∧ Y ω ∈ B} =
      (Fsub.card : ℝ≥0∞) * q := by
    rw [hunion2]
    rw [measure_biUnion_finset (s := Fsub) (f := E)
      (fun T1 h1 T2 h2 hne => hdisjFamily (hsub h1) (hsub h2) hne)
      (fun T _ => hEmeas T)]
    rw [Finset.sum_congr rfl (fun T hT => hQconst T (hsub hT)), Finset.sum_const, nsmul_eq_mul]
  rw [hsumF, hsumFsub, hFcard, hFsubcard]
  ring

private lemma tendsto_nat_mul_atTop {c : ℕ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c * n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun n hn => ?_⟩
  exact hn.trans (Nat.le_mul_of_pos_left n hc)

/-- The ratio `((N0 - A0) * n).choose k / (N0 * n).choose k` tends to `(1 - A0 / N0) ^ k`. -/
lemma tendsto_choose_ratio (k N0 A0 : ℕ) (hN0 : 0 < N0) (hA0 : A0 ≤ N0) :
    Tendsto (fun n : ℕ => (((N0 - A0) * n).choose k : ℝ) / ((N0 * n).choose k)) atTop
      (𝓝 ((1 - (A0 : ℝ) / N0) ^ k)) := by
  have hN0ne : (N0 : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  by_cases hcase : A0 = N0
  · rw [hcase, Nat.sub_self]
    by_cases hk : k = 0
    · subst hk
      have hfun : (fun n : ℕ => ((0 * n).choose 0 : ℝ) / ((N0 * n).choose 0)) = fun _ => 1 := by
        funext n; simp
      rw [hfun]
      have h1 : (1 - (N0 : ℝ) / N0) ^ 0 = 1 := pow_zero _
      rw [h1]
      exact tendsto_const_nhds
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have heq : (fun n : ℕ => ((0 * n).choose k : ℝ) / ((N0 * n).choose k)) =ᶠ[atTop]
          fun _ => 0 := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hnum : (0 * n).choose k = 0 := by
          rw [zero_mul]
          exact Nat.choose_eq_zero_of_lt hkpos
        rw [hnum]
        simp
      have hlim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
          (𝓝 ((1 - (N0 : ℝ) / N0) ^ k)) := by
        have hbase : 1 - (N0 : ℝ) / N0 = 0 := by rw [div_self hN0ne, sub_self]
        rw [hbase, zero_pow hk]
        exact tendsto_const_nhds
      exact hlim.congr' heq.symm
  · have hlt : A0 < N0 := lt_of_le_of_ne hA0 hcase
    have hcpos : 0 < N0 - A0 := Nat.sub_pos_of_lt hlt
    have hK1 : Tendsto (fun n : ℕ => N0 * n) atTop atTop := tendsto_nat_mul_atTop hN0
    have hK2 : Tendsto (fun n : ℕ => (N0 - A0) * n) atTop atTop :=
      tendsto_nat_mul_atTop hcpos
    have heq1 : (fun n : ℕ => ((N0 * n).choose k : ℝ)) ~[atTop]
        (fun n : ℕ => (((N0 : ℝ) * n) ^ k / k.factorial)) := by
      have h := (isEquivalent_choose k).comp_tendsto hK1
      simpa [Function.comp_def, Nat.cast_mul] using h
    have heq2 : (fun n : ℕ => (((N0 - A0) * n).choose k : ℝ)) ~[atTop]
        (fun n : ℕ => ((((N0 - A0 : ℕ) : ℝ) * n) ^ k / k.factorial)) := by
      have h := (isEquivalent_choose k).comp_tendsto hK2
      simpa [Function.comp_def, Nat.cast_mul] using h
    have heq := heq2.div heq1
    have hg : (fun n : ℕ => (((((N0 - A0 : ℕ) : ℝ) * n) ^ k / k.factorial) /
          (((N0 : ℝ) * n) ^ k / k.factorial))) =ᶠ[atTop]
        fun _ => (((N0 - A0 : ℕ) : ℝ) / (N0 : ℝ)) ^ k := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hfact : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hratio : (((N0 - A0 : ℕ) : ℝ) * n) / ((N0 : ℝ) * n) = ((N0 - A0 : ℕ) : ℝ) / N0 := by
        field_simp
      calc (((((N0 - A0 : ℕ) : ℝ) * n) ^ k / k.factorial) /
            (((N0 : ℝ) * n) ^ k / k.factorial))
          = (((N0 - A0 : ℕ) : ℝ) * n) ^ k / ((N0 : ℝ) * n) ^ k := by
              field_simp [hfact]
        _ = ((((N0 - A0 : ℕ) : ℝ) * n) / ((N0 : ℝ) * n)) ^ k := by rw [div_pow]
        _ = (((N0 - A0 : ℕ) : ℝ) / N0) ^ k := by rw [hratio]
    have hlim : Tendsto (fun n : ℕ => (((((N0 - A0 : ℕ) : ℝ) * n) ^ k / k.factorial) /
          (((N0 : ℝ) * n) ^ k / k.factorial))) atTop
        (𝓝 ((1 - (A0 : ℝ) / N0) ^ k)) := by
      have hlim0 : Tendsto (fun _ : ℕ => (((N0 - A0 : ℕ) : ℝ) / (N0 : ℝ)) ^ k) atTop
          (𝓝 ((1 - (A0 : ℝ) / N0) ^ k)) := by
        have hbase : ((N0 - A0 : ℕ) : ℝ) / (N0 : ℝ) = 1 - (A0 : ℝ) / N0 := by
          rw [Nat.cast_sub hA0]
          field_simp
        rw [hbase]
        exact tendsto_const_nhds
      exact hlim0.congr' hg.symm
    exact (heq.tendsto_nhds_iff).mpr hlim

/-- For a symmetric point process and a permutation of equal-mass cells, the cell-count vectors are
identically distributed. -/
lemma identDistrib_cellCounts_perm {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] {ξ : Ω → Measure S} {μ : Measure S}
    [NullSingletonClass μ] (hμ : μ ≠ 0) (hξ : IsPointProcess ξ P)
    (hsym : IsSymmetricUnder ξ μ P)
    {N : ℕ} [NeZero N] {C : Fin N → Set S} (hCm : ∀ i, MeasurableSet (C i))
    (hCdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hCpos : 0 < μ (C 0)) (hCfin : μ (C 0) < ∞) (hCμ : ∀ i, μ (C i) = μ (C 0))
    (perm : Equiv.Perm (Fin N)) :
    IdentDistrib (fun ω (i : Fin N) => ξ ω (C i))
      (fun ω (i : Fin N) => ξ ω (C (perm i))) P P := by
  obtain ⟨f, hfmp, hfmap, hfout⟩ :=
    exists_measurePreserving_perm_cells hCm hCdisj hCpos hCfin hCμ perm.symm
  have hmap : IdentDistrib (fun ω => (ξ ω).map f) ξ P P := hsym f hfmp
  let G : Measure S → (Fin N → ℝ≥0∞) := fun ν i => ν (C i)
  have hGm : Measurable G := measurable_pi_iff.2 fun i => Measure.measurable_coe (hCm i)
  have hcomp := hmap.comp hGm
  have hae_i : ∀ i : Fin N, ∀ᵐ ω ∂P,
      (ξ ω).map f (C i) = ξ ω (C (perm i)) := by
    intro i
    have hpre : ∀ ω, (ξ ω).map f (C i) = ξ ω (f ⁻¹' (C i)) :=
      fun ω => Measure.map_apply hfmp.measurable (hCm i)
    filter_upwards [ae_apply_preimage_eq_of_perm_cells hμ hξ hsym hCm hCdisj hfmp hfmap hfout i]
      with ω hω
    rw [hpre ω, hω]
    simp
  have hae_vec : (fun ω (i : Fin N) => (ξ ω).map f (C i)) =ᵐ[P]
      (fun ω (i : Fin N) => ξ ω (C (perm i))) := by
    have h := ae_all_iff.2 hae_i
    filter_upwards [h] with ω hω
    funext i
    exact hω i
  have hmeas_first : Measurable fun ω (i : Fin N) => (ξ ω).map f (C i) :=
    measurable_pi_iff.2 fun i => (Measure.measurable_coe (hCm i)).comp
      ((Measure.measurable_map f hfmp.measurable).comp hξ.measurable)
  have hId1 : IdentDistrib (fun ω (i : Fin N) => (ξ ω).map f (C i))
      (fun ω (i : Fin N) => ξ ω (C (perm i))) P P :=
    IdentDistrib.of_ae_eq hmeas_first.aemeasurable hae_vec
  exact (hId1.symm.trans hcomp).symm

end Kallenberg.Internal.PointProcesses
