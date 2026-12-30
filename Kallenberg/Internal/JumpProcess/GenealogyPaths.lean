/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.JumpProcess.GenealogyLaw
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Fintype.BigOperators

/-! # Auxiliary results

Deterministic facts and paths of the genealogical tree ([kallenberg2021] 13.16 (iii)).

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.BinarySplitting`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-! ### Deterministic facts about shifted trees -/

/-- The life length at the root of a shifted tree. -/
private lemma treeLife_treeShift_nil (s : ℝ≥0) (v : List Bool) (T : Tree) :
    treeLife (treeShift s v T) [] =
      birthTime (treeLife T) v + treeLife T v - (s : ℝ) := by
  rw [treeLife, treeShift_nil]
  rfl

/-- The life length of a nonempty word in a shifted tree. -/
private lemma treeLife_treeShift_cons (s : ℝ≥0) (v : List Bool) (T : Tree) (b : Bool)
    (w : List Bool) :
    treeLife (treeShift s v T) (b :: w) = treeLife T (v ++ (b :: w)) := by
  rw [treeLife, treeShift_cons]
  rfl

/-- The splitting flag at the root of a shifted tree. -/
private lemma treeSplit_treeShift_nil (s : ℝ≥0) (v : List Bool) (T : Tree) :
    treeSplit (treeShift s v T) [] = treeSplit T v := by
  rw [treeSplit, treeShift_nil]
  rfl

/-- The splitting flag of a nonempty word in a shifted tree. -/
private lemma treeSplit_treeShift_cons (s : ℝ≥0) (v : List Bool) (T : Tree) (b : Bool)
    (w : List Bool) :
    treeSplit (treeShift s v T) (b :: w) = treeSplit T (v ++ (b :: w)) := by
  rw [treeSplit, treeShift_cons]
  rfl

/-- The birth time of a nonempty word in a shifted tree. -/
private lemma birthTime_treeShift_cons (s : ℝ≥0) (v : List Bool) (T : Tree) (b : Bool)
    (w : List Bool) :
    birthTime (treeLife (treeShift s v T)) (b :: w) =
      birthTime (treeLife T) (v ++ (b :: w)) - (s : ℝ) := by
  rw [birthTime_cons, birthTime_append (treeLife T) v (b :: w)]
  have hshift : (fun x => treeLife (treeShift s v T) (b :: x)) =
      fun x => treeLife T (v ++ (b :: x)) := by
    funext x
    exact treeLife_treeShift_cons s v T b x
  rw [hshift]
  have hbt : birthTime (fun x => treeLife T (v ++ (b :: x))) w =
      ∑ k ∈ Finset.range w.length, treeLife T (v ++ (b :: w.take k)) := rfl
  rw [hbt, List.length_cons, Finset.sum_range_succ']
  simp [List.take_succ_cons, treeLife_treeShift_nil]
  ring

/-- The sum of the birth time and the life length of a word in a shifted tree. -/
private lemma birthTime_treeShift_add (s : ℝ≥0) (v : List Bool) (T : Tree) (w : List Bool) :
    birthTime (treeLife (treeShift s v T)) w + treeLife (treeShift s v T) w =
      birthTime (treeLife T) (v ++ w) + treeLife T (v ++ w) - (s : ℝ) := by
  cases w with
  | nil =>
      simp [treeLife_treeShift_nil, birthTime_nil]
  | cons b w0 =>
      rw [birthTime_treeShift_cons, treeLife_treeShift_cons]
      ring

/-- The prefix-splitting condition after appending a word. -/
private lemma prefixSplit_append_iff {T : Tree} (v w : List Bool) :
    (∀ k < (v ++ w).length, treeSplit T ((v ++ w).take k) = true) ↔
      (∀ k < v.length, treeSplit T (v.take k) = true) ∧
      (∀ j < w.length, treeSplit T (v ++ w.take j) = true) := by
  constructor
  · intro h
    constructor
    · intro k hk
      have hk' : k < (v ++ w).length := lt_of_lt_of_le hk (by simp)
      simpa [List.take_append_of_le_length (le_of_lt hk)] using h k hk'
    · intro j hj
      have hj' : v.length + j < (v ++ w).length := by simp [hj]
      have htake : (v ++ w).take (v.length + j) = v ++ w.take j := by
        rw [List.take_append]
        have htakev : List.take (v.length + j) v = v :=
          List.take_of_length_le (by omega)
        simp [htakev]
      simpa [htake] using h (v.length + j) hj'
  · rintro ⟨hv, hw⟩ k hk
    by_cases hk' : k < v.length
    · rw [List.take_append_of_le_length (le_of_lt hk')]
      exact hv k hk'
    · have hkge : v.length ≤ k := le_of_not_gt hk'
      have hklen : k - v.length < w.length := by
        have : k < v.length + w.length := by simpa [List.length_append] using hk
        omega
      have htake : (v ++ w).take k = v ++ w.take (k - v.length) := by
        rw [List.take_append]
        have htakev : List.take k v = v := List.take_of_length_le hkge
        simp [htakev]
      rw [htake]
      exact hw (k - v.length) hklen

/-- The prefix-splitting condition in a shifted tree at a nonempty word. -/
private lemma prefixSplit_treeShift_cons (s : ℝ≥0) (v : List Bool) (T : Tree) (b : Bool)
    (w : List Bool) :
    (∀ k < (b :: w).length, treeSplit (treeShift s v T) ((b :: w).take k) = true) ↔
      ∀ j < (b :: w).length, treeSplit T (v ++ (b :: w).take j) = true := by
  constructor <;> intro h j hj
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa [treeSplit_treeShift_nil] using h 0 (by simp)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have := h (k + 1) hj
      simpa [treeSplit_treeShift_cons, List.take_succ_cons] using this
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa [treeSplit_treeShift_nil] using h 0 (by simp)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have := h (k + 1) hj
      simpa [treeSplit_treeShift_cons, List.take_succ_cons] using this

/-- The alive set of a shifted tree at time `h` describes the descendants at time `s + h`
of an individual `v` alive at time `s`. -/
lemma mem_aliveAt_append_iff {T : Tree} (hT : ∀ u, 0 < treeLife T u) {s h : ℝ≥0} {v : List Bool}
    (hv : v ∈ aliveAt (treeLife T) (treeSplit T) s) (w : List Bool) :
    v ++ w ∈ aliveAt (treeLife T) (treeSplit T) (s + h) ↔
      w ∈ aliveAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) h := by
  have _ := hT
  cases w with
  | nil =>
      simp only [List.append_nil]
      constructor
      · intro hmem
        refine ⟨by simp, ?_, ?_⟩
        · simp [birthTime_nil]
        · rw [birthTime_nil, zero_add, treeLife_treeShift_nil]
          have hdeath : (s : ℝ) + (h : ℝ) < birthTime (treeLife T) v + treeLife T v := by
            have := hmem.2.2
            rwa [NNReal.coe_add] at this
          linarith [hv.2.1]
      · intro hmem
        refine ⟨hv.1, ?_, ?_⟩
        · rw [NNReal.coe_add]
          linarith [hv.2.1, NNReal.coe_nonneg h]
        · rw [NNReal.coe_add]
          have hlt := hmem.2.2
          rw [birthTime_nil, zero_add, treeLife_treeShift_nil] at hlt
          linarith [hv.2.1, NNReal.coe_nonneg h]
  | cons b w0 =>
      have hpref : (∀ k < (v ++ (b :: w0)).length,
          treeSplit T ((v ++ (b :: w0)).take k) = true) ↔
          ∀ j < (b :: w0).length,
            treeSplit (treeShift s v T) ((b :: w0).take j) = true := by
        rw [prefixSplit_append_iff]
        constructor
        · rintro ⟨_, hw⟩
          exact (prefixSplit_treeShift_cons s v T b w0).mpr hw
        · intro hshift
          exact ⟨hv.1, (prefixSplit_treeShift_cons s v T b w0).mp hshift⟩
      have hb : birthTime (treeLife (treeShift s v T)) (b :: w0) =
          birthTime (treeLife T) (v ++ (b :: w0)) - (s : ℝ) :=
        birthTime_treeShift_cons s v T b w0
      have hbd : birthTime (treeLife (treeShift s v T)) (b :: w0) +
          treeLife (treeShift s v T) (b :: w0) =
          birthTime (treeLife T) (v ++ (b :: w0)) + treeLife T (v ++ (b :: w0)) - (s : ℝ) :=
        birthTime_treeShift_add s v T (b :: w0)
      constructor
      · rintro ⟨hprefApp, hb_le, hdeath⟩
        refine ⟨hpref.mp hprefApp, ?_, ?_⟩
        · have : birthTime (treeLife T) (v ++ (b :: w0)) ≤ (s : ℝ) + (h : ℝ) := by
            have := hb_le
            rwa [NNReal.coe_add] at this
          linarith [hb, NNReal.coe_nonneg h]
        · have hdeath' : (s : ℝ) + (h : ℝ) < birthTime (treeLife T) (v ++ (b :: w0)) +
              treeLife T (v ++ (b :: w0)) := by
            have := hdeath
            rwa [NNReal.coe_add] at this
          linarith [hbd, hdeath']
      · rintro ⟨hprefShift, hb_le, hdeath⟩
        refine ⟨hpref.mpr hprefShift, ?_, ?_⟩
        · rw [NNReal.coe_add]
          linarith [hb, hb_le]
        · rw [NNReal.coe_add]
          linarith [hbd, hdeath]

/-- Every individual alive at time `t` has a prefix alive at any earlier time `s`. -/
lemma exists_prefix_aliveAt {T : Tree} (hT : ∀ u, 0 < treeLife T u) {s t : ℝ≥0} (hst : s ≤ t)
    {u : List Bool} (hu : u ∈ aliveAt (treeLife T) (treeSplit T) t) :
    ∃ v ∈ aliveAt (treeLife T) (treeSplit T) s, v <+: u := by
  classical
  have _ := hT
  by_cases hbu : birthTime (treeLife T) u ≤ (s : ℝ)
  · exact ⟨u, ⟨hu.1, hbu, lt_of_le_of_lt hst hu.2.2⟩, List.prefix_refl u⟩
  · have hbu' : (s : ℝ) < birthTime (treeLife T) u := lt_of_not_ge hbu
    let S : Finset ℕ := (Finset.range (u.length + 1)).filter fun k =>
      birthTime (treeLife T) (u.take k) ≤ (s : ℝ)
    have h0 : 0 ∈ S := by
      simp [S, birthTime_nil]
    have hSne : S.Nonempty := ⟨0, h0⟩
    let k := S.max' hSne
    have hkS : k ∈ S := Finset.max'_mem S hSne
    have hk_le : k ≤ u.length := by
      simp only [S, Finset.mem_filter, Finset.mem_range] at hkS
      exact Nat.lt_succ_iff.mp hkS.1
    have hk_bt : birthTime (treeLife T) (u.take k) ≤ (s : ℝ) := by
      simp only [S, Finset.mem_filter] at hkS
      exact hkS.2
    have hk_lt : k < u.length := by
      by_contra hnot
      have hkeq : k = u.length := le_antisymm hk_le (le_of_not_gt hnot)
      have : birthTime (treeLife T) (u.take k) = birthTime (treeLife T) u := by
        rw [hkeq, List.take_length]
      linarith
    have hk1_not : k + 1 ∉ S := by
      intro hmem
      have hle : k + 1 ≤ k := Finset.le_max' S (k + 1) hmem
      omega
    have hk1 : (s : ℝ) < birthTime (treeLife T) (u.take (k + 1)) := by
      have hmem_range : k + 1 ∈ Finset.range (u.length + 1) :=
        Finset.mem_range.mpr (by omega)
      apply lt_of_not_ge
      intro hle
      exact hk1_not (by simp [S, hmem_range, hle])
    let v := u.take k
    have htake : u.take (k + 1) = v ++ [u[k]'(by omega)] := by
      rw [List.take_succ_eq_append_getElem (by omega : k < u.length)]
    have hbt_eq : birthTime (treeLife T) (u.take (k + 1)) =
        birthTime (treeLife T) v + treeLife T v := by
      rw [htake, birthTime_append]
      simp [v]
    have hv_prefix : ∀ j < v.length, treeSplit T (v.take j) = true := by
      intro j hj
      have hj' : j < k := by
        have : v.length = k := by
          simp [v, List.length_take, Nat.min_eq_left hk_le]
        omega
      have htakej : v.take j = u.take j := by
        simp only [v, List.take_take, Nat.min_eq_left (le_of_lt hj')]
      rw [htakej]
      exact hu.1 j (lt_trans hj' hk_lt)
    refine ⟨v, ⟨hv_prefix, hk_bt, ?_⟩, List.take_prefix k u⟩
    rw [← hbt_eq]
    exact hk1

/-- Decomposition of the alive set at time `s + h` over the alive set at time `s`. -/
lemma aliveAt_add {T : Tree} (hT : ∀ u, 0 < treeLife T u) (s h : ℝ≥0) :
    aliveAt (treeLife T) (treeSplit T) (s + h) = ⋃ v ∈ aliveAt (treeLife T) (treeSplit T) s,
      (v ++ ·) '' aliveAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) h := by
  ext u
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · intro hu
    obtain ⟨v, hv, hvu⟩ := exists_prefix_aliveAt hT le_self_add hu
    obtain ⟨w, rfl⟩ := hvu
    exact ⟨v, hv, w, (mem_aliveAt_append_iff hT hv w).mp hu, rfl⟩
  · rintro ⟨v, hv, w, hw, rfl⟩
    exact (mem_aliveAt_append_iff hT hv w).mpr hw

/-- Helper: adding a common prefix preserves the prefix relation. -/
private lemma prefix_append_left_of_prefix {v w z : List Bool} (h : w <+: z) :
    v ++ w <+: v ++ z := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q, by rw [List.append_assoc]⟩

/-- Prefixes of a common word are comparable. -/
private lemma prefix_or_prefix_of_prefix {u v z : List Bool} (huv : u <+: v) (hzv : z <+: v) :
    u <+: z ∨ z <+: u := by
  rw [List.prefix_iff_eq_take] at huv hzv
  rcases le_total u.length z.length with hle | hle
  · left
    rw [List.prefix_iff_eq_take]
    conv_lhs => rw [huv]
    conv_rhs => rw [hzv]
    rw [List.take_take, Nat.min_eq_left hle]
  · right
    rw [List.prefix_iff_eq_take]
    conv_lhs => rw [hzv]
    conv_rhs => rw [huv]
    rw [List.take_take, Nat.min_eq_left hle]

/-- Decomposition of the ancestors at time `s + h` of the population at time `s + h'`. -/
lemma ancestorsAt_add {T : Tree} (hT : ∀ u, 0 < treeLife T u) (s : ℝ≥0) {h h' : ℝ≥0} (hh : h ≤ h') :
    ancestorsAt (treeLife T) (treeSplit T) (s + h) (s + h') =
      ⋃ v ∈ aliveAt (treeLife T) (treeSplit T) s,
        (v ++ ·) '' ancestorsAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) h h' := by
  have _ := hh
  ext u
  simp only [ancestorsAt, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨hu, z, hz, huz⟩
    obtain ⟨v, hv, hvu⟩ := exists_prefix_aliveAt hT (le_self_add (a := s) (b := h)) hu
    obtain ⟨w, rfl⟩ := hvu
    obtain ⟨q, rfl⟩ := huz
    refine ⟨v, hv, w, ⟨?_, w ++ q, ?_, List.prefix_append w q⟩, rfl⟩
    · exact (mem_aliveAt_append_iff hT hv w).mp hu
    · have hz' : v ++ (w ++ q) ∈ aliveAt (treeLife T) (treeSplit T) (s + h') := by
        simpa [List.append_assoc] using hz
      exact (mem_aliveAt_append_iff hT hv (w ++ q)).mp hz'
  · rintro ⟨v, hv, w, ⟨hwAlive, z', hz'Alive, hwz'⟩, rfl⟩
    refine ⟨(mem_aliveAt_append_iff hT hv w).mpr hwAlive,
      v ++ z', (mem_aliveAt_append_iff hT hv z').mpr hz'Alive, ?_⟩
    exact prefix_append_left_of_prefix hwz'

/-- For `h = 0`, the ancestors at time `s` of the population at time `s + τ` are the
individuals alive at `s` whose shifted tree has someone alive at time `τ`. -/
lemma mem_ancestorsAt_add_iff {T : Tree} (hT : ∀ u, 0 < treeLife T u) (s τ : ℝ≥0)
    (v : List Bool) :
    v ∈ ancestorsAt (treeLife T) (treeSplit T) s (s + τ) ↔
      v ∈ aliveAt (treeLife T) (treeSplit T) s ∧
        (aliveAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) τ).Nonempty := by
  simp only [ancestorsAt, Set.Nonempty]
  constructor
  · rintro ⟨hv, z, hz, hvz⟩
    refine ⟨hv, ?_⟩
    obtain ⟨w, rfl⟩ := hvz
    exact ⟨w, (mem_aliveAt_append_iff hT hv w).mp hz⟩
  · rintro ⟨hv, w, hw⟩
    refine ⟨hv, v ++ w, (mem_aliveAt_append_iff hT hv w).mpr hw, List.prefix_append v w⟩

/-! ### Almost sure positivity and measurability -/

/-- The life length of a fixed word is measurable on `Tree`. -/
private lemma measurable_treeLife (u : List Bool) :
    Measurable fun T : Tree => treeLife T u :=
  measurable_fst.comp (measurable_pi_apply u)

/-- The splitting flag of a fixed word is measurable on `Tree`. -/
private lemma measurable_treeSplit (u : List Bool) :
    Measurable fun T : Tree => treeSplit T u :=
  measurable_snd.comp (measurable_pi_apply u)

/-- The birth time of a fixed word is measurable on `Tree`. -/
private lemma measurable_birthTime (u : List Bool) :
    Measurable fun T : Tree => birthTime (treeLife T) u := by
  unfold birthTime
  exact Finset.measurable_sum _ fun k _ => measurable_treeLife (u.take k)

/-- Under the law of the tree, the life length of any fixed individual has the exponential law of
rate `2`. -/
private lemma hasLaw_treeLife (u : List Bool) :
    HasLaw (fun T : Tree => treeLife T u) (expMeasure 2) treeLaw := by
  refine ⟨(measurable_treeLife u).aemeasurable, ?_⟩
  have h1 : (treeLaw).map (fun T : Tree => T u) = pairLaw :=
    Measure.infinitePi_map_eval (fun _ : List Bool => pairLaw) u
  have h2 : (pairLaw).map Prod.fst = expMeasure 2 := by
    rw [pairLaw, Measure.map_fst_prod, measure_univ, one_smul]
  calc
    (treeLaw).map (fun T : Tree => treeLife T u)
        = (treeLaw).map (Prod.fst ∘ fun T : Tree => T u) := rfl
    _ = pairLaw.map Prod.fst := by
      rw [← Measure.map_map measurable_fst (measurable_pi_apply u), h1]
    _ = expMeasure 2 := h2

/-- Almost surely, all life lengths of the tree are positive. -/
lemma ae_treeLife_pos : ∀ᵐ T ∂treeLaw, ∀ u, 0 < treeLife T u := by
  have hae_coord : ∀ u : List Bool, ∀ᵐ T ∂treeLaw, 0 < treeLife T u := by
    intro u
    rw [ae_iff]
    have hν : MeasurableSet {x : ℝ | ¬0 < x} := by
      have : {x : ℝ | ¬0 < x} = Set.Iic 0 := by ext x; simp
      rw [this]
      exact measurableSet_Iic
    rw [(hasLaw_treeLife u).measure_eq (p := fun x : ℝ => ¬0 < x) hν]
    have hset : {x : ℝ | ¬0 < x} = Set.Iic 0 := by ext x; simp
    rw [hset, expMeasure_two_Iic_zero]
  exact ae_all_iff.2 hae_coord

/-- Membership in the alive set is measurable in the tree. -/
lemma measurableSet_mem_aliveAt (t : ℝ≥0) (u : List Bool) :
    MeasurableSet {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) t} := by
  have hpref : MeasurableSet {T : Tree | ∀ k < u.length, treeSplit T (u.take k) = true} := by
    have h : {T : Tree | ∀ k < u.length, treeSplit T (u.take k) = true} =
        ⋂ k ∈ Finset.range u.length, {T : Tree | treeSplit T (u.take k) = true} := by
      ext T
      simp [Finset.mem_range]
    rw [h]
    exact Finset.measurableSet_biInter _ fun k _ =>
      (measurableSet_singleton true).preimage (measurable_treeSplit (u.take k))
  have hbirth : MeasurableSet {T : Tree | birthTime (treeLife T) u ≤ (t : ℝ)} :=
    measurableSet_le (measurable_birthTime u) measurable_const
  have hdeath : MeasurableSet {T : Tree | (t : ℝ) < birthTime (treeLife T) u + treeLife T u} :=
    measurableSet_lt measurable_const ((measurable_birthTime u).add (measurable_treeLife u))
  have hset : {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) t} =
      {T : Tree | ∀ k < u.length, treeSplit T (u.take k) = true} ∩
        {T : Tree | birthTime (treeLife T) u ≤ (t : ℝ)} ∩
        {T : Tree | (t : ℝ) < birthTime (treeLife T) u + treeLife T u} := by
    ext T
    simp [aliveAt, and_assoc]
  rw [hset]
  exact (hpref.inter hbirth).inter hdeath

/-! ### Finiteness of the set of individuals born before a fixed time -/

/-- Measurability of `x ↦ ENNReal.ofReal (Real.exp (-(3 * x)))`. -/
private lemma measurable_exp_neg_three_nnreal :
    Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-(3 * x))) :=
  (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).ennreal_ofReal

/-- The Laplace transform of the rate-`2` exponential law at `3` in `lintegral` form. -/
private lemma expMeasure_two_lintegral_exp_neg_three :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(3 * x))) ∂(expMeasure 2) = ENNReal.ofReal (2 / 5) := by
  have hmeas : Measurable (exponentialPDF (2 : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 2)
  have hmeas5 : Measurable (exponentialPDF (5 : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 5)
  change ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(3 * x)))
      ∂(volume.withDensity (exponentialPDF (2 : ℝ))) = _
  have h1 (x : ℝ) : (exponentialPDF (2 : ℝ) *
      fun x => ENNReal.ofReal (Real.exp (-(3 * x)))) x =
      ENNReal.ofReal (2 / 5) * exponentialPDF (5 : ℝ) x := by
    rw [Pi.mul_apply]
    rcases lt_or_ge x 0 with hx | hx
    · simp [exponentialPDF_of_neg hx]
    · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h2 : -((5 : ℝ) * x) = -(2 * x) + -(3 * x) := by ring
      rw [h2, Real.exp_add]
      field_simp
  rw [lintegral_withDensity_eq_lintegral_mul _ hmeas measurable_exp_neg_three_nnreal,
    lintegral_congr h1, lintegral_const_mul _ hmeas5,
    lintegral_exponentialPDF_eq_one (by norm_num : (0 : ℝ) < 5), mul_one]

/-- The life lengths of distinct individuals are independent under `treeLaw`. -/
private lemma iIndepFun_treeLife :
    iIndepFun (fun u : List Bool => fun T : Tree => treeLife T u) treeLaw := by
  have hcoord : iIndepFun (fun u : List Bool => fun T : Tree => T u) treeLaw := by
    change iIndepFun (fun u : List Bool => fun T : List Bool → (ℝ × Bool) => T u)
      (Measure.infinitePi fun _ : List Bool => pairLaw)
    exact iIndepFun_infinitePi (ι := List Bool) (𝓧 := fun _ : List Bool => ℝ × Bool)
      (Ω := fun _ : List Bool => ℝ × Bool) (P := fun _ : List Bool => pairLaw)
      (X := fun (_ : List Bool) (p : ℝ × Bool) => p) (by fun_prop)
  have hcomp := hcoord.comp (fun (_ : List Bool) (p : ℝ × Bool) => p.1) (fun _ => measurable_fst)
  simpa [Function.comp_def, treeLife] using hcomp

/-- Taking prefixes along a fixed word gives an injective map from `Fin u.length`. -/
private lemma injective_take_fin (u : List Bool) :
    Function.Injective (fun k : Fin u.length => u.take k) := by
  intro i j hij
  apply Fin.ext
  have hlen := congrArg List.length hij
  simpa [List.length_take, Nat.min_eq_left (le_of_lt i.isLt),
    Nat.min_eq_left (le_of_lt j.isLt)] using hlen

/-- The Laplace transform of the birth time of a fixed word under `treeLaw`. -/
private lemma treeLaw_birthTime_lintegral (u : List Bool) :
    ∫⁻ T : Tree, ENNReal.ofReal (Real.exp (-(3 * birthTime (treeLife T) u))) ∂treeLaw =
      ENNReal.ofReal ((2 / 5) ^ u.length) := by
  let X : Fin u.length → Tree → ℝ≥0∞ := fun k T =>
    ENNReal.ofReal (Real.exp (-(3 * treeLife T (u.take k))))
  have hX : iIndepFun X treeLaw := by
    have h1 : iIndepFun (fun k : Fin u.length => fun T : Tree => treeLife T (u.take k)) treeLaw :=
      iIndepFun_treeLife.precomp (injective_take_fin u)
    exact h1.comp (fun _ : Fin u.length => fun x : ℝ => ENNReal.ofReal (Real.exp (-(3 * x))))
      (fun _ => by fun_prop)
  have hXm : ∀ k, Measurable (X k) := fun k =>
    (Real.measurable_exp.comp (measurable_const.mul (measurable_treeLife (u.take k))).neg).ennreal_ofReal
  have hprod : ∀ T : Tree, ENNReal.ofReal (Real.exp (-(3 * birthTime (treeLife T) u))) =
      ∏ k : Fin u.length, X k T := by
    intro T
    have hbt : birthTime (treeLife T) u =
        ∑ k : Fin u.length, treeLife T (u.take k) := by
      unfold birthTime
      exact (Fin.sum_univ_eq_sum_range (fun k => treeLife T (u.take k)) u.length).symm
    rw [hbt]
    have hexp : -(3 * ∑ k : Fin u.length, treeLife T (u.take k)) =
        ∑ k : Fin u.length, -(3 * treeLife T (u.take k)) := by
      rw [Finset.mul_sum, Finset.sum_neg_distrib]
    rw [hexp, Real.exp_sum]
    exact ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
      (f := fun k : Fin u.length => Real.exp (-(3 * treeLife T (u.take k))))
      (fun k _ => (Real.exp_pos _).le)
  calc
    ∫⁻ T : Tree, ENNReal.ofReal (Real.exp (-(3 * birthTime (treeLife T) u))) ∂treeLaw
        = ∫⁻ T : Tree, ∏ k : Fin u.length, X k T ∂treeLaw :=
          lintegral_congr hprod
    _ = ∏ k : Fin u.length, ∫⁻ T : Tree, X k T ∂treeLaw :=
          lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X hX hXm
    _ = ∏ _k : Fin u.length, ENNReal.ofReal (2 / 5) := by
          refine Finset.prod_congr rfl fun k _ => ?_
          calc
            ∫⁻ T : Tree, X k T ∂treeLaw
                = ∫⁻ T : Tree, ENNReal.ofReal (Real.exp (-(3 * treeLife T (u.take k)))) ∂treeLaw := rfl
            _ = ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(3 * x))) ∂(expMeasure 2) :=
                  (hasLaw_treeLife (u.take k)).lintegral_comp measurable_exp_neg_three_nnreal.aemeasurable
            _ = ENNReal.ofReal (2 / 5) := expMeasure_two_lintegral_exp_neg_three
    _ = ((ENNReal.ofReal (2 / 5)) ^ u.length) := by simp
    _ = ENNReal.ofReal ((2 / 5) ^ u.length) := by
          rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2 / 5)]

/-- For a fixed word, the probability that its birth time is at most `t` decays like `(2/5)^|u|`. -/
private lemma treeLaw_birthTime_le_le (u : List Bool) (t : ℝ≥0) :
    treeLaw {T : Tree | birthTime (treeLife T) u ≤ (t : ℝ)} ≤
      ENNReal.ofReal (Real.exp (3 * (t : ℝ)) * (2 / 5) ^ u.length) := by
  let f : Tree → ℝ≥0∞ := fun T =>
    ENNReal.ofReal (Real.exp (3 * ((t : ℝ) - birthTime (treeLife T) u)))
  have hfm : Measurable f :=
    (Real.measurable_exp.comp
      (measurable_const.mul (measurable_const.sub (measurable_birthTime u)))).ennreal_ofReal
  have hs : ∀ T ∈ {T : Tree | birthTime (treeLife T) u ≤ (t : ℝ)}, 1 ≤ f T := by
    intro T hTle
    dsimp [f]
    have h0 : 0 ≤ 3 * ((t : ℝ) - birthTime (treeLife T) u) :=
      mul_nonneg (by norm_num) (sub_nonneg.mpr hTle)
    have h1 : (1 : ℝ) ≤ Real.exp (3 * ((t : ℝ) - birthTime (treeLife T) u)) :=
      Real.one_le_exp h0
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1
  have hstep : treeLaw {T : Tree | birthTime (treeLife T) u ≤ (t : ℝ)} ≤
      ∫⁻ T : Tree, f T ∂treeLaw :=
    meas_le_lintegral₀ hfm.aemeasurable hs
  have hmeas_b : Measurable fun T : Tree =>
      ENNReal.ofReal (Real.exp (-(3 * birthTime (treeLife T) u))) :=
    (Real.measurable_exp.comp (measurable_const.mul (measurable_birthTime u)).neg).ennreal_ofReal
  have hf_eq : f = fun T : Tree =>
      ENNReal.ofReal (Real.exp (3 * (t : ℝ))) *
        ENNReal.ofReal (Real.exp (-(3 * birthTime (treeLife T) u))) := by
    funext T
    dsimp [f]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  have hcalc : ∫⁻ T : Tree, f T ∂treeLaw =
      ENNReal.ofReal (Real.exp (3 * (t : ℝ)) * (2 / 5) ^ u.length) := by
    rw [hf_eq, lintegral_const_mul _ hmeas_b, treeLaw_birthTime_lintegral u,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact hstep.trans (le_of_eq hcalc)

/-- Union bound over all words of length `n`. -/
private lemma treeLaw_exists_length_le (n : ℕ) (t : ℝ≥0) :
    treeLaw {T : Tree | ∃ u : List Bool, u.length = n ∧ birthTime (treeLife T) u ≤ (t : ℝ)} ≤
      ENNReal.ofReal (Real.exp (3 * (t : ℝ)) * (4 / 5) ^ n) := by
  classical
  let A : List.Vector Bool n → Set Tree := fun v =>
    {T : Tree | birthTime (treeLife T) v.toList ≤ (t : ℝ)}
  have hE : {T : Tree | ∃ u : List Bool, u.length = n ∧
      birthTime (treeLife T) u ≤ (t : ℝ)} = ⋃ v : List.Vector Bool n, A v := by
    ext T
    constructor
    · rintro ⟨u, hu, hbt⟩
      exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hbt⟩
    · intro hT
      rw [Set.mem_iUnion] at hT
      obtain ⟨v, hv⟩ := hT
      exact ⟨v.toList, v.2, hv⟩
  rw [hE]
  have hbound (v : List.Vector Bool n) : treeLaw (A v) ≤
      ENNReal.ofReal (Real.exp (3 * (t : ℝ)) * (2 / 5) ^ n) := by
    have hvlen : v.toList.length = n := v.2
    have := treeLaw_birthTime_le_le v.toList t
    simpa [A, hvlen] using this
  calc
    treeLaw (⋃ v : List.Vector Bool n, A v) ≤ ∑ v : List.Vector Bool n, treeLaw (A v) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _v : List.Vector Bool n, ENNReal.ofReal (Real.exp (3 * (t : ℝ)) * (2 / 5) ^ n) :=
      Finset.sum_le_sum fun v _ => hbound v
    _ = (Fintype.card (List.Vector Bool n) : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (3 * (t : ℝ)) * (2 / 5) ^ n) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal (Real.exp (3 * (t : ℝ)) * (4 / 5) ^ n) := by
      rw [card_vector, Fintype.card_bool, ← ENNReal.ofReal_natCast]
      push_cast
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
      congr 1
      have hpow : (2 : ℝ) ^ n * (2 / 5) ^ n = (4 / 5) ^ n := by
        rw [← mul_pow]
        norm_num
      rw [show (2 : ℝ) ^ n * (Real.exp (3 * (t : ℝ)) * (2 / 5) ^ n) =
          Real.exp (3 * (t : ℝ)) * ((2 : ℝ) ^ n * (2 / 5) ^ n) by ring, hpow]

/-- There are finitely many words of length strictly less than `N`. -/
private lemma finite_setOf_length_lt (N : ℕ) : {u : List Bool | u.length < N}.Finite := by
  induction N with
  | zero =>
      have : {u : List Bool | u.length < 0} = ∅ := by ext u; simp
      rw [this]
      exact Set.finite_empty
  | succ N ih =>
      have hsub : {u : List Bool | u.length < N + 1} ⊆
          {u : List Bool | u.length < N} ∪ {u : List Bool | u.length = N} := by
        intro u hu
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hu ⊢
        omega
      have hEq : {u : List Bool | u.length = N} =
          (List.Vector.toList) '' (Set.univ : Set (List.Vector Bool N)) := by
        ext u
        constructor
        · intro hu
          exact ⟨⟨u, hu⟩, Set.mem_univ _, rfl⟩
        · rintro ⟨v, _, rfl⟩
          exact v.2
      have hfinEq : {u : List Bool | u.length = N}.Finite := by
        rw [hEq]
        exact (Set.finite_univ).image _
      exact (ih.union hfinEq).subset hsub

/-- Almost surely finitely many individuals are born before a fixed time. -/
private lemma ae_finite_born_fixed (t : ℝ≥0) :
    treeLaw {T : Tree | ¬ {u | (∀ k < u.length, treeSplit T (u.take k) = true) ∧
      birthTime (treeLife T) u ≤ (t : ℝ)}.Finite} = 0 := by
  classical
  let E : ℕ → Set Tree := fun n =>
    {T : Tree | ∃ u : List Bool, u.length = n ∧ birthTime (treeLife T) u ≤ (t : ℝ)}
  have hbound : ∀ n, treeLaw (E n) ≤
      ENNReal.ofReal (Real.exp (3 * (t : ℝ)) * (4 / 5) ^ n) :=
    fun n => treeLaw_exists_length_le n t
  have hsum_lt : (∑' n : ℕ, ENNReal.ofReal (Real.exp (3 * (t : ℝ)) * (4 / 5) ^ n)) < ∞ := by
    have hterm : ∀ n : ℕ, ENNReal.ofReal (Real.exp (3 * (t : ℝ)) * (4 / 5) ^ n) =
        ENNReal.ofReal (Real.exp (3 * (t : ℝ))) * (ENNReal.ofReal (4 / 5)) ^ n := by
      intro n
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (by norm_num)]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [tsum_geometric_lt_top, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)
  have hsum_ne : (∑' n : ℕ, treeLaw (E n)) ≠ ∞ := by
    have hle := ENNReal.tsum_le_tsum hbound
    exact ne_of_lt (lt_of_le_of_lt hle hsum_lt)
  have hlim : treeLaw (limsup E atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne
  refine measure_mono_null ?_ hlim
  intro T hT
  rw [mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  intro N
  by_contra hnot
  have hnot' : ∀ n, N ≤ n → T ∉ E n := fun n hn hmem => hnot ⟨n, hn, hmem⟩
  have hsub : {u : List Bool | (∀ k < u.length, treeSplit T (u.take k) = true) ∧
      birthTime (treeLife T) u ≤ (t : ℝ)} ⊆ {u : List Bool | u.length < N} := by
    intro u hu
    by_contra hlen
    have hge : N ≤ u.length := le_of_not_gt hlen
    exact hnot' u.length hge ⟨u, rfl, hu.2⟩
  exact hT ((finite_setOf_length_lt N).subset hsub)

/-- Almost surely finitely many individuals are born before any time. -/
lemma ae_finite_born : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0,
    {u | (∀ k < u.length, treeSplit T (u.take k) = true) ∧ birthTime (treeLife T) u ≤ t}.Finite := by
  have hnat : ∀ n : ℕ, ∀ᵐ T ∂treeLaw,
      {u | (∀ k < u.length, treeSplit T (u.take k) = true) ∧
        birthTime (treeLife T) u ≤ (n : ℝ)}.Finite := by
    intro n
    rw [ae_iff]
    simpa using ae_finite_born_fixed (t := (n : ℝ≥0))
  filter_upwards [ae_all_iff.2 hnat] with T hT t
  obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
  refine (hT n).subset ?_
  intro u hu
  exact ⟨hu.1, le_trans hu.2 hn⟩

/-! ### Path facts for one tree -/

/-- The set of individuals born by time `t`. -/
def bornBy (T : Tree) (t : ℝ≥0) : Set (List Bool) :=
  {u | (∀ k < u.length, treeSplit T (u.take k) = true) ∧ birthTime (treeLife T) u ≤ (t : ℝ)}

/-- The alive set at time `t` is finite when only finitely many individuals are born by `t`. -/
lemma aliveAt_finite {T : Tree} (hfin : ∀ t : ℝ≥0, (bornBy T t).Finite) (t : ℝ≥0) :
    (aliveAt (treeLife T) (treeSplit T) t).Finite := by
  refine (hfin t).subset ?_
  intro u hu
  exact ⟨hu.1, hu.2.1⟩

/-- The set of individuals alive at time `0` is the singleton consisting of the root. -/
lemma aliveAt_zero {T : Tree} (hT : ∀ u, 0 < treeLife T u) :
    aliveAt (treeLife T) (treeSplit T) 0 = {[]} := by
  ext u
  constructor
  · intro hu
    have hbt_nonneg : 0 ≤ birthTime (treeLife T) u := by
      unfold birthTime
      exact Finset.sum_nonneg fun k _ => (hT (u.take k)).le
    have hbt_le : birthTime (treeLife T) u ≤ 0 := by simpa using hu.2.1
    by_contra hne
    have hpos : 0 < birthTime (treeLife T) u := by
      unfold birthTime
      have hlen : 0 < u.length := List.length_pos_iff.mpr hne
      exact Finset.sum_pos (fun k _ => hT (u.take k)) ⟨0, Finset.mem_range.mpr hlen⟩
    linarith
  · intro hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    refine ⟨by simp, ?_, ?_⟩
    · simp [birthTime_nil]
    · simp [birthTime_nil]
      exact hT []

/-- The set of birth and death times of individuals born by time `t`. -/
private def eventTimes (T : Tree) (t : ℝ≥0) : Set ℝ :=
  (fun u => birthTime (treeLife T) u) '' bornBy T t ∪
    (fun u => birthTime (treeLife T) u + treeLife T u) '' bornBy T t

/-- The set of event times is finite. -/
private lemma eventTimes_finite {T : Tree} (hfin : ∀ t : ℝ≥0, (bornBy T t).Finite) (t : ℝ≥0) :
    (eventTimes T t).Finite :=
  ((hfin t).image _).union ((hfin t).image _)

/-- Event times are monotone in the time bound. -/
private lemma eventTimes_mono {T : Tree} {b t : ℝ≥0} (hbt : b ≤ t) :
    eventTimes T b ⊆ eventTimes T t := by
  intro e he
  have hbt' : (b : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hbt
  rcases he with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · exact Or.inl ⟨u, ⟨hu.1, le_trans hu.2 hbt'⟩, rfl⟩
  · exact Or.inr ⟨u, ⟨hu.1, le_trans hu.2 hbt'⟩, rfl⟩

/-- On an interval without event times, the alive set is constant equal to its value at
the left endpoint. -/
private lemma aliveAt_eq_of_no_event {T : Tree} {a b s : ℝ≥0}
    (hevent : ∀ e ∈ eventTimes T b, e ≤ (a : ℝ) ∨ (b : ℝ) ≤ e)
    (has : a < s) (hsb : s < b) :
    aliveAt (treeLife T) (treeSplit T) s = aliveAt (treeLife T) (treeSplit T) a := by
  have has' : (a : ℝ) < (s : ℝ) := NNReal.coe_lt_coe.mpr has
  have hsb' : (s : ℝ) < (b : ℝ) := NNReal.coe_lt_coe.mpr hsb
  ext u
  constructor
  · intro hu
    refine ⟨hu.1, ?_, ?_⟩
    · have hmem : birthTime (treeLife T) u ∈ eventTimes T b := by
        refine Or.inl ⟨u, ⟨hu.1, le_of_lt (lt_of_le_of_lt hu.2.1 hsb')⟩, rfl⟩
      rcases hevent _ hmem with hle | hge
      · exact hle
      · linarith [hu.2.1]
    · exact lt_trans has' hu.2.2
  · intro hu
    refine ⟨hu.1, ?_, ?_⟩
    · exact le_trans hu.2.1 (le_of_lt has')
    · have hmem : birthTime (treeLife T) u + treeLife T u ∈ eventTimes T b := by
        refine Or.inr ⟨u, ⟨hu.1, le_of_lt (lt_of_le_of_lt hu.2.1 (lt_trans has' hsb'))⟩, rfl⟩
      rcases hevent _ hmem with hle | hge
      · linarith [hu.2.2]
      · exact lt_of_lt_of_le hsb' hge

/-- There is a right neighborhood of `t` without event times. -/
private lemma exists_event_interval_right {T : Tree}
    (hfin : ∀ t : ℝ≥0, (bornBy T t).Finite) (t : ℝ≥0) :
    ∃ b : ℝ≥0, t < b ∧ ∀ e ∈ eventTimes T b, e ≤ (t : ℝ) ∨ (b : ℝ) ≤ e := by
  let E := eventTimes T (t + 1)
  have hEfin : E.Finite := eventTimes_finite hfin (t + 1)
  let E' := E ∩ Set.Ioi (t : ℝ)
  by_cases hne : E'.Nonempty
  · obtain ⟨e0, he0, hmin⟩ :=
      Set.exists_min_image E' id (hEfin.inter_of_left _) hne
    have he0_gt : (t : ℝ) < e0 := he0.2
    let δ : ℝ≥0 := ⟨min 1 ((e0 - (t : ℝ)) / 2), by
      refine le_min ?_ ?_
      · norm_num
      · linarith⟩
    let b : ℝ≥0 := t + δ
    have hδpos : 0 < (δ : ℝ) := by
      dsimp [δ]
      exact lt_min (by norm_num) (by linarith)
    have hδle : (δ : ℝ) ≤ 1 := min_le_left _ _
    have hb_le : b ≤ t + 1 := by
      change (t : ℝ) + (δ : ℝ) ≤ (t : ℝ) + 1
      linarith
    refine ⟨b, ?_, ?_⟩
    · change (t : ℝ) < (t : ℝ) + (δ : ℝ)
      linarith
    · intro e he
      have heE : e ∈ E := eventTimes_mono hb_le he
      rcases le_or_gt e (t : ℝ) with hle | hgt
      · exact Or.inl hle
      · have heE' : e ∈ E' := ⟨heE, hgt⟩
        have he0_le : e0 ≤ e := hmin e heE'
        have hb_lt : (b : ℝ) < e0 := by
          have hδlt : (δ : ℝ) < e0 - (t : ℝ) := by
            have h1 : (δ : ℝ) ≤ (e0 - (t : ℝ)) / 2 := min_le_right _ _
            linarith
          change (t : ℝ) + (δ : ℝ) < e0
          linarith
        exact Or.inr (le_of_lt (lt_of_lt_of_le hb_lt he0_le))
  · have hE'empty : E' = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨t + 1, ?_, ?_⟩
    · exact lt_add_of_pos_right t zero_lt_one
    · intro e he
      left
      by_contra hnot
      have hgt : (t : ℝ) < e := lt_of_not_ge hnot
      have : e ∈ E' := ⟨he, hgt⟩
      simp [hE'empty] at this

/-- There is a left neighborhood of a positive time without event times. -/
private lemma exists_event_interval_left {T : Tree}
    (hfin : ∀ t : ℝ≥0, (bornBy T t).Finite) {t : ℝ≥0} (ht : 0 < t) :
    ∃ a : ℝ≥0, a < t ∧ ∀ e ∈ eventTimes T t, e ≤ (a : ℝ) ∨ (t : ℝ) ≤ e := by
  let E := eventTimes T t
  have hEfin : E.Finite := eventTimes_finite hfin t
  let E' := E ∩ Set.Iio (t : ℝ)
  by_cases hne : E'.Nonempty
  · obtain ⟨e1, he1, hmax⟩ :=
      Set.exists_max_image E' id (hEfin.inter_of_left _) hne
    have he1_lt : e1 < (t : ℝ) := he1.2
    let a : ℝ≥0 := ⟨max 0 ((e1 + (t : ℝ)) / 2), le_max_left _ _⟩
    refine ⟨a, ?_, ?_⟩
    · change max 0 ((e1 + (t : ℝ)) / 2) < (t : ℝ)
      exact max_lt ht (by linarith)
    · intro e he
      rcases lt_or_ge e (t : ℝ) with hlt | hge
      · have heE' : e ∈ E' := ⟨he, hlt⟩
        have he_le : e ≤ e1 := hmax e heE'
        have he1_lt_a : e1 < (a : ℝ) := by
          have hmid : e1 < (e1 + (t : ℝ)) / 2 := by linarith
          exact lt_of_lt_of_le hmid (le_max_right _ _)
        exact Or.inl (le_of_lt (lt_of_le_of_lt he_le he1_lt_a))
      · exact Or.inr hge
  · have hE'empty : E' = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨0, ht, ?_⟩
    intro e he
    rcases lt_or_ge e (t : ℝ) with hlt | hge
    · have : e ∈ E' := ⟨he, hlt⟩
      simp [hE'empty] at this
    · exact Or.inr hge

/-- The alive set is locally constant on the right. -/
lemma aliveAt_eventually_right {T : Tree}
    (hfin : ∀ t : ℝ≥0, (bornBy T t).Finite) (t : ℝ≥0) :
    ∀ᶠ s in 𝓝[>] t, aliveAt (treeLife T) (treeSplit T) s =
      aliveAt (treeLife T) (treeSplit T) t := by
  obtain ⟨b, htb, hevent⟩ := exists_event_interval_right hfin t
  filter_upwards [Ioo_mem_nhdsGT htb] with s hs
  exact aliveAt_eq_of_no_event hevent hs.1 hs.2

/-- The alive set is locally constant on the left. -/
lemma aliveAt_eventually_left {T : Tree}
    (hfin : ∀ t : ℝ≥0, (bornBy T t).Finite) (t : ℝ≥0) :
    ∃ a, ∀ᶠ s in 𝓝[<] t, aliveAt (treeLife T) (treeSplit T) s = a := by
  by_cases ht : t = 0
  · subst ht
    refine ⟨aliveAt (treeLife T) (treeSplit T) 0, ?_⟩
    have hempty : Set.Iio (0 : ℝ≥0) = ∅ := by ext x; simp
    rw [show 𝓝[<] (0 : ℝ≥0) = 𝓝[Set.Iio (0 : ℝ≥0)] 0 from rfl, hempty, nhdsWithin_empty]
    exact Filter.eventually_bot
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    obtain ⟨a, hat, hevent⟩ := exists_event_interval_left hfin htpos
    refine ⟨aliveAt (treeLife T) (treeSplit T) a, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs
    exact aliveAt_eq_of_no_event hevent hs.1 hs.2

/-- The population size is a pure jump path. -/
lemma isPureJumpPath_aliveAt_ncard {T : Tree} (hT : ∀ u, 0 < treeLife T u)
    (hfin : ∀ t : ℝ≥0, (bornBy T t).Finite) :
    IsPureJumpPath fun t : ℝ≥0 => (aliveAt (treeLife T) (treeSplit T) t).ncard := by
  have _ := hT
  refine ⟨fun t => ?_, fun t => ?_⟩
  · filter_upwards [aliveAt_eventually_right hfin t] with s hs
    rw [hs]
  · obtain ⟨a, ha⟩ := aliveAt_eventually_left hfin t
    exact ⟨a.ncard, ha.mono fun s hs => by rw [hs]⟩

/-- The empty time is the root. -/
lemma ancestorsAt_zero_ncard {T : Tree} (hT : ∀ u, 0 < treeLife T u)
    (hfin : ∀ t : ℝ≥0, (bornBy T t).Finite) (t : ℝ≥0) :
    (ancestorsAt (treeLife T) (treeSplit T) 0 t).ncard =
      if 0 < (aliveAt (treeLife T) (treeSplit T) t).ncard then 1 else 0 := by
  have h0 := aliveAt_zero hT
  have hfin_t : (aliveAt (treeLife T) (treeSplit T) t).Finite := aliveAt_finite hfin t
  by_cases hne : (aliveAt (treeLife T) (treeSplit T) t).Nonempty
  · have hanc : ancestorsAt (treeLife T) (treeSplit T) 0 t = {[]} := by
      ext u
      constructor
      · intro hu
        have hu0 : u ∈ aliveAt (treeLife T) (treeSplit T) 0 := hu.1
        rw [h0] at hu0
        exact hu0
      · intro hu
        rw [Set.mem_singleton_iff] at hu
        subst hu
        refine ⟨?_, ?_⟩
        · rw [h0]; simp
        · obtain ⟨v, hv⟩ := hne
          exact ⟨v, hv, List.nil_prefix⟩
    rw [hanc, Set.ncard_singleton]
    simp [(Set.ncard_pos hfin_t).mpr hne]
  · have hanc : ancestorsAt (treeLife T) (treeSplit T) 0 t = ∅ := by
      ext u
      constructor
      · intro hu
        obtain ⟨v, hv, _⟩ := hu.2
        exact (hne ⟨v, hv⟩).elim
      · intro hu; simp at hu
    rw [hanc]
    have hzero : (aliveAt (treeLife T) (treeSplit T) t).ncard = 0 :=
      (Set.ncard_eq_zero hfin_t).mpr (Set.not_nonempty_iff_eq_empty.mp hne)
    simp [hzero]

/-- A prefix alive at the earlier time cannot be a strict prefix of an individual alive at
a later time. -/
private lemma eq_of_prefix_aliveAt_of_le {l : List Bool → ℝ} {d : List Bool → Bool}
    (hl : ∀ u, 0 < l u) {s s' : ℝ≥0} (hss' : s ≤ s')
    {z u : List Bool} (hz : z ∈ aliveAt l d s') (hu : u ∈ aliveAt l d s) (hzu : z <+: u) :
    z = u := by
  by_contra hne
  have hle : birthTime l z + l z ≤ birthTime l u := birthTime_lt_of_prefix hl hzu hne
  have hss'' : (s : ℝ) ≤ (s' : ℝ) := NNReal.coe_le_coe.mpr hss'
  have hu_b : birthTime l u ≤ (s : ℝ) := hu.2.1
  have hz_d : (s' : ℝ) < birthTime l z + l z := hz.2.2
  linarith

/-- The number of ancestors of the population at time `t` is nondecreasing in time. -/
lemma ancestorsAt_mono_ncard {T : Tree} (hT : ∀ u, 0 < treeLife T u)
    (hfin : ∀ t : ℝ≥0, (bornBy T t).Finite) {s s' t : ℝ≥0}
    (hss' : s ≤ s') (hs't : s' ≤ t) :
    (ancestorsAt (treeLife T) (treeSplit T) s t).ncard ≤
      (ancestorsAt (treeLife T) (treeSplit T) s' t).ncard := by
  classical
  let A : ℝ≥0 → ℝ≥0 → Set (List Bool) := fun a b =>
    ancestorsAt (treeLife T) (treeSplit T) a b
  let vOf : ∀ u, u ∈ A s t → List Bool := fun u hu => Classical.choose hu.2
  have hvOf_mem : ∀ u (hu : u ∈ A s t), vOf u hu ∈ aliveAt (treeLife T) (treeSplit T) t :=
    fun u hu => (Classical.choose_spec hu.2).1
  have hvOf_pref : ∀ u (hu : u ∈ A s t), u <+: vOf u hu :=
    fun u hu => (Classical.choose_spec hu.2).2
  let zOf : ∀ u, u ∈ A s t → List Bool := fun u hu =>
    Classical.choose (exists_prefix_aliveAt hT hs't (hvOf_mem u hu))
  have hzOf_mem : ∀ u (hu : u ∈ A s t),
      zOf u hu ∈ aliveAt (treeLife T) (treeSplit T) s' :=
    fun u hu => (Classical.choose_spec (exists_prefix_aliveAt hT hs't (hvOf_mem u hu))).1
  have hzOf_pref : ∀ u (hu : u ∈ A s t), zOf u hu <+: vOf u hu :=
    fun u hu => (Classical.choose_spec (exists_prefix_aliveAt hT hs't (hvOf_mem u hu))).2
  have huzOf : ∀ u (hu : u ∈ A s t), u <+: zOf u hu := by
    intro u hu
    rcases prefix_or_prefix_of_prefix (hvOf_pref u hu) (hzOf_pref u hu) with h | h
    · exact h
    · have heq : zOf u hu = u :=
        eq_of_prefix_aliveAt_of_le hT hss' (hzOf_mem u hu) hu.1 h
      rw [heq]
  have hzOf_anc : ∀ u (hu : u ∈ A s t), zOf u hu ∈ A s' t := by
    intro u hu
    exact ⟨hzOf_mem u hu, vOf u hu, hvOf_mem u hu, hzOf_pref u hu⟩
  let f : List Bool → List Bool := fun u =>
    if hu : u ∈ A s t then zOf u hu else u
  have hf_mem : ∀ u ∈ A s t, f u ∈ A s' t := by
    intro u hu
    have hfu : f u = zOf u hu := dite_eq_left hu
    rw [hfu]
    exact hzOf_anc u hu
  have hf_inj : Set.InjOn f (A s t) := by
    intro u1 hu1 u2 hu2 hfeq
    have hf1 : f u1 = zOf u1 hu1 := dite_eq_left hu1
    have hf2 : f u2 = zOf u2 hu2 := dite_eq_left hu2
    rw [hf1, hf2] at hfeq
    have h1 : u1 <+: zOf u1 hu1 := huzOf u1 hu1
    have h2 : u2 <+: zOf u2 hu2 := huzOf u2 hu2
    rw [hfeq] at h1
    rcases prefix_or_prefix_of_prefix h1 h2 with h | h
    · exact aliveAt_prefix_free hT hu1.1 hu2.1 h
    · exact (aliveAt_prefix_free hT hu2.1 hu1.1 h).symm
  refine Set.ncard_le_ncard_of_injOn f hf_mem hf_inj ?_
  exact (aliveAt_finite hfin s').subset fun u hu => hu.1

/-- For a fixed final time, the ancestor set is locally constant on the right at every time. -/
lemma ancestorsAt_eventually_right_of_any {T : Tree}
    (hfin : ∀ t : ℝ≥0, (bornBy T t).Finite) (s t : ℝ≥0) :
    ∀ᶠ s' in 𝓝[>] s,
      ancestorsAt (treeLife T) (treeSplit T) s' t =
        ancestorsAt (treeLife T) (treeSplit T) s t := by
  filter_upwards [aliveAt_eventually_right hfin s] with s' hs'
  simp [ancestorsAt, hs']

/-- For a fixed final time and `s < t`, the ancestor set is locally constant on the right at `s`. -/
lemma ancestorsAt_eventually_right {T : Tree}
    (hfin : ∀ t : ℝ≥0, (bornBy T t).Finite) {s t : ℝ≥0} (hst : s < t) :
    ∀ᶠ s' in 𝓝[>] s,
      ancestorsAt (treeLife T) (treeSplit T) s' t =
        ancestorsAt (treeLife T) (treeSplit T) s t := by
  have _ := hst
  exact ancestorsAt_eventually_right_of_any hfin s t

/-- For a fixed final time, the ancestor set is locally constant on the left at every time. -/
lemma ancestorsAt_eventually_left {T : Tree}
    (hfin : ∀ t : ℝ≥0, (bornBy T t).Finite) (s t : ℝ≥0) :
    ∃ a : Set (List Bool), ∀ᶠ s' in 𝓝[<] s,
      ancestorsAt (treeLife T) (treeSplit T) s' t = a := by
  obtain ⟨aSet, ha⟩ := aliveAt_eventually_left hfin s
  refine ⟨{u | u ∈ aSet ∧ ∃ v ∈ aliveAt (treeLife T) (treeSplit T) t, u <+: v}, ?_⟩
  filter_upwards [ha] with s' hs'
  simp [ancestorsAt, hs']

/-- For a fixed final time, the ancestor count is a pure jump path. -/
lemma isPureJumpPath_ancestorsAt_ncard {T : Tree}
    (hfin : ∀ t : ℝ≥0, (bornBy T t).Finite) (t : ℝ≥0) :
    IsPureJumpPath fun s : ℝ≥0 =>
      (ancestorsAt (treeLife T) (treeSplit T) s t).ncard := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · filter_upwards [ancestorsAt_eventually_right_of_any hfin s t] with s' hs'
    rw [hs']
  · obtain ⟨a, ha⟩ := ancestorsAt_eventually_left hfin s t
    exact ⟨a.ncard, ha.mono fun s' hs' => by rw [hs']⟩

end Kallenberg.Internal.JumpProcess
