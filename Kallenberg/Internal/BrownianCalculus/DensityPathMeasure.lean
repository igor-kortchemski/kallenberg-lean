/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.NNRat.Floor
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.Order.T5
public import Kallenberg.Conditioning.ProjectiveLimits
public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange

/-! # Auxiliary results: existence of a measure with a given density process on a space of paths

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.ChangeOfMeasure`.

The laws `Z_n · P`, restricted to the rational times `q ≤ n`, are consistent, so they have a
projective limit on `ℚ≥0 → S`. It is carried back to the space of paths by the limits from the right
along the rationals. The set of the functions on `ℚ≥0` that come from a path is described by
conditions on `[0, n]`, one for each `n`, each of them measurable. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

/-! ### Limits along the rational times -/

section Rational

variable {S : Type*} [TopologicalSpace S]

private lemma denseRange_nnratCast : DenseRange fun q : ℚ≥0 ↦ (q : ℝ≥0) := by
  refine dense_of_exists_between fun a b hab ↦ ?_
  obtain ⟨q, hq, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 hab
  lift q to ℚ≥0 using hq
  have he : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by positivity)]
    norm_cast
  rw [he] at h1 h2
  exact ⟨_, ⟨q, rfl⟩, h1, h2⟩

private lemma neBot_comap_nhdsGT (t : ℝ≥0) : NeBot (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) := by
  refine comap_neBot_iff.2 fun O hO ↦ ?_
  obtain ⟨v, hv, hvO⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hO
  obtain ⟨_, ⟨q, rfl⟩, h1, h2⟩ := denseRange_nnratCast.exists_between hv
  exact ⟨q, hvO ⟨h1, h2⟩⟩

/-- The limits from the right, along the rational times, of a function on `ℚ≥0`. -/
private noncomputable def rightReg [Nonempty S] (y : ℚ≥0 → S) (t : ℝ≥0) : S :=
  limUnder (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) y

private lemma rightReg_eq [Nonempty S] [T2Space S] {y : ℚ≥0 → S} {t : ℝ≥0} {a : S}
    (h : Tendsto y (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 a)) : rightReg y t = a := by
  have := neBot_comap_nhdsGT t
  exact h.limUnder_eq

private lemma rightReg_restrict [Nonempty S] [T2Space S] {x : ℝ≥0 → S} (hx : IsRightContinuous x) :
    rightReg (fun q : ℚ≥0 ↦ x q) = x :=
  funext fun t ↦ rightReg_eq ((hx t).tendsto.comp tendsto_comap)

/-- A limit along the rational times passes to the function of the limits from the right. -/
private lemma tendsto_of_tendsto_comap [RegularSpace S] {y : ℚ≥0 → S} {g : ℝ≥0 → S}
    (hg : ∀ s, Tendsto y (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] s)) (𝓝 (g s))) {I : Set ℝ≥0} (hI : IsOpen I) {t : ℝ≥0} {a : S}
    (h : Tendsto y (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[I] t)) (𝓝 a)) : Tendsto g (𝓝[I] t) (𝓝 a) := by
  refine (closed_nhds_basis a).tendsto_right_iff.2 fun V hV ↦ ?_
  obtain ⟨W, hW, hWV⟩ := mem_comap.1 (h hV.1)
  have hW' : ∀ᶠ s in 𝓝[I] t, ∀ᶠ u in 𝓝[I] s, u ∈ W := eventually_eventually_nhdsWithin.2 hW
  filter_upwards [hW', self_mem_nhdsWithin] with s hs hsI
  rw [hI.nhdsWithin_eq hsI] at hs
  have := neBot_comap_nhdsGT s
  exact hV.2.mem_of_tendsto (hg s) (mem_comap.2 ⟨W, mem_nhdsWithin_of_mem_nhds hs, hWV⟩)

end Rational

/-! ### Oscillations along chains of rational times -/

section Chain

variable {S : Type*} [MetricSpace S]

/-- If the chains of `ε`-oscillations have a bounded length, for every `ε`, then the limit exists.
-/
private lemma exists_tendsto_of_isChain [CompleteSpace S] {D : Type*} {y : D → S} {l : Filter D} [l.NeBot] {A : Set D} (hA : A ∈ l)
    {r : D → D → Prop} (hr : ∀ b ∈ A, ∀ᶠ q in l, r q b)
    (h : ∀ ε > 0, ∃ m : ℕ, ∀ L : List D, L.IsChain (fun p q ↦ r p q ∧ p ∈ A ∧ q ∈ A ∧ ε < dist (y p) (y q)) → L.length ≤ m) :
    ∃ a, Tendsto y l (𝓝 a) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance, ?_⟩
  by_contra! hcon
  obtain ⟨ε, hε, hcon⟩ := hcon
  obtain ⟨m, hm⟩ := h (ε / 3) (by positivity)
  have key (k : ℕ) : ∃ b ∈ A, ∃ L : List D, L.length = k ∧
      (b :: L).IsChain (fun p q ↦ r p q ∧ p ∈ A ∧ q ∈ A ∧ ε / 3 < dist (y p) (y q)) := by
    induction k with
    | zero =>
      obtain ⟨b, hb⟩ := nonempty_of_mem hA
      exact ⟨b, hb, [], rfl, .singleton _⟩
    | succ k ih =>
      obtain ⟨b, hb, L, hL, hc⟩ := ih
      have hT : {q | r q b ∧ q ∈ A} ∈ l := (hr b hb).and hA
      obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨p', hp', rfl⟩, hpp⟩ := hcon _ (image_mem_map hT)
      have h3 : ε / 3 < dist (y p) (y b) ∨ ε / 3 < dist (y p') (y b) := by
        by_contra! hn
        have := dist_triangle_right (y p) (y p') (y b)
        linarith [hn.1, hn.2]
      rcases h3 with h3 | h3
      · exact ⟨p, hp.2, b :: L, by simp [hL], List.isChain_cons_cons.2 ⟨⟨hp.1, hp.2, hb, h3⟩, hc⟩⟩
      · exact ⟨p', hp'.2, b :: L, by simp [hL], List.isChain_cons_cons.2 ⟨⟨hp'.1, hp'.2, hb, h3⟩, hc⟩⟩
  obtain ⟨b, -, L, hL, hc⟩ := key m
  have := hm _ hc
  simp [hL] at this

/-- The relation between two consecutive rational times of a chain of `ε`-oscillations before time
`n`. -/
private def OscStep (n : ℕ) (ε : ℝ) (y : ℚ≥0 → S) (p q : ℚ≥0) : Prop :=
  p < q ∧ q ≤ n ∧ ε < dist (y p) (y q)

/-- The functions on `ℚ≥0` with bounded chains of oscillations before time `n`. -/
private def cadlagGood (S : Type*) [MetricSpace S] (n : ℕ) : Set (ℚ≥0 → S) :=
  {y | ∀ k : ℕ, ∃ m : ℕ, ∀ L : List ℚ≥0, L.IsChain (OscStep n (1 / ((k : ℝ) + 1)) y) → L.length ≤ m}

private lemma exists_length_le_of_mem {n : ℕ} {y : ℚ≥0 → S} (hy : y ∈ cadlagGood S n) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ L : List ℚ≥0, L.IsChain (OscStep n ε y) → L.length ≤ m := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := hy k
  exact ⟨m, fun L hL ↦ hm L (hL.imp fun p q h ↦ ⟨h.1, h.2.1, hk.trans h.2.2⟩)⟩

/-- A chain of oscillations has at most one time in each interval where the oscillation is small. -/
private lemma length_le_card {n : ℕ} {ε : ℝ} {x : ℝ≥0 → S} (L : List ℚ≥0) :
    ∀ F : Finset (Set ℝ≥0), (∀ C ∈ F, C.OrdConnected ∧ ∀ s ∈ C, ∀ t ∈ C, dist (x s) (x t) ≤ ε) → (∀ q ∈ L, ∃ C ∈ F, (q : ℝ≥0) ∈ C) →
      L.IsChain (OscStep n ε fun q : ℚ≥0 ↦ x q) → L.length ≤ F.card := by
  classical
  induction L with
  | nil => intros; simp
  | cons a L ih =>
    intro F hF hcov hc
    obtain ⟨C, hCF, haC⟩ := hcov a (by simp)
    have hcL : L.IsChain (OscStep n ε fun q : ℚ≥0 ↦ x q) := hc.tail
    have hnot : ∀ q ∈ L, (q : ℝ≥0) ∉ C := by
      cases L with
      | nil => simp
      | cons b L =>
        intro q hq hqC
        have hab := (List.isChain_cons_cons.1 hc).1
        have hbq : b ≤ q := by
          have hp : (b :: L).Pairwise (· < ·) := List.isChain_iff_pairwise.1 (hcL.imp fun p q h ↦ h.1)
          rcases List.mem_cons.1 hq with rfl | hq
          · exact le_rfl
          · exact ((List.pairwise_cons.1 hp).1 q hq).le
        have hbC : (b : ℝ≥0) ∈ C := (hF C hCF).1.out haC hqC ⟨NNRat.cast_le.2 hab.1.le, NNRat.cast_le.2 hbq⟩
        exact absurd ((hF C hCF).2 _ haC _ hbC) (not_le.2 hab.2.2)
    have := ih (F.erase C) (fun C' hC' ↦ hF C' (Finset.mem_of_mem_erase hC')) (fun q hq ↦ by
      obtain ⟨C', hC', hqC'⟩ := hcov q (List.mem_cons_of_mem _ hq)
      exact ⟨C', Finset.mem_erase.2 ⟨fun h ↦ hnot q hq (h ▸ hqC'), hC'⟩, hqC'⟩) hcL
    rw [Finset.card_erase_of_mem hCF] at this
    have h1 : 0 < F.card := Finset.card_pos.2 ⟨C, hCF⟩
    simp only [List.length_cons]
    omega

/-- A path with left limits, right-continuous, has small oscillations on finitely many intervals
that cover `[0, n]`. -/
private lemma exists_finset_cover {x : ℝ≥0 → S} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ F : Finset (Set ℝ≥0), (∀ C ∈ F, C.OrdConnected ∧ ∀ s ∈ C, ∀ t ∈ C, dist (x s) (x t) ≤ ε) ∧
      ∀ s ∈ Set.Icc 0 (n : ℝ≥0), ∃ C ∈ F, s ∈ C := by
  classical
  refine isCompact_Icc.induction_on (p := fun A ↦ ∃ F : Finset (Set ℝ≥0),
    (∀ C ∈ F, C.OrdConnected ∧ ∀ s ∈ C, ∀ t ∈ C, dist (x s) (x t) ≤ ε) ∧ ∀ s ∈ A, ∃ C ∈ F, s ∈ C) ⟨∅, by simp, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨F, hF, h⟩
    exact ⟨F, hF, fun u hu ↦ h u (hst hu)⟩
  · rintro s t ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    refine ⟨F ∪ F', fun C hC ↦ (Finset.mem_union.1 hC).elim (hF C) (hF' C), ?_⟩
    rintro u (hu | hu)
    · obtain ⟨C, hC, huC⟩ := h u hu
      exact ⟨C, Finset.mem_union_left _ hC, huC⟩
    · obtain ⟨C, hC, huC⟩ := h' u hu
      exact ⟨C, Finset.mem_union_right _ hC, huC⟩
  · intro t _
    obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT t
    have h1 : ∀ᶠ s in 𝓝 t, t < s → dist (x s) (x t) < ε / 2 :=
      eventually_nhdsWithin_iff.1 ((hx.isRightContinuous t).tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
    have h2 : ∀ᶠ s in 𝓝 t, s < t → dist (x s) l < ε / 2 :=
      eventually_nhdsWithin_iff.1 (hl.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
    let W : Set ℝ≥0 := {s | (t < s → dist (x s) (x t) < ε / 2) ∧ (s < t → dist (x s) l < ε / 2)}
    have hW : W ∈ 𝓝 t := h1.and h2
    let U := W.ordConnectedComponent t
    have hU : U ∈ 𝓝 t := Set.ordConnectedComponent_mem_nhds.2 hW
    have hUW : U ⊆ W := Set.ordConnectedComponent_subset
    have hUo : U.OrdConnected := inferInstance
    refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, {U ∩ Set.Ici t, U ∩ Set.Iio t}, ?_, fun s hs ↦ ?_⟩
    · intro C hC
      rcases Finset.mem_insert.1 hC with rfl | hC
      · refine ⟨hUo.inter Set.ordConnected_Ici, fun s hs u hu ↦ ?_⟩
        have hd {s : ℝ≥0} (hs : s ∈ U ∩ Set.Ici t) : dist (x s) (x t) < ε / 2 := by
          rcases (Set.mem_Ici.1 hs.2).eq_or_lt with h | h
          · rw [← h, dist_self]
            exact half_pos hε
          · exact (hUW hs.1).1 h
        linarith [dist_triangle_right (x s) (x u) (x t), hd hs, hd hu]
      · rw [Finset.mem_singleton.1 hC]
        refine ⟨hUo.inter Set.ordConnected_Iio, fun s hs u hu ↦ ?_⟩
        linarith [dist_triangle_right (x s) (x u) l, (hUW hs.1).2 hs.2, (hUW hu.1).2 hu.2]
    · rcases le_or_gt t s with h | h
      · exact ⟨U ∩ Set.Ici t, by simp, hs, h⟩
      · exact ⟨U ∩ Set.Iio t, by simp, hs, h⟩

private lemma restrict_mem_cadlagGood {x : ℝ≥0 → S} (hx : IsCadlag x) (n : ℕ) : (fun q : ℚ≥0 ↦ x q) ∈ cadlagGood S n := by
  intro k
  obtain ⟨F, hF, hcov⟩ := exists_finset_cover hx (ε := 1 / ((k : ℝ) + 1)) (by positivity) n
  refine ⟨F.card + 1, fun L hL ↦ ?_⟩
  cases L with
  | nil => simp
  | cons a L =>
    have hle : ∀ q ∈ L, q ≤ (n : ℚ≥0) := by
      clear hcov
      induction L generalizing a with
      | nil => simp
      | cons b L ih =>
        have h := List.isChain_cons_cons.1 hL
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact h.1.2.1
        · exact ih b h.2 q hq
    have := length_le_card L F hF (fun q hq ↦ hcov q ⟨zero_le, by exact_mod_cast hle q hq⟩) hL.tail
    simpa using this

private lemma isCadlag_rightReg [CompleteSpace S] [Nonempty S] {y : ℚ≥0 → S} (hy : ∀ n, y ∈ cadlagGood S n) : IsCadlag (rightReg y) := by
  have hR (t : ℝ≥0) : ∃ a, Tendsto y (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 a) := by
    have := neBot_comap_nhdsGT t
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine exists_tendsto_of_isChain (A := {q | t < (q : ℝ≥0) ∧ (q : ℝ≥0) < n}) (r := fun p q ↦ p < q)
      (preimage_mem_comap (Ioo_mem_nhdsGT hn)) (fun b hb ↦ ?_) fun ε hε ↦ ?_
    · filter_upwards [preimage_mem_comap (Ioo_mem_nhdsGT hb.1)] with q hq
      exact NNRat.cast_lt.1 hq.2
    · obtain ⟨m, hm⟩ := exists_length_le_of_mem (hy n) hε
      exact ⟨m, fun L hL ↦ hm L (hL.imp fun p q h ↦ ⟨h.1, by exact_mod_cast h.2.2.1.2.le, h.2.2.2⟩)⟩
  have hL (t : ℝ≥0) : ∃ a, Tendsto y (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[<] t)) (𝓝 a) := by
    rcases (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[<] t)).eq_or_neBot with h | h
    · exact ⟨y 0, by rw [h]; exact tendsto_bot⟩
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine exists_tendsto_of_isChain (A := {q | (q : ℝ≥0) < t}) (r := fun p q ↦ q < p)
      (preimage_mem_comap self_mem_nhdsWithin) (fun b hb ↦ ?_) fun ε hε ↦ ?_
    · filter_upwards [preimage_mem_comap (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (Set.mem_ofPred_eq ▸ hb)))] with q hq
      exact NNRat.cast_lt.1 hq
    · obtain ⟨m, hm⟩ := exists_length_le_of_mem (hy n) hε
      refine ⟨m, fun L hL ↦ ?_⟩
      rw [← List.length_reverse]
      refine hm _ (List.isChain_reverse.2 (hL.imp fun p q h ↦ ⟨h.1, ?_, by rw [dist_comm]; exact h.2.2.2⟩))
      have h1 : (p : ℝ≥0) < n := lt_trans h.2.1 hn
      exact_mod_cast h1.le
  have hg (s : ℝ≥0) : Tendsto y (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] s)) (𝓝 (rightReg y s)) := by
    obtain ⟨a, ha⟩ := hR s
    rwa [rightReg_eq ha]
  refine ⟨fun t ↦ tendsto_of_tendsto_comap hg isOpen_Ioi (hg t), fun t ↦ ?_⟩
  obtain ⟨a, ha⟩ := hL t
  exact ⟨a, tendsto_of_tendsto_comap hg isOpen_Iio ha⟩

/-- The functions on `ℚ≥0` that are uniformly continuous before time `n`. -/
private def continuousGood (S : Type*) [MetricSpace S] (n : ℕ) : Set (ℚ≥0 → S) :=
  {y | ∀ k : ℕ, ∃ j : ℕ, ∀ p q : ℚ≥0, p ≤ n → q ≤ n → dist (p : ℝ≥0) (q : ℝ≥0) < 1 / ((j : ℝ) + 1) →
    dist (y p) (y q) ≤ 1 / ((k : ℝ) + 1)}

private lemma restrict_mem_continuousGood {x : ℝ≥0 → S} (hx : Continuous x) (n : ℕ) : (fun q : ℚ≥0 ↦ x q) ∈ continuousGood S n := by
  intro k
  have hu : UniformContinuousOn x (Set.Icc 0 (n : ℝ≥0)) := isCompact_Icc.uniformContinuousOn_of_continuous hx.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  exact ⟨j, fun p q hp hq hpq ↦ (h p ⟨zero_le, by exact_mod_cast hp⟩ q ⟨zero_le, by exact_mod_cast hq⟩ (hpq.trans hj)).le⟩

private lemma continuous_rightReg [CompleteSpace S] [Nonempty S] {y : ℚ≥0 → S} (hy : ∀ n, y ∈ continuousGood S n) :
    Continuous (rightReg y) := by
  have hR (t : ℝ≥0) : ∃ a, Tendsto y (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝 t)) (𝓝 a) := by
    have : NeBot (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝 t)) := (neBot_comap_nhdsGT t).mono (comap_mono nhdsWithin_le_nhds)
    obtain ⟨n, hn⟩ := exists_nat_gt t
    rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨j, hj⟩ := hy n k
    have hT : {q : ℚ≥0 | (q : ℝ≥0) < n ∧ dist (q : ℝ≥0) t < 1 / ((j : ℝ) + 1) / 2} ∈ comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝 t) :=
      preimage_mem_comap (inter_mem (Iio_mem_nhds hn) (Metric.ball_mem_nhds t (by positivity)))
    refine ⟨_, image_mem_map hT, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    refine (hj p q (by exact_mod_cast hp.1.le) (by exact_mod_cast hq.1.le) ?_).trans_lt hk
    linarith [dist_triangle_right (p : ℝ≥0) (q : ℝ≥0) t, hp.2, hq.2]
  have hg (s : ℝ≥0) {a : S} (ha : Tendsto y (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝 s)) (𝓝 a)) : rightReg y s = a :=
    rightReg_eq (ha.mono_left (comap_mono nhdsWithin_le_nhds))
  have hg' (s : ℝ≥0) : Tendsto y (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] s)) (𝓝 (rightReg y s)) := by
    obtain ⟨a, ha⟩ := hR s
    rw [hg s ha]
    exact ha.mono_left (comap_mono nhdsWithin_le_nhds)
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  obtain ⟨a, ha⟩ := hR t
  have := tendsto_of_tendsto_comap hg' isOpen_univ (t := t) (a := a) (by rwa [nhdsWithin_univ])
  rwa [nhdsWithin_univ, ← hg t ha] at this

end Chain

/-! ### Measurability before an integer time -/

section Measurability

variable {S : Type*} [MeasurableSpace S]

/-- The restriction to the rational times `q ≤ n`. -/
private def ratProj (S : Type*) (n : ℕ) (y : ℚ≥0 → S) : {q : ℚ≥0 // q ≤ n} → S := fun q ↦ y q

/-- The σ-field on `ℚ≥0 → S` generated by the rational times `q ≤ n`. -/
private abbrev ratSigma (S : Type*) [MeasurableSpace S] (n : ℕ) : MeasurableSpace (ℚ≥0 → S) :=
  MeasurableSpace.comap (ratProj S n) inferInstance

private lemma measurable_ratProj (n : ℕ) : Measurable (ratProj S n) := by
  unfold ratProj
  fun_prop

private lemma measurable_eval_ratSigma {n : ℕ} {q : ℚ≥0} (hq : q ≤ n) : Measurable[ratSigma S n] fun y : ℚ≥0 → S ↦ y q :=
  (measurable_pi_apply (⟨q, hq⟩ : {q : ℚ≥0 // q ≤ n})).comp (comap_measurable (ratProj S n))

variable [MetricSpace S] [SecondCountableTopology S] [BorelSpace S]

private lemma measurable_dist_ratSigma {n : ℕ} {p q : ℚ≥0} (hp : p ≤ n) (hq : q ≤ n) :
    Measurable[ratSigma S n] fun y : ℚ≥0 → S ↦ dist (y p) (y q) := by
  let := ratSigma S n
  exact Measurable.dist (measurable_eval_ratSigma hp) (measurable_eval_ratSigma hq)

private lemma measurableSet_oscStep (n : ℕ) (ε : ℝ) (p q : ℚ≥0) : MeasurableSet[ratSigma S n] {y : ℚ≥0 → S | OscStep n ε y p q} := by
  by_cases h : p < q ∧ q ≤ n
  · have : {y : ℚ≥0 → S | OscStep n ε y p q} = (fun y : ℚ≥0 → S ↦ dist (y p) (y q)) ⁻¹' Set.Ioi ε := by
      ext y
      simp [OscStep, h.1, h.2]
    rw [this]
    exact measurable_dist_ratSigma (h.1.le.trans h.2) h.2 measurableSet_Ioi
  · have : {y : ℚ≥0 → S | OscStep n ε y p q} = ∅ := by
      ext y
      simp only [OscStep, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' ↦ h ⟨h'.1, h'.2.1⟩
    rw [this]
    exact @MeasurableSet.empty _ (ratSigma S n)

private lemma measurableSet_isChain (n : ℕ) (ε : ℝ) (L : List ℚ≥0) :
    MeasurableSet[ratSigma S n] {y : ℚ≥0 → S | L.IsChain (OscStep n ε y)} := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L =>
      simp only [List.isChain_cons_cons]
      exact @MeasurableSet.inter _ (ratSigma S n) _ _ (measurableSet_oscStep n ε a b) ih

private lemma measurableSet_cadlagGood (n : ℕ) : MeasurableSet[ratSigma S n] (cadlagGood S n) := by
  have : cadlagGood S n = ⋂ k : ℕ, ⋃ m : ℕ, ⋂ L : List ℚ≥0, ⋂ _ : ¬ L.length ≤ m,
      {y : ℚ≥0 → S | L.IsChain (OscStep n (1 / ((k : ℝ) + 1)) y)}ᶜ := by
    ext y
    simp only [cadlagGood, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_compl_iff]
    exact forall_congr' fun k ↦ exists_congr fun m ↦ forall_congr' fun L ↦ not_imp_not.symm
  rw [this]
  let :=ratSigma S n
  exact .iInter fun k ↦ .iUnion fun m ↦ .iInter fun L ↦ .iInter fun _ ↦ (measurableSet_isChain n _ L).compl

private lemma measurableSet_continuousGood (n : ℕ) : MeasurableSet[ratSigma S n] (continuousGood S n) := by
  have : continuousGood S n = ⋂ k : ℕ, ⋃ j : ℕ, ⋂ p : ℚ≥0, ⋂ q : ℚ≥0, ⋂ _ : p ≤ n, ⋂ _ : q ≤ n,
      ⋂ _ : dist (p : ℝ≥0) (q : ℝ≥0) < 1 / ((j : ℝ) + 1), (fun y : ℚ≥0 → S ↦ dist (y p) (y q)) ⁻¹' Set.Iic (1 / ((k : ℝ) + 1)) := by
    ext y
    simp only [continuousGood, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage, Set.mem_Iic]
  rw [this]
  let :=ratSigma S n
  exact .iInter fun k ↦ .iUnion fun j ↦ .iInter fun p ↦ .iInter fun q ↦ .iInter fun hp ↦ .iInter fun hq ↦ .iInter fun _ ↦
    measurable_dist_ratSigma hp hq measurableSet_Iic

private lemma measurable_rightReg_apply [CompleteSpace S] [Nonempty S] {n : ℕ} {t : ℝ≥0} (ht : t < n) :
    Measurable[ratSigma S n] fun y : ℚ≥0 → S ↦ rightReg y t := by
  have h (y : ℚ≥0 → S) : rightReg y t =
      limUnder (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) fun q ↦ if q ≤ (n : ℚ≥0) then y q else y 0 := by
    unfold rightReg limUnder
    congr 1
    refine map_congr ?_
    filter_upwards [preimage_mem_comap (Ioo_mem_nhdsGT ht)] with q hq
    have hq2 : (q : ℝ≥0) < n := hq.2
    rw [ite_eq_left (by exact_mod_cast hq2.le)]
  simp_rw [h]
  let :=ratSigma S n
  refine (StronglyMeasurable.limUnder fun q ↦ Measurable.stronglyMeasurable ?_).measurable
  split_ifs with hq
  · exact measurable_eval_ratSigma hq
  · exact measurable_eval_ratSigma zero_le

end Measurability

/-! ### The laws at integer times -/

section Laws

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}

private lemma withDensity_apply_eq (hZ : Martingale Z 𝓕 P) (h0 : ∀ t, ∀ᵐ x ∂P, 0 ≤ Z t x) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) :
    P.withDensity (fun x ↦ ENNReal.ofReal (Z t x)) A = ∫⁻ x in A, ENNReal.ofReal (Z s x) ∂P := by
  rw [withDensity_apply _ (𝓕.le s A hA), ← ofReal_integral_eq_lintegral_ofReal (hZ.integrable t).integrableOn (ae_restrict_of_ae (h0 t)),
    ← ofReal_integral_eq_lintegral_ofReal (hZ.integrable s).integrableOn (ae_restrict_of_ae (h0 s)), hZ.setIntegral_eq hst hA]

private lemma isProbabilityMeasure_withDensity (hZ : Martingale Z 𝓕 P) (h0 : ∀ t, ∀ᵐ x ∂P, 0 ≤ Z t x) (h1 : ∀ᵐ x ∂P, Z 0 x = 1)
    (t : ℝ≥0) : IsProbabilityMeasure (P.withDensity fun x ↦ ENNReal.ofReal (Z t x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply_eq hZ h0 (zero_le : 0 ≤ t) MeasurableSet.univ, Measure.restrict_univ,
    lintegral_congr_ae (g := fun _ ↦ 1) (h1.mono fun x hx ↦ by simp [hx])]
  simp

end Laws

/-! ### The existence theorem for a class of paths -/

section Existence

variable {S : Type*} [MeasurableSpace S]

private lemma measurable_pathInduced_eval {C : (ℝ≥0 → S) → Prop} {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[Filtration.pathInduced C t] fun x : {x : ℝ≥0 → S // C x} ↦ x.1 s := by
  refine measurable_iff_comap_le.2 ?_
  exact le_iSup₂_of_le (f := fun (j : ℝ≥0) (_ : j ≤ t) ↦ MeasurableSpace.comap (fun x : {x : ℝ≥0 → S // C x} ↦ x.1 j) _) s hst le_rfl

private lemma measurable_ratProj_restrict (C : (ℝ≥0 → S) → Prop) (n : ℕ) :
    Measurable[Filtration.pathInduced C (n : ℝ≥0)] fun x : {x : ℝ≥0 → S // C x} ↦ ratProj S n fun q ↦ x.1 q := by
  let :=Filtration.pathInduced C (n : ℝ≥0)
  exact Measurable.of_eval fun q ↦ measurable_pathInduced_eval (by exact_mod_cast q.2)

/-- Project helper interface for the proof of [kallenberg2021], Lemma 19.19: for a class `C` of
right-continuous paths that is described, on the rational times, by a sequence of measurable
conditions, the `n`-th one on the times `q ≤ n`. -/
private theorem exists_isLocalDensity_of_good [MetricSpace S] [SecondCountableTopology S] [BorelSpace S] [CompleteSpace S]
    {C : (ℝ≥0 → S) → Prop} (hC : ∀ x, C x → IsRightContinuous x) (hconst : ∀ a : S, C fun _ ↦ a) {G : ℕ → Set (ℚ≥0 → S)}
    (hGm : ∀ n, MeasurableSet[ratSigma S n] (G n)) (hG : ∀ x, C x → ∀ n, (fun q : ℚ≥0 ↦ x q) ∈ G n)
    (hGC : ∀ [Nonempty S] (y : ℚ≥0 → S), (∀ n, y ∈ G n) → C (rightReg y)) {P : Measure {x : ℝ≥0 → S // C x}} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → {x : ℝ≥0 → S // C x} → ℝ} (hZ : Martingale Z (Filtration.pathInduced C) P) (h0 : ∀ t, ∀ᵐ x ∂P, 0 ≤ Z t x)
    (h1 : ∀ᵐ x ∂P, Z 0 x = 1) :
    ∃ Q : Measure {x : ℝ≥0 → S // C x}, IsProbabilityMeasure Q ∧ IsLocalDensity (Filtration.pathInduced C) P Q Z := by
  classical
  obtain ⟨x₀⟩ : Nonempty {x : ℝ≥0 → S // C x} := nonempty_of_isProbabilityMeasure P
  have hS : Nonempty S := ⟨x₀.1 0⟩
  -- the law at time `n`, and its image on the rational times
  let ν (n : ℕ) : Measure {x : ℝ≥0 → S // C x} := P.withDensity fun x ↦ ENNReal.ofReal (Z n x)
  have hν (n : ℕ) : IsProbabilityMeasure (ν n) := isProbabilityMeasure_withDensity hZ h0 h1 n
  let R (x : {x : ℝ≥0 → S // C x}) : ℚ≥0 → S := fun q ↦ x.1 q
  have hR : Measurable R := Measurable.of_eval fun q ↦ (measurable_pi_apply _).comp measurable_subtype_coe
  have hRn (n : ℕ) : Measurable fun x ↦ ratProj S n (R x) := (measurable_ratProj n).comp hR
  let μ (n : ℕ) : Measure ({q : ℚ≥0 // q ≤ n} → S) := (ν n).map fun x ↦ ratProj S n (R x)
  have hμ (n : ℕ) : IsProbabilityMeasure (μ n) := inferInstanceAs (IsProbabilityMeasure ((ν n).map _))
  -- the projective limit
  have hcast {k n : ℕ} (hkn : k ≤ n) : (k : ℚ≥0) ≤ n := by exact_mod_cast hkn
  let π {k n : ℕ} (hkn : k ≤ n) (z : {q : ℚ≥0 // q ≤ n} → S) : {q : ℚ≥0 // q ≤ k} → S := fun q ↦ z ⟨q, q.2.trans (hcast hkn)⟩
  have hπ {k n : ℕ} (hkn : k ≤ n) : Measurable (π hkn) := Measurable.of_eval fun q ↦ measurable_pi_apply _
  obtain ⟨ρ, hρ, hρn⟩ := Kallenberg.exists_measure_map_eq_of_section (S := ℚ≥0 → S) (X := fun n ↦ {q : ℚ≥0 // q ≤ n} → S)
    (π := fun n ↦ ratProj S n) measurable_ratProj (ρ := fun hkn ↦ π hkn) (fun hkn ↦ hπ hkn) (fun _ _ ↦ rfl)
    (h := fun s q ↦ s.1 ⌈q⌉₊ ⟨q, Nat.le_ceil q⟩)
    (Measurable.of_eval fun q ↦ (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_subtype_coe))
    (fun s n ↦ funext fun q ↦ (congrFun (s.2 (Nat.ceil_le.2 q.2)) ⟨q, Nat.le_ceil _⟩).symm) μ (fun {k n} hkn ↦ by
      ext B hB
      have hB' : MeasurableSet[Filtration.pathInduced C (k : ℝ≥0)] ((fun x ↦ ratProj S k (R x)) ⁻¹' B) := measurable_ratProj_restrict C k hB
      rw [Measure.map_apply (hπ hkn) hB, Measure.map_apply (hRn n) (hπ hkn hB), Measure.map_apply (hRn k) hB]
      change ν n ((fun x ↦ ratProj S k (R x)) ⁻¹' B) = _
      rw [withDensity_apply_eq hZ h0 (by exact_mod_cast hkn : (k : ℝ≥0) ≤ n) hB', withDensity_apply_eq hZ h0 le_rfl hB'])
  have hle (n : ℕ) : ratSigma S n ≤ (inferInstance : MeasurableSpace (ℚ≥0 → S)) := (measurable_ratProj n).comap_le
  have hρν (n : ℕ) {A : Set (ℚ≥0 → S)} (hA : MeasurableSet[ratSigma S n] A) : ρ A = ν n (R ⁻¹' A) := by
    obtain ⟨B, hB, rfl⟩ := hA
    rw [← Measure.map_apply (measurable_ratProj n) hB, hρn n, Measure.map_apply (hRn n) hB]
    rfl
  -- the projective limit is carried by the restrictions of paths
  have hgood : ∀ᵐ y ∂ρ, ∀ n, y ∈ G n := by
    refine ae_all_iff.2 fun n ↦ ?_
    refine (prob_compl_eq_zero_iff (hle n _ (hGm n))).2 ?_
    rw [hρν n (hGm n), show R ⁻¹' G n = Set.univ from Set.eq_univ_of_forall fun x ↦ hG x.1 x.2 n, measure_univ]
  have hGall : MeasurableSet {y : ℚ≥0 → S | ∀ n, y ∈ G n} := by
    rw [Set.ofPred_forall]
    exact .iInter fun n ↦ hle n _ (hGm n)
  -- the regularization
  have hreg : Measurable (rightReg : (ℚ≥0 → S) → ℝ≥0 → S) := Measurable.of_eval fun t ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact (measurable_rightReg_apply hn).mono (hle n) le_rfl
  let Φ (y : ℚ≥0 → S) : {x : ℝ≥0 → S // C x} := if h : ∀ n, y ∈ G n then ⟨rightReg y, hGC y h⟩ else ⟨fun _ ↦ y 0, hconst _⟩
  have hΦv (y : ℚ≥0 → S) : (Φ y).1 = if ∀ n, y ∈ G n then rightReg y else fun _ ↦ y 0 := by
    by_cases h : ∀ n, y ∈ G n
    · simp only [Φ, dite_eq_left h, ite_eq_left h]
    · simp only [Φ, dite_eq_right h, ite_eq_right h]
  have hΦ : Measurable Φ := by
    refine measurable_comap_iff.2 ?_
    rw [show Subtype.val ∘ Φ = fun y ↦ if ∀ n, y ∈ G n then rightReg y else fun _ ↦ y 0 from funext hΦv]
    exact Measurable.ite hGall hreg (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  refine ⟨ρ.map Φ, inferInstance,hZ.stronglyAdapted, h0, fun t A hA ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt t
  -- the events of `𝓕 t` are read on the regularization, before time `n`
  let H : MeasurableSpace (ℝ≥0 → S) := ⨆ (j : ℝ≥0) (_ : j ≤ t), MeasurableSpace.comap (fun x : ℝ≥0 → S ↦ x j) inferInstance
  have hFH : Filtration.pathInduced C t ≤ MeasurableSpace.comap Subtype.val H := by
    refine iSup₂_le fun j hj ↦ ?_
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨(fun x : ℝ≥0 → S ↦ x j) ⁻¹' B,
      le_iSup₂ (f := fun (j : ℝ≥0) (_ : j ≤ t) ↦ MeasurableSpace.comap (fun x : ℝ≥0 → S ↦ x j) inferInstance) j hj _ ⟨B, hB, rfl⟩, rfl⟩
  have hHreg : H ≤ MeasurableSpace.map rightReg (ratSigma S n) := by
    refine iSup₂_le fun j hj ↦ ?_
    rintro _ ⟨B, hB, rfl⟩
    exact measurable_rightReg_apply (hj.trans_lt hn) hB
  obtain ⟨B, hB, rfl⟩ := hFH A hA
  have hB' : MeasurableSet[ratSigma S n] (rightReg ⁻¹' B) := hHreg B hB
  rw [Measure.map_apply hΦ ((Filtration.pathInduced C).le t _ hA)]
  have hae : Φ ⁻¹' (Subtype.val ⁻¹' B) =ᵐ[ρ] (rightReg ⁻¹' B : Set (ℚ≥0 → S)) := by
    filter_upwards [hgood] with y hy
    refine propext ?_
    change (Φ y).1 ∈ B ↔ rightReg y ∈ B
    rw [hΦv, ite_eq_left hy]
  rw [measure_congr hae, hρν n hB']
  have hRB : R ⁻¹' (rightReg ⁻¹' B) = Subtype.val ⁻¹' B := by
    ext x
    change rightReg (fun q : ℚ≥0 ↦ x.1 q) ∈ B ↔ x.1 ∈ B
    rw [rightReg_restrict (hC x.1 x.2)]
  rw [hRB]
  exact withDensity_apply_eq hZ h0 hn.le hA

end Existence

/-! ### Existence of the measure -/

section Targets

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]

/-- [kallenberg2021], Lemma 19.19: let `P` be a probability measure on the space of right-continuous
paths with left limits in a Polish space `S`, with the filtration `𝓕` induced by the coordinate
process, not completed. Every martingale `Z ≥ 0` for `P` and `𝓕`, with `Z_0 = 1`, is the density
process of a probability measure `Q`: `Q = Z_t · P` on `𝓕 t` for every `t`. The two conditions on
`Z` hold almost surely for `P`, at each time. -/
theorem exists_isLocalDensity_cadlagPath {P : Measure (CadlagPath S)} [IsProbabilityMeasure P] {Z : ℝ≥0 → CadlagPath S → ℝ}
    (hZ : Martingale Z (Filtration.pathInduced IsCadlag) P) (h0 : ∀ t, ∀ᵐ x ∂P, 0 ≤ Z t x) (h1 : ∀ᵐ x ∂P, Z 0 x = 1) :
    ∃ Q : Measure (CadlagPath S), IsProbabilityMeasure Q ∧ IsLocalDensity (Filtration.pathInduced IsCadlag) P Q Z := by
  let :=TopologicalSpace.upgradeIsCompletelyMetrizable S
  exact exists_isLocalDensity_of_good (fun x hx ↦ hx.isRightContinuous) (fun a ↦ IsCadlag.const) measurableSet_cadlagGood
    (fun x hx n ↦ restrict_mem_cadlagGood hx n) (fun y hy ↦ isCadlag_rightReg hy) hZ h0 h1

/-- [kallenberg2021], Lemma 19.19, for the space of continuous paths, as it is used in the proof of
Theorem 19.23. -/
theorem exists_isLocalDensity_continuousPath {P : Measure (ContinuousPath S)} [IsProbabilityMeasure P] {Z : ℝ≥0 → ContinuousPath S → ℝ}
    (hZ : Martingale Z (Filtration.pathInduced Continuous) P) (h0 : ∀ t, ∀ᵐ x ∂P, 0 ≤ Z t x) (h1 : ∀ᵐ x ∂P, Z 0 x = 1) :
    ∃ Q : Measure (ContinuousPath S), IsProbabilityMeasure Q ∧ IsLocalDensity (Filtration.pathInduced Continuous) P Q Z := by
  let :=TopologicalSpace.upgradeIsCompletelyMetrizable S
  exact exists_isLocalDensity_of_good (fun x hx ↦ hx.isRightContinuous) (fun a ↦ continuous_const) measurableSet_continuousGood
    (fun x hx n ↦ restrict_mem_continuousGood hx n) (fun y hy ↦ continuous_rightReg hy) hZ h0 h1

end Targets

end Kallenberg.Internal.BrownianCalculus
