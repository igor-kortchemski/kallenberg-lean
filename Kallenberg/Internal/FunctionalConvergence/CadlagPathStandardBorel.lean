/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Data.NNRat.Floor
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.Order.T5
public import Kallenberg.Internal.Measure.Topology
public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.PathMeasurability

/-! # Auxiliary results: the spaces of càdlàg paths are standard Borel

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathSpaceChecks`.

A càdlàg path on `ℝ≥0` is determined by its restriction to the rational times. The set of these
restrictions is described by countably many measurable conditions: the chains of oscillations before
each integer time are bounded, and the function is the restriction of its limits from the right. The
paths on `[0, 1]` are the paths on `ℝ≥0` that are constant after time `1`. -/

@[expose] public section

open Filter MeasureTheory
open scoped NNReal Topology unitInterval

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### Limits along the rational times -/

section Rational

variable {S : Type*} [TopologicalSpace S]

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
    (hg : ∀ s, Tendsto y (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] s)) (𝓝 (g s))) {J : Set ℝ≥0} (hJ : IsOpen J) {t : ℝ≥0} {a : S}
    (h : Tendsto y (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[J] t)) (𝓝 a)) : Tendsto g (𝓝[J] t) (𝓝 a) := by
  refine (closed_nhds_basis a).tendsto_right_iff.2 fun V hV ↦ ?_
  obtain ⟨W, hW, hWV⟩ := mem_comap.1 (h hV.1)
  have hW' : ∀ᶠ s in 𝓝[J] t, ∀ᶠ u in 𝓝[J] s, u ∈ W := eventually_eventually_nhdsWithin.2 hW
  filter_upwards [hW', self_mem_nhdsWithin] with s hs hsJ
  rw [hJ.nhdsWithin_eq hsJ] at hs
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

end Chain

/-! ### Measurability of the set of the restrictions -/

section Measurability

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]

private lemma measurableSet_oscStep (n : ℕ) (ε : ℝ) (p q : ℚ≥0) : MeasurableSet {y : ℚ≥0 → S | OscStep n ε y p q} :=
  (MeasurableSet.const (p < q)).inter ((MeasurableSet.const (q ≤ n)).inter
    (measurableSet_lt measurable_const ((measurable_pi_apply p).dist (measurable_pi_apply q))))

private lemma measurableSet_isChain (n : ℕ) (ε : ℝ) (L : List ℚ≥0) : MeasurableSet {y : ℚ≥0 → S | L.IsChain (OscStep n ε y)} := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L =>
      simp only [List.isChain_cons_cons]
      exact (measurableSet_oscStep n ε a b).inter ih

private lemma measurableSet_cadlagGood (n : ℕ) : MeasurableSet (cadlagGood S n) := by
  have : cadlagGood S n = ⋂ k : ℕ, ⋃ m : ℕ, ⋂ L : List ℚ≥0, ⋂ _ : ¬ L.length ≤ m,
      {y : ℚ≥0 → S | L.IsChain (OscStep n (1 / ((k : ℝ) + 1)) y)}ᶜ := by
    ext y
    simp only [cadlagGood, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_compl_iff]
    exact forall_congr' fun k ↦ exists_congr fun m ↦ forall_congr' fun L ↦ not_imp_not.symm
  rw [this]
  exact .iInter fun k ↦ .iUnion fun m ↦ .iInter fun L ↦ .iInter fun _ ↦ (measurableSet_isChain n _ L).compl

private lemma measurable_rightReg_apply [CompleteSpace S] [Nonempty S] (t : ℝ≥0) : Measurable fun y : ℚ≥0 → S ↦ rightReg y t :=
  (StronglyMeasurable.limUnder fun q ↦ (measurable_pi_apply q).stronglyMeasurable).measurable

end Measurability

/-! ### The spaces of paths -/

section Paths

/-- The evaluation of a càdlàg path at a fixed time is measurable. -/
theorem measurable_cadlagMap_eval {T E : Type*} [TopologicalSpace T] [Preorder T] [TopologicalSpace E] [MeasurableSpace E] (t : T) :
    Measurable fun x : CadlagMap T E ↦ x t :=
  (measurable_pi_apply t).comp (comap_measurable _)

/-- A map into the space of càdlàg paths is measurable if its coordinates are. -/
private lemma measurable_cadlagMap_of_eval {T E Z : Type*} [TopologicalSpace T] [Preorder T] [TopologicalSpace E] [MeasurableSpace E]
    [MeasurableSpace Z] {g : Z → CadlagMap T E} (h : ∀ t, Measurable fun z ↦ g z t) : Measurable g :=
  measurable_comap_iff.2 (measurable_pi_iff.2 h)

/-- The composition of a càdlàg function with a continuous monotone change of time is càdlàg. -/
theorem isCadlag_comp_of_monotone {A B E : Type*} [TopologicalSpace A] [LinearOrder A] [OrderTopology A] [TopologicalSpace B] [LinearOrder B]
    [TopologicalSpace E] {x : B → E} (hx : IsCadlag x) {φ : A → B} (hφ : Continuous φ) (hm : Monotone φ) : IsCadlag (x ∘ φ) := by
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · have h : ContinuousWithinAt x (Set.Ici (φ a)) (φ a) := continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous (φ a))
    exact h.comp hφ.continuousWithinAt fun s hs ↦ hm (le_of_lt hs)
  · by_cases h : ∃ s < a, φ s = φ a
    · obtain ⟨s, hs, hsa⟩ := h
      refine ⟨x (φ a), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hs] with u hu
      have : φ u = φ a := le_antisymm (hm hu.2.le) (hsa ▸ hm hu.1.le)
      simp [this]
    · push Not at h
      obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT (φ a)
      refine ⟨l, hl.comp (tendsto_nhdsWithin_iff.2 ⟨hφ.continuousAt.continuousWithinAt, ?_⟩)⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact lt_of_le_of_ne (hm (le_of_lt hu)) (h u hu)

private lemma standardBorelSpace_cadlagMap_of_isEmpty {T E : Type*} [TopologicalSpace T] [Preorder T] [Nonempty T] [TopologicalSpace E]
    [MeasurableSpace E] [IsEmpty E] : StandardBorelSpace (CadlagMap T E) := by
  have : IsEmpty (CadlagMap T E) := ⟨fun x ↦ isEmptyElim (x (Classical.arbitrary T))⟩
  infer_instance

private lemma standardBorelSpace_cadlagMap_of_completeSpace (S : Type*) [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [CompleteSpace S] [Nonempty S] : StandardBorelSpace (CadlagMap ℝ≥0 S) := by
  let R : Set (ℚ≥0 → S) := (⋂ n, cadlagGood S n) ∩ ⋂ q : ℚ≥0, {y | rightReg y q = y q}
  have hR : MeasurableSet R := (MeasurableSet.iInter measurableSet_cadlagGood).inter
    (.iInter fun q ↦ measurableSet_eq_fun (measurable_rightReg_apply _) (measurable_pi_apply q))
  have := hR.standardBorel
  have hmem (x : CadlagMap ℝ≥0 S) : (fun q : ℚ≥0 ↦ x q) ∈ R :=
    ⟨Set.mem_iInter.2 (restrict_mem_cadlagGood x.isCadlag),
      Set.mem_iInter.2 fun q ↦ congrFun (rightReg_restrict x.isCadlag.isRightContinuous) q⟩
  let e : CadlagMap ℝ≥0 S ≃ᵐ R :=
    { toFun x := ⟨fun q ↦ x q, hmem x⟩
      invFun y := ⟨rightReg y.1, isCadlag_rightReg (Set.mem_iInter.1 y.2.1)⟩
      left_inv x := CadlagMap.ext fun t ↦ congrFun (rightReg_restrict x.isCadlag.isRightContinuous) t
      right_inv y := Subtype.ext (funext fun q ↦ Set.mem_iInter.1 y.2.2 q)
      measurable_toFun := (measurable_pi_iff.2 fun q ↦ measurable_cadlagMap_eval _).subtype_mk
      measurable_invFun := measurable_cadlagMap_of_eval fun t ↦ (measurable_rightReg_apply t).comp measurable_subtype_coe }
  exact e.standardBorelSpace

/-- [kallenberg2021], before Theorem 22.9: for a Polish space `E`, the càdlàg paths on `ℝ≥0`, with
the σ-field of the evaluations, form a standard Borel space. -/
theorem standardBorelSpace_cadlagMap_nnreal (E : Type*) [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] :
    StandardBorelSpace (CadlagMap ℝ≥0 E) := by
  rcases isEmpty_or_nonempty E with h | h
  · exact standardBorelSpace_cadlagMap_of_isEmpty
  · let := TopologicalSpace.upgradeIsCompletelyMetrizable E
    exact standardBorelSpace_cadlagMap_of_completeSpace E

/-- The projection of `ℝ≥0` on `[0, 1]`. -/
private noncomputable def toUnit (t : ℝ≥0) : I := Set.projIcc 0 1 zero_le_one (t : ℝ)

/-- The inclusion of `[0, 1]` in `ℝ≥0`. -/
private def ofUnit (t : I) : ℝ≥0 := ⟨t, t.2.1⟩

private lemma continuous_toUnit : Continuous toUnit := continuous_projIcc.comp NNReal.continuous_coe

private lemma monotone_toUnit : Monotone toUnit := fun _ _ h ↦ Set.monotone_projIcc _ (NNReal.coe_le_coe.2 h)

private lemma continuous_ofUnit : Continuous ofUnit := continuous_subtype_val.subtype_mk _

private lemma monotone_ofUnit : Monotone ofUnit := fun _ _ h ↦ h

private lemma toUnit_ofUnit (t : I) : toUnit (ofUnit t) = t := Set.projIcc_val zero_le_one t

private lemma ofUnit_toUnit {t : ℝ≥0} (ht : t ≤ 1) : ofUnit (toUnit t) = t := by
  apply NNReal.coe_injective
  change ((Set.projIcc (0 : ℝ) 1 zero_le_one (t : ℝ) : I) : ℝ) = t
  rw [Set.projIcc_of_mem zero_le_one (x := (t : ℝ)) ⟨t.2, ht⟩]

private lemma toUnit_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) : toUnit t = 1 := Set.projIcc_of_right_le zero_le_one (NNReal.coe_le_coe.2 ht)

/-- A càdlàg path that is constant on the rational times after `1` is constant after `1`. -/
private lemma eq_of_forall_nnrat {E : Type*} [TopologicalSpace E] [T2Space E] {x : ℝ≥0 → E} (hx : IsCadlag x)
    (h : ∀ q : ℚ≥0, 1 ≤ q → x q = x 1) {t : ℝ≥0} (ht : 1 ≤ t) : x t = x 1 := by
  have := neBot_comap_nhdsGT t
  refine tendsto_nhds_unique (l := comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (f := fun q : ℚ≥0 ↦ x q)
    ((hx.isRightContinuous t).tendsto.comp tendsto_comap) (tendsto_const_nhds.congr' ?_)
  filter_upwards [preimage_mem_comap self_mem_nhdsWithin] with q hq
  have hq' : (1 : ℝ≥0) ≤ (q : ℝ≥0) := ht.trans (le_of_lt hq)
  exact (h q (by exact_mod_cast hq')).symm

/-- [kallenberg2021], before Theorem 22.9: for a Polish space `E`, the càdlàg paths on `[0, 1]`,
with the σ-field of the evaluations, form a standard Borel space. -/
theorem standardBorelSpace_cadlagMap_unitInterval (E : Type*) [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] :
    StandardBorelSpace (CadlagMap I E) := by
  have := standardBorelSpace_cadlagMap_nnreal E
  let R : Set (CadlagMap ℝ≥0 E) := ⋂ q : ℚ≥0, ⋂ _ : 1 ≤ q, {x | x q = x 1}
  have hR : MeasurableSet R := .iInter fun q ↦ .iInter fun _ ↦
    measurableSet_eq_fun (measurable_cadlagMap_eval _) (measurable_cadlagMap_eval _)
  have := hR.standardBorel
  let e : CadlagMap I E ≃ᵐ R :=
    { toFun x := ⟨⟨x ∘ toUnit, isCadlag_comp_of_monotone x.isCadlag continuous_toUnit monotone_toUnit⟩,
        Set.mem_iInter₂.2 fun q hq ↦ congrArg x ((toUnit_of_one_le (by exact_mod_cast hq)).trans (toUnit_of_one_le le_rfl).symm)⟩
      invFun y := ⟨y.1 ∘ ofUnit, isCadlag_comp_of_monotone y.1.isCadlag continuous_ofUnit monotone_ofUnit⟩
      left_inv x := CadlagMap.ext fun t ↦ congrArg x (toUnit_ofUnit t)
      right_inv y := by
        refine Subtype.ext (CadlagMap.ext fun t ↦ ?_)
        change y.1 (ofUnit (toUnit t)) = y.1 t
        rcases le_total t 1 with ht | ht
        · rw [ofUnit_toUnit ht]
        · have h : ∀ q : ℚ≥0, 1 ≤ q → y.1 q = y.1 1 := fun q hq ↦ Set.mem_iInter₂.1 y.2 q hq
          rw [toUnit_of_one_le ht, eq_of_forall_nnrat y.1.isCadlag h ht]
          rfl
      measurable_toFun := (measurable_cadlagMap_of_eval fun t ↦ measurable_cadlagMap_eval (toUnit t)).subtype_mk
      measurable_invFun := measurable_cadlagMap_of_eval fun t ↦ (measurable_cadlagMap_eval (ofUnit t)).comp measurable_subtype_coe }
  exact e.standardBorelSpace

/-- Check of `CadlagMap`: for a Polish space `E`, the càdlàg paths on `[0, 1]` and on `ℝ≥0`, with
the σ-field of the evaluations, form standard Borel spaces. -/
theorem standardBorelSpace_cadlagMap (E : Type*) [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] :
    StandardBorelSpace (CadlagMap I E) ∧ StandardBorelSpace (CadlagMap ℝ≥0 E) :=
  ⟨standardBorelSpace_cadlagMap_unitInterval E, standardBorelSpace_cadlagMap_nnreal E⟩

end Paths

end Kallenberg.Internal.FunctionalConvergence
