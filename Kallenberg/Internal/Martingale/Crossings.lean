/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Martingale.Base
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Data.Finset.Sort

/-! # Auxiliary results ([kallenberg2021], 9.18–9.21)

Lemmas for the proofs of the statements of `Kallenberg.Martingale.Convergence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Martingale

/-! ### Crossings along a subset of the index set -/

section Deterministic

variable {ι : Type*} [LinearOrder ι]

/-- There are `n` successive `[a, b]`-crossings of `f` up to time `t`, at times of `S`. -/
private def HasCrossings (S : Set ι) (a b : ℝ) (f : ι → ℝ) (t : ι) (n : ℕ) : Prop :=
  ∃ u v : Fin n → ι, ((∀ k, u k < v k) ∧ (∀ j k, j < k → v j < u k) ∧ (∀ k, v k ≤ t) ∧
    (∀ k, u k ∈ S) ∧ ∀ k, v k ∈ S) ∧ (∀ k, f (u k) ≤ a) ∧ ∀ k, b ≤ f (v k)

/-- the count of `[a, b]`-crossings of `f` before or at `t`, at times of `S`. -/
private noncomputable def crossingsOn (S : Set ι) (a b : ℝ) (f : ι → ℝ) (t : ι) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : HasCrossings S a b f t n), (n : ℕ∞)

private lemma upcrossingsUpTo_eq (a b : ℝ) (f : ι → ℝ) (t : ι) :
    upcrossingsUpTo a b f t = crossingsOn Set.univ a b f t := by
  simp [upcrossingsUpTo, crossingsOn, HasCrossings, and_assoc]

private lemma HasCrossings.of_le {S : Set ι} {a b : ℝ} {f : ι → ℝ} {t : ι} {n k : ℕ}
    (h : HasCrossings S a b f t n) (hk : k ≤ n) : HasCrossings S a b f t k := by
  obtain ⟨u, v, ⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := h
  exact ⟨fun i ↦ u (Fin.castLE hk i), fun i ↦ v (Fin.castLE hk i),
    ⟨fun _ ↦ h1 _, fun _ _ hij ↦ h2 _ _ hij, fun _ ↦ h3 _, fun _ ↦ h4 _, fun _ ↦ h5 _⟩,
    fun _ ↦ h6 _, fun _ ↦ h7 _⟩

private lemma natCast_le_crossingsOn_iff {S : Set ι} {a b : ℝ} {f : ι → ℝ} {t : ι} {n : ℕ} :
    (n : ℕ∞) ≤ crossingsOn S a b f t ↔ HasCrossings S a b f t n := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_iSup₂ (f := fun (n : ℕ) (_ : HasCrossings S a b f t n) ↦ (n : ℕ∞))
    n h⟩
  by_contra hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn ⟨Fin.elim0, Fin.elim0, by simp⟩
  have h1 : crossingsOn S a b f t ≤ ((n - 1 : ℕ) : ℕ∞) := by
    refine iSup₂_le fun k hk ↦ Nat.cast_le.2 ?_
    by_contra hkn
    exact hn (hk.of_le (by lia))
  have h2 : n ≤ n - 1 := Nat.cast_le.1 (h.trans h1)
  lia

private lemma crossingsOn_mono {S S' : Set ι} (hS : S ⊆ S') (a b : ℝ) (f : ι → ℝ) {t t' : ι}
    (ht : t ≤ t') : crossingsOn S a b f t ≤ crossingsOn S' a b f t' := by
  refine iSup₂_le fun n hn ↦ natCast_le_crossingsOn_iff.2 ?_
  obtain ⟨u, v, ⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := hn
  exact ⟨u, v, ⟨h1, h2, fun k ↦ (h3 k).trans ht, fun k ↦ hS (h4 k), fun k ↦ hS (h5 k)⟩, h6, h7⟩

private lemma upcrossingsUpTo_eq_iSup (a b : ℝ) (f : ι → ℝ) (t : ι) :
    upcrossingsUpTo a b f t = ⨆ S : Finset ι, crossingsOn (S : Set ι) a b f t := by
  classical
  rw [upcrossingsUpTo_eq]
  refine le_antisymm (iSup₂_le fun n hn ↦ ?_)
    (iSup_le fun S ↦ crossingsOn_mono (Set.subset_univ _) a b f le_rfl)
  obtain ⟨u, v, ⟨h1, h2, h3, -, -⟩, h6, h7⟩ := hn
  refine le_trans ?_ (le_iSup _ (Finset.univ.image u ∪ Finset.univ.image v))
  exact natCast_le_crossingsOn_iff.2 ⟨u, v, ⟨h1, h2, h3, fun k ↦ by simp, fun k ↦ by simp⟩, h6, h7⟩

/-- A finite non-empty set of a linear order is run through by a monotone sequence with values in
the set. -/
private lemma exists_monotone_enum (S : Finset ι) (hS : S.Nonempty) :
    ∃ (e : ℕ → ι) (N : ℕ), Monotone e ∧ (∀ k, e k ∈ S) ∧ ∀ s ∈ S, ∃ k ≤ N, e k = s := by
  have hc : 0 < S.card := hS.card_pos
  refine ⟨fun k ↦ S.orderEmbOfFin rfl ⟨min k (S.card - 1), by lia⟩, S.card, fun i j hij ↦ ?_,
    fun k ↦ S.orderEmbOfFin_mem rfl _, fun s hs ↦ ?_⟩
  · exact (S.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.2 (min_le_min_right _ hij))
  · have h : s ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hs
    obtain ⟨i, rfl⟩ := h
    have := i.2
    exact ⟨i, i.2.le, congrArg (S.orderEmbOfFin rfl) (Fin.ext (min_eq_left (by lia)))⟩

/-- Successive crossings are counted by Mathlib's `upcrossingsBefore`. -/
private lemma le_upcrossingsBefore {Ω : Type*} {y : ℕ → Ω → ℝ} {ω : Ω} {a b : ℝ} (hab : a < b)
    {M n : ℕ} (hM : 0 < M) {i j : Fin n → ℕ} (hij : ∀ k, i k < j k)
    (hji : ∀ k l, k < l → j k < i l) (hj : ∀ k, j k < M) (hi : ∀ k, y (i k) ω ≤ a)
    (hb : ∀ k, b ≤ y (j k) ω) : n ≤ upcrossingsBefore a b y M ω := by
  have key : ∀ k (hk : k < n), upperCrossingTime a b y M (k + 1) ω ≤ j ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [upperCrossingTime_succ_eq]
      refine hittingBtwn_le_of_mem ?_ (hj _).le (hb _)
      exact (hittingBtwn_le_of_mem (by simp) ((hij _).trans (hj _)).le (hi _)).trans (hij _).le
    | succ k ih =>
      intro hk
      rw [upperCrossingTime_succ_eq]
      refine hittingBtwn_le_of_mem ?_ (hj _).le (hb _)
      refine (hittingBtwn_le_of_mem ?_ ((hij _).trans (hj _)).le (hi _)).trans (hij _).le
      exact (ih (by lia)).trans (hji _ _ (Fin.mk_lt_mk.2 k.lt_succ_self)).le
  refine le_csSup (upperCrossingTime_lt_bddAbove hab) ?_
  cases n with
  | zero => simpa using hM
  | succ n => exact (key n n.lt_succ_self).trans_lt (hj _)

/-- A sequence that oscillates infinitely often between two levels along a monotone or antitone
sequence of indices has an unbounded number of crossings. -/
private lemma exists_le_upcrossingsUpTo {f : ι → ℝ} {s : ℕ → ι} (hs : Monotone s ∨ Antitone s) {a b : ℝ}
    (hab : a < b) (ha : ∃ᶠ n in atTop, f (s n) < a) (hb : ∃ᶠ n in atTop, b < f (s n)) (n : ℕ) :
    ∃ t, (n : ℕ∞) ≤ upcrossingsUpTo a b f t := by
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently
    (P := fun n k ↦ if Even n then f (s k) < a else b < f (s k)) (fun n ↦ by split_ifs <;> assumption)
  have he (k : ℕ) (hk : Even k) : f (s (φ k)) < a := by simpa [hk] using hP k
  have ho (k : ℕ) (hk : ¬ Even k) : b < f (s (φ k)) := by simpa [hk] using hP k
  have hne (k : ℕ) : s (φ k) ≠ s (φ (k + 1)) := by
    intro h
    by_cases hk : Even k
    · have h1 := he k hk
      have h2 := ho (k + 1) (by simpa [Nat.even_add_one] using hk)
      rw [h] at h1
      linarith
    · have h1 := ho k hk
      have h2 := he (k + 1) (by simpa [Nat.even_add_one] using hk)
      rw [h] at h1
      linarith
  simp_rw [upcrossingsUpTo_eq, natCast_le_crossingsOn_iff]
  rcases hs with hs | hs
  · have hg : StrictMono fun k ↦ s (φ k) :=
      strictMono_nat_of_lt_succ fun k ↦ (hs (hφ k.lt_succ_self).le).lt_of_ne (hne k)
    refine ⟨s (φ (2 * n)), fun k ↦ s (φ (2 * k)), fun k ↦ s (φ (2 * k + 1)),
      ⟨fun k ↦ hg (by lia), fun j k hjk ↦ hg ?_, fun k ↦ hg.monotone ?_, fun _ ↦ trivial,
        fun _ ↦ trivial⟩, fun k ↦ (he _ (by simp)).le, fun k ↦ (ho _ (by simp)).le⟩
    · have : (j : ℕ) < k := hjk
      lia
    · have := k.2
      lia
  · have hg : StrictAnti fun k ↦ s (φ k) :=
      strictAnti_nat_of_succ_lt fun k ↦ (hs (hφ k.lt_succ_self).le).lt_of_ne (hne k).symm
    refine ⟨s (φ 0), fun k ↦ s (φ (2 * (n - k))), fun k ↦ s (φ (2 * (n - k - 1) + 1)),
      ⟨fun k ↦ hg ?_, fun j k hjk ↦ hg ?_, fun k ↦ hg.antitone (Nat.zero_le _), fun _ ↦ trivial,
        fun _ ↦ trivial⟩, fun k ↦ (he _ (by simp)).le, fun k ↦ (ho _ (by simp)).le⟩
    · have := k.2
      lia
    · have : (j : ℕ) < k := hjk
      have := k.2
      lia

end Deterministic

section Countable

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### 9.18: the upcrossing inequality -/

private lemma measurable_crossingsOn [LinearOrder ι] [Countable ι] {𝓕 : Filtration ι m}
    {X : ι → Ω → ℝ} (hX : ∀ s, Measurable[𝓕 s] (X s)) (S : Set ι) (a b : ℝ) (t : ι) :
    Measurable[𝓕 t] (fun ω ↦ crossingsOn S a b (fun s ↦ X s ω) t) := by
  have h1 (n : ℕ) : MeasurableSet[𝓕 t] {ω | HasCrossings S a b (fun s ↦ X s ω) t n} := by
    have h : {ω | HasCrossings S a b (fun s ↦ X s ω) t n} =
        ⋃ (u : Fin n → ι) (v : Fin n → ι) (_ : (∀ k, u k < v k) ∧ (∀ j k, j < k → v j < u k) ∧
          (∀ k, v k ≤ t) ∧ (∀ k, u k ∈ S) ∧ ∀ k, v k ∈ S),
          (⋂ k, X (u k) ⁻¹' Set.Iic a) ∩ ⋂ k, X (v k) ⁻¹' Set.Ici b := by
      ext ω
      simp only [HasCrossings, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, exists_prop]
    rw [h]
    refine MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun huv ↦
      MeasurableSet.inter (MeasurableSet.iInter fun k ↦ ?_) (MeasurableSet.iInter fun k ↦ ?_)
    · exact 𝓕.mono ((huv.1 k).le.trans (huv.2.2.1 k)) _ (hX _ measurableSet_Iic)
    · exact 𝓕.mono (huv.2.2.1 k) _ (hX _ measurableSet_Ici)
  refine (@ENat.measurable_iff Ω (𝓕 t) _).2 fun n ↦ ?_
  have h : (fun ω ↦ crossingsOn S a b (fun s ↦ X s ω) t) ⁻¹' {(n : ℕ∞)} =
      {ω | HasCrossings S a b (fun s ↦ X s ω) t n} \
        {ω | HasCrossings S a b (fun s ↦ X s ω) t (n + 1)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      ← natCast_le_crossingsOn_iff]
    generalize crossingsOn S a b (fun s ↦ X s ω) t = c
    cases c with
    | top => simp
    | coe c => norm_cast; lia
  rw [h]
  exact (h1 n).diff (h1 (n + 1))

/-- The filtration `𝓕 (e k)` in discrete time, for a monotone sequence `e` of indices. -/
private def seqFiltration [Preorder ι] (𝓕 : Filtration ι m) {e : ℕ → ι} (he : Monotone e) :
    Filtration ℕ m where
  seq k := 𝓕 (e k)
  mono' _ _ hij := 𝓕.mono (he hij)
  le' _ := 𝓕.le _

omit [IsProbabilityMeasure P] in
private lemma submartingale_seq [Preorder ι] {𝓕 : Filtration ι m} {X : ι → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) {e : ℕ → ι} (he : Monotone e) :
    Submartingale (fun k ↦ X (e k)) (seqFiltration 𝓕 he) P :=
  ⟨fun _ ↦ hX.1 _, fun _ _ hij ↦ hX.2.1 _ _ (he hij), fun _ ↦ hX.2.2 _⟩

private lemma lintegral_crossingsOn_le [LinearOrder ι] {𝓕 : Filtration ι m}
    {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) {a b : ℝ} (hab : a < b) (t : ι) (S : Finset ι) :
    ∫⁻ ω, (crossingsOn (S : Set ι) a b (fun s ↦ X s ω) t : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal ((∫ ω, (X t ω - a)⁺ ∂P) / (b - a)) := by
  classical
  obtain ⟨e, N, he, heS, hsurj⟩ := exists_monotone_enum (insert t (S.filter (· ≤ t)))
    (Finset.insert_nonempty _ _)
  have hle (k : ℕ) : e k ≤ t := by
    rcases Finset.mem_insert.1 (heS k) with h | h
    · exact h.le
    · exact (Finset.mem_filter.1 h).2
  have hlast : e (N + 1) = t := by
    obtain ⟨k, hk, hkt⟩ := hsurj t (Finset.mem_insert_self _ _)
    exact le_antisymm (hle _) (hkt ▸ he (by lia))
  have hY := submartingale_seq hX he
  have h1 (ω : Ω) : crossingsOn (S : Set ι) a b (fun s ↦ X s ω) t ≤
      (upcrossingsBefore a b (fun k ↦ X (e k)) (N + 1) ω : ℕ∞) := by
    refine iSup₂_le fun n hn ↦ Nat.cast_le.2 ?_
    obtain ⟨u, v, ⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := hn
    choose i hiN hi using fun k ↦ hsurj (u k) (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨h4 k, (h1 k).le.trans (h3 k)⟩))
    choose j hjN hj using fun k ↦ hsurj (v k) (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨h5 k, h3 k⟩))
    refine le_upcrossingsBefore hab N.succ_pos (i := i) (j := j)
      (fun k ↦ he.reflect_lt ?_) (fun k l hkl ↦ he.reflect_lt ?_)
      (fun k ↦ Nat.lt_succ_iff.2 (hjN k)) (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [hi, hj]; exact h1 k
    · rw [hi, hj]; exact h2 k l hkl
    · simp only [hi]; exact h6 k
    · simp only [hj]; exact h7 k
  have hint := hY.stronglyAdapted.integrable_upcrossingsBefore (μ := P) (N := N + 1) hab
  calc ∫⁻ ω, (crossingsOn (S : Set ι) a b (fun s ↦ X s ω) t : ℝ≥0∞) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (upcrossingsBefore a b (fun k ↦ X (e k)) (N + 1) ω : ℝ) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rw [ENNReal.ofReal_natCast]
        exact ENat.toENNReal_mono (h1 ω)
    _ = ENNReal.ofReal (∫ ω, (upcrossingsBefore a b (fun k ↦ X (e k)) (N + 1) ω : ℝ) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sub_pos.2 hab)).2 ?_)
        have h := hY.mul_integral_upcrossingsBefore_le_integral_pos_part a b (N + 1)
        rw [mul_comm]
        simpa only [hlast] using h

/-- [kallenberg2021], Lemma 9.18, the upcrossing inequality of Doob and Snell. The number of
crossings is a random variable, measurable at time `t`; its expectation may be computed in
`[0, ∞]`. -/
theorem lintegral_upcrossingsUpTo_le [LinearOrder ι] [Countable ι] {𝓕 : Filtration ι m}
    {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) {a b : ℝ} (hab : a < b) (t : ι) :
    Measurable[𝓕 t] (fun ω ↦ upcrossingsUpTo a b (fun s ↦ X s ω) t) ∧
      ∫⁻ ω, (upcrossingsUpTo a b (fun s ↦ X s ω) t : ℝ≥0∞) ∂P ≤
        ENNReal.ofReal ((∫ ω, (X t ω - a)⁺ ∂P) / (b - a)) := by
  have hm (S : Set ι) := measurable_crossingsOn (fun s ↦ (hX.1 s).measurable) S a b t
  refine ⟨?_, ?_⟩
  · simp_rw [upcrossingsUpTo_eq]
    exact hm _
  · simp_rw [upcrossingsUpTo_eq_iSup, ENat.toENNReal_iSup]
    rw [lintegral_iSup_directed]
    · exact iSup_le fun S ↦ lintegral_crossingsOn_le hX hab t S
    · exact fun S ↦ (measurable_from_top.comp ((hm S).mono (𝓕.le t) le_rfl)).aemeasurable
    · refine Monotone.directed_le fun S S' hS ω ↦ ENat.toENNReal_mono ?_
      exact crossingsOn_mono (Finset.coe_subset.2 hS) a b _ le_rfl

/-! ### 9.19: regularity along monotone sequences -/

private lemma mul_measureReal_exists_le_abs_le {𝓖 : Filtration ℕ m} {Y : ℕ → Ω → ℝ}
    (hY : Submartingale Y 𝓖 P) (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    r * P.real {ω | ∃ k ≤ N, r ≤ |Y k ω|} ≤ 2 * ∫ ω, |Y N ω| ∂P + ∫ ω, |Y 0 ω| ∂P := by
  set A : Set ℝ := {x | r ≤ |x|}
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
  set τ : Ω → WithTop ℕ := fun ω ↦ ((hittingBtwn Y A 0 N ω : ℕ) : WithTop ℕ)
  have hτ : IsStoppingTime 𝓖 τ := hY.stronglyAdapted.adapted.isStoppingTime_hittingBtwn hA
  have hτN (ω : Ω) : τ ω ≤ (N : WithTop ℕ) := WithTop.coe_le_coe.2 (hittingBtwn_le ω)
  have hV : Integrable (stoppedValue Y τ) P := integrable_stoppedValue ℕ hτ hY.integrable hτN
  have h1 : ∫ ω, Y 0 ω ∂P ≤ ∫ ω, stoppedValue Y τ ω ∂P :=
    hY.expected_stoppedValue_mono (isStoppingTime_const 𝓖 0) hτ (fun ω ↦ bot_le) hτN
  have h2 : ∫ ω, (stoppedValue Y τ ω)⁺ ∂P ≤ ∫ ω, (Y N ω)⁺ ∂P :=
    hY.pos.expected_stoppedValue_mono hτ (isStoppingTime_const 𝓖 N) hτN (fun ω ↦ le_rfl)
  have h3 : ∫ ω, |stoppedValue Y τ ω| ∂P =
      2 * ∫ ω, (stoppedValue Y τ ω)⁺ ∂P - ∫ ω, stoppedValue Y τ ω ∂P := by
    have hp : Integrable (fun ω ↦ (stoppedValue Y τ ω)⁺) P := hV.pos_part
    rw [← integral_const_mul, ← integral_sub (hp.const_mul 2) hV]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    beta_reduce
    rcases le_total 0 (stoppedValue Y τ ω) with h | h
    · rw [abs_of_nonneg h, posPart_eq_self.2 h]; ring
    · rw [abs_of_nonpos h, posPart_eq_zero.2 h]; ring
  have h4 : ∫ ω, (Y N ω)⁺ ∂P ≤ ∫ ω, |Y N ω| ∂P :=
    integral_mono (hY.integrable N).pos_part (hY.integrable N).abs
      fun ω ↦ sup_le (le_abs_self _) (abs_nonneg _)
  have h5 : -∫ ω, |Y 0 ω| ∂P ≤ ∫ ω, Y 0 ω ∂P := by
    rw [← integral_neg]
    exact integral_mono (hY.integrable 0).abs.neg (hY.integrable 0) fun ω ↦ neg_abs_le _
  have h6 : P.real {ω | ∃ k ≤ N, r ≤ |Y k ω|} ≤ P.real {ω | r ≤ |stoppedValue Y τ ω|} := by
    refine measureReal_mono ?_
    rintro ω ⟨k, hk, hkr⟩
    exact stoppedValue_hittingBtwn_mem (u := Y) (s := A) ⟨k, ⟨Nat.zero_le _, hk⟩, hkr⟩
  have h7 := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω ↦ abs_nonneg (stoppedValue Y τ ω)) hV.abs r
  have h8 := mul_le_mul_of_nonneg_left h6 hr
  linarith

private lemma measure_exists_le_abs_le [LinearOrder ι] [Countable ι] {𝓕 : Filtration ι m}
    {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) {C : ℝ} (hC : ∀ t, ∫ ω, |X t ω| ∂P ≤ C) {r : ℝ}
    (hr : 0 < r) : P {ω | ∃ t, r ≤ |X t ω|} ≤ ENNReal.ofReal (3 * C / r) := by
  have h : {ω | ∃ t, r ≤ |X t ω|} = ⋃ S : Finset ι, {ω | ∃ t ∈ S, r ≤ |X t ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨{t}, t, by simp, ht⟩, fun ⟨_, t, _, ht⟩ ↦ ⟨t, ht⟩⟩
  have hdir : Directed (· ⊆ ·) fun S : Finset ι ↦ {ω | ∃ t ∈ S, r ≤ |X t ω|} :=
    Monotone.directed_le fun S S' hS ω ⟨t, ht, htr⟩ ↦ ⟨t, Finset.mem_of_subset hS ht, htr⟩
  rw [h, hdir.measure_iUnion]
  refine iSup_le fun S ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨e, N, he, -, hsurj⟩ := exists_monotone_enum S hS
  have h1 := mul_measureReal_exists_le_abs_le (submartingale_seq hX he) r hr.le N
  have h2 : {ω | ∃ t ∈ S, r ≤ |X t ω|} ⊆ {ω | ∃ k ≤ N, r ≤ |X (e k) ω|} := by
    rintro ω ⟨t, ht, htr⟩
    obtain ⟨k, hk, rfl⟩ := hsurj t ht
    exact ⟨k, hk, htr⟩
  refine (measure_mono h2).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hr).2 ?_)
  rw [mul_comm]
  linarith [hC (e N), hC (e 0)]

private lemma ae_exists_forall_abs_le [LinearOrder ι] [Countable ι] {𝓕 : Filtration ι m}
    {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) {C : ℝ} (hC : ∀ t, ∫ ω, |X t ω| ∂P ≤ C) :
    ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ t, |X t ω| ≤ K := by
  rw [ae_iff]
  have h1 (n : ℕ) : P {ω | ¬ ∃ K : ℝ, ∀ t, |X t ω| ≤ K} ≤
      ENNReal.ofReal (3 * C / ((n : ℝ) + 1)) := by
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_exists_le_abs_le hX hC (by positivity))
    simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_le] at hω
    obtain ⟨t, ht⟩ := hω ((n : ℝ) + 1)
    exact ⟨t, ht.le⟩
  have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (3 * C / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := 3 * C)).div_atTop
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
    simpa using h
  exact le_antisymm (ge_of_tendsto' h2 h1) zero_le

private lemma ae_iSup_upcrossingsUpTo_lt_top [LinearOrder ι] [Countable ι] {𝓕 : Filtration ι m}
    {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) {C : ℝ} (hC : ∀ t, ∫ ω, |X t ω| ∂P ≤ C) {a b : ℝ}
    (hab : a < b) : ∀ᵐ ω ∂P, (⨆ t, (upcrossingsUpTo a b (fun s ↦ X s ω) t : ℝ≥0∞)) < ∞ := by
  have hm (t : ι) : Measurable fun ω ↦ (upcrossingsUpTo a b (fun s ↦ X s ω) t : ℝ≥0∞) :=
    measurable_from_top.comp ((lintegral_upcrossingsUpTo_le hX hab t).1.mono (𝓕.le t) le_rfl)
  refine ae_lt_top (Measurable.iSup hm) ?_
  rw [lintegral_iSup_directed fun t ↦ (hm t).aemeasurable]
  · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (C + |a|) / (b - a)))
      (iSup_le fun t ↦ (lintegral_upcrossingsUpTo_le hX hab t).2.trans (ENNReal.ofReal_le_ofReal ?_))
    refine div_le_div_of_nonneg_right ?_ (sub_pos.2 hab).le
    have h1 : ∫ ω, (X t ω - a)⁺ ∂P ≤ ∫ ω, (|X t ω| + |a|) ∂P := by
      refine integral_mono ((hX.integrable t).sub (integrable_const a)).pos_part
        ((hX.integrable t).abs.add (integrable_const _)) fun ω ↦ sup_le ?_ (by positivity)
      linarith [le_abs_self (X t ω), neg_abs_le a]
    rw [integral_add (hX.integrable t).abs (integrable_const _)] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    linarith [hC t]
  · refine Monotone.directed_le fun t t' ht ω ↦ ENat.toENNReal_mono ?_
    simp only [upcrossingsUpTo_eq]
    exact crossingsOn_mono le_rfl a b _ ht

/-- [kallenberg2021], Theorem 9.19: an `L¹`-bounded sub-martingale indexed by a countable set has,
off a single null set, a finite limit along every monotone and every antitone sequence of indices.
-/
theorem ae_forall_monotone_or_antitone_exists_tendsto [LinearOrder ι] [Countable ι]
    {𝓕 : Filtration ι m} {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hbdd : (⨆ t, eLpNorm (X t) 1 P) < ∞) :
    ∀ᵐ ω ∂P, ∀ s : ℕ → ι, Monotone s ∨ Antitone s →
      ∃ l : ℝ, Tendsto (fun n ↦ X (s n) ω) atTop (𝓝 l) := by
  have hC (t : ι) : ∫ ω, |X t ω| ∂P ≤ (⨆ t, eLpNorm (X t) 1 P).toReal := by
    have hm := (hX.integrable t).aestronglyMeasurable
    have h := integral_norm_eq_lintegral_enorm hm
    rw [← eLpNorm_one_eq_lintegral_enorm hm] at h
    simp only [Real.norm_eq_abs] at h
    rw [h]
    exact ENNReal.toReal_mono hbdd.ne (le_iSup (fun t ↦ eLpNorm (X t) 1 P) t)
  have h1 : ∀ᵐ ω ∂P, ∀ a b : ℚ, a < b →
      (⨆ t, (upcrossingsUpTo (a : ℝ) b (fun s ↦ X s ω) t : ℝ≥0∞)) < ∞ := by
    simp only [ae_all_iff, eventually_imp_distrib_left]
    exact fun a b hab ↦ ae_iSup_upcrossingsUpTo_lt_top hX hC (Rat.cast_lt.2 hab)
  filter_upwards [h1, ae_exists_forall_abs_le hX hC] with ω hω ⟨K, hK⟩ s hs
  refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_
    (isBoundedUnder_of ⟨K, fun n ↦ (abs_le.1 (hK (s n))).2⟩)
    (isBoundedUnder_of ⟨-K, fun n ↦ (abs_le.1 (hK (s n))).1⟩)
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨ha, hb⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hω a b (Rat.cast_lt.1 hab)).ne
  obtain ⟨t, ht⟩ := exists_le_upcrossingsUpTo (f := fun s ↦ X s ω) hs hab ha hb n
  refine absurd hn (not_lt.2 (le_trans ?_
    (le_iSup (fun t ↦ (upcrossingsUpTo (a : ℝ) b (fun s ↦ X s ω) t : ℝ≥0∞)) t)))
  simpa using ENat.toENNReal_mono ht

/-! ### 9.20: martingales with increments bounded above -/

omit [IsProbabilityMeasure P] in
private lemma stoppedAbove_le_of_sub_le {f : ℕ → Ω → ℝ} {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hf0 : f 0 = 0) (hbdd : ∀ᵐ ω ∂P, ∀ i, f (i + 1) ω - f i ω ≤ c) (i : ℕ) :
    ∀ᵐ ω ∂P, stoppedAbove f r i ω ≤ r + c := by
  filter_upwards [hbdd] with ω hbddω
  rw [stoppedAbove, stoppedProcess]
  by_cases h_zero : (min (WithTop.some i) (leastGE f r ω)).untopA = 0
  · simp only [h_zero, hf0, Pi.zero_apply]
    positivity
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero h_zero
  rw [hk, add_comm r, ← sub_le_iff_le_add]
  have := notMem_of_lt_hittingAfter (?_ : k < leastGE f r ω)
  · simp only [bot_eq_zero, zero_le, Set.mem_Ici, not_le, forall_const] at this
    exact (sub_lt_sub_left this _).le.trans (hbddω _)
  · suffices WithTop.some k < min (WithTop.some i) (leastGE f r ω) from
      this.trans_le (min_le_right _ _)
    have h_top : min (WithTop.some i) (leastGE f r ω) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (min_le_left _ _)
    lift min (WithTop.some i) (leastGE f r ω) to ℕ using h_top with p
    simp only [WithTop.untopD_coe, WithTop.coe_lt_coe, gt_iff_lt] at *
    lia

private lemma ae_exists_tendsto_of_bddAbove {𝓕 : Filtration ℕ m} {f : ℕ → Ω → ℝ}
    (hf : Submartingale f 𝓕 P) (hf0 : f 0 = 0) {c : ℝ} (hc : 0 ≤ c)
    (hbdd : ∀ᵐ ω ∂P, ∀ i, f (i + 1) ω - f i ω ≤ c) :
    ∀ᵐ ω ∂P, BddAbove (Set.range fun n ↦ f n ω) →
      ∃ l : ℝ, Tendsto (fun n ↦ f n ω) atTop (𝓝 l) := by
  have hnorm (r : ℕ) (n : ℕ) : eLpNorm (stoppedAbove f (r : ℝ) n) 1 P ≤
      ((2 * ENNReal.ofReal (r + c)).toNNReal : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal (by finiteness)]
    have h := eLpNorm_one_le_of_le' ((hf.stoppedAbove (r : ℝ)).integrable n) ?_
      (stoppedAbove_le_of_sub_le r.cast_nonneg hc hf0 hbdd n)
    · simpa using h
    · rw [← setIntegral_univ]
      refine le_trans ?_ ((hf.stoppedAbove (r : ℝ)).setIntegral_le (Nat.zero_le n)
        MeasurableSet.univ)
      simp [stoppedAbove, stoppedProcess, hf0]
  have ht : ∀ᵐ ω ∂P, ∀ r : ℕ, ∃ l, Tendsto (fun n ↦ stoppedAbove f (r : ℝ) n ω) atTop (𝓝 l) :=
    ae_all_iff.2 fun r ↦ (hf.stoppedAbove (r : ℝ)).exists_ae_tendsto_of_bdd (hnorm r)
  filter_upwards [ht] with ω hω ⟨B, hB⟩
  obtain ⟨r, hr⟩ := exists_nat_gt B
  have hlt (n : ℕ) : f n ω < r := (hB ⟨n, rfl⟩).trans_lt hr
  have heq (n : ℕ) : stoppedAbove f (r : ℝ) n ω = f n ω := by
    rw [stoppedAbove, stoppedProcess, leastGE, hittingAfter_eq_top_iff.mpr]
    · simp only [le_top, inf_of_le_left]
      congr
    · simp [hlt]
  simpa only [heq] using hω r

/-- [kallenberg2021], Proposition 9.20: for a martingale in discrete time whose increments are
bounded above by a constant, convergence to a finite limit and boundedness from above are almost
surely the same event. -/
theorem ae_exists_tendsto_iff_bddAbove {𝓕 : Filtration ℕ m} {M : ℕ → Ω → ℝ}
    (hM : Martingale M 𝓕 P) {c : ℝ} (hc : ∀ n, ∀ᵐ ω ∂P, M (n + 1) ω - M n ω ≤ c) :
    ∀ᵐ ω ∂P, (∃ l : ℝ, Tendsto (fun n ↦ M n ω) atTop (𝓝 l)) ↔
      BddAbove (Set.range fun n ↦ M n ω) := by
  have hg : Submartingale (M - fun _ ↦ M 0) 𝓕 P :=
    hM.submartingale.sub_martingale
      (martingale_const_fun _ _ (hM.stronglyAdapted 0) (hM.integrable 0))
  have h := ae_exists_tendsto_of_bddAbove hg (by ext ω; simp) (le_max_right c 0) (by
    filter_upwards [ae_all_iff.2 hc] with ω hω i
    simpa using Or.inl (hω i))
  filter_upwards [h] with ω hω
  refine ⟨fun ⟨l, hl⟩ ↦ hl.bddAbove_range, fun ⟨B, hB⟩ ↦ ?_⟩
  obtain ⟨l, hl⟩ := hω ⟨B - M 0 ω, by
    rintro _ ⟨n, rfl⟩
    exact sub_le_sub_right (hB ⟨n, rfl⟩) _⟩
  exact ⟨l + M 0 ω, by simpa using hl.add_const (M 0 ω)⟩

/-! ### 9.21: the conditional Borel–Cantelli lemma -/

/-- [kallenberg2021], Corollary 9.21, Lévy's extension of the Borel–Cantelli lemma: almost surely,
infinitely many of the events occur iff the series of the conditional probabilities
`P(A (k + 1) | 𝓕 k)` diverges. The conclusion is that of Mathlib's
`MeasureTheory.ae_mem_limsup_atTop_iff`; nothing is asked of `A 0`. -/
theorem ae_mem_limsup_iff_tendsto_sum_condExp {𝓕 : Filtration ℕ m} {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet[𝓕 (n + 1)] (A (n + 1))) :
    ∀ᵐ ω ∂P, ω ∈ limsup A atTop ↔
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
        (P[(A (k + 1)).indicator (1 : Ω → ℝ) | 𝓕 k]) ω) atTop atTop := by
  set B : ℕ → Set Ω := fun n ↦ if n = 0 then ∅ else A n
  have hB : ∀ n, MeasurableSet[𝓕 n] (B n) := by
    rintro (_ | n)
    · simp [B]
    · simpa [B] using hA n
  have hlim : limsup A atTop = limsup B atTop := by
    refine limsup_congr ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [B, hn]
  rw [hlim]
  simpa [B] using ae_mem_limsup_atTop_iff P hB

end Countable

end Kallenberg.Internal.Martingale
