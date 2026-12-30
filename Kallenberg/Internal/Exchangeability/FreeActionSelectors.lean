/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! # Auxiliary results

Equivariant selector for a free action of a finite group; the literal hypotheses are empty.

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.InvariantCoding`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {G : Type*} [Group G]

omit [MeasurableSpace T] in
/-- Check of the hypothesis of [kallenberg2021], Proposition 28.9, in the literal reading: it is
never satisfied, since the identity of `G` moves no point. -/
theorem not_forall_ae_smul_ne [MulAction G T] (η : Ω → T) :
    ¬ ∀ r : G, ∀ᵐ ω ∂P, r • η ω ≠ η ω := by
  intro h
  have hfalse : ∀ᵐ ω ∂P, False := by
    simpa using h 1
  rcases hfalse.exists with ⟨ω, hω⟩
  exact hω

/-- Check of the hypothesis of [kallenberg2021], Lemma 28.10, in the literal reading: if every
element of `G` moves every point, the space is empty, since the identity fixes every point. -/
theorem isEmpty_of_forall_smul_ne {α : Type*} [MulAction G α]
    (h : ∀ (r : G) (s : α), r • s ≠ s) : IsEmpty α := by
  refine ⟨fun s => ?_⟩
  exact h 1 s (one_smul G s)

/-- [kallenberg2021], Lemma 28.10 (ii): a map `h` satisfying `h (r • s) * r = h s` gives
an equivariant map `s ↦ h s⁻¹ • b (h s • s)` for every map `b`. -/
theorem inv_smul_apply_smul_smul {α β : Type*} [MulAction G α] [MulAction G β] {h : α → G}
    (hh : ∀ (r : G) (s : α), h (r • s) * r = h s) (b : α → β) (r : G) (s : α) :
    (h (r • s))⁻¹ • b (h (r • s) • r • s) = r • (h s)⁻¹ • b (h s • s) := by
  have harg : h (r • s) • r • s = h s • s := by
    rw [smul_smul, hh r s]
  have hinv : (h (r • s))⁻¹ = r * (h s)⁻¹ := by
    rw [← hh r s]
    group
  rw [harg, hinv, mul_smul]

/-- Step for [kallenberg2021], Proposition 28.9: the set of the points that no `r ≠ 1` fixes is
measurable, for a measurable action of a finite group on a standard Borel space. -/
theorem measurableSet_forall_smul_ne [Finite G] [MulAction G S] [MeasurableConstSMul G S]
    [StandardBorelSpace S] :
    MeasurableSet {s : S | ∀ r : G, r ≠ 1 → r • s ≠ s} := by
  rw [show {s : S | ∀ r : G, r ≠ 1 → r • s ≠ s} =
      ⋂ r : G, {s : S | r = 1 ∨ r • s ≠ s} by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hs r
      by_cases hr : r = 1
      · exact Or.inl hr
      · exact Or.inr (hs r hr)
    · intro hs r hr
      rcases hs r with h1 | hne
      · exact absurd h1 hr
      · exact hne]
  refine MeasurableSet.iInter fun r => ?_
  by_cases hr : r = 1
  · simp [hr]
  · simp only [hr, false_or]
    exact (measurableSet_eq_fun (measurable_const_smul r) measurable_id).compl

omit [MeasurableSpace S] in
/-- If no `q ≠ 1` in `G` fixes `s`, then no `q ≠ 1` fixes the point `r • s` of the same orbit. -/
theorem smul_smul_ne_of_forall_smul_ne [MulAction G S] {r : G} {s : S}
    (hs : ∀ q : G, q ≠ 1 → q • s ≠ s) :
    ∀ q : G, q ≠ 1 → q • (r • s) ≠ r • s := by
  intro q hq heq
  have hconj : (r⁻¹ * q * r) • s = s := by
    calc
      (r⁻¹ * q * r) • s = r⁻¹ • (q • (r • s)) := by rw [mul_smul, mul_smul]
      _ = r⁻¹ • (r • s) := by rw [heq]
      _ = s := by rw [← mul_smul, inv_mul_cancel, one_smul]
  have hconj_ne : r⁻¹ * q * r ≠ 1 := by
    intro h1
    have h3 : r * (r⁻¹ * q * r) = r := by rw [h1, mul_one]
    have h4 : q * r = r := by simpa [mul_assoc] using h3
    exact hq (mul_right_cancel (show q * r = 1 * r from by simpa using h4))
  exact hs (r⁻¹ * q * r) hconj_ne hconj

/-- A form of [kallenberg2021], Lemma 28.10 (i), on a subset: if a finite group acts measurably on a
standard Borel space and no `r ≠ 1` fixes a point of `F`, there is a function `h : S → G`,
measurable for the discrete σ-field on `G`, with `h (r • s) * r = h s` for all `r` and all `s ∈ F`.
The set `F` need not be measurable or invariant. -/
theorem exists_measurable_smul_mul_eq_of_forall_mem
    [Finite G] [MulAction G S] [MeasurableConstSMul G S] [StandardBorelSpace S]
    (F : Set S) (hfree : ∀ (r : G), r ≠ 1 → ∀ s ∈ F, r • s ≠ s) :
    ∃ h : S → G, Measurable[_, ⊤] h ∧ ∀ (r : G) (s : S), s ∈ F → h (r • s) * r = h s := by
  classical
  let e : S → ℝ := embeddingReal S
  have he_inj : Function.Injective e := (measurableEmbedding_embeddingReal S).injective
  let A : G → Set S := fun r => {s : S | ∀ r' : G, r' ≠ r → e (r' • s) < e (r • s)}
  have hA_meas : ∀ r : G, MeasurableSet (A r) := by
    intro r
    dsimp [A]
    rw [show {s : S | ∀ r' : G, r' ≠ r → e (r' • s) < e (r • s)} =
        ⋂ r' : G, {s : S | r' ≠ r → e (r' • s) < e (r • s)} by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]]
    refine MeasurableSet.iInter fun r' : G => ?_
    by_cases hr' : r' = r
    · rw [show {s : S | r' ≠ r → e (r' • s) < e (r • s)} = Set.univ by
        ext s
        simp [hr']]
      exact MeasurableSet.univ
    · rw [show {s : S | r' ≠ r → e (r' • s) < e (r • s)} =
          {s : S | e (r' • s) < e (r • s)} by
        ext s
        simp [hr']]
      exact measurableSet_lt
        ((measurable_embeddingReal S).comp (measurable_const_smul r'))
        ((measurable_embeddingReal S).comp (measurable_const_smul r))
  have hA_disjoint : ∀ {r r' : G}, r ≠ r' → Disjoint (A r) (A r') := by
    intro r r' hrr'
    rw [Set.disjoint_left]
    intro s hsr hsr'
    have h1 : e (r' • s) < e (r • s) := hsr r' hrr'.symm
    have h2 : e (r • s) < e (r' • s) := hsr' r hrr'
    exact lt_asymm h1 h2
  let h : S → G := fun s => if hex : ∃ r : G, s ∈ A r then Classical.choose hex else 1
  have h_eq_of_mem_A : ∀ {s : S} {r : G}, s ∈ A r → h s = r := by
    intro s r hs
    have hex : ∃ q : G, s ∈ A q := ⟨r, hs⟩
    dsimp [h]
    rw [dite_eq_left hex]
    have hch : s ∈ A (Classical.choose hex) := Classical.choose_spec hex
    by_contra hne
    exact Set.disjoint_left.mp (hA_disjoint hne) hch hs
  have h_eq_one_of_not_mem : ∀ {s : S}, (¬ ∃ r : G, s ∈ A r) → h s = 1 := by
    intro s hno
    dsimp [h]
    rw [dite_eq_right hno]
  have h_exists_A_of_free : ∀ {s : S}, (∀ q : G, q ≠ 1 → q • s ≠ s) →
      ∃ r : G, s ∈ A r := by
    intro s hs
    have horbit_inj : Function.Injective (fun r : G => r • s) := by
      intro r r' hrr
      change r • s = r' • s at hrr
      by_contra hne
      have heq : (r'⁻¹ * r) • s = s := by
        calc
          (r'⁻¹ * r) • s = r'⁻¹ • (r • s) := by rw [mul_smul]
          _ = r'⁻¹ • (r' • s) := by rw [hrr]
          _ = s := by rw [← mul_smul, inv_mul_cancel, one_smul]
      have hconj_ne : r'⁻¹ * r ≠ 1 := by
        intro h1
        have h3 : r' * (r'⁻¹ * r) = r' := by rw [h1, mul_one]
        have h4 : r = r' := by simpa [mul_assoc] using h3
        exact hne h4
      exact hs (r'⁻¹ * r) hconj_ne heq
    obtain ⟨r₀, hmax⟩ :=
      @Finite.exists_max G ℝ inferInstance ⟨1⟩ inferInstance (fun r : G => e (r • s))
    refine ⟨r₀, ?_⟩
    intro r' hr'
    have hle : e (r' • s) ≤ e (r₀ • s) := hmax r'
    have hne : e (r' • s) ≠ e (r₀ • s) := by
      intro heq
      exact hr' (horbit_inj (he_inj heq))
    exact lt_of_le_of_ne hle hne
  have h_mem_A_of_free : ∀ {s : S}, (∀ q : G, q ≠ 1 → q • s ≠ s) → s ∈ A (h s) := by
    intro s hs
    obtain ⟨r, hr⟩ := h_exists_A_of_free hs
    rw [h_eq_of_mem_A hr]
    exact hr
  have hrel : ∀ (r : G) (s : S), s ∈ F → h (r • s) * r = h s := by
    intro r s hsF
    have hs : ∀ q : G, q ≠ 1 → q • s ≠ s := fun q hq => hfree q hq s hsF
    have hrs_free : ∀ q : G, q ≠ 1 → q • (r • s) ≠ r • s :=
      smul_smul_ne_of_forall_smul_ne (r := r) (s := s) hs
    have hrs_mem_A : r • s ∈ A (h (r • s)) := h_mem_A_of_free hrs_free
    let p : G := h (r • s)
    have hs_mem_A : s ∈ A (p * r) := by
      intro q hq
      let p' : G := q * r⁻¹
      have hp'_ne : p' ≠ p := by
        intro hp
        apply hq
        have hq_eq : q = p' * r := by
          dsimp [p']
          group
        rw [hq_eq, hp]
      have hineq := hrs_mem_A p' hp'_ne
      have hleft : p' • (r • s) = q • s := by
        rw [← mul_smul]
        congr 1
        dsimp [p']
        group
      have hright : p • (r • s) = (p * r) • s := (mul_smul p r s).symm
      rw [hleft, hright] at hineq
      exact hineq
    exact (h_eq_of_mem_A hs_mem_A).symm
  have hU_meas : MeasurableSet (⋃ q : G, A q) := MeasurableSet.iUnion hA_meas
  have hpre_eq : ∀ r : G, r ≠ 1 → h ⁻¹' {r} = A r := by
    intro r hr
    ext s
    constructor
    · intro hs
      have hs_eq : h s = r := by simpa using hs
      by_cases hex : ∃ q : G, s ∈ A q
      · have hch := Classical.choose_spec hex
        have hh := h_eq_of_mem_A hch
        have hch_eq : Classical.choose hex = r := by rw [← hh]; exact hs_eq
        rwa [hch_eq] at hch
      · have hs1 : h s = 1 := h_eq_one_of_not_mem hex
        exact absurd (hs_eq.symm.trans hs1) hr
    · intro hs
      simpa using h_eq_of_mem_A hs
  have hpre_one : h ⁻¹' {1} = A 1 ∪ (⋃ q : G, A q)ᶜ := by
    ext s
    constructor
    · intro hs
      have hs_eq : h s = 1 := by simpa using hs
      by_cases hex : ∃ q : G, s ∈ A q
      · left
        have hch := Classical.choose_spec hex
        have hh := h_eq_of_mem_A hch
        have hch_eq : Classical.choose hex = 1 := by rw [← hh]; exact hs_eq
        rwa [hch_eq] at hch
      · right
        intro hsU
        exact hex (by simpa using hsU)
    · intro hcase
      rcases hcase with hs | hno
      · simpa using h_eq_of_mem_A hs
      · exact h_eq_one_of_not_mem (by simpa using hno)
  have hmeas : Measurable[_, ⊤] h := by
    refine @measurable_to_countable' G S ⊤ _ _ h fun r => ?_
    by_cases hr : r = 1
    · subst r
      rw [hpre_one]
      exact (hA_meas 1).union hU_meas.compl
    · rw [hpre_eq r hr]
      exact hA_meas r
  exact ⟨h, hmeas, hrel⟩

/-- [kallenberg2021], Lemma 28.10 (i): a finite group acting measurably without nontrivial
fixed points on a standard Borel space admits a measurable orbit selector satisfying
`h (r • s) * r = h s`. -/
theorem exists_measurable_smul_mul_eq [Finite G] [MulAction G S] [MeasurableConstSMul G S]
    [StandardBorelSpace S]
    (hfree : ∀ r : G, r ≠ 1 → ∀ s : S, r • s ≠ s) :
    ∃ h : S → G, Measurable[_, ⊤] h ∧ ∀ (r : G) (s : S), h (r • s) * r = h s := by
  obtain ⟨h, hmeas, hrel⟩ :=
    exists_measurable_smul_mul_eq_of_forall_mem Set.univ (fun r hr s _ => hfree r hr s)
  exact ⟨h, hmeas, fun r s => hrel r s (Set.mem_univ s)⟩

end Kallenberg.Internal.Exchangeability
