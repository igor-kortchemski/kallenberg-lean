/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.Internal.LocalTime.RegenerativeSetDichotomies

/-! # Auxiliary results: The five types

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.FiveTypes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

/-! ### Successive intervals of a set of times -/

section Paths

/-- The first entry time in `C` after a time `r` that may be `⊤`. -/
private noncomputable def entryTop (C : Set ℝ≥0) (r : WithTop ℝ≥0) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | r ≤ (t : WithTop ℝ≥0) ∧ t ∈ C})

/-- The left end points of the successive intervals of `C`. -/
private noncomputable def seqStart (C : Set ℝ≥0) : ℕ → WithTop ℝ≥0
  | 0 => 0
  | n + 1 => entryTop C (entryTop Cᶜ (seqStart C n))

/-- The right end points of the successive intervals of `C`. -/
private noncomputable def seqStop (C : Set ℝ≥0) (n : ℕ) : WithTop ℝ≥0 := entryTop Cᶜ (seqStart C n)

private lemma le_entryTop (C : Set ℝ≥0) (r : WithTop ℝ≥0) : r ≤ entryTop C r := by
  refine le_sInf ?_
  rintro _ ⟨t, ⟨hrt, -⟩, rfl⟩
  exact hrt

private lemma entryTop_le {C : Set ℝ≥0} {r : WithTop ℝ≥0} {t : ℝ≥0} (h : r ≤ (t : WithTop ℝ≥0)) (ht : t ∈ C) :
    entryTop C r ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t, ⟨h, ht⟩, rfl⟩

private lemma exists_of_entryTop_lt {C : Set ℝ≥0} {r u : WithTop ℝ≥0} (h : entryTop C r < u) :
    ∃ t ∈ C, r ≤ (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) < u := by
  obtain ⟨_, ⟨t, ⟨hrt, htC⟩, rfl⟩, htu⟩ := sInf_lt_iff.mp h
  exact ⟨t, htC, hrt, htu⟩

private lemma entryTop_mem {C : Set ℝ≥0} (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) {r : WithTop ℝ≥0} {t : ℝ≥0}
    (h : entryTop C r = (t : WithTop ℝ≥0)) : t ∈ C := by
  by_contra htC
  refine htC (hC t ?_)
  rw [(nhdsGT_basis t).frequently_iff]
  intro u htu
  obtain ⟨s, hsC, hrs, hsu⟩ := exists_of_entryTop_lt (C := C) (r := r) (u := (u : WithTop ℝ≥0))
    (by rw [h]; exact WithTop.coe_lt_coe.2 htu)
  have hts : t ≤ s := WithTop.coe_le_coe.1 (h ▸ entryTop_le hrs hsC)
  exact ⟨s, ⟨lt_of_le_of_ne hts fun h' ↦ htC (h' ▸ hsC), WithTop.coe_lt_coe.1 hsu⟩, hsC⟩

private lemma seqStart_le_seqStop (C : Set ℝ≥0) (n : ℕ) : seqStart C n ≤ seqStop C n := le_entryTop _ _

private lemma seqStop_le_seqStart_succ (C : Set ℝ≥0) (n : ℕ) : seqStop C n ≤ seqStart C (n + 1) := le_entryTop _ _

private lemma monotone_seqStart (C : Set ℝ≥0) : Monotone (seqStart C) :=
  monotone_nat_of_le_succ fun n ↦ (seqStart_le_seqStop C n).trans (seqStop_le_seqStart_succ C n)

private lemma seqStart_mem {C : Set ℝ≥0} (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) (h0 : 0 ∈ C) {n : ℕ} {x : ℝ≥0}
    (h : seqStart C n = (x : WithTop ℝ≥0)) : x ∈ C := by
  cases n with
  | zero =>
    have hx : (0 : ℝ≥0) = x := WithTop.coe_injective h
    exact hx ▸ h0
  | succ n => exact entryTop_mem hC h

/-- The end point of an interval of `C` is not in `C`, if the next interval has a positive length.
-/
private lemma seqStop_notMem {C : Set ℝ≥0} {n : ℕ} {y : ℝ≥0}
    (hF : ∀ x : ℝ≥0, seqStart C (n + 1) = (x : WithTop ℝ≥0) → ∃ ε : ℝ≥0, 0 < ε ∧ Set.Ico x (x + ε) ⊆ C)
    (h : seqStop C n = (y : WithTop ℝ≥0)) : y ∉ C := by
  intro hy
  have hs : seqStart C (n + 1) = (y : WithTop ℝ≥0) :=
    le_antisymm (entryTop_le (le_of_eq h) hy) (h ▸ seqStop_le_seqStart_succ C n)
  obtain ⟨ε, hε, hsub⟩ := hF y hs
  obtain ⟨t, htC, hrt, htu⟩ := exists_of_entryTop_lt (C := Cᶜ) (r := seqStart C n)
    (u := ((y + ε : ℝ≥0) : WithTop ℝ≥0))
    (lt_of_le_of_lt (le_of_eq h) (WithTop.coe_lt_coe.2 (lt_add_of_pos_right y hε)))
  have hyt : y ≤ t := WithTop.coe_le_coe.1 (h ▸ entryTop_le (C := Cᶜ) hrt htC)
  exact htC (hsub ⟨hyt, WithTop.coe_lt_coe.1 htu⟩)

private lemma mem_of_lt_seqStop {C : Set ℝ≥0} {n : ℕ} {t : ℝ≥0} (h1 : seqStart C n ≤ (t : WithTop ℝ≥0))
    (h2 : (t : WithTop ℝ≥0) < seqStop C n) : t ∈ C := by
  by_contra h
  exact absurd (entryTop_le (C := Cᶜ) h1 h) (not_le_of_gt h2)

private lemma Icc_subset_iff_lt_seqStop {C : Set ℝ≥0} {n : ℕ} {x u : ℝ≥0} (hx : seqStart C n = (x : WithTop ℝ≥0))
    (hstop : ∀ y : ℝ≥0, seqStop C n = (y : WithTop ℝ≥0) → y ∉ C) :
    (∀ s ≤ u, x + s ∈ C) ↔ ((x + u : ℝ≥0) : WithTop ℝ≥0) < seqStop C n := by
  constructor
  · intro h
    by_contra hlt
    have hle := le_of_not_gt hlt
    obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have hyu : y ≤ x + u := WithTop.coe_le_coe.1 (hy ▸ hle)
    have hxy : x ≤ y := WithTop.coe_le_coe.1 (hy ▸ hx ▸ seqStart_le_seqStop C n)
    refine hstop y hy.symm ?_
    have := h (y - x) (tsub_le_iff_left.2 hyu)
    rwa [add_tsub_cancel_of_le hxy] at this
  · intro h s hs
    refine mem_of_lt_seqStop (n := n) (hx ▸ WithTop.coe_le_coe.2 le_self_add) (lt_of_le_of_lt ?_ h)
    exact WithTop.coe_le_coe.2 (by gcongr)

private lemma exists_return_iff_seqStart_succ_ne_top {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) {n : ℕ} {x : ℝ≥0} (hx : seqStart C n = (x : WithTop ℝ≥0))
    (hstop : ∀ y : ℝ≥0, seqStop C n = (y : WithTop ℝ≥0) → y ∉ C) :
    (∃ r s : ℝ≥0, r < s ∧ x + r ∉ C ∧ x + s ∈ C) ↔ seqStart C (n + 1) ≠ ⊤ := by
  constructor
  · rintro ⟨r, s, hrs, hr, hs⟩
    have h1 : seqStop C n ≤ ((x + r : ℝ≥0) : WithTop ℝ≥0) :=
      entryTop_le (C := Cᶜ) (hx ▸ WithTop.coe_le_coe.2 le_self_add) hr
    have h2 : seqStart C (n + 1) ≤ ((x + s : ℝ≥0) : WithTop ℝ≥0) :=
      entryTop_le (h1.trans (WithTop.coe_le_coe.2 (by gcongr))) hs
    exact ne_top_of_le_ne_top WithTop.coe_ne_top h2
  · intro h
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 h
    have hyz' := seqStop_le_seqStart_succ C n
    obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top h hyz')
    have hyz : y ≤ z := WithTop.coe_le_coe.1 (hy ▸ hz ▸ hyz')
    have hxy : x ≤ y := WithTop.coe_le_coe.1 (hy ▸ hx ▸ seqStart_le_seqStop C n)
    have hzC : z ∈ C := entryTop_mem hC hz.symm
    have hyC : y ∉ C := hstop y hy.symm
    have hlt : y < z := lt_of_le_of_ne hyz fun h ↦ hyC (h ▸ hzC)
    refine ⟨y - x, z - x, tsub_lt_tsub_right_of_le hxy hlt, ?_, ?_⟩
    · rwa [add_tsub_cancel_of_le hxy]
    · rwa [add_tsub_cancel_of_le (hxy.trans hyz)]

/-- If the left end points tend to `⊤`, then `C` is the union of its intervals. -/
private lemma eq_iUnion_intervals {C : Set ℝ≥0} (hlim : Tendsto (seqStart C) atTop (𝓝 ⊤)) :
    C = {t : ℝ≥0 | ∃ n, seqStart C n ≤ t ∧ (t : WithTop ℝ≥0) < seqStop C n} := by
  classical
  ext t
  constructor
  · intro ht
    have hex : ∃ n, (t : WithTop ℝ≥0) < seqStart C n :=
      (hlim.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
    have hfind := Nat.find_spec hex
    have hne : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hfind
      exact absurd hfind (not_lt_of_ge (WithTop.coe_le_coe.2 (bot_le : (0 : ℝ≥0) ≤ t)))
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
    refine ⟨n, le_of_not_gt (Nat.find_min hex (by omega)), ?_⟩
    by_contra hlt
    rw [hn] at hfind
    exact absurd (entryTop_le (C := C) (le_of_not_gt hlt) ht) (not_le_of_gt hfind)
  · rintro ⟨n, h1, h2⟩
    exact mem_of_lt_seqStop h1 h2

end Paths

/-! ### Events of the entry process -/

section EntryEvents

/-- The event that the set contains `[0, u]`, in terms of the entry process. -/
private def initSet (u : ℝ≥0) : Set (ℝ≥0 → WithTop ℝ≥0) :=
  {x | x u ≤ (u : WithTop ℝ≥0) ∧ ∀ q : {q : ℚ // Real.toNNReal q ≤ u},
    x (Real.toNNReal q.1) ≤ ((Real.toNNReal q.1 : ℝ≥0) : WithTop ℝ≥0)}

private lemma measurableSet_initSet (u : ℝ≥0) : MeasurableSet (initSet u) := by
  have h : initSet u = {x | x u ≤ (u : WithTop ℝ≥0)} ∩ ⋂ q : {q : ℚ // Real.toNNReal q ≤ u},
      {x : ℝ≥0 → WithTop ℝ≥0 | x (Real.toNNReal q.1) ≤ ((Real.toNNReal q.1 : ℝ≥0) : WithTop ℝ≥0)} := by
    ext x
    simp only [initSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact (measurableSet_le (measurable_pi_apply _) measurable_const).inter
    (MeasurableSet.iInter fun q ↦ measurableSet_le (measurable_pi_apply _) measurable_const)

private lemma entryTime_mem_initSet_iff {C : Set ℝ≥0} (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) (u : ℝ≥0) :
    entryTime C ∈ initSet u ↔ ∀ s ≤ u, s ∈ C := by
  constructor
  · rintro ⟨h1, h2⟩ s hs
    rcases eq_or_lt_of_le hs with rfl | hs
    · exact (entryTime_le_self_iff hC _).1 h1
    · refine hC s ?_
      rw [(nhdsGT_basis s).frequently_iff]
      intro v hsv
      obtain ⟨q, -, hsq, hqv⟩ := (NNReal.lt_iff_exists_rat_btwn s (min v u)).1 (lt_min hsv hs)
      exact ⟨Real.toNNReal q, ⟨hsq, lt_of_lt_of_le hqv (min_le_left _ _)⟩,
        (entryTime_le_self_iff hC _).1 (h2 ⟨q, hqv.le.trans (min_le_right _ _)⟩)⟩
  · intro h
    exact ⟨(entryTime_le_self_iff hC _).2 (h u le_rfl), fun q ↦ (entryTime_le_self_iff hC _).2 (h _ q.2)⟩

/-- The event that the set has a point after a point of its complement, in terms of the entry
process. -/
private def returnSet : Set (ℝ≥0 → WithTop ℝ≥0) :=
  {x | ∃ q : ℚ, ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0) < x (Real.toNNReal q) ∧ x (Real.toNNReal q) < ⊤}

private lemma measurableSet_returnSet : MeasurableSet returnSet := by
  have h : returnSet = ⋃ q : ℚ, {x : ℝ≥0 → WithTop ℝ≥0 |
      ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0) < x (Real.toNNReal q) ∧ x (Real.toNNReal q) < ⊤} := by
    ext x
    simp only [returnSet, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [h]
  exact MeasurableSet.iUnion fun q ↦ (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
    (measurableSet_lt (measurable_pi_apply _) measurable_const)

private lemma entryTime_mem_returnSet_iff {C : Set ℝ≥0} (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) :
    entryTime C ∈ returnSet ↔ ∃ r s : ℝ≥0, r < s ∧ r ∉ C ∧ s ∈ C := by
  constructor
  · rintro ⟨q, h1, h2⟩
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 h2.ne
    refine ⟨Real.toNNReal q, z, WithTop.coe_lt_coe.1 (hz ▸ h1), fun h ↦ ?_,
      (entryTime_mem_and_eq_self_iff hC _).1 z hz.symm⟩
    exact absurd ((entryTime_le_self_iff hC _).2 h) (not_le_of_gt h1)
  · rintro ⟨r, s, hrs, hr, hs⟩
    have hev : ∀ᶠ v in 𝓝[>] r, v ∉ C := Filter.not_frequently.1 fun h ↦ hr (hC r h)
    rw [(nhdsGT_basis r).eventually_iff] at hev
    obtain ⟨u, hru, hu⟩ := hev
    obtain ⟨q, -, hrq, hqu⟩ := (NNReal.lt_iff_exists_rat_btwn r (min u s)).1 (lt_min hru hrs)
    refine ⟨q, lt_of_not_ge fun h ↦ ?_, lt_of_le_of_lt ?_ (WithTop.coe_lt_top s)⟩
    · exact hu ⟨hrq, lt_of_lt_of_le hqu (min_le_left _ _)⟩ ((entryTime_le_self_iff hC _).1 h)
    · exact (entryTime_le_iff hC _ _).2 ⟨s, ⟨hqu.le.trans (min_le_right _ _), le_rfl⟩, hs⟩

end EntryEvents

/-! ### Multiplicative functions -/

section Exponential

/-- A nonincreasing multiplicative function on `[0, ∞)`, positive somewhere after `0`, is
exponential. -/
private lemma exists_eq_exp_of_antitone_of_mul {g : ℝ≥0 → ℝ} (hmul : ∀ s t, g (s + t) = g s * g t)
    (hanti : Antitone g) (hg1 : ∀ t, g t ≤ 1) {ε : ℝ≥0} (hε : 0 < ε) (hgε : 0 < g ε) :
    ∃ c : ℝ≥0, ∀ t : ℝ≥0, g t = Real.exp (-(c * t)) := by
  have h0 : g 0 = 1 := by
    have h := hmul 0 0
    rw [add_zero] at h
    have hpos : 0 < g 0 := hgε.trans_le (hanti bot_le)
    exact mul_left_cancel₀ hpos.ne' (by rw [← h, mul_one])
  have hpow (t : ℝ≥0) (n : ℕ) : g (n * t) = g t ^ n := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hmul, ih, pow_succ]
  have hpos (t : ℝ≥0) : 0 < g t := by
    obtain ⟨n, hn⟩ := exists_nat_ge (t / ε)
    have hle : t ≤ n * ε := (div_le_iff₀ hε).1 hn
    refine lt_of_lt_of_le ?_ (hanti hle)
    rw [hpow]
    exact pow_pos hgε n
  set f : ℝ≥0 → ℝ := fun t ↦ -Real.log (g t) with hf
  have hfmono : Monotone f := fun s t hst ↦ neg_le_neg (Real.log_le_log (hpos t) (hanti hst))
  have hfn (t : ℝ≥0) (n : ℕ) : f (n * t) = n * f t := by
    simp only [hf, hpow, Real.log_pow]
    ring
  have hf1 : 0 ≤ f 1 := neg_nonneg.2 (Real.log_nonpos (hpos 1).le (hg1 1))
  have hflin (t : ℝ≥0) : f t = f 1 * t := by
    have hbound (n : ℕ) : n * |f t - f 1 * t| ≤ f 1 := by
      have h1 : ((⌊(n : ℝ≥0) * t⌋₊ : ℝ≥0)) * 1 ≤ n * t := by
        rw [mul_one]; exact Nat.floor_le bot_le
      have h2 : (n : ℝ≥0) * t ≤ ((⌊(n : ℝ≥0) * t⌋₊ + 1 : ℕ) : ℝ≥0) * 1 := by
        rw [mul_one, Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le
      have h3 := hfmono h1
      have h4 := hfmono h2
      rw [hfn, hfn] at h3 h4
      have h1' : ((⌊(n : ℝ≥0) * t⌋₊ : ℕ) : ℝ) ≤ n * t := by exact_mod_cast (mul_one (_ : ℝ≥0)) ▸ h1
      have h2' : (n : ℝ) * t ≤ ((⌊(n : ℝ≥0) * t⌋₊ : ℕ) : ℝ) + 1 := by
        have := NNReal.coe_le_coe.2 h2
        push_cast at this
        linarith
      push_cast at h4
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [← abs_of_nonneg hn, ← abs_mul, abs_le]
      constructor <;> nlinarith
    by_contra hne
    have hd : 0 < |f t - f 1 * t| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (f 1 / |f t - f 1 * t|)
    rw [div_lt_iff₀ hd] at hn
    exact absurd (hbound n) (not_le_of_gt hn)
  refine ⟨⟨f 1, hf1⟩, fun t ↦ ?_⟩
  have h := hflin t
  change g t = Real.exp (-(f 1 * t))
  rw [← h, hf, neg_neg, Real.exp_log (hpos t)]

end Exponential

/-! ### Optional times -/

section StoppingTimes

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {Ξ : Ω → Set ℝ≥0}
  {R : Measure (ℝ≥0 → WithTop ℝ≥0)}

private lemma measurable_indicator_time_le {Ω' : Type*} [MeasurableSpace Ω'] {i : ℝ≥0} {τ : Ω' → WithTop ℝ≥0}
    (h1 : MeasurableSet {ω | τ ω ≤ (i : WithTop ℝ≥0)}) (h2 : Measurable fun ω ↦ min (τ ω) (i : WithTop ℝ≥0))
    {B : Set.Iic i × Ω' → ℝ} (hB : Measurable B) :
    Measurable ({p : Set.Iic i × Ω' | τ p.2 ≤ ((p.1 : ℝ≥0) : WithTop ℝ≥0)}.indicator B) := by
  refine hB.indicator ?_
  have h : {p : Set.Iic i × Ω' | τ p.2 ≤ ((p.1 : ℝ≥0) : WithTop ℝ≥0)} =
      Prod.snd ⁻¹' {ω | τ ω ≤ (i : WithTop ℝ≥0)} ∩
        {p : Set.Iic i × Ω' | min (τ p.2) (i : WithTop ℝ≥0) ≤ ((p.1 : ℝ≥0) : WithTop ℝ≥0)} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    have hp : ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ i := WithTop.coe_le_coe.2 p.1.2
    constructor
    · exact fun h ↦ ⟨h.trans hp, (min_le_left _ _).trans h⟩
    · rintro ⟨h, h'⟩
      rwa [min_eq_left h] at h'
  rw [h]
  exact (h1.preimage measurable_snd).inter (measurableSet_le (h2.comp measurable_snd)
    (WithTop.measurable_coe.comp (measurable_subtype_coe.comp measurable_fst)))

/-- The first entry time in a progressive set after an optional time is optional. -/
private lemma isStoppingTime_entryTop (h𝓕 : 𝓕.IsCompleteFor P) {A : Ω → Set ℝ≥0}
    (hA : IsProgressive 𝓕 fun t ω ↦ (A ω).indicator (fun _ ↦ (1 : ℝ)) t) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : IsStoppingTime 𝓕 fun ω ↦ entryTop (A ω) (τ ω) := by
  refine Kallenberg.isStoppingTime_debut (P := P) h𝓕
    (A := {p : ℝ≥0 × Ω | τ p.2 ≤ (p.1 : WithTop ℝ≥0) ∧ p.1 ∈ A p.2}) fun i ↦ ?_
  have h := @measurable_indicator_time_le Ω (𝓕 i) i τ (hτ i)
    ((hτ.min_const i).measurable_of_le fun _ ↦ min_le_right _ _) _ (hA i)
  convert h using 1
  ext p
  by_cases h1 : p ∈ {p : Set.Iic i × Ω | τ p.2 ≤ ((p.1 : ℝ≥0) : WithTop ℝ≥0)}
  · by_cases h2 : (p.1 : ℝ≥0) ∈ A p.2
    · exact (Set.indicator_of_mem (s := {p : ℝ≥0 × Ω | τ p.2 ≤ (p.1 : WithTop ℝ≥0) ∧ p.1 ∈ A p.2})
        (a := ((p.1 : ℝ≥0), p.2)) ⟨h1, h2⟩ _).trans
        ((Set.indicator_of_mem h1 _).trans (Set.indicator_of_mem h2 _)).symm
    · exact (Set.indicator_of_notMem (s := {p : ℝ≥0 × Ω | τ p.2 ≤ (p.1 : WithTop ℝ≥0) ∧ p.1 ∈ A p.2})
        (a := ((p.1 : ℝ≥0), p.2)) (fun h ↦ h2 h.2) _).trans
        ((Set.indicator_of_mem h1 _).trans (Set.indicator_of_notMem h2 _)).symm
  · exact (Set.indicator_of_notMem (s := {p : ℝ≥0 × Ω | τ p.2 ≤ (p.1 : WithTop ℝ≥0) ∧ p.1 ∈ A p.2})
      (a := ((p.1 : ℝ≥0), p.2)) (fun h ↦ h1 h.1) _).trans (Set.indicator_of_notMem h1 _).symm

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma isProgressive_compl (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    IsProgressive 𝓕 fun t ω ↦ ((Ξ ω)ᶜ).indicator (fun _ ↦ (1 : ℝ)) t := by
  intro i
  have h := (measurable_const (a := (1 : ℝ))).sub (hΞ.isProgressive i)
  convert h using 1
  ext p
  by_cases h2 : (p.1 : ℝ≥0) ∈ Ξ p.2 <;> simp [Set.indicator, h2]

private lemma isStoppingTime_seqStart (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    ∀ n, IsStoppingTime 𝓕 fun ω ↦ seqStart (Ξ ω) n
  | 0 => isStoppingTime_const 𝓕 (0 : ℝ≥0)
  | n + 1 => isStoppingTime_entryTop h𝓕 hΞ.isProgressive
      (isStoppingTime_entryTop h𝓕 (isProgressive_compl hΞ) (isStoppingTime_seqStart h𝓕 hΞ n))

private lemma isStoppingTime_seqStop (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (n : ℕ) :
    IsStoppingTime 𝓕 fun ω ↦ seqStop (Ξ ω) n :=
  isStoppingTime_entryTop h𝓕 (isProgressive_compl hΞ) (isStoppingTime_seqStart h𝓕 hΞ n)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma ae_seqStart_mem (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (n : ℕ) :
    ∀ᵐ ω ∂P, seqStart (Ξ ω) n ≠ ⊤ → (seqStart (Ξ ω) n).untopD 0 ∈ Ξ ω := by
  filter_upwards [hΞ.zero_mem, hΞ.mem_of_frequently] with ω h0 hright hne
  exact seqStart_mem hright h0 (eq_coe_untopD hne)

/-- Almost surely every interval of `Ξ` has a positive length, if `Ξ` starts with an interval. -/
private lemma ae_seqStart_interval (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    (hR : R entryInitialIntervalSet = 1) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (x : ℝ≥0), seqStart (Ξ ω) n = (x : WithTop ℝ≥0) →
      ∃ ε : ℝ≥0, 0 < ε ∧ Set.Ico x (x + ε) ⊆ Ξ ω := by
  refine ae_all_iff.2 fun n ↦ ?_
  filter_upwards [hΞ.mem_of_frequently, ae_shift_event_of_measure_eq_one hΞ (isStoppingTime_seqStart h𝓕 hΞ n)
    (σ := fun ω ↦ (seqStart (Ξ ω) n).untopD 0) (fun ω h ↦ eq_coe_untopD h)
    measurableSet_entryInitialIntervalSet hR (ae_seqStart_mem hΞ n)] with ω hright h x hx
  have h1 := h (by rw [hx]; exact WithTop.coe_ne_top)
  rw [hx, WithTop.untopD_coe] at h1
  obtain ⟨ε, hε, hsub⟩ := (hasInitialInterval_iff_entryInitialInterval (rightClosed_add_shift hright x)).2 h1
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  have h2 : s - x ∈ Set.Ico 0 ε := ⟨bot_le, (tsub_lt_iff_left hs.1).2 hs.2⟩
  have h3 : x + (s - x) ∈ Ξ ω := hsub h2
  rwa [add_tsub_cancel_of_le hs.1] at h3

end StoppingTimes

/-! ### The length of the first interval -/

section FirstInterval

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {Ξ : Ω → Set ℝ≥0}
  {R : Measure (ℝ≥0 → WithTop ℝ≥0)}

private lemma measureReal_eq (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    {B : Set (ℝ≥0 → WithTop ℝ≥0)} (hB : MeasurableSet B) :
    R.real B = P.real {ω | entryTime (Ξ ω) ∈ B} := by
  have h : R B = P {ω | entryTime (Ξ ω) ∈ B} := by
    rw [entryProcess_law_eq_map h𝓕 hΞ, Measure.map_apply (measurable_entryProcess h𝓕 hΞ) hB]
    rfl
  rw [measureReal_def, measureReal_def, h]

private lemma measurableSet_initSet_preimage (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (u : ℝ≥0) :
    MeasurableSet[𝓕 u] {ω | entryTime (Ξ ω) ∈ initSet u} := by
  have h : {ω | entryTime (Ξ ω) ∈ initSet u} = {ω | entryTime (Ξ ω) u ≤ (u : WithTop ℝ≥0)} ∩
      ⋂ q : {q : ℚ // Real.toNNReal q ≤ u},
        {ω | entryTime (Ξ ω) (Real.toNNReal q.1) ≤ ((Real.toNNReal q.1 : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [initSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact (isStoppingTime_entryTime h𝓕 hΞ u u).inter
    (MeasurableSet.iInter fun q ↦ 𝓕.mono q.2 _ (isStoppingTime_entryTime h𝓕 hΞ _ _))

/-- Regeneration at a constant time `s`, on the event that `Ξ` contains `[0, s]`. -/
private lemma measureReal_initSet_inter_shift (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (s : ℝ≥0)
    {B : Set (ℝ≥0 → WithTop ℝ≥0)} (hB : MeasurableSet B) :
    P.real ({ω | entryTime (Ξ ω) ∈ initSet s} ∩ {ω | entryTime {v | s + v ∈ Ξ ω} ∈ B}) =
      R.real B * R.real (initSet s) := by
  classical
  have hK := measurableSet_initSet_preimage h𝓕 hΞ s
  set K : Set Ω := {ω | entryTime (Ξ ω) ∈ initSet s} with hKdef
  have hle (t : ℝ≥0) (ω : Ω) : (if ω ∈ K then (s : WithTop ℝ≥0) else ⊤) ≤ (t : WithTop ℝ≥0) ↔ s ≤ t ∧ ω ∈ K := by
    by_cases hω : ω ∈ K
    · simp only [hω, ite_true, and_true]
      exact WithTop.coe_le_coe
    · simp only [hω, ite_false, and_false, iff_false]
      exact not_le_of_gt (WithTop.coe_lt_top t)
  have hτ: IsStoppingTime 𝓕 fun ω ↦ if ω ∈ K then (s : WithTop ℝ≥0) else ⊤ := by
    intro t
    by_cases hst : s ≤ t
    · convert 𝓕.mono hst _ hK using 1
      ext ω
      simp only [Set.mem_ofPred_eq, hle, hst, true_and]
    · convert @MeasurableSet.empty Ω (𝓕 t) using 1
      ext ω
      simp only [Set.mem_ofPred_eq, hle, hst, false_and, Set.mem_empty_iff_false]
  have hKa : MeasurableSet[hτ.ambientSpace] K := by
    have h := Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl
    convert h using 1
    ext ω
    by_cases hω : ω ∈ K
    · simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, hω, ite_true, true_iff]
      exact WithTop.coe_ne_top
    · simp [hω]
  have hFG: ∀ᵐ ω ∂P, (if ω ∈ K then (s : WithTop ℝ≥0) else ⊤) ≠ ⊤ → s ∈ Ξ ω := by
    filter_upwards [hΞ.mem_of_frequently] with ω hright hne
    have hω : ω ∈ K := by
      by_contra hω
      exact hne (ite_eq_right hω)
    exact (entryTime_mem_initSet_iff hright s).1 hω s le_rfl
  have h := measureReal_inter_shift_event hΞ hτ (σ := fun _ ↦ s)
    (fun ω hne ↦ by
      by_cases hω : ω ∈ K
      · exact ite_eq_left hω
      · exact absurd (ite_eq_right hω) hne) hB hFG hKa (fun ω hω ↦ by simp only [hω, ite_true]; exact WithTop.coe_ne_top)
  rw [h, measureReal_eq h𝓕 hΞ (measurableSet_initSet s)]

/-- The probability that `Ξ` contains `[0, u]` is multiplicative in `u`. -/
private lemma measureReal_initSet_add (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (s t : ℝ≥0) :
    R.real (initSet (s + t)) = R.real (initSet s) * R.real (initSet t) := by
  rw [mul_comm, ← measureReal_initSet_inter_shift h𝓕 hΞ s (measurableSet_initSet t),
    measureReal_eq h𝓕 hΞ (measurableSet_initSet _)]
  refine measureReal_congr ?_
  filter_upwards [hΞ.mem_of_frequently] with ω hright
  refine propext ?_
  change entryTime (Ξ ω) ∈ initSet (s + t) ↔
    entryTime (Ξ ω) ∈ initSet s ∧ entryTime {v | s + v ∈ Ξ ω} ∈ initSet t
  rw [entryTime_mem_initSet_iff hright, entryTime_mem_initSet_iff hright,
    entryTime_mem_initSet_iff (C := {v | s + v ∈ Ξ ω}) (rightClosed_add_shift hright s)]
  constructor
  · exact fun h ↦ ⟨fun v hv ↦ h v (hv.trans le_self_add), fun v hv ↦ h (s + v) (by gcongr)⟩
  · rintro ⟨h1, h2⟩ v hv
    rcases le_total v s with h | h
    · exact h1 v h
    · have h3 : s + (v - s) ∈ Ξ ω := h2 (v - s) (tsub_le_iff_left.2 hv)
      rwa [add_tsub_cancel_of_le h] at h3

/-- The existence of a later interval is independent of the event that `Ξ` contains `[0, u]`. -/
private lemma measureReal_initSet_inter_returnSet (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    (u : ℝ≥0) : R.real (initSet u ∩ returnSet) = R.real returnSet * R.real (initSet u) := by
  rw [← measureReal_initSet_inter_shift h𝓕 hΞ u measurableSet_returnSet,
    measureReal_eq h𝓕 hΞ ((measurableSet_initSet _).inter measurableSet_returnSet)]
  refine measureReal_congr ?_
  filter_upwards [hΞ.mem_of_frequently] with ω hright
  refine propext ?_
  change (entryTime (Ξ ω) ∈ initSet u ∧ entryTime (Ξ ω) ∈ returnSet) ↔
    entryTime (Ξ ω) ∈ initSet u ∧ entryTime {v | u + v ∈ Ξ ω} ∈ returnSet
  rw [entryTime_mem_initSet_iff hright, entryTime_mem_returnSet_iff hright,
    entryTime_mem_returnSet_iff (C := {v | u + v ∈ Ξ ω}) (rightClosed_add_shift hright u)]
  refine and_congr_right fun h ↦ ⟨?_, ?_⟩
  · rintro ⟨r, s, hrs, hr, hs⟩
    have hur : u ≤ r := le_of_not_ge fun h' ↦ hr (h r h')
    refine ⟨r - u, s - u, tsub_lt_tsub_right_of_le hur hrs, ?_, ?_⟩
    · change u + (r - u) ∉ Ξ ω
      rwa [add_tsub_cancel_of_le hur]
    · change u + (s - u) ∈ Ξ ω
      rwa [add_tsub_cancel_of_le (hur.trans hrs.le)]
  · rintro ⟨r, s, hrs, hr, hs⟩
    exact ⟨u + r, u + s, by gcongr, hr, hs⟩

/-- The length of the first interval of `Ξ` is exponential, or infinite if `c = 0`. -/
private lemma exists_measureReal_initSet_eq_exp (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    (hR : R entryInitialIntervalSet = 1) :
    ∃ c : ℝ≥0, ∀ u : ℝ≥0, R.real (initSet u) = Real.exp (-(c * u)) := by
  have hprobR : IsProbabilityMeasure R := hΞ.isProbabilityMeasure
  have hanti : Antitone fun u ↦ R.real (initSet u) := by
    intro s t hst
    change R.real (initSet t) ≤ R.real (initSet s)
    rw [← add_tsub_cancel_of_le hst, measureReal_initSet_add h𝓕 hΞ]
    exact mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
  by_cases hex : ∃ n : ℕ, 0 < R.real (initSet ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)))
  · obtain ⟨n, hn⟩ := hex
    exact exists_eq_exp_of_antitone_of_mul (measureReal_initSet_add h𝓕 hΞ) hanti (fun _ ↦ measureReal_le_one)
      (by positivity) hn
  · exfalso
    push Not at hex
    have hnone (n : ℕ) : ∀ᵐ ω ∂P, entryTime (Ξ ω) ∉ initSet ((1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) := by
      have h := le_antisymm (hex n) measureReal_nonneg
      rw [measureReal_eq h𝓕 hΞ (measurableSet_initSet _), measureReal_eq_zero_iff] at h
      rw [ae_iff]
      simpa using h
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [ae_all_iff.2 hnone, ae_seqStart_interval h𝓕 hΞ hR, hΞ.mem_of_frequently] with ω h1 h2 hright
      obtain ⟨ε, hε, hsub⟩ := h2 0 0 rfl
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine h1 n ((entryTime_mem_initSet_iff hright _).2 fun s hs ↦ hsub ⟨bot_le, ?_⟩)
      rw [zero_add]
      refine lt_of_le_of_lt hs ?_
      simpa using hn
    exact hfalse.exists.elim fun _ h ↦ h

end FirstInterval

/-! ### Convergence of the left end points -/

section Convergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {Ξ : Ω → Set ℝ≥0}
  {R : Measure (ℝ≥0 → WithTop ℝ≥0)}

private lemma add_one_le_seqStart_succ {C : Set ℝ≥0} {n : ℕ} {x : ℝ≥0} (hx : seqStart C n = (x : WithTop ℝ≥0))
    (h : ∀ s ≤ (1 : ℝ≥0), x + s ∈ C) : ((x + 1 : ℝ≥0) : WithTop ℝ≥0) ≤ seqStart C (n + 1) := by
  refine le_trans ?_ (seqStop_le_seqStart_succ C n)
  by_contra hlt
  obtain ⟨t, htC, hrt, htu⟩ := exists_of_entryTop_lt (C := Cᶜ) (lt_of_not_ge hlt)
  have hxt : x ≤ t := WithTop.coe_le_coe.1 (hx ▸ hrt)
  have h1 := h (t - x) (tsub_le_iff_left.2 (WithTop.coe_lt_coe.1 htu).le)
  rw [add_tsub_cancel_of_le hxt] at h1
  exact htC h1

/-- The left end points tend to `⊤`, if an interval has a length at least `1` with positive
probability. -/
private lemma ae_tendsto_seqStart (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    (hR : R (initSet 1) ≠ 0) : ∀ᵐ ω ∂P, Tendsto (seqStart (Ξ ω)) atTop (𝓝 ⊤) := by
  have h := ae_forall_exists_lt_of_shift_event hΞ (isStoppingTime_seqStart h𝓕 hΞ) (fun n _ ↦ monotone_seqStart _ (Nat.le_succ n))
    (ae_seqStart_mem hΞ) (measurableSet_initSet 1) hR zero_lt_one fun n ↦ by
      filter_upwards [hΞ.mem_of_frequently] with ω hright x hx hω
      exact add_one_le_seqStart_succ hx ((entryTime_mem_initSet_iff (rightClosed_add_shift hright x) 1).1 hω)
  filter_upwards [h] with ω hω
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ absurd hb not_top_lt⟩
  obtain ⟨x, rfl⟩ := WithTop.ne_top_iff_exists.1 hb.ne
  obtain ⟨n, hn⟩ := hω x
  filter_upwards [eventually_ge_atTop n] with k hk
  exact hn.trans_le (monotone_seqStart _ hk)

end Convergence

/-! ### The law of the lengths -/

section Lengths

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {Ξ : Ω → Set ℝ≥0}
  {R : Measure (ℝ≥0 → WithTop ℝ≥0)} {c : ℝ≥0}

/-- The length of the interval of number `n`, equal to `0` if there is none. -/
private noncomputable def seqLen (C : Set ℝ≥0) (n : ℕ) : ℝ≥0 := (seqStop C n).untopD 0 - (seqStart C n).untopD 0

/-- Almost surely all intervals are bounded, if `c > 0`. -/
private lemma ae_seqStop_ne_top (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (hc : 0 < c)
    (hg : ∀ u : ℝ≥0, R.real (initSet u) = Real.exp (-(c * u))) :
    ∀ᵐ ω ∂P, ∀ n, seqStart (Ξ ω) n ≠ ⊤ → seqStop (Ξ ω) n ≠ ⊤ := by
  have hprobR : IsProbabilityMeasure R := hΞ.isProbabilityMeasure
  have hBm : MeasurableSet (⋂ k : ℕ, initSet (k : ℝ≥0)) := MeasurableSet.iInter fun k ↦ measurableSet_initSet _
  have hlim : Tendsto (fun k : ℕ ↦ Real.exp (-(c * ((k : ℝ≥0) : ℝ)))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    simpa using tendsto_natCast_atTop_atTop.const_mul_atTop (NNReal.coe_pos.2 hc)
  have hzero : R (⋂ k : ℕ, initSet (k : ℝ≥0)) = 0 := by
    have hle (k : ℕ) : R.real (⋂ k : ℕ, initSet (k : ℝ≥0)) ≤ Real.exp (-(c * ((k : ℝ≥0) : ℝ))) :=
      (measureReal_mono (Set.iInter_subset _ k)).trans_eq (hg k)
    have h := le_antisymm (ge_of_tendsto' hlim hle) measureReal_nonneg
    rwa [measureReal_eq_zero_iff] at h
  have hRc : R (⋂ k : ℕ, initSet (k : ℝ≥0))ᶜ = 1 := by rw [prob_compl_eq_one_sub hBm, hzero, tsub_zero]
  refine ae_all_iff.2 fun n ↦ ?_
  filter_upwards [hΞ.mem_of_frequently, ae_shift_event_of_measure_eq_one hΞ (isStoppingTime_seqStart h𝓕 hΞ n)
    (σ := fun ω ↦ (seqStart (Ξ ω) n).untopD 0) (fun ω h ↦ eq_coe_untopD h) hBm.compl hRc
    (ae_seqStart_mem hΞ n)] with ω hright h hne htop
  refine h hne (Set.mem_iInter.2 fun k ↦ ?_)
  refine (entryTime_mem_initSet_iff (C := {s | (seqStart (Ξ ω) n).untopD 0 + s ∈ Ξ ω})
    (rightClosed_add_shift hright _) _).2 fun s _ ↦ ?_
  refine mem_of_lt_seqStop (C := Ξ ω) (n := n) ((le_of_eq (eq_coe_untopD hne)).trans (WithTop.coe_le_coe.2 le_self_add)) ?_
  rw [htop]
  exact WithTop.coe_lt_top _

/-- The events of the entry process of the set shifted by a left end point. -/
private lemma ae_shift_iff (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (hR : R entryInitialIntervalSet = 1)
    (hc : 0 < c) (hg : ∀ u : ℝ≥0, R.real (initSet u) = Real.exp (-(c * u))) :
    ∀ᵐ ω ∂P, ∀ n, seqStart (Ξ ω) n ≠ ⊤ →
      (∀ u, entryTime {s | (seqStart (Ξ ω) n).untopD 0 + s ∈ Ξ ω} ∈ initSet u ↔ u < seqLen (Ξ ω) n) ∧
        (entryTime {s | (seqStart (Ξ ω) n).untopD 0 + s ∈ Ξ ω} ∈ returnSet ↔ seqStart (Ξ ω) (n + 1) ≠ ⊤) := by
  filter_upwards [hΞ.mem_of_frequently, ae_seqStart_interval h𝓕 hΞ hR, ae_seqStop_ne_top h𝓕 hΞ hc hg]
    with ω hright hint htop n hne
  have hstop : ∀ y : ℝ≥0, seqStop (Ξ ω) n = (y : WithTop ℝ≥0) → y ∉ Ξ ω := fun y hy ↦
    seqStop_notMem (hint (n + 1)) hy
  refine ⟨fun u ↦ ?_, ?_⟩
  · refine (entryTime_mem_initSet_iff (C := {s | (seqStart (Ξ ω) n).untopD 0 + s ∈ Ξ ω})
      (rightClosed_add_shift hright _) _).trans ((Icc_subset_iff_lt_seqStop (eq_coe_untopD hne) hstop).trans ?_)
    obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 (htop n hne)
    rw [seqLen, ← hy, WithTop.untopD_coe, lt_tsub_iff_left]
    exact WithTop.coe_lt_coe
  · exact (entryTime_mem_returnSet_iff (C := {s | (seqStart (Ξ ω) n).untopD 0 + s ∈ Ξ ω})
      (rightClosed_add_shift hright _)).trans
        (exists_return_iff_seqStart_succ_ne_top hright (eq_coe_untopD hne) hstop)

private lemma measurableSet_length_gt {Ω' : Type*} [MeasurableSpace Ω'] {a b : Ω' → WithTop ℝ≥0} (ha : Measurable a)
    (hb : Measurable b) (u : ℝ≥0) : MeasurableSet {ω | a ω ≠ ⊤ ∧ u < (b ω).untopD 0 - (a ω).untopD 0} := by
  have h1 : Measurable fun ω ↦ (b ω).untopD 0 - (a ω).untopD 0 := (hb.untopD 0).sub (ha.untopD 0)
  exact (ha (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl).inter (h1 measurableSet_Ioi)

/-- The lengths of the first `n` intervals are known at the left end point of the interval of number
`n`. -/
private lemma measurableSet_lengths (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (n : ℕ)
    (u : Fin n → ℝ≥0) : MeasurableSet[(isStoppingTime_seqStart h𝓕 hΞ n).ambientSpace]
      ({ω | ∀ i : Fin n, seqStart (Ξ ω) i ≠ ⊤ ∧ u i < seqLen (Ξ ω) i} ∩ {ω | seqStart (Ξ ω) n ≠ ⊤}) := by
  have h : {ω | ∀ i : Fin n, seqStart (Ξ ω) i ≠ ⊤ ∧ u i < seqLen (Ξ ω) i} =
      ⋂ i : Fin n, {ω | seqStart (Ξ ω) i ≠ ⊤ ∧ u i < seqLen (Ξ ω) i} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i ↦ ?_)
    (Kallenberg.Internal.Martingale.measurable_ambientSpace (isStoppingTime_seqStart h𝓕 hΞ n)
      (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl)
  have h1 : Measurable[(isStoppingTime_seqStart h𝓕 hΞ n).ambientSpace] fun ω ↦ seqStart (Ξ ω) i :=
    (Kallenberg.Internal.Martingale.measurable_ambientSpace (isStoppingTime_seqStart h𝓕 hΞ i)).mono
      (Kallenberg.Internal.Martingale.ambientSpace_mono _ _ fun _ ↦ monotone_seqStart _ i.2.le) le_rfl
  have h2 : Measurable[(isStoppingTime_seqStart h𝓕 hΞ n).ambientSpace] fun ω ↦ seqStop (Ξ ω) i :=
    (Kallenberg.Internal.Martingale.measurable_ambientSpace (isStoppingTime_seqStop h𝓕 hΞ i)).mono
      (Kallenberg.Internal.Martingale.ambientSpace_mono _ _ fun _ ↦
        (seqStop_le_seqStart_succ _ _).trans (monotone_seqStart _ i.2)) le_rfl
  exact @measurableSet_length_gt Ω (isStoppingTime_seqStart h𝓕 hΞ n).ambientSpace _ _ h1 h2 (u i)

/-- Regeneration at the left end point of the interval of number `n`. -/
private lemma measureReal_inter_shift_seqStart (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) (n : ℕ)
    (u : Fin n → ℝ≥0) {B : Set (ℝ≥0 → WithTop ℝ≥0)} (hB : MeasurableSet B) :
    P.real (({ω | ∀ i : Fin n, seqStart (Ξ ω) i ≠ ⊤ ∧ u i < seqLen (Ξ ω) i} ∩ {ω | seqStart (Ξ ω) n ≠ ⊤}) ∩
      {ω | entryTime {s | (seqStart (Ξ ω) n).untopD 0 + s ∈ Ξ ω} ∈ B}) = R.real B *
        P.real ({ω | ∀ i : Fin n, seqStart (Ξ ω) i ≠ ⊤ ∧ u i < seqLen (Ξ ω) i} ∩ {ω | seqStart (Ξ ω) n ≠ ⊤}) :=
  measureReal_inter_shift_event hΞ (isStoppingTime_seqStart h𝓕 hΞ n)
    (σ := fun ω ↦ (seqStart (Ξ ω) n).untopD 0) (fun _ h ↦ eq_coe_untopD h) hB (ae_seqStart_mem hΞ n)
    (measurableSet_lengths h𝓕 hΞ n u) fun _ hω ↦ hω.2

/-- The joint law of the first `n` lengths, on the event that there is an interval of number `n`. -/
private lemma measureReal_lengths_inter (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    (hR : R entryInitialIntervalSet = 1) (hc : 0 < c)
    (hg : ∀ u : ℝ≥0, R.real (initSet u) = Real.exp (-(c * u))) (n : ℕ) (u : Fin n → ℝ≥0) :
    P.real ({ω | ∀ i : Fin n, seqStart (Ξ ω) i ≠ ⊤ ∧ u i < seqLen (Ξ ω) i} ∩ {ω | seqStart (Ξ ω) n ≠ ⊤}) =
      R.real returnSet ^ n * ∏ i, Real.exp (-(c * u i)) := by
  induction n with
  | zero =>
    have h : ({ω | ∀ i : Fin 0, seqStart (Ξ ω) i ≠ ⊤ ∧ u i < seqLen (Ξ ω) i} ∩
        {ω | seqStart (Ξ ω) 0 ≠ ⊤}) = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ ⟨fun i ↦ i.elim0, WithTop.coe_ne_top (a := (0 : ℝ≥0))⟩
    rw [h]
    simp
  | succ n ih =>
    have h1 := measureReal_inter_shift_seqStart h𝓕 hΞ n (fun i ↦ u i.castSucc)
      ((measurableSet_initSet (u (Fin.last n))).inter measurableSet_returnSet)
    rw [ih, measureReal_initSet_inter_returnSet h𝓕 hΞ, hg] at h1
    rw [Fin.prod_univ_castSucc, pow_succ]
    refine Eq.trans (measureReal_congr ?_) (h1.trans (by ring))
    filter_upwards [ae_shift_iff h𝓕 hΞ hR hc hg] with ω hω
    refine propext ?_
    change ((∀ i : Fin (n + 1), seqStart (Ξ ω) i ≠ ⊤ ∧ u i < seqLen (Ξ ω) i) ∧ seqStart (Ξ ω) (n + 1) ≠ ⊤) ↔
      ((∀ i : Fin n, seqStart (Ξ ω) i ≠ ⊤ ∧ u i.castSucc < seqLen (Ξ ω) i) ∧ seqStart (Ξ ω) n ≠ ⊤) ∧
        entryTime {s | (seqStart (Ξ ω) n).untopD 0 + s ∈ Ξ ω} ∈ initSet (u (Fin.last n)) ∧
          entryTime {s | (seqStart (Ξ ω) n).untopD 0 + s ∈ Ξ ω} ∈ returnSet
    rw [Fin.forall_fin_succ']
    simp only [Fin.val_castSucc, Fin.val_last]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨h1, h2⟩, ((hω n h2).1 _).2 h3, (hω n h2).2.2 h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h2, ((hω n h2).1 _).1 h3⟩, (hω n h2).2.1 h4⟩

private lemma measureReal_seqStart_ne_top (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    (hR : R entryInitialIntervalSet = 1) (hc : 0 < c)
    (hg : ∀ u : ℝ≥0, R.real (initSet u) = Real.exp (-(c * u))) (n : ℕ) :
    P.real {ω | seqStart (Ξ ω) n ≠ ⊤} = R.real returnSet ^ n := by
  have h := measureReal_lengths_inter h𝓕 hΞ hR hc hg n fun _ ↦ 0
  simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, Finset.prod_const_one, mul_one] at h
  rw [← h]
  refine measureReal_congr ?_
  filter_upwards [ae_seqStart_interval h𝓕 hΞ hR, ae_shift_iff h𝓕 hΞ hR hc hg, hΞ.zero_mem,
    hΞ.mem_of_frequently] with ω hint hω h0 hright
  refine propext ⟨fun h ↦ ⟨fun i ↦ ?_, h⟩, fun h ↦ h.2⟩
  have hi : seqStart (Ξ ω) i ≠ ⊤ := ne_top_of_le_ne_top h (monotone_seqStart _ i.2.le)
  refine ⟨hi, ((hω i hi).1 0).1 ((entryTime_mem_initSet_iff
    (C := {s | (seqStart (Ξ ω) i).untopD 0 + s ∈ Ξ ω}) (rightClosed_add_shift hright _) 0).2 fun s hs ↦ ?_)⟩
  have hs0 : s = 0 := le_antisymm hs bot_le
  change (seqStart (Ξ ω) i).untopD 0 + s ∈ Ξ ω
  rw [hs0, add_zero]
  exact seqStart_mem hright h0 (eq_coe_untopD hi)

/-- If `Ξ` starts with an interval of exponential length, it is a union of intervals of i.i.d.
exponential lengths. -/
private lemma hasExponentialIntervals_of_initSet (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    (hR : R entryInitialIntervalSet = 1) (hc : 0 < c)
    (hg : ∀ u : ℝ≥0, R.real (initSet u) = Real.exp (-(c * u))) : HasExponentialIntervals Ξ P := by
  have hprobR : IsProbabilityMeasure R := hΞ.isProbabilityMeasure
  have hR1 : R (initSet 1) ≠ 0 := by
    rw [← measureReal_ne_zero_iff (measure_ne_top _ _), hg]
    exact (Real.exp_pos _).ne'
  have hm1 (n : ℕ) : Measurable fun ω ↦ seqStart (Ξ ω) n := (isStoppingTime_seqStart h𝓕 hΞ n).measurable'
  have hm2 (n : ℕ) : Measurable fun ω ↦ seqStop (Ξ ω) n := (isStoppingTime_seqStop h𝓕 hΞ n).measurable'
  refine ⟨c, fun n ω ↦ seqStart (Ξ ω) n, fun n ω ↦ seqLen (Ξ ω) n, hc, hm1,
    fun n ↦ ((hm2 n).untopD 0).sub ((hm1 n).untopD 0), ?_, fun n u ↦ ?_⟩
  · filter_upwards [hΞ.mem_of_frequently, ae_seqStart_interval h𝓕 hΞ hR, ae_seqStop_ne_top h𝓕 hΞ hc hg,
      ae_tendsto_seqStart h𝓕 hΞ hR1] with ω hright hint htop hlim
    have hlen (n : ℕ) : seqStart (Ξ ω) n + seqLen (Ξ ω) n = seqStop (Ξ ω) n := by
      by_cases hne : seqStart (Ξ ω) n = ⊤
      · have h := seqStart_le_seqStop (Ξ ω) n
        rw [hne, top_le_iff] at h
        rw [h, hne, WithTop.top_add]
      · obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 hne
        obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 (htop n hne)
        have hxy : x ≤ y := WithTop.coe_le_coe.1 (hy ▸ hx ▸ seqStart_le_seqStop (Ξ ω) n)
        rw [seqLen, ← hx, ← hy, WithTop.untopD_coe, WithTop.untopD_coe, ← WithTop.coe_add,
          add_tsub_cancel_of_le hxy]
    refine ⟨rfl, fun n ↦ ?_, hlim, ?_⟩
    · by_cases hne : seqStart (Ξ ω) (n + 1) = ⊤
      · exact Or.inl hne
      · right
        rw [hlen]
        refine lt_of_le_of_ne (seqStop_le_seqStart_succ _ n) fun h ↦ ?_
        obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hne
        exact seqStop_notMem (hint (n + 1)) (h.trans hz.symm) (entryTop_mem hright hz.symm)
    · simp only [hlen]
      exact eq_iUnion_intervals hlim
  · cases n with
    | zero => simp
    | succ n =>
      have hA : {ω | ∀ i : Fin (n + 1), seqStart (Ξ ω) i ≠ ⊤} = {ω | seqStart (Ξ ω) n ≠ ⊤} := by
        ext ω
        exact ⟨fun h ↦ h (Fin.last n), fun h i ↦
          ne_top_of_le_ne_top h (monotone_seqStart _ (Nat.lt_succ_iff.1 i.2))⟩
      have h1 := measureReal_inter_shift_seqStart h𝓕 hΞ n (fun i ↦ u i.castSucc)
        (measurableSet_initSet (u (Fin.last n)))
      rw [measureReal_lengths_inter h𝓕 hΞ hR hc hg, hg] at h1
      have h2 : P.real {ω | ∀ i : Fin (n + 1), seqStart (Ξ ω) i ≠ ⊤ ∧ u i < seqLen (Ξ ω) i} =
          P.real {ω | seqStart (Ξ ω) n ≠ ⊤} * ∏ i, Real.exp (-(c * u i)) := by
        rw [measureReal_seqStart_ne_top h𝓕 hΞ hR hc hg, Fin.prod_univ_castSucc]
        refine Eq.trans (measureReal_congr ?_) (h1.trans (by ring))
        filter_upwards [ae_shift_iff h𝓕 hΞ hR hc hg] with ω hω
        refine propext ?_
        change (∀ i : Fin (n + 1), seqStart (Ξ ω) i ≠ ⊤ ∧ u i < seqLen (Ξ ω) i) ↔
          ((∀ i : Fin n, seqStart (Ξ ω) i ≠ ⊤ ∧ u i.castSucc < seqLen (Ξ ω) i) ∧ seqStart (Ξ ω) n ≠ ⊤) ∧
            entryTime {s | (seqStart (Ξ ω) n).untopD 0 + s ∈ Ξ ω} ∈ initSet (u (Fin.last n))
        rw [Fin.forall_fin_succ']
        simp only [Fin.val_castSucc, Fin.val_last]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h1, h2⟩, ((hω n h2).1 _).2 h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, h2, ((hω n h2).1 _).1 h3⟩
      rw [hA, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le, ← ofReal_measureReal,
        ← ofReal_measureReal, h2, ENNReal.ofReal_mul measureReal_nonneg]

end Lengths

/-! ### The five cases -/

section Cases

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {Ξ : Ω → Set ℝ≥0}
  {R : Measure (ℝ≥0 → WithTop ℝ≥0)}

/-- If the interior of `Ξ` is dense in `Ξ`, then `Ξ` starts with an interval. -/
private lemma entryInitialIntervalSet_eq_one (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P)
    (h : ∀ᵐ ω ∂P, closure (interior (Ξ ω)) = closure (Ξ ω)) : R entryInitialIntervalSet = 1 := by
  have hprobR : IsProbabilityMeasure R := hΞ.isProbabilityMeasure
  refine (entryProcess_zero_one hΞ measurableSet_entryInitialIntervalSet
    (measurableSet_entryInitialInterval_preimage h𝓕 hΞ)).resolve_left fun hR0 ↦ ?_
  have hRc : R entryInitialIntervalSetᶜ = 1 := by
    rw [prob_compl_eq_one_sub measurableSet_entryInitialIntervalSet, hR0, tsub_zero]
  have hq (q : ℚ) := ae_shift_event_of_measure_eq_one hΞ (isStoppingTime_entryTime h𝓕 hΞ (Real.toNNReal q))
    (σ := fun ω ↦ (entryTime (Ξ ω) (Real.toNNReal q)).untopD 0) (fun ω h ↦ eq_coe_untopD h)
    measurableSet_entryInitialIntervalSet.compl hRc (by
      filter_upwards [hΞ.mem_of_frequently] with ω hright hne
      exact (entryTime_mem_and_eq_self_iff hright _).1 _ (eq_coe_untopD hne))
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [ae_all_iff.2 hq, hΞ.zero_mem, hΞ.mem_of_frequently, h] with ω h1 h0 hright h
    have hne : (interior (Ξ ω)).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty.1 hne, closure_empty] at h
      exact (h ▸ subset_closure h0 : (0 : ℝ≥0) ∈ (∅ : Set ℝ≥0))
    obtain ⟨x, hx⟩ := hne
    obtain ⟨u, hxu, hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx) : interior (Ξ ω) ∈ 𝓝[≥] x)
    obtain ⟨q, -, hxq, hqu⟩ := (NNReal.lt_iff_exists_rat_btwn x u).1 hxu
    have hqΞ : Real.toNNReal q ∈ Ξ ω := interior_subset (hu ⟨hxq.le, hqu.le⟩)
    have hqe := (entryTime_mem_and_eq_self_iff hright _).2.2 hqΞ
    have h2 := h1 q (by rw [hqe]; exact WithTop.coe_ne_top)
    rw [hqe, WithTop.untopD_coe] at h2
    refine h2 ((hasInitialInterval_iff_entryInitialInterval (C := {s | Real.toNNReal q + s ∈ Ξ ω})
      (rightClosed_add_shift hright _)).1 ⟨u - Real.toNNReal q, tsub_pos_of_lt hqu, fun s hs ↦ ?_⟩)
    exact interior_subset (s := Ξ ω) (hu ⟨hxq.le.trans le_self_add, (lt_tsub_iff_left.1 hs.2).le⟩)
  exact hfalse.exists.elim fun _ h ↦ h

/-- In the case (iii) the set starts with a bounded interval, open on the right. -/
private lemma ae_firstInterval_of_hasExponentialIntervals {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Ξ : Ω → Set ℝ≥0} (h0 : ∀ᵐ ω ∂P, 0 ∈ Ξ ω) (h : HasExponentialIntervals Ξ P) :
    ∀ᵐ ω ∂P, ∃ δ : ℝ≥0, 0 < δ ∧ Set.Ico 0 δ ⊆ Ξ ω ∧ δ ∉ Ξ ω := by
  obtain ⟨c, σ, γ, -, -, -, h, -⟩ := h
  filter_upwards [h0, h] with ω h0 ⟨hσ0, hσ, _, hΞ⟩
  have hmono : Monotone fun n ↦ σ n ω := monotone_nat_of_le_succ fun n ↦ by
    rcases hσ n with h | h
    · rw [h]; exact le_top
    · exact le_self_add.trans h.le
  have hlt (n : ℕ) : (γ 0 ω : WithTop ℝ≥0) < σ (n + 1) ω := by
    refine lt_of_lt_of_le ?_ (hmono (Nat.le_add_left 1 n))
    rcases hσ 0 with h | h
    · exact (WithTop.coe_lt_top _).trans_eq h.symm
    · rwa [hσ0, zero_add] at h
  have hpos : 0 < γ 0 ω := by
    rw [hΞ] at h0
    obtain ⟨n, h1, h2⟩ := h0
    cases n with
    | zero =>
      rw [hσ0, zero_add] at h2
      exact WithTop.coe_lt_coe.1 h2
    | succ n =>
      exact absurd (WithTop.coe_lt_coe.1 ((hlt n).trans_le h1)) (not_lt_of_ge bot_le)
  refine ⟨γ 0 ω, hpos, fun t ht ↦ ?_, fun hmem ↦ ?_⟩
  · rw [hΞ]
    refine ⟨0, ?_, ?_⟩
    · rw [hσ0]
      exact WithTop.coe_le_coe.2 (bot_le : (0 : ℝ≥0) ≤ t)
    · rw [hσ0, zero_add]
      exact WithTop.coe_lt_coe.2 ht.2
  · rw [hΞ] at hmem
    obtain ⟨n, h1, h2⟩ := hmem
    cases n with
    | zero =>
      rw [hσ0, zero_add] at h2
      exact lt_irrefl _ h2
    | succ n => exact lt_irrefl _ ((hlt n).trans_le h1)

/-- The five cases, for one path. -/
private def PathCase (C : Set ℝ≥0) : Fin 5 → Prop
  | 0 => ∀ t, (C ∩ Set.Iic t).Finite
  | 1 => C = Set.univ
  | 2 => ∃ δ : ℝ≥0, 0 < δ ∧ Set.Ico 0 δ ⊆ C ∧ δ ∉ C
  | 3 => IsNowhereDense C ∧ Preperfect C ∧ closure C = (lebesgueNNReal.restrict C).support
  | 4 => IsNowhereDense C ∧ Preperfect C ∧ lebesgueNNReal C = 0

private lemma not_finite_of_Ico_subset {C : Set ℝ≥0} {δ : ℝ≥0} (hδ : 0 < δ) (h : Set.Ico 0 δ ⊆ C)
    (hfin : ∀ t, (C ∩ Set.Iic t).Finite) : False :=
  Set.Ico_infinite hδ ((hfin δ).subset fun _ hs ↦ ⟨h hs, hs.2.le⟩)

private lemma not_isNowhereDense_of_Ico_subset {C : Set ℝ≥0} {δ : ℝ≥0} (hδ : 0 < δ) (h : Set.Ico 0 δ ⊆ C)
    (hnd : IsNowhereDense C) : False := by
  obtain ⟨x, hx⟩ := Set.nonempty_Ioo.2 hδ
  have hsub : Set.Ioo 0 δ ⊆ interior (closure C) :=
    interior_maximal ((Set.Ioo_subset_Ico_self.trans h).trans subset_closure) isOpen_Ioo
  rw [IsNowhereDense] at hnd
  rw [hnd] at hsub
  exact hsub hx

private lemma not_preperfect_of_finite {C : Set ℝ≥0} (h0 : 0 ∈ C) (hC : ∀ t, (C ∩ Set.Iic t).Finite)
    (hp : Preperfect C) : False := not_accPt_of_finite hC 0 (hp 0 h0)

/-- The five cases exclude each other. -/
private lemma pathCase_unique {C : Set ℝ≥0} (h0 : 0 ∈ C) {i j : Fin 5} (hi : PathCase C i) (hj : PathCase C j) :
    i = j := by
  have huniv (h : PathCase C 1) : Set.Ico 0 (1 : ℝ≥0) ⊆ C := by
    rw [show C = Set.univ from h]
    exact Set.subset_univ _
  have h01 (h : PathCase C 0) (h' : PathCase C 1) : False := not_finite_of_Ico_subset zero_lt_one (huniv h') h
  have h02 (h : PathCase C 0) (h' : PathCase C 2) : False := by
    obtain ⟨δ, hδ, hsub, -⟩ := h'
    exact not_finite_of_Ico_subset hδ hsub h
  have h03 (h : PathCase C 0) (h' : PathCase C 3) : False := not_preperfect_of_finite h0 h h'.2.1
  have h04 (h : PathCase C 0) (h' : PathCase C 4) : False := not_preperfect_of_finite h0 h h'.2.1
  have h12 (h : PathCase C 1) (h' : PathCase C 2) : False := by
    obtain ⟨δ, -, -, hδ⟩ := h'
    rw [show C = Set.univ from h] at hδ
    exact hδ (Set.mem_univ _)
  have h13 (h : PathCase C 1) (h' : PathCase C 3) : False :=
    not_isNowhereDense_of_Ico_subset zero_lt_one (huniv h) h'.1
  have h14 (h : PathCase C 1) (h' : PathCase C 4) : False :=
    not_isNowhereDense_of_Ico_subset zero_lt_one (huniv h) h'.1
  have h23 (h : PathCase C 2) (h' : PathCase C 3) : False := by
    obtain ⟨δ, hδ, hsub, -⟩ := h
    exact not_isNowhereDense_of_Ico_subset hδ hsub h'.1
  have h24 (h : PathCase C 2) (h' : PathCase C 4) : False := by
    obtain ⟨δ, hδ, hsub, -⟩ := h
    exact not_isNowhereDense_of_Ico_subset hδ hsub h'.1
  have h34 (h : PathCase C 3) (h' : PathCase C 4) : False := by
    have h1 := h.2.2
    rw [Measure.restrict_eq_zero.2 h'.2.2, Measure.support_zero] at h1
    exact (h1 ▸ subset_closure h0 : (0 : ℝ≥0) ∈ (∅ : Set ℝ≥0))
  match i, j, hi, hj with
  | 0, 0, _, _ => rfl
  | 1, 1, _, _ => rfl
  | 2, 2, _, _ => rfl
  | 3, 3, _, _ => rfl
  | 4, 4, _, _ => rfl
  | 0, 1, hi, hj => exact (h01 hi hj).elim
  | 0, 2, hi, hj => exact (h02 hi hj).elim
  | 0, 3, hi, hj => exact (h03 hi hj).elim
  | 0, 4, hi, hj => exact (h04 hi hj).elim
  | 1, 2, hi, hj => exact (h12 hi hj).elim
  | 1, 3, hi, hj => exact (h13 hi hj).elim
  | 1, 4, hi, hj => exact (h14 hi hj).elim
  | 2, 3, hi, hj => exact (h23 hi hj).elim
  | 2, 4, hi, hj => exact (h24 hi hj).elim
  | 3, 4, hi, hj => exact (h34 hi hj).elim
  | 1, 0, hi, hj => exact (h01 hj hi).elim
  | 2, 0, hi, hj => exact (h02 hj hi).elim
  | 3, 0, hi, hj => exact (h03 hj hi).elim
  | 4, 0, hi, hj => exact (h04 hj hi).elim
  | 2, 1, hi, hj => exact (h12 hj hi).elim
  | 3, 1, hi, hj => exact (h13 hj hi).elim
  | 4, 1, hi, hj => exact (h14 hj hi).elim
  | 3, 2, hi, hj => exact (h23 hj hi).elim
  | 4, 2, hi, hj => exact (h24 hj hi).elim
  | 4, 3, hi, hj => exact (h34 hj hi).elim

omit [IsProbabilityMeasure P] in
private lemma ae_pathCase (h0 : ∀ᵐ ω ∂P, 0 ∈ Ξ ω) {i : Fin 5} (h : RegenerativeSetCase Ξ P i) :
    ∀ᵐ ω ∂P, PathCase (Ξ ω) i := by
  match i, h with
  | 0, h => exact h
  | 1, h => exact h
  | 2, h => exact ae_firstInterval_of_hasExponentialIntervals h0 h
  | 3, h => exact h
  | 4, h => exact h

/-- One of the five cases occurs. -/
private lemma exists_regenerativeSetCase (h𝓕 : 𝓕.IsCompleteFor P) (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    ∃ i, RegenerativeSetCase Ξ P i := by
  rcases ae_finite_or_ae_preperfect h𝓕 hΞ with hfin | hperf
  · exact ⟨0, hfin⟩
  obtain ⟨hnd, -, hleb⟩ := xor_isNowhereDense_and_isolated_and_lebesgueNNReal_of_isRegenerativeSet h𝓕 hΞ
  rcases hnd with ⟨hnd, -⟩ | ⟨hint, -⟩
  · rcases hleb with ⟨hleb, -⟩ | ⟨hleb, -⟩
    · refine ⟨4, ?_⟩
      change ∀ᵐ ω ∂P, IsNowhereDense (Ξ ω) ∧ Preperfect (Ξ ω) ∧ lebesgueNNReal (Ξ ω) = 0
      filter_upwards [hnd, hperf, hleb] with ω h1 h2 h3
      exact ⟨h1, h2, h3⟩
    · refine ⟨3, ?_⟩
      change ∀ᵐ ω ∂P, IsNowhereDense (Ξ ω) ∧ Preperfect (Ξ ω) ∧
        closure (Ξ ω) = (lebesgueNNReal.restrict (Ξ ω)).support
      filter_upwards [hnd, hperf, hleb] with ω h1 h2 h3
      exact ⟨h1, h2, h3.symm⟩
  · have hR := entryInitialIntervalSet_eq_one h𝓕 hΞ hint
    obtain ⟨c, hg⟩ := exists_measureReal_initSet_eq_exp h𝓕 hΞ hR
    rcases eq_or_ne c 0 with rfl | hc
    · refine ⟨1, ?_⟩
      change ∀ᵐ ω ∂P, Ξ ω = Set.univ
      have hn (n : ℕ) : ∀ᵐ ω ∂P, entryTime (Ξ ω) ∈ initSet (n : ℝ≥0) := by
        have h := hg n
        rw [NNReal.coe_zero, zero_mul, neg_zero, Real.exp_zero, measureReal_eq h𝓕 hΞ (measurableSet_initSet _),
          measureReal_def, ENNReal.toReal_eq_one_iff] at h
        exact (prob_compl_eq_zero_iff (𝓕.le _ _ (measurableSet_initSet_preimage h𝓕 hΞ _))).2 h
      filter_upwards [ae_all_iff.2 hn, hΞ.mem_of_frequently] with ω h hright
      refine Set.eq_univ_of_forall fun t ↦ ?_
      obtain ⟨n, hnt⟩ := exists_nat_ge t
      exact (entryTime_mem_initSet_iff hright _).1 (h n) t hnt
    · exact ⟨2, hasExponentialIntervals_of_initSet h𝓕 hΞ hR (pos_iff_ne_zero.2 hc) hg⟩

/-- [kallenberg2021], Theorem 29.7, for an abstract regenerative set `Ξ`: exactly one of the five
cases occurs, and the case (iii) is excluded if `Ξ` is almost surely closed. -/
theorem existsUnique_regenerativeSetCase_of_isRegenerativeSet (h𝓕 : 𝓕.IsCompleteFor P) {Ξ : Ω → Set ℝ≥0}
    {R : Measure (ℝ≥0 → WithTop ℝ≥0)} (hΞ : IsRegenerativeSet Ξ 𝓕 R P) :
    (∃! i, RegenerativeSetCase Ξ P i) ∧ ((∀ᵐ ω ∂P, IsClosed (Ξ ω)) → ¬ HasExponentialIntervals Ξ P) := by
  constructor
  · obtain ⟨i, hi⟩ := exists_regenerativeSetCase h𝓕 hΞ
    refine ⟨i, hi, fun j hj ↦ ?_⟩
    obtain ⟨ω, h0, h1, h2⟩ :=
      (hΞ.zero_mem.and ((ae_pathCase hΞ.zero_mem hj).and (ae_pathCase hΞ.zero_mem hi))).exists
    exact pathCase_unique h0 h1 h2
  · intro hcl h
    obtain ⟨ω, hω, δ, hδ, hsub, hδΞ⟩ := (hcl.and (ae_firstInterval_of_hasExponentialIntervals hΞ.zero_mem h)).exists
    refine hδΞ (closure_minimal hsub hω ?_)
    rw [closure_Ico hδ.ne]
    exact ⟨bot_le, le_rfl⟩

end Cases

end Kallenberg.Internal.LocalTime
