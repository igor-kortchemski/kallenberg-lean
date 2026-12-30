/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.StoppedMarks

/-! # Auxiliary results: Exact count probabilities and exclusivity

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.LongExcursionRows`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-- If the long gap starts are locally finite on the left, the `n`-th long excursion belongs to
`D_h` whenever `n < κ_h`. -/
private lemma nthLongExcursion_mem_longExcursions {S : Type*} [TopologicalSpace S] {a : S}
    {x : CadlagPath S} {h : ℝ≥0} {n : ℕ}
    (hloc : ∀ t : ℝ≥0, (longGapStarts (x.timesAt a) h ∩ Set.Iic t).Finite)
    (hn : (n : ℕ∞) < x.longExcursionCount a h) :
    x.nthLongExcursion a h n ∈ longExcursions a h := by
  have hcount : (n : ℕ∞) < (longGapStarts (x.timesAt a) h).encard := by
    rwa [← longExcursionCount_eq_encard]
  have hsne : nthLongGapStart (x.timesAt a) h n ≠ ⊤ :=
    (GapRanks.nth_ne_top_iff hloc).mpr hcount
  set s : ℝ≥0 := (nthLongGapStart (x.timesAt a) h n).toNNReal
  have hs_coe : (s : ℝ≥0∞) = nthLongGapStart (x.timesAt a) h n :=
    ENNReal.coe_toNNReal hsne
  have hslong : s ∈ longGapStarts (x.timesAt a) h :=
    (GapRanks.nth_eq_coe_iff.mp hs_coe.symm).1
  have hmem := excursionFrom_mem_excursionPaths (a := a) (x := x) hslong.1
  have hgt : (h : ℝ≥0∞) < (x.excursionFrom a s).excursionLength a := by
    have hlt : (s : ℝ≥0∞) + (h : ℝ≥0∞) <
        (s : ℝ≥0∞) + (x.excursionFrom a s).excursionLength a := by
      rw [hmem.2]
      exact hslong.2
    exact (ENNReal.add_lt_add_iff_left (by simp)).mp hlt
  simpa [longExcursions, CadlagPath.nthLongExcursion, s] using And.intro hmem.1 hgt

/-- A count in `ℕ∞` whose finite cuts are described by predicates `b n` with
`n < κ ↔ ∀ j < n, b j` is equal to `n + 1` iff `b 0, …, b (n - 1)` hold and `b n` fails. -/
private lemma eq_natCast_succ_iff_lt_iff {κ : ℕ∞} {b : ℕ → Prop}
    (h : ∀ n : ℕ, ((n : ℕ∞) < κ ↔ ∀ j < n, b j)) (n : ℕ) :
    κ = ((n + 1 : ℕ) : ℕ∞) ↔ (∀ j < n, b j) ∧ ¬ b n := by
  constructor
  · intro hκ
    subst hκ
    refine ⟨(h n).mp (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)), ?_⟩
    intro hbn
    have hlt : ((n + 1 : ℕ) : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by
      apply (h (n + 1)).mpr
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact (h n).mp (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)) j hlt
      · exact hbn
    exact lt_irrefl _ hlt
  · rintro ⟨hprev, hnot⟩
    have hltn : (n : ℕ∞) < κ := (h n).mpr hprev
    have hnotsucc : ¬ ((n + 1 : ℕ) : ℕ∞) < κ := by
      intro hsucc
      have hb := (h (n + 1)).mp hsucc
      exact hnot (hb n (Nat.lt_succ_self n))
    have hne : κ ≠ ⊤ := by
      intro hκ
      apply hnotsucc
      rw [hκ]
      exact WithTop.coe_lt_top _
    rcases WithTop.ne_top_iff_exists.mp hne with ⟨m, hm⟩
    have hltn' : (n : ℕ∞) < (m : ℕ∞) := by
      rw [← hm] at hltn
      exact hltn
    have hmn : n < m := ENat.natCast_lt_natCast.mp hltn'
    have hmle : m ≤ n + 1 := by
      by_contra hgt
      have hlt : n + 1 < m := Nat.lt_of_not_ge hgt
      apply hnotsucc
      rw [← hm]
      exact ENat.natCast_lt_natCast.mpr hlt
    have hmeq : m = n + 1 := le_antisymm hmle (Nat.succ_le_of_lt hmn)
    calc
      κ = (m : ℕ∞) := hm.symm
      _ = ((n + 1 : ℕ) : ℕ∞) := by rw [hmeq]

/-- A count in `ℕ∞` whose finite cuts are described by predicates `b n` is top iff all `b n` hold.
-/
private lemma eq_top_iff_forall_lt_iff {κ : ℕ∞} {b : ℕ → Prop}
    (h : ∀ n : ℕ, ((n : ℕ∞) < κ ↔ ∀ j < n, b j)) :
    κ = ⊤ ↔ ∀ j : ℕ, b j := by
  constructor
  · intro hκ j
    have hlt : ((j + 1 : ℕ) : ℕ∞) < κ := by rw [hκ]; exact WithTop.coe_lt_top _
    exact (h (j + 1)).mp hlt j (Nat.lt_succ_self j)
  · intro hb
    rcases eq_or_ne κ ⊤ with hκ | hne
    · exact hκ
    · exfalso
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have hlt : ((m + 1 : ℕ) : ℕ∞) < κ := (h (m + 1)).mpr fun j _ => hb j
      rw [← hm] at hlt
      exact (not_lt_of_ge (Nat.le_succ m)) (ENat.natCast_lt_natCast.mp hlt)

private lemma measurable_succ_natCast : Measurable (fun n : ℕ => ((n + 1 : ℕ) : ℕ∞)) := by
  fun_prop

private lemma not_ae_zero_and_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Ω → ℕ∞}
    (h0 : ∀ᵐ ω ∂P, κ ω = 0) (h1 : ∀ᵐ ω ∂P, κ ω = ⊤) : False := by
  have h : ∀ᵐ ω ∂P, (0 : ℕ∞) = ⊤ := by
    filter_upwards [h0, h1] with ω h0ω h1ω
    rw [h0ω] at h1ω
    exact h1ω
  have hset : P {ω | ¬ ((0 : ℕ∞) = ⊤)} = 0 := ae_iff.mp h
  have hset_eq : {ω | ¬ ((0 : ℕ∞) = ⊤)} = (Set.univ : Set Ω) := by
    ext ω
    simp
  rw [hset_eq, measure_univ] at hset
  exact one_ne_zero hset

private lemma not_ae_zero_and_hasLaw {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Ω → ℕ∞} {p : unitInterval}
    (h0 : ∀ᵐ ω ∂P, κ ω = 0)
    (h : HasLaw κ ((geometricMeasure p).map fun n : ℕ => ((n + 1 : ℕ) : ℕ∞)) P) : False := by
  have hP1 : P {ω | κ ω = 0} = 1 := by
    have hcongr : {ω | κ ω = 0} =ᵐ[P] Set.univ := by
      filter_upwards [h0] with ω hω
      simp [hω]
    rw [measure_congr hcongr, measure_univ]
  have hP0 : P {ω | κ ω = 0} = 0 := by
    have hval : P {ω | κ ω = 0} =
        ((geometricMeasure p).map (fun n : ℕ => ((n + 1 : ℕ) : ℕ∞))) {0} := by
      simpa using h.measure_eq (p := fun x => x = 0) (measurableSet_singleton 0)
    rw [hval]
    rw [Measure.map_apply measurable_succ_natCast (measurableSet_singleton 0)]
    have hpre : (fun n : ℕ => ((n + 1 : ℕ) : ℕ∞)) ⁻¹' {0} = ∅ := by
      ext n
      simp
    rw [hpre, measure_empty]
  rw [hP1] at hP0
  exact one_ne_zero hP0

private lemma not_ae_top_and_hasLaw {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Ω → ℕ∞} {p : unitInterval}
    (h1 : ∀ᵐ ω ∂P, κ ω = ⊤)
    (h : HasLaw κ ((geometricMeasure p).map fun n : ℕ => ((n + 1 : ℕ) : ℕ∞)) P) : False := by
  have hP1 : P {ω | κ ω = ⊤} = 1 := by
    have hcongr : {ω | κ ω = ⊤} =ᵐ[P] Set.univ := by
      filter_upwards [h1] with ω hω
      simp [hω]
    rw [measure_congr hcongr, measure_univ]
  have hP0 : P {ω | κ ω = ⊤} = 0 := by
    have hval : P {ω | κ ω = ⊤} =
        ((geometricMeasure p).map (fun n : ℕ => ((n + 1 : ℕ) : ℕ∞))) {⊤} := by
      simpa using h.measure_eq (p := fun x => x = ⊤) (measurableSet_singleton ⊤)
    rw [hval]
    rw [Measure.map_apply measurable_succ_natCast (measurableSet_singleton ⊤)]
    have hpre : (fun n : ℕ => ((n + 1 : ℕ) : ℕ∞)) ⁻¹' {⊤} = ∅ := by
      ext n
      simp
    rw [hpre, measure_empty]
  rw [hP1] at hP0
  exact one_ne_zero hP0

section

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S}
  {X : Ω → CadlagPath S} {R : Measure (ℝ≥0 → S)}

variable [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 29.9, first part: let `X` start at `a` and be regenerative at `a`, and
let `h > 0`, or `h ≥ 0` if the recurrence time is almost surely positive. Then exactly one of the
three cases of `LongExcursionCase` occurs: `κ_h = 0` almost surely, or `κ_h = ∞` almost surely, or
`κ_h` is geometric with mean in `[1, ∞)`. -/
theorem existsUnique_longExcursionCase (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {h : ℝ≥0}
    (hh : 0 < h ∨ ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1) :
    ∃! i, LongExcursionCase a X h P i := by
  classical
  have : P.IsComplete := h𝓕.isComplete
  let κ : Ω → ℕ∞ := fun ω => (X ω).longExcursionCount a h
  have hXm : Measurable X := measurable_path hX.adapted
  have hκ_meas : Measurable κ := by
    exact (GapObservations.aemeasurable_longCount (P := P) (X := X) (a := a)
      hXm.aemeasurable h ⊤).nullMeasurable.measurable_of_complete
  by_cases hzero : ∀ᵐ ω ∂P, κ ω = 0
  · refine ⟨0, hzero, ?_⟩
    intro j hj
    fin_cases j
    · rfl
    · unfold LongExcursionCase at hj
      exact (not_ae_zero_and_top hzero (by simpa [κ] using hj)).elim
    · unfold LongExcursionCase at hj
      obtain ⟨p, hp, hlaw⟩ := hj
      exact (not_ae_zero_and_hasLaw hzero (by simpa [κ] using hlaw)).elim
  · have hPzero : P {ω | κ ω = 0} = 0 := by
      have hpos : ∀ᵐ ω ∂P, 0 < κ ω := by
        simpa [κ] using LastReturn.ae_pos_count h𝓕 hX h0 hzero
      have h := ae_iff.mp hpos
      convert h using 2
      ext ω
      simp [κ]
    obtain ⟨Ω', mΩ', P', π, Y, hP', hπ, hsurj, hYmeas, hindep, hsame, hspec⟩ :=
      StoppedMarks.exists_pairs h𝓕 hX h0 hh hzero
    let κ' : Ω' → ℕ∞ := fun ω => κ (π ω)
    let Z : ℕ → Ω' → CadlagPath S := fun n ω => (Y n ω).2
    have hZmeas : ∀ n, Measurable (Z n) := fun n => measurable_snd.comp (hYmeas n)
    have hloc_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (longGapStarts ((X ω).timesAt a) h ∩ Set.Iic t).Finite :=
      LastReturn.ae_locallyFinite h𝓕 hX h0 hh
    have hloc'_ae : ∀ᵐ ω ∂P', ∀ t : ℝ≥0,
        (longGapStarts ((X (π ω)).timesAt a) h ∩ Set.Iic t).Finite :=
      hπ.quasiMeasurePreserving.ae hloc_ae
    have hY0_mem : ∀ᵐ ω ∂P', Z 0 ω ∈ longExcursions a h := by
      filter_upwards [hspec, hloc'_ae] with ω hspecω hlocω
      have hposκ' : (0 : ℕ∞) < κ' ω := by
        exact (hspecω 0).1.mpr (fun j hj => absurd hj (Nat.not_lt_zero j))
      have heq : (X (π ω)).nthLongExcursion a h 0 = Z 0 ω := ((hspecω 0).2 hposκ').2
      rw [← heq]
      exact nthLongExcursion_mem_longExcursions hlocω hposκ'
    have hpath_law (n : ℕ) : P'.map (Z n) = P'.map (Z 0) := by
      have h1 := congrArg (Measure.map Prod.snd) (hsame n)
      rw [Measure.map_map measurable_snd (hYmeas n),
        Measure.map_map measurable_snd (hYmeas 0)] at h1
      simpa [Z, Function.comp_def] using h1
    have hmapD (n : ℕ) : (P'.map (Z n)) (longExcursions a h) = 1 := by
      rw [hpath_law n]
      rw [Measure.map_apply₀ (hZmeas 0).aemeasurable
        (nullMeasurableSet_longExcursions h (P'.map (Z 0)))]
      have hcongr : Z 0 ⁻¹' longExcursions a h =ᵐ[P'] Set.univ := by
        filter_upwards [hY0_mem] with ω hω
        simp [Set.mem_preimage, hω]
      rw [measure_congr hcongr, measure_univ]
    have hYmem_n (n : ℕ) : ∀ᵐ ω ∂P', Z n ω ∈ longExcursions a h := by
      let D : Set (CadlagPath S) := longExcursions a h
      have hDm : NullMeasurableSet D (P'.map (Z n)) :=
        nullMeasurableSet_longExcursions h (P'.map (Z n))
      have hpre_eq : P' (Z n ⁻¹' D) = 1 := by
        rw [← Measure.map_apply₀ (hZmeas n).aemeasurable hDm]
        exact hmapD n
      have hnull : NullMeasurableSet (Z n ⁻¹' D) P' :=
        hDm.preimage ((hZmeas n).quasiMeasurePreserving P')
      have hcompl : P' ((Z n ⁻¹' D)ᶜ) = 0 := by
        rw [measure_compl₀ hnull (measure_ne_top P' _), measure_univ, hpre_eq, tsub_self]
      rw [ae_iff]
      convert hcompl using 2
      ext ω
      simp [D]
    have hYmem : ∀ᵐ ω ∂P', ∀ n : ℕ, Z n ω ∈ longExcursions a h :=
      ae_all_iff.mpr hYmem_n
    let K : Set (ℝ × CadlagPath S) := {q | lifetime a q.2 = ⊤}
    have hKmeas : MeasurableSet K := by
      exact (measurableSet_singleton (⊤ : ℝ≥0∞)).preimage
        ((measurable_lifetime (S := S) (a := a)).comp measurable_snd)
    let E : ℕ → Set Ω' := fun n => (Y n) ⁻¹' K
    have hEmeas : ∀ n, MeasurableSet (E n) := fun n => hKmeas.preimage (hYmeas n)
    have hY_in_K_iff (n : ℕ) (ω : Ω') (hD : Z n ω ∈ longExcursions a h) :
        Y n ω ∈ K ↔ (Z n ω).excursionLength a = ⊤ := by
      change lifetime a (Y n ω).2 = ⊤ ↔ (Z n ω).excursionLength a = ⊤
      rw [lifetime_eq_excursionLength hD.1]
    have hcountK : ∀ᵐ ω ∂P', ∀ n : ℕ,
        ((n : ℕ∞) < κ' ω ↔ ∀ j < n, Y j ω ∉ K) := by
      filter_upwards [hspec, hYmem] with ω hspecω hmemω n
      rw [(hspecω n).1]
      refine forall₂_congr fun j hj => ?_
      have hKiff := hY_in_K_iff j ω (hmemω j)
      constructor
      · intro hlen hmem
        exact hlen (hKiff.mp hmem)
      · intro hmem htop
        exact hmem (hKiff.mpr htop)
    let pp : ℝ≥0∞ := P' (E 0)
    let p : unitInterval := ⟨P'.real (E 0), measureReal_nonneg, measureReal_le_one⟩
    have hpp_eq : pp = ENNReal.ofReal (p : ℝ) := by
      change P' (E 0) = ENNReal.ofReal (P'.real (E 0))
      rw [measureReal_def]
      exact (ENNReal.ofReal_toReal (measure_ne_top P' (E 0))).symm
    have hE_law (n : ℕ) : P' (E n) = pp := by
      calc
        P' (E n) = (P'.map (Y n)) K := (Measure.map_apply (hYmeas n) hKmeas).symm
        _ = (P'.map (Y 0)) K := by rw [hsame n]
        _ = P' (E 0) := Measure.map_apply (hYmeas 0) hKmeas
    have hE_compl (n : ℕ) : P' (E n)ᶜ = 1 - pp := by
      rw [measure_compl (hEmeas n) (measure_ne_top P' _), measure_univ, hE_law n]
    by_cases hp0 : p = 0
    · have hpp0 : pp = 0 := by
        rw [hpp_eq, hp0]
        simp
      have hsurvive (n : ℕ) : ∀ᵐ ω ∂P', Y n ω ∉ K := by
        have hzn : P' (E n) = 0 := by rw [hE_law n, hpp0]
        rw [ae_iff]
        convert hzn using 2
        ext ω
        simp [E]
      have hsurvive_all : ∀ᵐ ω ∂P', ∀ n : ℕ, Y n ω ∉ K := ae_all_iff.mpr hsurvive
      have hκ'_top : ∀ᵐ ω ∂P', κ' ω = ⊤ := by
        filter_upwards [hcountK, hsurvive_all] with ω hc hs
        exact (eq_top_iff_forall_lt_iff (κ := κ' ω) (b := fun j => Y j ω ∉ K)
          (fun n => hc n)).mpr hs
      have hP'_top_ae : P' {ω' | κ' ω' = ⊤} = 1 := by
        have hcongr : {ω' | κ' ω' = ⊤} =ᵐ[P'] Set.univ := by
          filter_upwards [hκ'_top] with ω hω
          simp [hω]
        rw [measure_congr hcongr, measure_univ]
      have hP_top : P {ω | κ ω = ⊤} = 1 := by
        have hpre := hπ.measure_preimage (s := {ω : Ω | κ ω = ⊤})
          (hκ_meas.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton (⊤ : ℕ∞)))
        have hpre_eq : π ⁻¹' {ω : Ω | κ ω = ⊤} = {ω' | κ' ω' = ⊤} := by
          ext ω
          simp [κ']
        rw [← hpre, hpre_eq, hP'_top_ae]
      have hP_top_ae : ∀ᵐ ω ∂P, κ ω = ⊤ := by
        rw [ae_iff]
        have hcompl : P ({ω | κ ω = ⊤}ᶜ) = 0 := by
          have hmeas : MeasurableSet {ω : Ω | κ ω = ⊤} :=
            (measurableSet_singleton (⊤ : ℕ∞)).preimage hκ_meas
          rw [measure_compl hmeas (measure_ne_top P _), measure_univ, hP_top, tsub_self]
        convert hcompl using 2
        ext ω
        simp
      refine ⟨1, hP_top_ae, ?_⟩
      intro j hj
      fin_cases j
      · unfold LongExcursionCase at hj
        exact (not_ae_zero_and_top (by simpa [κ] using hj) hP_top_ae).elim
      · rfl
      · unfold LongExcursionCase at hj
        obtain ⟨q, hq, hlaw⟩ := hj
        exact (not_ae_top_and_hasLaw hP_top_ae (by simpa [κ] using hlaw)).elim
    · have hqq_ne : (p : ℝ) ≠ 0 := fun h => hp0 (Subtype.ext h)
      have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hqq_ne)
      have hp_nonneg : 0 ≤ (p : ℝ) := p.2.1
      have hp_le_one : (p : ℝ) ≤ 1 := p.2.2
      have hpp_one : 1 - pp = ENNReal.ofReal (1 - (p : ℝ)) := by
        calc
          1 - pp = ENNReal.ofReal 1 - ENNReal.ofReal (p : ℝ) := by
            rw [ENNReal.ofReal_one, hpp_eq]
          _ = ENNReal.ofReal (1 - (p : ℝ)) := (ENNReal.ofReal_sub 1 hp_nonneg).symm
      have hgeom (n : ℕ) :
          (1 - pp) ^ n * pp = ENNReal.ofReal ((1 - (p : ℝ)) ^ n * (p : ℝ)) := by
        rw [hpp_one, hpp_eq]
        have hnonneg : 0 ≤ 1 - (p : ℝ) := by linarith
        rw [← ENNReal.ofReal_pow hnonneg]
        rw [ENNReal.ofReal_mul (pow_nonneg hnonneg n)]
      have hEvent_succ (n : ℕ) :
          {ω | κ' ω = ((n + 1 : ℕ) : ℕ∞)} =ᵐ[P']
            ⋂ j : ℕ, ⋂ (_ : j ∈ Finset.range (n + 1)), Y j ⁻¹' (if j = n then K else Kᶜ) := by
        filter_upwards [hcountK] with ω hc
        apply propext
        have hdet := eq_natCast_succ_iff_lt_iff (κ := κ' ω)
          (b := fun j => Y j ω ∉ K) (fun m => hc m) n
        rw [hdet]
        simp only [Set.mem_iInter, Set.mem_preimage]
        constructor
        · rintro ⟨hprev, hnot⟩ j hj
          have hj' : j < n + 1 := Finset.mem_range.mp hj
          by_cases hjn : j = n
          · subst j
            simp only [↓reduceIte]
            by_contra hmemK
            exact hnot hmemK
          · have hlt : j < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hj') hjn
            simp only [ite_eq_right hjn, Set.mem_compl_iff]
            exact hprev j hlt
        · intro hmem
          constructor
          · intro j hj
            have hjam := hmem j (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))
            have hjn : j ≠ n := ne_of_lt hj
            simp only [ite_eq_right hjn, Set.mem_compl_iff] at hjam
            exact hjam
          · intro hnot
            have hmem_n := hmem n (Finset.mem_range.mpr (Nat.lt_succ_self n))
            simp only [↓reduceIte] at hmem_n
            exact hnot hmem_n
      have hprod_eq (n : ℕ) :
          (∏ j ∈ Finset.range (n + 1), P' (Y j ⁻¹' (if j = n then K else Kᶜ))) =
            (1 - pp) ^ n * pp := by
        have hfactor : ∀ j ∈ Finset.range (n + 1),
            P' (Y j ⁻¹' (if j = n then K else Kᶜ)) = if j = n then pp else 1 - pp := by
          intro j hj
          by_cases hjn : j = n
          · subst j
            simpa [E] using hE_law n
          · have : Y j ⁻¹' Kᶜ = (E j)ᶜ := by
              ext ω
              simp [E]
            simp only [ite_eq_right hjn, this]
            exact hE_compl j
        rw [Finset.prod_congr rfl hfactor]
        rw [Finset.prod_range_succ]
        have hprev : (∏ j ∈ Finset.range n, (if j = n then pp else 1 - pp)) =
            (1 - pp) ^ n := by
          rw [Finset.prod_congr rfl (g := fun _ => 1 - pp) (fun j hj => by
            simp only [ite_eq_right (ne_of_lt (Finset.mem_range.mp hj))])]
          rw [Finset.prod_const, Finset.card_range]
        rw [hprev]
        simp
      have hP'_succ (n : ℕ) :
          P' {ω | κ' ω = ((n + 1 : ℕ) : ℕ∞)} = (1 - pp) ^ n * pp := by
        rw [measure_congr (hEvent_succ n)]
        have hprod_ind := hindep.measure_inter_preimage_eq_mul (Finset.range (n + 1))
          (sets := fun j => if j = n then K else Kᶜ) (by
            intro j hj
            by_cases hjn : j = n
            · simp [hjn, hKmeas]
            · simp [hjn, hKmeas.compl])
        rw [hprod_ind]
        exact hprod_eq n
      have hEvent_surv (N : ℕ) :
          {ω | (N : ℕ∞) < κ' ω} =ᵐ[P']
            ⋂ j : ℕ, ⋂ (_ : j ∈ Finset.range N), Y j ⁻¹' Kᶜ := by
        filter_upwards [hcountK] with ω hc
        apply propext
        rw [hc N]
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff, Finset.mem_range]
      have hP'_surv (N : ℕ) :
          P' {ω | (N : ℕ∞) < κ' ω} = ENNReal.ofReal ((1 - (p : ℝ)) ^ N) := by
        rw [measure_congr (hEvent_surv N)]
        have hprod_ind := hindep.measure_inter_preimage_eq_mul (Finset.range N)
          (sets := fun _ => Kᶜ) (by intro j hj; exact hKmeas.compl)
        rw [hprod_ind]
        have hconst : (∏ j ∈ Finset.range N, P' (Y j ⁻¹' Kᶜ)) = (1 - pp) ^ N := by
          have hfac : ∀ j ∈ Finset.range N, P' (Y j ⁻¹' Kᶜ) = 1 - pp := by
            intro j hj
            have : Y j ⁻¹' Kᶜ = (E j)ᶜ := by
              ext ω
              simp [E]
            rw [this, hE_compl j]
          rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]
        rw [hconst, hpp_one]
        have hnonneg : 0 ≤ 1 - (p : ℝ) := by linarith
        rw [← ENNReal.ofReal_pow hnonneg]
      have hP'_top : P' {ω | κ' ω = ⊤} = 0 := by
        have hbound : ∀ N : ℕ, P' {ω | κ' ω = ⊤} ≤ ENNReal.ofReal ((1 - (p : ℝ)) ^ N) := by
          intro N
          have hsub : {ω | κ' ω = ⊤} ⊆ {ω | (N : ℕ∞) < κ' ω} := by
            intro ω hω
            change κ' ω = ⊤ at hω
            change (N : ℕ∞) < κ' ω
            rw [hω]
            exact WithTop.coe_lt_top _
          calc
            P' {ω | κ' ω = ⊤} ≤ P' {ω | (N : ℕ∞) < κ' ω} := measure_mono hsub
            _ = ENNReal.ofReal ((1 - (p : ℝ)) ^ N) := hP'_surv N
        have hbase_nonneg : 0 ≤ 1 - (p : ℝ) := by linarith
        have hbase_lt : 1 - (p : ℝ) < 1 := by linarith
        have hlim_real : Tendsto (fun N : ℕ => (1 - (p : ℝ)) ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nonneg hbase_lt
        have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal ((1 - (p : ℝ)) ^ N))
            atTop (𝓝 0) := by
          simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim_real
        have hconst : Tendsto (fun _ : ℕ => P' {ω | κ' ω = ⊤})
            atTop (𝓝 (P' {ω | κ' ω = ⊤})) := tendsto_const_nhds
        have htozero : Tendsto (fun _ : ℕ => P' {ω | κ' ω = ⊤}) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
            (fun _ => bot_le) hbound
        exact tendsto_nhds_unique hconst htozero
      have hP_top : P {ω | κ ω = ⊤} = 0 := by
        have hpre := hπ.measure_preimage (s := {ω : Ω | κ ω = ⊤})
          (hκ_meas.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton (⊤ : ℕ∞)))
        have hpre_eq : π ⁻¹' {ω : Ω | κ ω = ⊤} = {ω' | κ' ω' = ⊤} := by
          ext ω
          simp [κ']
        rw [← hpre, hpre_eq, hP'_top]
      let f : ℕ → ℕ∞ := fun n => ((n + 1 : ℕ) : ℕ∞)
      have hfm : Measurable f := by fun_prop
      have hP_map_zero : (P.map κ) {0} = 0 := by
        rw [Measure.map_apply hκ_meas (measurableSet_singleton 0)]
        have : κ ⁻¹' {0} = {ω | κ ω = 0} := by ext ω; simp
        rw [this, hPzero]
      have hP_map_top : (P.map κ) {⊤} = 0 := by
        rw [Measure.map_apply hκ_meas (measurableSet_singleton ⊤)]
        have : κ ⁻¹' {⊤} = {ω | κ ω = ⊤} := by ext ω; simp
        rw [this, hP_top]
      have hP_map_succ (n : ℕ) : (P.map κ) {((n + 1 : ℕ) : ℕ∞)} = geometricMeasure p {n} := by
        rw [Measure.map_apply hκ_meas (measurableSet_singleton _)]
        have hpre' : κ ⁻¹' {((n + 1 : ℕ) : ℕ∞)} =
            {ω | κ ω = ((n + 1 : ℕ) : ℕ∞)} := by ext ω; simp
        rw [hpre']
        have hpre := hπ.measure_preimage (s := {ω : Ω | κ ω = ((n + 1 : ℕ) : ℕ∞)})
          (hκ_meas.aemeasurable.nullMeasurableSet_preimage
            (measurableSet_singleton ((n + 1 : ℕ) : ℕ∞)))
        have hpre_eq : π ⁻¹' {ω : Ω | κ ω = ((n + 1 : ℕ) : ℕ∞)} =
            {ω' | κ' ω' = ((n + 1 : ℕ) : ℕ∞)} := by
          ext ω
          simp [κ']
        rw [← hpre, hpre_eq, hP'_succ n, hgeom n, geometricMeasure_singleton hp0 n]
      have hmap_zero : ((geometricMeasure p).map f) {0} = 0 := by
        rw [Measure.map_apply hfm (measurableSet_singleton 0)]
        have hpre : f ⁻¹' {0} = ∅ := by
          ext n
          simp [f]
        rw [hpre, measure_empty]
      have hmap_top : ((geometricMeasure p).map f) {⊤} = 0 := by
        rw [Measure.map_apply hfm (measurableSet_singleton ⊤)]
        have hpre : f ⁻¹' {⊤} = ∅ := by
          ext n
          simp [f]
        rw [hpre, measure_empty]
      have hmap_succ (n : ℕ) :
          ((geometricMeasure p).map f) {((n + 1 : ℕ) : ℕ∞)} = geometricMeasure p {n} := by
        rw [Measure.map_apply hfm (measurableSet_singleton _)]
        have hpre : f ⁻¹' {((n + 1 : ℕ) : ℕ∞)} = {n} := by
          ext k
          simp [f]
        rw [hpre]
      have hmap_eq : P.map κ = (geometricMeasure p).map f := by
        refine Measure.ext_of_singleton ?_
        intro x
        rcases eq_or_ne x ⊤ with rfl | hne
        · rw [hP_map_top, hmap_top]
        · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
          have hn' : ((n : ℕ) : ℕ∞) = x := hn
          rw [← hn']
          cases n with
          | zero =>
              change (P.map κ) {0} = ((geometricMeasure p).map f) {0}
              rw [hP_map_zero, hmap_zero]
          | succ n =>
              change (P.map κ) {((n + 1 : ℕ) : ℕ∞)} =
                ((geometricMeasure p).map f) {((n + 1 : ℕ) : ℕ∞)}
              rw [hP_map_succ n, hmap_succ n]
      have hcase2 : LongExcursionCase a X h P 2 := by
        refine ⟨p, hp0, ?_⟩
        exact ⟨hκ_meas.aemeasurable, hmap_eq⟩
      refine ⟨2, hcase2, ?_⟩
      intro j hj
      fin_cases j
      · unfold LongExcursionCase at hj
        exact (hzero (by simpa [κ] using hj)).elim
      · unfold LongExcursionCase at hj
        exact (not_ae_top_and_hasLaw (by simpa [κ] using hj)
          ⟨hκ_meas.aemeasurable, hmap_eq⟩).elim
      · rfl

end

end Kallenberg.Internal.LocalTime
