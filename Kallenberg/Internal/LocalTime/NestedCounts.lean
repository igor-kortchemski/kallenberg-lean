/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LocalTime.SparseCounts
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.EMetricSpace.Weak

/-! # Auxiliary results: Mass bands without subdividing atoms

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.LocalTime

private lemma div_le_mul_div_of_mass_le {a b m l R : ℝ≥0∞} (hab : a ≤ b)
    (hm0 : m ≠ 0) (hm : m ≠ ∞) (hl0 : l ≠ 0) (hl : l ≠ ∞) (hml : m ≤ R * l) :
    a / l ≤ R * (b / m) := by
  rw [ENNReal.div_le_iff hl0 hl]
  calc
    a ≤ b := hab
    _ = (b / m) * m := (ENNReal.div_mul_cancel hm0 hm).symm
    _ ≤ (b / m) * (R * l) := mul_le_mul_right hml _
    _ = R * (b / m) * l := by ac_rfl

private lemma edist_le_of_scaled_bracket {l z v y R δ : ℝ≥0∞} (hR : 1 ≤ R)
    (hl : l ≤ R * z) (hz : z ≤ R * v) (hdl : edist l y ≤ δ) (hdv : edist v y ≤ δ) :
    edist z y ≤ R * δ + (R - 1) * y := by
  rw [ENNReal.edist_le_iff_le_add_right] at hdl hdv ⊢
  have hR' : R - 1 + 1 = R := tsub_add_cancel_of_le hR
  have hRz (q : ℝ≥0∞) : R * q = q + (R - 1) * q := by
    calc
      R * q = (R - 1 + 1) * q := by rw [hR']
      _ = q + (R - 1) * q := by ring
  constructor
  · by_cases hzy : z ≤ y
    · exact hzy.trans (le_add_right le_rfl)
    · have hyz : y ≤ z := le_of_not_ge hzy
      calc
        z ≤ R * v := hz
        _ ≤ R * (y + δ) := mul_le_mul_right hdv.1 R
        _ = y + (R * δ + (R - 1) * y) := by rw [mul_add, hRz y]; ac_rfl
  · by_cases hyz : y ≤ z
    · exact hyz.trans (le_add_right le_rfl)
    · have hzy : z ≤ y := le_of_not_ge hyz
      have hδ : δ ≤ R * δ := by
        calc
          δ = 1 * δ := (one_mul δ).symm
          _ ≤ R * δ := mul_le_mul_left hR δ
      calc
        y ≤ l + δ := hdl.2
        _ ≤ R * z + δ := add_le_add_left hl δ
        _ = z + ((R - 1) * z + δ) := by rw [hRz z]; ac_rfl
        _ ≤ z + ((R - 1) * y + R * δ) :=
          add_le_add_right (add_le_add (mul_le_mul_right hzy _) hδ) z
        _ = z + (R * δ + (R - 1) * y) := by ac_rfl

private noncomputable def massRatio (j : ℕ) : ℝ≥0∞ := 1 + 3 * (j : ℝ≥0∞)⁻¹

private lemma one_le_massRatio (j : ℕ) : 1 ≤ massRatio j := by
  simp [massRatio]

private lemma massRatio_mul_sq {j : ℕ} (hj : j ≠ 0) :
    massRatio j * (j : ℝ≥0∞) ^ 2 = (j : ℝ≥0∞) ^ 2 + 3 * j := by
  have hj0 : (j : ℝ≥0∞) ≠ 0 := by exact_mod_cast hj
  have hjtop : (j : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top j
  dsimp [massRatio]
  calc
    (1 + 3 * (j : ℝ≥0∞)⁻¹) * (j : ℝ≥0∞) ^ 2 =
        (j : ℝ≥0∞) ^ 2 + 3 * ((j : ℝ≥0∞)⁻¹ * j) * j := by ring
    _ = (j : ℝ≥0∞) ^ 2 + 3 * j := by rw [ENNReal.inv_mul_cancel hj0 hjtop]; simp

private lemma sq_succ_le_massRatio_mul_sq {j : ℕ} (hj : 1 ≤ j) :
    ((j + 1 : ℕ) : ℝ≥0∞) ^ 2 ≤ massRatio j * (j : ℝ≥0∞) ^ 2 := by
  have hjE : (1 : ℝ≥0∞) ≤ j := by exact_mod_cast hj
  calc
    ((j + 1 : ℕ) : ℝ≥0∞) ^ 2 = (j : ℝ≥0∞) ^ 2 + 2 * j + 1 := by push_cast; ring
    _ ≤ (j : ℝ≥0∞) ^ 2 + 3 * j := by
      have h : 2 * (j : ℝ≥0∞) + 1 ≤ 3 * j := by
        calc
          2 * (j : ℝ≥0∞) + 1 ≤ 2 * j + j := add_le_add_right hjE _
          _ = 3 * j := by ring
      simpa only [add_assoc] using add_le_add_right h ((j : ℝ≥0∞) ^ 2)
    _ = massRatio j * (j : ℝ≥0∞) ^ 2 := (massRatio_mul_sq (by omega)).symm

private def massBand {ι : Type*} {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (A : ι → Set α) (j : ℕ) : Set ι :=
  {i | (j : ℝ≥0∞) ^ 2 ≤ ν (A i) ∧ ν (A i) < ((j + 1 : ℕ) : ℝ≥0∞) ^ 2}

private noncomputable def bandLower {ι : Type*} {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (A : ι → Set α) (d : ℕ → ι) (j : ℕ) : Set α := by
  classical
  exact if (massBand ν A j).Nonempty then ⋂ i : massBand ν A j, A i else A (d j)

private noncomputable def bandUpper {ι : Type*} {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (A : ι → Set α) (d : ℕ → ι) (j : ℕ) : Set α := by
  classical
  exact if (massBand ν A j).Nonempty then ⋃ i : massBand ν A j, A i else A (d j)

private lemma directed_band {ι : Type*} {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {A : ι → Set α} (hchain : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i) (j : ℕ) :
    Directed (· ⊆ ·) (fun i : massBand ν A j ↦ A i) := by
  intro i k
  rcases hchain i k with h | h
  · exact ⟨k, h, Set.Subset.rfl⟩
  · exact ⟨i, Set.Subset.rfl, h⟩

private lemma directed_band_reverse {ι : Type*} {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {A : ι → Set α} (hchain : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i) (j : ℕ) :
    Directed (· ⊇ ·) (fun i : massBand ν A j ↦ A i) := by
  intro i k
  rcases hchain i k with h | h
  · exact ⟨i, Set.Subset.rfl, h⟩
  · exact ⟨k, h, Set.Subset.rfl⟩

private lemma bandLower_subset {ι : Type*} {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {A : ι → Set α} {d : ℕ → ι} {j : ℕ} {i : ι}
    (hi : i ∈ massBand ν A j) : bandLower ν A d j ⊆ A i := by
  have hnon : (massBand ν A j).Nonempty := ⟨i, hi⟩
  rw [bandLower, ite_eq_left hnon]
  exact Set.iInter_subset (fun k : massBand ν A j ↦ A k) ⟨i, hi⟩

private lemma subset_bandUpper {ι : Type*} {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {A : ι → Set α} {d : ℕ → ι} {j : ℕ} {i : ι}
    (hi : i ∈ massBand ν A j) : A i ⊆ bandUpper ν A d j := by
  have hnon : (massBand ν A j).Nonempty := ⟨i, hi⟩
  rw [bandUpper, ite_eq_left hnon]
  exact Set.subset_iUnion (fun k : massBand ν A j ↦ A k) ⟨i, hi⟩

private lemma bandLower_nullMeasurable {ι : Type*} [Countable ι] {α : Type*}
    [MeasurableSpace α] {ν : Measure α} {A : ι → Set α}
    (hA : ∀ i, NullMeasurableSet (A i) ν) (d : ℕ → ι) (j : ℕ) :
    NullMeasurableSet (bandLower ν A d j) ν := by
  by_cases hnon : (massBand ν A j).Nonempty
  · rw [bandLower, ite_eq_left hnon]
    exact NullMeasurableSet.iInter fun i : massBand ν A j ↦ hA i.1
  · rw [bandLower, ite_eq_right hnon]
    exact hA _

private lemma bandUpper_nullMeasurable {ι : Type*} [Countable ι] {α : Type*}
    [MeasurableSpace α] {ν : Measure α} {A : ι → Set α}
    (hA : ∀ i, NullMeasurableSet (A i) ν) (d : ℕ → ι) (j : ℕ) :
    NullMeasurableSet (bandUpper ν A d j) ν := by
  by_cases hnon : (massBand ν A j).Nonempty
  · rw [bandUpper, ite_eq_left hnon]
    exact NullMeasurableSet.iUnion fun i ↦ hA i.1
  · rw [bandUpper, ite_eq_right hnon]
    exact hA _

private lemma bandLower_mass_le {ι : Type*} {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {A : ι → Set α} {d : ℕ → ι} {j : ℕ}
    (hnon : (massBand ν A j).Nonempty) :
    ν (bandLower ν A d j) ≤ ((j + 1 : ℕ) : ℝ≥0∞) ^ 2 := by
  obtain ⟨i, hi⟩ := hnon
  exact (measure_mono (bandLower_subset hi)).trans hi.2.le

private lemma bandUpper_mass_le {ι : Type*} [Countable ι] {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {A : ι → Set α} {d : ℕ → ι} {j : ℕ}
    (hchain : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i) (hnon : (massBand ν A j).Nonempty) :
    ν (bandUpper ν A d j) ≤ ((j + 1 : ℕ) : ℝ≥0∞) ^ 2 := by
  rw [bandUpper, ite_eq_left hnon, (directed_band hchain j).measure_iUnion]
  exact iSup_le fun i ↦ i.2.2.le

private lemma bandLower_finite {ι : Type*} {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {A : ι → Set α} (hfin : ∀ i, ν (A i) ≠ ∞) (d : ℕ → ι) (j : ℕ) :
    ν (bandLower ν A d j) ≠ ∞ := by
  by_cases hnon : (massBand ν A j).Nonempty
  · exact ne_top_of_le_ne_top (by finiteness) (bandLower_mass_le hnon)
  · rw [bandLower, ite_eq_right hnon]
    exact hfin _

private lemma bandUpper_finite {ι : Type*} [Countable ι] {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {A : ι → Set α} (hchain : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i)
    (hfin : ∀ i, ν (A i) ≠ ∞) (d : ℕ → ι) (j : ℕ) : ν (bandUpper ν A d j) ≠ ∞ := by
  by_cases hnon : (massBand ν A j).Nonempty
  · exact ne_top_of_le_ne_top (by finiteness) (bandUpper_mass_le hchain hnon)
  · rw [bandUpper, ite_eq_right hnon]
    exact hfin _

private lemma bandLower_mass_ge {ι : Type*} [Countable ι] {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {A : ι → Set α} (hchain : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i)
    (hA : ∀ i, NullMeasurableSet (A i) ν) (hfin : ∀ i, ν (A i) ≠ ∞)
    {d : ℕ → ι} (hd : ∀ j : ℕ, (j : ℝ≥0∞) ^ 2 ≤ ν (A (d j))) (j : ℕ) :
    (j : ℝ≥0∞) ^ 2 ≤ ν (bandLower ν A d j) := by
  by_cases hnon : (massBand ν A j).Nonempty
  · rw [bandLower, ite_eq_left hnon,
      Directed.measure_iInter (fun i : massBand ν A j ↦ hA i.1)
        (directed_band_reverse hchain j) ⟨⟨hnon.some, hnon.choose_spec⟩, hfin _⟩]
    exact le_iInf fun i ↦ i.2.1
  · rw [bandLower, ite_eq_right hnon]
    exact hd j

private lemma bandUpper_mass_ge {ι : Type*} {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {A : ι → Set α} {d : ℕ → ι}
    (hd : ∀ j : ℕ, (j : ℝ≥0∞) ^ 2 ≤ ν (A (d j))) (j : ℕ) :
    (j : ℝ≥0∞) ^ 2 ≤ ν (bandUpper ν A d j) := by
  by_cases hnon : (massBand ν A j).Nonempty
  · obtain ⟨i, hi⟩ := hnon
    exact hi.1.trans (measure_mono (subset_bandUpper hi))
  · rw [bandUpper, ite_eq_right hnon]
    exact hd j

private noncomputable def supErr {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (a : S) (x : CadlagPath S) (l : ℝ≥0 → ℝ) (ν : Measure (CadlagPath S))
    (A : Set (CadlagPath S)) (u : ℝ≥0) : ℝ≥0∞ :=
  ⨆ t : Set.Iic u, edist (((x.excursionCount a (t : ℝ≥0) A : ℝ≥0∞) / ν A))
    (ENNReal.ofReal (l t))

private lemma excursionCount_mono_set {S : Type*} [TopologicalSpace S]
    (a : S) (x : CadlagPath S) (t : ℝ≥0∞) {B C : Set (CadlagPath S)} (hBC : B ⊆ C) :
    ((x.excursionCount a t B : ℝ≥0∞)) ≤ x.excursionCount a t C := by
  apply ENat.toENNReal_mono
  unfold CadlagPath.excursionCount
  apply Set.encard_mono
  intro s hs
  exact ⟨hs.1, hs.2.1, hBC hs.2.2⟩

private lemma supErr_le_of_band {ι : Type*} [Countable ι]
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {ν : Measure (CadlagPath S)} {A : ι → Set (CadlagPath S)} {d : ℕ → ι}
    {a : S} {x : CadlagPath S} {l : ℝ≥0 → ℝ} {u : ℝ≥0} {δ : ℝ≥0∞} {j : ℕ} {i : ι}
    (hchain : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i) (hA : ∀ i, NullMeasurableSet (A i) ν)
    (hfin : ∀ i, ν (A i) ≠ ∞) (hd : ∀ j : ℕ, (j : ℝ≥0∞) ^ 2 ≤ ν (A (d j)))
    (hj : 1 ≤ j) (hi : i ∈ massBand ν A j) (hlmono : Monotone l)
    (hlow : supErr a x l ν (bandLower ν A d j) u ≤ δ)
    (hupp : supErr a x l ν (bandUpper ν A d j) u ≤ δ) :
    supErr a x l ν (A i) u ≤
      massRatio j * δ + (massRatio j - 1) * ENNReal.ofReal (l u) := by
  rw [supErr] at hlow hupp ⊢
  have hnon : (massBand ν A j).Nonempty := ⟨i, hi⟩
  have hlge : (j : ℝ≥0∞) ^ 2 ≤ ν (bandLower ν A d j) :=
    bandLower_mass_ge hchain hA hfin hd j
  have huge : (j : ℝ≥0∞) ^ 2 ≤ ν (bandUpper ν A d j) := bandUpper_mass_ge hd j
  have hlf : ν (bandLower ν A d j) ≠ ∞ := bandLower_finite hfin d j
  have huf : ν (bandUpper ν A d j) ≠ ∞ := bandUpper_finite hchain hfin d j
  have hjpos : 0 < (j : ℝ≥0∞) ^ 2 := by
    have hj' : 0 < (j : ℝ≥0∞) := by exact_mod_cast (show 0 < j by omega)
    positivity
  have hl0 : ν (bandLower ν A d j) ≠ 0 := (hjpos.trans_le hlge).ne'
  have hu0 : ν (bandUpper ν A d j) ≠ 0 := (hjpos.trans_le huge).ne'
  have hi0 : ν (A i) ≠ 0 := (hjpos.trans_le hi.1).ne'
  have hml : ν (A i) ≤ massRatio j * ν (bandLower ν A d j) := by
    calc
      ν (A i) ≤ ((j + 1 : ℕ) : ℝ≥0∞) ^ 2 := hi.2.le
      _ ≤ massRatio j * (j : ℝ≥0∞) ^ 2 := sq_succ_le_massRatio_mul_sq hj
      _ ≤ massRatio j * ν (bandLower ν A d j) := mul_le_mul_right hlge _
  have hmu : ν (bandUpper ν A d j) ≤ massRatio j * ν (A i) := by
    calc
      ν (bandUpper ν A d j) ≤ ((j + 1 : ℕ) : ℝ≥0∞) ^ 2 := bandUpper_mass_le hchain hnon
      _ ≤ massRatio j * (j : ℝ≥0∞) ^ 2 := sq_succ_le_massRatio_mul_sq hj
      _ ≤ massRatio j * ν (A i) := mul_le_mul_right hi.1 _
  refine iSup_le fun t ↦ ?_
  have hcntlow : ((x.excursionCount a (t : ℝ≥0) (bandLower ν A d j) : ℝ≥0∞)) ≤
      x.excursionCount a (t : ℝ≥0) (A i) :=
    excursionCount_mono_set a x (t : ℝ≥0) (bandLower_subset (d := d) hi)
  have hcntupp : ((x.excursionCount a (t : ℝ≥0) (A i) : ℝ≥0∞)) ≤
      x.excursionCount a (t : ℝ≥0) (bandUpper ν A d j) :=
    excursionCount_mono_set a x (t : ℝ≥0) (subset_bandUpper (d := d) hi)
  have hlowdiv := div_le_mul_div_of_mass_le hcntlow hi0 (hfin i) hl0 hlf hml
  have huppdiv := div_le_mul_div_of_mass_le hcntupp hu0 huf hi0 (hfin i) hmu
  have hdl : edist (((x.excursionCount a (t : ℝ≥0) (bandLower ν A d j) : ℝ≥0∞) /
      ν (bandLower ν A d j))) (ENNReal.ofReal (l t)) ≤ δ := by
    exact (le_iSup (fun t' : Set.Iic u ↦
      edist (((x.excursionCount a (t' : ℝ≥0) (bandLower ν A d j) : ℝ≥0∞) /
        ν (bandLower ν A d j))) (ENNReal.ofReal (l t'))) t).trans hlow
  have hdu : edist (((x.excursionCount a (t : ℝ≥0) (bandUpper ν A d j) : ℝ≥0∞) /
      ν (bandUpper ν A d j))) (ENNReal.ofReal (l t)) ≤ δ := by
    exact (le_iSup (fun t' : Set.Iic u ↦
      edist (((x.excursionCount a (t' : ℝ≥0) (bandUpper ν A d j) : ℝ≥0∞) /
        ν (bandUpper ν A d j))) (ENNReal.ofReal (l t'))) t).trans hupp
  refine (edist_le_of_scaled_bracket (one_le_massRatio j) hlowdiv huppdiv hdl hdu).trans ?_
  exact add_le_add_right
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hlmono t.2)) (massRatio j - 1)) _

private lemma exists_massBand_of_sq_le {m : ℝ≥0∞} (hm : m ≠ ∞) (N : ℕ)
    (hN : (N : ℝ≥0∞) ^ 2 ≤ m) :
    ∃ k : ℕ, N ≤ k ∧ (k : ℝ≥0∞) ^ 2 ≤ m ∧ m < ((k + 1 : ℕ) : ℝ≥0∞) ^ 2 := by
  have hex : ∃ q : ℕ, m < (q : ℝ≥0∞) ^ 2 := by
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hm
    refine ⟨n + 1, hn.trans_le ?_⟩
    exact_mod_cast (show n ≤ (n + 1) ^ 2 by nlinarith)
  let q := Nat.find hex
  have hq : m < (q : ℝ≥0∞) ^ 2 := Nat.find_spec hex
  have hq0 : q ≠ 0 := by
    intro hq0
    rw [hq0] at hq
    simp at hq
  have hNq : N < q := by
    by_contra! h
    have hp : (q : ℝ≥0∞) ^ 2 ≤ (N : ℝ≥0∞) ^ 2 := by
      gcongr
    exact (not_lt_of_ge hN) (hq.trans_le hp)
  have hmin : ¬ m < ((q - 1 : ℕ) : ℝ≥0∞) ^ 2 := Nat.find_min hex (by omega)
  have hqeq : q - 1 + 1 = q := by omega
  refine ⟨q - 1, by omega, not_lt.mp hmin, ?_⟩
  simpa only [hqeq] using hq

private lemma eventually_massRatio_error_lt {ε δ y : ℝ≥0∞}
    (hδε : δ < ε) (hy : y ≠ ∞) :
    ∀ᶠ j : ℕ in atTop, massRatio j * δ + (massRatio j - 1) * y < ε := by
  have hinv : Tendsto (fun j : ℕ ↦ (j : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero
  have hq : Tendsto (fun j : ℕ ↦ 3 * (j : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hinv (a := 3) (Or.inr (by norm_num))
  have hR : Tendsto (fun j : ℕ ↦ massRatio j) atTop (𝓝 1) := by
    simpa [massRatio] using tendsto_const_nhds.add hq
  have hRsub : Tendsto (fun j : ℕ ↦ massRatio j - 1) atTop (𝓝 0) := by
    simpa [massRatio] using hq
  have hlim : Tendsto (fun j : ℕ ↦ massRatio j * δ + (massRatio j - 1) * y) atTop
      (𝓝 δ) := by
    have h := (ENNReal.Tendsto.mul_const hR (b := δ) (Or.inl one_ne_zero)).add
      (ENNReal.Tendsto.mul_const hRsub (Or.inr hy))
    simpa using h
  exact hlim.eventually (isOpen_Iio.mem_nhds hδε)

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- For a countable chain of null-measurable sets with finite, unbounded masses, almost surely the
supremum error is uniformly small over every bounded time interval once the mass is large enough. -/
theorem NestedCounts.ae_forall_supErr_le_of_chain
    {𝓕 : Filtration ℝ≥0 m} {S : Type v} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
    {ν : Measure (CadlagPath S)} {c : ℝ≥0} {L : ℝ≥0 → Ω → ℝ}
    (hX : Measurable X) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    {ι : Type w} [Countable ι] {A : ι → Set (CadlagPath S)}
    (hA : ∀ i, NullMeasurableSet (A i) ν) (hfin : ∀ i, ν (A i) ≠ ∞)
    (hchain : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i)
    (hunbounded : ∀ M : ℕ, ∃ i, (M : ℝ≥0∞) ≤ ν (A i)) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ i : ι,
      (N : ℝ≥0∞) ≤ ν (A i) →
        (⨆ t : Set.Iic u, edist (((X ω).excursionCount a (t : ℝ≥0) (A i) : ℝ≥0∞) /
          ν (A i)) (ENNReal.ofReal (L t ω))) ≤ ε := by
  classical
  choose d hd using fun j : ℕ ↦ hunbounded (j ^ 2)
  have hd' : ∀ j : ℕ, (j : ℝ≥0∞) ^ 2 ≤ ν (A (d j)) := by
    intro j
    simpa only [Nat.cast_pow] using hd j
  let B : ℕ → Set (CadlagPath S) := fun j ↦ bandLower ν A d j
  let C : ℕ → Set (CadlagPath S) := fun j ↦ bandUpper ν A d j
  have hBg : ∀ᶠ j : ℕ in atTop, (j : ℝ≥0∞) ^ 2 ≤ ν (B j) :=
    Eventually.of_forall fun j ↦ bandLower_mass_ge hchain hA hfin hd' j
  have hCg : ∀ᶠ j : ℕ in atTop, (j : ℝ≥0∞) ^ 2 ≤ ν (C j) :=
    Eventually.of_forall fun j ↦ bandUpper_mass_ge hd' j
  have hB := SparseCounts.ae_sparse hX hL (A := B)
    (fun j ↦ bandLower_nullMeasurable hA d j) (fun j ↦ bandLower_finite hfin d j) hBg
  have hC := SparseCounts.ae_sparse hX hL (A := C)
    (fun j ↦ bandUpper_nullMeasurable hA d j) (fun j ↦ bandUpper_finite hchain hfin d j) hCg
  filter_upwards [hB, hC, hL.ae_monotone] with ω hBω hCω hlmono
  change ∀ u : ℝ≥0, Tendsto (fun j ↦ supErr a (X ω) (fun t ↦ L t ω) ν (B j) u)
    atTop (𝓝 0) at hBω
  change ∀ u : ℝ≥0, Tendsto (fun j ↦ supErr a (X ω) (fun t ↦ L t ω) ν (C j) u)
    atTop (𝓝 0) at hCω
  intro u ε hε
  change ∃ N : ℕ, ∀ i : ι, (N : ℝ≥0∞) ≤ ν (A i) →
    supErr a (X ω) (fun t ↦ L t ω) ν (A i) u ≤ ε
  by_cases hεtop : ε = ∞
  · subst ε
    exact ⟨0, fun _ _ ↦ le_top⟩
  let δ : ℝ≥0∞ := ε / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    exact ENNReal.div_pos hε.ne' (by norm_num)
  have hδε : δ < ε := ENNReal.half_lt_self hε.ne' hεtop
  have hev := eventually_massRatio_error_lt
    (y := ENNReal.ofReal (L u ω)) hδε ENNReal.ofReal_ne_top
  have hBev := ENNReal.tendsto_nhds_zero.mp (hBω u) δ hδ
  have hCev := ENNReal.tendsto_nhds_zero.mp (hCω u) δ hδ
  have hall : ∀ᶠ j : ℕ in atTop, 1 ≤ j ∧
      supErr a (X ω) (fun t ↦ L t ω) ν (B j) u ≤ δ ∧
      supErr a (X ω) (fun t ↦ L t ω) ν (C j) u ≤ δ ∧
      massRatio j * δ + (massRatio j - 1) * ENNReal.ofReal (L u ω) < ε := by
    filter_upwards [eventually_ge_atTop 1, hBev, hCev, hev] with j hj hBj hCj hjε
    exact ⟨hj, hBj, hCj, hjε⟩
  rw [eventually_atTop] at hall
  obtain ⟨K, hK⟩ := hall
  refine ⟨K ^ 2, fun i hi ↦ ?_⟩
  have hi' : (K : ℝ≥0∞) ^ 2 ≤ ν (A i) := by
    simpa only [Nat.cast_pow] using hi
  obtain ⟨k, hKk, hklo, hkhi⟩ := exists_massBand_of_sq_le (hfin i) K hi'
  have hik : i ∈ massBand ν A k := ⟨hklo, hkhi⟩
  obtain ⟨hk1, hBk, hCk, hkε⟩ := hK k hKk
  exact (supErr_le_of_band hchain hA hfin hd' hk1 hik hlmono hBk hCk).trans hkε.le

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Proposition 29.12 (ii): if moreover the sets `A_n` are increasing, then almost
surely the convergence is uniform on `[0, u]`, for all `u` together. -/
theorem ae_tendsto_excursionCount_div_of_monotone
    {𝓕 : Filtration ℝ≥0 m} {S : Type v} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
    {ν : Measure (CadlagPath S)} {c : ℝ≥0} {L : ℝ≥0 → Ω → ℝ}
    (hX : Measurable X) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    {A : ℕ → Set (CadlagPath S)} (hA : ∀ n, NullMeasurableSet (A n) ν)
    (hfin : ∀ n, ν (A n) ≠ ∞) (hlim : Tendsto (fun n ↦ ν (A n)) atTop (𝓝 ∞))
    (hmono : Monotone A) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, Tendsto (fun n ↦ ⨆ t : Set.Iic u,
      edist (((X ω).excursionCount a (t : ℝ≥0) (A n) : ℝ≥0∞) / ν (A n))
        (ENNReal.ofReal (L t ω))) atTop (𝓝 0) := by
  have hchain : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i := by
    intro i j
    rcases le_total i j with hij | hji
    · exact Or.inl (hmono hij)
    · exact Or.inr (hmono hji)
  have hunbounded : ∀ M : ℕ, ∃ i, (M : ℝ≥0∞) ≤ ν (A i) := by
    intro M
    have hmem : Set.Ioi (M : ℝ≥0∞) ∈ 𝓝 (∞ : ℝ≥0∞) :=
      isOpen_Ioi.mem_nhds (ENNReal.natCast_lt_top M)
    obtain ⟨i, hi⟩ := (hlim.eventually hmem).exists
    exact ⟨i, hi.le⟩
  filter_upwards [NestedCounts.ae_forall_supErr_le_of_chain hX hL hA hfin hchain hunbounded]
    with ω hω
  intro u
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := hω u ε hε
  have hmem : Set.Ioi (N : ℝ≥0∞) ∈ 𝓝 (∞ : ℝ≥0∞) :=
    isOpen_Ioi.mem_nhds (ENNReal.natCast_lt_top N)
  filter_upwards [hlim.eventually hmem] with n hn
  exact hN n hn.le

end Kallenberg.Internal.LocalTime
