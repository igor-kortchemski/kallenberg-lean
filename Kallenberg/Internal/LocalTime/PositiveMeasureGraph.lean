/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.MetricSpace.Perfect

/-! # Auxiliary results: A graph that meets every compact subset of the plane of positive measure

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.AdditivityCounterexample`.

The main result is `exists_graph_inter_nonempty_of_isCompact`, a construction of Sierpiński by
transfinite recursion: there are at most continuum many compact subsets of the plane of positive
measure, the projection of each one has the cardinality of the continuum, so distinct abscissas can
be chosen in all these projections. -/

@[expose] public section

open MeasureTheory Set Cardinal

namespace Kallenberg.Internal.LocalTime

/-- A family of at most continuum many sets of reals, each of cardinality at least the continuum,
has an injective choice function. -/
private lemma exists_injective_forall_mem {ι : Type} (p : ι → Set ℝ) (hι : #ι ≤ 𝔠)
    (hp : ∀ i, 𝔠 ≤ #(p i)) : ∃ x : ι → ℝ, Function.Injective x ∧ ∀ i, x i ∈ p i := by
  classical
  obtain ⟨_, _, hord⟩ := Cardinal.exists_ord_eq_type_lt ι
  let F : ∀ i : ι, (∀ j, j < i → ℝ) → ℝ := fun i ih ↦
    if h : (p i \ range (fun j : Iio i ↦ ih j.1 j.2)).Nonempty then h.some else 0
  let x : ι → ℝ := (wellFounded_lt (α := ι)).fix F
  have hx (i : ι) : x i ∈ p i \ range (fun j : Iio i ↦ x j.1) := by
    have hne : (p i \ range (fun j : Iio i ↦ x j.1)).Nonempty := by
      rw [sdiff_nonempty]
      intro hsub
      have h1 : #(p i) ≤ #(Iio i) := (mk_le_mk_of_subset hsub).trans mk_range_le
      exact absurd ((hp i).trans h1) (not_le.2 ((mk_Iio_lt i hord).trans_le hι))
    have hfix : x i = F i (fun j _ ↦ x j) := WellFounded.fix_eq _ F i
    have hval : F i (fun j _ ↦ x j) = hne.some := dite_eq_left hne
    rw [hfix, hval]
    exact hne.some_mem
  refine ⟨x, fun i j hij ↦ ?_, fun i ↦ (hx i).1⟩
  rcases lt_trichotomy i j with h | h | h
  · exact absurd ⟨⟨i, h⟩, hij⟩ (hx j).2
  · exact h
  · exact absurd ⟨⟨j, h⟩, hij.symm⟩ (hx i).2

/-- There are at most continuum many compact subsets of the plane of positive measure. -/
private lemma mk_isCompact_volume_ne_zero_le :
    #{K : Set (ℝ × ℝ) // IsCompact K ∧ volume K ≠ 0} ≤ 𝔠 := by
  obtain ⟨b, hb, hgen⟩ :=
    MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := ℝ × ℝ)
  have hcard := MeasurableSpace.cardinal_measurableSet_le_continuum (s := b)
    ((mk_le_aleph0_iff.2 hb.to_subtype).trans aleph0_le_continuum)
  rw [← hgen] at hcard
  exact (mk_subtype_mono fun K hK ↦ hK.1.measurableSet).trans hcard

/-- The projection on the first axis of a compact subset of the plane of positive measure has
at least the cardinality of the continuum. -/
private lemma continuum_le_mk_image_fst {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hpos : volume K ≠ 0) : 𝔠 ≤ #(Prod.fst '' K) := by
  have hunc : ¬ (Prod.fst '' K).Countable := by
    intro hc
    refine hpos (measure_mono_null (t := (Prod.fst '' K) ×ˢ Set.univ)
      (fun z hz ↦ ⟨mem_image_of_mem _ hz, mem_univ _⟩) ?_)
    rw [Measure.volume_eq_prod, Measure.prod_prod, hc.measure_zero, zero_mul]
  obtain ⟨f, hf, -, hinj⟩ :=
    (hK.image continuous_fst).isClosed.exists_nat_bool_injection_of_not_countable hunc
  have h : #(ℕ → Bool) ≤ #(Prod.fst '' K) :=
    mk_le_of_injective (f := fun a ↦ ⟨f a, hf (mem_range_self a)⟩)
      fun a b hab ↦ hinj (congrArg Subtype.val hab)
  simpa using h

/-- **Sierpiński's graph**: there is a function `g : ℝ → ℝ` whose graph meets every compact subset
of the plane of positive Lebesgue measure. Nothing is claimed on the measurability of `g`. It is
used for a counterexample on the additive functionals of [kallenberg2021], Chapter 29. -/
theorem exists_graph_inter_nonempty_of_isCompact :
    ∃ g : ℝ → ℝ, ∀ K : Set (ℝ × ℝ), IsCompact K → volume K ≠ 0 → ∃ x, (x, g x) ∈ K := by
  classical
  obtain ⟨x, hinj, hx⟩ := exists_injective_forall_mem
    (fun K : {K : Set (ℝ × ℝ) // IsCompact K ∧ volume K ≠ 0} ↦ Prod.fst '' K.1)
    mk_isCompact_volume_ne_zero_le fun K ↦ continuum_le_mk_image_fst K.2.1 K.2.2
  choose z hzK hzx using hx
  refine ⟨Function.extend x (fun K ↦ (z K).2) 0, fun K hK hpos ↦ ⟨x ⟨K, hK, hpos⟩, ?_⟩⟩
  rw [hinj.extend_apply, ← hzx]
  exact hzK ⟨K, hK, hpos⟩

end Kallenberg.Internal.LocalTime
