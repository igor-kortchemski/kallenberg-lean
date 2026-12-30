/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Probability.IdentDistribIndep

/-! # Auxiliary results: The countable and co-countable field, and codings with disjoint ranges

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.CodingCounterexamples`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The unit interval `[0, 1]`, whose scoped notation `I` is not opened since it reserves `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability.CountableCocountable

universe u v

/-- A type synonym of `X`, intended to carry the countable-cocountable σ-field. -/
def Cocountable (X : Type u) : Type u := X

/-- The countable-cocountable σ-field on `Cocountable X`: a set is measurable iff it is countable or
its complement is countable. -/
@[instance_reducible]
instance cocountableMeasurableSpace (X : Type u) : MeasurableSpace (Cocountable X) where
  MeasurableSet' s := s.Countable ∨ sᶜ.Countable
  measurableSet_empty := Or.inl Set.countable_empty
  measurableSet_compl := by
    intro s hs
    rcases hs with hs | hs
    · exact Or.inr (by simpa using hs)
    · exact Or.inl hs
  measurableSet_iUnion := by
    intro f hf
    by_cases h : ∃ n, (f n)ᶜ.Countable
    · obtain ⟨n, hn⟩ := h
      refine Or.inr (hn.mono ?_)
      intro x hx hmem
      exact hx (Set.mem_iUnion.2 ⟨n, hmem⟩)
    · push Not at h
      exact Or.inl (Set.countable_iUnion fun n ↦ (hf n).resolve_right (h n))

/-- Characterization of the measurable sets of `Cocountable X`. -/
theorem measurableSet_iff {X : Type u} {s : Set (Cocountable X)} :
    MeasurableSet s ↔ s.Countable ∨ sᶜ.Countable := Iff.rfl

/-- Every singleton of `Cocountable X` is measurable for the countable-cocountable σ-field. -/
instance cocountableMeasurableSingletonClass (X : Type u) : MeasurableSingletonClass (Cocountable X) where
  measurableSet_singleton x := Or.inl (Set.countable_singleton x)

/-- The canonical map `X → Cocountable X`. -/
def Cocountable.of (X : Type u) (x : X) : Cocountable X := x

/-- The canonical map `X → Cocountable X` is injective. -/
theorem Cocountable.of_injective (X : Type u) : Function.Injective (Cocountable.of X) := by
  intro x y h
  exact h

/-- The canonical map from a measurable space with measurable singletons to the same underlying type
with the countable-cocountable σ-field is measurable. -/
theorem Cocountable.measurable_of {X : Type u} [MeasurableSpace X] [MeasurableSingletonClass X] :
    Measurable (Cocountable.of X : X → Cocountable X) := by
  intro s hs
  rcases (measurableSet_iff.mp hs) with hs | hs
  · exact (hs.preimage (Cocountable.of_injective X)).measurableSet
  · have hc : ((Cocountable.of X ⁻¹' s)ᶜ).Countable := by
      rw [← Set.preimage_compl]
      exact hs.preimage (Cocountable.of_injective X)
    simpa using hc.measurableSet.compl

/-- For a measurable set `E` in a product `Cocountable X × B`, there is a countable set `C` outside
which all sections `b ↦ (x, b) ∈ E` agree. -/
private theorem good_of_measurableSet {X : Type u} {B : Type v} [MeasurableSpace B]
    {E : Set (Cocountable X × B)} (hE : MeasurableSet E) :
    ∃ C : Set (Cocountable X), C.Countable ∧
      ∀ x x' : Cocountable X, x ∉ C → x' ∉ C → ∀ b : B, (x, b) ∈ E ↔ (x', b) ∈ E := by
  classical
  refine MeasurableSpace.induction_on_inter
    (C := fun E _ ↦ ∃ C : Set (Cocountable X), C.Countable ∧
      ∀ x x' : Cocountable X, x ∉ C → x' ∉ C → ∀ b : B, (x, b) ∈ E ↔ (x', b) ∈ E)
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ E hE
  · exact ⟨∅, Set.countable_empty, by simp⟩
  · rintro t ⟨A, hA, D, hD, rfl⟩
    rcases (measurableSet_iff.mp hA) with hA | hA
    · refine ⟨A, hA, ?_⟩
      intro x x' hx hx' b
      simp [Set.mem_prod, hx, hx']
    · refine ⟨Aᶜ, hA, ?_⟩
      intro x x' hx hx' b
      have hxmem : x ∈ A := by simpa using hx
      have hx'mem : x' ∈ A := by simpa using hx'
      simp [Set.mem_prod, hxmem, hx'mem]
  · rintro t htm ⟨C, hC, hEq⟩
    refine ⟨C, hC, ?_⟩
    intro x x' hx hx' b
    have h := hEq x x' hx hx' b
    simp only [Set.mem_compl_iff, h]
  · intro f _ hfm hgood
    choose C hCcount hCeq using hgood
    refine ⟨⋃ i, C i, Set.countable_iUnion hCcount, ?_⟩
    intro x x' hx hx' b
    have hx_i : ∀ i, x ∉ C i := fun i h ↦ hx (Set.mem_iUnion.2 ⟨i, h⟩)
    have hx'_i : ∀ i, x' ∉ C i := fun i h ↦ hx' (Set.mem_iUnion.2 ⟨i, h⟩)
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (hCeq i x x' (hx_i i) (hx'_i i) b).mp hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, (hCeq i x x' (hx_i i) (hx'_i i) b).mpr hi⟩

/-- For a measurable function `g : Cocountable X × B → [0, 1]`, there is a countable set `C` such
that `g (x, b) = g (x', b)` for all `b` as soon as `x, x' ∉ C`. -/
theorem exists_countable_forall_eq {X : Type u} {B : Type v} [MeasurableSpace B]
    {g : Cocountable X × B → I} (hg : Measurable g) :
    ∃ C : Set (Cocountable X), C.Countable ∧
      ∀ x x' : Cocountable X, x ∉ C → x' ∉ C → ∀ b : B, g (x, b) = g (x', b) := by
  classical
  have hsep : HasCountableSeparatingOn I MeasurableSet Set.univ :=
    MeasurableSpace.hasCountableSeparatingOn_of_countablySeparated (α := I)
  obtain ⟨S, hSc, hSm, hSsep⟩ := hsep.exists_countable_separating
  have : Countable S := hSc
  have hE : ∀ s : S, ∃ C : Set (Cocountable X), C.Countable ∧
      ∀ x x' : Cocountable X, x ∉ C → x' ∉ C → ∀ b : B,
        g (x, b) ∈ (s : Set I) ↔ g (x', b) ∈ (s : Set I) := by
    intro s
    exact good_of_measurableSet (hg (hSm (s : Set I) s.2))
  choose C hCcount hCeq using hE
  refine ⟨⋃ s : S, C s, Set.countable_iUnion hCcount, ?_⟩
  intro x x' hx hx' b
  apply hSsep (g (x, b)) (Set.mem_univ _) (g (x', b)) (Set.mem_univ _)
  intro s hs
  have hx_s : x ∉ C ⟨s, hs⟩ := fun h ↦ hx (Set.mem_iUnion.2 ⟨⟨s, hs⟩, h⟩)
  have hx'_s : x' ∉ C ⟨s, hs⟩ := fun h ↦ hx' (Set.mem_iUnion.2 ⟨⟨s, hs⟩, h⟩)
  exact hCeq ⟨s, hs⟩ x x' hx_s hx'_s b

end Kallenberg.Internal.Exchangeability.CountableCocountable

namespace Kallenberg.Internal.Exchangeability

/-- A counterexample for the implications from (ii) to (i), (iii) and (iv) in [kallenberg2021],
Proposition 27.4, without countable separation of the target space. Take `S = [0, 1] × {0, 1}` with
the countable-cocountable σ-field and the measurable maps `f (a, x) = (x, 0)` and
`g (a, x) = (x, 1)`. For any jointly independent family of uniform variables `α, α', ξ i, ξ' i`, the
sequences `f (α, ξ i)` and `g (α', ξ' i)` have the same law. The ranges of `f` and `g` are disjoint,
which rules out almost sure agreement by recoding with another uniform family, by separate
measure-preserving changes of the inputs, or by measure-preserving changes using both families of
inputs. -/
theorem exists_identDistrib_not_exists_ae_eq_coding {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {α α' : Ω → I} {ξ ξ' : ℕ → Ω → I}
    (hU : IsUniformFamily (Sum.elim (fun o : Option ℕ ↦ o.elim α ξ) (fun o : Option ℕ ↦ o.elim α' ξ')) P) :
    ∃ (S : Type) (_ : MeasurableSpace S) (f g : I × I → S), MeasurableSingletonClass S ∧ Measurable f ∧ Measurable g ∧
      (∀ p q, f p ≠ g q) ∧
      IdentDistrib (fun ω i ↦ f (α ω, ξ i ω)) (fun ω i ↦ g (α ω, ξ i ω)) P P ∧
      (¬ ∃ (α₁ : Ω → I) (ξ₁ : ℕ → Ω → I), IsUniformFamily (fun o : Option ℕ ↦ o.elim α₁ ξ₁) P ∧
        ∀ i, ∀ᵐ ω ∂P, f (α ω, ξ i ω) = g (α₁ ω, ξ₁ i ω)) ∧
      (¬ ∃ (T T' : I → I) (U U' : I × I → I), MeasurePreserving T volume volume ∧ MeasurePreserving T' volume volume ∧
        IsFiberwiseMeasurePreserving U volume volume ∧ IsFiberwiseMeasurePreserving U' volume volume ∧
          ∀ i, ∀ᵐ ω ∂P, f (T (α ω), U (α ω, ξ i ω)) = g (T' (α ω), U' (α ω, ξ i ω))) ∧
      ¬ ∃ (T : I × I → I) (U : (I × I) × I × I → I), MeasurePreserving T (volume.prod volume) volume ∧
        IsFiberwiseMeasurePreserving U (volume.prod volume) volume ∧
          ∀ i, ∀ᵐ ω ∂P, f (α ω, ξ i ω) = g (T (α ω, α' ω), U ((α ω, α' ω), ξ i ω, ξ' i ω)) := by
  classical
  let S := CountableCocountable.Cocountable (I × Bool)
  let tag : Bool → I → S := fun b x ↦ CountableCocountable.Cocountable.of (I × Bool) (x, b)
  let f : I × I → S := fun p ↦ tag false p.2
  let g : I × I → S := fun p ↦ tag true p.2
  have htag_inj (b : Bool) : Function.Injective (tag b) := by
    intro x y h
    exact congrArg Prod.fst (CountableCocountable.Cocountable.of_injective (I × Bool) h)
  have htag_meas (b : Bool) : Measurable (tag b) := by
    have hmk : Measurable (fun x : I ↦ (x, b)) := measurable_id.prodMk measurable_const
    exact (CountableCocountable.Cocountable.measurable_of (X := I × Bool)).comp hmk
  have hf : Measurable f := (htag_meas false).comp measurable_snd
  have hg : Measurable g := (htag_meas true).comp measurable_snd
  have hdisjoint : ∀ p q : I × I, f p ≠ g q := by
    intro p q h
    have h' : (p.2, false) = (q.2, true) := CountableCocountable.Cocountable.of_injective (I × Bool) h
    exact Bool.false_ne_true (congrArg Prod.snd h')
  have hξU : IsUniformFamily ξ P := by
    refine ⟨fun i ↦ hU.measurable (Sum.inl (some i)), fun i ↦ hU.hasLaw (Sum.inl (some i)), ?_⟩
    refine hU.iIndepFun.precomp (g := fun i : ℕ ↦ Sum.inl (some i)) ?_
    intro i j h
    exact Option.some.inj (Sum.inl.inj h)
  have htag_map : (volume : Measure I).map (tag false) = (volume : Measure I).map (tag true) := by
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply (htag_meas false) hB, Measure.map_apply (htag_meas true) hB]
    rcases (CountableCocountable.measurableSet_iff.mp hB) with hBc | hBc
    · have h1 : (tag false ⁻¹' B).Countable := hBc.preimage (htag_inj false)
      have h2 : (tag true ⁻¹' B).Countable := hBc.preimage (htag_inj true)
      rw [h1.measure_zero volume, h2.measure_zero volume]
    · have h1 : ((tag false ⁻¹' B)ᶜ).Countable := by
        rw [← Set.preimage_compl]
        exact hBc.preimage (htag_inj false)
      have h2 : ((tag true ⁻¹' B)ᶜ).Countable := by
        rw [← Set.preimage_compl]
        exact hBc.preimage (htag_inj true)
      have hm1 : MeasurableSet (tag false ⁻¹' B) := (htag_meas false) hB
      have hm2 : MeasurableSet (tag true ⁻¹' B) := (htag_meas true) hB
      have hval1 : volume (tag false ⁻¹' B) = 1 := by
        have hc := measure_compl (μ := (volume : Measure I)) (s := (tag false ⁻¹' B)ᶜ) hm1.compl (measure_ne_top _ _)
        simpa [h1.measure_zero volume] using hc
      have hval2 : volume (tag true ⁻¹' B) = 1 := by
        have hc := measure_compl (μ := (volume : Measure I)) (s := (tag true ⁻¹' B)ᶜ) hm2.compl (measure_ne_top _ _)
        simpa [h2.measure_zero volume] using hc
      rw [hval1, hval2]
  have hXlaw : ∀ i : ℕ, HasLaw (fun ω ↦ f (α ω, ξ i ω)) ((volume : Measure I).map (tag false)) P := by
    intro i
    have h1 : HasLaw (tag false) ((volume : Measure I).map (tag false)) (volume : Measure I) :=
      hasLaw_map (htag_meas false).aemeasurable
    have h2 := h1.fun_comp (hξU.hasLaw i)
    simpa [f] using h2
  have hYlaw : ∀ i : ℕ, HasLaw (fun ω ↦ g (α ω, ξ i ω)) ((volume : Measure I).map (tag false)) P := by
    intro i
    have h1 : HasLaw (tag true) ((volume : Measure I).map (tag true)) (volume : Measure I) :=
      hasLaw_map (htag_meas true).aemeasurable
    have h2 := h1.fun_comp (hξU.hasLaw i)
    rw [← htag_map] at h2
    simpa [g] using h2
  have hXind : iIndepFun (fun i ω ↦ f (α ω, ξ i ω)) P := by
    have h := hξU.iIndepFun.comp (fun _ : ℕ ↦ tag false) (fun _ ↦ htag_meas false)
    simpa [f, Function.comp_def] using h
  have hYind : iIndepFun (fun i ω ↦ g (α ω, ξ i ω)) P := by
    have h := hξU.iIndepFun.comp (fun _ : ℕ ↦ tag true) (fun _ ↦ htag_meas true)
    simpa [g, Function.comp_def] using h
  have hcoord : ∀ i : ℕ, IdentDistrib (fun ω ↦ f (α ω, ξ i ω)) (fun ω ↦ g (α ω, ξ i ω)) P P :=
    fun i ↦ (hXlaw i).identDistrib (hYlaw i)
  have hident : IdentDistrib (fun ω i ↦ f (α ω, ξ i ω)) (fun ω i ↦ g (α ω, ξ i ω)) P P :=
    IdentDistrib.pi hcoord hXind hYind
  have : IsProbabilityMeasure P := (hU.hasLaw (Sum.inl none)).isProbabilityMeasure
  refine ⟨S, CountableCocountable.cocountableMeasurableSpace (I × Bool), f, g,
    CountableCocountable.cocountableMeasurableSingletonClass (I × Bool), hf, hg, hdisjoint, hident, ?_, ?_, ?_⟩
  · rintro ⟨α₁, ξ₁, -, h⟩
    obtain ⟨ω, hω⟩ := (h 0).exists
    exact hdisjoint (α ω, ξ 0 ω) (α₁ ω, ξ₁ 0 ω) hω
  · rintro ⟨T, T', U, U', -, -, -, -, h⟩
    obtain ⟨ω, hω⟩ := (h 0).exists
    exact hdisjoint (T (α ω), U (α ω, ξ 0 ω)) (T' (α ω), U' (α ω, ξ 0 ω)) hω
  · rintro ⟨T, U, -, -, h⟩
    obtain ⟨ω, hω⟩ := (h 0).exists
    exact hdisjoint (α ω, ξ 0 ω) (T (α ω, α' ω), U ((α ω, α' ω), ξ 0 ω, ξ' 0 ω)) hω

end Kallenberg.Internal.Exchangeability
