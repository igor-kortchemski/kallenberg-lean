/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.ArrayInversion
public import Kallenberg.Exchangeability.CodingFunctions
public import Kallenberg.Exchangeability.ConditionalCoding
import Kallenberg.Internal.Exchangeability.CountableCocountable

/-! # Auxiliary results: No recovery of a coarse uniform variable

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.CodingCounterexamples`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The unit interval `[0, 1]`, whose scoped notation `I` is not opened since it reserves `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

universe u v

private lemma condIndepField_bot_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (𝓕 : MeasurableSpace Ω) : CondIndepField ⊥ 𝓕 ⊥ P := by
  intro A B _ hB
  rcases MeasurableSpace.measurableSet_bot_iff.mp hB with rfl | rfl
  · have h1 : Set.indicator (∅ : Set Ω) (fun _ => (1 : ℝ)) = 0 := by
      funext ω; simp
    rw [Set.inter_empty, h1, MeasureTheory.condExp_zero]
    apply Filter.Eventually.of_forall
    intro ω
    simp
  · have h1 : Set.indicator (Set.univ : Set Ω) (fun _ => (1 : ℝ)) = fun _ => (1 : ℝ) := by
      funext ω; simp
    rw [Set.inter_univ, h1, MeasureTheory.condExp_const bot_le]
    apply Filter.Eventually.of_forall
    intro ω
    simp

private lemma countable_setOf_eq_of_measurable
    {X : Type u} {Y : Type v} [MeasurableSpace Y]
    {G : CountableCocountable.Cocountable X × Y → I} (hG : Measurable G)
    (H : I → CountableCocountable.Cocountable X) (y : Y) :
    {x : X | CountableCocountable.Cocountable.of X x =
      H (G (CountableCocountable.Cocountable.of X x, y))}.Countable := by
  classical
  obtain ⟨C, hC, hCeq⟩ :=
    CountableCocountable.exists_countable_forall_eq (X := X) (B := Y) hG
  have hC' : (CountableCocountable.Cocountable.of X ⁻¹' C).Countable :=
    hC.preimage (CountableCocountable.Cocountable.of_injective X)
  let A : Set X := {x : X | CountableCocountable.Cocountable.of X x =
      H (G (CountableCocountable.Cocountable.of X x, y))}
  change A.Countable
  have hsub : A ⊆ (CountableCocountable.Cocountable.of X ⁻¹' C) ∪
      (A \ (CountableCocountable.Cocountable.of X ⁻¹' C)) := by
    intro x hx
    by_cases hxC : x ∈ CountableCocountable.Cocountable.of X ⁻¹' C
    · exact Or.inl hxC
    · exact Or.inr ⟨hx, hxC⟩
  refine (hC'.union (Set.Subsingleton.countable ?_)).mono hsub
  rintro x ⟨hxA, hxC⟩ x' ⟨hxA', hxC'⟩
  have hxC_not : CountableCocountable.Cocountable.of X x ∉ C := hxC
  have hxC'_not : CountableCocountable.Cocountable.of X x' ∉ C := hxC'
  have hG_eq : G (CountableCocountable.Cocountable.of X x, y) =
      G (CountableCocountable.Cocountable.of X x', y) := hCeq _ _ hxC_not hxC'_not y
  apply CountableCocountable.Cocountable.of_injective X
  rw [hxA, hxA', hG_eq]

private lemma not_ae_eq_of_comp
    {X : Type u} {Y : Type v} {Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    {μ : Measure X} [NullSingletonClass μ] [MeasurableSingletonClass X]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {π : Ω → X} (hπ : MeasurePreserving π ν μ)
    {G : CountableCocountable.Cocountable X × Y → I} (hG : Measurable G)
    (H : I → CountableCocountable.Cocountable X) (y : Y) :
    ¬ ∀ᵐ ω ∂ν, CountableCocountable.Cocountable.of X (π ω) =
      H (G (CountableCocountable.Cocountable.of X (π ω), y)) := by
  intro h
  let A : Set X := {x : X | CountableCocountable.Cocountable.of X x =
      H (G (CountableCocountable.Cocountable.of X x, y))}
  have hA : A.Countable := countable_setOf_eq_of_measurable hG H y
  have hA_meas : MeasurableSet A := hA.measurableSet
  have hA_zero : μ A = 0 := hA.measure_zero μ
  have hpre_zero : ν (π ⁻¹' A) = 0 := by
    rw [← Measure.map_apply hπ.measurable hA_meas, hπ.map_eq, hA_zero]
  have hcompl_zero : ν (π ⁻¹' A)ᶜ = 0 := by
    have hset : (π ⁻¹' A)ᶜ = {ω | ¬ (CountableCocountable.Cocountable.of X (π ω) =
        H (G (CountableCocountable.Cocountable.of X (π ω), y)))} := by
      ext ω
      simp [A]
    rw [hset]
    exact ae_iff.mp h
  have huniv : ν Set.univ = 0 := by
    have hle := measure_union_le (μ := ν) (π ⁻¹' A) (π ⁻¹' A)ᶜ
    rw [Set.union_compl_self, hpre_zero, hcompl_zero, add_zero] at hle
    exact le_antisymm hle zero_le
  exact one_ne_zero (by rw [measure_univ] at huniv; exact huniv)

/-- A counterexample for [kallenberg2021], Lemma 28.8, on a general measurable target space, already
for one index and with all singletons measurable. Under a probability measure the measurable pairs
`(ξ j, η j)` have the same law, `ξ j` is conditionally independent of the other `ξ` entries and all
the `η` entries given `η j`, and the uniform array `ϑ` is independent of `(ξ, η)`. There are no
measurable `f`, `g` with `ξ j = f (η j, g (ξ j, η j, ϑ j))` almost surely. -/
theorem exists_condIndepField_not_exists_measurable_coding :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (S T : Type) (_ : MeasurableSpace S) (_ : MeasurableSpace T)
      (ξ : Unit → Ω → S) (η : Unit → Ω → T) (ϑ : Unit → Ω → I),
      IsProbabilityMeasure P ∧ MeasurableSingletonClass S ∧ (∀ j, Measurable (ξ j)) ∧ (∀ j, Measurable (η j)) ∧
      (∀ i j, IdentDistrib (fun ω ↦ (ξ i ω, η i ω)) (fun ω ↦ (ξ j ω, η j ω)) P P) ∧
      (∀ j, CondIndepField (MeasurableSpace.comap (η j) inferInstance) (MeasurableSpace.comap (ξ j) inferInstance)
        ((⨆ (i : Unit) (_ : i ≠ j), MeasurableSpace.comap (ξ i) inferInstance) ⊔
          ⨆ i : Unit, MeasurableSpace.comap (η i) inferInstance) P) ∧
      IsUniformFamily ϑ P ∧ IndepFun (fun ω j ↦ ϑ j ω) (fun ω ↦ (fun j ↦ ξ j ω, fun j ↦ η j ω)) P ∧
      ¬ ∃ (f : T × I → S) (g : S × T × I → I), Measurable f ∧ Measurable g ∧
        ∀ j, ∀ᵐ ω ∂P, ξ j ω = f (η j ω, g (ξ j ω, η j ω, ϑ j ω)) := by
  classical
  let Ω := I × I
  let P : Measure Ω := (volume : Measure I).prod volume
  let S := CountableCocountable.Cocountable I
  let e : I → S := CountableCocountable.Cocountable.of I
  let ξ : Unit → Ω → S := fun _ ω ↦ e ω.2
  let η : Unit → Ω → Unit := fun _ _ ↦ ()
  let ϑ : Unit → Ω → I := fun _ ω ↦ ω.1
  have hP : IsProbabilityMeasure P := inferInstance
  have he : Measurable e := CountableCocountable.Cocountable.measurable_of
  have hξm : ∀ j : Unit, Measurable (ξ j) := fun _ ↦ he.comp measurable_snd
  have hηm : ∀ j : Unit, Measurable (η j) := fun _ ↦ measurable_const
  refine ⟨Ω, inferInstance, P, S, Unit, CountableCocountable.cocountableMeasurableSpace I, inferInstance,
    ξ, η, ϑ, hP, CountableCocountable.cocountableMeasurableSingletonClass I, hξm, hηm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [Subsingleton.elim i j]
    exact IdentDistrib.refl ((hξm i).prodMk (hηm i)).aemeasurable
  · intro j
    have h := condIndepField_bot_right (P := P) (MeasurableSpace.comap (ξ j) inferInstance)
    simpa [η] using h
  · refine ⟨fun _ ↦ measurable_fst, fun _ ↦ ?_, iIndepFun.of_subsingleton⟩
    simpa [P, ϑ] using
      (measurePreserving_fst (μ := (volume : Measure I)) (ν := (volume : Measure I))).hasLaw
  · let X : I → (Unit → I) := fun t _ ↦ t
    let Y : I → (Unit → S) × (Unit → Unit) := fun x ↦ (fun _ ↦ e x, fun _ ↦ ())
    have hX : Measurable X := by
      rw [measurable_pi_iff]; intro j; exact measurable_id
    have hY : Measurable Y := by
      refine Measurable.prodMk ?_ ?_
      · rw [measurable_pi_iff]; intro j; exact he
      · rw [measurable_pi_iff]; intro j; exact measurable_const
    have h := indepFun_prod (μ := (volume : Measure I)) (ν := (volume : Measure I)) hX hY
    simpa [P, X, Y, ξ, η, ϑ, Function.comp_def] using h
  · rintro ⟨f, g, hf, hg, h⟩
    have h0 := h ()
    change ∀ᵐ ω ∂((volume : Measure I).prod volume),
      e ω.2 = f ((), g (e ω.2, (), ω.1)) at h0
    have hprod : ∀ᵐ t ∂(volume : Measure I), ∀ᵐ x ∂(volume : Measure I),
        e x = f ((), g (e x, (), t)) :=
      Measure.ae_ae_of_ae_prod (μ := (volume : Measure I)) (ν := (volume : Measure I)) h0
    obtain ⟨t, ht⟩ := Filter.Eventually.exists hprod
    let G : CountableCocountable.Cocountable I × I → I := fun p ↦ g (p.1, (), p.2)
    let H : I → CountableCocountable.Cocountable I := fun z ↦ f ((), z)
    have hG : Measurable G := by
      have hm : Measurable fun p : CountableCocountable.Cocountable I × I ↦ (p.1, (), p.2) :=
        measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
      exact hg.comp hm
    have hcontra : ∀ᵐ x ∂(volume : Measure I),
        CountableCocountable.Cocountable.of I x =
          H (G (CountableCocountable.Cocountable.of I x, t)) := by
      simpa [G, H] using ht
    have hid : MeasurePreserving (id : I → I) (volume : Measure I) (volume : Measure I) :=
      MeasurePreserving.id _
    exact not_ae_eq_of_comp (μ := (volume : Measure I)) (ν := (volume : Measure I)) hid hG H t hcontra

private lemma isContractableOnSets_of_hasLaw_infinitePi
    {T E Ω : Type*} [Preorder T] [MeasurableSpace E] [MeasurableSpace Ω] {d : ℕ∞}
    {P : Measure Ω} {ξ : SetIndex T d → Ω → E} {μ : Measure E} [IsProbabilityMeasure μ]
    (hlaw : HasLaw (fun ω J ↦ ξ J ω) (Measure.infinitePi fun _ : SetIndex T d ↦ μ) P) :
    IsContractableOnSets ξ P := by
  intro n
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  have hlaw_map (p : Fin n ↪o T) :
      HasLaw (fun ω (J : SetIndex (Fin n) d) ↦ ξ (J.map p.toEmbedding) ω)
        (Measure.infinitePi fun _ : SetIndex (Fin n) d ↦ μ) P := by
    let f : SetIndex (Fin n) d → SetIndex T d := fun J ↦ J.map p.toEmbedding
    have hf : Function.Injective f := by
      intro J K hJK
      exact Subtype.ext (Finset.map_injective p.toEmbedding (congrArg Subtype.val hJK))
    have hmeas : Measurable (fun (x : SetIndex T d → E) (J : SetIndex (Fin n) d) ↦ x (f J)) :=
      measurable_pi_iff.2 (fun J ↦ measurable_pi_apply (f J))
    have hmap : (Measure.infinitePi fun _ : SetIndex T d ↦ μ).map
        (fun (x : SetIndex T d → E) (J : SetIndex (Fin n) d) ↦ x (f J)) =
        Measure.infinitePi fun _ : SetIndex (Fin n) d ↦ μ := by
      simpa [f] using Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : SetIndex T d ↦ μ) hf
    have hY : HasLaw (fun (x : SetIndex T d → E) (J : SetIndex (Fin n) d) ↦ x (f J))
        (Measure.infinitePi fun _ : SetIndex (Fin n) d ↦ μ)
        (Measure.infinitePi fun _ : SetIndex T d ↦ μ) :=
      ⟨hmeas.aemeasurable, hmap⟩
    have hcomp := hY.comp hlaw
    simpa [Function.comp_def, f] using hcomp
  exact (hlaw_map p).identDistrib (hlaw_map q)

private lemma iIndepFun_of_hasLaw_infinitePi
    {ι E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ι → Ω → E} {μ : Measure E} [IsProbabilityMeasure μ]
    (hlaw : HasLaw (fun ω i ↦ ξ i ω) (Measure.infinitePi fun _ : ι ↦ μ) P) :
    iIndepFun ξ P := by
  have hP : IsProbabilityMeasure P := hlaw.isProbabilityMeasure
  have h_i : ∀ i, HasLaw (ξ i) μ P := fun i ↦ by
    have h := (measurePreserving_eval_infinitePi (fun _ : ι ↦ μ) i).hasLaw.comp hlaw
    simpa [Function.comp_def] using h
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi (μ := fun _ : ι ↦ μ) h_i
    hlaw.aemeasurable).mpr hlaw

/-- A counterexample for inverse coding in [kallenberg2021], Proposition 28.12 (i) and (ii), on a
general measurable target space with measurable singletons. In every dimension `d`, there is a
measurable contractable array `ξ` with independent entries, a measurable symmetric coding family `f`
whose coded array `η` has independent entries, and a uniform array `ϑ` independent of `ξ`. No
jointly measurable encoder and measurable decoder can recover `ξ` almost surely at the empty index
from `η` and the encoding of `ξ` using `ϑ`, even without symmetry requirements on the encoder and
decoder. -/
theorem exists_isContractableOnSets_not_exists_measurable_inverse_coding (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (E S : Type) (_ : MeasurableSpace E) (_ : MeasurableSpace S)
      (ξ : SetIndex ℕ d → Ω → E) (f : CodingFamily E S) (ϑ : SetIndex ℕ d → Ω → I),
      IsProbabilityMeasure P ∧ MeasurableSingletonClass E ∧ (∀ J, Measurable (ξ J)) ∧ IsContractableOnSets ξ P ∧ iIndepFun ξ P ∧
      (∀ n, Measurable (f n)) ∧ f.IsSymmetric ∧
      iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P ∧
      IsUniformFamily ϑ P ∧ IndepFun (fun ω J ↦ ϑ J ω) (fun ω J ↦ ξ J ω) P ∧
      ¬ ∃ (g : I → CodingFamily E I) (h : CodingFamily (S × I) E),
        (∀ n, Measurable fun t : I × (Finset (Fin n) → E) ↦ g t.1 n t.2) ∧ (∀ n, Measurable (h n)) ∧
          let η : SetIndex ℕ d → Ω → S := fun J ω ↦ f.codedArray (fun K ↦ ξ K ω) J
          let ζ : SetIndex ℕ d → Ω → I := fun J ω ↦ (g (ϑ J ω)).codedArray (fun K ↦ ξ K ω) J
          ∀ᵐ ω ∂P, ξ .empty ω = h.codedArray (fun K ↦ (η K ω, ζ K ω)) .empty := by
  classical
  let R : Measure (SetIndex ℕ d → I) :=
    Measure.infinitePi fun _ : SetIndex ℕ d ↦ (volume : Measure I)
  let Ω := (SetIndex ℕ d → I) × (SetIndex ℕ d → I)
  let P : Measure Ω := R.prod R
  let E := CountableCocountable.Cocountable I
  let S := Unit
  let e : I → E := CountableCocountable.Cocountable.of I
  let μE : Measure E := (volume : Measure I).map e
  let ξ : SetIndex ℕ d → Ω → E := fun J ω ↦ e (ω.2 J)
  let f : CodingFamily E S := fun _ _ ↦ ()
  let ϑ : SetIndex ℕ d → Ω → I := fun J ω ↦ ω.1 J
  have hP : IsProbabilityMeasure P := inferInstance
  have he : Measurable e := CountableCocountable.Cocountable.measurable_of
  have hξm : ∀ J, Measurable (ξ J) := fun J ↦ by
    simpa [ξ, Function.comp_def] using he.comp ((measurable_pi_apply J).comp measurable_snd)
  have hRlaw : HasLaw (fun (x : SetIndex ℕ d → I) J ↦ e (x J))
      (Measure.infinitePi fun _ : SetIndex ℕ d ↦ μE) R := by
    have hm : Measurable fun (x : SetIndex ℕ d → I) J ↦ e (x J) :=
      measurable_pi_iff.2 (fun J ↦ he.comp (measurable_pi_apply J))
    refine ⟨hm.aemeasurable, ?_⟩
    exact Measure.infinitePi_map_pi (μ := fun _ : SetIndex ℕ d ↦ (volume : Measure I))
      (f := fun (_ : SetIndex ℕ d) (x : I) ↦ e x) (fun _ ↦ he)
  have hlawξ : HasLaw (fun ω J ↦ ξ J ω)
      (Measure.infinitePi fun _ : SetIndex ℕ d ↦ μE) P := by
    have hcomp := hRlaw.comp (measurePreserving_snd (μ := R) (ν := R)).hasLaw
    simpa [P, ξ, Function.comp_def] using hcomp
  have hcon : IsContractableOnSets ξ P := isContractableOnSets_of_hasLaw_infinitePi hlawξ
  have hξind : iIndepFun ξ P := iIndepFun_of_hasLaw_infinitePi hlawξ
  have hfm : ∀ n, Measurable (f n) := fun _ ↦ measurable_const
  have hfsym : f.IsSymmetric := fun _ _ _ ↦ rfl
  have hηind : iIndepFun (fun (J : SetIndex ℕ d) ω ↦ f.codedArray (fun K ↦ ξ K ω) J) P := by
    have hfun : (fun (J : SetIndex ℕ d) (ω : Ω) ↦ f.codedArray (fun K ↦ ξ K ω) J) =
        fun (_ : SetIndex ℕ d) (_ : Ω) ↦ () := by
      funext J ω; rfl
    rw [hfun]
    exact Kallenberg.Internal.FunctionalConvergence.iIndepFun_of_const _
  have hϑlaw : HasLaw (fun ω J ↦ ϑ J ω) R P := by
    simpa [P, ϑ] using (measurePreserving_fst (μ := R) (ν := R)).hasLaw
  have hϑm : ∀ J, Measurable (ϑ J) := fun J ↦ (measurable_pi_apply J).comp measurable_fst
  have hϑunif : IsUniformFamily ϑ P := (isUniformFamily_iff_hasLaw_infinitePi hϑm).mpr hϑlaw
  have hϑξind : IndepFun (fun ω J ↦ ϑ J ω) (fun ω J ↦ ξ J ω) P := by
    have hX : Measurable fun (x : SetIndex ℕ d → I) (J : SetIndex ℕ d) ↦ x J :=
      measurable_pi_iff.2 (fun J ↦ measurable_pi_apply J)
    have hY : Measurable fun (x : SetIndex ℕ d → I) (J : SetIndex ℕ d) ↦ e (x J) :=
      measurable_pi_iff.2 (fun J ↦ he.comp (measurable_pi_apply J))
    have h := indepFun_prod (μ := R) (ν := R) hX hY
    simpa [P, ϑ, ξ] using h
  refine ⟨Ω, inferInstance, P, E, S, CountableCocountable.cocountableMeasurableSpace I, inferInstance,
    ξ, f, ϑ, hP, CountableCocountable.cocountableMeasurableSingletonClass I, hξm, hcon, hξind, hfm, hfsym,
    hηind, hϑunif, hϑξind, ?_⟩
  rintro ⟨g, h, hgm, hhm, hae⟩
  let G : CountableCocountable.Cocountable I × I → I :=
    fun p ↦ (g p.2) 0 (fun _ : Finset (Fin 0) ↦ p.1)
  let H : I → CountableCocountable.Cocountable I :=
    fun z ↦ h 0 (fun _ : Finset (Fin 0) ↦ ((), z))
  have hG : Measurable G := by
    have h0 := hgm 0
    have hm : Measurable fun p : CountableCocountable.Cocountable I × I ↦
        (p.2, (fun _ : Finset (Fin 0) ↦ p.1)) :=
      measurable_snd.prodMk (measurable_pi_iff.2 fun _ ↦ measurable_fst)
    exact h0.comp hm
  have haeE : ∀ᵐ ω ∂P, e (ω.2 .empty) = H (G (e (ω.2 .empty), ω.1 .empty)) := by
    dsimp only at hae
    filter_upwards [hae] with ω hω
    simp only [codedArray_empty] at hω
    simpa [ξ, ϑ, f, G, H] using hω
  have haeProd : ∀ᵐ u : SetIndex ℕ d → I ∂R, ∀ᵐ v : SetIndex ℕ d → I ∂R,
      e (v .empty) = H (G (e (v .empty), u .empty)) := by
    have hae' : ∀ᵐ ω ∂(R.prod R),
        e (ω.2 .empty) = H (G (e (ω.2 .empty), ω.1 .empty)) := by
      simpa [P] using haeE
    exact Measure.ae_ae_of_ae_prod (μ := R) (ν := R) hae'
  obtain ⟨u, hu⟩ := Filter.Eventually.exists haeProd
  have heval : MeasurePreserving (fun v : SetIndex ℕ d → I ↦ v .empty) R (volume : Measure I) :=
    measurePreserving_eval_infinitePi (fun _ : SetIndex ℕ d ↦ (volume : Measure I)) .empty
  exact not_ae_eq_of_comp (μ := (volume : Measure I)) (ν := R) heval hG H (u .empty) hu

end Kallenberg.Internal.Exchangeability
