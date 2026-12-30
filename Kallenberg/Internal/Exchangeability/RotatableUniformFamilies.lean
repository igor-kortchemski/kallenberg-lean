/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.ArrayUniform
public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks
public import Mathlib.Probability.Independence.InfinitePi

/-! # Uniform families: extensions of the space, one variable apart, finite subfamilies

* `isUniformFamily_comp_measurePreserving`: a uniform family stays uniform on an extension of the
  probability space;
* `isUniformFamily_option_elim_iff_indepFun`: a uniform family on `Option κ` is a uniform variable
  and an independent uniform family on `κ`;
* `hasLaw_triple_of_isUniformFamily`, `indepFun_triple_single_of_isUniformFamily`: three variables
  of a uniform family, and a fourth one. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-- A uniform family pulled back along a measure-preserving map is uniform. -/
theorem isUniformFamily_comp_measurePreserving {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {κ : Type*} {ξ : κ → Ω → I}
    (hξ : IsUniformFamily ξ P) :
    IsUniformFamily (fun k ω' => ξ k (π ω')) P' := by
  have hm : ∀ k, Measurable (fun ω' : Ω' => ξ k (π ω')) :=
    fun k => (hξ.measurable k).comp hπ.measurable
  refine (isUniformFamily_iff_hasLaw_infinitePi hm).mpr ⟨?_, ?_⟩
  · exact (measurable_pi_iff.mpr hm).aemeasurable
  · have hfam : Measurable (fun ω : Ω => fun k => ξ k ω) := measurable_pi_iff.mpr hξ.measurable
    have hlaw := ((isUniformFamily_iff_hasLaw_infinitePi hξ.measurable).mp hξ).map_eq
    have hcomp : (fun (ω' : Ω') (k : κ) => ξ k (π ω')) = (fun ω k => ξ k ω) ∘ π := rfl
    rw [hcomp, ← Measure.map_map hfam hπ.measurable, hπ.map_eq, hlaw]

/-- The bijection between the families on `Option κ` and the pairs of a value and a family on `κ`
preserves the infinite powers of a probability measure. -/
theorem measurePreserving_option_split_infinitePi {κ : Type*} {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : Option κ → E => (x none, fun i : κ => x (some i)))
      (Measure.infinitePi fun _ : Option κ => μ)
      (μ.prod (Measure.infinitePi fun _ : κ => μ)) := by
  have h1 : iIndepFun (fun (o : Option κ) (x : Option κ → E) => x o)
      (Measure.infinitePi fun _ : Option κ => μ) :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h2 := h1.indepFun_set {none} {none}ᶜ disjoint_compl_right fun o => measurable_pi_apply o
  have h3 : IndepFun (fun x : Option κ → E => x none)
      (fun x i => x (some i)) (Measure.infinitePi fun _ : Option κ => μ) :=
    h2.comp (φ := fun y : ({none} : Set (Option κ)) → E => y ⟨none, rfl⟩)
      (ψ := fun (y : (({none} : Set (Option κ))ᶜ : Set (Option κ)) → E) (i : κ) => y ⟨some i, by simp⟩)
      (measurable_pi_apply _) (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  have hm : Measurable fun (x : Option κ → E) (i : κ) => x (some i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  refine ⟨(measurable_pi_apply none).prodMk hm, ?_⟩
  rw [h3.map_prod_eq_prod_map_map (measurable_pi_apply none).aemeasurable hm.aemeasurable,
    (measurePreserving_eval_infinitePi (fun _ : Option κ => μ) none).map_eq,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Option κ => μ) (Option.some_injective κ)]

/-- For a variable `α` and a family `ζ` indexed by a countable type, the family on `Option κ` formed
by `α` and `ζ` is uniform iff `α` is uniform, `ζ` is a uniform family and `α` is independent of `ζ`.
-/
theorem isUniformFamily_option_elim_iff_indepFun {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {κ : Type*} [Countable κ] {α : Ω → I} {ζ : κ → Ω → I} :
    IsUniformFamily (fun o : Option κ => o.elim α ζ) P ↔
      Measurable α ∧ HasLaw α volume P ∧ IsUniformFamily ζ P ∧
        IndepFun α (fun ω j => ζ j ω) P := by
  classical
  have hs := measurePreserving_option_split_infinitePi (κ := κ) (volume : Measure I)
  have hiff_prod (hα : Measurable α) (hζ : ∀ j, Measurable (ζ j)) :
      IsUniformFamily (fun o : Option κ => o.elim α ζ) P ↔
        HasLaw (fun ω => (α ω, fun j => ζ j ω))
          ((volume : Measure I).prod (Measure.infinitePi fun _ : κ => (volume : Measure I))) P := by
    have hm : ∀ o : Option κ, Measurable (o.elim α ζ) := by
      rintro (_ | j)
      exacts [hα, hζ j]
    refine (isUniformFamily_iff_hasLaw_infinitePi hm).trans ⟨fun h => hs.hasLaw.comp h, fun h => ?_⟩
    have hmerge : Measurable fun (p : I × (κ → I)) (o : Option κ) => o.elim p.1 p.2 := by
      refine measurable_pi_iff.2 ?_
      rintro (_ | j)
      exacts [measurable_fst, (measurable_pi_apply j).comp measurable_snd]
    refine ⟨(measurable_pi_iff.2 hm).aemeasurable, ?_⟩
    have h1 : (fun (ω : Ω) (o : Option κ) => (o.elim α ζ : Ω → I) ω) =
        (fun (p : I × (κ → I)) (o : Option κ) => o.elim p.1 p.2) ∘
          fun ω => (α ω, fun j => ζ j ω) := by
      funext ω o
      cases o <;> rfl
    have h2 : (fun (p : I × (κ → I)) (o : Option κ) => o.elim p.1 p.2) ∘
        (fun x : Option κ → I => (x none, fun i : κ => x (some i))) = id := by
      funext x o
      cases o <;> rfl
    rw [h1, ← Measure.map_map hmerge (hα.prodMk (measurable_pi_iff.2 hζ)), h.map_eq, ← hs.map_eq,
      Measure.map_map hmerge hs.measurable, h2, Measure.map_id]
  constructor
  · intro h
    have : IsProbabilityMeasure P := h.iIndepFun.isProbabilityMeasure
    have hα : Measurable α := h.measurable none
    have hαl : HasLaw α volume P := h.hasLaw none
    have hζ : IsUniformFamily ζ P := ⟨fun j => h.measurable (some j), fun j => h.hasLaw (some j),
      iIndepFun.precomp (g := Option.some) (Option.some_injective κ) h.iIndepFun⟩
    refine ⟨hα, hαl, hζ, ?_⟩
    have hprod := (hiff_prod hα hζ.measurable).mp h
    rw [indepFun_iff_map_prod_eq_prod_map_map hα.aemeasurable
      (measurable_pi_iff.2 hζ.measurable).aemeasurable, hprod.map_eq, hαl.map_eq,
      ((isUniformFamily_iff_hasLaw_infinitePi hζ.measurable).1 hζ).map_eq]
  · rintro ⟨hα, hαl, hζ, hind⟩
    have : IsProbabilityMeasure P := hαl.isProbabilityMeasure
    have hζm : AEMeasurable (fun ω j => ζ j ω) P := (measurable_pi_iff.2 hζ.measurable).aemeasurable
    refine (hiff_prod hα hζ.measurable).2 ⟨hα.aemeasurable.prodMk hζm, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hα.aemeasurable hζm).1 hind, hαl.map_eq,
      ((isUniformFamily_iff_hasLaw_infinitePi hζ.measurable).1 hζ).map_eq]

/-- Three distinct elements of a uniform family have the product uniform law. -/
lemma hasLaw_triple_of_isUniformFamily {Ω J : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {U : J → Ω → I} (hU : IsUniformFamily U P)
    {τ : Fin 3 → J} (hτ : Function.Injective τ) :
    HasLaw (fun ω => (U (τ 0) ω, (U (τ 1) ω, U (τ 2) ω)))
      ((volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))) P := by
  let V : Fin 3 → Ω → I := fun k ω => U (τ k) ω
  have hV : IsUniformFamily V P := isUniformFamily_comp_of_injective hU hτ
  have hLaw : HasLaw (fun ω k => V k ω) (Measure.infinitePi fun _ : Fin 3 => (volume : Measure I)) P :=
    (isUniformFamily_iff_hasLaw_infinitePi hV.measurable).1 hV
  rw [Measure.infinitePi_eq_pi] at hLaw
  have hφ : MeasurePreserving (fun f : Fin 3 → I => (f 0, (f 1, f 2)))
      (Measure.pi fun _ : Fin 3 => (volume : Measure I))
      ((volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))) := by
    have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure I)) 0
    have h2 := measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure I))
    have h3 := (MeasurePreserving.id (volume : Measure I)).prod h2
    have h4 := h3.comp h1
    convert h4 with f
    · rfl
    · rfl
    · rfl
  exact hφ.hasLaw.comp hLaw

/-- Three distinct elements of a uniform family are independent of a fourth distinct element. -/
lemma indepFun_triple_single_of_isUniformFamily {Ω J : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {U : J → Ω → I} (hU : IsUniformFamily U P)
    {o0 o1 o2 o3 : J} (h01 : o0 ≠ o1) (h02 : o0 ≠ o2) (h03 : o0 ≠ o3)
    (h12 : o1 ≠ o2) (h13 : o1 ≠ o3) (h23 : o2 ≠ o3) :
    IndepFun (fun ω => (U o0 ω, (U o1 ω, U o2 ω))) (fun ω => U o3 ω) P := by
  classical
  let Sset : Set J := {o0, o1, o2}
  let Tset : Set J := {o3}
  have hST : Disjoint Sset Tset := by
    rw [Set.disjoint_left]
    intro o hoS hoT
    simp only [Sset, Tset, Set.mem_insert_iff, Set.mem_singleton_iff] at hoS hoT
    rcases hoS with rfl | rfl | rfl <;> contradiction
  have hset := hU.iIndepFun.indepFun_set Sset Tset hST hU.measurable
  let φ : (Sset → I) → I × I × I := fun g =>
    (g ⟨o0, by simp [Sset]⟩, (g ⟨o1, by simp [Sset]⟩, g ⟨o2, by simp [Sset]⟩))
  let ψ : (Tset → I) → I := fun g => g ⟨o3, by simp [Tset]⟩
  have hφ : Measurable φ := by
    exact (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hψ : Measurable ψ := measurable_pi_apply _
  have hcomp := hset.comp hφ hψ
  have hleft : (fun ω => (U o0 ω, (U o1 ω, U o2 ω))) =
      φ ∘ (fun ω (o : Sset) => U (o : J) ω) := by
    funext ω
    rfl
  have hright : (fun ω => U o3 ω) = ψ ∘ (fun ω (o : Tset) => U (o : J) ω) := by
    funext ω
    rfl
  rwa [hleft, hright]

end Kallenberg.Internal.Exchangeability
