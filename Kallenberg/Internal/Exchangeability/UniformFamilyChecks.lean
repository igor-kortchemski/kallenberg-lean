/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions

/-! # Auxiliary results: Uniform families, fiberwise measure preserving functions

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.UniformFamilies`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Kallenberg.Internal.Exchangeability

/-- An i.i.d. family indexed by `Option ℕ` splits into one variable and an independent i.i.d.
sequence. -/
theorem measurePreserving_option_split {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : Option ℕ → E ↦ (x none, fun i : ℕ ↦ x (some i))) (Measure.infinitePi fun _ : Option ℕ ↦ μ)
      (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) := by
  have h1 : iIndepFun (fun (o : Option ℕ) (x : Option ℕ → E) ↦ x o) (Measure.infinitePi fun _ : Option ℕ ↦ μ) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have h2 := h1.indepFun_set {none} {none}ᶜ disjoint_compl_right fun o ↦ measurable_pi_apply o
  have h3 : IndepFun (fun x : Option ℕ → E ↦ x none) (fun x i ↦ x (some i)) (Measure.infinitePi fun _ : Option ℕ ↦ μ) :=
    h2.comp (φ := fun y : ({none} : Set (Option ℕ)) → E ↦ y ⟨none, rfl⟩)
      (ψ := fun (y : (({none} : Set (Option ℕ))ᶜ : Set (Option ℕ)) → E) (i : ℕ) ↦ y ⟨some i, by simp⟩)
      (measurable_pi_apply _) (measurable_pi_iff.2 fun i ↦ measurable_pi_apply _)
  have hm : Measurable fun (x : Option ℕ → E) (i : ℕ) ↦ x (some i) := measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  refine ⟨(measurable_pi_apply none).prodMk hm, ?_⟩
  rw [h3.map_prod_eq_prod_map_map (measurable_pi_apply none).aemeasurable hm.aemeasurable,
    (measurePreserving_eval_infinitePi (fun _ : Option ℕ ↦ μ) none).map_eq,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Option ℕ ↦ μ) (Option.some_injective ℕ)]

/-- Check of `IsUniformFamily`: the law of the whole family is the product of copies of Lebesgue
measure on `[0, 1]`. -/
theorem isUniformFamily_iff_hasLaw_infinitePi {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ι : Type*} {ξ : ι → Ω → I} (hξ : ∀ i, Measurable (ξ i)) :
    IsUniformFamily ξ P ↔
      HasLaw (fun ω i ↦ ξ i ω)
        (Measure.infinitePi fun _ : ι ↦ (volume : Measure I)) P := by
  constructor
  · intro h
    have hm : AEMeasurable (fun ω i ↦ ξ i ω) P :=
      (measurable_pi_iff.mpr hξ).aemeasurable
    exact h.iIndepFun.hasLaw_infinitePi h.hasLaw hm
  · intro h
    have : IsProbabilityMeasure P := h.isProbabilityMeasure
    have h_i : ∀ i, HasLaw (ξ i) volume P := by
      intro i
      have heval : HasLaw (Function.eval i) volume
          (Measure.infinitePi fun _ : ι ↦ (volume : Measure I)) :=
        (measurePreserving_eval_infinitePi (fun _ : ι ↦ (volume : Measure I)) i).hasLaw
      simpa [Function.comp_def] using heval.comp h
    refine ⟨hξ, h_i, ?_⟩
    exact (iIndepFun_iff_hasLaw_Pi_infinitePi
      (μ := fun _ : ι ↦ (volume : Measure I)) h_i h.aemeasurable).mpr h

/-- Measurable variables `α, ζ 0, ζ 1, …` form a uniform family iff the pair of `α` and the sequence
`ζ` has the law `λ ⊗ λ^∞`. -/
theorem isUniformFamily_option_iff_hasLaw_prodMk {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {α : Ω → I} {ζ : ℕ → Ω → I}
    (hα : Measurable α) (hζ : ∀ j, Measurable (ζ j)) :
    IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P ↔
      HasLaw (fun ω ↦ (α ω, fun j ↦ ζ j ω)) ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))) P := by
  have hm : ∀ o : Option ℕ, Measurable (o.elim α ζ) := by
    rintro (_ | j)
    exacts [hα, hζ j]
  have hs := measurePreserving_option_split (volume : Measure I)
  refine (isUniformFamily_iff_hasLaw_infinitePi hm).trans ⟨fun h ↦ hs.hasLaw.comp h, fun h ↦ ?_⟩
  have hmerge : Measurable fun (p : I × (ℕ → I)) (o : Option ℕ) ↦ o.elim p.1 p.2 := by
    refine measurable_pi_iff.2 ?_
    rintro (_ | j)
    exacts [measurable_fst, (measurable_pi_apply j).comp measurable_snd]
  refine ⟨(measurable_pi_iff.2 hm).aemeasurable, ?_⟩
  have h1 : (fun (ω : Ω) (o : Option ℕ) ↦ (o.elim α ζ : Ω → I) ω) =
      (fun (p : I × (ℕ → I)) (o : Option ℕ) ↦ o.elim p.1 p.2) ∘ fun ω ↦ (α ω, fun j ↦ ζ j ω) := by
    funext ω o
    cases o <;> rfl
  have h2 : (fun (p : I × (ℕ → I)) (o : Option ℕ) ↦ o.elim p.1 p.2) ∘ (fun x : Option ℕ → I ↦ (x none, fun i : ℕ ↦ x (some i))) = id := by
    funext x o
    cases o <;> rfl
  rw [h1, ← Measure.map_map hmerge (hα.prodMk (measurable_pi_iff.2 hζ)), h.map_eq, ← hs.map_eq, Measure.map_map hmerge hs.measurable, h2,
    Measure.map_id]

/-- If `α, ζ 0, ζ 1, …` form a uniform family, the pair of `α` and the sequence `ζ` has the law
`λ ⊗ λ^∞`. -/
theorem hasLaw_prodMk_of_isUniformFamily {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {α : Ω → I} {ζ : ℕ → Ω → I}
    (h : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P) :
    HasLaw (fun ω ↦ (α ω, fun j ↦ ζ j ω)) ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))) P :=
  (isUniformFamily_option_iff_hasLaw_prodMk (h.measurable none) fun j ↦ h.measurable (some j)).1 h

/-- Check of `IsUniformFamily`, for one variable `α` and a sequence `ζ`: `α` and all the `ζ j`
are uniform, the `ζ j` are independent, and `α` is independent of the sequence `ζ`. -/
theorem isUniformFamily_option_elim_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {α : Ω → I} {ζ : ℕ → Ω → I} :
    IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P ↔
      Measurable α ∧ HasLaw α volume P ∧ IsUniformFamily ζ P ∧
        IndepFun α (fun ω j ↦ ζ j ω) P := by
  constructor
  · intro h
    have hP : IsProbabilityMeasure P := h.iIndepFun.isProbabilityMeasure
    have hα : Measurable α := h.measurable none
    have hαl : HasLaw α volume P := h.hasLaw none
    have hζ : IsUniformFamily ζ P := ⟨fun j ↦ h.measurable (some j), fun j ↦ h.hasLaw (some j),
      iIndepFun.precomp (g := Option.some) (Option.some_injective ℕ) h.iIndepFun⟩
    refine ⟨hα, hαl, hζ, ?_⟩
    rw [indepFun_iff_map_prod_eq_prod_map_map hα.aemeasurable (measurable_pi_iff.2 hζ.measurable).aemeasurable,
      (hasLaw_prodMk_of_isUniformFamily h).map_eq, hαl.map_eq, ((isUniformFamily_iff_hasLaw_infinitePi hζ.measurable).1 hζ).map_eq]
  · rintro ⟨hα, hαl, hζ, hind⟩
    have hP : IsProbabilityMeasure P := hαl.isProbabilityMeasure
    have hζm : AEMeasurable (fun ω j ↦ ζ j ω) P := (measurable_pi_iff.2 hζ.measurable).aemeasurable
    refine (isUniformFamily_option_iff_hasLaw_prodMk hα hζ.measurable).2 ⟨hα.aemeasurable.prodMk hζm, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hα.aemeasurable hζm).1 hind, hαl.map_eq,
      ((isUniformFamily_iff_hasLaw_infinitePi hζ.measurable).1 hζ).map_eq]

/-- Check of `IsFiberwiseMeasurePreserving`: the map `(a, b) ↦ (a, f (a, b))` sends `μ ⊗ ν` to
`μ ⊗ ρ`, for every `μ`. -/
theorem measurePreserving_prodMk_of_isFiberwiseMeasurePreserving
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α × β → γ} {ν : Measure β} {ρ : Measure γ} [SFinite ν]
    (hf : IsFiberwiseMeasurePreserving f ν ρ) (μ : Measure α) [SFinite μ] :
    MeasurePreserving (fun p : α × β ↦ (p.1, f p)) (μ.prod ν) (μ.prod ρ) := by
  have h := MeasurePreserving.skew_product (f := id) (g := fun a b ↦ f (a, b))
    (MeasurePreserving.id μ) hf.measurable (ae_of_all _ hf.map_eq)
  simpa using h

/-- Check of `IsFiberwiseMeasurePreserving`: the exceptional null sets can be removed. If
`b ↦ f (a, b)` sends `ν` to `ρ` for almost every `a`, then `f` can be changed for the `a` in a
null set so that this holds for every `a`. -/
theorem exists_isFiberwiseMeasurePreserving_of_ae
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α × β → γ} (hf : Measurable f) {μ : Measure α} [NeZero μ] {ν : Measure β}
    {ρ : Measure γ}
    (h : ∀ᵐ a ∂μ, ν.map (fun b ↦ f (a, b)) = ρ) :
    ∃ g : α × β → γ,
      IsFiberwiseMeasurePreserving g ν ρ ∧ ∀ᵐ a ∂μ, ∀ b, g (a, b) = f (a, b) := by
  classical
  let bad : Set α := {a | ν.map (fun b ↦ f (a, b)) ≠ ρ}
  have hbad_null : μ bad = 0 := by
    have h' := (ae_iff (μ := μ)
      (p := fun a ↦ ν.map (fun b ↦ f (a, b)) = ρ)).mp h
    simpa [bad] using h'
  let N : Set α := toMeasurable μ bad
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ bad
  have hN_null : μ N = 0 := by
    dsimp [N]
    rw [measure_toMeasurable]
    exact hbad_null
  have hbad_sub : bad ⊆ N := subset_toMeasurable μ bad
  have hex : ∃ a, a ∉ N := by
    by_contra h_all
    have hN_univ : N = Set.univ := Set.eq_univ_of_forall fun a ↦ by
      by_contra ha
      exact h_all ⟨a, ha⟩
    have hμ_univ : μ Set.univ ≠ 0 := NeZero.ne (μ Set.univ)
    apply hμ_univ
    rw [← hN_univ]
    exact hN_null
  obtain ⟨a₀, ha₀⟩ := hex
  have hgood : ∀ a, a ∉ N → ν.map (fun b ↦ f (a, b)) = ρ := by
    intro a ha
    by_contra hne
    exact ha (hbad_sub hne)
  let g : α × β → γ := fun p ↦ if p.1 ∈ N then f (a₀, p.2) else f p
  have hg_meas : Measurable g := by
    dsimp [g]
    refine Measurable.ite ?_ ?_ hf
    · exact hN_meas.preimage measurable_fst
    · exact hf.comp (measurable_const.prodMk measurable_snd)
  have hg_map : ∀ a, ν.map (fun b ↦ g (a, b)) = ρ := by
    intro a
    by_cases ha : a ∈ N
    · have hfun : (fun b ↦ g (a, b)) = fun b ↦ f (a₀, b) := by
        funext b
        simp [g, ha]
      rw [hfun, hgood a₀ ha₀]
    · have hfun : (fun b ↦ g (a, b)) = fun b ↦ f (a, b) := by
        funext b
        simp [g, ha]
      rw [hfun, hgood a ha]
  refine ⟨g, ⟨hg_meas, hg_map⟩, ?_⟩
  have hae : ∀ᵐ a ∂μ, a ∉ N := by
    rw [ae_iff]
    simpa using hN_null
  filter_upwards [hae] with a ha b
  simp [g, ha]

/-- Check of `IsFiberwiseMeasurePreserving`: `(a, x) ↦ max a x` does not preserve Lebesgue measure
in `x`, while `(a, x) ↦ x` does. -/
theorem isFiberwiseMeasurePreserving_snd_and_not_isFiberwiseMeasurePreserving_max :
    IsFiberwiseMeasurePreserving (fun p : I × I ↦ p.2) volume volume ∧
      ¬ IsFiberwiseMeasurePreserving (fun p : I × I ↦ max p.1 p.2) volume volume := by
  constructor
  · refine ⟨measurable_snd, fun a ↦ ?_⟩
    change (volume : Measure I).map id = volume
    exact Measure.map_id
  · intro hmax
    have hconst : (fun b : I ↦ max (1 : I) b) = fun _ : I ↦ (1 : I) := by
      funext b
      exact max_eq_left b.2.2
    have hmap : (volume : Measure I).map (fun _ : I ↦ (1 : I)) = volume := by
      simpa [hconst] using hmax.map_eq (1 : I)
    have hdirac : (volume : Measure I).map (fun _ : I ↦ (1 : I)) = Measure.dirac (1 : I) := by
      rw [Measure.map_const]
      simp
    have hdirac_eq : Measure.dirac (1 : I) = (volume : Measure I) := by
      rw [← hdirac]
      exact hmap
    have hsing := congrArg (fun m : Measure I ↦ m ({1} : Set I)) hdirac_eq
    simp at hsing

end Kallenberg.Internal.Exchangeability
