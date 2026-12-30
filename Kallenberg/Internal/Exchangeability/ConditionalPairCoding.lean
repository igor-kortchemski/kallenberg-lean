/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Conditioning.Basic
public import Kallenberg.Internal.Conditioning.Extension
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
public import Kallenberg.Internal.FunctionalConvergence.Independence
public import Mathlib.Probability.Kernel.Representation

/-! # Auxiliary results

Simultaneous coding of conditionally independent pairs; independence of randomized variables.

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.InvariantCoding`.

* `exists_measurable_coding_pair`: a random element `x` of a Borel space is a function of `y` and of
  a uniform variable independent of `y`, which is itself a function of `x`, `y` and of an
  independent uniform variable. The space of `y` is arbitrary.
* `isUniformFamily_and_indep_of_condIndepField`: independence of a family of randomized variables.
* `exists_measurable_isUniformFamily_of_condIndepField`: the simultaneous coding of a family of
  conditionally independent pairs. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u w

namespace Kallenberg.Internal.Exchangeability

/-! ### The coding of one pair -/

section Pair

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S T : Type*} [MeasurableSpace S]
  [MeasurableSpace T]

/-- Step for [kallenberg2021], Lemma 28.8, the coding of one pair: let `x` be a random element of a
Borel space and `y` one of any space. There are measurable functions `f` and `g` such that, for `u`
uniform and independent of `(x, y)`, the variable `g (x, y, u)` is uniform and independent of `y`,
and `x = f (y, g (x, y, u))` almost surely. The statement is on the law of `((x, y), u)`. -/
theorem exists_measurable_coding_pair [StandardBorelSpace S] {x : Ω → S} {y : Ω → T} (hx : Measurable x) (hy : Measurable y) :
    ∃ (f : T × I → S) (g : S × T × I → I), Measurable f ∧ Measurable g ∧
      ((P.map fun ω ↦ (x ω, y ω)).prod (volume : Measure I)).map (fun q : (S × T) × I ↦ (q.1.2, g (q.1.1, q.1.2, q.2))) =
        (P.map y).prod (volume : Measure I) ∧
      ∀ᵐ q ∂(P.map fun ω ↦ (x ω, y ω)).prod (volume : Measure I), q.1.1 = f (q.1.2, g (q.1.1, q.1.2, q.2)) := by
  have hne : Nonempty S := (nonempty_of_isProbabilityMeasure P).map x
  -- `f` randomizes the conditional law of `x` given `y`
  obtain ⟨f₀, hf₀, hf₀κ⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib x y P)
  let f : T × I → S := Function.uncurry f₀
  have hf : Measurable f := hf₀
  let R : Measure (T × I) := (P.map y).prod volume
  let F : T × I → S × T := fun p ↦ (f p, p.1)
  have hF : Measurable F := hf.prodMk measurable_fst
  have hRF : R.map F = P.map fun ω ↦ (x ω, y ω) := by
    have h1 : R.map (fun p ↦ (p.1, f p)) = P.map fun ω ↦ (y ω, x ω) :=
      (Kallenberg.Internal.Conditioning.map_prod_comp_randomization hf hf₀κ).trans (compProd_map_condDistrib hy.aemeasurable hx.aemeasurable)
    have h2 := congrArg (Measure.map Prod.swap) h1
    rwa [Measure.map_map measurable_swap (measurable_fst.prodMk hf), Measure.map_map measurable_swap (hy.prodMk hx)] at h2
  -- `g` randomizes the conditional law of the uniform variable given the pair
  obtain ⟨g₀, hg₀, hg₀κ⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib Prod.snd F R)
  have hg : Measurable (Function.uncurry g₀) := hg₀
  have h2 : ((R.map F).prod (volume : Measure I)).map (fun q ↦ (q.1, Function.uncurry g₀ q)) = R.map fun p ↦ (F p, p.2) :=
    (Kallenberg.Internal.Conditioning.map_prod_comp_randomization hg hg₀κ).trans
      (compProd_map_condDistrib hF.aemeasurable measurable_snd.aemeasurable)
  have hG : Measurable fun q : (S × T) × I ↦ (q.1, Function.uncurry g₀ q) := measurable_fst.prodMk hg
  have hFs : Measurable fun p : T × I ↦ (F p, p.2) := hF.prodMk measurable_snd
  refine ⟨f, fun z ↦ g₀ (z.1, z.2.1) z.2.2, hf, hg.comp (by fun_prop : Measurable fun z : S × T × I ↦ ((z.1, z.2.1), z.2.2)), ?_, ?_⟩
  · have hv : Measurable fun z : (S × T) × I ↦ (z.1.2, z.2) := by fun_prop
    have h3 := congrArg (Measure.map fun z : (S × T) × I ↦ (z.1.2, z.2)) h2
    rw [Measure.map_map hv hG, Measure.map_map hv hFs, hRF] at h3
    exact h3.trans Measure.map_id
  · have hA : MeasurableSet {z : (S × T) × I | z.1.1 = f (z.1.2, z.2)} :=
      measurableSet_eq_fun (by fun_prop) (hf.comp (by fun_prop))
    have h3 : ∀ᵐ z ∂R.map fun p ↦ (F p, p.2), z.1.1 = f (z.1.2, z.2) :=
      (ae_map_iff hFs.aemeasurable hA).2 (ae_of_all _ fun p ↦ rfl)
    rw [← h2, ae_map_iff hG.aemeasurable hA, hRF] at h3
    exact h3

end Pair

/-! ### Independence of the randomized variables -/

section Randomized

variable {Ω ι : Type*}

/-- One step of `isUniformFamily_and_indep_of_condIndepField`: the variable `ζ j` is independent of
all the other σ-fields. -/
private theorem indep_comap_of_condIndepField {𝓚 : MeasurableSpace Ω} {𝓤 𝓐 : ι → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ϑ ζ : ι → Ω → I} (h𝓚 : 𝓚 ≤ m) (h𝓤 : ∀ j, 𝓤 j ≤ 𝓚) (h𝓐 : ∀ j, 𝓐 j ≤ m)
    (hci : ∀ j, CondIndepField (𝓤 j) (𝓐 j) ((⨆ (i : ι) (_ : i ≠ j), 𝓐 i) ⊔ 𝓚) P)
    (hϑ : IsUniformFamily ϑ P) (hϑi : Indep (⨆ j, MeasurableSpace.comap (ϑ j) inferInstance) (𝓚 ⊔ ⨆ j, 𝓐 j) P)
    (hζm : ∀ j, Measurable[𝓐 j ⊔ 𝓤 j ⊔ MeasurableSpace.comap (ϑ j) inferInstance] (ζ j))
    (hζi : ∀ j, Indep (MeasurableSpace.comap (ζ j) inferInstance) (𝓤 j) P) (j : ι) :
    Indep (MeasurableSpace.comap (ζ j) inferInstance)
      (((⨆ (i : ι) (_ : i ≠ j), 𝓐 i) ⊔ 𝓚) ⊔ ⨆ (i : ι) (_ : i ≠ j), MeasurableSpace.comap (ϑ i) inferInstance) P := by
  set 𝓞 : MeasurableSpace Ω := (⨆ (i : ι) (_ : i ≠ j), 𝓐 i) ⊔ 𝓚 with h𝓞
  set 𝓣 : MeasurableSpace Ω := ⨆ (i : ι) (_ : i ≠ j), MeasurableSpace.comap (ϑ i) inferInstance with h𝓣
  set 𝓝 : MeasurableSpace Ω := MeasurableSpace.comap (ϑ j) inferInstance with h𝓝
  have hϑm (i : ι) : MeasurableSpace.comap (ϑ i) inferInstance ≤ m := (hϑ.measurable i).comap_le
  have hUm : 𝓤 j ≤ m := (h𝓤 j).trans h𝓚
  have hOm : 𝓞 ≤ m := sup_le (iSup₂_le fun i _ ↦ h𝓐 i) h𝓚
  have hTm : 𝓣 ≤ m := iSup₂_le fun i _ ↦ hϑm i
  have hUO : 𝓤 j ≤ 𝓞 := (h𝓤 j).trans le_sup_right
  have hOW : 𝓞 ≤ 𝓚 ⊔ ⨆ i, 𝓐 i := sup_le ((iSup₂_le fun i _ ↦ le_iSup 𝓐 i).trans le_sup_right) le_sup_left
  have hAW : 𝓐 j ≤ 𝓚 ⊔ ⨆ i, 𝓐 i := (le_iSup 𝓐 j).trans le_sup_right
  have hWm : 𝓚 ⊔ ⨆ i, 𝓐 i ≤ m := sup_le h𝓚 (iSup_le h𝓐)
  have hTϑ : 𝓣 ≤ ⨆ i, MeasurableSpace.comap (ϑ i) inferInstance :=
    iSup₂_le fun i _ ↦ le_iSup (fun i ↦ MeasurableSpace.comap (ϑ i) inferInstance) i
  have hNϑ : 𝓝 ≤ ⨆ i, MeasurableSpace.comap (ϑ i) inferInstance :=
    le_iSup (fun i ↦ MeasurableSpace.comap (ϑ i) inferInstance) j
  have hTN : Indep 𝓣 𝓝 P := by
    have h := indep_iSup_of_disjoint hϑm hϑ.iIndepFun.iIndep (S := {i | i ≠ j}) (T := {j}) (by simp)
    simpa using h
  -- `ϑ j` is independent of everything else
  have h1 : Indep 𝓝 ((𝓚 ⊔ ⨆ i, 𝓐 i) ⊔ 𝓣) P :=
    (Kallenberg.Internal.FunctionalConvergence.indep_sup_left_of_indep_sup hWm hTm (hϑm j)
      (indep_of_indep_of_le_right hϑi.symm (sup_le hTϑ hNϑ)) hTN).symm
  have h2 : CondIndepField 𝓞 (𝓐 j) 𝓣 P :=
    condIndepField_of_indep_sup (h𝓐 j) hOm hTm (indep_of_indep_of_le_left (indep_of_indep_of_le_right hϑi (sup_le hOW hAW)) hTϑ)
  have h3 : CondIndepField (𝓤 j) (𝓐 j) (𝓞 ⊔ 𝓣) P :=
    (condIndepField_sup_iff hOm hTm hUm (h𝓐 j)).2 ⟨hci j, by rwa [sup_eq_right.2 hUO]⟩
  have hRm : 𝓞 ⊔ 𝓣 ≤ m := sup_le hOm hTm
  have h4 : CondIndepField (𝓤 j ⊔ 𝓐 j) (𝓞 ⊔ 𝓣) 𝓝 P := by
    refine condIndepField_of_indep_sup hRm (sup_le hUm (h𝓐 j)) (hϑm j) (indep_of_indep_of_le_right h1 ?_)
    exact sup_le (sup_le ((hUO.trans hOW).trans le_sup_left) (hAW.trans le_sup_left)) (sup_le_sup_right hOW _)
  have h5 : CondIndepField (𝓤 j) (𝓞 ⊔ 𝓣) (𝓐 j ⊔ 𝓝) P :=
    (condIndepField_sup_iff (h𝓐 j) (hϑm j) hUm hRm).2 ⟨Kallenberg.Internal.Conditioning.condIndepField_comm.1 h3, h4⟩
  have h6 := (condIndepField_iff_sup_right hRm hUm (sup_le (h𝓐 j) (hϑm j))).1 h5
  have hle : MeasurableSpace.comap (ζ j) inferInstance ≤ 𝓤 j ⊔ (𝓐 j ⊔ 𝓝) :=
    (hζm j).comap_le.trans (sup_le (sup_le (le_sup_left.trans le_sup_right) le_sup_left) (le_sup_right.trans le_sup_right))
  have h7 : CondIndepField (𝓤 j) (𝓞 ⊔ 𝓣) (MeasurableSpace.comap (ζ j) inferInstance) P := fun A B hA hB ↦ h6 A B hA (hle B hB)
  exact indep_of_indep_of_le_right
    (indep_sup_of_condIndepField hRm hUm (hle.trans (sup_le hUm (sup_le (h𝓐 j) (hϑm j)))) h7 (hζi j)) le_sup_right

/-- Step for [kallenberg2021], Lemma 28.8, the independence of the randomized variables. Let
`𝓤 j ≤ 𝓚`, and let `𝓐 j` be conditionally independent of `𝓚` and of the other `𝓐 i` given `𝓤 j`. Let
`ϑ` be a uniform family independent of all these σ-fields, and `ζ j` a function of `𝓐 j`, `𝓤 j` and
`ϑ j` that is uniform and independent of `𝓤 j`. Then `ζ` is a uniform family independent of `𝓚`. -/
theorem isUniformFamily_and_indep_of_condIndepField {𝓚 : MeasurableSpace Ω} {𝓤 𝓐 : ι → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ϑ ζ : ι → Ω → I} (h𝓚 : 𝓚 ≤ m) (h𝓤 : ∀ j, 𝓤 j ≤ 𝓚) (h𝓐 : ∀ j, 𝓐 j ≤ m)
    (hci : ∀ j, CondIndepField (𝓤 j) (𝓐 j) ((⨆ (i : ι) (_ : i ≠ j), 𝓐 i) ⊔ 𝓚) P)
    (hϑ : IsUniformFamily ϑ P) (hϑi : Indep (⨆ j, MeasurableSpace.comap (ϑ j) inferInstance) (𝓚 ⊔ ⨆ j, 𝓐 j) P)
    (hζm : ∀ j, Measurable[𝓐 j ⊔ 𝓤 j ⊔ MeasurableSpace.comap (ϑ j) inferInstance] (ζ j))
    (hζ : ∀ j, HasLaw (ζ j) volume P)
    (hζi : ∀ j, Indep (MeasurableSpace.comap (ζ j) inferInstance) (𝓤 j) P) :
    IsUniformFamily ζ P ∧ Indep (⨆ j, MeasurableSpace.comap (ζ j) inferInstance) 𝓚 P := by
  classical
  have hle (j : ι) : 𝓐 j ⊔ 𝓤 j ⊔ MeasurableSpace.comap (ϑ j) inferInstance ≤ m :=
    sup_le (sup_le (h𝓐 j) ((h𝓤 j).trans h𝓚)) (hϑ.measurable j).comap_le
  have hζm' (j : ι) : Measurable (ζ j) := (hζm j).mono (hle j) le_rfl
  have key (K : Set Ω) (hK : MeasurableSet[𝓚] K) (s : Finset ι) (A : ι → Set Ω)
      (hA : ∀ i ∈ s, MeasurableSet[MeasurableSpace.comap (ζ i) inferInstance] (A i)) :
      P (K ∩ ⋂ i ∈ s, A i) = P K * ∏ i ∈ s, P (A i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have hind := indep_comap_of_condIndepField h𝓚 h𝓤 h𝓐 hci hϑ hϑi hζm hζi j
      have hrest : MeasurableSet[((⨆ (i : ι) (_ : i ≠ j), 𝓐 i) ⊔ 𝓚) ⊔
          ⨆ (i : ι) (_ : i ≠ j), MeasurableSpace.comap (ϑ i) inferInstance] (K ∩ ⋂ i ∈ s, A i) := by
        refine MeasurableSet.inter ((le_sup_right.trans le_sup_left : 𝓚 ≤ _) K hK) ?_
        refine Finset.measurableSet_biInter _ fun i hi ↦ ?_
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        refine ((hζm i).comap_le.trans (sup_le (sup_le ?_ ?_) ?_)) _ (hA i (Finset.mem_insert_of_mem hi))
        · exact ((le_iSup₂_of_le (f := fun i (_ : i ≠ j) ↦ 𝓐 i) i hij le_rfl).trans le_sup_left).trans le_sup_left
        · exact ((h𝓤 i).trans le_sup_right).trans le_sup_left
        · exact le_trans (le_iSup₂_of_le (f := fun i (_ : i ≠ j) ↦ MeasurableSpace.comap (ϑ i) inferInstance) i hij le_rfl) le_sup_right
      rw [Finset.set_biInter_insert, Set.inter_left_comm, (Indep_iff _ _ _).1 hind _ _ (hA j (Finset.mem_insert_self j s)) hrest,
        ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi), Finset.prod_insert hj, mul_left_comm]
  refine ⟨⟨hζm', hζ, ?_⟩, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s B hB
    simpa using key Set.univ MeasurableSet.univ s (fun i ↦ ζ i ⁻¹' B i) fun i hi ↦ ⟨B i, hB i hi, rfl⟩
  · have hgen := generateFrom_piiUnionInter_measurableSet (fun j ↦ MeasurableSpace.comap (ζ j) inferInstance) Set.univ
    simp only [Set.mem_univ, iSup_pos] at hgen
    refine IndepSets.indep (iSup_le fun j ↦ (hζm' j).comap_le) h𝓚
      (isPiSystem_piiUnionInter _ (fun j ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (MeasurableSpace.comap (ζ j) inferInstance))
        Set.univ) (@MeasurableSpace.isPiSystem_measurableSet Ω 𝓚) hgen.symm (@MeasurableSpace.generateFrom_measurableSet Ω 𝓚).symm ?_
    rw [IndepSets_iff]
    rintro _ K ⟨s, -, A, hA, rfl⟩ hK
    have h0 := key Set.univ MeasurableSet.univ s A hA
    rw [Set.univ_inter, measure_univ, one_mul] at h0
    rw [Set.inter_comm, key K hK s A hA, h0, mul_comm]

end Randomized

/-! ### The simultaneous coding -/

section Coding

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S T : Type*} [MeasurableSpace S]
  [MeasurableSpace T]

/-- A form of [kallenberg2021], Lemma 28.8, for any index set: let the pairs `(ξ j, η j)` have the
same law, and let `ξ j` be conditionally independent of all the other variables given `η j`. There
are measurable functions `f` and `g`, the same for all the indices, such that, for a uniform family
`ϑ` independent of `(ξ, η)`, the variables `ζ j = g (ξ j, η j, ϑ j)` form a uniform family
independent of `η`, and `ξ j = f (η j, ζ j)` almost surely. The functions depend only on the law of
`(ξ, η)`: they work for every realization `(ξ', η')` of it. -/
theorem exists_measurable_isUniformFamily_of_condIndepField {ι : Type*} [Nonempty ι] [StandardBorelSpace S] {ξ : ι → Ω → S} {η : ι → Ω → T}
    (hξ : ∀ j, Measurable (ξ j)) (hη : ∀ j, Measurable (η j))
    (hid : ∀ i j, IdentDistrib (fun ω ↦ (ξ i ω, η i ω)) (fun ω ↦ (ξ j ω, η j ω)) P P)
    (hci : ∀ j, CondIndepField (MeasurableSpace.comap (η j) inferInstance) (MeasurableSpace.comap (ξ j) inferInstance)
      ((⨆ (i : ι) (_ : i ≠ j), MeasurableSpace.comap (ξ i) inferInstance) ⊔ ⨆ i : ι, MeasurableSpace.comap (η i) inferInstance) P) :
    ∃ (f : T × I → S) (g : S × T × I → I), Measurable f ∧ Measurable g ∧
      ∀ {Ω' : Type w} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ' : ι → Ω' → S} {η' : ι → Ω' → T}
        {ϑ : ι → Ω' → I}, (∀ j, Measurable (ξ' j)) → (∀ j, Measurable (η' j)) →
        IdentDistrib (fun ω ↦ (fun j ↦ ξ' j ω, fun j ↦ η' j ω)) (fun ω ↦ (fun j ↦ ξ j ω, fun j ↦ η j ω)) P' P →
        IsUniformFamily ϑ P' → IndepFun (fun ω j ↦ ϑ j ω) (fun ω ↦ (fun j ↦ ξ' j ω, fun j ↦ η' j ω)) P' →
          IsUniformFamily (fun j ω ↦ g (ξ' j ω, η' j ω, ϑ j ω)) P' ∧
            IndepFun (fun ω j ↦ g (ξ' j ω, η' j ω, ϑ j ω)) (fun ω j ↦ η' j ω) P' ∧
            ∀ j, ∀ᵐ ω ∂P', ξ' j ω = f (η' j ω, g (ξ' j ω, η' j ω, ϑ j ω)) := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  obtain ⟨f, g, hf, hg, hlaw, hae⟩ := exists_measurable_coding_pair (P := P) (hξ j₀) (hη j₀)
  refine ⟨f, g, hf, hg, ?_⟩
  intro Ω' _ P' _ ξ' η' ϑ hξ' hη' hL hϑ hind
  have hpair (j : ι) : P'.map (fun ω ↦ (ξ' j ω, η' j ω)) = P.map fun ω ↦ (ξ j₀ ω, η j₀ ω) :=
    ((hL.comp (u := fun x : (ι → S) × (ι → T) ↦ (x.1 j, x.2 j)) (by fun_prop)).trans (hid j j₀)).map_eq
  have hW (j : ι) : Measurable fun ω ↦ ((ξ' j ω, η' j ω), ϑ j ω) := ((hξ' j).prodMk (hη' j)).prodMk (hϑ.measurable j)
  have hWlaw (j : ι) : P'.map (fun ω ↦ ((ξ' j ω, η' j ω), ϑ j ω)) =
      (P.map fun ω ↦ (ξ j₀ ω, η j₀ ω)).prod (volume : Measure I) := by
    have h1 : IndepFun (fun ω ↦ (ξ' j ω, η' j ω)) (ϑ j) P' :=
      (hind.comp (φ := fun x : ι → I ↦ x j) (ψ := fun x : (ι → S) × (ι → T) ↦ (x.1 j, x.2 j)) (by fun_prop) (by fun_prop)).symm
    rw [(indepFun_iff_map_prod_eq_prod_map_map ((hξ' j).prodMk (hη' j)).aemeasurable (hϑ.measurable j).aemeasurable).1 h1,
      hpair j, (hϑ.hasLaw j).map_eq]
  have hζ (j : ι) : Measurable fun ω ↦ g (ξ' j ω, η' j ω, ϑ j ω) := hg.comp ((hξ' j).prodMk ((hη' j).prodMk (hϑ.measurable j)))
  -- the law of `(η' j, ζ j)`
  have hηζ (j : ι) : P'.map (fun ω ↦ (η' j ω, g (ξ' j ω, η' j ω, ϑ j ω))) = (P.map (η j₀)).prod (volume : Measure I) := by
    have hG : Measurable fun q : (S × T) × I ↦ (q.1.2, g (q.1.1, q.1.2, q.2)) := by fun_prop
    rw [← hlaw, ← hWlaw j, Measure.map_map hG (hW j)]
    rfl
  have hζlaw (j : ι) : P'.map (fun ω ↦ g (ξ' j ω, η' j ω, ϑ j ω)) = volume := by
    have h1 := congrArg (Measure.map Prod.snd) (hηζ j)
    rw [Measure.map_map measurable_snd ((hη' j).prodMk (hζ j)), measurePreserving_snd.map_eq] at h1
    exact h1
  have hηlaw (j : ι) : P'.map (η' j) = P.map (η j₀) := by
    have h1 := congrArg (Measure.map Prod.fst) (hηζ j)
    rw [Measure.map_map measurable_fst ((hη' j).prodMk (hζ j)), measurePreserving_fst.map_eq] at h1
    exact h1
  have hζη (j : ι) : IndepFun (η' j) (fun ω ↦ g (ξ' j ω, η' j ω, ϑ j ω)) P' := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hη' j).aemeasurable (hζ j).aemeasurable, hηζ, hηlaw, hζlaw]
  -- the conditional independence depends only on the law
  have hci' (j : ι) : CondIndepField (MeasurableSpace.comap (η' j) inferInstance) (MeasurableSpace.comap (ξ' j) inferInstance)
      ((⨆ (i : ι) (_ : i ≠ j), MeasurableSpace.comap (ξ' i) inferInstance) ⊔ ⨆ i : ι, MeasurableSpace.comap (η' i) inferInstance)
      P' := by
    have hz : MeasurableSpace.comap (fun ω ↦ (fun i : {i // i ≠ j} ↦ ξ i ω, fun i ↦ η i ω)) Prod.instMeasurableSpace = _ :=
      MeasurableSpace.comap_prodMk (fun ω (i : {i // i ≠ j}) ↦ ξ i ω) (fun ω i ↦ η i ω)
    have hz' : MeasurableSpace.comap (fun ω ↦ (fun i : {i // i ≠ j} ↦ ξ' i ω, fun i ↦ η' i ω)) Prod.instMeasurableSpace = _ :=
      MeasurableSpace.comap_prodMk (fun ω (i : {i // i ≠ j}) ↦ ξ' i ω) (fun ω i ↦ η' i ω)
    rw [comap_pi_subtype_eq_iSup ξ, MeasurableSpace.comap_process_pi η] at hz
    rw [comap_pi_subtype_eq_iSup ξ', MeasurableSpace.comap_process_pi η'] at hz'
    have hc := hci j
    rw [← hz] at hc
    rw [← hz']
    refine (condIndepField_iff_of_identDistrib (hξ' j) (hη' j) ?_ (hξ j) (hη j) ?_ ?_).2 hc
    · exact (Measurable.of_eval fun i : {i // i ≠ j} ↦ hξ' i).prodMk (.of_eval hη')
    · exact (Measurable.of_eval fun i : {i // i ≠ j} ↦ hξ i).prodMk (.of_eval hη)
    · exact hL.comp (u := fun x : (ι → S) × (ι → T) ↦ (x.1 j, x.2 j, (fun i : {i // i ≠ j} ↦ x.1 i, x.2))) (by fun_prop)
  have hB := isUniformFamily_and_indep_of_condIndepField (P := P') (𝓚 := ⨆ i, MeasurableSpace.comap (η' i) inferInstance)
    (𝓤 := fun j ↦ MeasurableSpace.comap (η' j) inferInstance) (𝓐 := fun j ↦ MeasurableSpace.comap (ξ' j) inferInstance) (ϑ := ϑ)
    (ζ := fun j ω ↦ g (ξ' j ω, η' j ω, ϑ j ω)) (iSup_le fun i ↦ (hη' i).comap_le)
    (fun j ↦ le_iSup (fun i ↦ MeasurableSpace.comap (η' i) inferInstance) j) (fun j ↦ (hξ' j).comap_le) hci' hϑ ?_ ?_
    (fun j ↦ ⟨(hζ j).aemeasurable, hζlaw j⟩) (fun j ↦ ((IndepFun_iff_Indep _ _ _).1 (hζη j)).symm)
  · refine ⟨hB.1, ?_, fun j ↦ ?_⟩
    · rw [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi fun j ω ↦ g (ξ' j ω, η' j ω, ϑ j ω), MeasurableSpace.comap_process_pi η']
      exact hB.2
    · have h1 := hae
      rw [← hWlaw j] at h1
      exact ae_of_ae_map (hW j).aemeasurable h1
  · have h1 := (IndepFun_iff_Indep _ _ _).1 hind
    have h2 : MeasurableSpace.comap (fun ω ↦ (fun j ↦ ξ' j ω, fun j ↦ η' j ω)) Prod.instMeasurableSpace = _ :=
      MeasurableSpace.comap_prodMk (fun ω j ↦ ξ' j ω) (fun ω j ↦ η' j ω)
    rw [h2, MeasurableSpace.comap_process_pi ϑ, MeasurableSpace.comap_process_pi ξ', MeasurableSpace.comap_process_pi η', sup_comm] at h1
    exact h1
  · intro j
    refine hg.comp (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
    · exact (comap_measurable (ξ' j)).mono (le_sup_left.trans le_sup_left) le_rfl
    · exact (comap_measurable (η' j)).mono (le_sup_right.trans le_sup_left) le_rfl
    · exact (comap_measurable (ϑ j)).mono le_sup_right le_rfl

end Coding

end Kallenberg.Internal.Exchangeability
