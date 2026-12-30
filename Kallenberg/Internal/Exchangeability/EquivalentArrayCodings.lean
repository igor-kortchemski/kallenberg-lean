/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.CodingFunctionEquivalence
public import Kallenberg.Internal.Exchangeability.FiniteSetArrayCoding
public import Kallenberg.Internal.Exchangeability.ArrayCodingExtension
public import Kallenberg.Internal.Exchangeability.IndependentContractableArrays
public import Kallenberg.Internal.Exchangeability.ExchangeableSetCoding
public import Kallenberg.Internal.Exchangeability.RotatableConditionalIndependence
public import Kallenberg.Internal.Exchangeability.RotatableUniformFamilies

/-! # Auxiliary results: Coding functions which give the same array in law

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ContractableArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

-- The unit interval.
local notation "I" => unitInterval

universe u v w

namespace Kallenberg.Internal.Exchangeability

/-- A fiberwise uniform function of independent lower and top inputs is uniform and independent of
the lower inputs. -/
private lemma hasLaw_and_indepFun_apply_fiberwise {Ω A E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace A] [MeasurableSpace E] {P : Measure Ω} {ν : Measure E} [IsProbabilityMeasure ν]
    {z : Ω → E} {w : Ω → A} (hz : HasLaw z ν P) (hw : Measurable w) (hzw : IndepFun z w P)
    {H : A × E → unitInterval} (hH : IsFiberwiseMeasurePreserving H ν volume) :
    HasLaw (fun ω ↦ H (w ω, z ω)) volume P ∧ IndepFun (fun ω ↦ H (w ω, z ω)) w P := by
  let μ : Measure A := P.map w
  have hP : IsProbabilityMeasure P := hz.isProbabilityMeasure
  have : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hwlaw : HasLaw w μ P := hasLaw_map hw.aemeasurable
  have hwz : HasLaw (fun ω ↦ (w ω, z ω)) (μ.prod ν) P := hzw.symm.hasLaw_prod hwlaw hz
  have hmap : HasLaw (fun ω ↦ (w ω, H (w ω, z ω))) (μ.prod volume) P :=
    (measurePreserving_prodMk_of_isFiberwiseMeasurePreserving hH μ).hasLaw.comp hwz
  have hout : HasLaw (fun ω ↦ H (w ω, z ω)) volume P := by
    have h := (measurePreserving_snd (μ := μ) (ν := (volume : Measure unitInterval))).hasLaw.comp hmap
    simpa [Function.comp_def] using h
  refine ⟨hout, (indepFun_iff_hasLaw_prodMk_prod hout hwlaw).2 ?_⟩
  have hswap : HasLaw (fun ω ↦ (H (w ω, z ω), w ω)) (volume.prod μ) P := by
    have hs : MeasurePreserving Prod.swap (μ.prod volume) (volume.prod μ) :=
      Measure.measurePreserving_swap (μ := μ) (ν := (volume : Measure unitInterval))
    exact hs.hasLaw.comp hmap
  simpa [Function.comp_def] using hswap
/-- Independence of a fiberwise output from its lower inputs identifies almost every fiber law. -/
private lemma ae_map_section_eq_of_indepFun {Ω A E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace A] [MeasurableSpace E] {P : Measure Ω} {ν : Measure E} [IsProbabilityMeasure ν]
    {z : Ω → E} {w : Ω → A} (hz : HasLaw z ν P) (hzm : Measurable z) (hw : Measurable w)
    (hzw : IndepFun z w P) {H : A × E → unitInterval} (hHm : Measurable H)
    (hout : HasLaw (fun ω ↦ H (w ω, z ω)) volume P)
    (hind : IndepFun (fun ω ↦ H (w ω, z ω)) w P) :
    ∀ᵐ a ∂P.map w, ν.map (fun b ↦ H (a, b)) = volume := by
  let μ : Measure A := P.map w
  have hP : IsProbabilityMeasure P := hz.isProbabilityMeasure
  have : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hwlaw : HasLaw w μ P := hasLaw_map hw.aemeasurable
  obtain ⟨κ, hκ, hκeq, hcomp⟩ := exists_kernel_map_section hHm ν
  have : IsMarkovKernel κ := hκ
  have hwz : HasLaw (fun ω ↦ (w ω, z ω)) (μ.prod ν) P := hzw.symm.hasLaw_prod hwlaw hz
  have hjoint : μ ⊗ₘ κ = μ.prod volume := by
    rw [hcomp μ inferInstance]
    calc
      (μ.prod ν).map (fun p ↦ (p.1, H p)) = P.map (fun ω ↦ (w ω, H (w ω, z ω))) := by
        rw [← hwz.map_eq]
        simpa [Function.comp_def] using
          (Measure.map_map (measurable_fst.prodMk hHm) (hw.prodMk hzm) (μ := P))
      _ = μ.prod volume := by rw [(hind.symm.hasLaw_prod hwlaw hout).map_eq]
  have hae : (⇑κ : A → Measure unitInterval) =ᵐ[μ] ⇑(Kernel.const A (volume : Measure unitInterval)) := by
    apply Kernel.ae_eq_of_compProd_eq (κ := κ) (η := Kernel.const A (volume : Measure unitInterval))
    rw [hjoint, Measure.compProd_const]
  filter_upwards [hae] with a ha
  exact (hκeq a).symm.trans ha
/-- The root function associated with a coding family. -/
private def rootSection {E : Type*} (a : CodingFamily E unitInterval) : E → unitInterval :=
  fun x ↦ a 0 (fun _ ↦ x)
/-- The vertex function associated with a coding family. -/
private def vertexSection {E : Type*} (a : CodingFamily E unitInterval) : E × E → unitInterval :=
  fun p ↦ a 1 (fun A ↦ if A = ∅ then p.1 else p.2)
/-- The edge function associated with a coding family. -/
private def edgeSection {E : Type*} (a : CodingFamily E unitInterval) : (E × E × E) × E → unitInterval :=
  fun p ↦ a 2 (fun A ↦ if A = ∅ then p.1.1 else if A = {0} then p.1.2.1 else
    if A = {1} then p.1.2.2 else p.2)

private lemma measurable_rootSection {E : Type*} [MeasurableSpace E] {a : CodingFamily E unitInterval}
    (ha : ∀ n, Measurable (a n)) : Measurable (rootSection a) := by
  exact (ha 0).comp (Measurable.of_eval fun _ ↦ measurable_id)

private lemma measurable_vertexSection {E : Type*} [MeasurableSpace E] {a : CodingFamily E unitInterval}
    (ha : ∀ n, Measurable (a n)) : Measurable (vertexSection a) := by
  apply (ha 1).comp
  exact Measurable.of_eval fun A ↦ by
    by_cases hA : A = ∅ <;> simp [hA, measurable_fst, measurable_snd]

private lemma measurable_edgeSection {E : Type*} [MeasurableSpace E] {a : CodingFamily E unitInterval}
    (ha : ∀ n, Measurable (a n)) : Measurable (edgeSection a) := by
  apply (ha 2).comp
  exact Measurable.of_eval fun A ↦ by
    split_ifs <;> fun_prop

private lemma rootSection_codedArray {E : Type*} (a : CodingFamily E unitInterval)
    (x : SetIndex ℕ (2 : ℕ) → E) :
    a.codedArray x SetIndex.empty = rootSection a (x SetIndex.empty) := by
  rw [codedArray_empty]
  rfl

private lemma vertexSection_codedArray {E : Type*} (a : CodingFamily E unitInterval)
    (x : SetIndex ℕ (2 : ℕ) → E) (i : ℕ) :
    a.codedArray x (SetIndex.single i) = vertexSection a (x SetIndex.empty, x (SetIndex.single i)) := by
  rw [codedArray_single]
  rfl

private lemma edgeSection_codedArray_of_lt {E : Type*} (a : CodingFamily E unitInterval)
    (x : SetIndex ℕ (2 : ℕ) → E) {i j : ℕ} (hij : i < j) :
    a.codedArray x (SetIndex.pair i j) =
      edgeSection a ((x SetIndex.empty, x (SetIndex.single i), x (SetIndex.single j)), x (SetIndex.pair i j)) := by
  rw [codedArray_pair a x hij]
  rfl

private lemma edgeSection_swap_of_isSymmetric {E : Type*} {a : CodingFamily E unitInterval}
    (ha : a.IsSymmetric) (e x y z : E) :
    edgeSection a ((e, x, y), z) = edgeSection a ((e, y, x), z) := by
  let q : Finset (Fin 2) → E := fun A ↦ if A = ∅ then e else if A = {0} then x else if A = {1} then y else z
  have h := ha 2 (Equiv.swap (0 : Fin 2) 1) q
  calc
    edgeSection a ((e, x, y), z) = a 2 q := rfl
    _ = a 2 (fun A ↦ q (A.map (Equiv.swap (0 : Fin 2) 1).toEmbedding)) := h.symm
    _ = edgeSection a ((e, y, x), z) := by
      apply congrArg (a 2)
      funext A
      have hA : A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {0, 1} := by revert A; decide
      rcases hA with rfl | rfl | rfl | rfl
      · simp [q]
      · simp [q]
      · simp [q]
      · have hm : ({0, 1} : Finset (Fin 2)).map (Equiv.swap (0 : Fin 2) 1).toEmbedding = {0, 1} := by
          decide
        rw [hm]
        have h01 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
        simp [q, h01]

private lemma comap_prodMk_three {Ω E : Type*} [MeasurableSpace E]
    (x y z : Ω → E) : MeasurableSpace.comap (fun ω ↦ (x ω, y ω, z ω)) inferInstance =
      MeasurableSpace.comap x inferInstance ⊔ (MeasurableSpace.comap y inferInstance ⊔
        MeasurableSpace.comap z inferInstance) := by
  change @MeasurableSpace.comap Ω (E × (E × E)) (fun ω ↦ (x ω, y ω, z ω))
    (MeasurableSpace.prod inferInstance inferInstance) = _
  rw [MeasurableSpace.comap_prodMk]
  congr 1
  exact MeasurableSpace.comap_prodMk y z
/-- An independent array with a common one-dimensional law is contractable on sets. -/
private lemma isContractableOnSets_of_commonLaw {Ω E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {ν : Measure E} {ξ : SetIndex ℕ (2 : ℕ) → Ω → E}
    (hξm : ∀ J, Measurable (ξ J)) (hξlaw : ∀ J, HasLaw (ξ J) ν P) (hind : iIndepFun ξ P) :
    IsContractableOnSets ξ P := by
  intro n
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  have hmapped (r : Fin n ↪o ℕ) :
      HasLaw (fun ω (J : SetIndex (Fin n) (2 : ℕ)) ↦ ξ (J.map r.toEmbedding) ω)
        (Measure.infinitePi fun _ ↦ ν) P := by
    have hi : iIndepFun (fun (J : SetIndex (Fin n) (2 : ℕ)) ω ↦ ξ (J.map r.toEmbedding) ω) P :=
      hind.precomp fun J K h ↦ Subtype.ext (Finset.map_injective r.toEmbedding (congrArg Subtype.val h))
    exact hi.hasLaw_infinitePi (fun J ↦ hξlaw _) (measurable_pi_iff.2 fun J ↦ hξm _).aemeasurable
  exact (hmapped p).identDistrib (hmapped q)
/-- The root, vertex, and edge sections of a coding family producing a U-array have the required
fiber laws. -/
private lemma sections_of_isUniformFamily_codedArray {Ω E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {ν : Measure E} [IsProbabilityMeasure ν]
    {ξ : SetIndex ℕ (2 : ℕ) → Ω → E} (hξm : ∀ J, Measurable (ξ J))
    (hξlaw : ∀ J, HasLaw (ξ J) ν P) (hind : iIndepFun ξ P)
    (hcon : IsContractableOnSets ξ P) {a : CodingFamily E unitInterval} (ha : ∀ n, Measurable (a n))
    (hη : IsUniformFamily (fun (J : SetIndex ℕ (2 : ℕ)) ω ↦ a.codedArray (fun K ↦ ξ K ω) J) P) :
    MeasurePreserving (rootSection a) ν volume ∧
      (∀ᵐ x ∂ν, ν.map (fun y ↦ vertexSection a (x, y)) = volume) ∧
        ∀ᵐ w ∂ν.prod (ν.prod ν), ν.map (fun z ↦ edgeSection a (w, z)) = volume := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let η : SetIndex ℕ (2 : ℕ) → Ω → unitInterval :=
    fun J ω ↦ a.codedArray (fun K ↦ ξ K ω) J
  have hlevel (k : ℕ) (hk : k ≤ 2) :=
    (iIndepFun_codedArray_iff_indep hξm hind hcon ha).2 hη.iIndepFun k hk
  have hrootlaw : HasLaw (fun ω ↦ rootSection a (ξ SetIndex.empty ω)) volume P := by
    simpa only [η, rootSection_codedArray] using hη.hasLaw SetIndex.empty
  have hroot : MeasurePreserving (rootSection a) ν volume := by
    refine ⟨measurable_rootSection ha, ?_⟩
    rw [← (hξlaw SetIndex.empty).map_eq, Measure.map_map (measurable_rootSection ha) (hξm _)]
    exact hrootlaw.map_eq
  have hvertex : ∀ᵐ x ∂ν, ν.map (fun y ↦ vertexSection a (x, y)) = volume := by
    have hzw : IndepFun (ξ (SetIndex.single 0)) (ξ SetIndex.empty) P :=
      hind.indepFun (by simp [SetIndex.single, SetIndex.empty])
    have hout : HasLaw (fun ω ↦ vertexSection a (ξ SetIndex.empty ω, ξ (SetIndex.single 0) ω)) volume P := by
      simpa only [η, vertexSection_codedArray] using hη.hasLaw (SetIndex.single 0)
    have houtind : IndepFun (fun ω ↦ vertexSection a (ξ SetIndex.empty ω, ξ (SetIndex.single 0) ω))
        (ξ SetIndex.empty) P := by
      have heq : (fun ω ↦ vertexSection a (ξ SetIndex.empty ω, ξ (SetIndex.single 0) ω)) =
          η (SetIndex.single 0) := by
        funext ω
        simpa only [η] using (vertexSection_codedArray a (fun K ↦ ξ K ω) 0).symm
      rw [IndepFun_iff_Indep, heq]
      apply indep_of_indep_of_le (hlevel 1 (by decide))
      · exact le_iSup₂_of_le (SetIndex.single 0) (by simp [SetIndex.single]) le_rfl
      · exact le_iSup₂_of_le SetIndex.empty (by simp [SetIndex.empty]) le_rfl
    have hae := ae_map_section_eq_of_indepFun (hξlaw _) (hξm _) (hξm _) hzw
      (measurable_vertexSection ha) hout houtind
    rw [(hξlaw SetIndex.empty).map_eq] at hae
    exact hae
  refine ⟨hroot, hvertex, ?_⟩
  let z : Ω → E := ξ (SetIndex.pair 0 1)
  let w : Ω → E × E × E := fun ω ↦ (ξ SetIndex.empty ω, (ξ (SetIndex.single 0) ω, ξ (SetIndex.single 1) ω))
  have hpair01 : (SetIndex.pair 0 1 : SetIndex ℕ (2 : ℕ)).1.card = 2 := by
    simp [SetIndex.pair]
  have hout : HasLaw (fun ω ↦ edgeSection a (w ω, z ω)) volume P := by
    simpa only [η, w, z, edgeSection_codedArray_of_lt a _ (Nat.zero_lt_succ 0)] using
      hη.hasLaw (SetIndex.pair 0 1)
  have houtind : IndepFun (fun ω ↦ edgeSection a (w ω, z ω)) w P := by
    have heq : (fun ω ↦ edgeSection a (w ω, z ω)) = η (SetIndex.pair 0 1) := by
      funext ω
      simpa only [w, z, η] using (edgeSection_codedArray_of_lt a (fun K ↦ ξ K ω) (Nat.zero_lt_succ 0)).symm
    rw [IndepFun_iff_Indep, heq]
    apply indep_of_indep_of_le (hlevel 2 le_rfl)
    · exact le_iSup₂_of_le (SetIndex.pair 0 1) hpair01 le_rfl
    · rw [comap_prodMk_three]
      refine sup_le (le_iSup₂_of_le SetIndex.empty (by simp [SetIndex.empty]) le_rfl) ?_
      refine sup_le (le_iSup₂_of_le (SetIndex.single 0) (by simp [SetIndex.single]) le_rfl) ?_
      exact le_iSup₂_of_le (SetIndex.single 1) (by simp [SetIndex.single]) le_rfl
  have hzw : IndepFun z w P := by
    have hσ : Indep (MeasurableSpace.comap z inferInstance)
        (⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : K ≠ SetIndex.pair 0 1),
          MeasurableSpace.comap (ξ K) inferInstance) P := by
      have h := indep_iSup_of_disjoint (m := fun K ↦ MeasurableSpace.comap (ξ K) inferInstance)
        (fun K ↦ (hξm K).comap_le) hind.iIndep (S := ({SetIndex.pair 0 1} : Set (SetIndex ℕ (2 : ℕ))))
        (T := {K | K ≠ SetIndex.pair 0 1}) (Set.disjoint_left.2 fun K hK hK' ↦ hK' (by simpa using hK))
      simpa [z] using h
    rw [IndepFun_iff_Indep]
    apply indep_of_indep_of_le_right hσ
    rw [comap_prodMk_three]
    have hne (K : SetIndex ℕ (2 : ℕ)) (hK : K.1.card ≠ 2) : K ≠ SetIndex.pair 0 1 := by
      intro h
      apply hK
      rw [h]
      exact hpair01
    refine sup_le (le_iSup₂_of_le SetIndex.empty (hne _ (by simp [SetIndex.empty])) le_rfl) ?_
    refine sup_le (le_iSup₂_of_le (SetIndex.single 0) (hne _ (by simp [SetIndex.single])) le_rfl) ?_
    exact le_iSup₂_of_le (SetIndex.single 1) (hne _ (by simp [SetIndex.single])) le_rfl
  have hw : HasLaw w (ν.prod (ν.prod ν)) P := by
    have hs : IndepFun (fun ω ↦ (ξ (SetIndex.single 0) ω, ξ (SetIndex.single 1) ω))
        (ξ SetIndex.empty) P := hind.indepFun_prodMk hξm _ _ _ (by simp [SetIndex.single, SetIndex.empty])
        (by simp [SetIndex.single, SetIndex.empty])
    exact hs.symm.hasLaw_prod (hξlaw _) ((hind.indepFun (by simp [SetIndex.single])).hasLaw_prod
      (hξlaw _) (hξlaw _))
  have hae := ae_map_section_eq_of_indepFun (hξlaw _) (hξm _) (by fun_prop : Measurable w) hzw
    (measurable_edgeSection ha) hout houtind
  rw [hw.map_eq] at hae
  exact hae
/-- The coding family with prescribed root, vertex, and edge sections; all higher sections are zero.
-/
private def sectionsCoding {E : Type*} (t : E → unitInterval) (u : E × E → unitInterval)
    (v : (E × E × E) × E → unitInterval) : CodingFamily E unitInterval
  | 0, x => t (x ∅)
  | 1, x => u (x ∅, x {0})
  | 2, x => v ((x ∅, x {0}, x {1}), x {0, 1})
  | _ + 3, _ => 0

private lemma rootSection_sectionsCoding {E : Type*} (t : E → unitInterval) (u : E × E → unitInterval)
    (v : (E × E × E) × E → unitInterval) : rootSection (sectionsCoding t u v) = t := rfl

private lemma vertexSection_sectionsCoding {E : Type*} (t : E → unitInterval) (u : E × E → unitInterval)
    (v : (E × E × E) × E → unitInterval) : vertexSection (sectionsCoding t u v) = u := by
  funext p
  simp [vertexSection, sectionsCoding]

private lemma edgeSection_sectionsCoding {E : Type*} (t : E → unitInterval) (u : E × E → unitInterval)
    (v : (E × E × E) × E → unitInterval) : edgeSection (sectionsCoding t u v) = v := by
  funext p
  have h : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  simp [edgeSection, sectionsCoding, h]

private lemma measurable_sectionsCoding {E : Type*} [MeasurableSpace E] {t : E → unitInterval}
    {u : E × E → unitInterval} {v : (E × E × E) × E → unitInterval}
    (ht : Measurable t) (hu : Measurable u) (hv : Measurable v) :
    ∀ n, Measurable (sectionsCoding t u v n) := by
  intro n
  match n with
  | 0 => exact ht.comp (measurable_pi_apply ∅)
  | 1 => exact hu.comp ((measurable_pi_apply ∅).prodMk (measurable_pi_apply {0}))
  | 2 => exact hv.comp (((measurable_pi_apply ∅).prodMk ((measurable_pi_apply {0}).prodMk
      (measurable_pi_apply {1}))).prodMk (measurable_pi_apply {0, 1}))
  | _ + 3 => exact measurable_const

private lemma isSymmetric_sectionsCoding {E : Type*} {t : E → unitInterval} {u : E × E → unitInterval}
    {v : (E × E × E) × E → unitInterval} (hv : ∀ e x y z, v ((e, x, y), z) = v ((e, y, x), z)) :
    (sectionsCoding t u v).IsSymmetric := by
  intro n p x
  match n with
  | 0 =>
      have hp : p = Equiv.refl (Fin 0) := by revert p; decide
      subst p
      simp [sectionsCoding]
  | 1 =>
      have hp : p = Equiv.refl (Fin 1) := by revert p; decide
      subst p
      simp [sectionsCoding]
  | 2 =>
      have hp : p = Equiv.refl (Fin 2) ∨ p = Equiv.swap 0 1 := by revert p; decide
      rcases hp with rfl | rfl
      · simp [sectionsCoding]
      · change v ((x ((∅ : Finset (Fin 2)).map (Equiv.swap (0 : Fin 2) 1).toEmbedding),
            x (({0} : Finset (Fin 2)).map (Equiv.swap (0 : Fin 2) 1).toEmbedding),
            x (({1} : Finset (Fin 2)).map (Equiv.swap (0 : Fin 2) 1).toEmbedding)),
            x (({0, 1} : Finset (Fin 2)).map (Equiv.swap (0 : Fin 2) 1).toEmbedding)) = _
        have h0 : (∅ : Finset (Fin 2)).map (Equiv.swap (0 : Fin 2) 1).toEmbedding = ∅ := by decide
        have h1 : ({0} : Finset (Fin 2)).map (Equiv.swap (0 : Fin 2) 1).toEmbedding = {1} := by decide
        have h2 : ({1} : Finset (Fin 2)).map (Equiv.swap (0 : Fin 2) 1).toEmbedding = {0} := by decide
        have h3 : ({0, 1} : Finset (Fin 2)).map (Equiv.swap (0 : Fin 2) 1).toEmbedding = {0, 1} := by decide
        rw [h0, h1, h2, h3]
        exact hv _ _ _ _
  | _ + 3 => rfl
/-- Almost-everywhere fiber preservation can be made exact without destroying symmetry in the two
vertex inputs. -/
private lemma exists_symmetric_edge_correction {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [IsProbabilityMeasure ν] {a : CodingFamily E unitInterval} (ha : ∀ n, Measurable (a n))
    (has : a.IsSymmetric) {q : E → unitInterval} (hq : MeasurePreserving q ν volume)
    (h : ∀ᵐ w ∂ν.prod (ν.prod ν), ν.map (fun z ↦ edgeSection a (w, z)) = volume) :
    ∃ v : (E × E × E) × E → unitInterval, IsFiberwiseMeasurePreserving v ν volume ∧
      (∀ e x y z, v ((e, x, y), z) = v ((e, y, x), z)) ∧
        ∀ᵐ w ∂ν.prod (ν.prod ν), ∀ z, v (w, z) = edgeSection a (w, z) := by
  classical
  let μ : Measure (E × E × E) := ν.prod (ν.prod ν)
  let s : E × E × E → E × E × E := fun w ↦ (w.1, w.2.2, w.2.1)
  have hs : MeasurePreserving s μ μ := by
    have hprod := (MeasurePreserving.id ν).prod
      (Measure.measurePreserving_swap (μ := ν) (ν := ν))
    have heq : s = Prod.map id Prod.swap := by
      funext w
      rcases w with ⟨e, x, y⟩
      rfl
    rw [heq]
    exact hprod
  have hss (w : E × E × E) : s (s w) = w := by
    rcases w with ⟨e, x, y⟩
    rfl
  let bad : Set (E × E × E) := {w | ν.map (fun z ↦ edgeSection a (w, z)) ≠ volume}
  have hbad : μ bad = 0 := by
    exact (ae_iff.1 h)
  let M : Set (E × E × E) := toMeasurable μ bad
  let N : Set (E × E × E) := M ∪ s ⁻¹' M
  have hMmeas : MeasurableSet M := measurableSet_toMeasurable μ bad
  have hMnull : μ M = 0 := by simpa [M, measure_toMeasurable] using hbad
  have hNmeas : MeasurableSet N := hMmeas.union (hMmeas.preimage hs.measurable)
  have hNnull : μ N = 0 := by
    apply measure_union_null hMnull
    exact hs.quasiMeasurePreserving.preimage_null hMnull
  have hbadN : bad ⊆ N := fun w hw ↦ Or.inl (subset_toMeasurable μ bad hw)
  have hNs (w : E × E × E) : s w ∈ N ↔ w ∈ N := by
    simp only [N, Set.mem_union, Set.mem_preimage]
    constructor
    · rintro (hw | hw)
      · exact Or.inr hw
      · rw [hss] at hw
        exact Or.inl hw
    · rintro (hw | hw)
      · exact Or.inr hw
      · rw [hss]
        exact Or.inl hw
  let v : (E × E × E) × E → unitInterval := fun p ↦ if p.1 ∈ N then q p.2 else edgeSection a p
  have hvmeas : Measurable v := by
    exact Measurable.ite (hNmeas.preimage measurable_fst) (hq.measurable.comp measurable_snd) (measurable_edgeSection ha)
  have hvmap : ∀ w, ν.map (fun z ↦ v (w, z)) = volume := by
    intro w
    by_cases hw : w ∈ N
    · simpa [v, hw] using hq.map_eq
    · have hwbad : w ∉ bad := fun hbadw ↦ hw (hbadN hbadw)
      simp only [v, hw, ite_false]
      exact not_not.1 hwbad
  refine ⟨v, ⟨hvmeas, hvmap⟩, ?_, ?_⟩
  · intro e x y z
    by_cases hw : (e, x, y) ∈ N
    · have hwy : (e, y, x) ∈ N := by
        have := (hNs (e, x, y)).2 hw
        exact this
      simp [v, hw, hwy]
    · have hwy : (e, y, x) ∉ N := by
        intro hmem
        apply hw
        have hback := (hNs (e, y, x)).2 hmem
        exact hback
      simp only [v, hw, hwy, ite_false]
      exact edgeSection_swap_of_isSymmetric has e x y z
  · have hae : ∀ᵐ w ∂μ, w ∉ N := by
      rw [ae_iff]
      simpa using hNnull
    filter_upwards [hae] with w hw
    intro z
    simp [v, hw]

private lemma proper_subset_pair_cases {i j : ℕ} (hij : i ≠ j) {K : Finset ℕ}
    (hK : K ⊂ {i, j}) : K = ∅ ∨ K = {i} ∨ K = {j} := by
  have hcard : K.card < 2 := by
    have h := Finset.card_lt_card hK
    simpa [Finset.card_pair hij] using h
  have hc : K.card = 0 ∨ K.card = 1 := by omega
  rcases hc with h0 | h1
  · exact Or.inl (Finset.card_eq_zero.1 h0)
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 h1
    have hk : k ∈ ({i, j} : Finset ℕ) := hK.1 (Finset.mem_singleton_self k)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private lemma iSup_comap_proper_empty {Ω E : Type*} [MeasurableSpace E]
    (ξ : SetIndex ℕ (2 : ℕ) → Ω → E) :
    (⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : K.1 ⊂ (∅ : Finset ℕ)),
      MeasurableSpace.comap (ξ K) inferInstance) = ⊥ := by
  apply le_antisymm
  · exact iSup₂_le fun K hK ↦ (Finset.not_ssubset_empty K.1 hK).elim
  · exact bot_le

private lemma iSup_comap_proper_single {Ω E : Type*} [MeasurableSpace E]
    (ξ : SetIndex ℕ (2 : ℕ) → Ω → E) (i : ℕ) :
    (⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : K.1 ⊂ ({i} : Finset ℕ)),
      MeasurableSpace.comap (ξ K) inferInstance) = MeasurableSpace.comap (ξ SetIndex.empty) inferInstance := by
  apply le_antisymm
  · refine iSup₂_le fun K hK ↦ ?_
    have hKe : K = SetIndex.empty := Subtype.ext (Finset.ssubset_singleton_iff.1 hK)
    rw [hKe]
  · exact le_iSup₂_of_le SetIndex.empty (by simp [SetIndex.empty]) le_rfl

private lemma iSup_comap_proper_pair {Ω E : Type*} [MeasurableSpace E]
    (ξ : SetIndex ℕ (2 : ℕ) → Ω → E) {i j : ℕ} (hij : i ≠ j) :
    (⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : K.1 ⊂ ({i, j} : Finset ℕ)),
      MeasurableSpace.comap (ξ K) inferInstance) =
        MeasurableSpace.comap
          (fun ω ↦ (ξ SetIndex.empty ω, ξ (SetIndex.single i) ω, ξ (SetIndex.single j) ω)) inferInstance := by
  rw [comap_prodMk_three]
  apply le_antisymm
  · refine iSup₂_le fun K hK ↦ ?_
    rcases proper_subset_pair_cases hij hK with h0 | hi | hj
    · have hKe : K = SetIndex.empty := Subtype.ext h0
      rw [hKe]
      exact le_sup_left
    · have hKe : K = SetIndex.single i := Subtype.ext hi
      rw [hKe]
      exact le_sup_of_le_right le_sup_left
    · have hKe : K = SetIndex.single j := Subtype.ext hj
      rw [hKe]
      exact le_sup_of_le_right le_sup_right
  · refine sup_le (le_iSup₂_of_le SetIndex.empty (by simp [SetIndex.empty]) le_rfl) ?_
    refine sup_le (le_iSup₂_of_le (SetIndex.single i) (by
      refine Finset.ssubset_iff_subset_ne.2 ⟨by simp [SetIndex.single], ?_⟩
      intro h
      have hc := congrArg Finset.card h
      simp [SetIndex.single, Finset.card_pair hij] at hc) le_rfl) ?_
    exact le_iSup₂_of_le (SetIndex.single j) (by
      refine Finset.ssubset_iff_subset_ne.2 ⟨by simp [SetIndex.single], ?_⟩
      intro h
      have hc := congrArg Finset.card h
      simp [SetIndex.single, Finset.card_pair hij] at hc) le_rfl

private lemma indepFun_edge_inputs {Ω E : Type*} {m : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} {ξ : SetIndex ℕ (2 : ℕ) → Ω → E} (hξm : ∀ J, Measurable (ξ J))
    (hind : iIndepFun ξ P) {i j : ℕ} (hij : i ≠ j) :
    IndepFun (ξ (SetIndex.pair i j))
      (fun ω ↦ (ξ SetIndex.empty ω, ξ (SetIndex.single i) ω, ξ (SetIndex.single j) ω)) P := by
  have hσ : Indep (MeasurableSpace.comap (ξ (SetIndex.pair i j)) inferInstance)
      (⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : K ≠ SetIndex.pair i j),
        MeasurableSpace.comap (ξ K) inferInstance) P := by
    have h := indep_iSup_of_disjoint (m := fun K ↦ MeasurableSpace.comap (ξ K) inferInstance)
      (fun K ↦ (hξm K).comap_le) hind.iIndep (S := ({SetIndex.pair i j} : Set (SetIndex ℕ (2 : ℕ))))
      (T := {K | K ≠ SetIndex.pair i j}) (Set.disjoint_left.2 fun K hK hK' ↦ hK' (by simpa using hK))
    simpa using h
  rw [IndepFun_iff_Indep]
  apply indep_of_indep_of_le_right hσ
  rw [comap_prodMk_three]
  have hne (K : SetIndex ℕ (2 : ℕ)) (hK : K.1.card ≠ 2) : K ≠ SetIndex.pair i j := by
    intro h
    apply hK
    rw [h]
    simp [SetIndex.pair, Finset.card_pair hij]
  refine sup_le (le_iSup₂_of_le SetIndex.empty (hne _ (by simp [SetIndex.empty])) le_rfl) ?_
  refine sup_le (le_iSup₂_of_le (SetIndex.single i) (hne _ (by simp [SetIndex.single])) le_rfl) ?_
  exact le_iSup₂_of_le (SetIndex.single j) (hne _ (by simp [SetIndex.single])) le_rfl

private lemma hasLaw_edge_lower {Ω E : Type*} {m : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} {ν : Measure E} {ξ : SetIndex ℕ (2 : ℕ) → Ω → E}
    (hξm : ∀ J, Measurable (ξ J)) (hξlaw : ∀ J, HasLaw (ξ J) ν P) (hind : iIndepFun ξ P)
    {i j : ℕ} (hij : i ≠ j) :
    HasLaw (fun ω ↦ (ξ SetIndex.empty ω, ξ (SetIndex.single i) ω, ξ (SetIndex.single j) ω))
      (ν.prod (ν.prod ν)) P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hs : IndepFun (fun ω ↦ (ξ (SetIndex.single i) ω, ξ (SetIndex.single j) ω))
      (ξ SetIndex.empty) P := hind.indepFun_prodMk hξm _ _ _
      (by simp [SetIndex.single, SetIndex.empty]) (by simp [SetIndex.single, SetIndex.empty])
  exact hs.symm.hasLaw_prod (hξlaw _) ((hind.indepFun (by simp [SetIndex.single, hij])).hasLaw_prod
    (hξlaw _) (hξlaw _))
/-- Fiberwise measure preservation of the root, vertex, and edge sections makes a coded array
uniform. -/
private lemma isUniformFamily_codedArray_of_sections {Ω E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {ν : Measure E} [IsProbabilityMeasure ν]
    {ξ : SetIndex ℕ (2 : ℕ) → Ω → E} (hξm : ∀ J, Measurable (ξ J))
    (hξlaw : ∀ J, HasLaw (ξ J) ν P) (hind : iIndepFun ξ P)
    {a : CodingFamily E unitInterval} (ha : ∀ n, Measurable (a n))
    (hroot : MeasurePreserving (rootSection a) ν volume)
    (hvertex : IsFiberwiseMeasurePreserving (vertexSection a) ν volume)
    (hedge : IsFiberwiseMeasurePreserving (edgeSection a) ν volume) :
    IsUniformFamily (fun (J : SetIndex ℕ (2 : ℕ)) ω ↦ a.codedArray (fun K ↦ ξ K ω) J) P := by
  classical
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let η : SetIndex ℕ (2 : ℕ) → Ω → unitInterval := fun J ω ↦ a.codedArray (fun K ↦ ξ K ω) J
  have hrootCase : HasLaw (η SetIndex.empty) volume P ∧
      Indep (MeasurableSpace.comap (η SetIndex.empty) inferInstance)
        (⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : K.1 ⊂ (∅ : Finset ℕ)),
          MeasurableSpace.comap (ξ K) inferInstance) P := by
    have heq : (fun ω ↦ rootSection a (ξ SetIndex.empty ω)) = η SetIndex.empty := by
      funext ω
      simpa only [η] using (rootSection_codedArray a (fun K ↦ ξ K ω)).symm
    rw [← heq, iSup_comap_proper_empty]
    exact ⟨hroot.hasLaw.comp (hξlaw _), indep_bot_right _⟩
  have hvertexCase (i : ℕ) : HasLaw (η (SetIndex.single i)) volume P ∧
      Indep (MeasurableSpace.comap (η (SetIndex.single i)) inferInstance)
        (⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : K.1 ⊂ ({i} : Finset ℕ)),
          MeasurableSpace.comap (ξ K) inferInstance) P := by
    have hzw : IndepFun (ξ (SetIndex.single i)) (ξ SetIndex.empty) P :=
      hind.indepFun (by simp [SetIndex.single, SetIndex.empty])
    have hb := hasLaw_and_indepFun_apply_fiberwise (hξlaw (SetIndex.single i)) (hξm SetIndex.empty) hzw hvertex
    have heq : (fun ω ↦ vertexSection a (ξ SetIndex.empty ω, ξ (SetIndex.single i) ω)) =
        η (SetIndex.single i) := by
      funext ω
      simpa only [η] using (vertexSection_codedArray a (fun K ↦ ξ K ω) i).symm
    rw [← heq, iSup_comap_proper_single]
    exact ⟨hb.1, (IndepFun_iff_Indep _ _ _).1 hb.2⟩
  have hedgeCase {i j : ℕ} (hij : i < j) : HasLaw (η (SetIndex.pair i j)) volume P ∧
      Indep (MeasurableSpace.comap (η (SetIndex.pair i j)) inferInstance)
        (⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : K.1 ⊂ ({i, j} : Finset ℕ)),
          MeasurableSpace.comap (ξ K) inferInstance) P := by
    let w : Ω → E × E × E := fun ω ↦ (ξ SetIndex.empty ω, ξ (SetIndex.single i) ω, ξ (SetIndex.single j) ω)
    let z : Ω → E := ξ (SetIndex.pair i j)
    have hb := hasLaw_and_indepFun_apply_fiberwise (hξlaw (SetIndex.pair i j))
      (by fun_prop : Measurable w) (indepFun_edge_inputs hξm hind hij.ne) hedge
    have heq : (fun ω ↦ edgeSection a (w ω, z ω)) = η (SetIndex.pair i j) := by
      funext ω
      simpa only [w, z, η] using (edgeSection_codedArray_of_lt a (fun K ↦ ξ K ω) hij).symm
    rw [← heq, iSup_comap_proper_pair ξ hij.ne]
    exact ⟨hb.1, (IndepFun_iff_Indep _ _ _).1 hb.2⟩
  have hlevel (J : SetIndex ℕ (2 : ℕ)) : HasLaw (η J) volume P ∧
      Indep (MeasurableSpace.comap (η J) inferInstance)
        (⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : K.1 ⊂ J.1),
          MeasurableSpace.comap (ξ K) inferInstance) P := by
    have hcard : J.1.card ≤ 2 := Nat.cast_le.1 J.2
    have hc : J.1.card = 0 ∨ J.1.card = 1 ∨ J.1.card = 2 := by omega
    rcases hc with h0 | h1 | h2
    · have hJ : J = SetIndex.empty := Subtype.ext (Finset.card_eq_zero.1 h0)
      rw [hJ]
      exact hrootCase
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
      have hJ : J = SetIndex.single i := Subtype.ext hi
      rw [hJ]
      exact hvertexCase i
    · obtain ⟨i, j, hij, hfin⟩ := Finset.card_eq_two.1 h2
      have hJ : J = SetIndex.pair i j := Subtype.ext hfin
      rw [hJ]
      rcases lt_or_gt_of_ne hij with hijlt | hjilt
      · exact hedgeCase hijlt
      · have hcomm : SetIndex.pair i j = SetIndex.pair j i := Subtype.ext (Finset.pair_comm i j)
        rw [hcomm]
        exact hedgeCase hjilt
  let D : SetIndex ℕ (2 : ℕ) → Finset (SetIndex ℕ (2 : ℕ)) :=
    fun J ↦ J.1.ssubsets.subtype fun K ↦ (K.card : ℕ∞) ≤ (2 : ℕ∞)
  have hD (J K : SetIndex ℕ (2 : ℕ)) : K ∈ D J ↔ K.1 ⊂ J.1 := by simp [D]
  have hmeas (J : SetIndex ℕ (2 : ℕ)) : Measurable[⨆ K ∈ insert J (D J), MeasurableSpace.comap (ξ K) inferInstance]
      (η J) := by
    unfold η CodingFamily.codedArray
    refine (ha _).comp ?_
    refine @Measurable.of_eval _ _ _ (_) _ _ fun A ↦ ?_
    let K : SetIndex ℕ (2 : ℕ) := ⟨A.map J.toTupleIndex.toEmbedding,
      le_trans (by simpa using Finset.card_le_univ A) J.toTupleIndex.length_le⟩
    have hKJ : K.1 ⊆ J.1 := fun i hi ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.orderEmbOfFin_mem J.1 rfl j
    have hmem : K ∈ insert J (D J) := by
      rw [Finset.mem_insert, hD]
      exact (eq_or_ssubset_of_subset hKJ).imp_left Subtype.ext
    exact (comap_measurable (ξ K)).mono (le_iSup₂_of_le K hmem le_rfl) le_rfl
  have hpeel := indep_faceStructured_of_iIndepFun (η := η) (rank := fun J : SetIndex ℕ (2 : ℕ) ↦ J.1.card)
    (D := D) hξm hind (fun J K hK ↦ Finset.card_lt_card ((hD J K).1 hK)) hmeas (fun J ↦ by
      rw [show (⨆ K ∈ D J, MeasurableSpace.comap (ξ K) inferInstance) =
        ⨆ (K : SetIndex ℕ (2 : ℕ)) (_ : K.1 ⊂ J.1), MeasurableSpace.comap (ξ K) inferInstance by
          simp only [hD]]
      exact (hlevel J).2)
  refine ⟨fun J ↦ (measurable_codedArray ha J).comp (measurable_pi_iff.2 hξm), fun J ↦ (hlevel J).1, hpeel.2.2⟩
/-- The array of pairs formed from two jointly uniform arrays has the product law with fiber `λ²`.
-/
private lemma hasLaw_pairedFamily_of_isUniformFamily {Ω ι : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ ξ' : ι → Ω → unitInterval} (hU : IsUniformFamily (Sum.elim ξ ξ') P) :
    HasLaw (fun ω (J : ι) ↦ (ξ J ω, ξ' J ω))
      (Measure.infinitePi fun _ : ι ↦ (volume : Measure unitInterval).prod volume) P := by
  let e : ι × Bool → ι ⊕ ι := fun q ↦ if q.2 then Sum.inr q.1 else Sum.inl q.1
  have he : Function.Injective e := by
    rintro ⟨o, b⟩ ⟨o', b'⟩ h
    cases b <;> cases b' <;> simp_all [e]
  let X : ι × Bool → Ω → unitInterval := fun q ↦ Sum.elim ξ ξ' (e q)
  have hX : IsUniformFamily X P := ⟨fun q ↦ hU.measurable _, fun q ↦ hU.hasLaw _, hU.iIndepFun.precomp he⟩
  have h1 := (isUniformFamily_iff_hasLaw_infinitePi hX.measurable).1 hX
  have h2 : MeasurePreserving (MeasurableEquiv.curry ι Bool unitInterval)
      (Measure.infinitePi fun _ : ι × Bool ↦ (volume : Measure unitInterval))
      (Measure.infinitePi fun _ : ι ↦ Measure.infinitePi fun _ : Bool ↦ (volume : Measure unitInterval)) :=
    ⟨MeasurableEquiv.measurable _, Measure.infinitePi_map_curry fun _ _ ↦ (volume : Measure unitInterval)⟩
  have hp : Measurable fun x : Bool → unitInterval ↦ (x false, x true) := by fun_prop
  have h3 : MeasurePreserving (fun (x : ι → Bool → unitInterval) o ↦ (x o false, x o true))
      (Measure.infinitePi fun _ : ι ↦ Measure.infinitePi fun _ : Bool ↦ (volume : Measure unitInterval))
      (Measure.infinitePi fun _ : ι ↦ (volume : Measure unitInterval).prod volume) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.infinitePi_map_pi (μ := fun _ : ι ↦ Measure.infinitePi fun _ : Bool ↦ (volume : Measure unitInterval))
      (f := fun _ (x : Bool → unitInterval) ↦ (x false, x true)) fun _ ↦ hp]
    congr 1
    funext _
    exact Measure.infinitePi_map_eval_prod (P := fun _ : Bool ↦ (volume : Measure unitInterval)) (by simp)
  exact (h3.comp h2).hasLaw.comp h1
/-- The entries of the paired array are independent and have law `λ²`. -/
private lemma iIndepFun_pairedFamily_of_isUniformFamily {Ω ι : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ ξ' : ι → Ω → unitInterval} (hU : IsUniformFamily (Sum.elim ξ ξ') P) :
    iIndepFun (fun (J : ι) ω ↦ (ξ J ω, ξ' J ω)) P := by
  have : IsProbabilityMeasure P := hU.iIndepFun.isProbabilityMeasure
  have hlaw (J : ι) : HasLaw (fun ω ↦ (ξ J ω, ξ' J ω)) ((volume : Measure unitInterval).prod volume) P := by
    have hi : IndepFun (ξ J) (ξ' J) P := hU.iIndepFun.indepFun (Sum.inl_ne_inr (a := J))
    exact hi.hasLaw_prod (hU.hasLaw (Sum.inl J)) (hU.hasLaw (Sum.inr J))
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi hlaw ((measurable_pi_iff.2 fun J ↦
    (hU.measurable (Sum.inl J)).prodMk (hU.measurable (Sum.inr J))).aemeasurable)).2
      (hasLaw_pairedFamily_of_isUniformFamily hU)

private lemma sectionsCoding_codedArray_empty {E : Type*} (t : E → unitInterval) (u : E × E → unitInterval)
    (v : (E × E × E) × E → unitInterval) (x : SetIndex ℕ (2 : ℕ) → E) :
    (sectionsCoding t u v).codedArray x SetIndex.empty = t (x SetIndex.empty) := by
  rw [rootSection_codedArray, rootSection_sectionsCoding]

private lemma sectionsCoding_codedArray_single {E : Type*} (t : E → unitInterval) (u : E × E → unitInterval)
    (v : (E × E × E) × E → unitInterval) (x : SetIndex ℕ (2 : ℕ) → E) (i : ℕ) :
    (sectionsCoding t u v).codedArray x (SetIndex.single i) = u (x SetIndex.empty, x (SetIndex.single i)) := by
  rw [vertexSection_codedArray, vertexSection_sectionsCoding]

private lemma sectionsCoding_codedArray_pair {E : Type*} (t : E → unitInterval) (u : E × E → unitInterval)
    {v : (E × E × E) × E → unitInterval} (hv : ∀ e x y z, v ((e, x, y), z) = v ((e, y, x), z))
    (x : SetIndex ℕ (2 : ℕ) → E) {i j : ℕ} (hij : i ≠ j) :
    (sectionsCoding t u v).codedArray x (SetIndex.pair i j) =
      v ((x SetIndex.empty, x (SetIndex.single i), x (SetIndex.single j)), x (SetIndex.pair i j)) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [edgeSection_codedArray_of_lt _ _ h, edgeSection_sectionsCoding]
  · have hcomm : SetIndex.pair i j = SetIndex.pair j i := Subtype.ext (Finset.pair_comm i j)
    calc
      (sectionsCoding t u v).codedArray x (SetIndex.pair i j) =
          (sectionsCoding t u v).codedArray x (SetIndex.pair j i) := congrArg _ hcomm
      _ = v ((x SetIndex.empty, x (SetIndex.single j), x (SetIndex.single i)), x (SetIndex.pair j i)) := by
        rw [edgeSection_codedArray_of_lt _ _ h, edgeSection_sectionsCoding]
      _ = v ((x SetIndex.empty, x (SetIndex.single i), x (SetIndex.single j)), x (SetIndex.pair j i)) := hv _ _ _ _
      _ = v ((x SetIndex.empty, x (SetIndex.single i), x (SetIndex.single j)), x (SetIndex.pair i j)) := by rw [hcomm]
/-- Ordered pairs of distinct natural numbers. -/
private abbrev OffDiag := {t : ℕ × ℕ // t.1 ≠ t.2}
/-- The value of a four-argument coding function on an array of sets of size at most two. -/
private def offDiagCode {S : Type*} (f : unitInterval × unitInterval × unitInterval × unitInterval → S)
    (x : SetIndex ℕ (2 : ℕ) → unitInterval) (t : OffDiag) : S :=
  f (x SetIndex.empty, x (SetIndex.single t.1.1), x (SetIndex.single t.1.2), x (SetIndex.pair t.1.1 t.1.2))

private lemma measurable_offDiagCode {S : Type*} [MeasurableSpace S]
    {f : unitInterval × unitInterval × unitInterval × unitInterval → S} (hf : Measurable f) :
    Measurable fun (x : SetIndex ℕ (2 : ℕ) → unitInterval) (t : OffDiag) ↦ offDiagCode f x t := by
  rw [measurable_pi_iff]
  intro t
  exact hf.comp (((measurable_pi_apply SetIndex.empty).prodMk
    ((measurable_pi_apply (SetIndex.single t.1.1)).prodMk
      ((measurable_pi_apply (SetIndex.single t.1.2)).prodMk
        (measurable_pi_apply (SetIndex.pair t.1.1 t.1.2))))))
/-- Off-diagonal arrays coded by the same function have the same law on every two U-arrays. -/
private lemma identDistrib_offDiagCode_of_isUniformFamily {Ω Ω' S : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} [MeasurableSpace S]
    {P : Measure Ω} {P' : Measure Ω'} {ξ : SetIndex ℕ (2 : ℕ) → Ω → unitInterval}
    {η : SetIndex ℕ (2 : ℕ) → Ω' → unitInterval} (hξ : IsUniformFamily ξ P) (hη : IsUniformFamily η P')
    {f : unitInterval × unitInterval × unitInterval × unitInterval → S} (hf : Measurable f) :
    IdentDistrib (fun ω t ↦ offDiagCode f (fun J ↦ ξ J ω) t)
      (fun ω t ↦ offDiagCode f (fun J ↦ η J ω) t) P P' := by
  have hξlaw := (isUniformFamily_iff_hasLaw_infinitePi hξ.measurable).1 hξ
  have hηlaw := (isUniformFamily_iff_hasLaw_infinitePi hη.measurable).1 hη
  exact hξlaw.identDistrib hηlaw |>.comp (measurable_offDiagCode hf)
/-- The action of a permutation on ordered pairs of distinct indices. -/
private def offDiagPerm (p : Equiv.Perm ℕ) : OffDiag ≃ OffDiag where
  toFun t := ⟨(p t.1.1, p t.1.2), fun h ↦ t.2 (p.injective h)⟩
  invFun t := ⟨(p.symm t.1.1, p.symm t.1.2), fun h ↦ t.2 (p.symm.injective h)⟩
  left_inv t := by ext <;> simp
  right_inv t := by ext <;> simp

private lemma permEquiv_empty (p : Equiv.Perm ℕ) :
    SetIndex.permEquiv p (SetIndex.empty : SetIndex ℕ (2 : ℕ)) = SetIndex.empty := by
  apply Subtype.ext
  simp [SetIndex.permEquiv, SetIndex.equivMap, SetIndex.map, SetIndex.empty]

private lemma permEquiv_single (p : Equiv.Perm ℕ) (i : ℕ) :
    SetIndex.permEquiv p (SetIndex.single i) = SetIndex.single (p i) := by
  apply Subtype.ext
  simp [SetIndex.permEquiv, SetIndex.equivMap, SetIndex.map, SetIndex.single]

private lemma permEquiv_pair (p : Equiv.Perm ℕ) (i j : ℕ) :
    SetIndex.permEquiv p (SetIndex.pair i j) = SetIndex.pair (p i) (p j) := by
  apply Subtype.ext
  simp [SetIndex.permEquiv, SetIndex.equivMap, SetIndex.map, SetIndex.pair, Finset.map_insert]

private lemma offDiagCode_perm {S : Type*} (f : unitInterval × unitInterval × unitInterval × unitInterval → S)
    (p : Equiv.Perm ℕ) (x : SetIndex ℕ (2 : ℕ) → unitInterval) (t : OffDiag) :
    offDiagCode f (fun J ↦ x (SetIndex.permEquiv p J)) t = offDiagCode f x (offDiagPerm p t) := by
  simp only [offDiagCode, permEquiv_empty, permEquiv_single, permEquiv_pair]
  rfl
/-- Two U-arrays have the same law as whole families. -/
private lemma identDistrib_family_of_isUniformFamily {Ω Ω' : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    {ξ : SetIndex ℕ (2 : ℕ) → Ω → unitInterval} {η : SetIndex ℕ (2 : ℕ) → Ω' → unitInterval}
    (hξ : IsUniformFamily ξ P) (hη : IsUniformFamily η P') :
    IdentDistrib (fun ω J ↦ ξ J ω) (fun ω J ↦ η J ω) P P' :=
  ((isUniformFamily_iff_hasLaw_infinitePi hξ.measurable).1 hξ).identDistrib
    ((isUniformFamily_iff_hasLaw_infinitePi hη.measurable).1 hη)
/-- Conditional independence of two U-arrays given their common off-diagonal output makes their pair
exchangeable. -/
private lemma isExchangeableOnSets_pair_of_condIndep {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] {P : Measure Ω} {x y : SetIndex ℕ (2 : ℕ) → Ω → unitInterval}
    (hx : IsUniformFamily x P) (hy : IsUniformFamily y P)
    {f g : unitInterval × unitInterval × unitInterval × unitInterval → S} (hf : Measurable f) (hg : Measurable g)
    {A : OffDiag → Ω → S} (hAm : ∀ t, Measurable (A t))
    (hAF : ∀ᵐ ω ∂P, ∀ t, A t ω = offDiagCode f (fun J ↦ x J ω) t)
    (hAG : ∀ᵐ ω ∂P, ∀ t, A t ω = offDiagCode g (fun J ↦ y J ω) t)
    (hcond : CondIndepField (MeasurableSpace.comap (fun ω t ↦ A t ω) inferInstance)
      (MeasurableSpace.comap (fun ω J ↦ y J ω) inferInstance)
      (MeasurableSpace.comap (fun ω J ↦ x J ω) inferInstance) P) :
    IsExchangeableOnSets (fun J ω ↦ (y J ω, x J ω)) P := by
  have : IsProbabilityMeasure P := hx.iIndepFun.isProbabilityMeasure
  have hperm (p : Equiv.Perm ℕ) : IdentDistrib
      (fun ω ↦ (fun J ↦ y (SetIndex.permEquiv p J) ω, fun J ↦ x (SetIndex.permEquiv p J) ω))
      (fun ω ↦ (fun J ↦ y J ω, fun J ↦ x J ω)) P P := by
    have hpy : IsUniformFamily (fun (J : SetIndex ℕ (2 : ℕ)) ω ↦ y (SetIndex.permEquiv p J) ω) P :=
      ⟨fun J ↦ hy.measurable _, fun J ↦ hy.hasLaw _, hy.iIndepFun.precomp (SetIndex.permEquiv p).injective⟩
    have hpx : IsUniformFamily (fun (J : SetIndex ℕ (2 : ℕ)) ω ↦ x (SetIndex.permEquiv p J) ω) P :=
      ⟨fun J ↦ hx.measurable _, fun J ↦ hx.hasLaw _, hx.iIndepFun.precomp (SetIndex.permEquiv p).injective⟩
    have hxy0 := (identDistrib_family_of_isUniformFamily hpy hy).comp
      (measurable_id.prodMk (measurable_offDiagCode hg))
    have hyz0 := (identDistrib_family_of_isUniformFamily hpx hx).comp
      ((measurable_offDiagCode hf).prodMk measurable_id)
    have hxy0' : IdentDistrib
        (fun ω ↦ (fun J ↦ y (SetIndex.permEquiv p J) ω,
          fun t ↦ offDiagCode g (fun J ↦ y J ω) (offDiagPerm p t)))
        (fun ω ↦ (fun J ↦ y J ω, fun t ↦ offDiagCode g (fun J ↦ y J ω) t)) P P := by
      convert hxy0 using 1
      funext ω
      apply Prod.ext
      · rfl
      · funext t
        exact (offDiagCode_perm g p (fun J ↦ y J ω) t).symm
      · rfl
    have hyz0' : IdentDistrib
        (fun ω ↦ (fun t ↦ offDiagCode f (fun J ↦ x J ω) (offDiagPerm p t),
          fun J ↦ x (SetIndex.permEquiv p J) ω))
        (fun ω ↦ (fun t ↦ offDiagCode f (fun J ↦ x J ω) t, fun J ↦ x J ω)) P P := by
      convert hyz0 using 1
      funext ω
      apply Prod.ext
      · funext t
        exact (offDiagCode_perm f p (fun J ↦ x J ω) t).symm
      · rfl
      · rfl
    have hxy : IdentDistrib
        (fun ω ↦ (fun J ↦ y (SetIndex.permEquiv p J) ω, fun t ↦ A (offDiagPerm p t) ω))
        (fun ω ↦ (fun J ↦ y J ω, fun t ↦ A t ω)) P P := by
      refine (IdentDistrib.of_ae_eq (hxy0'.aemeasurable_fst.congr (by
          filter_upwards [hAG] with ω hω
          apply Prod.ext
          · rfl
          · funext t
            exact (hω (offDiagPerm p t)).symm)) ?_).trans
        (hxy0'.trans (IdentDistrib.of_ae_eq hxy0'.aemeasurable_snd ?_))
      · filter_upwards [hAG] with ω hω
        apply Prod.ext
        · rfl
        · funext t
          exact hω (offDiagPerm p t)
      · filter_upwards [hAG] with ω hω
        apply Prod.ext
        · rfl
        · funext t
          exact (hω t).symm
    have hyz : IdentDistrib
        (fun ω ↦ (fun t ↦ A (offDiagPerm p t) ω, fun J ↦ x (SetIndex.permEquiv p J) ω))
        (fun ω ↦ (fun t ↦ A t ω, fun J ↦ x J ω)) P P := by
      refine (IdentDistrib.of_ae_eq (hyz0'.aemeasurable_fst.congr (by
          filter_upwards [hAF] with ω hω
          apply Prod.ext
          · funext t
            exact (hω (offDiagPerm p t)).symm
          · rfl)) ?_).trans
        (hyz0'.trans (IdentDistrib.of_ae_eq hyz0'.aemeasurable_snd ?_))
      · filter_upwards [hAF] with ω hω
        apply Prod.ext
        · funext t
          exact hω (offDiagPerm p t)
        · rfl
      · filter_upwards [hAF] with ω hω
        apply Prod.ext
        · funext t
          exact (hω t).symm
        · rfl
    have htriple := identDistrib_comp_equiv_of_condIndepField hy.measurable hAm hx.measurable hcond
      (SetIndex.permEquiv p) (offDiagPerm p) (SetIndex.permEquiv p) hxy hyz
    exact htriple.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  have hp := hperm p
  have hq := hperm q
  have hpq := hp.trans hq.symm
  have hpq' := hpq.comp (MeasurableEquiv.arrowProdEquivProdArrow unitInterval unitInterval
    (SetIndex ℕ (2 : ℕ))).symm.measurable
  convert hpq' using 1 <;> rfl
/-- Two equally distributed off-diagonal arrays have a joint symmetric coding by two U-arrays. -/
private lemma exists_symmetric_coded_pair_of_identDistrib {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace.CountablySeparated S] {P : Measure Ω}
    {ξ : SetIndex ℕ (2 : ℕ) → Ω → unitInterval} (hξ : IsUniformFamily ξ P)
    {f g : unitInterval × unitInterval × unitInterval × unitInterval → S} (hf : Measurable f) (hg : Measurable g)
    (hident : IdentDistrib (fun ω t ↦ offDiagCode f (fun J ↦ ξ J ω) t)
      (fun ω t ↦ offDiagCode g (fun J ↦ ξ J ω) t) P P) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (x y : SetIndex ℕ (2 : ℕ) → Ω' → unitInterval) (a b : CodingFamily unitInterval unitInterval)
      (ϑ : SetIndex ℕ (2 : ℕ) → Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ IsUniformFamily x P' ∧ IsUniformFamily y P' ∧ IsUniformFamily ϑ P' ∧
        (∀ n, Measurable (a n)) ∧ (∀ n, Measurable (b n)) ∧ a.IsSymmetric ∧ b.IsSymmetric ∧
        (∀ J, ∀ᵐ ω ∂P', x J ω = b.codedArray (fun K ↦ ϑ K ω) J) ∧
        (∀ J, ∀ᵐ ω ∂P', y J ω = a.codedArray (fun K ↦ ϑ K ω) J) ∧
        ∀ t, ∀ᵐ ω ∂P', offDiagCode f (fun J ↦ x J ω) t = offDiagCode g (fun J ↦ y J ω) t := by
  let μ : Measure (SetIndex ℕ (2 : ℕ) → unitInterval) := Measure.infinitePi fun _ ↦ (volume : Measure unitInterval)
  let x₀ : SetIndex ℕ (2 : ℕ) → (SetIndex ℕ (2 : ℕ) → unitInterval) → unitInterval := fun J x ↦ x J
  have hx₀ : IsUniformFamily x₀ μ := by
    apply (isUniformFamily_iff_hasLaw_infinitePi (fun J ↦ measurable_pi_apply J)).2
    exact ⟨measurable_id.aemeasurable, Measure.map_id⟩
  let F : (SetIndex ℕ (2 : ℕ) → unitInterval) → OffDiag → S := fun x t ↦ offDiagCode f x t
  let G : (SetIndex ℕ (2 : ℕ) → unitInterval) → OffDiag → S := fun x t ↦ offDiagCode g x t
  have hFm : Measurable F := measurable_offDiagCode hf
  have hGm : Measurable G := measurable_offDiagCode hg
  have hFξ : IdentDistrib (fun ω t ↦ offDiagCode f (fun J ↦ ξ J ω) t) F P μ :=
    identDistrib_offDiagCode_of_isUniformFamily hξ hx₀ hf
  have hGξ : IdentDistrib (fun ω t ↦ offDiagCode g (fun J ↦ ξ J ω) t) G P μ :=
    identDistrib_offDiagCode_of_isUniformFamily hξ hx₀ hg
  have hFG : IdentDistrib F G μ μ := hFξ.symm.trans (hident.trans hGξ)
  obtain ⟨Ω₁, m₁, P₁, π, y₁, hP₁, hπ, hsurj, hy₁m, hpair, hcond⟩ :=
    Internal.Conditioning.exists_extension_transfer (P := μ) (P₀ := μ) (ξ := G) (η := id)
      (ξ' := F) (ζ := id) hGm measurable_id hFm measurable_id hFG
  let x₁ : SetIndex ℕ (2 : ℕ) → Ω₁ → unitInterval := fun J ω ↦ π ω J
  let y : SetIndex ℕ (2 : ℕ) → Ω₁ → unitInterval := fun J ω ↦ y₁ ω J
  have hx₁ : IsUniformFamily x₁ P₁ := isUniformFamily_comp_measurePreserving hπ hx₀
  have hy : IsUniformFamily y P₁ := by
    have hyi : IdentDistrib y₁ id P₁ μ := by
      convert hpair.comp measurable_snd using 1 <;> rfl
    have hx₀law := (isUniformFamily_iff_hasLaw_infinitePi hx₀.measurable).1 hx₀
    have hylaw : HasLaw y₁ μ P₁ := hyi.symm.hasLaw hx₀law
    exact (isUniformFamily_iff_hasLaw_infinitePi (fun J ↦ (measurable_pi_apply J).comp hy₁m)).2 hylaw
  obtain ⟨j, hjm, hji⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated S
  let j' : (OffDiag → S) → OffDiag × ℕ → Bool := fun z q ↦ j (z q.1) q.2
  have hjm' : Measurable j' := by
    rw [measurable_pi_iff]
    intro q
    exact (measurable_pi_apply q.2).comp (hjm.comp (measurable_pi_apply q.1))
  have hji' : Function.Injective j' := by
    intro z w h
    funext t
    apply hji
    funext n
    exact congrFun h (t, n)
  have hD : MeasurableSet {q : (OffDiag → S) × (SetIndex ℕ (2 : ℕ) → unitInterval) |
      j' (q.1) = j' (G q.2)} := measurableSet_eq_fun (hjm'.comp measurable_fst) (hjm'.comp (hGm.comp measurable_snd))
  have hFGae : ∀ᵐ ω ∂P₁, F (π ω) = G (y₁ ω) := by
    have hsource : Measurable fun ω : Ω₁ ↦ (F (π ω), y₁ ω) :=
      (hFm.comp hπ.measurable).prodMk hy₁m
    have htarget : Measurable fun x : SetIndex ℕ (2 : ℕ) → unitInterval ↦ (G x, x) := hGm.prodMk measurable_id
    have htargetae : ∀ᵐ q ∂μ.map (fun x ↦ (G x, x)), j' q.1 = j' (G q.2) :=
      (ae_map_iff htarget.aemeasurable hD).2 (ae_of_all _ fun _ ↦ rfl)
    have hpair' : IdentDistrib (fun ω ↦ (F (π ω), y₁ ω)) (fun x ↦ (G x, x)) P₁ μ := by
      convert hpair using 1 ; rfl
    rw [← hpair'.map_eq, ae_map_iff hsource.aemeasurable hD] at htargetae
    filter_upwards [htargetae] with ω hω
    exact hji' hω
  let A : OffDiag → Ω₁ → S := fun t ω ↦ F (π ω) t
  have hAm : ∀ t, Measurable (A t) := fun t ↦ (measurable_pi_apply t).comp (hFm.comp hπ.measurable)
  have hAG : ∀ᵐ ω ∂P₁, ∀ t, A t ω = offDiagCode g (fun J ↦ y J ω) t := by
    filter_upwards [hFGae] with ω hω
    intro t
    exact congrFun hω t
  have hEx : IsExchangeableOnSets (fun J ω ↦ (y J ω, x₁ J ω)) P₁ :=
    isExchangeableOnSets_pair_of_condIndep hx₁ hy hf hg hAm (ae_of_all _ fun _ _ ↦ rfl) hAG hcond
  obtain ⟨Ω₂, m₂, P₂, π₂, c, ϑ, hP₂, hπ₂, hsurj₂, hcm, hcs, hϑ, hrep⟩ :=
    (isExchangeableOnSets_iff_exists_extension_isSymmetric_coding
      (fun J ↦ (hy.measurable J).prodMk (hx₁.measurable J))).1 hEx
  let x : SetIndex ℕ (2 : ℕ) → Ω₂ → unitInterval := fun J ω ↦ x₁ J (π₂ ω)
  let y₂ : SetIndex ℕ (2 : ℕ) → Ω₂ → unitInterval := fun J ω ↦ y J (π₂ ω)
  let a : CodingFamily unitInterval unitInterval := fun n z ↦ (c n z).1
  let b : CodingFamily unitInterval unitInterval := fun n z ↦ (c n z).2
  have ham : ∀ n, Measurable (a n) := fun n ↦ measurable_fst.comp (hcm n)
  have hbm : ∀ n, Measurable (b n) := fun n ↦ measurable_snd.comp (hcm n)
  have has : a.IsSymmetric := by
    intro n p z
    exact congrArg Prod.fst (hcs n p z)
  have hbs : b.IsSymmetric := by
    intro n p z
    exact congrArg Prod.snd (hcs n p z)
  have hx : IsUniformFamily x P₂ := isUniformFamily_comp_measurePreserving hπ₂ hx₁
  have hy₂ : IsUniformFamily y₂ P₂ := isUniformFamily_comp_measurePreserving hπ₂ hy
  have hrepall : ∀ᵐ ω ∂P₂, ∀ J, (y₂ J ω, x J ω) = c.codedArray (fun K ↦ ϑ K ω) J := by
    exact ae_all_iff.2 hrep
  have hxrep : ∀ J, ∀ᵐ ω ∂P₂, x J ω = b.codedArray (fun K ↦ ϑ K ω) J := by
    intro J
    filter_upwards [hrepall] with ω hω
    exact congrArg Prod.snd (hω J)
  have hyrep : ∀ J, ∀ᵐ ω ∂P₂, y₂ J ω = a.codedArray (fun K ↦ ϑ K ω) J := by
    intro J
    filter_upwards [hrepall] with ω hω
    exact congrArg Prod.fst (hω J)
  refine ⟨Ω₂, m₂, P₂, x, y₂, a, b, ϑ, hP₂, hx, hy₂, hϑ, ham, hbm, has, hbs, hxrep, hyrep, ?_⟩
  intro t
  have hFG₂ := hπ₂.quasiMeasurePreserving.ae hFGae
  filter_upwards [hFG₂] with ω hω
  exact congrFun hω t
/-- A family almost surely equal to a U-array is itself a U-array, provided it is measurable. -/
private lemma isUniformFamily_congr_of_ae {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ η : ι → Ω → unitInterval} (hξ : IsUniformFamily ξ P) (hηm : ∀ i, Measurable (η i))
    (h : ∀ i, ξ i =ᵐ[P] η i) : IsUniformFamily η P :=
  ⟨hηm, fun i ↦ (hξ.hasLaw i).congr (h i).symm, iIndepFun.congr h hξ.iIndepFun⟩

private lemma edgeSection_codedArray_of_ne {E : Type*} {a : CodingFamily E unitInterval}
    (ha : a.IsSymmetric) (x : SetIndex ℕ (2 : ℕ) → E) {i j : ℕ} (hij : i ≠ j) :
    a.codedArray x (SetIndex.pair i j) =
      edgeSection a ((x SetIndex.empty, x (SetIndex.single i), x (SetIndex.single j)), x (SetIndex.pair i j)) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact edgeSection_codedArray_of_lt a x h
  · have hcomm : SetIndex.pair i j = SetIndex.pair j i := Subtype.ext (Finset.pair_comm i j)
    calc
      a.codedArray x (SetIndex.pair i j) = a.codedArray x (SetIndex.pair j i) := congrArg _ hcomm
      _ = edgeSection a ((x SetIndex.empty, x (SetIndex.single j), x (SetIndex.single i)),
          x (SetIndex.pair j i)) := edgeSection_codedArray_of_lt a x h
      _ = edgeSection a ((x SetIndex.empty, x (SetIndex.single i), x (SetIndex.single j)),
          x (SetIndex.pair j i)) := edgeSection_swap_of_isSymmetric ha _ _ _ _
      _ = edgeSection a ((x SetIndex.empty, x (SetIndex.single i), x (SetIndex.single j)),
          x (SetIndex.pair i j)) := by rw [hcomm]
/-- Exact measure-preserving root, vertex, and symmetric edge sections agreeing with a coded
U-array. -/
private lemma exists_measurePreserving_sections_of_uniform_codedArray {Ω E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {ν : Measure E} [IsProbabilityMeasure ν]
    {ϑ : SetIndex ℕ (2 : ℕ) → Ω → E} (hϑm : ∀ J, Measurable (ϑ J))
    (hϑlaw : ∀ J, HasLaw (ϑ J) ν P) (hind : iIndepFun ϑ P)
    {a : CodingFamily E unitInterval} (ha : ∀ n, Measurable (a n)) (has : a.IsSymmetric)
    (hη : IsUniformFamily (fun (J : SetIndex ℕ (2 : ℕ)) ω ↦ a.codedArray (fun K ↦ ϑ K ω) J) P)
    {q : E → unitInterval} (hq : MeasurePreserving q ν volume) :
    ∃ (T : E → unitInterval) (U : E × E → unitInterval) (V : (E × E × E) × E → unitInterval),
      MeasurePreserving T ν volume ∧ IsFiberwiseMeasurePreserving U ν volume ∧
        IsFiberwiseMeasurePreserving V ν volume ∧ (∀ e x y z, V ((e, x, y), z) = V ((e, y, x), z)) ∧
        ∀ i j, i ≠ j → ∀ᵐ ω ∂P,
          (rootSection a (ϑ SetIndex.empty ω),
            vertexSection a (ϑ SetIndex.empty ω, ϑ (SetIndex.single i) ω),
            vertexSection a (ϑ SetIndex.empty ω, ϑ (SetIndex.single j) ω),
            edgeSection a ((ϑ SetIndex.empty ω, ϑ (SetIndex.single i) ω, ϑ (SetIndex.single j) ω),
              ϑ (SetIndex.pair i j) ω)) =
          (T (ϑ SetIndex.empty ω), U (ϑ SetIndex.empty ω, ϑ (SetIndex.single i) ω),
            U (ϑ SetIndex.empty ω, ϑ (SetIndex.single j) ω),
            V ((ϑ SetIndex.empty ω, ϑ (SetIndex.single i) ω, ϑ (SetIndex.single j) ω),
              ϑ (SetIndex.pair i j) ω)) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hcon := isContractableOnSets_of_commonLaw hϑm hϑlaw hind
  obtain ⟨hT, hUae, hVae⟩ := sections_of_isUniformFamily_codedArray hϑm hϑlaw hind hcon ha hη
  obtain ⟨U, hU, hUeq⟩ := exists_isFiberwiseMeasurePreserving_of_ae (measurable_vertexSection ha) hUae
  obtain ⟨V, hV, hVs, hVeq⟩ := exists_symmetric_edge_correction ha has hq hVae
  have hrootMP : MeasurePreserving (ϑ SetIndex.empty) P ν := ⟨hϑm _, (hϑlaw _).map_eq⟩
  have hUroot : ∀ᵐ ω ∂P, ∀ z, U (ϑ SetIndex.empty ω, z) =
      vertexSection a (ϑ SetIndex.empty ω, z) := hrootMP.quasiMeasurePreserving.ae hUeq
  have hVgood {i j : ℕ} (hij : i < j) : ∀ᵐ ω ∂P, ∀ z,
      V ((ϑ SetIndex.empty ω, ϑ (SetIndex.single i) ω, ϑ (SetIndex.single j) ω), z) =
        edgeSection a ((ϑ SetIndex.empty ω, ϑ (SetIndex.single i) ω, ϑ (SetIndex.single j) ω), z) := by
    let w : Ω → E × E × E := fun ω ↦ (ϑ SetIndex.empty ω, ϑ (SetIndex.single i) ω, ϑ (SetIndex.single j) ω)
    have hwlaw := hasLaw_edge_lower hϑm hϑlaw hind hij.ne
    have hw : MeasurePreserving w P (ν.prod (ν.prod ν)) := ⟨by fun_prop, hwlaw.map_eq⟩
    exact hw.quasiMeasurePreserving.ae hVeq
  refine ⟨rootSection a, U, V, hT, hU, hV, hVs, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · filter_upwards [hUroot, hVgood h] with ω hUω hVω
    apply Prod.ext
    · rfl
    apply Prod.ext
    · exact (hUω _).symm
    apply Prod.ext
    · exact (hUω _).symm
    · exact (hVω _).symm
  · filter_upwards [hUroot, hVgood h] with ω hUω hVω
    have hcomm : SetIndex.pair i j = SetIndex.pair j i := Subtype.ext (Finset.pair_comm i j)
    rw [hcomm]
    apply Prod.ext
    · rfl
    apply Prod.ext
    · exact (hUω _).symm
    apply Prod.ext
    · exact (hUω _).symm
    · calc
        edgeSection a ((ϑ SetIndex.empty ω, ϑ (SetIndex.single i) ω, ϑ (SetIndex.single j) ω),
            ϑ (SetIndex.pair j i) ω) =
          edgeSection a ((ϑ SetIndex.empty ω, ϑ (SetIndex.single j) ω, ϑ (SetIndex.single i) ω),
            ϑ (SetIndex.pair j i) ω) := edgeSection_swap_of_isSymmetric has _ _ _ _
        _ = V ((ϑ SetIndex.empty ω, ϑ (SetIndex.single j) ω, ϑ (SetIndex.single i) ω),
            ϑ (SetIndex.pair j i) ω) := (hVω _).symm
        _ = V ((ϑ SetIndex.empty ω, ϑ (SetIndex.single i) ω, ϑ (SetIndex.single j) ω),
            ϑ (SetIndex.pair j i) ω) := (hVs _ _ _ _).symm
/-- Almost-sure equality transfers between arrays having the same joint law on their index type. -/
private lemma ae_offDiag_eq_transfer_of_hasLaw {Ω Ω' E S : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} [MeasurableSpace E] [MeasurableSpace S] [MeasurableSpace.CountablySeparated S]
    {P : Measure Ω} {P' : Measure Ω'} {ξ : SetIndex ℕ (2 : ℕ) → Ω → E}
    {ϑ : SetIndex ℕ (2 : ℕ) → Ω' → E} {R : Measure (SetIndex ℕ (2 : ℕ) → E)}
    (hξ : HasLaw (fun ω J ↦ ξ J ω) R P) (hϑ : HasLaw (fun ω J ↦ ϑ J ω) R P')
    (hξm : Measurable (fun ω J ↦ ξ J ω)) (hϑm : Measurable (fun ω J ↦ ϑ J ω))
    {F G : (SetIndex ℕ (2 : ℕ) → E) → OffDiag → S} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ t, ∀ᵐ ω ∂P', F (fun J ↦ ϑ J ω) t = G (fun J ↦ ϑ J ω) t) :
    ∀ t, ∀ᵐ ω ∂P, F (fun J ↦ ξ J ω) t = G (fun J ↦ ξ J ω) t := by
  obtain ⟨j, hjm, hji⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated S
  let j' : (OffDiag → S) → OffDiag × ℕ → Bool := fun z q ↦ j (z q.1) q.2
  have hjm' : Measurable j' := by
    rw [measurable_pi_iff]
    intro q
    exact (measurable_pi_apply q.2).comp (hjm.comp (measurable_pi_apply q.1))
  have hji' : Function.Injective j' := by
    intro z w hzw
    funext t
    apply hji
    funext n
    exact congrFun hzw (t, n)
  have hD : MeasurableSet {q : (OffDiag → S) × (OffDiag → S) | j' q.1 = j' q.2} :=
    measurableSet_eq_fun (hjm'.comp measurable_fst) (hjm'.comp measurable_snd)
  have hpair := hϑ.identDistrib hξ |>.comp (hF.prodMk hG)
  have hsource : ∀ᵐ q ∂P'.map (fun ω ↦ (F (fun J ↦ ϑ J ω), G (fun J ↦ ϑ J ω))), j' q.1 = j' q.2 := by
    apply (ae_map_iff ((hF.comp hϑm).prodMk
      (hG.comp hϑm)).aemeasurable hD).2
    filter_upwards [ae_all_iff.2 h] with ω hω
    apply congrArg j'
    funext t
    exact hω t
  have hpair' : IdentDistrib (fun ω ↦ (F (fun J ↦ ϑ J ω), G (fun J ↦ ϑ J ω)))
      (fun ω ↦ (F (fun J ↦ ξ J ω), G (fun J ↦ ξ J ω))) P' P := by
    convert hpair using 1 <;> rfl
  rw [hpair'.map_eq] at hsource
  have htarget := (ae_map_iff ((hF.comp hξm).prodMk
    (hG.comp hξm)).aemeasurable hD).1 hsource
  intro t
  filter_upwards [htarget] with ω hω
  have heq : F (fun J ↦ ξ J ω) = G (fun J ↦ ξ J ω) := hji' hω
  exact congrFun heq t
/-- Equal off-diagonal laws imply equality after exact measure-preserving recoding of both U-arrays.
-/
private lemma exists_measurePreserving_sections_of_identDistrib {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace.CountablySeparated S] {P : Measure Ω}
    {ξ : SetIndex ℕ (2 : ℕ) → Ω → unitInterval} (hξ : IsUniformFamily ξ P)
    {f g : unitInterval × unitInterval × unitInterval × unitInterval → S} (hf : Measurable f) (hg : Measurable g)
    (hident : IdentDistrib (fun ω t ↦ offDiagCode f (fun J ↦ ξ J ω) t)
      (fun ω t ↦ offDiagCode g (fun J ↦ ξ J ω) t) P P) :
    ∃ (T T' : unitInterval → unitInterval) (U U' : unitInterval × unitInterval → unitInterval)
      (V V' : (unitInterval × unitInterval × unitInterval) × unitInterval → unitInterval),
      MeasurePreserving T volume volume ∧ MeasurePreserving T' volume volume ∧
        IsFiberwiseMeasurePreserving U volume volume ∧ IsFiberwiseMeasurePreserving U' volume volume ∧
          IsFiberwiseMeasurePreserving V volume volume ∧ IsFiberwiseMeasurePreserving V' volume volume ∧
            (∀ a x y z, V ((a, x, y), z) = V ((a, y, x), z)) ∧
            (∀ a x y z, V' ((a, x, y), z) = V' ((a, y, x), z)) ∧
            ∀ t, ∀ᵐ ω ∂P,
              offDiagCode f (fun J ↦ (sectionsCoding T' U' V').codedArray (fun K ↦ ξ K ω) J) t =
                offDiagCode g (fun J ↦ (sectionsCoding T U V).codedArray (fun K ↦ ξ K ω) J) t := by
  obtain ⟨Ω', m', P', x, y, a, b, ϑ, hP', hx, hy, hϑ, ham, hbm, has, hbs, hxrep, hyrep, hFG⟩ :=
    exists_symmetric_coded_pair_of_identDistrib hξ hf hg hident
  have hcaU : IsUniformFamily (fun (J : SetIndex ℕ (2 : ℕ)) ω ↦ a.codedArray (fun K ↦ ϑ K ω) J) P' :=
    isUniformFamily_congr_of_ae hy (fun J ↦ (measurable_codedArray ham J).comp (measurable_pi_iff.2 hϑ.measurable)) hyrep
  have hcbU : IsUniformFamily (fun (J : SetIndex ℕ (2 : ℕ)) ω ↦ b.codedArray (fun K ↦ ϑ K ω) J) P' :=
    isUniformFamily_congr_of_ae hx (fun J ↦ (measurable_codedArray hbm J).comp (measurable_pi_iff.2 hϑ.measurable)) hxrep
  obtain ⟨T, U, V, hT, hU, hV, hVs, hcorrA⟩ := exists_measurePreserving_sections_of_uniform_codedArray
    hϑ.measurable hϑ.hasLaw hϑ.iIndepFun ham has hcaU (MeasurePreserving.id volume)
  obtain ⟨T', U', V', hT', hU', hV', hVs', hcorrB⟩ := exists_measurePreserving_sections_of_uniform_codedArray
    hϑ.measurable hϑ.hasLaw hϑ.iIndepFun hbm hbs hcbU (MeasurePreserving.id volume)
  let xn : SetIndex ℕ (2 : ℕ) → Ω' → unitInterval :=
    fun J ω ↦ (sectionsCoding T' U' V').codedArray (fun K ↦ ϑ K ω) J
  let yn : SetIndex ℕ (2 : ℕ) → Ω' → unitInterval :=
    fun J ω ↦ (sectionsCoding T U V).codedArray (fun K ↦ ϑ K ω) J
  have hcorrected : ∀ t, ∀ᵐ ω ∂P', offDiagCode f (fun J ↦ xn J ω) t = offDiagCode g (fun J ↦ yn J ω) t := by
    intro t
    have hrepA := ae_all_iff.2 hyrep
    have hrepB := ae_all_iff.2 hxrep
    have hcorrA' := hcorrA t.1.1 t.1.2 t.2
    have hcorrB' := hcorrB t.1.1 t.1.2 t.2
    have hfx : ∀ᵐ ω ∂P', offDiagCode f (fun J ↦ x J ω) t = offDiagCode f (fun J ↦ xn J ω) t := by
      filter_upwards [hrepB, hcorrB'] with ω hrep hcorr
      calc
        offDiagCode f (fun J ↦ x J ω) t = f (rootSection b (ϑ SetIndex.empty ω),
            vertexSection b (ϑ SetIndex.empty ω, ϑ (SetIndex.single t.1.1) ω),
            vertexSection b (ϑ SetIndex.empty ω, ϑ (SetIndex.single t.1.2) ω),
            edgeSection b ((ϑ SetIndex.empty ω, ϑ (SetIndex.single t.1.1) ω,
              ϑ (SetIndex.single t.1.2) ω), ϑ (SetIndex.pair t.1.1 t.1.2) ω)) := by
          simp only [offDiagCode]
          rw [hrep SetIndex.empty, hrep (SetIndex.single t.1.1), hrep (SetIndex.single t.1.2),
            hrep (SetIndex.pair t.1.1 t.1.2), rootSection_codedArray, vertexSection_codedArray,
            vertexSection_codedArray, edgeSection_codedArray_of_ne hbs _ t.2]
        _ = f (T' (ϑ SetIndex.empty ω), U' (ϑ SetIndex.empty ω, ϑ (SetIndex.single t.1.1) ω),
            U' (ϑ SetIndex.empty ω, ϑ (SetIndex.single t.1.2) ω),
            V' ((ϑ SetIndex.empty ω, ϑ (SetIndex.single t.1.1) ω, ϑ (SetIndex.single t.1.2) ω),
              ϑ (SetIndex.pair t.1.1 t.1.2) ω)) := congrArg f hcorr
        _ = offDiagCode f (fun J ↦ xn J ω) t := by
          simp only [offDiagCode, xn]
          rw [sectionsCoding_codedArray_empty, sectionsCoding_codedArray_single,
            sectionsCoding_codedArray_single, sectionsCoding_codedArray_pair _ _ hVs' _ t.2]
    have hgy : ∀ᵐ ω ∂P', offDiagCode g (fun J ↦ y J ω) t = offDiagCode g (fun J ↦ yn J ω) t := by
      filter_upwards [hrepA, hcorrA'] with ω hrep hcorr
      calc
        offDiagCode g (fun J ↦ y J ω) t = g (rootSection a (ϑ SetIndex.empty ω),
            vertexSection a (ϑ SetIndex.empty ω, ϑ (SetIndex.single t.1.1) ω),
            vertexSection a (ϑ SetIndex.empty ω, ϑ (SetIndex.single t.1.2) ω),
            edgeSection a ((ϑ SetIndex.empty ω, ϑ (SetIndex.single t.1.1) ω,
              ϑ (SetIndex.single t.1.2) ω), ϑ (SetIndex.pair t.1.1 t.1.2) ω)) := by
          simp only [offDiagCode]
          rw [hrep SetIndex.empty, hrep (SetIndex.single t.1.1), hrep (SetIndex.single t.1.2),
            hrep (SetIndex.pair t.1.1 t.1.2), rootSection_codedArray, vertexSection_codedArray,
            vertexSection_codedArray, edgeSection_codedArray_of_ne has _ t.2]
        _ = g (T (ϑ SetIndex.empty ω), U (ϑ SetIndex.empty ω, ϑ (SetIndex.single t.1.1) ω),
            U (ϑ SetIndex.empty ω, ϑ (SetIndex.single t.1.2) ω),
            V ((ϑ SetIndex.empty ω, ϑ (SetIndex.single t.1.1) ω, ϑ (SetIndex.single t.1.2) ω),
              ϑ (SetIndex.pair t.1.1 t.1.2) ω)) := congrArg g hcorr
        _ = offDiagCode g (fun J ↦ yn J ω) t := by
          simp only [offDiagCode, yn]
          rw [sectionsCoding_codedArray_empty, sectionsCoding_codedArray_single,
            sectionsCoding_codedArray_single, sectionsCoding_codedArray_pair _ _ hVs _ t.2]
    filter_upwards [hfx, hgy, hFG t] with ω hfxω hgyω hFGω
    exact hfxω.symm.trans (hFGω.trans hgyω)
  have ham' : ∀ n, Measurable (sectionsCoding T U V n) :=
    measurable_sectionsCoding hT.measurable hU.measurable hV.measurable
  have hbm' : ∀ n, Measurable (sectionsCoding T' U' V' n) :=
    measurable_sectionsCoding hT'.measurable hU'.measurable hV'.measurable
  let F : (SetIndex ℕ (2 : ℕ) → unitInterval) → OffDiag → S :=
    fun z t ↦ offDiagCode f (fun J ↦ (sectionsCoding T' U' V').codedArray z J) t
  let G : (SetIndex ℕ (2 : ℕ) → unitInterval) → OffDiag → S :=
    fun z t ↦ offDiagCode g (fun J ↦ (sectionsCoding T U V).codedArray z J) t
  have hFm : Measurable F := (measurable_offDiagCode hf).comp
    (measurable_pi_iff.2 fun J ↦ measurable_codedArray hbm' J)
  have hGm : Measurable G := (measurable_offDiagCode hg).comp
    (measurable_pi_iff.2 fun J ↦ measurable_codedArray ham' J)
  refine ⟨T, T', U, U', V, V', hT, hT', hU, hU', hV, hV', hVs, hVs', ?_⟩
  exact ae_offDiag_eq_transfer_of_hasLaw
    ((isUniformFamily_iff_hasLaw_infinitePi hξ.measurable).1 hξ)
    ((isUniformFamily_iff_hasLaw_infinitePi hϑ.measurable).1 hϑ)
    (measurable_pi_iff.2 hξ.measurable) (measurable_pi_iff.2 hϑ.measurable) hFm hGm hcorrected
/-- Equality after measure-preserving recoding implies equality by a coding of paired independent
inputs. -/
private lemma exists_paired_sections_of_sections {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace.CountablySeparated S] {P : Measure Ω}
    {ξ ξ' : SetIndex ℕ (2 : ℕ) → Ω → unitInterval} (hU : IsUniformFamily (Sum.elim ξ ξ') P)
    {f g : unitInterval × unitInterval × unitInterval × unitInterval → S} (hf : Measurable f) (hg : Measurable g)
    {T T' : unitInterval → unitInterval} {U U' : unitInterval × unitInterval → unitInterval}
    {V V' : (unitInterval × unitInterval × unitInterval) × unitInterval → unitInterval}
    (hT : MeasurePreserving T volume volume) (hT' : MeasurePreserving T' volume volume)
    (hU' : IsFiberwiseMeasurePreserving U volume volume) (hU'' : IsFiberwiseMeasurePreserving U' volume volume)
    (hV : IsFiberwiseMeasurePreserving V volume volume) (hV' : IsFiberwiseMeasurePreserving V' volume volume)
    (hVs : ∀ a x y z, V ((a, x, y), z) = V ((a, y, x), z))
    (hVs' : ∀ a x y z, V' ((a, x, y), z) = V' ((a, y, x), z))
    (hξ : IsUniformFamily ξ P)
    (hEq : ∀ t, ∀ᵐ ω ∂P,
      offDiagCode f (fun J ↦ (sectionsCoding T' U' V').codedArray (fun K ↦ ξ K ω) J) t =
        offDiagCode g (fun J ↦ (sectionsCoding T U V).codedArray (fun K ↦ ξ K ω) J) t) :
    ∃ (T₂ : unitInterval × unitInterval → unitInterval)
      (U₂ : (unitInterval × unitInterval) × unitInterval × unitInterval → unitInterval)
      (V₂ : ((unitInterval × unitInterval) × (unitInterval × unitInterval) × unitInterval × unitInterval) ×
        unitInterval × unitInterval → unitInterval),
      MeasurePreserving T₂ (volume.prod volume) volume ∧ IsFiberwiseMeasurePreserving U₂ (volume.prod volume) volume ∧
        IsFiberwiseMeasurePreserving V₂ (volume.prod volume) volume ∧
          (∀ a x y z, V₂ ((a, x, y), z) = V₂ ((a, y, x), z)) ∧
          ∀ t, ∀ᵐ ω ∂P, offDiagCode f (fun J ↦ ξ J ω) t =
            offDiagCode g (fun J ↦ (sectionsCoding T₂ U₂ V₂).codedArray
              (fun K ↦ (ξ K ω, ξ' K ω)) J) t := by
  let a : CodingFamily unitInterval unitInterval := sectionsCoding T U V
  let b : CodingFamily unitInterval unitInterval := sectionsCoding T' U' V'
  have ham : ∀ n, Measurable (a n) := measurable_sectionsCoding hT.measurable hU'.measurable hV.measurable
  have hbm : ∀ n, Measurable (b n) := measurable_sectionsCoding hT'.measurable hU''.measurable hV'.measurable
  have has : a.IsSymmetric := isSymmetric_sectionsCoding hVs
  have hbs : b.IsSymmetric := isSymmetric_sectionsCoding hVs'
  let x : SetIndex ℕ (2 : ℕ) → Ω → unitInterval := fun J ω ↦ b.codedArray (fun K ↦ ξ K ω) J
  let y : SetIndex ℕ (2 : ℕ) → Ω → unitInterval := fun J ω ↦ a.codedArray (fun K ↦ ξ K ω) J
  have hx : IsUniformFamily x P := by
    apply isUniformFamily_codedArray_of_sections hξ.measurable hξ.hasLaw hξ.iIndepFun hbm
    · simpa only [b, rootSection_sectionsCoding] using hT'
    · simpa only [b, vertexSection_sectionsCoding] using hU''
    · simpa only [b, edgeSection_sectionsCoding] using hV'
  have hy : IsUniformFamily y P := by
    apply isUniformFamily_codedArray_of_sections hξ.measurable hξ.hasLaw hξ.iIndepFun ham
    · simpa only [a, rootSection_sectionsCoding] using hT
    · simpa only [a, vertexSection_sectionsCoding] using hU'
    · simpa only [a, edgeSection_sectionsCoding] using hV
  have hcon := isContractableOnSets_of_commonLaw hξ.measurable hξ.hasLaw hξ.iIndepFun
  obtain ⟨Ω', m', P', π, h, ζ, hP', hπ, hsurj, hh, hhsym, hζ, hζx, hinv⟩ :=
    exists_extension_inverse_coding (P := P) (ξ := ξ) hξ.measurable hcon hξ.iIndepFun hbm hx.iIndepFun
  let xπ : SetIndex ℕ (2 : ℕ) → Ω' → unitInterval := fun J ω ↦ x J (π ω)
  let yπ : SetIndex ℕ (2 : ℕ) → Ω' → unitInterval := fun J ω ↦ y J (π ω)
  have hxπ : IsUniformFamily xπ P' := isUniformFamily_comp_measurePreserving hπ hx
  have hyπ : IsUniformFamily yπ P' := isUniformFamily_comp_measurePreserving hπ hy
  have hζx' : IndepFun (fun ω J ↦ xπ J ω) (fun ω J ↦ ζ J ω) P' := by
    have h := hζx.symm
    simpa only [xπ, x, b, Function.comp_def] using h
  have hjoint : HasLaw (fun ω ↦ ((fun J ↦ xπ J ω), (fun J ↦ ζ J ω)))
      ((Measure.infinitePi fun _ : SetIndex ℕ (2 : ℕ) ↦ (volume : Measure unitInterval)).prod
        (Measure.infinitePi fun _ : SetIndex ℕ (2 : ℕ) ↦ (volume : Measure unitInterval))) P' :=
    hζx'.hasLaw_prod ((isUniformFamily_iff_hasLaw_infinitePi hxπ.measurable).1 hxπ)
      ((isUniformFamily_iff_hasLaw_infinitePi hζ.measurable).1 hζ)
  let R₀ : Measure (SetIndex ℕ (2 : ℕ) × Bool → unitInterval) :=
    Measure.infinitePi fun _ ↦ (volume : Measure unitInterval)
  let z : SetIndex ℕ (2 : ℕ) × Bool → (SetIndex ℕ (2 : ℕ) × Bool → unitInterval) → unitInterval :=
    fun q x ↦ x q
  have hz : iIndepFun z R₀ := by
    simpa only [z, R₀, id_eq] using (iIndepFun_infinitePi
      (X := fun _ : SetIndex ℕ (2 : ℕ) × Bool ↦ fun x : unitInterval ↦ x) (fun _ ↦ measurable_id))
  have hfalse : HasLaw (fun (x : SetIndex ℕ (2 : ℕ) × Bool → unitInterval) (J : SetIndex ℕ (2 : ℕ)) ↦
      x (J, false)) (Measure.infinitePi fun _ : SetIndex ℕ (2 : ℕ) ↦ (volume : Measure unitInterval)) R₀ := by
    have hi := hz.precomp (g := fun J : SetIndex ℕ (2 : ℕ) ↦ (J, false)) (fun J K h ↦ by
      simpa using congrArg Prod.fst h)
    exact hi.hasLaw_infinitePi (fun J ↦ measurePreserving_eval_infinitePi
      (fun _ : SetIndex ℕ (2 : ℕ) × Bool ↦ (volume : Measure unitInterval)) (J, false) |>.hasLaw)
      (measurable_pi_iff.2 fun J ↦ measurable_pi_apply (J, false)).aemeasurable
  have htrue : HasLaw (fun (x : SetIndex ℕ (2 : ℕ) × Bool → unitInterval) (J : SetIndex ℕ (2 : ℕ)) ↦
      x (J, true)) (Measure.infinitePi fun _ : SetIndex ℕ (2 : ℕ) ↦ (volume : Measure unitInterval)) R₀ := by
    have hi := hz.precomp (g := fun J : SetIndex ℕ (2 : ℕ) ↦ (J, true)) (fun J K h ↦ by
      simpa using congrArg Prod.fst h)
    exact hi.hasLaw_infinitePi (fun J ↦ measurePreserving_eval_infinitePi
      (fun _ : SetIndex ℕ (2 : ℕ) × Bool ↦ (volume : Measure unitInterval)) (J, true) |>.hasLaw)
      (measurable_pi_iff.2 fun J ↦ measurable_pi_apply (J, true)).aemeasurable
  have hft : IndepFun (fun (x : SetIndex ℕ (2 : ℕ) × Bool → unitInterval) (J : SetIndex ℕ (2 : ℕ)) ↦
      x (J, false)) (fun x J ↦ x (J, true)) R₀ := by
    have hd : Disjoint (Set.range fun J : SetIndex ℕ (2 : ℕ) ↦ (J, false))
        (Set.range fun J : SetIndex ℕ (2 : ℕ) ↦ (J, true)) := by
      apply Set.disjoint_left.2
      rintro q ⟨J, rfl⟩ ⟨K, h⟩
      exact Bool.false_ne_true (by simpa using congrArg Prod.snd h)
    have h := hz.indepFun_set _ _ hd (fun _ ↦ measurable_pi_apply _)
    exact h.comp
      (φ := fun (x : {q // q ∈ Set.range fun J : SetIndex ℕ (2 : ℕ) ↦ (J, false)} → unitInterval)
        (J : SetIndex ℕ (2 : ℕ)) ↦ x ⟨(J, false), ⟨J, rfl⟩⟩)
      (ψ := fun (x : {q // q ∈ Set.range fun J : SetIndex ℕ (2 : ℕ) ↦ (J, true)} → unitInterval)
        (J : SetIndex ℕ (2 : ℕ)) ↦ x ⟨(J, true), ⟨J, rfl⟩⟩)
      (measurable_pi_iff.2 fun J ↦ measurable_pi_apply _) (measurable_pi_iff.2 fun J ↦ measurable_pi_apply _)
  have hsplit : HasLaw (fun (x : SetIndex ℕ (2 : ℕ) × Bool → unitInterval) ↦
      ((fun J ↦ x (J, false)), (fun J ↦ x (J, true))))
      ((Measure.infinitePi fun _ : SetIndex ℕ (2 : ℕ) ↦ (volume : Measure unitInterval)).prod
        (Measure.infinitePi fun _ : SetIndex ℕ (2 : ℕ) ↦ (volume : Measure unitInterval))) R₀ :=
    hft.hasLaw_prod hfalse htrue
  let Rbool : Measure (SetIndex ℕ (2 : ℕ) → Bool → unitInterval) :=
    Measure.infinitePi fun _ : SetIndex ℕ (2 : ℕ) ↦ Measure.infinitePi fun _ : Bool ↦ (volume : Measure unitInterval)
  have hcurry : MeasurePreserving (MeasurableEquiv.curry (SetIndex ℕ (2 : ℕ)) Bool unitInterval) R₀ Rbool :=
    ⟨MeasurableEquiv.measurable _, Measure.infinitePi_map_curry fun _ _ ↦ (volume : Measure unitInterval)⟩
  have hp : Measurable fun x : Bool → unitInterval ↦ (x false, x true) := by fun_prop
  have hpair : MeasurePreserving (fun (x : SetIndex ℕ (2 : ℕ) → Bool → unitInterval) J ↦ (x J false, x J true))
      Rbool (Measure.infinitePi fun _ : SetIndex ℕ (2 : ℕ) ↦ (volume : Measure unitInterval).prod volume) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.infinitePi_map_pi (μ := fun _ : SetIndex ℕ (2 : ℕ) ↦
      Measure.infinitePi fun _ : Bool ↦ (volume : Measure unitInterval))
      (f := fun _ (x : Bool → unitInterval) ↦ (x false, x true)) fun _ ↦ hp]
    congr 1
    funext _
    exact Measure.infinitePi_map_eval_prod (P := fun _ : Bool ↦ (volume : Measure unitInterval)) (by simp)
  let canonicalQ : (SetIndex ℕ (2 : ℕ) × Bool → unitInterval) →
      SetIndex ℕ (2 : ℕ) → unitInterval × unitInterval := fun x J ↦ (x (J, false), x (J, true))
  have hcanonical : MeasurePreserving canonicalQ R₀
      (Measure.infinitePi fun _ : SetIndex ℕ (2 : ℕ) ↦ (volume : Measure unitInterval).prod volume) := by
    have h := hpair.comp hcurry
    convert h using 1 ; rfl
  have hidentQ : IdentDistrib canonicalQ (fun ω J ↦ (xπ J ω, ζ J ω)) R₀ P' := by
    have h := hsplit.identDistrib hjoint |>.comp
      (MeasurableEquiv.arrowProdEquivProdArrow unitInterval unitInterval (SetIndex ℕ (2 : ℕ))).symm.measurable
    convert h using 1 <;> rfl
  let q : SetIndex ℕ (2 : ℕ) → Ω' → unitInterval × unitInterval := fun J ω ↦ (xπ J ω, ζ J ω)
  have hqlaw : HasLaw (fun ω J ↦ q J ω)
      (Measure.infinitePi fun _ : SetIndex ℕ (2 : ℕ) ↦ (volume : Measure unitInterval).prod volume) P' := by
    have h := hidentQ.hasLaw hcanonical.hasLaw
    exact h
  have hqindep : iIndepFun q P' := by
    have hqone (J : SetIndex ℕ (2 : ℕ)) : HasLaw (q J) ((volume : Measure unitInterval).prod volume) P' :=
      (measurePreserving_eval_infinitePi (fun _ : SetIndex ℕ (2 : ℕ) ↦
        (volume : Measure unitInterval).prod volume) J).hasLaw.comp hqlaw
    exact (iIndepFun_iff_hasLaw_Pi_infinitePi hqone ((measurable_pi_iff.2 fun J ↦
      (hxπ.measurable J).prodMk (hζ.measurable J)).aemeasurable)).2 hqlaw
  have hqm : ∀ J, Measurable (q J) := fun J ↦ (hxπ.measurable J).prodMk (hζ.measurable J)
  have hqone (J : SetIndex ℕ (2 : ℕ)) : HasLaw (q J) ((volume : Measure unitInterval).prod volume) P' :=
    (measurePreserving_eval_infinitePi (fun _ : SetIndex ℕ (2 : ℕ) ↦
      (volume : Measure unitInterval).prod volume) J).hasLaw.comp hqlaw
  let c : CodingFamily (unitInterval × unitInterval) unitInterval := a.comp h
  have hcm : ∀ n, Measurable (c n) := measurable_codingFamily_comp ham hh
  have hcs : c.IsSymmetric := codingFamily_isSymmetric_comp has (hhsym hbs)
  have hyrep : ∀ J, ∀ᵐ ω ∂P', yπ J ω = c.codedArray (fun K ↦ q K ω) J := by
    have hinvall := ae_all_iff.2 hinv
    intro J
    filter_upwards [hinvall] with ω hω
    calc
      yπ J ω = a.codedArray (fun K ↦ ξ K (π ω)) J := rfl
      _ = a.codedArray (fun K ↦ h.codedArray (fun L ↦ q L ω) K) J := by
        congr 1
        funext K
        exact hω K
      _ = c.codedArray (fun K ↦ q K ω) J := (codedArray_comp (f := a) (g := h) (x := fun K ↦ q K ω) J).symm
  have hcU : IsUniformFamily (fun (J : SetIndex ℕ (2 : ℕ)) ω ↦ c.codedArray (fun K ↦ q K ω) J) P' :=
    isUniformFamily_congr_of_ae hyπ (fun J ↦ (measurable_codedArray hcm J).comp (measurable_pi_iff.2 hqm)) hyrep
  obtain ⟨T₂, U₂, V₂, hT₂, hU₂, hV₂, hV₂s, hcorr⟩ :=
    exists_measurePreserving_sections_of_uniform_codedArray hqm hqone hqindep hcm hcs hcU
      (measurePreserving_snd (μ := (volume : Measure unitInterval)) (ν := volume))
  let yn : SetIndex ℕ (2 : ℕ) → Ω' → unitInterval :=
    fun J ω ↦ (sectionsCoding T₂ U₂ V₂).codedArray (fun K ↦ q K ω) J
  have hcorrected : ∀ t, ∀ᵐ ω ∂P', offDiagCode f (fun J ↦ xπ J ω) t = offDiagCode g (fun J ↦ yn J ω) t := by
    intro t
    have hyrepall := ae_all_iff.2 hyrep
    have hcorr' := hcorr t.1.1 t.1.2 t.2
    have hEqπ := hπ.quasiMeasurePreserving.ae (hEq t)
    filter_upwards [hyrepall, hcorr', hEqπ] with ω hrep hcorrω hEqω
    apply hEqω.trans
    calc
      offDiagCode g (fun J ↦ yπ J ω) t = g (rootSection c (q SetIndex.empty ω),
          vertexSection c (q SetIndex.empty ω, q (SetIndex.single t.1.1) ω),
          vertexSection c (q SetIndex.empty ω, q (SetIndex.single t.1.2) ω),
          edgeSection c ((q SetIndex.empty ω, q (SetIndex.single t.1.1) ω,
            q (SetIndex.single t.1.2) ω), q (SetIndex.pair t.1.1 t.1.2) ω)) := by
        simp only [offDiagCode]
        rw [hrep SetIndex.empty, hrep (SetIndex.single t.1.1), hrep (SetIndex.single t.1.2),
          hrep (SetIndex.pair t.1.1 t.1.2), rootSection_codedArray, vertexSection_codedArray,
          vertexSection_codedArray, edgeSection_codedArray_of_ne hcs _ t.2]
      _ = g (T₂ (q SetIndex.empty ω), U₂ (q SetIndex.empty ω, q (SetIndex.single t.1.1) ω),
          U₂ (q SetIndex.empty ω, q (SetIndex.single t.1.2) ω),
          V₂ ((q SetIndex.empty ω, q (SetIndex.single t.1.1) ω, q (SetIndex.single t.1.2) ω),
            q (SetIndex.pair t.1.1 t.1.2) ω)) := congrArg g hcorrω
      _ = offDiagCode g (fun J ↦ yn J ω) t := by
        simp only [offDiagCode, yn]
        rw [sectionsCoding_codedArray_empty, sectionsCoding_codedArray_single,
          sectionsCoding_codedArray_single, sectionsCoding_codedArray_pair _ _ hV₂s _ t.2]
  let F : (SetIndex ℕ (2 : ℕ) → unitInterval × unitInterval) → OffDiag → S :=
    fun z t ↦ offDiagCode f (fun J ↦ (z J).1) t
  let G : (SetIndex ℕ (2 : ℕ) → unitInterval × unitInterval) → OffDiag → S :=
    fun z t ↦ offDiagCode g (fun J ↦ (sectionsCoding T₂ U₂ V₂).codedArray z J) t
  have hFm : Measurable F := (measurable_offDiagCode hf).comp
    (measurable_pi_iff.2 fun J ↦ measurable_fst.comp (measurable_pi_apply J))
  have hTm : Measurable T₂ := hT₂.measurable
  have hUm : Measurable U₂ := hU₂.measurable
  have hVm : Measurable V₂ := hV₂.measurable
  have hGm : Measurable G := (measurable_offDiagCode hg).comp
    (measurable_pi_iff.2 fun J ↦ measurable_codedArray (measurable_sectionsCoding hTm hUm hVm) J)
  let q₀ : SetIndex ℕ (2 : ℕ) → Ω → unitInterval × unitInterval := fun J ω ↦ (ξ J ω, ξ' J ω)
  have hq₀law : HasLaw (fun ω J ↦ q₀ J ω)
      (Measure.infinitePi fun _ : SetIndex ℕ (2 : ℕ) ↦ (volume : Measure unitInterval).prod volume) P :=
    hasLaw_pairedFamily_of_isUniformFamily hU
  have hq₀m : Measurable (fun ω J ↦ q₀ J ω) := measurable_pi_iff.2 fun J ↦
    (hU.measurable (Sum.inl J)).prodMk (hU.measurable (Sum.inr J))
  refine ⟨T₂, U₂, V₂, hT₂, hU₂, hV₂, hV₂s, ?_⟩
  exact ae_offDiag_eq_transfer_of_hasLaw hq₀law hqlaw hq₀m (measurable_pi_iff.2 hqm) hFm hGm hcorrected
/-- [kallenberg2021], Theorem 28.3 (Hoover, Kallenberg): equality in law of off-diagonal arrays is
equivalent to almost-sure equality after the three kinds of measure-preserving recoding. -/
theorem identDistrib_offDiag_exists_isFiberwiseMeasurePreserving_tfae {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace S] [MeasurableSpace.CountablySeparated S]
    {f g : I × I × I × I → S} (hf : Measurable f) (hg : Measurable g)
    {ξ ξ' : SetIndex ℕ (2 : ℕ) → Ω → I} (hU : IsUniformFamily (Sum.elim ξ ξ') P) :
    [∃ ξ₁ : SetIndex ℕ (2 : ℕ) → Ω → I, IsUniformFamily ξ₁ P ∧ ∀ i j, i ≠ j → ∀ᵐ ω ∂P,
        f (ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω, ξ (.pair i j) ω) =
          g (ξ₁ .empty ω, ξ₁ (.single i) ω, ξ₁ (.single j) ω, ξ₁ (.pair i j) ω),
      IdentDistrib
        (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ f (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω))
        (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ g (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω)) P P,
      ∃ (T T' : I → I) (U U' : I × I → I) (V V' : (I × I × I) × I → I),
        MeasurePreserving T volume volume ∧ MeasurePreserving T' volume volume ∧
          IsFiberwiseMeasurePreserving U volume volume ∧ IsFiberwiseMeasurePreserving U' volume volume ∧
            IsFiberwiseMeasurePreserving V volume volume ∧ IsFiberwiseMeasurePreserving V' volume volume ∧
              (∀ a x y z, V ((a, x, y), z) = V ((a, y, x), z)) ∧ (∀ a x y z, V' ((a, x, y), z) = V' ((a, y, x), z)) ∧
                ∀ i j, i ≠ j → ∀ᵐ ω ∂P,
                  f (T (ξ .empty ω), U (ξ .empty ω, ξ (.single i) ω), U (ξ .empty ω, ξ (.single j) ω),
                      V ((ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω), ξ (.pair i j) ω)) =
                    g (T' (ξ .empty ω), U' (ξ .empty ω, ξ (.single i) ω), U' (ξ .empty ω, ξ (.single j) ω),
                      V' ((ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω), ξ (.pair i j) ω)),
      ∃ (T : I × I → I) (U : (I × I) × I × I → I) (V : ((I × I) × (I × I) × I × I) × I × I → I),
        MeasurePreserving T (volume.prod volume) volume ∧ IsFiberwiseMeasurePreserving U (volume.prod volume) volume ∧
          IsFiberwiseMeasurePreserving V (volume.prod volume) volume ∧ (∀ a x y z, V ((a, x, y), z) = V ((a, y, x), z)) ∧
            ∀ i j, i ≠ j → ∀ᵐ ω ∂P,
              f (ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω, ξ (.pair i j) ω) =
                g (T (ξ .empty ω, ξ' .empty ω), U ((ξ .empty ω, ξ' .empty ω), ξ (.single i) ω, ξ' (.single i) ω),
                  U ((ξ .empty ω, ξ' .empty ω), ξ (.single j) ω, ξ' (.single j) ω),
                  V (((ξ .empty ω, ξ' .empty ω), (ξ (.single i) ω, ξ' (.single i) ω), ξ (.single j) ω, ξ' (.single j) ω),
                    ξ (.pair i j) ω, ξ' (.pair i j) ω))].TFAE := by
  have hξ : IsUniformFamily ξ P :=
    ⟨fun J ↦ hU.measurable (Sum.inl J), fun J ↦ hU.hasLaw (Sum.inl J), iIndepFun.precomp (f := Sum.elim ξ ξ') (g := Sum.inl) Sum.inl_injective hU.iIndepFun⟩
  have h12 : ∀ {ξ₁ ξ₂ : SetIndex ℕ (2 : ℕ) → Ω → I}, IsUniformFamily ξ₁ P → IsUniformFamily ξ₂ P →
      (∀ i j, i ≠ j → ∀ᵐ ω ∂P,
        f (ξ₁ .empty ω, ξ₁ (.single i) ω, ξ₁ (.single j) ω, ξ₁ (.pair i j) ω) =
          g (ξ₂ .empty ω, ξ₂ (.single i) ω, ξ₂ (.single j) ω, ξ₂ (.pair i j) ω)) →
      IdentDistrib (fun ω t ↦ offDiagCode f (fun J ↦ ξ J ω) t)
        (fun ω t ↦ offDiagCode g (fun J ↦ ξ J ω) t) P P := by
    intro ξ₁ ξ₂ h₁ h₂ hae
    have hF := identDistrib_offDiagCode_of_isUniformFamily h₁ hξ hf
    have hG := identDistrib_offDiagCode_of_isUniformFamily h₂ hξ hg
    have heq : IdentDistrib (fun ω t ↦ offDiagCode f (fun J ↦ ξ₁ J ω) t)
        (fun ω t ↦ offDiagCode g (fun J ↦ ξ₂ J ω) t) P P := by
      apply IdentDistrib.of_ae_eq hF.aemeasurable_fst
      filter_upwards [ae_all_iff.2 fun t : OffDiag ↦ hae t.1.1 t.1.2 t.2] with ω hω
      funext t
      exact hω t
    exact hF.symm.trans (heq.trans hG)
  tfae_have 1 → 2 := by
    rintro ⟨ξ₁, h₁, hae⟩
    exact h12 hξ h₁ hae
  tfae_have 2 → 3 := by
    intro hident
    obtain ⟨Tg, Tf, Ug, Uf, Vg, Vf, hTg, hTf, hUg, hUf, hVg, hVf, hVgs, hVfs, hEq⟩ :=
      exists_measurePreserving_sections_of_identDistrib hξ hf hg hident
    refine ⟨Tf, Tg, Uf, Ug, Vf, Vg, hTf, hTg, hUf, hUg, hVf, hVg, hVfs, hVgs, ?_⟩
    intro i j hij
    have h := hEq ⟨(i, j), hij⟩
    filter_upwards [h] with ω hω
    simpa only [offDiagCode, sectionsCoding_codedArray_empty, sectionsCoding_codedArray_single,
      sectionsCoding_codedArray_pair _ _ hVfs _ hij, sectionsCoding_codedArray_pair _ _ hVgs _ hij] using hω
  tfae_have 3 → 4 := by
    rintro ⟨T, T', U, U', V, V', hT, hT', hU', hU'', hV, hV', hVs, hVs', hEq⟩
    have hEq' : ∀ t, ∀ᵐ ω ∂P,
        offDiagCode f (fun J ↦ (sectionsCoding T U V).codedArray (fun K ↦ ξ K ω) J) t =
          offDiagCode g (fun J ↦ (sectionsCoding T' U' V').codedArray (fun K ↦ ξ K ω) J) t := by
      intro t
      have h := hEq t.1.1 t.1.2 t.2
      filter_upwards [h] with ω hω
      simpa only [offDiagCode, sectionsCoding_codedArray_empty, sectionsCoding_codedArray_single,
        sectionsCoding_codedArray_pair _ _ hVs _ t.2, sectionsCoding_codedArray_pair _ _ hVs' _ t.2] using hω
    obtain ⟨T₂, U₂, V₂, hT₂, hU₂, hV₂, hV₂s, hOut⟩ :=
      exists_paired_sections_of_sections hU hf hg hT' hT hU'' hU' hV' hV hVs' hVs hξ hEq'
    refine ⟨T₂, U₂, V₂, hT₂, hU₂, hV₂, hV₂s, ?_⟩
    intro i j hij
    have h := hOut ⟨(i, j), hij⟩
    filter_upwards [h] with ω hω
    simpa only [offDiagCode, sectionsCoding_codedArray_empty, sectionsCoding_codedArray_single,
      sectionsCoding_codedArray_pair _ _ hV₂s _ hij] using hω
  tfae_have 4 → 1 := by
    rintro ⟨T, U, V, hT, hU', hV, hVs, hEq⟩
    let q : SetIndex ℕ (2 : ℕ) → Ω → I × I := fun J ω ↦ (ξ J ω, ξ' J ω)
    let a : CodingFamily (I × I) I := sectionsCoding T U V
    have hqm : ∀ J, Measurable (q J) := fun J ↦ (hU.measurable (Sum.inl J)).prodMk (hU.measurable (Sum.inr J))
    have hqlaw : HasLaw (fun ω J ↦ q J ω)
        (Measure.infinitePi fun _ : SetIndex ℕ (2 : ℕ) ↦ (volume : Measure I).prod volume) P :=
      hasLaw_pairedFamily_of_isUniformFamily hU
    have hqone (J : SetIndex ℕ (2 : ℕ)) : HasLaw (q J) ((volume : Measure I).prod volume) P :=
      (measurePreserving_eval_infinitePi (fun _ : SetIndex ℕ (2 : ℕ) ↦
        (volume : Measure I).prod volume) J).hasLaw.comp hqlaw
    have hqindep : iIndepFun q P := iIndepFun_pairedFamily_of_isUniformFamily hU
    have ha : ∀ n, Measurable (a n) := measurable_sectionsCoding hT.measurable hU'.measurable hV.measurable
    have hout : IsUniformFamily (fun (J : SetIndex ℕ (2 : ℕ)) ω ↦ a.codedArray (fun K ↦ q K ω) J) P := by
      apply isUniformFamily_codedArray_of_sections hqm hqone hqindep ha
      · simpa only [a, rootSection_sectionsCoding] using hT
      · simpa only [a, vertexSection_sectionsCoding] using hU'
      · simpa only [a, edgeSection_sectionsCoding] using hV
    refine ⟨fun J ω ↦ a.codedArray (fun K ↦ q K ω) J, hout, ?_⟩
    intro i j hij
    have h := hEq i j hij
    filter_upwards [h] with ω hω
    simpa only [a, q, sectionsCoding_codedArray_empty, sectionsCoding_codedArray_single,
      sectionsCoding_codedArray_pair _ _ hVs _ hij] using hω
  tfae_finish

end Kallenberg.Internal.Exchangeability
