/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.BoxIntegral.Partition.Additive
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: multivariate distribution functions (4.3, 4.25, 4.26)

Lemmas for the proofs of the statements of [kallenberg2021], Chapter 4. The box increment is
restated here as `Kallenberg.Internal.Process.boxIncr` on `ι → ℝ` for a finite type `ι` (its body is
the body of `MeasureTheory.boxIncrement`, so the two agree by definition for `ι = Fin d`). The
measure of a right-continuous function with non-negative increments is built by Carathéodory's
extension (`MeasureTheory.AddContent.measure`) from the additive content on boxes given by a
box-additive map (`BoxIntegral.BoxAdditiveMap`), whose σ-subadditivity follows from compactness and
right-continuity. -/

@[expose] public section

open Set Filter MeasureTheory BoxIntegral
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Process

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The box increment and its splitting -/

/-- The box increment of `F` over the box with corners `x, y`: the sum over the sets `s` of
coordinates taken at the lower corner `x` (the others at `y`) of `(-1) ^ #s * F (vertex)`. Same body
as `MeasureTheory.boxIncrement` ([kallenberg2021], before Theorem 4.25). -/
noncomputable def boxIncr (F : (ι → ℝ) → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ s : Finset ι, (-1) ^ s.card * F fun k ↦ if k ∈ s then x k else y k

/-- Splitting a box by the hyperplane `{z | z i = c}` splits its increment. -/
theorem boxIncr_split (F : (ι → ℝ) → ℝ) (x y : ι → ℝ) (i : ι) (c : ℝ) :
    boxIncr F x y =
      boxIncr F x (Function.update y i c) + boxIncr F (Function.update x i c) y := by
  have huniv : (Finset.univ : Finset ι) = insert i (Finset.univ.erase i) :=
    (Finset.insert_erase (Finset.mem_univ i)).symm
  simp only [boxIncr]
  rw [← Finset.powerset_univ, huniv]
  simp only [Finset.sum_powerset_insert (Finset.notMem_erase i _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hit : i ∉ t := fun h ↦ Finset.notMem_erase i _ (Finset.mem_powerset.1 ht h)
  have e1 : F (fun k ↦ if k ∈ t then x k else y k) =
      F (fun k ↦ if k ∈ t then Function.update x i c k else y k) := by
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp [hit]
    · simp [Function.update_of_ne hk]
  have e2 : F (fun k ↦ if k ∈ insert i t then x k else y k) =
      F (fun k ↦ if k ∈ insert i t then x k else Function.update y i c k) := by
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  have e3 : F (fun k ↦ if k ∈ t then x k else Function.update y i c k) =
      F (fun k ↦ if k ∈ insert i t then Function.update x i c k else y k) := by
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp [hit]
    · simp [Finset.mem_insert, hk]
  rw [e1, e2, e3, Finset.card_insert_of_notMem hit, pow_succ]
  ring

/-- The box increment vanishes on a degenerate box. -/
theorem boxIncr_eq_zero_of_eq (F : (ι → ℝ) → ℝ) {x y : ι → ℝ} {k : ι} (hk : x k = y k) :
    boxIncr F x y = 0 := by
  have h := boxIncr_split F x y k (x k)
  have h1 : Function.update y k (x k) = y := by rw [hk]; exact Function.update_eq_self k y
  have h2 : Function.update x k (x k) = x := Function.update_eq_self k x
  rw [h1, h2] at h
  linarith

/-- The box increment commutes with multiplication of the function by a constant. -/
theorem boxIncr_const_mul (c : ℝ) (F : (ι → ℝ) → ℝ) (x y : ι → ℝ) :
    boxIncr (fun z ↦ c * F z) x y = c * boxIncr F x y := by
  simp only [boxIncr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The box increment as a box-additive map. -/
noncomputable def boxIncrAdditive (F : (ι → ℝ) → ℝ) : BoxAdditiveMap ι ℝ ⊤ :=
  BoxAdditiveMap.ofMapSplitAdd (fun I ↦ boxIncr F I.lower I.upper) ⊤ fun I _ i c hc ↦ by
    rw [Box.splitLower_def hc, Box.splitUpper_def hc]
    exact (boxIncr_split F I.lower I.upper i c).symm

/-- The value of `boxIncrAdditive F` on a box is the increment of `F` over it. -/
theorem boxIncrAdditive_apply (F : (ι → ℝ) → ℝ) (I : Box ι) :
    boxIncrAdditive F I = boxIncr F I.lower I.upper := rfl

end Kallenberg.Internal.Process

/-! ### Boxes as a semiring of sets, and the content of a box-additive map -/

namespace BoxIntegral

variable {ι : Type*} [Fintype ι]

/-- The boxes `(l, u]` of `ι → ℝ`, together with the empty set. -/
def boxSets (ι : Type*) : Set (Set (ι → ℝ)) :=
  Set.range (Box.withBotToSet (ι := ι))

omit [Fintype ι] in
/-- A box belongs to `boxSets ι`. -/
theorem coe_mem_boxSets (I : Box ι) : (I : Set (ι → ℝ)) ∈ boxSets ι := ⟨I, rfl⟩

omit [Fintype ι] in
/-- The empty set belongs to `boxSets ι`. -/
theorem empty_mem_boxSets : (∅ : Set (ι → ℝ)) ∈ boxSets ι := ⟨⊥, rfl⟩

/-- The boxes of `ι → ℝ` (with `∅`) form a semiring of sets. -/
theorem isSetSemiring_boxSets : IsSetSemiring (boxSets ι) where
  empty_mem := empty_mem_boxSets
  inter_mem := by
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩
    exact ⟨I ⊓ J, Box.coe_inf I J⟩
  sdiff_eq_sUnion' := by
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩
    induction I using WithBot.recBotCoe with
    | bot => exact ⟨∅, by simp, by simp, by simp⟩
    | coe I =>
      have hinter := Box.coe_inf (I : WithBot (Box ι)) J
      induction h : (I : WithBot (Box ι)) ⊓ J using WithBot.recBotCoe with
      | bot =>
        refine ⟨{(I : Set (ι → ℝ))}, by simpa using coe_mem_boxSets I, by simp, ?_⟩
        rw [h, Box.coe_bot] at hinter
        simp only [Finset.coe_singleton, sUnion_singleton, Box.coe_coe]
        exact sdiff_eq_left.2 (Set.disjoint_iff_inter_eq_empty.2 hinter.symm)
      | coe K =>
        have hK : K ≤ I := WithBot.coe_le_coe.1 (h ▸ inf_le_left)
        let π := (Prepartition.single I K hK).compl
        refine ⟨π.boxes.image fun J' : Box ι ↦ (J' : Set (ι → ℝ)), ?_, ?_, ?_⟩
        · intro u hu
          obtain ⟨J', -, rfl⟩ := Finset.mem_image.1 hu
          exact coe_mem_boxSets J'
        · intro u hu v hv huv
          obtain ⟨J₁, h₁, rfl⟩ := Finset.mem_image.1 hu
          obtain ⟨J₂, h₂, rfl⟩ := Finset.mem_image.1 hv
          exact π.disjoint_coe_of_mem h₁ h₂ fun h ↦ huv (by rw [h])
        · have hU : ⋃₀ ↑(π.boxes.image fun J' : Box ι ↦ (J' : Set (ι → ℝ))) = π.iUnion := by
            rw [Finset.coe_image, sUnion_image, Prepartition.iUnion_def']
            rfl
          rw [hU, Prepartition.iUnion_compl, Prepartition.iUnion_single]
          rw [h] at hinter
          simp only [Box.coe_coe] at hinter ⊢
          rw [hinter, Set.sdiff_self_inter]

/-- The value on sets of the content of a function on boxes (`0` on sets that are not boxes). -/
noncomputable def boxContentFun (f : Box ι → ℝ) (s : Set (ι → ℝ)) : ℝ≥0∞ :=
  open scoped Classical in
  if h : ∃ I : Box ι, (I : Set (ι → ℝ)) = s then ENNReal.ofReal (f h.choose) else 0

omit [Fintype ι] in
/-- On a box, `boxContentFun f` is `ENNReal.ofReal` of the value of `f`. -/
theorem boxContentFun_coe (f : Box ι → ℝ) (I : Box ι) :
    boxContentFun f I = ENNReal.ofReal (f I) := by
  have h : ∃ J : Box ι, (J : Set (ι → ℝ)) = I := ⟨I, rfl⟩
  rw [boxContentFun, dite_eq_left_of_eq_true (eq_true h), Box.injective_coe h.choose_spec]

omit [Fintype ι] in
/-- `boxContentFun f` vanishes on the sets that are not boxes. -/
theorem boxContentFun_of_notMem (f : Box ι → ℝ) {s : Set (ι → ℝ)}
    (hs : s ∉ Set.range ((↑) : Box ι → Set (ι → ℝ))) : boxContentFun f s = 0 :=
  dite_eq_right_of_eq_false (eq_false fun ⟨I, hI⟩ ↦ hs ⟨I, hI⟩)

omit [Fintype ι] in
/-- `boxContentFun f` vanishes on the empty set. -/
theorem boxContentFun_empty (f : Box ι → ℝ) : boxContentFun f ∅ = 0 :=
  boxContentFun_of_notMem f fun ⟨I, hI⟩ ↦ I.coe_ne_empty hI

/-- The additive content on boxes of a non-negative box-additive map. -/
noncomputable def BoxAdditiveMap.toAddContent (f : BoxAdditiveMap ι ℝ ⊤) (hf : ∀ I, 0 ≤ f I) :
    AddContent ℝ≥0∞ (boxSets ι) where
  toFun := boxContentFun f
  empty' := boxContentFun_empty f
  sUnion' := by
    classical
    intro S hS hdis hmem
    obtain ⟨B, hB⟩ := hmem
    induction B using WithBot.recBotCoe with
    | bot =>
      rw [Box.coe_bot, eq_comm, sUnion_eq_empty] at hB
      rw [sUnion_eq_empty.2 hB, boxContentFun_empty]
      exact (Finset.sum_eq_zero fun u hu ↦ by rw [hB u hu, boxContentFun_empty]).symm
    | coe B =>
      rw [Box.coe_coe] at hB
      have hinj : Set.InjOn (Box.toSet (ι := ι)) (Box.toSet ⁻¹' (S : Set (Set (ι → ℝ)))) :=
        Box.injective_coe.injOn
      let π : Prepartition B :=
        { boxes := S.preimage Box.toSet hinj
          le_of_mem' := fun J hJ ↦ by
            rw [Finset.mem_preimage] at hJ
            rw [← Box.coe_subset_coe, hB]
            exact subset_sUnion_of_mem hJ
          pairwiseDisjoint := fun J₁ h₁ J₂ h₂ hne ↦ by
            rw [Finset.mem_coe, Finset.mem_preimage] at h₁ h₂
            exact hdis h₁ h₂ fun h ↦ hne (Box.injective_coe h) }
      have hπ : π.IsPartition := by
        intro x hx
        rw [← Box.mem_coe, hB] at hx
        obtain ⟨u, hu, hxu⟩ := hx
        obtain ⟨W, hW⟩ := hS hu
        induction W using WithBot.recBotCoe with
        | bot => rw [← hW] at hxu; exact absurd hxu (by simp)
        | coe J =>
          rw [Box.coe_coe] at hW
          refine ⟨J, ?_, ?_⟩
          · change J ∈ S.preimage Box.toSet hinj
            rw [Finset.mem_preimage, hW]
            exact hu
          · rw [← Box.mem_coe, hW]
            exact hxu
      have hsum := f.sum_partition_boxes le_top hπ
      change boxContentFun f (⋃₀ ↑S) = ∑ u ∈ S, boxContentFun f u
      rw [← hB, boxContentFun_coe, ← hsum, ENNReal.ofReal_sum_of_nonneg fun J _ ↦ hf J]
      rw [← Finset.sum_preimage Box.toSet S hinj (boxContentFun f)
        fun u _ hu ↦ boxContentFun_of_notMem f hu]
      exact Finset.sum_congr rfl fun J _ ↦ (boxContentFun_coe f J).symm

omit [Fintype ι] in
/-- The content of a non-negative box-additive map on a box. -/
theorem BoxAdditiveMap.toAddContent_coe (f : BoxAdditiveMap ι ℝ ⊤) (hf : ∀ I, 0 ≤ f I)
    (I : Box ι) : f.toAddContent hf I = ENNReal.ofReal (f I) :=
  boxContentFun_coe f I

/-- The content of a non-negative box-additive map is σ-subadditive as soon as every box is
approximated from inside by closed boxes and from outside by open boxes (in the values of `f`). -/
theorem BoxAdditiveMap.isSigmaSubadditive_toAddContent (f : BoxAdditiveMap ι ℝ ⊤)
    (hf : ∀ I, 0 ≤ f I)
    (hin : ∀ (I : Box ι) (ε : ℝ), 0 < ε → ∃ J : Box ι, Box.Icc J ⊆ I ∧ f I ≤ f J + ε)
    (hout : ∀ (I : Box ι) (ε : ℝ), 0 < ε →
      ∃ J : Box ι, (I : Set (ι → ℝ)) ⊆ univ.pi (fun k ↦ Ioo (J.lower k) (J.upper k)) ∧
        f J ≤ f I + ε) :
    (f.toAddContent hf).IsSigmaSubadditive := by
  intro s hs hU
  set m := f.toAddContent hf with hm
  obtain ⟨B, hB⟩ := hU
  induction B using WithBot.recBotCoe with
  | bot =>
    rw [Box.coe_bot] at hB
    rw [← hB, addContent_empty]
    exact zero_le
  | coe B =>
    rw [Box.coe_coe] at hB
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set η : ℝ≥0 := ε / 2 with hη_def
    have hη : 0 < η := by positivity
    obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable
      (ENNReal.coe_ne_zero.2 hη.ne') ℕ
    obtain ⟨B', hB'B, hB'f⟩ := hin B η hη
    have key : ∀ i, ∃ V : Set (ι → ℝ), ∃ G : WithBot (Box ι), IsOpen V ∧ s i ⊆ V ∧
        V ⊆ G ∧ m G ≤ m (s i) + δ i := by
      intro i
      obtain ⟨W, hW⟩ := hs i
      induction W using WithBot.recBotCoe with
      | bot =>
        rw [Box.coe_bot] at hW
        refine ⟨∅, ⊥, isOpen_empty, hW ▸ subset_rfl, empty_subset _, ?_⟩
        rw [Box.coe_bot, addContent_empty]
        exact zero_le
      | coe J =>
        rw [Box.coe_coe] at hW
        obtain ⟨J', hJJ', hJ'f⟩ := hout J (δ i) (by exact_mod_cast hδpos i)
        refine ⟨_, J', isOpen_set_pi finite_univ fun k _ ↦ isOpen_Ioo, hW ▸ hJJ', ?_, ?_⟩
        · rw [Box.coe_coe]
          exact fun x hx ↦ (Box.mem_coe _).2 ((Box.mem_def _).2 fun k ↦
            Ioo_subset_Ioc_self (hx k (mem_univ k)))
        · rw [Box.coe_coe, ← hW, hm, toAddContent_coe, toAddContent_coe]
          calc ENNReal.ofReal (f J') ≤ ENNReal.ofReal (f J + δ i) :=
                ENNReal.ofReal_le_ofReal hJ'f
            _ = ENNReal.ofReal (f J) + δ i := by
                rw [ENNReal.ofReal_add (hf J) (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    choose V G hVo hsV hVG hGm using key
    have hcov : Box.Icc B' ⊆ ⋃ i, V i := by
      intro x hx
      have hx' : x ∈ ⋃ i, s i := hB ▸ hB'B hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
      exact mem_iUnion.2 ⟨i, hsV i hi⟩
    obtain ⟨t, ht⟩ := (Box.isCompact_Icc B').elim_finite_subcover V hVo hcov
    classical
    have hB'sub : (B' : Set (ι → ℝ)) ⊆ ⋃₀ ↑(t.image fun i ↦ (G i : Set (ι → ℝ))) := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (Box.coe_subset_Icc hx))
      exact ⟨G i, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi), hVG i hxi⟩
    have h1 : m B' ≤ ∑ u ∈ t.image fun i ↦ (G i : Set (ι → ℝ)), m u := by
      refine addContent_le_sum_of_subset_sUnion isSetSemiring_boxSets ?_ (coe_mem_boxSets B')
        hB'sub
      intro u hu
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
      exact ⟨G i, rfl⟩
    have h2 : ∑ u ∈ t.image fun i ↦ (G i : Set (ι → ℝ)), m u ≤ ∑ i ∈ t, m (G i) :=
      Finset.sum_image_le_of_nonneg fun _ _ ↦ zero_le
    have h3 : ∑ i ∈ t, m (G i) ≤ ∑' i, m (s i) + η := by
      calc ∑ i ∈ t, m (G i) ≤ ∑ i ∈ t, (m (s i) + δ i) := Finset.sum_le_sum fun i _ ↦ hGm i
        _ ≤ ∑' i, (m (s i) + δ i) := ENNReal.sum_le_tsum _
        _ = ∑' i, m (s i) + ∑' i, (δ i : ℝ≥0∞) := ENNReal.tsum_add
        _ ≤ ∑' i, m (s i) + η := by gcongr
    have h4 : m B ≤ m B' + η := by
      rw [hm, toAddContent_coe, toAddContent_coe]
      calc ENNReal.ofReal (f B) ≤ ENNReal.ofReal (f B' + η) := ENNReal.ofReal_le_ofReal hB'f
        _ = ENNReal.ofReal (f B') + η := by
            rw [ENNReal.ofReal_add (hf B') (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    calc m (⋃ i, s i) = m B := by rw [← hB]
      _ ≤ m B' + η := h4
      _ ≤ ∑' i, m (s i) + η + η := by gcongr; exact h1.trans (h2.trans h3)
      _ = ∑' i, m (s i) + ε := by
          rw [add_assoc, ← ENNReal.coe_add, hη_def, add_halves]

/-- `|z k| ≤ ‖z‖` for the sup norm on `ι → ℝ`. -/
theorem abs_apply_le_norm (z : ι → ℝ) (k : ι) : |z k| ≤ ‖z‖ :=
  (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm z k)

/-- The boxes generate the product σ-algebra of `ι → ℝ`. -/
theorem generateFrom_boxSets :
    (MeasurableSpace.pi : MeasurableSpace (ι → ℝ)) =
      MeasurableSpace.generateFrom (boxSets ι) := by
  classical
  refine le_antisymm (iSup_le fun k ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
  · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iic,
      MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    have hset : (fun x : ι → ℝ ↦ x k) ⁻¹' Iic c = ⋃ n : ℕ,
        ((Box.mk' (fun _ ↦ -(n : ℝ)) (Function.update (fun _ ↦ (n : ℝ)) k c) :
          WithBot (Box ι)) : Set (ι → ℝ)) := by
      ext z
      simp only [mem_preimage, mem_Iic, mem_iUnion, Box.coe_mk', mem_univ_pi, mem_Ioc]
      constructor
      · intro hz
        obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
        refine ⟨n, fun j ↦ ⟨?_, ?_⟩⟩
        · linarith [(abs_le.1 (abs_apply_le_norm z j)).1]
        · by_cases hj : j = k
          · subst hj
            simpa using hz
          · rw [Function.update_of_ne hj]
            linarith [(abs_le.1 (abs_apply_le_norm z j)).2]
      · rintro ⟨n, hn⟩
        simpa using (hn k).2
    rw [hset]
    exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩
  · rintro _ ⟨I, rfl⟩
    induction I using WithBot.recBotCoe with
    | bot => exact MeasurableSet.empty
    | coe I =>
      rw [Box.coe_coe, Box.coe_eq_pi]
      exact MeasurableSet.univ_pi fun k ↦ measurableSet_Ioc

/-- Two measures on `ι → ℝ` that agree and are finite on boxes are equal. -/
theorem ext_of_boxes {μ ν : Measure (ι → ℝ)} (h : ∀ I : Box ι, μ I = ν I)
    (hfin : ∀ I : Box ι, μ I ≠ ∞) : μ = ν := by
  let B : ℕ → Box ι := fun n ↦
    ⟨fun _ ↦ -((n : ℝ) + 1), fun _ ↦ (n : ℝ) + 1, fun _ ↦ by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]⟩
  refine Measure.ext_of_generateFrom_of_iUnion (boxSets ι) (fun n ↦ (B n : Set (ι → ℝ)))
    generateFrom_boxSets isSetSemiring_boxSets.isPiSystem ?_ (fun n ↦ coe_mem_boxSets _)
    (fun n ↦ hfin _) ?_
  · refine eq_univ_of_forall fun z ↦ mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    refine ⟨n, (Box.mem_coe _).2 ((Box.mem_def _).2 fun j ↦ ⟨?_, ?_⟩)⟩
    · change -((n : ℝ) + 1) < z j
      linarith [(abs_le.1 (abs_apply_le_norm z j)).1]
    · change z j ≤ (n : ℝ) + 1
      linarith [(abs_le.1 (abs_apply_le_norm z j)).2]
  · rintro _ ⟨I, rfl⟩
    induction I using WithBot.recBotCoe with
    | bot => simp
    | coe I => exact h I

end BoxIntegral

namespace Kallenberg.Internal.Process

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Right-continuity and the measure of a distribution function -/

/-- The box increment of a right-continuous function is continuous when the corners approach
their limits from above. -/
theorem tendsto_boxIncr {α : Type*} {l : Filter α} {F : (ι → ℝ) → ℝ}
    (hF : ∀ z, ContinuousWithinAt F (Ici z) z) {x y : ι → ℝ} {a b : α → ι → ℝ}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) (hax : ∀ᶠ t in l, x ≤ a t)
    (hby : ∀ᶠ t in l, y ≤ b t) :
    Tendsto (fun t ↦ boxIncr F (a t) (b t)) l (𝓝 (boxIncr F x y)) := by
  unfold boxIncr
  refine tendsto_finsetSum _ fun s _ ↦ Tendsto.const_mul _ ?_
  refine (hF _).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · refine tendsto_pi_nhds.2 fun k ↦ ?_
    by_cases hk : k ∈ s
    · simpa [hk] using tendsto_pi_nhds.1 ha k
    · simpa [hk] using tendsto_pi_nhds.1 hb k
  · filter_upwards [hax, hby] with t hat hbt
    rw [mem_Ici]
    intro k
    by_cases hk : k ∈ s
    · simpa [hk] using hat k
    · simpa [hk] using hbt k

/-- A box is approximated from inside by closed boxes, in the values of the increment of a
right-continuous function. -/
theorem boxIncr_inner {F : (ι → ℝ) → ℝ} (hF : ∀ z, ContinuousWithinAt F (Ici z) z) (I : Box ι)
    (ε : ℝ) (hε : 0 < ε) : ∃ J : Box ι, Box.Icc J ⊆ I ∧
      boxIncrAdditive F I ≤ boxIncrAdditive F J + ε := by
  have ha : Tendsto (fun t : ℝ ↦ fun k ↦ I.lower k + t) (𝓝[>] 0) (𝓝 I.lower) := by
    refine ((continuous_pi fun k ↦ continuous_const.add continuous_id).tendsto' 0 I.lower
      ?_).mono_left nhdsWithin_le_nhds
    funext k
    simp
  have hT : Tendsto (fun t : ℝ ↦ boxIncr F (fun k ↦ I.lower k + t) I.upper) (𝓝[>] 0)
      (𝓝 (boxIncr F I.lower I.upper)) := by
    refine tendsto_boxIncr hF ha tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ le_rfl)
    filter_upwards [self_mem_nhdsWithin] with t ht k
    have : (0 : ℝ) < t := ht
    simp only
    linarith
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      boxIncr F I.lower I.upper - ε < boxIncr F (fun k ↦ I.lower k + t) I.upper :=
    hT.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, t < I.upper k - I.lower k := by
    rw [eventually_all]
    intro k
    exact eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (sub_pos.2 (I.lower_lt_upper k)))
  obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  have ht3' : (0 : ℝ) < t := ht3
  refine ⟨⟨fun k ↦ I.lower k + t, I.upper, fun k ↦ by linarith [ht2 k]⟩, ?_, ?_⟩
  · intro z hz
    rw [Box.Icc_def] at hz
    refine (Box.mem_coe _).2 ((Box.mem_def _).2 fun k ↦ ⟨?_, hz.2 k⟩)
    have := hz.1 k
    simp only at this
    linarith
  · change boxIncr F I.lower I.upper ≤ boxIncr F (fun k ↦ I.lower k + t) I.upper + ε
    linarith

/-- A box is approximated from outside by open boxes, in the values of the increment of a
right-continuous function. -/
theorem boxIncr_outer {F : (ι → ℝ) → ℝ} (hF : ∀ z, ContinuousWithinAt F (Ici z) z) (I : Box ι)
    (ε : ℝ) (hε : 0 < ε) : ∃ J : Box ι,
      (I : Set (ι → ℝ)) ⊆ univ.pi (fun k ↦ Ioo (J.lower k) (J.upper k)) ∧
      boxIncrAdditive F J ≤ boxIncrAdditive F I + ε := by
  have hb : Tendsto (fun t : ℝ ↦ fun k ↦ I.upper k + t) (𝓝[>] 0) (𝓝 I.upper) := by
    refine ((continuous_pi fun k ↦ continuous_const.add continuous_id).tendsto' 0 I.upper
      ?_).mono_left nhdsWithin_le_nhds
    funext k
    simp
  have hT : Tendsto (fun t : ℝ ↦ boxIncr F I.lower (fun k ↦ I.upper k + t)) (𝓝[>] 0)
      (𝓝 (boxIncr F I.lower I.upper)) := by
    refine tendsto_boxIncr hF tendsto_const_nhds hb (Eventually.of_forall fun _ ↦ le_rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht k
    have : (0 : ℝ) < t := ht
    simp only
    linarith
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      boxIncr F I.lower (fun k ↦ I.upper k + t) < boxIncr F I.lower I.upper + ε :=
    hT.eventually (gt_mem_nhds (by linarith))
  obtain ⟨t, ht1, ht3⟩ := (h1.and self_mem_nhdsWithin).exists
  have ht3' : (0 : ℝ) < t := ht3
  refine ⟨⟨I.lower, fun k ↦ I.upper k + t, fun k ↦ by linarith [I.lower_lt_upper k]⟩, ?_, ?_⟩
  · intro z hz k _
    have hz' := (Box.mem_def _).1 ((Box.mem_coe _).1 hz) k
    exact ⟨hz'.1, by simp only; linarith [hz'.2]⟩
  · change boxIncr F I.lower (fun k ↦ I.upper k + t) ≤ boxIncr F I.lower I.upper + ε
    linarith

/-- [kallenberg2021], before Theorem 4.25: a right-continuous `F` on `ι → ℝ` with non-negative
increments over the non-degenerate boxes has exactly one measure `μ` with `μ (x, y] = F(x, y]` for
all `x ≤ y`. -/
theorem existsUnique_measure_boxIncr (F : (ι → ℝ) → ℝ)
    (hF : ∀ x, ContinuousWithinAt F (Ici x) x)
    (hinc : ∀ x y : ι → ℝ, (∀ k, x k < y k) → 0 ≤ boxIncr F x y) :
    ∃! μ : Measure (ι → ℝ), ∀ x y : ι → ℝ, x ≤ y →
      μ (univ.pi fun k ↦ Ioc (x k) (y k)) = ENNReal.ofReal (boxIncr F x y) := by
  have hf : ∀ I : Box ι, 0 ≤ boxIncrAdditive F I := fun I ↦ hinc _ _ I.lower_lt_upper
  set m := (boxIncrAdditive F).toAddContent hf
  have hσ : m.IsSigmaSubadditive :=
    (boxIncrAdditive F).isSigmaSubadditive_toAddContent hf (boxIncr_inner hF) (boxIncr_outer hF)
  let μ := m.measure isSetSemiring_boxSets generateFrom_boxSets.le hσ
  have hμ : ∀ I : Box ι, μ I = ENNReal.ofReal (boxIncr F I.lower I.upper) := fun I ↦ by
    rw [AddContent.measure_eq m isSetSemiring_boxSets generateFrom_boxSets hσ
      (coe_mem_boxSets I)]
    exact BoxAdditiveMap.toAddContent_coe _ _ I
  have key : ∀ ν : Measure (ι → ℝ), (∀ x y : ι → ℝ, x ≤ y →
      ν (univ.pi fun k ↦ Ioc (x k) (y k)) = ENNReal.ofReal (boxIncr F x y)) ↔
      ∀ I : Box ι, ν I = ENNReal.ofReal (boxIncr F I.lower I.upper) := by
    intro ν
    constructor
    · intro h I
      rw [Box.coe_eq_pi]
      exact h _ _ I.lower_le_upper
    · intro h x y hxy
      by_cases hlt : ∀ k, x k < y k
      · have := h ⟨x, y, hlt⟩
        rwa [Box.coe_eq_pi] at this
      · push Not at hlt
        obtain ⟨k, hk⟩ := hlt
        have hk' : x k = y k := le_antisymm (hxy k) hk
        have hempty : (univ.pi fun k ↦ Ioc (x k) (y k)) = ∅ :=
          univ_pi_eq_empty (i := k) (Ioc_eq_empty (not_lt.2 hk))
        rw [hempty, measure_empty, boxIncr_eq_zero_of_eq F hk', ENNReal.ofReal_zero]
  refine ⟨μ, (key μ).2 hμ, fun ν hν ↦ ?_⟩
  refine ext_of_boxes (fun I ↦ ?_) (fun I ↦ ?_)
  · rw [(key ν).1 hν I, hμ I]
  · rw [(key ν).1 hν I]
    exact ENNReal.ofReal_ne_top

/-- [kallenberg2021], Corollary 4.26, with an arbitrary constant `c` in front of the increment
(the printed sign is `c = (-1) ^ d`): a right-continuous `F` with `c F(x, y] ≥ 0` over the
non-degenerate boxes has a measure `μ` with `μ (x, y] = c F(x, y]` for all `x ≤ y`. -/
theorem exists_measure_of_nonneg_const_mul_boxIncr (c : ℝ) (F : (ι → ℝ) → ℝ)
    (hF : ∀ x, ContinuousWithinAt F (Ici x) x)
    (hinc : ∀ x y : ι → ℝ, (∀ k, x k < y k) → 0 ≤ c * boxIncr F x y) :
    ∃ μ : Measure (ι → ℝ), ∀ x y : ι → ℝ, x ≤ y →
      μ (univ.pi fun k ↦ Ioc (x k) (y k)) = ENNReal.ofReal (c * boxIncr F x y) := by
  obtain ⟨μ, hμ, -⟩ := existsUnique_measure_boxIncr (fun z ↦ c * F z)
    (fun x ↦ continuousWithinAt_const.mul (hF x))
    (fun x y h ↦ (boxIncr_const_mul c F x y).symm ▸ hinc x y h)
  exact ⟨μ, fun x y h ↦ (hμ x y h).trans (by rw [boxIncr_const_mul])⟩

/-! ### Distribution functions of finite measures -/

/-- Inclusion–exclusion: the box increment of the distribution function of a finite measure on
`ι → ℝ` is the measure of the box. -/
theorem boxIncr_measureReal_Iic (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] {x y : ι → ℝ}
    (hxy : x ≤ y) :
    boxIncr (fun v ↦ μ.real (Iic v)) x y = μ.real (univ.pi fun k ↦ Ioc (x k) (y k)) := by
  have hpt : ∀ z : ι → ℝ, ∑ s : Finset ι, (-1) ^ s.card *
      (Iic fun k ↦ if k ∈ s then x k else y k).indicator (1 : (ι → ℝ) → ℝ) z =
      (univ.pi fun k ↦ Ioc (x k) (y k)).indicator (1 : (ι → ℝ) → ℝ) z := by
    intro z
    let a : ι → ℝ := fun k ↦ if z k ≤ x k then 1 else 0
    let b : ι → ℝ := fun k ↦ if z k ≤ y k then 1 else 0
    have h1 : ∀ s : Finset ι, (Iic fun k ↦ if k ∈ s then x k else y k).indicator
        (1 : (ι → ℝ) → ℝ) z = ∏ k, s.piecewise a b k := by
      intro s
      by_cases hz : z ∈ Iic fun k ↦ if k ∈ s then x k else y k
      · rw [indicator_of_mem hz, Pi.one_apply]
        refine (Finset.prod_eq_one fun k _ ↦ ?_).symm
        have hzk : z k ≤ if k ∈ s then x k else y k := hz k
        by_cases hk : k ∈ s
        · rw [ite_eq_left hk] at hzk
          rw [Finset.piecewise_eq_of_mem _ _ _ hk]
          exact ite_eq_left hzk
        · rw [ite_eq_right hk] at hzk
          rw [Finset.piecewise_eq_of_notMem _ _ _ hk]
          exact ite_eq_left hzk
      · rw [indicator_of_notMem hz]
        have : ∃ k, ¬ z k ≤ if k ∈ s then x k else y k := by
          by_contra hcon
          push Not at hcon
          exact hz fun k ↦ hcon k
        obtain ⟨k, hk⟩ := this
        refine (Finset.prod_eq_zero (Finset.mem_univ k) ?_).symm
        by_cases hks : k ∈ s
        · rw [ite_eq_left hks] at hk
          rw [Finset.piecewise_eq_of_mem _ _ _ hks]
          exact ite_eq_right hk
        · rw [ite_eq_right hks] at hk
          rw [Finset.piecewise_eq_of_notMem _ _ _ hks]
          exact ite_eq_right hk
    have h2 : (univ.pi fun k ↦ Ioc (x k) (y k)).indicator (1 : (ι → ℝ) → ℝ) z =
        ∏ k, (b k - a k) := by
      by_cases hz : z ∈ univ.pi fun k ↦ Ioc (x k) (y k)
      · rw [indicator_of_mem hz, Pi.one_apply]
        refine (Finset.prod_eq_one fun k _ ↦ ?_).symm
        have hzk := hz k (mem_univ k)
        change (if z k ≤ y k then (1 : ℝ) else 0) - (if z k ≤ x k then 1 else 0) = 1
        rw [ite_eq_left hzk.2, ite_eq_right (not_le.2 hzk.1)]
        norm_num
      · rw [indicator_of_notMem hz]
        have : ∃ k, z k ∉ Ioc (x k) (y k) := by
          by_contra hcon
          push Not at hcon
          exact hz fun k _ ↦ hcon k
        obtain ⟨k, hk⟩ := this
        refine (Finset.prod_eq_zero (Finset.mem_univ k) ?_).symm
        change (if z k ≤ y k then (1 : ℝ) else 0) - (if z k ≤ x k then 1 else 0) = 0
        rw [mem_Ioc, not_and_or, not_lt] at hk
        rcases hk with hk | hk
        · rw [ite_eq_left hk, ite_eq_left (hk.trans (hxy k))]
          norm_num
        · rw [ite_eq_right hk, ite_eq_right fun h ↦ hk (h.trans (hxy k))]
          norm_num
    rw [h2, Finset.prod_sub, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [h1, Finset.prod_piecewise, Finset.univ_inter]
    ring
  simp only [boxIncr]
  have hint : ∀ v : ι → ℝ, μ.real (Iic v) = ∫ z, (Iic v).indicator (1 : (ι → ℝ) → ℝ) z ∂μ :=
    fun v ↦ (integral_indicator_one measurableSet_Iic).symm
  simp_rw [hint]
  rw [← integral_indicator_one (MeasurableSet.univ_pi fun k ↦ measurableSet_Ioc)]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun s _ ↦ ?_]
  · exact integral_congr_ae (Eventually.of_forall hpt)
  · exact ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul _

omit [Fintype ι] [DecidableEq ι] in
/-- The distribution function of a finite measure on `ι → ℝ` is monotone. -/
theorem monotone_measureReal_Iic (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] :
    Monotone fun v : ι → ℝ ↦ μ.real (Iic v) :=
  fun _ _ h ↦ measureReal_mono (Iic_subset_Iic.2 h)

omit [DecidableEq ι] in
/-- The distribution function of a finite measure on `ι → ℝ` is right-continuous. -/
theorem continuousWithinAt_measureReal_Iic (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ]
    (x : ι → ℝ) : ContinuousWithinAt (fun v ↦ μ.real (Iic v)) (Ici x) x := by
  set G := fun v : ι → ℝ ↦ μ.real (Iic v) with hG
  have hlim : Tendsto (fun n : ℕ ↦ G (fun k ↦ x k + 1 / ((n : ℝ) + 1))) atTop (𝓝 (G x)) := by
    have h := tendsto_measure_iInter_atTop (μ := μ)
      (s := fun n : ℕ ↦ Iic (fun k ↦ x k + 1 / ((n : ℝ) + 1)))
      (fun n ↦ measurableSet_Iic.nullMeasurableSet)
      (fun n m hnm ↦ Iic_subset_Iic.2 fun k ↦ add_le_add_right (Nat.one_div_le_one_div hnm) _)
      ⟨0, measure_ne_top _ _⟩
    have hI : ⋂ n : ℕ, Iic (fun k ↦ x k + 1 / ((n : ℝ) + 1)) = Iic x := by
      ext z
      simp only [mem_iInter, mem_Iic]
      constructor
      · intro h k
        have := ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (x k))
          fun n ↦ (h n k : z k ≤ x k + 1 / ((n : ℝ) + 1))
        simpa using this
      · intro h n k
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith [h k]
    rw [hI] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (by linarith : G x < G x + ε))).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun {z} hz hdist ↦ ?_⟩
  have hzle : z ≤ fun k ↦ x k + 1 / ((n : ℝ) + 1) := fun k ↦ by
    have := (dist_le_pi_dist z x k).trans_lt hdist
    rw [Real.dist_eq] at this
    linarith [le_abs_self (z k - x k)]
  have h1 : G x ≤ G z := monotone_measureReal_Iic μ hz
  have h2 : G z ≤ G (fun k ↦ x k + 1 / ((n : ℝ) + 1)) := monotone_measureReal_Iic μ hzle
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

omit [DecidableEq ι] in
/-- The sets `Iic (n, …, n)` exhaust `ι → ℝ`. -/
theorem iUnion_Iic_natCast : ⋃ n : ℕ, Iic (fun _ : ι ↦ (n : ℝ)) = univ := by
  refine eq_univ_of_forall fun z ↦ mem_iUnion.2 ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  exact ⟨n, fun k ↦ ((le_abs_self _).trans (BoxIntegral.abs_apply_le_norm z k)).trans hn.le⟩

omit [DecidableEq ι] in
/-- The constant vectors `(n, …, n)` tend to infinity in `ι → ℝ`. -/
theorem tendsto_const_natCast_atTop :
    Tendsto (fun n : ℕ ↦ fun _ : ι ↦ (n : ℝ)) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b ↦ ?_
  obtain ⟨i, hi⟩ := exists_nat_gt ‖b‖
  exact ⟨i, fun a ha k ↦ ((le_abs_self _).trans (BoxIntegral.abs_apply_le_norm b k)).trans
    (hi.le.trans (Nat.cast_le.2 ha))⟩

omit [DecidableEq ι] in
/-- The distribution function of a finite measure tends to its total mass at infinity. -/
theorem tendsto_measureReal_Iic_atTop (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] :
    Tendsto (fun v : ι → ℝ ↦ μ.real (Iic v)) atTop (𝓝 (μ.real univ)) := by
  have hlim : Tendsto (fun n : ℕ ↦ μ.real (Iic (fun _ : ι ↦ (n : ℝ)))) atTop
      (𝓝 (μ.real univ)) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) (s := fun n : ℕ ↦ Iic (fun _ : ι ↦ (n : ℝ)))
      (fun n m h ↦ Iic_subset_Iic.2 fun _ ↦ Nat.cast_le.2 h)
    rw [iUnion_Iic_natCast] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (fun _ : ι ↦ (n : ℝ))] with v hv
    exact hn.trans_le (monotone_measureReal_Iic μ hv)
  · exact Eventually.of_forall fun v ↦ (measureReal_mono (subset_univ _)).trans_lt ha

omit [Fintype ι] [DecidableEq ι] in
/-- The distribution function of a finite measure tends to `0` when one coordinate tends to
`-∞`. -/
theorem tendsto_measureReal_Iic_comap_atBot (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] (k : ι) :
    Tendsto (fun v : ι → ℝ ↦ μ.real (Iic v)) (comap (fun v ↦ v k) atBot) (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ μ.real {z : ι → ℝ | z k ≤ -(n : ℝ)}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ)
      (s := fun n : ℕ ↦ {z : ι → ℝ | z k ≤ -(n : ℝ)})
      (fun n ↦ (measurableSet_le (measurable_pi_apply k) measurable_const).nullMeasurableSet)
      (fun n m h z (hz : z k ≤ -(m : ℝ)) ↦
        (show z k ≤ -(n : ℝ) from hz.trans (neg_le_neg (Nat.cast_le.2 h))))
      ⟨0, measure_ne_top _ _⟩
    have hI : ⋂ n : ℕ, {z : ι → ℝ | z k ≤ -(n : ℝ)} = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (-z k)
      have h' : z k ≤ -(n : ℝ) := mem_iInter.1 hz n
      linarith
    rw [hI, measure_empty] at h
    have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at h'
    exact h'
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun v ↦ ha.trans_le measureReal_nonneg,
    fun a ha ↦ ?_⟩
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds ha)).exists
  refine mem_comap.2 ⟨Iic (-(n : ℝ)), Iic_mem_atBot _, fun v hv ↦ ?_⟩
  exact (measureReal_mono fun z (hz : z ≤ v) ↦
    (show z k ≤ -(n : ℝ) from (hz k).trans (show v k ≤ -(n : ℝ) from hv))).trans_lt hn

/-- If `F` tends to `0` when one coordinate tends to `-∞`, the increments of `F` over the boxes
`(y - n, y]` tend to `F y`. -/
theorem tendsto_boxIncr_sub_natCast (F : (ι → ℝ) → ℝ)
    (hbot : ∀ k, Tendsto F (comap (fun x : ι → ℝ ↦ x k) atBot) (𝓝 0)) (y : ι → ℝ) :
    Tendsto (fun n : ℕ ↦ boxIncr F (fun k ↦ y k - n) y) atTop (𝓝 (F y)) := by
  have h : ∀ s : Finset ι, Tendsto (fun n : ℕ ↦ (-1) ^ s.card *
      F (fun k ↦ if k ∈ s then y k - n else y k)) atTop (𝓝 (if s = ∅ then F y else 0)) := by
    intro s
    by_cases hs : s = ∅
    · subst hs
      simp
    · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.2 hs
      rw [ite_eq_right hs, ← mul_zero ((-1 : ℝ) ^ s.card)]
      refine Tendsto.const_mul _ ((hbot k).comp (tendsto_comap_iff.2 ?_))
      have h1 : Tendsto (fun n : ℕ ↦ -((n : ℝ) + -y k)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          (tendsto_atTop_add_const_right _ (-y k) tendsto_natCast_atTop_atTop)
      refine h1.congr fun n ↦ ?_
      simp only [Function.comp_apply, hk, ite_true]
      ring
  have := tendsto_finsetSum Finset.univ fun s _ ↦ h s
  simpa [boxIncr] using this

/-- [kallenberg2021], Theorem 4.25, on `ι → ℝ`. -/
theorem distribution_function_iff (F : (ι → ℝ) → ℝ) (hF : ∀ x, F x ∈ Icc 0 1) :
    (∃ μ : Measure (ι → ℝ), IsProbabilityMeasure μ ∧ ∀ x, F x = μ.real (Iic x)) ↔
      (∀ x, ContinuousWithinAt F (Ici x) x) ∧
        (Tendsto F atTop (𝓝 1) ∧ ∀ k, Tendsto F (comap (fun x : ι → ℝ ↦ x k) atBot) (𝓝 0)) ∧
        ∀ x y : ι → ℝ, (∀ k, x k < y k) → 0 ≤ boxIncr F x y := by
  constructor
  · rintro ⟨μ, hμ, hFμ⟩
    have hF' : F = fun v ↦ μ.real (Iic v) := funext hFμ
    subst hF'
    refine ⟨continuousWithinAt_measureReal_Iic μ, ⟨?_, tendsto_measureReal_Iic_comap_atBot μ⟩,
      fun x y hxy ↦ ?_⟩
    · simpa using tendsto_measureReal_Iic_atTop μ
    · rw [boxIncr_measureReal_Iic μ fun k ↦ (hxy k).le]
      exact measureReal_nonneg
  · rintro ⟨hrc, ⟨htop, hbot⟩, hinc⟩
    obtain ⟨μ, hμ, -⟩ := existsUnique_measure_boxIncr F hrc hinc
    have hIic : ∀ v, μ (Iic v) = ENNReal.ofReal (F v) := by
      intro v
      have h1 := tendsto_measure_iUnion_atTop (μ := μ)
        (s := fun n : ℕ ↦ univ.pi fun k ↦ Ioc (v k - n) (v k))
        (fun n m h ↦ pi_mono fun k _ ↦ Ioc_subset_Ioc (by linarith [(Nat.cast_le (α := ℝ)).2 h])
          le_rfl)
      have hU : ⋃ n : ℕ, (univ.pi fun k ↦ Ioc (v k - n) (v k)) = Iic v := by
        ext z
        simp only [mem_iUnion, mem_univ_pi, mem_Ioc, mem_Iic]
        constructor
        · rintro ⟨n, hn⟩ k
          exact (hn k).2
        · intro hz
          obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ + ‖z‖)
          refine ⟨n, fun k ↦ ⟨?_, hz k⟩⟩
          linarith [(abs_le.1 (BoxIntegral.abs_apply_le_norm v k)).2,
            (abs_le.1 (BoxIntegral.abs_apply_le_norm z k)).1]
      rw [hU] at h1
      have h2 : Tendsto (fun n : ℕ ↦ μ (univ.pi fun k ↦ Ioc (v k - n) (v k))) atTop
          (𝓝 (ENNReal.ofReal (F v))) := by
        refine (ENNReal.tendsto_ofReal (tendsto_boxIncr_sub_natCast F hbot v)).congr fun n ↦ ?_
        refine (hμ _ _ fun k ↦ ?_).symm
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith
      exact tendsto_nhds_unique h1 h2
    have huniv : μ univ = 1 := by
      have h1 := tendsto_measure_iUnion_atTop (μ := μ)
        (s := fun n : ℕ ↦ Iic (fun _ : ι ↦ (n : ℝ)))
        (fun n m h ↦ Iic_subset_Iic.2 fun _ ↦ Nat.cast_le.2 h)
      rw [iUnion_Iic_natCast] at h1
      have h2 : Tendsto (fun n : ℕ ↦ μ (Iic (fun _ : ι ↦ (n : ℝ)))) atTop (𝓝 1) := by
        have := ENNReal.tendsto_ofReal (htop.comp tendsto_const_natCast_atTop)
        rw [ENNReal.ofReal_one] at this
        exact this.congr fun n ↦ (hIic _).symm
      exact tendsto_nhds_unique h1 h2
    have hprob : IsProbabilityMeasure μ := ⟨huniv⟩
    refine ⟨μ, hprob, fun v ↦ ?_⟩
    rw [measureReal_def, hIic, ENNReal.toReal_ofReal (hF v).1]

omit [DecidableEq ι] in
/-- Finite measures on `ι → ℝ` with the same distribution function are equal. -/
theorem ext_of_measureReal_Iic (μ ν : Measure (ι → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v, μ.real (Iic v) = ν.real (Iic v)) : μ = ν := by
  classical
  have hG : (fun v ↦ μ.real (Iic v)) = fun v ↦ ν.real (Iic v) := funext h
  refine BoxIntegral.ext_of_boxes (fun I ↦ ?_) (fun I ↦ measure_ne_top μ _)
  rw [Box.coe_eq_pi]
  have h1 := boxIncr_measureReal_Iic μ I.lower_le_upper
  have h2 := boxIncr_measureReal_Iic ν I.lower_le_upper
  rw [hG, h2] at h1
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_toReal (measure_ne_top ν _)]
  exact congrArg ENNReal.ofReal h1.symm

omit [DecidableEq ι] in
/-- [kallenberg2021], Lemma 4.3, on `ι → ℝ`: two random vectors have the same law iff their
distribution functions agree. -/
theorem identDistrib_iff_measureReal_iInter_le_eq {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {ξ : Ω → ι → ℝ} {η : Ω' → ι → ℝ}
    (hξ : Measurable ξ) (hη : Measurable η) :
    ProbabilityTheory.IdentDistrib ξ η P P' ↔
      (fun x : ι → ℝ ↦ P.real (⋂ k, {ω | ξ ω k ≤ x k})) =
        fun x ↦ P'.real (⋂ k, {ω | η ω k ≤ x k}) := by
  have e1 : ∀ x : ι → ℝ, P.real (⋂ k, {ω | ξ ω k ≤ x k}) = (P.map ξ).real (Iic x) := fun x ↦ by
    rw [map_measureReal_apply hξ measurableSet_Iic]
    congr 1
    ext ω
    simp [Pi.le_def]
  have e2 : ∀ x : ι → ℝ, P'.real (⋂ k, {ω | η ω k ≤ x k}) = (P'.map η).real (Iic x) :=
    fun x ↦ by
      rw [map_measureReal_apply hη measurableSet_Iic]
      congr 1
      ext ω
      simp [Pi.le_def]
  simp_rw [e1, e2]
  constructor
  · intro h
    rw [h.map_eq]
  · intro h
    exact ⟨hξ.aemeasurable, hη.aemeasurable, ext_of_measureReal_Iic _ _ fun v ↦ congrFun h v⟩

end Kallenberg.Internal.Process
