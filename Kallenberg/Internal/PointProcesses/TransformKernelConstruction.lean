/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Auxiliary results: the transform kernel

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval
open Classical

namespace Kallenberg.Internal.PointProcesses

/-- The transform law depends only on the sum of the Dirac measures, for boundedly finite sums. -/
private lemma transformLaw_eq_of_sum_dirac_eq {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] [Bornology S]
    {ν : Kernel S T} [IsMarkovKernel ν]
    {ι κ : Type*} [Countable ι] [Countable κ] (s : ι → S) (s' : κ → S)
    (hsum : (Measure.sum fun i ↦ Measure.dirac (s i)) = (Measure.sum fun j ↦ Measure.dirac (s' j)))
    (hbf : (Measure.sum fun i ↦ Measure.dirac (s i)).IsBoundedlyFinite) :
    transformLaw s ν = transformLaw s' ν := by
  classical
  let A : S → Set ι := fun x => {i | s i = x}
  let B : S → Set κ := fun x => {j | s' j = x}
  have hbf' : (Measure.sum fun j ↦ Measure.dirac (s' j)).IsBoundedlyFinite := hsum ▸ hbf
  have hcard_eq : ∀ x : S, (A x).encard = (B x).encard := by
    intro x
    have h1 : (Measure.sum fun i ↦ Measure.dirac (s i)) {x} = (A x).encard :=
      sum_dirac_apply_eq_encard s (measurableSet_singleton x)
    have h2 : (Measure.sum fun j ↦ Measure.dirac (s' j)) {x} = (B x).encard :=
      sum_dirac_apply_eq_encard s' (measurableSet_singleton x)
    have h12 : ((A x).encard : ℝ≥0∞) = ((B x).encard : ℝ≥0∞) := by
      rw [← h1, hsum, h2]
    exact ENat.toENNReal_inj.mp h12
  have hfinA : ∀ x, (A x).Finite := by
    intro x
    rw [← Set.encard_lt_top_iff, ← ENat.toENNReal_lt_top]
    have h1 : (Measure.sum fun i ↦ Measure.dirac (s i)) {x} = (A x).encard :=
      sum_dirac_apply_eq_encard s (measurableSet_singleton x)
    rw [← h1]
    exact hbf.measure_lt_top_of_isBounded Bornology.isBounded_singleton
  have hfinB : ∀ x, (B x).Finite := by
    intro x
    rw [← Set.encard_lt_top_iff, ← ENat.toENNReal_lt_top]
    have h2 : (Measure.sum fun j ↦ Measure.dirac (s' j)) {x} = (B x).encard :=
      sum_dirac_apply_eq_encard s' (measurableSet_singleton x)
    rw [← h2]
    exact hbf'.measure_lt_top_of_isBounded Bornology.isBounded_singleton
  have hncard : ∀ x, (A x).ncard = (B x).ncard := by
    intro x
    have h : ((A x).ncard : ℕ∞) = ((B x).ncard : ℕ∞) := by
      rw [(hfinA x).cast_ncard_eq, hcard_eq x, ← (hfinB x).cast_ncard_eq]
    exact_mod_cast h
  let eFib : ∀ x : S, A x ≃ B x := fun x => by
    haveI : Fintype (A x) := (hfinA x).fintype
    haveI : Fintype (B x) := (hfinB x).fintype
    refine Fintype.equivOfCardEq ?_
    simp [hncard x]
  let e : ι ≃ κ := Equiv.ofFiberEquiv eFib
  have he : ∀ i, s' (e i) = s i := fun i => Equiv.ofFiberEquiv_map eFib i
  let πe : (ι → T) ≃ᵐ (κ → T) := MeasurableEquiv.piCongrLeft (fun _ : κ ↦ T) e
  have hMap : Measure.map (⇑πe) (Measure.infinitePi fun i : ι ↦ ν (s i)) =
      Measure.infinitePi fun j : κ ↦ ν (s' j) := by
    have hμ : (fun i : ι ↦ ν (s i)) = fun i : ι ↦ ν (s' (e i)) := by
      funext i
      rw [he i]
    rw [hμ]
    exact Measure.infinitePi_map_piCongrLeft (X := fun _ : κ ↦ T) (fun j : κ ↦ ν (s' j)) e
  have hsumDirac_comp :
      (fun t : κ → T ↦ Measure.sum fun j : κ ↦ Measure.dirac (t j)) ∘ (⇑πe) =
        fun t : ι → T ↦ Measure.sum fun i : ι ↦ Measure.dirac (t i) := by
    funext t
    dsimp only [Function.comp_apply]
    have hcomp := (Measure.sum_comp_equiv e (fun j : κ ↦ Measure.dirac ((πe t) j))).symm
    rw [hcomp]
    congr 1
    funext i
    simp only [Function.comp_apply]
    change Measure.dirac ((MeasurableEquiv.piCongrLeft (fun _ : κ ↦ T) e) t (e i)) =
      Measure.dirac (t i)
    rw [MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : κ ↦ T) e t i]
  have h1 : Measure.map (fun t : ι → T ↦ Measure.sum fun i : ι ↦ Measure.dirac (t i))
        (Measure.infinitePi fun i : ι ↦ ν (s i)) =
      Measure.map (fun t : κ → T ↦ Measure.sum fun j : κ ↦ Measure.dirac (t j))
        (Measure.map (⇑πe) (Measure.infinitePi fun i : ι ↦ ν (s i))) := by
    rw [Measure.map_map
      (g := fun t : κ → T ↦ Measure.sum fun j : κ ↦ Measure.dirac (t j))
      (f := ⇑πe) (measurable_sum_dirac) πe.measurable]
    exact congrArg (fun f => Measure.map f (Measure.infinitePi fun i : ι ↦ ν (s i)))
      hsumDirac_comp.symm
  calc
    transformLaw s ν = Measure.map (fun t : ι → T ↦ Measure.sum fun i : ι ↦ Measure.dirac (t i))
        (Measure.infinitePi fun i : ι ↦ ν (s i)) := rfl
    _ = Measure.map (fun t : κ → T ↦ Measure.sum fun j : κ ↦ Measure.dirac (t j))
        (Measure.map (⇑πe) (Measure.infinitePi fun i : ι ↦ ν (s i))) := h1
    _ = Measure.map (fun t : κ → T ↦ Measure.sum fun j : κ ↦ Measure.dirac (t j))
        (Measure.infinitePi fun j : κ ↦ ν (s' j)) := by rw [hMap]
    _ = transformLaw s' ν := rfl

/-! ### Measurability of products and transforms -/

/-- For a finite index set, the product of probability measures `ν (s i)` is measurable in `s`. -/
private lemma measurable_pi_kernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {ν : Kernel S T} [IsMarkovKernel ν] {ι : Type*} (F : Finset ι) :
    Measurable (fun s : ι → S ↦ Measure.pi fun i : F ↦ ν (s i)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := Set.univ.pi '' Set.univ.pi (fun _ : F ↦ {t : Set T | MeasurableSet t}))
  · exact generateFrom_pi.symm
  · exact isPiSystem_pi
  · rintro A ⟨U, hU, rfl⟩
    have h : (fun s : ι → S ↦ (Measure.pi fun i : F ↦ ν (s i)) (Set.univ.pi U)) =
        fun s => ∏ i : F, ν (s i) (U i) := by
      funext s
      exact Measure.pi_pi (fun i : F ↦ ν (s i)) U
    rw [h]
    exact Finset.measurable_prod (M := ℝ≥0∞) (Finset.univ : Finset F) fun i _ =>
      (Kernel.measurable_coe ν (hU i (Set.mem_univ i))).comp (measurable_pi_apply (i : ι))

/-- The infinite product of the kernels `ν (s i)` is measurable in `s`. -/
private lemma measurable_infinitePi_kernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {ν : Kernel S T} [IsMarkovKernel ν] {ι : Type*} :
    Measurable (fun s : ι → S ↦ Measure.infinitePi fun i ↦ ν (s i)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := measurableCylinders (fun _ : ι ↦ T))
  · exact generateFrom_measurableCylinders.symm
  · exact isPiSystem_measurableCylinders
  · intro A hA
    obtain ⟨F, U, hU, rfl⟩ := (mem_measurableCylinders _).1 hA
    have h : (fun s : ι → S ↦ (Measure.infinitePi fun i ↦ ν (s i)) (cylinder F U)) =
        fun s => (Measure.pi fun i : F ↦ ν (s i)) U := by
      funext s
      exact Measure.infinitePi_cylinder (fun i ↦ ν (s i)) hU
    rw [h]
    exact (Measure.measurable_coe hU).comp (measurable_pi_kernel F)

/-! ### Extension to an adjoined dead point -/

/-- Extend a kernel `ν : Kernel S T` to `Unit ⊕ S → Unit ⊕ T`: the extra point maps to the
Dirac mass at the extra point, and `S` maps into `T` through `Sum.inr`. -/
private noncomputable def sumExtendKernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : Kernel S T) : Kernel (Unit ⊕ S) (Unit ⊕ T) where
  toFun := Sum.elim (fun _ : Unit ↦ Measure.dirac (Sum.inl ()))
    (fun s ↦ (ν s).map Sum.inr)
  measurable' := by
    exact (measurable_const).sumElim
      ((Measure.measurable_map _ measurable_inr).comp ν.measurable)

/-- `sumExtendKernel ν` is a Markov kernel. -/
private local instance sumExtendKernel_isMarkovKernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : Kernel S T) [IsMarkovKernel ν] : IsMarkovKernel (sumExtendKernel ν) := by
  constructor
  intro x
  rcases x with u | s
  · change IsProbabilityMeasure (Measure.dirac (Sum.inl ()))
    infer_instance
  · change IsProbabilityMeasure ((ν s).map Sum.inr)
    infer_instance

/-- The map sending a point of `Unit ⊕ T` to either zero or the Dirac mass at its `T` value. -/
private noncomputable def dropDirac {T : Type*} [MeasurableSpace T] (x : Unit ⊕ T) : Measure T :=
  Sum.elim (fun _ : Unit ↦ 0) (fun t ↦ Measure.dirac t) x

/-- `dropDirac` is measurable. -/
private lemma measurable_dropDirac {T : Type*} [MeasurableSpace T] :
    Measurable (dropDirac (T := T)) := by
  unfold dropDirac
  exact measurable_const.sumElim Measure.measurable_dirac

/-- The sum of the Dirac masses at the `T` coordinates of a family in `Unit ⊕ T`. -/
private noncomputable def sumDrop {T : Type*} [MeasurableSpace T] {ι : Type*}
    (t : ι → Unit ⊕ T) : Measure T :=
  Measure.sum fun i ↦ dropDirac (t i)

/-- `sumDrop` is measurable. -/
private lemma measurable_sumDrop {T : Type*} [MeasurableSpace T] {ι : Type*} [Countable ι] :
    Measurable (fun t : ι → Unit ⊕ T ↦ sumDrop t) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have h : (fun t : ι → Unit ⊕ T ↦ (sumDrop t) B) =
      fun t => ∑' i, (dropDirac (t i)) B := by
    funext t
    exact Measure.sum_apply_of_countable (fun i ↦ dropDirac (t i)) B
  rw [h]
  refine Measurable.tsum fun i => ?_
  exact ((Measure.measurable_coe hB).comp measurable_dropDirac).comp (measurable_pi_apply i)

/-- The extended transform law, for a family of extended points. -/
private noncomputable def transformLawExt {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {ν : Kernel S T} {ι : Type*} (s : ι → Unit ⊕ S) :
    Measure (Measure T) :=
  (Measure.infinitePi fun i ↦ sumExtendKernel ν (s i)).map sumDrop

/-- The extended transform law is measurable in the sequence of extended points. -/
private lemma measurable_transformLawExt {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {ν : Kernel S T} [IsMarkovKernel ν] {ι : Type*} [Countable ι] :
    Measurable (fun s : ι → Unit ⊕ S ↦ transformLawExt (ν := ν) s) :=
  (Measure.measurable_map _ measurable_sumDrop).comp
    (measurable_infinitePi_kernel (ν := sumExtendKernel ν))

/-- The set of live indices of a sequence taking values in `Unit ⊕ S`. -/
private noncomputable def extLiveSet {S : Type*} {ι : Type*} (s : ι → Unit ⊕ S) : Set ι :=
  {i | ∃ x, s i = Sum.inr x}

/-- The type of live indices of a sequence taking values in `Unit ⊕ S`. -/
private abbrev extLiveIndex {S : Type*} {ι : Type*} (s : ι → Unit ⊕ S) : Type _ :=
  {i : ι // i ∈ extLiveSet s}

/-- A subtype of a countable type is countable. -/
private local instance extLiveIndex_countable {S : Type*} {ι : Type*} [Countable ι]
    (s : ι → Unit ⊕ S) : Countable (extLiveIndex s) :=
  (Set.countable_univ.mono (Set.subset_univ _)).to_subtype

/-- The `S`-value at a live index. -/
private noncomputable def extLivePoint {S : Type*} {ι : Type*} (s : ι → Unit ⊕ S)
    (p : extLiveIndex s) : S :=
  Classical.choose p.2

/-- The defining property of `extLivePoint`. -/
private lemma extLivePoint_spec {S : Type*} {ι : Type*} (s : ι → Unit ⊕ S)
    (p : extLiveIndex s) : s p.1 = Sum.inr (extLivePoint s p) :=
  Classical.choose_spec p.2

/-- The sum of measures over a subtype equals the sum of its zero extension. -/
private lemma sum_eq_sum_subtype {β κ : Type*} [MeasurableSpace β] (s : Set κ)
    (f : κ → Measure β) :
    Measure.sum (fun i : s ↦ f i) = Measure.sum (s.indicator f) := by
  ext B hB
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  have hpoint : ∀ i, (s.indicator f i) B = s.indicator (fun j => f j B) i := by
    intro i
    by_cases hi : i ∈ s <;> simp [Set.indicator, hi]
  simp_rw [hpoint]
  rw [← tsum_subtype s (fun i => f i B)]

/-- On an event where all dead coordinates are absent, dropping them does not change the sum. -/
private lemma sumDrop_eq_of_dead {S T : Type*} [MeasurableSpace T] {ι : Type*}
    (s : ι → Unit ⊕ S) (t : ι → Unit ⊕ T)
    (ht : ∀ i, i ∉ extLiveSet s → t i = Sum.inl ()) :
    sumDrop t = sumDrop ((extLiveSet s).domRestrict t) := by
  unfold sumDrop
  change Measure.sum (fun i ↦ dropDirac (t i)) =
    Measure.sum (fun p : extLiveSet s ↦ dropDirac (t p.1))
  rw [sum_eq_sum_subtype (extLiveSet s) (fun i ↦ dropDirac (t i))]
  congr 1
  funext i
  by_cases hi : i ∈ extLiveSet s
  · simp [hi]
  · simp [hi, ht i hi, dropDirac]

/-- The extended transform law on a sequence with adjoined dead points is the ordinary transform
law on the live coordinates. -/
private lemma transformLawExt_eq_transformLaw {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {ν : Kernel S T} [IsMarkovKernel ν] {ι : Type*} [Countable ι] (s : ι → Unit ⊕ S) :
    transformLawExt (ν := ν) s = transformLaw (extLivePoint s) ν := by
  classical
  let Mext : Measure (ι → Unit ⊕ T) :=
    Measure.infinitePi fun i : ι ↦ sumExtendKernel ν (s i)
  let Mval : Measure (extLiveIndex s → T) :=
    Measure.infinitePi fun p : extLiveIndex s ↦ ν (extLivePoint s p)
  have hRes : Measure.map (extLiveSet s).domRestrict Mext =
      Measure.map (fun x : extLiveIndex s → T ↦ fun p ↦ Sum.inr (x p)) Mval := by
    have h1 : Measure.map (extLiveSet s).domRestrict Mext =
        Measure.infinitePi (fun p : extLiveIndex s ↦ sumExtendKernel ν (s p.1)) := by
      simpa [Mext] using
        (Measure.infinitePi_map_restrict' (μ := fun i : ι ↦ sumExtendKernel ν (s i)))
    have h2 : (fun p : extLiveIndex s ↦ sumExtendKernel ν (s p.1)) =
        fun p : extLiveIndex s ↦ (ν (extLivePoint s p)).map (Sum.inr : T → Unit ⊕ T) := by
      funext p
      have hspec : s p.1 = Sum.inr (extLivePoint s p) := extLivePoint_spec s p
      change Sum.elim (fun _ : Unit ↦ Measure.dirac (Sum.inl ()))
        (fun x ↦ (ν x).map Sum.inr) (s p.1) = _
      rw [hspec]
      rfl
    have h3 : Measure.map (fun x : extLiveIndex s → T ↦ fun p ↦ Sum.inr (x p)) Mval =
        Measure.infinitePi (fun p : extLiveIndex s ↦ (ν (extLivePoint s p)).map (Sum.inr : T → Unit ⊕ T)) := by
      exact Measure.infinitePi_map_pi (μ := fun p : extLiveIndex s ↦ ν (extLivePoint s p))
        (f := fun _ (x : T) ↦ (Sum.inr x : Unit ⊕ T)) (fun _ ↦ measurable_inr)
    rw [h1, h2, ← h3]
  have hset_ne : MeasurableSet ({x : Unit ⊕ T | x ≠ Sum.inl ()}) := by
    have hsing : MeasurableSet ({Sum.inl ()} : Set (Unit ⊕ T)) := by
      have h1 : Sum.inl ⁻¹' ({Sum.inl ()} : Set (Unit ⊕ T)) = Set.univ := by
        ext u; simp
      have h2 : Sum.inr ⁻¹' ({Sum.inl ()} : Set (Unit ⊕ T)) = ∅ := by
        ext x; simp
      rw [measurableSet_sum_iff, h1, h2]
      simp
    rw [show ({x : Unit ⊕ T | x ≠ Sum.inl ()} : Set _) =
      ({Sum.inl ()} : Set (Unit ⊕ T))ᶜ from by ext x; simp]
    exact hsing.compl
  have h_ae_inl : ∀ᵐ t ∂Mext, ∀ i : ι, i ∉ extLiveSet s → t i = Sum.inl () := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i ∈ extLiveSet s
    · exact Filter.Eventually.of_forall fun t hni => absurd hi hni
    · have hs_inl : s i = Sum.inl () := by
        cases hsi : s i with
        | inl u => rfl
        | inr x => exact absurd ⟨x, hsi⟩ hi
      have h_meas : Mext {t : ι → Unit ⊕ T | t i ≠ Sum.inl ()} = 0 := by
        have hpre : {t : ι → Unit ⊕ T | t i ≠ Sum.inl ()} =
            (Function.eval i) ⁻¹' ({x : Unit ⊕ T | x ≠ Sum.inl ()}) := rfl
        rw [hpre, ← Measure.map_apply (measurable_pi_apply i) hset_ne,
          Measure.infinitePi_map_eval (μ := fun j : ι ↦ sumExtendKernel ν (s j)) i]
        have hsi : sumExtendKernel ν (s i) = Measure.dirac (Sum.inl ()) := by
          rw [hs_inl]
          rfl
        rw [hsi, Measure.dirac_apply' _ hset_ne]
        simp
      have h_ae : ∀ᵐ t ∂Mext, t i = Sum.inl () := by
        rw [ae_iff]
        simpa [ne_eq] using h_meas
      exact h_ae.mono fun t ht _ => ht
  have h_ae_sum : sumDrop =ᵐ[Mext] fun t ↦ sumDrop ((extLiveSet s).domRestrict t) :=
    h_ae_inl.mono fun t ht ↦ sumDrop_eq_of_dead s t ht
  have hmap1 : Measure.map sumDrop Mext =
      Measure.map (fun t ↦ sumDrop ((extLiveSet s).domRestrict t)) Mext :=
    Measure.map_congr h_ae_sum
  have hmeas_inrSeq : Measurable (fun x : extLiveIndex s → T ↦
      fun p : extLiveIndex s ↦ (Sum.inr (x p) : Unit ⊕ T)) := by
    refine measurable_pi_iff.2 fun p ↦ ?_
    exact (measurable_inr : Measurable (@Sum.inr Unit T)).comp (measurable_pi_apply p)
  have hmap2 : Measure.map (fun t ↦ sumDrop ((extLiveSet s).domRestrict t)) Mext =
      Measure.map sumDrop (Measure.map (extLiveSet s).domRestrict Mext) := by
    refine (Measure.map_map (μ := Mext) (g := sumDrop)
      (f := (extLiveSet s).domRestrict) measurable_sumDrop
      (Set.measurable_restrict (X := fun _ : ι ↦ Unit ⊕ T) (extLiveSet s))).symm
  have hmap3 : Measure.map sumDrop (Measure.map (extLiveSet s).domRestrict Mext) =
      Measure.map sumDrop (Measure.map (fun x : extLiveIndex s → T ↦ fun p ↦ Sum.inr (x p)) Mval) := by
    rw [hRes]
  have hmap4 : Measure.map sumDrop (Measure.map (fun x : extLiveIndex s → T ↦ fun p ↦ Sum.inr (x p)) Mval) =
      Measure.map (fun x : extLiveIndex s → T ↦
        Measure.sum fun p : extLiveIndex s ↦ Measure.dirac (x p)) Mval := by
    rw [Measure.map_map (μ := Mval) (g := sumDrop)
      (f := fun x : extLiveIndex s → T ↦ fun p ↦ (Sum.inr (x p) : Unit ⊕ T))
      measurable_sumDrop hmeas_inrSeq]
    congr 1
  calc
    transformLawExt (ν := ν) s = Measure.map sumDrop Mext := rfl
    _ = Measure.map (fun t ↦ sumDrop ((extLiveSet s).domRestrict t)) Mext := hmap1
    _ = Measure.map sumDrop (Measure.map (extLiveSet s).domRestrict Mext) := hmap2
    _ = Measure.map sumDrop (Measure.map
        (fun x : extLiveIndex s → T ↦ fun p ↦ Sum.inr (x p)) Mval) := hmap3
    _ = transformLaw (extLivePoint s) ν := hmap4

/-! ### The canonical sequence of an atomic decomposition -/

/-- A chosen measurable atomic decomposition of boundedly finite measures. -/
private noncomputable def canonicalDecomposition {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    ∀ μ : BoundedlyFiniteMeasure S, Kallenberg.AtomicDecomposition μ :=
  (Kallenberg.exists_measurable_atomicDecomposition (S := S)).choose

/-- Measurability of the masses and positions in the chosen atomic decomposition. -/
private lemma canonicalDecomposition_measurable {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    Measurable (fun μ : BoundedlyFiniteMeasure S ↦ (canonicalDecomposition (S := S) μ).mass) ∧
    Measurable (fun μ : BoundedlyFiniteMeasure S ↦ (canonicalDecomposition (S := S) μ).position) := by
  have h := (Kallenberg.exists_measurable_atomicDecomposition (S := S)).choose_spec
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- The canonical sequence of points associated with the chosen atomic decomposition: at row `k`,
the atom `position k` is repeated `mass k` times, and the remaining entries are dead points. -/
private noncomputable def canonicalSeq {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    (μ : BoundedlyFiniteMeasure S) : ℕ × ℕ → Unit ⊕ S :=
  fun p =>
    if (p.2 : ℝ≥0) < (canonicalDecomposition μ).mass p.1 then
      (canonicalDecomposition μ).position p.1
    else Sum.inl ()

/-- The canonical sequence is measurable in the measure. -/
private lemma measurable_canonicalSeq {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] :
    Measurable (canonicalSeq (S := S)) := by
  rw [measurable_pi_iff]
  intro p
  unfold canonicalSeq
  have hmass : Measurable (fun μ : BoundedlyFiniteMeasure S ↦
      (canonicalDecomposition μ).mass p.1) :=
    (measurable_pi_apply p.1).comp canonicalDecomposition_measurable.1
  have hpos : Measurable (fun μ : BoundedlyFiniteMeasure S ↦
      (canonicalDecomposition μ).position p.1) :=
    (measurable_pi_apply p.1).comp canonicalDecomposition_measurable.2
  have hset : MeasurableSet {μ : BoundedlyFiniteMeasure S |
      (p.2 : ℝ≥0) < (canonicalDecomposition μ).mass p.1} :=
    measurableSet_lt measurable_const hmass
  exact Measurable.ite hset hpos measurable_const

/-- A sum over the first `n` copies of a point. -/
private lemma sum_range_nat_dirac {T : Type*} [MeasurableSpace T] (x : T) (n : ℕ) :
    Measure.sum (fun j : ℕ ↦
      if (j : ℝ≥0) < (n : ℝ≥0) then Measure.dirac x else (0 : Measure T))
      = (n : ℝ≥0∞) • Measure.dirac x := by
  ext B hB
  rw [Measure.sum_apply _ hB, Measure.smul_apply, smul_eq_mul]
  have hfun : ∀ j : ℕ,
      (if (j : ℝ≥0) < (n : ℝ≥0) then Measure.dirac x else (0 : Measure T)) B =
        if j < n then (Measure.dirac x) B else 0 := by
    intro j
    by_cases hj : j < n
    · have hj' : (j : ℝ≥0) < (n : ℝ≥0) := by exact_mod_cast hj
      rw [ite_eq_left hj', ite_eq_left hj]
    · have hj' : ¬ (j : ℝ≥0) < (n : ℝ≥0) := by
        have hle : (n : ℝ≥0) ≤ (j : ℝ≥0) := by exact_mod_cast Nat.le_of_not_lt hj
        exact not_lt.mpr hle
      rw [ite_eq_right hj', ite_eq_right hj]
      rfl
  simp_rw [hfun]
  rw [tsum_eq_sum (s := Finset.range n) (fun j hj ↦ by
    rw [Finset.mem_range] at hj
    simp [hj])]
  rw [Finset.sum_congr rfl (fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)])]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- A row of the canonical sequence with a live atom sums to the atom times its mass. -/
private lemma sum_canonicalSeq_row {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] (μ : BoundedlyFiniteMeasure S) (k : ℕ)
    (hpos : ∃ x, (canonicalDecomposition μ).position k = Sum.inr x)
    (hn : ∃ n : ℕ, (canonicalDecomposition μ).mass k = (n : ℝ≥0)) :
    Measure.sum (fun j : ℕ ↦ dropDirac (canonicalSeq μ (k, j))) =
      Sum.elim (fun _ : Unit ↦ (0 : Measure S))
        (fun x ↦ ((canonicalDecomposition μ).mass k : ℝ≥0∞) • Measure.dirac x)
        ((canonicalDecomposition μ).position k) := by
  obtain ⟨x, hx⟩ := hpos
  obtain ⟨n, hn⟩ := hn
  rw [hx]
  simp only [Sum.elim_inr]
  have hfun : (fun j : ℕ ↦ dropDirac (canonicalSeq μ (k, j))) =
      fun (j : ℕ) ↦ if (j : ℝ≥0) < (n : ℝ≥0) then Measure.dirac x else (0 : Measure S) := by
    funext j
    by_cases hj : (j : ℝ≥0) < (n : ℝ≥0)
    · simp [canonicalSeq, dropDirac, hn, hx, hj]
    · simp [canonicalSeq, dropDirac, hn, hj]
  rw [hfun, sum_range_nat_dirac x n]
  simp [hn]

/-- A row of the canonical sequence with a dead atom has zero sum. -/
private lemma sum_canonicalSeq_row_inl {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] (μ : BoundedlyFiniteMeasure S) (k : ℕ)
    (hpos : ¬ ∃ x, (canonicalDecomposition μ).position k = Sum.inr x) :
    Measure.sum (fun j : ℕ ↦ dropDirac (canonicalSeq μ (k, j))) =
      Sum.elim (fun _ : Unit ↦ (0 : Measure S))
        (fun x ↦ ((canonicalDecomposition μ).mass k : ℝ≥0∞) • Measure.dirac x)
        ((canonicalDecomposition μ).position k) := by
  have hinactive : ¬ (k : ℕ∞) < (canonicalDecomposition μ).card := by
    intro hk
    exact hpos (((canonicalDecomposition μ).position_active k).2 hk)
  have hmass0 : (canonicalDecomposition μ).mass k = 0 :=
    (canonicalDecomposition μ).mass_zero k hinactive
  cases hp : (canonicalDecomposition μ).position k with
  | inl u =>
    simp only [Sum.elim_inl]
    have hzero : (fun j : ℕ ↦ dropDirac (canonicalSeq μ (k, j))) = fun _ ↦ 0 := by
      funext j
      simp [canonicalSeq, dropDirac, hmass0]
    rw [hzero, Measure.sum_zero]
  | inr x => exact absurd ⟨x, hp⟩ hpos

/-- For a point measure, the sum of the canonical sequence is the measure itself. -/
private lemma sum_drop_canonicalSeq {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] (μ : BoundedlyFiniteMeasure S) (hpt : μ.1.IsPointMeasure) :
    Measure.sum (fun p : ℕ × ℕ ↦ dropDirac (canonicalSeq μ p)) = μ.1 := by
  let D := canonicalDecomposition μ
  obtain ⟨D', hD'0, hD'n⟩ := (Kallenberg.isPointMeasure_iff_atomicDecomposition μ).1 hpt
  have hdiff_eq : D.diffuse = D'.diffuse :=
    D.diffuse_eq_and_atomic_eq.1.trans D'.diffuse_eq_and_atomic_eq.1.symm
  have hdiff0 : D.diffuse.1 = 0 := by rw [hdiff_eq]; exact hD'0
  obtain ⟨-, e, hcard, he⟩ := Kallenberg.atomicDecomposition_unique D D'
  have hmass_int : ∀ k : ℕ, ∃ n : ℕ, D.mass k = (n : ℝ≥0) := by
    intro k
    by_cases hk : (k : ℕ∞) < D.card
    · obtain ⟨x, hx⟩ := (D.position_active k).2 hk
      have hpos' : D'.position (e k) = Sum.inr x := (he k).2.symm.trans hx
      have hk' : ((e k : ℕ) : ℕ∞) < D'.card := (D'.position_active (e k)).1 ⟨x, hpos'⟩
      obtain ⟨n, -, hn⟩ := hD'n (e k) hk'
      exact ⟨n, (he k).1.trans hn⟩
    · exact ⟨0, by simpa using D.mass_zero k hk⟩
  have hrows : ∀ k : ℕ,
      Measure.sum (fun j : ℕ ↦ dropDirac (canonicalSeq μ (k, j))) =
        Sum.elim (fun _ : Unit ↦ (0 : Measure S))
          (fun x ↦ (D.mass k : ℝ≥0∞) • Measure.dirac x) (D.position k) := by
    intro k
    by_cases hk : ∃ x, D.position k = Sum.inr x
    · exact sum_canonicalSeq_row μ k hk (hmass_int k)
    · exact sum_canonicalSeq_row_inl μ k hk
  have hsumprod : Measure.sum (fun p : ℕ × ℕ ↦ dropDirac (canonicalSeq μ p)) =
      Measure.sum (fun k : ℕ ↦ Measure.sum (fun j : ℕ ↦ dropDirac (canonicalSeq μ (k, j)))) :=
    (Measure.sum_sum (fun k j ↦ dropDirac (canonicalSeq μ (k, j)))).symm
  rw [hsumprod]
  simp_rw [hrows]
  have hatomic : Measure.sum (fun k : ℕ ↦
      Sum.elim (fun _ : Unit ↦ (0 : Measure S))
        (fun x ↦ (D.mass k : ℝ≥0∞) • Measure.dirac x) (D.position k)) = D.atomic.1 :=
    D.atomic_eq_sum.symm
  rw [hatomic]
  have hdecomp := D.decompose
  rw [hdiff0, zero_add] at hdecomp
  exact hdecomp.symm

/-- For a point measure, the Dirac sum over the live canonical indices is the measure itself. -/
private lemma sum_dirac_extLivePoint_canonicalSeq {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    (μ : BoundedlyFiniteMeasure S) (hpt : μ.1.IsPointMeasure) :
    Measure.sum (fun p : extLiveIndex (canonicalSeq μ) ↦
      Measure.dirac (extLivePoint (canonicalSeq μ) p)) = μ.1 := by
  let J := extLiveSet (canonicalSeq μ)
  have hzero_out : ∀ p, p ∉ J → dropDirac (canonicalSeq μ p) = 0 := by
    intro p hp
    cases h : canonicalSeq μ p with
    | inl u => simp [dropDirac]
    | inr x => exact absurd ⟨x, h⟩ hp
  have hsub : Measure.sum (fun p : extLiveIndex (canonicalSeq μ) ↦
      Measure.dirac (extLivePoint (canonicalSeq μ) p)) =
      Measure.sum (J.indicator (fun p ↦ dropDirac (canonicalSeq μ p))) := by
    rw [← sum_eq_sum_subtype J (fun p ↦ dropDirac (canonicalSeq μ p))]
    congr 1
    funext p
    have hspec := extLivePoint_spec (canonicalSeq μ) p
    change Measure.dirac (extLivePoint (canonicalSeq μ) p) =
      dropDirac (canonicalSeq μ p.1)
    rw [hspec]
    rfl
  rw [hsub]
  have hind : J.indicator (fun p ↦ dropDirac (canonicalSeq μ p)) =
      fun p ↦ dropDirac (canonicalSeq μ p) := by
    funext p
    by_cases hp : p ∈ J
    · simp [hp]
    · simp [hp, hzero_out p hp]
  rw [hind, sum_drop_canonicalSeq μ hpt]

/-- Extending a measure to a boundedly finite measure when possible, and to zero otherwise. -/
private noncomputable def boundedlyFiniteOfMeasure {S : Type*} [MeasurableSpace S] [Bornology S]
    (μ : Measure S) : BoundedlyFiniteMeasure S :=
  if h : μ.IsBoundedlyFinite then ⟨μ, h⟩ else ⟨0, inferInstance⟩

/-- `boundedlyFiniteOfMeasure` does not change a boundedly finite measure. -/
private lemma boundedlyFiniteOfMeasure_eq {S : Type*} [MeasurableSpace S] [Bornology S]
    {μ : Measure S} (h : μ.IsBoundedlyFinite) :
    boundedlyFiniteOfMeasure μ = ⟨μ, h⟩ := by
  simp only [boundedlyFiniteOfMeasure]
  exact dite_eq_left h

/-- `boundedlyFiniteOfMeasure` is measurable. -/
private lemma measurable_boundedlyFiniteOfMeasure {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] :
    Measurable (boundedlyFiniteOfMeasure (S := S)) := by
  apply BoundedlyFiniteMeasure.measurableEmbedding_val.measurable_comp_iff.1
  change Measurable (fun μ : Measure S ↦ (boundedlyFiniteOfMeasure μ).1)
  have h : (fun μ : Measure S ↦ (boundedlyFiniteOfMeasure μ).1) =
      fun μ => if μ.IsBoundedlyFinite then μ else 0 := by
    funext μ
    by_cases h : μ.IsBoundedlyFinite
    · simp [boundedlyFiniteOfMeasure, h]
    · simp [boundedlyFiniteOfMeasure, h]
  rw [h]
  exact Measurable.ite BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite measurable_id measurable_const

/-- The canonical sequence extended to all measures. -/
private noncomputable def canonicalSeqFull {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] (μ : Measure S) : ℕ × ℕ → Unit ⊕ S :=
  canonicalSeq (boundedlyFiniteOfMeasure μ)

/-- The extended canonical sequence is measurable in the measure. -/
private lemma measurable_canonicalSeqFull {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] :
    Measurable (canonicalSeqFull (S := S)) :=
  measurable_canonicalSeq.comp measurable_boundedlyFiniteOfMeasure

/-- On a boundedly finite measure, the extended canonical sequence is the canonical sequence. -/
private lemma canonicalSeqFull_eq {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {μ : Measure S} (h : μ.IsBoundedlyFinite) :
    canonicalSeqFull μ = canonicalSeq ⟨μ, h⟩ := by
  change canonicalSeq (boundedlyFiniteOfMeasure μ) = canonicalSeq ⟨μ, h⟩
  rw [boundedlyFiniteOfMeasure_eq h]

/-- The candidate transform kernel. -/
private noncomputable def transformKernelCandidate {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    (ν : Kernel S T) [IsMarkovKernel ν] : Kernel (Measure S) (Measure T) where
  toFun μ :=
    if h : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure then
      transformLawExt (ν := ν) (canonicalSeqFull μ)
    else Measure.dirac 0
  measurable' := by
    classical
    have hset : MeasurableSet {μ : Measure S | μ.IsBoundedlyFinite ∧ μ.IsPointMeasure} := by
      have h1 : MeasurableSet {μ : BoundedlyFiniteMeasure S | μ.1.IsPointMeasure} :=
        (Kallenberg.measurableSet_diffuse_point_simplePoint (S := S)).2.1
      have h2 : MeasurableSet ((fun μ : BoundedlyFiniteMeasure S ↦ μ.1) ''
          {μ : BoundedlyFiniteMeasure S | μ.1.IsPointMeasure}) :=
        (BoundedlyFiniteMeasure.measurableEmbedding_val (S := S)).measurableSet_image.2 h1
      have heq : ((fun μ : BoundedlyFiniteMeasure S ↦ μ.1) ''
          {μ : BoundedlyFiniteMeasure S | μ.1.IsPointMeasure}) =
          {μ : Measure S | μ.IsBoundedlyFinite ∧ μ.IsPointMeasure} := by
        ext μ
        constructor
        · rintro ⟨μ', hμ', rfl⟩
          exact ⟨μ'.2, hμ'⟩
        · rintro ⟨hbf, hpt⟩
          exact ⟨⟨μ, hbf⟩, hpt, rfl⟩
      rwa [heq] at h2
    have hfun : Measurable (fun μ : Measure S ↦ transformLawExt (ν := ν) (canonicalSeqFull μ)) :=
      measurable_transformLawExt.comp measurable_canonicalSeqFull
    exact Measurable.ite hset hfun measurable_const

/-- The candidate transform kernel satisfies `IsTransformKernel`. -/
private lemma isTransformKernel_candidate {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    (ν : Kernel S T) [IsMarkovKernel ν] :
    IsTransformKernel ν (transformKernelCandidate ν) where
  isMarkovKernel := by
    refine ⟨fun μ => ?_⟩
    by_cases h : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure
    · have hcand : transformKernelCandidate ν μ =
          transformLawExt (ν := ν) (canonicalSeqFull μ) := by
        change (if h : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure then
            transformLawExt (ν := ν) (canonicalSeqFull μ) else Measure.dirac 0) = _
        exact dite_eq_left h
      rw [hcand]
      change IsProbabilityMeasure ((Measure.infinitePi fun i : ℕ × ℕ ↦
        sumExtendKernel ν (canonicalSeqFull μ i)).map sumDrop)
      infer_instance
    · have hcand : transformKernelCandidate ν μ = Measure.dirac 0 := by
        change (if h : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure then
            transformLawExt (ν := ν) (canonicalSeqFull μ) else Measure.dirac 0) = _
        exact dite_eq_right h
      rw [hcand]
      infer_instance
  apply_sum_dirac := by
    intro ι _ s hs
    classical
    let μ : Measure S := Measure.sum fun i ↦ Measure.dirac (s i)
    have hpt : μ.IsPointMeasure := isPointMeasure_sum_dirac s hs
    have hcond : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure := ⟨hs, hpt⟩
    have hcand : transformKernelCandidate ν μ =
        transformLawExt (ν := ν) (canonicalSeqFull μ) := by
      change (if h : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure then
          transformLawExt (ν := ν) (canonicalSeqFull μ) else Measure.dirac 0) = _
      exact dite_eq_left hcond
    rw [hcand]
    have hfull : canonicalSeqFull μ = canonicalSeq ⟨μ, hs⟩ := canonicalSeqFull_eq hs
    rw [hfull]
    have h1 : transformLawExt (ν := ν) (canonicalSeq ⟨μ, hs⟩) =
        transformLaw (extLivePoint (canonicalSeq ⟨μ, hs⟩)) ν :=
      transformLawExt_eq_transformLaw (ν := ν) (canonicalSeq ⟨μ, hs⟩)
    rw [h1]
    have hsumCanon : Measure.sum (fun p : extLiveIndex (canonicalSeq ⟨μ, hs⟩) ↦
        Measure.dirac (extLivePoint (canonicalSeq ⟨μ, hs⟩) p)) = μ :=
      sum_dirac_extLivePoint_canonicalSeq ⟨μ, hs⟩ hpt
    have hbfCanon : (Measure.sum fun p : extLiveIndex (canonicalSeq ⟨μ, hs⟩) ↦
        Measure.dirac (extLivePoint (canonicalSeq ⟨μ, hs⟩) p)).IsBoundedlyFinite := by
      rw [hsumCanon]; exact hs
    exact transformLaw_eq_of_sum_dirac_eq _ s (by simpa [μ] using hsumCanon) hbfCanon
  eq_dirac_zero := by
    intro μ h
    change (if h : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure then
        transformLawExt (ν := ν) (canonicalSeqFull μ) else Measure.dirac 0) = Measure.dirac 0
    exact dite_eq_right h

/-- [kallenberg2021], before Lemma 15.2: on a localized Borel space, the kernel of the
`ν`-transforms exists and is unique. -/
theorem isTransformKernel_transformKernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] (ν : Kernel S T)
    [IsMarkovKernel ν] :
    IsTransformKernel ν (transformKernel ν) ∧
      ∀ κ : Kernel (Measure S) (Measure T), IsTransformKernel ν κ → κ = transformKernel ν := by
  have hex : ∃ κ : Kernel (Measure S) (Measure T), IsTransformKernel ν κ :=
    ⟨transformKernelCandidate ν, isTransformKernel_candidate ν⟩
  have htk : transformKernel ν = hex.choose := by
    change (if h : ∃ κ : Kernel (Measure S) (Measure T), IsTransformKernel ν κ then
        h.choose else Kernel.const _ (Measure.dirac 0)) = hex.choose
    exact dite_eq_left hex
  have hchoose : IsTransformKernel ν (transformKernel ν) := by
    rw [htk]
    exact hex.choose_spec
  refine ⟨hchoose, ?_⟩
  intro κ hκ
  refine Kernel.ext ?_
  intro μ
  by_cases h : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure
  · obtain ⟨hbf, hpt⟩ := h
    let μ' : BoundedlyFiniteMeasure S := ⟨μ, hbf⟩
    let sCanon : extLiveIndex (canonicalSeq μ') → S := extLivePoint (canonicalSeq μ')
    have hsumCanon : Measure.sum (fun p ↦ Measure.dirac (sCanon p)) = μ :=
      sum_dirac_extLivePoint_canonicalSeq μ' hpt
    have hbfCanon : (Measure.sum fun p ↦ Measure.dirac (sCanon p)).IsBoundedlyFinite := by
      rw [hsumCanon]; exact hbf
    have hκμ : κ μ = transformLaw sCanon ν := by
      rw [← hsumCanon]
      exact hκ.apply_sum_dirac (extLiveIndex (canonicalSeq μ')) sCanon hbfCanon
    have hchμ : transformKernel ν μ = transformLaw sCanon ν := by
      rw [← hsumCanon]
      exact hchoose.apply_sum_dirac (extLiveIndex (canonicalSeq μ')) sCanon hbfCanon
    rw [hκμ, hchμ]
  · rw [hκ.eq_dirac_zero μ h, hchoose.eq_dirac_zero μ h]

/-- Check of `IsKernelTransform`: for fixed points `s_i` and independent `τ_i` with laws
`ν (s i)`, the process `∑ δ_{τ_i}` is a `ν`-transform of `∑ δ_{s_i}`, if it is almost surely
finite on bounded sets. -/
theorem isKernelTransform_sum_dirac {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [Bornology T] [LocalizedSpace T]
    {ν : Kernel S T} [IsMarkovKernel ν] {ι : Type} [Countable ι] {s : ι → S}
    (hs : (Measure.sum fun i ↦ Measure.dirac (s i)).IsBoundedlyFinite) {τ : ι → Ω → T}
    (hτ : ∀ i, Measurable (τ i))
    (hlaw : ∀ i, HasLaw (τ i) (ν (s i)) P) (hind : iIndepFun τ P)
    (hfin : ∀ᵐ ω ∂P, (Measure.sum fun i ↦ Measure.dirac (τ i ω)).IsBoundedlyFinite) :
    IsKernelTransform (fun ω ↦ Measure.sum fun i ↦ Measure.dirac (τ i ω))
      (fun _ ↦ Measure.sum fun i ↦ Measure.dirac (s i)) ν P := by
  let μ : Measure S := Measure.sum fun i ↦ Measure.dirac (s i)
  let ζ : Ω → Measure T := fun ω ↦ Measure.sum fun i ↦ Measure.dirac (τ i ω)
  have hmeas_T : Measurable (fun ω : Ω => fun i : ι => τ i ω) := measurable_pi_iff.2 hτ
  have hmeas_sum : Measurable (fun t : ι → T ↦ Measure.sum fun i : ι ↦ Measure.dirac (t i)) :=
    measurable_sum_dirac
  have hζ_meas : Measurable ζ := hmeas_sum.comp hmeas_T
  have hLaw_ζ : HasLaw ζ (transformLaw s ν) P := by
    refine ⟨hζ_meas.aemeasurable, ?_⟩
    change P.map (fun ω => Measure.sum fun i : ι ↦ Measure.dirac (τ i ω)) = transformLaw s ν
    have hmap : P.map (fun ω : Ω => fun i : ι => τ i ω) =
        Measure.infinitePi (fun i : ι => ν (s i)) := by
      rw [iIndepFun.map_fun_eq_infinitePi_map hτ hind]
      congr 1
      funext i
      exact (hlaw i).map_eq
    calc
      P.map (fun ω => Measure.sum fun i : ι ↦ Measure.dirac (τ i ω)) =
          P.map ((fun t : ι → T => Measure.sum fun i : ι ↦ Measure.dirac (t i)) ∘
            (fun ω : Ω => fun i : ι => τ i ω)) := rfl
      _ = (P.map (fun ω : Ω => fun i : ι => τ i ω)).map
            (fun t : ι → T => Measure.sum fun i : ι ↦ Measure.dirac (t i)) :=
          (Measure.map_map hmeas_sum hmeas_T).symm
      _ = (Measure.infinitePi (fun i : ι => ν (s i))).map
            (fun t : ι → T => Measure.sum fun i : ι ↦ Measure.dirac (t i)) := by rw [hmap]
      _ = transformLaw s ν := rfl
  have hTK : IsTransformKernel ν (transformKernel ν) :=
    (isTransformKernel_transformKernel ν).1
  have hTK_apply : transformKernel ν μ = transformLaw s ν := by
    simpa [μ] using hTK.apply_sum_dirac ι s hs
  have hLaw_cond : HasLaw ζ (transformKernel ν μ) P := by
    rw [hTK_apply]
    exact hLaw_ζ
  have hCond : HasCondDistrib ζ (fun _ : Ω ↦ μ) (transformKernel ν) P := by
    have : IsMarkovKernel (transformKernel ν) := hTK.isMarkovKernel
    exact hasCondDistrib_const_of_hasLaw hLaw_cond
  refine
    { isMarkovKernel := ‹IsMarkovKernel ν›
      source :=
        { measurable := measurable_const
          ae_isBoundedlyFinite := Filter.Eventually.of_forall fun _ => by simpa [μ] using hs
          ae_isPointMeasure := Filter.Eventually.of_forall fun _ =>
            by simpa [μ] using isPointMeasure_sum_dirac s hs }
      target :=
        { measurable := hζ_meas
          ae_isBoundedlyFinite := hfin
          ae_isPointMeasure := hfin.mono fun ω hω =>
            isPointMeasure_sum_dirac (fun i => τ i ω) hω }
      hasCondDistrib := hCond }

end Kallenberg.Internal.PointProcesses
