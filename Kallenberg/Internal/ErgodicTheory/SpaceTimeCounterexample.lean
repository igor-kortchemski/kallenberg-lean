/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.StationaryProcess
public import Kallenberg.Internal.ErgodicTheory.ShiftTailMixing
public import Kallenberg.Internal.Markov.PathLaws
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Baire.BaireMeasurable

/-! # Auxiliary results

The counterexample in continuous time: translation by an additive function with rational values.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SpaceTimeInvariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

private theorem exists_ratFunctional :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, φ 1 = 1 := by
  have hker : (LinearMap.toSpanSingleton ℚ ℝ (1 : ℝ)).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    simpa using hab
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton ℚ ℝ (1 : ℝ)) hker
  refine ⟨φ, ?_⟩
  have := congrArg (fun f : ℚ →ₗ[ℚ] ℚ => f 1) hφ
  simpa [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.toSpanSingleton_apply] using this

private noncomputable def ratFunctional : ℝ →ₗ[ℚ] ℚ := exists_ratFunctional.choose

private lemma ratFunctional_one : ratFunctional 1 = 1 := exists_ratFunctional.choose_spec

private lemma ratFunctional_surjective : Function.Surjective ratFunctional := by
  intro q
  refine ⟨(q : ℝ), ?_⟩
  have hq : (q : ℝ) = (q : ℚ) • (1 : ℝ) := by simp
  rw [hq, map_smul, ratFunctional_one]
  simp

private lemma ratFunctional_ker_ne_bot : LinearMap.ker ratFunctional ≠ ⊥ := by
  intro hker
  have hinj : Function.Injective ratFunctional := LinearMap.ker_eq_bot.mp hker
  have hcount : (Set.univ : Set ℝ).Countable := by
    refine Set.countable_of_injective_of_countable_image (f := ratFunctional) (s := Set.univ) ?_ ?_
    · exact hinj.injOn
    · exact (Set.countable_univ (α := ℚ)).mono (Set.subset_univ _)
  exact Cardinal.not_countable_real hcount

private lemma exists_pos_ker :
    ∃ r : ℝ, 0 < r ∧ ratFunctional r = 0 := by
  obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ratFunctional_ker_ne_bot
  have hx0 : ratFunctional x = 0 := hxker
  refine ⟨|x|, abs_pos.mpr hxne, ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hx0
  · rw [abs_of_neg hx, map_neg, hx0, neg_zero]

private lemma linearMap_smul_ker (φ : ℝ →ₗ[ℚ] ℚ) {r : ℝ} (hr : φ r = 0) (q : ℚ) :
    φ ((q : ℝ) * r) = 0 := by
  rw [← Rat.smul_def, map_smul, hr, smul_zero]

private lemma mem_residual_addRight_image_iff (s : Set ℝ) (c : ℝ) :
    ((fun t : ℝ ↦ t + c) '' s) ∈ residual ℝ ↔ s ∈ residual ℝ := by
  have himg : (fun t : ℝ ↦ t + c) '' s = (fun x : ℝ ↦ x - c) ⁻¹' s := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
    · intro hx
      refine ⟨x - c, ?_, by simp⟩
      simpa using hx
  rw [himg]
  change s ∈ (residual ℝ).map (fun x : ℝ ↦ x - c) ↔ s ∈ residual ℝ
  have hmap : (residual ℝ).map (fun x : ℝ ↦ x - c) = residual ℝ := by
    have hsymm : ⇑(Homeomorph.addRight c).symm = fun x : ℝ ↦ x - c := by
      ext x
      rw [Homeomorph.addRight_symm, Homeomorph.coe_addRight]
      ring
    rw [← hsymm]
    exact (Homeomorph.addRight c).symm.residual_map_eq
  rw [hmap]

private lemma isMeagre_or_mem_residual_of_translate_invariant
    (r : ℝ) (hrpos : 0 < r) (D : Set ℝ) (hD : MeasurableSet D)
    (hinv : ∀ (q : ℚ) (t : ℝ), t + (q : ℝ) * r ∈ D ↔ t ∈ D) :
    IsMeagre D ∨ D ∈ residual ℝ := by
  classical
  obtain ⟨U, hUopen, hDU⟩ := hD.residualEq_isOpen
  by_cases hUne : U.Nonempty
  · right
    let S : Set ℝ := Set.range (fun q : ℚ ↦ (q : ℝ) * r)
    have hS_dense : Dense S := by
      have hg : DenseRange (fun x : ℝ ↦ x * r) := by
        refine Function.Surjective.denseRange ?_
        intro y
        refine ⟨y / r, ?_⟩
        change y / r * r = y
        exact div_mul_cancel₀ y (ne_of_gt hrpos)
      have hcomp : DenseRange ((fun x : ℝ ↦ x * r) ∘ ((↑) : ℚ → ℝ)) :=
        hg.comp (Rat.denseRange_cast (𝕜 := ℝ)) (by fun_prop)
      simpa [S, DenseRange, Function.comp_def] using hcomp
    let V : Set ℝ := ⋃ q : ℚ, (fun t : ℝ ↦ t + (q : ℝ) * r) ⁻¹' U
    have hV_open : IsOpen V := by
      exact isOpen_iUnion fun q => hUopen.preimage (by fun_prop)
    have hV_dense : Dense V := by
      rw [dense_iff_inter_open]
      intro W hWopen hWne
      obtain ⟨u, huU⟩ := hUne
      obtain ⟨w, hwW⟩ := hWne
      have hW'open : IsOpen {z : ℝ | u - z ∈ W} :=
        hWopen.preimage (by fun_prop : Continuous fun z : ℝ ↦ u - z)
      have hW'ne : ({z : ℝ | u - z ∈ W}).Nonempty := ⟨u - w, by simpa using hwW⟩
      obtain ⟨s, hsS, hsW'⟩ := hS_dense.exists_mem_open hW'open hW'ne
      obtain ⟨q, rfl⟩ := hsS
      refine ⟨u - (q : ℝ) * r, ?_, ?_⟩
      · exact hsW'
      · refine Set.mem_iUnion.mpr ⟨q, ?_⟩
        simp only [Set.mem_preimage]
        simpa using huU
    have hV_res : V ∈ residual ℝ := residual_of_dense_open hV_open hV_dense
    have hTend (q : ℚ) : Tendsto (fun t : ℝ ↦ t + (q : ℝ) * r) (residual ℝ) (residual ℝ) := by
      have := tendsto_residual_of_isOpenMap (Homeomorph.addRight ((q : ℝ) * r)).continuous
        (Homeomorph.addRight ((q : ℝ) * r)).isOpenMap
      simpa [Homeomorph.coe_addRight] using this
    have hTqU (q : ℚ) :
        (fun t : ℝ ↦ t + (q : ℝ) * r) ⁻¹' U =ᶠ[residual ℝ] D := by
      filter_upwards [(hTend q).eventually hDU] with x hx
      simp only [Set.mem_preimage]
      exact hx.symm.trans (propext (hinv q x))
    have hVD : V =ᵇ D := by
      have h := EventuallyEqSet.countable_iUnion (l := residual ℝ)
        (s := fun q : ℚ ↦ (fun t : ℝ ↦ t + (q : ℝ) * r) ⁻¹' U)
        (t := fun _ : ℚ ↦ D) hTqU
      rw [Set.iUnion_const] at h
      simpa [V] using h
    show ∀ᶠ x in residual ℝ, x ∈ D
    filter_upwards [hV_res, hVD] with x hxV hxVD
    rw [← hxVD]
    exact hxV
  · left
    have hUempty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hUne
    show ∀ᶠ x in residual ℝ, x ∈ Dᶜ
    filter_upwards [hDU] with x hx
    simpa [hUempty] using hx

private lemma all_residual_of_nonempty
    (φ : ℝ →ₗ[ℚ] ℚ) (hsurj : Function.Surjective φ)
    (r : ℝ) (hrpos : 0 < r) (hrker : φ r = 0)
    (F : Set ℚ) (hFmeas : ∀ y : ℚ, MeasurableSet {t : ℝ | y - φ t ∈ F})
    (hFne : F.Nonempty) :
    ∀ y : ℚ, {t : ℝ | y - φ t ∈ F} ∈ residual ℝ := by
  classical
  let D : ℚ → Set ℝ := fun y ↦ {t : ℝ | y - φ t ∈ F}
  have hDinv (y : ℚ) (q : ℚ) (t : ℝ) : t + (q : ℝ) * r ∈ D y ↔ t ∈ D y := by
    have hmul : φ ((q : ℝ) * r) = 0 := linearMap_smul_ker φ hrker q
    have hsub : y - φ (t + (q : ℝ) * r) = y - φ t := by
      rw [map_add, hmul, add_zero]
    change y - φ (t + (q : ℝ) * r) ∈ F ↔ y - φ t ∈ F
    rw [hsub]
  have hD_dich (y : ℚ) : IsMeagre (D y) ∨ D y ∈ residual ℝ :=
    isMeagre_or_mem_residual_of_translate_invariant r hrpos (D y) (hFmeas y) (hDinv y)
  have hcover : ∀ t : ℝ, ∃ y : ℚ, t ∈ D y := by
    intro t
    obtain ⟨e, he⟩ := hFne
    refine ⟨e + φ t, ?_⟩
    change e + φ t - φ t ∈ F
    simpa using he
  have hsome : ∃ y0, D y0 ∈ residual ℝ := by
    by_contra hnone
    push Not at hnone
    have hAll : ∀ y : ℚ, IsMeagre (D y) := by
      intro y
      rcases hD_dich y with h | h
      · exact h
      · exact absurd h (hnone y)
    have hunion : IsMeagre (⋃ y : ℚ, D y) := isMeagre_iUnion fun y : ℚ ↦ hAll y
    have hsub : (Set.univ : Set ℝ) ⊆ ⋃ y : ℚ, D y := by
      intro t _
      exact Set.mem_iUnion.mpr (hcover t)
    have huniv : IsMeagre (Set.univ : Set ℝ) := IsMeagre.mono hsub hunion
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty huniv
  obtain ⟨y0, hy0⟩ := hsome
  intro y
  change D y ∈ residual ℝ
  obtain ⟨c, hc⟩ := hsurj (y - y0)
  have htrans : D y = (fun t : ℝ ↦ t + c) '' D y0 := by
    ext t
    constructor
    · intro ht
      refine ⟨t - c, ?_, by simp⟩
      change y0 - φ (t - c) ∈ F
      have h1 : y0 - φ (t - c) = y - φ t := by
        rw [map_sub, hc]
        ring
      rw [h1]; exact ht
    · rintro ⟨u, hu, rfl⟩
      change y - φ (u + c) ∈ F
      have h1 : y - φ (u + c) = y0 - φ u := by
        rw [map_add, hc]
        ring
      rw [h1]; exact hu
  rw [htrans]
  exact (mem_residual_addRight_image_iff (D y0) c).mpr hy0

private lemma eq_const_of_spaceTimeInvariant
    (φ : ℝ →ₗ[ℚ] ℚ) (hsurj : Function.Surjective φ)
    (r : ℝ) (hrpos : 0 < r) (hrker : φ r = 0)
    (f : ℚ × ℝ≥0 → ℝ) (hfm : Measurable f)
    (hfeq : ∀ (x : ℚ) (s t : ℝ≥0), f (x, s) = f (x + φ (t : ℝ), s + t)) :
    ∃ c, ∀ p, f p = c := by
  classical
  let g : ℚ → ℝ := fun x ↦ f (x, 0)
  have hft : ∀ (x : ℚ) (t : ℝ≥0), f (x, t) = g (x - φ (t : ℝ)) := by
    intro x t
    have h := hfeq (x - φ (t : ℝ)) 0 t
    simpa [g, sub_add_cancel, zero_add] using h.symm
  let E : ℚ → Set ℚ := fun q ↦ {y | (q : ℝ) < g y}
  have hD_meas : ∀ (q y : ℚ), MeasurableSet {t : ℝ | y - φ t ∈ E q} := by
    intro q y
    have hslice : MeasurableSet {t : ℝ≥0 | (q : ℝ) < f (y, t)} := by
      have hF : MeasurableSet {p : ℚ × ℝ≥0 | (q : ℝ) < f p} := by
        exact hfm measurableSet_Ioi
      have hpair : Measurable (fun t : ℝ≥0 ↦ (y, t)) := measurable_const.prodMk measurable_id
      exact hpair hF
    let Fq : Set ℚ := E q
    have hD_nonneg :
        {t : ℝ | y - φ t ∈ Fq} ∩ Set.Ici (0 : ℝ) =
          ((↑) : ℝ≥0 → ℝ) '' {t : ℝ≥0 | (q : ℝ) < f (y, t)} := by
      ext z
      constructor
      · rintro ⟨hzD, hz0⟩
        let znn : ℝ≥0 := ⟨z, hz0⟩
        refine ⟨znn, ?_, ?_⟩
        · have hzD' : (q : ℝ) < g (y - φ z) := hzD
          have hft' := hft y znn
          show (q : ℝ) < f (y, znn)
          rw [hft']
          have hzz : (znn : ℝ) = z := NNReal.coe_mk z hz0
          rw [hzz]
          exact hzD'
        · rfl
      · rintro ⟨t, ht, rfl⟩
        refine ⟨?_, t.coe_nonneg⟩
        have hft' := hft y t
        have hg' : (q : ℝ) < g (y - φ (t : ℝ)) := by
          simpa [hft'] using ht
        simpa [Fq, E] using hg'
    have hD_nonneg_meas : MeasurableSet ({t : ℝ | y - φ t ∈ Fq} ∩ Set.Ici (0 : ℝ)) :=
      hD_nonneg ▸ MeasurableSet.subtype_image measurableSet_Ici hslice
    have hD_union :
        {t : ℝ | y - φ t ∈ Fq} =
          ⋃ n : ℕ, (fun t : ℝ ↦ t + (n : ℝ) * r) ⁻¹'
            ({t : ℝ | y - φ t ∈ Fq} ∩ Set.Ici (0 : ℝ)) := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ici]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_ge (-t / r)
        refine ⟨n, ?_, ?_⟩
        · have hnr : φ ((n : ℝ) * r) = 0 := by
            rw [← nsmul_eq_mul, map_nsmul, hrker, smul_zero]
          have hphi : φ (t + (n : ℝ) * r) = φ t := by
            rw [map_add, hnr, add_zero]
          show y - φ (t + (n : ℝ) * r) ∈ Fq
          simpa [hphi] using ht
        · have h1 : -t ≤ (n : ℝ) * r := by
            have hm := mul_le_mul_of_nonneg_right hn (le_of_lt hrpos)
            rwa [div_mul_cancel₀ (-t) (ne_of_gt hrpos)] at hm
          linarith
      · rintro ⟨n, htn, _⟩
        have hnr : φ ((n : ℝ) * r) = 0 := by
          rw [← nsmul_eq_mul, map_nsmul, hrker, smul_zero]
        have hphi : φ (t + (n : ℝ) * r) = φ t := by
          rw [map_add, hnr, add_zero]
        show y - φ t ∈ Fq
        simpa [hphi] using htn
    have hD_union_meas : MeasurableSet ({t : ℝ | y - φ t ∈ Fq}) :=
      hD_union ▸ MeasurableSet.iUnion fun n =>
        (measurable_add_const ((n : ℝ) * r)) hD_nonneg_meas
    exact hD_union_meas
  have hEempty_or_univ : ∀ q : ℚ, E q = ∅ ∨ E q = Set.univ := by
    intro q
    have hEmeas : ∀ y : ℚ, MeasurableSet {t : ℝ | y - φ t ∈ E q} := hD_meas q
    have hEcmeas : ∀ y : ℚ, MeasurableSet {t : ℝ | y - φ t ∈ (E q)ᶜ} := by
      intro y
      have h := (hEmeas y).compl
      simpa [Set.compl_ofPred, Set.mem_ofPred_eq] using h
    by_cases hEne : (E q).Nonempty
    · right
      by_contra hEnu
      have hEcne : (E q)ᶜ.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        apply hEnu
        rw [← compl_compl (E q), h]
        simp
      have h1 : {t : ℝ | (0 : ℚ) - φ t ∈ E q} ∈ residual ℝ :=
        all_residual_of_nonempty φ hsurj r hrpos hrker (E q) hEmeas hEne 0
      have h2 : {t : ℝ | (0 : ℚ) - φ t ∈ (E q)ᶜ} ∈ residual ℝ :=
        all_residual_of_nonempty φ hsurj r hrpos hrker (E q)ᶜ hEcmeas hEcne 0
      have h2' : ({t : ℝ | (0 : ℚ) - φ t ∈ E q})ᶜ ∈ residual ℝ := by
        simpa [Set.compl_ofPred] using h2
      exact not_isMeagre_of_mem_residual h1 h2'
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hEne
  have hg_const : ∀ y y' : ℚ, g y = g y' := by
    intro y y'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hy : y ∉ E q := by
        simp only [E, Set.mem_ofPred_eq]
        linarith
      have hy' : y' ∈ E q := by
        simp only [E, Set.mem_ofPred_eq]
        exact hq2
      rcases hEempty_or_univ q with h | h
      · simp [h] at hy'
      · simp [h] at hy
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
      have hy : y ∈ E q := by
        simp only [E, Set.mem_ofPred_eq]
        exact hq2
      have hy' : y' ∉ E q := by
        simp only [E, Set.mem_ofPred_eq]
        linarith
      rcases hEempty_or_univ q with h | h
      · simp [h] at hy
      · simp [h] at hy'
  refine ⟨g 0, ?_⟩
  rintro ⟨x, t⟩
  rw [hft]
  exact hg_const _ _

private lemma linearMap_nat_mul_ker (φ : ℝ →ₗ[ℚ] ℚ) {r : ℝ} (hr : φ r = 0) (n : ℕ) :
    φ ((n : ℝ) * r) = 0 := by
  rw [← nsmul_eq_mul, map_nsmul, hr, smul_zero]

private noncomputable def addTransitionKernel (φ : ℝ →ₗ[ℚ] ℚ) : ℝ≥0 → Kernel ℚ ℚ :=
  fun t ↦ Kernel.deterministic (fun y : ℚ ↦ y + φ (t : ℝ)) Measurable.of_discrete

private lemma addTransitionKernel_apply (φ : ℝ →ₗ[ℚ] ℚ) (t : ℝ≥0) (y : ℚ) :
    addTransitionKernel φ t y = Measure.dirac (y + φ (t : ℝ)) := rfl

private lemma addTransitionKernel_isTransitionSemigroup (φ : ℝ →ₗ[ℚ] ℚ) :
    Kernel.IsTransitionSemigroup (addTransitionKernel φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    unfold addTransitionKernel
    infer_instance
  · ext y : 1
    rw [addTransitionKernel_apply]
    simp [map_zero, Kernel.id_apply]
  · intro s t
    ext y : 1
    rw [addTransitionKernel_apply]
    -- LHS dirac (y + φ(s+t)); RHS (κ t ∘ₖ κ s) y
    have hcomp : (addTransitionKernel φ t ∘ₖ addTransitionKernel φ s) y =
        Measure.dirac ((fun z : ℚ ↦ z + φ (t : ℝ)) (y + φ (s : ℝ))) := by
      rw [show addTransitionKernel φ t = Kernel.deterministic (fun z : ℚ ↦ z + φ (t : ℝ)) Measurable.of_discrete from rfl,
          show addTransitionKernel φ s = Kernel.deterministic (fun z : ℚ ↦ z + φ (s : ℝ)) Measurable.of_discrete from rfl]
      rw [Kernel.deterministic_comp_deterministic]
      rfl
    rw [hcomp]
    congr 1
    rw [NNReal.coe_add, map_add]
    ring

private noncomputable def addPathKernel (φ : ℝ →ₗ[ℚ] ℚ) : Kernel ℚ (ℝ≥0 → ℚ) :=
  Kernel.deterministic (fun x : ℚ ↦ fun t : ℝ≥0 ↦ x + φ (t : ℝ))
    (Measurable.of_eval fun _ ↦ Measurable.of_discrete)

private lemma addPathKernel_apply (φ : ℝ →ₗ[ℚ] ℚ) (x : ℚ) :
    addPathKernel φ x = Measure.dirac (fun t : ℝ≥0 ↦ x + φ (t : ℝ)) := rfl

private lemma isPathLaw_dirac_add (φ : ℝ →ₗ[ℚ] ℚ) (x : ℚ) :
    IsPathLaw (fun s t : ℝ≥0 ↦ addTransitionKernel φ (t - s))
      (Measure.dirac x)
      (addPathKernel φ x) := by
  classical
  let X : ℝ≥0 → Unit → ℚ := fun t _ ↦ x + φ (t : ℝ)
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) :=
    Filtration.const ℝ≥0 (⊤ : MeasurableSpace Unit) le_top
  let P : Measure Unit := Measure.dirac ()
  have hX : HasTransitionKernels X 𝓕 (fun s t : ℝ≥0 ↦ addTransitionKernel φ (t - s)) P := by
    refine ⟨?_, ?_, ?_⟩
    · intro t
      exact measurable_const
    · intro s t hst
      unfold addTransitionKernel
      infer_instance
    · intro s t hst B hB
      have hωst : x + φ (s : ℝ) + φ ((t - s : ℝ≥0) : ℝ) = x + φ (t : ℝ) := by
        have hts : (s : ℝ) + ((t - s : ℝ≥0) : ℝ) = (t : ℝ) := by
          rw [NNReal.coe_sub hst]
          ring
        calc
          x + φ (s : ℝ) + φ ((t - s : ℝ≥0) : ℝ)
              = x + (φ (s : ℝ) + φ ((t - s : ℝ≥0) : ℝ)) := by ring
          _ = x + φ ((s : ℝ) + ((t - s : ℝ≥0) : ℝ)) := by rw [map_add]
          _ = x + φ (t : ℝ) := by rw [hts]
      let c : ℝ := B.indicator (fun _ ↦ (1 : ℝ)) (x + φ (t : ℝ))
      have hind : (X t ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) = fun _ => c := by
        ext u
        simp only [Set.indicator, Set.mem_preimage]
        change (if x + φ (t : ℝ) ∈ B then (1 : ℝ) else 0) = c
        simp [c, Set.indicator]
      have hcond : P[((X t) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | 𝓕 s] = fun _ => c := by
        rw [hind, condExp_const (𝓕.le s)]
      rw [hcond]
      refine Eventually.of_forall fun u => ?_
      -- RHS equals c
      change c = (addTransitionKernel φ (t - s) (X s u)).real B
      have hXs : X s u = x + φ (s : ℝ) := rfl
      have hμ : addTransitionKernel φ (t - s) (X s u) = Measure.dirac (x + φ (t : ℝ)) := by
        rw [hXs, addTransitionKernel_apply, hωst]
      rw [hμ, Measure.dirac_real_apply]
      simp [c, Set.indicator]
  have hlaw : IsPathLaw (fun s t : ℝ≥0 ↦ addTransitionKernel φ (t - s))
      (P.map (X ⊥)) (P.map fun u t ↦ X t u) :=
    Kallenberg.Internal.Markov.isPathLaw_map hX
  convert hlaw using 1
  · simp [P, X, map_zero]
  · rw [addPathKernel_apply]
    simp [P, X]

private lemma tail_event_measurable
    (r : ℝ) (hrpos : 0 < r) :
    let rnn : ℝ≥0 := NNReal.mk r (le_of_lt hrpos)
    let A : Set (ℝ≥0 → ℚ) := {x | ∀ᶠ n : ℕ in atTop, x ((n : ℝ≥0) * rnn) = 0}
    MeasurableSet[MeasurableSpace.shiftTail (shiftPath : ℝ≥0 → (ℝ≥0 → ℚ) → ℝ≥0 → ℚ)] A ∧
      MeasurableSet A := by
  intro rnn A
  have htail_le : MeasurableSpace.shiftTail (shiftPath : ℝ≥0 → (ℝ≥0 → ℚ) → ℝ≥0 → ℚ) ≤
      (inferInstance : MeasurableSpace (ℝ≥0 → ℚ)) := by
    rw [MeasurableSpace.shiftTail]
    exact (iInf_le (fun t : ℝ≥0 => (inferInstance : MeasurableSpace (ℝ≥0 → ℚ)).comap (shiftPath t)) 0).trans
      (measurable_shiftPath 0).comap_le
  have hA_tail : MeasurableSet[MeasurableSpace.shiftTail (shiftPath : ℝ≥0 → (ℝ≥0 → ℚ) → ℝ≥0 → ℚ)] A := by
    rw [MeasurableSpace.shiftTail, MeasurableSpace.measurableSet_iInf]
    intro t
    rw [MeasurableSpace.measurableSet_comap]
    let B : Set (ℝ≥0 → ℚ) := {x | ∀ᶠ n : ℕ in atTop, x ((n : ℝ≥0) * rnn - t) = 0}
    refine ⟨B, ?_, ?_⟩
    · have hB_eq : B = ⋃ N : ℕ, ⋂ n : ℕ,
          {x : ℝ≥0 → ℚ | N ≤ n → x ((n : ℝ≥0) * rnn - t) = 0} := by
        ext x
        simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
        rw [Filter.eventually_atTop]
      rw [hB_eq]
      refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => ?_
      by_cases hNn : N ≤ n
      · simp only [hNn, true_implies]
        exact (measurable_pi_apply ((n : ℝ≥0) * rnn - t)) (measurableSet_singleton 0)
      · simp [hNn]
    · ext x
      simp only [Set.mem_preimage, B, A, Set.mem_ofPred_eq, shiftPath]
      have hlarge : ∃ N : ℕ, ∀ n ≥ N, t ≤ (n : ℝ≥0) * rnn := by
        obtain ⟨N, hN⟩ := exists_nat_ge ((t : ℝ) / r)
        refine ⟨N, fun n hn => ?_⟩
        have h1 : (t : ℝ) / r ≤ (n : ℝ) := le_trans hN (by exact_mod_cast hn)
        have h2 : (t : ℝ) ≤ (n : ℝ) * r := by
          have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hrpos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hrpos)] at hm
        refine NNReal.coe_le_coe.mp ?_
        have hcoe : (rnn : ℝ) = r := NNReal.coe_mk r (le_of_lt hrpos)
        rw [NNReal.coe_mul, NNReal.coe_natCast]
        change (t : ℝ) ≤ (n : ℝ) * (rnn : ℝ)
        rw [hcoe]
        exact h2
      have hev : ∀ᶠ n : ℕ in atTop, t ≤ (n : ℝ≥0) * rnn :=
        Filter.eventually_atTop.mpr hlarge
      constructor
      · intro hx
        filter_upwards [hx, hev] with n hn hlt
        have hsub : ((n : ℝ≥0) * rnn - t) + t = (n : ℝ≥0) * rnn :=
          tsub_add_cancel_of_le hlt
        simpa [hsub] using hn
      · intro hx
        filter_upwards [hx, hev] with n hn hlt
        have hsub : ((n : ℝ≥0) * rnn - t) + t = (n : ℝ≥0) * rnn :=
          tsub_add_cancel_of_le hlt
        simpa [hsub] using hn
  exact ⟨hA_tail, htail_le A hA_tail⟩

private noncomputable def hamelMu : Measure ℚ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private lemma isProbabilityMeasure_hamelMu : IsProbabilityMeasure hamelMu := by
  constructor
  simp [hamelMu]
  have h : ((2⁻¹ + 2⁻¹ : ℝ≥0∞).toReal) = 1 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp
    norm_num
  exact (ENNReal.toReal_eq_one_iff _).mp h

private lemma zero_path_mem_tail_event (φ : ℝ →ₗ[ℚ] ℚ)
    (r : ℝ) (hrpos : 0 < r) (hrker : φ r = 0) :
    let rnn : ℝ≥0 := NNReal.mk r (le_of_lt hrpos)
    (fun t : ℝ≥0 ↦ (0 : ℚ) + φ (t : ℝ)) ∈
      {x : ℝ≥0 → ℚ | ∀ᶠ n : ℕ in atTop, x ((n : ℝ≥0) * rnn) = 0} := by
  intro rnn
  rw [Set.mem_ofPred_eq]
  refine Eventually.of_forall fun n => ?_
  have hcoe : (((n : ℝ≥0) * rnn : ℝ≥0) : ℝ) = (n : ℝ) * r := by
    have hcoe_r : (rnn : ℝ) = r := NNReal.coe_mk r (le_of_lt hrpos)
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    change (n : ℝ) * (rnn : ℝ) = (n : ℝ) * r
    rw [hcoe_r]
  have hzero : φ (((n : ℝ≥0) * rnn : ℝ≥0) : ℝ) = 0 := by
    rw [hcoe]
    exact linearMap_nat_mul_ker φ hrker n
  change (0 : ℚ) + φ (((n : ℝ≥0) * rnn : ℝ≥0) : ℝ) = 0
  rw [zero_add, hzero]

private lemma one_path_not_mem_tail_event (φ : ℝ →ₗ[ℚ] ℚ)
    (r : ℝ) (hrpos : 0 < r) (hrker : φ r = 0) :
    let rnn : ℝ≥0 := NNReal.mk r (le_of_lt hrpos)
    (fun t : ℝ≥0 ↦ (1 : ℚ) + φ (t : ℝ)) ∉
      {x : ℝ≥0 → ℚ | ∀ᶠ n : ℕ in atTop, x ((n : ℝ≥0) * rnn) = 0} := by
  intro rnn h
  rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  have hcoe : (((N : ℝ≥0) * rnn : ℝ≥0) : ℝ) = (N : ℝ) * r := by
    have hcoe_r : (rnn : ℝ) = r := NNReal.coe_mk r (le_of_lt hrpos)
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    change (N : ℝ) * (rnn : ℝ) = (N : ℝ) * r
    rw [hcoe_r]
  have hzero : φ (((N : ℝ≥0) * rnn : ℝ≥0) : ℝ) = 0 := by
    rw [hcoe]
    exact linearMap_nat_mul_ker φ hrker N
  have hval : (1 : ℚ) + φ (((N : ℝ≥0) * rnn : ℝ≥0) : ℝ) = 1 := by
    rw [hzero, add_zero]
  have hz := hN N le_rfl
  change (1 : ℚ) + φ (((N : ℝ≥0) * rnn : ℝ≥0) : ℝ) = 0 at hz
  rw [hval] at hz
  exact one_ne_zero hz

private lemma hamelMu_bind_tail_event (φ : ℝ →ₗ[ℚ] ℚ)
    (r : ℝ) (hrpos : 0 < r) (hrker : φ r = 0) :
    let rnn : ℝ≥0 := NNReal.mk r (le_of_lt hrpos)
    let A : Set (ℝ≥0 → ℚ) := {x | ∀ᶠ n : ℕ in atTop, x ((n : ℝ≥0) * rnn) = 0}
    MeasurableSet A → (hamelMu.bind (addPathKernel φ)) A = (1 / 2 : ℝ≥0∞) := by
  intro rnn A hA
  have hzero := zero_path_mem_tail_event φ r hrpos hrker
  have hone := one_path_not_mem_tail_event φ r hrpos hrker
  change (addPathKernel φ ∘ₘ hamelMu) A = (1 / 2 : ℝ≥0∞)
  rw [Measure.bind_apply hA (addPathKernel φ).measurable.aemeasurable]
  simp only [hamelMu, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  rw [addPathKernel_apply, addPathKernel_apply]
  have h0 : (Measure.dirac (fun t : ℝ≥0 ↦ (0 : ℚ) + φ (t : ℝ))) A = 1 :=
    Measure.dirac_apply_of_mem hzero
  have h1 : (Measure.dirac (fun t : ℝ≥0 ↦ (1 : ℚ) + φ (t : ℝ))) A = 0 :=
    (dirac_eq_zero_iff_notMem hA).mpr hone
  rw [h0, h1]
  norm_num

private lemma etvDist_dirac_of_separated {α : Type*} [MeasurableSpace α] {a b : α}
    (S : Set α) (hS : MeasurableSet S) (ha : a ∈ S) (hb : b ∉ S) :
    etvDist (Measure.dirac a) (Measure.dirac b) = 2 := by
  classical
  have h := etvDist_restrict_add_compl (μ := Measure.dirac a) (ν := Measure.dirac b) hS
  rw [restrict_dirac' hS, restrict_dirac' hS, restrict_dirac' hS.compl,
    restrict_dirac' hS.compl] at h
  have ha' : a ∉ Sᶜ := by simpa using ha
  have hb' : b ∈ Sᶜ := by simpa using hb
  simp [ha, hb, ha', hb', etvDist_zero_left, etvDist_zero_right] at h
  rw [h.symm]
  norm_num

private lemma isProbabilityMeasure_hamelMu_bind (φ : ℝ →ₗ[ℚ] ℚ) :
    IsProbabilityMeasure (hamelMu.bind (addPathKernel φ)) := by
  have := isProbabilityMeasure_hamelMu
  refine isProbabilityMeasure_bind (addPathKernel φ).measurable.aemeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [addPathKernel_apply]
  infer_instance

private lemma not_isStronglyErgodic_addPathKernel (φ : ℝ →ₗ[ℚ] ℚ) :
    ¬ IsStronglyErgodic (shiftPath : ℝ≥0 → (ℝ≥0 → ℚ) → ℝ≥0 → ℚ) (addPathKernel φ) := by
  intro hstrong
  have hT := hstrong (Measure.dirac (0 : ℚ)) (Measure.dirac (1 : ℚ))
  let ω0 : ℝ≥0 → ℚ := fun t ↦ (0 : ℚ) + φ (t : ℝ)
  let ω1 : ℝ≥0 → ℚ := fun t ↦ (1 : ℚ) + φ (t : ℝ)
  have hbind0 : (Measure.dirac (0 : ℚ)).bind (addPathKernel φ) = Measure.dirac ω0 := by
    rw [Measure.dirac_bind (addPathKernel φ).measurable, addPathKernel_apply]
  have hbind1 : (Measure.dirac (1 : ℚ)).bind (addPathKernel φ) = Measure.dirac ω1 := by
    rw [Measure.dirac_bind (addPathKernel φ).measurable, addPathKernel_apply]
  have hconst : ∀ t : ℝ≥0,
      etvDist (((Measure.dirac (0 : ℚ)).bind (addPathKernel φ)).map (shiftPath t))
        (((Measure.dirac (1 : ℚ)).bind (addPathKernel φ)).map (shiftPath t)) = 2 := by
    intro t
    rw [hbind0, hbind1, Measure.map_dirac' (measurable_shiftPath t),
      Measure.map_dirac' (measurable_shiftPath t)]
    let S : Set (ℝ≥0 → ℚ) := {x | x (0 : ℝ≥0) = φ (t : ℝ)}
    have hS : MeasurableSet S := by
      have h_eval : Measurable (fun x : ℝ≥0 → ℚ ↦ x (0 : ℝ≥0)) := measurable_pi_apply (0 : ℝ≥0)
      exact h_eval (measurableSet_singleton (φ (t : ℝ)))
    have ha : shiftPath t ω0 ∈ S := by
      simp [S, shiftPath, ω0]
    have hb : shiftPath t ω1 ∉ S := by
      intro h
      simp [S, shiftPath, ω1] at h
    exact etvDist_dirac_of_separated S hS ha hb
  have hconst_fun : (fun t : ℝ≥0 ↦
      etvDist (((Measure.dirac (0 : ℚ)).bind (addPathKernel φ)).map (shiftPath t))
        (((Measure.dirac (1 : ℚ)).bind (addPathKernel φ)).map (shiftPath t))) =
      fun _ ↦ (2 : ℝ≥0∞) := funext hconst
  rw [hconst_fun] at hT
  have h20 : (2 : ℝ≥0∞) = 0 := tendsto_nhds_unique tendsto_const_nhds hT
  have hreal := congrArg ENNReal.toReal h20
  norm_num at hreal

/-- [kallenberg2021], Theorem 26.10 in continuous time, the reading without measurability in the
time does not hold: there is a transition semigroup on `ℚ`, with laws on the space of all paths, for
which (iii) holds, and (i), (ii) and (iv) fail. The process is `X_t = X_0 + φ(t)`, where `φ : ℝ → ℚ`
is additive and not `0`; the kernels are not measurable in the time. -/
theorem exists_forall_isSpaceTimeInvariant_const_and_not_isStronglyErgodic :
    ∃ (κ : ℝ≥0 → Kernel ℚ ℚ) (P : Kernel ℚ (ℝ≥0 → ℚ)), Kernel.IsTransitionSemigroup κ ∧
      (∀ x, IsPathLaw (fun s t ↦ κ (t - s)) (Measure.dirac x) (P x)) ∧
      (∀ f : ℚ × ℝ≥0 → ℝ, IsSpaceTimeInvariant κ f → ∃ c, ∀ p, f p = c) ∧
      (∃ μ : Measure ℚ, IsProbabilityMeasure μ ∧ ∃ A : Set (ℝ≥0 → ℚ),
        MeasurableSet[MeasurableSpace.shiftTail (shiftPath : ℝ≥0 → (ℝ≥0 → ℚ) → ℝ≥0 → ℚ)] A ∧ (μ.bind P) A ≠ 0 ∧ (μ.bind P) A ≠ 1) ∧
      (∃ μ : Measure ℚ, IsProbabilityMeasure μ ∧ ¬ IsShiftMixing shiftPath (μ.bind P)) ∧ ¬ IsStronglyErgodic shiftPath P := by
  classical
  let φ := ratFunctional
  obtain ⟨r, hrpos, hrker⟩ := exists_pos_ker
  let rnn : ℝ≥0 := NNReal.mk r (le_of_lt hrpos)
  let A : Set (ℝ≥0 → ℚ) := {x | ∀ᶠ n : ℕ in atTop, x ((n : ℝ≥0) * rnn) = 0}
  have hAinfo := tail_event_measurable r hrpos
  have hA_tail : MeasurableSet[MeasurableSpace.shiftTail (shiftPath : ℝ≥0 → (ℝ≥0 → ℚ) → ℝ≥0 → ℚ)] A :=
    hAinfo.1
  have hA_meas : MeasurableSet A := hAinfo.2
  have hbindA : (hamelMu.bind (addPathKernel φ)) A = (1 / 2 : ℝ≥0∞) :=
    hamelMu_bind_tail_event φ r hrpos hrker hA_meas
  have hA0 : (hamelMu.bind (addPathKernel φ)) A ≠ 0 := by
    rw [hbindA]
    simp
  have hA1 : (hamelMu.bind (addPathKernel φ)) A ≠ 1 := by
    rw [hbindA]
    exact (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top).ne
  refine ⟨addTransitionKernel φ, addPathKernel φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact addTransitionKernel_isTransitionSemigroup φ
  · intro x
    exact isPathLaw_dirac_add φ x
  · intro f hf
    have hfeq : ∀ (x : ℚ) (s t : ℝ≥0), f (x, s) = f (x + φ (t : ℝ), s + t) := by
      intro x s t
      rw [hf.eq_integral x s t, addTransitionKernel_apply, integral_dirac]
    exact eq_const_of_spaceTimeInvariant φ ratFunctional_surjective r hrpos hrker f
      hf.measurable hfeq
  · exact ⟨hamelMu, isProbabilityMeasure_hamelMu, A, hA_tail, hA0, hA1⟩
  · refine ⟨hamelMu, isProbabilityMeasure_hamelMu, ?_⟩
    intro hmix
    have := isProbabilityMeasure_hamelMu_bind φ
    have htriv := (Kallenberg.Internal.ErgodicTheory.isShiftMixing_iff_shiftTail
      (θ := (shiftPath : ℝ≥0 → (ℝ≥0 → ℚ) → ℝ≥0 → ℚ))
      measurable_shiftPath (fun s t x ↦ funext fun u ↦ congrArg x (add_assoc u s t))
      (hamelMu.bind (addPathKernel φ))).mp hmix
    rcases htriv A hA_tail with h | h
    · exact hA0 h
    · exact hA1 h
  · exact not_isStronglyErgodic_addPathKernel φ

end Kallenberg.Internal.ErgodicTheory
