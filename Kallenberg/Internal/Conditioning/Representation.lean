/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Representation
public import Kallenberg.Internal.Measure.OrbitMeasures
public import Kallenberg.Conditioning.Disintegration

/-! # The conditioning representation: proofs -/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe u v w x

namespace Kallenberg.Internal.Conditioning.Representation

open scoped ENNReal unitInterval

/-- [kallenberg2021], Corollary A1.3: on the given probability space the representation can
fail. On a space with two points of probability `1/2`, let `𝒢` contain all the sets, `ξ = η = ω`
and `f (t, u) = t`. Then `τ = ξ`, and only constant variables are independent of `τ`. -/
theorem exists_not_conditioning_representation :
    ∃ (P : Measure Bool) (f : Bool × Bool → Bool) (ξ η : Bool → Bool) (κ : Kernel Bool Bool),
      IsProbabilityMeasure P ∧ Measurable f ∧ Measurable ξ ∧ Measurable η ∧ IsMarkovKernel κ ∧ HasCondDistrib ξ id κ P ∧
        (∀ ω, ∃ t, κ ω = P.map fun ω' ↦ f (t, η ω')) ∧
          ¬ ∃ τ η' : Bool → Bool, Measurable τ ∧ Measurable η' ∧ IdentDistrib η' η P P ∧ IndepFun η' τ P ∧
            ∀ᵐ ω ∂P, ξ ω = f (τ ω, η' ω) := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have hP : IsProbabilityMeasure P := by
    constructor
    simp [P, ENNReal.inv_two_add_inv_two]
  have hP_univ : P Set.univ = 1 := hP.measure_univ
  have hP_univ' : P ({false, true} : Set Bool) = 1 := by simpa using hP_univ
  have hP_true : P ({true} : Set Bool) = 1 / 2 := by simp [P]
  have hP_false : P ({false} : Set Bool) = 1 / 2 := by simp [P]
  have hκ : IsMarkovKernel (Kernel.id : Kernel Bool Bool) := inferInstance
  have hcond : HasCondDistrib (id : Bool → Bool) id (Kernel.id : Kernel Bool Bool) P := by
    constructor
    · exact (measurable_id.prod measurable_id).aemeasurable
    · rw [Measure.compProd_id, Measure.map_id]
      rfl
  refine ⟨P, Prod.fst, id, id, Kernel.id, hP, measurable_fst, measurable_id, measurable_id, hκ, hcond, ?_, ?_⟩
  · intro ω
    refine ⟨ω, ?_⟩
    simp [Kernel.id, Kernel.deterministic_apply, Measure.map_const, hP_univ']
  · rintro ⟨τ, η', hτm, hη'm, hident, hindep, hae⟩
    have hτ_ae : τ =ᵐ[P] id := by
      filter_upwards [hae] with ω hω
      simpa using hω.symm
    have hτ : τ = id := by
      funext ω
      have hzero : P {x | τ x ≠ x} = 0 := by
        have := ae_iff.mp hτ_ae
        simpa using this
      by_contra hne
      have hmem : ω ∈ {x | τ x ≠ x} := hne
      have hpos : 0 < P {x | τ x ≠ x} := by
        refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hmem))
        cases ω <;> simp [P]
      exact hpos.ne' hzero
    have hindep_id : IndepFun η' id P := by
      rw [hτ] at hindep
      exact hindep
    have hident_law : P.map η' = P := by
      have := hident.map_eq
      simpa using this
    have hprod : P.map (fun ω => (η' ω, id ω)) = (P.map η').prod (P.map id) :=
      (indepFun_iff_map_prod_eq_prod_map_map hη'm.aemeasurable measurable_id.aemeasurable).mp hindep_id
    have hL := congrArg (fun μ : Measure (Bool × Bool) => μ ({true} ×ˢ {true})) hprod
    have hR : ((P.map η').prod (P.map id)) ({true} ×ˢ {true}) = 1 / 2 * (1 / 2) := by
      rw [hident_law, Measure.map_id, Measure.prod_prod, hP_true]
    rw [hR] at hL
    have hLval : P.map (fun ω => (η' ω, id ω)) ({true} ×ˢ {true}) =
        if η' true = true then 1 / 2 else 0 := by
      rw [Measure.map_apply (hη'm.prod measurable_id) (measurableSet_singleton true |>.prod
        (measurableSet_singleton true))]
      by_cases h : η' true = true <;> simp [h, P]
    rw [hLval] at hL
    have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2t : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    by_cases h : η' true = true
    · simp [h] at hL
      have hmul := congrArg (fun x : ℝ≥0∞ => 2 * x) hL
      rw [← mul_assoc, ENNReal.mul_inv_cancel h2 h2t, one_mul] at hmul
      have h2eq1 := congrArg (fun x : ℝ≥0∞ => 2 * x) hmul
      rw [mul_one, ENNReal.mul_inv_cancel h2 h2t] at h2eq1
      norm_num at h2eq1
    · simp [h] at hL

private lemma measurableSet_setOf_kernel_eq
    {Ω T S : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S]
    (κ : Kernel Ω S) [IsMarkovKernel κ] (F : Kernel T S) [IsMarkovKernel F] :
    MeasurableSet {p : Ω × T | κ p.1 = F p.2} := by
  obtain ⟨C, hC_count, hC_pi, hC_gen⟩ :=
    Kallenberg.Internal.Measure.exists_countable_isPiSystem_generateFrom S
  have : Countable C := hC_count.to_subtype
  have hset_eq : {p : Ω × T | κ p.1 = F p.2} =
      ⋂ s : C, {p : Ω × T | κ p.1 (s : Set S) = F p.2 (s : Set S)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h s
      rw [h]
    · intro h
      have hmeas : ∀ s ∈ C, κ p.1 s = F p.2 s := fun s hs => h ⟨s, hs⟩
      exact MeasureTheory.ext_of_generate_finite C hC_gen hC_pi hmeas (by simp)
  rw [hset_eq]
  refine MeasurableSet.iInter fun s => ?_
  have hs : MeasurableSet (s : Set S) := by
    rw [hC_gen]
    exact MeasurableSpace.measurableSet_generateFrom s.property
  have hκs : Measurable fun p : Ω × T => κ p.1 (s : Set S) :=
    (κ.measurable_coe hs).comp measurable_fst
  have hFs : Measurable fun p : Ω × T => F p.2 (s : Set S) :=
    (F.measurable_coe hs).comp measurable_snd
  exact measurableSet_eq_fun hκs hFs

private lemma exists_selection_and_kernel_eq
    {Ω S T : Type*} {𝒢 m : MeasurableSpace Ω} {P : @Measure Ω m}
    [IsFiniteMeasure P] [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    (h𝒢 : 𝒢 ≤ m) (κ : @Kernel Ω S 𝒢 _) [@IsMarkovKernel Ω S 𝒢 _ κ]
    (F : Kernel T S) [IsMarkovKernel F]
    (h : ∀ᵐ ω ∂P, ∃ t, κ ω = F t) :
    ∃ (τ : Ω → T) (hτ : Measurable[𝒢] τ),
      κ =ᵐ[P.trim h𝒢] F.comap τ hτ := by
  let instG : MeasurableSpace Ω := 𝒢
  let A : Set (Ω × T) := {p | κ p.1 = F p.2}
  have hA : MeasurableSet A := measurableSet_setOf_kernel_eq κ F
  let μ : Measure Ω := P.trim h𝒢
  have hμfin : IsFiniteMeasure μ := inferInstance
  obtain ⟨τ, hτ, hτsel⟩ :=
    MeasureTheory.exists_measurable_selection_ae_of_standardBorelSpace hA μ
  refine ⟨τ, hτ, ?_⟩
  have hmeas : MeasurableSet {ω | κ ω = F (τ ω)} := (measurable_id.prodMk hτ) hA
  rw [Filter.EventuallyEq, ae_iff]
  refine (trim_measurableSet_eq h𝒢 hmeas.compl).trans (ae_iff.mp ?_)
  filter_upwards [h, ae_of_ae_trim h𝒢 hτsel] with ω ⟨t, ht⟩ hsel
  exact hsel ⟨(ω, t), ht, rfl⟩

private lemma map_prodMap_compProd_comap
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (K : Kernel Y Z) [IsSFiniteKernel K]
    {g : X → Y} (hg : Measurable g) :
    (μ ⊗ₘ K.comap g hg).map (Prod.map g id) = (μ.map g) ⊗ₘ K := by
  ext s hs
  have hφ : Measurable (Prod.map g (id : Z → Z)) :=
    Measurable.prodMap hg measurable_id
  rw [Measure.map_apply hφ hs, Measure.compProd_apply (hφ hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
  rfl

private lemma compProd_eq_map_prod_of_kernel_eq
    {T U V : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V]
    (ν : Measure T) [SFinite ν] (q : Measure U) [SFinite q]
    (h : T × U → V) (hh : Measurable h)
    (J : Kernel T V) [IsSFiniteKernel J] (hJ : ∀ t, J t = q.map (fun u => h (t, u))) :
    ν ⊗ₘ J = (ν.prod q).map (fun p : T × U => (p.1, h p)) := by
  ext s hs
  have hF : Measurable (fun p : T × U => (p.1, h p)) := Measurable.prodMk measurable_fst hh
  rw [Measure.compProd_apply hs, Measure.map_apply hF hs, Measure.prod_apply (hF hs)]
  congr with t
  rw [hJ t, Measure.map_apply (by fun_prop : Measurable fun u => h (t, u))
    (measurable_prodMk_left hs)]
  rfl

private lemma kernel_rep_apply
    {Ω S T U : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace U] {P : Measure Ω} [IsFiniteMeasure P]
    {f : T × U → S} (hf : Measurable f) {η : Ω → U} (hη : Measurable η) :
    let q : Measure U := P.map η
    let J : Kernel T (S × U) :=
      ((Kernel.id : Kernel T T) ×ₖ (Kernel.const T q)).map (fun p : T × U => (f p, p.2))
    let F : Kernel T S := J.fst
    (∀ t, J t = q.map (fun u => (f (t, u), u))) ∧
      (∀ t, F t = P.map (fun ω => f (t, η ω))) := by
  intro q J F
  have hg : Measurable (fun p : T × U => (f p, p.2)) :=
    Measurable.prodMk hf measurable_snd
  have hJ : ∀ t, J t = q.map (fun u => (f (t, u), u)) := by
    intro t
    dsimp [J]
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hg measurable_prodMk_left]
    rfl
  refine ⟨hJ, fun t => ?_⟩
  dsimp [F]
  rw [Kernel.fst_eq, Kernel.map_apply _ measurable_fst, hJ t]
  rw [Measure.map_map measurable_fst (by fun_prop : Measurable (fun u => (f (t, u), u)))]
  change (P.map η).map (fun u => f (t, u)) = P.map (fun ω => f (t, η ω))
  rw [Measure.map_map (by fun_prop : Measurable (fun u => f (t, u))) hη]
  rfl

/-- [kallenberg2021], Corollary A1.3, with the extension of the probability space that underlies the
standing randomization convention before Theorem 8.17 made explicit. Let `κ` be a version of the
conditional law of `ξ` given `𝒢`. If, almost surely, `κ ω` is the law of `f (t, η)` for some
`t ∈ T`, then `ξ = f (τ, η̃)` almost surely, for a `𝒢`-measurable `τ` on the given space and a
random element `η̃` with the law of `η`, independent of `τ`, on an extension of it with projection
`π`. On an arbitrary given space `η̃` need not exist, see `exists_not_conditioning_representation`.
-/
theorem exists_extension_conditioning_representation {Ω : Type u} {S : Type v} {T : Type w} {U : Type x}
    {𝒢 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace T] [StandardBorelSpace T]
    [MeasurableSpace U] [StandardBorelSpace U] (h𝒢 : 𝒢 ≤ m)
    {f : T × U → S} (hf : Measurable f) {ξ : Ω → S} (hξ : Measurable ξ)
    {η : Ω → U} (hη : Measurable η)
    {κ : @Kernel Ω S 𝒢 _} [@IsMarkovKernel Ω S 𝒢 _ κ]
    (hκ : @HasCondDistrib Ω Ω S m 𝒢 _ ξ id κ P)
    (h : ∀ᵐ ω ∂P, ∃ t : T, κ ω = P.map fun ω' ↦ f (t, η ω')) :
    ∃ τ : Ω → T, Measurable[𝒢] τ ∧
      ∃ (Ω' : Type (max u x)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η' : Ω' → U),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable η' ∧
          IdentDistrib η' η P' P ∧ IndepFun η' (fun ω ↦ τ (π ω)) P' ∧
            ∀ᵐ ω ∂P', ξ (π ω) = f (τ (π ω), η' ω) := by
  have hNT : Nonempty T := by
    obtain ⟨ω, ⟨t, _⟩⟩ := h.exists
    exact ⟨t⟩
  have hΩ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hNU : Nonempty U := ⟨η hΩ.some⟩
  let q : Measure U := P.map η
  have hq : IsProbabilityMeasure q := by dsimp [q]; infer_instance
  let _instq : IsProbabilityMeasure q := hq
  let J : Kernel T (S × U) :=
    ((Kernel.id : Kernel T T) ×ₖ (Kernel.const T q)).map (fun p : T × U => (f p, p.2))
  have hJm : IsMarkovKernel J := by
    dsimp [J]
    exact Kernel.IsMarkovKernel.map _ (Measurable.prodMk hf measurable_snd)
  let F : Kernel T S := J.fst
  have hFm : IsMarkovKernel F := by
    dsimp [F]
    exact Kernel.IsMarkovKernel.fst J
  obtain ⟨hJ_apply, hF_apply⟩ := kernel_rep_apply (P := P) hf hη
  have hsel : ∀ᵐ ω ∂P, ∃ t, κ ω = F t := by
    filter_upwards [h] with ω hω
    rcases hω with ⟨t, ht⟩
    exact ⟨t, ht.trans (hF_apply t).symm⟩
  obtain ⟨τ, hτG, hκF⟩ := exists_selection_and_kernel_eq h𝒢 κ F hsel
  have hτm : Measurable τ := hτG.mono h𝒢 le_rfl
  let μ : @Measure Ω 𝒢 := @Measure.trim Ω 𝒢 m P h𝒢
  have hμprob : IsProbabilityMeasure μ := by
    constructor
    rw [show μ Set.univ = P Set.univ from
      MeasureTheory.trim_measurableSet_eq h𝒢 (show @MeasurableSet Ω 𝒢 Set.univ from MeasurableSet.univ)]
    exact measure_univ
  have hlaw_pair :
      @Measure.map Ω (T × S) m (@Prod.instMeasurableSpace T S ‹MeasurableSpace T› ‹MeasurableSpace S›)
        (fun ω => (τ ω, ξ ω)) P =
      @Measure.compProd T S ‹MeasurableSpace T› ‹MeasurableSpace S›
        (@Measure.map Ω T 𝒢 ‹MeasurableSpace T› τ μ) F := by
    let instG : MeasurableSpace Ω := 𝒢
    have h1 :
        @Measure.map Ω (Ω × S) m (@Prod.instMeasurableSpace Ω S 𝒢 ‹MeasurableSpace S›)
          (fun ω => (id ω, ξ ω)) P =
        @Measure.compProd Ω S 𝒢 ‹MeasurableSpace S› μ κ := by
      rw [hκ.map_eq, ← MeasureTheory.trim_eq_map h𝒢]
    have hmap := congrArg (fun ν :
      @Measure (Ω × S) (@Prod.instMeasurableSpace Ω S 𝒢 ‹MeasurableSpace S›) =>
        @Measure.map (Ω × S) (T × S)
          (@Prod.instMeasurableSpace Ω S 𝒢 ‹MeasurableSpace S›)
          (@Prod.instMeasurableSpace T S ‹MeasurableSpace T› ‹MeasurableSpace S›)
          (Prod.map τ id) ν) h1
    have hφ : @Measurable Ω (Ω × S) m (@Prod.instMeasurableSpace Ω S 𝒢 ‹MeasurableSpace S›)
        (fun ω => (id ω, ξ ω)) :=
      Measurable.prodMk (measurable_id'' h𝒢) hξ
    have hg : @Measurable (Ω × S) (T × S)
        (@Prod.instMeasurableSpace Ω S 𝒢 ‹MeasurableSpace S›)
        (@Prod.instMeasurableSpace T S ‹MeasurableSpace T› ‹MeasurableSpace S›)
        (Prod.map τ id) :=
      Measurable.prodMap hτG measurable_id
    rw [Measure.map_map hg hφ] at hmap
    rw [Measure.compProd_congr hκF, map_prodMap_compProd_comap] at hmap
    have hcomp : (Prod.map τ id) ∘ (fun ω : Ω => (id ω, ξ ω)) =
        fun ω => (τ ω, ξ ω) := by
      funext ω
      rfl
    rw [hcomp] at hmap
    simpa [μ] using hmap
  let μτ : Measure T := @Measure.map Ω T 𝒢 ‹MeasurableSpace T› τ μ
  have hμτ_prob : IsProbabilityMeasure μτ := by
    dsimp [μτ]
    infer_instance
  let D : Kernel (T × S) U := J.condKernel
  have hDm : IsMarkovKernel D := by
    dsimp [D]
    infer_instance
  have hJdis : F ⊗ₖ D = J := by
    dsimp [F]
    exact Kernel.disintegrate J D
  let gpair : Ω → T × S := fun ω => (τ ω, ξ ω)
  have hgpair : Measurable gpair := Measurable.prodMk hτm hξ
  obtain ⟨Ω', _, P', π, η', hP'_prob, hπ_mp, hπ_surj, hη'm, hcond, -⟩ :=
    Kallenberg.Internal.Conditioning.exists_extension_hasCondDistrib (P := P) D hgpair hgpair
  have hπm : Measurable π := hπ_mp.measurable
  have hcond' : HasCondDistrib η' (gpair ∘ π) D P' :=
    HasCondDistrib.comp_right (hf := measurable_fst)
      (Z := fun ω => (gpair (π ω), gpair (π ω))) hcond
  have hlaw_step : P'.map (fun ω => (gpair (π ω), η' ω)) = (μτ ⊗ₘ F) ⊗ₘ D := by
    refine hcond'.map_eq.trans ?_
    rw [← Measure.map_map hgpair hπm, hπ_mp.map_eq, show P.map gpair = μτ ⊗ₘ F from hlaw_pair]
  let triple : Ω' → T × (S × U) := fun ω => (τ (π ω), (ξ (π ω), η' ω))
  have htriple : Measurable triple :=
    (hτm.comp hπm).prodMk ((hξ.comp hπm).prodMk hη'm)
  have hlaw_triple : P'.map triple = μτ ⊗ₘ J := by
    have hφ : Measurable fun ω => (gpair (π ω), η' ω) := (hgpair.comp hπm).prodMk hη'm
    have hmp := congrArg (fun ν : Measure ((T × S) × U) =>
      ν.map MeasurableEquiv.prodAssoc) hlaw_step
    rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable hφ, Measure.compProd_assoc',
      hJdis] at hmp
    exact hmp
  let H : T × U → T × (S × U) := fun p => (p.1, (f p, p.2))
  have hH : Measurable H :=
    Measurable.prodMk measurable_fst (Measurable.prodMk hf measurable_snd)
  let G : T × U → S × U := fun p => (f p, p.2)
  have hG : Measurable G := Measurable.prodMk hf measurable_snd
  have hcompJ : μτ ⊗ₘ J = (μτ.prod q).map H := by
    have h := compProd_eq_map_prod_of_kernel_eq μτ q G hG J (fun t => hJ_apply t)
    simpa [H, G] using h
  have hlaw_triple_H : P'.map triple = (μτ.prod q).map H := hlaw_triple.trans hcompJ
  let pr : T × (S × U) → T × U := fun p => (p.1, p.2.2)
  have hpr : Measurable pr :=
    Measurable.prodMk measurable_fst (measurable_snd.comp measurable_snd)
  let pairMap : Ω' → T × U := fun ω => (τ (π ω), η' ω)
  have hpair_meas : Measurable pairMap :=
    (hτm.comp hπm).prodMk hη'm
  have hlaw_pairP' : P'.map pairMap = μτ.prod q := by
    have h := congrArg (fun ν : Measure (T × (S × U)) => ν.map pr) hlaw_triple_H
    rw [Measure.map_map hpr htriple] at h
    rw [Measure.map_map hpr hH] at h
    have hcomp1 : pr ∘ triple = pairMap := by
      funext p
      rfl
    have hcomp2 : pr ∘ H = id := by
      funext p
      rfl
    rw [hcomp1, hcomp2, Measure.map_id] at h
    exact h
  have hlaw_pair_fst : P'.map (fun ω => τ (π ω)) = μτ := by
    have hL := Measure.fst_map_prodMk (μ := P') (X := fun ω => τ (π ω)) (Y := η')
      (hτm.comp hπm) hη'm
    rw [show (fun ω => (τ (π ω), η' ω)) = pairMap from rfl, hlaw_pairP'] at hL
    have hR : (μτ.prod q).fst = μτ := Measure.fst_prod
    exact hL.symm.trans hR
  have hη'_law : P'.map η' = q := by
    have hL := Measure.snd_map_prodMk (μ := P') (X := fun ω => τ (π ω)) (Y := η')
      (hτm.comp hπm) hη'm
    rw [show (fun ω => (τ (π ω), η' ω)) = pairMap from rfl, hlaw_pairP'] at hL
    have hR : (μτ.prod q).snd = q := Measure.snd_prod
    exact hL.symm.trans hR
  have hident : IdentDistrib η' η P' P := by
    refine ⟨hη'm.aemeasurable, hη.aemeasurable, ?_⟩
    simpa [q] using hη'_law
  have hlaw_swapped : P'.map (fun ω => (η' ω, τ (π ω))) = q.prod μτ := by
    calc
      P'.map (fun ω => (η' ω, τ (π ω)))
          = (P'.map pairMap).map Prod.swap := by
              have hsw : Prod.swap ∘ pairMap = fun ω => (η' ω, τ (π ω)) := by
                funext p
                rfl
              rw [Measure.map_map measurable_swap hpair_meas, hsw]
      _ = (μτ.prod q).map Prod.swap := by rw [hlaw_pairP']
      _ = q.prod μτ := Measure.prod_swap
  have hindep : IndepFun η' (fun ω ↦ τ (π ω)) P' := by
    refine (indepFun_iff_map_prod_eq_prod_map_map hη'm.aemeasurable
      (hτm.comp hπm).aemeasurable).2 (hlaw_swapped.trans ?_)
    rw [← hη'_law, ← hlaw_pair_fst]
    rfl
  let Bad : Set (T × (S × U)) := {p | p.2.1 ≠ f (p.1, p.2.2)}
  have hBad_meas : MeasurableSet Bad := by
    have hg1 : Measurable fun p : T × (S × U) => p.2.1 :=
      measurable_fst.comp measurable_snd
    have hg2 : Measurable fun p : T × (S × U) => f (p.1, p.2.2) :=
      hf.comp (Measurable.prodMk measurable_fst (measurable_snd.comp measurable_snd))
    exact (measurableSet_eq_fun hg1 hg2).compl
  have hH_pre_bad : H ⁻¹' Bad = ∅ := by
    ext p
    simp [H, Bad]
  have hR_bad0 : ((μτ.prod q).map H) Bad = 0 := by
    rw [Measure.map_apply hH hBad_meas, hH_pre_bad, measure_empty]
  have hpre_bad0 : P' (triple ⁻¹' Bad) = 0 := by
    rw [← Measure.map_apply htriple hBad_meas, hlaw_triple_H]
    exact hR_bad0
  have h_bad_eq : triple ⁻¹' Bad =
      {ω | ξ (π ω) ≠ f (τ (π ω), η' ω)} := by
    ext p
    simp [triple, Bad]
  have h_eq : ∀ᵐ ω ∂P', ξ (π ω) = f (τ (π ω), η' ω) := by
    rw [ae_iff]
    have hset : {ω | ¬ ξ (π ω) = f (τ (π ω), η' ω)} =
        triple ⁻¹' Bad := by
      rw [h_bad_eq]
    rw [hset]
    exact hpre_bad0
  refine ⟨τ, hτG, Ω', inferInstance, P', π, η',
    hP'_prob, hπ_mp, hπ_surj, hη'm, hident, hindep, h_eq⟩

/-- [kallenberg2021], Corollary A1.3, under the standing randomization convention before Theorem
8.17. Let `κ` be a version of the conditional law of `ξ` given `𝒢`. If, almost surely, `κ ω` is the
law of `f (t, η)` for some `t ∈ T`, then `ξ = f (τ, η̃)` almost surely, for a `𝒢`-measurable `τ` and
a random element `η̃` with the law of `η`, independent of `τ`. The convention gives a uniform
variable `ϑ` independent of everything introduced before; here it suffices that `ϑ` be independent
of `𝒢` and `ξ` jointly. -/
theorem exists_conditioning_representation {Ω S T U : Type*}
    {𝒢 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace U] [StandardBorelSpace U] (h𝒢 : 𝒢 ≤ m)
    {f : T × U → S} (hf : Measurable f) {ξ : Ω → S} (hξ : Measurable ξ) {η : Ω → U} (hη : Measurable η)
    {ϑ : Ω → I} (hϑ : Measurable ϑ) (hϑ_law : HasLaw ϑ volume P)
    (hϑ_indep : Indep (𝒢 ⊔ MeasurableSpace.comap ξ inferInstance) (MeasurableSpace.comap ϑ inferInstance) P)
    {κ : @Kernel Ω S 𝒢 _} [@IsMarkovKernel Ω S 𝒢 _ κ] (hκ : @HasCondDistrib Ω Ω S m 𝒢 _ ξ id κ P)
    (h : ∀ᵐ ω ∂P, ∃ t : T, κ ω = P.map fun ω' ↦ f (t, η ω')) :
    ∃ (τ : Ω → T) (η' : Ω → U), Measurable[𝒢] τ ∧ Measurable η' ∧ IdentDistrib η' η P P ∧ IndepFun η' τ P ∧
      ∀ᵐ ω ∂P, ξ ω = f (τ ω, η' ω) := by
  -- Step 1: the extension from the standing randomization convention.
  obtain ⟨τ, hτG, Ω', instΩ', P', π, η'', hP'prob, hπmp, hπsurj, hη''m, hident'', hindep'', heq''⟩ :=
    exists_extension_conditioning_representation h𝒢 hf hξ hη hκ h
  let : MeasurableSpace Ω' := instΩ'
  have : IsProbabilityMeasure P' := hP'prob
  have hτm : Measurable τ := hτG.mono h𝒢 le_rfl
  have hΩne : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hUne : Nonempty U := ⟨η hΩne.some⟩
  -- Step 2: `Z = (τ, ξ)` and the conditional kernel of `η''` given `Z ∘ π`.
  let Z : Ω → T × S := fun ω => (τ ω, ξ ω)
  have hZm : Measurable Z := Measurable.prodMk hτm hξ
  have : Nonempty U := hUne
  let K : Kernel (T × S) U := condDistrib η'' (Z ∘ π) P'
  have hKm : IsMarkovKernel K := by
    dsimp [K]
    infer_instance
  -- Step 3: a measurable representation of `K` using a uniform variable.
  obtain ⟨g, hg, hgK⟩ := ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval K
  let η' : Ω → U := fun ω => g (Z ω) (ϑ ω)
  have hη'm : Measurable η' := by
    have hpair : Measurable fun ω : Ω => (Z ω, ϑ ω) := hZm.prodMk hϑ
    simpa [η', Function.comp_def, Function.uncurry] using hg.comp hpair
  -- `Z` is measurable for `𝒢 ⊔ comap ξ`, hence independent of `ϑ`.
  have hZ_indep : IndepFun Z ϑ P := by
    have hτ' : Measurable[𝒢 ⊔ MeasurableSpace.comap ξ inferInstance] τ :=
      hτG.sup_of_left
    have hξ' : Measurable[𝒢 ⊔ MeasurableSpace.comap ξ inferInstance] ξ :=
      (comap_measurable ξ).sup_of_right
    have hZmem : Measurable[𝒢 ⊔ MeasurableSpace.comap ξ inferInstance] Z :=
      Measurable.prodMk hτ' hξ'
    exact indep_of_indep_of_le_left hϑ_indep hZmem.comap_le
  have hZϑ_law : P.map (fun ω : Ω => (Z ω, ϑ ω)) = (P.map Z).prod volume := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hϑ.aemeasurable).mp hZ_indep
    rwa [hϑ_law.map_eq] at h
  -- Step 4: the law of `(Z, η')` is `(P.map Z) ⊗ₘ K`.
  have hK_eq : ∀ z : T × S, K z = volume.map (fun u => Function.uncurry g (z, u)) := by
    intro z
    simpa [Function.uncurry] using (hgK z).symm
  have hcomp : (P.map Z) ⊗ₘ K =
      ((P.map Z).prod volume).map (fun p : (T × S) × I => (p.1, Function.uncurry g p)) :=
    compProd_eq_map_prod_of_kernel_eq (P.map Z) volume (Function.uncurry g) hg K hK_eq
  have hφ : Measurable fun ω : Ω => (Z ω, ϑ ω) := hZm.prodMk hϑ
  have hψ : Measurable fun p : (T × S) × I => (p.1, Function.uncurry g p) :=
    Measurable.prodMk measurable_fst hg
  let pairP : Ω → (T × S) × U := fun ω => (Z ω, η' ω)
  let pairP' : Ω' → (T × S) × U := fun ω => (Z (π ω), η'' ω)
  have hpairP : Measurable pairP := hZm.prodMk hη'm
  have hpairP' : Measurable pairP' := (hZm.comp hπmp.measurable).prodMk hη''m
  have hlaw_η' : P.map pairP = (P.map Z) ⊗ₘ K := by
    have h1 : pairP = (fun p : (T × S) × I => (p.1, Function.uncurry g p)) ∘
        (fun ω : Ω => (Z ω, ϑ ω)) := by
      funext ω
      rfl
    rw [h1, ← Measure.map_map hψ hφ, hZϑ_law, ← hcomp]
  have hπ_Z : P'.map (Z ∘ π) = P.map Z := by
    rw [← Measure.map_map hZm hπmp.measurable, hπmp.map_eq]
  have hlaw_eta'' : P'.map pairP' = (P.map Z) ⊗ₘ K := by
    have hraw := compProd_map_condDistrib (μ := P') (Y := η'') (X := Z ∘ π)
      (hZm.comp hπmp.measurable).aemeasurable hη''m.aemeasurable
    change (P'.map (Z ∘ π)) ⊗ₘ K = P'.map pairP' at hraw
    rw [hπ_Z] at hraw
    exact hraw.symm
  have hlaw_pair_eq : P.map pairP = P'.map pairP' := hlaw_η'.trans hlaw_eta''.symm
  -- Step 5: transfer the components of the law.
  have hη'_law : P.map η' = P'.map η'' := by
    have hc := congrArg (fun ν : Measure ((T × S) × U) => ν.map Prod.snd) hlaw_pair_eq
    rw [Measure.map_map measurable_snd hpairP,
      Measure.map_map measurable_snd hpairP'] at hc
    simpa [pairP, pairP', Function.comp_def] using hc
  have hident' : IdentDistrib η' η P P :=
    ⟨hη'm.aemeasurable, hη.aemeasurable, hη'_law.trans hident''.map_eq⟩
  have hτπ_law : P'.map (fun ω : Ω' => τ (π ω)) = P.map τ := by
    change P'.map (τ ∘ π) = P.map τ
    rw [← Measure.map_map hτm hπmp.measurable, hπmp.map_eq]
  have hη'τ_law : P.map (fun ω : Ω => (η' ω, τ ω)) =
      P'.map (fun ω : Ω' => (η'' ω, τ (π ω))) := by
    let qproj : (T × S) × U → U × T := fun p => (p.2, p.1.1)
    have hqproj : Measurable qproj :=
      Measurable.prodMk measurable_snd (measurable_fst.comp measurable_fst)
    have hc := congrArg (fun ν : Measure ((T × S) × U) => ν.map qproj) hlaw_pair_eq
    rw [Measure.map_map hqproj hpairP,
      Measure.map_map hqproj hpairP'] at hc
    simpa [pairP, pairP', qproj, Function.comp_def] using hc
  have hindep' : IndepFun η' τ P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hη'm.aemeasurable hτm.aemeasurable]
    have hindep''_eq : P'.map (fun ω : Ω' => (η'' ω, τ (π ω))) =
        (P'.map η'').prod (P'.map (fun ω : Ω' => τ (π ω))) :=
      (indepFun_iff_map_prod_eq_prod_map_map hη''m.aemeasurable
        (hτm.comp hπmp.measurable).aemeasurable).mp hindep''
    rw [hη'τ_law, hindep''_eq, hτπ_law, ← hη'_law]
  -- Step 6: transfer the almost-sure equality.
  let Good : Set ((T × S) × U) := {p | p.1.2 = f (p.1.1, p.2)}
  have hGood : MeasurableSet Good := by
    have h1 : Measurable fun p : (T × S) × U => p.1.2 := measurable_snd.comp measurable_fst
    have h2 : Measurable fun p : (T × S) × U => f (p.1.1, p.2) :=
      hf.comp (Measurable.prodMk (measurable_fst.comp measurable_fst) measurable_snd)
    exact measurableSet_eq_fun h1 h2
  have hBad_P' : P' (pairP' ⁻¹' Goodᶜ) = 0 := by
    have hset : pairP' ⁻¹' Goodᶜ = {ω : Ω' | ¬ ξ (π ω) = f (τ (π ω), η'' ω)} := by
      ext ω
      simp [pairP', Z, Good]
    rw [hset]
    exact ae_iff.mp heq''
  have hBad_P : P (pairP ⁻¹' Goodᶜ) = 0 := by
    rw [← Measure.map_apply hpairP hGood.compl, hlaw_pair_eq,
      Measure.map_apply hpairP' hGood.compl]
    exact hBad_P'
  have heq : ∀ᵐ ω ∂P, ξ ω = f (τ ω, η' ω) := by
    rw [ae_iff]
    have hset : {ω : Ω | ¬ ξ ω = f (τ ω, η' ω)} = pairP ⁻¹' Goodᶜ := by
      ext ω
      simp [pairP, Z, Good]
    rw [hset]
    exact hBad_P
  exact ⟨τ, η', hτG, hη'm, hident', hindep', heq⟩

end Kallenberg.Internal.Conditioning.Representation
