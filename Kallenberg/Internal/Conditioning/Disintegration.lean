/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Conditioning.ConditionalIndependence
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results ([kallenberg2021], 8.5–8.8 and 8.10)

Lemmas for the proofs of the statements of `Kallenberg.Conditioning.Disintegration`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg.Internal.Conditioning

section Elements

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type v} {T : Type w} {U : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]

/-- [kallenberg2021], Theorem 8.5: disintegration of `L(ξ, η)`, with uniqueness. -/
theorem exists_disintegration [StandardBorelSpace T] {ξ : Ω → S} {η : Ω → T} (hξ : Measurable ξ)
    (hη : Measurable η) :
    ∃ μ : Kernel S T, IsMarkovKernel μ ∧ P.map (fun ω ↦ (ξ ω, η ω)) = P.map ξ ⊗ₘ μ ∧
      ∀ μ' : Kernel S T, IsMarkovKernel μ' →
        P.map (fun ω ↦ (ξ ω, η ω)) = P.map ξ ⊗ₘ μ' → μ' =ᵐ[P.map ξ] μ := by
  have : Nonempty T := ⟨η (Classical.choice (nonempty_of_isProbabilityMeasure P))⟩
  let ρ : Measure (S × T) := P.map (fun ω ↦ (ξ ω, η ω))
  let μ : Kernel S T := ρ.condKernel
  have hfst : ρ.fst = P.map ξ := Measure.fst_map_prodMk hξ hη
  have hdis : P.map (fun ω ↦ (ξ ω, η ω)) = P.map ξ ⊗ₘ μ := by
    have h := (Measure.disintegrate ρ μ).symm
    rw [show ρ.fst = P.map ξ from hfst] at h
    exact h
  refine ⟨μ, inferInstance, hdis, ?_⟩
  intro μ' hμ' hμ'eq
  have : IsMarkovKernel μ' := hμ'
  have hμ'dis : ρ = ρ.fst ⊗ₘ μ' := by
    rw [show ρ.fst = P.map ξ from hfst]
    exact hμ'eq
  have huniq := eq_condKernel_of_measure_eq_compProd μ' hμ'dis
  rwa [show ρ.fst = P.map ξ from hfst] at huniq

/-- For a finite measure `ν` and a Markov kernel `κ`, the integral of the real `κ`-measure of `B`
over `A` is the real `(ν ⊗ₘ κ)`-measure of `A ×ˢ B`. -/
lemma setIntegral_real_compProd_prod {ν : Measure S} [IsFiniteMeasure ν] {κ : Kernel S T}
    [IsMarkovKernel κ] {A : Set S} {B : Set T} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ x in A, (κ x).real B ∂ν = (ν ⊗ₘ κ).real (A ×ˢ B) := by
  have hint : IntegrableOn (fun _ : S × T ↦ (1 : ℝ)) (A ×ˢ B) (ν ⊗ₘ κ) :=
    integrableOn_const (by simp)
  have h := Measure.setIntegral_compProd hA hB hint
  have h1 : ∫ x in A, (κ x).real B ∂ν = ∫ x in A, ∫ b in B, (1 : ℝ) ∂κ x ∂ν := by
    congr 1
    funext x
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, ← h]
  rw [setIntegral_const, smul_eq_mul, mul_one]

/-- [kallenberg2021], Theorem 8.5(i), for any kernel that disintegrates `L(ξ, η)`. -/
theorem condExp_indicator_ae_eq_of_disintegration {ξ : Ω → S} {η : Ω → T} (hξ : Measurable ξ)
    (hη : Measurable η) {μ : Kernel S T} [IsMarkovKernel μ]
    (hμ : P.map (fun ω ↦ (ξ ω, η ω)) = P.map ξ ⊗ₘ μ) {B : Set T} (hB : MeasurableSet B) :
    P⟦η ⁻¹' B | MeasurableSpace.comap ξ inferInstance⟧ =ᵐ[P] fun ω ↦ (μ (ξ ω)).real B := by
  let g : Ω → ℝ := fun ω ↦ (μ (ξ ω)).real B
  have hg_meas : Measurable g :=
    (Kernel.measurable_coe μ hB).ennreal_toReal.comp hξ
  have hg_int : Integrable g P := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    dsimp [g]
    rw [measureReal_def, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq (by simp)
  have hg_ae : AEStronglyMeasurable (fun x ↦ (μ x).real B) (P.map ξ) :=
    ((Kernel.measurable_coe μ hB).ennreal_toReal).aestronglyMeasurable
  have hg_meas_comap : Measurable[MeasurableSpace.comap ξ inferInstance] g :=
    ((Kernel.measurable_coe μ hB).ennreal_toReal).comp (comap_measurable ξ)
  have hmain : g =ᵐ[P] P⟦η ⁻¹' B | MeasurableSpace.comap ξ inferInstance⟧ := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hξ.comap_le (integrable_indicator_one (hη hB))
      (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_meas_comap.aestronglyMeasurable
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have hL : ∫ x in ξ ⁻¹' A, g x ∂P = ∫ x in A, (μ x).real B ∂(P.map ξ) := by
      rw [← setIntegral_map hA hg_ae hξ.aemeasurable]
    have hmid : ∫ x in A, (μ x).real B ∂(P.map ξ) = (P.map (fun ω ↦ (ξ ω, η ω))).real (A ×ˢ B) := by
      rw [hμ, ← setIntegral_real_compProd_prod hA hB]
    have hmap : (P.map (fun ω ↦ (ξ ω, η ω))).real (A ×ˢ B) =
        P.real (ξ ⁻¹' A ∩ η ⁻¹' B) := by
      rw [MeasureTheory.map_measureReal_apply (hξ.prodMk hη) (hA.prod hB)]
      rfl
    have hR : ∫ x in ξ ⁻¹' A, (η ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) x ∂P =
        P.real (ξ ⁻¹' A ∩ η ⁻¹' B) := by
      rw [setIntegral_indicator (hη hB), setIntegral_const, smul_eq_mul, mul_one]
    exact hL.trans (hmid.trans (hmap.trans hR.symm))
  exact hmain.symm

/-- [kallenberg2021], Theorem 8.5(ii), for measurable `f ≥ 0`, without integrability. -/
theorem condLExp_ae_eq_lintegral_of_disintegration {ξ : Ω → S} {η : Ω → T} (hξ : Measurable ξ)
    (hη : Measurable η) {μ : Kernel S T} [IsMarkovKernel μ]
    (hμ : P.map (fun ω ↦ (ξ ω, η ω)) = P.map ξ ⊗ₘ μ) {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    P⁻[fun ω ↦ f (ξ ω, η ω) | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
      fun ω ↦ ∫⁻ t, f (ξ ω, t) ∂μ (ξ ω) := by
  let g : S → ℝ≥0∞ := fun x ↦ ∫⁻ t, f (x, t) ∂μ x
  have hg_meas : Measurable g := hf.lintegral_kernel_prod_right'
  have hY_meas : Measurable[MeasurableSpace.comap ξ inferInstance] (fun ω ↦ g (ξ ω)) :=
    hg_meas.comp (comap_measurable ξ)
  refine (ae_eq_condLExp (Y := fun ω ↦ g (ξ ω)) hξ.comap_le P
    (fun ω ↦ f (ξ ω, η ω)) hY_meas ?_).symm
  intro s hs
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hL : ∫⁻ ω in ξ ⁻¹' A, g (ξ ω) ∂P =
      ∫⁻ x in A, ∫⁻ t, f (x, t) ∂μ x ∂(P.map ξ) := by
    rw [← setLIntegral_map hA hg_meas hξ]
  have hmid : ∫⁻ x in A, ∫⁻ t, f (x, t) ∂μ x ∂(P.map ξ) =
      ∫⁻ z in A ×ˢ Set.univ, f z ∂(P.map ξ ⊗ₘ μ) := by
    rw [Measure.setLIntegral_compProd hf hA MeasurableSet.univ]
    simp only [setLIntegral_univ]
  have hmap : ∫⁻ z in A ×ˢ Set.univ, f z ∂(P.map ξ ⊗ₘ μ) =
      ∫⁻ z in A ×ˢ Set.univ, f z ∂(P.map (fun ω ↦ (ξ ω, η ω))) := by
    rw [hμ]
  have hR : ∫⁻ z in A ×ˢ Set.univ, f z ∂(P.map (fun ω ↦ (ξ ω, η ω))) =
      ∫⁻ ω in ξ ⁻¹' A, f (ξ ω, η ω) ∂P := by
    have h := setLIntegral_map (μ := P) (hA.prod MeasurableSet.univ) hf (hξ.prodMk hη)
    rw [h]
    have hpre : (fun ω ↦ (ξ ω, η ω)) ⁻¹' (A ×ˢ Set.univ) = ξ ⁻¹' A := by
      ext ω
      simp
    rw [hpre]
  calc
    ∫⁻ ω in ξ ⁻¹' A, g (ξ ω) ∂P
        = ∫⁻ x in A, ∫⁻ t, f (x, t) ∂μ x ∂(P.map ξ) := hL
    _ = ∫⁻ z in A ×ˢ Set.univ, f z ∂(P.map ξ ⊗ₘ μ) := hmid
    _ = ∫⁻ z in A ×ˢ Set.univ, f z ∂(P.map (fun ω ↦ (ξ ω, η ω))) := hmap
    _ = ∫⁻ ω in ξ ⁻¹' A, f (ξ ω, η ω) ∂P := hR

/-- A real-valued function that is strongly measurable with respect to `comap η` factors through
`η` as a measurable function. -/
lemma exists_measurable_comp_of_stronglyMeasurable_comap {Ω T : Type*} [MeasurableSpace T]
    {η : Ω → T} {f : Ω → ℝ}
    (hf : StronglyMeasurable[MeasurableSpace.comap η inferInstance] f) :
    ∃ g : T → ℝ, Measurable g ∧ f = g ∘ η := by
  let _ : MeasurableSpace Ω := MeasurableSpace.comap η inferInstance
  obtain ⟨fs, hfs⟩ := hf
  have hstep : ∀ n, ∃ g : T → ℝ, Measurable g ∧ (fs n : Ω → ℝ) = g ∘ η := by
    intro n
    classical
    have hfib : ∀ c : ℝ, ∃ A : Set T, MeasurableSet A ∧ η ⁻¹' A = (fs n : Ω → ℝ) ⁻¹' {c} :=
      fun c ↦ MeasurableSpace.measurableSet_comap.mp (SimpleFunc.measurableSet_fiber (fs n) c)
    choose A hA_meas hA_pre using hfib
    let g : T → ℝ := fun t ↦ ∑ c ∈ (fs n).range, if t ∈ A c then c else 0
    refine ⟨g, ?_, funext fun ω ↦ ?_⟩
    · exact Finset.measurable_sum _ fun c _ ↦
        Measurable.ite (hA_meas c) measurable_const measurable_const
    · change (fs n) ω = g (η ω)
      have hmem : g (η ω) = ∑ c ∈ (fs n).range, if η ω ∈ A c then c else 0 := rfl
      rw [hmem, Finset.sum_eq_single ((fs n : Ω → ℝ) ω)]
      · have : η ω ∈ A ((fs n : Ω → ℝ) ω) := by
          rw [← Set.mem_preimage, hA_pre ((fs n : Ω → ℝ) ω)]
          simp
        simp [this]
      · intro c _ hc_ne
        have hnot : η ω ∉ A c := by
          intro h
          rw [← Set.mem_preimage, hA_pre c] at h
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at h
          exact hc_ne h.symm
        simp [hnot]
      · intro hnot
        exact (hnot (SimpleFunc.mem_range_self (fs n) ω)).elim
  choose g hg_meas hg_eq using hstep
  refine ⟨fun t ↦ liminf (fun n ↦ g n t) atTop, ?_, ?_⟩
  · exact Measurable.liminf hg_meas
  · funext ω
    have hlim : Tendsto (fun n ↦ (fs n : Ω → ℝ) ω) atTop (𝓝 (f ω)) := hfs ω
    have hfun : (fun n ↦ g n (η ω)) = (fun n ↦ (fs n : Ω → ℝ) ω) := by
      funext n
      exact (congr_fun (hg_eq n) ω).symm
    change f ω = liminf (fun n ↦ g n (η ω)) atTop
    rw [hfun, hlim.liminf_eq]

/-- [kallenberg2021], Lemma 8.6(i); the second equivalence is the same with `ξ`, `η` exchanged. -/
theorem indepFun_iff_condDistrib_ae_eq_const [StandardBorelSpace S] [Nonempty S] {ξ : Ω → S}
    {η : Ω → T} (hξ : Measurable ξ) (hη : Measurable η) :
    IndepFun ξ η P ↔ ∀ᵐ ω ∂P, condDistrib ξ η P (η ω) = P.map ξ := by
  constructor
  · intro h
    have hmap : P.map (fun ω ↦ (η ω, ξ ω)) = P.map η ⊗ₘ Kernel.const T (P.map ξ) := by
      rw [Measure.compProd_const]
      exact (indepFun_iff_map_prod_eq_prod_map_map hη.aemeasurable hξ.aemeasurable).mp h.symm
    have hK := condDistrib_ae_eq_of_measure_eq_compProd hη.aemeasurable hξ.aemeasurable hmap
    filter_upwards [ae_of_ae_map hη.aemeasurable hK] with ω hω
    simpa using hω
  · intro h
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hli := setLIntegral_condDistrib_of_measurableSet (μ := P) hη hξ.aemeasurable hA
      (t := η ⁻¹' B) ⟨B, hB, rfl⟩
    have hcongr : ∫⁻ ω in η ⁻¹' B, condDistrib ξ η P (η ω) A ∂P =
        P (ξ ⁻¹' A) * P (η ⁻¹' B) := by
      calc
        ∫⁻ ω in η ⁻¹' B, condDistrib ξ η P (η ω) A ∂P
            = ∫⁻ ω in η ⁻¹' B, (P.map ξ) A ∂P :=
                setLIntegral_congr_fun_ae (hη hB) (h.mono fun ω hω _ ↦ by rw [hω])
        _ = (P.map ξ) A * P (η ⁻¹' B) := setLIntegral_const _ _
        _ = P (ξ ⁻¹' A) * P (η ⁻¹' B) := by rw [Measure.map_apply hξ hA]
    rw [Set.inter_comm (ξ ⁻¹' A) (η ⁻¹' B), ← hli]
    exact hcongr

/-- [kallenberg2021], Lemma 8.6(ii). -/
theorem exists_measurable_comp_iff_condExp_ae_eq {ξ : Ω → ℝ} {η : Ω → T} (hξ : Measurable ξ)
    (hη : Measurable η) (hbound : ∀ ω, ξ ω ∈ Set.Icc 0 1) :
    (∃ g : T → ℝ, Measurable g ∧ ξ =ᵐ[P] g ∘ η) ↔
      ξ =ᵐ[P] P[ξ | MeasurableSpace.comap η inferInstance] := by
  constructor
  · rintro ⟨g, hg, hfg⟩
    have hξ_int : Integrable ξ P := by
      refine Integrable.of_bound hξ.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hbound ω).1]
      exact (hbound ω).2
    have hgi : Integrable (g ∘ η) P := hξ_int.congr hfg
    have hgc : StronglyMeasurable[MeasurableSpace.comap η inferInstance] (g ∘ η) :=
      (hg.comp (comap_measurable η)).stronglyMeasurable
    have hc : P[g ∘ η | MeasurableSpace.comap η inferInstance] = g ∘ η :=
      condExp_of_stronglyMeasurable hη.comap_le hgc hgi
    have hcc : P[ξ | MeasurableSpace.comap η inferInstance] =ᵐ[P]
        P[g ∘ η | MeasurableSpace.comap η inferInstance] := condExp_congr_ae hfg
    exact hfg.trans ((Filter.EventuallyEq.of_eq hc.symm).trans hcc.symm)
  · intro h
    obtain ⟨g, hg, hfg⟩ := exists_measurable_comp_of_stronglyMeasurable_comap
      (f := P[ξ | MeasurableSpace.comap η inferInstance]) stronglyMeasurable_condExp
    exact ⟨g, hg, h.trans (Filter.EventuallyEq.of_eq hfg)⟩

/-- [kallenberg2021], Lemma 8.7(i). -/
theorem condDistrib_comp_ae_eq_map_of_indepFun [StandardBorelSpace U] [Nonempty U] {ξ : Ω → S}
    {η : Ω → T} (hξ : Measurable ξ) (hη : Measurable η) (hindep : IndepFun ξ η P) {f : S × T → U}
    (hf : Measurable f) :
    ∀ᵐ ω ∂P, condDistrib (fun ω ↦ f (ξ ω, η ω)) ξ P (ξ ω) = P.map fun ω' ↦ f (ξ ω, η ω') := by
  have hfη : Measurable (fun ω' : Ω ↦ f (ξ ω', η ω')) := hf.comp (hξ.prodMk hη)
  have hK_meas : Measurable fun x : S ↦ P.map (fun ω' ↦ f (x, η ω')) := by
    refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
    have hC_meas : MeasurableSet (f ⁻¹' C) := hf hC
    let h : S × Ω → ℝ≥0∞ :=
      fun p ↦ (f ⁻¹' C).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, η p.2)
    have hh : Measurable h :=
      (measurable_const.indicator hC_meas).comp (measurable_fst.prodMk (hη.comp measurable_snd))
    have hmeas : Measurable fun x : S ↦ ∫⁻ ω', h (x, ω') ∂P :=
      Measurable.lintegral_kernel_prod_right' (κ := Kernel.const S P) hh
    convert hmeas using 1
    funext x
    have hfx : Measurable (fun ω' : Ω ↦ f (x, η ω')) := hf.comp (measurable_const.prodMk hη)
    rw [Measure.map_apply hfx hC]
    let s : Set Ω := (fun ω' ↦ f (x, η ω')) ⁻¹' C
    have hs : MeasurableSet s := hfx hC
    have hcongr : ∫⁻ ω', h (x, ω') ∂P = ∫⁻ ω', s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω' ∂P := by
      refine lintegral_congr fun ω' ↦ ?_
      dsimp [h, s]
      by_cases hmem : f (x, η ω') ∈ C <;> simp [hmem]
    rw [hcongr, lintegral_indicator hs, setLIntegral_const, one_mul]
  let K : Kernel S U := ⟨fun x ↦ P.map (fun ω' ↦ f (x, η ω')), hK_meas⟩
  have hK_markov : IsMarkovKernel K := ⟨fun x ↦ by dsimp [K]; infer_instance⟩
  have hKC : ∀ x C, MeasurableSet C → K x C = (P.map η) {y : T | f (x, y) ∈ C} := by
    intro x C hC
    dsimp [K]
    have hfx : Measurable (fun ω' : Ω ↦ f (x, η ω')) := hf.comp (measurable_const.prodMk hη)
    have hfy : Measurable (fun y : T ↦ f (x, y)) := hf.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hfx hC]
    change P ((fun ω' => f (x, η ω')) ⁻¹' C) =
      (Measure.map η P) ((fun y : T => f (x, y)) ⁻¹' C)
    rw [Measure.map_apply hη (hfy hC)]
    rfl
  have hκ_eq : P.map (fun ω ↦ (ξ ω, f (ξ ω, η ω))) = P.map ξ ⊗ₘ K := by
    classical
    refine Measure.ext_prod (fun {A C} hA hC ↦ ?_)
    have hpair : Measurable (fun ω : Ω ↦ (ξ ω, f (ξ ω, η ω))) := hξ.prodMk hfη
    rw [Measure.map_apply hpair (hA.prod hC)]
    rw [Measure.compProd_apply_prod hA hC]
    simp_rw [hKC _ C hC]
    let B : Set (S × T) := {p | p.1 ∈ A ∧ f p ∈ C}
    have hB : MeasurableSet B := (measurable_fst hA).inter (hf hC)
    have hφ : Measurable (fun ω : Ω ↦ (ξ ω, η ω)) := hξ.prodMk hη
    have hpre : (fun ω : Ω ↦ (ξ ω, f (ξ ω, η ω))) ⁻¹' (A ×ˢ C) =
        (fun ω : Ω ↦ (ξ ω, η ω)) ⁻¹' B := by
      ext ω
      simp [B]
    rw [hpre, ← Measure.map_apply hφ hB]
    have hprod : P.map (fun ω ↦ (ξ ω, η ω)) = (P.map ξ).prod (P.map η) :=
      (indepFun_iff_map_prod_eq_prod_map_map hξ.aemeasurable hη.aemeasurable).mp hindep
    rw [hprod, Measure.prod_apply hB]
    have hset : ∀ x : S, Prod.mk x ⁻¹' B = if x ∈ A then {y : T | f (x, y) ∈ C} else ∅ := by
      intro x
      ext y
      simp [B]
    have hrew : ∫⁻ x, (P.map η) (Prod.mk x ⁻¹' B) ∂(P.map ξ) =
        ∫⁻ x, (if x ∈ A then (P.map η) {y : T | f (x, y) ∈ C} else 0) ∂(P.map ξ) := by
      refine lintegral_congr fun x ↦ ?_
      rw [hset x]
      by_cases hx : x ∈ A <;> simp [hx]
    rw [hrew]
    have hind : (fun x : S ↦ if x ∈ A then (P.map η) {y : T | f (x, y) ∈ C} else 0) =
        A.indicator (fun x : S ↦ (P.map η) {y : T | f (x, y) ∈ C}) := rfl
    rw [hind, lintegral_indicator hA]
  have hK_dist : condDistrib (fun ω ↦ f (ξ ω, η ω)) ξ P =ᵐ[P.map ξ] K :=
    condDistrib_ae_eq_of_measure_eq_compProd hξ.aemeasurable hfη.aemeasurable hκ_eq
  filter_upwards [ae_of_ae_map hξ.aemeasurable hK_dist] with ω hω
  simpa [K] using hω

/-- [kallenberg2021], Lemma 8.7(ii). -/
theorem exists_measurable_comp_iff_indepFun_prodMk [StandardBorelSpace S] [StandardBorelSpace T]
    [StandardBorelSpace U] {ξ : Ω → S} {η : Ω → T} (hξ : Measurable ξ) (hη : Measurable η)
    (hindep : IndepFun ξ η P) {f : S × T → U} (hf : Measurable f) :
    (∃ g : S → U, Measurable g ∧ (fun ω ↦ f (ξ ω, η ω)) =ᵐ[P] g ∘ ξ) ↔
      IndepFun (fun ω ↦ (f (ξ ω, η ω), ξ ω)) η P := by
  constructor
  · rintro ⟨g, hg, hfg⟩
    have hφ : Measurable (fun x : S ↦ (g x, x)) := hg.prodMk measurable_id
    have h1 : IndepFun (fun ω ↦ (g (ξ ω), ξ ω)) η P := hindep.comp hφ measurable_id
    have heq : (fun ω ↦ (f (ξ ω, η ω), ξ ω)) =ᵐ[P] (fun ω ↦ (g (ξ ω), ξ ω)) := by
      filter_upwards [hfg] with ω hω
      simp [hω]
    exact IndepFun.congr h1 heq.symm Filter.EventuallyEq.rfl
  · intro hpair
    have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    have : Nonempty S := ⟨ξ (Classical.choice hΩ)⟩
    have : Nonempty U := ⟨f (ξ (Classical.choice hΩ), η (Classical.choice hΩ))⟩
    have : Nonempty (U × S) :=
      ⟨(f (ξ (Classical.choice hΩ), η (Classical.choice hΩ)), ξ (Classical.choice hΩ))⟩
    let Xpair : Ω → U × S := fun ω ↦ (f (ξ ω, η ω), ξ ω)
    have hfη : Measurable (fun ω : Ω ↦ f (ξ ω, η ω)) := hf.comp (hξ.prodMk hη)
    have hXpair : Measurable Xpair := hfη.prodMk hξ
    have hcond1 : ∀ᵐ ω ∂P, condDistrib Xpair η P (η ω) = P.map Xpair :=
      (indepFun_iff_condDistrib_ae_eq_const hXpair hη).mp hpair
    let F : T × S → U × S := fun p ↦ (f (p.2, p.1), p.2)
    have hF : Measurable F := (hf.comp (measurable_snd.prodMk measurable_fst)).prodMk measurable_snd
    have hcond2 : ∀ᵐ ω ∂P, condDistrib Xpair η P (η ω) =
        P.map (fun ω' ↦ (f (ξ ω', η ω), ξ ω')) := by
      have h := condDistrib_comp_ae_eq_map_of_indepFun (U := U × S) hη hξ hindep.symm hF
      simpa [Xpair, F] using h
    have hboth : ∀ᵐ ω ∂P, P.map Xpair = P.map (fun ω' ↦ (f (ξ ω', η ω), ξ ω')) := by
      filter_upwards [hcond1, hcond2] with ω h1 h2
      exact h1.symm.trans h2
    obtain ⟨ω₀, hω₀⟩ := hboth.exists
    let y : T := η ω₀
    let G : Set (U × S) := {p | p.1 = f (p.2, y)}
    have hG : MeasurableSet G := by
      have h1 : Measurable (fun p : U × S ↦ p.1) := measurable_fst
      have h2 : Measurable (fun p : U × S ↦ f (p.2, y)) :=
        hf.comp (measurable_snd.prodMk measurable_const)
      exact measurableSet_eq_fun h1 h2
    let ψ : Ω → U × S := fun ω' ↦ (f (ξ ω', y), ξ ω')
    have hψ : Measurable ψ := (hf.comp (hξ.prodMk measurable_const)).prodMk hξ
    have hpreG : ψ ⁻¹' G = Set.univ := by
      ext ω'
      simp [G, ψ]
    have hXG : P (Xpair ⁻¹' G) = 1 := by
      have hmapψ : (P.map ψ) G = P (ψ ⁻¹' G) := Measure.map_apply hψ hG
      have hmapX : (P.map Xpair) G = P (Xpair ⁻¹' G) := Measure.map_apply hXpair hG
      have h1 : P (Xpair ⁻¹' G) = P (ψ ⁻¹' G) := by
        rw [← hmapX, ← hmapψ, hω₀]
      rw [h1, hpreG, measure_univ]
    have hpre_eq : Xpair ⁻¹' G = {ω' | f (ξ ω', η ω') = f (ξ ω', y)} := by
      ext ω'
      simp [Xpair, G]
    have hPre : MeasurableSet (Xpair ⁻¹' G) := hXpair hG
    have hPre' : MeasurableSet {ω' : Ω | f (ξ ω', η ω') = f (ξ ω', y)} := by
      rw [← hpre_eq]
      exact hPre
    have hae : ∀ᵐ ω' ∂P, f (ξ ω', η ω') = f (ξ ω', y) := by
      rw [ae_iff_measure_eq hPre'.nullMeasurableSet, measure_univ, ← hpre_eq]
      exact hXG
    refine ⟨fun x ↦ f (x, y), ?_, ?_⟩
    · exact hf.comp (measurable_id.prodMk measurable_const)
    · filter_upwards [hae] with ω hω
      simpa using hω

/-- [kallenberg2021], Lemma 8.8, with `T (ξ, η)` read as `(T ξ, T η)`. -/
theorem identDistrib_condDistrib_of_equiv [StandardBorelSpace S] [Nonempty S] {ξ η : Ω → S}
    (hξ : Measurable ξ) (hη : Measurable η) (e : S ≃ᵐ S)
    (h : IdentDistrib (fun ω ↦ (e (ξ ω), e (η ω))) (fun ω ↦ (ξ ω, η ω)) P P) :
    IdentDistrib (fun ω ↦ (condDistrib (e ∘ ξ) η P (η ω), e (ξ ω)))
      (fun ω ↦ (condDistrib ξ η P (η ω), ξ ω)) P P := by
  let μ : Measure S := P.map η
  let K : Kernel S S := condDistrib ξ η P
  let ρ : Measure (S × S) := P.map (fun ω ↦ (η ω, ξ ω))
  have hρ : μ ⊗ₘ K = ρ := compProd_map_condDistrib hη.aemeasurable hξ.aemeasurable
  have hswap : IdentDistrib (fun ω ↦ (e (η ω), e (ξ ω))) (fun ω ↦ (η ω, ξ ω)) P P := by
    have h1 := h.comp measurable_swap
    simpa [Function.comp_def, Prod.swap] using h1
  have hμ_e : IdentDistrib (fun ω ↦ e (η ω)) η P P := h.comp measurable_snd
  have hμinv : μ.map e = μ := by
    have h1 : μ.map e = P.map (fun ω ↦ e (η ω)) := by
      dsimp [μ]
      simpa [Function.comp_def] using (Measure.map_map e.measurable hη)
    rw [h1, hμ_e.map_eq]
  have hρinv : ρ.map (Prod.map e e) = ρ := by
    have hee : Measurable (Prod.map e e) :=
      e.measurable.prodMap e.measurable
    dsimp [ρ]
    rw [Measure.map_map hee (hη.prodMk hξ)]
    simpa [Prod.map, Function.comp_def] using hswap.map_eq
  let K₂ : Kernel S S := (K.comap e.symm e.symm.measurable).map e
  have hK₂_markov : IsMarkovKernel K₂ := by
    refine ⟨fun y ↦ ?_⟩
    dsimp [K₂]
    rw [Kernel.map_apply _ e.measurable]
    infer_instance
  have hprod_eq : μ ⊗ₘ K₂ = ρ := by
    refine Measure.ext_prod (fun {A B} hA hB ↦ ?_)
    rw [Measure.compProd_apply_prod hA hB]
    have hK₂_apply : ∀ y : S, (K₂ y) B = K (e.symm y) (e ⁻¹' B) := by
      intro y
      dsimp [K₂]
      rw [Kernel.map_apply' _ e.measurable y hB]
      rfl
    simp_rw [hK₂_apply]
    have hf_meas : Measurable (fun y : S ↦ K (e.symm y) (e ⁻¹' B)) :=
      (K.measurable_coe (e.measurable hB)).comp e.symm.measurable
    have hsub := setLIntegral_map (μ := μ) (f := fun y : S ↦ K (e.symm y) (e ⁻¹' B))
      (g := e) hA hf_meas e.measurable
    rw [hμinv] at hsub
    have hsub' : ∫⁻ y in A, K (e.symm y) (e ⁻¹' B) ∂μ =
        ∫⁻ z in e ⁻¹' A, K z (e ⁻¹' B) ∂μ := by
      simpa only [Function.comp_apply, e.symm_apply_apply] using hsub
    rw [hsub']
    have hK_apply : ∫⁻ z in e ⁻¹' A, K z (e ⁻¹' B) ∂μ =
        (μ ⊗ₘ K) ((e ⁻¹' A) ×ˢ (e ⁻¹' B)) := by
      rw [Measure.compProd_apply_prod (e.measurable hA) (e.measurable hB)]
    rw [hK_apply, hρ]
    have hmap : ρ ((e ⁻¹' A) ×ˢ (e ⁻¹' B)) = (ρ.map (Prod.map e e)) (A ×ˢ B) := by
      have hee : Measurable (Prod.map e e) := e.measurable.prodMap e.measurable
      rw [Measure.map_apply hee (hA.prod hB)]
      congr 1
    rw [hmap, hρinv]
  have hρfst : ρ.fst = μ := by
    rw [← hρ]
    exact Measure.fst_compProd μ K
  have hK_ρ : ρ = ρ.fst ⊗ₘ K := by
    rw [hρfst, ← hρ]
  have hK₂_ρ : ρ = ρ.fst ⊗ₘ K₂ := by
    rw [hρfst, ← hprod_eq]
  have hK_ae_rho := eq_condKernel_of_measure_eq_compProd K hK_ρ
  have hK₂_ae_rho := eq_condKernel_of_measure_eq_compProd K₂ hK₂_ρ
  have hK₂_ae : K₂ =ᵐ[μ] K := by
    rw [hρfst] at hK_ae_rho hK₂_ae_rho
    filter_upwards [hK₂_ae_rho, hK_ae_rho] with x hx2 hx1
    rw [hx2, hx1]
  have hK₂_map : ∀ᵐ z ∂(μ.map e), K₂ z = K z := by
    rwa [hμinv]
  have hK₂_e : ∀ᵐ y ∂μ, K₂ (e y) = K (e y) :=
    ae_of_ae_map e.measurable.aemeasurable hK₂_map
  have hKinv : ∀ᵐ y ∂μ, (K y).map e = K (e y) := by
    filter_upwards [hK₂_e] with y hy
    dsimp [K₂] at hy
    rw [Kernel.map_apply _ e.measurable, Kernel.comap_apply, e.symm_apply_apply] at hy
    exact hy
  have hcond1 : ∀ᵐ ω ∂P, condDistrib (e ∘ ξ) η P (η ω) = (K (η ω)).map e := by
    filter_upwards [ae_of_ae_map hη.aemeasurable
      (condDistrib_comp hη.aemeasurable hξ.aemeasurable e.measurable)] with ω hω
    rw [Kernel.map_apply K e.measurable] at hω
    exact hω
  have hcond_ae : ∀ᵐ ω ∂P, condDistrib (e ∘ ξ) η P (η ω) = K (e (η ω)) := by
    filter_upwards [hcond1, ae_of_ae_map hη.aemeasurable hKinv] with ω h1 h2
    exact h1.trans h2
  let Φ : S × S → Measure S × S := fun p ↦ (K p.1, p.2)
  have hΦ : Measurable Φ := (K.measurable.comp measurable_fst).prodMk measurable_snd
  have hF1'_dist : IdentDistrib
      (fun ω ↦ (K (e (η ω)), e (ξ ω)))
      (fun ω ↦ (K (η ω), ξ ω)) P P := by
    have h := hswap.comp hΦ
    simpa [Φ, Function.comp_def] using h
  have hF1_eq : (fun ω ↦ (condDistrib (e ∘ ξ) η P (η ω), e (ξ ω))) =ᵐ[P]
      (fun ω ↦ (K (e (η ω)), e (ξ ω))) := by
    filter_upwards [hcond_ae] with ω hω
    simp [hω]
  have hF1_meas : Measurable
      (fun ω ↦ (condDistrib (e ∘ ξ) η P (η ω), e (ξ ω))) :=
    ((condDistrib (e ∘ ξ) η P).measurable.comp hη).prodMk (e.measurable.comp hξ)
  have hF1_dist : IdentDistrib (fun ω ↦ (condDistrib (e ∘ ξ) η P (η ω), e (ξ ω)))
      (fun ω ↦ (K (e (η ω)), e (ξ ω))) P P :=
    IdentDistrib.of_ae_eq hF1_meas.aemeasurable hF1_eq
  simpa [K] using hF1_dist.trans hF1'_dist

/-- [kallenberg2021], Corollary 8.10. -/
theorem condIndepField_of_identDistrib_of_comap_le {ξ : Ω → S} {η ζ : Ω → T} (hξ : Measurable ξ)
    (hη : Measurable η) (hζ : Measurable ζ)
    (h : IdentDistrib (fun ω ↦ (ξ ω, η ω)) (fun ω ↦ (ξ ω, ζ ω)) P P)
    (hle : MeasurableSpace.comap η inferInstance ≤ MeasurableSpace.comap ζ inferInstance) :
    CondIndepField (MeasurableSpace.comap η inferInstance) (MeasurableSpace.comap ξ inferInstance)
      (MeasurableSpace.comap ζ inferInstance) P := by
  have hηζ_dist : IdentDistrib η ζ P P := by
    have h1 := h.comp measurable_snd
    simpa [Function.comp_def] using h1
  have hηζ : P.map η = P.map ζ := hηζ_dist.map_eq
  have hM_eq : ∀ A, MeasurableSet A →
      P⟦ξ ⁻¹' A | MeasurableSpace.comap η inferInstance⟧ =ᵐ[P]
        P⟦ξ ⁻¹' A | MeasurableSpace.comap ζ inferInstance⟧ := by
    intro A hA
    let C : Set Ω := ξ ⁻¹' A
    have hC_meas : MeasurableSet C := hξ hA
    let M1 : Ω → ℝ := P⟦C | MeasurableSpace.comap η inferInstance⟧
    let M2 : Ω → ℝ := P⟦C | MeasurableSpace.comap ζ inferInstance⟧
    obtain ⟨f1, hf1_meas, hf1_eq⟩ := exists_measurable_comp_of_stronglyMeasurable_comap (f := M1)
      stronglyMeasurable_condExp
    obtain ⟨f2, hf2_meas, hf2_eq⟩ := exists_measurable_comp_of_stronglyMeasurable_comap (f := M2)
      stronglyMeasurable_condExp
    have hf1f2 : f1 =ᵐ[P.map η] f2 := by
      have hf1_int : Integrable f1 (P.map η) := by
        rw [integrable_map_measure hf1_meas.aestronglyMeasurable hη.aemeasurable]
        exact integrable_condExp.congr (Filter.EventuallyEq.of_eq hf1_eq)
      have hf2_int : Integrable f2 (P.map η) := by
        rw [hηζ, integrable_map_measure hf2_meas.aestronglyMeasurable hζ.aemeasurable]
        exact integrable_condExp.congr (Filter.EventuallyEq.of_eq hf2_eq)
      refine Integrable.ae_eq_of_forall_setIntegral_eq f1 f2 hf1_int hf2_int fun D hD _ ↦ ?_
      have hL1 : ∫ y in D, f1 y ∂(P.map η) = ∫ ω in η ⁻¹' D, M1 ω ∂P := by
        rw [setIntegral_map hD hf1_meas.aestronglyMeasurable hη.aemeasurable]
        exact setIntegral_congr_fun (hη hD) fun ω _ ↦ (congr_fun hf1_eq ω).symm
      have hL2 : ∫ ω in η ⁻¹' D, M1 ω ∂P = P.real (η ⁻¹' D ∩ C) := by
        rw [show M1 = P[C.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap η inferInstance] from rfl,
          setIntegral_condExp hη.comap_le (integrable_indicator_one hC_meas) ⟨D, hD, rfl⟩,
          setIntegral_indicator hC_meas, setIntegral_const, smul_eq_mul, mul_one]
      have hR1 : ∫ y in D, f2 y ∂(P.map η) = ∫ ω in ζ ⁻¹' D, M2 ω ∂P := by
        rw [hηζ, setIntegral_map hD hf2_meas.aestronglyMeasurable hζ.aemeasurable]
        exact setIntegral_congr_fun (hζ hD) fun ω _ ↦ (congr_fun hf2_eq ω).symm
      have hR2 : ∫ ω in ζ ⁻¹' D, M2 ω ∂P = P.real (ζ ⁻¹' D ∩ C) := by
        rw [show M2 = P[C.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap ζ inferInstance] from rfl,
          setIntegral_condExp hζ.comap_le (integrable_indicator_one hC_meas) ⟨D, hD, rfl⟩,
          setIntegral_indicator hC_meas, setIntegral_const, smul_eq_mul, mul_one]
      have hprob : P (η ⁻¹' D ∩ C) = P (ζ ⁻¹' D ∩ C) := by
        have hpre1 : η ⁻¹' D ∩ C = (fun ω ↦ (ξ ω, η ω)) ⁻¹' (A ×ˢ D) := by
          ext ω
          simp [C, and_comm]
        have hpre2 : ζ ⁻¹' D ∩ C = (fun ω ↦ (ξ ω, ζ ω)) ⁻¹' (A ×ˢ D) := by
          ext ω
          simp [C, and_comm]
        rw [hpre1, hpre2]
        exact h.measure_mem_eq (hA.prod hD)
      rw [hL1, hL2, hR1, hR2]
      simpa [measureReal_def] using congrArg ENNReal.toReal hprob
    have hM1_eq : M1 =ᵐ[P] f2 ∘ η := by
      have h1 : f1 ∘ η =ᵐ[P] f2 ∘ η := by
        filter_upwards [ae_of_ae_map hη.aemeasurable hf1f2] with ω hω
        exact hω
      exact (Filter.EventuallyEq.of_eq hf1_eq).trans h1
    have hM1_meas : Measurable M1 := (stronglyMeasurable_condExp.mono hη.comap_le).measurable
    have hdist1 : IdentDistrib M1 (f2 ∘ η) P P :=
      IdentDistrib.of_ae_eq hM1_meas.aemeasurable hM1_eq
    have hdist2 : IdentDistrib (f2 ∘ η) (f2 ∘ ζ) P P := hηζ_dist.comp hf2_meas
    have hdist3 : IdentDistrib (f2 ∘ ζ) M2 P P :=
      IdentDistrib.of_ae_eq (hf2_meas.comp hζ).aemeasurable (Filter.EventuallyEq.of_eq hf2_eq.symm)
    have hMdist : IdentDistrib M1 M2 P P := (hdist1.trans hdist2).trans hdist3
    have hsq_eq : ∫ ω, M1 ω ^ 2 ∂P = ∫ ω, M2 ω ^ 2 ∂P :=
      (hMdist.comp (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)).integral_eq
    have hM2_cond : P[M2 | MeasurableSpace.comap η inferInstance] =ᵐ[P] M1 :=
      condExp_condExp_of_le hle hζ.comap_le
    have hM1_meas_amb : Measurable M1 := (stronglyMeasurable_condExp.mono hη.comap_le).measurable
    have hM2_meas_amb : Measurable M2 := (stronglyMeasurable_condExp.mono hζ.comap_le).measurable
    have hM1_le1 : M1 ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
      have h := condExp_mono (μ := P) (m := MeasurableSpace.comap η inferInstance)
        (f := C.indicator (fun _ ↦ (1 : ℝ))) (g := fun _ ↦ (1 : ℝ))
        (integrable_indicator_one hC_meas) (integrable_const 1)
        (ae_of_all _ fun ω ↦ by by_cases h : ω ∈ C <;> simp [h])
      rw [condExp_const hη.comap_le (1 : ℝ)] at h
      exact h
    have hM1_nonneg : 0 ≤ᵐ[P] M1 := by
      have h := condExp_nonneg (μ := P) (m := MeasurableSpace.comap η inferInstance)
        (f := C.indicator (fun _ ↦ (1 : ℝ)))
        (ae_of_all _ fun ω ↦ by by_cases h : ω ∈ C <;> simp [h])
      exact h
    have hM1_abs : ∀ᵐ ω ∂P, |M1 ω| ≤ 1 := by
      filter_upwards [hM1_nonneg, hM1_le1] with ω h0 h1
      rw [abs_of_nonneg h0]
      exact h1
    have hM2_le1 : M2 ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
      have h := condExp_mono (μ := P) (m := MeasurableSpace.comap ζ inferInstance)
        (f := C.indicator (fun _ ↦ (1 : ℝ))) (g := fun _ ↦ (1 : ℝ))
        (integrable_indicator_one hC_meas) (integrable_const 1)
        (ae_of_all _ fun ω ↦ by by_cases h : ω ∈ C <;> simp [h])
      rw [condExp_const hζ.comap_le (1 : ℝ)] at h
      exact h
    have hM2_nonneg : 0 ≤ᵐ[P] M2 := by
      have h := condExp_nonneg (μ := P) (m := MeasurableSpace.comap ζ inferInstance)
        (f := C.indicator (fun _ ↦ (1 : ℝ)))
        (ae_of_all _ fun ω ↦ by by_cases h : ω ∈ C <;> simp [h])
      exact h
    have hM2_abs : ∀ᵐ ω ∂P, |M2 ω| ≤ 1 := by
      filter_upwards [hM2_nonneg, hM2_le1] with ω h0 h1
      rw [abs_of_nonneg h0]
      exact h1
    have hM1_sq_int : Integrable (fun ω ↦ M1 ω ^ 2) P := by
      refine Integrable.of_bound (hM1_meas_amb.pow_const 2).aestronglyMeasurable 1 ?_
      filter_upwards [hM1_abs] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := (abs_le.mp hω).1
      have h2 := (abs_le.mp hω).2
      nlinarith
    have hM2_sq_int : Integrable (fun ω ↦ M2 ω ^ 2) P := by
      refine Integrable.of_bound (hM2_meas_amb.pow_const 2).aestronglyMeasurable 1 ?_
      filter_upwards [hM2_abs] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := (abs_le.mp hω).1
      have h2 := (abs_le.mp hω).2
      nlinarith
    have hmul_int : Integrable (fun ω ↦ M2 ω * M1 ω) P := by
      refine Integrable.of_bound (hM2_meas_amb.mul hM1_meas_amb).aestronglyMeasurable 1 ?_
      filter_upwards [hM2_abs, hM1_abs] with ω h2 h1
      rw [Real.norm_eq_abs, abs_mul]
      calc |M2 ω| * |M1 ω| ≤ 1 * 1 := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hpull : P[fun ω ↦ M2 ω * M1 ω | MeasurableSpace.comap η inferInstance] =ᵐ[P]
        fun ω ↦ M1 ω * M1 ω := by
      have h := condExp_mul_of_stronglyMeasurable_right
        (m := MeasurableSpace.comap η inferInstance) (μ := P)
        (f := M2) (g := M1) stronglyMeasurable_condExp hmul_int integrable_condExp
      filter_upwards [h, hM2_cond] with ω h1 h2
      change (P[M2 * M1 | MeasurableSpace.comap η inferInstance]) ω = M1 ω * M1 ω
      rw [h1, Pi.mul_apply, h2]
    have hcross_eq : ∫ ω, M2 ω * M1 ω ∂P = ∫ ω, M1 ω ^ 2 ∂P := by
      calc
        ∫ ω, M2 ω * M1 ω ∂P
            = ∫ ω, P[fun ω ↦ M2 ω * M1 ω | MeasurableSpace.comap η inferInstance] ω ∂P :=
                (integral_condExp hη.comap_le).symm
        _ = ∫ ω, M1 ω * M1 ω ∂P := integral_congr_ae hpull
        _ = ∫ ω, M1 ω ^ 2 ∂P := integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    have hdiff_int : Integrable (fun ω ↦ (M2 ω - M1 ω) ^ 2) P := by
      have hEq : (fun ω ↦ (M2 ω - M1 ω) ^ 2) =
          fun ω ↦ M2 ω ^ 2 - 2 * (M2 ω * M1 ω) + M1 ω ^ 2 := by
        funext ω; ring
      rw [hEq]
      exact (hM2_sq_int.sub (hmul_int.const_mul 2)).add hM1_sq_int
    have hinv_sq : ∫ ω, (M2 ω - M1 ω) ^ 2 ∂P = 0 := by
      have hEq : (fun ω ↦ (M2 ω - M1 ω) ^ 2) =
          fun ω ↦ (M2 ω ^ 2 - 2 * (M2 ω * M1 ω)) + M1 ω ^ 2 := by
        funext ω; ring
      have hsub_int : Integrable (fun ω ↦ M2 ω ^ 2 - 2 * (M2 ω * M1 ω)) P := by
        have h := hM2_sq_int.sub (hmul_int.const_mul 2)
        refine h.congr (Filter.EventuallyEq.of_eq ?_)
        funext ω
        rfl
      have hint_add : ∫ ω, (M2 ω ^ 2 - 2 * (M2 ω * M1 ω)) + M1 ω ^ 2 ∂P =
          ∫ ω, (M2 ω ^ 2 - 2 * (M2 ω * M1 ω)) ∂P + ∫ ω, M1 ω ^ 2 ∂P := by
        simpa only [Pi.add_apply] using integral_add hsub_int hM1_sq_int
      have hint_sub : ∫ ω, (M2 ω ^ 2 - 2 * (M2 ω * M1 ω)) ∂P =
          ∫ ω, M2 ω ^ 2 ∂P - ∫ ω, 2 * (M2 ω * M1 ω) ∂P := by
        simpa only [Pi.sub_apply] using integral_sub hM2_sq_int (hmul_int.const_mul 2)
      rw [hEq, hint_add, hint_sub, integral_const_mul]
      rw [hcross_eq, hsq_eq]
      ring
    have hzero : (fun ω ↦ (M2 ω - M1 ω) ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hdiff_int).mp hinv_sq
    filter_upwards [hzero] with ω hω
    have hsub : M2 ω - M1 ω = 0 := sq_eq_zero_iff.mp hω
    linarith
  intro A B hA hB
  obtain ⟨A', hA', rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have hA_meas : MeasurableSet (ξ ⁻¹' A') := hξ hA'
  have hB_meas : MeasurableSet B := hζ.comap_le B hB
  have hA_ηζ : P⟦ξ ⁻¹' A' | MeasurableSpace.comap η inferInstance⟧ =ᵐ[P]
      P⟦ξ ⁻¹' A' | MeasurableSpace.comap ζ inferInstance⟧ := hM_eq A' hA'
  have hB_ind : StronglyMeasurable[MeasurableSpace.comap ζ inferInstance]
      (B.indicator fun _ ↦ (1 : ℝ)) :=
    ((measurable_const : Measurable[MeasurableSpace.comap ζ inferInstance] fun _ ↦ (1 : ℝ)).indicator
      hB).stronglyMeasurable
  have h1 : P⟦ξ ⁻¹' A' ∩ B | MeasurableSpace.comap ζ inferInstance⟧ =ᵐ[P]
      P⟦ξ ⁻¹' A' | MeasurableSpace.comap ζ inferInstance⟧ * B.indicator (fun _ ↦ (1 : ℝ)) := by
    rw [indicator_inter_one (ξ ⁻¹' A') B]
    exact condExp_mul_of_stronglyMeasurable_right
      (m := MeasurableSpace.comap ζ inferInstance) (μ := P)
      (f := (ξ ⁻¹' A').indicator (fun _ ↦ (1 : ℝ))) hB_ind
      (integrable_indicator_one_mul hA_meas (integrable_indicator_one hB_meas))
      (integrable_indicator_one hA_meas)
  have h2 : P[P⟦ξ ⁻¹' A' ∩ B | MeasurableSpace.comap ζ inferInstance⟧ |
        MeasurableSpace.comap η inferInstance] =ᵐ[P]
      P⟦ξ ⁻¹' A' ∩ B | MeasurableSpace.comap η inferInstance⟧ :=
    condExp_condExp_of_le hle hζ.comap_le
  have h1' : P[P⟦ξ ⁻¹' A' ∩ B | MeasurableSpace.comap ζ inferInstance⟧ |
        MeasurableSpace.comap η inferInstance] =ᵐ[P]
      P[P⟦ξ ⁻¹' A' | MeasurableSpace.comap ζ inferInstance⟧ *
        B.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap η inferInstance] :=
    condExp_congr_ae h1
  have hmult_ae : (P⟦ξ ⁻¹' A' | MeasurableSpace.comap ζ inferInstance⟧ *
        B.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[P]
      (P⟦ξ ⁻¹' A' | MeasurableSpace.comap η inferInstance⟧ *
        B.indicator (fun _ ↦ (1 : ℝ))) := by
    filter_upwards [hA_ηζ] with ω hω
    simp [hω]
  have h3 : P[P⟦ξ ⁻¹' A' | MeasurableSpace.comap ζ inferInstance⟧ *
        B.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
      P[P⟦ξ ⁻¹' A' | MeasurableSpace.comap η inferInstance⟧ *
        B.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap η inferInstance] :=
    condExp_congr_ae hmult_ae
  have hprod_int : Integrable ((P⟦ξ ⁻¹' A' | MeasurableSpace.comap η inferInstance⟧ : Ω → ℝ) *
      (B.indicator fun _ ↦ (1 : ℝ))) P := by
    simpa [mul_comm] using
      (integrable_indicator_one_mul hB_meas
        (integrable_condExp : Integrable (P⟦ξ ⁻¹' A' | MeasurableSpace.comap η inferInstance⟧) P))
  have h4 : P[P⟦ξ ⁻¹' A' | MeasurableSpace.comap η inferInstance⟧ *
        B.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
      P⟦ξ ⁻¹' A' | MeasurableSpace.comap η inferInstance⟧ *
        P⟦B | MeasurableSpace.comap η inferInstance⟧ :=
    condExp_mul_of_stronglyMeasurable_left (m := MeasurableSpace.comap η inferInstance) (μ := P)
      (f := P⟦ξ ⁻¹' A' | MeasurableSpace.comap η inferInstance⟧)
      (g := B.indicator (fun _ ↦ (1 : ℝ))) stronglyMeasurable_condExp hprod_int
      (integrable_indicator_one hB_meas)
  exact h2.symm.trans (h1'.trans (h3.trans h4))

end Elements

end Kallenberg.Internal.Conditioning
