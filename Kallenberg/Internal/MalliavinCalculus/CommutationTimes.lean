/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosDuality
-- `import all` for the private `ae_ne_zero_I`, `kernelIntegral_congr_ae` and `isLpProcessVersion_congr_ae`
import all Kallenberg.Internal.MalliavinCalculus.SingularKernel
public import Kallenberg.MalliavinCalculus.IntegralGradients
public import Kallenberg.MalliavinCalculus.ProcessGraphs

/-! # Auxiliary results: Exceptional times in the commutation formula

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.CommutationAtTimes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

local notation "I" => unitInterval

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

private lemma CommutationTimes.kernelIntegral_order_zero_const {Ω : Type u} {T : Type w}
    [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω}
    {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P) (c : ℝ) :
    hζ.kernelIntegral (fun _ : Fin 0 → T => c) =ᵐ[P] fun _ => c := by
  have hpi : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => μ) := by
    constructor
    simp
  have hc : MemLp (fun _ : Fin 0 → T => c) 2 (Measure.pi fun _ : Fin 0 => μ) := memLp_const c
  have h : tensorOfKernel μ (fun _ : Fin 0 → T => c) =
      c • pureTensor (Fin.elim0 : Fin 0 → Lp ℝ 2 μ) := by
    apply (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) 0).injective
    rw [KernelPermutation.equiv_tensorOfKernel hc, map_smul]
    apply Lp.ext
    filter_upwards [hc.coeFn_toLp,
      Lp.coeFn_smul c (hilbertTensorPowerLinearIsometryEquivLp (μ := μ) 0
        (pureTensor (Fin.elim0 : Fin 0 → Lp ℝ 2 μ))),
      hilbertTensorPowerLinearIsometryEquivLp_pureTensor (μ := μ) 0
        (Fin.elim0 : Fin 0 → Lp ℝ 2 μ)] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]
    simp
  unfold IsIsonormal.kernelIntegral
  rw [h]
  exact Kallenberg.multipleWienerItoIntegral_zero hζ c

private lemma CommutationTimes.isLpProcessVersion_coordinate_const {Ω : Type u} {T : Type w}
    {m : MeasurableSpace Ω} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : Lp ℝ 2 μ) :
    IsLpProcessVersion ζ P (fun t _ => h t) (fun _ => h) := by
  have h1 : MemGaussianLp ζ (fun _ : Ω => (1 : ℝ)) 2 P :=
    ⟨memLp_const (p := 2) (μ := P) 1, aestronglyMeasurable_const⟩
  simpa using CoordinateGraph.rank (ζ := ζ) (P := P) h h1

private lemma CommutationTimes.hasDivergence_const {Ω : Type u} {T : Type w}
    {m : MeasurableSpace Ω} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (h : Lp ℝ 2 μ) :
    HasDivergence ζ P (fun _ => h) (ζ h) := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  let e : (Fin 1 → T) ≃ᵐ T := MeasurableEquiv.funUnique (Fin 1) T
  let hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 => μ) μ :=
    measurePreserving_funUnique μ (Fin 1)
  let f : (Fin 1 → T) → ℝ := fun x => h (x 0)
  have hf_mem : MemLp f 2 (Measure.pi fun _ : Fin 1 => μ) := by
    have hcomp : f = ⇑h ∘ e := by
      funext x
      simp [f, e, MeasurableEquiv.funUnique_apply]
    rw [hcomp]
    exact (Lp.memLp h).comp_measurePreserving hmp
  have hproc : IsLpProcessVersion ζ P (fun t _ => h t) (fun _ => h) :=
    CommutationTimes.isLpProcessVersion_coordinate_const h
  have hKproc : IsKernelIntegralProcess hζ f (fun t _ => h t) := by
    refine ⟨hf_mem, hproc.1, hproc.2.1, ?_⟩
    filter_upwards with t
    have heq : (fun x : Fin 0 → T => f (Fin.snoc x t)) = fun _ => h t := by
      funext x
      change h ((Fin.snoc x t : Fin 1 → T) 0) = h t
      rw [Fin.snoc_zero]
    rw [heq]
    exact (CommutationTimes.kernelIntegral_order_zero_const hζ (h t)).symm
  obtain ⟨-, hdivAll, -⟩ := SingleDivergence.term hζ hKproc
  have hdiv0 : HasDivergence ζ P (fun _ => h) (hζ.kernelIntegral (symmetrizedKernel f)) :=
    hdivAll (fun _ => h) hproc
  have hγmem : hζ.kernelIntegral (symmetrizedKernel f) = hζ.kernelIntegral f :=
    (kernelIntegral_symmetrizedKernel hζ hf_mem).1
  rw [hγmem] at hdiv0
  have hfeq : f = fun x : Fin 1 → T => ∏ i, h (x i) := by
    funext x
    simp [f]
  rw [hfeq] at hdiv0
  have hprod := kernelIntegral_prod_of_orthogonal hζ (fun _ : Fin 1 => h)
    (by intro i j hij; exact absurd (Subsingleton.elim i j) hij)
  have hγζ : (hζ.kernelIntegral (fun x : Fin 1 → T => ∏ i, h (x i)) : Ω → ℝ) =ᵐ[P] (ζ h : Ω → ℝ) := by
    simpa [Fin.prod_univ_one] using hprod
  exact hasDivergence_congr hdiv0 (ae_eq_refl _) hγζ

private lemma CommutationTimes.hasMalliavinDerivativeProcess_congr
    {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} {U U' : T → Ω → ℝ}
    (h : HasMalliavinDerivativeProcess ζ P ξ U)
    (hU : Function.uncurry U =ᵐ[μ.prod P] Function.uncurry U') :
    HasMalliavinDerivativeProcess ζ P ξ U' := by
  obtain ⟨V, hVder, hVproc⟩ := h
  exact ⟨V, hVder, isLpProcessVersion_congr_ae hVproc hU⟩

private lemma CommutationTimes.hasMalliavinDerivativeProcess_congr_var
    {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
    {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    {ξ ξ' : Ω → ℝ} {U : T → Ω → ℝ}
    (h : HasMalliavinDerivativeProcess ζ P ξ U) (hξ : ξ =ᵐ[P] ξ') :
    HasMalliavinDerivativeProcess ζ P ξ' U := by
  obtain ⟨V, hVder, hVproc⟩ := h
  exact ⟨V, hasMalliavinDerivative_congr hVder hξ (ae_eq_refl _), hVproc⟩

/-- [kallenberg2021], Theorem 21.20: for every isonormal process on `L²([0, 1])`, there is a Sobolev
process whose derivative row at `0` is the singular kernel `(t + s)^(-1/2)` and has no `L²` version,
so the commutation formula cannot hold as a process identity at every time. -/
theorem exists_memMalliavinSobolevProcess_not_forall_ae_eq_add_divergence
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ζ : Lp ℝ 2 (volume : Measure I) → Ω → ℝ} (hζ : IsIsonormal ζ P) :
    ∃ (X : I → Ω → ℝ) (Y : Ω → Lp ℝ 2 (volume : Measure I)) (W : I → I → Ω → ℝ) (G : I → Ω → ℝ),
      (∀ t s ω, W t s ω = (√((t : ℝ) + s))⁻¹) ∧ MemMalliavinSobolevProcess ζ P X Y W ∧
      (∀ᵐ t : I, ∃ Y' : Ω → Lp ℝ 2 (volume : Measure I), IsLpProcessVersion ζ P (W t) Y' ∧ HasDivergence ζ P Y' (G t)) ∧
      MemLp (Function.uncurry G) 2 (volume.prod P) ∧
      (¬ ∃ Y' : Ω → Lp ℝ 2 (volume : Measure I), IsLpProcessVersion ζ P (W 0) Y') ∧
      ∀ (γ : Ω → ℝ) (U : I → Ω → ℝ), HasDivergence ζ P Y γ → HasMalliavinDerivativeProcess ζ P γ U →
        ¬ ∀ t : I, ∃ (Y' : Ω → Lp ℝ 2 (volume : Measure I)) (δ : Ω → ℝ),
          IsLpProcessVersion ζ P (W t) Y' ∧ HasDivergence ζ P Y' δ ∧ U t =ᵐ[P] fun ω ↦ X t ω + δ ω := by
  classical
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨f, hf_formula, hf_meas, hf_mem, -, hf_sec, -⟩ :=
    exists_isSymmetricKernel_not_forall_ae_eq_kernelIntegral (Ω := Ω) (m := m) (P := P) (ζ := ζ) hζ
  let row : I → I → ℝ := fun t s => f (Fin.cons t (fun _ : Fin 1 => s))
  let sec : I → (Fin 1 → I) → ℝ := fun t x => f (Fin.snoc x t)
  let W : I → I → Ω → ℝ := fun t s _ => row t s
  have hWformula : ∀ t s ω, W t s ω = (√((t : ℝ) + s))⁻¹ := by
    intro t s ω
    simp [W, row, hf_formula]
  have hrow_comm (a b : I) : row a b = row b a := by
    simp [row, hf_formula, add_comm]
  have hsec_eq_row (t : I) (x : Fin 1 → I) : sec t x = row t (x 0) := by
    have hsnoc0 : (Fin.snoc x t : Fin 2 → I) 0 = x 0 := by
      change (Fin.snoc x t : Fin 2 → I) (Fin.castSucc 0) = x 0
      rw [Fin.snoc_castSucc]
    have hsnoc1 : (Fin.snoc x t : Fin 2 → I) 1 = t := by
      change (Fin.snoc x t : Fin 2 → I) (Fin.last 1) = t
      rw [Fin.snoc_last]
    have hcons0 : (Fin.cons t (fun _ : Fin 1 => x 0) : Fin 2 → I) 0 = t := by simp
    have hcons1 : (Fin.cons t (fun _ : Fin 1 => x 0) : Fin 2 → I) 1 = x 0 := by simp
    simp only [sec, row, hf_formula, hsnoc0, hsnoc1, hcons0, hcons1]
    rw [add_comm]
  obtain ⟨X, hXproc, ⟨Y, hYver⟩, -⟩ :=
    exists_isKernelIntegralProcess (μ := (volume : Measure I)) (ζ := ζ) (P := P) hζ hf_mem
  let e1 : (Fin 1 → I) ≃ᵐ I := MeasurableEquiv.funUnique (Fin 1) I
  let hmp1 : MeasurePreserving e1 (Measure.pi fun _ : Fin 1 => volume) volume :=
    measurePreserving_funUnique volume (Fin 1)
  have hsec_mem (s : I) (hs : s ≠ 0) : MemLp (sec s) 2 (Measure.pi fun _ : Fin 1 => volume) := by
    simpa [sec] using (hf_sec s).2 hs
  have hrow_mem (s : I) (hs : s ≠ 0) : MemLp (row s) 2 volume := by
    have hcomp : row s = sec s ∘ e1.symm := by
      funext t
      rw [Function.comp_apply]
      rw [hsec_eq_row]
      rfl
    rw [hcomp]
    exact (hsec_mem s hs).comp_measurePreserving hmp1.symm
  have hrow_pi_mem (s : I) (hs : s ≠ 0) :
      MemLp (fun x : Fin 1 → I => row s (x 0)) 2 (Measure.pi fun _ : Fin 1 => volume) := by
    have h := (hrow_mem s hs).comp_measurePreserving hmp1
    simpa [Function.comp_def, e1, MeasurableEquiv.funUnique_apply] using h
  have hkc_s (s : I) (hs : s ≠ 0) :
      hζ.kernelIntegral (sec s) =ᵐ[P] ζ ((hrow_mem s hs).toLp (row s)) := by
    let h_s : Lp ℝ 2 volume := (hrow_mem s hs).toLp (row s)
    have hrow_eq_fun : sec s = fun x : Fin 1 → I => row s (x 0) := by
      funext x
      exact hsec_eq_row s x
    rw [hrow_eq_fun]
    have hcoepi : (fun x : Fin 1 → I => h_s (x 0)) =ᵐ[Measure.pi fun _ : Fin 1 => volume]
        (fun x : Fin 1 → I => row s (x 0)) := by
      have hcoe : ⇑h_s =ᵐ[volume] row s := MemLp.coeFn_toLp (hrow_mem s hs)
      have h := hmp1.quasiMeasurePreserving.ae hcoe
      filter_upwards [h] with x hx
      simpa [e1, MeasurableEquiv.funUnique_apply] using hx
    have hpi_mem : MemLp (fun x : Fin 1 → I => h_s (x 0)) 2 (Measure.pi fun _ : Fin 1 => volume) :=
      (Lp.memLp h_s).comp_measurePreserving hmp1
    have hklp : hζ.kernelIntegral (fun x : Fin 1 → I => h_s (x 0)) =
        hζ.kernelIntegral (fun x : Fin 1 → I => row s (x 0)) :=
      kernelIntegral_congr_ae hζ hpi_mem (hrow_pi_mem s hs) hcoepi
    have hord := kernelIntegral_prod_of_orthogonal hζ (fun _ : Fin 1 => h_s)
      (by intro i j hij; exact absurd (Subsingleton.elim i j) hij)
    have hfun := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) hklp.symm
    rw [hfun]
    simpa [h_s, Fin.prod_univ_one] using hord
  have hXform : ∀ᵐ s ∂(volume : Measure I), X s =ᵐ[P] hζ.kernelIntegral (sec s) := by
    simpa [sec] using hXproc.2.2.2
  have hWder : ∀ᵐ s ∂(volume : Measure I),
      HasMalliavinDerivativeProcess ζ P (X s) (fun t => W t s) := by
    filter_upwards [hXform, SingularKernel.ae_ne_zero_I] with s hXs hsne
    let h_s : Lp ℝ 2 volume := (hrow_mem s hsne).toLp (row s)
    have hkc : hζ.kernelIntegral (sec s) =ᵐ[P] ζ h_s := hkc_s s hsne
    have hXs_ζ : X s =ᵐ[P] ζ h_s := hXs.trans hkc
    have hcoord : HasMalliavinDerivativeProcess ζ P (ζ h_s) (fun t _ => h_s t) :=
      hasMalliavinDerivativeProcess_coordinate hζ h_s
    have hvar : HasMalliavinDerivativeProcess ζ P (X s) (fun t _ => h_s t) :=
      CommutationTimes.hasMalliavinDerivativeProcess_congr_var hcoord hXs_ζ.symm
    have hproc_ae : Function.uncurry (fun t _ => h_s t) =ᵐ[volume.prod P]
        Function.uncurry (fun t ω => W t s ω) := by
      have hcoe : ⇑h_s =ᵐ[volume] row s := MemLp.coeFn_toLp (hrow_mem s hsne)
      have hsym : row s = fun t => row t s := by
        funext t
        exact hrow_comm s t
      have hcoe' : ∀ᵐ t ∂volume, h_s t = row t s := by
        filter_upwards [hcoe] with t ht
        rw [ht, congrFun hsym t]
      have hprod := (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := P)).ae hcoe'
      filter_upwards [hprod] with p hp
      simp [Function.uncurry, W, hp]
    exact CommutationTimes.hasMalliavinDerivativeProcess_congr hvar hproc_ae
  let epi : (Fin 2 → I) ≃ᵐ I × I := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => I)
  let hmp2 : MeasurePreserving epi (Measure.pi fun _ : Fin 2 => volume) (volume.prod volume) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure I))
  have hrow2_eq : (fun p : I × I => row p.1 p.2) = f ∘ epi.symm := by
    funext p
    rw [Function.comp_apply]
    have harg : epi.symm p = Fin.cons p.1 (fun _ : Fin 1 => p.2) := by
      funext i
      fin_cases i <;> simp [epi, MeasurableEquiv.piFinTwo_symm_apply]
    rw [harg]
  have hrow2_mem : MemLp (fun p : I × I => row p.1 p.2) 2 (volume.prod volume) := by
    rw [hrow2_eq]
    exact hf_mem.comp_measurePreserving hmp2.symm
  have hrow2_meas : Measurable (fun p : I × I => row p.1 p.2) := by
    rw [hrow2_eq]
    exact hf_meas.comp epi.symm.measurable
  have hWmem : MemLp (fun p : (I × I) × Ω => W p.1.1 p.1.2 p.2) 2 ((volume.prod volume).prod P) := by
    have h := hrow2_mem.comp_measurePreserving
      (measurePreserving_fst (μ := volume.prod volume) (ν := P))
    simpa [Function.comp_def, W] using h
  have hWasm : AEStronglyMeasurable[(inferInstance : MeasurableSpace (I × I)).prod (processMeasurableSpace ζ)]
      (fun p : (I × I) × Ω => W p.1.1 p.1.2 p.2) ((volume.prod volume).prod P) := by
    have hmeas : Measurable[((inferInstance : MeasurableSpace (I × I)).prod
        (processMeasurableSpace ζ))] (fun p : (I × I) × Ω => W p.1.1 p.1.2 p.2) := by
      have hcomp : (fun p : (I × I) × Ω => W p.1.1 p.1.2 p.2) =
          (fun q : I × I => row q.1 q.2) ∘ Prod.fst := by
        funext p
        rfl
      rw [hcomp]
      exact hrow2_meas.comp measurable_fst
    exact hmeas.aestronglyMeasurable
  have hXsobolev : MemMalliavinSobolevProcess ζ P X Y W :=
    ⟨hYver, hWmem, hWasm, hWder⟩
  have hWdiv : ∀ᵐ t ∂(volume : Measure I), ∃ Y' : Ω → Lp ℝ 2 (volume : Measure I),
      IsLpProcessVersion ζ P (W t) Y' ∧ HasDivergence ζ P Y' (X t) := by
    filter_upwards [hXform, SingularKernel.ae_ne_zero_I] with t hXt htne
    let h_t : Lp ℝ 2 volume := (hrow_mem t htne).toLp (row t)
    have hkc_t : hζ.kernelIntegral (sec t) =ᵐ[P] ζ h_t := hkc_s t htne
    have hXt_ζ : X t =ᵐ[P] ζ h_t := hXt.trans hkc_t
    have hproc0 : IsLpProcessVersion ζ P (fun s _ => h_t s) (fun _ => h_t) :=
      CommutationTimes.isLpProcessVersion_coordinate_const h_t
    have hprocW : IsLpProcessVersion ζ P (W t) (fun _ => h_t) := by
      have hcoe : ⇑h_t =ᵐ[volume] row t := MemLp.coeFn_toLp (hrow_mem t htne)
      have hprod := (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := P)).ae hcoe
      refine isLpProcessVersion_congr_ae hproc0 ?_
      filter_upwards [hprod] with p hp
      simp [Function.uncurry, W, hp]
    have hdiv_t : HasDivergence ζ P (fun _ => h_t) (ζ h_t) :=
      CommutationTimes.hasDivergence_const hζ h_t
    refine ⟨fun _ => h_t, hprocW, ?_⟩
    exact hasDivergence_congr hdiv_t (ae_eq_refl _) hXt_ζ.symm
  have hW0_not : ¬ ∃ Y' : Ω → Lp ℝ 2 (volume : Measure I),
      IsLpProcessVersion ζ P (W 0) Y' := by
    rintro ⟨Y', hY'⟩
    have hW0_mem : MemLp (fun p : I × Ω => W 0 p.1 p.2) 2 (volume.prod P) := hY'.1
    have hrow0_asm : AEStronglyMeasurable (row 0) volume := by
      have hmeas : Measurable (row 0) := by
        exact hrow2_meas.comp (measurable_const.prodMk measurable_id)
      exact hmeas.aestronglyMeasurable
    have hfst : MeasurePreserving (Prod.fst : I × Ω → I) (volume.prod P) volume :=
      measurePreserving_fst (μ := (volume : Measure I)) (ν := P)
    have hmap : Measure.map Prod.fst (volume.prod P) = volume := hfst.map_eq
    have hrow0_mem_map : MemLp (row 0) 2 (Measure.map Prod.fst (volume.prod P)) := by
      have hg : AEStronglyMeasurable (row 0) (Measure.map Prod.fst (volume.prod P)) := by
        rw [hmap]
        exact hrow0_asm
      refine (memLp_map_measure_iff (g := row 0) (f := Prod.fst) (μ := volume.prod P) hg ?_).mpr ?_
      · exact measurable_fst.aemeasurable
      · simpa [Function.comp_def, W] using hW0_mem
    have hrow0_mem : MemLp (row 0) 2 volume := by
      rwa [hmap] at hrow0_mem_map
    have hrow0_eq : row 0 = fun s : I => SingularKernel.kernel s 0 := by
      funext s
      simp [row, hf_formula, SingularKernel.kernel]
    rw [hrow0_eq] at hrow0_mem
    exact SingularKernel.not_memLp_kernel_section_zero hrow0_mem
  refine ⟨X, Y, W, X, hWformula, hXsobolev, hWdiv, hXproc.2.1, hW0_not, ?_⟩
  intro γ U _ _ hforall
  obtain ⟨Y', δ, hY'proc, -, -⟩ := hforall 0
  exact hW0_not ⟨Y', hY'proc⟩

/-- [kallenberg2021], Theorem 21.20, at every time: the derivative and divergence processes can be
replaced on a null set of times to obtain process versions defined at every time, and a
square-integrable representative `X'` of `X` gives the commutation formula
`D_t (D^* X) = X'_t + D^* (D_t X)` at every time. -/
theorem exists_forall_hasDivergence_hasMalliavinDerivativeProcess_add {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} {W : T → T → Ω → ℝ} {G : T → Ω → ℝ}
    (hX : MemMalliavinSobolevProcess ζ P X Y W)
    (hW : ∀ᵐ t ∂μ, ∃ Y' : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P (W t) Y' ∧ HasDivergence ζ P Y' (G t))
    (hG : MemLp (Function.uncurry G) 2 (μ.prod P)) :
    ∃ (W' : T → T → Ω → ℝ) (G' : T → Ω → ℝ),
      (∀ᵐ t ∂μ, W' t = W t ∧ G' t = G t) ∧ MemMalliavinSobolevProcess ζ P X Y W' ∧
      (∀ t, ∃ Y' : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P (W' t) Y' ∧ HasDivergence ζ P Y' (G' t)) ∧
      MemLp (Function.uncurry G') 2 (μ.prod P) ∧
      (∃ γ : Ω → ℝ, HasDivergence ζ P Y γ) ∧
      (∃ X' : T → Ω → ℝ, (∀ᵐ t ∂μ, X' t = X t) ∧ MemMalliavinSobolevProcess ζ P X' Y W' ∧ (∀ t, MemGaussianLp ζ (X' t) 2 P) ∧
        ∀ γ : Ω → ℝ, HasDivergence ζ P Y γ → HasMalliavinDerivativeProcess ζ P γ fun t ω ↦ X' t ω + G' t ω) ∧
      ∀ γ : Ω → ℝ, HasDivergence ζ P Y γ → HasMalliavinDerivativeProcess ζ P γ fun t ω ↦ X t ω + G' t ω := by
  classical
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hWnull : μ {t | ¬ ∃ Y' : Ω → Lp ℝ 2 μ,
      IsLpProcessVersion ζ P (W t) Y' ∧ HasDivergence ζ P Y' (G t)} = 0 := by
    rwa [ae_iff] at hW
  obtain ⟨C, hCsub, _, hCnull⟩ := exists_measurable_superset_of_null hWnull
  let B : Set T := Cᶜ
  have hBae : ∀ᵐ t ∂μ, t ∈ B := compl_mem_ae_iff.mpr hCnull
  have hBprop : ∀ t ∈ B, ∃ Y' : Ω → Lp ℝ 2 μ,
      IsLpProcessVersion ζ P (W t) Y' ∧ HasDivergence ζ P Y' (G t) := by
    intro t ht
    by_contra hnot
    exact ht (hCsub hnot)
  have hXder : ∀ᵐ s ∂μ, HasMalliavinDerivativeProcess ζ P (X s) (fun t => W t s) := hX.2.2.2
  have hXnull : μ {s | ¬ HasMalliavinDerivativeProcess ζ P (X s) (fun t => W t s)} = 0 := by
    rwa [ae_iff] at hXder
  obtain ⟨D, hDsub, _, hDnull⟩ := exists_measurable_superset_of_null hXnull
  let A : Set T := Dᶜ
  have hAae : ∀ᵐ t ∂μ, t ∈ A := compl_mem_ae_iff.mpr hDnull
  have hAprop : ∀ s ∈ A, HasMalliavinDerivativeProcess ζ P (X s) (fun t => W t s) := by
    intro s hs
    by_contra hnot
    exact hs (hDsub hnot)
  let W' : T → T → Ω → ℝ := fun t s ω => if t ∈ B then W t s ω else 0
  let G' : T → Ω → ℝ := fun t ω => if t ∈ B then G t ω else 0
  let X' : T → Ω → ℝ := fun t ω => if t ∈ A then X t ω else 0
  have hWG : ∀ᵐ t ∂μ, W' t = W t ∧ G' t = G t := by
    filter_upwards [hBae] with t ht
    simp [W', G', ht]
  have hXeq : ∀ᵐ t ∂μ, X' t = X t := by
    filter_upwards [hAae] with t ht
    simp [X', ht]
  have hBaeTriple : ∀ᵐ p : (T × T) × Ω ∂((μ.prod μ).prod P), p.1.1 ∈ B := by
    have h1 : ∀ᵐ q : T × T ∂(μ.prod μ), q.1 ∈ B :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hBae
    exact (Measure.quasiMeasurePreserving_fst (μ := μ.prod μ) (ν := P)).ae h1
  have hW'_eq : (fun p : (T × T) × Ω => W' p.1.1 p.1.2 p.2) =ᵐ[((μ.prod μ).prod P)]
      (fun p : (T × T) × Ω => W p.1.1 p.1.2 p.2) := by
    filter_upwards [hBaeTriple] with p hp
    simp [W', hp]
  have hWrow_eq (s : T) :
      Function.uncurry (fun t ω => W' t s ω) =ᵐ[μ.prod P]
        Function.uncurry (fun t ω => W t s ω) := by
    have hBprod : ∀ᵐ p : T × Ω ∂(μ.prod P), p.1 ∈ B :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := P)).ae hBae
    filter_upwards [hBprod] with p hp
    simp [Function.uncurry, W', hp]
  have hderX : ∀ᵐ s ∂μ, HasMalliavinDerivativeProcess ζ P (X s) (fun t => W' t s) := by
    filter_upwards [hAae] with s hs
    exact CommutationTimes.hasMalliavinDerivativeProcess_congr (hAprop s hs) (hWrow_eq s).symm
  have hX_sobolev : MemMalliavinSobolevProcess ζ P X Y W' :=
    ⟨hX.1, hX.2.1.ae_eq hW'_eq.symm, hX.2.2.1.congr hW'_eq.symm, hderX⟩
  have hX'_eq : Function.uncurry X' =ᵐ[μ.prod P] Function.uncurry X := by
    have hAprod : ∀ᵐ p : T × Ω ∂(μ.prod P), p.1 ∈ A :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := P)).ae hAae
    filter_upwards [hAprod] with p hp
    simp [Function.uncurry, X', hp]
  have hX'_proc : IsLpProcessVersion ζ P X' Y :=
    isLpProcessVersion_congr_ae hX.1 hX'_eq.symm
  have hderX' : ∀ᵐ s ∂μ, HasMalliavinDerivativeProcess ζ P (X' s) (fun t => W' t s) := by
    filter_upwards [hderX, hAae] with s hd hs
    have hxs : X' s = X s := by
      funext ω
      simp [X', hs]
    obtain ⟨V, hVder, hVproc⟩ := hd
    exact ⟨V, by simpa [hxs] using hVder, hVproc⟩
  have hX'_sobolev : MemMalliavinSobolevProcess ζ P X' Y W' :=
    ⟨hX'_proc, hX.2.1.ae_eq hW'_eq.symm, hX.2.2.1.congr hW'_eq.symm, hderX'⟩
  have hW'_div : ∀ t, ∃ Y' : Ω → Lp ℝ 2 μ,
      IsLpProcessVersion ζ P (W' t) Y' ∧ HasDivergence ζ P Y' (G' t) := by
    intro t
    by_cases ht : t ∈ B
    · obtain ⟨Y', hY'proc, hY'div⟩ := hBprop t ht
      refine ⟨Y', ?_, ?_⟩
      · refine isLpProcessVersion_congr_ae hY'proc ?_
        filter_upwards with p
        simp [Function.uncurry, W', ht]
      · have hGt : G' t = G t := by simp [G', ht]
        simpa [hGt] using hY'div
    · refine ⟨0, ?_, ?_⟩
      · have hWzero : W' t = 0 := by
          funext s ω
          simp [W', ht]
        rw [hWzero]
        exact isLpProcessVersion_zero ζ P
      · have hGzero : G' t = 0 := by
          funext ω
          simp [G', ht]
        rw [hGzero]
        exact hasDivergence_zero ζ P
  have hW'_div_ae : ∀ᵐ t ∂μ, ∃ Y' : Ω → Lp ℝ 2 μ,
      IsLpProcessVersion ζ P (W' t) Y' ∧ HasDivergence ζ P Y' (G' t) :=
    Filter.Eventually.of_forall hW'_div
  have hG'_eq : Function.uncurry G' =ᵐ[μ.prod P] Function.uncurry G := by
    have hBprod : ∀ᵐ p : T × Ω ∂(μ.prod P), p.1 ∈ B :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := P)).ae hBae
    filter_upwards [hBprod] with p hp
    simp [Function.uncurry, G', hp]
  have hG'_mem : MemLp (Function.uncurry G') 2 (μ.prod P) := hG.ae_eq hG'_eq.symm
  have hcommX := hasMalliavinDerivativeProcess_divergence hζ hX_sobolev hW'_div_ae hG'_mem
  have hcommX' := hasMalliavinDerivativeProcess_divergence hζ hX'_sobolev hW'_div_ae hG'_mem
  refine ⟨W', G', hWG, hX_sobolev, hW'_div, hG'_mem, hcommX.1, ?_, hcommX.2⟩
  refine ⟨X', hXeq, hX'_sobolev, ?_, hcommX'.2⟩
  intro t
  by_cases htA : t ∈ A
  · have hder := hAprop t htA
    obtain ⟨V, hVder, -⟩ := hder
    simpa [X', htA] using hVder.1
  · have hzero : X' t = 0 := by
      funext ω
      simp [X', htA]
    rw [hzero]
    exact memGaussianLp_zero ζ 2 P

end

end Kallenberg.Internal.MalliavinCalculus
