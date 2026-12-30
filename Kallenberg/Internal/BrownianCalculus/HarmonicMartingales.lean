/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticCalculus.LocalMartingales
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral

/-! # Auxiliary results: harmonic functions of an isotropic local martingale

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.PlanarMaps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.BrownianCalculus

/-- Coordinate conversion preserves second-order continuous differentiability on the domain. -/
private lemma contDiffOn_comp_euclideanEquiv {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InnerProductSpace.HarmonicOnNhd f D) :
    ContDiffOn ℝ 2 (f ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm)
      ((EuclideanSpace.equiv (Fin d) ℝ).symm ⁻¹' D) := by
  exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.contDiffOn_comp_iff).2 hf.contDiffOn

/-- The version of a harmonic function vanishing outside its open domain is measurable. -/
private lemma measurable_indicator_of_harmonicOnNhd {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InnerProductSpace.HarmonicOnNhd f D) :
    Measurable (D.indicator f) := by
  classical
  exact hf.continuousOn.measurable_piecewise continuousOn_const hD.measurableSet

/-- Coordinate partial derivatives after the Euclidean coordinate equivalence are coordinates of the
gradient. -/
private lemma partialDeriv_comp_euclideanEquiv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    partialDeriv i (f ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm)
      ((EuclideanSpace.equiv (Fin d) ℝ) x) = gradient f x i := by
  rw [partialDeriv]
  erw [fderiv_comp _ hf (EuclideanSpace.equiv (Fin d) ℝ).symm.differentiableAt]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv,
    ContinuousLinearEquiv.coe_coe]
  change fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i
  rw [← toDual_gradient]
  change inner ℝ (gradient f x) (EuclideanSpace.single i 1) = gradient f x i
  rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.inner_basisFun_real]

/-- The squared norm of a gradient is the sum of the squared coordinate partial derivatives. -/
private lemma norm_sq_gradient_eq_sum_partialDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    ‖gradient f x‖ ^ 2 = ∑ i, (partialDeriv i (f ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm)
      ((EuclideanSpace.equiv (Fin d) ℝ) x)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (partialDeriv_comp_euclideanEquiv hf i).symm

/-- A repeated coordinate partial derivative is the diagonal evaluation of the second Fréchet
derivative. -/
private lemma second_partialDeriv_eq_iteratedFDeriv {d : ℕ} {F : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ}
    (hF : ContDiffAt ℝ 2 F y) (i : Fin d) :
    partialDeriv i (partialDeriv i F) y =
      iteratedFDeriv ℝ 2 F y ![Pi.single i 1, Pi.single i 1] := by
  simp only [partialDeriv, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show partialDeriv i F = (fun z ↦ fderiv ℝ F z (Pi.single i 1)) from rfl]
  have hc : DifferentiableAt ℝ (fderiv ℝ F) y :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu : DifferentiableAt ℝ (fun _ : Fin d → ℝ ↦ (Pi.single i (1 : ℝ) : Fin d → ℝ)) y :=
    differentiableAt_const _
  rw [fderiv_clm_apply hc hu]
  simp

/-- The second Fréchet derivative commutes with the Euclidean coordinate equivalence on diagonal
coordinate vectors. -/
private lemma iteratedFDeriv_two_comp_euclideanEquiv {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    (i : Fin d) :
    iteratedFDeriv ℝ 2 (f ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm)
      ((EuclideanSpace.equiv (Fin d) ℝ) x) ![Pi.single i 1, Pi.single i 1] =
    iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have heD : IsOpen (e.symm ⁻¹' D) := hD.preimage e.symm.continuous
  have hex : e x ∈ e.symm ⁻¹' D := by simpa [e] using hx
  rw [← iteratedFDerivWithin_of_isOpen 2 heD hex, ← iteratedFDerivWithin_of_isOpen 2 hD hx]
  have hcomp := e.symm.iteratedFDerivWithin_comp_right f hD.uniqueDiffOn hex 2
  have h := congrArg (fun L ↦ L ![Pi.single i 1, Pi.single i 1]) hcomp
  rw [e.symm_apply_apply] at h
  refine h.trans ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply congrArg (iteratedFDerivWithin ℝ 2 f D x)
  funext j
  fin_cases j <;> rfl

/-- The sum of repeated coordinate partial derivatives is the Laplacian on the open set where the
function is harmonic. -/
private lemma sum_second_partialDeriv_eq_laplacian {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InnerProductSpace.HarmonicOnNhd f D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∑ i, partialDeriv i (partialDeriv i (f ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm))
      ((EuclideanSpace.equiv (Fin d) ℝ) x) = Laplacian.laplacian f x := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hF : ContDiffAt ℝ 2 (f ∘ e.symm) (e x) := by
    exact (e.symm.contDiffAt_comp_iff).2 (hf x hx).1
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    (second_partialDeriv_eq_iteratedFDeriv hF i).trans (iteratedFDeriv_two_comp_euclideanEquiv hD hx i)

/-- Harmonicity makes the sum of repeated coordinate partial derivatives vanish. -/
private lemma sum_second_partialDeriv_eq_zero {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InnerProductSpace.HarmonicOnNhd f D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∑ i, partialDeriv i (partialDeriv i (f ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm))
      ((EuclideanSpace.equiv (Fin d) ℝ) x) = 0 := by
  rw [sum_second_partialDeriv_eq_laplacian hD hf hx]
  exact (hf x hx).2.eq_of_nhds

/-- The coordinate processes of a Euclidean-space-valued continuous local martingale are continuous
local martingales. -/
private lemma isContinuousLocalMartingale_coord {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (i : Fin d) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ M t ω i := by
  obtain ⟨τ, hτ, hmart⟩ := hM.toIsLocalMartingale.exists_localizing
  have hLM : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω i := by
    refine ⟨fun t ↦ (EuclideanSpace.proj i).continuous.comp_stronglyMeasurable (hM.stronglyAdapted t), τ, hτ, ?_⟩
    intro n
    let f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ stoppedProcess M (τ n) t ω - M 0 ω
    refine ⟨fun t ↦ (EuclideanSpace.proj i).continuous.comp_stronglyMeasurable ((hmart n).stronglyAdapted t), ?_⟩
    intro s t hst
    have hf_int : Integrable (f t) P := (hmart n).integrable t
    have hcomp := ContinuousLinearMap.comp_condExp_comm (μ := P) (m := 𝓕 s) (f := f t)
      hf_int (EuclideanSpace.proj i)
    have hcomp' : (fun ω ↦ (P[f t | 𝓕 s] ω) i) =ᵐ[P] (P[fun ω ↦ (f t ω) i | 𝓕 s]) := by
      filter_upwards [hcomp] with ω hω
      simpa [Function.comp_def, EuclideanSpace.coe_proj] using hω
    have hcoord : (fun ω ↦ (P[f t | 𝓕 s] ω) i) =ᵐ[P] (fun ω ↦ (f s ω) i) := by
      filter_upwards [(hmart n).condExp_ae_eq hst] with ω hω
      rw [hω]
    have hres : (P[fun ω ↦ (f t ω) i | 𝓕 s]) =ᵐ[P] (fun ω ↦ (f s ω) i) :=
      hcomp'.symm.trans hcoord
    have hstp : ∀ u : ℝ≥0, stoppedProcess (fun t ω ↦ M t ω i) (τ n) u =
        fun ω ↦ (stoppedProcess M (τ n) u ω) i := fun u ↦ by
      simpa only [EuclideanSpace.coe_proj] using
        congrFun (stoppedProcess_comp (f := EuclideanSpace.proj i) (u := M) (τ := τ n)) u
    simpa [f, hstp] using hres
  exact ⟨hLM, by
    filter_upwards [hM.continuous] with ω hω
    exact (EuclideanSpace.proj i).continuous.comp hω⟩

/-- A continuous local martingale is a continuous semimartingale. -/
private lemma isContinuousSemimartingale_of_continuousLocalMartingale {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    IsContinuousSemimartingale 𝓕 P M :=
  ⟨M, fun _ _ ↦ (0 : ℝ), isContinuousSemimartingaleDecomposition_self hM⟩

section FinsetAlgebra

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A finite sum of continuous local martingales is a continuous local martingale. -/
private lemma isContinuousLocalMartingale_finset_sum (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} (S : Finset ι)
    {J : ι → ℝ≥0 → Ω → ℝ} (hJ : ∀ i ∈ S, IsContinuousLocalMartingale 𝓕 P (J i)) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ ∑ i ∈ S, J i t ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have h : (fun t ω ↦ ∑ i ∈ (∅ : Finset ι), J i t ω) = fun _ _ ↦ (0 : ℝ) := by
        funext t ω
        simp
      rw [h]
      exact (Kallenberg.Internal.StochasticCalculus.isCovariation_const
        (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ (0 : ℝ)) measurable_const).1
  | @insert a s ha ih =>
      have hsum := ih fun i hi ↦ hJ i (Finset.mem_insert_of_mem hi)
      have ha' := hJ a (Finset.mem_insert_self a s)
      have hcomb := Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕 ha' hsum
      simpa [Finset.sum_insert ha] using hcomb

/-- A finite sum of covariations of continuous local martingales with a fixed continuous local
martingale is a covariation of the sum. -/
private lemma isCovariation_finset_sum_right (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} (S : Finset ι)
    {M : ι → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ} {C : ι → ℝ≥0 → Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hM : ∀ i ∈ S, IsContinuousLocalMartingale 𝓕 P (M i))
    (hC : ∀ i ∈ S, IsCovariation 𝓕 P (M i) N (C i)) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ ∑ i ∈ S, M i t ω) ∧
      IsCovariation 𝓕 P (fun t ω ↦ ∑ i ∈ S, M i t ω) N (fun t ω ↦ ∑ i ∈ S, C i t ω) := by
  classical
  revert hM hC
  refine Finset.induction_on S ?base ?step
  · intro hM hC
    obtain ⟨hzeroM, -, hzeroC⟩ := Kallenberg.Internal.StochasticCalculus.isCovariation_const
      (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
    refine ⟨?_, ?_⟩
    · refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 hzeroM (.of_forall fun t ω ↦ ?_)
      simp
    · refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 (hzeroC N hN) (.of_forall fun t ω ↦ ?_)
        (Indistinguishable.refl P N) (.of_forall fun t ω ↦ ?_)
      · simp
      · simp
  · intro i s hi ih hM hC
    obtain ⟨hML, hCL⟩ := ih (fun j hj ↦ hM j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hC j (Finset.mem_insert_of_mem hj))
    have hMi := hM i (Finset.mem_insert_self i s)
    have hCi := hC i (Finset.mem_insert_self i s)
    have hsumM : IsContinuousLocalMartingale 𝓕 P
        (fun t ω ↦ 1 * (∑ j ∈ s, M j t ω) + M i t ω) := by
      have h := Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕
        (Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.const_mul hML 1) hMi
      simpa only [one_mul] using h
    have hsumC : IsCovariation 𝓕 P
        (fun t ω ↦ 1 * (∑ j ∈ s, M j t ω) + 1 * M i t ω) N
        (fun t ω ↦ 1 * (∑ j ∈ s, C j t ω) + 1 * C i t ω) :=
      Kallenberg.Internal.StochasticCalculus.isCovariation_linear h𝓕 hML hMi hN hCL hCi 1 1
    have hsumM' : IsContinuousLocalMartingale 𝓕 P
        (fun t ω ↦ 1 * (∑ j ∈ s, M j t ω) + 1 * M i t ω) := by
      simpa only [one_mul] using hsumM
    refine ⟨?_, ?_⟩
    · refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 hsumM' (.of_forall fun t ω ↦ ?_)
      simp only [Finset.sum_insert hi, one_mul]
      exact add_comm _ _
    · refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hsumC (.of_forall fun t ω ↦ ?_)
        (Indistinguishable.refl P N) (.of_forall fun t ω ↦ ?_)
      · simp only [Finset.sum_insert hi, one_mul]
        exact add_comm _ _
      · simp only [Finset.sum_insert hi, one_mul]
        exact add_comm _ _

end FinsetAlgebra

/-- The finite-variation integral is linear in a finite sum of integrands. -/
private lemma finiteVariationIntegral_finset_sum {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ι : Type*} (S : Finset ι) {A : ℝ≥0 → Ω → ℝ} {V : ι → ℝ≥0 → Ω → ℝ}
    (hA : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ)
    (hAc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω)
    (hVmeas : ∀ i ∈ S, ∀ ω, Measurable fun s ↦ V i s ω)
    (hVfin : ∀ i ∈ S, ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Set.Ioc 0 t, ‖V i s ω‖ₑ
      ∂pathVariationMeasure (fun s ↦ A s ω) < ∞) :
    ∀ᵐ ω ∂P, ∀ t, finiteVariationIntegral (fun s ω ↦ ∑ i ∈ S, V i s ω) A t ω =
      ∑ i ∈ S, finiteVariationIntegral (V i) A t ω := by
  have hVall : ∀ᵐ ω ∂P, ∀ i ∈ S, ∀ t, ∫⁻ s in Set.Ioc 0 t, ‖V i s ω‖ₑ
      ∂pathVariationMeasure (fun s ↦ A s ω) < ∞ :=
    (Finset.eventually_all S).2 fun i hi ↦ hVfin i hi
  filter_upwards [hA, hAc, hVall] with ω hAω hAcω hVω t
  simp only [finiteVariationIntegral]
  rw [Kallenberg.Internal.StochasticCalculus.pathIntegral_finset_sum S hAω hAcω]
  intro i hi
  exact Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top (hVmeas i hi ω) (hVω i hi t)

/-- The indicator of a continuous function on an open set is measurable. -/
private lemma measurable_indicator_of_continuousOn {d : ℕ} {D' : Set (Fin d → ℝ)} (hD' : IsOpen D')
    {g : (Fin d → ℝ) → ℝ} (hg : ContinuousOn g D') :
    Measurable (D'.indicator g) := by
  classical
  exact hg.measurable_piecewise continuousOn_const hD'.measurableSet

/-- A measurable function composed with an adapted process is adapted. -/
private lemma adapted_comp_measurable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ} (hX : Adapted 𝓕 X) {g : (Fin d → ℝ) → ℝ}
    (hg : Measurable g) :
    Adapted 𝓕 fun t ω ↦ g (X t ω) := fun t ↦ hg.comp (hX t)

/-- If a path stays in an open set, the indicator of a function continuous on the set is continuous
along the path. -/
private lemma ae_continuous_indicator_comp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {D' : Set (Fin d → ℝ)} (hD' : IsOpen D') {g : (Fin d → ℝ) → ℝ} (hg : ContinuousOn g D')
    {X : ℝ≥0 → Ω → Fin d → ℝ} (hXcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hXD : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ D') :
    ∀ᵐ ω ∂P, Continuous fun t ↦ D'.indicator g (X t ω) := by
  filter_upwards [hXcont, hXD] with ω hcont hmem
  rw [continuous_iff_continuousAt]
  intro t0
  have hx : X t0 ω ∈ D' := hmem t0
  have hg_at : ContinuousAt g (X t0 ω) :=
    hg.continuousAt (hD'.mem_nhds hx)
  have hg_comp : ContinuousAt (fun t ↦ g (X t ω)) t0 :=
    hg_at.comp (f := fun t ↦ X t ω) (x := t0) hcont.continuousAt
  have hev : (fun t ↦ D'.indicator g (X t ω)) =ᶠ[𝓝 t0] (fun t ↦ g (X t ω)) := by
    filter_upwards [hcont.continuousAt.eventually (hD'.mem_nhds hx)] with t ht
    exact Set.indicator_of_mem ht g
  exact hg_comp.congr_of_eventuallyEq hev

/-- Coordinate partial derivatives of a function that is `C²` on an open set are continuous there.
-/
private lemma continuousOn_partialDeriv_of_contDiffOn {d : ℕ} {D' : Set (Fin d → ℝ)} (hD' : IsOpen D')
    {F : (Fin d → ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F D') (i : Fin d) :
    ContinuousOn (partialDeriv i F) D' := by
  have hfd : ContinuousOn (fderiv ℝ F) D' :=
    hF.continuousOn_fderiv_of_isOpen hD' (by norm_num)
  change ContinuousOn (fun y ↦ fderiv ℝ F y (Pi.single i 1)) D'
  exact (continuousOn_clm_apply.mp hfd) (Pi.single i 1)

/-- Coordinate partial derivatives of a function that is `C²` on an open set are `C¹` there. -/
private lemma contDiffOn_partialDeriv_of_contDiffOn {d : ℕ} {D' : Set (Fin d → ℝ)} (hD' : IsOpen D')
    {F : (Fin d → ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F D') (i : Fin d) :
    ContDiffOn ℝ 1 (partialDeriv i F) D' := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ F) D' :=
    hF.fderiv_of_isOpen hD' (by norm_num)
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn hfd
  change ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ F y (Pi.single i 1)) D'
  simpa [Function.comp_def] using hcomp

/-- Mixed second coordinate partial derivatives of a function that is `C²` on an open set are
continuous there. -/
private lemma continuousOn_second_partialDeriv_of_contDiffOn {d : ℕ} {D' : Set (Fin d → ℝ)}
    (hD' : IsOpen D') {F : (Fin d → ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F D') (i j : Fin d) :
    ContinuousOn (partialDeriv i (partialDeriv j F)) D' := by
  have hpd : ContDiffOn ℝ 1 (partialDeriv j F) D' :=
    contDiffOn_partialDeriv_of_contDiffOn hD' hF j
  have hfd : ContinuousOn (fderiv ℝ (partialDeriv j F)) D' :=
    hpd.continuousOn_fderiv_of_isOpen hD' (by norm_num)
  change ContinuousOn (fun y ↦ fderiv ℝ (partialDeriv j F) y (Pi.single i 1)) D'
  exact (continuousOn_clm_apply.mp hfd) (Pi.single i 1)

/-- The finite-variation integral of the zero integrand vanishes. -/
private lemma finiteVariationIntegral_zero_integrand {Ω : Type*}
    {C : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ω : Ω) :
    finiteVariationIntegral (fun _ _ ↦ (0 : ℝ)) C t ω = 0 := by
  simp [finiteVariationIntegral, pathIntegral]

/-- The second-order term in Itô's formula vanishes for a harmonic function and an isotropic local
martingale. -/
private lemma second_term_eq_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} (hd : 0 < d)
    {X : ℝ≥0 → Ω → Fin d → ℝ} (hXad : Adapted 𝓕 X)
    (hXcm : ∀ i, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ X t ω i)
    {C : ℝ≥0 → Ω → ℝ}
    (hCcov : ∀ i, IsCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω i) C)
    {Cfrac : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hCfrac_cov : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (Cfrac i j))
    (hCfrac_diag : ∀ i, Cfrac i i = C)
    (hCfrac_ne : ∀ i j, i ≠ j → Cfrac i j = fun _ _ ↦ (0 : ℝ))
    {D' : Set (Fin d → ℝ)} (hD' : IsOpen D') {F : (Fin d → ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F D')
    (hXD : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ D')
    (hLap : ∀ᵐ ω ∂P, ∀ s, ∑ i, partialDeriv i (partialDeriv i F) (X s ω) = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∑ i, ∑ j, finiteVariationIntegral
        (fun s ω ↦ partialDeriv i (partialDeriv j F) (X s ω))
        (fun s ω ↦ Cfrac i j (min s t) ω) t ω) = 0 := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  have hAPath : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun s ↦ C s ω) Set.univ :=
    (hCcov i₀).hasLocallyFiniteVariation
  have hAcont : ∀ᵐ ω ∂P, Continuous fun s ↦ C s ω := (hCcov i₀).continuous
  have hArc : ∀ᵐ ω ∂P, IsRightContinuous fun s ↦ C s ω :=
    hAcont.mono fun ω hω ↦ hω.isRightContinuous
  let V2 : Fin d → Fin d → ℝ≥0 → Ω → ℝ :=
    fun i j s ω ↦ partialDeriv i (partialDeriv j F) (X s ω)
  -- Continuity versions of the diagonal second partial derivatives.
  have hUex (i : Fin d) :
      ∃ U : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 U ∧ (∀ ω, Continuous fun t ↦ U t ω) ∧
        Indistinguishable P (fun t ω ↦ D'.indicator (partialDeriv i (partialDeriv i F)) (X t ω)) U := by
    have hg_cont : ContinuousOn (partialDeriv i (partialDeriv i F)) D' :=
      continuousOn_second_partialDeriv_of_contDiffOn hD' hF i i
    have hg_meas : Measurable (D'.indicator (partialDeriv i (partialDeriv i F))) :=
      measurable_indicator_of_continuousOn hD' hg_cont
    have hUad : Adapted 𝓕 (fun t ω ↦ D'.indicator (partialDeriv i (partialDeriv i F)) (X t ω)) :=
      adapted_comp_measurable hXad hg_meas
    have hUcont : ∀ᵐ ω ∂P, Continuous fun t ↦
        D'.indicator (partialDeriv i (partialDeriv i F)) (X t ω) := by
      have hXcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
        have hcoord := ae_all_iff.2 fun i : Fin d ↦ (hXcm i).continuous
        filter_upwards [hcoord] with ω hω
        exact continuous_pi fun i ↦ hω i
      exact ae_continuous_indicator_comp hD' hg_cont hXcont hXD
    exact Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable h𝓕 hUad.stronglyAdapted hUcont
  let U' : Fin d → ℝ≥0 → Ω → ℝ := fun i ↦ Classical.choose (hUex i)
  have hU'_spec (i : Fin d) := Classical.choose_spec (hUex i)
  have hU'_strong (i : Fin d) : StronglyAdapted 𝓕 (U' i) := (hU'_spec i).1
  have hU'_cont (i : Fin d) : ∀ ω, Continuous fun t ↦ U' i t ω := (hU'_spec i).2.1
  have hU'_ind (i : Fin d) : Indistinguishable P
      (fun t ω ↦ D'.indicator (partialDeriv i (partialDeriv i F)) (X t ω)) (U' i) :=
    (hU'_spec i).2.2
  have hU'_eq (i : Fin d) : ∀ᵐ ω ∂P, ∀ s, U' i s ω = V2 i i s ω := by
    filter_upwards [hU'_ind i, hXD] with ω hω hmem s
    have h1 : U' i s ω = D'.indicator (partialDeriv i (partialDeriv i F)) (X s ω) := (hω s).symm
    have h2 : D'.indicator (partialDeriv i (partialDeriv i F)) (X s ω) =
        partialDeriv i (partialDeriv i F) (X s ω) := Set.indicator_of_mem (hmem s) _
    exact h1.trans h2
  -- Integrability of the continuous versions against `C`.
  have hU_mint (i : Fin d) : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ X t ω i) (U' i) :=
    Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 (hXcm i)
      ((hU'_strong i).isStronglyProgressive_of_continuous (hU'_cont i))
      (.of_forall fun ω t ↦ Kallenberg.Internal.StochasticCalculus.exists_abs_le_of_continuous (hU'_cont i ω) t)
  have hU_var (i : Fin d) : IsVariationIntegrand 𝓕 P C (U' i) :=
    isVariationIntegrand_covariation h𝓕 (hXcm i) (hXcm i) (hU_mint i) (hCcov i)
  have hfin_sum : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∑ i, finiteVariationIntegral (U' i) C t ω) =
        finiteVariationIntegral (fun s ω ↦ ∑ i, U' i s ω) C t ω := by
    have h := finiteVariationIntegral_finset_sum (P := P) (S := (Finset.univ : Finset (Fin d)))
      (A := C) (V := U') hAPath hArc
      (fun i _ ω => (hU'_cont i ω).measurable)
      (fun i _ => (hU_var i).lt_top)
    filter_upwards [h] with ω hω t
    exact (hω t).symm
  -- Stopping the covariation at `t` does not change the integral on `(0, t]`.
  have hstop_ij (i j : Fin d) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      finiteVariationIntegral (V2 i j) (fun s ω ↦ Cfrac i j (min s t) ω) t ω =
        finiteVariationIntegral (V2 i j) (Cfrac i j) t ω := by
    filter_upwards [(hCfrac_cov i j).hasLocallyFiniteVariation,
      (hCfrac_cov i j).continuous] with ω hvar hcont t
    simp only [finiteVariationIntegral]
    rw [Kallenberg.Internal.StochasticCalculus.pathIntegral_stop hvar hcont.isRightContinuous _ t t, min_self]
  have hstop_all : ∀ᵐ ω ∂P, ∀ i j : Fin d, ∀ t : ℝ≥0,
      finiteVariationIntegral (V2 i j) (fun s ω ↦ Cfrac i j (min s t) ω) t ω =
        finiteVariationIntegral (V2 i j) (Cfrac i j) t ω := by
    have h := (Finset.eventually_all (Finset.univ : Finset (Fin d))).2 fun i _ ↦
      (Finset.eventually_all (Finset.univ : Finset (Fin d))).2 fun j _ ↦ hstop_ij i j
    simpa using h
  have hU_eq_all : ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ s, U' i s ω = V2 i i s ω := by
    have h := (Finset.eventually_all (Finset.univ : Finset (Fin d))).2 fun i _ ↦ hU'_eq i
    simpa using h
  filter_upwards [hstop_all, hU_eq_all, hfin_sum, hLap] with ω hstop hUeq hsumfin hlap t
  calc
    (∑ i, ∑ j, finiteVariationIntegral (V2 i j)
        (fun s ω ↦ Cfrac i j (min s t) ω) t ω)
        = ∑ i, ∑ j, finiteVariationIntegral (V2 i j) (Cfrac i j) t ω := by
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hstop i j t
    _ = ∑ i, finiteVariationIntegral (V2 i i) C t ω := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i (f := fun j ↦ finiteVariationIntegral (V2 i j) (Cfrac i j) t ω)]
          · rw [hCfrac_diag i]
          · intro j _ hji
            have hne : i ≠ j := fun h ↦ hji h.symm
            rw [hCfrac_ne i j hne]
            exact Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_zero_right (V2 i j) t ω
          · intro hi
            exact (hi (Finset.mem_univ i)).elim
    _ = ∑ i, finiteVariationIntegral (U' i) C t ω := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [finiteVariationIntegral]
          exact Kallenberg.Internal.StochasticCalculus.pathIntegral_congr (x := fun s ↦ C s ω)
            (v := fun s ↦ V2 i i s ω) (w := fun s ↦ U' i s ω) (t := t)
            (fun s _ _ ↦ (hUeq i s).symm)
    _ = finiteVariationIntegral (fun s ω ↦ ∑ i, U' i s ω) C t ω := hsumfin t
    _ = finiteVariationIntegral (fun _ _ ↦ (0 : ℝ)) C t ω := by
          simp only [finiteVariationIntegral]
          refine Kallenberg.Internal.StochasticCalculus.pathIntegral_congr (x := fun s ↦ C s ω)
            (v := fun s ↦ ∑ i, U' i s ω) (w := fun _ ↦ (0 : ℝ)) (t := t) ?_
          intro s _ _
          calc
            ∑ i, U' i s ω = ∑ i, V2 i i s ω := Finset.sum_congr rfl fun i _ ↦ hUeq i s
            _ = 0 := by simpa [V2] using hlap s
    _ = 0 := finiteVariationIntegral_zero_integrand t ω

/-- The zero-dimensional case of the harmonic composition covariation formula. -/
private lemma isCovariation_comp_of_harmonicOnNhd_dim_zero {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 0)}
    {C : ℝ≥0 → Ω → ℝ} (hM : IsIsotropicWithRate 𝓕 P M C)
    {D : Set (EuclideanSpace ℝ (Fin 0))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin 0) → ℝ} (hf : InnerProductSpace.HarmonicOnNhd f D)
    (hMD : ∀ᵐ ω ∂P, ∀ t, M t ω ∈ D) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ f (M t ω)) ∧
      IsCovariation 𝓕 P (fun t ω ↦ f (M t ω)) (fun t ω ↦ f (M t ω))
        (finiteVariationIntegral (fun t ω ↦ ‖gradient f (M t ω)‖ ^ 2) C) := by
  have hgD_meas : Measurable (D.indicator f) := measurable_indicator_of_harmonicOnNhd hD hf
  have hM0_meas : Measurable[𝓕 0] (fun ω ↦ M 0 ω) :=
    hM.isContinuousLocalMartingale.toIsLocalMartingale.stronglyAdapted.adapted 0
  have hY0_meas : Measurable[𝓕 0] (fun ω ↦ D.indicator f (M 0 ω)) :=
    hgD_meas.comp hM0_meas
  obtain ⟨hY0_cm, hY0_cov, -⟩ := Kallenberg.Internal.StochasticCalculus.isCovariation_const
    (P := P) (𝓕 := 𝓕) (ξ := fun ω ↦ D.indicator f (M 0 ω)) hY0_meas
  have hMt : ∀ t ω, M t ω = M 0 ω := fun t ω => Subsingleton.elim (M t ω) (M 0 ω)
  have hind : Indistinguishable P (fun t ω ↦ f (M t ω)) (fun _ ω ↦ D.indicator f (M 0 ω)) := by
    filter_upwards [hMD] with ω hω t
    rw [hMt t ω]
    exact (Set.indicator_of_mem (hω 0) f).symm
  have hcm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ f (M t ω)) :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 hY0_cm hind.symm
  have hgrad_zero : ∀ t ω, ‖gradient f (M t ω)‖ ^ 2 = 0 := by
    intro t ω
    have h0 : gradient f (M t ω) = 0 := Subsingleton.elim _ _
    simp [h0]
  have hR_zero : Indistinguishable P
      (finiteVariationIntegral (fun t ω ↦ ‖gradient f (M t ω)‖ ^ 2) C)
      (fun _ _ ↦ (0 : ℝ)) := by
    filter_upwards with ω t
    have hEq : finiteVariationIntegral (fun t ω ↦ ‖gradient f (M t ω)‖ ^ 2) C t ω =
        finiteVariationIntegral (fun _ _ ↦ (0 : ℝ)) C t ω := by
      simp only [finiteVariationIntegral]
      exact Kallenberg.Internal.StochasticCalculus.pathIntegral_congr (x := fun s ↦ C s ω)
        (v := fun s ↦ ‖gradient f (M s ω)‖ ^ 2) (w := fun _ ↦ (0 : ℝ)) (t := t)
        (fun s _ _ => hgrad_zero s ω)
    rw [hEq, finiteVariationIntegral_zero_integrand]
  have hcov : IsCovariation 𝓕 P (fun t ω ↦ f (M t ω)) (fun t ω ↦ f (M t ω))
      (finiteVariationIntegral (fun t ω ↦ ‖gradient f (M t ω)‖ ^ 2) C) :=
    Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hY0_cov
      hind.symm hind.symm hR_zero.symm
  exact ⟨hcm, hcov⟩

/-- The positive-dimensional case of the harmonic composition covariation formula. -/
private lemma isCovariation_comp_of_harmonicOnNhd_dim_pos {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} (hd : 0 < d)
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {C : ℝ≥0 → Ω → ℝ} (hM : IsIsotropicWithRate 𝓕 P M C)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InnerProductSpace.HarmonicOnNhd f D)
    (hMD : ∀ᵐ ω ∂P, ∀ t, M t ω ∈ D) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ f (M t ω)) ∧
      IsCovariation 𝓕 P (fun t ω ↦ f (M t ω)) (fun t ω ↦ f (M t ω))
        (finiteVariationIntegral (fun t ω ↦ ‖gradient f (M t ω)‖ ^ 2) C) := by
  classical
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let X : ℝ≥0 → Ω → Fin d → ℝ := fun t ω ↦ e (M t ω)
  let D' : Set (Fin d → ℝ) := e.symm ⁻¹' D
  let F : (Fin d → ℝ) → ℝ := fun y ↦ f (e.symm y)
  have hD' : IsOpen D' := hD.preimage e.symm.continuous
  have hF : ContDiffOn ℝ 2 F D' := contDiffOn_comp_euclideanEquiv hf
  have hXad : Adapted 𝓕 X := by
    intro t
    exact e.continuous.measurable.comp
      (hM.isContinuousLocalMartingale.toIsLocalMartingale.stronglyAdapted.adapted t)
  have hXcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
    filter_upwards [hM.isContinuousLocalMartingale.continuous] with ω hω
    exact e.continuous.comp hω
  have hXMD : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ D' := by
    filter_upwards [hMD] with ω hω t
    change e.symm (e (M t ω)) ∈ D
    rw [e.symm_apply_apply]
    exact hω t
  have hζ : ∀ᵐ ω ∂P, firstExitTime X D' ω = ⊤ := by
    filter_upwards [hXMD] with ω hω
    exact Kallenberg.Internal.StochasticCalculus.firstExitTime_eq_top_of_forall_mem hω
  have hXMcoord : ∀ t ω (i : Fin d), X t ω i = M t ω i := by
    intro t ω i
    simp [X, e]
  have hXcm (i : Fin d) : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ X t ω i := by
    have hMi := isContinuousLocalMartingale_coord hM.isContinuousLocalMartingale i
    refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 hMi
      (.of_forall fun ω t ↦ ?_)
    exact (hXMcoord t ω i).symm
  let Cfrac : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j ↦ if i = j then C else fun _ _ ↦ 0
  have hCfrac_diag : ∀ i : Fin d, Cfrac i i = C := by
    intro i
    funext t ω
    simp [Cfrac]
  have hCfrac_ne : ∀ i j : Fin d, i ≠ j → Cfrac i j = fun _ _ ↦ (0 : ℝ) := by
    intro i j hij
    funext t ω
    simp [Cfrac, hij]
  have hC_self (i : Fin d) :
      IsCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω i) C := by
    refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 (hM.isCovariation_self i)
      (.of_forall fun ω t ↦ (hXMcoord t ω i).symm)
      (.of_forall fun ω t ↦ (hXMcoord t ω i).symm) (Indistinguishable.refl P C)
  have hCfrac_cov (i j : Fin d) :
      IsCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (Cfrac i j) := by
    by_cases hij : i = j
    · subst hij
      refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 (hC_self i)
        (Indistinguishable.refl P _) (Indistinguishable.refl P _) (.of_forall fun ω t ↦ ?_)
      simp [Cfrac]
    · refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 (hM.isCovariation_of_ne i j hij)
        (.of_forall fun ω t ↦ (hXMcoord t ω i).symm)
        (.of_forall fun ω t ↦ (hXMcoord t ω j).symm) (.of_forall fun ω t ↦ ?_)
      simp [Cfrac, hij]
  -- Continuous versions of the indicator first derivatives and their stochastic integrals.
  have hVex (i : Fin d) :
      ∃ W : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 W ∧ (∀ ω, Continuous fun t ↦ W t ω) ∧
        Indistinguishable P (fun t ω ↦ D'.indicator (partialDeriv i F) (X t ω)) W := by
    have hg_cont : ContinuousOn (partialDeriv i F) D' :=
      continuousOn_partialDeriv_of_contDiffOn hD' hF i
    have hg_meas : Measurable (D'.indicator (partialDeriv i F)) :=
      measurable_indicator_of_continuousOn hD' hg_cont
    have hVad : Adapted 𝓕 (fun t ω ↦ D'.indicator (partialDeriv i F) (X t ω)) :=
      adapted_comp_measurable hXad hg_meas
    have hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ D'.indicator (partialDeriv i F) (X t ω) :=
      ae_continuous_indicator_comp hD' hg_cont hXcont hXMD
    exact Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable h𝓕 hVad.stronglyAdapted hVc
  let V' : Fin d → ℝ≥0 → Ω → ℝ := fun i ↦ Classical.choose (hVex i)
  have hV'_spec (i : Fin d) := Classical.choose_spec (hVex i)
  have hV'_strong (i : Fin d) : StronglyAdapted 𝓕 (V' i) := (hV'_spec i).1
  have hV'_cont (i : Fin d) : ∀ ω, Continuous fun t ↦ V' i t ω := (hV'_spec i).2.1
  have hV'_ind (i : Fin d) :
      Indistinguishable P (fun t ω ↦ D'.indicator (partialDeriv i F) (X t ω)) (V' i) :=
    (hV'_spec i).2.2
  have hV'_prog (i : Fin d) : IsStronglyProgressive 𝓕 (V' i) :=
    (hV'_strong i).isStronglyProgressive_of_continuous (hV'_cont i)
  have hV'_mint (i : Fin d) : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ X t ω i) (V' i) :=
    Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 (hXcm i) (hV'_prog i)
      (.of_forall fun ω t ↦
        Kallenberg.Internal.StochasticCalculus.exists_abs_le_of_continuous (hV'_cont i ω) t)
  have hIex (i : Fin d) :
      ∃ J : ℝ≥0 → Ω → ℝ, IsStochasticIntegral 𝓕 P (fun t ω ↦ X t ω i) (V' i) J ∧
        ∀ ω, (Continuous fun t ↦ J t ω) ∧ J 0 ω = 0 :=
    exists_isStochasticIntegral h𝓕 (hXcm i) (hV'_mint i)
  let J : Fin d → ℝ≥0 → Ω → ℝ := fun i ↦ Classical.choose (hIex i)
  have hI_spec (i : Fin d) := Classical.choose_spec (hIex i)
  have hI_stoch (i : Fin d) : IsStochasticIntegral 𝓕 P (fun t ω ↦ X t ω i) (V' i) (J i) :=
    (hI_spec i).1
  have hI_cm (i : Fin d) : IsContinuousLocalMartingale 𝓕 P (J i) :=
    (hI_stoch i).isContinuousLocalMartingale
  have hV'_eq_deriv (i : Fin d) : ∀ᵐ ω ∂P, ∀ s, V' i s ω = partialDeriv i F (X s ω) := by
    filter_upwards [hV'_ind i, hXMD] with ω hω hmem s
    rw [← hω s]
    exact Set.indicator_of_mem (hmem s) (partialDeriv i F)
  have hSM_stoch (i : Fin d) :
      IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X t ω i) (V' i) (J i) :=
    ((isSemimartingaleIntegral_special_cases (P := P) (𝓕 := 𝓕) h𝓕 (V := V' i) (Y := J i)).1
      (fun t ω ↦ X t ω i) (hXcm i) (hV'_mint i)).mpr (hI_stoch i)
  have hSM_deriv (i : Fin d) : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X t ω i)
      (fun t ω ↦ partialDeriv i F (X t ω)) (J i) :=
    Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.congr_integrand_ae_all
      (hSM_stoch i) (hV'_eq_deriv i)
  have hSM_before (i : Fin d) : IsSemimartingaleIntegralBefore 𝓕 P (firstExitTime X D')
      (fun t ω ↦ X t ω i) (fun t ω ↦ partialDeriv i F (X t ω)) (J i) :=
    Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.before_of_ae_eq_top h𝓕 hζ (hSM_deriv i)
  have hCbefore (i j : Fin d) : IsSemimartingaleCovariationBefore 𝓕 P (firstExitTime X D')
      (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (Cfrac i j) := by
    have hSMcov : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i)
        (fun t ω ↦ X t ω j) (Cfrac i j) :=
      (Kallenberg.Internal.StochasticCalculus.isSemimartingaleCovariation_iff h𝓕
        (isContinuousSemimartingaleDecomposition_self (hXcm i))
        (isContinuousSemimartingaleDecomposition_self (hXcm j)) (Cfrac i j)).mpr
        (hCfrac_cov i j)
    exact Kallenberg.Internal.StochasticCalculus.IsSemimartingaleCovariation.before_of_ae_eq_top h𝓕 hζ hSMcov
  have hann : IsAnnouncedBy 𝓕 P (firstExitTime X D') (approachTime X D') :=
    isAnnouncedBy_firstExitTime (X := X) (D := D') h𝓕 hXad hXcont hD'
  have hX_before (i : Fin d) : IsContinuousSemimartingaleBefore 𝓕 P (firstExitTime X D')
      (fun t ω ↦ X t ω i) := by
    refine ⟨approachTime X D', hann, fun n ↦ ?_⟩
    have hstop := Kallenberg.Internal.StochasticCalculus.isContinuousLocalMartingale_stoppedProcess h𝓕
      (hXcm i) (hann.isStoppingTime n)
    exact isContinuousSemimartingale_of_continuousLocalMartingale hstop
  have hIto := local_ito_formula (X := X) (D := D') h𝓕 hD' hX_before hF
  have hIto_eq := hIto.2.2 J Cfrac (fun i ↦ hSM_before i) (fun i j ↦ hCbefore i j)
  have hLap : ∀ᵐ ω ∂P, ∀ s, ∑ i, partialDeriv i (partialDeriv i F) (X s ω) = 0 := by
    filter_upwards [hMD] with ω hω s
    have h := sum_second_partialDeriv_eq_zero hD hf (hω s)
    simpa only [F, X, Function.comp_def] using h
  have hsec_zero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∑ i, ∑ j, finiteVariationIntegral
        (fun s ω ↦ partialDeriv i (partialDeriv j F) (X s ω))
        (fun s ω ↦ Cfrac i j (min s t) ω) t ω) = 0 :=
    second_term_eq_zero h𝓕 hd hXad hXcm hC_self hCfrac_cov hCfrac_diag hCfrac_ne hD' hF hXMD hLap
  -- The measurable version of `f (M)` and its Itô representation.
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ D.indicator f (M t ω)
  let S : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i, J i t ω
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ S t ω + Y 0 ω
  have hYZ : Indistinguishable P Y Z := by
    filter_upwards [hIto_eq, hζ, hsec_zero, hMD] with ω hito htop hsec hmem t
    have hlt : (t : WithTop ℝ≥0) < firstExitTime X D' ω := by
      rw [htop]
      exact WithTop.coe_lt_top t
    have hito_t := hito t hlt
    have hsec_t := hsec t
    rw [hsec_t, mul_zero, add_zero] at hito_t
    have hFt : F (X t ω) = f (M t ω) := by
      simp only [F, X]
      rw [e.symm_apply_apply]
    have hF0 : F (X 0 ω) = f (M 0 ω) := by
      simp only [F, X]
      rw [e.symm_apply_apply]
    have hYt : Y t ω = f (M t ω) := Set.indicator_of_mem (hmem t) f
    have hY0 : Y 0 ω = f (M 0 ω) := Set.indicator_of_mem (hmem 0) f
    calc
      Y t ω = f (M t ω) := hYt
      _ = F (X t ω) := hFt.symm
      _ = F (X 0 ω) + ∑ i, J i t ω := hito_t
      _ = f (M 0 ω) + ∑ i, J i t ω := by rw [hF0]
      _ = Y 0 ω + S t ω := by rw [hY0]
      _ = S t ω + Y 0 ω := add_comm _ _
      _ = Z t ω := rfl
  have hgD_meas : Measurable (D.indicator f) := measurable_indicator_of_harmonicOnNhd hD hf
  have hM0_meas : Measurable[𝓕 0] (fun ω ↦ M 0 ω) :=
    hM.isContinuousLocalMartingale.toIsLocalMartingale.stronglyAdapted.adapted 0
  have hY0_meas : Measurable[𝓕 0] (fun ω ↦ Y 0 ω) :=
    hgD_meas.comp hM0_meas
  obtain ⟨hY0_cm, -, -⟩ := Kallenberg.Internal.StochasticCalculus.isCovariation_const
    (P := P) (𝓕 := 𝓕) (ξ := fun ω ↦ Y 0 ω) hY0_meas
  have hS_cm : IsContinuousLocalMartingale 𝓕 P S :=
    isContinuousLocalMartingale_finset_sum h𝓕 Finset.univ (fun i _ ↦ hI_cm i)
  have hZ_cm : IsContinuousLocalMartingale 𝓕 P Z :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕 hS_cm hY0_cm
  have hY_cm : IsContinuousLocalMartingale 𝓕 P Y :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 hZ_cm hYZ.symm
  have hY_f : Indistinguishable P Y (fun t ω ↦ f (M t ω)) := by
    filter_upwards [hMD] with ω hω t
    exact Set.indicator_of_mem (hω t) f
  have h_f_cm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ f (M t ω)) :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 hY_cm hY_f
  -- Covariation of the stochastic integral sum.
  let D2 : Fin d → Fin d → ℝ≥0 → Ω → ℝ :=
    fun i j ↦ finiteVariationIntegral (fun s ω ↦ V' i s ω * V' j s ω) (Cfrac i j)
  have hD2_cov (i j : Fin d) : IsCovariation 𝓕 P (J i) (J j) (D2 i j) :=
    isCovariation_isStochasticIntegral h𝓕 (hI_stoch i) (hI_stoch j) (hCfrac_cov i j)
  have hCovS_j (j : Fin d) :
      IsCovariation 𝓕 P S (J j) (fun t ω ↦ ∑ i, D2 i j t ω) :=
    (isCovariation_finset_sum_right h𝓕 Finset.univ (hI_cm j) (fun i _ ↦ hI_cm i)
      (fun i _ ↦ hD2_cov i j)).2
  have hCovSS : IsCovariation 𝓕 P S S (fun t ω ↦ ∑ j, ∑ i, D2 i j t ω) :=
    (isCovariation_finset_sum_right h𝓕 Finset.univ hS_cm (fun j _ ↦ hI_cm j)
      (fun j _ ↦ Kallenberg.Internal.StochasticCalculus.isCovariation_comm.1 (hCovS_j j))).2
  have hSN_cm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ S t ω + Y 0 ω) :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕 hS_cm hY0_cm
  have hCovAddL : IsCovariation 𝓕 P (fun t ω ↦ S t ω + Y 0 ω) S
      (fun t ω ↦ ∑ j, ∑ i, D2 i j t ω) :=
    isCovariation_add_initial_left h𝓕 hS_cm hS_cm hCovSS hY0_meas
  have hCovAddR : IsCovariation 𝓕 P S (fun t ω ↦ S t ω + Y 0 ω)
      (fun t ω ↦ ∑ j, ∑ i, D2 i j t ω) :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_comm.1 hCovAddL
  have hCovZ : IsCovariation 𝓕 P Z Z (fun t ω ↦ ∑ j, ∑ i, D2 i j t ω) :=
    isCovariation_add_initial_left h𝓕 hS_cm hSN_cm hCovAddR hY0_meas
  -- Integrability of the squared first derivatives and linearity in the integrand.
  let i₀ : Fin d := ⟨0, hd⟩
  have hCpath_var : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun s ↦ C s ω) Set.univ :=
    (hC_self i₀).hasLocallyFiniteVariation
  have hCpath_rc : ∀ᵐ ω ∂P, IsRightContinuous fun s ↦ C s ω :=
    (hC_self i₀).continuous.mono fun ω hω ↦ hω.isRightContinuous
  have hV'_sq_mint (j : Fin d) : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ X t ω j)
      (fun t ω ↦ V' j t ω * V' j t ω) := by
    refine Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 (hXcm j)
      ((hV'_prog j).mul (hV'_prog j)) (.of_forall fun ω t ↦ ?_)
    obtain ⟨Cb, hCb⟩ := Kallenberg.Internal.StochasticCalculus.exists_abs_le_of_continuous
      (hV'_cont j ω) t
    let B := max Cb 0
    have hB0 : 0 ≤ B := le_max_right Cb 0
    have hB : ∀ s ≤ t, |V' j s ω| ≤ B := fun s hs ↦ (hCb s hs).trans (le_max_left Cb 0)
    refine ⟨B * B, fun s hs ↦ ?_⟩
    calc
      |V' j s ω * V' j s ω| = |V' j s ω| * |V' j s ω| := abs_mul _ _
      _ ≤ B * B := mul_le_mul (hB s hs) (hB s hs) (abs_nonneg _) hB0
  have hV'_sq_var (j : Fin d) : IsVariationIntegrand 𝓕 P C (fun t ω ↦ V' j t ω * V' j t ω) :=
    isVariationIntegrand_covariation h𝓕 (hXcm j) (hXcm j) (hV'_sq_mint j) (hC_self j)
  have hfin_sum_cov : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∑ j, finiteVariationIntegral (fun s ω ↦ V' j s ω * V' j s ω) C t ω) =
        finiteVariationIntegral (fun s ω ↦ ∑ j, V' j s ω * V' j s ω) C t ω := by
    have h := finiteVariationIntegral_finset_sum (P := P) (S := (Finset.univ : Finset (Fin d)))
      (A := C) (V := fun j t ω ↦ V' j t ω * V' j t ω) hCpath_var hCpath_rc
      (fun j _ ω ↦ ((hV'_cont j ω).measurable).mul ((hV'_cont j ω).measurable))
      (fun j _ ↦ (hV'_sq_var j).lt_top)
    filter_upwards [h] with ω hω t
    exact (hω t).symm
  have hVeq_all : ∀ᵐ ω ∂P, ∀ j : Fin d, ∀ s, V' j s ω = partialDeriv j F (X s ω) := by
    have h := (Finset.eventually_all (Finset.univ : Finset (Fin d))).2 fun j _ ↦ hV'_eq_deriv j
    filter_upwards [h] with ω hω j s
    exact hω j (Finset.mem_univ j) s
  have hR_eq : Indistinguishable P (fun t ω ↦ ∑ j, ∑ i, D2 i j t ω)
      (finiteVariationIntegral (fun t ω ↦ ‖gradient f (M t ω)‖ ^ 2) C) := by
    filter_upwards [hMD, hVeq_all, hfin_sum_cov] with ω hmem hVeq hsumfin t
    have hinner (j : Fin d) : (∑ i, D2 i j t ω) =
        finiteVariationIntegral (fun s ω ↦ V' j s ω * V' j s ω) C t ω := by
      rw [Finset.sum_eq_single j (f := fun i ↦ D2 i j t ω)]
      · simp only [D2]
        rw [hCfrac_diag j]
      · intro i _ hij
        have hne : i ≠ j := hij
        simp only [D2]
        rw [hCfrac_ne i j hne]
        exact Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_zero_right _ t ω
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    have hgrad_sum (s : ℝ≥0) :
        (∑ j, V' j s ω * V' j s ω) = ‖gradient f (M s ω)‖ ^ 2 := by
      have hdiff : DifferentiableAt ℝ f (M s ω) :=
        ((hf (M s ω) (hmem s)).1).differentiableAt (by norm_num)
      have hterm (j : Fin d) : V' j s ω * V' j s ω = (gradient f (M s ω) j) ^ 2 := by
        have hpart := partialDeriv_comp_euclideanEquiv (f := f) (x := M s ω) hdiff j
        have hpart' : partialDeriv j F (X s ω) = gradient f (M s ω) j := by
          simpa only [F, X, Function.comp_def] using hpart
        rw [hVeq j s, hpart', pow_two]
      calc
        (∑ j, V' j s ω * V' j s ω) = ∑ j, (gradient f (M s ω) j) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = ‖gradient f (M s ω)‖ ^ 2 := by
          rw [norm_sq_gradient_eq_sum_partialDeriv (f := f) hdiff]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpart := partialDeriv_comp_euclideanEquiv (f := f) (x := M s ω) hdiff j
          have hpart' : partialDeriv j F (X s ω) = gradient f (M s ω) j := by
            simpa only [F, X, Function.comp_def] using hpart
          exact congrArg (· ^ 2) hpart'.symm
    calc
      (∑ j, ∑ i, D2 i j t ω) = ∑ j, finiteVariationIntegral
          (fun s ω ↦ V' j s ω * V' j s ω) C t ω :=
        Finset.sum_congr rfl fun j _ ↦ hinner j
      _ = finiteVariationIntegral (fun s ω ↦ ∑ j, V' j s ω * V' j s ω) C t ω := hsumfin t
      _ = finiteVariationIntegral (fun t ω ↦ ‖gradient f (M t ω)‖ ^ 2) C t ω := by
        simp only [finiteVariationIntegral]
        exact Kallenberg.Internal.StochasticCalculus.pathIntegral_congr (x := fun s ↦ C s ω)
          (v := fun s ↦ ∑ j, V' j s ω * V' j s ω)
          (w := fun s ↦ ‖gradient f (M s ω)‖ ^ 2) (t := t)
          (fun s _ _ ↦ hgrad_sum s)
  have hCovY : IsCovariation 𝓕 P Y Y
      (finiteVariationIntegral (fun t ω ↦ ‖gradient f (M t ω)‖ ^ 2) C) :=
    Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hCovZ hYZ.symm hYZ.symm hR_eq
  have hCovf : IsCovariation 𝓕 P (fun t ω ↦ f (M t ω)) (fun t ω ↦ f (M t ω))
      (finiteVariationIntegral (fun t ω ↦ ‖gradient f (M t ω)‖ ^ 2) C) :=
    Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hCovY hY_f hY_f
      (Indistinguishable.refl P _)
  exact ⟨h_f_cm, hCovf⟩

/-- [kallenberg2021], Theorem 19.5 (i): let `f` be harmonic on an open set `D` of `ℝ^d`, and `M` an
isotropic continuous local martingale with rate `C = [M^1]`, which almost surely stays in `D`, that
is, avoids the singularities of `f`. Then `f (M)` is a continuous local martingale with
`[f (M)] = |∇f (M)|² · [M^1]`. -/
theorem isCovariation_comp_of_harmonicOnNhd {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {C : ℝ≥0 → Ω → ℝ} (hM : IsIsotropicWithRate 𝓕 P M C)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InnerProductSpace.HarmonicOnNhd f D)
    (hMD : ∀ᵐ ω ∂P, ∀ t, M t ω ∈ D) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ f (M t ω)) ∧
      IsCovariation 𝓕 P (fun t ω ↦ f (M t ω)) (fun t ω ↦ f (M t ω))
        (finiteVariationIntegral (fun t ω ↦ ‖gradient f (M t ω)‖ ^ 2) C) := by
  by_cases hd : d = 0
  · subst hd
    exact isCovariation_comp_of_harmonicOnNhd_dim_zero h𝓕 hM hD hf hMD
  · exact isCovariation_comp_of_harmonicOnNhd_dim_pos h𝓕 (Nat.pos_of_ne_zero hd) hM hD hf hMD

end Kallenberg.Internal.BrownianCalculus
