/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.BrownianLinear
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.StochasticCalculus.IntegrationByParts
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.ComplexCovariation
public import Kallenberg.Internal.StochasticCalculus.BrownianQuadraticVariation
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Brownian.PathProperties
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Kallenberg.Internal.BrownianCalculus.MartingaleMaps
public import Kallenberg.Internal.BrownianCalculus.Covariation

/-! # Auxiliary results

Isotropic local martingales: coordinates, the complex form, Brownian motion.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.StochasticCalculus
open scoped ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.BrownianCalculus

section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-! ### Euclidean coordinates -/

omit [IsProbabilityMeasure P] in
/-- Strong adaptedness of a Euclidean process is coordinatewise. -/
private theorem stronglyAdapted_euclidean_iff {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    StronglyAdapted 𝓕 M ↔ ∀ i, StronglyAdapted 𝓕 fun t ω ↦ M t ω i := by
  constructor
  · intro hM i t
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable (hM t)
  · intro h t
    have hmeas : Measurable[𝓕 t] (fun ω (i : Fin d) ↦ M t ω i) :=
      (@measurable_pi_iff Ω (Fin d) (fun _ : Fin d ↦ ℝ) (𝓕 t) (fun _ ↦ inferInstance)
        (fun ω (i : Fin d) ↦ M t ω i)).mpr fun i ↦ (h i t).measurable
    have hsm : StronglyMeasurable[𝓕 t] (fun ω (i : Fin d) ↦ M t ω i) := hmeas.stronglyMeasurable
    have hcomp := (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_stronglyMeasurable hsm
    convert hcomp using 1
    funext ω
    simp

/-- A Euclidean martingale is a martingale iff its coordinates are. -/
private theorem martingale_euclidean_iff {d : ℕ} {N : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    Martingale N 𝓕 P ↔ ∀ i, Martingale (fun t ω ↦ N t ω i) 𝓕 P := by
  constructor
  · intro hN i
    refine ⟨fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable (hN.stronglyAdapted t),
      fun a b hab ↦ ?_⟩
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (m := 𝓕 a) (μ := P) (f := N b)
      (hN.integrable b)
    filter_upwards [hcomm, hN.condExp_ae_eq hab] with ω h1 h2
    simp only [Function.comp_def, PiLp.proj_apply] at h1
    exact h1.symm.trans (by rw [h2])
  · intro h
    refine ⟨stronglyAdapted_euclidean_iff.mpr fun i ↦ (h i).stronglyAdapted, fun s t hst ↦ ?_⟩
    have hInt_s : Integrable (N s) P := Integrable.of_eval_piLp fun i ↦ (h i).integrable s
    have hInt_t : Integrable (N t) P := Integrable.of_eval_piLp fun i ↦ (h i).integrable t
    have hsm : StronglyMeasurable[𝓕 s] (N s) :=
      (stronglyAdapted_euclidean_iff.mpr fun i ↦ (h i).stronglyAdapted) s
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) hInt_t
      (fun A _ _ ↦ hInt_s.integrableOn) (fun A hA _ ↦ ?_) hsm.aestronglyMeasurable).symm
    refine PiLp.ext fun i ↦ ?_
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hInt_s.integrableOn (s := A))
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hInt_t.integrableOn (s := A))
    simp only [PiLp.proj_apply] at h1 h2 ⊢
    rw [← h1, ← h2]
    exact (h i).setIntegral_eq hst hA

omit [IsProbabilityMeasure P] in
/-- For a finite family of localizing sequences, there is a common localizing sequence bounded by
each. -/
private theorem exists_isLocalizingSequence_le {ι : Type*} [Fintype ι] {seq : ι → ℕ → Ω → WithTop ℝ≥0}
    (hseq : ∀ i, IsLocalizingSequence 𝓕 (seq i) P) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ i n ω, τ n ω ≤ seq i n ω := by
  classical
  have hfin : ∀ s : Finset ι, ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧
      ∀ i ∈ s, ∀ n ω, τ n ω ≤ seq i n ω := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, by simp⟩
    | insert i s _ ih =>
      obtain ⟨κ, hκ, hle⟩ := ih
      refine ⟨min κ (seq i), hκ.min (hseq i), fun j hj n ω ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle j hj n ω)
  obtain ⟨τ, hτ, hle⟩ := hfin Finset.univ
  exact ⟨τ, hτ, fun i ↦ hle i (Finset.mem_univ i)⟩

variable [𝓕.IsRightContinuous]

/-- A process in `ℝ^d` is a continuous local martingale iff its coordinates are. -/
theorem isContinuousLocalMartingale_euclidean_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsContinuousLocalMartingale 𝓕 P M ↔ ∀ i, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ M t ω i := by
  constructor
  · intro hM i
    refine ⟨?_, hM.continuous.mono fun ω h ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp h⟩
    obtain ⟨τ, hτ, hmart⟩ := hM.toIsLocalMartingale.exists_localizing
    refine ⟨fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable
      (hM.stronglyAdapted t), τ, hτ, fun n ↦ ?_⟩
    have hcoord := (martingale_euclidean_iff.mp (hmart n)) i
    convert hcoord using 1
    funext t ω
    rfl
  · intro h
    refine ⟨?_, ?_⟩
    · refine ⟨stronglyAdapted_euclidean_iff.mpr fun i ↦ (h i).stronglyAdapted, ?_⟩
      let seq : Fin d → ℕ → Ω → WithTop ℝ≥0 := fun i ↦ Classical.choose ((h i).toIsLocalMartingale.exists_localizing)
      have hseq : ∀ i, IsLocalizingSequence 𝓕 (seq i) P := fun i ↦
        (Classical.choose_spec ((h i).toIsLocalMartingale.exists_localizing)).1
      have hmart : ∀ i n, Martingale
          (fun t ω ↦ stoppedProcess (fun t ω ↦ M t ω i) (seq i n) t ω - M 0 ω i) 𝓕 P := by
        intro i n
        have hspec := (Classical.choose_spec ((h i).toIsLocalMartingale.exists_localizing)).2 n
        simpa [seq] using hspec
      obtain ⟨τ, hτ, hle⟩ := exists_isLocalizingSequence_le (P := P) hseq
      refine ⟨τ, hτ, fun n ↦ ?_⟩
      have hcoord : ∀ i, Martingale (fun t ω ↦ (stoppedProcess M (τ n) t ω - M 0 ω) i) 𝓕 P := by
        intro i
        have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω i := by
          filter_upwards [(h i).continuous] with ω hω
          exact hω.isRightContinuous
        have hmt := martingale_stoppedProcess_sub_initial_of_le h𝓕 (M := fun t ω ↦ M t ω i) hrc (hmart i n)
          (hτ.isStoppingTime n) (fun ω ↦ hle i n ω)
        convert hmt using 1
        funext t ω
        rfl
      exact martingale_euclidean_iff.mpr hcoord
    · filter_upwards [ae_all_iff.2 fun i ↦ (h i).continuous] with ω hω
      have hpair : Continuous fun t ↦ (fun i : Fin d ↦ M t ω i) := continuous_pi hω
      have hcomp : Continuous fun t ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ M t ω i) :=
        (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hpair
      refine hcomp.congr fun t ↦ ?_
      simp

/-! ### Complex processes -/

omit [𝓕.IsRightContinuous] in
/-- A martingale in a product of two real spaces is a martingale iff its components are. -/
private theorem martingale_prod_iff {X Y : ℝ≥0 → Ω → ℝ} :
    Martingale (fun t ω ↦ (X t ω, Y t ω)) 𝓕 P ↔ Martingale X 𝓕 P ∧ Martingale Y 𝓕 P := by
  constructor
  · intro h
    constructor
    · refine ⟨fun t ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.comp_stronglyMeasurable
        (h.stronglyAdapted t), fun a b hab ↦ ?_⟩
      have hcomm := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_condExp_comm (m := 𝓕 a) (μ := P)
        (f := fun ω ↦ (X b ω, Y b ω)) (h.integrable b)
      filter_upwards [hcomm, h.condExp_ae_eq hab] with ω h1 h2
      have h1' : P[(fun ω ↦ (X b ω, Y b ω).1) | 𝓕 a] ω =
          (P[fun ω ↦ (X b ω, Y b ω) | 𝓕 a] ω).1 := by
        simpa [Function.comp_def] using h1.symm
      have hfun : (fun ω ↦ (X b ω, Y b ω).1) = X b := rfl
      rw [hfun] at h1'
      rw [h1', h2]
    · refine ⟨fun t ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).continuous.comp_stronglyMeasurable
        (h.stronglyAdapted t), fun a b hab ↦ ?_⟩
      have hcomm := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_condExp_comm (m := 𝓕 a) (μ := P)
        (f := fun ω ↦ (X b ω, Y b ω)) (h.integrable b)
      filter_upwards [hcomm, h.condExp_ae_eq hab] with ω h1 h2
      have h1' : P[(fun ω ↦ (X b ω, Y b ω).2) | 𝓕 a] ω =
          (P[fun ω ↦ (X b ω, Y b ω) | 𝓕 a] ω).2 := by
        simpa [Function.comp_def] using h1.symm
      have hfun : (fun ω ↦ (X b ω, Y b ω).2) = Y b := rfl
      rw [hfun] at h1'
      rw [h1', h2]
  · rintro ⟨hX, hY⟩
    refine ⟨fun t ↦ (hX.stronglyAdapted t).prodMk (hY.stronglyAdapted t), fun a b hab ↦ ?_⟩
    have hInt_b : Integrable (fun ω ↦ (X b ω, Y b ω)) P :=
      (hX.integrable b).prodMk (hY.integrable b)
    have hInt_a : Integrable (fun ω ↦ (X a ω, Y a ω)) P :=
      (hX.integrable a).prodMk (hY.integrable a)
    have hsm : StronglyMeasurable[𝓕 a] (fun ω ↦ (X a ω, Y a ω)) :=
      (hX.stronglyAdapted a).prodMk (hY.stronglyAdapted a)
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le a) hInt_b
      (fun A _ _ ↦ hInt_a.integrableOn) (fun A hA _ ↦ ?_) hsm.aestronglyMeasurable).symm
    refine Prod.ext ?_ ?_
    · have h1 : ∫ x in A, X a x ∂P = (∫ x in A, (X a x, Y a x) ∂P).1 := by
        simpa using (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm (hInt_a.integrableOn (s := A))
      have h2 : ∫ x in A, X b x ∂P = (∫ x in A, (X b x, Y b x) ∂P).1 := by
        simpa using (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm (hInt_b.integrableOn (s := A))
      rw [← h1, ← h2]
      exact hX.setIntegral_eq hab hA
    · have h1 : ∫ x in A, Y a x ∂P = (∫ x in A, (X a x, Y a x) ∂P).2 := by
        simpa using (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (hInt_a.integrableOn (s := A))
      have h2 : ∫ x in A, Y b x ∂P = (∫ x in A, (X b x, Y b x) ∂P).2 := by
        simpa using (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (hInt_b.integrableOn (s := A))
      rw [← h1, ← h2]
      exact hY.setIntegral_eq hab hA

omit [𝓕.IsRightContinuous] in
/-- A complex martingale is a martingale iff its real and imaginary parts are. -/
private theorem martingale_complex_iff {Z : ℝ≥0 → Ω → ℂ} :
    Martingale Z 𝓕 P ↔ Martingale (fun t ω ↦ (Z t ω).re) 𝓕 P ∧
      Martingale (fun t ω ↦ (Z t ω).im) 𝓕 P := by
  constructor
  · intro hZ
    exact ⟨by simpa [Complex.reCLM_apply] using martingale_comp_continuousLinearMap hZ Complex.reCLM,
      by simpa [Complex.imCLM_apply] using martingale_comp_continuousLinearMap hZ Complex.imCLM⟩
  · rintro ⟨hre, him⟩
    have hpair := martingale_prod_iff.mpr ⟨hre, him⟩
    have hcomp := martingale_comp_continuousLinearMap hpair
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
    convert hcomp using 1
    funext t ω
    simp [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Strong adaptedness of a complex process is coordinatewise. -/
private theorem stronglyAdapted_complex_iff {Z : ℝ≥0 → Ω → ℂ} :
    StronglyAdapted 𝓕 Z ↔ StronglyAdapted 𝓕 (fun t ω ↦ (Z t ω).re) ∧
      StronglyAdapted 𝓕 (fun t ω ↦ (Z t ω).im) := by
  constructor
  · intro hZ
    exact ⟨fun t ↦ Complex.continuous_re.comp_stronglyMeasurable (hZ t),
      fun t ↦ Complex.continuous_im.comp_stronglyMeasurable (hZ t)⟩
  · rintro ⟨hre, him⟩ t
    have hpair : StronglyMeasurable[𝓕 t] (fun ω ↦ ((Z t ω).re, (Z t ω).im)) :=
      (hre t).prodMk (him t)
    have hcomp := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).continuous.comp_stronglyMeasurable hpair
    convert hcomp using 1
    funext ω
    simp [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im]

/-- A complex continuous local martingale is a continuous local martingale iff its real and
imaginary parts are. -/
private theorem isContinuousLocalMartingale_complex_iff (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ} :
    IsContinuousLocalMartingale 𝓕 P Z ↔
      IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).re) ∧
        IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).im) := by
  constructor
  · intro hZ
    exact ⟨by simpa [Complex.reCLM_apply] using
        isContinuousLocalMartingale_comp_continuousLinearMap hZ Complex.reCLM,
      by simpa [Complex.imCLM_apply] using
        isContinuousLocalMartingale_comp_continuousLinearMap hZ Complex.imCLM⟩
  · rintro ⟨hre, him⟩
    refine ⟨?_, ?_⟩
    · refine ⟨stronglyAdapted_complex_iff.mpr
        ⟨hre.toIsLocalMartingale.stronglyAdapted, him.toIsLocalMartingale.stronglyAdapted⟩, ?_⟩
      let sre := Classical.choose hre.toIsLocalMartingale.exists_localizing
      have hsre : IsLocalizingSequence 𝓕 sre P :=
        (Classical.choose_spec hre.toIsLocalMartingale.exists_localizing).1
      have hmre : ∀ n, Martingale
          (fun t ω ↦ stoppedProcess (fun t ω ↦ (Z t ω).re) (sre n) t ω - (Z 0 ω).re) 𝓕 P :=
        (Classical.choose_spec hre.toIsLocalMartingale.exists_localizing).2
      let sim := Classical.choose him.toIsLocalMartingale.exists_localizing
      have hsim : IsLocalizingSequence 𝓕 sim P :=
        (Classical.choose_spec him.toIsLocalMartingale.exists_localizing).1
      have hmim : ∀ n, Martingale
          (fun t ω ↦ stoppedProcess (fun t ω ↦ (Z t ω).im) (sim n) t ω - (Z 0 ω).im) 𝓕 P :=
        (Classical.choose_spec him.toIsLocalMartingale.exists_localizing).2
      let seq : Fin 2 → ℕ → Ω → WithTop ℝ≥0 := fun k ↦ if k = 0 then sre else sim
      have hseq : ∀ k, IsLocalizingSequence 𝓕 (seq k) P := by
        intro k
        by_cases hk : k = 0
        · simpa [seq, hk] using hsre
        · simpa [seq, hk] using hsim
      obtain ⟨τ, hτ, hle⟩ := exists_isLocalizingSequence_le (P := P) hseq
      refine ⟨τ, hτ, fun n ↦ ?_⟩
      have hle0 : ∀ ω, τ n ω ≤ sre n ω := fun ω ↦ by simpa [seq] using hle 0 n ω
      have hle1 : ∀ ω, τ n ω ≤ sim n ω := fun ω ↦ by simpa [seq] using hle 1 n ω
      have hmre' : Martingale (fun t ω ↦ (stoppedProcess Z (τ n) t ω - Z 0 ω).re) 𝓕 P := by
        have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (Z t ω).re := by
          filter_upwards [hre.continuous] with ω hω
          exact hω.isRightContinuous
        have hmt := martingale_stoppedProcess_sub_initial_of_le h𝓕 (M := fun t ω ↦ (Z t ω).re) hrc (hmre n)
          (hτ.isStoppingTime n) hle0
        convert hmt using 1
        funext t ω
        rfl
      have hmim' : Martingale (fun t ω ↦ (stoppedProcess Z (τ n) t ω - Z 0 ω).im) 𝓕 P := by
        have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (Z t ω).im := by
          filter_upwards [him.continuous] with ω hω
          exact hω.isRightContinuous
        have hmt := martingale_stoppedProcess_sub_initial_of_le h𝓕 (M := fun t ω ↦ (Z t ω).im) hrc (hmim n)
          (hτ.isStoppingTime n) hle1
        convert hmt using 1
        funext t ω
        rfl
      have hpair := martingale_prod_iff.mpr ⟨hmre', hmim'⟩
      have hcomp := martingale_comp_continuousLinearMap hpair
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
      convert hcomp using 1
      funext t ω
      apply Complex.ext <;> simp
    · filter_upwards [hre.continuous, him.continuous] with ω h1 h2
      have hpair : Continuous fun t ↦ ((Z t ω).re, (Z t ω).im) := h1.prodMk h2
      have hcomp : Continuous fun t ↦ Complex.equivRealProdCLM.symm ((Z t ω).re, (Z t ω).im) :=
        Complex.equivRealProdCLM.symm.continuous.comp hpair
      refine hcomp.congr fun t ↦ ?_
      simp [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im]

/-- [kallenberg2021], before Theorem 19.4: for a complex continuous local martingale `Z`, isotropy
is the condition `[Z] = 0`, for the bilinear covariation. -/
theorem exists_isComplexIsotropicWithRate_iff_isComplexCovariation_zero (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ}
    (hZ : IsContinuousLocalMartingale 𝓕 P Z) :
    (∃ C, IsComplexIsotropicWithRate 𝓕 P Z C) ↔ IsComplexCovariation 𝓕 P Z Z fun _ _ ↦ 0 := by
  have hZ' := (isContinuousLocalMartingale_complex_iff h𝓕).mp hZ
  have hre : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).re) := hZ'.1
  have him : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (Z t ω).im) := hZ'.2
  constructor
  · rintro ⟨C, hC⟩
    rw [IsComplexCovariation]
    refine ⟨C, C, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
    · exact isSemimartingaleCovariation_of_isCovariation hre hre hC.isCovariation_re
    · exact isSemimartingaleCovariation_of_isCovariation him him hC.isCovariation_im
    · exact isSemimartingaleCovariation_of_isCovariation hre him hC.isCovariation_re_im
    · exact isSemimartingaleCovariation_comm.mp
        (isSemimartingaleCovariation_of_isCovariation hre him hC.isCovariation_re_im)
    · exact .of_forall fun ω t ↦ by simp
  · intro hcov
    rw [IsComplexCovariation] at hcov
    obtain ⟨C₁₁, C₂₂, C₁₂, C₂₁, h11, h22, h12, h21, h0⟩ := hcov
    have cov11 : IsCovariation 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (Z t ω).re) C₁₁ :=
      isCovariation_of_isSemimartingaleCovariation h𝓕 hre hre h11
    have cov22 : IsCovariation 𝓕 P (fun t ω ↦ (Z t ω).im) (fun t ω ↦ (Z t ω).im) C₂₂ :=
      isCovariation_of_isSemimartingaleCovariation h𝓕 him him h22
    have cov12 : IsCovariation 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (Z t ω).im) C₁₂ :=
      isCovariation_of_isSemimartingaleCovariation h𝓕 hre him h12
    have cov21 : IsCovariation 𝓕 P (fun t ω ↦ (Z t ω).im) (fun t ω ↦ (Z t ω).re) C₂₁ :=
      isCovariation_of_isSemimartingaleCovariation h𝓕 him hre h21
    have h22eq : Indistinguishable P C₂₂ C₁₁ := by
      filter_upwards [h0] with ω hω t
      have hre0 := congrArg Complex.re (hω t)
      simp at hre0
      linarith
    have covYY : IsCovariation 𝓕 P (fun t ω ↦ (Z t ω).im) (fun t ω ↦ (Z t ω).im) C₁₁ :=
      IsCovariation.congr h𝓕 cov22 (Indistinguishable.refl P _) (Indistinguishable.refl P _) h22eq
    have h21eq : Indistinguishable P C₂₁ C₁₂ :=
      isCovariation_unique h𝓕 him hre cov21 (isCovariation_comm.mp cov12)
    have hsum : ∀ᵐ ω ∂P, ∀ t, C₁₂ t ω + C₂₁ t ω = 0 := by
      filter_upwards [h0] with ω hω t
      have him0 := congrArg Complex.im (hω t)
      simp at him0
      exact him0.symm
    have h12zero : Indistinguishable P C₁₂ (fun _ _ ↦ (0 : ℝ)) := by
      filter_upwards [hsum, h21eq] with ω hsumω heqω t
      have h1 := hsumω t
      rw [heqω t] at h1
      linarith
    have covXY0 : IsCovariation 𝓕 P (fun t ω ↦ (Z t ω).re) (fun t ω ↦ (Z t ω).im) fun _ _ ↦ 0 :=
      IsCovariation.congr h𝓕 cov12 (Indistinguishable.refl P _) (Indistinguishable.refl P _) h12zero
    exact ⟨C₁₁, ⟨hZ, cov11, covYY, covXY0⟩⟩

/-! ### Brownian motion is isotropic -/

/-- [kallenberg2021], before Theorem 19.4: an `𝓕`-Brownian motion in `ℝ^d` is isotropic with rate
`t`. -/
private theorem isIsotropicWithRate_of_isFiltrationBrownianVec (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsFiltrationBrownianVec 𝓕 P B) :
    IsIsotropicWithRate 𝓕 P B fun t _ ↦ (t : ℝ) := by
  have hreal : ∀ i, IsFiltrationBrownianReal 𝓕 P (fun t ω ↦ B t ω i) := fun i ↦
    isFiltrationBrownianReal_coord hB i
  have hclm_i : ∀ i, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ B t ω i) := fun i ↦
    (isCovariation_brownian (hreal i).isBrownianReal (hreal i).hasIndepFutureIncrements).1
  have hcov_i : ∀ i, IsCovariation 𝓕 P (fun t ω ↦ B t ω i) (fun t ω ↦ B t ω i) fun t _ ↦ (t : ℝ) :=
    fun i ↦ (isCovariation_brownian (hreal i).isBrownianReal (hreal i).hasIndepFutureIncrements).2
  refine ⟨(isContinuousLocalMartingale_euclidean_iff h𝓕).mpr hclm_i, hcov_i, ?_⟩
  intro i j hij
  let s : ℝ := Real.sqrt 2
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2 : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  have hplus := isFiltrationBrownianReal_pair_linear hB i j hij 1 (by norm_num)
  have hminus := isFiltrationBrownianReal_pair_linear hB i j hij (-1) (by norm_num)
  have hC := isCovariation_brownian hplus.isBrownianReal hplus.hasIndepFutureIncrements
  have hD := isCovariation_brownian hminus.isBrownianReal hminus.hasIndepFutureIncrements
  have hS : IsCovariation 𝓕 P (fun t ω ↦ B t ω i + B t ω j) (fun t ω ↦ B t ω i + B t ω j)
      (fun t _ ↦ 2 * (t : ℝ)) := by
    have hsc := isCovariation_const_mul (P := P) (𝓕 := 𝓕) hC.2 s s
    refine IsCovariation.congr h𝓕 hsc ?_ ?_ ?_
    · filter_upwards with ω t
      field_simp [hs_ne]
      ring
    · filter_upwards with ω t
      field_simp [hs_ne]
      ring
    · filter_upwards with ω t
      rw [hs2]
  have hDcov : IsCovariation 𝓕 P (fun t ω ↦ B t ω i - B t ω j) (fun t ω ↦ B t ω i - B t ω j)
      (fun t _ ↦ 2 * (t : ℝ)) := by
    have hsc := isCovariation_const_mul (P := P) (𝓕 := 𝓕) hD.2 s s
    refine IsCovariation.congr h𝓕 hsc ?_ ?_ ?_
    · filter_upwards with ω t
      field_simp [hs_ne]
      ring
    · filter_upwards with ω t
      field_simp [hs_ne]
      ring
    · filter_upwards with ω t
      rw [hs2]
  have hp := isCovariation_polarization h𝓕 (hclm_i i) (hclm_i j) hS hDcov
  refine IsCovariation.congr h𝓕 hp (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_
  filter_upwards with ω t
  simp

/-- [kallenberg2021], before Theorem 19.4: the complex process associated with a planar Brownian
motion is isotropic with rate `t`, started at any `z`. -/
private theorem isComplexIsotropicWithRate_planeBrownian (h𝓕 : 𝓕.IsCompleteFor P)
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsFiltrationBrownianVec 𝓕 P B) (z : ℂ) :
    IsComplexIsotropicWithRate 𝓕 P (fun t ω ↦ z + planeToComplex (B t ω)) fun t _ ↦ (t : ℝ) := by
  have hiso := isIsotropicWithRate_of_isFiltrationBrownianVec h𝓕 hB
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω 0
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω 1
  have hXclm : IsContinuousLocalMartingale 𝓕 P X :=
    (isContinuousLocalMartingale_euclidean_iff h𝓕).mp hiso.isContinuousLocalMartingale 0
  have hYclm : IsContinuousLocalMartingale 𝓕 P Y :=
    (isContinuousLocalMartingale_euclidean_iff h𝓕).mp hiso.isContinuousLocalMartingale 1
  have hXX : IsCovariation 𝓕 P X X fun t _ ↦ (t : ℝ) := hiso.isCovariation_self 0
  have hYY : IsCovariation 𝓕 P Y Y fun t _ ↦ (t : ℝ) := hiso.isCovariation_self 1
  have hXY : IsCovariation 𝓕 P X Y fun _ _ ↦ 0 := hiso.isCovariation_of_ne 0 1 (by decide)
  have hconst_re : IsContinuousLocalMartingale 𝓕 P (fun _ : ℝ≥0 ↦ (fun _ : Ω ↦ z.re)) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕)
      (measurable_const : Measurable[𝓕 0] (fun _ : Ω ↦ z.re))).1
  have hconst_im : IsContinuousLocalMartingale 𝓕 P (fun _ : ℝ≥0 ↦ (fun _ : Ω ↦ z.im)) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕)
      (measurable_const : Measurable[𝓕 0] (fun _ : Ω ↦ z.im))).1
  have hRe : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (z + planeToComplex (B t ω)).re) :=
    IsContinuousLocalMartingale.congr h𝓕 (IsContinuousLocalMartingale.add h𝓕 hconst_re hXclm)
      (.of_forall fun ω t ↦ by simp [X, planeToComplex])
  have hIm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (z + planeToComplex (B t ω)).im) :=
    IsContinuousLocalMartingale.congr h𝓕 (IsContinuousLocalMartingale.add h𝓕 hconst_im hYclm)
      (.of_forall fun ω t ↦ by simp [Y, planeToComplex])
  have hZ : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ z + planeToComplex (B t ω)) :=
    (isContinuousLocalMartingale_complex_iff h𝓕).mpr ⟨hRe, hIm⟩
  have hξ_re : Measurable[𝓕 0] (fun _ : Ω ↦ z.re) := measurable_const
  have hξ_im : Measurable[𝓕 0] (fun _ : Ω ↦ z.im) := measurable_const
  have hReCov : IsCovariation 𝓕 P (fun t ω ↦ (z + planeToComplex (B t ω)).re)
      (fun t ω ↦ (z + planeToComplex (B t ω)).re) fun t _ ↦ (t : ℝ) := by
    have h := isCovariation_add_initial h𝓕 hXclm hXclm hXX hξ_re hξ_re
    exact IsCovariation.congr h𝓕 h (by filter_upwards with ω t; simp [X, planeToComplex]; ring)
      (by filter_upwards with ω t; simp [X, planeToComplex]; ring)
      (.of_forall fun _ _ ↦ rfl)
  have hImCov : IsCovariation 𝓕 P (fun t ω ↦ (z + planeToComplex (B t ω)).im)
      (fun t ω ↦ (z + planeToComplex (B t ω)).im) fun t _ ↦ (t : ℝ) := by
    have h := isCovariation_add_initial h𝓕 hYclm hYclm hYY hξ_im hξ_im
    exact IsCovariation.congr h𝓕 h (by filter_upwards with ω t; simp [Y, planeToComplex]; ring)
      (by filter_upwards with ω t; simp [Y, planeToComplex]; ring)
      (.of_forall fun _ _ ↦ rfl)
  have hMixCov : IsCovariation 𝓕 P (fun t ω ↦ (z + planeToComplex (B t ω)).re)
      (fun t ω ↦ (z + planeToComplex (B t ω)).im) fun _ _ ↦ 0 := by
    have h := isCovariation_add_initial h𝓕 hXclm hYclm hXY hξ_re hξ_im
    exact IsCovariation.congr h𝓕 h (by filter_upwards with ω t; simp [X, planeToComplex]; ring)
      (by filter_upwards with ω t; simp [Y, planeToComplex]; ring)
      (.of_forall fun _ _ ↦ rfl)
  exact ⟨hZ, hReCov, hImCov, hMixCov⟩

/-- [kallenberg2021], before Theorem 19.4: an `𝓕`-Brownian motion is isotropic, with rate `t`. In
dimension `2` this is also true of the associated complex process, started at any `z`. -/
theorem isIsotropicWithRate_brownian (h𝓕 : 𝓕.IsCompleteFor P) :
    (∀ (d : ℕ) (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)), IsFiltrationBrownianVec 𝓕 P B →
      IsIsotropicWithRate 𝓕 P B fun t _ ↦ (t : ℝ)) ∧
      ∀ B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2), IsFiltrationBrownianVec 𝓕 P B → ∀ z : ℂ,
        IsComplexIsotropicWithRate 𝓕 P (fun t ω ↦ z + planeToComplex (B t ω)) fun t _ ↦ (t : ℝ) :=
  ⟨fun _ _ hB ↦ isIsotropicWithRate_of_isFiltrationBrownianVec h𝓕 hB,
    fun _ hB z ↦ isComplexIsotropicWithRate_planeBrownian h𝓕 hB z⟩

end

end Kallenberg.Internal.BrownianCalculus
