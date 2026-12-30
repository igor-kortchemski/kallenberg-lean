/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExponential
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.LevyProcesses.JumpSets

/-! # Poisson processes: null sets, extensions and integrals

The zero process, extensions to product spaces, and the first two moments of integrals with respect
to a Poisson process. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LevyProcesses

/-- Constant random variables are independent. -/
lemma iIndepFun_of_const {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (g : ι → β) :
    iIndepFun (fun (i : ι) (_ : Ω) ↦ g i) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  by_cases hall : ∀ i ∈ s, g i ∈ sets i
  · have hpre : (⋂ i ∈ s, (fun _ : Ω ↦ g i) ⁻¹' sets i) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      exact hall
    have hprod : (∏ i ∈ s, P ((fun _ : Ω ↦ g i) ⁻¹' sets i)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hset : (fun _ : Ω ↦ g i) ⁻¹' sets i = Set.univ := by
        ext ω
        simp [hall i hi]
      rw [hset, measure_univ]
    rw [hpre, measure_univ, hprod]
  · push Not at hall
    obtain ⟨i, hi, hmem⟩ := hall
    have hpre0 : (fun _ : Ω ↦ g i) ⁻¹' sets i = ∅ := by
      ext ω
      simp [hmem]
    have hinter : (⋂ i ∈ s, (fun _ : Ω ↦ g i) ⁻¹' sets i) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω hω
      have hmemω := Set.mem_iInter₂.mp hω i hi
      rwa [hpre0] at hmemω
    have hprod : (∏ i ∈ s, P ((fun _ : Ω ↦ g i) ⁻¹' sets i)) = 0 := by
      apply Finset.prod_eq_zero hi
      rw [hpre0, measure_empty]
    rw [hinter, measure_empty, hprod]

/-- The zero measure is a Poisson process with zero intensity. -/
lemma isPoissonProcess_zero {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] :
    IsPoissonProcess (fun _ : Ω ↦ (0 : Measure S)) 0 P := by
  have hdirac : poissonMeasure (0 : ℝ≥0) = Measure.dirac (0 : ℕ) :=
    Kallenberg.Internal.PointProcesses.poissonMeasure_zero
  refine ⟨measurable_const, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨fun _ : ℕ ↦ (Set.univ : Set S), ?_, ?_, ?_⟩⟩⟩
    · intro _
      exact Set.mem_univ _
    · intro _
      simp
    · exact Set.iUnion_const Set.univ
  · intro B _ _
    have hzeroB : (0 : Measure S) B = 0 := rfl
    rw [hzeroB]
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
    change Measure.dirac (0 : ℝ≥0∞) = (poissonMeasure (0 : ℝ≥0)).map (fun n : ℕ ↦ (n : ℝ≥0∞))
    rw [hdirac, Measure.map_dirac]
    simp
  · intro n B _ _ _
    exact iIndepFun_of_const (g := fun _ : Fin n ↦ (0 : ℝ≥0∞))

/-- A Poisson process, read on the first factor of a product space, is a Poisson process. -/
lemma isPoissonProcess_comp_fst {Ω₁ Ω₂ S : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace S] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {η : Ω₁ → Measure S} {μ : Measure S}
    (hη : IsPoissonProcess η μ P₁) :
    IsPoissonProcess (fun ω : Ω₁ × Ω₂ ↦ η ω.1) μ (P₁.prod P₂) :=
  Kallenberg.Internal.InfinitelyDivisible.IsPoissonProcess.comp_measurePreserving
    (measurePreserving_fst (μ := P₁) (ν := P₂)) hη

/-- A Brownian motion, read on the second factor of a product space, is a Brownian motion. -/
lemma isBrownianVec_comp_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {d : ℕ} {B : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d)} (hBm : ∀ t, Measurable (B t))
    (hB : IsBrownianVec B P₂) :
    IsBrownianVec (fun t (ω : Ω₁ × Ω₂) ↦ B t ω.2) (P₁.prod P₂) := by
  have hps : MeasurePreserving (Prod.snd : Ω₁ × Ω₂ → Ω₂) (P₁.prod P₂) P₂ :=
    measurePreserving_snd
  refine { isBrownianReal := fun i => ?_, iIndepFun := ?_ }
  · refine { hasLaw := fun I => ?_, cont := ?_ }
    · exact Kallenberg.Internal.InfinitelyDivisible.HasLaw.comp_measurePreserving hps ((hB.isBrownianReal i).hasLaw I)
    · exact hps.quasiMeasurePreserving.ae (hB.isBrownianReal i).cont
  · have hmeas : ∀ i : Fin d, Measurable (fun e : Ω₂ => fun t : ℝ≥0 => B t e i) :=
      fun i => measurable_pi_iff.2 fun t =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hBm t)
    exact Kallenberg.Internal.InfinitelyDivisible.iIndepFun.comp_measurePreserving hps hmeas hB.iIndepFun

open Complex in
/-- The integral of `f` over a set `A` of finite intensity has the compound Poisson law of the image
under `f` of the intensity on `A`. -/
lemma hasLaw_poissonIntegral_compoundPoisson {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {d : ℕ} {η : Ω → Measure S} {μ : Measure S} {P : Measure Ω}
    [IsProbabilityMeasure P] (hη : IsPoissonProcess η μ P) {A : Set S} (hA : MeasurableSet A)
    (hμA : μ A ≠ ∞) {f : S → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) :
    HasLaw (fun ω ↦ ∫ x in A, f x ∂η ω) (((μ.restrict A).map f).compoundPoisson) P := by
  let _ : IsFiniteMeasure (μ.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hμA⟩
  let _ : IsProbabilityMeasure (((μ.restrict A).map f).compoundPoisson) :=
    Kallenberg.Internal.InfinitelyDivisible.isProbabilityMeasure_compoundPoisson ((μ.restrict A).map f)
  have hsupp := Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson (k := d) hη hA hμA hf
  refine ⟨(hsupp 0).1, ?_⟩
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [show charFun (P.map fun ω ↦ ∫ x in A, f x ∂η ω) u =
      ∫ ω, cexp (⟪u, ∫ x in A, f x ∂η ω⟫ * I) ∂P by
    rw [charFun_apply]
    rw [integral_map (hsupp u).1 (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [real_inner_comm]]
  rw [Kallenberg.Internal.InfinitelyDivisible.charFun_compoundPoisson]
  have hInt :
      ∫ y, (cexp (⟪u, y⟫ * I) - 1) ∂((μ.restrict A).map f) =
        ∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂μ := by
    rw [integral_map hf.aemeasurable (by fun_prop)]
  rw [hInt]
  exact (hsupp u).2.2

/-- A function whose squared norm has a finite integral is square integrable. -/
lemma memLp_two_of_lintegral_enorm_sq_lt_top {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : AEStronglyMeasurable f P) (h : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P < ∞) :
    MemLp f 2 P := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simpa using h.ne)

/-- The `L²` norm of a compensated Poisson integral over a set of finite intensity is the `L²` norm
of the integrand. -/
lemma eLpNorm_poissonIntegral_sub_integral {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {d : ℕ} {η : Ω → Measure S} {μ : Measure S} {P : Measure Ω}
    (hη : IsPoissonProcess η μ P) {A : Set S} (hA : MeasurableSet A) (hμA : μ A ≠ ∞)
    {f : S → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    (hint : ∫⁻ x in A, ‖f x‖ₑ ^ 2 ∂μ < ∞) :
    eLpNorm (fun ω ↦ (∫ x in A, f x ∂η ω) - ∫ x in A, f x ∂μ) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ x in A, ‖f x‖ ^ 2 ∂μ)) := by
  let _ : IsProbabilityMeasure P := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hη
  let _ : IsFiniteMeasure (μ.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hμA⟩
  let ρ : Measure (EuclideanSpace ℝ (Fin d)) := (μ.restrict A).map f
  let _ : IsFiniteMeasure ρ := inferInstance
  have hLaw := hasLaw_poissonIntegral_compoundPoisson hη hA hμA hf
  have hlin : ∫⁻ y, ‖y‖ₑ ^ 2 ∂ρ = ∫⁻ x in A, ‖f x‖ₑ ^ 2 ∂μ := by
    change ∫⁻ y, ‖y‖ₑ ^ 2 ∂((μ.restrict A).map f) = _
    rw [lintegral_map (by fun_prop) hf]
  have hρmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ :=
    Kallenberg.Internal.InfinitelyDivisible.memLp_id_two_iff_lintegral.mpr (by rw [hlin]; exact hint)
  let m : EuclideanSpace ℝ (Fin d) := ∫ x in A, f x ∂μ
  have hfmem : MemLp f 2 (μ.restrict A) := memLp_two_of_lintegral_enorm_sq_lt_top hf.aestronglyMeasurable hint
  have hint_f : IntegrableOn f A μ := hfmem.integrable (by norm_num)
  have hm : ∀ i : Fin d, m i = ∫ y, y i ∂ρ := by
    intro i
    have h := ContinuousLinearMap.integral_comp_comm (L := EuclideanSpace.proj i) hint_f
    have hρcoord : ∫ y, y i ∂ρ = ∫ x in A, f x i ∂μ := by
      change ∫ y, y i ∂((μ.restrict A).map f) = _
      rw [integral_map hf.aemeasurable (by fun_prop)]
    rw [hρcoord]
    simpa [m, EuclideanSpace.coe_proj] using h.symm
  have heLp := Kallenberg.Internal.InfinitelyDivisible.eLpNorm_sub_mean_compoundPoisson hρmem m hm
  have hXae : AEMeasurable (fun ω ↦ ∫ x in A, f x ∂η ω) P := hLaw.aemeasurable
  have hmap : P.map (fun ω ↦ ∫ x in A, f x ∂η ω) = ρ.compoundPoisson := hLaw.map_eq
  have heLp1 :
      eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦ y - m) 2
          (P.map fun ω ↦ ∫ x in A, f x ∂η ω) =
        eLpNorm (fun ω ↦ (∫ x in A, f x ∂η ω) - m) 2 P := by
    rw [eLpNorm_map_measure (by fun_prop : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ y - m)
      (P.map fun ω ↦ ∫ x in A, f x ∂η ω)) hXae]
    rfl
  rw [hmap] at heLp1
  rw [show (fun ω ↦ (∫ x in A, f x ∂η ω) - ∫ x in A, f x ∂μ) =
      fun ω ↦ (∫ x in A, f x ∂η ω) - m from rfl]
  rw [← heLp1, heLp]
  congr 2
  have hρmem' : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ρ := hρmem
  have hnormint : ∫ y, ‖y‖ ^ 2 ∂ρ = ∫ x in A, ‖f x‖ ^ 2 ∂μ := by
    change ∫ y, ‖y‖ ^ 2 ∂((μ.restrict A).map f) = _
    rw [integral_map hf.aemeasurable (by fun_prop)]
  rw [hnormint]

/-- The mean of the integral with respect to a Poisson process. -/
lemma integral_setIntegral_poisson {Ω S F : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {η : Ω → Measure S} {μ : Measure S} {P : Measure Ω}
    (hη : IsPoissonProcess η μ P) {A : Set S} (hA : MeasurableSet A) {f : S → F} (hf : IntegrableOn f A μ) :
    Integrable (fun ω ↦ ∫ x in A, f x ∂η ω) P ∧ ∫ ω, ∫ x in A, f x ∂η ω ∂P = ∫ x in A, f x ∂μ := by
  let κ : Kernel Ω S := ⟨η, hη.measurable⟩
  have hκ : (κ ∘ₖ Kernel.const Unit P) () = μ := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hη
  have hi : Integrable (A.indicator f) ((κ ∘ₖ Kernel.const Unit P) ()) := by
    rw [hκ]
    exact hf.integrable_indicator hA
  have h1 : ∀ ω, ∫ x, A.indicator f x ∂κ ω = ∫ x in A, f x ∂η ω := fun ω ↦ integral_indicator hA
  have h2 := hi.integral_comp
  have h3 := Kernel.integral_comp hi
  simp only [h1, Kernel.const_apply] at h2 h3
  rw [hκ, integral_indicator hA] at h3
  exact ⟨h2, h3.symm⟩

/-- The jumps over a time interval `(a, b]` of a Poisson process with the intensity of a Lévy
measure `ν` form a Poisson process with intensity `(b - a) ν` on the nonzero vectors. -/
lemma isPoissonProcess_map_snd_restrict_Ioc {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure)
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η (levyIntensity ν) P) (a b : ℝ≥0) :
    IsPoissonProcess (fun ω ↦ ((η ω).restrict (Set.Ioc a b ×ˢ Set.univ)).map Prod.snd)
      ((b - a) • (ν.comap JumpVector.val)) P := by
  let E := EuclideanSpace ℝ (Fin d)
  have : SigmaFinite ν := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_isLevyMeasure hν
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have : SigmaFinite (ν.comap JumpVector.val) := sigmaFinite_comap_jumpVector_val ν
  have hAmeas : MeasurableSet (Set.Ioc a b ×ˢ (Set.univ : Set (JumpVector E))) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hprod := Measure.prod_restrict (μ := lebesgueNNReal) (ν := ν.comap JumpVector.val)
    (s := Set.Ioc a b) (t := Set.univ)
  rw [Measure.restrict_univ] at hprod
  have hint : ((levyIntensity ν).restrict (Set.Ioc a b ×ˢ Set.univ)).map Prod.snd =
      (b - a) • (ν.comap JumpVector.val) := by
    rw [levyIntensity, ← hprod, Measure.map_snd_prod, Measure.restrict_apply_univ,
      Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    ext s hs
    simp [Measure.smul_apply]
  have : SigmaFinite (((levyIntensity ν).restrict (Set.Ioc a b ×ˢ Set.univ)).map Prod.snd) := by
    rw [hint]
    infer_instance
  have hrest := Kallenberg.Internal.PointProcesses.isPoissonProcess_restrict hη hAmeas
  have hmap := Kallenberg.Internal.PointProcesses.isPoissonProcess_map_of_measurable
    (g := Prod.snd) measurable_snd hrest
  rwa [hint] at hmap

end Kallenberg.Internal.LevyProcesses
