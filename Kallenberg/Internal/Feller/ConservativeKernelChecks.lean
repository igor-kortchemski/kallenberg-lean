/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.UniformKilling
public import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks
public import Kallenberg.Internal.Feller.TransitionKernels

/-! # Auxiliary results: conservative semigroups and kernels; the kernels of uniform killing

Lemmas for the proofs of the statements of `Kallenberg.Feller.Operators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

section ConservativeKernels

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [T2Space S] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- For Feller kernels on the one-point compactification, the least upper bound occurring in the
definition of conservativity is the mass carried by the original space. -/
theorem isLUB_fellerKernel_range_coe {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    (hμ : HasFellerKernels T μ) (t : ℝ≥0) (x : S) :
    IsLUB {r | ∃ f : C₀(S, ℝ), (∀ y, f y ≤ 1) ∧ T t f x = r}
      (μ t x (Set.range ((↑) : S → OnePoint S))).toReal := by
  let _ : IsMarkovKernel (μ t) := hμ.isTransitionSemigroup.isMarkovKernel t
  have hrange : MeasurableSet (Set.range ((↑) : S → OnePoint S)) :=
    OnePoint.isOpen_range_coe.measurableSet
  have hint (f : C₀(S, ℝ)) : Integrable (fun z ↦ f.toOnePoint z) (μ t (x : OnePoint S)) :=
    BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact f.toOnePoint)
  have hle (f : C₀(S, ℝ)) (hf : ∀ y, f y ≤ 1) :
      T t f x ≤ (μ t x (Set.range ((↑) : S → OnePoint S))).toReal := by
    rw [hμ.apply_eq]
    calc
      (∫ z, f.toOnePoint z ∂μ t (x : OnePoint S)) ≤
          ∫ z, (Set.range ((↑) : S → OnePoint S)).indicator 1 z ∂μ t (x : OnePoint S) := by
        apply integral_mono (hint f) ((integrable_const (1 : ℝ)).indicator hrange)
        intro z
        induction z using OnePoint.rec with
        | infty => simp
        | coe y => simpa using hf y
      _ = (μ t x (Set.range ((↑) : S → OnePoint S))).toReal := by
        simpa [Measure.real] using
          (integral_indicator_one (μ := μ t (x : OnePoint S)) hrange)
  obtain ⟨u, hu, -, hev⟩ := exists_seq_tendsto_one S
  have hlim : Tendsto (fun n ↦ T t (u n) x) atTop
      (𝓝 (μ t x (Set.range ((↑) : S → OnePoint S))).toReal) := by
    have hlim' : Tendsto (fun n ↦ ∫ z, (u n).toOnePoint z ∂μ t (x : OnePoint S)) atTop
        (𝓝 (∫ z, (Set.range ((↑) : S → OnePoint S)).indicator 1 z ∂μ t (x : OnePoint S))) := by
      apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      · intro n
        exact (hint (u n)).aestronglyMeasurable
      · exact integrable_const _
      · intro n
        filter_upwards with z
        induction z using OnePoint.rec with
        | infty => simp
        | coe y =>
            change |(u n) y| ≤ 1
            rw [abs_of_nonneg (hu n y).1]
            exact (hu n y).2
      · filter_upwards with z
        induction z using OnePoint.rec with
        | infty => simp
        | coe y =>
            obtain ⟨N, hN⟩ := hev y
            apply tendsto_const_nhds.congr'
            filter_upwards [eventually_ge_atTop N] with n hn
            simp [hN n hn]
    simpa only [hμ.apply_eq, integral_indicator_one hrange, Measure.real] using hlim'
  refine ⟨fun r hr ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ := hr
    exact hle f hf
  · apply le_of_tendsto hlim
    filter_upwards with n
    exact hb ⟨u n, fun y ↦ (hu n y).2, rfl⟩

/-- Check of `IsConservativeSemigroup`: if `T` has the transition kernels `μ_t` on `S ∪ {∞}`, it is
conservative iff no mass goes from `S` to the added point `∞`. -/
theorem isConservativeSemigroup_iff_measure_infty {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    (hμ : HasFellerKernels T μ) :
    IsConservativeSemigroup T ↔ ∀ t (x : S), μ t x {OnePoint.infty} = 0 := by
  have hrange : MeasurableSet (Set.range ((↑) : S → OnePoint S)) :=
    OnePoint.isOpen_range_coe.measurableSet
  constructor
  · intro h t x
    let _ : IsMarkovKernel (μ t) := hμ.isTransitionSemigroup.isMarkovKernel t
    rw [← OnePoint.compl_range_coe, prob_compl_eq_zero_iff hrange]
    apply (ENNReal.toReal_eq_one_iff _).mp
    exact (isLUB_fellerKernel_range_coe hμ t x).unique (h t x)
  · intro h t x
    let _ : IsMarkovKernel (μ t) := hμ.isTransitionSemigroup.isMarkovKernel t
    have hmass : μ t x (Set.range ((↑) : S → OnePoint S)) = 1 := by
      rw [← prob_compl_eq_zero_iff hrange, OnePoint.compl_range_coe]
      exact h t x
    simpa [hmass] using isLUB_fellerKernel_range_coe hμ t x

end ConservativeKernels

section KernelsOnStateSpace

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [T2Space S] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} [MeasurableSpace S] [BorelSpace S]

private lemma isConservativeSemigroup_of_isTransitionSemigroup
    {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ)
    (hrep : ∀ t (f : C₀(S, ℝ)) (x : S), T t f x = (μ t).transitionOp f x) :
    IsConservativeSemigroup T := by
  intro t x
  let _ : IsMarkovKernel (μ t) := hμ.isMarkovKernel t
  have hint (f : C₀(S, ℝ)) : Integrable (fun z ↦ f z) (μ t x) :=
    BoundedContinuousFunction.integrable _ f.toBCF
  obtain ⟨u, hu, -, hev⟩ := exists_seq_tendsto_one S
  have hlim : Tendsto (fun n ↦ T t (u n) x) atTop (𝓝 1) := by
    have hlim' : Tendsto (fun n ↦ ∫ y, u n y ∂μ t x) atTop (𝓝 (∫ _, (1 : ℝ) ∂μ t x)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      · intro n
        exact (hint (u n)).aestronglyMeasurable
      · exact integrable_const _
      · intro n
        filter_upwards with y
        change ‖u n y‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hu n y).1]
        exact (hu n y).2
      · filter_upwards with y
        obtain ⟨N, hN⟩ := hev y
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop N] with n hn
        exact (hN n hn).symm
    simpa only [hrep, Kernel.transitionOp, integral_const, probReal_univ, one_smul] using hlim'
  refine ⟨?_, fun b hb ↦ le_of_tendsto hlim ?_⟩
  · rintro r ⟨f, hf, rfl⟩
    rw [hrep]
    calc
      (μ t).transitionOp f x ≤ ∫ _, (1 : ℝ) ∂μ t x := by
        apply integral_mono (hint f) (integrable_const _)
        exact hf
      _ = 1 := by simp
  · filter_upwards with n
    exact hb ⟨u n, fun y ↦ (hu n y).2, rfl⟩

/-- Check of `IsConservativeSemigroup`: a Feller semigroup is conservative iff it is given by a
transition semigroup of probability kernels on `S` itself, without an added point. -/
theorem isConservativeSemigroup_iff_exists_kernel (hT : IsFellerSemigroup T) :
    IsConservativeSemigroup T ↔ ∃ μ : ℝ≥0 → Kernel S S, Kernel.IsTransitionSemigroup μ ∧
      ∀ t (f : C₀(S, ℝ)) (x : S), T t f x = (μ t).transitionOp f x := by
  constructor
  · intro hc
    borelize (OnePoint S)
    obtain ⟨μ, hμ, -⟩ := existsUnique_hasFellerKernels hT
    let e : MeasurableEmbedding ((↑) : S → OnePoint S) :=
      OnePoint.isOpenEmbedding_coe.measurableEmbedding
    have hrange : MeasurableSet (Set.range ((↑) : S → OnePoint S)) :=
      OnePoint.isOpen_range_coe.measurableSet
    have hzero : ∀ t (x : S), μ t x {OnePoint.infty} = 0 :=
      (isConservativeSemigroup_iff_measure_infty hμ).mp hc
    have hmass (t : ℝ≥0) (x : S) : μ t x (Set.range ((↑) : S → OnePoint S)) = 1 := by
      let _ : IsMarkovKernel (μ t) := hμ.isTransitionSemigroup.isMarkovKernel t
      rw [← prob_compl_eq_zero_iff hrange, OnePoint.compl_range_coe]
      exact hzero t x
    have hae (t : ℝ≥0) (x : S) : ∀ᵐ z ∂μ t (x : OnePoint S),
        z ∈ Set.range ((↑) : S → OnePoint S) := by
      rw [ae_iff]
      change μ t x (Set.range ((↑) : S → OnePoint S))ᶜ = 0
      rw [OnePoint.compl_range_coe]
      exact hzero t x
    let ν : ℝ≥0 → Kernel S S := fun t ↦
      ((μ t).comap ((↑) : S → OnePoint S) e.measurable).comapRight e
    have hcomap_lintegral (t : ℝ≥0) (x : S) (g : OnePoint S → ℝ≥0∞) :
        (∫⁻ y : S, g (y : OnePoint S) ∂Measure.comap ((↑) : S → OnePoint S) (μ t x)) =
          ∫⁻ z, g z ∂μ t x := by
      rw [← e.lintegral_map, e.map_comap, Measure.restrict_eq_self_of_ae_mem (hae t x)]
    have hcomap_integral (t : ℝ≥0) (x : S) (g : OnePoint S → ℝ) :
        (∫ y : S, g (y : OnePoint S) ∂Measure.comap ((↑) : S → OnePoint S) (μ t x)) =
          ∫ z, g z ∂μ t x := by
      rw [← e.integral_map, e.map_comap, Measure.restrict_eq_self_of_ae_mem (hae t x)]
    refine ⟨ν, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro t
      let _ : IsMarkovKernel (μ t) := hμ.isTransitionSemigroup.isMarkovKernel t
      exact Kernel.IsMarkovKernel.comapRight _ e (hmass t)
    · ext x B hB
      simp only [ν, Kernel.comapRight_apply' _ _ _ hB, Kernel.comap_apply']
      change μ 0 (x : OnePoint S) (((↑) : S → OnePoint S) '' B) = Kernel.id x B
      rw [hμ.isTransitionSemigroup.zero]
      simp [Kernel.id_apply, Measure.dirac_apply' _ hB,
        Measure.dirac_apply' _ (e.measurableSet_image.mpr hB)]
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem (e.injective.mem_set_image.mpr hx), Set.indicator_of_mem hx]
        change (1 : ℝ≥0∞) = 1
        rfl
      · rw [Set.indicator_of_notMem (fun hxi ↦ hx (e.injective.mem_set_image.mp hxi)),
          Set.indicator_of_notMem hx]
    · intro s t
      ext x B hB
      rw [Kernel.comp_apply' _ _ _ hB]
      simp only [ν, Kernel.comapRight_apply' _ _ _ hB, Kernel.comap_apply']
      change μ (s + t) (x : OnePoint S) (((↑) : S → OnePoint S) '' B) =
        ∫⁻ y : S, μ t (y : OnePoint S) (((↑) : S → OnePoint S) '' B)
          ∂Measure.comap ((↑) : S → OnePoint S) (μ s x)
      rw [hμ.isTransitionSemigroup.add,
        Kernel.comp_apply' _ _ _ (e.measurableSet_image.mpr hB)]
      exact (hcomap_lintegral s x (fun z ↦ μ t z (((↑) : S → OnePoint S) '' B))).symm
    · intro t f x
      simp only [ν, Kernel.transitionOp, Kernel.comapRight_apply, Kernel.comap_apply]
      rw [hμ.apply_eq]
      symm
      simpa using hcomap_integral t x f.toOnePoint
  · rintro ⟨μ, hμ, hrep⟩
    exact isConservativeSemigroup_of_isTransitionSemigroup hμ hrep

end KernelsOnStateSpace

section UniformKillingKernels

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

private noncomputable def uniformKillingKernel (c t : ℝ≥0) : Kernel (OnePoint S) (OnePoint S) where
  toFun x := ENNReal.ofReal (Real.exp (-(c * t))) • Measure.dirac x +
    ENNReal.ofReal (1 - Real.exp (-(c * t))) • Measure.dirac OnePoint.infty
  measurable' := by
    apply Measure.measurable_measure.mpr
    intro B hB
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
    fun_prop

omit [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [T2Space S] [BorelSpace (OnePoint S)] in
private lemma uniformKillingKernel_apply (c t : ℝ≥0) (x : OnePoint S) :
    uniformKillingKernel c t x = ENNReal.ofReal (Real.exp (-(c * t))) • Measure.dirac x +
      ENNReal.ofReal (1 - Real.exp (-(c * t))) • Measure.dirac OnePoint.infty := by
  change (uniformKillingKernel c t).toFun x = _
  rfl

private lemma uniformKilling_exp_nonneg (c t : ℝ≥0) : 0 ≤ Real.exp (-(c * t)) := (Real.exp_pos _).le

private lemma uniformKilling_one_sub_exp_nonneg (c t : ℝ≥0) :
    0 ≤ 1 - Real.exp (-(c * t)) := by
  apply sub_nonneg.mpr
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

private lemma uniformKilling_weights_add (c t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-(c * t))) + ENNReal.ofReal (1 - Real.exp (-(c * t))) = 1 := by
  rw [← ENNReal.ofReal_add (uniformKilling_exp_nonneg c t) (uniformKilling_one_sub_exp_nonneg c t),
    add_sub_cancel, ENNReal.ofReal_one]

private lemma uniformKilling_exp_mul (c s t : ℝ≥0) :
    Real.exp (-(c * s)) * Real.exp (-(c * t)) = Real.exp (-(c * (s + t))) := by
  rw [← Real.exp_add]
  congr 1
  ring

private lemma uniformKilling_weights_mul (c s t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-(c * s))) * ENNReal.ofReal (Real.exp (-(c * t))) =
      ENNReal.ofReal (Real.exp (-(c * (s + t)))) := by
  rw [← ENNReal.ofReal_mul (uniformKilling_exp_nonneg c s), uniformKilling_exp_mul]

private lemma uniformKilling_weights_comp (c s t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-(c * s))) * ENNReal.ofReal (1 - Real.exp (-(c * t))) +
        ENNReal.ofReal (1 - Real.exp (-(c * s))) =
      ENNReal.ofReal (1 - Real.exp (-(c * (s + t)))) := by
  rw [← ENNReal.ofReal_mul (uniformKilling_exp_nonneg c s),
    ← ENNReal.ofReal_add (mul_nonneg (uniformKilling_exp_nonneg c s)
      (uniformKilling_one_sub_exp_nonneg c t)) (uniformKilling_one_sub_exp_nonneg c s)]
  congr 1
  rw [← uniformKilling_exp_mul]
  ring

private noncomputable local instance uniformKillingKernel_isMarkov (c t : ℝ≥0) :
    IsMarkovKernel (uniformKillingKernel c t : Kernel (OnePoint S) (OnePoint S)) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  simp only [uniformKillingKernel_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  exact uniformKilling_weights_add c t

omit [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [T2Space S] [BorelSpace (OnePoint S)] in
private lemma uniformKillingKernel_infty (c t : ℝ≥0) :
    uniformKillingKernel (S := S) c t OnePoint.infty = Measure.dirac OnePoint.infty := by
  rw [uniformKillingKernel_apply, ← add_smul, uniformKilling_weights_add, one_smul]

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
private lemma uniformKillingKernel_zero (c : ℝ≥0) :
    (uniformKillingKernel c 0 : Kernel (OnePoint S) (OnePoint S)) = Kernel.id := by
  ext x B hB
  simp [uniformKillingKernel_apply, Kernel.id_apply]

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
private lemma uniformKillingKernel_integral (c t : ℝ≥0) (f : C₀(S, ℝ)) (x : S) :
    (∫ y, f.toOnePoint y ∂uniformKillingKernel c t (x : OnePoint S)) =
      Real.exp (-(c * t)) * f x := by
  rw [uniformKillingKernel_apply, integral_add_measure]
  · rw [integral_smul_measure, integral_smul_measure]
    simp [ENNReal.toReal_ofReal (uniformKilling_exp_nonneg c t)]
  · exact (BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact f.toOnePoint)).smul_measure ENNReal.ofReal_ne_top
  · exact (BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact f.toOnePoint)).smul_measure ENNReal.ofReal_ne_top

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
private lemma uniformKillingKernel_add (c s t : ℝ≥0) :
    uniformKillingKernel (S := S) c (s + t) =
      uniformKillingKernel c t ∘ₖ uniformKillingKernel c s := by
  ext x B hB
  rw [Kernel.comp_apply' _ _ _ hB]
  simp only [uniformKillingKernel_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, Measure.dirac_apply' _ hB]
  rw [mul_add, ← mul_assoc, uniformKilling_weights_mul, ← add_mul,
    uniformKilling_weights_add, one_mul, ← mul_assoc, add_assoc, ← add_mul,
    uniformKilling_weights_comp]
  simp only [NNReal.coe_add]

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
private lemma hasFellerKernels_uniformKillingKernel (c : ℝ≥0) :
    HasFellerKernels (uniformKilling S c) (uniformKillingKernel c) := by
  refine {
    isTransitionSemigroup := {
      isMarkovKernel := fun t ↦ inferInstance
      zero := uniformKillingKernel_zero c
      add := uniformKillingKernel_add c }
    apply_eq := ?_
    absorbing_infty := uniformKillingKernel_infty c }
  intro t f x
  rw [uniformKillingKernel_integral]
  simp [uniformKilling]

/-- Check of `HasFellerKernels`: uniform killing at rate `c` has transition kernels on `S ∪ {∞}`,
and they are `μ_t(x, ·) = e^{-c t} δ_x + (1 - e^{-c t}) δ_∞`. -/
theorem hasFellerKernels_uniformKilling_iff (c : ℝ≥0) :
    (∃ μ, HasFellerKernels (uniformKilling S c) μ) ∧
      ∀ μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S), HasFellerKernels (uniformKilling S c) μ ↔
        ∀ t x, μ t x = ENNReal.ofReal (Real.exp (-(c * t))) • Measure.dirac x +
          ENNReal.ofReal (1 - Real.exp (-(c * t))) • Measure.dirac OnePoint.infty := by
  let ν : ℝ≥0 → Kernel (OnePoint S) (OnePoint S) := uniformKillingKernel c
  have hν : HasFellerKernels (uniformKilling S c) ν := hasFellerKernels_uniformKillingKernel c
  refine ⟨⟨ν, hν⟩, fun μ ↦ ⟨?_, ?_⟩⟩
  · intro hμ
    have heq : μ = ν := (existsUnique_hasFellerKernels (isFellerSemigroup_uniformKilling c)).unique hμ hν
    intro t x
    rw [heq]
    exact uniformKillingKernel_apply c t x
  · intro h
    have heq : μ = ν := by
      funext t
      apply Kernel.ext
      intro x
      exact (h t x).trans (uniformKillingKernel_apply c t x).symm
    rwa [heq]

end UniformKillingKernels

end Kallenberg.Internal.Feller
