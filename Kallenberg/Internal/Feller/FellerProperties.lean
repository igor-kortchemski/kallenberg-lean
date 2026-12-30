/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Markov.ProcessLaws

/-! # Auxiliary results ([kallenberg2021], 17.3: the Feller properties (F1) and (F2))

Lemmas for the proofs of the statements of `Kallenberg.Feller.Properties`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

/-! ### Auxiliary lemmas for transition operators on `C₀(S, ℝ)` -/

/-- The transition operator of a probability kernel is additive on `C₀(S, ℝ)`. -/
private lemma transitionOp_add {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (f g : C₀(S, ℝ)) (x : S) :
    κ.transitionOp (⇑(f + g)) x = κ.transitionOp f x + κ.transitionOp g x := by
  simp only [Kernel.transitionOp, ZeroAtInftyContinuousMap.coe_add, Pi.add_apply]
  exact integral_add (f.toBCF.integrable (κ x)) (g.toBCF.integrable (κ x))

/-- The transition operator of a probability kernel is homogeneous on `C₀(S, ℝ)`. -/
private lemma transitionOp_smul {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (c : ℝ) (f : C₀(S, ℝ)) (x : S) :
    κ.transitionOp (⇑(c • f)) x = c * κ.transitionOp f x := by
  simp only [Kernel.transitionOp, ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply]
  rw [integral_smul]
  simp

/-- The uniform norm of a `C₀` function representing a transition operator is bounded by that of its
argument. -/
private lemma norm_transitionOp_choose_le {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (f g : C₀(S, ℝ)) (h : ∀ x, g x = κ.transitionOp f x) :
    ‖g‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  rw [BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro x
  change ‖g x‖ ≤ ‖f‖
  rw [h x]
  change ‖∫ y, f y ∂κ x‖ ≤ ‖f‖
  have hle := BoundedContinuousFunction.norm_integral_le_norm (κ x) f.toBCF
  simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using hle

/-- The linear map on `C₀(S, ℝ)` obtained by choosing the continuous representative of each
transition operator. -/
private noncomputable def transitionOpCLM {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {μ : ℝ≥0 → Kernel S S} [∀ t, IsMarkovKernel (μ t)]
    (hF1 : ∀ t (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x, g x = (μ t).transitionOp f x)
    (t : ℝ≥0) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => (hF1 t f).choose
      map_add' := fun f g => ZeroAtInftyContinuousMap.ext fun x => by
        simp only [ZeroAtInftyContinuousMap.coe_add, Pi.add_apply]
        rw [(hF1 t (f + g)).choose_spec x, (hF1 t f).choose_spec x, (hF1 t g).choose_spec x]
        exact transitionOp_add (μ t) f g x
      map_smul' := fun c f => ZeroAtInftyContinuousMap.ext fun x => by
        simp only [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [(hF1 t (c • f)).choose_spec x, (hF1 t f).choose_spec x]
        exact transitionOp_smul (μ t) c f x }
    1
    (fun f => by
      rw [one_mul]
      exact norm_transitionOp_choose_le (μ t) f _ (hF1 t f).choose_spec)

/-- The value of `transitionOpCLM` at a function. -/
private lemma transitionOpCLM_apply {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {μ : ℝ≥0 → Kernel S S} [∀ t, IsMarkovKernel (μ t)]
    (hF1 : ∀ t (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x, g x = (μ t).transitionOp f x)
    (t : ℝ≥0) (f : C₀(S, ℝ)) :
    transitionOpCLM hF1 t f = (hF1 t f).choose := rfl

/-- `transitionOpCLM` has norm at most `1`. -/
private lemma transitionOpCLM_norm_le {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {μ : ℝ≥0 → Kernel S S} [∀ t, IsMarkovKernel (μ t)]
    (hF1 : ∀ t (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x, g x = (μ t).transitionOp f x)
    (t : ℝ≥0) : ‖transitionOpCLM hF1 t‖ ≤ 1 := by
  unfold transitionOpCLM
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- [kallenberg2021], before Lemma 17.3: a transition semigroup `μ` of probability kernels on `S`
gives a Feller semigroup on `C₀(S)` iff (F1) `T_t` maps `C₀(S)` into itself for every `t`, and (F2)
`T_t f (x) → f(x)` as `t → 0`, for all `f ∈ C₀(S)` and `x ∈ S`. -/
theorem exists_isFellerSemigroup_iff {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
    [T2Space S] [MeasurableSpace S] [BorelSpace S] {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ) :
    (∃ T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), IsFellerSemigroup T ∧
        ∀ t (f : C₀(S, ℝ)) (x : S), T t f x = (μ t).transitionOp f x) ↔
      (∀ t (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x, g x = (μ t).transitionOp f x) ∧
        ∀ (f : C₀(S, ℝ)) (x : S), Tendsto (fun t ↦ (μ t).transitionOp f x) (𝓝 0) (𝓝 (f x)) := by
  constructor
  · rintro ⟨T, hT, hTeq⟩
    refine ⟨fun t f => ⟨T t f, fun x => ?_⟩, fun f x => ?_⟩
    · rw [hTeq]
    · simpa only [hTeq] using hT.tendsto_zero f x
  · rintro ⟨hF1, hF2⟩
    have hmarkov : ∀ t, IsMarkovKernel (μ t) := hμ.isMarkovKernel
    let T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) := fun t => transitionOpCLM hF1 t
    refine ⟨T, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · apply ContinuousLinearMap.ext
        intro f
        apply ZeroAtInftyContinuousMap.ext
        intro x
        rw [show T 0 = transitionOpCLM hF1 0 from rfl, transitionOpCLM_apply,
          (hF1 0 f).choose_spec x, hμ.zero]
        change (Kernel.id).transitionOp (⇑f) x = f x
        rw [Kernel.transitionOp, Kernel.id_apply]
        exact integral_dirac' (fun y => f y) x f.continuous.measurable.stronglyMeasurable
      · intro s t
        apply ContinuousLinearMap.ext
        intro f
        apply ZeroAtInftyContinuousMap.ext
        intro x
        change (transitionOpCLM hF1 (s + t) f) x =
          (transitionOpCLM hF1 s (transitionOpCLM hF1 t f)) x
        rw [transitionOpCLM_apply, (hF1 (s + t) f).choose_spec x,
          transitionOpCLM_apply, (hF1 s (transitionOpCLM hF1 t f)).choose_spec x]
        have hTt : (⇑(transitionOpCLM hF1 t f) : S → ℝ) = fun y => (μ t).transitionOp f y :=
          funext fun y => by rw [transitionOpCLM_apply, (hF1 t f).choose_spec y]
        rw [hTt, hμ.add s t, Kernel.transitionOp, Kernel.transitionOp]
        have : IsProbabilityMeasure ((μ t ∘ₖ μ s) x) := inferInstance
        rw [Kernel.integral_comp (κ := μ s) (η := μ t) (a := x) (f := fun z => f z)
          (f.toBCF.integrable ((μ t ∘ₖ μ s) x))]
        rfl
      · intro t f hf x
        rw [show T t = transitionOpCLM hF1 t from rfl, transitionOpCLM_apply,
          (hF1 t f).choose_spec x, Kernel.transitionOp]
        exact integral_nonneg fun y => hf y
      · intro t
        exact transitionOpCLM_norm_le hF1 t
      · intro f x
        have h : (fun t => T t f x) = fun t => (μ t).transitionOp f x := by
          funext t
          rw [show T t = transitionOpCLM hF1 t from rfl, transitionOpCLM_apply,
            (hF1 t f).choose_spec x]
        rw [h]
        exact hF2 f x
    · intro t f x
      rw [show T t = transitionOpCLM hF1 t from rfl, transitionOpCLM_apply,
        (hF1 t f).choose_spec x]

private lemma map_eq_kernel_apply {S : Type*} [MeasurableSpace S]
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)}
    {P : ∀ x, Measure (Ω x)} [∀ x, IsProbabilityMeasure (P x)]
    {μ : ℝ≥0 → Kernel S S} {𝓕 : ∀ x, Filtration ℝ≥0 (m x)}
    {X : ∀ x, ℝ≥0 → Ω x → S}
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x)
    (x : S) (t : ℝ≥0) :
    (P x).map (X x t) = μ t x := by
  have h := Kallenberg.map_eq_bind_initial (μ := μ) (X := X x) (𝓕 := 𝓕 x) (P := P x) (hX x) t
  rw [h, h0 x]
  exact Measure.dirac_bind (μ t).measurable x

private lemma aemeasurable_of_hasTransitionKernels {S : Type*} [MeasurableSpace S]
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)}
    {P : ∀ x, Measure (Ω x)}
    {μ : ℝ≥0 → Kernel S S} {𝓕 : ∀ x, Filtration ℝ≥0 (m x)}
    {X : ∀ x, ℝ≥0 → Ω x → S}
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (x : S) (t : ℝ≥0) : AEMeasurable (X x t) (P x) := by
  have hmeas : Measurable (X x t) := ((hX x).adapted t).mono ((𝓕 x).le t) le_rfl
  exact hmeas.aemeasurable

private lemma integral_comp_eq_transitionOp {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)}
    {P : ∀ x, Measure (Ω x)} [∀ x, IsProbabilityMeasure (P x)]
    {μ : ℝ≥0 → Kernel S S} {𝓕 : ∀ x, Filtration ℝ≥0 (m x)}
    {X : ∀ x, ℝ≥0 → Ω x → S}
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x)
    (x : S) (t : ℝ≥0) (f : C(S, ℝ)) :
    ∫ ω, f (X x t ω) ∂P x = (μ t).transitionOp f x := by
  unfold Kernel.transitionOp
  rw [← map_eq_kernel_apply hX h0 x t]
  exact (integral_map (aemeasurable_of_hasTransitionKernels hX x t)
    (f.continuous.aestronglyMeasurable)).symm

private lemma probabilityMeasure_mk_eq {S : Type*} [MeasurableSpace S] (m : Measure S)
    [IsProbabilityMeasure m] (h : IsProbabilityMeasure m) :
    (⟨m, h⟩ : ProbabilityMeasure S) = m.toProbabilityMeasure := by
  change (⟨m, h⟩ : { μ : Measure S // IsProbabilityMeasure μ }) =
    (⟨m, inferInstance⟩ : { μ : Measure S // IsProbabilityMeasure μ })
  rfl

private lemma continuous_probabilityMeasure_kernel {S : Type*} [MetricSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] {μ : ℝ≥0 → Kernel S S} {t : ℝ≥0} [IsMarkovKernel (μ t)]
    (hcont : ∀ (f : C(S, ℝ)), Continuous ((μ t).transitionOp f)) :
    Continuous fun x : S => (μ t x).toProbabilityMeasure := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro f
  change Continuous fun x : S => (μ t).transitionOp f x
  exact hcont f

private lemma integrable_min_dist_one {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)}
    [∀ x, IsProbabilityMeasure (P x)] {μ : ℝ≥0 → Kernel S S}
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (x : S) (t : ℝ≥0) :
    Integrable (fun ω : Ω x => min (dist (X x t ω) x) 1) (P x) := by
  refine Integrable.of_bound ?_ 1 ?_
  · have hmeasX : Measurable (X x t) := ((hX x).adapted t).mono ((𝓕 x).le t) le_rfl
    have hmeas_dist : Measurable (fun ω : Ω x => dist (X x t ω) x) :=
      (continuous_id.dist continuous_const).measurable.comp hmeasX
    exact (hmeas_dist.min measurable_const).aestronglyMeasurable
  · filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact min_le_right _ _
    · exact le_min dist_nonneg zero_le_one

private lemma integrable_comp_continuousMap {S : Type*} [MetricSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S]
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)}
    [∀ x, IsProbabilityMeasure (P x)] {μ : ℝ≥0 → Kernel S S}
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (x : S) (t : ℝ≥0) (f : C(S, ℝ)) :
    Integrable (fun ω : Ω x => f (X x t ω)) (P x) := by
  let g : BoundedContinuousFunction S ℝ := BoundedContinuousFunction.mkOfCompact f
  refine Integrable.of_bound ?_ ‖g‖ ?_
  · have hmeasX : Measurable (X x t) := ((hX x).adapted t).mono ((𝓕 x).le t) le_rfl
    exact (f.continuous.measurable.comp hmeasX).aestronglyMeasurable
  · filter_upwards with ω
    simpa [g] using g.norm_coe_le_norm (X x t ω)

/-- [kallenberg2021], Lemma 17.3, (F1) ⇔ (i): let `μ` be a transition semigroup of probability
kernels on a compact metric space, and for every state `x` let `X^x` be a Markov process with
transition kernels `μ`, started from `x`. Then `T_t` maps `C(S)` into itself for every `t` iff
`X_t^x → X_t^y` in distribution as `x → y`, for all `t` and `y`. The processes can live on different
spaces. They exist by Theorem 11.4. -/
theorem continuous_transitionOp_iff_tendstoInDistribution {S : Type*} [MetricSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] {μ : ℝ≥0 → Kernel S S}
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)} [∀ x, IsProbabilityMeasure (P x)]
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    (hμ : Kernel.IsTransitionSemigroup μ)
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x) :
    (∀ t (f : C(S, ℝ)), Continuous ((μ t).transitionOp f)) ↔
      ∀ t y, TendstoInDistribution (fun x ↦ X x t) (𝓝 y) (X y t) P (P y) := by
  have hmarkov : ∀ t, IsMarkovKernel (μ t) := hμ.isMarkovKernel
  constructor
  · intro hcont t y
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact aemeasurable_of_hasTransitionKernels hX x t
    · exact aemeasurable_of_hasTransitionKernels hX y t
    · have hpm := continuous_probabilityMeasure_kernel (hcont t)
      have ht : Tendsto (fun x : S => (μ t x).toProbabilityMeasure) (𝓝 y)
          (𝓝 ((μ t y).toProbabilityMeasure)) := hpm.continuousAt
      have hfun : (fun n : S => (⟨(P n).map (X n t), inferInstance⟩ : ProbabilityMeasure S))
          = fun x : S => (μ t x).toProbabilityMeasure := by
        funext x
        exact (probabilityMeasure_mk_eq ((P x).map (X x t)) _).trans
          ((Measure.toProbabilityMeasure_inj _ _).mpr (map_eq_kernel_apply hX h0 x t))
      have hlim : (⟨(P y).map (X y t), inferInstance⟩ : ProbabilityMeasure S)
          = (μ t y).toProbabilityMeasure :=
        (probabilityMeasure_mk_eq ((P y).map (X y t)) _).trans
          ((Measure.toProbabilityMeasure_inj _ _).mpr (map_eq_kernel_apply hX h0 y t))
      rw [hfun, hlim]
      exact ht
  · intro hdist t f
    rw [continuous_iff_continuousAt]
    intro y
    have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto (E := S) ℝ
      (hdist t y).forall_aemeasurable (hdist t y).aemeasurable_limit).mp (hdist t y)
      (BoundedContinuousFunction.mkOfCompact f)
    have h2 : (fun x => ∫ ω, (BoundedContinuousFunction.mkOfCompact f) (X x t ω) ∂P x)
        = fun x => (μ t).transitionOp f x := by
      funext x
      exact integral_comp_eq_transitionOp hX h0 x t f
    rw [h2] at h1
    have hlim : (∫ ω, (BoundedContinuousFunction.mkOfCompact f) (X y t ω) ∂P y) =
        (μ t).transitionOp f y := integral_comp_eq_transitionOp hX h0 y t f
    rwa [hlim] at h1

/-- [kallenberg2021], Lemma 17.3, (F2) ⇔ (ii): with the same `μ` and `X^x`, `T_t f (x) → f(x)` as
`t → 0` for all `f ∈ C(S)` and `x ∈ S` iff `X_t^x → x` in probability as `t → 0`, for all `x`. -/
theorem tendsto_transitionOp_iff_tendstoInMeasure {S : Type*} [MetricSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] {μ : ℝ≥0 → Kernel S S}
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)} [∀ x, IsProbabilityMeasure (P x)]
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    (hμ : Kernel.IsTransitionSemigroup μ)
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x) :
    (∀ (f : C(S, ℝ)) (x : S), Tendsto (fun t ↦ (μ t).transitionOp f x) (𝓝 0) (𝓝 (f x))) ↔
      ∀ x, TendstoInMeasure (P x) (X x) (𝓝 0) fun _ ↦ x := by
  have hmarkov : ∀ t, IsMarkovKernel (μ t) := hμ.isMarkovKernel
  constructor
  · intro hF2 x
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    let δ : ℝ := min ε 1
    have hδpos : 0 < δ := lt_min hε zero_lt_one
    have hδle_eps : δ ≤ ε := min_le_left _ _
    have hδle_one : δ ≤ 1 := min_le_right _ _
    let f : C(S, ℝ) :=
      ⟨fun y => min (dist y x) 1, (continuous_id.dist continuous_const).min continuous_const⟩
    have hfx : f x = 0 := by simp [f]
    have hbound : ∀ t : ℝ≥0,
        (P x).real {ω | ε ≤ dist (X x t ω) x} ≤ δ⁻¹ * (μ t).transitionOp f x := by
      intro t
      let A : Set (Ω x) := {ω | ε ≤ dist (X x t ω) x}
      let B : Set (Ω x) := {ω | δ ≤ min (dist (X x t ω) x) 1}
      have hmeasX : Measurable (X x t) := ((hX x).adapted t).mono ((𝓕 x).le t) le_rfl
      have hmeas_dist : Measurable (fun ω : Ω x => dist (X x t ω) x) :=
        (continuous_id.dist continuous_const).measurable.comp hmeasX
      have hmeasB : MeasurableSet B :=
        (hmeas_dist.min measurable_const) (measurableSet_Ici)
      have hAB : A ⊆ B := by
        intro ω hω
        exact le_min (le_trans hδle_eps hω) hδle_one
      have hle_measure : (P x).real A ≤ (P x).real B := measureReal_mono hAB
      have hmarkov_ineq := mul_meas_ge_le_integral_of_nonneg
        (μ := P x) (f := fun ω : Ω x => min (dist (X x t ω) x) 1)
        (Eventually.of_forall fun ω => le_min dist_nonneg zero_le_one)
        (integrable_min_dist_one hX x t) δ
      have hint : ∫ ω, min (dist (X x t ω) x) 1 ∂P x = (μ t).transitionOp f x :=
        integral_comp_eq_transitionOp hX h0 x t f
      have hB_le : (P x).real B ≤ δ⁻¹ * (μ t).transitionOp f x := by
        have hmult : δ * (P x).real B ≤ (μ t).transitionOp f x := by
          rw [hint] at hmarkov_ineq
          exact hmarkov_ineq
        have hmul := mul_le_mul_of_nonneg_left hmult (inv_nonneg.mpr hδpos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hδpos.ne', one_mul] at hmul
      exact hle_measure.trans hB_le
    have hlim : Tendsto (fun t : ℝ≥0 => (μ t).transitionOp f x) (𝓝 0) (𝓝 0) := by
      simpa [hfx] using hF2 f x
    have hprod : Tendsto (fun t : ℝ≥0 => δ⁻¹ * (μ t).transitionOp f x) (𝓝 0) (𝓝 0) := by
      simpa using hlim.const_mul δ⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod ?_ ?_
    · intro t
      exact measureReal_nonneg
    · intro t
      exact hbound t
  · intro htim f x
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ :=
      (Metric.continuousAt_iff.mp f.continuous.continuousAt) (ε / 2) (half_pos hε)
    let g : BoundedContinuousFunction S ℝ := BoundedContinuousFunction.mkOfCompact f
    let M : ℝ := ‖g‖
    have hM_nonneg : 0 ≤ M := norm_nonneg g
    have hM_bound : ∀ y : S, dist (f y) (f x) ≤ 2 * M := by
      intro y
      have hy : |f y| ≤ M := by
        simpa [g, M, Real.norm_eq_abs] using g.norm_coe_le_norm y
      have hx : |f x| ≤ M := by
        simpa [g, M, Real.norm_eq_abs] using g.norm_coe_le_norm x
      rw [Real.dist_eq]
      calc |f y - f x| ≤ |f y| + |f x| := abs_sub _ _
        _ ≤ M + M := add_le_add hy hx
        _ = 2 * M := by ring
    have hdist_bound : ∀ t : ℝ≥0,
        dist ((μ t).transitionOp f x) (f x) ≤
          ε / 2 + 2 * M * (P x).real {ω | δ ≤ dist (X x t ω) x} := by
      intro t
      let B : Set (Ω x) := {ω | δ ≤ dist (X x t ω) x}
      have hmeasX : Measurable (X x t) := ((hX x).adapted t).mono ((𝓕 x).le t) le_rfl
      have hmeasB : MeasurableSet B :=
        ((continuous_id.dist continuous_const).measurable.comp hmeasX) measurableSet_Ici
      have hcomp_int : Integrable (fun ω : Ω x => f (X x t ω)) (P x) :=
        integrable_comp_continuousMap hX x t f
      have hconst_int : Integrable (fun _ : Ω x => f x) (P x) := integrable_const _
      have hsub_int : Integrable (fun ω : Ω x => f (X x t ω) - f x) (P x) :=
        hcomp_int.sub hconst_int
      have hdiff : (μ t).transitionOp f x - f x =
          ∫ ω, (f (X x t ω) - f x) ∂P x := by
        calc (μ t).transitionOp f x - f x
            = ∫ ω, f (X x t ω) ∂P x - ∫ ω, (f x : ℝ) ∂P x := by
                rw [integral_comp_eq_transitionOp hX h0 x t f]
                simp
            _ = ∫ ω, (f (X x t ω) - f x) ∂P x :=
                (integral_sub hcomp_int hconst_int).symm
      have hpt : ∀ ω : Ω x, |f (X x t ω) - f x| ≤
          ε / 2 + B.indicator (fun _ => 2 * M) ω := by
        intro ω
        by_cases hω : ω ∈ B
        · have hBind : B.indicator (fun _ : Ω x => 2 * M) ω = 2 * M :=
            Set.indicator_of_mem hω _
          rw [hBind]
          have hb := hM_bound (X x t ω)
          rw [Real.dist_eq] at hb
          linarith [half_pos hε]
        · have hdist_lt : dist (X x t ω) x < δ := lt_of_not_ge hω
          have hBind : B.indicator (fun _ : Ω x => 2 * M) ω = 0 :=
            Set.indicator_of_notMem hω _
          rw [hBind, add_zero]
          have hlt := hδ hdist_lt
          rw [Real.dist_eq] at hlt
          exact le_of_lt hlt
      have hRHS_int : Integrable
          (fun ω : Ω x => ε / 2 + B.indicator (fun _ => 2 * M) ω) (P x) := by
        refine Integrable.of_bound ?_ (ε / 2 + 2 * M) ?_
        · have hmeasInd : Measurable (B.indicator (fun _ : Ω x => 2 * M)) :=
            measurable_const.indicator hmeasB
          exact (measurable_const.add hmeasInd).aestronglyMeasurable
        · filter_upwards with ω
          have hnonneg : 0 ≤ ε / 2 + B.indicator (fun _ : Ω x => 2 * M) ω := by
            apply add_nonneg (half_pos hε).le
            by_cases hω : ω ∈ B
            · rw [Set.indicator_of_mem hω]; linarith [hM_nonneg]
            · rw [Set.indicator_of_notMem hω]
          rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
          by_cases hω : ω ∈ B
          · rw [Set.indicator_of_mem hω]
          · rw [Set.indicator_of_notMem hω, add_zero]; linarith [hM_nonneg]
      have hint_rhs : ∫ ω, (ε / 2 + B.indicator (fun _ : Ω x => 2 * M) ω) ∂P x =
          ε / 2 + 2 * M * (P x).real B := by
        have hInd_int : Integrable (B.indicator (fun _ : Ω x => 2 * M)) (P x) := by
          refine Integrable.of_bound ?_ (2 * M) ?_
          · exact (measurable_const.indicator hmeasB).aestronglyMeasurable
          · filter_upwards with ω
            by_cases hω : ω ∈ B
            · rw [Real.norm_eq_abs, Set.indicator_of_mem hω,
                abs_of_nonneg (by linarith [hM_nonneg])]
            · rw [Set.indicator_of_notMem hω]; simp [hM_nonneg]
        rw [integral_add (integrable_const (ε / 2)) hInd_int]
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        rw [integral_indicator_const (2 * M) hmeasB]
        simp [smul_eq_mul, mul_comm]
      calc dist ((μ t).transitionOp f x) (f x)
          = |(μ t).transitionOp f x - f x| := Real.dist_eq _ _
        _ ≤ ∫ ω, |f (X x t ω) - f x| ∂P x := by
            rw [hdiff]
            exact abs_integral_le_integral_abs
        _ ≤ ∫ ω, (ε / 2 + B.indicator (fun _ : Ω x => 2 * M) ω) ∂P x :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              hRHS_int (Eventually.of_forall hpt)
        _ = ε / 2 + 2 * M * (P x).real B := hint_rhs
    have hprod : Tendsto (fun t : ℝ≥0 =>
        2 * M * (P x).real {ω | δ ≤ dist (X x t ω) x}) (𝓝 0) (𝓝 0) := by
      have hlim := (tendstoInMeasure_iff_measureReal_dist.mp (htim x)) δ hδpos
      simpa using hlim.const_mul (2 * M)
    have hev : ∀ᶠ t : ℝ≥0 in 𝓝 0,
        2 * M * (P x).real {ω | δ ≤ dist (X x t ω) x} < ε / 2 := by
      have hlt := (Metric.tendsto_nhds.mp hprod) (ε / 2) (half_pos hε)
      filter_upwards [hlt] with t ht
      have hnonneg : 0 ≤ 2 * M * (P x).real {ω | δ ≤ dist (X x t ω) x} :=
        mul_nonneg (by linarith [hM_nonneg]) measureReal_nonneg
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at ht
    filter_upwards [hev] with t ht
    have hb := hdist_bound t
    linarith

end Kallenberg.Internal.Feller
