/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.Laplace
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.BinomialProcesses
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Kallenberg.Internal.PointProcesses.PoissonKernelExistence
public import Kallenberg.Internal.PointProcesses.CoxCountCharacterization
public import Kallenberg.Internal.PointProcesses.TransformKernelConstruction
public import Kallenberg.Internal.PointProcesses.KernelTransformChecks
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments

/-! # Auxiliary results ([kallenberg2021], 15.2)

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.LaplaceTransforms`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

/-! ### Laplace transforms of deterministic kernels -/

/-- The Laplace transform of the transform kernel at a boundedly finite point measure. -/
theorem integral_expNeg_transformKernel {S T : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
    {ν : Kernel S T} [IsMarkovKernel ν] {f : T → ℝ≥0∞} (hf : Measurable f)
    {μ : Measure S} (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure) :
    ∫ η, ENNReal.expNeg (∫⁻ t, f t ∂η) ∂(transformKernel ν μ)
      = ENNReal.expNeg (∫⁻ s, ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂μ) := by
  classical
  obtain ⟨ι, hι, s, hs⟩ := exists_sum_dirac_of_isPointMeasure hbf hpt
  have _ : Countable ι := hι
  let y : S → ℝ := fun s => ∫ t, ENNReal.expNeg (f t) ∂(ν s)
  have hbf_sum : (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite := by
    rw [hs]; exact hbf
  have hTK : IsTransformKernel ν (transformKernel ν) := (isTransformKernel_transformKernel ν).1
  have htk : transformKernel ν μ = transformLaw s ν := by
    rw [← hs]
    exact hTK.apply_sum_dirac ι s hbf_sum
  let Φ : (ι → T) → Measure T := fun t => Measure.sum fun i => Measure.dirac (t i)
  have hΦ : Measurable Φ := measurable_sum_dirac
  have hF_meas : Measurable fun η : Measure T =>
      ENNReal.expNeg (∫⁻ x, f x ∂η) :=
    measurable_expNeg.comp (Measure.measurable_lintegral hf)
  have hpush : ∫ η, ENNReal.expNeg (∫⁻ x, f x ∂η) ∂(transformLaw s ν) =
      ∫ t : ι → T, ENNReal.expNeg (∫⁻ x, f x ∂(Φ t))
        ∂(Measure.infinitePi fun i => ν (s i)) := by
    rw [transformLaw]
    exact integral_map hΦ.aemeasurable hF_meas.aestronglyMeasurable
  have hexp_point : ∀ t : ι → T,
      ENNReal.expNeg (∫⁻ x, f x ∂(Φ t)) =
        ∏' i, ENNReal.expNeg (f (t i)) := by
    intro t
    have hlin : ∫⁻ x, f x ∂(Φ t) = ∑' i, f (t i) := by
      change ∫⁻ x, f x ∂(Measure.sum fun i => Measure.dirac (t i)) = _
      rw [lintegral_sum_measure]
      exact tsum_congr fun i => lintegral_dirac' (t i) hf
    rw [hlin, expNeg_tsum_eq_tprod]
  have hy_meas : Measurable y := measurable_integral_expNeg_kernel hf
  have hneg_y_meas : Measurable fun s : S => ENNReal.negLog (y s) :=
    measurable_negLog.comp hy_meas
  have hy_mem : ∀ s : S, y s ∈ Set.Icc (0 : ℝ) 1 := by
    intro s
    constructor
    · exact integral_nonneg fun t => expNeg_nonneg _
    · have hint : Integrable (fun t : T => ENNReal.expNeg (f t)) (ν s) :=
        Integrable.of_bound (measurable_expNeg.comp hf).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
            exact expNeg_le_one _)
      calc
        y s ≤ ∫ _t : T, (1 : ℝ) ∂(ν s) :=
          integral_mono hint (integrable_const 1) (fun t => expNeg_le_one _)
        _ = 1 := by simp
  rw [htk, hpush]
  simp_rw [hexp_point]
  have hg : ∀ i : ι, Measurable (fun x : T => ENNReal.expNeg (f x)) :=
    fun _ => measurable_expNeg.comp hf
  have hg0 : ∀ (i : ι) (x : T), 0 ≤ ENNReal.expNeg (f x) := fun _ _ => expNeg_nonneg _
  have hg1 : ∀ (i : ι) (x : T), ENNReal.expNeg (f x) ≤ 1 := fun _ _ => expNeg_le_one _
  rw [integral_tprod_infinitePi (fun i => ν (s i)) hg hg0 hg1]
  rw [← hs, lintegral_sum_measure, expNeg_tsum_eq_tprod]
  refine tprod_congr fun i => ?_
  rw [lintegral_dirac' (s i) hneg_y_meas]
  exact ((negLog_expNeg_and_expNeg_negLog).2 (y (s i)) (hy_mem (s i))).symm

/-! ### Laplace transforms of the Poisson and binomial kernels -/

/-- The Laplace transform of the Poisson kernel at a boundedly finite intensity. -/
private lemma poissonKernel_integral_expNeg {S : Type*} [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] {μ : Measure S} (hμ : μ.IsBoundedlyFinite) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫ y, ENNReal.expNeg (∫⁻ s, f s ∂y) ∂(poissonKernel S μ)
      = ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ) := by
  classical
  let κ : Measure (Measure S) := poissonKernel S μ
  have hκ : IsProbabilityMeasure κ :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel.isProbabilityMeasure μ
  have hξ : IsPoissonProcess (fun m : Measure S => m) μ κ :=
    (isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess μ hμ
  let e : Measure S → ℝ := fun y => ENNReal.expNeg (∫⁻ s, f s ∂y)
  have he_meas : Measurable e := measurable_expNeg.comp (Measure.measurable_lintegral hf)
  have he0 : ∀ y, 0 ≤ e y := fun y => expNeg_nonneg _
  have he1 : ∀ y, e y ≤ 1 := fun y => expNeg_le_one _
  have he_int : Integrable e κ :=
    Integrable.of_bound he_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (he0 y)]
        exact he1 y)
  have hL : ∫⁻ y, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂y) ∂κ
      = ENNReal.ofReal (1 - ∫ y, e y ∂κ) := by
    have h1 : (fun y => ENNReal.oneSubExpNeg (∫⁻ s, f s ∂y))
        = fun y => ENNReal.ofReal (1 - e y) := by
      funext y
      rw [oneSubExpNeg_eq_ofReal]
    rw [h1]
    have hint : Integrable (fun y => 1 - e y) κ := by
      refine Integrable.of_bound ?_ 1 ?_
      · exact ((continuous_const.sub continuous_id).measurable.comp he_meas).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [he1 y])]
        linarith [he0 y]
    have hnn : 0 ≤ᵐ[κ] fun y => 1 - e y :=
      Filter.Eventually.of_forall fun y => sub_nonneg.mpr (he1 y)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    rw [integral_sub (integrable_const 1) he_int, integral_const]
    simp
  have hpois := lintegral_oneSubExpNeg_poisson hξ hf
  let w : ℝ≥0∞ := ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ
  have hR1 : ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ = w := by
    congr with s
    exact oneSubExpNeg_eq_ofReal (f s)
  have hP : ENNReal.ofReal (1 - ∫ y, e y ∂κ) = ENNReal.oneSubExpNeg w := by
    rw [← hL, hpois, hR1]
  rw [oneSubExpNeg_eq_ofReal] at hP
  have hL01 : 0 ≤ 1 - ∫ y, e y ∂κ ∧ 1 - ∫ y, e y ∂κ ≤ 1 := by
    constructor
    · have hle : ∫ y, e y ∂κ ≤ ∫ _y, (1 : ℝ) ∂κ :=
        integral_mono he_int (integrable_const 1) (fun y => he1 y)
      have hone : ∫ _y, (1 : ℝ) ∂κ = 1 := by simp
      linarith
    · have hnn : 0 ≤ ∫ y, e y ∂κ := integral_nonneg fun y => he0 y
      linarith
  have hexp01 : 0 ≤ 1 - ENNReal.expNeg w := by
    have := expNeg_le_one w
    linarith
  have hsubeq : 1 - ∫ y, e y ∂κ = 1 - ENNReal.expNeg w := by
    have h := congrArg ENNReal.toReal hP
    rw [ENNReal.toReal_ofReal hL01.1, ENNReal.toReal_ofReal hexp01] at h
    exact h
  linarith

/-- The Laplace transform of the binomial process law at a probability measure. -/
private lemma binomialProcessLaw_integral_expNeg {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] (n : ℕ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫ y, ENNReal.expNeg (∫⁻ s, f s ∂y) ∂(binomialProcessLaw μ n)
      = (∫ s, ENNReal.expNeg (f s) ∂μ) ^ n := by
  classical
  let F : Measure S → ℝ := fun y => ENNReal.expNeg (∫⁻ s, f s ∂y)
  have hF_meas : Measurable F := measurable_expNeg.comp (Measure.measurable_lintegral hf)
  let Ssum : (Fin n → S) → Measure S := fun x => ∑ i, Measure.dirac (x i)
  have hSsum : Measurable Ssum := Kallenberg.Internal.Measure.measurable_sum_dirac n
  have hpush : ∫ y, F y ∂(binomialProcessLaw μ n)
      = ∫ x : Fin n → S, F (Ssum x) ∂(Measure.pi fun _ : Fin n => μ) := by
    rw [binomialProcessLaw]
    exact integral_map hSsum.aemeasurable hF_meas.aestronglyMeasurable
  have hpoint : ∀ x : Fin n → S, F (Ssum x) =
      ∏ i : Fin n, ENNReal.expNeg (f (x i)) := by
    intro x
    change ENNReal.expNeg (∫⁻ s, f s ∂(∑ i, Measure.dirac (x i))) = _
    rw [lintegral_finsetSum_measure Finset.univ f (fun i => Measure.dirac (x i))]
    simp_rw [lintegral_dirac' _ hf]
    exact expNeg_sum Finset.univ (fun i => f (x i))
  rw [hpush]
  simp_rw [hpoint]
  rw [integral_fintype_prod_eq_prod (f := fun _ : Fin n => fun s : S => ENNReal.expNeg (f s))
    (μ := fun _ : Fin n => μ) (𝕜 := ℝ)]
  simp

/-! ### Thinnings -/

/-- Integrating over a thinned measure is integrating the indicator of the retention set. -/
private lemma lintegral_thinningMap {S : Type*} [MeasurableSpace S] {p : S → I}
    (hp : Measurable p) {f : S → ℝ≥0∞} (hf : Measurable f) (η : Measure (S × I)) :
    ∫⁻ s, f s ∂(thinningMap p η)
      = ∫⁻ x : S × I, (thinningSet p).indicator (fun x => f x.1) x ∂η := by
  classical
  have hA := measurable_thinningSet hp
  have hfst : Measurable fun x : S × I => f x.1 := hf.comp measurable_fst
  rw [thinningMap]
  rw [lintegral_map hf measurable_fst]
  exact (lintegral_indicator hA (fun x : S × I => f x.1)).symm

/-- The randomisation kernel is Markov. -/
private lemma isMarkovKernel_randomizationKernel_volume {S : Type*} [MeasurableSpace S] :
    IsMarkovKernel (randomizationKernel (Kernel.const S (volume : Measure I))) := by
  change IsMarkovKernel (Kernel.id ×ₖ Kernel.const S (volume : Measure I))
  infer_instance

private lemma randomizationKernel_integral_expNeg_indicator {S : Type*} [MeasurableSpace S]
    {p : S → I} (hp : Measurable p) {f : S → ℝ≥0∞} (hf : Measurable f) (s : S) :
    ∫ x : S × I, ENNReal.expNeg ((thinningSet p).indicator (fun x => f x.1) x)
        ∂((randomizationKernel (Kernel.const S (volume : Measure I))) s)
      = 1 - (p s : ℝ) * (1 - ENNReal.expNeg (f s)) := by
  classical
  have : IsMarkovKernel (Kernel.const S (volume : Measure I)) := inferInstance
  have hA := measurable_thinningSet hp
  have hmeas_ind : Measurable ((thinningSet p).indicator (fun x : S × I => f x.1)) :=
    (hf.comp measurable_fst).indicator hA
  have hmeas_fun : Measurable fun x : S × I =>
      ENNReal.expNeg ((thinningSet p).indicator (fun x => f x.1) x) :=
    measurable_expNeg.comp hmeas_ind
  rw [randomizationKernel_apply (Kernel.const S (volume : Measure I)) s, Kernel.const_apply]
  rw [Measure.dirac_prod]
  rw [integral_map (measurable_prodMk_left (x := s)).aemeasurable hmeas_fun.aestronglyMeasurable]
  have hstep : (fun u : I =>
        ENNReal.expNeg ((thinningSet p).indicator (fun x : S × I => f x.1) (s, u)))
      = fun u : I => if u < p s then ENNReal.expNeg (f s) else 1 := by
    funext u
    by_cases hu : u < p s
    · simp [thinningSet, hu]
    · simp [thinningSet, hu, expNeg_zero]
  rw [hstep]
  let e : ℝ := ENNReal.expNeg (f s)
  have hfun : (fun u : I => if u < p s then e else 1)
      = fun u : I => (1 : ℝ) - (1 - e) * (Set.Iio (p s)).indicator (fun _ => (1 : ℝ)) u := by
    funext u
    by_cases hu : u < p s <;> simp [hu]
  rw [hfun]
  have hmA : MeasurableSet (Set.Iio (p s)) := isOpen_Iio.measurableSet
  have hint1 : Integrable (fun _ : I => (1 : ℝ)) (volume : Measure I) := integrable_const 1
  have hint2 : Integrable
      (fun u : I => (1 - e) * (Set.Iio (p s)).indicator (fun _ => (1 : ℝ)) u)
      (volume : Measure I) :=
    (((integrable_const (1 : ℝ)).indicator hmA)).const_mul (1 - e)
  rw [integral_sub hint1 hint2, integral_const_mul, integral_indicator_const (1 : ℝ) hmA,
    integral_const]
  have hI : (volume : Measure I).real (Set.Iio (p s)) = (p s : ℝ) := by
    rw [Measure.real_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal (p s).2.1]
  have huniv : (volume : Measure I).real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  rw [hI, huniv]
  simp
  ring

/-- The Laplace transform of the thinning kernel at a boundedly finite point measure. -/
private lemma thinningKernel_integral_expNeg {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {p : S → I} (hp : Measurable p)
    {f : S → ℝ≥0∞} (hf : Measurable f)
    {μ : Measure S} (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure) :
    ∫ y, ENNReal.expNeg (∫⁻ s, f s ∂y) ∂(thinningKernel p μ)
      = ENNReal.expNeg (∫⁻ s, ENNReal.negLog
          (1 - (p s : ℝ) * (1 - ENNReal.expNeg (f s))) ∂μ) := by
  classical
  let ρ₀ : Kernel S I := Kernel.const S (volume : Measure I)
  let ρ : Kernel S (S × I) := randomizationKernel ρ₀
  have : IsMarkovKernel ρ := isMarkovKernel_randomizationKernel_volume
  let g : S × I → ℝ≥0∞ := (thinningSet p).indicator (fun x => f x.1)
  have hg_meas : Measurable g := (hf.comp measurable_fst).indicator (measurable_thinningSet hp)
  have hF_meas : Measurable fun y : Measure S => ENNReal.expNeg (∫⁻ s, f s ∂y) :=
    measurable_expNeg.comp (Measure.measurable_lintegral hf)
  have hKmap : thinningKernel p μ = (transformKernel ρ μ).map (thinningMap p) := by
    change ((transformKernel ρ).map (thinningMap p)) μ = _
    rw [Kernel.map_apply _ (measurable_thinningMap hp)]
  rw [hKmap]
  rw [integral_map (measurable_thinningMap hp).aemeasurable hF_meas.aestronglyMeasurable]
  have hPoint : ∀ η₀ : Measure (S × I),
      ENNReal.expNeg (∫⁻ s, f s ∂(thinningMap p η₀)) =
        ENNReal.expNeg (∫⁻ x, g x ∂η₀) := by
    intro η₀
    rw [lintegral_thinningMap hp hf η₀]
  simp_rw [hPoint]
  rw [integral_expNeg_transformKernel hg_meas hbf hpt]
  congr with s
  rw [randomizationKernel_integral_expNeg_indicator hp hf s]

/-! ### Conditional Laplace functionals -/

/-- [kallenberg2021], Lemma 15.2 (i): for a mixed binomial process based on `μ` and `κ`,
`E(e^{-ξ f} | κ) = (μ e^{-f})^κ` almost surely. -/
theorem condExp_expNeg_of_isMixedBinomialProcess {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} {κ : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ μ κ P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) | MeasurableSpace.comap κ inferInstance] =ᵐ[P]
      fun ω ↦ (∫ s, ENNReal.expNeg (f s) ∂μ) ^ κ ω := by
  classical
  have hμ : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let K : Kernel ℕ (Measure S) := Kernel.ofFunOfCountable (binomialProcessLaw μ)
  have : IsMarkovKernel K := ⟨fun n => by
    change IsProbabilityMeasure (binomialProcessLaw μ n)
    unfold binomialProcessLaw
    infer_instance⟩
  let c : ℝ := ∫ s, ENNReal.expNeg (f s) ∂μ
  have hc0 : 0 ≤ c := integral_nonneg fun s => expNeg_nonneg _
  have hc1 : c ≤ 1 := by
    have hint : Integrable (fun s : S => ENNReal.expNeg (f s)) μ :=
      Integrable.of_bound (measurable_expNeg.comp hf).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
          exact expNeg_le_one _)
    calc
      c ≤ ∫ _s : S, (1 : ℝ) ∂μ :=
        integral_mono hint (integrable_const 1) (fun s => expNeg_le_one _)
      _ = 1 := by simp
  let F : Measure S → ℝ := fun y => ENNReal.expNeg (∫⁻ s, f s ∂y)
  let H : ℕ → ℝ := fun n => c ^ n
  have hF_meas : Measurable F := measurable_expNeg.comp (Measure.measurable_lintegral hf)
  have hFb : ∀ y, |F y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  have hH_meas : Measurable H := measurable_of_countable H
  have hHX_int : Integrable (H ∘ κ) P := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (hH_meas.comp hξ.measurable_mixing).aestronglyMeasurable
    · filter_upwards with ω
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hc0 _)]
      exact pow_le_one₀ hc0 hc1
  have hInt : ∀ᵐ a ∂(P.map κ), ∫ y, F y ∂(K a) = H a := by
    refine Filter.Eventually.of_forall fun a => ?_
    change ∫ y, F y ∂(binomialProcessLaw μ a) = c ^ a
    exact binomialProcessLaw_integral_expNeg a hf
  have h := condExp_comp_ae_eq_of_hasCondDistrib hξ.measurable_mixing hξ.hasCondDistrib
    hF_meas 1 hFb hH_meas hHX_int hInt
  simpa [F, H, c, Function.comp_def] using h

/-- [kallenberg2021], Lemma 15.2 (ii): for a Cox process directed by `η`,
`E(e^{-ξ f} | η) = exp (-η (1 - e^{-f}))` almost surely. -/
theorem condExp_expNeg_of_isCoxProcess {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
      fun ω ↦ ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂η ω) := by
  classical
  have : IsMarkovKernel (poissonKernel S) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  let F : Measure S → ℝ := fun y => ENNReal.expNeg (∫⁻ s, f s ∂y)
  let H : Measure S → ℝ := fun a =>
    ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂a)
  have hF_meas : Measurable F := measurable_expNeg.comp (Measure.measurable_lintegral hf)
  have hg_meas : Measurable fun s : S => ENNReal.ofReal (1 - ENNReal.expNeg (f s)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.sub (measurable_expNeg.comp hf))
  have hH_meas : Measurable H :=
    measurable_expNeg.comp (Measure.measurable_lintegral hg_meas)
  have hFb : ∀ y, |F y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  have hHX_int : Integrable (H ∘ η) P := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (hH_meas.comp hξ.directing.measurable).aestronglyMeasurable
    · filter_upwards with ω
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
      exact expNeg_le_one _
  have hInt : ∀ᵐ a ∂(P.map η), ∫ y, F y ∂(poissonKernel S a) = H a := by
    filter_upwards [ae_isBoundedlyFinite_map hξ.directing] with a ha
    exact poissonKernel_integral_expNeg ha hf
  have h := condExp_comp_ae_eq_of_hasCondDistrib hξ.directing.measurable hξ.hasCondDistrib
    hF_meas 1 hFb hH_meas hHX_int hInt
  simpa [F, H, Function.comp_def] using h

/-- [kallenberg2021], Lemma 15.2 (iii): for a `ν`-transform `ξ` of `η`,
`E(e^{-ξ f} | η) = exp (η log (ν e^{-f}))` almost surely. -/
theorem condExp_expNeg_of_isKernelTransform {Ω S T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [Bornology T] [LocalizedSpace T]
    {ν : Kernel S T} [IsMarkovKernel ν] {ξ : Ω → Measure T} {η : Ω → Measure S}
    (hξ : IsKernelTransform ξ η ν P) {f : T → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω ↦ ENNReal.expNeg (∫⁻ t, f t ∂ξ ω) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
      fun ω ↦ ENNReal.expNeg (∫⁻ s,
        ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂η ω) := by
  classical
  have : IsMarkovKernel (transformKernel ν) :=
    (isTransformKernel_transformKernel ν).1.isMarkovKernel
  let y : S → ℝ := fun s => ∫ t, ENNReal.expNeg (f t) ∂ν s
  let F : Measure T → ℝ := fun ζ => ENNReal.expNeg (∫⁻ t, f t ∂ζ)
  let H : Measure S → ℝ := fun a => ENNReal.expNeg (∫⁻ s, ENNReal.negLog (y s) ∂a)
  have hy_meas : Measurable y := measurable_integral_expNeg_kernel hf
  have hneg_meas : Measurable fun s : S => ENNReal.negLog (y s) := measurable_negLog.comp hy_meas
  have hF_meas : Measurable F := measurable_expNeg.comp (Measure.measurable_lintegral hf)
  have hH_meas : Measurable H :=
    measurable_expNeg.comp (Measure.measurable_lintegral hneg_meas)
  have hFb : ∀ ζ, |F ζ| ≤ 1 := fun ζ => by
    rw [abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  have hHX_int : Integrable (H ∘ η) P := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (hH_meas.comp hξ.source.measurable).aestronglyMeasurable
    · filter_upwards with ω
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
      exact expNeg_le_one _
  have hInt : ∀ᵐ a ∂(P.map η), ∫ ζ, F ζ ∂(transformKernel ν a) = H a := by
    filter_upwards [ae_isBoundedlyFinite_and_isPointMeasure_map hξ.source] with a ha
    exact integral_expNeg_transformKernel hf ha.1 ha.2
  have h := condExp_comp_ae_eq_of_hasCondDistrib hξ.source.measurable hξ.hasCondDistrib
    hF_meas 1 hFb hH_meas hHX_int hInt
  simpa [F, H, y, Function.comp_def] using h

/-- [kallenberg2021], Lemma 15.2 (iv): for a `p`-thinning `ξ` of `η`,
`E(e^{-ξ f} | η) = exp (η log (1 - p (1 - e^{-f})))` almost surely. -/
theorem condExp_expNeg_of_isThinning {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S}
    {p : S → I} (hξ : IsThinning ξ η p P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
      fun ω ↦ ENNReal.expNeg (∫⁻ s, ENNReal.negLog
        (1 - (p s : ℝ) * (1 - ENNReal.expNeg (f s))) ∂η ω) := by
  classical
  have hp := hξ.measurable_retention
  have : IsMarkovKernel (thinningKernel p) := isMarkovKernel_thinningKernel hp
  let g : S → ℝ≥0∞ := fun s => ENNReal.negLog (1 - (p s : ℝ) * (1 - ENNReal.expNeg (f s)))
  let F : Measure S → ℝ := fun ζ => ENNReal.expNeg (∫⁻ s, f s ∂ζ)
  let H : Measure S → ℝ := fun a => ENNReal.expNeg (∫⁻ s, g s ∂a)
  have hp_real : Measurable fun s : S => (p s : ℝ) := measurable_subtype_coe.comp hp
  have hg_arg_meas : Measurable fun s : S =>
      1 - (p s : ℝ) * (1 - ENNReal.expNeg (f s)) :=
    measurable_const.sub (hp_real.mul (measurable_const.sub (measurable_expNeg.comp hf)))
  have hg_meas : Measurable g := measurable_negLog.comp hg_arg_meas
  have hF_meas : Measurable F := measurable_expNeg.comp (Measure.measurable_lintegral hf)
  have hH_meas : Measurable H :=
    measurable_expNeg.comp (Measure.measurable_lintegral hg_meas)
  have hFb : ∀ ζ, |F ζ| ≤ 1 := fun ζ => by
    rw [abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  have hHX_int : Integrable (H ∘ η) P := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (hH_meas.comp hξ.source.measurable).aestronglyMeasurable
    · filter_upwards with ω
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
      exact expNeg_le_one _
  have hInt : ∀ᵐ a ∂(P.map η), ∫ ζ, F ζ ∂(thinningKernel p a) = H a := by
    filter_upwards [ae_isBoundedlyFinite_and_isPointMeasure_map hξ.source] with a ha
    exact thinningKernel_integral_expNeg hp hf ha.1 ha.2
  have h := condExp_comp_ae_eq_of_hasCondDistrib hξ.source.measurable hξ.hasCondDistrib
    hF_meas 1 hFb hH_meas hHX_int hInt
  simpa [F, H, g, Function.comp_def] using h

/-- [kallenberg2021], Lemma 15.2 (iv): a counterexample to the opposite sign in the exponent. -/
theorem exists_isThinning_condExp_eq_and_exp_neg_integral_log_eq :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : Ω → Measure Unit),
      IsProbabilityMeasure P ∧
        IsThinning ξ (fun _ ↦ Measure.dirac ())
          (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) P ∧
        (P[fun ω ↦ Real.exp (-∫ _, Real.log 2 ∂ξ ω) |
            MeasurableSpace.comap (fun _ : Ω ↦ (Measure.dirac () : Measure Unit)) inferInstance] =ᵐ[P]
          fun _ ↦ 3 / 4) ∧
        Real.exp (-∫ _, Real.log (1 - 1 / 2 * (1 - Real.exp (-Real.log 2)))
          ∂(Measure.dirac () : Measure Unit)) = 4 / 3 := by
  classical
  have hloc := localizedSpace_unit
  let p : Unit → I := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
  let A : Unit → Set I := fun _ => {u : I | (u : ℝ) < 1 / 2}
  have hA_meas : ∀ i : Unit, MeasurableSet (A i) := fun _ =>
    (isOpen_lt continuous_subtype_val continuous_const).measurableSet
  have hPA : ∀ _i : Unit, (volume : Measure I) (A ()) = ENNReal.ofReal (p () : ℝ) := by
    intro _
    change (volume : Measure I) (Set.Iio (p ())) = ENNReal.ofReal (p () : ℝ)
    rw [unitInterval.volume_Iio]
  have hIndep : iIndepSet A (volume : Measure I) := by
    rw [iIndepSet_iff_meas_biInter hA_meas]
    intro s
    by_cases hs : (() : Unit) ∈ s
    · have hsuniv : s = Finset.univ := by
        ext x
        cases x
        simp [hs]
      subst hsuniv
      have hI : (⋂ i ∈ Finset.univ, A i) = A () := by
        ext x
        simp
        constructor
        · intro h
          exact h ()
        · intro h i
          cases i
          exact h
      rw [hI, hPA ()]
      simp [hPA ()]
    · have hsempty : s = ∅ := by
        ext x
        cases x
        simp [hs]
      subst hsempty
      simp
  have hsum : (Measure.sum fun _ : Unit => Measure.dirac (() : Unit)).IsBoundedlyFinite := by
    rw [Measure.sum_fintype]
    simpa using (inferInstance : (Measure.dirac (() : Unit)).IsBoundedlyFinite)
  have hsum_eq : (fun _ : Unit => (Measure.sum fun _ : Unit => Measure.dirac (() : Unit)))
      = fun _ => Measure.dirac () := by
    funext _
    rw [Measure.sum_fintype]
    simp
  have hp_meas : Measurable p := measurable_const
  have hthin := isThinning_sum_indicator_smul_dirac (S := Unit) (p := p) hp_meas
    (ι := Unit) (s := fun _ => ()) hsum hA_meas hPA hIndep
  have hthin' : IsThinning
      (fun ω : I => Measure.sum fun _ : Unit =>
        (A ()).indicator (fun _ => (1 : ℝ≥0∞)) ω • Measure.dirac (() : Unit))
      (fun _ : I => Measure.dirac ()) p (volume : Measure I) := by
    simpa [hsum_eq] using hthin
  have hxi_eval : ∀ ω : I,
      (Measure.sum fun _ : Unit =>
        (A ()).indicator (fun _ => (1 : ℝ≥0∞)) ω • Measure.dirac (() : Unit))
        = if (ω : ℝ) < 1 / 2 then Measure.dirac () else 0 := by
    intro ω
    rw [Measure.sum_fintype]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    by_cases hω : (ω : ℝ) < 1 / 2
    · have hind : (A ()).indicator (fun _ : I => (1 : ℝ≥0∞)) ω = 1 := by
        have hmem : ω ∈ A () := hω
        simp [Set.indicator, hmem]
      rw [hind, one_smul, ite_eq_left hω]
    · have hind : (A ()).indicator (fun _ : I => (1 : ℝ≥0∞)) ω = 0 := by
        have hmem : ω ∉ A () := by simpa [A] using hω
        simp [Set.indicator, hmem]
      rw [hind, zero_smul, ite_eq_right hω]
  have hint_log : ∀ ω : I,
      ∫ _x : Unit, Real.log 2 ∂(if (ω : ℝ) < 1 / 2 then Measure.dirac () else 0)
        = if (ω : ℝ) < 1 / 2 then Real.log 2 else 0 := by
    intro ω
    by_cases hω : (ω : ℝ) < 1 / 2
    · rw [ite_eq_left hω, ite_eq_left hω, integral_dirac]
    · rw [ite_eq_right hω, ite_eq_right hω]
      simp
  have hExp_log2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hpoint : ∀ ω : I,
      Real.exp (-∫ _x : Unit, Real.log 2 ∂
        (Measure.sum fun _ : Unit =>
          (A ()).indicator (fun _ => (1 : ℝ≥0∞)) ω • Measure.dirac (() : Unit)))
        = if (ω : ℝ) < 1 / 2 then 1 / 2 else 1 := by
    intro ω
    rw [hxi_eval ω, hint_log ω]
    by_cases hω : (ω : ℝ) < 1 / 2
    · rw [ite_eq_left hω, ite_eq_left hω, hExp_log2]
    · rw [ite_eq_right hω, ite_eq_right hω]
      simp
  have hcond : (volume : Measure I)[fun ω : I => Real.exp (-∫ _x : Unit, Real.log 2 ∂
        (Measure.sum fun _ : Unit =>
          (A ()).indicator (fun _ => (1 : ℝ≥0∞)) ω • Measure.dirac (() : Unit))) |
      MeasurableSpace.comap (fun _ : I => (Measure.dirac () : Measure Unit)) inferInstance]
      =ᵐ[(volume : Measure I)] fun _ => 3 / 4 := by
    rw [MeasurableSpace.comap_const, condExp_bot]
    have hint_eq : ∫ ω : I, Real.exp (-∫ _x : Unit, Real.log 2 ∂
        (Measure.sum fun _ : Unit =>
          (A ()).indicator (fun _ => (1 : ℝ≥0∞)) ω • Measure.dirac (() : Unit)))
        ∂(volume : Measure I) = 3 / 4 := by
      simp_rw [hpoint]
      have hset : MeasurableSet (Set.Iio (p ())) := isOpen_Iio.measurableSet
      have hfun : (fun ω : I => if (ω : ℝ) < 1 / 2 then (1 / 2 : ℝ) else 1)
          = fun ω : I => 1 - (1 / 2) * (Set.Iio (p ())).indicator (fun _ => (1 : ℝ)) ω := by
        funext ω
        by_cases hω : (ω : ℝ) < 1 / 2
        · have hmem : ω ∈ Set.Iio (p ()) := hω
          rw [ite_eq_left hω]
          simp [Set.indicator, hmem]
          norm_num
        · have hmem : ω ∉ Set.Iio (p ()) := hω
          rw [ite_eq_right hω]
          simp [Set.indicator, hmem]
      rw [hfun]
      have hint1 : Integrable (fun _ : I => (1 : ℝ)) (volume : Measure I) := integrable_const 1
      have hint2 : Integrable (fun ω : I =>
          (1 / 2 : ℝ) * (Set.Iio (p ())).indicator (fun _ => (1 : ℝ)) ω)
          (volume : Measure I) :=
        (((integrable_const (1 : ℝ)).indicator hset)).const_mul (1 / 2)
      rw [integral_sub hint1 hint2, integral_const_mul, integral_indicator_const (1 : ℝ) hset,
        integral_const]
      have hI : (volume : Measure I).real (Set.Iio (p ())) = (1 / 2 : ℝ) := by
        rw [Measure.real_def, unitInterval.volume_Iio]
        norm_num
      have huniv : (volume : Measure I).real Set.univ = 1 := by
        rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
      rw [hI, huniv]
      norm_num
    filter_upwards with ω
    simp only [hint_eq]
  have hlast : Real.exp (-∫ _x : Unit,
      Real.log (1 - 1 / 2 * (1 - Real.exp (-Real.log 2)))
        ∂(Measure.dirac () : Measure Unit)) = 4 / 3 := by
    rw [hExp_log2, integral_dirac]
    have harg : 1 - 1 / 2 * (1 - (1 / 2 : ℝ)) = 3 / 4 := by norm_num
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨I, inferInstance, (volume : Measure I),
    fun ω => Measure.sum fun _ : Unit =>
      (A ()).indicator (fun _ => (1 : ℝ≥0∞)) ω • Measure.dirac (() : Unit),
    inferInstance, ?_, ?_, hlast⟩
  · simpa [p] using hthin'
  · simpa [p] using hcond

end Kallenberg.Internal.PointProcesses
