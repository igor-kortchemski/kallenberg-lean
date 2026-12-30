/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.StochasticGeometry.MaximalDiffusions
public import Kallenberg.Internal.StochasticGeometry.RateEquivalence
public import Kallenberg.Internal.StochasticGeometry.ClockRecovery
public import Kallenberg.Internal.StochasticGeometry.IsotropicClock
-- `import all` for the private `metricTrace_eq_zero_of_finrank_eq_zero`
import all Kallenberg.Internal.StochasticGeometry.IsotropicClock
import Kallenberg.Internal.StochasticGeometry.TraceTensor
import Kallenberg.Internal.StochasticGeometry.TraceBasis
-- `import all` for the private `integral_Ioc_const`
import all Kallenberg.Internal.StochasticGeometry.GeneratorEstimate
-- `import all` for the private `exists_tensor_square`
import all Kallenberg.Internal.StochasticGeometry.BrownianExistence
import Kallenberg.Internal.StochasticGeometry.TraceIdentity
import Kallenberg.StochasticGeometry.ManifoldIntegrals
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Internal.BrownianCalculus.IdentityPath

/-! # Auxiliary results: Four Brownian characterizations

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.BrownianGenerators`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section TraceAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The action of the metric trace on smooth bilinear forms. -/
private noncomputable def traceAction (ρ : SmoothRiemannianMetric I S) :
    SmoothBilinearForm I S →ₗ[ℝ] C^∞⟮I, S; ℝ⟯ where
  toFun b := ⟨fun x ↦ TraceTensor.tr ρ x (b x), TraceTensor.smooth ρ b⟩
  map_add' b₁ b₂ := by
    ext x
    change (TraceTensor.tr ρ x) (b₁ x + b₂ x) =
      (TraceTensor.tr ρ x) (b₁ x) + (TraceTensor.tr ρ x) (b₂ x)
    rw [map_add]
  map_smul' c b := by
    ext x
    change (TraceTensor.tr ρ x) (c • b x) = c * (TraceTensor.tr ρ x) (b x)
    rw [map_smul, smul_eq_mul]

/-- The trace action is `metricTrace`. -/
@[simp]
private lemma traceAction_apply (ρ : SmoothRiemannianMetric I S) (b : SmoothBilinearForm I S) (x : S) :
    traceAction ρ b x = metricTrace ρ x (b x) := rfl

/-- The trace action on the Hessian of a smooth function is its metric Laplacian. -/
private lemma traceAction_hessian (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S)
    (f : C^∞⟮I, S; ℝ⟯) :
    (fun x ↦ traceAction ρ (D.hessian f) x) = metricLaplacian ρ D f := by
  funext x
  simp [metricLaplacian]

end TraceAction

section TraceActionRate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S]

/-- The metric trace is a rate operator. -/
private lemma traceAction_isRateOperator (ρ : SmoothRiemannianMetric I S) :
    IsRateOperator (traceAction ρ) := by
  constructor
  · intro f b b' hb' x
    change TraceTensor.tr ρ x (b' x) = f x * TraceTensor.tr ρ x (b x)
    rw [hb' x, map_smul, smul_eq_mul]
  · intro b b' hb'
    ext x
    let c : SmoothBilinearForm I S := b - b'
    have hdiag : ∀ u : TangentSpace I x, c x u u = 0 := by
      intro u
      change (b x - b' x) u u = 0
      rw [sub_apply, sub_apply, hb' x u u, sub_self]
    have hpos : 0 ≤ TraceTensor.tr ρ x (c x) :=
      TraceTensor.positive ρ x (c x) fun u ↦ by
        simp [hdiag u]
    have hneg_diag : ∀ u : TangentSpace I x, 0 ≤ ((-c) x) u u := by
      intro u
      change 0 ≤ - c x u u
      simp [hdiag u]
    have hneg : 0 ≤ TraceTensor.tr ρ x ((-c) x) :=
      TraceTensor.positive ρ x ((-c) x) hneg_diag
    have hneg_eq : TraceTensor.tr ρ x ((-c) x) = - TraceTensor.tr ρ x (c x) := by
      change TraceTensor.tr ρ x (-(c x)) = - TraceTensor.tr ρ x (c x)
      rw [map_neg]
    have hc0 : TraceTensor.tr ρ x (c x) = 0 := by
      linarith
    have hsub : (traceAction ρ (b - b')) x = (traceAction ρ b) x - (traceAction ρ b') x := by
      rw [map_sub]
      rfl
    have h0 : (traceAction ρ (b - b')) x = 0 := by
      change TraceTensor.tr ρ x ((b - b') x) = 0
      exact hc0
    rw [hsub] at h0
    exact (sub_eq_zero.mp h0).symm
  · intro b hb x
    exact TraceTensor.positive ρ x (b x) (hb x)

end TraceActionRate

section BrownianEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- The connection-martingale property together with the trace brackets for every smooth bilinear
form is equivalent to the definition of a Brownian motion. -/
private lemma isConnectionMartingale_and_trace_brackets_iff_isManifoldBrownianMotion
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (ρ : SmoothRiemannianMetric I S)
    (D : HessianConnection I S) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    (IsConnectionMartingale D 𝓕 P X ∧ ∀ b : SmoothBilinearForm I S,
        IsManifoldCovariation I 𝓕 P X (fun x ↦ b x)
          fun t ω ↦ ∫ s in Set.Ioc 0 t, metricTrace ρ (X s ω) (b (X s ω)) ∂lebesgueNNReal) ↔
      IsManifoldBrownianMotion ρ D 𝓕 P X := by
  constructor
  · rintro ⟨hconn, hbrackets⟩
    have hIso : IsIsotropicMartingale ρ D 𝓕 P X := by
      refine ⟨hconn, fun f g hfg ↦ ?_⟩
      obtain ⟨qf, hqf, hqftr⟩ := exists_tensor_square ρ f
      obtain ⟨qg, hqg, hqgtr⟩ := exists_tensor_square ρ g
      have htrace_eq : ∀ x, metricTrace ρ x (qf x) = metricTrace ρ x (qg x) := by
        intro x
        rw [← TraceTensor.apply ρ x (qf x), ← TraceTensor.apply ρ x (qg x), hqftr x, hqgtr x, hfg x]
      let Vf : ℝ≥0 → Ω → ℝ :=
        fun t ω ↦ ∫ s in Set.Ioc 0 t, metricTrace ρ (X s ω) (qf (X s ω)) ∂lebesgueNNReal
      let Vg : ℝ≥0 → Ω → ℝ :=
        fun t ω ↦ ∫ s in Set.Ioc 0 t, metricTrace ρ (X s ω) (qg (X s ω)) ∂lebesgueNNReal
      have hVf : IsManifoldCovariation I 𝓕 P X (fun x ↦ qf x) Vf := hbrackets qf
      have hVg : IsManifoldCovariation I 𝓕 P X (fun x ↦ qg x) Vg := hbrackets qg
      have hVf' : IsManifoldCovariation I 𝓕 P X
          (tensorForm I (fun x ↦ mvfderiv I f x) (fun x ↦ mvfderiv I f x)) Vf := by
        rwa [hqf] at hVf
      have hVg_eq : Vg = Vf := by
        funext t ω
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s _
        exact (htrace_eq (X s ω)).symm
      have hVg' : IsManifoldCovariation I 𝓕 P X
          (tensorForm I (fun x ↦ mvfderiv I g x) (fun x ↦ mvfderiv I g x)) Vf := by
        have h := hVg
        rw [hVg_eq] at h
        rwa [hqg] at h
      refine ⟨Vf, ?_, ?_⟩
      · exact (isManifoldCovariation_tensorForm_iff h𝓕 hX f f Vf).1 hVf'
      · exact (isManifoldCovariation_tensorForm_iff h𝓕 hX g g Vf).1 hVg'
    have hMetric : IsManifoldCovariation I 𝓕 P X ρ.inner (fun t _ ↦ (Module.finrank ℝ E : ℝ) * (t : ℝ)) := by
      have hVρ := hbrackets ρ.toSmoothBilinearForm
      have hb_eq : (fun x ↦ ρ.toSmoothBilinearForm x) = ρ.inner := rfl
      rw [hb_eq] at hVρ
      have hInt : (fun t ω ↦
          ∫ s in Set.Ioc 0 t, metricTrace ρ (X s ω)
            (ρ.toSmoothBilinearForm (X s ω)) ∂lebesgueNNReal) =
          fun t ω ↦ ∫ s in Set.Ioc 0 t, (Module.finrank ℝ E : ℝ) ∂lebesgueNNReal := by
        funext t ω
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s _
        simpa [Bundle.ContMDiffRiemannianMetric.toSmoothBilinearForm] using metricTrace_inner ρ (X s ω)
      rw [hInt] at hVρ
      have hConst :
          (fun (t : ℝ≥0) (ω : Ω) ↦ ∫ s in Set.Ioc 0 t, (Module.finrank ℝ E : ℝ) ∂lebesgueNNReal) =
          fun (t : ℝ≥0) (_ : Ω) ↦ (Module.finrank ℝ E : ℝ) * (t : ℝ) := by
        funext t ω
        rw [GeneratorEstimate.integral_Ioc_const, mul_comm]
      rw [hConst] at hVρ
      exact hVρ
    exact ⟨hIso, hMetric⟩
  · rintro ⟨hIso, hMetric⟩
    refine ⟨hIso.isConnectionMartingale, fun b ↦ ?_⟩
    by_cases hn : 0 < Module.finrank ℝ E
    · let T : ℝ≥0 → Ω → ℝ := fun t _ ↦ (t : ℝ)
      have hRate : IsRateProcess ρ 𝓕 P X T := by
        refine ⟨fun t _ ↦ (Module.finrank ℝ E : ℝ) * (t : ℝ), ?_, ?_⟩
        · simpa [T] using hMetric
        · filter_upwards with ω t
          change (t : ℝ) = ((Module.finrank ℝ E : ℝ) * (t : ℝ)) / (Module.finrank ℝ E : ℝ)
          have hnR : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          field_simp [hnR]
      have hClock : IsTraceClock ρ 𝓕 P X T :=
        (IsIsotropicMartingale_isTraceClock_iff_isRateProcess h𝓕 hn hIso T).2 hRate
      have hV := hClock.isManifoldCovariation b
      have hfun : finiteVariationIntegral (fun s ω ↦ metricTrace ρ (X s ω) (b (X s ω))) T =
          fun t ω ↦ ∫ s in Set.Ioc 0 t, metricTrace ρ (X s ω) (b (X s ω)) ∂lebesgueNNReal := by
        funext t ω
        exact Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral
          (V := fun s ω ↦ metricTrace ρ (X s ω) (b (X s ω))) t ω
      rwa [hfun] at hV
    · have hn0 : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hn
      have hbzero : ∀ x, metricTrace ρ x (b x) = 0 := fun x ↦
        metricTrace_eq_zero_of_finrank_eq_zero ρ (b x) hn0
      have hcov := TraceIdentity.zero h𝓕 hIso b hbzero
      have hInt : (fun t ω ↦ ∫ s in Set.Ioc 0 t, metricTrace ρ (X s ω) (b (X s ω)) ∂lebesgueNNReal) =
          (0 : ℝ≥0 → Ω → ℝ) := by
        funext t ω
        simp [hbzero]
      rw [hInt]
      exact hcov

/-- [kallenberg2021], Corollary 35.23: the four characterizations of a Brownian motion in a
Riemannian manifold. -/
theorem isManifoldBrownianMotion_tfae [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S)
    {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    [∀ f : C^∞⟮I, S; ℝ⟯, IsContinuousLocalMartingale 𝓕 P fun t ω ↦
        f (X t ω) - 1 / 2 * ∫ s in Set.Ioc 0 t, metricLaplacian ρ D f (X s ω) ∂lebesgueNNReal,
      IsConnectionMartingale D 𝓕 P X ∧ ∀ b : SmoothBilinearForm I S,
        IsManifoldCovariation I 𝓕 P X (fun x ↦ b x)
          fun t ω ↦ ∫ s in Set.Ioc 0 t, metricTrace ρ (X s ω) (b (X s ω)) ∂lebesgueNNReal,
      IsManifoldBrownianMotion ρ D 𝓕 P X,
      ∃ κ : Kernel (OnePoint S) (FellerPath S), IsDiffusionFamily κ ∧
        HasSmoothGenerator I κ (fun f x ↦ 1 / 2 * metricLaplacian ρ D f x) ∧
        IsDiffusion κ 𝓕 P fun t ω ↦ (X t ω : OnePoint S)].TFAE := by
  let p1 : Prop := ∀ f : C^∞⟮I, S; ℝ⟯, IsContinuousLocalMartingale 𝓕 P fun t ω ↦
    f (X t ω) - 1 / 2 * ∫ s in Set.Ioc 0 t, metricLaplacian ρ D f (X s ω) ∂lebesgueNNReal
  let p2 : Prop := IsConnectionMartingale D 𝓕 P X ∧ ∀ b : SmoothBilinearForm I S,
    IsManifoldCovariation I 𝓕 P X (fun x ↦ b x)
      fun t ω ↦ ∫ s in Set.Ioc 0 t, metricTrace ρ (X s ω) (b (X s ω)) ∂lebesgueNNReal
  let p3 : Prop := IsManifoldBrownianMotion ρ D 𝓕 P X
  let p4 : Prop := ∃ κ : Kernel (OnePoint S) (FellerPath S), IsDiffusionFamily κ ∧
    HasSmoothGenerator I κ (fun f x ↦ 1 / 2 * metricLaplacian ρ D f x) ∧
    IsDiffusion κ 𝓕 P fun t ω ↦ (X t ω : OnePoint S)
  change List.TFAE [p1, p2, p3, p4]
  let L : SmoothBilinearForm I S →ₗ[ℝ] C^∞⟮I, S; ℝ⟯ := traceAction ρ
  have hL : IsRateOperator L := traceAction_isRateOperator ρ
  have hRate := Kallenberg.Internal.StochasticGeometry.IsRateOperator_isConnectionMartingale_tfae h𝓕 D hL hX
  have hLap : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), L (D.hessian f) x = metricLaplacian ρ D f x := by
    intro f x
    exact congrFun (traceAction_hessian ρ D f) x
  have hLb : ∀ (b : SmoothBilinearForm I S) (x : S), L b x = metricTrace ρ x (b x) := by
    intro b x
    exact traceAction_apply ρ b x
  have hp1_eq : p1 ↔ (∀ f : C^∞⟮I, S; ℝ⟯, IsContinuousLocalMartingale 𝓕 P fun t ω ↦
      f (X t ω) - 1 / 2 * ∫ s in Set.Ioc 0 t, L (D.hessian f) (X s ω) ∂lebesgueNNReal) := by
    simp only [p1, ← hLap]
  have hp2_eq : p2 ↔ (IsConnectionMartingale D 𝓕 P X ∧ ∀ b : SmoothBilinearForm I S,
      IsManifoldCovariation I 𝓕 P X (fun x ↦ b x)
        fun t ω ↦ ∫ s in Set.Ioc 0 t, L b (X s ω) ∂lebesgueNNReal) := by
    simp only [p2, ← hLb]
  have hp4_eq : p4 ↔ (∃ κ : Kernel (OnePoint S) (FellerPath S), IsDiffusionFamily κ ∧
      HasSmoothGenerator I κ (fun f x ↦ 1 / 2 * L (D.hessian f) x) ∧
      IsDiffusion κ 𝓕 P fun t ω ↦ (X t ω : OnePoint S)) := by
    simp only [p4, ← hLap]
  have h12 : p1 ↔ p2 := hp1_eq.trans ((hRate.out 1 2).trans hp2_eq.symm)
  have h24 : p2 ↔ p4 := hp2_eq.trans ((hRate.out 2 3).trans hp4_eq.symm)
  have h23 : p2 ↔ p3 :=
    isConnectionMartingale_and_trace_brackets_iff_isManifoldBrownianMotion h𝓕 ρ D hX
  refine List.tfae_of_forall (b := p2) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact h12
  · exact Iff.rfl
  · exact h23.symm
  · exact h24.symm

end BrownianEquivalence

end Kallenberg.Internal.StochasticGeometry
