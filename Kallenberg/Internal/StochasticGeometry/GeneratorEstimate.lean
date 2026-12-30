/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.CompactOperator
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Auxiliary results: Double Dynkin estimate

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold BoundedContinuousFunction

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.GeneratorEstimate

open DenseJets CompactOperator ContinuousMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- The operator `f ↦ ½ c(∇f) + df(a)`, bundled as a smooth function. -/
private noncomputable def smoothOp
    (D : HessianConnection I S)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hc : IsSmoothTensorField I c) (q : C^∞⟮I, S; ℝ⟯) : C^∞⟮I, S; ℝ⟯ :=
  ⟨op D a c q, (calculus D a c hc q).1⟩

omit [BoundarylessManifold I S] [SecondCountableTopology S] [MeasurableSpace S]
  [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The image of a compactly supported smooth function by `op` has compact support. -/
private lemma hasCompactSupport_smoothOp
    (D : HessianConnection I S)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hc : IsSmoothTensorField I c) (q : C^∞⟮I, S; ℝ⟯)
    (hq : HasCompactSupport (q : S → ℝ)) :
    HasCompactSupport (smoothOp D a c hc q : S → ℝ) :=
  hasCompactSupport_op D a c hc q hq

/-- The continuous extension by `0` at `∞` of a compactly supported smooth function, as a bounded
continuous function. -/
private noncomputable def pointElim (q : C^∞⟮I, S; ℝ⟯)
    (hq : HasCompactSupport (q : S → ℝ)) : OnePoint S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z ↦ z.elim 0 q, continuous_elim q.contMDiff.continuous hq⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The value of `pointElim` is the extension by `0` at `∞`. -/
private lemma pointElim_apply (q : C^∞⟮I, S; ℝ⟯)
    (hq : HasCompactSupport (q : S → ℝ)) (z : OnePoint S) :
    pointElim q hq z = z.elim 0 q :=
  rfl

/-- The restriction of nonnegative Lebesgue measure to `(0, s]` is finite. -/
private instance generatorEstimateFiniteMeasureRestrictIoc (s : ℝ≥0) :
    IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) s)) := by
  rw [isFiniteMeasure_restrict, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  simp

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- For a probability measure on continuous paths and a bounded continuous function, the
evaluation at a fixed time is integrable. -/
private lemma integrable_pathEval
    (P : Measure (C(ℝ≥0, OnePoint S))) [IsProbabilityMeasure P]
    (H : OnePoint S →ᵇ ℝ) (t : ℝ≥0) :
    Integrable (fun p : C(ℝ≥0, OnePoint S) ↦ H (p t)) P := by
  have hcont : Continuous fun p : C(ℝ≥0, OnePoint S) ↦ H (p t) :=
    H.continuous.comp (continuous_eval_const t)
  exact Integrable.of_bound hcont.measurable.aestronglyMeasurable ‖H‖
    (ae_of_all _ fun p ↦ H.norm_coe_le_norm (p t))

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- Joint integrability of `(p, u) ↦ H(p u)` for a probability law on paths and Lebesgue measure on
a finite interval. -/
private lemma integrable_pathEval_prod
    (P : Measure (C(ℝ≥0, OnePoint S))) [IsProbabilityMeasure P]
    (H : OnePoint S →ᵇ ℝ) (s : ℝ≥0) :
    Integrable (Function.uncurry fun (p : C(ℝ≥0, OnePoint S)) (u : ℝ≥0) ↦ H (p u))
      (P.prod (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) s))) := by
  have hjoint : Continuous fun q : C(ℝ≥0, OnePoint S) × ℝ≥0 ↦ H (q.1 q.2) :=
    H.continuous.comp continuous_eval
  change Integrable (fun q : C(ℝ≥0, OnePoint S) × ℝ≥0 ↦ H (q.1 q.2)) _
  exact Integrable.of_bound hjoint.measurable.aestronglyMeasurable ‖H‖
    (ae_of_all _ fun q ↦ H.norm_coe_le_norm (q.1 q.2))

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- Fubini for the evaluation process of a bounded continuous function along continuous paths. -/
private lemma integral_pathEval_swap
    (P : Measure (C(ℝ≥0, OnePoint S))) [IsProbabilityMeasure P]
    (H : OnePoint S →ᵇ ℝ) (s : ℝ≥0) :
    ∫ p, (∫ u in Set.Ioc (0 : ℝ≥0) s, H (p u) ∂lebesgueNNReal) ∂P =
      ∫ u in Set.Ioc (0 : ℝ≥0) s, (∫ p, H (p u) ∂P) ∂lebesgueNNReal :=
  integral_integral_swap (integrable_pathEval_prod P H s)

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The double integral of a bounded continuous function along continuous paths is bounded by its
supremum norm times the length of the time interval. -/
private lemma abs_integral_pathEval_le
    (P : Measure (C(ℝ≥0, OnePoint S))) [IsProbabilityMeasure P]
    (H : OnePoint S →ᵇ ℝ) (s : ℝ≥0) :
    |∫ p, (∫ u in Set.Ioc (0 : ℝ≥0) s, H (p u) ∂lebesgueNNReal) ∂P| ≤
      ‖H‖ * (s : ℝ) := by
  have hmeasure : lebesgueNNReal (Set.Ioc (0 : ℝ≥0) s) < ⊤ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hinner (u : ℝ≥0) : ‖∫ p : C(ℝ≥0, OnePoint S), H (p u) ∂P‖ ≤ ‖H‖ := by
    have h := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun p : C(ℝ≥0, OnePoint S) ↦ H (p u)) (C := ‖H‖)
      (ae_of_all _ fun p ↦ H.norm_coe_le_norm (p u))
    simpa [Measure.real] using h
  have hnorm := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal)
    (f := fun u : ℝ≥0 ↦ ∫ p : C(ℝ≥0, OnePoint S), H (p u) ∂P)
    (s := Set.Ioc (0 : ℝ≥0) s) (C := ‖H‖) hmeasure (fun u _ ↦ hinner u)
  rw [integral_pathEval_swap P H s]
  simpa [Real.norm_eq_abs, Measure.real, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc] using hnorm

/-- The integral of a constant over `(0, s]` for nonnegative Lebesgue measure. -/
private lemma integral_Ioc_const (c : ℝ) (s : ℝ≥0) :
    ∫ _ in Set.Ioc (0 : ℝ≥0) s, c ∂lebesgueNNReal = (s : ℝ) * c := by
  rw [Kallenberg.Internal.BrownianCalculus.integral_Ioc_lebesgueNNReal_eq (F := fun _ ↦ c)
    (a := 0) (b := s) zero_le, intervalIntegral.integral_const]
  simp

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] in
/-- The expectation of an increment of a martingale is zero. -/
private lemma integral_inc_eq_zero
    {P : Measure (C(ℝ≥0, OnePoint S))} [IsProbabilityMeasure P]
    {q r : S → ℝ}
    (hm : Martingale (fun (t : ℝ≥0) (p : C(ℝ≥0, OnePoint S)) ↦ inc q r t p)
      (evalFiltration (OnePoint S)) P) (s : ℝ≥0) :
    ∫ p, inc q r s p ∂P = 0 := by
  have h := hm.setIntegral_eq (i := (0 : ℝ≥0)) (j := s) (s := Set.univ)
    zero_le MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h
  rw [← h]
  simp

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] in
/-- The expectation identity obtained by integrating the increment of a martingale from time `0` to
time `s`. -/
private lemma expected_increment_eq
    {P : Measure (C(ℝ≥0, OnePoint S))} [IsProbabilityMeasure P]
    {q r : S → ℝ} {x : S}
    (Qbar Rbar : OnePoint S →ᵇ ℝ)
    (hQ : ∀ z : OnePoint S, z.elim 0 q = Qbar z)
    (hR : ∀ z : OnePoint S, z.elim 0 r = Rbar z)
    (hm : Martingale (fun (t : ℝ≥0) (p : C(ℝ≥0, OnePoint S)) ↦ inc q r t p)
      (evalFiltration (OnePoint S)) P)
    (h0 : ∀ᵐ p ∂P, p 0 = (x : OnePoint S)) (s : ℝ≥0) :
    (∫ p, Qbar (p s) ∂P) - q x =
      ∫ p, (∫ u in Set.Ioc (0 : ℝ≥0) s, Rbar (p u) ∂lebesgueNNReal) ∂P := by
  have hQint_s := integrable_pathEval P Qbar s
  have hQint_0 := integrable_pathEval P Qbar 0
  have hRint : Integrable (fun p : C(ℝ≥0, OnePoint S) ↦
      ∫ u in Set.Ioc (0 : ℝ≥0) s, Rbar (p u) ∂lebesgueNNReal) P :=
    (integrable_pathEval_prod P Rbar s).integral_prod_left
  have hsplit : ∫ p, inc q r s p ∂P =
      (∫ p, Qbar (p s) ∂P) - (∫ p, Qbar (p 0) ∂P) -
        ∫ p, (∫ u in Set.Ioc (0 : ℝ≥0) s, Rbar (p u) ∂lebesgueNNReal) ∂P := by
    have hfun : (fun p : C(ℝ≥0, OnePoint S) ↦ inc q r s p) =
        fun p ↦ Qbar (p s) - Qbar (p 0) -
          ∫ u in Set.Ioc (0 : ℝ≥0) s, Rbar (p u) ∂lebesgueNNReal := by
      funext p
      simp only [inc]
      rw [hQ (p s), hQ (p 0)]
      rw [show (∫ u in Set.Ioc (0 : ℝ≥0) s, (p u).elim 0 r ∂lebesgueNNReal) =
          ∫ u in Set.Ioc (0 : ℝ≥0) s, Rbar (p u) ∂lebesgueNNReal from
        setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ hR (p u)]
    have hABint : Integrable (fun p : C(ℝ≥0, OnePoint S) ↦ Qbar (p s) - Qbar (p 0)) P :=
      hQint_s.sub hQint_0
    rw [hfun, integral_sub hABint hRint, integral_sub hQint_s hQint_0]
  have hQ0 : ∫ p, Qbar (p 0) ∂P = q x := by
    have hae : (fun p : C(ℝ≥0, OnePoint S) ↦ Qbar (p 0)) =ᵐ[P] fun _ ↦ q x := by
      filter_upwards [h0] with p hp
      rw [hp]
      exact (hQ (x : OnePoint S)).symm
    rw [integral_congr_ae hae, integral_const]
    simp [Measure.real]
  have hzero := integral_inc_eq_zero hm s
  rw [hsplit, hQ0] at hzero
  linarith

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] in
/-- Under the evaluation pushforward, the integral of an evaluation against `P` equals its integral
against `κ`. -/
private lemma map_eval_eq
    {P : Measure (C(ℝ≥0, OnePoint S))} {κ : Kernel (OnePoint S) (FellerPath S)} {x : S}
    (hlaw : P.map (fun p : C(ℝ≥0, OnePoint S) ↦ (fun t : ℝ≥0 ↦ p t)) =
      (κ (x : OnePoint S)).map Subtype.val) (t : ℝ≥0) :
    P.map (fun p : C(ℝ≥0, OnePoint S) ↦ p t) =
      (κ (x : OnePoint S)).map (fun y : FellerPath S ↦ y.1 t) := by
  have hc : Measurable (fun p : C(ℝ≥0, OnePoint S) ↦ (p : ℝ≥0 → OnePoint S)) :=
    measurable_pi_iff.2 fun s ↦ ContinuousMap.measurable_eval s
  have hsub : Measurable (Subtype.val : FellerPath S → ℝ≥0 → OnePoint S) := measurable_subtype_coe
  have hφ : Measurable (fun g : ℝ≥0 → OnePoint S ↦ g t) := measurable_pi_apply t
  have h := congrArg (fun μ : Measure (ℝ≥0 → OnePoint S) ↦ μ.map (fun g ↦ g t)) hlaw
  rw [Measure.map_map hφ hc, Measure.map_map hφ hsub] at h
  simpa [Function.comp_def] using h

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] in
/-- The integral of a bounded continuous evaluation along `P` equals its integral against `κ`. -/
private lemma integral_pathEval_eq_kernel
    {P : Measure (C(ℝ≥0, OnePoint S))} {κ : Kernel (OnePoint S) (FellerPath S)} {x : S}
    (hlaw : P.map (fun p : C(ℝ≥0, OnePoint S) ↦ (fun t : ℝ≥0 ↦ p t)) =
      (κ (x : OnePoint S)).map Subtype.val) (t : ℝ≥0) (H : OnePoint S →ᵇ ℝ) :
    ∫ p, H (p t) ∂P = ∫ y : FellerPath S, H (y.1 t) ∂κ (x : OnePoint S) := by
  have heval := map_eval_eq hlaw t
  have hevC : Measurable fun p : C(ℝ≥0, OnePoint S) ↦ p t := ContinuousMap.measurable_eval t
  have hevF : Measurable fun y : FellerPath S ↦ y.1 t :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  calc
    ∫ p, H (p t) ∂P = ∫ z, H z ∂(P.map fun p : C(ℝ≥0, OnePoint S) ↦ p t) := by
      rw [integral_map hevC.aemeasurable H.continuous.aestronglyMeasurable]
    _ = ∫ z, H z ∂((κ (x : OnePoint S)).map fun y : FellerPath S ↦ y.1 t) := by rw [heval]
    _ = ∫ y : FellerPath S, H (y.1 t) ∂κ (x : OnePoint S) := by
      rw [integral_map hevF.aemeasurable H.continuous.aestronglyMeasurable]

/-- The uniform double Dynkin estimate for the generator of a continuous-path solution of the
martingale problem. -/
theorem generator (D : HessianConnection I S)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hc : IsSmoothTensorField I c) (κ : Kernel (OnePoint S) (FellerPath S))
    (h : ∀ x : S, ∃ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P ∧
      Full D a c (evalFiltration (OnePoint S)) P id ∧ (∀ᵐ p ∂P, p 0 = ↑x) ∧
      P.map (fun p t ↦ p t) = (κ x).map Subtype.val) :
    HasSmoothGenerator I κ (op D a c) := by
  have _ : BoundarylessManifold I S := inferInstance
  have _ : SecondCountableTopology S := inferInstance
  have _ : BorelSpace S := inferInstance
  let _ : MeasurableSpace S := inferInstance
  intro f hf
  let g : C^∞⟮I, S; ℝ⟯ := smoothOp D a c hc f
  have hg_compact : HasCompactSupport (g : S → ℝ) :=
    hasCompactSupport_smoothOp D a c hc f hf
  let h' : C^∞⟮I, S; ℝ⟯ := smoothOp D a c hc g
  have hh_compact : HasCompactSupport (h' : S → ℝ) :=
    hasCompactSupport_smoothOp D a c hc g hg_compact
  let Fbar : OnePoint S →ᵇ ℝ := pointElim f hf
  let Gbar : OnePoint S →ᵇ ℝ := pointElim g hg_compact
  let Hbar : OnePoint S →ᵇ ℝ := pointElim h' hh_compact
  have hFbar : ∀ z : OnePoint S, z.elim 0 f = Fbar z := fun z ↦ (pointElim_apply f hf z).symm
  have hGbar : ∀ z : OnePoint S, z.elim 0 g = Gbar z :=
    fun z ↦ (pointElim_apply g hg_compact z).symm
  have hHbar : ∀ z : OnePoint S, z.elim 0 h' = Hbar z :=
    fun z ↦ (pointElim_apply h' hh_compact z).symm
  have hpoint : ∀ (x : S) {t : ℝ≥0}, 0 < t →
      |(∫ y : FellerPath S, (y.1 t).elim 0 f ∂κ (x : OnePoint S) - f x) / (t : ℝ) -
        op D a c f x| ≤ ‖Hbar‖ * (t : ℝ) := by
    intro x t ht
    obtain ⟨P, hP, hFull, h0, hlaw⟩ := h x
    have hmf : Martingale (fun (t : ℝ≥0) (p : C(ℝ≥0, OnePoint S)) ↦ inc f (op D a c f) t p)
        (evalFiltration (OnePoint S)) P := hFull.2.2 f hf
    have hmg : Martingale (fun (t : ℝ≥0) (p : C(ℝ≥0, OnePoint S)) ↦ inc g (op D a c g) t p)
        (evalFiltration (OnePoint S)) P := hFull.2.2 g hg_compact
    let I : ℝ≥0 → ℝ := fun s ↦ ∫ p : C(ℝ≥0, OnePoint S), Gbar (p s) ∂P
    have hGest (s : ℝ≥0) : |I s - g x| ≤ ‖Hbar‖ * (s : ℝ) := by
      dsimp [I]
      rw [expected_increment_eq (P := P) (x := x) (q := (g : S → ℝ)) (r := (h' : S → ℝ))
        Gbar Hbar hGbar hHbar hmg h0 s]
      exact abs_integral_pathEval_le P Hbar s
    have hFident : (∫ p : C(ℝ≥0, OnePoint S), Fbar (p t) ∂P) - f x =
        ∫ p, (∫ u in Set.Ioc (0 : ℝ≥0) t, Gbar (p u) ∂lebesgueNNReal) ∂P :=
      expected_increment_eq (P := P) (x := x) (q := (f : S → ℝ)) (r := (g : S → ℝ))
        Fbar Gbar hFbar hGbar hmf h0 t
    have hpath : ∫ y : FellerPath S, (y.1 t).elim 0 f ∂κ (x : OnePoint S) =
        ∫ p : C(ℝ≥0, OnePoint S), Fbar (p t) ∂P := by
      calc
        ∫ y : FellerPath S, (y.1 t).elim 0 f ∂κ (x : OnePoint S)
            = ∫ y : FellerPath S, Fbar (y.1 t) ∂κ (x : OnePoint S) := by
              refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
              exact (pointElim_apply f hf (y.1 t)).symm
        _ = ∫ p : C(ℝ≥0, OnePoint S), Fbar (p t) ∂P :=
          (integral_pathEval_eq_kernel hlaw t Fbar).symm
    have hIint : Integrable I (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) t)) := by
      exact (integrable_pathEval_prod P Gbar t).integral_prod_right
    have hsub : (∫ u in Set.Ioc (0 : ℝ≥0) t, (I u - g x) ∂lebesgueNNReal) =
        ((∫ p : C(ℝ≥0, OnePoint S), Fbar (p t) ∂P) - f x) - (t : ℝ) * g x := by
      have hcint : Integrable (fun _ : ℝ≥0 ↦ g x)
          (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) t)) := integrable_const _
      have hsubint : ∫ u in Set.Ioc (0 : ℝ≥0) t, (I u - g x) ∂lebesgueNNReal =
          (∫ u in Set.Ioc (0 : ℝ≥0) t, I u ∂lebesgueNNReal) -
            ∫ u in Set.Ioc (0 : ℝ≥0) t, g x ∂lebesgueNNReal :=
        integral_sub hIint hcint
      have hIeq : (∫ u in Set.Ioc (0 : ℝ≥0) t, I u ∂lebesgueNNReal) =
          ∫ p, (∫ u in Set.Ioc (0 : ℝ≥0) t, Gbar (p u) ∂lebesgueNNReal) ∂P :=
        (integral_pathEval_swap P Gbar t).symm
      rw [hsubint, integral_Ioc_const, hIeq, ← hFident]
    have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
    have hdiv : ((∫ p : C(ℝ≥0, OnePoint S), Fbar (p t) ∂P) - f x) / (t : ℝ) - g x =
        (1 / (t : ℝ)) * ∫ u in Set.Ioc (0 : ℝ≥0) t, (I u - g x) ∂lebesgueNNReal := by
      rw [hsub]
      field_simp [htR.ne']
    have hmeasure : lebesgueNNReal (Set.Ioc (0 : ℝ≥0) t) < ⊤ := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp
    have hnorm_u (u : ℝ≥0) (hu : u ∈ Set.Ioc (0 : ℝ≥0) t) :
        ‖I u - g x‖ ≤ ‖Hbar‖ * (t : ℝ) := by
      rw [Real.norm_eq_abs]
      exact (hGest u).trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu.2) (norm_nonneg Hbar))
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal)
      (f := fun u : ℝ≥0 ↦ I u - g x) (s := Set.Ioc (0 : ℝ≥0) t)
      (C := ‖Hbar‖ * (t : ℝ)) hmeasure (fun u hu ↦ hnorm_u u hu)
    have hnorm' : ‖∫ u in Set.Ioc (0 : ℝ≥0) t, (I u - g x) ∂lebesgueNNReal‖ ≤
        (‖Hbar‖ * (t : ℝ)) * (t : ℝ) := by
      simpa [Measure.real, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc] using hnorm
    rw [hpath]
    change |((∫ p : C(ℝ≥0, OnePoint S), Fbar (p t) ∂P) - f x) / (t : ℝ) - g x| ≤
      ‖Hbar‖ * (t : ℝ)
    rw [hdiv, abs_mul, abs_of_pos (one_div_pos.mpr htR)]
    calc
      (1 / (t : ℝ)) * |∫ u in Set.Ioc (0 : ℝ≥0) t, (I u - g x) ∂lebesgueNNReal|
          = (1 / (t : ℝ)) *
              ‖∫ u in Set.Ioc (0 : ℝ≥0) t, (I u - g x) ∂lebesgueNNReal‖ := by
            rw [← Real.norm_eq_abs]
      _ ≤ (1 / (t : ℝ)) * ((‖Hbar‖ * (t : ℝ)) * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hnorm' (le_of_lt (one_div_pos.mpr htR))
      _ = ‖Hbar‖ * (t : ℝ) := by
        field_simp [htR.ne']
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  let C := ‖Hbar‖
  have hCpos : 0 < C + 1 := by positivity
  let δ : ℝ≥0 := ⟨ε / (C + 1), (div_pos hε hCpos).le⟩
  have hδpos : (0 : ℝ≥0) < δ := by
    change (0 : ℝ) < ε / (C + 1)
    exact div_pos hε hCpos
  filter_upwards [Ioo_mem_nhdsGT hδpos] with t ht
  intro x
  have ht0 : 0 < t := ht.1
  have htδ : (t : ℝ) < ε / (C + 1) := by
    calc
      (t : ℝ) < (δ : ℝ) := NNReal.coe_lt_coe.mpr ht.2
      _ = ε / (C + 1) := rfl
  have hb := hpoint x ht0
  rw [Real.dist_eq]
  have hneg : op D a c f x -
      (∫ y : FellerPath S, (y.1 t).elim 0 f ∂κ (x : OnePoint S) - f x) / (t : ℝ) =
      -((∫ y : FellerPath S, (y.1 t).elim 0 f ∂κ (x : OnePoint S) - f x) / (t : ℝ) -
        op D a c f x) := by
    ring
  rw [hneg, abs_neg]
  calc
    |(∫ y : FellerPath S, (y.1 t).elim 0 f ∂κ (x : OnePoint S) - f x) / (t : ℝ) -
        op D a c f x| ≤ C * (t : ℝ) := hb
    _ ≤ (C + 1) * (t : ℝ) := by
      gcongr
      linarith
    _ < ε := by
      have hmul : (C + 1) * (t : ℝ) < (C + 1) * (ε / (C + 1)) :=
        mul_lt_mul_of_pos_left htδ hCpos
      rwa [mul_div_cancel₀ ε hCpos.ne'] at hmul

end Kallenberg.Internal.StochasticGeometry.GeneratorEstimate
