/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.ResolventEquation
public import Kallenberg.Internal.Feller.TransitionKernels
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Auxiliary results ([kallenberg2021], 17.16, and conditional expectations of a Feller process)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Regularization`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

section ConditionalExpectation

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

omit [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [BorelSpace (OnePoint S)] in
/-- For a process with transition kernels `μ`, the conditional expectation of `g ∘ X t` given
`𝓕 s`, for `s ≤ t` and bounded measurable `g`, is the integral of `g` against `μ (t - s) (X s)`. -/
theorem condExp_comp_ae_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → OnePoint S} {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    {s t : ℝ≥0} (hst : s ≤ t) {g : OnePoint S → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C, ∀ y, |g y| ≤ C) :
    P[g ∘ X t | 𝓕 s] =ᵐ[P] fun ω ↦ ∫ y, g y ∂μ (t - s) (X s ω) := by
  have hmarkov : IsMarkovKernel (μ (t - s)) := hX.isMarkovKernel hst
  have hXs : Measurable (X s) := (hX.adapted s).mono (𝓕.le s) le_rfl
  have hXt : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  rcases hg_bdd with ⟨C, hC⟩
  have hg_sm : StronglyMeasurable g := hg_meas.stronglyMeasurable
  have hbar_sm : StronglyMeasurable (fun z : OnePoint S ↦ ∫ y, g y ∂μ (t - s) z) :=
    StronglyMeasurable.integral_kernel (κ := μ (t - s)) hg_sm
  let g' : Ω → ℝ := fun ω ↦ ∫ y, g y ∂μ (t - s) (X s ω)
  have hg'_sm : StronglyMeasurable[𝓕 s] g' := by
    exact hbar_sm.comp_measurable (hX.adapted s)
  have hbound : ∀ ω, ‖g' ω‖ ≤ C := by
    intro ω
    calc
      ‖g' ω‖ = ‖∫ y, g y ∂μ (t - s) (X s ω)‖ := rfl
      _ ≤ C * (μ (t - s) (X s ω)).real Set.univ := by
        exact norm_integral_le_of_norm_le_const
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hC y)
      _ = C := by simp
  have hf : Integrable (g ∘ X t) P := by
    refine Integrable.of_bound ?_ C (ae_of_all _ fun ω ↦ ?_)
    · exact (hg_meas.comp hXt).stronglyMeasurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hC (X t ω)
  have hmap : ∀ A, MeasurableSet[𝓕 s] A →
      (P.restrict A).map (X t) = μ (t - s) ∘ₘ (P.restrict A).map (X s) := by
    intro A hA
    apply Measure.ext
    intro B hB
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    have hind : ∫ ω in A, (X t ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        (((P.restrict A).map (X t)) B).toReal := by
      rw [integral_indicator_const _ (hXt hB), smul_eq_mul, mul_one, Measure.map_apply hXt hB]
      rfl
    have hker : ∫ ω in A, (μ (t - s) (X s ω)).real B ∂P =
        ((μ (t - s) ∘ₘ (P.restrict A).map (X s)) B).toReal := by
      rw [Measure.bind_apply hB (μ (t - s)).aemeasurable,
        lintegral_map ((μ (t - s)).measurable_coe hB) hXs]
      exact integral_toReal (((μ (t - s)).measurable_coe hB).comp hXs).aemeasurable
        (ae_of_all _ fun ω ↦ measure_lt_top _ _)
    rw [← hind, ← hker, ← setIntegral_condExp (𝓕.le s) ((integrable_const (1 : ℝ)).indicator (hXt hB)) hA]
    exact setIntegral_congr_ae (𝓕.le s A hA) ((hX.condProb hst hB).mono fun ω hω _ ↦ hω)
  have hg_eq : ∀ A : Set Ω, MeasurableSet[𝓕 s] A → P A < ∞ →
      ∫ ω in A, g' ω ∂P = ∫ ω in A, g (X t ω) ∂P := by
    intro A hA _
    have hstep : ∫ y, g y ∂(μ (t - s) ∘ₘ (P.restrict A).map (X s)) =
        ∫ z, (∫ y, g y ∂μ (t - s) z) ∂(P.restrict A).map (X s) := by
      have hfin : IsFiniteMeasure
          ((μ (t - s) ∘ₖ Kernel.const Unit ((P.restrict A).map (X s))) ()) := by
        change IsFiniteMeasure (Measure.bind ((P.restrict A).map (X s)) (μ (t - s)))
        infer_instance
      have hint : Integrable g
          ((μ (t - s) ∘ₖ Kernel.const Unit ((P.restrict A).map (X s))) ()) :=
        Integrable.of_bound hg_sm.aestronglyMeasurable C
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hC y)
      have hcomp := Kernel.integral_comp (η := μ (t - s))
        (κ := Kernel.const Unit ((P.restrict A).map (X s))) (a := ()) (f := g) hint
      simpa only [Kernel.comp_apply, Kernel.const_apply] using hcomp
    calc
      ∫ ω in A, g' ω ∂P
          = ∫ z, (∫ y, g y ∂μ (t - s) z) ∂(P.restrict A).map (X s) := by
              exact (integral_map (μ := P.restrict A) hXs.aemeasurable
                hbar_sm.aestronglyMeasurable).symm
      _ = ∫ y, g y ∂(μ (t - s) ∘ₘ (P.restrict A).map (X s)) := hstep.symm
      _ = ∫ y, g y ∂((P.restrict A).map (X t)) := by rw [← hmap A hA]
      _ = ∫ ω in A, g (X t ω) ∂P := by
              exact integral_map (μ := P.restrict A) hXt.aemeasurable hg_sm.aestronglyMeasurable
  have hgm : AEStronglyMeasurable[𝓕 s] g' P := hg'_sm.aestronglyMeasurable
  have hmain := ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) hf
    (fun A hA _ ↦ Integrable.of_bound
      ((hgm.mono (𝓕.le s)).mono_measure Measure.restrict_le_self) C (ae_of_all _ hbound))
    hg_eq hgm
  exact hmain.symm

variable {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The resolvent at rate `1` is bounded by its integral over the tail `[h, ∞)` under the
semigroup, when `f ≥ 0`. -/
private lemma semigroup_resolvent_apply_le (hT : IsFellerSemigroup T) {f : C₀(S, ℝ)}
    (hf : ∀ x, 0 ≤ f x) (h : ℝ≥0) (x : S) :
    T h (fellerResolvent T 1 f) x ≤ Real.exp (h : ℝ) * fellerResolvent T 1 f x := by
  have hcomp : T h (fellerResolvent T 1 f) = fellerResolvent T 1 (T h f) := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      semigroup_comp_resolvent hT zero_lt_one h]
  let g : ℝ → ℝ := fun v ↦ Real.exp (-v) * T (Real.toNNReal v) f x
  have hg_int : IntegrableOn g (Set.Ici (0 : ℝ)) := by
    rw [← integrable_lebesgueNNReal_iff (g := g)]
    have h0 := integrable_weighted_semigroup_apply hT zero_lt_one f x
    refine h0.congr ?_
    filter_upwards with u
    dsimp only [g]
    rw [Real.toNNReal_coe, neg_one_mul]
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ici (0 : ℝ))] g := by
    refine ae_of_all _ fun v ↦ ?_
    dsimp only [g]
    exact mul_nonneg (Real.exp_pos _).le (hT.nonneg (Real.toNNReal v) f hf x)
  calc
    T h (fellerResolvent T 1 f) x
        = fellerResolvent T 1 (T h f) x := by rw [hcomp]
    _ = ∫ u : ℝ≥0, Real.exp (-1 * (u : ℝ)) * T u (T h f) x ∂lebesgueNNReal :=
        (fellerResolvent_apply hT zero_lt_one (T h f) x).2.2
    _ = ∫ u : ℝ≥0, Real.exp (-(u : ℝ)) * T (u + h) f x ∂lebesgueNNReal := by
        apply integral_congr_ae
        filter_upwards with u
        rw [neg_one_mul]
        congr 2
        rw [hT.add u h]
        exact (ContinuousLinearMap.comp_apply (T u) (T h) f).symm
    _ = Real.exp (h : ℝ) * ∫ u : ℝ≥0, g ((h : ℝ) + (u : ℝ)) ∂lebesgueNNReal := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with u
        dsimp only [g]
        rw [← NNReal.coe_add, Real.toNNReal_coe]
        have he : Real.exp (-(u : ℝ)) = Real.exp (h : ℝ) * Real.exp (-((h : ℝ) + (u : ℝ))) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [he, mul_assoc]
        congr 2
        rw [add_comm u h]
    _ = Real.exp (h : ℝ) * ∫ v in Set.Ici (h : ℝ), g v := by
        rw [integral_add_lebesgueNNReal g h]
    _ ≤ Real.exp (h : ℝ) * ∫ v in Set.Ici (0 : ℝ), g v := by
        exact mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hg_int hg_nonneg
            (ae_of_all _ fun v hv ↦ le_trans h.coe_nonneg (Set.mem_Ici.mp hv)))
          (Real.exp_pos _).le
    _ = Real.exp (h : ℝ) * fellerResolvent T 1 f x := by
        congr 1
        rw [← integral_lebesgueNNReal_eq_setIntegral (g := g),
          (fellerResolvent_apply hT zero_lt_one f x).2.2]
        apply integral_congr_ae
        filter_upwards with u
        dsimp only [g]
        rw [Real.toNNReal_coe, neg_one_mul]

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- For a Feller process with semigroup `T`, the conditional expectation of `f(X t)` given `𝓕 s`,
for `s ≤ t` and `f ∈ C₀(S)`, is `T (t - s) f (X s)`. -/
theorem condExp_toOnePoint_ae_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → OnePoint S}
    (hX : IsFellerProcess T X 𝓕 P) {s t : ℝ≥0} (hst : s ≤ t) (f : C₀(S, ℝ)) :
    P[fun ω ↦ f.toOnePoint (X t ω) | 𝓕 s] =ᵐ[P]
      fun ω ↦ (T (t - s) f).toOnePoint (X s ω) := by
  obtain ⟨μ, hμ, hXμ⟩ := hX.exists_kernels
  have hg_meas : Measurable f.toOnePoint := f.toOnePoint.continuous.measurable
  have hg_bdd : ∃ C, ∀ y, |f.toOnePoint y| ≤ C :=
    ⟨‖f.toOnePoint‖, fun y ↦ by
      rw [← Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm f.toOnePoint y⟩
  have h := condExp_comp_ae_eq hXμ hst hg_meas hg_bdd
  filter_upwards [h] with ω hω
  change P[f.toOnePoint ∘ X t | 𝓕 s] ω = (T (t - s) f).toOnePoint (X s ω)
  rw [hω]
  exact (toOnePoint_apply_eq_integral hμ (t - s) f (X s ω)).symm

/-- [kallenberg2021], Lemma 17.16: for `f ∈ C₀(S)` with `f ≥ 0`, the process
`Y_t = e^{-t} R_1 f(X_t)` is a supermartingale, for every Feller process `X`, with any initial law,
and for its filtration. Here `R_1 f(∞) = 0`. No regularity of the paths is assumed. -/
theorem supermartingale_exp_mul_fellerResolvent {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → OnePoint S}
    (hX : IsFellerProcess T X 𝓕 P) {f : C₀(S, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    Supermartingale (fun (t : ℝ≥0) ω ↦
      Real.exp (-t) * (fellerResolvent T 1 f).toOnePoint (X t ω)) 𝓕 P := by
  have hT : IsFellerSemigroup T := hX.isFellerSemigroup
  obtain ⟨μ, hμ, hXμ⟩ := hX.exists_kernels
  have hR_meas : Measurable (fellerResolvent T 1 f).toOnePoint :=
    (fellerResolvent T 1 f).toOnePoint.continuous.measurable
  have hY_sm (t : ℝ≥0) : StronglyMeasurable[𝓕 t]
      (fun ω ↦ Real.exp (-t) * (fellerResolvent T 1 f).toOnePoint (X t ω)) := by
    have hcomp : Measurable[𝓕 t] (fun ω ↦ (fellerResolvent T 1 f).toOnePoint (X t ω)) :=
      hR_meas.comp (hXμ.adapted t)
    exact hcomp.stronglyMeasurable.const_mul (Real.exp (-t))
  have hR_bound (ω : Ω) (t : ℝ≥0) :
      ‖(fellerResolvent T 1 f).toOnePoint (X t ω)‖ ≤ ‖(fellerResolvent T 1 f).toOnePoint‖ :=
    ContinuousMap.norm_coe_le_norm (fellerResolvent T 1 f).toOnePoint (X t ω)
  have hY_int (t : ℝ≥0) :
      Integrable (fun ω ↦ Real.exp (-t) * (fellerResolvent T 1 f).toOnePoint (X t ω)) P := by
    have hbdd : ∀ ω, ‖Real.exp (-t) * (fellerResolvent T 1 f).toOnePoint (X t ω)‖ ≤
        ‖(fellerResolvent T 1 f).toOnePoint‖ := by
      intro ω
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-t) * |(fellerResolvent T 1 f).toOnePoint (X t ω)|
            ≤ 1 * ‖(fellerResolvent T 1 f).toOnePoint‖ := by
              refine mul_le_mul ?_ (hR_bound ω t) (abs_nonneg _) zero_le_one
              rw [← Real.exp_zero]
              exact Real.exp_le_exp.mpr (neg_nonpos.mpr t.coe_nonneg)
        _ = ‖(fellerResolvent T 1 f).toOnePoint‖ := one_mul _
    refine Integrable.of_bound ?_ ‖(fellerResolvent T 1 f).toOnePoint‖ (ae_of_all _ hbdd)
    exact ((hY_sm t).mono (𝓕.le t)).aestronglyMeasurable
  have hpoint (h : ℝ≥0) (z : OnePoint S) :
      (T h (fellerResolvent T 1 f)).toOnePoint z ≤
        Real.exp (h : ℝ) * (fellerResolvent T 1 f).toOnePoint z := by
    induction z using OnePoint.rec with
    | infty => simp
    | coe x => exact semigroup_resolvent_apply_le hT hf h x
  refine ⟨fun t ↦ hY_sm t, ?_, hY_int⟩
  intro s t hst
  have hce := condExp_toOnePoint_ae_eq hX hst (fellerResolvent T 1 f)
  have hmul : P[fun ω ↦ Real.exp (-t) * (fellerResolvent T 1 f).toOnePoint (X t ω) | 𝓕 s] =ᵐ[P]
      fun ω ↦ Real.exp (-t) * (T (t - s) (fellerResolvent T 1 f)).toOnePoint (X s ω) := by
    have h := condExp_smul (μ := P) (𝕜 := ℝ) (Real.exp (-t))
      (fun ω ↦ (fellerResolvent T 1 f).toOnePoint (X t ω)) (𝓕 s)
    filter_upwards [h, hce] with ω hω hceω
    rw [show P[fun ω ↦ Real.exp (-t) * (fellerResolvent T 1 f).toOnePoint (X t ω) | 𝓕 s] ω =
      P[Real.exp (-t) • fun ω ↦ (fellerResolvent T 1 f).toOnePoint (X t ω) | 𝓕 s] ω from rfl]
    rw [hω]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hceω]
  have hle : (fun ω ↦
        Real.exp (-t) * (T (t - s) (fellerResolvent T 1 f)).toOnePoint (X s ω)) ≤ᵐ[P]
      (fun ω ↦ Real.exp (-s) * (fellerResolvent T 1 f).toOnePoint (X s ω)) := by
    refine ae_of_all _ fun ω ↦ ?_
    have hpt := hpoint (t - s) (X s ω)
    have hexp : Real.exp (-t) * Real.exp ((t - s : ℝ≥0) : ℝ) = Real.exp (-s) := by
      rw [← Real.exp_add]
      congr 1
      have hts : (s : ℝ≥0) + (t - s) = t := by
        rw [add_comm, tsub_add_cancel_of_le hst]
      have ht : (t : ℝ) = (s : ℝ) + ((t - s : ℝ≥0) : ℝ) := by
        rw [← NNReal.coe_add, hts]
      linarith
    calc
      Real.exp (-t) * (T (t - s) (fellerResolvent T 1 f)).toOnePoint (X s ω)
          ≤ Real.exp (-t) * (Real.exp ((t - s : ℝ≥0) : ℝ) *
              (fellerResolvent T 1 f).toOnePoint (X s ω)) :=
            mul_le_mul_of_nonneg_left hpt (Real.exp_pos _).le
      _ = Real.exp (-s) * (fellerResolvent T 1 f).toOnePoint (X s ω) := by
            rw [← mul_assoc, hexp]
  exact hmul.trans_le hle

end ConditionalExpectation

end Kallenberg.Internal.Feller
