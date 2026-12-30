/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IteratedKernels
public import Kallenberg.Internal.MalliavinCalculus.TerminalChange
public import Kallenberg.Internal.MalliavinCalculus.TupleShift
public import Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral
import all Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral -- private `isFiltrationBrownianReal_of_isCompleteInducedFiltration`
import Kallenberg.StochasticCalculus.MartingaleIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.Process.Adapted

/-! # Auxiliary results: Uniqueness and one integration

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IteratedIntegralChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Topology

universe u

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}

/-- Two terminal integrals with respect to the same Brownian motion and almost everywhere equal
integrands have almost surely equal terminal variables. -/
private theorem terminalIntegral_unique (hB : IsBrownianReal B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {U V : ℝ≥0 → Ω → ℝ} {x y : Ω → ℝ}
    (hU : IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ U) x)
    (hV : IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ V) y)
    (hUV : ∀ᵐ t ∂lebesgueNNReal, U t =ᵐ[P] V t) : x =ᵐ[P] y := by
  let terminalIntegralProbability : IsProbabilityMeasure P :=
    hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hVprog : IsStronglyProgressive 𝓕 V := by
    obtain ⟨J, hJ, -⟩ := hV
    exact (hJ ()).integrand.isStronglyProgressive
  have hU' : IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ V) x :=
    TerminalChange.change_row hB h𝓕 hU hVprog hUV (ae_eq_refl x)
  obtain ⟨hcomp, hrc, -⟩ :=
    Internal.BrownianCalculus.isFiltrationBrownianReal_of_isCompleteInducedFiltration hB h𝓕
  let terminalIntegralRightContinuous : 𝓕.IsRightContinuous := hrc
  obtain ⟨J, hJ, hlim⟩ := hU'
  obtain ⟨J', hJ', hlim'⟩ := hV
  have hInd : Indistinguishable P (J ()) (J' ()) :=
    Kallenberg.isStochasticIntegral_unique hcomp (hJ ()) (hJ' ())
  filter_upwards [hlim, hlim', hInd] with ω h1 h2 h3
  have h1' : Tendsto (fun t : ℝ≥0 ↦ J () t ω) atTop (𝓝 (x ω)) := by
    simpa only [Finset.univ_unique, Finset.sum_singleton] using h1
  have h2' : Tendsto (fun t : ℝ≥0 ↦ J' () t ω) atTop (𝓝 (y ω)) := by
    simpa only [Finset.univ_unique, Finset.sum_singleton] using h2
  exact tendsto_nhds_unique h1' (h2'.congr fun t ↦ (h3 t).symm)

/-- Check of `IsIteratedItoIntegral`: the iterated integral does not depend on the versions chosen
in each step. If `V x = V' x` almost surely, for almost every `x`, then every iterated integral of
`V` is almost surely equal to every iterated integral of `V'`. -/
theorem ae_eq_of_isIteratedItoIntegral (hB : IsBrownianReal B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {n : ℕ}
    {V V' : (Fin n → ℝ≥0) → Ω → ℝ} {ξ ξ' : Ω → ℝ}
    (hV : ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ lebesgueNNReal, V x =ᵐ[P] V' x)
    (hξ : IsIteratedItoIntegral 𝓕 P B V ξ) (hξ' : IsIteratedItoIntegral 𝓕 P B V' ξ') : ξ =ᵐ[P] ξ' := by
  induction n generalizing ξ ξ' with
  | zero =>
    have h0 : V (Fin.elim0 : Fin 0 → ℝ≥0) =ᵐ[P] V' (Fin.elim0 : Fin 0 → ℝ≥0) := by
      have hV' : ∀ᵐ x ∂(Measure.dirac (Fin.elim0 : Fin 0 → ℝ≥0)), V x =ᵐ[P] V' x := by
        rwa [Measure.pi_of_empty (fun _ : Fin 0 ↦ lebesgueNNReal) (Fin.elim0 : Fin 0 → ℝ≥0)] at hV
      simpa only [ae_dirac_eq, Filter.eventually_pure] using hV'
    have hξ0 : ξ =ᵐ[P] V (Fin.elim0 : Fin 0 → ℝ≥0) := hξ
    have hξ0' : ξ' =ᵐ[P] V' (Fin.elim0 : Fin 0 → ℝ≥0) := hξ'
    filter_upwards [hξ0, hξ0', h0] with ω h1 h2 h3
    exact h1.trans (h3.trans h2.symm)
  | succ n ih =>
    obtain ⟨V₁, W₁, -, hV₁_eq, hW₁_term, hW₁_iter⟩ := hξ
    obtain ⟨V₂, W₂, -, hV₂_eq, hW₂_term, hW₂_iter⟩ := hξ'
    have hV12 : ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) ↦ lebesgueNNReal), V₁ x =ᵐ[P] V₂ x := by
      filter_upwards [hV₁_eq, hV, hV₂_eq] with x h1 h2 h3
      exact h1.trans (h2.trans h3.symm)
    have hpair : ∀ᵐ p ∂((Measure.pi fun _ : Fin n ↦ lebesgueNNReal).prod lebesgueNNReal),
        V₁ (Fin.cons p.2 p.1) =ᵐ[P] V₂ (Fin.cons p.2 p.1) :=
      (TupleShift.join n).quasiMeasurePreserving.ae hV12
    have htail_eq : ∀ᵐ s ∂Measure.pi (fun _ : Fin n ↦ lebesgueNNReal),
        ∀ᵐ t ∂lebesgueNNReal, V₁ (Fin.cons t s) =ᵐ[P] V₂ (Fin.cons t s) :=
      Measure.ae_ae_of_ae_prod hpair
    have hW_eq : ∀ᵐ s ∂Measure.pi (fun _ : Fin n ↦ lebesgueNNReal), W₁ s =ᵐ[P] W₂ s := by
      filter_upwards [hW₁_term, hW₂_term, htail_eq] with s h1 h2 h3
      exact terminalIntegral_unique hB h𝓕 h1 h2 h3
    exact ih hW_eq hW₁_iter hW₂_iter

/-- Check of `IsIteratedItoIntegral`: for one variable and a progressive integrand, it is the
integral `∫_0^∞ U dB` of the library. -/
theorem isIteratedItoIntegral_one_iff (hB : IsBrownianReal B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {U : ℝ≥0 → Ω → ℝ} (hU : IsStronglyProgressive 𝓕 U) {ξ : Ω → ℝ} :
    IsIteratedItoIntegral 𝓕 P B (fun x : Fin 1 → ℝ≥0 ↦ U (x 0)) ξ ↔
      IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ U) ξ := by
  constructor
  · intro h
    obtain ⟨V', W, -, hV'ae, hWterm, hWiter⟩ := h
    have hterm0 : IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B)
        (fun _ t ↦ V' (Fin.cons t (Fin.elim0 : Fin 0 → ℝ≥0))) (W (Fin.elim0 : Fin 0 → ℝ≥0)) := by
      have hWterm' : ∀ᵐ s ∂(Measure.dirac (Fin.elim0 : Fin 0 → ℝ≥0)),
          IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B)
            (fun _ t ↦ V' (Fin.cons t s)) (W s) := by
        rwa [Measure.pi_of_empty (fun _ : Fin 0 ↦ lebesgueNNReal) (Fin.elim0 : Fin 0 → ℝ≥0)] at hWterm
      simpa only [ae_dirac_eq, Filter.eventually_pure] using hWterm'
    have hV'ae_prod : ∀ᵐ p ∂((Measure.pi fun _ : Fin 0 ↦ lebesgueNNReal).prod lebesgueNNReal),
        V' (Fin.cons p.2 p.1) =ᵐ[P] (fun x : Fin 1 → ℝ≥0 ↦ U (x 0)) (Fin.cons p.2 p.1) :=
      (TupleShift.join 0).quasiMeasurePreserving.ae hV'ae
    have h1 : ∀ᵐ s ∂Measure.pi (fun _ : Fin 0 ↦ lebesgueNNReal),
        ∀ᵐ t ∂lebesgueNNReal, V' (Fin.cons t s) =ᵐ[P] (fun x : Fin 1 → ℝ≥0 ↦ U (x 0)) (Fin.cons t s) :=
      Measure.ae_ae_of_ae_prod hV'ae_prod
    have h2 : ∀ᵐ s ∂(Measure.dirac (Fin.elim0 : Fin 0 → ℝ≥0)),
        ∀ᵐ t ∂lebesgueNNReal,
          V' (Fin.cons t s) =ᵐ[P] (fun x : Fin 1 → ℝ≥0 ↦ U (x 0)) (Fin.cons t s) := by
      rwa [Measure.pi_of_empty (fun _ : Fin 0 ↦ lebesgueNNReal) (Fin.elim0 : Fin 0 → ℝ≥0)] at h1
    have h3 : ∀ᵐ t ∂lebesgueNNReal,
        V' (Fin.cons t (Fin.elim0 : Fin 0 → ℝ≥0)) =ᵐ[P]
          (fun x : Fin 1 → ℝ≥0 ↦ U (x 0)) (Fin.cons t (Fin.elim0 : Fin 0 → ℝ≥0)) := by
      simpa only [ae_dirac_eq, Filter.eventually_pure] using h2
    have he : ∀ᵐ t ∂lebesgueNNReal, V' (Fin.cons t (Fin.elim0 : Fin 0 → ℝ≥0)) =ᵐ[P] U t := by
      filter_upwards [h3] with t ht
      simpa only [Fin.cons_zero] using ht
    have hWiter' : ξ =ᵐ[P] W (Fin.elim0 : Fin 0 → ℝ≥0) := hWiter
    exact TerminalChange.change_row hB h𝓕 hterm0 hU he hWiter'.symm
  · intro hterm
    refine ⟨fun x : Fin 1 → ℝ≥0 ↦ U (x 0), fun _ : Fin 0 → ℝ≥0 ↦ ξ, ?_, ?_, ?_, ?_⟩
    · intro r
      have hmeas : Measurable[(inferInstance : MeasurableSpace ((Fin 0 → ℝ≥0) × Set.Iic r)).prod (𝓕 r),
          (Subtype.instMeasurableSpace : MeasurableSpace (Set.Iic r)).prod (𝓕 r)]
          fun p : ((Fin 0 → ℝ≥0) × Set.Iic r) × Ω ↦ (p.1.2, p.2) :=
        Measurable.prodMk (measurable_snd.comp measurable_fst) measurable_snd
      have hcomp := (hU r).measurable.comp hmeas
      simpa [Function.comp_def, Fin.cons_zero] using hcomp
    · exact Filter.Eventually.of_forall fun x ↦ ae_eq_refl (U (x 0))
    · refine Filter.Eventually.of_forall fun s ↦ ?_
      simpa [Fin.cons_zero] using hterm
    · exact ae_eq_refl ξ

end Kallenberg.Internal.MalliavinCalculus
