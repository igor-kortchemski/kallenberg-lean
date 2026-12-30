/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IteratedKernels
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.MalliavinCalculus.BrownianIntegration
public import Kallenberg.Internal.MalliavinCalculus.IntegralSeries
public import Kallenberg.Internal.MalliavinCalculus.ScalarIsometry
public import Kallenberg.Internal.MalliavinCalculus.TerminalChange
public import Kallenberg.Internal.MalliavinCalculus.TerminalDomain
import all Kallenberg.Internal.MalliavinCalculus.TerminalDomain -- private `isBrownianReal_of_isIsonormal`
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-! # Auxiliary results: Identification of every finite energy integrand

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IteratedIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Topology

universe u w

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], Proposition 19.17, the link with the integral representation of Lemma 19.12,
on which Theorem 19.11 rests: let `ξ = ∑_{n ≥ 1} ζⁿ fₙ`; in the statement `f n` is the kernel
`fₙ₊₁`, of order `n + 1`. A progressive process `U` in `L²(λ ⊗ P)` satisfies `ξ = ∫_0^∞ U dB` almost
surely if and only if, for almost every `t`, `U t = ∑ₙ ζⁿ f̂ₙ₊₁(·, t)` in `L²(P)`. So the integrand
of the representation is the sum of the series, for any choice of progressive version. -/
theorem isTerminalIntegral_iff_ae_hasSum_kernelIntegral (hζ : IsIsonormal ζ P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (hBc : ∀ᵐ ω ∂P, Continuous (B · ω)) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {ξ : Lp ℝ 2 P}
    {f : ∀ n : ℕ, (Fin (n + 1) → ℝ≥0) → ℝ} (hf : ∀ n, MemLp (f n) 2 (Measure.pi fun _ : Fin (n + 1) ↦ lebesgueNNReal))
    (hξ : HasSum (fun n ↦ hζ.kernelIntegral (f n)) ξ) {U : ℝ≥0 → Ω → ℝ} (hU : IsStronglyProgressive 𝓕 U)
    (hU2 : MemLp (Function.uncurry U) 2 (lebesgueNNReal.prod P)) :
    IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ U) ξ ↔
      ∀ᵐ t ∂lebesgueNNReal, ∃ h : MemLp (U t) 2 P,
        HasSum (fun n ↦ hζ.kernelIntegral fun x : Fin n → ℝ≥0 ↦ orderedKernel (f n) (Fin.snoc x t)) (h.toLp (U t)) := by
  let integrandIdentityProbability : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hB : IsBrownianReal B P := isBrownianReal_of_isIsonormal hζ hBζ hBc
  obtain ⟨V, -, -, hVm, -, -, hVs, hVt⟩ :=
    exists_isStronglyProgressive_isTerminalIntegral_of_hasSum_kernelIntegral hζ hBζ hBc h𝓕 hf hξ
  constructor
  · intro hUT
    have hdist := ScalarIsometry.distance hB h𝓕 hU2 hVm hUT hVt
    have hzero : eLpNorm (Function.uncurry U - Function.uncurry V) 2 (lebesgueNNReal.prod P) = 0 := by
      rw [hdist]
      have hsub : ((ξ : Ω → ℝ) - (ξ : Ω → ℝ)) = 0 := by
        funext ω
        simp
      rw [hsub, eLpNorm_zero]
    have hprod : (Function.uncurry U - Function.uncurry V) =ᵐ[lebesgueNNReal.prod P] 0 :=
      (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).1 hzero
    filter_upwards [Measure.ae_ae_of_ae_prod hprod, hVs] with t ht hVt'
    obtain ⟨hV, hsum⟩ := hVt'
    have hUV : U t =ᵐ[P] V t := by
      filter_upwards [ht] with ω hω
      change U t ω - V t ω = 0 at hω
      exact sub_eq_zero.mp hω
    have hU_mem : MemLp (U t) 2 P := (memLp_congr_ae hUV).2 hV
    have hEqLp : hV.toLp (V t) = hU_mem.toLp (U t) :=
      MemLp.toLp_congr hV hU_mem hUV.symm
    exact ⟨hU_mem, by rwa [← hEqLp]⟩
  · intro hUs
    have hVU : ∀ᵐ t ∂lebesgueNNReal, V t =ᵐ[P] U t := by
      filter_upwards [hVs, hUs] with t hVt' hUt'
      obtain ⟨hV, hsumV⟩ := hVt'
      obtain ⟨hU', hsumU⟩ := hUt'
      have hEqLp : hV.toLp (V t) = hU'.toLp (U t) := HasSum.unique hsumV hsumU
      calc V t =ᵐ[P] (hV.toLp (V t) : Ω → ℝ) := (MemLp.coeFn_toLp hV).symm
        _ = (hU'.toLp (U t) : Ω → ℝ) :=
          congrArg (fun x : Lp ℝ 2 P ↦ (x : Ω → ℝ)) hEqLp
        _ =ᵐ[P] U t := MemLp.coeFn_toLp hU'
    exact TerminalChange.change_row hB h𝓕 hVt hU hVU (ae_eq_refl (ξ : Ω → ℝ))

end Kallenberg.Internal.MalliavinCalculus
