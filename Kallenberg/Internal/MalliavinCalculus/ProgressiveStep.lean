/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IteratedKernels
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.MalliavinCalculus.BrownianIntegration
public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
import all Kallenberg.Internal.BrownianCalculus.BrownianFiltration -- private `measurable_of_isCompleteInducedFiltration`
public import Kallenberg.Internal.MalliavinCalculus.BrownianKernels
public import Kallenberg.Internal.MalliavinCalculus.JointSections
public import Kallenberg.Internal.MalliavinCalculus.OrderedRows
public import Kallenberg.Internal.MalliavinCalculus.PastProjection
public import Kallenberg.Internal.MalliavinCalculus.ProductFields
public import Kallenberg.Internal.MalliavinCalculus.ProgressiveGradient
import all Kallenberg.Internal.MalliavinCalculus.ProgressiveGradient -- private `isParamProgressive_mono`
public import Kallenberg.Internal.MalliavinCalculus.TensorSections
import all Kallenberg.Internal.MalliavinCalculus.TensorSections -- private `section_memLp_ae`
public import Kallenberg.Internal.MalliavinCalculus.TerminalDomain
import all Kallenberg.Internal.MalliavinCalculus.TerminalDomain -- private `isBrownianReal_of_isIsonormal`
public import Kallenberg.Internal.StochasticCalculus.ParameterizedStochasticIntegrals
public import Kallenberg.Internal.WienerChaos.KernelContraction
public import Mathlib.Order.Fin.Tuple

/-! # Auxiliary results: Integration with joint progressive parameters

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IteratedIntegrals`.

The integrals of the sections `g s (·, t)` of a family of kernels that live on strictly ordered
tuples depend only on the past up to `t`. So their conditional expectations given the past, which
have a version that is progressive jointly with the parameter `s`, are again these integrals, and
the Itô integral of this version is the integral of `g s`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MalliavinCalculus

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

local notation "L" => lebesgueNNReal
local notation "πₗ" => (fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ lebesgueNNReal)

/-- If a tuple with last entry `t` is strictly increasing, then the other entries are strictly
increasing and below `t`. -/
private theorem strictMono_and_lt_of_snoc {k : ℕ} {x : Fin k → ℝ≥0} {t : ℝ≥0}
    (h : StrictMono (Fin.snoc x t : Fin (k + 1) → ℝ≥0)) : StrictMono x ∧ ∀ i, x i < t := by
  rw [← Fin.insertNth_last', Fin.strictMono_insertNth_iff] at h
  exact ⟨h.1, fun i ↦ h.2.1 i (Fin.castSucc_lt_last i)⟩

/-- Let `g s`, for a parameter `s`, be kernels of order `k + 1` that vanish outside the strictly
increasing tuples, jointly square integrable. The integrals of the sections `g s (·, t)` have a
version `V s t` that is progressive jointly with the parameter. For almost every `s`, `V s` is a
version of the process of integrals of the sections of `g s`, and its Itô integral over the
half-line is the multiple integral of `g s`. -/
theorem ProgressiveStep.step {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {S : Type*} [MeasurableSpace S] {ρ : Measure S} [SigmaFinite ρ] {k : ℕ}
    {g : S → (Fin (k + 1) → ℝ≥0) → ℝ} (hg : MemLp (Function.uncurry g) 2 (ρ.prod (πₗ (k + 1))))
    (hs : ∀ s y, g s y ≠ 0 → StrictMono y) :
    ∃ V : S → ℝ≥0 → Ω → ℝ, IsParamProgressive 𝓕 V ∧
    (∀ᵐ p ∂ρ.prod L, V p.1 p.2 =ᵐ[P] hζ.kernelIntegral (fun x : Fin k → ℝ≥0 ↦ g p.1 (Fin.snoc x p.2))) ∧
    ∀ᵐ s ∂ρ, IsStronglyProgressive 𝓕 (V s) ∧ IsKernelIntegralProcess hζ (g s) (V s) ∧
      IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ V s) (hζ.kernelIntegral (g s)) := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have : P.IsComplete := h𝓕.isComplete
  have hζm (h : Lp ℝ 2 L) : Measurable (ζ h) := aemeasurable_iff_measurable.1 (hζ.isGaussianProcess.aemeasurable h)
  have hBm : ∀ t, Measurable (B t) := Internal.BrownianCalculus.measurable_of_isCompleteInducedFiltration h𝓕
  have hB : IsBrownianReal B P := isBrownianReal_of_isIsonormal hζ hBζ hc
  -- The integrals of the sections have a jointly square integrable version `X`.
  have hT : MeasurePreserving (fun p : (S × ℝ≥0) × (Fin k → ℝ≥0) ↦ (p.1.1, (Fin.snoc p.2 p.1.2 : Fin (k + 1) → ℝ≥0)))
      ((ρ.prod L).prod (πₗ k)) (ρ.prod (πₗ (k + 1))) :=
    ((MeasurePreserving.id ρ).prod (WienerChaos.KernelContraction.measurePreserving_snoc (μ := L) k)).comp
      (measurePreserving_prodAssoc ρ L (πₗ k))
  have hg' : MemLp (Function.uncurry fun (p : S × ℝ≥0) (x : Fin k → ℝ≥0) ↦ g p.1 (Fin.snoc x p.2)) 2
      ((ρ.prod L).prod (πₗ k)) := hg.comp_measurePreserving hT
  obtain ⟨X, hX, hXg⟩ := JointSections.realize hζ hg'
  -- Its conditional expectations given the past have a version that is progressive jointly with the parameter.
  obtain ⟨V, hVp, hVm, hVX⟩ := PastProjection.project (ρ := ρ) (ν := L) hBm hc (X := fun s t ω ↦ X (s, t) ω) hX
  -- The integrals depend only on the past, so the conditional expectations do not change them.
  have hj : ∀ᵐ p ∂ρ.prod L, V p.1 p.2 =ᵐ[P] hζ.kernelIntegral (fun x : Fin k → ℝ≥0 ↦ g p.1 (Fin.snoc x p.2)) := by
    filter_upwards [hVX, hXg] with p h1 ⟨h2, h3⟩
    have h4 := OrderedRows.past hζ p.2 h2 fun x hx ↦ strictMono_and_lt_of_snoc (hs _ _ hx)
    have h5 := (BrownianKernels.past (Internal.JumpProcess.lebesgueNNReal_singleton 0) hBm hζ hζm
      (fun t ↦ ⟨by rw [Internal.JumpProcess.lebesgueNNReal_Ioc]; simp, hBζ t⟩) p.2 _).1.2 h4
    have h6 : Integrable (X p) P := ((Lp.memLp _).ae_eq h3.symm).integrable one_le_two
    exact h1.trans ((condExp_of_aestronglyMeasurable' ((Filtration.induced B hBm).le p.2) (h5.congr h3.symm) h6).trans h3)
  have hVp' : IsParamProgressive 𝓕 V := isParamProgressive_mono (fun t ↦ by rw [h𝓕.eq_sup t]; exact le_sup_left) hVp
  refine ⟨V, hVp', hj, ?_⟩
  have hVs := section_memLp_ae (hVm.comp_measurePreserving (measurePreserving_prodAssoc ρ L P).symm)
  filter_upwards [section_memLp_ae hg, hVs, Measure.ae_ae_of_ae_prod hj] with s h1 h2 h3
  have h4 : IsStronglyProgressive 𝓕 (V s) := StochasticCalculus.IsParamProgressive.isStronglyProgressive hVp' s
  have h5 : MemLp (Function.uncurry (V s)) 2 ((L).prod P) := h2
  have h6 : IsKernelIntegralProcess hζ (g s) (V s) := by
    refine ⟨h1, h5, (ProductFields.joint hζ h5).2 ?_, h3⟩
    filter_upwards [h3] with t ht
    exact (mem_lpMeas_iff_aestronglyMeasurable.1 (hζ.multipleWienerItoIntegral_mem_lpMeas k _)).congr ht.symm
  exact ⟨h4, h6, OrderedRows.terminal hζ hζm hB hBζ h𝓕 h4 h6⟩

end Kallenberg.Internal.MalliavinCalculus
