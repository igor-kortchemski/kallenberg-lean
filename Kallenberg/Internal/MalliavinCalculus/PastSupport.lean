/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.MalliavinCalculus.ProcessExpansions
public import Kallenberg.Internal.MalliavinCalculus.ChaosVersions
public import Kallenberg.Internal.MalliavinCalculus.SectionSums
public import Kallenberg.Internal.MalliavinCalculus.KernelCut
public import Kallenberg.Internal.MalliavinCalculus.ProcessSeries
import all Kallenberg.Internal.MalliavinCalculus.ProcessSeries -- private `tensorOfKernel_congr_ae`
import Kallenberg.Internal.MalliavinCalculus.BrownianKernels
import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
import Kallenberg.Internal.MalliavinCalculus.KernelSections
import Kallenberg.Internal.MalliavinCalculus.PastKernels
import Kallenberg.Internal.WienerChaos.KernelContraction

/-! # Auxiliary results: Support criterion for given kernels

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.AdaptedChaos`.

A process with a given chaos expansion is, at almost every time, measurable for the past of the
Brownian motion exactly when its kernels vanish almost everywhere outside the past of their last
variable. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Topology

universe u w

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.MalliavinCalculus

/-- If the kernels of a chaos series vanish almost everywhere outside the powers of `A`, the sum of
the series is measurable, up to null sets, for the coordinates supported in `A`. -/
private theorem aestronglyMeasurable_of_hasSum_of_support {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {ξ : Lp ℝ 2 P} {g : ∀ n : ℕ, (Fin n → T) → ℝ}
    (hg : ∀ n, MemLp (g n) 2 (Measure.pi fun _ : Fin n ↦ μ)) (hξ : HasSum (fun n ↦ hζ.kernelIntegral (g n)) ξ)
    {A : Set T} (hA : MeasurableSet A)
    (hs : ∀ n, ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ μ, g n x ≠ 0 → ∀ i, x i ∈ A) :
    AEStronglyMeasurable[supportedGaussianMeasurableSpace μ ζ A] ξ P := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hcut := hasSum_kernelIntegral_indicator_condExp hζ hζm hg hξ hA
  have hterm (n : ℕ) : hζ.kernelIntegral ((Set.univ.pi fun _ : Fin n ↦ A).indicator (g n)) = hζ.kernelIntegral (g n) := by
    unfold IsIsonormal.kernelIntegral
    rw [tensorOfKernel_congr_ae ((hg n).indicator (MeasurableSet.univ_pi fun _ ↦ hA).nullMeasurableSet) (hg n)]
    filter_upwards [hs n] with x hx
    by_cases h0 : g n x = 0
    · rw [Set.indicator_apply_eq_zero.mpr fun _ ↦ h0, h0]
    · exact Set.indicator_of_mem (Set.mem_univ_pi.mpr (hx h0)) _
  simp only [hterm] at hcut
  have heq := hcut.unique hξ
  have hae : P[ξ | supportedGaussianMeasurableSpace μ ζ A] =ᵐ[P] ξ :=
    (MemLp.coeFn_toLp ((Lp.memLp ξ).condExp one_le_two)).symm.trans
      (EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 P ↦ (z : Ω → ℝ)) heq))
  exact ⟨_, stronglyMeasurable_condExp, hae.symm⟩

/-- A property that holds at almost every tuple holds, for almost every value of the last variable,
at almost every value of the first variables. -/
private theorem ae_ae_snoc {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {n : ℕ}
    {p : (Fin (n + 1) → T) → Prop} (hp : ∀ᵐ x ∂Measure.pi fun _ : Fin (n + 1) ↦ μ, p x) :
    ∀ᵐ t ∂μ, ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ μ, p (Fin.snoc x t) :=
  Measure.ae_ae_of_ae_prod ((WienerChaos.KernelContraction.measurePreserving_snoc (μ := μ) n).quasiMeasurePreserving.ae hp)

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {B X : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Corollary 14.29, for a given expansion `X_t = ∑ₙ ζⁿ fₙ(·, t)`: for almost
every `t`, `X t` is almost surely equal to a variable measurable for `B` up to time `t`, if and only
if every kernel `fₙ` vanishes at almost every point `x` with a coordinate larger than the last one.
-/
theorem ae_aestronglyMeasurable_iff_ae_support_of_hasProcessChaosExpansion (hζ : IsIsonormal ζ P) (hBm : ∀ t, Measurable (B t))
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    {f : ∀ n : ℕ, (Fin (n + 1) → ℝ≥0) → ℝ} (hf : HasProcessChaosExpansion hζ X f) :
    (∀ᵐ t ∂lebesgueNNReal, AEStronglyMeasurable[Filtration.induced B hBm t] (X t) P) ↔
      ∀ n : ℕ, ∀ᵐ x ∂Measure.pi fun _ : Fin (n + 1) ↦ lebesgueNNReal, f n x ≠ 0 → ∀ i, x i ≤ x (Fin.last n) := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Y, hY, hYm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  have hfY : HasProcessChaosExpansion hY X f := ChaosVersions.transport hζ hY e hf
  have hz : lebesgueNNReal {0} = 0 := Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
  have hBY (t : ℝ≥0) : ∃ ht : lebesgueNNReal (Set.Ioc 0 t) ≠ ∞,
      B t =ᵐ[P] Y (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)) :=
    ⟨by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp, (hBζ t).trans (e _)⟩
  refine ⟨fun ha n ↦ PastKernels.support hz hY hYm hBm hBY ha hfY n, fun hs ↦ ?_⟩
  obtain ⟨hX, -, Z, hZ, hl⟩ := hfY
  have hmem : ∀ᵐ t ∂lebesgueNNReal, ∀ n : ℕ, MemLp (fun x : Fin n → ℝ≥0 ↦ f n (Fin.snoc x t)) 2
      (Measure.pi fun _ : Fin n ↦ lebesgueNNReal) := by
    refine ae_all_iff.mpr fun n ↦ ?_
    obtain ⟨_, hsplit, -⟩ := KernelSections.split lebesgueNNReal n
    exact (hsplit (f n) (hZ n).1).mono fun _ ht ↦ ht.1
  have hsupp : ∀ᵐ t ∂lebesgueNNReal, ∀ n : ℕ, ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ lebesgueNNReal,
      f n (Fin.snoc x t) ≠ 0 → ∀ i, x i ∈ Set.Iic t := by
    refine ae_all_iff.mpr fun n ↦ (ae_ae_snoc (hs n)).mono fun t ht ↦ ht.mono fun x hx h0 i ↦ ?_
    simpa only [Set.mem_Iic, Fin.snoc_castSucc, Fin.snoc_last] using hx h0 i.castSucc
  filter_upwards [SectionSums.sections hY hX hZ hl, hmem, hsupp] with t ⟨h, hsum⟩ ht hst
  refine (BrownianKernels.past hz hBm hY hYm hBY t (X t)).1.mpr ?_
  exact (aestronglyMeasurable_of_hasSum_of_support hY hYm ht hsum measurableSet_Iic hst).congr h.coeFn_toLp

end Kallenberg.Internal.MalliavinCalculus
