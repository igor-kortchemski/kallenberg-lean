/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IntegralGradients
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Kallenberg.Internal.MalliavinCalculus.KernelSections
import Kallenberg.Internal.MalliavinCalculus.KernelNorm
import Kallenberg.Internal.MalliavinCalculus.KernelPermutation
import Kallenberg.Internal.WienerChaos.KernelContraction

/-! # Auxiliary results: The kernel with a singular section at the origin

Lemmas for the proofs of the statements of
`Kallenberg.MalliavinCalculus.IntegralDerivativesAtTimes`. -/

@[expose] public section

universe u w

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Topology

local notation "I" => unitInterval

namespace Kallenberg.Internal.MalliavinCalculus

namespace SingularKernel

/-- The kernel `k(s, t) = (√(s + t))⁻¹` on the unit interval. -/
noncomputable def kernel (s t : I) : ℝ := (√((s : ℝ) + (t : ℝ)))⁻¹

/-- The kernel `k(s, t) = (√(s + t))⁻¹` on the unit square is measurable. -/
theorem measurable_kernel_prod : Measurable (fun p : I × I => kernel p.1 p.2) := by
  unfold kernel
  have h : Measurable (fun p : I × I => (p.1 : ℝ) + (p.2 : ℝ)) :=
    (measurable_subtype_coe.comp measurable_fst).add (measurable_subtype_coe.comp measurable_snd)
  exact (Real.continuous_sqrt.measurable.inv).comp h

/-- The kernel `k(s, t) = (√(s + t))⁻¹` is measurable in each variable. -/
theorem measurable_kernel_section (t : I) : Measurable (fun s : I => kernel s t) :=
  measurable_kernel_prod.comp (measurable_id.prodMk measurable_const)

/-- The kernel is symmetric in its two variables. -/
theorem kernel_comm (s t : I) : kernel s t = kernel t s := by
  unfold kernel
  rw [add_comm]

private lemma kernel_sq_eq_inv_add {s t : I} (h : 0 < (s : ℝ) + (t : ℝ)) :
    kernel s t ^ 2 = ((s : ℝ) + (t : ℝ))⁻¹ := by
  unfold kernel
  rw [inv_pow, Real.sq_sqrt h.le]

private lemma kernel_sq_zero (s : I) : kernel s 0 ^ 2 = ((s : ℝ)⁻¹) := by
  unfold kernel
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  rw [h0, add_zero, inv_pow, Real.sq_sqrt s.2.1]

private lemma integrable_rpow_neg_half :
    Integrable (fun s : I => ((s : ℝ) ^ (-(1 / 2 : ℝ)))) volume := by
  have hInt : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hIntOn : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Set.Icc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hInt
  have hcomp := (unitInterval.measurePreserving_coe.integrable_comp_emb
    unitInterval.measurableEmbedding_coe).mpr hIntOn
  simpa [Function.comp_def, unitInterval.volume_def] using hcomp

private lemma ae_ne_zero_I : ∀ᵐ x : I ∂(volume : Measure I), x ≠ 0 := by
  change ({x : I | x ≠ 0} : Set I) ∈ ae (volume : Measure I)
  rw [show {x : I | x ≠ 0} = ({0} : Set I)ᶜ by ext x; simp]
  exact compl_mem_ae_iff.2 (measure_singleton (0 : I))

/-- The kernel `k(s, t) = (√(s + t))⁻¹` is square integrable on the unit square. -/
theorem memLp_kernel_prod : MemLp (fun p : I × I => kernel p.1 p.2) 2 (volume.prod volume) := by
  rw [memLp_two_iff_integrable_sq measurable_kernel_prod.aestronglyMeasurable]
  let g : I × I → ℝ := fun p =>
    (1 / 2 : ℝ) * ((p.1 : ℝ) ^ (-(1 / 2 : ℝ))) * ((p.2 : ℝ) ^ (-(1 / 2 : ℝ)))
  have hg : Integrable g (volume.prod volume) := by
    have hmul : Integrable (fun p : I × I =>
        ((p.1 : ℝ) ^ (-(1 / 2 : ℝ))) * ((p.2 : ℝ) ^ (-(1 / 2 : ℝ)))) (volume.prod volume) :=
      integrable_rpow_neg_half.mul_prod integrable_rpow_neg_half
    simpa [g, mul_assoc] using hmul.const_mul (1 / 2 : ℝ)
  have hdom : ∀ᵐ p : I × I ∂(volume.prod volume),
      ‖kernel p.1 p.2 ^ 2‖ ≤ g p := by
    have h1 : ∀ᵐ p : I × I ∂(volume.prod volume), p.1 ≠ 0 := by
      rw [Measure.ae_prod_iff_ae_ae (p := fun p : I × I => p.1 ≠ 0)
        (by measurability)]
      simpa using ae_ne_zero_I
    have h2 : ∀ᵐ p : I × I ∂(volume.prod volume), p.2 ≠ 0 := by
      rw [Measure.ae_prod_iff_ae_ae (p := fun p : I × I => p.2 ≠ 0)
        (by measurability)]
      simpa using ae_ne_zero_I
    filter_upwards [h1, h2] with p hp1 hp2
    have hx : 0 < (p.1 : ℝ) := unitInterval.pos_iff_ne_zero.mpr hp1
    have hy : 0 < (p.2 : ℝ) := unitInterval.pos_iff_ne_zero.mpr hp2
    have hxy : 0 < (p.1 : ℝ) + (p.2 : ℝ) := add_pos hx hy
    have hsq : kernel p.1 p.2 ^ 2 = ((p.1 : ℝ) + (p.2 : ℝ))⁻¹ := kernel_sq_eq_inv_add hxy
    rw [hsq, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hxy.le)]
    have hamgm : 2 * √((p.1 : ℝ) * (p.2 : ℝ)) ≤ (p.1 : ℝ) + (p.2 : ℝ) := by
      have hmul : √((p.1 : ℝ) * (p.2 : ℝ)) = √(p.1 : ℝ) * √(p.2 : ℝ) :=
        Real.sqrt_mul hx.le (p.2 : ℝ)
      nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, sq_nonneg (√(p.1 : ℝ) - √(p.2 : ℝ))]
    have hden : 0 < 2 * √((p.1 : ℝ) * (p.2 : ℝ)) := by positivity
    have hinv : ((p.1 : ℝ) + (p.2 : ℝ))⁻¹ ≤ (2 * √((p.1 : ℝ) * (p.2 : ℝ)))⁻¹ :=
      inv_anti₀ hden hamgm
    refine hinv.trans_eq ?_
    have hsqrt : √((p.1 : ℝ) * (p.2 : ℝ)) =
        (p.1 : ℝ) ^ (1 / 2 : ℝ) * (p.2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul hx.le (p.2 : ℝ), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rw [hsqrt]
    simp only [mul_inv]
    have hxpow : ((p.1 : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (p.1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hx.le]
    have hypow : ((p.2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (p.2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hy.le]
    rw [hxpow, hypow]
    simp [g, div_eq_mul_inv, mul_assoc]
  exact Integrable.mono' hg (measurable_kernel_prod.pow_const 2).aestronglyMeasurable hdom

private lemma integrable_inv_add {t : I} (ht : t ≠ 0) :
    Integrable (fun s : I => ((s : ℝ) + (t : ℝ))⁻¹) volume := by
  have htpos : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.mpr ht
  have hII : IntervalIntegrable (fun x : ℝ => (x + (t : ℝ))⁻¹) volume 0 1 := by
    have hrhs : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (0 + (t : ℝ)) (1 + (t : ℝ)) := by
      have h0 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (t : ℝ) (1 + (t : ℝ)) := by
        rw [intervalIntegrable_inv_iff]
        exact Or.inr (Set.notMem_uIcc_of_lt htpos (by linarith))
      simpa [zero_add] using h0
    exact (IntervalIntegrable.comp_add_right_iff (f := fun x : ℝ => x⁻¹)
      (a := 0) (b := 1) (c := (t : ℝ)) (by finiteness)).mpr hrhs
  have hIntOn : IntegrableOn (fun x : ℝ => (x + (t : ℝ))⁻¹) (Set.Icc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hII
  have hcomp := (unitInterval.measurePreserving_coe.integrable_comp_emb
    unitInterval.measurableEmbedding_coe).mpr hIntOn
  simpa [Function.comp_def, unitInterval.volume_def] using hcomp

/-- The section at time `0` of the singular kernel is not square integrable. -/
theorem not_memLp_kernel_section_zero :
    ¬ MemLp (fun s : I => kernel s 0) 2 volume := by
  intro h
  have hInt : Integrable (fun s : I => kernel s 0 ^ 2) volume := h.integrable_sq
  have hEq : (fun s : I => kernel s 0 ^ 2) = (fun s : I => ((s : ℝ)⁻¹)) := by
    funext s
    exact kernel_sq_zero s
  rw [hEq] at hInt
  have hIntR : Integrable (fun x : ℝ => x⁻¹) (volume.restrict unitInterval) :=
    (unitInterval.measurePreserving_coe.integrable_comp_emb
      unitInterval.measurableEmbedding_coe).mp hInt
  have hIntOn : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Icc 0 1) volume := hIntR
  have hII : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hIntOn
  rw [intervalIntegrable_inv_iff] at hII
  rcases hII with h | h
  · norm_num at h
  · exact h ⟨by norm_num, by norm_num⟩

/-- The section of the singular kernel at time `t` is square integrable exactly when `t ≠ 0`. -/
theorem memLp_kernel_section_iff (t : I) :
    MemLp (fun s : I => kernel s t) 2 volume ↔ t ≠ 0 := by
  constructor
  · intro h ht
    subst ht
    exact not_memLp_kernel_section_zero h
  · intro ht
    rw [memLp_two_iff_integrable_sq (measurable_kernel_section t).aestronglyMeasurable]
    have htpos : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.mpr ht
    have hEq : (fun s : I => kernel s t ^ 2) = (fun s : I => ((s : ℝ) + (t : ℝ))⁻¹) := by
      funext s
      exact kernel_sq_eq_inv_add (add_pos_of_nonneg_of_pos s.2.1 htpos)
    rw [hEq]
    exact integrable_inv_add ht

/-- For `t ≠ 0`, the integral of the square of the section `s ↦ k(s, t)` is `log ((1 + t) / t)`. -/
theorem integral_kernel_sq_section {t : I} (ht : t ≠ 0) :
    ∫ s : I, kernel s t ^ 2 ∂volume = Real.log ((1 + (t : ℝ)) / (t : ℝ)) := by
  have htpos : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.mpr ht
  have hEq : (fun s : I => kernel s t ^ 2) = (fun s : I => ((s : ℝ) + (t : ℝ))⁻¹) := by
    funext s
    exact kernel_sq_eq_inv_add (add_pos_of_nonneg_of_pos s.2.1 htpos)
  rw [hEq]
  have hInt : Integrable (fun s : I => ((s : ℝ) + (t : ℝ))⁻¹) volume := integrable_inv_add ht
  have hR : Integrable (fun x : ℝ => (x + (t : ℝ))⁻¹) (volume.restrict unitInterval) :=
    (unitInterval.measurePreserving_coe.integrable_comp_emb
      unitInterval.measurableEmbedding_coe).mp hInt
  have hIcc : ∫ s : I, ((s : ℝ) + (t : ℝ))⁻¹ ∂volume =
      ∫ x in Set.Icc (0 : ℝ) 1, (x + (t : ℝ))⁻¹ ∂volume := by
    change ∫ s : Set.Icc (0 : ℝ) 1, ((s : ℝ) + (t : ℝ))⁻¹
      ∂(volume.comap Subtype.val) = _
    exact integral_subtype_comap measurableSet_Icc (fun x : ℝ => (x + (t : ℝ))⁻¹)
  rw [hIcc]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_add_right (f := fun x : ℝ => x⁻¹) (d := (t : ℝ))]
  simp only [zero_add]
  rw [integral_inv_of_pos htpos (by linarith)]

/-- For `t ≠ 0`, the `L²` norm of the section `s ↦ k(s, t)` is `√ (log ((1 + t) / t))`. -/
theorem eLpNorm_kernel_section {t : I} (ht : t ≠ 0) :
    eLpNorm (fun s : I => kernel s t) 2 volume =
      ENNReal.ofReal (√(Real.log ((1 + (t : ℝ)) / (t : ℝ)))) := by
  have hMem : MemLp (fun s : I => kernel s t) 2 volume := (memLp_kernel_section_iff t).mpr ht
  have hsq : ‖hMem.toLp (fun s : I => kernel s t)‖ ^ 2 =
      Real.log ((1 + (t : ℝ)) / (t : ℝ)) := by
    rw [KernelNorm.lp_norm_sq hMem, integral_kernel_sq_section ht]
  have hnorm : ‖hMem.toLp (fun s : I => kernel s t)‖ =
      √(Real.log ((1 + (t : ℝ)) / (t : ℝ))) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [← MeasureTheory.Lp.enorm_toLp hMem, ← ofReal_norm, hnorm]

private lemma symmetrizedKernel_one_apply {T : Type*} {g : (Fin 1 → T) → ℝ} (x : Fin 1 → T) :
    symmetrizedKernel g x = g x := by
  unfold symmetrizedKernel
  rw [Fintype.sum_unique]
  simp [Equiv.Perm.default_eq]

private lemma norm_sq_kernelIntegral_order_one {Ω : Type*} [MeasurableSpace Ω]
    {T : Type*} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} (hζ : IsIsonormal ζ P)
    {g : (Fin 1 → T) → ℝ} (hg : MemLp g 2 (Measure.pi fun _ : Fin 1 => μ)) :
    ‖hζ.kernelIntegral g‖ ^ 2 =
      ∫ x : Fin 1 → T, g x ^ 2 ∂(Measure.pi fun _ : Fin 1 => μ) := by
  rw [(KernelNorm.spec hζ hg).1]
  simp [symmetrizedKernel_one_apply]

private noncomputable def fin2Kernel : (Fin 2 → I) → ℝ := fun x => kernel (x 0) (x 1)

private lemma fin2Kernel_apply (x : Fin 2 → I) :
    fin2Kernel x = (√((x 0 : ℝ) + x 1))⁻¹ := rfl

private lemma measurable_fin2Kernel : Measurable fin2Kernel := by
  have h : Measurable (fun x : Fin 2 → I => (x 0, x 1)) :=
    (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
  exact measurable_kernel_prod.comp h

private lemma memLp_fin2Kernel :
    MemLp fin2Kernel 2 (Measure.pi fun _ : Fin 2 => (volume : Measure I)) := by
  have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure I))
  have h := memLp_kernel_prod.comp_measurePreserving hmp
  change MemLp (fun x : Fin 2 → I => kernel (x 0) (x 1)) 2
    (Measure.pi fun _ : Fin 2 => (volume : Measure I))
  simpa [Function.comp_def, MeasurableEquiv.piFinTwo_apply] using h

private lemma fin2Kernel_snoc (t : I) (x : Fin 1 → I) :
    fin2Kernel (Fin.snoc x t) = kernel (x 0) t := by
  unfold fin2Kernel
  have h0 : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [h0, h1, Fin.snoc_castSucc, Fin.snoc_last]

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma fin2Kernel_symm (p : Equiv.Perm (Fin 2)) (x : Fin 2 → I) :
    fin2Kernel (x ∘ p) = fin2Kernel x := by
  rcases fin2_eq_zero_or_one (p 0) with hp0 | hp0
  · have hp1 : p 1 = 1 := by
      rcases fin2_eq_zero_or_one (p 1) with h1 | h1
      · exfalso
        have h01 : (0 : Fin 2) = 1 := p.injective (hp0.trans h1.symm)
        exact absurd h01 (by decide)
      · exact h1
    simp [fin2Kernel, Function.comp_apply, hp0, hp1]
  · have hp1 : p 1 = 0 := by
      rcases fin2_eq_zero_or_one (p 1) with h1 | h1
      · exact h1
      · exfalso
        have h01 : (0 : Fin 2) = 1 := p.injective (hp0.trans h1.symm)
        exact absurd h01 (by decide)
    simp [fin2Kernel, Function.comp_apply, hp0, hp1, kernel_comm]

private lemma memLp_fin2Kernel_section_iff (t : I) :
    MemLp (fun x : Fin 1 → I => fin2Kernel (Fin.snoc x t)) 2
      (Measure.pi fun _ : Fin 1 => (volume : Measure I)) ↔ t ≠ 0 := by
  have hEq : (fun x : Fin 1 → I => fin2Kernel (Fin.snoc x t)) =
      (fun x : Fin 1 → I => kernel (x 0) t) := by
    funext x
    exact fin2Kernel_snoc t x
  rw [hEq]
  have hmp := measurePreserving_funUnique (volume : Measure I) (Fin 1)
  have hfun : (fun x : Fin 1 → I => kernel (x 0) t) =
      (fun s : I => kernel s t) ∘ (MeasurableEquiv.funUnique (Fin 1) I) := by
    funext x
    have hd : (default : Fin 1) = 0 := Subsingleton.elim _ _
    simp [MeasurableEquiv.funUnique_apply, hd]
  have hcomp : eLpNorm (fun x : Fin 1 → I => kernel (x 0) t) 2
      (Measure.pi fun _ : Fin 1 => (volume : Measure I)) =
      eLpNorm (fun s : I => kernel s t) 2 volume := by
    rw [hfun]
    exact eLpNorm_comp_measurePreserving (measurable_kernel_section t).aestronglyMeasurable hmp
  rw [memLp_iff, hcomp, ← memLp_iff, memLp_kernel_section_iff]

private lemma integral_fin2Kernel_section_sq {t : I} (ht : t ≠ 0) :
    ∫ x : Fin 1 → I, (fun y : Fin 1 → I => fin2Kernel (Fin.snoc y t)) x ^ 2
      ∂(Measure.pi fun _ : Fin 1 => (volume : Measure I)) =
      Real.log ((1 + (t : ℝ)) / (t : ℝ)) := by
  have hEq : (fun x : Fin 1 → I => fin2Kernel (Fin.snoc x t)) =
      (fun x : Fin 1 → I => kernel (x 0) t) := by
    funext x
    exact fin2Kernel_snoc t x
  rw [hEq]
  have hmp := measurePreserving_funUnique (volume : Measure I) (Fin 1)
  have hcomp : (fun x : Fin 1 → I => kernel (x 0) t ^ 2) =
      (fun s : I => kernel s t ^ 2) ∘ (MeasurableEquiv.funUnique (Fin 1) I) := by
    funext x
    have hd : (default : Fin 1) = 0 := Subsingleton.elim _ _
    simp [MeasurableEquiv.funUnique_apply, hd]
  rw [hcomp]
  refine (hmp.integral_comp' (fun s : I => kernel s t ^ 2)).trans ?_
  exact integral_kernel_sq_section ht

private lemma eLpNorm_kernelIntegral_fin2Kernel_section {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : Lp ℝ 2 (volume : Measure I) → Ω → ℝ} (hζ : IsIsonormal ζ P) {t : I} (ht : t ≠ 0) :
    eLpNorm (hζ.kernelIntegral (fun x : Fin 1 → I => fin2Kernel (Fin.snoc x t))) 2 P =
      ENNReal.ofReal (√(Real.log ((1 + (t : ℝ)) / (t : ℝ)))) := by
  have hMem : MemLp (fun x : Fin 1 → I => fin2Kernel (Fin.snoc x t)) 2
      (Measure.pi fun _ : Fin 1 => (volume : Measure I)) :=
    (memLp_fin2Kernel_section_iff t).mpr ht
  have hsq : ‖hζ.kernelIntegral (fun x : Fin 1 → I => fin2Kernel (Fin.snoc x t))‖ ^ 2 =
      Real.log ((1 + (t : ℝ)) / (t : ℝ)) := by
    rw [norm_sq_kernelIntegral_order_one hζ hMem, integral_fin2Kernel_section_sq ht]
  have hnorm : ‖hζ.kernelIntegral (fun x : Fin 1 → I => fin2Kernel (Fin.snoc x t))‖ =
      √(Real.log ((1 + (t : ℝ)) / (t : ℝ))) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [← MeasureTheory.Lp.enorm_def, ← ofReal_norm, hnorm]

private lemma exists_delta_lt (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : I, (t : ℝ) < δ → t ≠ 0 →
      (n : ℝ) < 2 * √(Real.log ((1 + (t : ℝ)) / (t : ℝ))) := by
  let A : ℝ := ((n : ℝ) + 1) ^ 2
  refine ⟨Real.exp (-A), Real.exp_pos _, ?_⟩
  intro t ht hne
  have htpos : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.mpr hne
  have hδpos : 0 < Real.exp (-A) := Real.exp_pos _
  have h_inv_gt : Real.exp A < ((t : ℝ))⁻¹ := by
    have h1 : (Real.exp (-A))⁻¹ < ((t : ℝ))⁻¹ :=
      (inv_lt_inv₀ hδpos htpos).mpr ht
    have h2 : (Real.exp (-A))⁻¹ = Real.exp A := by
      rw [Real.exp_neg, inv_inv]
    linarith
  have hratio : ((1 + (t : ℝ)) / (t : ℝ)) = 1 + ((t : ℝ))⁻¹ := by
    field_simp [htpos.ne']
    ring
  have hratio_gt : ((t : ℝ))⁻¹ < ((1 + (t : ℝ)) / (t : ℝ)) := by
    rw [hratio]
    linarith
  have hlog_gt : A < Real.log ((1 + (t : ℝ)) / (t : ℝ)) := by
    have h0 : Real.log (Real.exp A) < Real.log (((t : ℝ))⁻¹) :=
      Real.log_lt_log (Real.exp_pos A) h_inv_gt
    have h1 : Real.log (((t : ℝ))⁻¹) < Real.log ((1 + (t : ℝ)) / (t : ℝ)) :=
      Real.log_lt_log (inv_pos.mpr htpos) hratio_gt
    rw [Real.log_exp] at h0
    linarith
  have hsqrt : ((n : ℝ) + 1) < √(Real.log ((1 + (t : ℝ)) / (t : ℝ))) := by
    have hAeq : √A = (n : ℝ) + 1 := by
      rw [show A = ((n : ℝ) + 1) ^ 2 from rfl, Real.sqrt_sq (by positivity)]
    have hlt := Real.sqrt_lt_sqrt (show 0 ≤ A from sq_nonneg _) hlog_gt
    linarith
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end SingularKernel

open SingularKernel

/-- The singular kernel `k(s, t) = (√(s + t))⁻¹` shows that the pointwise formula of
[kallenberg2021], Theorem 21.7 (i) cannot hold at every time with an arbitrary representative of a
kernel: its section at `0` is not square integrable, so no process version `U` satisfies the formula
at every time, and the `L²(P)` norm of `U t` tends to infinity as `t` tends to `0` outside a null
set. -/
theorem exists_isSymmetricKernel_not_forall_ae_eq_kernelIntegral {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ζ : Lp ℝ 2 (volume : Measure I) → Ω → ℝ} (hζ : IsIsonormal ζ P) :
    ∃ f : (Fin 2 → I) → ℝ, (∀ x, f x = (√((x 0 : ℝ) + x 1))⁻¹) ∧ Measurable f ∧
      MemLp f 2 (Measure.pi fun _ : Fin 2 ↦ volume) ∧
      (∀ (p : Equiv.Perm (Fin 2)) (x : Fin 2 → I), f (x ∘ p) = f x) ∧
      (∀ t : I, MemLp (fun x : Fin 1 → I ↦ f (Fin.snoc x t)) 2 (Measure.pi fun _ : Fin 1 ↦ volume) ↔ t ≠ 0) ∧
      ∀ U : I → Ω → ℝ, HasMalliavinDerivativeProcess ζ P (hζ.kernelIntegral f) U →
        (¬ ∀ t : I, MemLp (fun x : Fin 1 → I ↦ f (Fin.snoc x t)) 2 (Measure.pi fun _ : Fin 1 ↦ volume) ∧
          U t =ᵐ[P] fun ω ↦ 2 * hζ.kernelIntegral (fun x : Fin 1 → I ↦ f (Fin.snoc x t)) ω) ∧
        Tendsto (fun t ↦ eLpNorm (U t) 2 P) (𝓝 0 ⊓ ae volume) (𝓝 ∞) := by
  refine ⟨fin2Kernel, fun x => fin2Kernel_apply x, measurable_fin2Kernel, memLp_fin2Kernel,
    fun p x => fin2Kernel_symm p x, fun t => memLp_fin2Kernel_section_iff t, ?_⟩
  intro U hU
  have hSym : IsSymmetricKernel (volume : Measure I) fin2Kernel :=
    fun p => Eventually.of_forall fun x => fin2Kernel_symm p x
  have hder := (hasMalliavinDerivativeProcess_kernelIntegral (n := 1) (f := fin2Kernel)
    (ζ := ζ) (P := P) hζ memLp_fin2Kernel hSym).2 U hU
  constructor
  · intro hforall
    exact ((memLp_fin2Kernel_section_iff (0 : I)).mp (hforall 0).1) rfl
  · have hB : ∀ᵐ t ∂(volume : Measure I),
        t ≠ 0 ∧ (U t =ᵐ[P] fun ω =>
          2 * hζ.kernelIntegral (fun x : Fin 1 → I => fin2Kernel (Fin.snoc x t)) ω) := by
      filter_upwards [hder.1, ae_ne_zero_I] with t ht hne
      refine ⟨hne, ?_⟩
      have h2 : (((1 : ℕ) : ℝ) + 1) = 2 := by norm_num
      filter_upwards [ht] with ω hω
      rwa [h2] at hω
    have hNorm : ∀ t : I, t ≠ 0 →
        (U t =ᵐ[P] fun ω => 2 * hζ.kernelIntegral (fun x : Fin 1 → I => fin2Kernel (Fin.snoc x t)) ω) →
        eLpNorm (U t) 2 P =
          ENNReal.ofReal (2 * √(Real.log ((1 + (t : ℝ)) / (t : ℝ)))) := by
      intro t ht hUform
      rw [eLpNorm_congr_ae hUform]
      have hscalar : (fun ω => 2 * hζ.kernelIntegral
            (fun x : Fin 1 → I => fin2Kernel (Fin.snoc x t)) ω) =
          (2 : ℝ) • (hζ.kernelIntegral (fun x : Fin 1 → I => fin2Kernel (Fin.snoc x t)) : Ω → ℝ) := by
        funext ω
        simp [Pi.smul_apply]
      rw [hscalar, eLpNorm_const_smul]
      rw [eLpNorm_kernelIntegral_fin2Kernel_section hζ ht]
      simp only [enorm]
      have hnorm2 : ((‖(2 : ℝ)‖₊ : ℝ≥0) : ℝ≥0∞) = 2 := by norm_num
      rw [hnorm2]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp
    have hlim : Tendsto (fun t : I =>
        ENNReal.ofReal (2 * √(Real.log ((1 + (t : ℝ)) / (t : ℝ)))))
        (𝓝 0 ⊓ ae volume) (𝓝 ∞) := by
      rw [ENNReal.tendsto_nhds_top_iff_nat]
      intro n
      obtain ⟨δ, hδpos, hδ⟩ := exists_delta_lt n
      have hval : Tendsto ((↑) : I → ℝ) (𝓝 (0 : I)) (𝓝 (0 : ℝ)) :=
        continuous_subtype_val.tendsto (0 : I)
      have hA : {t : I | (t : ℝ) < δ} ∈ 𝓝 (0 : I) :=
        hval.eventually (Iio_mem_nhds hδpos)
      have hBmem : {t : I | t ≠ 0 ∧ (U t =ᵐ[P] fun ω =>
          2 * hζ.kernelIntegral (fun x : Fin 1 → I => fin2Kernel (Fin.snoc x t)) ω)} ∈
          ae (volume : Measure I) := hB
      refine Filter.mem_inf_of_inter hA hBmem ?_
      intro t ht
      have htδ : (t : ℝ) < δ := ht.1
      have htne : t ≠ 0 := ht.2.1
      have hbound := hδ t htδ htne
      change (↑n : ℝ≥0∞) < ENNReal.ofReal (2 * √(Real.log ((1 + (t : ℝ)) / (t : ℝ))))
      rw [show ((n : ℝ≥0∞)) = ENNReal.ofReal (n : ℝ) by simp]
      have hqpos : 0 < 2 * √(Real.log ((1 + (t : ℝ)) / (t : ℝ))) := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      rw [ENNReal.ofReal_lt_ofReal_iff hqpos]
      exact hbound
    have hEq_ae : Filter.Eventually (fun t : I =>
        ENNReal.ofReal (2 * √(Real.log ((1 + (t : ℝ)) / (t : ℝ)))) = eLpNorm (U t) 2 P)
        (ae (volume : Measure I)) := by
      filter_upwards [hB] with t ht
      exact (hNorm t ht.1 ht.2).symm
    have hEq_filter : Filter.Eventually (fun t : I =>
        ENNReal.ofReal (2 * √(Real.log ((1 + (t : ℝ)) / (t : ℝ)))) = eLpNorm (U t) 2 P)
        (𝓝 (0 : I) ⊓ ae (volume : Measure I)) :=
      Filter.mem_inf_of_right hEq_ae
    exact hlim.congr' hEq_filter

private lemma symmetrizedKernel_comp_eq {T : Type*} {n : ℕ} {f : (Fin n → T) → ℝ}
    (p : Equiv.Perm (Fin n)) (x : Fin n → T) :
    symmetrizedKernel f (x ∘ p) = symmetrizedKernel f x := by
  unfold symmetrizedKernel
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft p) (fun q => f ((x ∘ p) ∘ q)) (fun r => f (x ∘ r))
    (fun q => by simp [Equiv.coe_mulLeft, Function.comp_assoc])

private lemma symmetrizedKernel_ae_eq_of_ae_eq {T : Type*} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {n : ℕ} {f g : (Fin n → T) → ℝ}
    (hfg : f =ᵐ[Measure.pi fun _ : Fin n => μ] g) :
    symmetrizedKernel f =ᵐ[Measure.pi fun _ : Fin n => μ] symmetrizedKernel g := by
  have hper : ∀ p : Equiv.Perm (Fin n),
      ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), f (x ∘ p) = g (x ∘ p) := fun p =>
    (KernelPermutation.measurePreserving_perm μ p).quasiMeasurePreserving.ae hfg
  filter_upwards [ae_all_iff.mpr hper] with x hx
  unfold symmetrizedKernel
  rw [Finset.sum_congr rfl fun p _ => hx p]

private lemma symmetrizedKernel_ae_eq_self {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {n : ℕ} {f : (Fin n → T) → ℝ}
    (hfs : IsSymmetricKernel μ f) :
    symmetrizedKernel f =ᵐ[Measure.pi fun _ : Fin n => μ] f := by
  filter_upwards [ae_all_iff.mpr hfs] with x hx
  unfold symmetrizedKernel
  rw [Finset.sum_congr rfl fun p _ => hx p]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hfac : ((n.factorial : ℝ)) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  rw [nsmul_eq_mul, inv_mul_cancel_left₀ hfac]

private lemma kernelIntegral_congr_ae {T : Type*} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P)
    {m : ℕ} {g g' : (Fin m → T) → ℝ}
    (hg : MemLp g 2 (Measure.pi fun _ : Fin m => μ))
    (hg' : MemLp g' 2 (Measure.pi fun _ : Fin m => μ))
    (h : g =ᵐ[Measure.pi fun _ : Fin m => μ] g') :
    hζ.kernelIntegral g = hζ.kernelIntegral g' := by
  unfold IsIsonormal.kernelIntegral
  congr 1
  unfold tensorOfKernel
  rw [dite_eq_left hg, dite_eq_left hg']
  congr 1
  exact MemLp.toLp_congr hg hg' h

private lemma kernelIntegral_zero {T : Type*} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P)
    {m : ℕ} :
    hζ.kernelIntegral (0 : (Fin m → T) → ℝ) = 0 := by
  unfold IsIsonormal.kernelIntegral tensorOfKernel
  have h0 : MemLp (0 : (Fin m → T) → ℝ) 2 (Measure.pi fun _ : Fin m => μ) := MemLp.zero
  rw [dite_eq_left h0]
  have hto : h0.toLp (0 : (Fin m → T) → ℝ) = 0 := MemLp.toLp_zero h0
  rw [hto, map_zero]
  exact map_zero _

private lemma processMeasurableSpace_le_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} {ξ : ι → Ω → ℝ} (hξ : ∀ i, AEMeasurable (ξ i) P) :
    processMeasurableSpace ξ ≤
      eventuallyMeasurableSpace (inferInstance : MeasurableSpace Ω) (ae P) := by
  refine iSup_le fun i => ?_
  have hev : EventuallyMeasurable (inferInstance : MeasurableSpace Ω) (ae P) (ξ i) :=
    (nullMeasurable_iff_eventuallyMeasurable (f := ξ i)).mp (hξ i).nullMeasurable
  exact hev.comap_le

private lemma prod_le_eventually {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} {P : Measure Ω} {ι : Type*} {ζ : ι → Ω → ℝ}
    (hmζ : processMeasurableSpace ζ ≤
      eventuallyMeasurableSpace (inferInstance : MeasurableSpace Ω) (ae P)) :
    (inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ) ≤
      eventuallyMeasurableSpace (inferInstance : MeasurableSpace (T × Ω)) (ae (μ.prod P)) := by
  change (inferInstance : MeasurableSpace T).comap Prod.fst ⊔
    (processMeasurableSpace ζ).comap Prod.snd ≤ _
  refine sup_le ?_ ?_
  · exact le_sup_left.trans le_eventuallyMeasurableSpace
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    have ht_null : NullMeasurableSet t P :=
      (nullMeasurableSet_iff_eventuallyMeasurableSet t).mpr (hmζ t ht)
    have hpre : NullMeasurableSet (Prod.snd ⁻¹' t) (μ.prod P) :=
      ht_null.preimage (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := P))
    exact (nullMeasurableSet_iff_eventuallyMeasurableSet (Prod.snd ⁻¹' t)).mp hpre

private lemma exists_measurable_ae_eq_of_aestronglyMeasurable_process
    {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T} {P : Measure Ω}
    {ι : Type*} {ζ : ι → Ω → ℝ} (hζae : ∀ h, AEMeasurable (ζ h) P)
    {X : T × Ω → ℝ}
    (hX : AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
      X (μ.prod P)) :
    ∃ V : T × Ω → ℝ, Measurable V ∧ V =ᵐ[μ.prod P] X := by
  have hmζ : processMeasurableSpace ζ ≤
      eventuallyMeasurableSpace (inferInstance : MeasurableSpace Ω) (ae P) :=
    processMeasurableSpace_le_eventually hζae
  have hle : (inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ) ≤
      eventuallyMeasurableSpace (inferInstance : MeasurableSpace (T × Ω)) (ae (μ.prod P)) :=
    prod_le_eventually hmζ
  have hXev : AEStronglyMeasurable[eventuallyMeasurableSpace
      (inferInstance : MeasurableSpace (T × Ω)) (ae (μ.prod P))] X (μ.prod P) :=
    hX.mono hle
  let g := hXev.mk X
  have hg_eq : g =ᵐ[μ.prod P] X := hXev.ae_eq_mk.symm
  have hg_null : NullMeasurable g (μ.prod P) := by
    have hmeas_ev : @Measurable _ _
        (eventuallyMeasurableSpace (inferInstance : MeasurableSpace (T × Ω)) (ae (μ.prod P))) _ g :=
      hXev.stronglyMeasurable_mk.measurable
    exact (nullMeasurable_iff_eventuallyMeasurable (f := g)).mpr hmeas_ev
  obtain ⟨V, hVmeas, hVg⟩ := hg_null.aemeasurable
  exact ⟨V, hVmeas, hVg.symm.trans hg_eq⟩

private lemma ae_ae_of_ae_prod_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {p : α × β → Prop}
    (h : ∀ᵐ z ∂(μ.prod ν), p z) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) := by
  have hmp : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) :=
    Measure.measurePreserving_swap (μ := ν) (ν := μ)
  have h' : ∀ᵐ w ∂(ν.prod μ), p w.swap := hmp.quasiMeasurePreserving.ae h
  have h'' := Measure.ae_ae_of_ae_prod (μ := ν) (ν := μ) (p := fun w : β × α => p w.swap) h'
  filter_upwards [h''] with y hy
  filter_upwards [hy] with x hx
  exact hx

private lemma isLpProcessVersion_congr_ae {Ω T : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {X₁ X₂ : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    (h : IsLpProcessVersion ζ P X₁ Y)
    (hae : Function.uncurry X₁ =ᵐ[μ.prod P] Function.uncurry X₂) :
    IsLpProcessVersion ζ P X₂ Y := by
  refine ⟨h.1.ae_eq hae, h.2.1.congr hae, h.2.2.1, ?_⟩
  intro φ
  have hsec : ∀ᵐ ω ∂P, (fun t ↦ X₁ t ω) =ᵐ[μ] (fun t ↦ X₂ t ω) :=
    ae_ae_of_ae_prod_swap hae
  filter_upwards [h.2.2.2 φ, hsec] with ω hpair hω
  rw [← hpair]
  apply integral_congr_ae
  filter_upwards [hω] with t ht
  rw [ht]

private lemma ae_all_mem_pi {T : Type*} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {A : Set T}
    {m : ℕ} (hA : μ Aᶜ = 0) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin m => μ), ∀ i, x i ∈ A :=
  Filter.eventually_all.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin m => μ) i).ae (p := (· ∈ A)) (ae_iff.mpr hA)

/-- For [kallenberg2021], Theorem 21.7 (i), write `n + 1` for the positive order of integration. Let
`μ` be σ-finite, let `ζ` be isonormal on `L²(μ)`, and let `f` be a symmetric kernel in `L²(μⁿ⁺¹)`.
There are a measurable, pointwise symmetric kernel `f'` equal to `f` almost everywhere and a jointly
measurable process version `U` of the derivative of the integral of `f`. For every `t`, the section
`f'(·, t)` is square integrable and `U t` is almost surely `n + 1` times its integral of order `n`.
-/
theorem exists_hasMalliavinDerivativeProcess_forall_ae_eq_kernelIntegral {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ} {f : (Fin (n + 1) → T) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin (n + 1) ↦ μ)) (hfs : IsSymmetricKernel μ f) :
    ∃ (f' : (Fin (n + 1) → T) → ℝ) (U : T → Ω → ℝ),
      f' =ᵐ[Measure.pi fun _ : Fin (n + 1) ↦ μ] f ∧ Measurable f' ∧
      (∀ (p : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → T), f' (x ∘ p) = f' x) ∧
      Measurable (Function.uncurry U) ∧ HasMalliavinDerivativeProcess ζ P (hζ.kernelIntegral f) U ∧
      ∀ t : T, MemLp (fun x : Fin n → T ↦ f' (Fin.snoc x t)) 2 (Measure.pi fun _ : Fin n ↦ μ) ∧
        U t =ᵐ[P] fun ω ↦ ((n : ℝ) + 1) * hζ.kernelIntegral (fun x : Fin n → T ↦ f' (Fin.snoc x t)) ω := by
  classical
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  let νπ : Measure (Fin (n + 1) → T) := Measure.pi fun _ : Fin (n + 1) => μ
  let νn : Measure (Fin n → T) := Measure.pi fun _ : Fin n => μ
  let F0 : (Fin (n + 1) → T) → ℝ := hf.aestronglyMeasurable.mk f
  have hF0_meas : Measurable F0 := hf.aestronglyMeasurable.measurable_mk
  have hF0_ae : F0 =ᵐ[νπ] f := hf.aestronglyMeasurable.ae_eq_mk.symm
  have hF0_mem : MemLp F0 2 νπ := hf.ae_eq hF0_ae.symm
  let F : (Fin (n + 1) → T) → ℝ := symmetrizedKernel F0
  have hF_meas : Measurable F := by
    unfold F symmetrizedKernel
    refine Measurable.const_mul ?_ _
    exact Finset.measurable_sum _ fun p _ =>
      hF0_meas.comp (KernelPermutation.measurePreserving_perm μ p).measurable
  have hF_symm : ∀ (p : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → T), F (x ∘ p) = F x :=
    fun p x => symmetrizedKernel_comp_eq p x
  have hF_mem : MemLp F 2 νπ := KernelPermutation.average_mem hF0_mem
  have hF_ae : F =ᵐ[νπ] f := by
    have h1 : F =ᵐ[νπ] symmetrizedKernel f := symmetrizedKernel_ae_eq_of_ae_eq hF0_ae
    have h2 : symmetrizedKernel f =ᵐ[νπ] f := symmetrizedKernel_ae_eq_self hfs
    exact h1.trans h2
  have hF_sym_ae : IsSymmetricKernel μ F := fun p => Eventually.of_forall fun x => hF_symm p x
  have hF_int_eq : hζ.kernelIntegral F = hζ.kernelIntegral f :=
    kernelIntegral_congr_ae hζ hF_mem hf hF_ae
  obtain ⟨U0, hU0⟩ := (hasMalliavinDerivativeProcess_kernelIntegral (n := n) (f := F)
    (ζ := ζ) (P := P) hζ hF_mem hF_sym_ae).1
  have hderF := (hasMalliavinDerivativeProcess_kernelIntegral (n := n) (f := F)
    (ζ := ζ) (P := P) hζ hF_mem hF_sym_ae).2 U0 hU0
  have hU0_ae_formula : ∀ᵐ t ∂μ, U0 t =ᵐ[P] fun ω =>
      ((n : ℝ) + 1) * hζ.kernelIntegral (fun x : Fin n → T => F (Fin.snoc x t)) ω := hderF.1
  obtain ⟨Y, hYder, hYproc⟩ := hU0
  have hζae : ∀ h : Lp ℝ 2 μ, AEMeasurable (ζ h) P :=
    fun h => hζ.isGaussianProcess.aemeasurable h
  obtain ⟨V, hV_meas, hV_ae⟩ := exists_measurable_ae_eq_of_aestronglyMeasurable_process
    (ζ := ζ) (P := P) hζae (X := Function.uncurry U0) hYproc.2.1
  obtain ⟨_, he, _⟩ := KernelSections.split μ n
  have hsecF : ∀ᵐ t ∂μ, MemLp (fun x : Fin n → T => F (Fin.snoc x t)) 2 νn :=
    (he F hF_mem).mono fun t ht => ht.1
  have hVsec : ∀ᵐ t ∂μ, (fun ω => V (t, ω)) =ᵐ[P] U0 t := by
    filter_upwards [Measure.ae_ae_of_ae_prod hV_ae] with t ht
    filter_upwards [ht] with ω hω
    exact hω
  have hall : ∀ᵐ t ∂μ,
      (MemLp (fun x : Fin n → T => F (Fin.snoc x t)) 2 νn) ∧
      ((fun ω => V (t, ω)) =ᵐ[P] U0 t) ∧
      (U0 t =ᵐ[P] fun ω => ((n : ℝ) + 1) *
        hζ.kernelIntegral (fun x : Fin n → T => F (Fin.snoc x t)) ω) := by
    filter_upwards [hsecF, hVsec, hU0_ae_formula] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [ae_iff] at hall
  obtain ⟨C, hCsub, hCmeas, hCnull⟩ := exists_measurable_superset_of_null hall
  let A : Set T := Cᶜ
  have hA_meas : MeasurableSet A := hCmeas.compl
  have hA_null : μ Aᶜ = 0 := by simpa [A] using hCnull
  have hA_sub : A ⊆ {t : T |
      (MemLp (fun x : Fin n → T => F (Fin.snoc x t)) 2 νn) ∧
      ((fun ω => V (t, ω)) =ᵐ[P] U0 t) ∧
      (U0 t =ᵐ[P] fun ω => ((n : ℝ) + 1) *
        hζ.kernelIntegral (fun x : Fin n → T => F (Fin.snoc x t)) ω)} := by
    intro t ht
    by_contra hnot
    exact ht (hCsub hnot)
  let f' : (Fin (n + 1) → T) → ℝ := fun x => if (∀ i : Fin (n + 1), x i ∈ A) then F x else 0
  let U : T → Ω → ℝ := fun t ω => if t ∈ A then V (t, ω) else 0
  have hf'_ae : f' =ᵐ[Measure.pi fun _ : Fin (n + 1) => μ] f := by
    have hmemA : ∀ᵐ x ∂(Measure.pi fun _ : Fin (n + 1) => μ), ∀ i, x i ∈ A :=
      ae_all_mem_pi (μ := μ) (A := A) hA_null
    have hf'_F : f' =ᵐ[Measure.pi fun _ : Fin (n + 1) => μ] F := by
      filter_upwards [hmemA] with x hx
      simp [f', hx]
    exact hf'_F.trans hF_ae
  have hf'_meas : Measurable f' := by
    have hset : MeasurableSet {x : Fin (n + 1) → T | ∀ i, x i ∈ A} := by
      have hpi : {x : Fin (n + 1) → T | ∀ i, x i ∈ A} =
          Set.univ.pi (fun _ : Fin (n + 1) => A) := by
        ext x
        simp
      rw [hpi]
      exact MeasurableSet.univ_pi (fun _ => hA_meas)
    have hfun : f' = ({x : Fin (n + 1) → T | ∀ i, x i ∈ A}.indicator F) := by
      funext x
      simp [f', Set.indicator]
    rw [hfun]
    exact hF_meas.indicator hset
  have hf'_symm : ∀ (p : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → T), f' (x ∘ p) = f' x := by
    intro p x
    have hmem : (∀ i, (x ∘ p) i ∈ A) ↔ ∀ i, x i ∈ A := by
      constructor
      · intro h i
        have := h (p.symm i)
        simpa [Function.comp_apply] using this
      · intro h i
        exact h (p i)
    by_cases hx : ∀ i, x i ∈ A
    · simp [f', hx, hF_symm p x]
    · have hxp : ¬ ∀ i, x (p i) ∈ A := by
        intro h
        apply hx
        intro i
        have := h (p.symm i)
        simpa using this
      simp [f', hx, hxp]
  have hU_meas : Measurable (Function.uncurry U) := by
    have hset : MeasurableSet {p : T × Ω | p.1 ∈ A} := hA_meas.preimage measurable_fst
    have hfun : Function.uncurry U = ({p : T × Ω | p.1 ∈ A}.indicator V) := by
      funext p
      simp [U, Function.uncurry, Set.indicator]
    rw [hfun]
    exact hV_meas.indicator hset
  have hU_eq_V : Function.uncurry U =ᵐ[μ.prod P] V := by
    have hnull : (μ.prod P) {p : T × Ω | p.1 ∈ Aᶜ} = 0 := by
      have hset : {p : T × Ω | p.1 ∈ Aᶜ} = Aᶜ ×ˢ (Set.univ : Set Ω) := by
        ext p
        simp
      rw [hset, Measure.prod_prod, hA_null, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
    have hpA : p.1 ∈ A := by
      by_contra hnot
      exact hp (by simp [hnot])
    simp [Function.uncurry, U, hpA]
  have hU_eq_U0 : Function.uncurry U =ᵐ[μ.prod P] Function.uncurry U0 :=
    hU_eq_V.trans hV_ae
  have hUproc : IsLpProcessVersion ζ P U Y :=
    isLpProcessVersion_congr_ae hYproc hU_eq_U0.symm
  have hYder' : HasMalliavinDerivative ζ P 2 (hζ.kernelIntegral f) Y := by
    simpa [hF_int_eq] using hYder
  have hUder : HasMalliavinDerivativeProcess ζ P (hζ.kernelIntegral f) U :=
    ⟨Y, hYder', hUproc⟩
  have hfinal : ∀ t : T,
      MemLp (fun x : Fin n → T => f' (Fin.snoc x t)) 2 (Measure.pi fun _ : Fin n => μ) ∧
      U t =ᵐ[P] fun ω => ((n : ℝ) + 1) *
        hζ.kernelIntegral (fun x : Fin n → T => f' (Fin.snoc x t)) ω := by
    intro t
    by_cases htA : t ∈ A
    · obtain ⟨hsecF_t, hVsec_t, hform_t⟩ := hA_sub htA
      have hmemA_n : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), ∀ i, x i ∈ A :=
        ae_all_mem_pi (μ := μ) (A := A) hA_null
      have hsec_ae : (fun x : Fin n → T => f' (Fin.snoc x t)) =ᵐ[Measure.pi fun _ : Fin n => μ]
          (fun x : Fin n → T => F (Fin.snoc x t)) := by
        filter_upwards [hmemA_n] with x hx
        let xs : Fin (n + 1) → T := Fin.snoc x t
        have hlast : xs (Fin.last n) = t := by simp [xs]
        have hcast : ∀ j : Fin n, xs (Fin.castSucc j) = x j := fun j => by simp [xs]
        have hsnoc : ∀ i : Fin (n + 1), xs i ∈ A := by
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [hlast]
            exact htA
          · rw [hcast j]
            exact hx j
        change (if ∀ i, xs i ∈ A then F xs else 0) = F xs
        simp [hsnoc]
      have hsec'_mem : MemLp (fun x : Fin n → T => f' (Fin.snoc x t)) 2
          (Measure.pi fun _ : Fin n => μ) :=
        (memLp_congr_ae hsec_ae).mpr hsecF_t
      have hker : hζ.kernelIntegral (fun x : Fin n → T => f' (Fin.snoc x t)) =
          hζ.kernelIntegral (fun x : Fin n → T => F (Fin.snoc x t)) :=
        kernelIntegral_congr_ae hζ hsec'_mem hsecF_t hsec_ae
      refine ⟨hsec'_mem, ?_⟩
      have hU_t' : U t =ᵐ[P] fun ω => V (t, ω) := by
        filter_upwards with ω
        simp [U, htA]
      refine hU_t'.trans (hVsec_t.trans ?_)
      filter_upwards [hform_t] with ω hω
      rw [hω, hker]
    · have hsec_zero : (fun x : Fin n → T => f' (Fin.snoc x t)) = fun _ => 0 := by
        funext x
        let xs : Fin (n + 1) → T := Fin.snoc x t
        have hlast : xs (Fin.last n) = t := by simp [xs]
        have hnmem : ¬ (∀ i : Fin (n + 1), xs i ∈ A) := by
          intro h
          have hlast' := h (Fin.last n)
          rw [hlast] at hlast'
          exact htA hlast'
        change (if ∀ i, xs i ∈ A then F xs else 0) = 0
        simp [hnmem]
      have hsec_zero_mem : MemLp (fun x : Fin n → T => f' (Fin.snoc x t)) 2
          (Measure.pi fun _ : Fin n => μ) := by
        rw [hsec_zero]
        exact MemLp.zero
      refine ⟨hsec_zero_mem, ?_⟩
      have hUt0 : U t = 0 := by
        funext ω
        simp [U, htA]
      have hzero : hζ.kernelIntegral (fun x : Fin n → T => (0 : ℝ)) = 0 :=
        kernelIntegral_zero hζ
      rw [hUt0, hsec_zero, hzero]
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω _
      simp
  exact ⟨f', U, hf'_ae, hf'_meas, hf'_symm, hU_meas, hUder, hfinal⟩

end Kallenberg.Internal.MalliavinCalculus
