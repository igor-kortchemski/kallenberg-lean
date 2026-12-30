/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.TensorDerivatives
public import Kallenberg.Internal.Brownian.GaussianProcesses

import all Kallenberg.Internal.Brownian.GaussianProcesses -- for the private helper `exists_coeff`

/-! # Auxiliary results: Elementary cylinders and Gaussian models

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.CylinderCalculus`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma partialDeriv_apply_fin_one (i : Fin 1) (x : Fin 1 → ℝ) :
    partialDeriv i (fun x : Fin 1 → ℝ ↦ x 0) x = 1 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [partialDeriv, (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x).fderiv]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Check of `IsSmoothCylinder`: constants are zero-dimensional smooth cylinders. -/
theorem isSmoothCylinder_const (ζ : H → Ω → ℝ) (c : ℝ) :
    IsSmoothCylinder ζ (fun _ ↦ c) := by
  refine ⟨0, Fin.elim0, fun _ ↦ c, contDiff_const, ⟨0, fun i ↦ Fin.elim0 i⟩, rfl⟩

/-- Check of `IsSmoothCylinderDerivative`: a Gaussian coordinate has the corresponding constant
derivative. -/
theorem isSmoothCylinderDerivative_coordinate (ζ : H → Ω → ℝ) (h : H) :
    IsSmoothCylinderDerivative ζ (ζ h) (fun _ ↦ h) := by
  refine ⟨1, fun _ ↦ h, fun x ↦ x 0, ?_, ⟨1, ?_⟩, rfl, ?_⟩
  · fun_prop
  · intro i x
    rw [partialDeriv_apply_fin_one]
    simp
  · funext ω
    simp [partialDeriv_apply_fin_one]

/-- Check of `IsSmoothHilbertValued`: a smooth scalar times a fixed vector is smooth `H`-valued. -/
theorem isSmoothHilbertValued_single {ζ : H → Ω → ℝ} {ξ : Ω → ℝ}
    (hξ : IsSmoothCylinder ζ ξ) (h : H) : IsSmoothHilbertValued ζ (fun ω ↦ ξ ω • h) := by
  refine ⟨1, fun _ ↦ ξ, fun _ ↦ h, fun _ ↦ hξ, ?_⟩
  funext ω
  simp

end
end Kallenberg.Internal.MalliavinCalculus

namespace Kallenberg.Internal.MalliavinCalculus.GaussianModels

/-- The real coordinate process under the standard Gaussian measure is isonormal, with measurable
coordinates. -/
theorem standard : IsIsonormal (fun h x : ℝ ↦ h * x) (gaussianReal 0 1) ∧
    ∀ h : ℝ, Measurable (fun x : ℝ ↦ h * x) := by
  refine ⟨?_, fun h ↦ measurable_id.const_mul h⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Kallenberg.Internal.Brownian.isGaussianProcess_iff_linearCombination]
    intro n t c
    have hid : HasGaussianLaw id (gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
      IsGaussian.hasGaussianLaw_id
    have hg := hid.smul (∑ i, c i * t i)
    convert hg using 1
    ext x
    simp only [Pi.smul_apply, id_eq, smul_eq_mul, Finset.sum_mul, mul_assoc]
  · intro h
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  · intro h k
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (X := fun x : ℝ ↦ x) measurable_id.aemeasurable]
    simp [mul_comm]

/-- A rotation of two independent copies of an isonormal process has the same path law. -/
theorem rotated {Ω : Type*} {H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hz : IsIsonormal ζ P) (hm : ∀ h, Measurable (ζ h)) {a b : ℝ} (hu : a ^ 2 + b ^ 2 = 1) :
    (P.prod P).map (fun (w : Ω × Ω) (h : H) ↦ a * ζ h w.1 + b * ζ h w.2) =
    P.map (fun x h ↦ ζ h x) := by
  have hpath : Measurable (fun x h ↦ ζ h x) := Measurable.of_eval hm
  have hrot : Measurable (fun (w : Ω × Ω) (h : H) ↦ a * ζ h w.1 + b * ζ h w.2) :=
    Measurable.of_eval fun h ↦
      (((hm h).comp measurable_fst).const_mul a).add (((hm h).comp measurable_snd).const_mul b)
  have hfst : Measurable (fun (w : Ω × Ω) (h : H) ↦ ζ h w.1) :=
    Measurable.of_eval fun h ↦ (hm h).comp measurable_fst
  have hfirst : (P.prod P).map (fun (w : Ω × Ω) (h : H) ↦ ζ h w.1) =
      P.map (fun x h ↦ ζ h x) := by
    rw [show (fun (w : Ω × Ω) (h : H) ↦ ζ h w.1) = (fun x h ↦ ζ h x) ∘ Prod.fst from rfl,
      ← Measure.map_map hpath measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← hfirst]
  refine (map_eq_iff_forall_finset_map_restrict_eq hrot.aemeasurable hfst.aemeasurable).2 ?_
  intro I
  let Z : Ω → (I → ℝ) := fun ω ↦ I.restrict (ζ · ω)
  let X : Ω × Ω → (I → ℝ) := fun w ↦ a • Z w.1
  let Y : Ω × Ω → (I → ℝ) := fun w ↦ b • Z w.2
  have hZm : Measurable Z := Measurable.of_eval fun i ↦ hm i
  have hmapZ : (P.prod P).map (fun w ↦ Z w.1) = P.map Z := by
    rw [show (fun w ↦ Z w.1) = Z ∘ Prod.fst from rfl,
      ← Measure.map_map hZm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  rw [hmapZ]
  change (P.prod P).map (fun w ↦ X w + Y w) = P.map Z
  have hZam : Measurable (fun ω ↦ a • Z ω) := hZm.const_smul a
  have hZbm : Measurable (fun ω ↦ b • Z ω) := hZm.const_smul b
  have hXm : Measurable X := hZam.comp measurable_fst
  have hYm : Measurable Y := hZbm.comp measurable_snd
  have hind : X ⟂ᵢ[P.prod P] Y := indepFun_prod (hZm.const_smul a) (hZm.const_smul b)
  have hZ : HasGaussianLaw Z P := hz.isGaussianProcess.hasGaussianLaw I
  have hZa : HasGaussianLaw (fun ω ↦ a • Z ω) P := hZ.fun_smul a
  have hZb : HasGaussianLaw (fun ω ↦ b • Z ω) P := hZ.fun_smul b
  have hmapX : (P.prod P).map X = P.map (fun ω ↦ a • Z ω) := by
    rw [show X = (fun ω ↦ a • Z ω) ∘ Prod.fst from rfl,
      ← Measure.map_map hZam measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hmapY : (P.prod P).map Y = P.map (fun ω ↦ b • Z ω) := by
    rw [show Y = (fun ω ↦ b • Z ω) ∘ Prod.snd from rfl,
      ← Measure.map_map hZbm measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [hind.charFunDual_map_fun_add_eq_mul hXm.aemeasurable hYm.aemeasurable]
  simp only [Pi.mul_apply, hmapX, hmapY]
  rw [hZa.charFunDual_map_eq_fun, hZb.charFunDual_map_eq_fun, hZ.charFunDual_map_eq_fun]
  obtain ⟨c, hc⟩ := Kallenberg.Internal.Brownian.exists_coeff L
  have hLZ : (fun ω ↦ L (Z ω)) = fun ω ↦ ∑ i, c i * ζ i ω := by
    funext ω
    exact hc (Z ω)
  have hint (i : I) : Integrable (fun ω ↦ c i * ζ i ω) P :=
    ((hz.isGaussianProcess.hasGaussianLaw_eval (i : H)).memLp_two.const_mul _).integrable one_le_two
  have hmeanZ : ∫ ω, L (Z ω) ∂P = 0 := by
    rw [hLZ, integral_finsetSum _ (fun i _ ↦ hint i)]
    simp only [integral_const_mul, hz.integral_eval, mul_zero, Finset.sum_const_zero]
  have hmean_scaled (d : ℝ) : ∫ ω, L (d • Z ω) ∂P = 0 := by
    simp only [map_smul, smul_eq_mul, integral_const_mul, hmeanZ, mul_zero]
  have hvar_scaled (d : ℝ) :
      Var[fun ω ↦ L (d • Z ω); P] = d ^ 2 * Var[fun ω ↦ L (Z ω); P] := by
    rw [show (fun ω ↦ L (d • Z ω)) = (fun ω ↦ d * L (Z ω)) by
      funext ω
      simp]
    exact variance_const_mul d (fun ω ↦ L (Z ω)) P
  rw [hmean_scaled, hmean_scaled, hmeanZ, hvar_scaled, hvar_scaled]
  rw [← Complex.exp_add]
  congr 1
  have hsum : a ^ 2 * Var[fun ω ↦ L (Z ω); P] + b ^ 2 * Var[fun ω ↦ L (Z ω); P] =
      Var[fun ω ↦ L (Z ω); P] := by
    calc
      _ = (a ^ 2 + b ^ 2) * Var[fun ω ↦ L (Z ω); P] := by ring
      _ = _ := by rw [hu, one_mul]
  have hreal : -(a ^ 2 * Var[fun ω ↦ L (Z ω); P] / 2) +
      -(b ^ 2 * Var[fun ω ↦ L (Z ω); P] / 2) = -(Var[fun ω ↦ L (Z ω); P] / 2) := by
    linarith
  simp only [Complex.ofReal_zero, zero_mul, zero_sub]
  exact_mod_cast hreal

end Kallenberg.Internal.MalliavinCalculus.GaussianModels
