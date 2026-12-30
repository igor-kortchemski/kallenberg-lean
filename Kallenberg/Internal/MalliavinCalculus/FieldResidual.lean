/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianEvolution
public import Kallenberg.MalliavinCalculus.IntegralGradients
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Kallenberg.BrownianCalculus.DefinitionChecks
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-! # Auxiliary results: Time slices and independent residual

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianDynamics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A time slice of an Ornstein--Uhlenbeck field is an isonormal process on `H`. -/
theorem FieldResidual.slice {X : ℝ≥0 → H → Ω → ℝ} (hX : IsOrnsteinUhlenbeckField X P) (t : ℝ≥0) :
    IsIsonormal (X t) P where
  isGaussianProcess := by
    have h := hX.isGaussianProcess.comp_right (fun h : H ↦ (t, h))
    simpa only [Function.comp_def] using h
  integral_eval := fun h ↦ hX.integral_eval t h
  covariance_eval := by
    intro h k
    rw [hX.covariance_eval t t h k]
    simp

/-- The residual process `b⁻¹ (X u - a X 0)` of an Ornstein--Uhlenbeck field at time `u`, where
`a = e^{-u}` and `b = √(1 - e^{-2u})`. -/
noncomputable def FieldResidual.residualProcess (X : ℝ≥0 → H → Ω → ℝ) (u : ℝ≥0) : H → Ω → ℝ :=
  fun h ω ↦ (Real.sqrt (1 - Real.exp (-(2 * u : ℝ))))⁻¹ *
    (X u h ω - Real.exp (-(u : ℝ)) * X 0 h ω)

private lemma abs_zero_sub_nnreal (u : ℝ≥0) : |((0 : ℝ≥0) : ℝ) - (u : ℝ)| = (u : ℝ) := by
  rw [NNReal.coe_zero, zero_sub, abs_neg]
  exact abs_of_nonneg u.2

private lemma abs_nnreal_sub_zero (u : ℝ≥0) : |(u : ℝ) - ((0 : ℝ≥0) : ℝ)| = (u : ℝ) := by
  rw [NNReal.coe_zero, sub_zero]
  exact abs_of_nonneg u.2

private lemma residual_b_pos {u : ℝ≥0} (hu : 0 < u) :
    0 < Real.sqrt (1 - Real.exp (-(2 * u : ℝ))) := by
  rw [Real.sqrt_pos, sub_pos, Real.exp_lt_one_iff]
  have hu' : (0 : ℝ) < (u : ℝ) := NNReal.coe_pos.mpr hu
  linarith

private lemma residual_b_ne {u : ℝ≥0} (hu : 0 < u) :
    Real.sqrt (1 - Real.exp (-(2 * u : ℝ))) ≠ 0 :=
  ne_of_gt (residual_b_pos hu)

private lemma residual_b_sq (u : ℝ≥0) :
    Real.sqrt (1 - Real.exp (-(2 * u : ℝ))) ^ 2 = 1 - Real.exp (-(u : ℝ)) ^ 2 := by
  have hnonneg : 0 ≤ 1 - Real.exp (-(2 * u : ℝ)) := by
    rw [sub_nonneg, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hu' : (0 : ℝ) ≤ (u : ℝ) := u.2
    linarith
  rw [Real.sq_sqrt hnonneg]
  have h2 : Real.exp (-(2 * u : ℝ)) = Real.exp (-(u : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h2]

/-- The residual process of an Ornstein--Uhlenbeck field at a positive time is an isonormal process,
independent of `X 0`, jointly Gaussian with `X 0`, and `X u` is its affine image together with
`X 0`. -/
theorem FieldResidual.residual {X : ℝ≥0 → H → Ω → ℝ} (hX : IsOrnsteinUhlenbeckField X P)
    {u : ℝ≥0} (hu : 0 < u) :
    IsIsonormal (FieldResidual.residualProcess X u) P ∧
      Indep (processMeasurableSpace (FieldResidual.residualProcess X u))
        (processMeasurableSpace (X 0)) P ∧
      IsGaussianProcess (Sum.elim (FieldResidual.residualProcess X u) (X 0)) P ∧
      (∀ h, X u h =ᵐ[P] fun ω ↦ Real.exp (-(u : ℝ)) * X 0 h ω +
        Real.sqrt (1 - Real.exp (-(2 * u : ℝ))) * FieldResidual.residualProcess X u h ω) ∧
      ∀ h k, cov[FieldResidual.residualProcess X u h, X 0 k; P] = 0 := by
  classical
  let R : H → Ω → ℝ := FieldResidual.residualProcess X u
  change IsIsonormal R P ∧ Indep (processMeasurableSpace R) (processMeasurableSpace (X 0)) P ∧
    IsGaussianProcess (Sum.elim R (X 0)) P ∧
    (∀ h, X u h =ᵐ[P] fun ω ↦ Real.exp (-(u : ℝ)) * X 0 h ω +
      Real.sqrt (1 - Real.exp (-(2 * u : ℝ))) * R h ω) ∧
    ∀ h k, cov[R h, X 0 k; P] = 0
  have : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  let a : ℝ := Real.exp (-(u : ℝ))
  let b : ℝ := Real.sqrt (1 - Real.exp (-(2 * u : ℝ)))
  have hb_ne : b ≠ 0 := residual_b_ne hu
  have hb_sq : b ^ 2 = 1 - a ^ 2 := residual_b_sq u
  have hR_eq (h : H) : R h = fun ω ↦ b⁻¹ * (X u h ω - a * X 0 h ω) := rfl
  have hmem (s : ℝ≥0) (h : H) : MemLp (X s h) 2 P :=
    (hX.isGaussianProcess.hasGaussianLaw_eval (s, h)).memLp_two
  have hR_integral (h : H) : ∫ ω, R h ω ∂P = 0 := by
    rw [hR_eq h, integral_const_mul]
    have hInt1 : Integrable (X u h) P := (hmem u h).integrable (by norm_num)
    have hInt2 : Integrable (fun ω ↦ a * X 0 h ω) P := ((hmem 0 h).const_mul a).integrable (by norm_num)
    rw [integral_sub hInt1 hInt2, integral_const_mul, hX.integral_eval u h, hX.integral_eval 0 h]
    ring
  have hR_cov (h k : H) : cov[R h, R k; P] = inner ℝ h k := by
    rw [hR_eq h, hR_eq k, covariance_const_mul_left, covariance_const_mul_right]
    have hZ_mem (i j : H) : MemLp (fun ω ↦ X u i ω - a * X 0 j ω) 2 P :=
      (hmem u i).sub ((hmem 0 j).const_mul a)
    rw [covariance_fun_sub_left (hmem u h) ((hmem 0 h).const_mul a) (hZ_mem k k),
      covariance_fun_sub_right (hmem u h) (hmem u k) ((hmem 0 k).const_mul a),
      covariance_fun_sub_right ((hmem 0 h).const_mul a) (hmem u k) ((hmem 0 k).const_mul a)]
    simp only [covariance_const_mul_left, covariance_const_mul_right]
    rw [hX.covariance_eval u u h k, hX.covariance_eval u 0 h k,
      hX.covariance_eval 0 u h k, hX.covariance_eval 0 0 h k,
      abs_zero_sub_nnreal u, abs_nnreal_sub_zero u]
    simp only [sub_self, abs_zero, neg_zero, Real.exp_zero, one_mul]
    change b⁻¹ * (b⁻¹ * (inner ℝ h k - a * (a * inner ℝ h k) -
      (a * (a * inner ℝ h k) - a * (a * inner ℝ h k)))) = inner ℝ h k
    have hinner : inner ℝ h k - a * (a * inner ℝ h k) -
        (a * (a * inner ℝ h k) - a * (a * inner ℝ h k)) = (1 - a ^ 2) * inner ℝ h k := by ring
    rw [hinner]
    have hb2_ne : b ^ 2 ≠ 0 := pow_ne_zero 2 hb_ne
    have hmul : b⁻¹ * (b⁻¹ * ((1 - a ^ 2) * inner ℝ h k)) =
        (b ^ 2)⁻¹ * (1 - a ^ 2) * inner ℝ h k := by
      field_simp [hb_ne]
    rw [hmul, ← hb_sq, inv_mul_cancel₀ hb2_ne, one_mul]
  have hR_cross (h k : H) : cov[R h, X 0 k; P] = 0 := by
    rw [hR_eq h, covariance_const_mul_left,
      covariance_fun_sub_left (hmem u h) ((hmem 0 h).const_mul a) (hmem 0 k),
      covariance_const_mul_left]
    rw [hX.covariance_eval u 0 h k, hX.covariance_eval 0 0 h k, abs_zero_sub_nnreal u]
    simp only [sub_self, abs_zero, neg_zero, Real.exp_zero, one_mul]
    ring
  have hJointR : IsGaussianProcess (Sum.elim R (X 0)) P := by
    refine hX.isGaussianProcess.of_isGaussianProcess fun s ↦ ?_
    rcases s with h | h
    · let I : Finset (ℝ≥0 × H) := {(u, h), (0, h)}
      let L : (I → ℝ) →L[ℝ] ℝ :=
        b⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨(u, h), by simp [I]⟩ -
          (b⁻¹ * a) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨(0, h), by simp [I]⟩
      refine ⟨I, L, fun ω ↦ ?_⟩
      simp only [L, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
        Finset.restrict, Sum.elim_inl, R, FieldResidual.residualProcess]
      ring
    · let I : Finset (ℝ≥0 × H) := {(0, h)}
      let L : (I → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨(0, h), by simp [I]⟩
      refine ⟨I, L, fun ω ↦ ?_⟩
      simp only [L, ContinuousLinearMap.proj_apply, Finset.restrict, Sum.elim_inr, R]
  have hGaussianR : IsGaussianProcess R P := by
    have h := hJointR.comp_right Sum.inl
    convert h using 1
    ext h ω
    rfl
  have hIndepR : Indep (processMeasurableSpace R) (processMeasurableSpace (X 0)) P := by
    have hR_ae (h : H) : AEMeasurable (R h) P := hGaussianR.aemeasurable h
    have hX0_ae (k : H) : AEMeasurable (X 0 k) P :=
      (FieldResidual.slice hX 0).isGaussianProcess.aemeasurable k
    have hIndepFun := hJointR.indepFun_of_covariance_eq_zero hR_ae hX0_ae hR_cross
    have h := (IndepFun_iff_Indep (fun ω h ↦ R h ω) (fun ω k ↦ X 0 k ω) P).1 hIndepFun
    rwa [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi] at h
  have hIsoR : IsIsonormal R P :=
    { isGaussianProcess := hGaussianR
      integral_eval := hR_integral
      covariance_eval := hR_cov }
  have hformula : ∀ h, X u h =ᵐ[P] fun ω ↦ Real.exp (-(u : ℝ)) * X 0 h ω +
      Real.sqrt (1 - Real.exp (-(2 * u : ℝ))) * R h ω := by
    intro h
    filter_upwards with ω
    rw [hR_eq h]
    change X u h ω = a * X 0 h ω + b * (b⁻¹ * (X u h ω - a * X 0 h ω))
    rw [← mul_assoc, mul_inv_cancel₀ hb_ne, one_mul]
    ring
  exact ⟨hIsoR, hIndepR, hJointR, hformula, hR_cross⟩

/-- For every time `t ≥ 0`, the field `X t` is an affine function of `X 0` and an isonormal process
`ζ'` independent of `X 0`; moreover `ζ'` and `X 0` are jointly Gaussian. -/
theorem FieldResidual.joint {X : ℝ≥0 → H → Ω → ℝ} (hX : IsOrnsteinUhlenbeckField X P) (t : ℝ≥0) :
    ∃ ζ' : H → Ω → ℝ, IsIsonormal ζ' P ∧
      Indep (processMeasurableSpace ζ') (processMeasurableSpace (X 0)) P ∧
      IsGaussianProcess (Sum.elim ζ' (X 0)) P ∧
      (∀ h, X t h =ᵐ[P] fun ω ↦ Real.exp (-(t : ℝ)) * X 0 h ω +
        Real.sqrt (1 - Real.exp (-(2 * t : ℝ))) * ζ' h ω) ∧
      ∀ h k, cov[ζ' h, X 0 k; P] = 0 := by
  by_cases ht : (0 : ℝ≥0) < t
  · obtain ⟨hIso, hIndep, hJoint, hformula, hcross⟩ := FieldResidual.residual hX ht
    exact ⟨FieldResidual.residualProcess X t, hIso, hIndep, hJoint, hformula, hcross⟩
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
    subst ht0
    obtain ⟨hIso, hIndep, hJoint, -, hcross⟩ :=
      FieldResidual.residual hX (by norm_num : (0 : ℝ≥0) < 1)
    refine ⟨FieldResidual.residualProcess X 1, hIso, hIndep, hJoint, ?_, hcross⟩
    intro h
    filter_upwards with ω
    simp

private lemma isonormal_apply_zero {ζ : H → Ω → ℝ} {P : Measure Ω} (hζ : IsIsonormal ζ P) :
    ζ 0 =ᵐ[P] (fun _ ↦ (0 : ℝ)) := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hmem : MemLp (ζ 0) 2 P := (hζ.isGaussianProcess.hasGaussianLaw_eval 0).memLp_two
  have hvar : Var[ζ 0; P] = 0 := by
    rw [← covariance_self (hζ.isGaussianProcess.aemeasurable 0), hζ.covariance_eval 0 0]
    simp
  have h := ae_eq_integral_of_variance_eq_zero hmem hvar
  filter_upwards [h] with ω hω
  rw [hω, hζ.integral_eval 0]

/-- For every time `t ≥ 0`, the isonormal processes `X 0` and `ζ'` combine into an isonormal process
`W` on `WithLp 2 (H × H)` whose value at `(h, 0)` is `X 0 h` and whose value at `(a h, b h)` is
`X t h` almost surely, where `a = e^{-t}` and `b = √(1 - e^{-2t})`. -/
theorem FieldResidual.pair {X : ℝ≥0 → H → Ω → ℝ} (hX : IsOrnsteinUhlenbeckField X P) (t : ℝ≥0) :
    ∃ W : WithLp 2 (H × H) → Ω → ℝ, IsIsonormal W P ∧
      (∀ h : H, W (WithLp.toLp 2 (h, 0)) =ᵐ[P] X 0 h) ∧
      (∀ h : H, W (WithLp.toLp 2 (Real.exp (-(t : ℝ)) • h,
        Real.sqrt (1 - Real.exp (-(2 * t : ℝ))) • h)) =ᵐ[P] X t h) := by
  classical
  have : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  let a : ℝ := Real.exp (-(t : ℝ))
  let b : ℝ := Real.sqrt (1 - Real.exp (-(2 * t : ℝ)))
  obtain ⟨ζ', hIsoζ, _, hJoint, hformula, hcross⟩ := FieldResidual.joint hX t
  have hIsoX0 : IsIsonormal (X 0) P := FieldResidual.slice hX 0
  have hmemX0 (h : H) : MemLp (X 0 h) 2 P :=
    (hIsoX0.isGaussianProcess.hasGaussianLaw_eval h).memLp_two
  have hmemζ (h : H) : MemLp (ζ' h) 2 P :=
    (hIsoζ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two
  let W : WithLp 2 (H × H) → Ω → ℝ := fun z ω ↦
    X 0 (WithLp.ofLp z).fst ω + ζ' (WithLp.ofLp z).snd ω
  have hGaussianW : IsGaussianProcess W P := by
    refine hJoint.of_isGaussianProcess fun z ↦ ?_
    let I : Finset (H ⊕ H) := {Sum.inl (WithLp.ofLp z).snd, Sum.inr (WithLp.ofLp z).fst}
    let L : (I → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨Sum.inl (WithLp.ofLp z).snd, by simp [I]⟩ +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨Sum.inr (WithLp.ofLp z).fst, by simp [I]⟩
    refine ⟨I, L, fun ω ↦ ?_⟩
    simp only [L, add_apply, ContinuousLinearMap.proj_apply, Finset.restrict,
      Sum.elim_inl, Sum.elim_inr, W]
    ring
  have hW_integral (z : WithLp 2 (H × H)) : ∫ ω, W z ω ∂P = 0 := by
    change ∫ ω, (X 0 (WithLp.ofLp z).fst ω + ζ' (WithLp.ofLp z).snd ω) ∂P = 0
    rw [integral_add ((hmemX0 _).integrable (by norm_num)) ((hmemζ _).integrable (by norm_num)),
      hIsoX0.integral_eval, hIsoζ.integral_eval]
    ring
  have hW_cov (z w : WithLp 2 (H × H)) : cov[W z, W w; P] = inner ℝ z w := by
    let h := (WithLp.ofLp z).fst
    let k := (WithLp.ofLp z).snd
    let h' := (WithLp.ofLp w).fst
    let k' := (WithLp.ofLp w).snd
    have hWz : W z = fun ω ↦ X 0 h ω + ζ' k ω := rfl
    have hWw : W w = fun ω ↦ X 0 h' ω + ζ' k' ω := rfl
    rw [hWz, hWw]
    change cov[(X 0 h) + (ζ' k), (X 0 h') + (ζ' k'); P] = inner ℝ z w
    rw [covariance_add_left (hmemX0 h) (hmemζ k) ((hmemX0 h').add (hmemζ k')),
      covariance_add_right (hmemX0 h) (hmemX0 h') (hmemζ k'),
      covariance_add_right (hmemζ k) (hmemX0 h') (hmemζ k')]
    rw [hIsoX0.covariance_eval h h', hIsoζ.covariance_eval k k',
      show cov[X 0 h, ζ' k'; P] = 0 from by rw [covariance_comm]; exact hcross k' h,
      hcross k h']
    rw [WithLp.prod_inner_apply]
    ring
  have hIsoW : IsIsonormal W P :=
    { isGaussianProcess := hGaussianW
      integral_eval := hW_integral
      covariance_eval := hW_cov }
  have hlinX0 (h : H) : ∀ᵐ ω ∂P, X 0 (a • h) ω = a * X 0 h ω := by
    have h := (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hIsoX0 a 0 h 0).1
    simpa using h
  have hlinζ (h : H) : ∀ᵐ ω ∂P, ζ' (b • h) ω = b * ζ' h ω := by
    have h := (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hIsoζ b 0 h 0).1
    simpa using h
  have hW_zero (h : H) : W (WithLp.toLp 2 (h, 0)) =ᵐ[P] X 0 h := by
    have hζ0 := isonormal_apply_zero hIsoζ
    filter_upwards [hζ0] with ω hω
    change X 0 (WithLp.ofLp (WithLp.toLp 2 (h, 0))).fst ω +
      ζ' (WithLp.ofLp (WithLp.toLp 2 (h, 0))).snd ω = X 0 h ω
    simp only [hω, add_zero]
  have hW_ab (h : H) : W (WithLp.toLp 2 (a • h, b • h)) =ᵐ[P] X t h := by
    have hf := hformula h
    have hx := hlinX0 h
    have hz := hlinζ h
    filter_upwards [hf, hx, hz] with ω hfω hxω hzω
    change X 0 (WithLp.ofLp (WithLp.toLp 2 (a • h, b • h))).fst ω +
      ζ' (WithLp.ofLp (WithLp.toLp 2 (a • h, b • h))).snd ω = X t h ω
    simp only [hxω, hzω]
    exact hfω.symm
  exact ⟨W, hIsoW, hW_zero, hW_ab⟩

/-- Check of `IsOrnsteinUhlenbeckField`: at each time the field is an isonormal process on `H`. -/
theorem isIsonormal_of_isOrnsteinUhlenbeckField {X : ℝ≥0 → H → Ω → ℝ} (hX : IsOrnsteinUhlenbeckField X P)
    (t : ℝ≥0) : IsIsonormal (X t) P :=
  FieldResidual.slice hX t

/-- [kallenberg2021], formula (9) of Chapter 21: `X_t = e^{-t} X_0 + √(1 - e^{-2t}) ζ'`, where `ζ'`
is an isonormal process independent of `X_0`. For `t = 0` the equation holds for every `ζ'`, and the
field at a positive time gives one that is independent of `X_0`. -/
theorem exists_isIsonormal_indep_of_isOrnsteinUhlenbeckField {X : ℝ≥0 → H → Ω → ℝ}
    (hX : IsOrnsteinUhlenbeckField X P) (t : ℝ≥0) :
    ∃ ζ' : H → Ω → ℝ, IsIsonormal ζ' P ∧ Indep (processMeasurableSpace ζ') (processMeasurableSpace (X 0)) P ∧
      ∀ h, X t h =ᵐ[P] fun ω ↦ Real.exp (-(t : ℝ)) * X 0 h ω + √(1 - Real.exp (-(2 * t : ℝ))) * ζ' h ω := by
  obtain ⟨ζ', hIso, hIndep, -, hformula, -⟩ := FieldResidual.joint hX t
  exact ⟨ζ', hIso, hIndep, hformula⟩

end

end Kallenberg.Internal.MalliavinCalculus
