/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.CylinderComposition
public import Kallenberg.Internal.MalliavinCalculus.ProductStein
public import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Data.Fin.Tuple.Basic

/-! # Auxiliary results: Uniqueness for smooth representations

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma ae_zero_of_integral_mul_contDiff_hasCompactSupport_eq_zero
    {d : ℕ} {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    {F : (Fin d → ℝ) → ℝ} (hF_cont : Continuous F)
    (hF_bound : ∃ C : ℝ, ∀ z, ‖F z‖ ≤ C)
    (h : ∀ β : (Fin d → ℝ) → ℝ, HasCompactSupport β → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β →
      ∫ z, β z * F z ∂μ = 0) :
    F =ᵐ[μ] 0 := by
  classical
  have : IsFiniteMeasureOnCompacts μ := ⟨fun _K _hK => measure_lt_top μ _K⟩
  obtain ⟨C, hC⟩ := hF_bound
  have hF_mem : MemLp F 2 μ :=
    MemLp.of_bound hF_cont.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  let fF : Lp ℝ 2 μ := hF_mem.toLp F
  have hF_eq : fF =ᵐ[μ] F := MemLp.coeFn_toLp hF_mem
  have h_inner_self : inner ℝ fF fF = ∫ z, F z * F z ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF_eq] with z hz
    simp [hz]
    ring
  have hI_nonneg : 0 ≤ ∫ z, F z * F z ∂μ :=
    integral_nonneg (fun z => mul_self_nonneg (F z))
  have h_small : ∀ ε : ℝ, 0 < ε → ∫ z, F z * F z ∂μ ≤ ε * ‖fF‖ := by
    intro ε hε
    obtain ⟨β, hβc, hβdiff, hβapprox⟩ :=
      MemLp.exist_eLpNorm_sub_le (μ := μ) (p := 2) (by norm_num) (by norm_num) hF_mem hε
    have hβ_cont : Continuous β := hβdiff.continuous
    have hβ_mem : MemLp β 2 μ := hβ_cont.memLp_of_hasCompactSupport hβc
    let fβ : Lp ℝ 2 μ := hβ_mem.toLp β
    have hβ_eq : fβ =ᵐ[μ] β := MemLp.coeFn_toLp hβ_mem
    have h_inner_βF : inner ℝ fβ fF = 0 := by
      rw [MeasureTheory.L2.inner_def]
      calc
        ∫ z, inner ℝ (fβ z) (fF z) ∂μ = ∫ z, β z * F z ∂μ := by
          apply integral_congr_ae
          filter_upwards [hβ_eq, hF_eq] with z hzβ hzF
          simp [hzβ, hzF]
          ring
        _ = 0 := h β hβc hβdiff
    have h_sub_norm : ‖fF - fβ‖ ≤ ε := by
      have hnorm : ‖fF - fβ‖ = ENNReal.toReal (eLpNorm (F - β) 2 μ) := by
        have hsub : fF - fβ = (hF_mem.sub hβ_mem).toLp (F - β) := by
          rw [MemLp.toLp_sub hF_mem hβ_mem]
        rw [hsub]
        exact Lp.norm_toLp (F - β) (hF_mem.sub hβ_mem)
      rw [hnorm]
      exact ENNReal.toReal_le_of_le_ofReal hε.le hβapprox
    have h_diff : inner ℝ fF fF = inner ℝ (fF - fβ) fF := by
      rw [inner_sub_left, h_inner_βF, sub_zero]
    have habs : |inner ℝ fF fF| ≤ ε * ‖fF‖ := by
      calc
        |inner ℝ fF fF| = |inner ℝ (fF - fβ) fF| := by rw [h_diff]
        _ ≤ ‖fF - fβ‖ * ‖fF‖ := abs_real_inner_le_norm _ _
        _ ≤ ε * ‖fF‖ := by gcongr
    rw [h_inner_self] at habs
    rwa [abs_of_nonneg hI_nonneg] at habs
  have hI_zero : ∫ z, F z * F z ∂μ = 0 := by
    by_contra hne
    have hI_pos : 0 < ∫ z, F z * F z ∂μ :=
      lt_of_le_of_ne hI_nonneg (Ne.symm hne)
    have hε : 0 < (∫ z, F z * F z ∂μ) / (2 * (‖fF‖ + 1)) := by positivity
    have hle := h_small _ hε
    have hlt : ((∫ z, F z * F z ∂μ) / (2 * (‖fF‖ + 1))) * ‖fF‖ <
        ∫ z, F z * F z ∂μ := by
      have hpos : 0 < 2 * (‖fF‖ + 1) := by positivity
      have hnorm_nonneg : 0 ≤ ‖fF‖ := norm_nonneg _
      have hfrac_lt : ‖fF‖ / (2 * (‖fF‖ + 1)) < 1 := by
        rw [div_lt_one hpos]
        nlinarith
      calc
        ((∫ z, F z * F z ∂μ) / (2 * (‖fF‖ + 1))) * ‖fF‖
            = (∫ z, F z * F z ∂μ) * (‖fF‖ / (2 * (‖fF‖ + 1))) := by ring
        _ < (∫ z, F z * F z ∂μ) * 1 :=
            mul_lt_mul_of_pos_left hfrac_lt hI_pos
        _ = ∫ z, F z * F z ∂μ := mul_one _
    linarith
  have hF_sq_int : Integrable (fun z => F z * F z) μ := by
    have hinner_int : Integrable (fun z => inner ℝ (fF z) (fF z)) μ :=
      MeasureTheory.L2.integrable_inner fF fF
    refine hinner_int.congr ?_
    filter_upwards [hF_eq] with z hz
    simp [hz]
    ring
  have hF_sq_ae : (fun z => F z * F z) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z => mul_self_nonneg (F z)) hF_sq_int).1 hI_zero
  filter_upwards [hF_sq_ae] with z hz
  exact mul_self_eq_zero.mp hz

private lemma integral_mul_sub_eq_zero {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ η : Ω → ℝ} {U V : Ω → H}
    (hU : IsSmoothCylinderDerivative ζ ξ U) (hV : IsSmoothCylinderDerivative ζ η V)
    (hξη : ξ =ᵐ[P] η) {φ : Ω → ℝ} {Ψ : Ω → H}
    (hφ : IsSmoothCylinderDerivative ζ φ Ψ) (h : H) :
    ∫ ω, φ ω * inner ℝ (U ω - V ω) h ∂P = 0 := by
  have hφ2 : MemLp φ 2 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (p := 2) (by norm_num) hφ).1.1
  have hU2 : MemLp U 2 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (p := 2) (by norm_num) hU).2.1.1
  have hV2 : MemLp V 2 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (p := 2) (by norm_num) hV).2.1.1
  have htriple : ENNReal.HolderTriple 2 2 1 := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩
  have hintU : Integrable (fun ω => φ ω * inner ℝ (U ω) h) P := by
    rw [← memLp_one_iff_integrable]
    exact hφ2.mul (hU2.inner_const h) (hpqr := htriple)
  have hintV : Integrable (fun ω => φ ω * inner ℝ (V ω) h) P := by
    rw [← memLp_one_iff_integrable]
    exact hφ2.mul (hV2.inner_const h) (hpqr := htriple)
  have h1 := integral_mul_smoothCylinderDerivative hζ hU hφ h
  have h2 := integral_mul_smoothCylinderDerivative hζ hV hφ h
  have hL : ∫ ω, ξ ω * φ ω * ζ h ω ∂P = ∫ ω, η ω * φ ω * ζ h ω ∂P := by
    apply integral_congr_ae
    filter_upwards [hξη] with ω hω
    rw [hω]
  have hR : ∫ ω, ξ ω * inner ℝ (Ψ ω) h ∂P = ∫ ω, η ω * inner ℝ (Ψ ω) h ∂P := by
    apply integral_congr_ae
    filter_upwards [hξη] with ω hω
    rw [hω]
  have hUV : ∫ ω, φ ω * inner ℝ (U ω) h ∂P = ∫ ω, φ ω * inner ℝ (V ω) h ∂P := by
    linarith
  calc
    ∫ ω, φ ω * inner ℝ (U ω - V ω) h ∂P
        = ∫ ω, (φ ω * inner ℝ (U ω) h - φ ω * inner ℝ (V ω) h) ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          rw [inner_sub_left, mul_sub]
    _ = (∫ ω, φ ω * inner ℝ (U ω) h ∂P) - ∫ ω, φ ω * inner ℝ (V ω) h ∂P :=
          integral_sub hintU hintV
    _ = 0 := by rw [hUV, sub_self]

private lemma ae_inner_sub_eq_zero_of_continuous {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ η : Ω → ℝ} {U V : Ω → H}
    (hU : IsSmoothCylinderDerivative ζ ξ U) (hV : IsSmoothCylinderDerivative ζ η V)
    (hξη : ξ =ᵐ[P] η) {d : ℕ} (S : Fin d → H) {h : H} (F : (Fin d → ℝ) → ℝ)
    (hF_cont : Continuous F) (hF_bound : ∃ C : ℝ, ∀ z, ‖F z‖ ≤ C)
    (hF_T : ∀ ω, F (fun q => ζ (S q) ω) = inner ℝ (U ω - V ω) h) :
    (fun ω => inner ℝ (U ω - V ω) h) =ᵐ[P] 0 := by
  classical
  let T : Ω → (Fin d → ℝ) := fun ω q => ζ (S q) ω
  have hT_ae : AEMeasurable T P := by
    apply AEMeasurable.of_eval
    intro q
    exact (hζ.isGaussianProcess.hasGaussianLaw_eval (S q)).aemeasurable
  let μ : Measure (Fin d → ℝ) := P.map T
  have h_int_zero : ∀ β : (Fin d → ℝ) → ℝ, HasCompactSupport β → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β →
      ∫ z, β z * F z ∂μ = 0 := by
    intro β hβc hβdiff
    have hβ1 : ContDiff ℝ 1 β := hβdiff.of_le (by norm_num)
    obtain ⟨C, hC⟩ := CylinderComposition.compactBound hβc hβ1
    have hφ : IsSmoothCylinderDerivative ζ (fun ω => β (T ω))
        (fun ω => ∑ q, partialDeriv q β (T ω) • S q) := by
      have hcoord : ∀ q : Fin d, IsSmoothCylinderDerivative ζ (fun ω => T ω q) (fun _ => S q) :=
        fun q => isSmoothCylinderDerivative_coordinate ζ (S q)
      have hcomp := CylinderComposition.compose (ζ := ζ) (X := fun q ω => T ω q)
        (U := fun q _ => S q) (f := β) hβ1 ⟨C, hC⟩ hcoord
      simpa only [T] using hcomp
    have hzero : ∫ ω, β (T ω) * inner ℝ (U ω - V ω) h ∂P = 0 :=
      integral_mul_sub_eq_zero hζ hU hV hξη hφ h
    have hβF_cont : Continuous (fun z => β z * F z) := hβ1.continuous.mul hF_cont
    have hmap : ∫ z, β z * F z ∂μ = ∫ ω, β (T ω) * F (T ω) ∂P :=
      integral_map hT_ae hβF_cont.aestronglyMeasurable
    rw [hmap]
    calc
      ∫ ω, β (T ω) * F (T ω) ∂P = ∫ ω, β (T ω) * inner ℝ (U ω - V ω) h ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        rw [hF_T ω]
      _ = 0 := hzero
  have hF_ae : F =ᵐ[μ] 0 :=
    ae_zero_of_integral_mul_contDiff_hasCompactSupport_eq_zero hF_cont hF_bound h_int_zero
  have hcomp := ae_of_ae_map hT_ae hF_ae
  filter_upwards [hcomp] with ω hω
  rw [← hF_T ω]
  exact hω

/-- [kallenberg2021], Lemma 21.2: two smooth-cylinder derivative calculations for almost surely
equal random variables agree almost surely. -/
theorem isSmoothCylinderDerivative_ae_eq {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ η : Ω → ℝ} {U V : Ω → H}
    (hU : IsSmoothCylinderDerivative ζ ξ U) (hV : IsSmoothCylinderDerivative ζ η V) (hξη : ξ =ᵐ[P] η) :
    U =ᵐ[P] V := by
  classical
  obtain ⟨n, a, f, hf, hfb, hξ, hU'⟩ := hU
  obtain ⟨m, b, g, hg, hgb, hη, hV'⟩ := hV
  let Us : Ω → H := fun ω => ∑ i : Fin n, partialDeriv i f (fun j => ζ (a j) ω) • a i
  let Vs : Ω → H := fun ω => ∑ j : Fin m, partialDeriv j g (fun k => ζ (b k) ω) • b j
  have hU_eq : U = Us := hU'
  have hV_eq : V = Vs := hV'
  have hU_smooth : IsSmoothCylinderDerivative ζ ξ Us := ⟨n, a, f, hf, hfb, hξ, rfl⟩
  have hV_smooth : IsSmoothCylinderDerivative ζ η Vs := ⟨m, b, g, hg, hgb, hη, rfl⟩
  let d := n + m
  let S : Fin d → H := Fin.append a b
  have hS_left (i : Fin n) : S (Fin.castAdd m i) = a i := Fin.append_left a b i
  have hS_right (j : Fin m) : S (Fin.natAdd n j) = b j := Fin.append_right a b j
  let D : (Fin d → ℝ) → H := fun z =>
    (∑ i : Fin n, partialDeriv i f (fun j : Fin n => z (Fin.castAdd m j)) • a i) -
      (∑ j : Fin m, partialDeriv j g (fun k : Fin m => z (Fin.natAdd n k)) • b j)
  have hpartial_f (i : Fin n) : Continuous (partialDeriv i f) := by
    change Continuous fun z => fderiv ℝ f z (Pi.single i 1)
    exact (contDiff_one_iff_fderiv.mp hf).2.clm_apply continuous_const
  have hpartial_g (j : Fin m) : Continuous (partialDeriv j g) := by
    change Continuous fun z => fderiv ℝ g z (Pi.single j 1)
    exact (contDiff_one_iff_fderiv.mp hg).2.clm_apply continuous_const
  have hproj_f (i : Fin n) : Continuous (fun z : Fin d → ℝ => fun j : Fin n => z (Fin.castAdd m j)) :=
    continuous_pi fun j => continuous_apply _
  have hproj_g (j : Fin m) : Continuous (fun z : Fin d → ℝ => fun k : Fin m => z (Fin.natAdd n k)) :=
    continuous_pi fun k => continuous_apply _
  have hD_cont : Continuous D := by
    apply Continuous.sub
    · apply continuous_finsetSum
      intro i _
      exact ((hpartial_f i).comp (hproj_f i)).smul continuous_const
    · apply continuous_finsetSum
      intro j _
      exact ((hpartial_g j).comp (hproj_g j)).smul continuous_const
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  have hD_bound : ∃ CD : ℝ, ∀ z, ‖D z‖ ≤ CD := by
    refine ⟨|Cf| * ∑ i : Fin n, ‖a i‖ + |Cg| * ∑ j : Fin m, ‖b j‖, fun z => ?_⟩
    have hsum_f : ‖∑ i : Fin n, partialDeriv i f (fun j : Fin n => z (Fin.castAdd m j)) • a i‖ ≤
        |Cf| * ∑ i : Fin n, ‖a i‖ := by
      calc
        ‖∑ i : Fin n, partialDeriv i f (fun j : Fin n => z (Fin.castAdd m j)) • a i‖
            ≤ ∑ i : Fin n, ‖partialDeriv i f (fun j : Fin n => z (Fin.castAdd m j)) • a i‖ :=
              norm_sum_le _ _
        _ = ∑ i : Fin n, ‖partialDeriv i f (fun j : Fin n => z (Fin.castAdd m j))‖ * ‖a i‖ := by
              apply Finset.sum_congr rfl; intro i _; rw [norm_smul]
        _ ≤ ∑ i : Fin n, |Cf| * ‖a i‖ := by
              apply Finset.sum_le_sum
              intro i _
              gcongr
              exact (hCf i _).trans (le_abs_self Cf)
        _ = |Cf| * ∑ i : Fin n, ‖a i‖ := by rw [Finset.mul_sum]
    have hsum_g : ‖∑ j : Fin m, partialDeriv j g (fun k : Fin m => z (Fin.natAdd n k)) • b j‖ ≤
        |Cg| * ∑ j : Fin m, ‖b j‖ := by
      calc
        ‖∑ j : Fin m, partialDeriv j g (fun k : Fin m => z (Fin.natAdd n k)) • b j‖
            ≤ ∑ j : Fin m, ‖partialDeriv j g (fun k : Fin m => z (Fin.natAdd n k)) • b j‖ :=
              norm_sum_le _ _
        _ = ∑ j : Fin m, ‖partialDeriv j g (fun k : Fin m => z (Fin.natAdd n k))‖ * ‖b j‖ := by
              apply Finset.sum_congr rfl; intro j _; rw [norm_smul]
        _ ≤ ∑ j : Fin m, |Cg| * ‖b j‖ := by
              apply Finset.sum_le_sum
              intro j _
              gcongr
              exact (hCg j _).trans (le_abs_self Cg)
        _ = |Cg| * ∑ j : Fin m, ‖b j‖ := by rw [Finset.mul_sum]
    calc
      ‖D z‖ = ‖(∑ i : Fin n, partialDeriv i f (fun j : Fin n => z (Fin.castAdd m j)) • a i) -
          (∑ j : Fin m, partialDeriv j g (fun k : Fin m => z (Fin.natAdd n k)) • b j)‖ := rfl
      _ ≤ ‖∑ i : Fin n, partialDeriv i f (fun j : Fin n => z (Fin.castAdd m j)) • a i‖ +
          ‖∑ j : Fin m, partialDeriv j g (fun k : Fin m => z (Fin.natAdd n k)) • b j‖ :=
            norm_sub_le _ _
      _ ≤ |Cf| * ∑ i : Fin n, ‖a i‖ + |Cg| * ∑ j : Fin m, ‖b j‖ := add_le_add hsum_f hsum_g
  have hDT (ω : Ω) : D (fun r => ζ (S r) ω) = Us ω - Vs ω := by
    have h1 : (fun j : Fin n => ζ (S (Fin.castAdd m j)) ω) = (fun j : Fin n => ζ (a j) ω) := by
      funext j
      rw [hS_left j]
    have h2 : (fun k : Fin m => ζ (S (Fin.natAdd n k)) ω) = (fun k : Fin m => ζ (b k) ω) := by
      funext k
      rw [hS_right k]
    simp only [D, Us, Vs, h1, h2]
  have h_each : ∀ q : Fin d, (fun ω => inner ℝ (Us ω - Vs ω) (S q)) =ᵐ[P] 0 := by
    intro q
    let Fq : (Fin d → ℝ) → ℝ := fun z => inner ℝ (D z) (S q)
    have hFq_cont : Continuous Fq := Continuous.inner hD_cont continuous_const
    have hFq_bound : ∃ C : ℝ, ∀ z, ‖Fq z‖ ≤ C := by
      obtain ⟨CD, hCD⟩ := hD_bound
      refine ⟨CD * ‖S q‖, fun z => ?_⟩
      calc
        ‖Fq z‖ = |inner ℝ (D z) (S q)| := Real.norm_eq_abs _
        _ ≤ ‖D z‖ * ‖S q‖ := abs_real_inner_le_norm _ _
        _ ≤ CD * ‖S q‖ := mul_le_mul_of_nonneg_right (hCD z) (norm_nonneg _)
    have hFq_T : ∀ ω, Fq (fun r => ζ (S r) ω) = inner ℝ (Us ω - Vs ω) (S q) := by
      intro ω
      change inner ℝ (D (fun r => ζ (S r) ω)) (S q) = inner ℝ (Us ω - Vs ω) (S q)
      rw [hDT ω]
    exact ae_inner_sub_eq_zero_of_continuous hζ hU_smooth hV_smooth hξη S Fq hFq_cont hFq_bound hFq_T
  have h_all : ∀ᵐ ω ∂P, ∀ q : Fin d, inner ℝ (Us ω - Vs ω) (S q) = 0 :=
    ae_all_iff.2 h_each
  have hgoal : Us =ᵐ[P] Vs := by
    filter_upwards [h_all] with ω hω
    have hsum_a : ∑ i : Fin n, partialDeriv i f (fun j => ζ (a j) ω) *
        inner ℝ (Us ω - Vs ω) (a i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi := hω (Fin.castAdd m i)
      rw [hS_left i] at hi
      rw [hi, mul_zero]
    have hsum_b : ∑ j : Fin m, partialDeriv j g (fun k => ζ (b k) ω) *
        inner ℝ (Us ω - Vs ω) (b j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hj := hω (Fin.natAdd n j)
      rw [hS_right j] at hj
      rw [hj, mul_zero]
    have hinner_zero : inner ℝ (Us ω - Vs ω) (Us ω - Vs ω) = 0 := by
      calc
        inner ℝ (Us ω - Vs ω) (Us ω - Vs ω)
            = inner ℝ (Us ω - Vs ω)
                (∑ i : Fin n, partialDeriv i f (fun j => ζ (a j) ω) • a i) -
              inner ℝ (Us ω - Vs ω)
                (∑ j : Fin m, partialDeriv j g (fun k => ζ (b k) ω) • b j) := by
              simp only [Us, Vs]
              rw [inner_sub_right]
        _ = (∑ i : Fin n, partialDeriv i f (fun j => ζ (a j) ω) *
                inner ℝ (Us ω - Vs ω) (a i)) -
              (∑ j : Fin m, partialDeriv j g (fun k => ζ (b k) ω) *
                inner ℝ (Us ω - Vs ω) (b j)) := by
              rw [inner_sum, inner_sum]
              congr 1
              · apply Finset.sum_congr rfl
                intro i _
                rw [inner_smul_right]
              · apply Finset.sum_congr rfl
                intro j _
                rw [inner_smul_right]
        _ = 0 := by rw [hsum_a, hsum_b, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner_zero)
  rw [hU_eq, hV_eq]
  exact hgoal

end
end Kallenberg.Internal.MalliavinCalculus
