/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.Feller.LevyOperatorChecks
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Feller processes: smooth cutoffs and the operator of a Lévy triple

Let `f` be a smooth function on `ℝᵈ` which tends to `0` at infinity with all its derivatives, and
let `χ` be a smooth function with compact support, equal to `1` near the unit ball. The functions
`χ(x / n) f(x)` converge uniformly to `f`, with their derivatives of order at most `2`, and their
images by the operator of a Lévy triple converge uniformly to the image of `f`. These lemmas are
shared by the proofs of [kallenberg2021], Theorem 17.10 (ii) and (iii). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ZeroAtInfty ContDiff

namespace Kallenberg.Internal.Feller

variable {d : ℕ}

/-! ### Bounds and linearity -/

/-- On `ℝᵈ`, a function in `C₀^∞` has bounded iterated derivatives of every order. -/
theorem bounded_iteratedFDeriv_of_mem_smoothSubmodule {f : C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hf : f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  let g : C₀(EuclideanSpace ℝ (Fin d),
      ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin d)) ℝ) :=
    ⟨⟨iteratedFDeriv ℝ k f, hf.1.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_lt_top k).le)
      |>.continuous_iteratedFDeriv'⟩, hf.2 k⟩
  exact ⟨‖g‖, fun x ↦ g.toBCF.norm_coe_le_norm x⟩

/-- On `ℝᵈ`, a smooth function with compact support has bounded iterated derivatives of every order.
-/
theorem bounded_iteratedFDeriv_of_hasCompactSupport {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport f) (k : ℕ) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  have hc : Continuous (fun x ↦ ‖iteratedFDeriv ℝ k f x‖) :=
    hf.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_lt_top k).le) |>.continuous_iteratedFDeriv'.norm
  have hcs : HasCompactSupport (fun x ↦ ‖iteratedFDeriv ℝ k f x‖) :=
    (hcomp.iteratedFDeriv k).norm
  obtain ⟨x₀, hx₀⟩ := hc.exists_forall_ge_of_hasCompactSupport hcs
  exact ⟨‖iteratedFDeriv ℝ k f x₀‖, hx₀⟩

/-- A global bound for the Lévy operator in terms of uniform bounds on a function and its
first two derivatives. This is the estimate used to pass from compactly supported smooth
functions to general smooth functions vanishing at infinity. -/
theorem abs_levyOperator_le (T : LevyTriple d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {C₀ C₁ C₂ : ℝ} (hf : ContDiff ℝ 2 f) (hC₀ : ∀ x, |f x| ≤ C₀)
    (hC₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) (hC₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    |T.levyOperator f x| ≤
      (1 / 2) * (∑ i, ∑ j, |T.cov i j|) * C₂ + C₁ * ‖T.drift‖ +
        max (C₂ / 2) (2 * C₀) * ∫ y, min (‖y‖ ^ 2) 1 ∂T.levy := by
  let D : Set (EuclideanSpace ℝ (Fin d)) := {y | ‖y‖ ≤ 1}
  let C : ℝ := max (C₂ / 2) (2 * C₀)
  have hsecond : ∀ i j, ‖iteratedFDeriv ℝ 2 f x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖ ≤ C₂ := by
    intro i j
    calc
      _ ≤ ‖iteratedFDeriv ℝ 2 f x‖ *
          ∏ k, ‖(![EuclideanSpace.single i 1, EuclideanSpace.single j 1] : Fin 2 → _) k‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 f x‖ := by simp
      _ ≤ C₂ := hC₂ x
  have hquad : ‖(1 / 2 : ℝ) * ∑ i, ∑ j, T.cov i j * iteratedFDeriv ℝ 2 f x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖ ≤
      (1 / 2) * (∑ i, ∑ j, |T.cov i j|) * C₂ := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      (1 / 2 : ℝ) * ‖∑ i, ∑ j, T.cov i j * iteratedFDeriv ℝ 2 f x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖
          ≤ (1 / 2) * ∑ i, ∑ j, |T.cov i j| * C₂ := by
        gcongr
        calc
          _ ≤ ∑ i, ‖∑ j, T.cov i j * iteratedFDeriv ℝ 2 f x
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖ := norm_sum_le _ _
          _ ≤ ∑ i, ∑ j, ‖T.cov i j * iteratedFDeriv ℝ 2 f x
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖ := by
            gcongr with i
            exact norm_sum_le _ _
          _ = ∑ i, ∑ j, |T.cov i j| * ‖iteratedFDeriv ℝ 2 f x
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖ := by
            simp only [norm_mul, Real.norm_eq_abs]
          _ ≤ ∑ i, ∑ j, |T.cov i j| * C₂ := by
            exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hsecond i j) (abs_nonneg _)
      _ = (1 / 2) * (∑ i, ∑ j, |T.cov i j|) * C₂ := by
        simp only [← Finset.sum_mul]
        ring
  have hdrift : ‖fderiv ℝ f x T.drift‖ ≤ C₁ * ‖T.drift‖ := by
    calc
      _ ≤ ‖fderiv ℝ f x‖ * ‖T.drift‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₁ * ‖T.drift‖ := mul_le_mul_of_nonneg_right (hC₁ x) (norm_nonneg _)
  have hInt : Integrable (fun y ↦ f (x + y) - f x - D.indicator (fun y ↦ fderiv ℝ f x y) y)
      T.levy := integrable_levyOperator T hf ⟨C₀, hC₀⟩ x
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ C * min (‖y‖ ^ 2) 1) T.levy :=
    (Kallenberg.Internal.InfinitelyDivisible.integrable_min_norm_sq_one T.isLevyMeasure).const_mul C
  have hint : ‖∫ y, (f (x + y) - f x - D.indicator (fun y ↦ fderiv ℝ f x y) y) ∂T.levy‖ ≤
      C * ∫ y, min (‖y‖ ^ 2) 1 ∂T.levy := by
    calc
      _ ≤ ∫ y, ‖f (x + y) - f x - D.indicator (fun y ↦ fderiv ℝ f x y) y‖ ∂T.levy :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y, C * min (‖y‖ ^ 2) 1 ∂T.levy := by
        apply integral_mono hInt.norm hdom
        intro y
        exact norm_levyIntegrand_le hf hC₀ (fun z _ ↦ hC₂ z) y
      _ = C * ∫ y, min (‖y‖ ^ 2) 1 ∂T.levy := integral_const_mul _ _
  dsimp only [D] at hInt hdom hint
  rw [← Real.norm_eq_abs]
  unfold LevyTriple.levyOperator
  calc
    _ ≤ ‖(1 / 2 : ℝ) * ∑ i, ∑ j, T.cov i j * iteratedFDeriv ℝ 2 f x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖ + ‖fderiv ℝ f x T.drift‖ +
        ‖∫ y, (f (x + y) - f x - D.indicator (fun y ↦ fderiv ℝ f x y) y) ∂T.levy‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hquad hdrift) hint

/-- The operator of a Lévy triple maps the difference of two bounded functions of class `C²` to the
difference of their images. -/
theorem levyOperator_sub (T : LevyTriple d)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) :
    T.levyOperator (f - g) x = T.levyOperator f x - T.levyOperator g x := by
  have hfi := integrable_levyOperator T hf hfb x
  have hgi := integrable_levyOperator T hg hgb x
  have hpoint : (fun y ↦ (f - g) (x + y) - (f - g) x -
      {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ (f - g) x y) y) =
      fun y ↦ (f (x + y) - f x - {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ f x y) y) -
        (g (x + y) - g x - {y | ‖y‖ ≤ 1}.indicator (fun y ↦ fderiv ℝ g x y) y) := by
    funext y
    rw [fderiv_sub (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)]
    by_cases hy : ‖y‖ ≤ 1
    · have hm : y ∈ {y : EuclideanSpace ℝ (Fin d) | ‖y‖ ≤ 1} := hy
      simp only [Pi.sub_apply, sub_apply, Set.indicator_of_mem hm]
      ring
    · have hn : y ∉ {y : EuclideanSpace ℝ (Fin d) | ‖y‖ ≤ 1} := hy
      simp only [Pi.sub_apply, sub_apply, Set.indicator_of_notMem hn]
      ring
  unfold LevyTriple.levyOperator
  rw [hpoint, integral_sub hfi hgi]
  simp only [iteratedFDeriv_sub_apply hf.contDiffAt hg.contDiffAt]
  rw [fderiv_sub (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)]
  simp only [sub_apply]
  simp [mul_sub]
  ring

/-! ### Convergence of the cutoffs -/

section Cutoff

variable {f : C₀(EuclideanSpace ℝ (Fin d), ℝ)} {χ : EuclideanSpace ℝ (Fin d) → ℝ} {V : Set (EuclideanSpace ℝ (Fin d))}

/-- The derivatives of order `k ≤ 2` of the cutoffs `χ(x / n) f(x)` converge uniformly to those of
`f ∈ C₀^∞`. -/
theorem tendstoUniformly_iteratedFDeriv_cutoff
    (hf : f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d))) (hχ : ContDiff ℝ ∞ χ)
    (hcomp : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hV : IsOpen V)
    (hball : Metric.closedBall 0 1 ⊆ V) (hχV : ∀ x ∈ V, χ x = 1) {k : ℕ} (hk : k ≤ 2) :
    TendstoUniformly (fun n : ℕ ↦ fun x ↦ iteratedFDeriv ℝ k
      (fun y ↦ χ (((n : ℝ) + 1)⁻¹ • y) * f y) x) (iteratedFDeriv ℝ k f) atTop := by
  obtain ⟨C₀, hC₀⟩ := bounded_iteratedFDeriv_of_mem_smoothSubmodule hf 0
  obtain ⟨C₁, hC₁⟩ := bounded_iteratedFDeriv_of_mem_smoothSubmodule hf 1
  obtain ⟨C₂, hC₂⟩ := bounded_iteratedFDeriv_of_mem_smoothSubmodule hf 2
  obtain ⟨D₀, hD₀⟩ := bounded_iteratedFDeriv_of_hasCompactSupport hχ hcomp 0
  obtain ⟨D₁, hD₁⟩ := bounded_iteratedFDeriv_of_hasCompactSupport hχ hcomp 1
  obtain ⟨D₂, hD₂⟩ := bounded_iteratedFDeriv_of_hasCompactSupport hχ hcomp 2
  let C : ℝ := C₀ + C₁ + C₂
  let D : ℝ := D₀ + D₁ + D₂
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have hD₀0 : 0 ≤ D₀ := (norm_nonneg _).trans (hD₀ 0)
  have hD₁0 : 0 ≤ D₁ := (norm_nonneg _).trans (hD₁ 0)
  have hD₂0 : 0 ≤ D₂ := (norm_nonneg _).trans (hD₂ 0)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hFbound : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    intro j hj x
    interval_cases j
    · exact (hC₀ x).trans (by dsimp [C]; linarith)
    · exact (hC₁ x).trans (by dsimp [C]; linarith)
    · exact (hC₂ x).trans (by dsimp [C]; linarith)
  have hGbound : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ D := by
    intro j hj x
    interval_cases j
    · exact (hD₀ x).trans (by dsimp [D]; linarith)
    · exact (hD₁ x).trans (by dsimp [D]; linarith)
    · exact (hD₂ x).trans (by dsimp [D]; linarith)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let δ : ℝ := ε / 18
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have htail (j : ℕ) : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)),
      dist (iteratedFDeriv ℝ j f x) 0 < δ :=
    Metric.tendsto_nhds.mp (hf.2 j) δ hδ
  obtain ⟨K₀, hK₀, hK₀sub⟩ := mem_cocompact.mp (htail 0)
  obtain ⟨K₁, hK₁, hK₁sub⟩ := mem_cocompact.mp (htail 1)
  obtain ⟨K₂, hK₂, hK₂sub⟩ := mem_cocompact.mp (htail 2)
  let K : Set (EuclideanSpace ℝ (Fin d)) := K₀ ∪ K₁ ∪ K₂
  have hK : IsCompact K := by
    dsimp [K]
    exact (hK₀.union hK₁).union hK₂
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))).mp
    hK.isBounded
  obtain ⟨N, hN⟩ := exists_nat_gt (max R ((D * C) / δ))
  filter_upwards [eventually_atTop.2 ⟨N, fun n hn ↦ hn⟩] with n hn
  intro x
  have hnpos : 0 < (n : ℝ) + 1 := by positivity
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hSn : ((n : ℝ) + 1)⁻¹ * D * C < δ := by
    have hle : (N : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hlt : (D * C) / δ < (n : ℝ) + 1 := by
      apply lt_of_le_of_lt (le_max_right R ((D * C) / δ))
      exact lt_of_lt_of_le hN hle
    have hmul := (div_lt_iff₀ hδ).mp hlt
    rw [show (((n : ℝ) + 1)⁻¹ * D * C) = (D * C) / ((n : ℝ) + 1) by ring,
      div_lt_iff₀ hnpos]
    nlinarith
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ (((n : ℝ) + 1)⁻¹ • y) - 1
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ (((n : ℝ) + 1)⁻¹ • y) * f y
  have hscale : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ (((n : ℝ) + 1)⁻¹ • y)) := by
    fun_prop
  have hG : ContDiff ℝ ∞ G := (hχ.comp hscale).sub contDiff_const
  have hF : ContDiff ℝ ∞ F := (hχ.comp hscale).mul hf.1
  have hFG : F - f = G * (f : EuclideanSpace ℝ (Fin d) → ℝ) := by
    funext y
    dsimp [F, G]
    ring
  rw [dist_comm, dist_eq_norm, ← iteratedFDeriv_sub_apply
    (hF.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_lt_top k).le)).contDiffAt
    (hf.1.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_lt_top k).le)).contDiffAt, hFG]
  by_cases hx : ‖x‖ < (n : ℝ) + 1
  · have hscaled : ‖(((n : ℝ) + 1)⁻¹ • x)‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnpos)]
      simpa only [inv_mul_eq_div] using (div_lt_one hnpos).mpr hx
    have hmem : (((n : ℝ) + 1)⁻¹ • x) ∈ V := by
      apply hball
      simpa [Metric.mem_closedBall, dist_zero_right] using hscaled.le
    have hpre := (continuous_const_smul (((n : ℝ) + 1)⁻¹)).continuousAt.preimage_mem_nhds
      (hV.mem_nhds hmem)
    have hEq : G * (f : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hpre] with y hy
      dsimp [G]
      rw [hχV _ hy]
      simp
    have hz := (hEq.iteratedFDeriv ℝ k).eq_of_nhds
    rw [hz]
    simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact hε
  · have hxK : x ∈ Kᶜ := by
      intro hxK
      have hle : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hxK
      have hnR : R < (n : ℝ) + 1 := by
        have hleN : R ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
        linarith
      exact hx (lt_of_le_of_lt hle hnR)
    have htailK : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j f x‖ < δ := by
      intro j hj
      change x ∈ (K₀ ∪ K₁ ∪ K₂)ᶜ at hxK
      have hx0 : x ∈ K₀ᶜ := fun hx0 ↦ hxK (Or.inl (Or.inl hx0))
      have hx1 : x ∈ K₁ᶜ := fun hx1 ↦ hxK (Or.inl (Or.inr hx1))
      have hx2 : x ∈ K₂ᶜ := fun hx2 ↦ hxK (Or.inr hx2)
      interval_cases j
      · have hh := hK₀sub hx0
        change dist (iteratedFDeriv ℝ 0 f x) 0 < δ at hh
        simpa only [dist_zero_right] using hh
      · have hh := hK₁sub hx1
        change dist (iteratedFDeriv ℝ 1 f x) 0 < δ at hh
        simpa only [dist_zero_right] using hh
      · have hh := hK₂sub hx2
        change dist (iteratedFDeriv ℝ 2 f x) 0 < δ at hh
        simpa only [dist_zero_right] using hh
    have hS0 : 0 ≤ ((n : ℝ) + 1)⁻¹ * D * C := by positivity
    let B : ℝ := 2 * δ + 4 * (((n : ℝ) + 1)⁻¹ * D * C)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i G x‖ * ‖iteratedFDeriv ℝ (k - i) f x‖ ≤ B := by
      intro i hi
      have hchoose : (k.choose i : ℝ) ≤ 4 := by
        have hc := Nat.choose_le_two_pow k i
        have hp : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk
        exact_mod_cast hc.trans hp
      by_cases hi0 : i = 0
      · subst i
        have hval : ‖iteratedFDeriv ℝ 0 G x‖ ≤ 2 := by
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
          dsimp [G]
          have h0 := hχ0 (((n : ℝ) + 1)⁻¹ • x)
          have h1 := hχ1 (((n : ℝ) + 1)⁻¹ • x)
          rw [abs_sub_le_iff]
          constructor <;> linarith
        have hfk : ‖iteratedFDeriv ℝ k f x‖ ≤ δ := (htailK k hk).le
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        have hp := mul_le_mul hval hfk (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
        dsimp [B]
        nlinarith
      · have hform : iteratedFDeriv ℝ i G x =
            (((n : ℝ) + 1)⁻¹) ^ i • iteratedFDeriv ℝ i χ (((n : ℝ) + 1)⁻¹ • x) := by
          change iteratedFDeriv ℝ i ((χ ∘ (fun y ↦ (((n : ℝ) + 1)⁻¹ • y))) - (fun _ ↦ 1)) x = _
          rw [iteratedFDeriv_sub (i := i) ((hχ.comp hscale).of_le (by simp)) contDiff_const]
          change iteratedFDeriv ℝ i (fun z ↦ χ (((n : ℝ) + 1)⁻¹ • z)) x -
            iteratedFDeriv ℝ i (fun _ ↦ 1) x = _
          rw [iteratedFDeriv_comp_const_smul, iteratedFDeriv_const_of_ne hi0]
          simp
          exact hχ.of_le (by simp)
        have hGi : ‖iteratedFDeriv ℝ i G x‖ ≤ ((n : ℝ) + 1)⁻¹ * D := by
          rw [hform, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hnpos.le) i)]
          calc
            _ ≤ (((n : ℝ) + 1)⁻¹) ^ i * D :=
              mul_le_mul_of_nonneg_left
                (hGbound i (Nat.le_of_lt_succ (Finset.mem_range.mp hi) |>.trans hk) _) (by positivity)
            _ ≤ ((n : ℝ) + 1)⁻¹ * D := by
              apply mul_le_mul_of_nonneg_right _ hD
              exact pow_le_of_le_one (inv_nonneg.mpr hnpos.le)
                (inv_le_one_of_one_le₀ (by norm_num)) hi0
        have hfk : ‖iteratedFDeriv ℝ (k - i) f x‖ ≤ C := hFbound (k - i) (by omega) x
        have hmul := mul_le_mul hGi hfk (norm_nonneg _) (by positivity)
        have hterm4 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 4)
        calc
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i G x‖ * ‖iteratedFDeriv ℝ (k - i) f x‖
              ≤ 4 * (‖iteratedFDeriv ℝ i G x‖ * ‖iteratedFDeriv ℝ (k - i) f x‖) :=
            by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right hchoose (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ 4 * ((((n : ℝ) + 1)⁻¹ * D) * C) := hterm4
          _ ≤ B := by dsimp [B]; nlinarith [hS0]
    have hprod := norm_iteratedFDeriv_mul_le (N := (k : WithTop ℕ∞))
      (hG.of_le (by simp)) (hf.1.of_le (by simp)) x le_rfl
    have hsum := Finset.sum_le_card_nsmul (Finset.range (k + 1))
      (fun i ↦ (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i G x‖ * ‖iteratedFDeriv ℝ (k - i) f x‖)
      B hterm
    have hcard : (Finset.range (k + 1)).card ≤ 3 := by simp only [Finset.card_range]; omega
    have hsum3 : (∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i G x‖ * ‖iteratedFDeriv ℝ (k - i) f x‖) ≤
        3 * B := by
      apply hsum.trans
      rw [Finset.card_range]
      simpa only [nsmul_eq_mul, Finset.card_range, Nat.cast_ofNat] using nsmul_le_nsmul_left hB hcard
    calc
      ‖iteratedFDeriv ℝ k (G * (f : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ ≤ _ := hprod
      _ ≤ 3 * B := hsum3
      _ < ε := by
        have hSd := hSn
        dsimp [B, δ] at hSd ⊢
        nlinarith

/-- The cutoffs `χ(x / n) f(x)` converge uniformly to `f ∈ C₀^∞`. -/
theorem tendstoUniformly_cutoff
    (hf : f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d))) (hχ : ContDiff ℝ ∞ χ)
    (hcomp : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hV : IsOpen V)
    (hball : Metric.closedBall 0 1 ⊆ V) (hχV : ∀ x ∈ V, χ x = 1) :
    TendstoUniformly (fun n : ℕ ↦ fun x ↦ χ (((n : ℝ) + 1)⁻¹ • x) * f x) f atTop :=
  (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).isometry.uniformContinuous.comp_tendstoUniformly
    (tendstoUniformly_iteratedFDeriv_cutoff hf hχ hcomp hχ0 hχ1 hV hball hχV (k := 0) (by norm_num))

/-- The images by the operator of a Lévy triple of the cutoffs `χ(x / n) f(x)` converge uniformly to
the image of `f ∈ C₀^∞`. -/
theorem tendstoUniformly_levyOperator_cutoff
    (hf : f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d))) (hχ : ContDiff ℝ ∞ χ)
    (hcomp : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hV : IsOpen V)
    (hball : Metric.closedBall 0 1 ⊆ V) (hχV : ∀ x ∈ V, χ x = 1) (T : LevyTriple d) :
    TendstoUniformly
      (fun n : ℕ => fun x => T.levyOperator (fun y => χ (((n : ℝ) + 1)⁻¹ • y) * f y) x)
      (fun x => T.levyOperator f x) atTop := by
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n y ↦ χ (((n : ℝ) + 1)⁻¹ • y) * f y
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) := (hχ.comp (by fun_prop)).mul hf.1
  have hb : ∃ C, ∀ x, |f x| ≤ C := ⟨‖f‖, norm_apply_le_norm_zeroAtInfty f⟩
  have hgb (n : ℕ) : ∃ C, ∀ x, |g n x| ≤ C := by
    refine ⟨‖f‖, fun x ↦ ?_⟩
    rw [abs_mul, abs_of_nonneg (hχ0 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 _)).trans (norm_apply_le_norm_zeroAtInfty f x)
  have hlinear (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
      T.levyOperator (g n - f) x = T.levyOperator (g n) x - T.levyOperator f x :=
    levyOperator_sub T ((hg_smooth n).of_le (by simp)) (hf.1.of_le (by simp)) (hgb n) hb x
  change TendstoUniformly (fun n x ↦ T.levyOperator (g n) x) (fun x ↦ T.levyOperator f x) atTop
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let K : ℝ := (1 / 2) * (∑ i, ∑ j, |T.cov i j|) + ‖T.drift‖ +
    2 * ∫ y, min (‖y‖ ^ 2) 1 ∂T.levy
  have hK : 0 ≤ K := by
    have hJ : 0 ≤ ∫ y, min (‖y‖ ^ 2) 1 ∂T.levy :=
      integral_nonneg fun y ↦ le_min (sq_nonneg _) zero_le_one
    have hA : 0 ≤ ∑ i, ∑ j, |T.cov i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [K]
    positivity
  have hε' : 0 < ε / (K + 1) := by positivity
  filter_upwards [(Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_cutoff hf hχ hcomp hχ0 hχ1 hV hball hχV)) (ε / (K + 1)) hε',
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_iteratedFDeriv_cutoff hf hχ hcomp hχ0 hχ1 hV hball hχV
      (k := 1) (by norm_num))) (ε / (K + 1)) hε',
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_iteratedFDeriv_cutoff hf hχ hcomp hχ0 hχ1 hV hball hχV
      (k := 2) (by norm_num))) (ε / (K + 1)) hε'] with n h0 h1 h2
  intro x
  have h0' : ∀ z, |g n z - f z| ≤ ε / (K + 1) := by
    intro z
    simpa only [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using (h0 z).le
  have h1' : ∀ z, ‖fderiv ℝ (g n - (f : EuclideanSpace ℝ (Fin d) → ℝ)) z‖ ≤ ε / (K + 1) := by
    intro z
    have hz := h1 z
    rw [dist_eq_norm, norm_sub_rev] at hz
    have hd := iteratedFDeriv_sub_apply (i := 1) (x := z)
      ((hg_smooth n).of_le (by simp)).contDiffAt (hf.1.of_le (by simp)).contDiffAt
    rw [← norm_iteratedFDeriv_one, hd]
    exact hz.le
  have h2' : ∀ z, ‖iteratedFDeriv ℝ 2 (g n - (f : EuclideanSpace ℝ (Fin d) → ℝ)) z‖ ≤ ε / (K + 1) := by
    intro z
    have hz := h2 z
    rw [dist_eq_norm, norm_sub_rev] at hz
    rw [iteratedFDeriv_sub_apply (i := 2) (x := z)
      ((hg_smooth n).of_le (by simp)).contDiffAt (hf.1.of_le (by simp)).contDiffAt]
    exact hz.le
  have hbound := abs_levyOperator_le T ((hg_smooth n).of_le (by simp) |>.sub
    (hf.1.of_le (by simp))) h0' h1' h2' x
  have hmax : max ((ε / (K + 1)) / 2) (2 * (ε / (K + 1))) = 2 * (ε / (K + 1)) := by
    rw [max_eq_right]
    nlinarith [hε']
  rw [hmax] at hbound
  rw [dist_eq_norm, norm_sub_rev, ← hlinear n x]
  calc
    |T.levyOperator (g n - f) x| ≤ _ := hbound
    _ = K * (ε / (K + 1)) := by dsimp [K]; ring
    _ < ε := by
      have hpos : 0 < K + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith [hε]

end Cutoff

end Kallenberg.Internal.Feller
