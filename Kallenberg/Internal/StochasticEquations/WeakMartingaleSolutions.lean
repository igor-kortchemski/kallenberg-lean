/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
public import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
public import Kallenberg.Internal.Feller.SmoothCompactSupport
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticCalculus.LocalMartingales
public import Kallenberg.BrownianCalculus.Representation

/-! # Weak solutions are the solutions of the local martingale problem

Used for the statements of `Kallenberg.StochasticEquations.MartingaleProblems`.

The processes `M^g` of the local martingale problem are used for all smooth functions `g`, not only
for those with compact support. For the coordinates `g(x) = x_i` they are the martingale parts `M^i`
of the canonical process, and for the products `g(x) = x_i x_j` they give the covariations
`[M^i, M^j]`. Both are obtained from a countable family of cutoff functions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.StochasticEquations

/-! ### The cutoff functions -/

section Cutoff

variable {d : ℕ}

/-- A smooth function with compact support, with values in `[0, 1]`, that is equal to `1` near every
point of the closed ball of radius `n`. -/
noncomputable def ballCutoff (d n : ℕ) : smoothCompactSupport (Fin d → ℝ) :=
  (Kallenberg.Internal.Feller.exists_smoothCompactSupport_ball_cutoff (E := Fin d → ℝ) (n + 1)).choose

/-- The function `ballCutoff d n` is equal to `1` near every point of the closed ball of radius `n`.
-/
theorem ballCutoff_eventuallyEq {n : ℕ} {x : Fin d → ℝ} (hx : ‖x‖ ≤ n) : (ballCutoff d n).1 =ᶠ[𝓝 x] 1 :=
  (Kallenberg.Internal.Feller.exists_smoothCompactSupport_ball_cutoff (E := Fin d → ℝ) (n + 1)).choose_spec.2.2 x
    (hx.trans_lt (by push_cast; linarith))

/-- The product of a smooth function `g` with the cutoff function `ballCutoff d n`. -/
noncomputable def cutoffMul (n : ℕ) (g : (Fin d → ℝ) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) : C₀(Fin d → ℝ, ℝ) :=
  (Kallenberg.Internal.Feller.mulSmooth (ballCutoff d n) g hg).1

/-- The function `cutoffMul n g` is smooth with compact support. -/
theorem cutoffMul_mem (n : ℕ) {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) : cutoffMul n g hg ∈ smoothCompactSupport (Fin d → ℝ) :=
  (Kallenberg.Internal.Feller.mulSmooth (ballCutoff d n) g hg).2

/-- The function `cutoffMul n g` is equal to `g` near every point of the closed ball of radius `n`.
-/
theorem cutoffMul_eventuallyEq {n : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {x : Fin d → ℝ} (hx : ‖x‖ ≤ n) :
    ⇑(cutoffMul n g hg) =ᶠ[𝓝 x] g := by
  filter_upwards [ballCutoff_eventuallyEq hx] with y hy
  change (ballCutoff d n).1 y * g y = g y
  rw [hy, Pi.one_apply, one_mul]

/-- The coordinates are smooth. -/
theorem contDiff_coordinate (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin d → ℝ ↦ x i :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff

/-- The products of two coordinates are smooth. -/
theorem contDiff_coordinate_mul (i j : Fin d) : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin d → ℝ ↦ x i * x j :=
  (contDiff_coordinate i).mul (contDiff_coordinate j)

variable (d) in
/-- The countable family of the cutoffs `χ_n x_i` and `χ_n x_i x_j` of the coordinates and of their
products, where `χ_n` is smooth with compact support and equal to `1` near the ball of radius `n`.
It is enough to test the local martingale problem on it, see
`isLocalMartingaleProblemLaw_of_cutoffFamily`. -/
def cutoffFamily : Set C₀(Fin d → ℝ, ℝ) :=
  Set.range (fun p : ℕ × Fin d ↦ cutoffMul p.1 (fun x ↦ x p.2) (contDiff_coordinate p.2)) ∪
    Set.range fun p : ℕ × Fin d × Fin d ↦ cutoffMul p.1 (fun x ↦ x p.2.1 * x p.2.2) (contDiff_coordinate_mul p.2.1 p.2.2)

variable (d) in
/-- The family `cutoffFamily d` is countable. -/
theorem countable_cutoffFamily : (cutoffFamily d).Countable := (Set.countable_range _).union (Set.countable_range _)

variable (d) in
/-- The functions of `cutoffFamily d` are smooth with compact support. -/
theorem cutoffFamily_subset_smoothCompactSupport : cutoffFamily d ⊆ smoothCompactSupport (Fin d → ℝ) := by
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · exact cutoffMul_mem _ _
  · exact cutoffMul_mem _ _

end Cutoff

/-! ### The processes `M^g` for a smooth function `g` -/

section SmoothProcess

variable {d : ℕ} {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- The value `M^f_t` depends only on `f` near the points `x_s`, `s ≤ t`. -/
theorem martingaleProblemProcess_congr {f g : (Fin d → ℝ) → ℝ} {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)} (h : ∀ s ≤ t, f =ᶠ[𝓝 (x s)] g) :
    martingaleProblemProcess a b f t x = martingaleProblemProcess a b g t x := by
  have h1 : ∫ s in Set.Ioc 0 t, secondOrderOperator (a s x) (b s x) f (x s) ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 t, secondOrderOperator (a s x) (b s x) g (x s) ∂lebesgueNNReal :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ secondOrderOperator_congr (h s hs.2) _ _
  rw [martingaleProblemProcess, martingaleProblemProcess, h1, (h t le_rfl).self_of_nhds, (h 0 zero_le).self_of_nhds]

/-- A continuous path is bounded by an integer on `[0, t]`. -/
theorem exists_nat_norm_le (x : C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) : ∃ n : ℕ, ∀ s ≤ t, ‖x s‖ ≤ n := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn x.continuous.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_ge C
  exact ⟨n, fun s hs ↦ (hC s ⟨zero_le, hs⟩).trans hn⟩

/-- On a path where the clock is finite, the integrand `A_s g(x)` is integrable on every `(0, t]`,
for every smooth `g`. -/
theorem integrableOn_secondOrderOperator_of_contDiff (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)} (hx : coefficientClock a b t x < ∞) :
    IntegrableOn (fun s ↦ secondOrderOperator (a s x) (b s x) g (x s)) (Set.Ioc 0 t) lebesgueNNReal := by
  obtain ⟨n, hn⟩ := exists_nat_norm_le x t
  have hmem := cutoffMul_mem n hg
  refine (integrableOn_secondOrderOperator ha hb (contDiff_two_of_mem_smoothCompactSupport hmem) hmem.2 hx).congr_fun
    (fun s hs ↦ ?_) measurableSet_Ioc
  exact secondOrderOperator_congr (cutoffMul_eventuallyEq hg (hn s hs.2)) _ _

/-- On a path where the clock is finite at all times, the process `M^g` is continuous, for every
smooth `g`. -/
theorem continuous_martingaleProblemProcess_of_contDiff (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {x : C(ℝ≥0, Fin d → ℝ)} (hx : ∀ t, coefficientClock a b t x < ∞) :
    Continuous fun t ↦ martingaleProblemProcess a b g t x := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_norm_le x (t + 1)
  have hmem := cutoffMul_mem n hg
  refine (continuous_martingaleProblemProcess ha hb (contDiff_two_of_mem_smoothCompactSupport hmem) hmem.2 hx).continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds (lt_add_one t)] with u hu
  exact martingaleProblemProcess_congr fun s hs ↦ cutoffMul_eventuallyEq hg (hn s (hs.trans (le_of_lt hu)))

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {X : Ω → C(ℝ≥0, Fin d → ℝ)}

/-- If the processes `M^{g_n}` are local martingales for the cutoffs `g_n` of a smooth function `g`,
so is the process `M^g`. -/
theorem isLocalMartingale_martingaleProblemProcess_of_cutoffMul (h𝓕 : 𝓕.IsCompleteFor P) (ha : IsProgressiveFunctional a)
    (hb : IsProgressiveFunctional b) (hX : Adapted 𝓕 fun t ω ↦ X ω t) (hfin : ∀ᵐ ω ∂P, ∀ t, coefficientClock a b t (X ω) < ∞)
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (h : ∀ n, IsLocalMartingale 𝓕 P fun t ω ↦ martingaleProblemProcess a b (cutoffMul n g hg) t (X ω)) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ martingaleProblemProcess a b g t (X ω) := by
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ martingaleProblemProcess a b g t (X ω) :=
    hfin.mono fun ω hω ↦ continuous_martingaleProblemProcess_of_contDiff ha hb hg hω
  refine ⟨?_, hc⟩
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ ‖X ω t‖
  have hYc (ω : Ω) : Continuous fun t ↦ Y t ω := (X ω).continuous.norm
  have hY : StronglyAdapted 𝓕 Y := fun t ↦ (hX t).stronglyMeasurable.norm
  have hS := Kallenberg.Internal.StochasticCalculus.isLocalizingSequence_firstLevel (P := P) h𝓕 hY hYc
  refine (Kallenberg.Internal.StochasticCalculus.isLocalMartingale_iff_forall_stoppedProcess h𝓕
    (hc.mono fun ω hω ↦ hω.isRightContinuous) hS).2 fun n ↦ ?_
  have hmem := cutoffMul_mem n hg
  have hcn : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ martingaleProblemProcess a b (cutoffMul n g hg) t (X ω) := hfin.mono fun ω hω ↦
    (continuous_martingaleProblemProcess ha hb (contDiff_two_of_mem_smoothCompactSupport hmem) hmem.2 hω).isRightContinuous
  have h1 := Kallenberg.Internal.StochasticCalculus.isLocalMartingale_stoppedProcess h𝓕 (h n) hcn (hS.isStoppingTime n)
  convert h1 using 1
  funext t ω
  let S : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ Y p.1 p.2}
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, r = (min (t : WithTop ℝ≥0) (S ω)).untopA := ⟨_, rfl⟩
  have hrS : (r : WithTop ℝ≥0) ≤ S ω := by
    rw [hr, Kallenberg.Internal.StochasticCalculus.coe_untopA_min]
    exact min_le_right _ _
  change martingaleProblemProcess a b g (min (t : WithTop ℝ≥0) (S ω)).untopA (X ω) =
    martingaleProblemProcess a b (cutoffMul n g hg) (min (t : WithTop ℝ≥0) (S ω)).untopA (X ω)
  rw [← hr]
  rcases eq_or_ne r 0 with h0 | h0
  · rw [h0, martingaleProblemProcess_zero, martingaleProblemProcess_zero]
  have h0S : ((0 : ℝ≥0) : WithTop ℝ≥0) < S ω := lt_of_lt_of_le (WithTop.coe_lt_coe.2 (pos_iff_ne_zero.2 h0)) hrS
  have hY0 : Y 0 ω ≤ n := (Kallenberg.Internal.StochasticCalculus.lt_of_lt_firstLevel h0S).le
  refine (martingaleProblemProcess_congr fun s hs ↦ cutoffMul_eventuallyEq hg ?_).symm
  exact Kallenberg.Internal.StochasticCalculus.le_of_le_firstLevel (hYc ω) hY0 ((WithTop.coe_le_coe.2 hs).trans hrS)

end SmoothProcess

/-! ### Derivatives of the coordinates and of their products -/

section Coordinates

variable {d : ℕ}

private lemma partialDeriv_coordinate (k i : Fin d) :
    partialDeriv k (fun x : Fin d → ℝ ↦ x i) = fun _ ↦ if k = i then 1 else 0 := by
  funext x
  rw [partialDeriv, (hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
  simp [Pi.single_apply, eq_comm]

private lemma partialDeriv_coordinate_mul (l i j : Fin d) :
    partialDeriv l (fun x : Fin d → ℝ ↦ x i * x j) = fun x ↦ (if l = i then 1 else 0) * x j + (if l = j then 1 else 0) * x i := by
  funext x
  rw [partialDeriv, ((hasFDerivAt_apply (𝕜 := ℝ) i x).fun_mul (hasFDerivAt_apply (𝕜 := ℝ) j x)).fderiv]
  simp [Pi.single_apply, eq_comm]
  ring

private lemma partialDeriv_partialDeriv_coordinate_mul (k l i j : Fin d) :
    partialDeriv k (partialDeriv l fun x : Fin d → ℝ ↦ x i * x j) =
      fun _ ↦ (if l = i then 1 else 0) * (if k = j then 1 else 0) + (if l = j then 1 else 0) * (if k = i then 1 else 0) := by
  funext x
  rw [partialDeriv_coordinate_mul, partialDeriv, (((hasFDerivAt_apply (𝕜 := ℝ) j x).const_mul _).fun_add
    ((hasFDerivAt_apply (𝕜 := ℝ) i x).const_mul _)).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul,
    @eq_comm _ j k, @eq_comm _ i k]

private lemma partialDeriv_partialDeriv_coordinate (k l i : Fin d) :
    partialDeriv k (partialDeriv l fun x : Fin d → ℝ ↦ x i) = fun _ ↦ 0 := by
  funext x
  rw [partialDeriv_coordinate, partialDeriv, (hasFDerivAt_const (𝕜 := ℝ) _ x).fderiv]
  rfl

private lemma sum_sum_mul_partialDeriv_coordinate_mul (c : Fin d → Fin d → ℝ) (i j : Fin d) (x : Fin d → ℝ) :
    ∑ k, ∑ l, c k l * partialDeriv k (partialDeriv l fun x : Fin d → ℝ ↦ x i * x j) x = c j i + c i j := by
  simp [partialDeriv_partialDeriv_coordinate_mul, mul_add, Finset.sum_add_distrib]

end Coordinates

/-! ### The martingale parts of the coordinates -/

section Decomposition

variable {d : ℕ} {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- The process `M^i_t(x) = x^i_t - x^i_0 - ∫_0^t b^i(s, x) ds`. For a solution of the local
martingale problem for `(a, b)` it is the martingale part of the coordinate `x^i`. -/
noncomputable def coordinateMartingale (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) (i : Fin d) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) : ℝ :=
  x t i - x 0 i - ∫ s in Set.Ioc 0 t, b s x i ∂lebesgueNNReal

/-- The process `M^i` is `M^g` for the coordinate `g(x) = x_i`. -/
theorem martingaleProblemProcess_coordinate (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) (i : Fin d) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) :
    martingaleProblemProcess a b (fun y ↦ y i) t x = coordinateMartingale b i t x := by
  simp only [martingaleProblemProcess, coordinateMartingale, secondOrderOperator, partialDeriv_partialDeriv_coordinate]
  simp [partialDeriv_coordinate]

/-- On a path where the clock is finite, the entries of `a` are integrable on `(0, t]`. -/
theorem integrableOn_entry_of_clock (ha : IsProgressiveFunctional a) {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)}
    (hx : coefficientClock a b t x < ∞) (i j : Fin d) : IntegrableOn (fun s ↦ a s x i j) (Set.Ioc 0 t) lebesgueNNReal := by
  refine Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top
    (measurable_path_of_isProgressive (isStronglyProgressive_entry ha i j).isProgressive x) (lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) hx)
  have h1 : ‖a s x i j‖ₑ ≤ ∑ j, ‖a s x i j‖ₑ := Finset.single_le_sum_of_canonicallyOrdered (f := fun j ↦ ‖a s x i j‖ₑ) (Finset.mem_univ j)
  have h2 : ∑ j, ‖a s x i j‖ₑ ≤ ∑ i, ∑ j, ‖a s x i j‖ₑ :=
    Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ ∑ j, ‖a s x i j‖ₑ) (Finset.mem_univ i)
  exact (h1.trans h2).trans le_self_add

/-- On a path where the clock is finite, the coordinates of `b` are integrable on `(0, t]`. -/
theorem integrableOn_coordinate_of_clock (hb : IsProgressiveFunctional b) {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)}
    (hx : coefficientClock a b t x < ∞) (i : Fin d) : IntegrableOn (fun s ↦ b s x i) (Set.Ioc 0 t) lebesgueNNReal := by
  refine Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top
    (measurable_path_of_isProgressive (isStronglyProgressive_coordinate hb i).isProgressive x) (lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) hx)
  exact (Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ ‖b s x i‖ₑ) (Finset.mem_univ i)).trans le_add_self

private lemma integrableOn_continuous_mul {u v : ℝ≥0 → ℝ} (hu : Continuous u) {t : ℝ≥0}
    (hv : IntegrableOn v (Set.Ioc 0 t) lebesgueNNReal) : IntegrableOn (fun s ↦ u s * v s) (Set.Ioc 0 t) lebesgueNNReal := by
  obtain ⟨C, hC⟩ := Kallenberg.Internal.StochasticCalculus.exists_abs_le_of_continuous hu t
  refine Integrable.bdd_mul (c := C) hv hu.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hC s hs.2

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {X : Ω → C(ℝ≥0, Fin d → ℝ)}

/-- The integral `∫_0^t V_s(X) ds` of a real progressive functional is adapted, for an adapted path
`X`. -/
theorem adapted_integral_comp (hX : Adapted 𝓕 fun t ω ↦ X ω t) {V : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ}
    (hV : IsStronglyProgressive (evalFiltration (Fin d → ℝ)) V) :
    Adapted 𝓕 fun t ω ↦ ∫ s in Set.Ioc 0 t, V s (X ω) ∂lebesgueNNReal := fun t ↦
  (((isStronglyProgressive_integral_Ioc hV).stronglyAdapted t).comp_measurable (measurable_evalFiltration_of_adapted hX t)).measurable

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- If the processes `M^i(X)` are continuous local martingales, then
`X^i = (M^i(X) + X^i_0) + ∫ b^i(s, X) ds` is the canonical decomposition. -/
theorem isContinuousSemimartingaleDecomposition_coordinate (h𝓕 : 𝓕.IsCompleteFor P) (hb : IsProgressiveFunctional b)
    (hX : Adapted 𝓕 fun t ω ↦ X ω t) (hbi : ∀ᵐ ω ∂P, ∀ t i, IntegrableOn (fun s ↦ b s (X ω) i) (Set.Ioc 0 t) lebesgueNNReal) {i : Fin d}
    (hM : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ coordinateMartingale b i t (X ω)) :
    IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X ω t i) (fun t ω ↦ coordinateMartingale b i t (X ω) + X ω 0 i)
      fun t ω ↦ ∫ s in Set.Ioc 0 t, b s (X ω) i ∂lebesgueNNReal where
  adapted t := (measurable_pi_apply i).comp (hX t)
  isContinuousLocalMartingale := Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕 hM
    (Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun ω ↦ X ω 0 i) ((measurable_pi_apply i).comp (hX 0))).1
  adapted_variation := adapted_integral_comp hX (isStronglyProgressive_coordinate hb i)
  continuous_variation := hbi.mono fun ω hω ↦ continuous_integral_Ioc fun t ↦ hω t i
  zero_variation := .of_forall fun ω ↦ by simp
  hasLocallyFiniteVariation := hbi.mono fun ω hω ↦ locallyBoundedVariationOn_integral_Ioc fun t ↦ hω t i
  indistinguishable := .of_forall fun ω t ↦ by
    simp only [coordinateMartingale]
    ring

/-- Used for [kallenberg2021], Theorem 32.7; a case of [kallenberg2021], Theorem 18.18, for a
process `X^i = X^i_0 + M^i(X) + ∫ b^i(s, X) ds` and `g` of class `C²`: the canonical decomposition
of `g(X)`. Its part of finite variation is
`∑_i ∫ b^i ∂_i g(X) ds + ½ ∑_{i, j} ∫ ∂²_ij g(X) d[M^i, M^j]`. -/
theorem exists_isContinuousSemimartingaleDecomposition_comp (h𝓕 : 𝓕.IsCompleteFor P) (hb : IsProgressiveFunctional b)
    (hX : Adapted 𝓕 fun t ω ↦ X ω t) (hbi : ∀ᵐ ω ∂P, ∀ t i, IntegrableOn (fun s ↦ b s (X ω) i) (Set.Ioc 0 t) lebesgueNNReal)
    (hM : ∀ i, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ coordinateMartingale b i t (X ω)) {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ coordinateMartingale b i t (X ω)) (fun t ω ↦ coordinateMartingale b j t (X ω)) (C i j))
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) :
    ∃ N A : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ g (X ω t)) N A ∧ (∀ᵐ ω ∂P, N 0 ω = g (X ω 0)) ∧
      ∀ᵐ ω ∂P, ∀ t, A t ω = ∑ i, ∫ s in Set.Ioc 0 t, partialDeriv i g (X ω s) * b s (X ω) i ∂lebesgueNNReal +
        1 / 2 * ∑ i, ∑ j, pathIntegral (fun s ↦ partialDeriv i (partialDeriv j g) (X ω s)) (fun s ↦ C i j s ω) t := by
  have hdec (i : Fin d) := isContinuousSemimartingaleDecomposition_coordinate h𝓕 hb hX hbi (hM i)
  have h0 (i : Fin d) : Measurable[𝓕 0] fun ω ↦ X ω 0 i := (measurable_pi_apply i).comp (hX 0)
  have hC' (i j : Fin d) := Kallenberg.Internal.BrownianCalculus.isCovariation_add_initial h𝓕 (hM i) (hM j) (hC i j) (h0 i) (h0 j)
  have hc (i : Fin d) : Continuous (partialDeriv i g) := (contDiff_partialDeriv_one hg i).continuous
  have hJ (i : Fin d) : ∃ J : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ coordinateMartingale b i t (X ω) + X ω 0 i)
      (fun t ω ↦ partialDeriv i g (X ω t)) J :=
    (Kallenberg.exists_isSemimartingaleIntegral_of_continuous h𝓕
      ⟨_, _, Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self (hdec i).isContinuousLocalMartingale⟩
      fun t ↦ (hc i).measurable.comp (hX t)).2 (.of_forall fun ω ↦ (hc i).comp (X ω).continuous)
  choose J hJ using hJ
  have hD := Kallenberg.isContinuousSemimartingaleDecomposition_comp h𝓕 (X := fun t ω ↦ X ω t) hdec hg hJ hC'
  refine ⟨_, _, hD, ?_, ?_⟩
  · have hJ0 (i : Fin d) := (Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_of_isSemimartingaleIntegral h𝓕
      (hdec i).isContinuousLocalMartingale (hJ i)).2
    filter_upwards [ae_all_iff.2 hJ0] with ω hω
    simp [hω]
  · filter_upwards [hbi] with ω hω t
    simp only [finiteVariationIntegral]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Kallenberg.Internal.BrownianCalculus.pathIntegral_density (fun t ↦ hω t i)
      (integrableOn_continuous_mul ((hc i).comp (X ω).continuous) (hω t i))

private lemma sum_sum_symm_eq (A : Matrix (Fin d) (Fin d) ℝ) {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (y : Fin d → ℝ) :
    ∑ i, ∑ j, partialDeriv i (partialDeriv j g) y * ((A i j + A j i) / 2) = ∑ i, ∑ j, A i j * partialDeriv i (partialDeriv j g) y := by
  have h1 : ∑ i, ∑ j, A j i * partialDeriv i (partialDeriv j g) y = ∑ i, ∑ j, A i j * partialDeriv i (partialDeriv j g) y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Kallenberg.Internal.StochasticCalculus.partialDeriv_spec.2 hg y j i]
  have h2 : ∑ i, ∑ j, partialDeriv i (partialDeriv j g) y * ((A i j + A j i) / 2) =
      (∑ i, ∑ j, A i j * partialDeriv i (partialDeriv j g) y + ∑ i, ∑ j, A j i * partialDeriv i (partialDeriv j g) y) / 2 := by
    simp only [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h2, h1]
  ring

omit [𝓕.IsRightContinuous] in
/-- The integral of `A_s g(X)` in terms of the integrals of the coefficients, with the symmetric
part of the matrix `a`. -/
private lemma integral_secondOrderOperator_eq (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b) {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)} (hx : coefficientClock a b t x < ∞) :
    ∫ s in Set.Ioc 0 t, secondOrderOperator (a s x) (b s x) g (x s) ∂lebesgueNNReal =
      ∑ i, ∫ s in Set.Ioc 0 t, partialDeriv i g (x s) * b s x i ∂lebesgueNNReal + 1 / 2 * ∑ i, ∑ j,
        ∫ s in Set.Ioc 0 t, partialDeriv i (partialDeriv j g) (x s) * ((a s x i j + a s x j i) / 2) ∂lebesgueNNReal := by
  have h1 (i : Fin d) : IntegrableOn (fun s ↦ partialDeriv i g (x s) * b s x i) (Set.Ioc 0 t) lebesgueNNReal :=
    integrableOn_continuous_mul ((contDiff_partialDeriv_one hg i).continuous.comp x.continuous) (integrableOn_coordinate_of_clock hb hx i)
  have h2 (i j : Fin d) : IntegrableOn (fun s ↦ partialDeriv i (partialDeriv j g) (x s) * ((a s x i j + a s x j i) / 2)) (Set.Ioc 0 t)
      lebesgueNNReal :=
    integrableOn_continuous_mul ((continuous_partialDeriv_two hg i j).comp x.continuous)
      (((integrableOn_entry_of_clock ha hx i j).add (integrableOn_entry_of_clock ha hx j i)).div_const 2)
  have h3 : IntegrableOn (fun s ↦ ∑ i, partialDeriv i g (x s) * b s x i) (Set.Ioc 0 t) lebesgueNNReal :=
    integrable_finsetSum _ fun i _ ↦ h1 i
  have h4 (i : Fin d) : IntegrableOn (fun s ↦ ∑ j, partialDeriv i (partialDeriv j g) (x s) * ((a s x i j + a s x j i) / 2)) (Set.Ioc 0 t)
      lebesgueNNReal := integrable_finsetSum _ fun j _ ↦ h2 i j
  have h5 : IntegrableOn (fun s ↦ ∑ i, ∑ j, partialDeriv i (partialDeriv j g) (x s) * ((a s x i j + a s x j i) / 2)) (Set.Ioc 0 t)
      lebesgueNNReal := integrable_finsetSum _ fun i _ ↦ h4 i
  have h6 (s : ℝ≥0) : secondOrderOperator (a s x) (b s x) g (x s) = ∑ i, partialDeriv i g (x s) * b s x i +
      1 / 2 * ∑ i, ∑ j, partialDeriv i (partialDeriv j g) (x s) * ((a s x i j + a s x j i) / 2) := by
    rw [sum_sum_symm_eq _ hg, secondOrderOperator, add_comm]
    simp only [mul_comm]
  simp only [h6]
  rw [integral_add h3 (h5.const_mul _), integral_const_mul, integral_finsetSum _ fun i _ ↦ h1 i, integral_finsetSum _ fun i _ ↦ h4 i]
  simp only [integral_finsetSum _ fun j _ ↦ h2 _ j]

/-- Step for [kallenberg2021], Theorem 32.7, the use of Itô's formula: if the processes `M^i(X)` are
continuous local martingales with `[M^i, M^j] = ∫ ½ (a_ij + a_ji)(s, X) ds`, then `M^g(X)` is a
continuous local martingale for every `g` of class `C²`. -/
theorem isContinuousLocalMartingale_martingaleProblemProcess (h𝓕 : 𝓕.IsCompleteFor P) (ha : IsProgressiveFunctional a)
    (hb : IsProgressiveFunctional b) (hX : Adapted 𝓕 fun t ω ↦ X ω t) (hfin : ∀ᵐ ω ∂P, ∀ t, coefficientClock a b t (X ω) < ∞)
    (hM : ∀ i, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ coordinateMartingale b i t (X ω))
    (hC : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ coordinateMartingale b i t (X ω)) (fun t ω ↦ coordinateMartingale b j t (X ω))
      fun t ω ↦ ∫ s in Set.Ioc 0 t, (a s (X ω) i j + a s (X ω) j i) / 2 ∂lebesgueNNReal)
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ martingaleProblemProcess a b g t (X ω) := by
  obtain ⟨N, A, hD, hN0, hA⟩ := exists_isContinuousSemimartingaleDecomposition_comp h𝓕 hb hX
    (hfin.mono fun ω hω t i ↦ integrableOn_coordinate_of_clock hb (hω t) i) hM hC hg
  refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕
    (Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub_initial hD.isContinuousLocalMartingale) ?_
  filter_upwards [hN0, hA, hfin, hD.indistinguishable] with ω h1 h2 h3 h4 t
  rw [martingaleProblemProcess, integral_secondOrderOperator_eq ha hb hg (h3 t), h4 t, h1, h2 t]
  have h5 (i j : Fin d) : pathIntegral (fun s ↦ partialDeriv i (partialDeriv j g) (X ω s))
      (fun s ↦ ∫ r in Set.Ioc 0 s, (a r (X ω) i j + a r (X ω) j i) / 2 ∂lebesgueNNReal) t =
        ∫ s in Set.Ioc 0 t, partialDeriv i (partialDeriv j g) (X ω s) * ((a s (X ω) i j + a s (X ω) j i) / 2) ∂lebesgueNNReal := by
    have h6 (t : ℝ≥0) : IntegrableOn (fun s ↦ (a s (X ω) i j + a s (X ω) j i) / 2) (Set.Ioc 0 t) lebesgueNNReal :=
      ((integrableOn_entry_of_clock ha (h3 t) i j).add (integrableOn_entry_of_clock ha (h3 t) j i)).div_const 2
    exact Kallenberg.Internal.BrownianCalculus.pathIntegral_density h6
      (integrableOn_continuous_mul ((continuous_partialDeriv_two hg i j).comp (X ω).continuous) (h6 t))
  simp only [h5]
  ring

/-- Step for [kallenberg2021], Theorem 32.7, the covariations: if `M^g(X)` is a continuous local
martingale for the coordinates `g(x) = x_i` and for their products `g(x) = x_i x_j`, then
`[M^i, M^j] = ∫ ½ (a_ij + a_ji)(s, X) ds`. The matrix `a` need not be symmetric. -/
theorem isCovariation_coordinateMartingale (h𝓕 : 𝓕.IsCompleteFor P) (ha : IsProgressiveFunctional a)
    (hb : IsProgressiveFunctional b) (hX : Adapted 𝓕 fun t ω ↦ X ω t) (hfin : ∀ᵐ ω ∂P, ∀ t, coefficientClock a b t (X ω) < ∞)
    (hM : ∀ i, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ coordinateMartingale b i t (X ω)) (i j : Fin d)
    (hN : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ martingaleProblemProcess a b (fun y ↦ y i * y j) t (X ω)) :
    IsCovariation 𝓕 P (fun t ω ↦ coordinateMartingale b i t (X ω)) (fun t ω ↦ coordinateMartingale b j t (X ω))
      fun t ω ↦ ∫ s in Set.Ioc 0 t, (a s (X ω) i j + a s (X ω) j i) / 2 ∂lebesgueNNReal := by
  let M : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω ↦ coordinateMartingale b i t (X ω)
  let g : (Fin d → ℝ) → ℝ := fun y ↦ y i * y j
  have hg : ContDiff ℝ 2 g := contDiff_infty.1 (contDiff_coordinate_mul i j) 2
  have hC (k l : Fin d) := (Kallenberg.isCovariation_covariation h𝓕 (hM k) (hM l)).1
  have hsymm := (Kallenberg.covariation_properties h𝓕 (hM i) (hM i) (hM j)).1
  obtain ⟨N, A, hD, -, hA⟩ := exists_isContinuousSemimartingaleDecomposition_comp h𝓕 hb hX
    (hfin.mono fun ω hω t i ↦ integrableOn_coordinate_of_clock hb (hω t) i) hM hC hg
  -- the second decomposition of `X^i X^j`
  have h0 : Measurable[𝓕 0] fun ω ↦ g (X ω 0) := hg.continuous.measurable.comp (hX 0)
  have hop : Adapted 𝓕 fun t ω ↦ ∫ s in Set.Ioc 0 t, secondOrderOperator (a s (X ω)) (b s (X ω)) g (X ω s) ∂lebesgueNNReal :=
    adapted_integral_comp hX (isStronglyProgressive_secondOrderOperator ha hb hg)
  have hopi : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ secondOrderOperator (a s (X ω)) (b s (X ω)) g (X ω s)) (Set.Ioc 0 t) lebesgueNNReal :=
    hfin.mono fun ω hω t ↦ integrableOn_secondOrderOperator_of_contDiff ha hb (contDiff_coordinate_mul i j) (hω t)
  have hD' : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ g (X ω t))
      (fun t ω ↦ martingaleProblemProcess a b g t (X ω) + g (X ω 0))
      fun t ω ↦ ∫ s in Set.Ioc 0 t, secondOrderOperator (a s (X ω)) (b s (X ω)) g (X ω s) ∂lebesgueNNReal :=
    { adapted := fun t ↦ hg.continuous.measurable.comp (hX t)
      isContinuousLocalMartingale := Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕 hN
        (Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun ω ↦ g (X ω 0)) h0).1
      adapted_variation := hop
      continuous_variation := hopi.mono fun ω hω ↦ continuous_integral_Ioc hω
      zero_variation := .of_forall fun ω ↦ by simp
      hasLocallyFiniteVariation := hopi.mono fun ω hω ↦ locallyBoundedVariationOn_integral_Ioc hω
      indistinguishable := .of_forall fun ω t ↦ by
        simp only [martingaleProblemProcess]
        ring }
  have huniq := (Kallenberg.isContinuousSemimartingaleDecomposition_unique h𝓕 hD hD').2
  refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 (hC i j) (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_
  filter_upwards [huniq, hA, hfin, hsymm, ae_all_iff.2 fun k ↦ ae_all_iff.2 fun l ↦ (hC k l).continuous,
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun l ↦ (hC k l).zero, ae_all_iff.2 fun k ↦ ae_all_iff.2 fun l ↦ (hC k l).hasLocallyFiniteVariation]
    with ω h1 h2 h3 h4 h5 h6 h7 t
  have h8 (k l : Fin d) : pathIntegral (fun s ↦ partialDeriv k (partialDeriv l g) (X ω s)) (fun s ↦ covariation 𝓕 P (M k) (M l) s ω) t =
      covariation 𝓕 P (M k) (M l) t ω * partialDeriv k (partialDeriv l g) (X ω t) := by
    have h9 : (fun s ↦ partialDeriv k (partialDeriv l g) (X ω s)) = fun _ ↦ partialDeriv k (partialDeriv l g) (X ω t) * 1 := by
      funext s
      simp only [g, partialDeriv_partialDeriv_coordinate_mul, mul_one]
    rw [h9, Kallenberg.Internal.StochasticCalculus.pathIntegral_const_mul,
      Kallenberg.Internal.Semimartingales.pathIntegral_one (h7 k l) (h5 k l).isRightContinuous, h6 k l, sub_zero, mul_comm]
  have h10 := (h2 t).symm.trans ((h1 t).trans (integral_secondOrderOperator_eq ha hb hg (h3 t)))
  have h11 (k l : Fin d) : ∫ s in Set.Ioc 0 t, partialDeriv k (partialDeriv l g) (X ω s) * ((a s (X ω) k l + a s (X ω) l k) / 2) ∂lebesgueNNReal =
      (∫ s in Set.Ioc 0 t, (a s (X ω) k l + a s (X ω) l k) / 2 ∂lebesgueNNReal) * partialDeriv k (partialDeriv l g) (X ω t) := by
    simp only [g, partialDeriv_partialDeriv_coordinate_mul, integral_const_mul]
    ring
  have h12 := add_left_cancel h10
  simp only [M] at h8
  simp only [h8, h11, g] at h12
  rw [sum_sum_mul_partialDeriv_coordinate_mul (fun k l ↦ covariation 𝓕 P (M k) (M l) t ω),
    sum_sum_mul_partialDeriv_coordinate_mul
      (fun k l ↦ ∫ s in Set.Ioc 0 t, (a s (X ω) k l + a s (X ω) l k) / 2 ∂lebesgueNNReal)] at h12
  have h13 : ∫ s in Set.Ioc 0 t, (a s (X ω) j i + a s (X ω) i j) / 2 ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 t, (a s (X ω) i j + a s (X ω) j i) / 2 ∂lebesgueNNReal := by
    simp only [add_comm]
  have h14 := h4 t
  rw [h13] at h12
  simp only [M] at h12
  linarith

end Decomposition

/-! ### Countably many test functions -/

section Countable

variable {d : ℕ} {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- On any filtered space with a right-continuous and complete filtration: if `M^f(X)` is a local
martingale for the functions `f` of `cutoffFamily d`, then the processes `M^i(X)` are continuous
local martingales with `[M^i, M^j] = ∫ ½ (a_ij + a_ji)(s, X) ds`. -/
theorem isCovariation_of_forall_cutoffFamily {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {X : Ω → C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (ha : IsProgressiveFunctional a)
    (hb : IsProgressiveFunctional b) (hX : Adapted 𝓕 fun t ω ↦ X ω t) (hfin : ∀ᵐ ω ∂P, ∀ t, coefficientClock a b t (X ω) < ∞)
    (h : ∀ f ∈ cutoffFamily d, IsLocalMartingale 𝓕 P fun t ω ↦ martingaleProblemProcess a b f t (X ω)) :
    (∀ i, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ coordinateMartingale b i t (X ω)) ∧
      ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ coordinateMartingale b i t (X ω)) (fun t ω ↦ coordinateMartingale b j t (X ω))
        fun t ω ↦ ∫ s in Set.Ioc 0 t, (a s (X ω) i j + a s (X ω) j i) / 2 ∂lebesgueNNReal := by
  have hM (i : Fin d) : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ coordinateMartingale b i t (X ω) := by
    have h1 := isLocalMartingale_martingaleProblemProcess_of_cutoffMul h𝓕 ha hb hX hfin (contDiff_coordinate i)
      fun n ↦ h _ (Or.inl ⟨(n, i), rfl⟩)
    simpa only [martingaleProblemProcess_coordinate] using h1
  exact ⟨hM, fun i j ↦ isCovariation_coordinateMartingale h𝓕 ha hb hX hfin hM i j
    (isLocalMartingale_martingaleProblemProcess_of_cutoffMul h𝓕 ha hb hX hfin (contDiff_coordinate_mul i j)
      fun n ↦ h _ (Or.inr ⟨(n, i, j), rfl⟩))⟩

/-- Step for [kallenberg2021], Theorem 32.7: it is enough to test the local martingale problem on
the countable family `cutoffFamily d`. Let `a` and `b` be progressive, with integrals
`A_n = ∫_0^n (∑ |a_ij| + ∑ |b_i|) ds` that are almost surely finite for `Q`. If the processes `M^f`,
stopped at the times `τ_n = clockTime a b n`, are martingales for the raw filtration of the
evaluations, for every `f` in `cutoffFamily d`, then `Q` solves the local martingale problem for
`(a, b)`. -/
theorem isLocalMartingaleProblemLaw_of_cutoffFamily (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q] (hfin : ∀ n : ℕ, ∀ᵐ x ∂Q, coefficientClock a b n x < ∞)
    (h : ∀ f ∈ cutoffFamily d, ∀ n : ℕ,
      Martingale (stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n)) (evalFiltration (Fin d → ℝ)) Q) :
    IsLocalMartingaleProblemLaw a b Q := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := Kallenberg.augmentation_isLeast (evalFiltration (Fin d → ℝ)) Q
  have hQ : IsProbabilityMeasure Q.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion Q
  let X : NullMeasurableSpace C(ℝ≥0, Fin d → ℝ) Q → C(ℝ≥0, Fin d → ℝ) := fun x ↦ x
  have hX : Adapted ((evalFiltration (Fin d → ℝ)).augmentation Q) fun t ω ↦ X ω t := fun t ↦
    (measurable_eval_evalFiltration t).mono (h3 t) le_rfl
  have hfin' : ∀ᵐ x ∂Q, ∀ t, coefficientClock a b t x < ∞ := by
    filter_upwards [ae_all_iff.2 hfin] with x hx t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact (coefficientClock_mono x hn).trans_lt (hx n)
  have hfinX : ∀ᵐ ω ∂Q.completion, ∀ t, coefficientClock a b t (X ω) < ∞ := hfin'
  have hτ : IsLocalizingSequence ((evalFiltration (Fin d → ℝ)).augmentation Q) (fun n ω ↦ clockTime a b n (X ω)) Q.completion :=
    ⟨⟨fun n t ↦ h3 t _ (isStoppingTime_clockTime ha hb n t), hfinX.mono fun ω hω ↦ tendsto_clockTime hω⟩,
      .of_forall fun ω ↦ clockTime_mono (X ω)⟩
  have hloc (f) (hf : f ∈ cutoffFamily d) :
      IsLocalMartingale ((evalFiltration (Fin d → ℝ)).augmentation Q) Q.completion fun t ω ↦ martingaleProblemProcess a b f t (X ω) := by
    have hfs := cutoffFamily_subset_smoothCompactSupport d hf
    have hc : ∀ᵐ x ∂Q, Continuous fun t ↦ martingaleProblemProcess a b f t x :=
      hfin'.mono fun x hx ↦ continuous_martingaleProblemProcess ha hb (contDiff_two_of_mem_smoothCompactSupport hfs) hfs.2 hx
    refine (Kallenberg.Internal.StochasticCalculus.isLocalMartingale_iff_forall_stoppedProcess (P := Q.completion) h2
      (M := fun t ω ↦ martingaleProblemProcess a b f t (X ω)) (hc.mono fun x hx ↦ hx.isRightContinuous) hτ).2 fun n ↦ ?_
    have h4 : ∀ᵐ x ∂Q, Continuous fun t ↦ stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) t x :=
      hc.mono fun x hx ↦ Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess (M := martingaleProblemProcess a b f) hx _
    have h5 := martingale_augmentation_of_continuous (P := Q) (𝓕 := evalFiltration (Fin d → ℝ)) (h f hf n) h4
    exact Kallenberg.Internal.StochasticCalculus.isLocalMartingale_of_martingale (P := Q.completion) h5
  obtain ⟨hM, hC⟩ := isCovariation_of_forall_cutoffFamily (P := Q.completion) (X := X) h2 ha hb hX hfinX hloc
  refine (isLocalMartingaleProblemLaw_iff_exists.{0} ha hb).1.2
    ⟨NullMeasurableSpace C(ℝ≥0, Fin d → ℝ) Q, inferInstance, Q.completion, (evalFiltration (Fin d → ℝ)).augmentation Q, X, hQ,
      ⟨ha, hb, hX, hfinX, fun f hf ↦ ?_⟩, ?_⟩
  · exact (isContinuousLocalMartingale_martingaleProblemProcess (P := Q.completion) h2 ha hb hX hfinX hM hC
      (contDiff_two_of_mem_smoothCompactSupport hf)).toIsLocalMartingale
  · exact (Kallenberg.Internal.BrownianCalculus.map_completion_eq Q aemeasurable_id).trans Measure.map_id

/-- Step for [kallenberg2021], Theorem 32.7: let `Q` solve the local martingale problem for
`(a, b)`. For the augmentation of the filtration of the evaluations, the processes
`M^i = x^i - x^i_0 - ∫ b^i(s, x) ds` are continuous local martingales with
`[M^i, M^j] = ∫ ½ (a_ij + a_ji)(s, x) ds`. The matrix `a` need not be symmetric. -/
theorem isCovariation_canonical {Q : Measure C(ℝ≥0, Fin d → ℝ)} (h : IsLocalMartingaleProblemLaw a b Q) :
    (∀ i, IsContinuousLocalMartingale (m := (inferInstance : MeasurableSpace (NullMeasurableSpace C(ℝ≥0, Fin d → ℝ) Q)))
      ((evalFiltration (Fin d → ℝ)).augmentation Q) Q.completion (coordinateMartingale b i)) ∧
      ∀ i j, IsCovariation (m := (inferInstance : MeasurableSpace (NullMeasurableSpace C(ℝ≥0, Fin d → ℝ) Q)))
        ((evalFiltration (Fin d → ℝ)).augmentation Q) Q.completion (coordinateMartingale b i) (coordinateMartingale b j)
          fun t x ↦ ∫ s in Set.Ioc 0 t, (a s x i j + a s x j i) / 2 ∂lebesgueNNReal := by
  have hQ := h.isProbabilityMeasure
  have ha := h.isLocalMartingaleProblemSolution.isProgressiveFunctional_a
  have hb := h.isLocalMartingaleProblemSolution.isProgressiveFunctional_b
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := Kallenberg.augmentation_isLeast (evalFiltration (Fin d → ℝ)) Q
  have hQ' : IsProbabilityMeasure Q.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion Q
  have hS := (isLocalMartingaleProblemLaw_iff_exists.{0} ha hb).2 h
  exact isCovariation_of_forall_cutoffFamily (P := Q.completion) (X := fun x : NullMeasurableSpace C(ℝ≥0, Fin d → ℝ) Q ↦ x) h2 ha hb
    hS.adapted hS.lintegral_lt_top fun f hf ↦ hS.isLocalMartingale f (cutoffFamily_subset_smoothCompactSupport d hf)

end Countable

/-! ### The matrix `σ σ'` -/

section Square

variable {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- For a progressive `σ` the functional `σ σ'` is progressive. -/
theorem isProgressiveFunctional_mul_transpose (hσ : IsProgressiveFunctional σ) :
    IsProgressiveFunctional fun t x ↦ σ t x * (σ t x).transpose :=
  IsProgressiveFunctional.apply hσ (f := fun M : Matrix (Fin d) (Fin r) ℝ ↦ M * M.transpose)
    (continuous_id.matrix_mul continuous_id.matrix_transpose)

private lemma enorm_mul_le_sq_add_sq (u v : ℝ) : ‖u * v‖ₑ ≤ ‖u‖ₑ ^ 2 + ‖v‖ₑ ^ 2 := by
  rw [enorm_mul]
  rcases le_total ‖u‖ₑ ‖v‖ₑ with h | h
  · calc ‖u‖ₑ * ‖v‖ₑ ≤ ‖v‖ₑ * ‖v‖ₑ := by gcongr
      _ = ‖v‖ₑ ^ 2 := (sq _).symm
      _ ≤ _ := le_add_self
  · calc ‖u‖ₑ * ‖v‖ₑ ≤ ‖u‖ₑ * ‖u‖ₑ := by gcongr
      _ = ‖u‖ₑ ^ 2 := (sq _).symm
      _ ≤ _ := le_self_add

/-- The entries of `M M'` are bounded by the squares of the entries of `M`. -/
private lemma sum_enorm_mul_transpose_le (M : Matrix (Fin d) (Fin r) ℝ) :
    ∑ i, ∑ j, ‖(M * M.transpose) i j‖ₑ ≤ ((d * (d * (r * 2)) : ℕ) : ℝ≥0∞) * ∑ i, ∑ k, ‖M i k‖ₑ ^ 2 := by
  have h1 (i j : Fin d) : ‖(M * M.transpose) i j‖ₑ ≤ ((r * 2 : ℕ) : ℝ≥0∞) * ∑ i, ∑ k, ‖M i k‖ₑ ^ 2 := by
    rw [Matrix.mul_apply]
    refine (enorm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (2 * ∑ i, ∑ k, ‖M i k‖ₑ ^ 2) fun k _ ↦ ?_).trans ?_)
    · rw [two_mul]
      exact (enorm_mul_le_sq_add_sq _ _).trans (add_le_add (sq_enorm_entry_le M i k) (sq_enorm_entry_le M j k))
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [mul_assoc]
  refine (Finset.sum_le_card_nsmul Finset.univ _ (((d * (r * 2) : ℕ) : ℝ≥0∞) * ∑ i, ∑ k, ‖M i k‖ₑ ^ 2) fun i _ ↦ ?_).trans ?_
  · refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦ h1 i j).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    simp only [mul_assoc, le_refl]
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    simp only [mul_assoc, le_refl]

/-- The squares of the entries of `M` are bounded by the diagonal of `M M'`. -/
private lemma sum_sq_enorm_le (M : Matrix (Fin d) (Fin r) ℝ) :
    ∑ i, ∑ k, ‖M i k‖ₑ ^ 2 ≤ ∑ i, ∑ j, ‖(M * M.transpose) i j‖ₑ := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : ∑ k, ‖M i k‖ₑ ^ 2 = ‖(M * M.transpose) i i‖ₑ := by
    have h2 : (M * M.transpose) i i = ∑ k, M i k ^ 2 := by
      simp [Matrix.mul_apply, sq]
    rw [h2, Real.enorm_eq_ofReal (Finset.sum_nonneg fun k _ ↦ sq_nonneg _), ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [h1]
  exact Finset.single_le_sum_of_canonicallyOrdered (f := fun j ↦ ‖(M * M.transpose) i j‖ₑ) (Finset.mem_univ i)

/-- Used for [kallenberg2021], condition (3) of Chapter 32: along a path, `∑ |σ_ij|² + ∑ |b_i|` is
locally integrable iff the clock of the local martingale problem for `(σ σ', b)` is finite. -/
theorem lintegral_sq_lt_top_iff_coefficientClock (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ)
    (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) :
    ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖σ s x i j‖ₑ ^ 2 + ∑ i, ‖b s x i‖ₑ) ∂lebesgueNNReal < ∞ ↔
      coefficientClock (fun t x ↦ σ t x * (σ t x).transpose) b t x < ∞ := by
  constructor
  · intro h
    have h1 : coefficientClock (fun t x ↦ σ t x * (σ t x).transpose) b t x ≤
        ((d * (d * (r * 2)) + 1 : ℕ) : ℝ≥0∞) * ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖σ s x i j‖ₑ ^ 2 + ∑ i, ‖b s x i‖ₑ) ∂lebesgueNNReal := by
      rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
      refine lintegral_mono fun s ↦ ?_
      rw [mul_add]
      refine add_le_add ((sum_enorm_mul_transpose_le (σ s x)).trans ?_) (le_mul_of_one_le_left zero_le (by exact_mod_cast Nat.le_add_left 1 _))
      gcongr
      exact Nat.le_add_right _ 1
    exact h1.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) h)
  · intro h
    exact (lintegral_mono fun s ↦ add_le_add (sum_sq_enorm_le (σ s x)) le_rfl).trans_lt h

/-- The products `σ_ik σ_jk` are integrable along a path that satisfies condition (3). -/
private lemma integrableOn_mul_entry (hσ : IsProgressiveFunctional σ) {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)}
    (h : ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖σ s x i j‖ₑ ^ 2 + ∑ i, ‖b s x i‖ₑ) ∂lebesgueNNReal < ∞) (i j : Fin d) (k : Fin r) :
    IntegrableOn (fun s ↦ σ s x i k * σ s x j k) (Set.Ioc 0 t) lebesgueNNReal := by
  have hm (i : Fin d) := measurable_path_of_isProgressive (isStronglyProgressive_entry hσ i k).isProgressive x
  refine Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top ((hm i).mul (hm j)) ?_
  calc ∫⁻ s in Set.Ioc 0 t, ‖σ s x i k * σ s x j k‖ₑ ∂lebesgueNNReal
      ≤ ∫⁻ s in Set.Ioc 0 t, 2 * (∑ i, ∑ j, ‖σ s x i j‖ₑ ^ 2 + ∑ i, ‖b s x i‖ₑ) ∂lebesgueNNReal := by
        refine lintegral_mono fun s ↦ (enorm_mul_le_sq_add_sq _ _).trans ?_
        rw [two_mul]
        exact add_le_add ((sq_enorm_entry_le (σ s x) i k).trans le_self_add) ((sq_enorm_entry_le (σ s x) j k).trans le_self_add)
    _ = 2 * ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖σ s x i j‖ₑ ^ 2 + ∑ i, ‖b s x i‖ₑ) ∂lebesgueNNReal := lintegral_const_mul' _ _ (by simp)
    _ < ∞ := ENNReal.mul_lt_top (by simp) h

/-- The covariation density of the martingale problem for `(σ σ', b)`, summed over the coordinates
of the Brownian motion. -/
private lemma integral_mul_transpose_eq_sum (hσ : IsProgressiveFunctional σ) {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)}
    (h : ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖σ s x i j‖ₑ ^ 2 + ∑ i, ‖b s x i‖ₑ) ∂lebesgueNNReal < ∞) (i j : Fin d) :
    ∫ s in Set.Ioc 0 t, ((σ s x * (σ s x).transpose) i j + (σ s x * (σ s x).transpose) j i) / 2 ∂lebesgueNNReal =
      ∑ k, ∫ s in Set.Ioc 0 t, σ s x i k * σ s x j k ∂lebesgueNNReal := by
  rw [← integral_finsetSum _ fun k _ ↦ integrableOn_mul_entry hσ h i j k]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  have h1 : (σ s x * (σ s x).transpose) i j = ∑ k, σ s x i k * σ s x j k := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have h2 : (σ s x * (σ s x).transpose) j i = ∑ k, σ s x i k * σ s x j k := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  change ((σ s x * (σ s x).transpose) i j + (σ s x * (σ s x).transpose) j i) / 2 = ∑ k, σ s x i k * σ s x j k
  rw [h1, h2, add_self_div_two]

end Square

/-! ### Transfer of a Brownian motion to an indistinguishable process -/

section Transfer

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- Independence of a σ-field is unchanged when replacing a function by an almost everywhere equal
one. -/
private lemma indep_comap_of_ae_eq {α : Type*} [MeasurableSpace α] {Q : Measure Ω} {𝓗 : MeasurableSpace Ω} {f g : Ω → α} (hfg : f =ᵐ[Q] g)
    (h : Indep (MeasurableSpace.comap g inferInstance) 𝓗 Q) : Indep (MeasurableSpace.comap f inferInstance) 𝓗 Q := by
  rw [Indep_iff] at h ⊢
  intro A B hA hB
  obtain ⟨S, hS, rfl⟩ := hA
  have hfgS : (fun ω => ω ∈ f ⁻¹' S) =ᵐ[Q] (fun ω => ω ∈ g ⁻¹' S) := by
    filter_upwards [hfg] with ω hω
    simp [hω]
  have hAeq : Q (f ⁻¹' S) = Q (g ⁻¹' S) := measure_congr hfgS
  have hIeq : Q ((f ⁻¹' S) ∩ B) = Q ((g ⁻¹' S) ∩ B) := by
    apply measure_congr
    filter_upwards [hfgS] with ω hω
    simp [hω]
  rw [hIeq, hAeq]
  exact h (g ⁻¹' S) B ⟨S, hS, rfl⟩ hB

/-- An adapted process that is indistinguishable from an `𝓕`-Brownian motion is an `𝓕`-Brownian
motion. -/
theorem isFiltrationBrownianVec_of_indistinguishable {d : ℕ} {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
    {B D : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsFiltrationBrownianVec 𝓕 Q B) (hD_ad : Adapted 𝓕 D)
    (hDB : ∀ᵐ ω ∂Q, ∀ t, D t ω = B t ω) : IsFiltrationBrownianVec 𝓕 Q D := by
  have hDB_t : ∀ t, D t =ᵐ[Q] B t := fun t => hDB.mono fun ω hω => hω t
  have hBv := (Kallenberg.isBrownianVec_iff (P := Q)).1 hB.isBrownianVec
  have hD_cont : ∀ᵐ ω ∂Q, Continuous fun t => D t ω := by
    filter_upwards [hBv.2.2, hDB] with ω hc hω
    have hfun : (fun t => D t ω) = fun t => B t ω := funext fun t => hω t
    rw [hfun]
    exact hc
  have hreal : ∀ i, IsBrownianReal (fun t ω => D t ω i) Q := by
    intro i
    refine ⟨(hB.isBrownianVec.isBrownianReal i).toIsPreBrownianReal.congr ?_, ?_⟩
    · intro t
      filter_upwards [hDB_t t] with ω hω
      rw [hω]
    · filter_upwards [hD_cont] with ω hc
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hc
  have hiInd : iIndepFun (fun i ω (t : ℝ≥0) => D t ω i) Q := by
    have hEq : ∀ i : Fin d, (fun ω (t : ℝ≥0) => B t ω i) =ᵐ[Q] (fun ω (t : ℝ≥0) => D t ω i) := by
      intro i
      filter_upwards [hDB] with ω hω
      funext t
      rw [hω t]
    exact (iIndepFun_congr (μ := Q) hEq).mp hB.isBrownianVec.iIndepFun
  refine ⟨⟨hreal, hiInd⟩, hD_ad, fun s => ?_⟩
  have hind := hB.hasIndepFutureIncrements.indep s
  have hfg : (fun ω (t : ℝ≥0) => D (s + t) ω - D s ω) =ᵐ[Q] (fun ω (t : ℝ≥0) => B (s + t) ω - B s ω) := by
    filter_upwards [hDB] with ω hω
    funext t
    rw [hω (s + t), hω s]
  exact indep_comap_of_ae_eq hfg hind

end Transfer

/-! ### Weak solutions and the local martingale problem -/

section Weak

variable {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- The law of a weak solution is a probability measure. -/
theorem isProbabilityMeasure_of_isWeakSolutionLaw {Q : Measure C(ℝ≥0, Fin d → ℝ)} (h : IsWeakSolutionLaw σ b Q) : IsProbabilityMeasure Q := by
  obtain ⟨Ω, m, P, 𝓕, B, X, hP, hX, rfl⟩ := h
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_adapted_eval hX.adapted).aemeasurable).2 hP

/-- The definition of a weak solution, with the fact that its law `Q` is a probability measure. -/
theorem isWeakSolutionLaw_iff_isProbabilityMeasure_and_exists {Q : Measure C(ℝ≥0, Fin d → ℝ)} :
    IsWeakSolutionLaw σ b Q ↔ IsProbabilityMeasure Q ∧
      ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
        (X : Ω → C(ℝ≥0, Fin d → ℝ)), IsProbabilityMeasure P ∧ IsSDESolution σ b 𝓕 P B X ∧ P.map X = Q :=
  ⟨fun h ↦ ⟨isProbabilityMeasure_of_isWeakSolutionLaw h, h⟩, fun h ↦ h.2⟩

/-- Step for [kallenberg2021], Theorem 32.7, the first implication, on any filtered space: a
solution `X` of the equation `(σ, b)` solves the local martingale problem for `(σ σ', b)`. -/
theorem isLocalMartingaleProblemSolution_of_isSDESolution (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)} (h : IsSDESolution σ b 𝓕 P B X) :
    IsLocalMartingaleProblemSolution (fun t x ↦ σ t x * (σ t x).transpose) b 𝓕 P X := by
  obtain ⟨h1, h2, hB, hX, hfin, J, hJ, heq⟩ := (isSDESolution_iff hσ hb).1 h
  have ha := isProgressiveFunctional_mul_transpose hσ
  have hclock : ∀ᵐ ω ∂P, ∀ t, coefficientClock (fun t x ↦ σ t x * (σ t x).transpose) b t (X ω) < ∞ :=
    hfin.mono fun ω hω t ↦ (lintegral_sq_lt_top_iff_coefficientClock σ b t (X ω)).1 (hω t)
  have hBc := (Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h2 hB).2
  have hJm (i : Fin d) (k : Fin r) : IsContinuousLocalMartingale 𝓕 P (J i k) := (hJ i k).isContinuousLocalMartingale
  have hJc (i j : Fin d) (k l : Fin r) := Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h2 (hJ i k) (hJ j l) (hBc k l)
  have hind (i : Fin d) : Indistinguishable P (fun t ω ↦ ∑ k, J i k t ω) fun t ω ↦ coordinateMartingale b i t (X ω) := by
    filter_upwards [heq] with ω hω t
    have h3 := hω t i
    simp only [coordinateMartingale]
    linarith
  have hsum (i j : Fin d) (k : Fin r) := Kallenberg.Internal.StochasticCalculus.isCovariation_comm.1
    (Kallenberg.Internal.BrownianCalculus.isCovariation_sum_left h2 (hJm j) (hJm i k)
      (fun l ↦ Kallenberg.Internal.StochasticCalculus.isCovariation_comm.1 (hJc i j k l)) Finset.univ).2
  have h0 := Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
  have hsumm (j : Fin d) := (Kallenberg.Internal.BrownianCalculus.isCovariation_sum_left h2 (hJm j) h0.1
    (fun l ↦ Kallenberg.Internal.StochasticCalculus.isCovariation_comm.1 (h0.2.2 (J j l) (hJm j l))) Finset.univ).1
  have hM (i : Fin d) : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ coordinateMartingale b i t (X ω) :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h2 (hsumm i) (hind i)
  refine ⟨ha, hb, hX, hclock, fun f hf ↦ (isContinuousLocalMartingale_martingaleProblemProcess h2 ha hb hX hclock hM (fun i j ↦ ?_)
    (contDiff_two_of_mem_smoothCompactSupport hf)).toIsLocalMartingale⟩
  refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h2
    (Kallenberg.Internal.BrownianCalculus.isCovariation_sum_left h2 (hJm i) (hsumm j) (hsum i j) Finset.univ).2 (hind i) (hind j) ?_
  filter_upwards [hfin] with ω hω t
  rw [integral_mul_transpose_eq_sum hσ (hω t) i j]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k (fun l _ hl ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  · simp only [ite_true]
    exact Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral t ω
  · simp only [finiteVariationIntegral, ite_eq_right hl.symm, Kallenberg.Internal.Semimartingales.pathIntegral_const_integrator]

/-- Step for [kallenberg2021], Theorem 32.7, the second implication: a solution `Q` of the local
martingale problem for `(σ σ', b)` is the law of a weak solution of the equation `(σ, b)`. The
Brownian motion lives on a standard extension of the canonical space. -/
theorem isWeakSolutionLaw_of_isLocalMartingaleProblemLaw (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} (h : IsLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose) b Q) :
    IsWeakSolutionLaw σ b Q := by
  have hQ := h.isProbabilityMeasure
  have ha := isProgressiveFunctional_mul_transpose hσ
  obtain ⟨hM, hC⟩ := isCovariation_canonical h
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := Kallenberg.augmentation_isLeast (evalFiltration (Fin d → ℝ)) Q
  have hQ' : IsProbabilityMeasure Q.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion Q
  have hS := (isLocalMartingaleProblemLaw_iff_exists.{0} ha hb).2 h
  have hfin : ∀ᵐ x ∂Q.completion, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖σ s x i j‖ₑ ^ 2 + ∑ i, ‖b s x i‖ₑ) ∂lebesgueNNReal < ∞ :=
    hS.lintegral_lt_top.mono fun x hx t ↦ (lintegral_sq_lt_top_iff_coefficientClock σ b t x).2 (hx t)
  let M : ℝ≥0 → NullMeasurableSpace C(ℝ≥0, Fin d → ℝ) Q → EuclideanSpace ℝ (Fin d) := fun t x ↦
    WithLp.toLp 2 fun i ↦ coordinateMartingale b i t x
  have hME : IsContinuousLocalMartingale ((evalFiltration (Fin d → ℝ)).augmentation Q) Q.completion M :=
    (Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_euclidean_iff (P := Q.completion) h2).2 fun i ↦ hM i
  have hM0 : ∀ᵐ x ∂Q.completion, M 0 x = 0 := .of_forall fun x ↦ by
    ext i
    simp [M, coordinateMartingale]
  let V : Fin d → Fin r → ℝ≥0 → NullMeasurableSpace C(ℝ≥0, Fin d → ℝ) Q → ℝ := fun i k t x ↦ σ t x i k
  have hV (i : Fin d) (k : Fin r) : IsStronglyProgressive ((evalFiltration (Fin d → ℝ)).augmentation Q) (V i k) :=
    isStronglyProgressive_comp_of_isProgressiveFunctional (X := fun x : NullMeasurableSpace C(ℝ≥0, Fin d → ℝ) Q ↦ x)
      (IsProgressiveFunctional.apply hσ (continuous_id.matrix_elem i k)) hS.adapted
  have hV2 (i : Fin d) (k : Fin r) : ∀ᵐ x ∂Q.completion, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖V i k s x‖ₑ ^ 2 ∂lebesgueNNReal < ∞ :=
    hfin.mono fun x hx t ↦ (lintegral_mono fun s ↦ (sq_enorm_entry_le (σ s x) i k).trans le_self_add).trans_lt (hx t)
  have hcov (i j : Fin d) : IsCovariation ((evalFiltration (Fin d → ℝ)).augmentation Q) Q.completion (fun t x ↦ M t x i) (fun t x ↦ M t x j)
      fun t x ↦ ∑ k, ∫ s in Set.Ioc 0 t, V i k s x * V j k s x ∂lebesgueNNReal :=
    Kallenberg.Internal.StochasticCalculus.IsCovariation.congr (P := Q.completion) h2 (hC i j) (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)
      (hfin.mono fun x hx t ↦ integral_mul_transpose_eq_sum hσ (hx t) i j)
  obtain ⟨Ω', m', P', 𝓖, π, B, J, hP', hext, hB, hJ, heq⟩ :=
    Kallenberg.exists_isStandardExtensionBy_brownian_isStochasticIntegral (P := Q.completion) h2 hME hM0 hV hV2 hcov
  have hrc := hext.isRightContinuous
  -- a version of the Brownian motion with continuous paths
  obtain ⟨D, hD, hDc, hBD⟩ := Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable hext.isCompleteFor
    (fun t ↦ (hB.hasIndepFutureIncrements.adapted t).stronglyMeasurable) ((Kallenberg.isBrownianVec_iff (P := P')).1 hB.isBrownianVec).2.2
  have hDB : IsFiltrationBrownianVec 𝓖 P' D :=
    isFiltrationBrownianVec_of_indistinguishable hB (fun t ↦ (hD t).measurable) (hBD.mono fun ω hω t ↦ (hω t).symm)
  let B' : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin r)) := fun ω ↦ ⟨fun t ↦ D t ω, hDc ω⟩
  let X' : Ω' → C(ℝ≥0, Fin d → ℝ) := fun ω ↦ π ω
  have hπ := hext.measurePreserving
  let p : NullMeasurableSpace C(ℝ≥0, Fin d → ℝ) Q → C(ℝ≥0, Fin d → ℝ) := fun x ↦ x
  have hp : Measurable p := fun s hs ↦ MeasurableSet.nullMeasurableSet (μ := Q) hs
  refine ⟨Ω', m', P', 𝓖, B', X', hP', (isSDESolution_iff hσ hb).2 ⟨hrc, hext.isCompleteFor, hDB, fun t ↦ ?_,
    hπ.quasiMeasurePreserving.ae hfin, J, fun i k ↦ ?_, ?_⟩, ?_⟩
  · exact (hS.adapted t).comp (Measurable.of_comap_le (hext.isStandardExtension.le t))
  · exact Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_congr hext.isCompleteFor (hJ i k)
      (hBD.mono fun ω hω t ↦ congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v k) (hω t)) (.of_forall fun _ _ ↦ rfl)
  · filter_upwards [ae_all_iff.2 heq] with ω hω t i
    have h4 : coordinateMartingale b i t (X' ω) = ∑ k, J i k t ω := hω i t
    rw [← h4, coordinateMartingale]
    ring
  · calc P'.map X' = (P'.map π).map p := (Measure.map_map hp hπ.measurable).symm
      _ = Q.completion.map p := by rw [hπ.map_eq]
      _ = Q := (Kallenberg.Internal.BrownianCalculus.map_completion_eq Q aemeasurable_id).trans Measure.map_id

/-- [kallenberg2021], Theorem 32.7 (Stroock, Varadhan): for progressive `σ` and `b`, the law `Q` is
the law of a weak solution of the equation `(σ, b)` iff it solves the local martingale problem for
`(σ σ', b)`. -/
theorem isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (Q : Measure C(ℝ≥0, Fin d → ℝ)) :
    IsWeakSolutionLaw σ b Q ↔ IsLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose) b Q := by
  refine ⟨?_, isWeakSolutionLaw_of_isLocalMartingaleProblemLaw hσ hb⟩
  rintro ⟨Ω, m, P, 𝓕, B, X, hP, hX, rfl⟩
  exact isLocalMartingaleProblemLaw_map (isLocalMartingaleProblemSolution_of_isSDESolution hσ hb hX)

end Weak

end Kallenberg.Internal.StochasticEquations
