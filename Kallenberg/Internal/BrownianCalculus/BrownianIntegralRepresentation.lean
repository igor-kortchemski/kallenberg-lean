/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.ComplexExponentialMartingale
public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
public import Kallenberg.Internal.BrownianCalculus.IsotropicMartingales
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.SquareIntegrable
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Kallenberg.Internal.BrownianCalculus.IdentityPath

/-! # Auxiliary results: Itô's representation of square integrable Brownian functionals

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Representation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-! ### The clock `t` -/

section Clock

end Clock

/-! ### Integrands of finite energy -/

section Energy

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {d : ℕ}

/-- The integrand `V` as one map with values in the Euclidean space, on `Ω × ℝ≥0`. -/
noncomputable def integrandVec (V : Fin d → ℝ≥0 → Ω → ℝ) (p : Ω × ℝ≥0) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ V k p.2 p.1

/-- The square of the norm of `integrandVec`. -/
theorem enorm_integrandVec_sq (V : Fin d → ℝ≥0 → Ω → ℝ) (p : Ω × ℝ≥0) :
    ‖integrandVec V p‖ₑ ^ 2 = ∑ k, ‖V k p.2 p.1‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

/-- A progressive family is measurable in `(ω, t)`. -/
theorem measurable_integrandVec {V : Fin d → ℝ≥0 → Ω → ℝ} (hV : ∀ k, IsStronglyProgressive 𝓕 (V k)) :
    Measurable (integrandVec V) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k ↦ ?_)
  exact (IsStronglyProgressive.measurable_uncurry (hV k)).comp measurable_swap

omit [IsProbabilityMeasure P] in
/-- The energy is the square of the norm in `L²(P ⊗ λ)`. -/
theorem eLpNorm_integrandVec_sq {V : Fin d → ℝ≥0 → Ω → ℝ} (hV : ∀ k, IsStronglyProgressive 𝓕 (V k)) :
    eLpNorm (integrandVec V) 2 (P.prod lebesgueNNReal) ^ 2 =
      ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P := by
  have h1 : eLpNorm (integrandVec V) 2 (P.prod lebesgueNNReal) ^ 2 =
      ∫⁻ p, ‖integrandVec V p‖ₑ ^ 2 ∂P.prod lebesgueNNReal := by
    have := eLpNorm_nnreal_pow_eq_lintegral (f := integrandVec V) (μ := P.prod lebesgueNNReal) (p := 2) two_ne_zero
    simpa using this (measurable_integrandVec hV).aestronglyMeasurable
  rw [h1, lintegral_prod _ ((measurable_integrandVec hV).enorm.pow_const 2).aemeasurable]
  simp_rw [enorm_integrandVec_sq]

omit [IsProbabilityMeasure P] in
/-- A progressive family is in `L²(P ⊗ λ)` iff its energy is finite. -/
theorem memLp_integrandVec_iff {V : Fin d → ℝ≥0 → Ω → ℝ} (hV : ∀ k, IsStronglyProgressive 𝓕 (V k)) :
    MemLp (integrandVec V) 2 (P.prod lebesgueNNReal) ↔ ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞ := by
  rw [← eLpNorm_integrandVec_sq hV, ENNReal.pow_lt_top_iff]
  exact ⟨fun h ↦ Or.inl h.eLpNorm_lt_top, fun h ↦ h.resolve_right two_ne_zero⟩

variable [𝓕.IsRightContinuous]

/-- Finite sums of continuous local martingales. -/
theorem isCovariation_sum_left (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} {M : ι → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ}
    {C : ι → ℝ≥0 → Ω → ℝ} (hM : ∀ i, IsContinuousLocalMartingale 𝓕 P (M i)) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : ∀ i, IsCovariation 𝓕 P (M i) N (C i)) (J : Finset ι) :
    IsContinuousLocalMartingale 𝓕 P (fun u ω ↦ ∑ i ∈ J, M i u ω) ∧
      IsCovariation 𝓕 P (fun u ω ↦ ∑ i ∈ J, M i u ω) N fun u ω ↦ ∑ i ∈ J, C i u ω := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have h := isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
    simpa using And.intro h.1 (h.2.2 N hN)
  | insert a J ha ih =>
    have h1 := isCovariation_linear h𝓕 (hM a) ih.1 hN (hC a) ih.2 1 1
    have h2 := IsContinuousLocalMartingale.add h𝓕 (hM a) ih.1
    simp only [Finset.sum_insert ha]
    exact ⟨h2, by simpa only [one_mul] using h1⟩

/-- For integrands `V k` of finite energy and strongly orthogonal martingales `W k` with bracket
`t`, the sum of the integrals has bracket `∫_0^t |V|² ds`. -/
theorem isCovariation_sum_isStochasticIntegral (h𝓕 : 𝓕.IsCompleteFor P) {W V J : Fin d → ℝ≥0 → Ω → ℝ}
    (hWW : ∀ k l, IsCovariation 𝓕 P (W k) (W l) fun t _ ↦ if k = l then (t : ℝ) else 0)
    (hJ : ∀ k, IsStochasticIntegral 𝓕 P (W k) (V k) (J k)) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ ∑ k, J k t ω) ∧ (∀ᵐ ω ∂P, ∑ k, J k 0 ω = 0) ∧
      IsCovariation 𝓕 P (fun t ω ↦ ∑ k, J k t ω) (fun t ω ↦ ∑ k, J k t ω)
        fun t ω ↦ ∑ k, ∫ s in Set.Ioc 0 t, V k s ω ^ 2 ∂lebesgueNNReal := by
  have hJM (k) := (hJ k).isContinuousLocalMartingale
  have h1 (l : Fin d) := isCovariation_sum_left h𝓕 hJM (hJM l)
    (fun k ↦ isCovariation_isStochasticIntegral h𝓕 (hJ k) (hJ l) (hWW k l)) Finset.univ
  have hNN : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ ∑ k, J k t ω) := by
    have h0 := isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
    exact (isCovariation_sum_left h𝓕 hJM h0.1 (fun k ↦ isCovariation_comm.1 (h0.2.2 _ (hJM k))) Finset.univ).1
  have h2 := (isCovariation_sum_left h𝓕 hJM hNN (fun l ↦ isCovariation_comm.1 (h1 l).2) Finset.univ).2
  refine ⟨hNN, ?_, IsCovariation.congr h𝓕 h2 (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)
    (.of_forall fun ω t ↦ ?_)⟩
  · filter_upwards [ae_all_iff.2 fun k ↦ (hJ k).zero] with ω h
    exact Finset.sum_eq_zero fun k _ ↦ h k
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single l]
    · simp only [finiteVariationIntegral, ite_true]
      rw [pathIntegral_coe_eq]
      simp only [sq]
    · intro k _ hk
      simp only [ite_eq_right hk]
      exact finiteVariationIntegral_zero_right _ t ω
    · simp

/-- [kallenberg2021], Lemma 19.12, the isometry: for integrands `V k` of finite energy and strongly
orthogonal martingales `W k` with bracket `t`, the sum of the integrals is an `L²`-bounded
continuous martingale, and its terminal variable `ξ` satisfies `E ξ² = E ∫ |V|² ds`. -/
theorem isL2BoundedContinuousMartingale_sum_isStochasticIntegral (h𝓕 : 𝓕.IsCompleteFor P) {W V J : Fin d → ℝ≥0 → Ω → ℝ}
    (hWW : ∀ k l, IsCovariation 𝓕 P (W k) (W l) fun t _ ↦ if k = l then (t : ℝ) else 0)
    (hJ : ∀ k, IsStochasticIntegral 𝓕 P (W k) (V k) (J k))
    (hV : ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞) :
    IsL2BoundedContinuousMartingale 𝓕 P (fun t ω ↦ ∑ k, J k t ω) ∧
      ∀ ξ : Ω → ℝ, (∀ᵐ ω ∂P, Tendsto (fun t ↦ ∑ k, J k t ω) atTop (𝓝 (ξ ω))) →
        ∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P := by
  obtain ⟨hN, hN0, hQ⟩ := isCovariation_sum_isStochasticIntegral h𝓕 hWW hJ
  have hprog (k) := (hJ k).integrand.isStronglyProgressive
  have hsec (k : Fin d) (ω : Ω) : Measurable fun s ↦ V k s ω :=
    (IsStronglyProgressive.measurable_uncurry (hprog k)).comp (measurable_id.prodMk measurable_const)
  have hm : Measurable fun ω ↦ ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal := by
    have := ((measurable_integrandVec hprog).enorm.pow_const 2).lintegral_prod_right' (ν := lebesgueNNReal)
    simpa only [enorm_integrandVec_sq] using this
  have hterm : ∀ᵐ ω ∂P, terminalValue (fun t ω ↦ ∑ k, ∫ s in Set.Ioc 0 t, V k s ω ^ 2 ∂lebesgueNNReal) ω =
      ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal := by
    filter_upwards [ae_lt_top hm hV.ne] with ω hω
    have e (s : ℝ≥0) : ENNReal.ofReal (∑ k, V k s ω ^ 2) = ∑ k, ‖V k s ω‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sq_nonneg _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]
    have hint (k : Fin d) : Integrable (fun s ↦ V k s ω ^ 2) lebesgueNNReal := by
      refine ⟨((hsec k ω).pow_const 2).aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) hω⟩
      rw [enorm_pow]
      exact Finset.single_le_sum (f := fun k ↦ ‖V k s ω‖ₑ ^ 2) (fun _ _ ↦ zero_le) (Finset.mem_univ k)
    have h := iSup_ofReal_setIntegral_Ioc_eq (f := fun s ↦ ∑ k, V k s ω ^ 2)
      (Finset.measurable_fun_sum _ fun k _ ↦ (hsec k ω).pow_const 2) (fun s ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      (by simpa only [e] using hω)
    simp only [e] at h
    rw [← h, terminalValue]
    refine iSup_congr fun t ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hint k).integrableOn]
  have hE := lintegral_congr_ae hterm
  have hL2 := isL2BoundedContinuousMartingale_of_lintegral_covariation h𝓕 hN hN0 hQ (by rw [hE]; exact hV)
  refine ⟨hL2, fun ξ hξ ↦ ?_⟩
  rw [← hE, lintegral_terminalValue_eq h𝓕 hL2 hQ hξ]
  refine lintegral_congr fun ω ↦ ?_
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]

/-- Progressive processes of finite energy are in `L(W k)`. -/
theorem isMartingaleIntegrand_of_lintegral_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {W V : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsContinuousLocalMartingale 𝓕 P (W k))
    (hWW : ∀ k l, IsCovariation 𝓕 P (W k) (W l) fun t _ ↦ if k = l then (t : ℝ) else 0)
    (hprog : ∀ k, IsStronglyProgressive 𝓕 (V k))
    (hV : ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞) (k : Fin d) :
    IsMartingaleIntegrand 𝓕 P (W k) (V k) := by
  refine ⟨hprog k, ?_⟩
  have hm : Measurable fun ω ↦ ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal := by
    have := ((measurable_integrandVec hprog).enorm.pow_const 2).lintegral_prod_right' (ν := lebesgueNNReal)
    simpa only [enorm_integrandVec_sq] using this
  have hcov := (isCovariation_covariation h𝓕 (hW k) (hW k)).2 _ (hWW k k)
  filter_upwards [ae_lt_top hm hV.ne, hcov] with ω hω hc t
  have e : (fun s ↦ covariation 𝓕 P (W k) (W k) s ω) = fun s : ℝ≥0 ↦ (s : ℝ) := by
    funext s
    rw [← hc s, ite_eq_left rfl]
  rw [increasingIntegral, e, pathMeasure_coe_eq_lebesgueNNReal]
  refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) hω)
  exact Finset.single_le_sum (f := fun k ↦ ‖V k s ω‖ₑ ^ 2) (fun _ _ ↦ zero_le) (Finset.mem_univ k)

/-- [kallenberg2021], Lemma 19.12: progressive processes `V k` of finite energy have a terminal
integral in `L²`. -/
theorem exists_isTerminalIntegral_of_lintegral_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {W V : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsContinuousLocalMartingale 𝓕 P (W k))
    (hWW : ∀ k l, IsCovariation 𝓕 P (W k) (W l) fun t _ ↦ if k = l then (t : ℝ) else 0)
    (hprog : ∀ k, IsStronglyProgressive 𝓕 (V k))
    (hV : ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞) :
    ∃ ξ : Ω → ℝ, MemLp ξ 2 P ∧ IsTerminalIntegral 𝓕 P W V ξ := by
  choose J hJ _ using fun k ↦
    exists_isStochasticIntegral h𝓕 (hW k) (isMartingaleIntegrand_of_lintegral_lt_top h𝓕 hW hWW hprog hV k)
  obtain ⟨ξ, hξ, hl, -⟩ := exists_terminal_of_isL2BoundedContinuousMartingale
    (isL2BoundedContinuousMartingale_sum_isStochasticIntegral h𝓕 hWW hJ hV).1
  exact ⟨ξ, hξ, J, hJ, hl⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The integrands of a terminal integral are progressive. -/
theorem IsTerminalIntegral.isStronglyProgressive {W V : Fin d → ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (h : IsTerminalIntegral 𝓕 P W V ξ) (k : Fin d) : IsStronglyProgressive 𝓕 (V k) := by
  obtain ⟨J, hJ, -⟩ := h
  exact (hJ k).integrand.isStronglyProgressive

/-- Terminal integrals are linear in the integrand. -/
theorem IsTerminalIntegral.linear (h𝓕 : 𝓕.IsCompleteFor P) {W V V' : Fin d → ℝ≥0 → Ω → ℝ} {ξ ξ' : Ω → ℝ}
    (h : IsTerminalIntegral 𝓕 P W V ξ) (h' : IsTerminalIntegral 𝓕 P W V' ξ') (a b : ℝ) :
    IsTerminalIntegral 𝓕 P W (fun k t ω ↦ a * V k t ω + b * V' k t ω) fun ω ↦ a * ξ ω + b * ξ' ω := by
  obtain ⟨J, hJ, hl⟩ := h
  obtain ⟨J', hJ', hl'⟩ := h'
  refine ⟨fun k t ω ↦ a * J k t ω + b * J' k t ω, fun k ↦ isStochasticIntegral_linear_integrand h𝓕 (hJ k) (hJ' k) a b, ?_⟩
  filter_upwards [hl, hl'] with ω h1 h2
  simpa only [Finset.sum_add_distrib, Finset.mul_sum] using (h1.const_mul a).add (h2.const_mul b)

/-- The norm of a terminal integral of finite energy. -/
theorem IsTerminalIntegral.lintegral_eq (h𝓕 : 𝓕.IsCompleteFor P) {W V : Fin d → ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (hWW : ∀ k l, IsCovariation 𝓕 P (W k) (W l) fun t _ ↦ if k = l then (t : ℝ) else 0)
    (h : IsTerminalIntegral 𝓕 P W V ξ) (hV : ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞) :
    ∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P := by
  obtain ⟨J, hJ, hl⟩ := h
  exact (isL2BoundedContinuousMartingale_sum_isStochasticIntegral h𝓕 hWW hJ hV).2 ξ hl

omit [IsProbabilityMeasure P] in
/-- Linear combinations of integrands of finite energy. -/
theorem memLp_integrandVec_linear {V V' : Fin d → ℝ≥0 → Ω → ℝ} (h : MemLp (integrandVec V) 2 (P.prod lebesgueNNReal))
    (h' : MemLp (integrandVec V') 2 (P.prod lebesgueNNReal)) (a b : ℝ) :
    MemLp (integrandVec fun k t ω ↦ a * V k t ω + b * V' k t ω) 2 (P.prod lebesgueNNReal) := by
  exact (h.const_smul a).add (h'.const_smul b)

/-- [kallenberg2021], Lemma 19.12, uniqueness: two families of integrands of finite energy with the
same terminal integral agree almost everywhere for `P ⊗ λ`. -/
theorem IsTerminalIntegral.ae_eq (h𝓕 : 𝓕.IsCompleteFor P) {W V V' : Fin d → ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (hWW : ∀ k l, IsCovariation 𝓕 P (W k) (W l) fun t _ ↦ if k = l then (t : ℝ) else 0)
    (h : IsTerminalIntegral 𝓕 P W V ξ) (h' : IsTerminalIntegral 𝓕 P W V' ξ)
    (hV : ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞)
    (hV' : ∫⁻ ω, ∫⁻ t, ∑ k, ‖V' k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞) (k : Fin d) :
    ∀ᵐ p ∂P.prod lebesgueNNReal, V k p.2 p.1 = V' k p.2 p.1 := by
  have hD := IsTerminalIntegral.linear h𝓕 h h' 1 (-1)
  have hDp := IsTerminalIntegral.isStronglyProgressive hD
  have hm := memLp_integrandVec_linear ((memLp_integrandVec_iff (IsTerminalIntegral.isStronglyProgressive h)).2 hV)
    ((memLp_integrandVec_iff (IsTerminalIntegral.isStronglyProgressive h')).2 hV') 1 (-1)
  have hE := IsTerminalIntegral.lintegral_eq h𝓕 hWW hD ((memLp_integrandVec_iff hDp).1 hm)
  rw [← eLpNorm_integrandVec_sq hDp] at hE
  have h0 : eLpNorm (integrandVec fun k t ω ↦ 1 * V k t ω + -1 * V' k t ω) 2 (P.prod lebesgueNNReal) = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 (hE.symm.trans ?_)
    simp
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h0
  filter_upwards [h0] with p hp
  have := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) hp
  simp only [integrandVec, Pi.zero_apply, PiLp.zero_apply] at this
  linarith

end Energy

/-! ### The space of terminal integrals -/

section Range

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A terminal integral may be changed on a null set. -/
theorem IsTerminalIntegral.congr {W V : Fin d → ℝ≥0 → Ω → ℝ} {ξ ξ' : Ω → ℝ}
    (h : IsTerminalIntegral 𝓕 P W V ξ) (hξ : ξ =ᵐ[P] ξ') : IsTerminalIntegral 𝓕 P W V ξ' := by
  obtain ⟨J, hJ, hl⟩ := h
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hl, hξ] with ω h1 h2
  rwa [← h2]

/-- [kallenberg2021], Lemma 19.12, the isometry, for norms: `‖ξ‖₂` is the norm of the integrand in
`L²(P ⊗ λ)`. -/
theorem IsTerminalIntegral.eLpNorm_eq (h𝓕 : 𝓕.IsCompleteFor P) {W V : Fin d → ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (hWW : ∀ k l, IsCovariation 𝓕 P (W k) (W l) fun t _ ↦ if k = l then (t : ℝ) else 0)
    (h : IsTerminalIntegral 𝓕 P W V ξ) (hV : MemLp (integrandVec V) 2 (P.prod lebesgueNNReal))
    (hξ : AEStronglyMeasurable ξ P) :
    eLpNorm ξ 2 P = eLpNorm (integrandVec V) 2 (P.prod lebesgueNNReal) := by
  have hp := IsTerminalIntegral.isStronglyProgressive h
  have h1 := IsTerminalIntegral.lintegral_eq h𝓕 hWW h ((memLp_integrandVec_iff hp).1 hV)
  rw [← eLpNorm_integrandVec_sq hp] at h1
  have h2 : eLpNorm ξ 2 P ^ 2 = ∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂P := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := ξ) (μ := P) (p := 2) two_ne_zero hξ
  exact (ENNReal.pow_right_strictMono two_ne_zero).injective (h2.trans h1)

set_option linter.style.haveILetI false in
/-- [kallenberg2021], Lemma 19.12: the terminal integrals of the integrands of finite energy form a
closed subspace of `L²`. -/
theorem exists_submodule_isTerminalIntegral (h𝓕 : 𝓕.IsCompleteFor P) {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsContinuousLocalMartingale 𝓕 P (W k))
    (hWW : ∀ k l, IsCovariation 𝓕 P (W k) (W l) fun t _ ↦ if k = l then (t : ℝ) else 0) :
    ∃ R : Submodule ℝ (Lp ℝ 2 P), IsClosed (R : Set (Lp ℝ 2 P)) ∧ ∀ ξ, ξ ∈ R ↔
      ∃ V : Fin d → ℝ≥0 → Ω → ℝ, MemLp (integrandVec V) 2 (P.prod lebesgueNNReal) ∧ IsTerminalIntegral 𝓕 P W V ξ := by
  have hlin {ξ η : Lp ℝ 2 P} {V V' : Fin d → ℝ≥0 → Ω → ℝ} (h : IsTerminalIntegral 𝓕 P W V ξ)
      (h' : IsTerminalIntegral 𝓕 P W V' η) (a b : ℝ) :
      IsTerminalIntegral 𝓕 P W (fun k t ω ↦ a * V k t ω + b * V' k t ω) (a • ξ + b • η : Lp ℝ 2 P) := by
    refine IsTerminalIntegral.congr (IsTerminalIntegral.linear h𝓕 h h' a b) ?_
    filter_upwards [Lp.coeFn_add (a • ξ) (b • η), Lp.coeFn_smul a ξ, Lp.coeFn_smul b η] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    rfl
  let R : Submodule ℝ (Lp ℝ 2 P) :=
    { carrier := {ξ | ∃ V : Fin d → ℝ≥0 → Ω → ℝ, MemLp (integrandVec V) 2 (P.prod lebesgueNNReal) ∧
        IsTerminalIntegral 𝓕 P W V ξ}
      zero_mem' := by
        have h0 (k : Fin d) : IsStronglyProgressive 𝓕 (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := isStronglyProgressive_const 𝓕 0
        have hE : ∫⁻ ω, ∫⁻ t, ∑ k : Fin d, ‖(fun _ _ _ ↦ 0 : Fin d → ℝ≥0 → Ω → ℝ) k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞ := by
          simp
        obtain ⟨ξ, hξ, hT⟩ := exists_isTerminalIntegral_of_lintegral_lt_top h𝓕 hW hWW h0 hE
        have hm := (memLp_integrandVec_iff h0).2 hE
        refine ⟨_, memLp_integrandVec_linear hm hm 0 0,
          IsTerminalIntegral.congr (IsTerminalIntegral.linear h𝓕 hT hT 0 0) ?_⟩
        filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
        rw [hω]
        simp
      add_mem' := by
        rintro ξ η ⟨V, hV, h⟩ ⟨V', hV', h'⟩
        refine ⟨_, memLp_integrandVec_linear hV hV' 1 1, ?_⟩
        simpa only [one_smul] using hlin h h' 1 1
      smul_mem' := by
        rintro c ξ ⟨V, hV, h⟩
        refine ⟨_, memLp_integrandVec_linear hV hV c 0, ?_⟩
        simpa only [zero_smul, add_zero] using hlin h h c 0 }
  refine ⟨R, ?_, fun ξ ↦ Iff.rfl⟩
  refine isClosed_of_closure_subset fun ξ hξ ↦ ?_
  obtain ⟨x, hx, hxl⟩ := mem_closure_iff_seq_limit.1 hξ
  choose V hVm hVT using hx
  let F (n : ℕ) : Lp (EuclideanSpace ℝ (Fin d)) 2 (P.prod lebesgueNNReal) := (hVm n).toLp
  have hdist {η ζ : Lp ℝ 2 P} {U U' : Fin d → ℝ≥0 → Ω → ℝ} (hU : MemLp (integrandVec U) 2 (P.prod lebesgueNNReal))
      (hU' : MemLp (integrandVec U') 2 (P.prod lebesgueNNReal)) (h : IsTerminalIntegral 𝓕 P W U η)
      (h' : IsTerminalIntegral 𝓕 P W U' ζ) : dist η ζ = dist hU.toLp hU'.toLp := by
    have h1 := hlin h h' 1 (-1)
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
    congr 1
    have e : (1 : ℝ) • η + (-1 : ℝ) • ζ = η - ζ := by rw [one_smul, neg_one_smul, sub_eq_add_neg]
    rw [e] at h1
    rw [IsTerminalIntegral.eLpNorm_eq h𝓕 hWW h1 (memLp_integrandVec_linear hU hU' 1 (-1)) (Lp.aestronglyMeasurable _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub hU.toLp hU'.toLp, hU.coeFn_toLp, hU'.coeFn_toLp] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    ext k
    simp [integrandVec, sub_eq_add_neg]
  have hF : CauchySeq F := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have := cauchySeq_iff_tendsto_dist_atTop_0.1 hxl.cauchySeq
    refine this.congr fun n ↦ ?_
    exact hdist (hVm n.1) (hVm n.2) (hVT n.1) (hVT n.2)
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hF
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  let U : Fin d → ℝ≥0 → Ω → ℝ := fun k t ω ↦ limUnder atTop fun i ↦ V (ns i) k t ω
  have hUp (k : Fin d) : IsStronglyProgressive 𝓕 (U k) := fun t ↦ by
    letI measurableSpaceProgressive : MeasurableSpace (Set.Iic t × Ω) :=
      Subtype.instMeasurableSpace.prod (𝓕 t)
    exact StronglyMeasurable.limUnder fun i ↦ IsTerminalIntegral.isStronglyProgressive (hVT (ns i)) k t
  have hUf : integrandVec U =ᵐ[P.prod lebesgueNNReal] f := by
    filter_upwards [hae, ae_all_iff.2 fun n ↦ (hVm n).coeFn_toLp] with p h1 h2
    ext k
    refine Tendsto.limUnder_eq ?_
    have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.tendsto _).comp h1
    refine h3.congr fun i ↦ ?_
    have h4 : F (ns i) p = integrandVec (V (ns i)) p := h2 (ns i)
    simp only [Function.comp_apply, h4]
    rfl
  have hUm : MemLp (integrandVec U) 2 (P.prod lebesgueNNReal) := (memLp_congr_ae hUf).2 (Lp.memLp f)
  obtain ⟨ζ, hζ, hT⟩ := exists_isTerminalIntegral_of_lintegral_lt_top h𝓕 hW hWW hUp ((memLp_integrandVec_iff hUp).1 hUm)
  have hT' : IsTerminalIntegral 𝓕 P W U hζ.toLp := IsTerminalIntegral.congr hT hζ.coeFn_toLp.symm
  have hUF : hUm.toLp = f := Lp.ext (hUm.coeFn_toLp.trans hUf)
  have hlim : Tendsto x atTop (𝓝 hζ.toLp) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine (tendsto_iff_dist_tendsto_zero.1 hf).congr fun n ↦ ?_
    rw [hdist (hVm n) hUm (hVT n) hT', hUF]
  rw [tendsto_nhds_unique hxl hlim]
  exact ⟨U, hUm, hT'⟩

/-- [kallenberg2021], Lemma 19.12: a terminal integral of integrands of finite energy is square
integrable, with mean `0`. -/
theorem IsTerminalIntegral.memLp_and_integral_eq_zero (h𝓕 : 𝓕.IsCompleteFor P) {W V : Fin d → ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (hWW : ∀ k l, IsCovariation 𝓕 P (W k) (W l) fun t _ ↦ if k = l then (t : ℝ) else 0)
    (h : IsTerminalIntegral 𝓕 P W V ξ) (hV : MemLp (integrandVec V) 2 (P.prod lebesgueNNReal)) :
    MemLp ξ 2 P ∧ ∫ ω, ξ ω ∂P = 0 := by
  have hE := (memLp_integrandVec_iff (IsTerminalIntegral.isStronglyProgressive h)).1 hV
  obtain ⟨J, hJ, hl⟩ := h
  have hM := (isL2BoundedContinuousMartingale_sum_isStochasticIntegral h𝓕 hWW hJ hE).1
  constructor
  · obtain ⟨ζ, hζ, hζl, -⟩ := exists_terminal_of_isL2BoundedContinuousMartingale hM
    refine (memLp_congr_ae ?_).1 hζ
    filter_upwards [hζl, hl] with ω h1 h2 using tendsto_nhds_unique h1 h2
  · rw [← integral_condExp (𝓕.le 0), ← integral_congr_ae (IsL2BoundedContinuousMartingale.condExp_eq hM hl 0),
      integral_congr_ae hM.zero, integral_zero]

set_option linter.style.haveILetI false in
omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A terminal integral is almost surely equal to a variable measurable for `𝓕_∞`. -/
theorem IsTerminalIntegral.aestronglyMeasurable {W V : Fin d → ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (h : IsTerminalIntegral 𝓕 P W V ξ) : AEStronglyMeasurable[⨆ t, 𝓕 t] ξ P := by
  obtain ⟨J, hJ, hl⟩ := h
  refine ⟨fun ω ↦ limUnder atTop fun n : ℕ ↦ ∑ k, J k n ω, ?_, ?_⟩
  · letI measurableSpaceTerminal : MeasurableSpace Ω := ⨆ t, 𝓕 t
    refine StronglyMeasurable.limUnder fun n ↦ Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_
    exact ((hJ k).isContinuousLocalMartingale.stronglyAdapted n).mono (le_iSup (fun t ↦ 𝓕 t) (n : ℝ≥0))
  · filter_upwards [hl] with ω hω
    exact (Tendsto.limUnder_eq (hω.comp tendsto_natCast_atTop_atTop)).symm

end Range

/-! ### Complex exponentials -/

section Exponentials

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}

/-- The integral of the indicator of `(0, s]` is the stopped increment. -/
theorem isStochasticIntegral_indicator_Ioc (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (s : ℝ≥0) :
    ∃ J : ℝ≥0 → Ω → ℝ, IsStochasticIntegral 𝓕 P M (fun t _ ↦ (Set.Ioc 0 s).indicator (fun _ ↦ (1 : ℝ)) t) J ∧
      ∀ ω t, s ≤ t → J t ω = M s ω - M 0 ω := by
  let V : StepProcess 𝓕 :=
    { length := 1
      time := fun k _ ↦ if k = 0 then ((0 : ℝ≥0) : WithTop ℝ≥0) else (s : WithTop ℝ≥0)
      coeff := fun _ _ ↦ 1
      isStoppingTime := fun k ↦ by
        by_cases hk : k = 0
        · simpa only [hk, ite_true] using isStoppingTime_const 𝓕 (0 : ℝ≥0)
        · simpa only [hk, ite_false] using isStoppingTime_const 𝓕 s
      mono := fun _ a b hab ↦ by
        by_cases ha : a = 0
        · simp [ha]
        · have hb : b ≠ 0 := fun h ↦ ha (le_antisymm (h ▸ hab) (Fin.zero_le _))
          simp only [ite_eq_right ha, ite_eq_right hb]
          exact le_rfl
      measurable_coeff := fun _ ↦ measurable_const }
  refine ⟨V.integral M, ?_, fun ω t ht ↦ ?_⟩
  · have h := isStochasticIntegral_stepProcess h𝓕 hM V
    have e : V.toProcess = fun t _ ↦ (Set.Ioc 0 s).indicator (fun _ ↦ (1 : ℝ)) t := by
      funext t ω
      simp only [StepProcess.toProcess, V, Fin.sum_univ_one]
      by_cases ht : t ∈ Set.Ioc 0 s
      · rw [Set.indicator_of_mem ht]
        exact Set.indicator_of_mem (s := {_ω' : Ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < t ∧ (t : WithTop ℝ≥0) ≤ s}) (a := ω)
          ⟨WithTop.coe_lt_coe.2 ht.1, WithTop.coe_le_coe.2 ht.2⟩ fun _ ↦ (1 : ℝ)
      · rw [Set.indicator_of_notMem ht]
        exact Set.indicator_of_notMem (s := {_ω' : Ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < t ∧ (t : WithTop ℝ≥0) ≤ s}) (a := ω)
          (fun h ↦ ht ⟨WithTop.coe_lt_coe.1 h.1, WithTop.coe_le_coe.1 h.2⟩) fun _ ↦ (1 : ℝ)
    rwa [e] at h
  · have h1 : stoppedProcess M (fun _ ↦ (s : WithTop ℝ≥0)) t ω = M s ω := by
      rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (s : WithTop ℝ≥0)) (WithTop.coe_le_coe.2 ht)]
      rfl
    have h0 : stoppedProcess M (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) t ω = M 0 ω := by
      rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) (WithTop.coe_le_coe.2 zero_le)]
      rfl
    simp only [StepProcess.integral, V, Fin.sum_univ_one, one_mul]
    simpa using congrArg₂ (· - ·) h1 h0

/-- The integral of a deterministic step function. -/
theorem exists_isStochasticIntegral_sum_indicator (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (T : Finset ℝ≥0) (c : ℝ≥0 → ℝ) :
    ∃ J : ℝ≥0 → Ω → ℝ,
      IsStochasticIntegral 𝓕 P M (fun t _ ↦ ∑ s ∈ T, c s * (Set.Ioc 0 s).indicator (fun _ ↦ (1 : ℝ)) t) J ∧
        ∀ ω, ∀ᶠ t in atTop, J t ω = ∑ s ∈ T, c s * (M s ω - M 0 ω) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨J, hJ, -⟩ := isStochasticIntegral_indicator_Ioc h𝓕 hM 0
    refine ⟨_, by simpa using isStochasticIntegral_linear_integrand h𝓕 hJ hJ 0 0, fun ω ↦ ?_⟩
    simp
  | insert a T ha ih =>
    obtain ⟨J, hJ, hJv⟩ := ih
    obtain ⟨K, hK, hKv⟩ := isStochasticIntegral_indicator_Ioc h𝓕 hM a
    refine ⟨fun t ω ↦ c a * K t ω + 1 * J t ω, ?_, fun ω ↦ ?_⟩
    · have h := isStochasticIntegral_linear_integrand h𝓕 hK hJ (c a) 1
      simpa only [Finset.sum_insert ha, one_mul] using h
    · filter_upwards [hJv ω, eventually_ge_atTop a] with t h1 h2
      rw [h1, hKv ω t h2, Finset.sum_insert ha, one_mul]

/-- [kallenberg2021], Lemma 19.12: the integral of a bounded continuous process `U` against
`∑_k V^k · W^k` is `∑_k (U V^k) · W^k`, and if it converges its limit is the terminal integral of
integrands of finite energy. -/
theorem exists_isTerminalIntegral_of_isSemimartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {W V J : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsContinuousLocalMartingale 𝓕 P (W k))
    (hWW : ∀ k l, IsCovariation 𝓕 P (W k) (W l) fun t _ ↦ if k = l then (t : ℝ) else 0)
    (hJ : ∀ k, IsStochasticIntegral 𝓕 P (W k) (V k) (J k)) (hV : MemLp (integrandVec V) 2 (P.prod lebesgueNNReal))
    {U I : ℝ≥0 → Ω → ℝ} (hU : StronglyAdapted 𝓕 U) (hUc : ∀ᵐ ω ∂P, Continuous fun t ↦ U t ω) {C : ℝ}
    (hUC : ∀ᵐ ω ∂P, ∀ t, |U t ω| ≤ C) (hI : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ ∑ k, J k t ω) U I) {ζ : Ω → ℝ}
    (hζ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ I t ω) atTop (𝓝 (ζ ω))) :
    ∃ V' : Fin d → ℝ≥0 → Ω → ℝ, MemLp (integrandVec V') 2 (P.prod lebesgueNNReal) ∧ IsTerminalIntegral 𝓕 P W V' ζ := by
  have hC0 : 0 ≤ C := by
    obtain ⟨ω, hω⟩ := hUC.exists
    exact (abs_nonneg _).trans (hω 0)
  obtain ⟨U', hU', hU'c, hUU'⟩ := exists_continuous_indistinguishable_of_ae h𝓕 hU hUc (p := fun x ↦ ∀ t, |x t| ≤ C)
    (fun _ ↦ by simpa using hC0) hUC
  have hU'p : IsStronglyProgressive 𝓕 U' := isStronglyProgressive_of_isRightContinuous hU'
    fun ω ↦ (hU'c ω).1.isRightContinuous
  have hVp (k) := (hJ k).integrand.isStronglyProgressive
  have hp (k : Fin d) : IsStronglyProgressive 𝓕 (fun t ω ↦ U' t ω * V k t ω) := hU'p.mul (hVp k)
  have hm : MemLp (integrandVec fun k t ω ↦ U' t ω * V k t ω) 2 (P.prod lebesgueNNReal) := by
    refine MemLp.of_le_mul (c := C) hV (measurable_integrandVec hp).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have e : integrandVec (fun k t ω ↦ U' t ω * V k t ω) p = U' p.2 p.1 • integrandVec V p := by
      ext k
      simp [integrandVec]
    rw [e, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hU'c p.1).2 p.2) (norm_nonneg _)
  have hint := isMartingaleIntegrand_of_lintegral_lt_top h𝓕 hW hWW hp ((memLp_integrandVec_iff hp).1 hm)
  choose K hK _ using fun k ↦ exists_isStochasticIntegral h𝓕 (hW k) (hint k)
  have hK' (k : Fin d) : IsSemimartingaleIntegral 𝓕 P (J k) U' (K k) :=
    (IsSemimartingaleIntegral.chain h𝓕 (fun t ↦ (hU' t).measurable) (.of_forall fun ω ↦ (hU'c ω).1)
      (((isSemimartingaleIntegral_special_cases h𝓕).1 _ (hW k) (hJ k).integrand).2 (hJ k)) (K k)).2
      (((isSemimartingaleIntegral_special_cases h𝓕).1 _ (hW k) (hint k)).2 (hK k))
  have hsum := isSemimartingaleIntegral_finset_sum_integrator h𝓕 Finset.univ (fun t ↦ (hU' t).measurable)
    (.of_forall fun ω ↦ (hU'c ω).1) fun k _ ↦ hK' k
  have hind := isSemimartingaleIntegral_unique h𝓕 (IsSemimartingaleIntegral.congr_integrand_ae_all hI hUU') hsum
  refine ⟨_, hm, K, hK, ?_⟩
  filter_upwards [hζ, hind] with ω h1 h2
  exact h1.congr h2

/-- [kallenberg2021], Lemma 19.12, the exponentials: let `N = ∑_k V^k · W^k` for deterministic `V k`
of finite energy, with terminal variable `η`. For some constant `a > 0`, the variables `a sin η` and
`1 - a cos η` are terminal integrals of integrands of finite energy. -/
theorem exists_isTerminalIntegral_sin_cos (h𝓕 : 𝓕.IsCompleteFor P) {W J : Fin d → ℝ≥0 → Ω → ℝ} {v : Fin d → ℝ≥0 → ℝ}
    (hW : ∀ k, IsContinuousLocalMartingale 𝓕 P (W k))
    (hWW : ∀ k l, IsCovariation 𝓕 P (W k) (W l) fun t _ ↦ if k = l then (t : ℝ) else 0)
    (hJ : ∀ k, IsStochasticIntegral 𝓕 P (W k) (fun t _ ↦ v k t) (J k)) (hv : ∀ k, MemLp (v k) 2 lebesgueNNReal)
    {η : Ω → ℝ} (hη : ∀ᵐ ω ∂P, Tendsto (fun t ↦ ∑ k, J k t ω) atTop (𝓝 (η ω))) :
    ∃ a : ℝ, 0 < a ∧
      (∃ V : Fin d → ℝ≥0 → Ω → ℝ, MemLp (integrandVec V) 2 (P.prod lebesgueNNReal) ∧
        IsTerminalIntegral 𝓕 P W V fun ω ↦ a * Real.sin (η ω)) ∧
      ∃ V : Fin d → ℝ≥0 → Ω → ℝ, MemLp (integrandVec V) 2 (P.prod lebesgueNNReal) ∧
        IsTerminalIntegral 𝓕 P W V fun ω ↦ 1 - a * Real.cos (η ω) := by
  obtain ⟨hN, hN0, hQ⟩ := isCovariation_sum_isStochasticIntegral h𝓕 hWW hJ
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ k, J k t ω
  let Q : ℝ≥0 → Ω → ℝ := fun t _ ↦ ∑ k, ∫ s in Set.Ioc 0 t, v k s ^ 2 ∂lebesgueNNReal
  let q : ℝ≥0 → ℝ := fun t ↦ ∑ k, ∫ s in Set.Ioc 0 t, v k s ^ 2 ∂lebesgueNNReal
  have hsq (k : Fin d) : Integrable (fun s ↦ v k s ^ 2) lebesgueNNReal := (hv k).integrable_sq
  have hqm : Monotone q := fun s t hst ↦ Finset.sum_le_sum fun k _ ↦
    setIntegral_mono_set (hsq k).integrableOn (.of_forall fun _ ↦ sq_nonneg _) (Set.Ioc_subset_Ioc_right hst).eventuallyLE
  have hqb : BddAbove (Set.range q) := by
    refine ⟨∑ k, ∫ s, v k s ^ 2 ∂lebesgueNNReal, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact Finset.sum_le_sum fun k _ ↦ setIntegral_le_integral (hsq k) (.of_forall fun _ ↦ sq_nonneg _)
  have hql : Tendsto q atTop (𝓝 (⨆ t, q t)) := tendsto_atTop_ciSup hqm hqb
  obtain ⟨hE, Jc, ⟨I₁, I₂, I₃, I₄, h1, h2, h3, h4, hJc⟩, hind⟩ := isContinuousLocalMartingale_complexExponential h𝓕 hN hN0 hQ
  let E : ℝ≥0 → Ω → ℂ := complexExponential N Q
  have hEad := hE.stronglyAdapted
  have hEre : StronglyAdapted 𝓕 fun t ω ↦ (E t ω).re := fun t ↦ Complex.continuous_re.comp_stronglyMeasurable (hEad t)
  have hEim : StronglyAdapted 𝓕 fun t ω ↦ (E t ω).im := fun t ↦ Complex.continuous_im.comp_stronglyMeasurable (hEad t)
  have hErc : ∀ᵐ ω ∂P, Continuous fun t ↦ (E t ω).re := hE.continuous.mono fun ω h ↦ Complex.continuous_re.comp h
  have hEic : ∀ᵐ ω ∂P, Continuous fun t ↦ (E t ω).im := hE.continuous.mono fun ω h ↦ Complex.continuous_im.comp h
  have hnorm (t : ℝ≥0) (ω : Ω) : ‖E t ω‖ ≤ Real.exp ((⨆ t, q t) / 2) := by
    have : ‖E t ω‖ = Real.exp (q t / 2) := by
      simp only [E, complexExponential, Complex.norm_exp]
      congr 1
      simp [Q, q]
    rw [this, Real.exp_le_exp]
    linarith [le_ciSup hqb t]
  have hzero {U : ℝ≥0 → Ω → ℝ} (hU : StronglyAdapted 𝓕 U) (hUc : ∀ᵐ ω ∂P, Continuous fun t ↦ U t ω) {I : ℝ≥0 → Ω → ℝ}
      (hI : IsSemimartingaleIntegral 𝓕 P (fun _ _ ↦ 0) U I) : ∀ᵐ ω ∂P, ∀ t, I t ω = 0 := by
    have h := isSemimartingaleIntegral_finset_sum_integrator h𝓕 (∅ : Finset (Fin d)) (X := J) (J := J)
      (fun t ↦ (hU t).measurable) hUc (by simp)
    simp only [Finset.sum_empty] at h
    exact isSemimartingaleIntegral_unique h𝓕 hI h
  have hI₂ := hzero hEim hEic (by simpa only [Complex.ofReal_im] using h2)
  have hI₃ := hzero hEre hErc (by simpa only [Complex.ofReal_im] using h3)
  have hkey : ∀ᵐ ω ∂P, ∀ t, I₁ t ω = (E t ω).im ∧ I₄ t ω = 1 - (E t ω).re := by
    filter_upwards [hI₂, hI₃, hJc, hind] with ω e2 e3 e4 e5 t
    have h := e5 t
    rw [e4 t, e2 t, e3 t] at h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp at hr hi
    exact ⟨hi.symm, by linarith⟩
  let a : ℝ := Real.exp ((⨆ t, q t) / 2)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ E t ω) atTop (𝓝 (Complex.exp (Complex.I * η ω + ((⨆ t, q t : ℝ) : ℂ) / 2))) := by
    filter_upwards [hη] with ω hω
    refine (Complex.continuous_exp.tendsto _).comp (Tendsto.add ?_ ?_)
    · exact ((Complex.continuous_ofReal.tendsto _).comp hω).const_mul _
    · exact ((Complex.continuous_ofReal.tendsto _).comp hql).div_const _
  have hval (x : ℝ) : Complex.exp (Complex.I * x + ((⨆ t, q t : ℝ) : ℂ) / 2) =
      ((a * Real.cos x : ℝ) : ℂ) + ((a * Real.sin x : ℝ) : ℂ) * Complex.I := by
    have e : ((⨆ t, q t : ℝ) : ℂ) / 2 = (((⨆ t, q t) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.exp_add, mul_comm Complex.I, Complex.exp_mul_I, e, ← Complex.ofReal_exp]
    change _ * ((a : ℝ) : ℂ) = _
    push_cast
    ring
  have hVm : MemLp (integrandVec fun k t (_ : Ω) ↦ v k t) 2 (P.prod lebesgueNNReal) := by
    refine (memLp_integrandVec_iff fun k ↦ (hJ k).integrand.isStronglyProgressive).2 ?_
    rw [lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum' _ fun k _ ↦ (hv k).aestronglyMeasurable.enorm.pow_const 2]
    refine ENNReal.sum_lt_top.2 fun k _ ↦ ?_
    have h : eLpNorm (v k) 2 lebesgueNNReal ^ 2 = ∫⁻ s, ‖v k s‖ₑ ^ 2 ∂lebesgueNNReal := by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (f := v k) (μ := lebesgueNNReal) (p := 2) two_ne_zero
        (hv k).aestronglyMeasurable
    rw [← h]
    exact ENNReal.pow_lt_top (hv k).eLpNorm_lt_top
  refine ⟨a, Real.exp_pos _, ?_, ?_⟩
  · refine exists_isTerminalIntegral_of_isSemimartingaleIntegral h𝓕 hW hWW hJ hVm hEre hErc
      (.of_forall fun ω t ↦ (Complex.abs_re_le_norm _).trans (hnorm t ω)) (by simpa only [Complex.ofReal_re] using h1) ?_
    · filter_upwards [hlim, hkey] with ω e1 e2
      have h := (Complex.continuous_im.tendsto _).comp e1
      rw [hval] at h
      simp at h
      exact h.congr fun t ↦ ((e2 t).1).symm
  · refine exists_isTerminalIntegral_of_isSemimartingaleIntegral h𝓕 hW hWW hJ hVm hEim hEic
      (.of_forall fun ω t ↦ (Complex.abs_im_le_norm _).trans (hnorm t ω)) (by simpa only [Complex.ofReal_re] using h4) ?_
    · filter_upwards [hlim, hkey] with ω e1 e2
      have h := (Complex.continuous_re.tendsto _).comp e1
      rw [hval] at h
      simp at h
      exact (h.const_sub 1).congr fun t ↦ ((e2 t).2).symm

end Exponentials

/-! ### Variables determined by characteristic functions -/

section Density

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- Continuous linear forms on a finite power of a Euclidean space, in coordinates. -/
private lemma exists_coeff_restrict_euclidean (I : Finset ℝ≥0) (L : (I → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) :
    ∃ c : ℝ≥0 → Fin d → ℝ, ∀ x : ℝ≥0 → EuclideanSpace ℝ (Fin d), L (fun i : I ↦ x i) = ∑ k, ∑ t ∈ I, c t k * x t k := by
  classical
  refine ⟨fun t k ↦ if ht : t ∈ I then L (Pi.single ⟨t, ht⟩ (EuclideanSpace.single k 1)) else 0, fun x ↦ ?_⟩
  have h1 : (fun i : I ↦ x i) = ∑ i : I, ∑ k, x i k • Pi.single i (EuclideanSpace.single k (1 : ℝ)) := by
    funext j
    ext l
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Pi.single_apply]
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb.symm]
    · simp
  rw [Finset.sum_comm, ← Finset.sum_coe_sort I, h1, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  simp

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Lemma 19.12, the characteristic functions: if
`E (η exp (i ∑_k ∑_t c_{t, k} X_t^k)) = 0` for all finite sums, then `η` has integral `0` on every
event of the σ-field generated by the process `X`. -/
theorem setIntegral_eq_zero_of_forall_integral_exp {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ t, Measurable (X t))
    {η : Ω → ℝ} (hη : Integrable η P)
    (h : ∀ (I : Finset ℝ≥0) (c : ℝ≥0 → Fin d → ℝ),
      ∫ ω, (η ω : ℂ) * Complex.exp (Complex.I * (∑ k, ∑ t ∈ I, c t k * X t ω k : ℝ)) ∂P = 0)
    {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance] A) :
    ∫ ω in A, η ω ∂P = 0 := by
  let Y : Ω → ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun ω t ↦ X t ω
  have hY : Measurable Y := measurable_pi_iff.2 hX
  let μ : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (η ω)
  let ν : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (-η ω)
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hη.2
  have hν : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hη.neg.2
  have hmap : μ.map Y = ν.map Y := by
    refine IsProjectiveLimit.unique (P := fun I : Finset ℝ≥0 ↦ (ν.map Y).map I.restrict) (fun I ↦ ?_) fun _ ↦ rfl
    have hr : Measurable (I.restrict (π := fun _ ↦ EuclideanSpace ℝ (Fin d))) := Finset.measurable_restrict I
    change (μ.map Y).map I.restrict = (ν.map Y).map I.restrict
    rw [Measure.map_map hr hY, Measure.map_map hr hY]
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    obtain ⟨c, hc⟩ := exists_coeff_restrict_euclidean I L
    let g : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * (∑ k, ∑ t ∈ I, c t k * X t ω k : ℝ))
    have hgm : Measurable g := by
      have : Measurable fun ω ↦ ∑ k, ∑ t ∈ I, c t k * X t ω k := by
        refine Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_sum _ fun t _ ↦ ?_
        exact ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp (hX t)).const_mul _
      exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp this).const_mul _)
    have hgn (ω : Ω) : ‖g ω‖ ≤ 1 := (Complex.norm_exp_I_mul_ofReal _).le
    have e (ρ : Measure Ω) : charFunDual (ρ.map (I.restrict ∘ Y)) L = ∫ ω, g ω ∂ρ := by
      rw [charFunDual_apply, integral_map (hr.comp hY).aemeasurable (by fun_prop)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      have := hc fun t ↦ X t ω
      simp only [g, ← this, mul_comm Complex.I]
      rfl
    have hi {f : Ω → ℝ} (hf : Integrable f P) : Integrable (fun ω ↦ (ENNReal.ofReal (f ω)).toReal • g ω) P := by
      have h1 : Integrable (fun ω ↦ (ENNReal.ofReal (f ω)).toReal) P := by
        simpa only [ENNReal.toReal_ofReal'] using hf.pos_part
      exact h1.smul_bdd 1 hgm.aestronglyMeasurable (.of_forall hgn)
    have e1 : ∫ ω, g ω ∂μ = ∫ ω, (ENNReal.ofReal (η ω)).toReal • g ω ∂P :=
      integral_withDensity_eq_integral_toReal_smul₀ hη.aemeasurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g
    have e2 : ∫ ω, g ω ∂ν = ∫ ω, (ENNReal.ofReal ((-η) ω)).toReal • g ω ∂P :=
      integral_withDensity_eq_integral_toReal_smul₀ hη.neg.aemeasurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g
    rw [e, e, e1, e2, ← sub_eq_zero, ← integral_sub (hi hη) (hi hη.neg), ← h I c]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [ENNReal.toReal_ofReal', ← sub_smul, Pi.neg_apply]
    rw [max_zero_sub_eq_self, Complex.real_smul]
  obtain ⟨D, hD, rfl⟩ := hA
  have h1 : μ.map Y D = ν.map Y D := by rw [hmap]
  rw [Measure.map_apply hY hD, Measure.map_apply hY hD, withDensity_apply _ (hY hD), withDensity_apply _ (hY hD)] at h1
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hη.integrableOn]
  exact sub_eq_zero.2 (congrArg ENNReal.toReal h1)

omit [IsProbabilityMeasure P] in
/-- For the complete filtration induced by `X`, every event of `𝓕_∞` is almost surely equal to an
event of the σ-field of `X`. -/
theorem exists_ae_eq_of_measurableSet_iSup {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P X) (hX : ∀ t, Measurable (X t)) {A : Set Ω} (hA : MeasurableSet[⨆ t, 𝓕 t] A) :
    ∃ C, MeasurableSet[MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance] C ∧ A =ᵐ[P] C := by
  have hY : MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance ≤ m := (measurable_pi_iff.2 hX).comap_le
  have hle : ⨆ t, (𝓕 t : MeasurableSpace Ω) ≤ P.completionWithin _ hY := by
    refine iSup_le fun t ↦ ?_
    rw [h𝓕.eq_sup t]
    refine sup_le (iSup₂_le fun s _ ↦ le_trans ?_ (P.le_completionWithin _ hY)) (MeasurableSpace.generateFrom_le fun N hN ↦ ?_)
    · rintro _ ⟨D, hD, rfl⟩
      exact ⟨(fun x ↦ x s) ⁻¹' D, measurable_pi_apply s hD, rfl⟩
    · exact ⟨∅, @MeasurableSet.empty Ω (MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance), ae_eq_empty.2 hN⟩
  exact hle A hA

/-- A variable measurable for `𝓕_∞` with integral `0` on the events of the σ-field of `X` vanishes.
-/
theorem ae_eq_zero_of_forall_setIntegral_comap {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P X) (hX : ∀ t, Measurable (X t)) {η : Ω → ℝ} (hη : Integrable η P)
    (hηm : AEStronglyMeasurable[⨆ t, 𝓕 t] η P)
    (h : ∀ A, MeasurableSet[MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance] A → ∫ ω in A, η ω ∂P = 0) :
    η =ᵐ[P] 0 := by
  have hle : ⨆ t, (𝓕 t : MeasurableSpace Ω) ≤ m := iSup_le fun t ↦ 𝓕.le t
  have h1 := condExp_of_aestronglyMeasurable' hle hηm hη
  refine h1.symm.trans (EventuallyEq.symm ?_)
  refine ae_eq_condExp_of_forall_setIntegral_eq hle hη (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_)
    (stronglyMeasurable_zero.aestronglyMeasurable)
  obtain ⟨C, hC, hAC⟩ := exists_ae_eq_of_measurableSet_iSup h𝓕 hX hA
  rw [setIntegral_congr_set (f := η) hAC, h C hC]
  simp

end Density

/-! ### The representation -/

section Representation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {d : ℕ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- The coordinates of an `𝓕`-Brownian motion are continuous local martingales, strongly orthogonal,
with bracket `t`. -/
theorem isCovariation_coord_of_isFiltrationBrownianVec [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hB : IsFiltrationBrownianVec 𝓕 P B) :
    (∀ k, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ B t ω k) ∧
      ∀ k l, IsCovariation 𝓕 P (fun t ω ↦ B t ω k) (fun t ω ↦ B t ω l) fun t _ ↦ if k = l then (t : ℝ) else 0 := by
  have hiso := (isIsotropicWithRate_brownian h𝓕).1 d B hB
  refine ⟨(isContinuousLocalMartingale_euclidean_iff h𝓕).1 hiso.isContinuousLocalMartingale, fun k l ↦ ?_⟩
  by_cases h : k = l
  · subst h
    simpa only [ite_true] using hiso.isCovariation_self k
  · simpa only [ite_eq_right h] using hiso.isCovariation_of_ne k l h

/-- [kallenberg2021], Lemma 19.12, the density: a centered variable of `L²(𝓕_∞)` orthogonal to all
terminal integrals of integrands of finite energy vanishes. -/
theorem ae_eq_zero_of_forall_integral_mul_isTerminalIntegral (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    {z : Ω → ℝ} (hzm : AEStronglyMeasurable[⨆ t, 𝓕 t] z P) (hz : Integrable z P) (hz0 : ∫ ω, z ω ∂P = 0)
    (h : ∀ (V : Fin d → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ), MemLp (integrandVec V) 2 (P.prod lebesgueNNReal) →
      IsTerminalIntegral 𝓕 P (fun k t ω ↦ B t ω k) V ζ → ∫ ω, z ω * ζ ω ∂P = 0) : z =ᵐ[P] 0 := by
  obtain ⟨hc, hrc, hBF⟩ := isRightContinuous_of_isCompleteInducedFiltration hB h𝓕
  obtain ⟨hW, hWW⟩ := isCovariation_coord_of_isFiltrationBrownianVec hc hBF
  have hBm (t : ℝ≥0) : Measurable (B t) := (hBF.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl
  refine ae_eq_zero_of_forall_setIntegral_comap h𝓕 hBm hz hzm fun A hA ↦
    setIntegral_eq_zero_of_forall_integral_exp hBm hz (fun I c ↦ ?_) hA
  choose J hJ hJv using fun k ↦ exists_isStochasticIntegral_sum_indicator hc (hW k) I fun t ↦ c t k
  let S : Ω → ℝ := fun ω ↦ ∑ k, ∑ t ∈ I, c t k * B t ω k
  have hS : Measurable S := by
    refine Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_sum _ fun t _ ↦ ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp (hBm t)).const_mul _
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ ∑ k, J k t ω) atTop (𝓝 (S ω)) := by
    filter_upwards [ae_all_iff.2 fun k ↦ (hB.isBrownianReal k).eval_zero_ae_eq_zero] with ω h0
    refine tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [hJv k ω] with t ht
    rw [ht]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [h0 k, sub_zero]
  have hv (k : Fin d) : MemLp (fun t ↦ ∑ s ∈ I, c s k * (Set.Ioc 0 s).indicator (fun _ ↦ (1 : ℝ)) t) 2 lebesgueNNReal := by
    have hs (s : ℝ≥0) : MemLp (fun t ↦ c s k * (Set.Ioc 0 s).indicator (fun _ ↦ (1 : ℝ)) t) 2 lebesgueNNReal := by
      have hfin : lebesgueNNReal (Set.Ioc 0 s) ≠ ∞ := by
        rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        simp
      have h1 : MemLp ((Set.Ioc 0 s).indicator fun _ ↦ (1 : ℝ)) 2 lebesgueNNReal :=
        memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr hfin)
      exact h1.const_mul (c s k)
    exact memLp_finsetSum (f := fun s t ↦ c s k * (Set.Ioc 0 s).indicator (fun _ ↦ (1 : ℝ)) t) I fun s _ ↦ hs s
  obtain ⟨a, ha, ⟨V₁, hV₁, hT₁⟩, V₂, hV₂, hT₂⟩ := exists_isTerminalIntegral_sin_cos hc hW hWW hJ hv hlim
  have hsi : Integrable (fun ω ↦ z ω * Real.sin (S ω)) P :=
    hz.mul_bdd (c := 1) (Real.measurable_sin.comp hS).aestronglyMeasurable (.of_forall fun ω ↦ Real.abs_sin_le_one _)
  have hco : Integrable (fun ω ↦ z ω * Real.cos (S ω)) P :=
    hz.mul_bdd (c := 1) (Real.measurable_cos.comp hS).aestronglyMeasurable (.of_forall fun ω ↦ Real.abs_cos_le_one _)
  have h1 : ∫ ω, z ω * Real.sin (S ω) ∂P = 0 := by
    have h2 := h V₁ _ hV₁ hT₁
    have e : (fun ω ↦ z ω * (a * Real.sin (S ω))) = fun ω ↦ a * (z ω * Real.sin (S ω)) := by
      funext ω
      ring
    rw [e, integral_const_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left ha.ne'
  have h2 : ∫ ω, z ω * Real.cos (S ω) ∂P = 0 := by
    have h2 := h V₂ _ hV₂ hT₂
    have e : (fun ω ↦ z ω * (1 - a * Real.cos (S ω))) = fun ω ↦ z ω - a * (z ω * Real.cos (S ω)) := by
      funext ω
      ring
    rw [e, integral_sub hz (hco.const_mul a), integral_const_mul, hz0, zero_sub, neg_eq_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left ha.ne'
  have e (ω : Ω) : (z ω : ℂ) * Complex.exp (Complex.I * (∑ k, ∑ t ∈ I, c t k * B t ω k : ℝ)) =
      ((z ω * Real.cos (S ω) : ℝ) : ℂ) + ((z ω * Real.sin (S ω) : ℝ) : ℂ) * Complex.I := by
    change (z ω : ℂ) * Complex.exp (Complex.I * (S ω : ℝ)) = _
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    push_cast
    ring
  simp_rw [e]
  rw [integral_add hco.ofReal (hsi.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    h1, h2]
  simp

/-- [kallenberg2021], Lemma 19.12, existence: a centered variable of `L²(𝓕_∞)` is a terminal
integral of integrands of finite energy. -/
theorem exists_isTerminalIntegral_of_memLp (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {ξ : Ω → ℝ}
    (hξm : AEStronglyMeasurable[⨆ t, 𝓕 t] ξ P) (hξ : MemLp ξ 2 P) (hξ0 : ∫ ω, ξ ω ∂P = 0) :
    ∃ V : Fin d → ℝ≥0 → Ω → ℝ, MemLp (integrandVec V) 2 (P.prod lebesgueNNReal) ∧
      IsTerminalIntegral 𝓕 P (fun k t ω ↦ B t ω k) V ξ := by
  obtain ⟨hc, hrc, hBF⟩ := isRightContinuous_of_isCompleteInducedFiltration hB h𝓕
  obtain ⟨hW, hWW⟩ := isCovariation_coord_of_isFiltrationBrownianVec hc hBF
  obtain ⟨R, hRc, hR⟩ := exists_submodule_isTerminalIntegral hc hW hWW
  have hRcomplete : CompleteSpace R := hRc.completeSpace_coe
  obtain ⟨y, hy, z, hz, hyz⟩ := R.exists_add_mem_mem_orthogonal hξ.toLp
  obtain ⟨V, hV, hT⟩ := (hR y).1 hy
  have hyM := IsTerminalIntegral.memLp_and_integral_eq_zero hc hWW hT hV
  have hae : ∀ᵐ ω ∂P, ξ ω = y ω + z ω := by
    filter_upwards [hξ.coeFn_toLp, Lp.coeFn_add y z] with ω h1 h2
    rw [← h1, hyz, h2, Pi.add_apply]
  have hzI : Integrable z P := (Lp.memLp z).integrable one_le_two
  have hz0 : ∫ ω, z ω ∂P = 0 := by
    have h1 := integral_congr_ae hae
    rw [integral_add (hyM.1.integrable one_le_two) hzI, hyM.2, hξ0, zero_add] at h1
    exact h1.symm
  have hzm : AEStronglyMeasurable[⨆ t, 𝓕 t] z P := by
    refine (hξm.sub (IsTerminalIntegral.aestronglyMeasurable hT)).congr ?_
    filter_upwards [hae] with ω h1
    rw [Pi.sub_apply, h1, add_sub_cancel_left]
  have hzz : z =ᵐ[P] 0 := by
    refine ae_eq_zero_of_forall_integral_mul_isTerminalIntegral hB h𝓕 hzm hzI hz0 fun U ζ hU hζ ↦ ?_
    have hζ2 := (IsTerminalIntegral.memLp_and_integral_eq_zero hc hWW hζ hU).1
    have hmem : hζ2.toLp ∈ R := (hR _).2 ⟨U, hU, IsTerminalIntegral.congr hζ hζ2.coeFn_toLp.symm⟩
    have h1 := (Submodule.mem_orthogonal R z).1 hz _ hmem
    rw [L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hζ2.coeFn_toLp] with ω h2
    rw [h2]
    simp
  refine ⟨V, hV, IsTerminalIntegral.congr hT ?_⟩
  filter_upwards [hae, hzz] with ω h1 h2
  rw [h1, h2, Pi.zero_apply, add_zero]

/-- [kallenberg2021], Lemma 19.12 (Itô): let `B` be a Brownian motion in `ℝ^d` with complete induced
filtration `𝓕`, and `ξ` a square-integrable variable with mean `0`, measurable for `𝓕_∞`, that is,
equal almost surely to a function of `B`. There are processes `V k` in `L(B^k)` with
`E ∫_0^∞ |V_t|² dt < ∞` and `ξ = ∑_k ∫_0^∞ V^k dB^k` almost surely, unique almost everywhere for
`P ⊗ λ` among those with this moment condition. Moreover `E ξ² = E ∫_0^∞ |V_t|² dt`. -/
theorem exists_isTerminalIntegral_and_unique_of_memLp (hB : IsBrownianVec B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {ξ : Ω → ℝ}
    (hξm : AEStronglyMeasurable[⨆ t, 𝓕 t] ξ P) (hξ : MemLp ξ 2 P) (hξ0 : ∫ ω, ξ ω ∂P = 0) :
    (∃ V : Fin d → ℝ≥0 → Ω → ℝ, ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞ ∧
      IsTerminalIntegral 𝓕 P (fun k t ω ↦ B t ω k) V ξ) ∧
      (∀ V : Fin d → ℝ≥0 → Ω → ℝ, ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞ →
        IsTerminalIntegral 𝓕 P (fun k t ω ↦ B t ω k) V ξ →
          ∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P) ∧
        ∀ V V' : Fin d → ℝ≥0 → Ω → ℝ, ∫⁻ ω, ∫⁻ t, ∑ k, ‖V k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞ →
          ∫⁻ ω, ∫⁻ t, ∑ k, ‖V' k t ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P < ∞ → IsTerminalIntegral 𝓕 P (fun k t ω ↦ B t ω k) V ξ →
            IsTerminalIntegral 𝓕 P (fun k t ω ↦ B t ω k) V' ξ →
              ∀ k, ∀ᵐ p ∂P.prod lebesgueNNReal, V k p.2 p.1 = V' k p.2 p.1 := by
  obtain ⟨hc, hrc, hBF⟩ := isRightContinuous_of_isCompleteInducedFiltration hB h𝓕
  obtain ⟨hW, hWW⟩ := isCovariation_coord_of_isFiltrationBrownianVec hc hBF
  refine ⟨?_, fun V hV h ↦ IsTerminalIntegral.lintegral_eq hc hWW h hV,
    fun V V' hV hV' h h' k ↦ IsTerminalIntegral.ae_eq hc hWW h h' hV hV' k⟩
  obtain ⟨V, hV, hT⟩ := exists_isTerminalIntegral_of_memLp hB h𝓕 hξm hξ hξ0
  exact ⟨V, (memLp_integrandVec_iff (IsTerminalIntegral.isStronglyProgressive hT)).1 hV, hT⟩

end Representation

end Kallenberg.Internal.BrownianCalculus

