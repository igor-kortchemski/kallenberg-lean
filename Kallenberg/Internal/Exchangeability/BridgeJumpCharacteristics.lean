/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.BridgeJumpPaths
public import Kallenberg.Internal.Exchangeability.CharacteristicProductLimits
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Auxiliary results

Characteristic functions and exchangeability of the processes of formula (11) of Chapter 27.

Let `Z` be a process on `[0, 1]` with the representation of formula (11), with the random
coefficients `(α, σ, β)`.
* `integral_mul_exp_sum_inner_sub_of_isBridgeJumpRepresentationVec`: the joint characteristic
  function of the increments of `Z` over a partition of `[0, 1]`, together with the coefficients.
  The conditional characteristic function is `bridgeJumpCharFun`.
* `integral_mul_exp_sum_inner_sub_of_disjoint_of_isBridgeJumpRepresentationVec`: the same for
  disjoint intervals; it depends only on their lengths.
* `isExchangeableProcess_of_isBridgeJumpRepresentationVec`: the process `Z` is exchangeable.

The scalar forms, for `d = 1`, are deduced from the vector forms. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.LevyProcesses (realToEuclidean realToEuclidean_apply norm_realToEuclidean inner_realToEuclidean edist_realToEuclidean)

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### The conditional characteristic function -/

section CharFun

variable {d : ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- Used for [kallenberg2021], Theorem 27.10: the characteristic function of the increments of a
process of formula (11), for fixed coefficients `a`, `M`, `b`, over intervals of lengths `p k` that
fill `[0, 1]`, at the vectors `u k`. With `ū = ∑ p k • u k` and `v k = u k - ū`, it is
`exp (i ⟪ū, a⟫) * exp (-½ ∑ p k ‖Mᵀ (v k)‖²) * ∏' j, ∑ k, p k * exp (i ⟪v k, b j⟫)`. -/
noncomputable def bridgeJumpCharFun (p : κ → ℝ) (u : κ → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d))
    (M : Matrix (Fin d) (Fin d) ℝ) (b : ℕ → EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ (∑ k, p k • u k) a : ℝ) : ℂ)) *
    Complex.exp ((-(1 / 2) * ∑ k, p k * ‖Matrix.toEuclideanLin M.transpose (u k - ∑ l, p l • u l)‖ ^ 2 : ℝ) : ℂ) *
      ∏' j, ∑ k, (p k : ℂ) * Complex.exp (Complex.I * ((inner ℝ (u k - ∑ l, p l • u l) (b j) : ℝ) : ℂ))

/-- The function `bridgeJumpCharFun` depends on the family of the pairs `(p k, u k)` only up to the
order. -/
theorem bridgeJumpCharFun_comp_equiv (e : κ' ≃ κ) (p : κ → ℝ) (u : κ → EuclideanSpace ℝ (Fin d)) :
    bridgeJumpCharFun (fun k ↦ p (e k)) (fun k ↦ u (e k)) = bridgeJumpCharFun p u := by
  funext a M b
  have h1 : ∑ k, p (e k) • u (e k) = ∑ k, p k • u k := e.sum_comp fun k ↦ p k • u k
  simp only [bridgeJumpCharFun, h1]
  rw [e.sum_comp fun k ↦ p k * ‖Matrix.toEuclideanLin M.transpose (u k - ∑ l, p l • u l)‖ ^ 2]
  congr 1
  refine tprod_congr fun j ↦ ?_
  exact e.sum_comp fun k ↦ (p k : ℂ) * Complex.exp (Complex.I * ((inner ℝ (u k - ∑ l, p l • u l) (b j) : ℝ) : ℂ))

/-- The function `bridgeJumpCharFun` depends on `(p, u)` only through the averages
`∑ k, p k • g (u k)` of functions `g`. -/
private lemma bridgeJumpCharFun_congr_average {p : κ → ℝ} {u : κ → EuclideanSpace ℝ (Fin d)} {p' : κ' → ℝ}
    {u' : κ' → EuclideanSpace ℝ (Fin d)}
    (h : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (g : EuclideanSpace ℝ (Fin d) → V),
      ∑ k, p k • g (u k) = ∑ k, p' k • g (u' k)) :
    bridgeJumpCharFun p u = bridgeJumpCharFun p' u' := by
  funext a M b
  have h1 : ∑ k, p k • u k = ∑ k, p' k • u' k := h fun x ↦ x
  simp only [bridgeJumpCharFun, h1]
  have h2 := h fun x ↦ ‖Matrix.toEuclideanLin M.transpose (x - ∑ l, p' l • u' l)‖ ^ 2
  simp only [smul_eq_mul] at h2
  rw [h2]
  congr 1
  refine tprod_congr fun j ↦ ?_
  have h3 := h fun x ↦ Complex.exp (Complex.I * ((inner ℝ (x - ∑ l, p' l • u' l) (b j) : ℝ) : ℂ))
  simpa only [Complex.real_smul] using h3

/-- The function `bridgeJumpCharFun` with the infinite product replaced by the product of the first
`n` factors. -/
private noncomputable def partialCharFun (p : κ → ℝ) (u : κ → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (a : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ) (b : ℕ → EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ (∑ k, p k • u k) a : ℝ) : ℂ)) *
    Complex.exp ((-(1 / 2) * ∑ k, p k * ‖Matrix.toEuclideanLin M.transpose (u k - ∑ l, p l • u l)‖ ^ 2 : ℝ) : ℂ) *
      ∏ j ∈ Finset.range n, ∑ k, (p k : ℂ) * Complex.exp (Complex.I * ((inner ℝ (u k - ∑ l, p l • u l) (b j) : ℝ) : ℂ))

private lemma norm_partialCharFun_le_one {p : κ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (u : κ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (a : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ)
    (b : ℕ → EuclideanSpace ℝ (Fin d)) : ‖partialCharFun p u n a M b‖ ≤ 1 := by
  rw [partialCharFun, norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_prod, ← Complex.ofReal_exp,
    Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun j _ ↦ norm_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans
    (Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ norm_sum_mul_exp_le_one hp0 hp1 _)
  have h : 0 ≤ ∑ k, p k * ‖Matrix.toEuclideanLin M.transpose (u k - ∑ l, p l • u l)‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp0 k) (sq_nonneg _)
  linarith

/-- In `bridgeJumpCharFun` the infinite product converges absolutely if `∑ ‖b j‖² < ∞`. -/
theorem multipliable_bridgeJumpCharFun {p : κ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (u : κ → EuclideanSpace ℝ (Fin d))
    {b : ℕ → EuclideanSpace ℝ (Fin d)} (hb : Summable fun j ↦ ‖b j‖ ^ 2) :
    Multipliable fun j ↦ ∑ k, (p k : ℂ) * Complex.exp (Complex.I * ((inner ℝ (u k - ∑ l, p l • u l) (b j) : ℝ) : ℂ)) := by
  let e := (Fintype.equivFin κ).symm
  have hq1 : ∑ k, p (e k) = 1 := by rw [← hp1]; exact e.sum_comp p
  have h := multipliable_one_add_of_summable (summable_norm_charAverage_sub_one (fun k ↦ hp0 (e k)) hq1
    (fun k ↦ u (e k) - ∑ l, p (e l) • u (e l)) (sum_smul_sub_sum_smul_eq_zero hq1 fun k ↦ u (e k)) b hb)
  simp only [add_sub_cancel] at h
  refine h.congr fun j ↦ ?_
  rw [e.sum_comp fun l ↦ p l • u l]
  exact e.sum_comp fun k ↦ (p k : ℂ) * Complex.exp (Complex.I * ((inner ℝ (u k - ∑ l, p l • u l) (b j) : ℝ) : ℂ))

/-- Step for [kallenberg2021], Theorem 27.10: `bridgeJumpCharFun` is the limit of the characteristic
functions with finitely many jumps, if `∑ ‖b j‖² < ∞`. -/
theorem tendsto_mul_prod_range_bridgeJumpCharFun {p : κ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (u : κ → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ)
    {b : ℕ → EuclideanSpace ℝ (Fin d)} (hb : Summable fun j ↦ ‖b j‖ ^ 2) :
    Tendsto (fun n ↦ Complex.exp (Complex.I * ((inner ℝ (∑ k, p k • u k) a : ℝ) : ℂ)) *
      Complex.exp ((-(1 / 2) * ∑ k, p k * ‖Matrix.toEuclideanLin M.transpose (u k - ∑ l, p l • u l)‖ ^ 2 : ℝ) : ℂ) *
        ∏ j ∈ Finset.range n, ∑ k, (p k : ℂ) * Complex.exp (Complex.I * ((inner ℝ (u k - ∑ l, p l • u l) (b j) : ℝ) : ℂ)))
      atTop (𝓝 (bridgeJumpCharFun p u a M b)) :=
  (multipliable_bridgeJumpCharFun hp0 hp1 u hb).hasProd.tendsto_prod_nat.const_mul _

end CharFun

/-! ### The partial sums of formula (11) -/

section PartialSums

variable {d : ℕ}

/-- The partial sums of formula (11), as a function of the coefficients, of the value of the bridge,
and of the times of the jumps. -/
private noncomputable def reprSum (n : ℕ) (t : I)
    (x : (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d) × (ℕ → I)) : EuclideanSpace ℝ (Fin d) :=
  (t : ℝ) • x.1.1 + Matrix.toEuclideanLin x.1.2.1 x.2.1 + centeredJumpSum x.1.2.2 x.2.2 n t

private lemma measurable_reprSum (n : ℕ) (t : I) : Measurable (reprSum (d := d) n t) := by
  have h1 : Measurable fun x : (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d) × (ℕ → I) ↦ (t : ℝ) • x.1.1 := measurable_fst.fst.const_smul (t : ℝ)
  have h2 : Measurable fun x : (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d) × (ℕ → I) ↦ Matrix.toEuclideanLin x.1.2.1 x.2.1 :=
    measurable_toEuclideanLin_comp measurable_fst.snd.fst measurable_snd.fst
  have h3 : Measurable fun x : (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d) × (ℕ → I) ↦ centeredJumpSum x.1.2.2 x.2.2 n t :=
    measurable_centeredJumpSum_comp measurable_fst.snd.snd measurable_snd.snd n t
  unfold reprSum
  exact Measurable.add (Measurable.add h1 h2) h3

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {α : Ω → EuclideanSpace ℝ (Fin d)}
  {σ : Ω → Matrix (Fin d) (Fin d) ℝ} {β : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {B : I → Ω → EuclideanSpace ℝ (Fin d)}
  {τ : ℕ → Ω → I} {Z : I → Ω → EuclideanSpace ℝ (Fin d)}

private lemma measurable_coefficients (h : IsBridgeJumpSystemVec α σ β B τ P) :
    Measurable fun ω ↦ (α ω, σ ω, fun j ↦ β j ω) :=
  h.measurable_drift.prodMk (h.measurable_diffusion.prodMk (measurable_pi_iff.2 h.measurable_jump))

private lemma isProbabilityMeasure_of_system (h : IsBridgeJumpSystemVec α σ β B τ P) : IsProbabilityMeasure P :=
  (h.isUniformFamily.hasLaw 0).isProbabilityMeasure

private lemma aemeasurable_reprSum (h : IsBridgeJumpSystemVec α σ β B τ P) (n : ℕ) (t : I) :
    AEMeasurable (fun ω ↦ reprSum n t ((α ω, σ ω, fun j ↦ β j ω), B t ω, fun j ↦ τ j ω)) P :=
  (measurable_reprSum n t).comp_aemeasurable ((measurable_coefficients h).aemeasurable.prodMk
    ((aemeasurable_of_isBrownianBridgeVec h.isBrownianBridgeVec t).prodMk
      (measurable_pi_iff.2 h.isUniformFamily.measurable).aemeasurable))

private lemma ae_tendsto_reprSum (h : IsBridgeJumpRepresentationVec Z α σ β B τ P) :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ reprSum n t ((α ω, σ ω, fun j ↦ β j ω), B t ω, fun j ↦ τ j ω)) atTop (𝓝 (Z t ω)) := by
  filter_upwards [h.ae_tendstoUniformly] with ω hω t
  exact hω.tendsto_at t

/-- The values of a process with the representation of formula (11) are almost everywhere
measurable. -/
theorem aemeasurable_of_isBridgeJumpRepresentationVec (h : IsBridgeJumpRepresentationVec Z α σ β B τ P) (t : I) :
    AEMeasurable (Z t) P := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ aemeasurable_reprSum h.toIsBridgeJumpSystemVec n t) ?_
  filter_upwards [ae_tendsto_reprSum h] with ω hω
  exact hω t

private lemma reprSum_sub (n : ℕ) (s t : I)
    (c : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) (r : ℕ → I) :
    reprSum n t (c, y, r) - reprSum n s (c, x, r) = ((t : ℝ) - s) • c.1 + Matrix.toEuclideanLin c.2.1 (y - x) +
      (centeredJumpSum c.2.2 r n t - centeredJumpSum c.2.2 r n s) := by
  simp only [reprSum, map_sub, sub_smul]
  abel

/-- The characteristic function for finitely many jumps and random coefficients. -/
private lemma integral_mul_exp_reprSum (h : IsBridgeJumpSystemVec α σ β B τ P)
    {φ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) → ℂ} (hφ : Measurable φ) {C : ℝ}
    (hφC : ∀ c, ‖φ c‖ ≤ C) {K : ℕ} {t : Fin (K + 1) → I} (ht : Monotone t) (ht0 : t 0 = 0) (htK : t (Fin.last K) = 1)
    (u : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ∫ ω, φ (α ω, σ ω, fun j ↦ β j ω) * Complex.exp (Complex.I * ((∑ k, inner ℝ (u k)
        (reprSum n (t k.succ) ((α ω, σ ω, fun j ↦ β j ω), B (t k.succ) ω, fun j ↦ τ j ω) -
          reprSum n (t k.castSucc) ((α ω, σ ω, fun j ↦ β j ω), B (t k.castSucc) ω, fun j ↦ τ j ω)) : ℝ) : ℂ)) ∂P =
      ∫ ω, φ (α ω, σ ω, fun j ↦ β j ω) * partialCharFun (bridgeWeight t) u n (α ω) (σ ω) (fun j ↦ β j ω) ∂P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_system h
  let c : Ω → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ (α ω, σ ω, fun j ↦ β j ω)
  let Y : Ω → (Fin (K + 1) → EuclideanSpace ℝ (Fin d)) × (ℕ → I) := fun ω ↦ (fun k ↦ B (t k) ω, fun j ↦ τ j ω)
  let F : (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d))) ×
      ((Fin (K + 1) → EuclideanSpace ℝ (Fin d)) × (ℕ → I)) → ℂ := fun x ↦
    φ x.1 * Complex.exp (Complex.I * ((∑ k, inner ℝ (u k)
      (reprSum n (t k.succ) (x.1, x.2.1 k.succ, x.2.2) - reprSum n (t k.castSucc) (x.1, x.2.1 k.castSucc, x.2.2)) : ℝ) : ℂ))
  have hc : Measurable c := measurable_coefficients h
  have hY : AEMeasurable Y P :=
    (aemeasurable_pi_iff.2 fun k ↦ aemeasurable_of_isBrownianBridgeVec h.isBrownianBridgeVec (t k)).prodMk
      (measurable_pi_iff.2 h.isUniformFamily.measurable).aemeasurable
  have hind : IndepFun c Y P := by
    have hψ : Measurable fun q : (I → EuclideanSpace ℝ (Fin d)) × (ℕ → I) ↦ (fun k ↦ q.1 (t k), q.2) :=
      (measurable_pi_iff.2 fun k ↦ (measurable_pi_apply (t k)).comp measurable_fst).prodMk measurable_snd
    exact h.indepFun_coefficients.comp measurable_id hψ
  have hS (k : Fin (K + 1)) : Measurable fun x : (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ×
      (ℕ → EuclideanSpace ℝ (Fin d))) × ((Fin (K + 1) → EuclideanSpace ℝ (Fin d)) × (ℕ → I)) ↦
      reprSum n (t k) (x.1, x.2.1 k, x.2.2) :=
    (measurable_reprSum n (t k)).comp (measurable_fst.prodMk
      (((measurable_pi_apply k).comp measurable_snd.fst).prodMk measurable_snd.snd))
  have hF : Measurable F := by
    refine (hφ.comp measurable_fst).mul (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp ?_)))
    exact Finset.measurable_sum _ fun k _ ↦ ((hS _).sub (hS _)).const_inner
  have hFC (x) : ‖F x‖ ≤ C := by
    simp only [F]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact hφC _
  have hPc : IsProbabilityMeasure (P.map c) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 this
  have hPY : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY).2 this
  have hfreeze (x : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d))) :
      ∫ y, F (x, y) ∂(P.map Y) = φ x * partialCharFun (bridgeWeight t) u n x.1 x.2.1 x.2.2 := by
    have hFx : Measurable fun y ↦ F (x, y) := hF.comp measurable_prodMk_left
    rw [integral_map hY hFx.aestronglyMeasurable]
    simp only [F, Y]
    rw [integral_const_mul]
    congr 1
    have hmain := integral_exp_drift_bridge_add_centeredJumpSum h.isBrownianBridgeVec h.isUniformFamily h.indepFun_bridge_times ht
      (by rw [ht0]; rfl) (by rw [htK]; rfl) x.1 x.2.1 u n x.2.2
    simp only [reprSum_sub]
    refine hmain.trans ?_
    rw [partialCharFun]
    congr 3
    push_cast
    ring
  calc ∫ ω, F (c ω, Y ω) ∂P = ∫ z, F z ∂(P.map fun ω ↦ (c ω, Y ω)) :=
        (integral_map (hc.aemeasurable.prodMk hY) hF.aestronglyMeasurable).symm
    _ = ∫ z, F z ∂((P.map c).prod (P.map Y)) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hc.aemeasurable hY).1 hind]
    _ = ∫ x, ∫ y, F (x, y) ∂(P.map Y) ∂(P.map c) :=
        integral_prod _ (Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hFC))
    _ = ∫ ω, (∫ y, F (c ω, y) ∂(P.map Y)) ∂P :=
        integral_map hc.aemeasurable hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    _ = _ := integral_congr_ae (Eventually.of_forall fun ω ↦ hfreeze (c ω))

private lemma measurable_partialCharFun {κ : Type*} [Fintype κ] (p : κ → ℝ) (u : κ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Measurable fun c : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      partialCharFun p u n c.1 c.2.1 c.2.2 := by
  have htr : Measurable fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.transpose :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_id.eval_matrix
  have hM (v : EuclideanSpace ℝ (Fin d)) :
      Measurable fun c : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        Matrix.toEuclideanLin c.2.1.transpose v :=
    measurable_toEuclideanLin_comp (htr.comp measurable_snd.fst) measurable_const
  have hb (j : ℕ) : Measurable fun c : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      c.2.2 j := (measurable_pi_apply j).comp measurable_snd.snd
  refine Measurable.mul (Measurable.mul ?_ ?_) ?_
  · exact Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst.const_inner))
  · refine Complex.measurable_exp.comp (Complex.measurable_ofReal.comp (measurable_const.mul ?_))
    exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ((hM _).norm.pow_const 2)
  · refine Finset.measurable_prod _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ?_
    exact Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (hb j).const_inner))

/-- Step for [kallenberg2021], Theorem 27.10: let `Z` have the representation of formula (11), and
let `0 = t 0 ≤ ⋯ ≤ t K = 1`. The characteristic function of the increments of `Z` over the intervals
`(t k, t (k + 1)]`, jointly with a bounded function `φ` of the coefficients, is obtained by
integration of the characteristic function `bridgeJumpCharFun` for fixed coefficients. -/
theorem integral_mul_exp_sum_inner_sub_of_isBridgeJumpRepresentationVec (h : IsBridgeJumpRepresentationVec Z α σ β B τ P)
    {φ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) → ℂ} (hφ : Measurable φ) {C : ℝ}
    (hφC : ∀ c, ‖φ c‖ ≤ C) {K : ℕ} {t : Fin (K + 1) → I} (ht : Monotone t) (ht0 : t 0 = 0) (htK : t (Fin.last K) = 1)
    (u : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, φ (α ω, σ ω, fun j ↦ β j ω) *
        Complex.exp (Complex.I * ((∑ k, inner ℝ (u k) (Z (t k.succ) ω - Z (t k.castSucc) ω) : ℝ) : ℂ)) ∂P =
      ∫ ω, φ (α ω, σ ω, fun j ↦ β j ω) * bridgeJumpCharFun (bridgeWeight t) u (α ω) (σ ω) (fun j ↦ β j ω) ∂P := by
  have hsys := h.toIsBridgeJumpSystemVec
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_system hsys
  have hp0 := bridgeWeight_nonneg ht
  have hp1 := sum_bridgeWeight ht0 htK
  have hφm : AEStronglyMeasurable (fun ω ↦ φ (α ω, σ ω, fun j ↦ β j ω)) P :=
    (hφ.comp (measurable_coefficients hsys)).aestronglyMeasurable
  have hL : Tendsto (fun n ↦ ∫ ω, φ (α ω, σ ω, fun j ↦ β j ω) * Complex.exp (Complex.I * ((∑ k, inner ℝ (u k)
        (reprSum n (t k.succ) ((α ω, σ ω, fun j ↦ β j ω), B (t k.succ) ω, fun j ↦ τ j ω) -
          reprSum n (t k.castSucc) ((α ω, σ ω, fun j ↦ β j ω), B (t k.castSucc) ω, fun j ↦ τ j ω)) : ℝ) : ℂ)) ∂P) atTop
      (𝓝 (∫ ω, φ (α ω, σ ω, fun j ↦ β j ω) *
        Complex.exp (Complex.I * ((∑ k, inner ℝ (u k) (Z (t k.succ) ω - Z (t k.castSucc) ω) : ℝ) : ℂ)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun n ↦ ?_) (integrable_const C)
      (fun n ↦ Eventually.of_forall fun ω ↦ ?_) ?_
    · refine hφm.mul (AEMeasurable.aestronglyMeasurable ?_)
      refine Complex.measurable_exp.comp_aemeasurable ((Complex.measurable_ofReal.comp_aemeasurable ?_).const_mul _)
      exact Finset.aemeasurable_fun_sum _ fun k _ ↦
        ((aemeasurable_reprSum hsys n _).sub (aemeasurable_reprSum hsys n _)).const_inner
    · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      exact hφC _
    · filter_upwards [ae_tendsto_reprSum h] with ω hω
      refine Tendsto.const_mul _ (((Complex.continuous_ofReal.tendsto _).comp ?_).const_mul _).cexp
      exact tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.inner ((hω _).sub (hω _))
  have hR : Tendsto (fun n ↦ ∫ ω, φ (α ω, σ ω, fun j ↦ β j ω) *
        partialCharFun (bridgeWeight t) u n (α ω) (σ ω) (fun j ↦ β j ω) ∂P) atTop
      (𝓝 (∫ ω, φ (α ω, σ ω, fun j ↦ β j ω) * bridgeJumpCharFun (bridgeWeight t) u (α ω) (σ ω) (fun j ↦ β j ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun n ↦ ?_) (integrable_const C)
      (fun n ↦ Eventually.of_forall fun ω ↦ ?_) ?_
    · exact hφm.mul ((measurable_partialCharFun (bridgeWeight t) u n).comp (measurable_coefficients hsys)).aestronglyMeasurable
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_partialCharFun_le_one hp0 hp1 u n _ _ _)).trans (hφC _)
    · filter_upwards [hsys.ae_summable] with ω hω
      exact (tendsto_mul_prod_range_bridgeJumpCharFun hp0 hp1 u (α ω) (σ ω) hω).const_mul _
  refine tendsto_nhds_unique hL (hR.congr fun n ↦ ?_)
  exact (integral_mul_exp_reprSum hsys hφ hφC ht ht0 htK u n).symm

end PartialSums

/-! ### Disjoint intervals -/

section DisjointIntervals

variable {d : ℕ}

/-- The averages of a step function with the value `x i` on the `i`-th of disjoint intervals, and
`0` elsewhere. -/
private lemma sum_bridgeWeight_smul_step {n K : ℕ} {r : Fin (K + 1) → I} (hr : StrictMono r) (h0 : r 0 = 0) (h1 : r (Fin.last K) = 1)
    {a b : Fin n → Fin (K + 1)} (hab : ∀ i, a i ≤ b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioc (r (a i)) (r (b i))) (Set.Ioc (r (a j)) (r (b j))))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {V : Type} [AddCommGroup V] [Module ℝ V] (g : EuclideanSpace ℝ (Fin d) → V) :
    ∑ k : Fin K, bridgeWeight r k • g (∑ i, if a i ≤ k.castSucc ∧ k.succ ≤ b i then x i else 0) =
      ∑ o : Option (Fin n), (o.elim (1 - ∑ i, ((r (b i) : ℝ) - r (a i))) fun i ↦ (r (b i) : ℝ) - r (a i)) • g (o.elim 0 x) := by
  have hg (k : Fin K) : g (∑ i, if a i ≤ k.castSucc ∧ k.succ ≤ b i then x i else 0) =
      g 0 + ∑ i, if a i ≤ k.castSucc ∧ k.succ ≤ b i then g (x i) - g 0 else 0 := by
    by_cases hk : ∃ i, a i ≤ k.castSucc ∧ k.succ ≤ b i
    · obtain ⟨i, hi⟩ := hk
      have hlt {j : Fin n} (hj : a j ≤ k.castSucc) : r (a j) < r k.succ := hr (hj.trans_lt Fin.castSucc_lt_succ)
      have hu (j : Fin n) (hj : j ≠ i) : ¬ (a j ≤ k.castSucc ∧ k.succ ≤ b j) := fun hj' ↦
        Set.disjoint_left.1 (hdisj hj) ⟨hlt hj'.1, hr.monotone hj'.2⟩ ⟨hlt hi.1, hr.monotone hi.2⟩
      rw [Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right (hu j hj)) fun h ↦ absurd (Finset.mem_univ i) h,
        Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right (hu j hj)) fun h ↦ absurd (Finset.mem_univ i) h, ite_eq_left hi,
        ite_eq_left hi]
      abel
    · have hk' := not_exists.1 hk
      simp only [ite_eq_right (hk' _), Finset.sum_const_zero, add_zero]
  have hi (i : Fin n) : ∑ k : Fin K, bridgeWeight r k • (if a i ≤ k.castSucc ∧ k.succ ≤ b i then g (x i) - g 0 else 0) =
      ((r (b i) : ℝ) - r (a i)) • (g (x i) - g 0) := by
    rw [← sum_ite_succ_sub_castSucc (fun k ↦ (r k : ℝ)) (hab i), Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rfl
    · rw [smul_zero, zero_smul]
  simp only [hg, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  rw [← Finset.sum_smul, sum_bridgeWeight h0 h1, one_smul, Finset.sum_comm]
  simp only [hi, Fintype.sum_option, Option.elim]
  simp only [smul_sub, sub_smul, one_smul, Finset.sum_sub_distrib, Finset.sum_smul]
  abel

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {α : Ω → EuclideanSpace ℝ (Fin d)}
  {σ : Ω → Matrix (Fin d) (Fin d) ℝ} {β : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {B : I → Ω → EuclideanSpace ℝ (Fin d)}
  {τ : ℕ → Ω → I} {Z : I → Ω → EuclideanSpace ℝ (Fin d)}

/-- Step for [kallenberg2021], Theorem 27.10: let `Z` have the representation of formula (11). The
characteristic function of the increments of `Z` over disjoint intervals `(s i, t i]`, jointly with
a bounded function `φ` of the coefficients. It depends only on the lengths of the intervals. The
index `none` is for the complement of the intervals, where the vector is `0`. -/
theorem integral_mul_exp_sum_inner_sub_of_disjoint_of_isBridgeJumpRepresentationVec
    (h : IsBridgeJumpRepresentationVec Z α σ β B τ P)
    {φ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) → ℂ} (hφ : Measurable φ) {C : ℝ}
    (hφC : ∀ c, ‖φ c‖ ≤ C) {n : ℕ} {s t : Fin n → I} (hst : ∀ i, s i ≤ t i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioc (s i) (t i)) (Set.Ioc (s j) (t j))) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, φ (α ω, σ ω, fun j ↦ β j ω) *
        Complex.exp (Complex.I * ((∑ i, inner ℝ (x i) (Z (t i) ω - Z (s i) ω) : ℝ) : ℂ)) ∂P =
      ∫ ω, φ (α ω, σ ω, fun j ↦ β j ω) *
        bridgeJumpCharFun (fun o : Option (Fin n) ↦ o.elim (1 - ∑ i, ((t i : ℝ) - s i)) fun i ↦ (t i : ℝ) - s i) (fun o ↦ o.elim 0 x)
          (α ω) (σ ω) (fun j ↦ β j ω) ∂P := by
  obtain ⟨K, r, c, hr, h0, h1, hc⟩ := exists_strictMono_partition (Sum.elim s t)
  obtain ⟨a, b, ha, hb⟩ : ∃ a b : Fin n → Fin (K + 1), (∀ i, r (a i) = s i) ∧ ∀ i, r (b i) = t i :=
    ⟨fun i ↦ c (.inl i), fun i ↦ c (.inr i), fun i ↦ hc (.inl i), fun i ↦ hc (.inr i)⟩
  obtain rfl : (fun i ↦ r (a i)) = s := funext ha
  obtain rfl : (fun i ↦ r (b i)) = t := funext hb
  have hab (i : Fin n) : a i ≤ b i := hr.le_iff_le.1 (hst i)
  have hmain := integral_mul_exp_sum_inner_sub_of_isBridgeJumpRepresentationVec h hφ hφC hr.monotone h0 h1
    fun k ↦ ∑ i, if a i ≤ k.castSucc ∧ k.succ ≤ b i then x i else 0
  rw [bridgeJumpCharFun_congr_average fun g ↦ sum_bridgeWeight_smul_step hr h0 h1 hab hdisj x g] at hmain
  refine Eq.trans ?_ hmain
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hsum : ∑ i, inner ℝ (x i) (Z (r (b i)) ω - Z (r (a i)) ω) =
      ∑ k : Fin K, inner ℝ (∑ i, if a i ≤ k.castSucc ∧ k.succ ≤ b i then x i else 0) (Z (r k.succ) ω - Z (r k.castSucc) ω) := by
    simp only [sum_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sum_ite_succ_sub_castSucc (fun k ↦ Z (r k) ω) (hab i), inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rfl
    · rw [inner_zero_left, inner_zero_right]
  simp only [hsum]

/-! ### Exchangeability -/

private lemma continuousAt_centeredJumpSum (b : ℕ → EuclideanSpace ℝ (Fin d)) {r : ℕ → I} {t : I} (hr : ∀ j, r j ≠ t) (n : ℕ) :
    ContinuousAt (centeredJumpSum b r n) t := by
  unfold centeredJumpSum
  refine tendsto_finsetSum _ fun j _ ↦ ((Tendsto.sub ?_ continuous_subtype_val.continuousAt).smul tendsto_const_nhds)
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne (hr j) with h | h
  · filter_upwards [Ioi_mem_nhds h] with s hs
    have h1 : r j ∈ Set.Iic t := h.le
    have h2 : r j ∈ Set.Iic s := le_of_lt hs
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · filter_upwards [Iio_mem_nhds h] with s hs
    have h1 : r j ∉ Set.Iic t := not_le.2 h
    have h2 : r j ∉ Set.Iic s := not_le.2 hs
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- A process with the representation of formula (11) has no fixed time of discontinuity. -/
theorem ae_continuousAt_of_isBridgeJumpRepresentationVec (h : IsBridgeJumpRepresentationVec Z α σ β B τ P) (t : I) :
    ∀ᵐ ω ∂P, ContinuousAt (fun s ↦ Z s ω) t := by
  filter_upwards [h.ae_tendstoUniformly, ae_forall_ne_of_isUniformFamily h.isUniformFamily t, ae_continuous_of_isBrownianBridgeVec h.isBrownianBridgeVec]
    with ω h1 h2 h3
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu ↦ ⟨Set.univ, univ_mem, ?_⟩
  obtain ⟨n, hn⟩ := (h1 u hu).exists
  refine ⟨_, ?_, fun s _ ↦ hn s⟩
  refine ContinuousAt.add (Continuous.continuousAt ?_) (continuousAt_centeredJumpSum _ h2 n)
  exact (continuous_subtype_val.smul continuous_const).add
    ((LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin (σ ω))).comp h3)

private lemma ae_eq_zero_of_representation (h : IsBridgeJumpRepresentationVec Z α σ β B τ P) : ∀ᵐ ω ∂P, Z 0 ω = 0 := by
  filter_upwards [ae_tendsto_reprSum h, ae_forall_ne_of_isUniformFamily h.isUniformFamily 0, ae_apply_zero_of_isBrownianBridgeVec h.isBrownianBridgeVec] with ω h1 h2 h3
  refine tendsto_nhds_unique (h1 0) (tendsto_const_nhds.congr fun n ↦ ?_)
  have h4 : centeredJumpSum (fun j ↦ β j ω) (fun j ↦ τ j ω) n 0 = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h5 : τ j ω ∉ Set.Iic (0 : I) := fun h' ↦ h2 j (le_antisymm h' unitInterval.nonneg')
    simp only [Set.indicator_of_notMem h5, Set.Icc.coe_zero, sub_zero, zero_smul]
  simp only [reprSum, h3, h4, map_zero, Set.Icc.coe_zero, zero_smul, add_zero]

private lemma isContinuousInProbability_of_representation (h : IsBridgeJumpRepresentationVec Z α σ β B τ P) :
    IsContinuousInProbability Z P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_system h.toIsBridgeJumpSystemVec
  intro t
  refine Internal.LevyProcesses.tendstoInMeasure_of_ae_tendsto (fun s ↦ aemeasurable_of_isBridgeJumpRepresentationVec h s) ?_
  filter_upwards [ae_continuousAt_of_isBridgeJumpRepresentationVec h t] with ω hω
  exact hω.tendsto

private lemma hasExchangeableIncrements_of_representation (h : IsBridgeJumpRepresentationVec Z α σ β B τ P) :
    HasExchangeableIncrements Z P := by
  intro n s t l hst
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_system h.toIsBridgeJumpSystemVec
  have hlen (i : Fin n) : (t i : ℝ) - s i = l := by
    rw [← hst.dist_eq i, dist_comm, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 (show (s i : ℝ) ≤ t i from hst.le i))]
  have hm (π : Equiv.Perm (Fin n)) : AEMeasurable (fun ω i ↦ Z (t (π i)) ω - Z (s (π i)) ω) P :=
    aemeasurable_pi_iff.2 fun i ↦
      (aemeasurable_of_isBridgeJumpRepresentationVec h _).sub (aemeasurable_of_isBridgeJumpRepresentationVec h _)
  have hchar (π : Equiv.Perm (Fin n)) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
      ∫ ω, Complex.exp (Complex.I * ((∑ i, inner ℝ (x i) (Z (t (π i)) ω - Z (s (π i)) ω) : ℝ) : ℂ)) ∂P =
        ∫ ω, bridgeJumpCharFun (fun o : Option (Fin n) ↦ o.elim (1 - ∑ _i : Fin n, l) fun _ ↦ l) (fun o ↦ o.elim 0 x)
          (α ω) (σ ω) (fun j ↦ β j ω) ∂P := by
    have h1 := integral_mul_exp_sum_inner_sub_of_disjoint_of_isBridgeJumpRepresentationVec h (φ := fun _ ↦ 1) measurable_const
      (C := 1) (fun _ ↦ by simp) hst.le hst.pairwise_disjoint fun i ↦ x (π.symm i)
    simp only [one_mul, hlen] at h1
    have h2 (ω : Ω) : ∑ i, inner ℝ (x i) (Z (t (π i)) ω - Z (s (π i)) ω) =
        ∑ i, inner ℝ (x (π.symm i)) (Z (t i) ω - Z (s i) ω) := by
      rw [← Equiv.sum_comp π fun i ↦ inner ℝ (x (π.symm i)) (Z (t i) ω - Z (s i) ω)]
      simp only [Equiv.symm_apply_apply]
    simp only [h2]
    rw [h1, ← bridgeJumpCharFun_comp_equiv (Equiv.optionCongr π)]
    have h3 : (fun o : Option (Fin n) ↦ ((Equiv.optionCongr π) o).elim (1 - ∑ _i : Fin n, l) fun _ ↦ l) =
        fun o ↦ o.elim (1 - ∑ _i : Fin n, l) fun _ ↦ l := by
      funext o
      cases o <;> rfl
    have h4 : (fun o : Option (Fin n) ↦ ((Equiv.optionCongr π) o).elim 0 fun i ↦ x (π.symm i)) = fun o ↦ o.elim 0 x := by
      funext o
      cases o <;> simp
    rw [h3, h4]
  have hlaw (π ρ : Equiv.Perm (Fin n)) : P.map (fun ω i ↦ Z (t (π i)) ω - Z (s (π i)) ω) =
      P.map (fun ω i ↦ Z (t (ρ i)) ω - Z (s (ρ i)) ω) := by
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    obtain ⟨x, hx⟩ := exists_forall_eq_sum_inner L
    rw [charFunDual_apply, charFunDual_apply, integral_map (hm π) (by fun_prop), integral_map (hm ρ) (by fun_prop)]
    simp only [hx, mul_comm _ Complex.I]
    rw [hchar π x, hchar ρ x]
  rintro _ ⟨π, rfl⟩ _ ⟨ρ, rfl⟩
  exact ⟨hm π, hm ρ, hlaw π ρ⟩

/-- Step for [kallenberg2021], Theorem 27.10: every process in `ℝᵈ` on `[0, 1]` with the
representation of formula (11) is exchangeable. -/
theorem isExchangeableProcess_of_isBridgeJumpRepresentationVec (h : IsBridgeJumpRepresentationVec Z α σ β B τ P) :
    IsExchangeableProcess Z P where
  zero := ae_eq_zero_of_representation h
  isContinuousInProbability := isContinuousInProbability_of_representation h
  hasExchangeableIncrements := hasExchangeableIncrements_of_representation h

end DisjointIntervals

/-! ### The scalar forms -/

section Scalar

/-- Used for [kallenberg2021], Theorem 27.10, for `d = 1`: the characteristic function of the
increments of a process of formula (11), for fixed coefficients `a`, `s`, `b`, over intervals of
lengths `p k` that fill `[0, 1]`, at the numbers `u k`. With `ū = ∑ p k * u k` and `v k = u k - ū`,
it is `exp (i ū a) * exp (-½ s² ∑ p k (v k)²) * ∏' j, ∑ k, p k * exp (i v k b j)`. -/
noncomputable def bridgeJumpCharFunReal {κ : Type*} [Fintype κ] (p u : κ → ℝ) (a s : ℝ) (b : ℕ → ℝ) : ℂ :=
  Complex.exp (Complex.I * (((∑ k, p k * u k) * a : ℝ) : ℂ)) *
    Complex.exp ((-(1 / 2) * (s ^ 2 * ∑ k, p k * (u k - ∑ l, p l * u l) ^ 2) : ℝ) : ℂ) *
      ∏' j, ∑ k, (p k : ℂ) * Complex.exp (Complex.I * (((u k - ∑ l, p l * u l) * b j : ℝ) : ℂ))

/-- The scalar coefficients, from the coefficients in dimension `1`. -/
private def scalarCoefficients (c : EuclideanSpace ℝ (Fin 1) × Matrix (Fin 1) (Fin 1) ℝ × (ℕ → EuclideanSpace ℝ (Fin 1))) :
    ℝ × ℝ × (ℕ → ℝ) :=
  (c.1 0, c.2.1 0 0, fun j ↦ c.2.2 j 0)

private lemma measurable_scalarCoefficients : Measurable scalarCoefficients :=
  ((measurable_euclideanSpace_apply 0).comp measurable_fst).prodMk ((measurable_snd.fst.eval_matrix).prodMk
    (measurable_pi_iff.2 fun j ↦ (measurable_euclideanSpace_apply 0).comp ((measurable_pi_apply j).comp measurable_snd.snd)))

private lemma bridgeJumpCharFun_realToEuclidean {κ : Type*} [Fintype κ] (p u : κ → ℝ) (a s : ℝ) (b : ℕ → ℝ) :
    bridgeJumpCharFun p (fun k ↦ realToEuclidean (u k)) (realToEuclidean a) (Matrix.of fun _ _ ↦ s) (fun j ↦ realToEuclidean (b j)) =
      bridgeJumpCharFunReal p u a s b := by
  have h1 := sum_smul_realToEuclidean p u
  have h2 : (Matrix.of fun _ _ : Fin 1 ↦ s).transpose = Matrix.of fun _ _ ↦ s := rfl
  have h3 (x : ℝ) : ‖realToEuclidean (s * x)‖ ^ 2 = s ^ 2 * x ^ 2 := by rw [norm_realToEuclidean, sq_abs, mul_pow]
  have h4 (c : ℝ) : ∑ k, p k * (s ^ 2 * (u k - c) ^ 2) = s ^ 2 * ∑ k, p k * (u k - c) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [bridgeJumpCharFun, bridgeJumpCharFunReal, h1, h2, ← map_sub, toEuclideanLin_realToEuclidean, Matrix.of_apply, inner_realToEuclidean, h3, h4]

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ} {τ : ℕ → Ω → I}
  {Z : I → Ω → ℝ}

/-- A real process with the representation of formula (11), as a process in `ℝ¹`. -/
private lemma isBridgeJumpRepresentationVec_realToEuclidean (h : IsBridgeJumpRepresentation Z α σ β B τ P) :
    IsBridgeJumpRepresentationVec (fun t ω ↦ realToEuclidean (Z t ω)) (fun ω ↦ realToEuclidean (α ω)) (fun ω ↦ Matrix.of fun _ _ ↦ σ ω)
      (fun j ω ↦ realToEuclidean (β j ω)) (fun t ω ↦ realToEuclidean (B t ω)) τ P := by
  have : IsProbabilityMeasure P := (h.isUniformFamily.hasLaw 0).isProbabilityMeasure
  have hL : Measurable realToEuclidean := realToEuclidean.continuous.measurable
  have hBm : Measurable fun (w : I → ℝ) (t : I) ↦ realToEuclidean (w t) :=
    measurable_pi_iff.2 fun t ↦ hL.comp (measurable_pi_apply t)
  have hcm : Measurable fun c : ℝ × ℝ × (ℕ → ℝ) ↦
      (realToEuclidean c.1, (Matrix.of fun _ _ ↦ c.2.1 : Matrix (Fin 1) (Fin 1) ℝ), fun j ↦ realToEuclidean (c.2.2 j)) := by
    refine (hL.comp measurable_fst).prodMk (Measurable.prodMk ?_ ?_)
    · exact Measurable.of_eval_matrix _ fun _ _ ↦ measurable_snd.fst
    · exact measurable_pi_iff.2 fun j ↦ hL.comp ((measurable_pi_apply j).comp measurable_snd.snd)
  refine
    { measurable_drift := hL.comp h.measurable_drift
      measurable_diffusion := Measurable.of_eval_matrix _ fun _ _ ↦ h.measurable_diffusion
      measurable_jump := fun j ↦ hL.comp (h.measurable_jump j)
      isBrownianBridgeVec := ⟨fun i ↦ ?_, iIndepFun.of_subsingleton⟩
      isUniformFamily := h.isUniformFamily
      indepFun_bridge_times := h.indepFun_bridge_times.comp hBm measurable_id
      indepFun_coefficients := h.indepFun_coefficients.comp hcm
        ((hBm.comp measurable_fst).prodMk measurable_snd)
      ae_summable := ?_
      ae_tendstoUniformly := ?_ }
  · simpa only [realToEuclidean_apply] using h.isBrownianBridgeReal
  · filter_upwards [h.ae_summable] with ω hω
    simpa only [norm_realToEuclidean, sq_abs] using hω
  · filter_upwards [h.ae_tendstoUniformly] with ω hω
    have h1 := realToEuclidean.uniformContinuous.comp_tendstoUniformly hω
    have h2 (n : ℕ) (t : I) : realToEuclidean (α ω * t + σ ω * B t ω + centeredJumpSum (fun j ↦ β j ω) (fun j ↦ τ j ω) n t) =
        (t : ℝ) • realToEuclidean (α ω) + Matrix.toEuclideanLin (Matrix.of fun _ _ ↦ σ ω) (realToEuclidean (B t ω)) +
          centeredJumpSum (fun j ↦ realToEuclidean (β j ω)) (fun j ↦ τ j ω) n t := by
      simp only [toEuclideanLin_realToEuclidean, Matrix.of_apply, map_add, centeredJumpSum, map_sum, map_smul]
      rw [mul_comm (α ω), ← smul_eq_mul (t : ℝ), map_smul]
    simpa only [Function.comp_def, h2] using h1

/-- Step for [kallenberg2021], Theorem 27.10, for `d = 1`: let `Z` have the representation of
formula (11), and let `0 = t 0 ≤ ⋯ ≤ t K = 1`. The characteristic function of the increments of `Z`
over the intervals `(t k, t (k + 1)]`, jointly with a bounded function `φ` of the coefficients, is
obtained by integration of the characteristic function `bridgeJumpCharFunReal` for fixed
coefficients. -/
theorem integral_mul_exp_sum_mul_sub_of_isBridgeJumpRepresentation (h : IsBridgeJumpRepresentation Z α σ β B τ P)
    {φ : ℝ × ℝ × (ℕ → ℝ) → ℂ} (hφ : Measurable φ) {C : ℝ} (hφC : ∀ c, ‖φ c‖ ≤ C) {K : ℕ} {t : Fin (K + 1) → I} (ht : Monotone t)
    (ht0 : t 0 = 0) (htK : t (Fin.last K) = 1) (u : Fin K → ℝ) :
    ∫ ω, φ (α ω, σ ω, fun j ↦ β j ω) *
        Complex.exp (Complex.I * ((∑ k, u k * (Z (t k.succ) ω - Z (t k.castSucc) ω) : ℝ) : ℂ)) ∂P =
      ∫ ω, φ (α ω, σ ω, fun j ↦ β j ω) * bridgeJumpCharFunReal (bridgeWeight t) u (α ω) (σ ω) (fun j ↦ β j ω) ∂P := by
  have hmain := integral_mul_exp_sum_inner_sub_of_isBridgeJumpRepresentationVec (isBridgeJumpRepresentationVec_realToEuclidean h)
    (hφ.comp measurable_scalarCoefficients) (fun c ↦ hφC _) ht ht0 htK fun k ↦ realToEuclidean (u k)
  simpa only [Function.comp_def, scalarCoefficients, realToEuclidean_apply, Matrix.of_apply, ← map_sub, inner_realToEuclidean,
    bridgeJumpCharFun_realToEuclidean] using hmain

/-- The values of a real process with the representation of formula (11) are almost everywhere
measurable. -/
theorem aemeasurable_of_isBridgeJumpRepresentation (h : IsBridgeJumpRepresentation Z α σ β B τ P) (t : I) : AEMeasurable (Z t) P := by
  have h1 := (measurable_euclideanSpace_apply 0).comp_aemeasurable
    (aemeasurable_of_isBridgeJumpRepresentationVec (isBridgeJumpRepresentationVec_realToEuclidean h) t)
  simpa only [Function.comp_def, realToEuclidean_apply] using h1

/-- Step for [kallenberg2021], Theorem 27.10, for `d = 1`: every real process on `[0, 1]` with the
representation of formula (11) is exchangeable. -/
theorem isExchangeableProcess_of_isBridgeJumpRepresentation (h : IsBridgeJumpRepresentation Z α σ β B τ P) :
    IsExchangeableProcess Z P := by
  have hV := isExchangeableProcess_of_isBridgeJumpRepresentationVec (isBridgeJumpRepresentationVec_realToEuclidean h)
  refine ⟨?_, fun t ε hε ↦ ?_, fun n s t l hst f hf g hg ↦ ?_⟩
  · filter_upwards [hV.zero] with ω hω
    rw [← realToEuclidean_apply (Z 0 ω) 0, hω]
    rfl
  · simpa only [edist_realToEuclidean] using hV.isContinuousInProbability t ε hε
  · have h1 := (hV.hasExchangeableIncrements n s t l hst f hf g hg).comp
      (measurable_pi_iff.2 fun i ↦ (measurable_euclideanSpace_apply 0).comp (measurable_pi_apply i) :
        Measurable fun (v : Fin n → EuclideanSpace ℝ (Fin 1)) i ↦ v i 0)
    simpa only [Function.comp_def, ← map_sub, realToEuclidean_apply] using h1

end Scalar

end Kallenberg.Internal.Exchangeability
