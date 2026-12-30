/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Internal.RandomWalk.Walks
public import Kallenberg.Internal.Supplements.BrownianBridge
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.BridgeEuclidean
public import Kallenberg.Internal.Exchangeability.BridgePartitions
public import Kallenberg.Internal.Exchangeability.BridgePaths
public import Kallenberg.Internal.Exchangeability.BridgeJumpCharacteristics
public import Kallenberg.Internal.Exchangeability.GaussianDriverChecks
public import Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
public import Kallenberg.Internal.Exchangeability.ExchangeableProcessLimits
public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Auxiliary results: the representation of the exchangeable processes on `[0, 1]`, for `d = 1`

* `identDistrib_of_forall_integral_exp_sum_inner_sub_eq`: the characteristic functions of the
  increments over the partitions of `[0, 1]` determine the law of a process that starts at `0`.
* `isBridgeJumpSystem_of_identDistrib`: to be a system of random variables as in formula (11) is a
  property of the joint law.
* `isExchangeableProcess_iff_exists_isBridgeJumpRepresentation`: the representation theorem, for
  `d = 1`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.LevyProcesses (realToEuclidean realToEuclidean_apply realToEuclidean_coordinate norm_realToEuclidean inner_realToEuclidean)

universe u

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### The law of a process, from the characteristic functions of its increments -/

section FiniteDimensionalLaws

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {Ω Ω₁ : Type*} {m : MeasurableSpace Ω} {m₁ : MeasurableSpace Ω₁} {P : Measure Ω}
  {P₁ : Measure Ω₁} [IsProbabilityMeasure P] [IsProbabilityMeasure P₁]

/-- Used for [kallenberg2021], Theorem 27.10: two processes on `[0, 1]` in a Euclidean space, that
start at `0`, have the same law if for every partition of `[0, 1]` their increments have the same
characteristic function. -/
theorem identDistrib_of_forall_integral_exp_sum_inner_sub_eq {X : I → Ω → E} {Y : I → Ω₁ → E} (hX : ∀ t, Measurable (X t))
    (hY : ∀ t, Measurable (Y t)) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hY0 : ∀ᵐ ω ∂P₁, Y 0 ω = 0)
    (h : ∀ (K : ℕ) (t : Fin (K + 1) → I), Monotone t → t 0 = 0 → t (Fin.last K) = 1 → ∀ u : Fin K → E,
      ∫ ω, Complex.exp (Complex.I * ((∑ k, inner ℝ (u k) (X (t k.succ) ω - X (t k.castSucc) ω) : ℝ) : ℂ)) ∂P =
        ∫ ω, Complex.exp (Complex.I * ((∑ k, inner ℝ (u k) (Y (t k.succ) ω - Y (t k.castSucc) ω) : ℝ) : ℂ)) ∂P₁) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P₁ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hXm : Measurable fun ω t ↦ X t ω := measurable_pi_iff.2 hX
  have hYm : Measurable fun ω t ↦ Y t ω := measurable_pi_iff.2 hY
  refine ⟨hXm.aemeasurable, hYm.aemeasurable, ?_⟩
  have : IsProbabilityMeasure (P.map fun ω t ↦ X t ω) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  refine IsProjectiveLimit.unique (P := fun J : Finset I ↦ (P.map fun ω t ↦ X t ω).map J.restrict) (fun J ↦ rfl) fun J ↦ ?_
  obtain ⟨K, r, a, hr, h0, h1, ha⟩ := exists_strictMono_partition fun j : J ↦ (j : I)
  let G : (Fin K → E) → J → E := fun v j ↦ ∑ k, if k.succ ≤ a j then v k else 0
  have hG : Measurable G := by
    refine measurable_pi_iff.2 fun j ↦ Finset.measurable_fun_sum _ fun k _ ↦ ?_
    split_ifs
    · exact measurable_pi_apply k
    · exact measurable_const
  have hΔX : Measurable fun ω (k : Fin K) ↦ X (r k.succ) ω - X (r k.castSucc) ω := measurable_pi_iff.2 fun k ↦ (hX _).sub (hX _)
  have hΔY : Measurable fun ω (k : Fin K) ↦ Y (r k.succ) ω - Y (r k.castSucc) ω := measurable_pi_iff.2 fun k ↦ (hY _).sub (hY _)
  have hΔ : P.map (fun ω (k : Fin K) ↦ X (r k.succ) ω - X (r k.castSucc) ω) =
      P₁.map fun ω (k : Fin K) ↦ Y (r k.succ) ω - Y (r k.castSucc) ω := by
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    obtain ⟨x, hx⟩ := exists_forall_eq_sum_inner L
    rw [charFunDual_apply, charFunDual_apply, integral_map hΔX.aemeasurable (by fun_prop), integral_map hΔY.aemeasurable (by fun_prop)]
    simp only [hx, mul_comm _ Complex.I]
    exact h K r hr.monotone h0 h1 x
  beta_reduce
  rw [Measure.map_map (Finset.measurable_restrict J) hYm, Measure.map_map (Finset.measurable_restrict J) hXm]
  have hXG : J.restrict ∘ (fun ω t ↦ X t ω) =ᵐ[P] G ∘ fun ω (k : Fin K) ↦ X (r k.succ) ω - X (r k.castSucc) ω := by
    filter_upwards [hX0] with ω hω
    funext j
    have h2 := sum_ite_succ_le (fun k ↦ X (r k) ω) (a j)
    rw [h0, hω, sub_zero, ha j] at h2
    exact h2.symm
  have hYG : J.restrict ∘ (fun ω t ↦ Y t ω) =ᵐ[P₁] G ∘ fun ω (k : Fin K) ↦ Y (r k.succ) ω - Y (r k.castSucc) ω := by
    filter_upwards [hY0] with ω hω
    funext j
    have h2 := sum_ite_succ_le (fun k ↦ Y (r k) ω) (a j)
    rw [h0, hω, sub_zero, ha j] at h2
    exact h2.symm
  rw [Measure.map_congr hXG, Measure.map_congr hYG, ← Measure.map_map hG hΔX, ← Measure.map_map hG hΔY, hΔ]

end FiniteDimensionalLaws

/-! ### Formula (11) as a function of the random variables -/

section Formula

/-- The right-hand side of [kallenberg2021], formula (11) of Chapter 27, for `d = 1`, as a function
of the drift, of the diffusion coefficient, of the jumps, of the path of the bridge and of the times
of the jumps. The value of the series is arbitrary where it does not converge. -/
noncomputable def bridgeJumpValue (t : I) (v : ℝ × ℝ × (ℕ → ℝ) × C(I, ℝ) × (ℕ → I)) : ℝ :=
  v.1 * t + v.2.1 * v.2.2.2.1 t + limUnder atTop fun n ↦ centeredJumpSum v.2.2.1 v.2.2.2.2 n t

/-- The function `bridgeJumpValue t` is measurable. -/
theorem measurable_bridgeJumpValue (t : I) : Measurable (bridgeJumpValue t) := by
  have h1 (n : ℕ) : Measurable fun v : ℝ × ℝ × (ℕ → ℝ) × C(I, ℝ) × (ℕ → I) ↦ centeredJumpSum v.2.2.1 v.2.2.2.2 n t :=
    measurable_centeredJumpSum_comp measurable_snd.snd.fst measurable_snd.snd.snd.snd n t
  have h2 := (StronglyMeasurable.limUnder (l := atTop) fun n ↦ (h1 n).stronglyMeasurable).measurable
  exact ((measurable_fst.mul_const _).add
    (measurable_snd.fst.mul ((continuous_eval_const t).measurable.comp measurable_snd.snd.snd.fst))).add h2

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A process with the representation of formula (11), where all the paths of the bridge are
continuous, is given by `bridgeJumpValue`, almost surely at all times. -/
theorem ae_forall_eq_bridgeJumpValue {Z : I → Ω → ℝ} {V : Ω → ℝ × ℝ × (ℕ → ℝ) × C(I, ℝ) × (ℕ → I)}
    (h : IsBridgeJumpRepresentation Z (fun ω ↦ (V ω).1) (fun ω ↦ (V ω).2.1) (fun j ω ↦ (V ω).2.2.1 j) (fun t ω ↦ (V ω).2.2.2.1 t)
      (fun j ω ↦ (V ω).2.2.2.2 j) P) :
    ∀ᵐ ω ∂P, ∀ t, Z t ω = bridgeJumpValue t (V ω) := by
  filter_upwards [h.ae_tendstoUniformly] with ω hω t
  have h1 := (hω.tendsto_at t).sub_const ((V ω).1 * t + (V ω).2.1 * (V ω).2.2.2.1 t)
  simp only [add_sub_cancel_left] at h1
  rw [bridgeJumpValue, h1.limUnder_eq]
  ring

end Formula

/-! ### The systems of random variables of formula (11) -/

section Systems

variable {Ω Ω₁ : Type*} {m : MeasurableSpace Ω} {m₁ : MeasurableSpace Ω₁} {P : Measure Ω} {P₁ : Measure Ω₁}

/-- A process with almost surely continuous paths and the law of a Brownian bridge is a Brownian
bridge. -/
theorem isBrownianBridgeReal_of_identDistrib [IsProbabilityMeasure P] [IsProbabilityMeasure P₁] {X : I → Ω → ℝ} {Y : I → Ω₁ → ℝ}
    (hX : IsBrownianBridgeReal X P) (hY : ∀ᵐ ω ∂P₁, Continuous fun t ↦ Y t ω)
    (h : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P₁) : IsBrownianBridgeReal Y P₁ := by
  obtain ⟨Ω₀, m₀, P₀, W, hP₀, -, -, -, hW⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous 1
  have hW0 := hW.isBrownianReal 0
  exact (Kallenberg.Internal.Supplements.isBrownianBridgeReal_iff_identDistrib hW0).2
    ⟨hY, h.symm.trans ((Kallenberg.Internal.Supplements.isBrownianBridgeReal_iff_identDistrib hW0).1 hX).2⟩

/-- A sequence with the joint law of independent uniform variables is a sequence of independent
uniform variables. -/
theorem isUniformFamily_of_identDistrib [IsProbabilityMeasure P₁] {τ : ℕ → Ω → I} {τ₁ : ℕ → Ω₁ → I} (hτ : IsUniformFamily τ P)
    (hτ₁ : ∀ j, Measurable (τ₁ j)) (h : IdentDistrib (fun ω j ↦ τ j ω) (fun ω j ↦ τ₁ j ω) P P₁) : IsUniformFamily τ₁ P₁ where
  measurable := hτ₁
  hasLaw j := (h.comp (measurable_pi_apply j)).hasLaw (hτ.hasLaw j)
  iIndepFun := Kallenberg.Internal.RandomWalk.iIndepFun_of_identDistrib h hτ.iIndepFun

/-- Used for [kallenberg2021], Theorem 27.10: for a bridge with continuous paths, to be a system of
random variables as in formula (11) is a property of the joint law of the coefficients, the bridge
and the times. -/
theorem isBridgeJumpSystem_of_identDistrib [IsProbabilityMeasure P] [IsProbabilityMeasure P₁]
    {V : Ω → ℝ × ℝ × (ℕ → ℝ) × C(I, ℝ) × (ℕ → I)} {V₁ : Ω₁ → ℝ × ℝ × (ℕ → ℝ) × C(I, ℝ) × (ℕ → I)} (hV₁ : Measurable V₁)
    (hlaw : IdentDistrib V₁ V P₁ P)
    (h : IsBridgeJumpSystem (fun ω ↦ (V ω).1) (fun ω ↦ (V ω).2.1) (fun j ω ↦ (V ω).2.2.1 j) (fun t ω ↦ (V ω).2.2.2.1 t)
      (fun j ω ↦ (V ω).2.2.2.2 j) P) :
    IsBridgeJumpSystem (fun ω ↦ (V₁ ω).1) (fun ω ↦ (V₁ ω).2.1) (fun j ω ↦ (V₁ ω).2.2.1 j) (fun t ω ↦ (V₁ ω).2.2.2.1 t)
      (fun j ω ↦ (V₁ ω).2.2.2.2 j) P₁ := by
  have hB : Measurable fun (v : ℝ × ℝ × (ℕ → ℝ) × C(I, ℝ) × (ℕ → I)) (t : I) ↦ v.2.2.2.1 t :=
    measurable_coe_continuousMap.comp measurable_snd.snd.snd.fst
  have hτ : Measurable fun v : ℝ × ℝ × (ℕ → ℝ) × C(I, ℝ) × (ℕ → I) ↦ v.2.2.2.2 := measurable_snd.snd.snd.snd
  have hβ : Measurable fun v : ℝ × ℝ × (ℕ → ℝ) × C(I, ℝ) × (ℕ → I) ↦ v.2.2.1 := measurable_snd.snd.fst
  have hc : Measurable fun v : ℝ × ℝ × (ℕ → ℝ) × C(I, ℝ) × (ℕ → I) ↦ (v.1, v.2.1, v.2.2.1) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk hβ)
  exact
    { measurable_drift := hV₁.fst
      measurable_diffusion := hV₁.snd.fst
      measurable_jump := fun j ↦ (measurable_pi_apply j).comp hV₁.snd.snd.fst
      isBrownianBridgeReal := isBrownianBridgeReal_of_identDistrib h.isBrownianBridgeReal
        (ae_of_all _ fun ω ↦ (V₁ ω).2.2.2.1.continuous) (hlaw.symm.comp hB)
      isUniformFamily := isUniformFamily_of_identDistrib h.isUniformFamily
        (fun j ↦ (measurable_pi_apply j).comp hV₁.snd.snd.snd.snd) (hlaw.symm.comp hτ)
      indepFun_bridge_times := indepFun_of_identDistrib_pair h.indepFun_bridge_times (hlaw.symm.comp (hB.prodMk hτ))
      indepFun_coefficients := indepFun_of_identDistrib_pair h.indepFun_coefficients (hlaw.symm.comp (hc.prodMk (hB.prodMk hτ)))
      ae_summable := (hlaw.symm.comp hβ).ae_mem_snd
        (measurableSet_setOf_summable (f := fun j (b : ℕ → ℝ) ↦ b j ^ 2) (fun j ↦ (measurable_pi_apply j).pow_const 2)
          fun _ _ ↦ sq_nonneg _) h.ae_summable }

/-- There are a Brownian bridge, with continuous paths, and a sequence of independent uniform times,
that are independent. -/
theorem exists_isBrownianBridgeReal_isUniformFamily_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : Ω → C(I, ℝ)) (τ : Ω → ℕ → I), IsProbabilityMeasure P ∧ Measurable B ∧
      Measurable τ ∧ IsBrownianBridgeReal (fun t ω ↦ B ω t) P ∧ IsUniformFamily (fun j ω ↦ τ ω j) P ∧
        IndepFun (fun ω t ↦ B ω t) (fun ω j ↦ τ ω j) P := by
  obtain ⟨Ω₀, m₀, P₀, W, hP₀, hWm, -, hWc, hW⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous 1
  have hp : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  let b : Ω₀ → C(I, ℝ) := fun ω ↦ ⟨fun t ↦ W (unitInterval.toNNReal t) ω 0 - t * W 1 ω 0,
    (hp.comp ((hWc ω).comp unitInterval.toNNReal_continuous)).sub (continuous_subtype_val.mul continuous_const)⟩
  have hb : Measurable b := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (hp.measurable.comp (hWm _)).sub ((hp.measurable.comp (hWm _)).const_mul _)
  have hbB : IsBrownianBridgeReal (fun t ω ↦ b ω t) P₀ := Kallenberg.Internal.Supplements.isBrownianBridgeReal_sub_mul (hW.isBrownianReal 0)
  let R : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  refine ⟨Ω₀ × (ℕ → I), inferInstance, P₀.prod R, fun p ↦ b p.1, fun p ↦ p.2, inferInstance, hb.comp measurable_fst, measurable_snd,
    ?_, ?_, ?_⟩
  · refine isBrownianBridgeReal_of_identDistrib hbB (ae_of_all _ fun ω ↦ (b ω.1).continuous) ?_
    exact (identDistrib_id_of_measurePreserving measurePreserving_fst).comp (measurable_coe_continuousMap.comp hb)
  · exact isUniformFamily_of_identDistrib isUniformFamily_infinitePi (fun j ↦ (measurable_pi_apply j).comp measurable_snd)
      (identDistrib_id_of_measurePreserving measurePreserving_snd)
  · exact indepFun_prod (measurable_coe_continuousMap.comp hb) measurable_id

/-- Used for [kallenberg2021], Theorem 27.10: on a product space, given coefficients on the first
factor, and a bridge and times on the second factor, one has a system of random variables as in
formula (11). -/
theorem isBridgeJumpSystem_prod [IsProbabilityMeasure P] [IsProbabilityMeasure P₁] {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} (hα : Measurable α)
    (hσ : Measurable σ) (hβ : ∀ j, Measurable (β j)) (hs : ∀ᵐ ω ∂P, Summable fun j ↦ β j ω ^ 2) {B : Ω₁ → C(I, ℝ)} {τ : Ω₁ → ℕ → I}
    (hBm : Measurable B) (hτm : Measurable τ) (hB : IsBrownianBridgeReal (fun t ω ↦ B ω t) P₁)
    (hτ : IsUniformFamily (fun j ω ↦ τ ω j) P₁) (hi : IndepFun (fun ω t ↦ B ω t) (fun ω j ↦ τ ω j) P₁) :
    IsBridgeJumpSystem (fun p : Ω × Ω₁ ↦ α p.1) (fun p ↦ σ p.1) (fun j p ↦ β j p.1) (fun t p ↦ B p.2 t) (fun j p ↦ τ p.2 j)
      (P.prod P₁) := by
  have hsnd : IdentDistrib id Prod.snd P₁ (P.prod P₁) := identDistrib_id_of_measurePreserving measurePreserving_snd
  have hBp : Measurable fun ω t ↦ B ω t := measurable_coe_continuousMap.comp hBm
  exact
    { measurable_drift := hα.comp measurable_fst
      measurable_diffusion := hσ.comp measurable_fst
      measurable_jump := fun j ↦ (hβ j).comp measurable_fst
      isBrownianBridgeReal := isBrownianBridgeReal_of_identDistrib hB (ae_of_all _ fun p ↦ (B p.2).continuous) (hsnd.comp hBp)
      isUniformFamily := isUniformFamily_of_identDistrib hτ (fun j ↦ (hτ.measurable j).comp measurable_snd) (hsnd.comp hτm)
      indepFun_bridge_times := indepFun_of_identDistrib_pair hi (hsnd.comp (hBp.prodMk hτm))
      indepFun_coefficients := indepFun_prod (hα.prodMk (hσ.prodMk (measurable_pi_iff.2 hβ))) (hBp.prodMk hτm)
      ae_summable := measurePreserving_fst.quasiMeasurePreserving.ae hs }

end Systems

/-! ### The coefficients of a real exchangeable process -/

section Coefficients

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Used for [kallenberg2021], Theorem 27.10, for `d = 1`: the characteristic functions of the
increments of a real exchangeable process on `[0, 1]` are mixtures of those of the processes of
formula (11). -/
theorem exists_limit_coefficients_real [IsProbabilityMeasure P] {X : I → Ω → ℝ} (hX : IsExchangeableProcess X P)
    (hXm : ∀ t, Measurable (X t)) :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (Q : Measure Λ) (α σ : Λ → ℝ) (β : ℕ → Λ → ℝ), IsProbabilityMeasure Q ∧ Measurable α ∧
      Measurable σ ∧ (∀ j, Measurable (β j)) ∧ (∀ᵐ ω ∂Q, Summable fun j ↦ β j ω ^ 2) ∧
        ∀ (K : ℕ) (t : Fin (K + 1) → I), Monotone t → t 0 = 0 → t (Fin.last K) = 1 → ∀ u : Fin K → ℝ,
          ∫ ω, Complex.exp (Complex.I * ((∑ k, u k * (X (t k.succ) ω - X (t k.castSucc) ω) : ℝ) : ℂ)) ∂P =
            ∫ ω, bridgeJumpCharFunReal (bridgeWeight t) u (α ω) (σ ω) (fun j ↦ β j ω) ∂Q := by
  obtain ⟨Λ, mΛ, Q, α, β, D, hQ, hα, hβ, hD, hDp, hs, h⟩ := exists_limit_coefficients (isExchangeableProcess_realToEuclidean hX)
    fun t ↦ realToEuclidean.continuous.measurable.comp (hXm t)
  refine ⟨Λ, mΛ, Q, fun ω ↦ α ω 0, fun ω ↦ √(D ω 0 0), fun j ω ↦ β j ω 0, hQ, (measurable_euclideanSpace_apply 0).comp hα, hD.eval_matrix.sqrt,
    fun j ↦ (measurable_euclideanSpace_apply 0).comp (hβ j), ?_, fun K t ht h0 h1 u ↦ ?_⟩
  · filter_upwards [hs] with ω hω
    refine hω.congr fun j ↦ ?_
    rw [← realToEuclidean_coordinate (β j ω), norm_realToEuclidean, sq_abs, realToEuclidean_apply]
  · have h2 := h K t ht (by rw [h0]; rfl) (by rw [h1]; rfl) fun k ↦ realToEuclidean (u k)
    simp only [← map_sub, inner_realToEuclidean] at h2
    rw [h2]
    refine integral_congr_ae ?_
    filter_upwards [hDp] with ω hω
    have h3 : √(D ω 0 0) ^ 2 = D ω 0 0 := Real.sq_sqrt hω.diag_nonneg
    have h4 (x : ℝ) : inner ℝ (realToEuclidean x) (Matrix.toEuclideanLin (D ω) (realToEuclidean x)) = D ω 0 0 * x ^ 2 := by
      rw [toEuclideanLin_realToEuclidean, inner_realToEuclidean]
      ring
    have h5 (x : ℝ) (v : EuclideanSpace ℝ (Fin 1)) : inner ℝ (realToEuclidean x) v = x * v 0 := by
      rw [← realToEuclidean_coordinate v, inner_realToEuclidean, realToEuclidean_apply]
    have h6 (c : ℝ) : ∑ k, bridgeWeight t k * (D ω 0 0 * (u k - c) ^ 2) = D ω 0 0 * ∑ k, bridgeWeight t k * (u k - c) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [bridgeJumpCharFunReal, sum_smul_realToEuclidean, ← map_sub, h4, h3, h6]
    simp only [h5]

end Coefficients

/-! ### The representation -/

section Representation

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Step for [kallenberg2021], Theorem 27.10, for `d = 1`: a real exchangeable process on `[0, 1]`
has on some extension of the probability space a version of the form of formula (11). -/
theorem exists_isBridgeJumpRepresentation_of_isExchangeableProcess [IsProbabilityMeasure P] {X : I → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hX : IsExchangeableProcess X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Z : I → Ω' → ℝ) (α σ : Ω' → ℝ) (β : ℕ → Ω' → ℝ)
      (B : I → Ω' → ℝ) (τ : ℕ → Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsBridgeJumpRepresentation Z α σ β B τ P' ∧ IsVersion P' (fun t ω ↦ X t (π ω)) Z := by
  obtain ⟨Λ, mΛ, Q, α, σ, β, hQ, hα, hσ, hβ, hs, hchar⟩ := exists_limit_coefficients_real hX hXm
  obtain ⟨Ω₁, m₁, P₁, B, τ, hP₁, hBm, hτm, hB, hτ, hi⟩ := exists_isBrownianBridgeReal_isUniformFamily_indepFun
  let V₀ : Λ × Ω₁ → ℝ × ℝ × (ℕ → ℝ) × C(I, ℝ) × (ℕ → I) := fun p ↦ (α p.1, σ p.1, fun j ↦ β j p.1, B p.2, τ p.2)
  have hV₀ : Measurable V₀ := (hα.comp measurable_fst).prodMk ((hσ.comp measurable_fst).prodMk
    ((measurable_pi_iff.2 fun j ↦ (hβ j).comp measurable_fst).prodMk ((hBm.comp measurable_snd).prodMk (hτm.comp measurable_snd))))
  have hsys : IsBridgeJumpSystem (fun p ↦ (V₀ p).1) (fun p ↦ (V₀ p).2.1) (fun j p ↦ (V₀ p).2.2.1 j) (fun t p ↦ (V₀ p).2.2.2.1 t)
      (fun j p ↦ (V₀ p).2.2.2.2 j) (Q.prod P₁) := isBridgeJumpSystem_prod hα hσ hβ hs hBm hτm hB hτ hi
  obtain ⟨Z₀, hZ₀m, -, hZ₀⟩ := exists_isCadlag_isBridgeJumpRepresentation_of_isBridgeJumpSystem hsys
  have hZ₀e := isExchangeableProcess_of_isBridgeJumpRepresentation hZ₀
  have hZ₀V := ae_forall_eq_bridgeJumpValue hZ₀
  have hlaw : IdentDistrib (fun ω t ↦ X t ω) (fun p t ↦ Z₀ t p) P (Q.prod P₁) := by
    refine identDistrib_of_forall_integral_exp_sum_inner_sub_eq hXm hZ₀m hX.zero hZ₀e.zero fun K t ht h0 h1 u ↦ ?_
    have h2 := integral_mul_exp_sum_mul_sub_of_isBridgeJumpRepresentation hZ₀ (φ := fun _ ↦ 1) measurable_const (C := 1)
      (fun _ ↦ by simp) ht h0 h1 u
    simp only [one_mul] at h2
    have h3 := integral_fun_fst (μ := Q) (ν := P₁)
      fun ω ↦ bridgeJumpCharFunReal (bridgeWeight t) u (α ω) (σ ω) (fun j ↦ β j ω)
    rw [probReal_univ, one_smul] at h3
    have h4 (x y : ℝ) : inner ℝ x y = x * y := by simp [mul_comm]
    simp only [h4]
    rw [hchar K t ht h0 h1 u, h2]
    exact h3.symm
  let D : ℕ → I := TopologicalSpace.denseSeq I
  have hident : IdentDistrib (fun ω n ↦ X (D n) ω) (fun p n ↦ bridgeJumpValue (D n) (V₀ p)) P (Q.prod P₁) := by
    have h1 := hlaw.comp (measurable_pi_iff.2 fun n ↦ measurable_pi_apply (D n) : Measurable fun (f : I → ℝ) n ↦ f (D n))
    refine h1.trans (IdentDistrib.of_ae_eq h1.aemeasurable_snd ?_)
    filter_upwards [hZ₀V] with p hp
    funext n
    exact hp (D n)
  have : StandardBorelSpace C(I, ℝ) := Kallenberg.Internal.FunctionalConvergence.standardBorelSpace_continuousMap
  have hcont (t : I) : ∃ n : ℕ → ℕ, TendstoInMeasure P (fun k ω ↦ X (D (n k)) ω) atTop (fun ω ↦ X t ω) ∧
      TendstoInMeasure (Q.prod P₁) (fun k p ↦ bridgeJumpValue (D (n k)) (V₀ p)) atTop (fun p ↦ bridgeJumpValue t (V₀ p)) := by
    obtain ⟨s, hs, hst⟩ := mem_closure_iff_seq_limit.1 (TopologicalSpace.denseRange_denseSeq I t)
    choose n hn using hs
    obtain rfl : (fun k ↦ D (n k)) = s := funext hn
    refine ⟨n, (hX.isContinuousInProbability t).comp hst, ?_⟩
    refine TendstoInMeasure.congr (fun k ↦ ?_) ?_ ((hZ₀e.isContinuousInProbability t).comp hst)
    · filter_upwards [hZ₀V] with p hp using hp _
    · filter_upwards [hZ₀V] with p hp using hp t
  obtain ⟨Ω', mΩ', P', π, V', hP', hπ, hπs, hV', hV'l, hXV⟩ :=
    exists_extension_eq_comp_of_tendstoInMeasure hXm hV₀ measurable_bridgeJumpValue hident hcont
  have hsys' := isBridgeJumpSystem_of_identDistrib hV' hV'l hsys
  obtain ⟨Z, -, -, hZ⟩ := exists_isCadlag_isBridgeJumpRepresentation_of_isBridgeJumpSystem hsys'
  refine ⟨Ω', mΩ', P', π, Z, _, _, _, _, _, hP', hπ, hπs, hZ, fun t ↦ ?_⟩
  filter_upwards [hXV t, ae_forall_eq_bridgeJumpValue hZ] with ω h1 h2
  rw [h1, h2 t]

/-- [kallenberg2021], Theorem 27.10, for `d = 1`: a process `X` on `[0, 1]` is exchangeable iff on
some extension of the probability space it has a version of the form
`α t + σ B_t + ∑_j β_j (1 {τ_j ≤ t} - t)`, for a Brownian bridge `B`, independent times `τ_j`
uniform on `[0, 1]`, and coefficients `(α, σ, β)` with `∑ β_j² < ∞`, where `B`, `τ` and `(α, σ, β)`
are independent. -/
theorem isExchangeableProcess_iff_exists_isBridgeJumpRepresentation [IsProbabilityMeasure P] {X : I → Ω → ℝ} (hX : ∀ t, Measurable (X t)) :
    IsExchangeableProcess X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Z : I → Ω' → ℝ) (α σ : Ω' → ℝ) (β : ℕ → Ω' → ℝ)
        (B : I → Ω' → ℝ) (τ : ℕ → Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
          IsBridgeJumpRepresentation Z α σ β B τ P' ∧ IsVersion P' (fun t ω ↦ X t (π ω)) Z := by
  refine ⟨exists_isBridgeJumpRepresentation_of_isExchangeableProcess hX, ?_⟩
  rintro ⟨Ω', mΩ', P', π, Z, α, σ, β, B, τ, hP', hπ, -, hZ, hXZ⟩
  refine isExchangeableProcess_of_comp_measurePreserving hπ hX ?_
  exact isExchangeableProcess_of_isVersion (fun t ↦ (hXZ t).symm) (isExchangeableProcess_of_isBridgeJumpRepresentation hZ)

end Representation

end Kallenberg.Internal.Exchangeability
