/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.BridgeEuclidean
public import Kallenberg.Internal.Exchangeability.BridgePaths
public import Kallenberg.Internal.Exchangeability.BridgeMomentChecks
public import Kallenberg.Internal.Exchangeability.ScalarBridgeRepresentation
public import Kallenberg.Internal.Exchangeability.GaussianMatrixRecovery

/-! # Auxiliary results: the representation of the exchangeable processes on `[0, 1]`, in `ℝᵈ`

* `bridgeJumpValueVec`: formula (11) in `ℝᵈ`, as a measurable function of the random variables.
* `isBridgeJumpSystemVec_of_identDistrib`: to be a system of random variables as in formula (11) is
  a property of the joint law.
* `exists_limit_coefficients_matrix`: the limit coefficients, with a random matrix `σ` in place of
  the covariance matrix `σ σᵀ`.
* `isExchangeableProcess_iff_exists_isBridgeJumpRepresentationVec`: the representation theorem in
  `ℝᵈ`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

variable {d : ℕ}

/-! ### Formula (11) as a function of the random variables -/

section Formula

/-- The right-hand side of [kallenberg2021], formula (11) of Chapter 27, in `ℝᵈ`, as a function of
the drift, of the diffusion matrix, of the jumps, of the path of the bridge and of the times of the
jumps. The value of the series is arbitrary where it does not converge. -/
noncomputable def bridgeJumpValueVec (t : I) (v : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) ×
    C(I, EuclideanSpace ℝ (Fin d)) × (ℕ → I)) : EuclideanSpace ℝ (Fin d) :=
  (t : ℝ) • v.1 + Matrix.toEuclideanLin v.2.1 (v.2.2.2.1 t) + limUnder atTop fun n ↦ centeredJumpSum v.2.2.1 v.2.2.2.2 n t

/-- The function `bridgeJumpValueVec t` is measurable. -/
theorem measurable_bridgeJumpValueVec (t : I) : Measurable (bridgeJumpValueVec (d := d) t) := by
  have h1 (n : ℕ) : Measurable fun v : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) ×
      C(I, EuclideanSpace ℝ (Fin d)) × (ℕ → I) ↦ centeredJumpSum v.2.2.1 v.2.2.2.2 n t :=
    measurable_centeredJumpSum_comp measurable_snd.snd.fst measurable_snd.snd.snd.snd n t
  have h2 := (StronglyMeasurable.limUnder (l := atTop) fun n ↦ (h1 n).stronglyMeasurable).measurable
  exact ((measurable_fst.const_smul (t : ℝ)).add
    (measurable_toEuclideanLin_comp measurable_snd.fst ((continuous_eval_const t).measurable.comp measurable_snd.snd.snd.fst))).add h2

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- A process in `ℝᵈ` with the representation of formula (11), where all the paths of the bridge are
continuous, is given by `bridgeJumpValueVec`, almost surely at all times. -/
theorem ae_forall_eq_bridgeJumpValueVec {Z : I → Ω → EuclideanSpace ℝ (Fin d)}
    {V : Ω → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) ×
      C(I, EuclideanSpace ℝ (Fin d)) × (ℕ → I)}
    (h : IsBridgeJumpRepresentationVec Z (fun ω ↦ (V ω).1) (fun ω ↦ (V ω).2.1) (fun j ω ↦ (V ω).2.2.1 j)
      (fun t ω ↦ (V ω).2.2.2.1 t) (fun j ω ↦ (V ω).2.2.2.2 j) P) :
    ∀ᵐ ω ∂P, ∀ t, Z t ω = bridgeJumpValueVec t (V ω) := by
  filter_upwards [h.ae_tendstoUniformly] with ω hω t
  have h1 := (hω.tendsto_at t).sub_const ((t : ℝ) • (V ω).1 + Matrix.toEuclideanLin (V ω).2.1 ((V ω).2.2.2.1 t))
  simp only [add_sub_cancel_left] at h1
  rw [bridgeJumpValueVec, h1.limUnder_eq, add_sub_cancel]

end Formula

/-! ### The systems of random variables of formula (11) -/

section Systems

variable {Ω Ω₁ : Type*} {m : MeasurableSpace Ω} {m₁ : MeasurableSpace Ω₁} {P : Measure Ω} {P₁ : Measure Ω₁}

/-- A process in `ℝᵈ` with almost surely continuous paths and the law of a Brownian bridge is a
Brownian bridge. -/
theorem isBrownianBridgeVec_of_identDistrib [IsProbabilityMeasure P] [IsProbabilityMeasure P₁] {X : I → Ω → EuclideanSpace ℝ (Fin d)}
    {Y : I → Ω₁ → EuclideanSpace ℝ (Fin d)} (hX : IsBrownianBridgeVec X P) (hY : ∀ᵐ ω ∂P₁, Continuous fun t ↦ Y t ω)
    (h : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P₁) : IsBrownianBridgeVec Y P₁ := by
  have hm : Measurable fun (w : I → EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : I) ↦ w t i :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun t ↦ (measurable_euclideanSpace_apply i).comp (measurable_pi_apply t)
  have h1 : IdentDistrib (fun ω (i : Fin d) (t : I) ↦ X t ω i) (fun ω (i : Fin d) (t : I) ↦ Y t ω i) P P₁ := h.comp hm
  refine ⟨fun i ↦ isBrownianBridgeReal_of_identDistrib (hX.isBrownianBridgeReal i) ?_ (h1.comp (measurable_pi_apply i)),
    Kallenberg.Internal.RandomWalk.iIndepFun_of_identDistrib h1 hX.iIndepFun⟩
  filter_upwards [hY] with ω hω
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hω

/-- Used for [kallenberg2021], Theorem 27.10, in `ℝᵈ`: for a bridge with continuous paths, to be a
system of random variables as in formula (11) is a property of the joint law of the coefficients,
the bridge and the times. -/
theorem isBridgeJumpSystemVec_of_identDistrib [IsProbabilityMeasure P] [IsProbabilityMeasure P₁]
    {V : Ω → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) ×
      C(I, EuclideanSpace ℝ (Fin d)) × (ℕ → I)}
    {V₁ : Ω₁ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) ×
      C(I, EuclideanSpace ℝ (Fin d)) × (ℕ → I)} (hV₁ : Measurable V₁) (hlaw : IdentDistrib V₁ V P₁ P)
    (h : IsBridgeJumpSystemVec (fun ω ↦ (V ω).1) (fun ω ↦ (V ω).2.1) (fun j ω ↦ (V ω).2.2.1 j) (fun t ω ↦ (V ω).2.2.2.1 t)
      (fun j ω ↦ (V ω).2.2.2.2 j) P) :
    IsBridgeJumpSystemVec (fun ω ↦ (V₁ ω).1) (fun ω ↦ (V₁ ω).2.1) (fun j ω ↦ (V₁ ω).2.2.1 j) (fun t ω ↦ (V₁ ω).2.2.2.1 t)
      (fun j ω ↦ (V₁ ω).2.2.2.2 j) P₁ := by
  have hB : Measurable fun (v : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) ×
      C(I, EuclideanSpace ℝ (Fin d)) × (ℕ → I)) (t : I) ↦ v.2.2.2.1 t := measurable_coe_continuousMap.comp measurable_snd.snd.snd.fst
  have hτ : Measurable fun v : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) ×
      C(I, EuclideanSpace ℝ (Fin d)) × (ℕ → I) ↦ v.2.2.2.2 := measurable_snd.snd.snd.snd
  have hβ : Measurable fun v : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) ×
      C(I, EuclideanSpace ℝ (Fin d)) × (ℕ → I) ↦ v.2.2.1 := measurable_snd.snd.fst
  have hc : Measurable fun v : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) ×
      C(I, EuclideanSpace ℝ (Fin d)) × (ℕ → I) ↦ (v.1, v.2.1, v.2.2.1) := measurable_fst.prodMk (measurable_snd.fst.prodMk hβ)
  exact
    { measurable_drift := hV₁.fst
      measurable_diffusion := hV₁.snd.fst
      measurable_jump := fun j ↦ (measurable_pi_apply j).comp hV₁.snd.snd.fst
      isBrownianBridgeVec := isBrownianBridgeVec_of_identDistrib h.isBrownianBridgeVec
        (ae_of_all _ fun ω ↦ (V₁ ω).2.2.2.1.continuous) (hlaw.symm.comp hB)
      isUniformFamily := isUniformFamily_of_identDistrib h.isUniformFamily
        (fun j ↦ (measurable_pi_apply j).comp hV₁.snd.snd.snd.snd) (hlaw.symm.comp hτ)
      indepFun_bridge_times := indepFun_of_identDistrib_pair h.indepFun_bridge_times (hlaw.symm.comp (hB.prodMk hτ))
      indepFun_coefficients := indepFun_of_identDistrib_pair h.indepFun_coefficients (hlaw.symm.comp (hc.prodMk (hB.prodMk hτ)))
      ae_summable := (hlaw.symm.comp hβ).ae_mem_snd
        (measurableSet_setOf_summable (f := fun j (b : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ‖b j‖ ^ 2)
          (fun j ↦ (measurable_pi_apply j).norm.pow_const 2) fun _ _ ↦ sq_nonneg _) h.ae_summable }

/-- There are a Brownian bridge in `ℝᵈ`, with continuous paths, and a sequence of independent
uniform times, that are independent. -/
theorem exists_isBrownianBridgeVec_isUniformFamily_indepFun (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : Ω → C(I, EuclideanSpace ℝ (Fin d))) (τ : Ω → ℕ → I),
      IsProbabilityMeasure P ∧ Measurable B ∧ Measurable τ ∧ IsBrownianBridgeVec (fun t ω ↦ B ω t) P ∧
        IsUniformFamily (fun j ω ↦ τ ω j) P ∧ IndepFun (fun ω t ↦ B ω t) (fun ω j ↦ τ ω j) P := by
  obtain ⟨Ω₀, m₀, P₀, W, hP₀, hWm, -, hWc, hW⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous d
  let b : Ω₀ → C(I, EuclideanSpace ℝ (Fin d)) := fun ω ↦ ⟨fun t ↦ W (unitInterval.toNNReal t) ω - (t : ℝ) • W 1 ω,
    ((hWc ω).comp unitInterval.toNNReal_continuous).sub (continuous_subtype_val.smul continuous_const)⟩
  have hb : Measurable b := ContinuousMap.measurable_iff_eval.2 fun t ↦ (hWm _).sub ((hWm _).const_smul (t : ℝ))
  have hbB : IsBrownianBridgeVec (fun t ω ↦ b ω t) P₀ := isBrownianBridgeVec_of_isBrownianVec hW
  let R : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  refine ⟨Ω₀ × (ℕ → I), inferInstance, P₀.prod R, fun p ↦ b p.1, fun p ↦ p.2, inferInstance, hb.comp measurable_fst, measurable_snd,
    ?_, ?_, ?_⟩
  · refine isBrownianBridgeVec_of_identDistrib hbB (ae_of_all _ fun ω ↦ (b ω.1).continuous) ?_
    exact (identDistrib_id_of_measurePreserving measurePreserving_fst).comp (measurable_coe_continuousMap.comp hb)
  · exact isUniformFamily_of_identDistrib isUniformFamily_infinitePi (fun j ↦ (measurable_pi_apply j).comp measurable_snd)
      (identDistrib_id_of_measurePreserving measurePreserving_snd)
  · exact indepFun_prod (measurable_coe_continuousMap.comp hb) measurable_id

/-- Used for [kallenberg2021], Theorem 27.10, in `ℝᵈ`: on a product space, given coefficients on the
first factor, and a bridge and times on the second factor, one has a system of random variables as
in formula (11). -/
theorem isBridgeJumpSystemVec_prod [IsProbabilityMeasure P] [IsProbabilityMeasure P₁] {α : Ω → EuclideanSpace ℝ (Fin d)}
    {σ : Ω → Matrix (Fin d) (Fin d) ℝ} {β : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hα : Measurable α) (hσ : Measurable σ)
    (hβ : ∀ j, Measurable (β j)) (hs : ∀ᵐ ω ∂P, Summable fun j ↦ ‖β j ω‖ ^ 2) {B : Ω₁ → C(I, EuclideanSpace ℝ (Fin d))}
    {τ : Ω₁ → ℕ → I} (hBm : Measurable B) (hτm : Measurable τ) (hB : IsBrownianBridgeVec (fun t ω ↦ B ω t) P₁)
    (hτ : IsUniformFamily (fun j ω ↦ τ ω j) P₁) (hi : IndepFun (fun ω t ↦ B ω t) (fun ω j ↦ τ ω j) P₁) :
    IsBridgeJumpSystemVec (fun p : Ω × Ω₁ ↦ α p.1) (fun p ↦ σ p.1) (fun j p ↦ β j p.1) (fun t p ↦ B p.2 t) (fun j p ↦ τ p.2 j)
      (P.prod P₁) := by
  have hsnd : IdentDistrib id Prod.snd P₁ (P.prod P₁) := identDistrib_id_of_measurePreserving measurePreserving_snd
  have hBp : Measurable fun ω t ↦ B ω t := measurable_coe_continuousMap.comp hBm
  exact
    { measurable_drift := hα.comp measurable_fst
      measurable_diffusion := hσ.comp measurable_fst
      measurable_jump := fun j ↦ (hβ j).comp measurable_fst
      isBrownianBridgeVec := isBrownianBridgeVec_of_identDistrib hB (ae_of_all _ fun p ↦ (B p.2).continuous) (hsnd.comp hBp)
      isUniformFamily := isUniformFamily_of_identDistrib hτ (fun j ↦ (hτ.measurable j).comp measurable_snd) (hsnd.comp hτm)
      indepFun_bridge_times := indepFun_of_identDistrib_pair hi (hsnd.comp (hBp.prodMk hτm))
      indepFun_coefficients := indepFun_prod (hα.prodMk (hσ.prodMk (measurable_pi_iff.2 hβ))) (hBp.prodMk hτm)
      ae_summable := measurePreserving_fst.quasiMeasurePreserving.ae hs }

end Systems

/-! ### The coefficients of an exchangeable process -/

section Coefficients

/-- The quadratic form of `M Mᵀ` is the square of the norm of `Mᵀ v`. -/
theorem inner_toEuclideanLin_mul_transpose_self (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v (Matrix.toEuclideanLin (M * M.transpose) v) = ‖Matrix.toEuclideanLin M.transpose v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, star_trivial]
  rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Used for [kallenberg2021], Theorem 27.10, in `ℝᵈ`: the characteristic functions of the
increments of an exchangeable process on `[0, 1]` are mixtures of those of the processes of formula
(11). -/
theorem exists_limit_coefficients_matrix [IsProbabilityMeasure P] {X : I → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsExchangeableProcess X P) (hXm : ∀ t, Measurable (X t)) :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (Q : Measure Λ) (α : Λ → EuclideanSpace ℝ (Fin d)) (σ : Λ → Matrix (Fin d) (Fin d) ℝ)
      (β : ℕ → Λ → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure Q ∧ Measurable α ∧ Measurable σ ∧ (∀ j, Measurable (β j)) ∧
        (∀ᵐ ω ∂Q, Summable fun j ↦ ‖β j ω‖ ^ 2) ∧
          ∀ (K : ℕ) (t : Fin (K + 1) → I), Monotone t → t 0 = 0 → t (Fin.last K) = 1 → ∀ u : Fin K → EuclideanSpace ℝ (Fin d),
            ∫ ω, Complex.exp (Complex.I * ((∑ k, inner ℝ (u k) (X (t k.succ) ω - X (t k.castSucc) ω) : ℝ) : ℂ)) ∂P =
              ∫ ω, bridgeJumpCharFun (bridgeWeight t) u (α ω) (σ ω) (fun j ↦ β j ω) ∂Q := by
  obtain ⟨Λ, mΛ, Q, α, β, D, hQ, hα, hβ, hD, hDp, hs, h⟩ := exists_limit_coefficients hX hXm
  refine ⟨Λ, mΛ, Q, α, fun ω ↦ posSemidefSqrt d (D ω), β, hQ, hα, (measurable_posSemidefSqrt d).comp hD, hβ, hs,
    fun K t ht h0 h1 u ↦ ?_⟩
  rw [h K t ht (by rw [h0]; rfl) (by rw [h1]; rfl) u]
  refine integral_congr_ae ?_
  filter_upwards [hDp] with ω hω
  have h2 (v : EuclideanSpace ℝ (Fin d)) : inner ℝ v (Matrix.toEuclideanLin (D ω) v) =
      ‖Matrix.toEuclideanLin (posSemidefSqrt d (D ω)).transpose v‖ ^ 2 := by
    rw [← inner_toEuclideanLin_mul_transpose_self, posSemidefSqrt_mul_transpose hω]
  simp only [bridgeJumpCharFun, h2]

end Coefficients

/-! ### The representation -/

section Representation

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Step for [kallenberg2021], Theorem 27.10, vector form: an exchangeable process in `ℝᵈ` on
`[0, 1]` has on some extension of the probability space a version of the form of formula (11), with
a random matrix `σ`. -/
theorem exists_isBridgeJumpRepresentationVec_of_isExchangeableProcess [IsProbabilityMeasure P]
    {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, Measurable (X t)) (hX : IsExchangeableProcess X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Z : I → Ω' → EuclideanSpace ℝ (Fin d))
      (α : Ω' → EuclideanSpace ℝ (Fin d)) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ) (β : ℕ → Ω' → EuclideanSpace ℝ (Fin d))
      (B : I → Ω' → EuclideanSpace ℝ (Fin d)) (τ : ℕ → Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
        Function.Surjective π ∧ IsBridgeJumpRepresentationVec Z α σ β B τ P' ∧ IsVersion P' (fun t ω ↦ X t (π ω)) Z := by
  obtain ⟨Λ, mΛ, Q, α, σ, β, hQ, hα, hσ, hβ, hs, hchar⟩ := exists_limit_coefficients_matrix hX hXm
  obtain ⟨Ω₁, m₁, P₁, B, τ, hP₁, hBm, hτm, hB, hτ, hi⟩ := exists_isBrownianBridgeVec_isUniformFamily_indepFun d
  let V₀ : Λ × Ω₁ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) ×
      C(I, EuclideanSpace ℝ (Fin d)) × (ℕ → I) := fun p ↦ (α p.1, σ p.1, fun j ↦ β j p.1, B p.2, τ p.2)
  have hV₀ : Measurable V₀ := (hα.comp measurable_fst).prodMk ((hσ.comp measurable_fst).prodMk
    ((measurable_pi_iff.2 fun j ↦ (hβ j).comp measurable_fst).prodMk ((hBm.comp measurable_snd).prodMk (hτm.comp measurable_snd))))
  have hsys : IsBridgeJumpSystemVec (fun p ↦ (V₀ p).1) (fun p ↦ (V₀ p).2.1) (fun j p ↦ (V₀ p).2.2.1 j)
      (fun t p ↦ (V₀ p).2.2.2.1 t) (fun j p ↦ (V₀ p).2.2.2.2 j) (Q.prod P₁) :=
    isBridgeJumpSystemVec_prod hα hσ hβ hs hBm hτm hB hτ hi
  obtain ⟨Z₀, hZ₀m, -, hZ₀⟩ := exists_isCadlag_isBridgeJumpRepresentationVec_of_isBridgeJumpSystemVec hsys
  have hZ₀e := isExchangeableProcess_of_isBridgeJumpRepresentationVec hZ₀
  have hZ₀V := ae_forall_eq_bridgeJumpValueVec hZ₀
  have hlaw : IdentDistrib (fun ω t ↦ X t ω) (fun p t ↦ Z₀ t p) P (Q.prod P₁) := by
    refine identDistrib_of_forall_integral_exp_sum_inner_sub_eq hXm hZ₀m hX.zero hZ₀e.zero fun K t ht h0 h1 u ↦ ?_
    have h2 := integral_mul_exp_sum_inner_sub_of_isBridgeJumpRepresentationVec hZ₀ (φ := fun _ ↦ 1) measurable_const (C := 1)
      (fun _ ↦ by simp) ht h0 h1 u
    simp only [one_mul] at h2
    have h3 := integral_fun_fst (μ := Q) (ν := P₁)
      fun ω ↦ bridgeJumpCharFun (bridgeWeight t) u (α ω) (σ ω) (fun j ↦ β j ω)
    rw [probReal_univ, one_smul] at h3
    rw [hchar K t ht h0 h1 u, h2]
    exact h3.symm
  let D : ℕ → I := TopologicalSpace.denseSeq I
  have hident : IdentDistrib (fun ω n ↦ X (D n) ω) (fun p n ↦ bridgeJumpValueVec (D n) (V₀ p)) P (Q.prod P₁) := by
    have h1 := hlaw.comp (measurable_pi_iff.2 fun n ↦ measurable_pi_apply (D n) :
      Measurable fun (f : I → EuclideanSpace ℝ (Fin d)) n ↦ f (D n))
    refine h1.trans (IdentDistrib.of_ae_eq h1.aemeasurable_snd ?_)
    filter_upwards [hZ₀V] with p hp
    funext n
    exact hp (D n)
  have hSC : StandardBorelSpace C(I, EuclideanSpace ℝ (Fin d)) := Kallenberg.Internal.FunctionalConvergence.standardBorelSpace_continuousMap
  have hSM : StandardBorelSpace (Matrix (Fin d) (Fin d) ℝ) := inferInstanceAs (StandardBorelSpace (Fin d → Fin d → ℝ))
  have hcont (t : I) : ∃ n : ℕ → ℕ, TendstoInMeasure P (fun k ω ↦ X (D (n k)) ω) atTop (fun ω ↦ X t ω) ∧
      TendstoInMeasure (Q.prod P₁) (fun k p ↦ bridgeJumpValueVec (D (n k)) (V₀ p)) atTop (fun p ↦ bridgeJumpValueVec t (V₀ p)) := by
    obtain ⟨s, hs, hst⟩ := mem_closure_iff_seq_limit.1 (TopologicalSpace.denseRange_denseSeq I t)
    choose n hn using hs
    obtain rfl : (fun k ↦ D (n k)) = s := funext hn
    refine ⟨n, (hX.isContinuousInProbability t).comp hst, ?_⟩
    refine TendstoInMeasure.congr (fun k ↦ ?_) ?_ ((hZ₀e.isContinuousInProbability t).comp hst)
    · filter_upwards [hZ₀V] with p hp using hp _
    · filter_upwards [hZ₀V] with p hp using hp t
  obtain ⟨Ω', mΩ', P', π, V', hP', hπ, hπs, hV', hV'l, hXV⟩ :=
    exists_extension_eq_comp_of_tendstoInMeasure hXm hV₀ measurable_bridgeJumpValueVec hident hcont
  have hsys' := isBridgeJumpSystemVec_of_identDistrib hV' hV'l hsys
  obtain ⟨Z, -, -, hZ⟩ := exists_isCadlag_isBridgeJumpRepresentationVec_of_isBridgeJumpSystemVec hsys'
  refine ⟨Ω', mΩ', P', π, Z, _, _, _, _, _, hP', hπ, hπs, hZ, fun t ↦ ?_⟩
  filter_upwards [hXV t, ae_forall_eq_bridgeJumpValueVec hZ] with ω h1 h2
  rw [h1, h2 t]

/-- [kallenberg2021], Theorem 27.10, vector form: a process `X` in `ℝᵈ` on `[0, 1]` is exchangeable
iff on some extension of the probability space it has a version of the form
`t α + σ B_t + ∑_j (1 {τ_j ≤ t} - t) β_j`, where `σ` is a random `d × d` matrix and `B` a Brownian
bridge in `ℝᵈ`. -/
theorem isExchangeableProcess_iff_exists_isBridgeJumpRepresentationVec [IsProbabilityMeasure P] {d : ℕ}
    {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ t, Measurable (X t)) :
    IsExchangeableProcess X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Z : I → Ω' → EuclideanSpace ℝ (Fin d))
        (α : Ω' → EuclideanSpace ℝ (Fin d)) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ) (β : ℕ → Ω' → EuclideanSpace ℝ (Fin d))
        (B : I → Ω' → EuclideanSpace ℝ (Fin d)) (τ : ℕ → Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
          Function.Surjective π ∧ IsBridgeJumpRepresentationVec Z α σ β B τ P' ∧ IsVersion P' (fun t ω ↦ X t (π ω)) Z := by
  refine ⟨exists_isBridgeJumpRepresentationVec_of_isExchangeableProcess hX, ?_⟩
  rintro ⟨Ω', mΩ', P', π, Z, α, σ, β, B, τ, hP', hπ, -, hZ, hXZ⟩
  refine isExchangeableProcess_of_comp_measurePreserving hπ hX ?_
  exact isExchangeableProcess_of_isVersion (fun t ↦ (hXZ t).symm) (isExchangeableProcess_of_isBridgeJumpRepresentationVec hZ)

end Representation

end Kallenberg.Internal.Exchangeability
