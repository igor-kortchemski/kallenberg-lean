/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Brownian.BridgeTransformations
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.BridgeEuclidean
public import Kallenberg.Internal.Exchangeability.BridgePaths
public import Kallenberg.Internal.Exchangeability.BridgeMomentChecks
public import Kallenberg.Internal.Exchangeability.BridgeExchangeability
public import Kallenberg.Internal.Exchangeability.BridgeJumpCharacteristics
public import Kallenberg.Internal.Exchangeability.BridgeJumpCoefficients
public import Kallenberg.Internal.Exchangeability.UniformJumpConvergence
public import Kallenberg.Internal.Exchangeability.ScalarBridgeRepresentation

/-! # Auxiliary results: a scalar diffusion coefficient is not enough

* `exists_isExchangeableProcess_forall_not_eq_smul_one`: for a real Brownian bridge `B`, the process
  `(B, 0)` in `ℝ²` has no representation by formula (11) with a random number in place of the matrix
  `σ`. The coordinates of such a representation would be real representations with the same `σ²`,
  and formula (12) gives `σ² = 1` for the first one and `σ² = 0` for the second one. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### The plane with a single active coordinate -/

/-- The embedding of `ℝ` into `ℝ²` on the first coordinate. -/
private noncomputable def toVecTwo (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 => if i = 0 then x else 0

private lemma toVecTwo_coord_zero (x : ℝ) : toVecTwo x 0 = x := by
  simp [toVecTwo]

private lemma toVecTwo_coord_one (x : ℝ) : toVecTwo x 1 = 0 := by
  simp [toVecTwo]

private lemma toVecTwo_zero : toVecTwo 0 = 0 := by
  ext i
  fin_cases i <;> simp [toVecTwo]

private lemma toVecTwo_sub (x y : ℝ) : toVecTwo x - toVecTwo y = toVecTwo (x - y) := by
  ext i
  fin_cases i <;> simp [toVecTwo]

private lemma norm_toVecTwo (x : ℝ) : ‖toVecTwo x‖ = |x| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [toVecTwo, Real.sqrt_sq_eq_abs]

private lemma edist_toVecTwo (x y : ℝ) : edist (toVecTwo x) (toVecTwo y) = edist x y := by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, toVecTwo_sub, norm_toVecTwo]
  rfl

private lemma measurable_toVecTwo : Measurable toVecTwo := by
  unfold toVecTwo
  refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp ?_
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i
  · exact measurable_id
  · exact measurable_const

private lemma centeredJumpSum_zero (τ : ℕ → I) (n : ℕ) (t : I) :
    centeredJumpSum (fun _ : ℕ => (0 : ℝ)) τ n t = 0 := by
  simp [centeredJumpSum]

private lemma centeredJumpSum_coord {d : ℕ} (β : ℕ → EuclideanSpace ℝ (Fin d)) (τ : ℕ → I) (n : ℕ) (t : I)
    (i : Fin d) :
    (centeredJumpSum β τ n t) i = centeredJumpSum (fun j => β j i) τ n t := by
  simp [centeredJumpSum, Finset.sum_apply, smul_eq_mul]

private lemma toEuclideanLin_smul_one_coord {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (Matrix.toEuclideanLin (c • (1 : Matrix (Fin d) (Fin d) ℝ)) x) i = c * x i := by
  simp [Matrix.toEuclideanLin]

/-! ### Coordinate projections of vector bridge-jump representations -/

/-- The coordinate of a sufficiently nice vector representation is a real bridge-jump
representation. -/
private lemma isBridgeJumpRepresentation_coord {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {Z : I → Ω → EuclideanSpace ℝ (Fin d)} {α : Ω → EuclideanSpace ℝ (Fin d)} {σ : Ω → Matrix (Fin d) (Fin d) ℝ}
    {β : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {B : I → Ω → EuclideanSpace ℝ (Fin d)} {τ : ℕ → Ω → I}
    (h : IsBridgeJumpRepresentationVec Z α σ β B τ P) (i : Fin d)
    (hscalar : ∀ᵐ ω ∂P, ∃ c : ℝ, σ ω = c • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    IsBridgeJumpRepresentation (fun t ω => Z t ω i) (fun ω => α ω i)
      (fun ω => σ ω i i) (fun j ω => β j ω i) (fun t ω => B t ω i) τ P where
  measurable_drift := (measurable_euclideanSpace_apply i).comp h.measurable_drift
  measurable_diffusion := h.measurable_diffusion.eval_matrix (i := i) (j := i)
  measurable_jump := fun j => (measurable_euclideanSpace_apply i).comp (h.measurable_jump j)
  isBrownianBridgeReal := h.isBrownianBridgeVec.isBrownianBridgeReal i
  isUniformFamily := h.isUniformFamily
  indepFun_bridge_times := by
    have hpath : Measurable fun (x : I → EuclideanSpace ℝ (Fin d)) (t : I) => x t i :=
      measurable_pi_iff.2 fun t => (measurable_euclideanSpace_apply i).comp (measurable_pi_apply t)
    exact h.indepFun_bridge_times.comp hpath measurable_id
  indepFun_coefficients := by
    let φ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) →
        ℝ × ℝ × (ℕ → ℝ) :=
      fun c => (c.1 i, c.2.1 i i, fun j => c.2.2 j i)
    have hσ : Measurable fun
        c : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) => c.2.1 :=
      measurable_fst.comp measurable_snd
    have hβ : Measurable fun
        c : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) => c.2.2 :=
      measurable_snd.comp measurable_snd
    have hφ : Measurable φ := by
      refine Measurable.prodMk ((measurable_euclideanSpace_apply i).comp measurable_fst) (Measurable.prodMk ?_ ?_)
      · exact hσ.eval_matrix (i := i) (j := i)
      · exact measurable_pi_iff.2 fun j =>
          (measurable_euclideanSpace_apply i).comp ((measurable_pi_apply j).comp hβ)
    let ψ : (I → EuclideanSpace ℝ (Fin d)) × (ℕ → I) → (I → ℝ) × (ℕ → I) :=
      fun q => (fun t => q.1 t i, q.2)
    have hψ : Measurable ψ := by
      refine Measurable.prodMk ?_ measurable_snd
      exact measurable_pi_iff.2 fun t =>
        (measurable_euclideanSpace_apply i).comp ((measurable_pi_apply t).comp measurable_fst)
    have hcomp := h.indepFun_coefficients.comp hφ hψ
    simpa only [Function.comp_def, φ, ψ] using hcomp
  ae_summable := by
    filter_upwards [h.ae_summable] with ω hω
    refine Summable.of_nonneg_of_le (f := fun j => ‖β j ω‖ ^ 2) (fun j => sq_nonneg _) (fun j => ?_) hω
    have hcoord : ‖β j ω i‖ ≤ ‖β j ω‖ :=
      PiLp.norm_apply_le (p := 2) (β j ω) i
    rw [Real.norm_eq_abs] at hcoord
    nlinarith [abs_nonneg (β j ω i), norm_nonneg (β j ω), sq_abs (β j ω i)]
  ae_tendstoUniformly := by
    filter_upwards [h.ae_tendstoUniformly, hscalar] with ω hconv hsc
    obtain ⟨c, hc⟩ := hsc
    have hcoord_conv : TendstoUniformly
        (fun n (t : I) =>
          (((t : ℝ) • α ω + Matrix.toEuclideanLin (σ ω) (B t ω) + centeredJumpSum (fun j => β j ω) (fun j => τ j ω) n t) i))
        (fun t => Z t ω i) atTop := by
      rw [Metric.tendstoUniformly_iff] at hconv ⊢
      intro ε hε
      filter_upwards [hconv ε hε] with n hn t
      have hcoord : dist (Z t ω i) ((fun t : I =>
          (t : ℝ) • α ω + Matrix.toEuclideanLin (σ ω) (B t ω) +
            centeredJumpSum (fun j => β j ω) (fun j => τ j ω) n t) t i) ≤
          dist (Z t ω) (((fun t : I =>
            (t : ℝ) • α ω + Matrix.toEuclideanLin (σ ω) (B t ω) +
              centeredJumpSum (fun j => β j ω) (fun j => τ j ω) n t) t)) := by
        rw [dist_eq_norm, dist_eq_norm]
        simpa [PiLp.sub_apply] using
          PiLp.norm_apply_le (p := 2) (Z t ω - ((fun t : I =>
            (t : ℝ) • α ω + Matrix.toEuclideanLin (σ ω) (B t ω) +
              centeredJumpSum (fun j => β j ω) (fun j => τ j ω) n t) t)) i
      exact hcoord.trans_lt (hn t)
    have heq (n : ℕ) (t : I) : α ω i * t + σ ω i i * B t ω i + centeredJumpSum (fun j => β j ω i) (fun j => τ j ω) n t =
        ((t : ℝ) • α ω + Matrix.toEuclideanLin (σ ω) (B t ω) + centeredJumpSum (fun j => β j ω) (fun j => τ j ω) n t) i := by
      have hmatrix : (Matrix.toEuclideanLin (σ ω) (B t ω)) i = c * B t ω i := by
        rw [hc]
        exact toEuclideanLin_smul_one_coord c (B t ω) i
      have hdiag : σ ω i i = c := by
        rw [hc]
        simp
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmatrix, centeredJumpSum_coord, hdiag]
      ring
    simp only [heq]
    exact hcoord_conv

/-! ### A Brownian bridge with independent uniform times on a product space -/

/-- If `B` is a real Brownian bridge on a probability space, then on the product with a sequence of
independent uniform variables the process `s B` has the scalar bridge-jump representation with
constant coefficients `(0, s, 0)`. -/
private lemma isBridgeJumpRepresentation_product_bridge {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P)
    (hBm : ∀ t, Measurable (B t)) (s : ℝ) :
    let R : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
    IsBridgeJumpRepresentation (fun (t : I) (p : Ω × (ℕ → I)) => s * B t p.1)
      (fun _ => 0) (fun _ => s) (fun _ _ => 0) (fun t p => B t p.1) (fun j p => p.2 j) (P.prod R) := by
  let R : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have hRprob : IsProbabilityMeasure R := inferInstance
  let Bp : I → Ω × (ℕ → I) → ℝ := fun t p => B t p.1
  let τp : ℕ → Ω × (ℕ → I) → I := fun j p => p.2 j
  have hBpath : Measurable fun (ω : Ω) => fun t : I => B t ω := measurable_pi_iff.2 hBm
  have hBp_path : Measurable fun p : Ω × (ℕ → I) => fun t : I => Bp t p :=
    hBpath.comp measurable_fst
  have hτp : ∀ j, Measurable (τp j) := fun j => (measurable_pi_apply j).comp measurable_snd
  have hBprod : IsBrownianBridgeReal Bp (P.prod R) := by
    refine isBrownianBridgeReal_of_identDistrib hB
      (measurePreserving_fst.quasiMeasurePreserving.ae hB.cont) ?_
    exact (identDistrib_id_of_measurePreserving measurePreserving_fst).comp hBpath
  have hτprod : IsUniformFamily τp (P.prod R) :=
    isUniformFamily_of_identDistrib isUniformFamily_infinitePi hτp (identDistrib_id_of_measurePreserving measurePreserving_snd)
  have hindep : IndepFun (fun p : Ω × (ℕ → I) => fun t : I => B t p.1) (fun p j => p.2 j) (P.prod R) :=
    indepFun_prod hBpath measurable_id
  have hSys : IsBridgeJumpSystem (fun (p : Ω × (ℕ → I)) => (0 : ℝ)) (fun _ => s)
      (fun _ _ => (0 : ℝ)) Bp τp (P.prod R) :=
    { measurable_drift := measurable_const
      measurable_diffusion := measurable_const
      measurable_jump := fun _ => measurable_const
      isBrownianBridgeReal := hBprod
      isUniformFamily := hτprod
      indepFun_bridge_times := hindep
      indepFun_coefficients := by
        simp only [indepFun_const_left]
      ae_summable := ae_of_all _ (fun _ => by simp) }
  refine { toIsBridgeJumpSystem := hSys, ae_tendstoUniformly := ?_ }
  · refine ae_of_all _ fun p => ?_
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards with n t
    have hz : (0 : ℝ) * (t : ℝ) + s * B t p.1 +
        centeredJumpSum (fun _ : ℕ => (0 : ℝ)) (fun j => p.2 j) n t = s * B t p.1 := by
      rw [centeredJumpSum_zero]
      ring
    rw [hz, dist_self]
    exact hε

/-! ### Almost sure càdlàg paths -/

/-- A process with a vector bridge-jump representation has cadlag paths almost surely. -/
private lemma ae_isCadlag_of_isBridgeJumpRepresentationVec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {Z : I → Ω → EuclideanSpace ℝ (Fin d)} {α : Ω → EuclideanSpace ℝ (Fin d)}
    {σ : Ω → Matrix (Fin d) (Fin d) ℝ} {β : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {B : I → Ω → EuclideanSpace ℝ (Fin d)} {τ : ℕ → Ω → I}
    (h : IsBridgeJumpRepresentationVec Z α σ β B τ P) :
    ∀ᵐ ω ∂P, IsCadlag fun t : I => Z t ω := by
  filter_upwards [h.ae_tendstoUniformly, ae_continuous_of_isBrownianBridgeVec h.isBrownianBridgeVec] with ω hconv hBcont
  refine isCadlag_of_tendstoUniformly (f := fun (n : ℕ) (t : I) =>
    (t : ℝ) • α ω + Matrix.toEuclideanLin (σ ω) (B t ω) +
      centeredJumpSum (fun j => β j ω) (fun j => τ j ω) n t) (g := fun t : I => Z t ω) ?_ hconv
  intro n
  have hcont : Continuous fun t : I => (t : ℝ) • α ω + Matrix.toEuclideanLin (σ ω) (B t ω) :=
    (continuous_subtype_val.smul continuous_const).add
      ((LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin (σ ω))).comp hBcont)
  exact hcont.isCadlag.add
    (isCadlag_centeredJumpSum (fun j => β j ω) (fun j => τ j ω) n)

/-- [kallenberg2021], Theorem 27.10: for `d = 2` the coefficient `σ` must be a matrix; with a random
number `σ` the representation can fail: there is an exchangeable process in `ℝ²`, for example
`(B, 0)` for a real Brownian bridge `B`, that has no representation, on any extension, where the
matrix `σ` is almost surely a multiple of the identity. -/
theorem exists_isExchangeableProcess_forall_not_eq_smul_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : I → Ω → EuclideanSpace ℝ (Fin 2)), IsProbabilityMeasure P ∧
      (∀ t, Measurable (X t)) ∧ IsExchangeableProcess X P ∧
        ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Z : I → Ω' → EuclideanSpace ℝ (Fin 2))
          (α : Ω' → EuclideanSpace ℝ (Fin 2)) (σ : Ω' → Matrix (Fin 2) (Fin 2) ℝ) (β : ℕ → Ω' → EuclideanSpace ℝ (Fin 2))
          (B : I → Ω' → EuclideanSpace ℝ (Fin 2)) (τ : ℕ → Ω' → I), MeasurePreserving π P' P →
            IsBridgeJumpRepresentationVec Z α σ β B τ P' → IsVersion P' (fun t ω ↦ X t (π ω)) Z →
              ¬ ∀ᵐ ω ∂P', ∃ c : ℝ, σ ω = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  classical
  obtain ⟨Ω, mΩ, P, W, hP, hWm, -, hWc, hW⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous 1
  let b : I → Ω → ℝ := fun t ω => W (unitInterval.toNNReal t) ω 0 - (t : ℝ) * W 1 ω 0
  have hb : IsBrownianBridgeReal b P := by
    simpa [b] using
      Kallenberg.Internal.Supplements.isBrownianBridgeReal_sub_mul (P := P) (W := fun t ω => W t ω 0) (hW.isBrownianReal 0)
  have hproj : Measurable fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
  have hbm : ∀ t, Measurable (b t) := by
    intro t
    exact (hproj.comp (hWm (unitInterval.toNNReal t))).sub
      ((measurable_const.mul (hproj.comp (hWm 1))) : Measurable fun ω : Ω => (t : ℝ) * W 1 ω 0)
  have hb_cont : ∀ ω, Continuous fun t : I => b t ω := by
    intro ω
    have hproj_cont : Continuous fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    exact (hproj_cont.comp ((hWc ω).comp unitInterval.toNNReal_continuous)).sub
      (continuous_subtype_val.mul continuous_const)
  let X : I → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω => toVecTwo (b t ω)
  have hXm : ∀ t, Measurable (X t) := fun t => measurable_toVecTwo.comp (hbm t)
  have hbproc : IsExchangeableProcess b P :=
    (isExchangeableProcess_and_not_isRotatableProcess_of_isBrownianBridgeReal hb).1
  have hXproc : IsExchangeableProcess X P := by
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hbproc.zero] with ω hω
      simp [X, hω, toVecTwo_zero]
    · intro t ε hε
      have hlim := hbproc.isContinuousInProbability t ε hε
      refine hlim.congr' (Eventually.of_forall fun s => ?_)
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, X, edist_toVecTwo]
    · intro n s t l hst
      have hbinc := hbproc.hasExchangeableIncrements n s t l hst
      unfold IsExchangeable IsInvariantInLaw at hbinc ⊢
      intro f hf g hg
      have h := hbinc f hf g hg
      have hm : Measurable fun (v : Fin n → ℝ) (i : Fin n) => toVecTwo (v i) :=
        measurable_pi_iff.2 fun i => measurable_toVecTwo.comp (measurable_pi_apply i)
      have hcomp := h.comp hm
      simpa only [Function.comp_def, X, Pi.sub_apply, toVecTwo_sub] using hcomp
  refine ⟨Ω, mΩ, P, X, hP, hXm, hXproc, ?_⟩
  intro Ω' mΩ' P' π Z α σ β B τ hπ hrep hver hscalar
  obtain ⟨F, hFm, hF⟩ := exists_measurable_prodMk_bridgeJumpMeasure_eq
  have hP'prob : IsProbabilityMeasure P' := by
    rw [isProbabilityMeasure_iff]
    have huniv : P' Set.univ = (P'.map π) Set.univ := by
      rw [Measure.map_apply hπ.measurable MeasurableSet.univ]
      simp
    rw [huniv, hπ.map_eq]
    exact measure_univ
  let R : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  let g : Ω → ℝ≥0∞ := fun ω => (F (fun t : I => b t ω)).2 {0}
  have hg_meas : Measurable g :=
    (Measure.measurable_coe (measurableSet_singleton (0 : ℝ))).comp
      (measurable_snd.comp (hFm.comp (measurable_pi_iff.2 hbm)))
  have hRepOne : IsBridgeJumpRepresentation
      (fun (t : I) (p : Ω × (ℕ → I)) => (1 : ℝ) * b t p.1)
      (fun _ => 0) (fun _ => 1) (fun _ _ => 0) (fun t p => b t p.1) (fun j p => p.2 j) (P.prod R) :=
    isBridgeJumpRepresentation_product_bridge hb hbm 1
  have hF1 := hF (Ω × (ℕ → I)) inferInstance (P.prod R) (fun (t : I) (p : Ω × (ℕ → I)) => (1 : ℝ) * b t p.1)
    (fun _ => 0) (fun _ => 1) (fun _ _ => 0) (fun t p => b t p.1) (fun j p => p.2 j) hRepOne
  have hF1_mass : ∀ᵐ p ∂(P.prod R), g p.1 = 1 := by
    filter_upwards [hF1] with p hp
    have hp2 : bridgeJumpMeasure (1 : ℝ) (fun _ : ℕ => (0 : ℝ)) {0} =
        (F (fun t : I => (1 : ℝ) * b t p.1)).2 {0} :=
      congrArg (fun q : ℝ × Measure ℝ => q.2 {0}) hp
    have hleft : bridgeJumpMeasure (1 : ℝ) (fun _ : ℕ => (0 : ℝ)) {0} = 1 := by
      rw [(bridgeJumpMeasure_singleton_and_univ (1 : ℝ) (fun _ : ℕ => (0 : ℝ))).1]
      norm_num
    have hright : F (fun t : I => (1 : ℝ) * b t p.1) = F (fun t : I => b t p.1) := by
      congr 1
      funext t
      exact one_mul _
    rw [hleft, hright] at hp2
    exact hp2.symm
  have hFb_mass : ∀ᵐ ω ∂P, g ω = 1 := by
    have hgm : MeasurableSet {ω : Ω | g ω = 1} := hg_meas (measurableSet_singleton 1)
    have h := (ae_map_iff measurable_fst.aemeasurable hgm).2 hF1_mass
    rwa [measurePreserving_fst.map_eq] at h
  have hRepZero : IsBridgeJumpRepresentation
      (fun (t : I) (p : Ω × (ℕ → I)) => (0 : ℝ) * b t p.1)
      (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (fun t p => b t p.1) (fun j p => p.2 j) (P.prod R) :=
    isBridgeJumpRepresentation_product_bridge hb hbm 0
  have hF0prod := hF (Ω × (ℕ → I)) inferInstance (P.prod R) (fun (t : I) (p : Ω × (ℕ → I)) => (0 : ℝ) * b t p.1)
    (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (fun t p => b t p.1) (fun j p => p.2 j) hRepZero
  have hF0prod' : ∀ᵐ p ∂(P.prod R), (F (fun _ : I => (0 : ℝ))).2 {0} = 0 := by
    filter_upwards [hF0prod] with p hp
    have hp2 : bridgeJumpMeasure (0 : ℝ) (fun _ : ℕ => (0 : ℝ)) {0} =
        (F (fun t : I => (0 : ℝ) * b t p.1)).2 {0} :=
      congrArg (fun q : ℝ × Measure ℝ => q.2 {0}) hp
    have hleft : bridgeJumpMeasure (0 : ℝ) (fun _ : ℕ => (0 : ℝ)) {0} = 0 := by
      rw [(bridgeJumpMeasure_singleton_and_univ (0 : ℝ) (fun _ : ℕ => (0 : ℝ))).1]
      simp
    have hright : F (fun t : I => (0 : ℝ) * b t p.1) = F (fun _ : I => (0 : ℝ)) := by
      congr 1
      funext t
      exact zero_mul _
    rw [hleft, hright] at hp2
    exact hp2.symm
  have hF0_mass : (F (fun _ : I => (0 : ℝ))).2 {0} = 0 := by
    by_contra hq
    have hfalse : ∀ᵐ p ∂(P.prod R), False := by
      filter_upwards [hF0prod'] with p hp
      exact hq hp
    have hzero : (P.prod R) Set.univ = 0 := by
      simpa using ae_iff.mp hfalse
    have huniv : (P.prod R) Set.univ = 1 := measure_univ
    rw [hzero] at huniv
    exact zero_ne_one huniv
  have hFbπ_mass : ∀ᵐ ω ∂P', (F (fun t : I => b t (π ω))).2 {0} = 1 :=
    hπ.quasiMeasurePreserving.ae hFb_mass
  have hrep0 := isBridgeJumpRepresentation_coord hrep 0 hscalar
  have hrep1 := isBridgeJumpRepresentation_coord hrep 1 hscalar
  have hZcad : ∀ᵐ ω ∂P', IsCadlag fun t : I => Z t ω :=
    ae_isCadlag_of_isBridgeJumpRepresentationVec hrep
  have hZ0cad : ∀ᵐ ω ∂P', IsCadlag fun t : I => Z t ω 0 :=
    hZcad.mono fun ω hω => by
      have hcoord : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
      simpa only [Function.comp_def] using hω.continuous_comp hcoord
  have hZ1cad : ∀ᵐ ω ∂P', IsCadlag fun t : I => Z t ω 1 :=
    hZcad.mono fun ω hω => by
      have hcoord : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
      simpa only [Function.comp_def] using hω.continuous_comp hcoord
  have hZ0_bπ : ∀ᵐ ω ∂P', (fun t : I => b t (π ω)) = fun t : I => Z t ω 0 := by
    have hver0 : IsVersion P' (fun t ω => b t (π ω)) (fun t ω => Z t ω 0) := by
      intro t
      filter_upwards [hver t] with ω hω
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hω
      simpa [X, toVecTwo_coord_zero] using this
    have hcont0 : ∀ᵐ ω ∂P', Continuous fun t : I => b t (π ω) :=
      ae_of_all _ fun ω => hb_cont (π ω)
    have h := ae_forall_eq_of_isVersion_of_continuous_of_isCadlag hver0 hcont0 hZ0cad
    filter_upwards [h] with ω hω
    funext t
    exact hω t
  have hZ1_zero : ∀ᵐ ω ∂P', (fun _ : I => (0 : ℝ)) = fun t : I => Z t ω 1 := by
    have hver1 : IsVersion P' (fun (t : I) (_ : Ω') => (0 : ℝ)) (fun t ω => Z t ω 1) := by
      intro t
      filter_upwards [hver t] with ω hω
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hω
      simpa [X, toVecTwo_coord_one] using this
    have hcont1 : ∀ᵐ ω ∂P', Continuous fun t : I => (0 : ℝ) := ae_of_all _ fun _ => continuous_const
    have h := ae_forall_eq_of_isVersion_of_continuous_of_isCadlag hver1 hcont1 hZ1cad
    filter_upwards [h] with ω hω
    funext t
    exact hω t
  have hF0rep := hF Ω' mΩ' P' (fun t ω => Z t ω 0) (fun ω => α ω 0) (fun ω => σ ω 0 0)
    (fun j ω => β j ω 0) (fun t ω => B t ω 0) τ hrep0
  have hF1rep := hF Ω' mΩ' P' (fun t ω => Z t ω 1) (fun ω => α ω 1) (fun ω => σ ω 1 1)
    (fun j ω => β j ω 1) (fun t ω => B t ω 1) τ hrep1
  have hσ00 : ∀ᵐ ω ∂P', ENNReal.ofReal ((σ ω 0 0) ^ 2) = 1 := by
    filter_upwards [hF0rep, hFbπ_mass, hZ0_bπ] with ω hrepω hbω hpathω
    have hbm0 : bridgeJumpMeasure (σ ω 0 0) (fun j => β j ω 0) {0} =
        (F (fun t : I => Z t ω 0)).2 {0} :=
      congrArg (fun q : ℝ × Measure ℝ => q.2 {0}) hrepω
    rw [← hpathω, hbω] at hbm0
    rw [← (bridgeJumpMeasure_singleton_and_univ (σ ω 0 0) (fun j => β j ω 0)).1]
    exact hbm0
  have hσ11 : ∀ᵐ ω ∂P', ENNReal.ofReal ((σ ω 1 1) ^ 2) = 0 := by
    filter_upwards [hF1rep, hZ1_zero] with ω hrepω hpathω
    have hbm1 : bridgeJumpMeasure (σ ω 1 1) (fun j => β j ω 1) {0} =
        (F (fun t : I => Z t ω 1)).2 {0} :=
      congrArg (fun q : ℝ × Measure ℝ => q.2 {0}) hrepω
    rw [← hpathω, hF0_mass] at hbm1
    rw [← (bridgeJumpMeasure_singleton_and_univ (σ ω 1 1) (fun j => β j ω 1)).1]
    exact hbm1
  have hfalse : ∀ᵐ ω ∂P', False := by
    filter_upwards [hσ00, hσ11, hscalar] with ω h00 h11 hsc
    obtain ⟨c, hc⟩ := hsc
    have hdiag : σ ω 0 0 = σ ω 1 1 := by
      rw [hc]
      simp
    rw [hdiag] at h00
    rw [h11] at h00
    exact zero_ne_one h00
  have hzero : P' Set.univ = 0 := by
    simpa using ae_iff.mp hfalse
  rw [measure_univ] at hzero
  exact one_ne_zero hzero

end Kallenberg.Internal.Exchangeability
